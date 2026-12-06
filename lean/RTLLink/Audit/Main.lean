/-
Single-process audit backend (issue #1).

Reads a JSON manifest from stdin (or a file), loads the union of all imported
modules once, and typechecks the vacuity witness and every mutant from the
same base Environment using `Lean.Elab.process`.  Each file gets a fresh copy
of the options; the elaborated Environment is discarded so declarations from
one file cannot leak into the next one.

This is a tool: it uses unsafe IO (importModules / IO.process), but it adds no
axiom to the trusted base and never executes the audited proofs.
-/

import Lean

open Lean
open Lean.Elab

namespace RTLLink.Audit.Main

structure Manifest where
  version : Nat
  root : Option String
  vacuity : String
  mutants : Array String
  maxHeartbeats : Option Nat

structure CliOptions where
  manifest : String := "-"
  maxHeartbeats : Option Nat := none

structure PreparedFile where
  path : String
  header : Elab.HeaderSyntax
  body : String

structure FileResult where
  file : String
  clean : Bool
  errorCount : Nat
  snippet : String
  nanos : Nat
  messages : Array Json
  deriving Inhabited

def usage : String :=
  "usage: rtllink-audit --manifest <path|-> [--max-heartbeats <n>]"

def severityString : MessageSeverity → String
  | .information => "information"
  | .warning => "warning"
  | .error => "error"

def isError (m : Message) : Bool :=
  match m.severity with
  | .error => true
  | _ => false

def firstLine (s : String) : String :=
  toString (s.takeWhile (· != '\n'))

/-- Match Python's `Path(p).name.startswith("indep_")` check: only the
basename counts, not an `indep_` directory somewhere in the path. -/
def isIndependent (path : String) : Bool :=
  match (path.splitOn "/").getLast? with
  | some name => name.startsWith "indep_"
  | none => false

def secondsJson (nanos : Nat) : Json :=
  Json.num { mantissa := (nanos : Int), exponent := 9 }

def messageJson (m : Message) : IO Json := do
  let text ← m.data.toString
  return Json.mkObj [
    ("severity", severityString m.severity),
    ("line", m.pos.line),
    ("column", m.pos.column),
    ("text", text),
  ]

def importKey (i : Import) : String :=
  s!"{i.module}|{i.isMeta}|{i.importAll}|{i.isExported}"

/-- Union of the imports of all files, deduplicated and sorted by name. -/
def collectImports (files : Array PreparedFile) : Array Import :=
  Id.run do
    let all := files.foldl (fun acc f => acc ++ f.header.imports (includeInit := true)) #[]
    let mut uniq : Array Import := #[]
    for imp in all do
      if !uniq.any (fun x => importKey x == importKey imp) then
        uniq := uniq.push imp
    return uniq.qsort (fun a b => importKey a < importKey b)

def stxRange (stx : Syntax) : Option (String.Pos.Raw × String.Pos.Raw) :=
  match stx.getPos?, stx.getTailPos? with
  | some s, some e => some (s, e)
  | _, _ => none

/-- Byte ranges (start, end) of everything in the file header we must erase. -/
def headerRanges (header : Elab.HeaderSyntax) : Array (String.Pos.Raw × String.Pos.Raw) :=
  Id.run do
    let mut ranges : Array (String.Pos.Raw × String.Pos.Raw) := #[]
    match header with
    | `(Parser.Module.header| $[module%$modTk?]? $[prelude%$preTk?]? $importsStx*) =>
      if let some tk := modTk? then
        if let some r := stxRange tk then ranges := ranges.push r
      if let some tk := preTk? then
        if let some r := stxRange tk then ranges := ranges.push r
      for stx in importsStx do
        if let some r := stxRange stx then ranges := ranges.push r
    | _ => ()
    return ranges

/-- Blank out the header in place: byte positions, line numbers and columns
stay exactly as in the original file. -/
def stripHeader (text : String) (ranges : Array (String.Pos.Raw × String.Pos.Raw)) : String :=
  Id.run do
    let mut out := text
    for (start, finish) in ranges do
      let mut p := start
      while p < finish && p < out.rawEndPos do
        if h : p < out.rawEndPos then
          let byte := out.getUTF8Byte p h
          out := String.Pos.Raw.set out p (if byte == 10 then '\n' else ' ')
        p := ⟨p.byteIdx + 1⟩
    return out

def prepareFile (path : String) : IO PreparedFile := do
  let text ← IO.FS.readFile path
  let ictx := Parser.mkInputContext text path
  let (header, _, msgs) ← Parser.parseHeader ictx
  if msgs.hasErrors then
    let first := match msgs.toList.head? with
      | some m => s!" ({m.fileName}:{m.pos.line}:{m.pos.column})"
      | none => ""
    throw <| IO.userError s!"header parse failed for {path}{first}"
  return { path := path, header := header, body := stripHeader text (headerRanges header) }

def fileOptions (hb : Option Nat) : Options :=
  match hb with
  | some n => maxHeartbeats.set {} n
  | none => {}

def sameDiag (a b : Message) : Bool :=
  a.severity == b.severity && a.pos == b.pos && a.fileName == b.fileName

def displayPath (root : Option String) (path : String) : String :=
  match root with
  | some r =>
      let rootPrefix := toString (r.dropSuffix "/") ++ "/"
      if path.startsWith rootPrefix then toString (path.drop rootPrefix.length) else path
  | none => path

def snippetOf (root : Option String) (m : Message) (text : String) : String :=
  s!"{displayPath root m.fileName}:{m.pos.line}:{m.pos.column}: \
    {severityString m.severity}: {firstLine text}"

/-- Typecheck one file against `env`; the resulting Environment is discarded. -/
def checkFile (env : Environment) (opts : Options) (f : PreparedFile) (root : Option String)
    (msgLimit : Nat := 30) : IO FileResult := do
  let t0 ← IO.monoNanosNow
  let (_, msgs) ← Elab.process f.body env opts (some f.path)
  let nanos := (← IO.monoNanosNow) - t0
  -- Reported and unreported logs can contain the same diagnostic twice.
  let mut all : Array Message := #[]
  for m in msgs.reported.toArray ++ msgs.unreported.toArray do
    if !all.any (sameDiag m) then all := all.push m
  let errors := all.filter isError
  let snippet ← match errors[0]? with
    | some m => do
        let text ← m.data.toString
        pure (snippetOf root m text)
    | none => pure ""
  let mut jsonMsgs : Array Json := #[]
  for m in (all.toList.take msgLimit).toArray do
    jsonMsgs := jsonMsgs.push (← messageJson m)
  return {
    file := f.path
    clean := errors.isEmpty
    errorCount := errors.size
    snippet := snippet
    nanos := nanos
    messages := jsonMsgs
  }

def vacuityJson (r : FileResult) : Json :=
  Json.mkObj [
    ("file", r.file),
    ("ok", r.clean),
    ("error_count", r.errorCount),
    ("snippet", r.snippet),
    ("wall_s", secondsJson r.nanos),
    ("messages", Json.arr r.messages),
  ]

def mutantJson (r : FileResult) : Json :=
  Json.mkObj [
    ("file", r.file),
    ("killed", !r.clean),
    ("error_count", r.errorCount),
    ("snippet", r.snippet),
    ("wall_s", secondsJson r.nanos),
    ("author", if isIndependent r.file then "independent" else "implementer"),
    ("messages", Json.arr r.messages),
  ]

def parseManifest (text : String) : Except String Manifest := do
  let j ← Json.parse text
  let ver ← j.getObjVal? "version" >>= Json.getNat?
  if ver != 1 then throw s!"unsupported manifest version: {ver}"
  let root : Option String := match j.getObjVal? "root" >>= Json.getStr? with
    | .ok r => some r
    | .error _ => none
  let vacuity ← j.getObjVal? "vacuity" >>= Json.getStr?
  let mutantsJson ← j.getObjVal? "mutants" >>= Json.getArr?
  let mut mutants : Array String := #[]
  for m in mutantsJson do
    mutants := mutants.push (← m.getStr?)
  let mut hb : Option Nat := none
  match j.getObjVal? "options" with
  | .ok o =>
      match o.getObjVal? "maxHeartbeats" >>= Json.getNat? with
      | .ok n => hb := some n
      | .error _ => pure ()
  | .error _ => pure ()
  return { version := ver, root := root, vacuity := vacuity, mutants := mutants, maxHeartbeats := hb }

def parseArgs (args : Array String) : Except String CliOptions := do
  let mut opts : CliOptions := {}
  let mut i := 0
  while i < args.size do
    match args[i]? with
    | some "--manifest" =>
        i := i + 1
        match args[i]? with
        | some p => opts := { opts with manifest := p }
        | none => throw "--manifest requires <path|->"
    | some "--max-heartbeats" =>
        i := i + 1
        match args[i]? with
        | some s =>
            let n ← match String.toNat? s with
              | some n => pure n
              | none => throw s!"invalid heartbeats: {s}"
            opts := { opts with maxHeartbeats := some n }
        | none => throw "--max-heartbeats requires <n>"
    | some a => throw s!"unknown argument: {a}"
    | none => pure ()
    i := i + 1
  return opts

def fatal (msg : String) : IO UInt32 := do
  IO.eprintln s!"rtllink-audit: {msg}"
  return 2

def runAudit (opts : CliOptions) : IO UInt32 := do
  try
    let manifestText ←
      if opts.manifest == "-" then IO.FS.Stream.readToEnd (← IO.getStdin)
      else IO.FS.readFile opts.manifest
    let manifest ← match parseManifest manifestText with
      | .ok m => pure m
      | .error e => return ← fatal s!"bad manifest: {e}"
    if manifest.mutants.isEmpty then
      return ← fatal "manifest has no mutants"

    let paths := #[manifest.vacuity] ++ manifest.mutants
    let mut prepared : Array PreparedFile := #[]
    for p in paths do
      try
        prepared := prepared.push (← prepareFile p)
      catch e =>
        return ← fatal s!"{e}"

    let imports := collectImports prepared
    -- A compiled executable does not initialise the olean search path itself;
    -- do it here so `findOLean` can see LEAN_PATH (set by `lake exe`) and the
    -- toolchain's own Init oleans.
    initSearchPath (← findSysroot)
    let t0 ← IO.monoNanosNow
    unsafe enableInitializersExecution
    let baseEnv ← importModules imports {} (leakEnv := true) (loadExts := true)
    -- `withImporting` resets the initializer flag on exit; the frontend needs
    -- it again while elaborating commands from the individual files.
    unsafe enableInitializersExecution
    let envNanos := (← IO.monoNanosNow) - t0

    let hb := match opts.maxHeartbeats with
      | some n => some n
      | none => manifest.maxHeartbeats
    let fileOpts := fileOptions hb
    let mut results : Array FileResult := #[]
    for f in prepared do
      results := results.push (← checkFile baseEnv fileOpts f manifest.root)

    let vac := results[0]!
    let muts := results.drop 1
    let killed := muts.foldl (fun n r => if r.clean then n else n + 1) 0
    let pass := vac.clean && killed == muts.size
    let report := Json.mkObj [
      ("version", 1),
      ("engine", "lean-single-process"),
      ("pass", pass),
      ("vacuity", vacuityJson vac),
      ("mutants", Json.arr (muts.map mutantJson)),
      ("mutants_total", muts.size),
      ("mutants_killed", killed),
      ("base_imports", Json.arr (imports.map (fun i => Json.str i.module.toString))),
      ("env_load_wall_s", secondsJson envNanos),
      ("total_wall_s", secondsJson (envNanos + results.foldl (fun n r => n + r.nanos) 0)),
    ]
    IO.println (Json.pretty report)
    return if pass then 0 else 1
  catch e =>
    return ← fatal (toString e)

end RTLLink.Audit.Main

def main (args : List String) : IO UInt32 := do
  if args.contains "--help" then
    IO.println (RTLLink.Audit.Main.usage)
    return 0
  if args.contains "--version" then
    IO.println "rtllink-audit 1.0 (Lean single-process backend)"
    return 0
  match RTLLink.Audit.Main.parseArgs args.toArray with
  | .error e => return ← RTLLink.Audit.Main.fatal e
  | .ok opts => return ← RTLLink.Audit.Main.runAudit opts
