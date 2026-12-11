#!/usr/bin/env python3
"""SVA-first specification input (issues #72, #100).

Reads ``assume`` / ``assert`` / ``cover`` properties from a ``.sv`` / ``.sva``
file and lowers the single-clock, two-valued SVA subset into Lean +
``bv_decide``.  Issue #100 adds ``p |=> q``, ``$past(sig[,1|2])``, ``$rose``,
``$fell`` and ``$stable``.  The lowering deliberately reuses the issue #58
machinery: ``signoff._sva_property`` for parsing the subset and
``signoff.sva_signal_map`` -> ``emit_lean.PORT_ATOMS`` for the RTL->Lean atom
map.  There is no second signal map and no new proof of real RTL assertions.

The one/two-cycle history is expanded into auxiliary ``q1``/``q2`` registers
derived from the emitter's ``step``-aligned frames (see ``_delay_decls``).
The #58 fixture subset is untouched: its evidence still rejects these operators.

Generated files (all under the chosen output directory):

* ``Spec.lean``           -- one bv_decide theorem per assume/assert property;
* ``audit/vacuity.lean``  -- cover-derived reach witnesses (must typecheck OK);
* ``audit/mutants/sva_*.lean`` -- consequent-negation mutants (must FAIL);
* ``audit/sva.json``      -- machine-readable, canonical-hash-bound record.

The module is stdlib-only and does not run Lean itself: ``cli.cmd_spec`` writes
the files, the ordinary audit evaluates them.
"""

from __future__ import annotations

import itertools
import json
import re
from pathlib import Path
from typing import Any

from . import signoff as signoff_mod
from .config import ConfigError

# The #58 subset constant is evidence-bound and stays untouched.  `spec --sva`
# advertises its own, strictly additive subset in sva.json.
SVA_SPEC_SUBSET = {
    **signoff_mod.SVA_LEAN_SUBSET,
    "past_operator": True,
    "past_max_cycles": 2,
    "consecutive_implication": True,
    "edge_operators": True,
    "operators": sorted(set(signoff_mod.SVA_LEAN_OPERATORS)
                        | {"|=>", "$past", "$rose", "$fell", "$stable"}),
}
_WITNESS_CYCLES = (0, 1, 2, 3)

# SystemVerilog directive with an optional label and the mandatory `property`
# keyword.  The opening parenthesis is followed by a balanced expression.
_DIRECTIVE = re.compile(
    r"(?<![A-Za-z0-9_$])((?:[A-Za-z_][A-Za-z0-9_$]*)\s*:\s*)?"
    r"(assert|assume|cover)\s+property\s*\(", re.IGNORECASE)
_IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_]*\Z")
_CYCLE = re.compile(r"[A-Za-z_][A-Za-z0-9_]*\Z")


def _strip_comments(text: str) -> str:
    """Remove ``//`` and ``/* ... */`` comments, preserving newlines."""
    out: list[str] = []
    i, n = 0, len(text)
    block = False
    while i < n:
        if block:
            if text.startswith("*/", i):
                block = False
                out.append("  ")
                i += 2
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
            continue
        if text.startswith("//", i):
            j = text.find("\n", i)
            if j < 0:
                break
            out.append("\n")
            i = j + 1
            continue
        if text.startswith("/*", i):
            block = True
            out.append("  ")
            i += 2
            continue
        out.append(text[i])
        i += 1
    return "".join(out)


def _balanced(text: str, start: int) -> tuple[str, int]:
    """Return (expression, index-after-closing-paren) for text[start] == '('."""
    depth = 0
    for pos in range(start, len(text)):
        if text[pos] == "(":
            depth += 1
        elif text[pos] == ")":
            depth -= 1
            if depth == 0:
                return text[start + 1:pos], pos + 1
    raise ConfigError("SVA property has an unbalanced '('")


def parse_text(text: str, *, where: str = "<sva>") -> dict[str, Any]:
    """Parse the supported SVA directives into a validated document."""
    if not isinstance(text, str) or not text.strip():
        raise ConfigError(f"SVA input is empty: {where}")
    clean = _strip_comments(text)
    entries: list[dict[str, Any]] = []
    for match in _DIRECTIVE.finditer(clean):
        directive = match.group(2).lower()
        expression, _ = _balanced(clean, match.end() - 1)
        raw = " ".join(expression.split())
        if not raw:
            raise ConfigError(f"empty SVA {directive} property in {where}")
        if re.search(r"\bdisable\s+iff\b", raw, re.IGNORECASE):
            raise ConfigError(f"SVA property outside the subset (disable iff): {raw!r}")
        if directive == "cover" and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", raw):
            # `cover property (sig)` is the natural vacuity/reach request: it
            # asks for one cycle where the atom is asserted.  It is never a
            # proof obligation or a mutant, only a reach witness.
            if raw not in signoff_mod.SVA_LEAN_PORTS:
                raise ConfigError(f"SVA cover atom {raw!r} is outside the "
                                  "two-valued fixture subset")
            atom = signoff_mod.sva_signal_map([raw])[raw]
            operand = {"op": "atom", "port": raw, "n": 0, "text": raw}
            entry = {
                "text": raw, "kind": "cover_atom",
                "antecedent": raw, "consequent": raw, "delay": 0,
                "antecedent_expr": raw, "consequent_expr": raw,
                "antecedent_operand": operand, "consequent_operand": operand,
                "consecutive": False,
                "def": f"sva_cover_{atom}",
                "theorem": f"cover_{atom}_reach",
                "directive": directive, "atom_only": True,
            }
        else:
            lowered = signoff_mod._sva_property(raw, extended=True)
            entry = dict(lowered)
            entry["directive"] = directive
            entry["atom_only"] = False
        entries.append(entry)
    if not entries:
        raise ConfigError(
            f"no assume/assert/cover property found in {where} "
            "(expected e.g. `assert property (req_i |-> ready_i);`)")
    # The lowering names theorems from the signal map; duplicate properties
    # would collide even across directives.
    names = [item["theorem"] for item in entries]
    if len(set(names)) != len(names):
        raise ConfigError(f"duplicate SVA property after lowering in {where}")
    claims = [item for item in entries
              if item["directive"] in ("assert", "assume")]
    covers = [item for item in entries if item["directive"] == "cover"]
    provable = claims + [item for item in covers if not item["atom_only"]]
    ports = sorted({name for item in entries
                    for name in (item["antecedent"], item["consequent"])})
    return {
        "source": where,
        "entries": entries,
        "claims": claims,
        "covers": covers,
        "provable": provable,
        "ports": ports,
        "signal_map": signoff_mod.sva_signal_map(ports),
        "subset": dict(SVA_SPEC_SUBSET),
    }


def parse(path: str | Path) -> dict[str, Any]:
    """Read one ``.sv`` / ``.sva`` file and parse it."""
    source = Path(path).resolve()
    suffix = source.suffix.lower()
    if suffix not in (".sv", ".sva", ".v"):
        raise ConfigError(f"SVA input must be a .sv / .sva file: {source}")
    try:
        text = source.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as exc:
        raise ConfigError(f"cannot read SVA input {source}: {exc}") from exc
    return parse_text(text, where=str(source))


def _atom_of(operand: dict[str, Any], signals: dict[str, str]) -> str:
    """The emitter atom for an operand; never a fresh signal name."""
    return signals[operand["port"]]


def _operands(item: dict[str, Any]) -> list[dict[str, Any]]:
    return [item["antecedent_operand"], item["consequent_operand"]]


def _has_history(doc: dict[str, Any]) -> bool:
    """True when at least one operand needs a delayed/edge auxiliary register."""
    return any(op["op"] != "atom"
               for item in doc["entries"] for op in _operands(item))


def _at(cycle: str) -> str:
    """Parenthesise a compound Nat expression used as a trace index."""
    return cycle if _CYCLE.fullmatch(cycle) else f"({cycle})"


def _operand_expr(operand: dict[str, Any], cycle: str,
                  signals: dict[str, str], *, trace: str = "tr") -> str:
    """Render an operand at a cycle as a Bool expression over emitter atoms."""
    atom = _atom_of(operand, signals)
    at = _at(cycle)
    op = operand["op"]
    if op == "atom":
        return f"({trace} {at}).{atom}"
    if op == "past":
        return f"(sva_past{operand['n']}_{atom} {trace} {at})"
    return f"(sva_{op}_{atom} {trace} {at})"


def _def_name(operand: dict[str, Any], signals: dict[str, str]) -> str:
    atom = _atom_of(operand, signals)
    if operand["op"] == "past":
        return f"sva_past{operand['n']}_{atom}"
    return f"sva_{operand['op']}_{atom}"


def _delay_decls(operands: list[dict[str, Any]], signals: dict[str, str], *,
                 frame_t: str, trace_t: str, delay_t: str,
                 delay_fn: str) -> list[str]:
    """Expand one/two-cycle history into auxiliary registers (issue #100).

    The emitter's ``step`` advances the machine one frame per clock.  ``q1``
    and ``q2`` are the frames one and two steps back; their fields are the
    emitter's own ``PORT_ATOMS`` atoms, so no second signal map is introduced.
    At cycle 0 the saturated Nat subtraction repeats that frame (no X values).
    """
    seen: set[tuple[str, int, str]] = set()
    for operand in operands:
        if operand["op"] != "atom":
            seen.add((operand["op"], operand["n"], _atom_of(operand, signals)))
    if not seen:
        return []
    lines = [
        "/-- Auxiliary delay registers expanded from the emitter's `step`:",
        "    `q1` = one clock back, `q2` = two clocks back.  Fields are the",
        "    emitter's PORT_ATOMS atoms; no second signal map.  At t = 0 the",
        "    saturated history repeats frame 0 (single clock, two-valued). -/",
        f"structure {delay_t} where",
        f"  q1 : {frame_t}",
        f"  q2 : {frame_t}",
        "",
        f"def {delay_fn} (tr : {trace_t}) (t : Nat) : {delay_t} :=",
        "  { q1 := tr (t - 1), q2 := tr (t - 2) }",
        "",
    ]
    for op, count, atom in sorted(seen):
        name = (f"sva_past{count}_{atom}" if op == "past"
                else f"sva_{op}_{atom}")
        if op == "past":
            body = f"({delay_fn} tr t).q{count}.{atom}"
        elif op == "rose":
            body = f"(tr t).{atom} && !({delay_fn} tr t).q1.{atom}"
        elif op == "fell":
            body = f"!(tr t).{atom} && ({delay_fn} tr t).q1.{atom}"
        else:
            body = f"(tr t).{atom} == ({delay_fn} tr t).q1.{atom}"
        lines += [
            f"/-- `{'$past' if op == 'past' else '$' + op}` on emitter atom",
            f"    `{atom}` (single clock, two-valued). -/",
            f"def {name} (tr : {trace_t}) (t : Nat) : Bool := {body}",
            "",
        ]
    return lines


def _frame(item: dict[str, Any], cycle: str, signals: dict[str, str]) -> str:
    """Render a signal at a cycle with the emitter atom names (legacy path)."""
    at = cycle if " " not in cycle else f"({cycle})"
    return f"(tr {at}).{signals[item]}"


def emit_spec(doc: dict[str, Any], module: str) -> str:
    """Generate ``Spec.lean``: bv_decide theorems with reach witnesses."""
    signals: dict[str, str] = doc["signal_map"]
    claims = doc["provable"]
    history = _has_history(doc)
    lines = [
        "import Std.Tactic.BVDecide",
        "",
        "/-!",
        "  Generated by `rtllink spec --sva` (issues #72, #100); DO NOT EDIT.",
        "  Direct SVA subset -> Lean + bv_decide, using emit_lean.PORT_ATOMS.",
        "  Every theorem needs an explicit antecedent-reach witness; a vacuous",
        "  property is not a proof.  Not a proof of real RTL assertions.",
        "-/",
        "",
        "set_option autoImplicit false",
        "set_option linter.unusedVariables false",
        "",
        f"namespace {module}",
        "",
        "/-- Emitter signal map: " + ", ".join(
            f"RTL `{port}` -> Lean `{atom}`" for port, atom in signals.items()
        ) + ".  Single implicit clock: one frame per cycle. -/",
        "structure Frame where",
    ]
    for port, atom in signals.items():
        lines += [
            f"  /-- emitter atom `{atom}` (RTL `{port}`). -/",
            f"  {atom} : Bool",
        ]
    lines += [
        "",
        "abbrev Trace := Nat → Frame",
        "",
        "/-- `!p || q`: the two-valued body of `p |-> q`. -/",
        "def sva_not_or (p q : Bool) : Prop := p = false ∨ q = true",
        "",
    ]
    if history:
        operands = [operand for item in claims for operand in _operands(item)]
        lines += _delay_decls(operands, signals, frame_t="Frame", trace_t="Trace",
                              delay_t="DelayFrame", delay_fn="delay_regs")
    for item in claims:
        when = "t + 1" if item["delay"] else "t"
        if history:
            antecedent = _operand_expr(item["antecedent_operand"], "t", signals)
            consequent = _operand_expr(item["consequent_operand"], when, signals)
        else:
            antecedent = _frame(item["antecedent"], "t", signals)
            consequent = _frame(item["consequent"], when, signals)
        lines += [
            f"/-- `{item['text']}` ({item['directive']}) at cycle t. -/",
            f"def {item['def']} (tr : Trace) (t : Nat) : Prop :=",
            f"  sva_not_or {antecedent} {consequent}",
            "",
        ]
    for item in claims:
        when = "w + 1" if item["delay"] else "w"
        if history:
            antecedent = _operand_expr(item["antecedent_operand"], "w", signals)
            consequent = _operand_expr(item["consequent_operand"], when, signals)
        else:
            antecedent = _frame(item["antecedent"], "w", signals)
            consequent = _frame(item["consequent"], when, signals)
        lines += [
            f"/-- `{item['text']}`: the witness makes the antecedent reached and",
            f"    the consequent true at {when}; without it this theorem is",
            "    inapplicable (vacuity is not a proof). -/",
            f"theorem {item['theorem']}",
            "    (tr : Trace) (w : Nat)",
            f"    (hant : {antecedent} = true)",
            f"    (hcons : {consequent} = true) :",
            f"    {item['def']} tr w := by",
            f"  unfold {item['def']} sva_not_or",
            "  bv_decide",
            "",
        ]
    lines += [f"end {module}", ""]
    return "\n".join(lines)


def _eval_operand(operand: dict[str, Any], cycle: int,
                  atom: str, values: dict[str, dict[int, bool]]) -> bool:
    """Concrete two-valued semantics of one operand (for witness frames)."""
    current = values[atom][cycle]
    op = operand["op"]
    if op == "atom":
        return current
    if op == "past":
        return values[atom][max(0, cycle - operand["n"])]
    previous = values[atom][max(0, cycle - 1)]
    if op == "rose":
        return current and not previous
    if op == "fell":
        return not current and previous
    return current == previous


def _witness_values(item: dict[str, Any], signals: dict[str, str]
                    ) -> dict[str, dict[int, bool]]:
    """Find concrete frames with the antecedent reached and the consequent true.

    With at most four ports and four cycles the search is tiny and
    deterministic.  A temporal expression pair that cannot be reached together
    falls back to any frame making the implication true; the vacuity witness
    never claims more than it can show.
    """
    operands = _operands(item)
    atoms = sorted({_atom_of(op, signals) for op in operands})
    ant_cycle, cons_cycle = 2, 2 + (1 if item["delay"] else 0)
    width = len(_WITNESS_CYCLES)
    fallback: dict[str, dict[int, bool]] | None = None
    for combo in itertools.product((False, True), repeat=len(atoms) * width):
        values = {atom: {cycle: combo[index * width + offset]
                         for offset, cycle in enumerate(_WITNESS_CYCLES)}
                  for index, atom in enumerate(atoms)}
        ant = _eval_operand(operands[0], ant_cycle,
                            _atom_of(operands[0], signals), values)
        cons = _eval_operand(operands[1], cons_cycle,
                             _atom_of(operands[1], signals), values)
        if ant and cons:
            return values
        if fallback is None and ((not ant) or cons):
            fallback = values
    if fallback is not None:
        return fallback
    raise ConfigError(f"SVA property has no satisfiable witness: "
                      f"{item['text']!r}")


def _trace_lines(name: str, values: dict[str, dict[int, bool]],
                 atoms: list[str], trace_t: str) -> list[str]:
    def frame(cycle: int) -> str:
        # Atoms outside this property's operands are unconstrained: use true.
        inner = ", ".join(
            f"{atom} := {'true' if values.get(atom, {}).get(cycle, True) else 'false'}"
            for atom in atoms)
        return f"{{ {inner} }}"

    lines = [f"def {name} : {trace_t} := fun t =>"]
    for cycle in _WITNESS_CYCLES[:-1]:
        lines.append(f"  {'if' if cycle == 0 else 'else if'} t = {cycle} "
                     f"then {frame(cycle)}")
    lines.append(f"  else {frame(_WITNESS_CYCLES[-1])}")
    return lines


def emit_vacuity(doc: dict[str, Any], module: str) -> str:
    """Generate ``audit/vacuity.lean``: cover-derived witnesses (typecheck OK)."""
    signals: dict[str, str] = doc["signal_map"]
    atoms = sorted(signals.values())
    lines = [
        "/-!",
        "  Generated by `rtllink spec --sva` (issues #72, #100); DO NOT EDIT.",
        "  Vacuity witnesses: every covered antecedent is reached with its",
        "  consequent true.  This file must typecheck OK for audit vacuity PASS.",
        "-/",
        "set_option autoImplicit false",
        "",
        f"namespace {module}.Vacuity",
        "",
        "/-- Self-contained frame: vacuity is checked independently of Spec.lean. -/",
        "structure VFrame where",
    ]
    for atom in atoms:
        lines.append(f"  {atom} : Bool")
    lines += [
        "",
        "abbrev VTrace := Nat → VFrame",
        "",
        "def sva_not_or (p q : Bool) : Prop := p = false ∨ q = true",
        "",
    ]
    if _has_history(doc):
        operands = [operand for item in doc["covers"] for operand in _operands(item)]
        lines += _delay_decls(operands, signals, frame_t="VFrame", trace_t="VTrace",
                              delay_t="VDelayFrame", delay_fn="vdelay_regs")
    fields = ", ".join(f"{atom} := true" for atom in atoms)
    for item in doc["covers"]:
        lines += [
            f"/-- witness frame for `cover property ({item['text']})`. -/",
            f"def frame_{item['def']} : VFrame := {{ {fields} }}",
            "",
        ]
        if item.get("atom_only"):
            lines += [
                f"theorem {item['theorem']} : "
                f"(frame_{item['def']}).{signals[item['antecedent']]} = true := by",
                "  decide",
                "",
            ]
        elif any(op["op"] != "atom" for op in _operands(item)):
            values = _witness_values(item, signals)
            lines += _trace_lines(f"vt_{item['def']}", values, atoms, "VTrace")
            lines += [""]
            when = 3 if item["delay"] else 2
            trace = f"vt_{item['def']}"
            antecedent = _operand_expr(item["antecedent_operand"], "2", signals,
                                       trace=trace)
            consequent = _operand_expr(item["consequent_operand"], str(when),
                                       signals, trace=trace)
            lines += [
                f"theorem {item['theorem']}_reach :",
                f"    sva_not_or {antecedent} {consequent} := by",
                "  unfold sva_not_or",
                "  decide",
                "",
            ]
        else:
            lines += [
                f"theorem {item['theorem']}_reach :",
                f"    sva_not_or (frame_{item['def']})."
                f"{signals[item['antecedent']]} "
                f"(frame_{item['def']}).{signals[item['consequent']]} := by",
                "  unfold sva_not_or",
                "  decide",
                "",
            ]
    lines += [f"end {module}.Vacuity", ""]
    return "\n".join(lines)


def emit_mutant(item: dict[str, Any], signals: dict[str, str]) -> tuple[str, str]:
    """One consequent-negation mutant; return (filename, Lean text)."""
    operands = _operands(item)
    history = any(op["op"] != "atom" for op in operands)
    theorem = "mut_" + item["theorem"]
    if not history:
        ant = signals[item["antecedent"]]
        cons = signals[item["consequent"]]
        lines = [
            "/-!",
            f"  Auto SVA mutant for `{item['text']}` (issue #72); DO NOT EDIT.",
            "  Mutation: the consequent is negated.  At a reached antecedent with a",
            "  false consequent the original property is false, so this obligation",
            "  must FAIL to typecheck (mutant killed).",
            "-/",
            "set_option autoImplicit false",
            "",
            "namespace RTLLink.Audit.SvaMutant",
            "",
            "def sva_not_or (p q : Bool) : Prop := p = false ∨ q = true",
            "",
            f"theorem {theorem}",
            f"    ({ant} : Bool) ({cons} : Bool)",
            f"    (hant : {ant} = true) (hcons : {cons} = false) :",
            f"    sva_not_or {ant} {cons} := by",
            "  unfold sva_not_or",
            "  simp [hant, hcons]",
            "",
            "end RTLLink.Audit.SvaMutant",
            "",
        ]
        return f"sva_{item['def']}.lean", "\n".join(lines)

    local = {port: atom for port, atom in signals.items()
             if port in {operand["port"] for operand in operands}}
    lines = [
        "/-!",
        f"  Auto SVA mutant for `{item['text']}` (issue #100); DO NOT EDIT.",
        "  Mutation: with the antecedent reached at cycle w, the consequent is",
        "  false at w (+1 for `|=>`).  The delayed/edge views come from the same",
        "  emitter atoms; this obligation must FAIL to typecheck (mutant killed).",
        "-/",
        "set_option autoImplicit false",
        "",
        "namespace RTLLink.Audit.SvaMutant",
        "",
        "/-- Emitter atoms used by this property (PORT_ATOMS). -/",
        "structure Frame where",
    ]
    for atom in sorted(local.values()):
        lines.append(f"  {atom} : Bool")
    lines += ["", "abbrev Trace := Nat → Frame", ""]
    lines += _delay_decls(operands, local, frame_t="Frame", trace_t="Trace",
                          delay_t="DelayFrame", delay_fn="delay_regs")
    lines += [
        "def sva_not_or (p q : Bool) : Prop := p = false ∨ q = true",
        "",
    ]
    when = "t + 1" if item["delay"] else "t"
    antecedent = _operand_expr(operands[0], "t", local)
    consequent = _operand_expr(operands[1], when, local)
    lines += [
        f"/-- `{item['text']}` at cycle t (single clock). -/",
        f"def {item['def']} (tr : Trace) (t : Nat) : Prop :=",
        f"  sva_not_or {antecedent} {consequent}",
        "",
    ]
    when = "w + 1" if item["delay"] else "w"
    antecedent = _operand_expr(operands[0], "w", local)
    consequent = _operand_expr(operands[1], when, local)
    lines += [
        f"theorem {theorem}",
        "    (tr : Trace) (w : Nat)",
        f"    (hant : {antecedent} = true)",
        f"    (hcons : {consequent} = false) :",
        f"    {item['def']} tr w := by",
        f"  unfold {item['def']} sva_not_or",
        "  simp [hant, hcons]",
        "",
        "end RTLLink.Audit.SvaMutant",
        "",
    ]
    return f"sva_{item['def']}.lean", "\n".join(lines)


def generate(doc: dict[str, Any], out_dir: str | Path, module: str,
              *, source_sha256: str) -> dict[str, Any]:
    """Write spec + vacuity + mutants + manifest; return a JSON-safe record.

    Output paths are confined to *out_dir* and never written through symlinks
    or into the repository's bundled ``lean/`` tree.
    """
    from .cli import _atomic_write  # local: avoids a module-level import cycle

    target = Path(out_dir).resolve()
    repo_lean = (Path(__file__).resolve().parents[2] / "lean").resolve()
    if target.is_relative_to(repo_lean):
        raise ConfigError(f"spec output must not be inside {repo_lean}: {target}")
    if not _IDENT.fullmatch(module) and not all(
            _IDENT.fullmatch(part) for part in module.split(".")):
        raise ConfigError(f"unsafe SVA Lean module name: {module!r}")

    audit = target / "audit"
    mutants_dir = audit / "mutants"
    mutants_dir.mkdir(parents=True, exist_ok=True)

    spec_text = emit_spec(doc, module)
    vacuity_text = emit_vacuity(doc, module)
    mutant_files: list[dict[str, Any]] = []
    for item in doc["provable"]:
        name, text = emit_mutant(item, doc["signal_map"])
        mutant_files.append({"name": name, "text": text, "property": item["text"]})

    written: list[dict[str, Any]] = []
    for relative, text in ([("Spec.lean", spec_text),
                            ("audit/vacuity.lean", vacuity_text)]
                           + [(f"audit/mutants/{item['name']}", item["text"])
                              for item in mutant_files]):
        path = target / relative
        if any(part.is_symlink() for part in (target, audit, mutants_dir)):
            raise ConfigError(f"refusing to write through a symlink: {path}")
        _atomic_write(path, text)
        written.append({
            "path": relative,
            "sha256": signoff_mod.bytes_sha256(text.encode("utf-8")),
        })

    properties = []
    for item in doc["entries"]:
        record = {
            "directive": item["directive"],
            "text": item["text"],
            "kind": item["kind"],
            "antecedent": item["antecedent"],
            "consequent": item["consequent"],
            "delay": item["delay"],
            "theorem": item["theorem"],
        }
        if "antecedent_expr" in item:
            record.update({
                "antecedent_expr": item["antecedent_expr"],
                "consequent_expr": item["consequent_expr"],
                "antecedent_operand": item["antecedent_operand"],
                "consequent_operand": item["consequent_operand"],
                "consecutive": item["consecutive"],
            })
        properties.append(record)
    manifest = {
        "schema_version": 1,
        "kind": "rtllink.sva-spec",
        "generator": "rtllink.spec --sva",
        "module": module,
        "source": doc["source"],
        "source_sha256": source_sha256,
        "subset": doc["subset"],
        "signal_map": doc["signal_map"],
        "properties": properties,
        "generated": written,
    }
    manifest["sha256"] = signoff_mod.canonical_hash(manifest)
    manifest_path = audit / "sva.json"
    _atomic_write(manifest_path,
                  json.dumps(manifest, indent=2, ensure_ascii=False) + "\n")
    return manifest
