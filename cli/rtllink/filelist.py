"""Parse simulator-style Verilog file lists into ``design.toml`` fields (issue #75).

A field's file list is a *source input*, not a command line: this module expands
``-f`` (nested) file lists, ``+incdir+...`` and ``+define+...`` into plain
``sources`` / ``include_dirs`` / ``defines`` so the existing Yosys drivers and
``signoff`` input pins keep working.  Relative paths are resolved against the
file list that mentions them and normalised back to design-relative POSIX
strings.  Malformed lists, missing files and recursion are refused with
:class:`FilelistError`; ``config.load_config`` maps that to ``ConfigError``
(CLI exit 2).
"""

from __future__ import annotations

import os
import re
from dataclasses import dataclass
from pathlib import Path
from typing import Iterable, Sequence

MAX_DEPTH = 16
_SOURCE_SUFFIXES = (".v", ".sv", ".vh", ".svh", ".vams")
# Switches that carry no path and are safe to ignore (a real field list often
# has simulator flags that have no Yosys equivalent).  A switch taking a value
# is consumed by the parser below instead of being listed here.
_IGNORED_SWITCHES = frozenset({
    "-sv", "-vams", "-norandincdir", "-libext+", "+libext+", "-t",
    "-Wno-fatal", "-l", "-o", "-m", "-s", "-top", "-P", "-L", "-ntb",
    "+acc", "+vcs+", "-timescale",
})


class FilelistError(ValueError):
    """Bad file list or a declared input that does not exist."""


def is_directive(text: str) -> bool:
    """True when a ``design.sources`` entry is a file list directive."""
    head = text.split(maxsplit=1)[0] if isinstance(text, str) and text.split() else ""
    return (head in ("-f", "-F", "-v", "-I", "-y")
            or head.startswith(("+incdir+", "+define+")))


@dataclass(frozen=True)
class Filelist:
    """Design-relative, de-duplicated expansion of one or more file lists."""

    sources: tuple[str, ...]
    include_dirs: tuple[str, ...]
    defines: dict[str, str]
    files: tuple[str, ...]
    ignored: tuple[str, ...]

    def projection(self) -> dict[str, object]:
        """Stable record for diagnostics / tests (no absolute paths)."""
        return {
            "sources": list(self.sources),
            "include_dirs": list(self.include_dirs),
            "defines": dict(self.defines),
            "files": list(self.files),
            "ignored": list(self.ignored),
        }


def _strip_comments(text: str) -> str:
    text = re.sub(r"/\*.*?\*/", " ", text, flags=re.S)
    text = re.sub(r"(?<!\S)//.*", " ", text)      # // after whitespace / EOL
    text = re.sub(r"(?m)^[ \t]*#.*$", " ", text)  # # filelist comments
    return text


def _tokens(text: str) -> list[str]:
    return _strip_comments(text).replace("\\\n", " ").split()


def _resolve(raw: str, base: Path) -> Path:
    path = Path(os.path.expandvars(raw))
    if not path.is_absolute():
        path = base / path
    return path.resolve()


def _relative(path: Path, design_dir: Path) -> str:
    """Design-relative POSIX path; ``..`` is kept when the input lives outside."""
    return Path(os.path.relpath(path, design_dir.resolve())).as_posix()


def _dedupe(items: Iterable[str]) -> tuple[str, ...]:
    return tuple(dict.fromkeys(item for item in items if item))


def _parse_file(path: Path, design_dir: Path, seen: tuple[Path, ...],
                sources: list[str], include_dirs: list[str],
                defines: dict[str, str], files: list[str],
                ignored: list[str]) -> None:
    if path in seen:
        chain = " -> ".join(str(p) for p in (*seen, path))
        raise FilelistError(f"filelist recursion: {chain}")
    if len(seen) >= MAX_DEPTH:
        raise FilelistError(f"filelist nesting exceeds {MAX_DEPTH}: {path}")
    try:
        text = path.read_text(encoding="utf-8", errors="replace")
    except OSError as exc:
        raise FilelistError(f"cannot read filelist {path}: {exc}") from exc
    files.append(_relative(path, design_dir))
    _collect(_tokens(text), path.parent, design_dir, seen + (path,),
             sources, include_dirs, defines, files, ignored)


def _collect(tokens: Sequence[str], base: Path, design_dir: Path,
             seen: tuple[Path, ...], sources: list[str],
             include_dirs: list[str], defines: dict[str, str],
             files: list[str], ignored: list[str]) -> None:
    index = 0
    while index < len(tokens):
        token = tokens[index]
        index += 1
        if token in ("-f", "-F"):
            if index >= len(tokens):
                raise FilelistError(f"filelist {token} has no argument")
            nested = tokens[index]
            index += 1
            _parse_file(_resolve(nested, base), design_dir, seen,
                        sources, include_dirs, defines, files, ignored)
        elif token.startswith("+incdir+"):
            for entry in token[len("+incdir+"):].split("+"):
                if entry:
                    include_dirs.append(_relative(_resolve(entry, base), design_dir))
        elif token.startswith("+define+"):
            for entry in token[len("+define+"):].split("+"):
                if not entry:
                    continue
                name, sep, value = entry.partition("=")
                if not name or not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", name):
                    raise FilelistError(f"invalid +define+ name {name!r}")
                defines[name] = value if sep else "1"
        elif token in ("-I", "-y"):
            if index >= len(tokens):
                raise FilelistError(f"filelist {token} has no argument")
            include_dirs.append(_relative(_resolve(tokens[index], base), design_dir))
            index += 1
        elif token == "-v":
            if index >= len(tokens):
                raise FilelistError("filelist -v has no argument")
            sources.append(_relative(_resolve(tokens[index], base), design_dir))
            index += 1
        elif token.startswith("-") or token.startswith("+"):
            if token not in _IGNORED_SWITCHES and not token.startswith("-Wno-"):
                ignored.append(token)
        elif token.lower().endswith(_SOURCE_SUFFIXES):
            sources.append(_relative(_resolve(token, base), design_dir))
        else:
            # A bare token is usually the value of a switch we do not model.
            ignored.append(token)


def expand(source_args: Iterable[str], design_dir: Path, *,
           filelists: Iterable[str] = ()) -> Filelist:
    """Expand ``filelists`` plus directive tokens found in ``source_args``.

    Only tokens that are actually file list directives are consumed; ordinary
    source paths from ``design.sources`` are returned unchanged so the caller
    can keep its own precedence and ordering rules.
    """
    base = Path(design_dir).resolve()
    sources: list[str] = []
    include_dirs: list[str] = []
    defines: dict[str, str] = {}
    files: list[str] = []
    ignored: list[str] = []

    for raw in filelists:
        if not isinstance(raw, str) or not raw.strip():
            raise FilelistError("design.filelist entries must be non-empty strings")
        _parse_file(_resolve(raw, base), base, (), sources, include_dirs,
                    defines, files, ignored)

    # Sources may carry `-f filelist.f` as-is; split a combined token too so
    # both `-f`, `filelist.f` and `-f filelist.f` work.  Plain source paths are
    # left for the caller (they are not new inputs and keep the old semantics:
    # no existence check at parse time).
    flat: list[str] = []
    for raw in source_args:
        if not isinstance(raw, str):
            raise FilelistError("design.sources entries must be strings")
        parts = raw.split(maxsplit=1)
        head = parts[0]
        if head in ("-f", "-F", "-v", "-I", "-y") \
                or head.startswith(("+incdir+", "+define+")):
            flat.extend(parts)
    _collect(flat, base, base, (), sources, include_dirs, defines, files, ignored)

    # Fail closed on declared file list inputs: a stale list must not silently
    # drop RTL from synthesis.
    for raw in sources:
        path = _resolve(raw, base)
        if not path.is_file():
            raise FilelistError(f"filelist source is not a file: {path}")
    for raw in include_dirs:
        path = _resolve(raw, base)
        if not path.is_dir():
            raise FilelistError(f"filelist include_dir is not a directory: {path}")

    return Filelist(sources=_dedupe(sources), include_dirs=_dedupe(include_dirs),
                    defines=defines, files=_dedupe(files), ignored=_dedupe(ignored))
