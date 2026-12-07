"""Surgical ``design.toml`` rewrites (issue #6).

``tomllib`` is read-only and adding a TOML dumper dependency is out of scope,
so `rtllink synth` does not regenerate the file: it validates the whole file
with ``tomllib`` and then replaces only the requested key lines inside one
table.  Indentation, trailing comments and every other byte are preserved.
"""

from __future__ import annotations

import json
import re
try:
    import tomllib
except ModuleNotFoundError:  # Python < 3.11
    from . import _toml as tomllib

from .config import ConfigError

_HEADER = re.compile(r"^\[([^\]]+)\]\s*(?:#.*)?$")
_ENTRY = re.compile(r"^(\s*)([A-Za-z_][A-Za-z0-9_-]*)(\s*=\s*)(.*)$")


def _split_line(raw: str) -> tuple[str, str]:
    if raw.endswith("\r\n"):
        return raw[:-2], "\r\n"
    if raw.endswith("\n") or raw.endswith("\r"):
        return raw[:-1], raw[-1:]
    return raw, ""


def _comment_at(text: str) -> int:
    """Index of the first ``#`` outside a basic string, or -1."""
    quoted = False
    escaped = False
    for i, ch in enumerate(text):
        if escaped:
            escaped = False
        elif ch == "\\" and quoted:
            escaped = True
        elif ch == '"':
            quoted = not quoted
        elif ch == "#" and not quoted:
            return i
    return -1


def patch_values(text: str, table: str, values: dict[str, str]) -> str:
    """Return *text* with exactly the given keys in ``[table]`` replaced.

    Every key must occur exactly once in that table and every value must be a
    string (quoted through :func:`json.dumps`, which is a valid TOML basic
    string).  Invalid TOML, a missing/duplicated key or a duplicate table is
    a :class:`ConfigError`: nothing is written by the caller in that case.
    """
    try:
        tomllib.loads(text)
    except (UnicodeDecodeError, tomllib.TOMLDecodeError) as exc:
        raise ConfigError(f"invalid TOML: {exc}") from exc
    if not values:
        return text
    counts = {key: 0 for key in values}
    current: str | None = None
    result: list[str] = []
    for raw in text.splitlines(keepends=True):
        body, newline = _split_line(raw)
        header = _HEADER.match(body.strip())
        if header:
            current = header.group(1).strip()
            result.append(raw)
            continue
        if current != table:
            result.append(raw)
            continue
        entry = _ENTRY.match(body)
        if not entry or entry.group(2) not in values:
            result.append(raw)
            continue
        key = entry.group(2)
        counts[key] += 1
        value_and_comment = entry.group(4)
        at = _comment_at(value_and_comment)
        value_part = value_and_comment if at < 0 else value_and_comment[:at]
        comment = "" if at < 0 else value_and_comment[at:]
        trailing = re.search(r"[ \t]*$", value_part).group(0)
        result.append(
            entry.group(1) + key + entry.group(3)
            + json.dumps(values[key], ensure_ascii=False)
            + trailing + comment + newline
        )
    bad = [f"{key}({counts[key]})" for key in values if counts[key] != 1]
    if bad:
        raise ConfigError(
            f"[{table}] keys must occur exactly once, got: {', '.join(bad)}")
    patched = "".join(result)
    try:
        tomllib.loads(patched)
    except (UnicodeDecodeError, tomllib.TOMLDecodeError) as exc:
        raise ConfigError(f"invalid TOML after patch: {exc}") from exc
    return patched
