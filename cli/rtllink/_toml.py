"""Minimal TOML reader for ``design.toml`` (Python 3.9 fallback).

``tomllib`` is only available from Python 3.11.  To keep the in-tree
launcher dependency-free on older interpreters, this module implements the
small TOML subset used by rtllink designs:

* ``[table]`` headers (including dotted names),
* ``key = value`` with string / integer / boolean values,
* inline tables ``{ k = v, ... }`` and arrays ``["a", "b"]``,
* ``#`` comments outside strings.

It is intentionally not a general TOML implementation; unsupported syntax
raises :class:`TOMLDecodeError` instead of being guessed.
"""

from __future__ import annotations


class TOMLDecodeError(ValueError):
    """The input is outside the supported TOML subset."""


def _strip_comment(line: str) -> str:
    quoted = False
    escaped = False
    for i, ch in enumerate(line):
        if escaped:
            escaped = False
            continue
        if ch == "\\" and quoted:
            escaped = True
            continue
        if ch == '"':
            quoted = not quoted
        elif ch == "#" and not quoted:
            return line[:i]
    return line


def _split_top(text: str, separator: str = ",") -> list[str]:
    parts: list[str] = []
    depth = 0
    quoted = False
    escaped = False
    start = 0
    for i, ch in enumerate(text):
        if escaped:
            escaped = False
            continue
        if ch == "\\" and quoted:
            escaped = True
            continue
        if ch == '"':
            quoted = not quoted
        elif not quoted:
            if ch in "[{":
                depth += 1
            elif ch in "]}":
                depth -= 1
            elif ch == separator and depth == 0:
                parts.append(text[start:i].strip())
                start = i + 1
    parts.append(text[start:].strip())
    return [p for p in parts if p]


def _string(text: str) -> str:
    if len(text) < 2 or text[0] != '"' or text[-1] != '"':
        raise TOMLDecodeError(f"expected a quoted string, got {text!r}")
    body = text[1:-1]
    out: list[str] = []
    i = 0
    escapes = {"n": "\n", "t": "\t", "r": "\r", '"': '"', "\\": "\\"}
    while i < len(body):
        ch = body[i]
        if ch == "\\":
            i += 1
            if i >= len(body):
                raise TOMLDecodeError("dangling escape in string")
            out.append(escapes.get(body[i], body[i]))
        else:
            out.append(ch)
        i += 1
    return "".join(out)


def _value(text: str):
    text = text.strip()
    if not text:
        raise TOMLDecodeError("empty value")
    if text[0] == '"':
        return _string(text)
    if text[0] == "{" and text[-1] == "}":
        table = {}
        for item in _split_top(text[1:-1]):
            if "=" not in item:
                raise TOMLDecodeError(f"bad inline table entry {item!r}")
            key, val = item.split("=", 1)
            table[key.strip()] = _value(val)
        return table
    if text[0] == "[" and text[-1] == "]":
        return [_value(item) for item in _split_top(text[1:-1])]
    if text in ("true", "false"):
        return text == "true"
    try:
        return int(text.replace("_", ""), 0)
    except ValueError as exc:
        raise TOMLDecodeError(f"unsupported value {text!r}") from exc


def loads(text: str) -> dict:
    """Parse the supported TOML subset into nested dictionaries."""
    data: dict = {}
    current = data
    for lineno, raw in enumerate(text.splitlines(), 1):
        line = _strip_comment(raw).strip()
        if not line:
            continue
        if line.startswith("[") and line.endswith("]"):
            current = data
            for part in line[1:-1].strip().split("."):
                part = part.strip()
                if not part:
                    raise TOMLDecodeError(f"line {lineno}: empty table name")
                current = current.setdefault(part, {})
                if not isinstance(current, dict):
                    raise TOMLDecodeError(f"line {lineno}: table conflicts with a value")
            continue
        if "=" not in line:
            raise TOMLDecodeError(f"line {lineno}: expected 'key = value'")
        key, value = line.split("=", 1)
        key = key.strip()
        if not key:
            raise TOMLDecodeError(f"line {lineno}: empty key")
        current[key] = _value(value)
    return data
