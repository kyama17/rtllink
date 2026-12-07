"""Per-process cache of pinned Yosys JSON images (issue #3 follow-up, §2).

``load()`` always reads the bytes and recomputes their SHA-256, so the SHA
pin stays exactly as strong as before; only the result of ``json.loads`` is
reused.  ``ImageBlob.json()`` is deliberately lazy: callers invoke it inside
their existing ``try`` blocks, so malformed input still becomes the same
``ConfigError`` / ``Refusal`` / ``crosscheck error:`` at the same exit code.

The cached payload is a read-only contract: image classes only reference it.
If a consumer ever needs to mutate the parsed JSON, it must deep-copy at
that boundary first.  The cache is private to one CLI process; workers get
only path strings and start from their own (empty) cache.
"""

from __future__ import annotations

import hashlib
import json
import threading
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

_MAX_ENTRIES = 8
_LOCK = threading.Lock()
_CACHE: dict[Path, "ImageBlob"] = {}


@dataclass(eq=False)
class ImageBlob:
    """Raw bytes plus their digest, with a lazily parsed JSON payload."""

    path: Path
    raw: bytes
    sha256: str
    _payload: Any = None
    _parsed: bool = field(default=False, repr=False, compare=False)

    def json(self) -> Any:
        """Parse once per blob; exceptions propagate to the caller's handler."""
        with _LOCK:
            if not self._parsed:
                try:
                    self._payload = json.loads(self.raw.decode("utf-8"))
                except Exception:
                    # Never let a broken byte sequence linger in the cache.
                    if _CACHE.get(self.path) is self:
                        del _CACHE[self.path]
                    raise
                self._parsed = True
            return self._payload


def load(path: str | Path) -> ImageBlob:
    """Read and digest ``path``, returning a blob with a reusable payload.

    ``OSError`` from the read is intentionally not wrapped: each caller keeps
    its own error wording and exit code.
    """
    key = Path(path).resolve()
    raw = key.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    with _LOCK:
        blob = _CACHE.get(key)
        if blob is None or blob.sha256 != digest:
            blob = ImageBlob(key, raw, digest)
            _CACHE[key] = blob
            while len(_CACHE) > _MAX_ENTRIES:
                _CACHE.pop(next(iter(_CACHE)))
    return blob


def clear() -> None:
    """Drop every entry (unittest isolation / explicit re-read boundary)."""
    with _LOCK:
        _CACHE.clear()
