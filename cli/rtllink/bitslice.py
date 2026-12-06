#!/usr/bin/env python3
"""Bit-sliced evaluation of 2-state pattern sets (stdlib only, issue #3).

A set of ``P`` patterns is represented as *slices*: one Python int per signal
bit whose bit ``j`` is that signal's value in pattern ``j``.  ``ONES`` is
``(1 << P) - 1``; a one-bit signal is a slice, a multi-bit signal is a
little-endian ``list`` of slices.  A whole chunk of patterns is therefore
evaluated with a handful of big-int operations instead of a Python loop per
pattern per cell.

All helpers here are generic; they deliberately know nothing about Yosys, the
arbiters or the crosscheck.  In particular ``word_shift`` shifts a word
*inside each lane* by rearranging the slice list -- shifting the slice ints
themselves would shift *patterns*, which is a different operation.
"""

from __future__ import annotations

from typing import Iterable, Iterator, Sequence, TypeVar

CHUNK = 4096

_T = TypeVar("_T")


def ones(count: int) -> int:
    """All-ones mask for ``count`` pattern lanes."""
    return (1 << count) - 1


def constant(value: int, allbits: int) -> int:
    """A 0/1 literal turned into a slice (never ``~a``, which is infinite)."""
    return allbits if value else 0


def pack(values: Sequence[int], width: int, count: int | None = None) -> list[int]:
    """Transpose ``count`` little-endian words into one slice per bit.

    The byte buffers let ``int.from_bytes`` build each slice in C; there is
    exactly one Python loop over the patterns, and the inner loop only walks
    the (small) signal width.
    """
    if count is None:
        count = len(values)
    nbytes = (count + 7) // 8
    bufs = [bytearray(nbytes) for _ in range(width)]
    for j, value in enumerate(values):
        byte = j >> 3
        flag = 1 << (j & 7)
        for i in range(width):
            if (value >> i) & 1:
                bufs[i][byte] |= flag
    allbits = ones(count)
    return [int.from_bytes(buf, "little") & allbits for buf in bufs]


def unpack(bits: Sequence[int], count: int) -> list[int]:
    """Inverse of :func:`pack` (used for failure labels and tests)."""
    return [sum(((b >> j) & 1) << i for i, b in enumerate(bits))
            for j in range(count)]


def and_(a: int, b: int) -> int:
    return a & b


def or_(a: int, b: int) -> int:
    return a | b


def xor(a: int, b: int) -> int:
    return a ^ b


def not_(a: int, allbits: int) -> int:
    return a ^ allbits


def mux(s: int, a: int, b: int, allbits: int) -> int:
    """Lane-wise ``s ? b : a``."""
    return (s & b) | ((s ^ allbits) & a)


def reduce_or(bits: Iterable[int]) -> int:
    result = 0
    for b in bits:
        result |= b
    return result


def logic_not(bits: Iterable[int], allbits: int) -> int:
    return allbits ^ reduce_or(bits)


def logic_and(a: int, b: int) -> int:
    return a & b


def word_shift(bits: Sequence[int], amount: int, width: int | None = None) -> list[int]:
    """Shift the n-bit word in *each* lane left by ``amount`` bits.

    Zero bits shift in from the low end; bits shifted out of the word are
    dropped.  This rearranges slices -- it never shifts the slice ints.
    """
    if amount < 0:
        raise ValueError("negative word shift")
    if width is None:
        width = len(bits)
    return ([0] * amount + list(bits))[:width]


def popcount(value: int) -> int:
    """Number of set lanes (kept compatible with Python 3.9)."""
    return bin(value).count("1")


def chunks(items: Sequence[_T], size: int = CHUNK) -> Iterator[Sequence[_T]]:
    for start in range(0, len(items), size):
        yield items[start:start + size]
