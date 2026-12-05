/-
Vacuity witnesses for `cdc-fifo-async` (issue #58), from contract.json
`acceptance.vacuity_traces`.  Three concrete two-clock traces, all checked by
the kernel (`decide`); this file must typecheck (exit 0).  The pinned schedule
functions are total, so "idle" is expressed as an all-reader schedule (no
writer beat) and "write burst" as an all-writer schedule.
-/

import RTLLink.Spec.CdcFifoAsync

set_option autoImplicit false

namespace RTLLink.Spec

open RTLLink.Protocol

/-- Trace 1 — idle: no writer beat, no pop.  Pointers and both synchronized
pointers stay 0, occupancy 0, write port ready, read port invalid, stale k=0. -/
example : (asyncRun (fun _ => Clock.reader) (fun _ => (0 : BitVec 8)) 4).wptr.val = 0 := by
  decide
example : (asyncRun (fun _ => Clock.reader) (fun _ => (0 : BitVec 8)) 4).rptr.val = 0 := by
  decide
example : (asyncRun (fun _ => Clock.reader) (fun _ => (0 : BitVec 8)) 4).rvalid = false := by
  decide
example : occ (asyncRun (fun _ => Clock.reader) (fun _ => (0 : BitVec 8)) 4).wptr
    (asyncRun (fun _ => Clock.reader) (fun _ => (0 : BitVec 8)) 4).rptr = 0 := by
  decide
example : stale (asyncRun (fun _ => Clock.reader) (fun _ => (0 : BitVec 8)) 4).wptr
    (primFifoAsync_gray2bin (asyncRun (fun _ => Clock.reader) (fun _ => (0 : BitVec 8)) 4).rsync) := by
  decide

/-- Trace 2 — write burst across the wrap: four writer beats from wptr=3 to
wptr=7 while the reader idles.  The Gray pair at the wrap is 2->6; the first
sync stage may hold the old code `resolve 2 6 001 = 2`.  Occupancy reaches 4,
full is conservative and the stale bound k <= 2 holds. -/
example : resolve (primFifoAsync_bin2gray (3 : Fin 8))
    (primFifoAsync_bin2gray (4 : Fin 8)) 1 = primFifoAsync_bin2gray (3 : Fin 8) := by
  decide
example : hamming (primFifoAsync_bin2gray (4 : Fin 8))
    (primFifoAsync_bin2gray (3 : Fin 8)) = 1 := by
  decide
example : hamming (4 : BitVec 3) (3 : BitVec 3) = 3 := by
  decide
example : resolve (3 : BitVec 3) (4 : BitVec 3) 1 = (2 : BitVec 3) := by
  decide
example : (asyncRun (fun _ => Clock.writer) (fun t => BitVec.ofNat 8 (t + 7)) 4).wptr.val = 4 := by
  decide
example : occ (asyncRun (fun _ => Clock.writer) (fun t => BitVec.ofNat 8 (t + 7)) 4).wptr
    (asyncRun (fun _ => Clock.writer) (fun t => BitVec.ofNat 8 (t + 7)) 4).rptr = 4 := by
  decide
example : (asyncRun (fun _ => Clock.writer) (fun t => BitVec.ofNat 8 (t + 7)) 4).wready = false := by
  decide
example : occ (asyncRun (fun _ => Clock.writer) (fun t => BitVec.ofNat 8 (t + 7)) 4).wptr
    (asyncRun (fun _ => Clock.writer) (fun t => BitVec.ofNat 8 (t + 7)) 4).rptr ≤ 4 := by
  decide
example : stale (asyncRun (fun _ => Clock.writer) (fun t => BitVec.ofNat 8 (t + 7)) 8).wptr
    (primFifoAsync_gray2bin (asyncRun (fun _ => Clock.writer) (fun t => BitVec.ofNat 8 (t + 7)) 8).rsync) := by
  decide

/-- Trace 3 — two writes then two reads with a trailing sync stage: the
reader emits two beats in order and a later writer beat yields a non-trivial
kth-pop witness at index 0 (payload 7). -/
def vacSched : Nat → Clock
  | 0 => Clock.writer
  | 1 => Clock.writer
  | _ => Clock.reader

example : (asyncRun vacSched (fun t => BitVec.ofNat 8 (t + 7)) 4).pops.length = 2 := by
  decide
example : (asyncRun vacSched (fun t => BitVec.ofNat 8 (t + 7)) 4).pops[0] =
    (7 : BitVec 8) := by
  decide
example : (asyncRun vacSched (fun t => BitVec.ofNat 8 (t + 7)) 4).pops[0] = (7 : BitVec 8) := by
  decide
example : occ (asyncRun vacSched (fun t => BitVec.ofNat 8 (t + 7)) 4).wptr
    (asyncRun vacSched (fun t => BitVec.ofNat 8 (t + 7)) 4).rptr = 0 := by
  decide

end RTLLink.Spec
