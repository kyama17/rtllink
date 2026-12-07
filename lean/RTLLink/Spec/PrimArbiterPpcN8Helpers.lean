import RTLLink.Spec.PrimArbiterPpcN8Base

/-
Small kernel-checked bit-trick helpers for the N=8 link (#52).  Each is
proved by `decide +revert` over ONE 8-bit arbReq word (256 cases) instead of
enumerating the full 256x256x2 state/input space, which would exhaust the
7.6 GiB host.  No axiom and no native computation.

Three case counts must not be confused (issue #2 PR3 handoff):
  * 2^8   = 256     -- the helper words: `a : BitVec 8` (256-case `decide +revert`).
  * 2^16  = 65536   -- `n8_arb_req_lock_bridge`, which quantifies BOTH `m` and `r`.
  * 2^17  = 131072  -- the old link `cone_eq` (mask x req x ready), now removed
                       from every N8 link; `stage_cases=256` covers only the
                       helper word, while mask/req/ready stay in the links.
The generated model's `index` uses `arbReq`/`ppcOut` and is not definitionally
the helper decoder (`ppcOut`'s first term is `a <<< 0`, helper `ppc8` uses `a`).
`n8_gen_index_eq_helper` below bridges them by simplification only -- no
enumeration is added by that bridge.
-/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace RTLLink.Spec

/-- The leading-one decoder of the generated `index`, applied to a word. -/
def idxOfW (w : BitVec 8) : BitVec 3 :=
  if w.getLsbD 7 then 7 else if w.getLsbD 6 then 6
  else if w.getLsbD 5 then 5 else if w.getLsbD 4 then 4
  else if w.getLsbD 3 then 3 else if w.getLsbD 2 then 2
  else if w.getLsbD 1 then 1 else 0

/-- Prefix-OR of an 8-bit arbitration word (the closed form of `ppcOut`).
Bit `i` is the OR of `a[j]` for `j <= i`; the result is top-closed. -/
def ppc8 (a : BitVec 8) : BitVec 8 :=
  a ||| a <<< 1 ||| a <<< 2 ||| a <<< 3 ||| a <<< 4 ||| a <<< 5 ||| a <<< 6 ||| a <<< 7

/-- Top-closed bit-vector predicate (the bit-trick form of `maskTopInv8`). -/
abbrev topClosed8 (w : BitVec 8) : Prop := (w <<< 1) &&& w = w <<< 1

/-- The leading-one decoder over generated `getElem` indices. -/
def idxOfW' (w : BitVec 8) : BitVec 3 :=
  if w[7] then 7 else if w[6] then 6
  else if w[5] then 5 else if w[4] then 4
  else if w[3] then 3 else if w[2] then 2
  else if w[1] then 1 else 0

/-- One-hot leading bit of a word. -/
def winner8 (w : BitVec 8) : BitVec 8 := w ^^^ (w <<< 1)

/-- The mask link's 256-case kernel fact: the prefix-OR word is top-closed,
before and after the accept shift. -/
theorem n8_arb_req_mask_top (a : BitVec 8) :
    topClosed8 (ppc8 a) ∧ topClosed8 (ppc8 a <<< 1) := by
  decide +revert

/-- The leading bit of a nonzero `arb_req` survives one backpressure step:
`ppc8 a &&& a` is that bit, whose prefix-OR is again `ppc8 a`. -/
theorem n8_arb_req_idx_lock (a : BitVec 8) (ha : a ≠ (0#8)) :
    ppc8 (ppc8 a &&& a) = ppc8 a := by
  decide +revert

/-- Supporting 256-case fact used by the backpressure link: the leading bit
guarantees that the re-arbitrated word is nonzero. -/
theorem n8_arb_req_and_self_ne_zero (a : BitVec 8) (ha : a ≠ (0#8)) :
    ppc8 a &&& a ≠ (0#8) := by
  decide +revert

/-- Link-side bridge (2^16-case kernel decision on a small bitwise equation,
not the full 2^17 cone): a top-closed mask makes `req` and `arb_req` agree on
every bit of the prefix-OR word. -/
lemma n8_arb_req_lock_bridge (m r : BitVec 8)
    (hM : (m <<< 1) &&& m = m <<< 1) (hr : r ≠ (0#8)) :
    (let a : BitVec 8 := if m &&& r = (0#8) then r else m &&& r
     ppc8 a &&& r = ppc8 a &&& a) := by
  decide +revert

/-- Whole backpressure observable, assembled from the 256-case helper and the
bridge lemma; the link applies it after `model_reduce`. -/
theorem n8_arb_req_idx_lock_full (m r : BitVec 8)
    (hM : (m <<< 1) &&& m = m <<< 1) (hr : r ≠ (0#8)) :
    (let a : BitVec 8 := if m &&& r = (0#8) then r else m &&& r
     idxOfW' (winner8 (ppc8 (if ppc8 a &&& r = (0#8) then r else ppc8 a &&& r))) =
       idxOfW' (winner8 (ppc8 a))) := by
  dsimp
  let a : BitVec 8 := if m &&& r = (0#8) then r else m &&& r
  have ha : a ≠ (0#8) := by
    by_cases h : m &&& r = (0#8)
    · simpa [a, h] using hr
    · simp [a, h]
  have hb : ppc8 a &&& r = ppc8 a &&& a := n8_arb_req_lock_bridge m r hM hr
  have hpnz : ppc8 a &&& r ≠ (0#8) := by
    rw [hb]
    exact n8_arb_req_and_self_ne_zero a ha
  rw [ite_eq_right hpnz, hb, n8_arb_req_idx_lock a ha]

/-- Definition-only bridge from the generated `index` to the helper decoder.
`simp` rewrites `a <<< 0` to `a` and `w[i]` to `w.getLsbD i`; no `decide` is
used here, so this adds no cases at all.  The backpressure link rewrites both
of its `index` applications with this lemma before applying
`n8_arb_req_idx_lock_full`. -/
lemma n8_gen_index_eq_helper (m r : BitVec 8) :
    RTLLink.Spec.Gen.PrimArbiterPpcN8Edp0.index { mask := m } r =
      idxOfW' (winner8 (ppc8 (RTLLink.Spec.Gen.PrimArbiterPpcN8Edp0.arbReq { mask := m } r))) := by
  simp [RTLLink.Spec.Gen.PrimArbiterPpcN8Edp0.index,
        RTLLink.Spec.Gen.PrimArbiterPpcN8Edp0.winner,
        RTLLink.Spec.Gen.PrimArbiterPpcN8Edp0.ppcOut,
        idxOfW', winner8, ppc8]

theorem n8_arb_winner_onehot0 (a : BitVec 8) :
    ((a ||| (a <<< 1) ||| (a <<< 2) ||| (a <<< 3) ||| (a <<< 4) ||| (a <<< 5) ||| (a <<< 6) ||| (a <<< 7)) ^^^ ((a ||| (a <<< 1) ||| (a <<< 2) ||| (a <<< 3) ||| (a <<< 4) ||| (a <<< 5) ||| (a <<< 6) ||| (a <<< 7)) <<< 1)) &&& (((a ||| (a <<< 1) ||| (a <<< 2) ||| (a <<< 3) ||| (a <<< 4) ||| (a <<< 5) ||| (a <<< 6) ||| (a <<< 7)) ^^^ ((a ||| (a <<< 1) ||| (a <<< 2) ||| (a <<< 3) ||| (a <<< 4) ||| (a <<< 5) ||| (a <<< 6) ||| (a <<< 7)) <<< 1)) - 1) = 0 := by
  decide +revert

theorem n8_arb_winner_idx_gnt (a : BitVec 8) (ha : a ≠ 0) :
    ((a ||| (a <<< 1) ||| (a <<< 2) ||| (a <<< 3) ||| (a <<< 4) ||| (a <<< 5) ||| (a <<< 6) ||| (a <<< 7)) ^^^ ((a ||| (a <<< 1) ||| (a <<< 2) ||| (a <<< 3) ||| (a <<< 4) ||| (a <<< 5) ||| (a <<< 6) ||| (a <<< 7)) <<< 1)) = (1 : BitVec 8) <<< (idxOfW ((a ||| (a <<< 1) ||| (a <<< 2) ||| (a <<< 3) ||| (a <<< 4) ||| (a <<< 5) ||| (a <<< 6) ||| (a <<< 7)) ^^^ ((a ||| (a <<< 1) ||| (a <<< 2) ||| (a <<< 3) ||| (a <<< 4) ||| (a <<< 5) ||| (a <<< 6) ||| (a <<< 7)) <<< 1))).toNat := by
  decide +revert

end RTLLink.Spec
