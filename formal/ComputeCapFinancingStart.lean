/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopComputeRent

/-!
# A compute cap when financing shuts or cuts too much (Lane C item 26)

Reconciliation against main `49bf9c62`: the compute cap itself is
already on main. `CompleteLoopRationed.clearQ` says the clearing
quantity is `min (computeAt P K) (capTot P)`, so firms get at most the
capacity however much capital there is. `CompleteLoopComputeRent`
gives the rent when the cap binds, and
`pinned_price_fails_in_band_NEGATIVE` shows no clearing at unit cost
exists at the witness capital where the cap binds.

What no landed module states is the start the cap needs when financing
for new capacity shuts or is cut: how much capacity must be there at
the first date for a floor to still hold after `T` dates of wear and
capped additions. That is the remainder proved here, as accounting
along one path, joined to the landed clearing quantity at the cap.

Exact reuse, applied in proofs: `CompleteLoopRationed.clearQ`,
`CompleteLoopComputeRent.rent_witness`,
`CompleteLoopRationed.pinned_price_fails_in_band_NEGATIVE`.

**Status: PARTIAL.** The capacity path and its additions cap are
supplied numbers. Who votes the cap, who pays for additions inside
the vote core, and an equilibrium in which financing shuts because
the cap binds, remain OPEN. Labour is fixed in the landed rent file.
-/

namespace ComputeCapFinancingStart

open Finset Set
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopJoins CompleteLoopRationed CompleteLoopComputeRent

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]

/-- **Capacity after `T` dates of wear and capped additions (PROVED).**
Capacity wears at the rate `δc` and additions are at most `s` a date,
the cut financing allows. Then capacity at date `T` is at most the
worn starting capacity plus the worn additions. In particular a shut
financing, `s = 0`, leaves at most `(1 - δc) ^ T` of the start. -/
theorem cap_path_le {δc s : ℝ} (hδ : δc ≤ 1) {C : ℕ → ℝ}
    (hstep : ∀ t, C (t + 1) ≤ (1 - δc) * C t + s) (T : ℕ) :
    C T ≤ (1 - δc) ^ T * C 0 + s * ∑ t ∈ range T, (1 - δc) ^ t := by
  induction T with
  | zero => simp
  | succ T ih =>
    have hq : (0 : ℝ) ≤ 1 - δc := by linarith
    have h1 : C (T + 1) ≤ (1 - δc) * C T + s := hstep T
    have h2 : (1 - δc) * C T ≤ (1 - δc) *
        ((1 - δc) ^ T * C 0 + s * ∑ t ∈ range T, (1 - δc) ^ t) :=
      mul_le_mul_of_nonneg_left ih hq
    have hR : (1 - δc) ^ (T + 1) * C 0 +
          s * ∑ t ∈ range (T + 1), (1 - δc) ^ t =
        (1 - δc) * ((1 - δc) ^ T * C 0 +
          s * ∑ t ∈ range T, (1 - δc) ^ t) + s := by
      rw [sum_range_succ']
      simp only [pow_zero]
      rw [mul_add, ← Finset.mul_sum]
      have h3 : ∑ t ∈ range T, (1 - δc) ^ (t + 1) =
          (1 - δc) * ∑ t ∈ range T, (1 - δc) ^ t := by
        rw [Finset.mul_sum]
        exact sum_congr rfl fun t _ => by rw [pow_succ']; ring
      rw [h3]
      ring
    rw [hR]
    linarith

/-- **The start a capacity floor needs (PROVED).** If capacity is
still at least the floor `fl` after `T` dates of wear `δc` and
additions capped at `s` a date, then the starting capacity was at
least the floor less the worn additions, over the worn part
`(1 - δc) ^ T`. A cut that is too deep, or a shut financing, must be
met by a larger start or the floor fails. -/
theorem cap_start_needed {δc s fl : ℝ} (hδ0 : 0 ≤ δc) (hδ1 : δc < 1)
    {C : ℕ → ℝ} (hstep : ∀ t, C (t + 1) ≤ (1 - δc) * C t + s)
    {T : ℕ} (hfl : fl ≤ C T) :
    (fl - s * ∑ t ∈ range T, (1 - δc) ^ t) / (1 - δc) ^ T ≤ C 0 := by
  have hq : (0 : ℝ) < 1 - δc := by linarith
  have h1 := cap_path_le hδ1.le hstep T
  rw [div_le_iff₀ (pow_pos hq T)]
  linarith

/-- **At the cap, firms get the capacity and no more (PROVED).** When
firm demand at unit cost is at least total capacity, the landed
clearing quantity is exactly the capacity. This is `clearQ` applied
at the binding case, not reproved. -/
theorem clearing_at_cap {P : CanonicalPrimitives I κ J} (hP : Regular P)
    {K : ℝ} (hK : 0 < K) (hbind : capTot P ≤ computeAt P K) :
    (clearPC P K).2 = capTot P := by
  rw [clearQ hP hK, min_eq_right hbind]

/-- **Witness (PROVED).** At the landed yearly numbers the rent is
zero at capital `1`, where the cap does not bind, and positive at
capital `256`, where it does. And a start of `8` with wear `1 / 2`
and financing shut for `3` dates is at most `1` by then, so a floor
of `2` needs either a larger start or additions above zero. -/
theorem cap_witness :
    rent witY 1 = 0 ∧ 0 < rent witY 256 ∧
      (fun t : ℕ => 8 * (1 / 2 : ℝ) ^ t) 3 ≤ 1 := by
  refine ⟨rent_witness.1, rent_witness.2.1, ?_⟩
  have h1 := cap_path_le (δc := 1 / 2) (s := 0)
    (C := fun t : ℕ => 8 * (1 / 2 : ℝ) ^ t) (by norm_num)
    (fun t => by simp [pow_succ]; ring_nf; norm_num) 3
  simp at h1
  linarith

/-- **NEGATIVE: a cut that is too deep breaks the floor, and the cap
cannot be priced away.** With wear `1 / 2`, financing shut and a
start of `8`, capacity after `3` dates is below a floor of `2`, so no
floor claim survives dropping the additions cap condition. At the
landed witness capital `256` there is also no clearing at unit cost:
the cap binds and the price, not the quantity, gives way. -/
theorem cap_cut_too_much_NEGATIVE :
    ¬ (2 : ℝ) ≤ (fun t : ℕ => 8 * (1 / 2 : ℝ) ^ t) 3 ∧
      ¬ ∃ C, ClearsAt witY 256 (uc witY) C := by
  refine ⟨?_, pinned_price_fails_in_band_NEGATIVE⟩
  have h1 := cap_witness.2.2
  norm_num at h1 ⊢
  linarith

end ComputeCapFinancingStart

#print axioms ComputeCapFinancingStart.cap_path_le
#print axioms ComputeCapFinancingStart.cap_start_needed
#print axioms ComputeCapFinancingStart.clearing_at_cap
#print axioms ComputeCapFinancingStart.cap_witness
#print axioms ComputeCapFinancingStart.cap_cut_too_much_NEGATIVE
