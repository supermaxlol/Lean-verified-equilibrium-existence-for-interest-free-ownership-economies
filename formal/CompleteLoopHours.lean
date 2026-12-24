/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopOneChain
import LabourAllTypes

/-!
# One economy where households choose their hours

**Status: PROVED.**

`CompleteLoopOneChain` fixes labour. Here each household picks its hours
from the wage it is paid, and output uses those hours. Everything else in
the single chain is kept: CRRA households who work, save and own, any
depreciation, capacity-bound compute, the institution and its levy.

## Preferences

Household `j` has CRRA utility over `X = c - v_j(n)`, consumption net of
the cost of work, with `v_j(n) = χ_j n^(1+1/ψ)/(1+1/ψ)`. It has efficiency
`e_j` and is paid the net wage `w` per efficiency hour. Its best hours are
`n = (w e_j/χ_j)^ψ`, whatever its wealth.

## Labour market

At capital `K`, labour `N` clears when the efficiency hours supplied at the
net wage `netW K N` add up to `N`. That is `N^(1+1/ψ) = gK · Y(K, N)`. Output
is the smaller of two powers of `N`, so there is one solution, `LN K`, also
when compute capacity binds. Output at chosen hours is `YH K`.

## The levy

The levy share is `lam t`. A constant part `τ` is a proportional levy on
wages, which hours respond to. The rest, `lam t - τ`, is charged by labour
share whatever hours are worked, and is a rebate if negative. With
`lam t = τ` at every date the whole levy is on wages.

## The reduction

At the chosen hours the cost of work is `ψ/(1+ψ)` of net pay. So the
resources left for `X` and new capital are those of the single chain with
output `YH` and levy `lam t + ν ψ/(1+ψ)`, `ν = 1 - α - γ - τ` (`toEcon`).
`toEcon_ohyp` proves that `toEcon` meets the single chain's conditions, so
its fixed point is reused, not rebuilt.

## Results

- `hrs_best` (**PROVED**): the chosen hours are the one best choice.
- `labour_clears_iff` (**PROVED**): the labour market clears at `LN K` and at
  no other positive level, for every `K > 0`.
- `YH_pos`, `YH_mono`, `YH_contOn`, `YH_ratio_anti` (**PROVED**): output at
  chosen hours is positive, increasing and continuous, and output per unit
  of capital falls with capital. The single chain assumes these of output.
- `hours_plan_optimal` (**PROVED**): no plan of consumption, hours and
  claims with the same start, no borrowing and the same prices beats the
  household's plan over any horizon, up to a tail that tends to zero.
- `hours_chain_closes` (**PROVED**): an equilibrium path with `HoursProps`:
  best hours, labour clearing, the wage as labour's marginal product, claims
  clearing, budgets, human wealth, whole-plan optimality, the levy raised in
  full, goods balance with actual consumption, positive consumption, and no
  borrowing under the single chain's conditions.
- `hours_chain_milestone` (**PROVED**): the milestone chain at every date on
  the same path, with the institution's levy `lamI`. The Contracts link is
  what each household owes, adding up to the levy. Dues are nonnegative
  when the levy is at least the part on wages.
- `hours_le_top` (**PROVED**): hours never exceed hours at the top of the
  capital range, so a daily limit above that level never binds.
- `wage_levy_lowers` (**PROVED**): a higher wage levy lowers labour, output
  and every worker's hours at every capital level.
- `fixed_hours_limit` (**PROVED**): as `ψ` goes to zero, hours go to one and
  the cost of work goes to zero as a share of output, as with fixed labour.
  This is a statement about hours and shares at given pay. The convergence
  of whole equilibrium paths is not claimed.
- `chosen_feasible` (**PROVED**): a household that never borrows has a
  feasible plan of its own, so its plan is a best feasible plan.
- `hours_chain_witness` (**PROVED**, non-vacuity): three households, two of
  them workers with different efficiency, on any disturbance path without a
  cost surge. The levy is constant and all on wages.
- `surge_witness` (**PROVED**, non-vacuity): the same households with one
  cost surge at any date. The levy doubles after it, and the wage levy
  stays the same.

## NEGATIVE

- `full_wage_levy_NEGATIVE`: drop `wage_room`. A wage levy that takes all of
  labour's share leaves no positive labour that clears the market.
- `wealth_moves_hours_NEGATIVE`: drop this preference. With log utility of
  consumption and leisure (Stage 1003), other income lowers hours.

## Assumptions

`HReg`: regular primitives, `ψ > 0`, efficiencies nonnegative and one
positive, positive cost weights, and `0 ≤ τ < 1 - α - γ`. `HRange`: positive
curvatures that are not one, the levy's bound, and the capital range.

## Limits

- **Capital range.** `HRange` assumes the range `[m, M]`, `ρlo`, `k`, `shi`,
  `top` and `bot`, as the single chain does. They are not derived here.
- **Wealth does not change hours.** The preference rules it out. A version
  with wealth effects would need a new fixed point.
- **A wage levy that changes by date is not covered.** The part of the levy
  that hours respond to, `τ`, is one constant, because the single chain's
  output function has no date. Only the part charged by labour share may
  change by date.
- The response `ψ` is common to all households, so labour shares are fixed
  numbers. Efficiencies and cost weights are given.
- Hours have no upper limit in the household's choice. `hours_le_top` says
  when a limit would not bind.
- Capacity does not bind in the witnesses.
- **Compute rent goes to nobody.** When capacity binds, compute is paid its
  share of output and the rent in it is counted as used up, as in the single
  chain. Households do not get it. `CompleteLoopHoursMarket` states the
  return with the rent paid to claims.
-/

namespace CompleteLoopHours

open Filter Topology Finset Set
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure EndogenousLoopGaps
  EndogenousLoopKappa CompleteLoopCore CompleteLoopProduction CompleteLoopJoins
  CompleteLoopRationed CompleteLoopCRRAGeneric CompleteLoopSavingWorkers CompleteLoopOneChain

/-! ## One household's hours -/

/-- The cost of working `n` hours, in goods. -/
noncomputable def cost (ψ χ n : ℝ) : ℝ := χ * n ^ (1 + 1 / ψ) / (1 + 1 / ψ)

/-- The hours chosen at the net pay per hour `y`. -/
noncomputable def hrs (ψ χ y : ℝ) : ℝ := (y / χ) ^ ψ

section Hours

variable {ψ χ y : ℝ} (hψ : 0 < ψ) (hχ : 0 < χ)
include hψ

omit hψ in
theorem hrs_nonneg (hχ : 0 < χ) (hy : 0 ≤ y) : 0 ≤ hrs ψ χ y :=
  Real.rpow_nonneg (div_nonneg hy hχ.le) _

theorem exp_gt_one : 1 < 1 + 1 / ψ := by have := one_div_pos.mpr hψ; linarith

include hχ

theorem cost_nonneg {n : ℝ} (hn : 0 ≤ n) : 0 ≤ cost ψ χ n := by
  have := exp_gt_one hψ
  exact div_nonneg (mul_nonneg hχ.le (Real.rpow_nonneg hn _)) (by linarith)

omit hχ in
theorem hrs_zero : hrs ψ χ 0 = 0 := by simp [hrs, hψ.ne']

/-- At the chosen hours the marginal cost of an hour is its net pay. -/
theorem hrs_foc (hy : 0 ≤ y) : χ * hrs ψ χ y ^ (1 / ψ) = y := by
  unfold hrs
  rw [← Real.rpow_mul (div_nonneg hy hχ.le), mul_one_div_cancel hψ.ne', Real.rpow_one]
  field_simp

/-- At the chosen hours the cost of work is the share `ψ/(1+ψ)` of net pay. -/
theorem cost_hrs (hy : 0 ≤ y) : cost ψ χ (hrs ψ χ y) = ψ / (1 + ψ) * (y * hrs ψ χ y) := by
  have hf := hrs_foc hψ hχ hy
  rcases hy.eq_or_lt with h0 | hpos
  · rw [← h0, hrs_zero hψ]
    have := exp_gt_one hψ
    simp [cost, Real.zero_rpow (show 1 + ψ⁻¹ ≠ 0 by rw [← one_div]; linarith)]
  · have hh : 0 < hrs ψ χ y := Real.rpow_pos_of_pos (div_pos hpos hχ) _
    unfold cost
    rw [Real.rpow_add hh, Real.rpow_one]
    calc χ * (hrs ψ χ y * hrs ψ χ y ^ (1 / ψ)) / (1 + 1 / ψ)
        = (χ * hrs ψ χ y ^ (1 / ψ)) * hrs ψ χ y / (1 + 1 / ψ) := by ring
      _ = _ := by rw [hf]; field_simp; ring

/-- Net pay less the cost of work, at the chosen hours. -/
theorem net_hrs (hy : 0 ≤ y) :
    y * hrs ψ χ y - cost ψ χ (hrs ψ χ y) = y * hrs ψ χ y / (1 + ψ) := by
  rw [cost_hrs hψ hχ hy]; field_simp; ring

/-- **The chosen hours are the unique best hours (PROVED).** -/
theorem hrs_best (hy : 0 ≤ y) {n : ℝ} (hn : 0 ≤ n) :
    y * n - cost ψ χ n ≤ y * hrs ψ χ y - cost ψ χ (hrs ψ χ y) ∧
      (y * n - cost ψ χ n = y * hrs ψ χ y - cost ψ χ (hrs ψ χ y) → n = hrs ψ χ y) := by
  have hq := exp_gt_one hψ
  have hq0 : 0 < 1 + 1 / ψ := by linarith
  suffices h : n ≠ hrs ψ χ y → y * n - cost ψ χ n < y * hrs ψ χ y - cost ψ χ (hrs ψ χ y) by
    refine ⟨?_, fun he => by_contra fun hne => (h hne).ne he⟩
    by_cases he : n = hrs ψ χ y
    · rw [he]
    · exact (h he).le
  intro hne
  rcases hy.eq_or_lt with h0 | hpos
  · rw [← h0, hrs_zero hψ] at hne ⊢
    have hn' : 0 < n := lt_of_le_of_ne hn (Ne.symm hne)
    have h1 : 0 < cost ψ χ n := div_pos (mul_pos hχ (Real.rpow_pos_of_pos hn' _)) hq0
    have h2 : cost ψ χ 0 = 0 := by
      simp [cost, Real.zero_rpow (show 1 + ψ⁻¹ ≠ 0 by rw [← one_div]; linarith)]
    rw [h2]; linarith
  · have hh : 0 < hrs ψ χ y := Real.rpow_pos_of_pos (div_pos hpos hχ) _
    have hf := hrs_foc hψ hχ hy
    set n0 := hrs ψ χ y with hn0
    have hx0 : 0 ≤ n / n0 := div_nonneg hn hh.le
    have hx1 : n / n0 - 1 ≠ 0 := by
      intro h; apply hne; rw [sub_eq_zero, div_eq_one_iff_eq hh.ne'] at h; exact h
    have hb := one_add_mul_self_lt_rpow_one_add (by linarith : -1 ≤ n / n0 - 1) hx1 hq
    rw [show 1 + (n / n0 - 1) = n / n0 by ring] at hb
    have e1 : cost ψ χ n = y * n0 * (n / n0) ^ (1 + 1 / ψ) / (1 + 1 / ψ) := by
      unfold cost
      have : n ^ (1 + 1 / ψ) = n0 ^ (1 + 1 / ψ) * (n / n0) ^ (1 + 1 / ψ) := by
        rw [← Real.mul_rpow hh.le hx0, mul_div_cancel₀ _ hh.ne']
      rw [this, Real.rpow_add hh, Real.rpow_one]
      calc _ = (χ * n0 ^ (1 / ψ)) * n0 * (n / n0) ^ (1 + 1 / ψ) / (1 + 1 / ψ) := by ring
        _ = _ := by rw [hf]
    have e2 : cost ψ χ n0 = y * n0 / (1 + 1 / ψ) := by
      rw [cost_hrs hψ hχ hy, ← hn0]; field_simp; ring
    have e3 : y * n = y * n0 * (n / n0) := by field_simp
    rw [e1, e2, e3]
    have hyn : 0 < y * n0 := mul_pos hpos hh
    have key : n / n0 - (n / n0) ^ (1 + 1 / ψ) / (1 + 1 / ψ) < 1 - 1 / (1 + 1 / ψ) := by
      rw [← sub_pos]
      have : 0 < ((n / n0) ^ (1 + 1 / ψ) - (1 + (1 + 1 / ψ) * (n / n0 - 1))) / (1 + 1 / ψ) :=
        div_pos (by linarith) hq0
      have e : ((n / n0) ^ (1 + 1 / ψ) - (1 + (1 + 1 / ψ) * (n / n0 - 1))) / (1 + 1 / ψ)
          = 1 - 1 / (1 + 1 / ψ) - (n / n0 - (n / n0) ^ (1 + 1 / ψ) / (1 + 1 / ψ)) := by
        generalize (n / n0) ^ (1 + 1 / ψ) = X
        generalize n / n0 = x
        field_simp
        ring
      linarith
    have := mul_lt_mul_of_pos_left key hyn
    calc _ = y * n0 * (n / n0 - (n / n0) ^ (1 + 1 / ψ) / (1 + 1 / ψ)) := by ring
      _ < y * n0 * (1 - 1 / (1 + 1 / ψ)) := this
      _ = _ := by ring

omit hχ in
theorem hrs_mono (hχ : 0 < χ) {y' : ℝ} (hy : 0 ≤ y) (h : y ≤ y') : hrs ψ χ y ≤ hrs ψ χ y' :=
  Real.rpow_le_rpow (div_nonneg hy hχ.le) (div_le_div_of_nonneg_right h hχ.le) hψ.le

end Hours

/-! ## Two power branches and one clearing level -/

section Branch

/-- With `q > r`, `N^q ≤ c N^r` exactly when `N ≤ c^{1/(q-r)}`. -/
theorem branch_le {q r c N : ℝ} (hqr : r < q) (hc : 0 < c) (hN : 0 < N) :
    N ^ q ≤ c * N ^ r ↔ N ≤ c ^ (1 / (q - r)) := by
  have hd : 0 < q - r := by linarith
  have hr := Real.rpow_pos_of_pos hN r
  have e : N ^ q = N ^ (q - r) * N ^ r := by rw [← Real.rpow_add hN]; congr 1; ring
  rw [e, mul_le_mul_iff_left₀ hr]
  have e2 : (c ^ (1 / (q - r))) ^ (q - r) = c := by
    rw [← Real.rpow_mul hc.le, one_div_mul_cancel hd.ne', Real.rpow_one]
  constructor
  · intro h
    rw [← e2] at h
    exact (Real.rpow_le_rpow_iff hN.le (Real.rpow_pos_of_pos hc _).le hd).mp h
  · intro h
    rw [← e2]
    exact Real.rpow_le_rpow hN.le h hd.le

theorem branch_eq {q r c N : ℝ} (hqr : r < q) (hc : 0 < c) (hN : 0 < N) :
    N ^ q = c * N ^ r ↔ N = c ^ (1 / (q - r)) := by
  have hd : 0 < q - r := by linarith
  have hr := Real.rpow_pos_of_pos hN r
  have e : N ^ q = N ^ (q - r) * N ^ r := by rw [← Real.rpow_add hN]; congr 1; ring
  have e2 : (c ^ (1 / (q - r))) ^ (q - r) = c := by
    rw [← Real.rpow_mul hc.le, one_div_mul_cancel hd.ne', Real.rpow_one]
  constructor
  · intro h
    rw [e] at h
    have h' := mul_right_cancel₀ hr.ne' h
    rw [← h', ← Real.rpow_mul hN.le, mul_one_div_cancel hd.ne', Real.rpow_one]
  · intro h
    rw [e, h, e2]

/-- **One clearing level.** `N^q = min (c₁ N^{r₁}) (c₂ N^{r₂})` has exactly
one positive solution, the smaller of the two branch solutions. -/
theorem branch_min {q r₁ r₂ c₁ c₂ N : ℝ} (h₁ : r₁ < q) (h₂ : r₂ < q) (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) (hN : 0 < N) :
    N ^ q = min (c₁ * N ^ r₁) (c₂ * N ^ r₂) ↔
      N = min (c₁ ^ (1 / (q - r₁))) (c₂ ^ (1 / (q - r₂))) := by
  constructor
  · intro h
    have h1 := (branch_le h₁ hc₁ hN).mp (h.le.trans (min_le_left _ _))
    have h2 := (branch_le h₂ hc₂ hN).mp (h.le.trans (min_le_right _ _))
    rcases min_choice (c₁ * N ^ r₁) (c₂ * N ^ r₂) with hm | hm
    · rw [hm] at h
      have := (branch_eq h₁ hc₁ hN).mp h
      rw [← this, min_eq_left h2]
    · rw [hm] at h
      have := (branch_eq h₂ hc₂ hN).mp h
      rw [← this, min_eq_right h1]
  · intro h
    have h1 := (branch_le h₁ hc₁ hN).mpr (h.le.trans (min_le_left _ _))
    have h2 := (branch_le h₂ hc₂ hN).mpr (h.le.trans (min_le_right _ _))
    rcases min_choice (c₁ ^ (1 / (q - r₁))) (c₂ ^ (1 / (q - r₂))) with hm | hm
    · rw [hm] at h
      have := (branch_eq h₁ hc₁ hN).mpr h
      rw [← this, min_eq_left h2]
    · rw [hm] at h
      have := (branch_eq h₂ hc₂ hN).mpr h
      rw [← this, min_eq_right h1]

end Branch

/-! ## Output as a function of capital and labour -/

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]

/-- The primitives with labour `N` in place of the fixed labour. -/
def atL (P : CanonicalPrimitives I κ J) (N : ℝ) : CanonicalPrimitives I κ J := { P with Lbar := N }

omit [Fintype κ] in
theorem atL_regular {P : CanonicalPrimitives I κ J} [Fintype κ] (hP : Regular P) {N : ℝ}
    (hN : 0 < N) : Regular (atL P N) := { hP with Lbar_pos := hN }

/-- The scale of output when compute fits capacity. -/
noncomputable def D1 (P : CanonicalPrimitives I κ J) : ℝ :=
  P.A ^ (1 / (1 - P.γ)) * (P.γ / uc P) ^ (P.γ / (1 - P.γ))

/-- The scale of output when capacity binds. -/
noncomputable def D2 (P : CanonicalPrimitives I κ J) : ℝ := P.A * capTot P ^ P.γ

/-- Labour's exponent when compute fits capacity. -/
noncomputable def r1 (P : CanonicalPrimitives I κ J) : ℝ := (1 - P.α - P.γ) / (1 - P.γ)

/-- Labour's exponent when capacity binds. -/
noncomputable def r2 (P : CanonicalPrimitives I κ J) : ℝ := 1 - P.α - P.γ

section Output

variable {P : CanonicalPrimitives I κ J} (hP : Regular P)
include hP

theorem D1_pos : 0 < D1 P :=
  mul_pos (Real.rpow_pos_of_pos hP.A_pos _)
    (Real.rpow_pos_of_pos (div_pos hP.γ_pos hP.unitCost_pos) _)

theorem D2_pos : 0 < D2 P := mul_pos hP.A_pos (Real.rpow_pos_of_pos (capTot_pos hP) _)

/-- **Rationed output in capital and labour (PROVED).** -/
theorem outR_atL {K N : ℝ} (hK : 0 < K) (hN : 0 < N) :
    outR (atL P N) K
      = min (D1 P * K ^ theta P * N ^ r1 P) (D2 P * K ^ P.α * N ^ r2 P) := by
  have h1γ : 0 < 1 - P.γ := by linarith [hP.γ_lt_one]
  unfold outR
  congr 1
  · rw [outY_power (atL_regular hP hN) hK]
    have hA := hP.A_pos
    have : Atil (atL P N) = D1 P * N ^ r1 P := by
      show (P.A * N ^ (1 - P.α - P.γ)) ^ (1 / (1 - P.γ)) * (P.γ / uc P) ^ (P.γ / (1 - P.γ)) = _
      rw [Real.mul_rpow hA.le (Real.rpow_nonneg hN.le _), ← Real.rpow_mul hN.le]
      unfold D1 r1
      rw [mul_one_div]
      ring
    rw [this]
    show D1 P * N ^ r1 P * K ^ theta P = _
    ring
  · show P.A * K ^ P.α * N ^ (1 - P.α - P.γ) * capTot P ^ P.γ = _
    unfold D2 r2
    ring

end Output


/-! ## The economy with chosen hours -/

/-- **The economy's data.** Household `j` has efficiency `e j`, a cost of
work with weight `χ j`, and one response `ψ` of hours to pay. The levy
`lam t` is a share of output. The part `τ` is a proportional levy on wages,
and the rest is charged by labour share, whatever hours are worked. -/
structure HEcon (I κ J : Type*) [Fintype I] [Fintype κ] [Fintype J] where
  P : CanonicalPrimitives I κ J
  σ : I → ℝ
  e : I → ℝ
  χ : I → ℝ
  ψ : ℝ
  τ : ℝ
  lam : ℕ → ℝ
  shi : ℝ

section Defs

variable (E : HEcon I κ J)

/-- Efficiency hours supplied by household `j` at net wage one. -/
noncomputable def eff (j : I) : ℝ := E.e j * (E.e j / E.χ j) ^ E.ψ

/-- Total efficiency hours at net wage one. -/
noncomputable def Th : ℝ := ∑ j, eff E j

/-- Household `j`'s share of labour. -/
noncomputable def ell (j : I) : ℝ := eff E j / Th E

/-- Wages net of the wage levy, as a share of output. -/
noncomputable def nu : ℝ := 1 - E.P.α - E.P.γ - E.τ

/-- The exponent of the cost of work. -/
noncomputable def qx : ℝ := 1 + 1 / E.ψ

/-- The constant of the clearing equation `N^q = gK · Y(K, N)`. -/
noncomputable def gK : ℝ := Th E ^ (1 / E.ψ) * nu E

/-- Labour that clears the market when compute fits capacity. -/
noncomputable def N1 (K : ℝ) : ℝ :=
  (gK E * D1 E.P * K ^ theta E.P) ^ (1 / (qx E - r1 E.P))

/-- Labour that clears the market when capacity binds. -/
noncomputable def N2 (K : ℝ) : ℝ :=
  (gK E * D2 E.P * K ^ E.P.α) ^ (1 / (qx E - r2 E.P))

/-- **Labour at capital `K`**, in efficiency hours. -/
noncomputable def LN (K : ℝ) : ℝ := min (N1 E K) (N2 E K)

/-- **Output at capital `K` and the hours households choose.** -/
noncomputable def YH (K : ℝ) : ℝ := outR (atL E.P (LN E K)) K

/-- The wage per efficiency hour at capital `K` and labour `N`. -/
noncomputable def grossW (K N : ℝ) : ℝ := (1 - E.P.α - E.P.γ) * outR (atL E.P N) K / N

/-- The wage net of the wage levy. -/
noncomputable def netW (K N : ℝ) : ℝ := nu E * outR (atL E.P N) K / N

/-- Household `j`'s hours at the net wage `w`. -/
noncomputable def hoursAt (w : ℝ) (j : I) : ℝ := hrs E.ψ (E.χ j) (w * E.e j)

/-- Efficiency hours supplied at the net wage `w`. -/
noncomputable def supply (w : ℝ) : ℝ := ∑ j, E.e j * hoursAt E w j

/-- The net wage at capital `K` when the labour market clears. -/
noncomputable def wK (K : ℝ) : ℝ := netW E K (LN E K)

/-- Household `j`'s hours at capital `K`. -/
noncomputable def nK (j : I) (K : ℝ) : ℝ := hoursAt E (wK E K) j

end Defs

/-- **The conditions on tastes, abilities and the levy rate.** -/
structure HReg (E : HEcon I κ J) : Prop where
  reg : Regular E.P
  δ_nonneg : 0 ≤ E.P.δ
  ψ_pos : 0 < E.ψ
  e_nonneg : ∀ j, 0 ≤ E.e j
  works : ∃ j, 0 < E.e j
  χ_pos : ∀ j, 0 < E.χ j
  τ_nonneg : 0 ≤ E.τ
  wage_room : E.τ < 1 - E.P.α - E.P.γ

section Market

variable {E : HEcon I κ J} (H : HReg E)
include H

theorem nu_pos : 0 < nu E := by unfold nu; linarith [H.wage_room]

theorem one_sub_ag_pos : 0 < 1 - E.P.α - E.P.γ := by linarith [H.wage_room, H.τ_nonneg]

theorem eff_nonneg (j : I) : 0 ≤ eff E j :=
  mul_nonneg (H.e_nonneg j) (Real.rpow_nonneg (div_nonneg (H.e_nonneg j) (H.χ_pos j).le) _)

theorem eff_pos {j : I} (hj : 0 < E.e j) : 0 < eff E j :=
  mul_pos hj (Real.rpow_pos_of_pos (div_pos hj (H.χ_pos j)) _)

theorem Th_pos : 0 < Th E := by
  obtain ⟨j, hj⟩ := H.works
  exact Finset.sum_pos' (fun i _ => eff_nonneg H i) ⟨j, Finset.mem_univ j, eff_pos H hj⟩

theorem ell_nonneg (j : I) : 0 ≤ ell E j := div_nonneg (eff_nonneg H j) (Th_pos H).le

theorem ell_sum : ∑ j, ell E j = 1 := by
  unfold ell; rw [← Finset.sum_div]; exact div_self (Th_pos H).ne'

theorem qx_gt : 1 < qx E := exp_gt_one H.ψ_pos

theorem gK_pos : 0 < gK E := mul_pos (Real.rpow_pos_of_pos (Th_pos H) _) (nu_pos H)

theorem theta_mem : 0 < theta E.P ∧ theta E.P < 1 := by
  have h1 : 0 < 1 - E.P.γ := by linarith [H.reg.γ_lt_one]
  unfold theta
  exact ⟨div_pos H.reg.α_pos h1, by rw [div_lt_one h1]; linarith [one_sub_ag_pos H]⟩

theorem r1_eq : r1 E.P = 1 - theta E.P := by
  have h1 : 1 - E.P.γ ≠ 0 := by linarith [H.reg.γ_lt_one]
  unfold r1 theta; field_simp; ring

theorem r1_lt : r1 E.P < qx E := by
  rw [r1_eq H]; linarith [(theta_mem H).1, qx_gt H]

theorem r2_lt : r2 E.P < qx E := by
  unfold r2; linarith [H.reg.α_pos, H.reg.γ_pos, qx_gt H]

theorem c1_pos {K : ℝ} (hK : 0 < K) : 0 < gK E * D1 E.P * K ^ theta E.P :=
  mul_pos (mul_pos (gK_pos H) (D1_pos H.reg)) (Real.rpow_pos_of_pos hK _)

theorem c2_pos {K : ℝ} (hK : 0 < K) : 0 < gK E * D2 E.P * K ^ E.P.α :=
  mul_pos (mul_pos (gK_pos H) (D2_pos H.reg)) (Real.rpow_pos_of_pos hK _)

theorem N1_pos {K : ℝ} (hK : 0 < K) : 0 < N1 E K := Real.rpow_pos_of_pos (c1_pos H hK) _

theorem N2_pos {K : ℝ} (hK : 0 < K) : 0 < N2 E K := Real.rpow_pos_of_pos (c2_pos H hK) _

theorem LN_pos {K : ℝ} (hK : 0 < K) : 0 < LN E K := lt_min (N1_pos H hK) (N2_pos H hK)

theorem outN_pos {K N : ℝ} (hK : 0 < K) (hN : 0 < N) : 0 < outR (atL E.P N) K :=
  outR_pos (atL_regular H.reg hN) hK

/-- The clearing equation has exactly one positive solution, `LN K`. -/
theorem clear_iff {K N : ℝ} (hK : 0 < K) (hN : 0 < N) :
    N ^ qx E = gK E * outR (atL E.P N) K ↔ N = LN E K := by
  rw [outR_atL H.reg hK hN, mul_min_of_nonneg _ _ (gK_pos H).le,
    show gK E * (D1 E.P * K ^ theta E.P * N ^ r1 E.P)
      = gK E * D1 E.P * K ^ theta E.P * N ^ r1 E.P by ring,
    show gK E * (D2 E.P * K ^ E.P.α * N ^ r2 E.P)
      = gK E * D2 E.P * K ^ E.P.α * N ^ r2 E.P by ring]
  exact branch_min (r1_lt H) (r2_lt H) (c1_pos H hK) (c2_pos H hK) hN

theorem LN_pow {K : ℝ} (hK : 0 < K) : LN E K ^ qx E = gK E * YH E K :=
  (clear_iff H hK (LN_pos H hK)).mpr rfl

theorem YH_eq {K : ℝ} (hK : 0 < K) : YH E K = LN E K ^ qx E / gK E := by
  rw [LN_pow H hK]; field_simp [(gK_pos H).ne']

theorem YH_pos {K : ℝ} (hK : 0 < K) : 0 < YH E K := outN_pos H hK (LN_pos H hK)

theorem netW_pos {K N : ℝ} (hK : 0 < K) (hN : 0 < N) : 0 < netW E K N :=
  div_pos (mul_pos (nu_pos H) (outN_pos H hK hN)) hN

theorem wK_pos {K : ℝ} (hK : 0 < K) : 0 < wK E K := netW_pos H hK (LN_pos H hK)

theorem ehours {w : ℝ} (hw : 0 ≤ w) (j : I) : E.e j * hoursAt E w j = w ^ E.ψ * eff E j := by
  unfold hoursAt hrs eff
  rw [mul_div_assoc, Real.mul_rpow hw (div_nonneg (H.e_nonneg j) (H.χ_pos j).le)]
  ring

theorem supply_eq {w : ℝ} (hw : 0 ≤ w) : supply E w = w ^ E.ψ * Th E := by
  unfold supply Th
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => ehours H hw j

/-- **The labour market clears at `LN K` and nowhere else (PROVED).** -/
theorem labour_clears_iff {K N : ℝ} (hK : 0 < K) (hN : 0 < N) :
    supply E (netW E K N) = N ↔ N = LN E K := by
  have hw := netW_pos H hK hN
  have hψ := H.ψ_pos
  have hT := Th_pos H
  rw [← clear_iff H hK hN, supply_eq H hw.le]
  have h1 : 0 ≤ netW E K N ^ E.ψ * Th E := (mul_pos (Real.rpow_pos_of_pos hw _) hT).le
  rw [← Real.rpow_left_inj h1 hN.le (one_div_pos.mpr hψ).ne',
    Real.mul_rpow (Real.rpow_nonneg hw.le _) hT.le, ← Real.rpow_mul hw.le,
    mul_one_div_cancel hψ.ne', Real.rpow_one]
  unfold qx netW gK
  rw [Real.rpow_add hN, Real.rpow_one]
  constructor
  · intro h
    rw [← h]; field_simp
  · intro h
    have : N ^ (1 / E.ψ) = Th E ^ (1 / E.ψ) * nu E * outR (atL E.P N) K / N := by
      rw [← h]; field_simp
    rw [this]; ring

theorem labour_clears {K : ℝ} (hK : 0 < K) : ∑ j, E.e j * nK E j K = LN E K :=
  (labour_clears_iff H hK (LN_pos H hK)).mpr rfl

/-- Household `j` supplies its share of labour. -/
theorem ehours_share {K : ℝ} (hK : 0 < K) (j : I) : E.e j * nK E j K = ell E j * LN E K := by
  have hw := (wK_pos H hK).le
  have hs : wK E K ^ E.ψ * Th E = LN E K := by
    rw [← supply_eq H hw]; exact labour_clears H hK
  unfold nK ell
  rw [ehours H hw, ← hs]
  field_simp [(Th_pos H).ne']

/-- Net pay is household `j`'s labour share of net wages. -/
theorem net_pay {K : ℝ} (hK : 0 < K) (j : I) :
    wK E K * E.e j * nK E j K = ell E j * (nu E * YH E K) := by
  rw [mul_assoc, ehours_share H hK]
  unfold wK netW
  have := (LN_pos H hK).ne'
  show nu E * YH E K / LN E K * (ell E j * LN E K) = _
  field_simp

theorem cost_share {K : ℝ} (hK : 0 < K) (j : I) :
    cost E.ψ (E.χ j) (nK E j K) = E.ψ / (1 + E.ψ) * (ell E j * (nu E * YH E K)) := by
  rw [← net_pay H hK j]
  exact cost_hrs H.ψ_pos (H.χ_pos j) (mul_nonneg (wK_pos H hK).le (H.e_nonneg j))

theorem nK_nonneg {K : ℝ} (hK : 0 < K) (j : I) : 0 ≤ nK E j K :=
  hrs_nonneg (H.χ_pos j) (mul_nonneg (wK_pos H hK).le (H.e_nonneg j))

theorem cost_nK_nonneg {K : ℝ} (hK : 0 < K) (j : I) : 0 ≤ cost E.ψ (E.χ j) (nK E j K) :=
  cost_nonneg H.ψ_pos (H.χ_pos j) (nK_nonneg H hK j)

/-! ### Output at chosen hours keeps the properties the chain uses -/

theorem N1_mono {K K' : ℝ} (hK : 0 < K) (h : K ≤ K') : N1 E K ≤ N1 E K' := by
  refine Real.rpow_le_rpow (c1_pos H hK).le ?_ (one_div_pos.mpr (sub_pos.mpr (r1_lt H))).le
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hK.le h (theta_mem H).1.le)
    (mul_pos (gK_pos H) (D1_pos H.reg)).le

theorem N2_mono {K K' : ℝ} (hK : 0 < K) (h : K ≤ K') : N2 E K ≤ N2 E K' := by
  refine Real.rpow_le_rpow (c2_pos H hK).le ?_ (one_div_pos.mpr (sub_pos.mpr (r2_lt H))).le
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hK.le h H.reg.α_pos.le)
    (mul_pos (gK_pos H) (D2_pos H.reg)).le

/-- **Labour never falls as capital rises.** -/
theorem LN_mono {K K' : ℝ} (hK : 0 < K) (h : K ≤ K') : LN E K ≤ LN E K' :=
  min_le_min (N1_mono H hK h) (N2_mono H hK h)

theorem YH_mono {K K' : ℝ} (hK : 0 < K) (h : K ≤ K') : YH E K ≤ YH E K' := by
  rw [YH_eq H hK, YH_eq H (lt_of_lt_of_le hK h)]
  exact div_le_div_of_nonneg_right
    (Real.rpow_le_rpow (LN_pos H hK).le (LN_mono H hK h) (by linarith [qx_gt H])) (gK_pos H).le

theorem LN_contOn : ContinuousOn (LN E) (Ioi 0) := by
  have h1 : ContinuousOn (N1 E) (Ioi 0) := by
    refine ContinuousOn.rpow_const (continuousOn_const.mul
      (continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt hx))) fun x hx => Or.inl ?_
    exact (c1_pos H hx).ne'
  have h2 : ContinuousOn (N2 E) (Ioi 0) := by
    refine ContinuousOn.rpow_const (continuousOn_const.mul
      (continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt hx))) fun x hx => Or.inl ?_
    exact (c2_pos H hx).ne'
  exact h1.inf h2

theorem YH_contOn : ContinuousOn (YH E) (Ioi 0) := by
  refine ContinuousOn.congr (f := fun K => LN E K ^ qx E / gK E)
    (((LN_contOn H).rpow_const fun x hx => Or.inl (LN_pos H hx).ne').div_const _)
    fun K hK => YH_eq H hK

end Market

/-- A branch's output per unit of capital falls with capital when its
exponent is at most one. -/
theorem branch_ratio {c a q r K K' : ℝ} (hc : 0 < c) (hqr : r < q)
    (h : a * q ≤ q - r) (hK : 0 < K) (hKK : K ≤ K') :
    ((c * K' ^ a) ^ (1 / (q - r))) ^ q / K' ≤ ((c * K ^ a) ^ (1 / (q - r))) ^ q / K := by
  have hd : 0 < q - r := by linarith
  have e : ∀ {x : ℝ}, 0 < x → ((c * x ^ a) ^ (1 / (q - r))) ^ q / x
      = c ^ (1 / (q - r) * q) * x ^ (a * (1 / (q - r) * q) - 1) := by
    intro x hx
    have hxa := (Real.rpow_pos_of_pos hx a).le
    rw [← Real.rpow_mul (mul_nonneg hc.le hxa), Real.mul_rpow hc.le hxa, ← Real.rpow_mul hx.le,
      Real.rpow_sub_one hx.ne']
    ring
  rw [e hK, e (lt_of_lt_of_le hK hKK)]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hK hKK ?_)
    (Real.rpow_nonneg hc.le _)
  have : a * (1 / (q - r) * q) = a * q / (q - r) := by ring
  rw [this, sub_nonpos, div_le_one hd]
  exact h

theorem min_rpow {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q) :
    min a b ^ q = min (a ^ q) (b ^ q) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (Real.rpow_le_rpow ha h hq)]
  · rw [min_eq_right h, min_eq_right (Real.rpow_le_rpow hb h hq)]

section Ratio

variable {E : HEcon I κ J} (H : HReg E)
include H

/-- **Output per unit of capital falls with capital, at chosen hours too.** -/
theorem YH_ratio_anti {K K' : ℝ} (hK : 0 < K) (hKK : K ≤ K') : YH E K' / K' ≤ YH E K / K := by
  have hK' : 0 < K' := lt_of_lt_of_le hK hKK
  have hq := qx_gt H
  obtain ⟨hθ0, hθ1⟩ := theta_mem H
  have e : ∀ {x : ℝ}, 0 < x →
      YH E x / x = min (N1 E x ^ qx E / x) (N2 E x ^ qx E / x) / gK E := by
    intro x hx
    rw [YH_eq H hx, min_div_div_right hx.le]
    unfold LN
    rw [min_rpow (N1_pos H hx).le (N2_pos H hx).le (by linarith)]
    ring
  rw [e hK, e hK']
  refine div_le_div_of_nonneg_right (min_le_min ?_ ?_) (gK_pos H).le
  · refine branch_ratio (mul_pos (gK_pos H) (D1_pos H.reg)) (r1_lt H) ?_ hK hKK
    rw [r1_eq H]; nlinarith
  · refine branch_ratio (mul_pos (gK_pos H) (D2_pos H.reg)) (r2_lt H) ?_ hK hKK
    unfold r2
    nlinarith [H.reg.α_lt_one, H.reg.γ_pos]

end Ratio

/-! ## The chain's economy at chosen hours -/

section Chain

variable (E : HEcon I κ J)

/-- The share of output that covers the cost of work. -/
noncomputable def workShare : ℝ := nu E * (E.ψ / (1 + E.ψ))

/-- **The single chain's economy whose output is output at chosen hours**,
and whose levy adds the cost of work to the institution's levy. -/
noncomputable def toEcon : Econ I κ J where
  P := E.P
  σ := E.σ
  ℓ := ell E
  Y := YH E
  lam := fun t => E.lam t + workShare E
  shi := E.shi

/-- **The conditions that stay assumed**: tastes over time, the levy's
bound, and the capital range. Nothing here speaks of the labour market. -/
structure HRange (m M ρlo k lbar : ℝ) : Prop where
  σ_pos : ∀ i, 0 < E.σ i
  σ_ne_one : ∀ i, E.σ i ≠ 1
  m_pos : 0 < m
  m_le : m ≤ E.P.K0
  le_M : E.P.K0 ≤ M
  ρlo_pos : 0 < ρlo
  k_lt_one : k < 1
  hk : ∀ i R, retG (capI (toEcon E)) M ≤ R → R ≤ retG (capI (toEcon E)) m →
    E.P.β i * R ^ (1 - E.σ i) ≤ k
  hρ : ∀ i R, retG (capI (toEcon E)) M ≤ R → R ≤ retG (capI (toEcon E)) m →
    ρlo ≤ rhoR E.P E.σ i R
  lam_nonneg : ∀ t, 0 ≤ E.lam t
  lam_le : ∀ t, E.lam t ≤ lbar
  levy : lbar - E.τ < nu E / (1 + E.ψ)
  shi_ge : ∀ i, k ^ (1 / E.σ i) ≤ E.shi
  shi_lt : E.shi < 1
  top : E.shi * ((1 - E.P.γ) * YH E M + (1 - E.P.δ) * M) ≤ M
  bot : m ≤ ρlo / (1 + ρlo) / gmax (toEcon E)
    * ((1 - E.P.γ - (lbar + workShare E)) * YH E m + (1 - E.P.δ) * m)

end Chain

section Main

variable {E : HEcon I κ J} (H : HReg E)
include H

theorem one_add_psi : 0 < 1 + E.ψ := by linarith [H.ψ_pos]

/-- Net wages less the cost of work, as a share of output. -/
theorem workShare_eq : nu E - workShare E = nu E / (1 + E.ψ) := by
  have := (one_add_psi H).ne'
  unfold workShare; field_simp; ring

theorem workShare_nonneg : 0 ≤ workShare E :=
  mul_nonneg (nu_pos H).le (div_nonneg H.ψ_pos.le (one_add_psi H).le)

/-- **The reduction (PROVED).** The economy with chosen hours meets every
condition of the single chain once the range conditions hold. The output
conditions (positive, increasing, continuous, falling return) are derived. -/
theorem toEcon_ohyp {m M ρlo k lbar : ℝ} (G : HRange E m M ρlo k lbar) :
    OHyp (toEcon E) m M ρlo k (lbar + workShare E) := by
  have hδ : 0 ≤ 1 - E.P.δ := by linarith [H.reg.δ_le_one]
  have hα := H.reg.α_pos
  have hws := workShare_nonneg H
  have hwe := workShare_eq H
  have hF : capI (toEcon E) = fun K => E.P.α * YH E K + (1 - E.P.δ) * K := rfl
  refine ⟨⟨⟨H.reg, fun {K} hK => ?_, fun {K K'} hK h => ?_, ?_, fun {K K'} hK h => ?_, G.σ_pos,
    G.σ_ne_one, G.m_pos, G.m_le, G.le_M, G.ρlo_pos,
    fun i R h1 h2 => lt_of_le_of_lt (G.hk i R h1 h2) G.k_lt_one, G.hρ⟩, G.k_lt_one, G.hk⟩,
    fun hK => YH_pos H hK, fun hK h => YH_mono H hK h, YH_contOn H, H.δ_nonneg, ell_nonneg H,
    ell_sum H, fun t => add_nonneg (G.lam_nonneg t) hws,
    fun t => add_le_add (G.lam_le t) le_rfl, ?_, G.shi_ge, G.shi_lt, G.top, G.bot⟩
  · rw [hF]
    have := mul_pos hα (YH_pos H hK)
    have := mul_nonneg hδ hK.le
    show 0 < E.P.α * YH E K + (1 - E.P.δ) * K
    linarith
  · rw [hF]
    exact add_le_add (mul_le_mul_of_nonneg_left (YH_mono H hK h) hα.le)
      (mul_le_mul_of_nonneg_left h hδ)
  · rw [hF]
    exact (continuousOn_const.mul (YH_contOn H)).add (continuousOn_const.mul continuousOn_id)
  · have e : ∀ {x : ℝ}, 0 < x → retG (capI (toEcon E)) x
        = E.P.α * (YH E x / x) + (1 - E.P.δ) := by
      intro x hx
      rw [hF]; unfold retG; field_simp
    rw [e hK, e (lt_of_lt_of_le hK h)]
    have := mul_le_mul_of_nonneg_left (YH_ratio_anti H hK h) hα.le
    linarith
  · show E.P.α + E.P.γ + (lbar + workShare E) < 1
    have := G.levy
    rw [← hwe] at this
    unfold nu at this
    linarith

/-- Household `j`'s claim on the chain's net wages is its net pay, less the
cost of work, less its share of the rest of the levy. -/
theorem wage_reading (L : ℕ → ℝ) (t : ℕ) (hK : 0 < L t) (j : I) :
    (toEcon E).ℓ j * WwL (toEcon E) L t
      = wK E (L t) * E.e j * nK E j (L t) - cost E.ψ (E.χ j) (nK E j (L t))
        - ell E j * ((E.lam t - E.τ) * YH E (L t)) := by
  have h1 := (one_add_psi H).ne'
  rw [cost_share H hK, net_pay H hK]
  show ell E j * (((1 - E.P.γ - (E.lam t + workShare E)) * YH E (L t) + (1 - E.P.δ) * L t)
    - (E.P.α * YH E (L t) + (1 - E.P.δ) * L t)) = _
  unfold workShare
  have e : 1 - E.P.γ = nu E + E.P.α + E.τ := by unfold nu; ring
  rw [e]
  field_simp
  ring

end Main

/-! ## Households choose consumption and hours together -/

/-- CRRA utility rises with its argument. -/
theorem crra_mono {σ x c : ℝ} (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hx : 0 < x) (h : x ≤ c) :
    CrraGeneralSigma.crraUtility σ x ≤ CrraGeneralSigma.crraUtility σ c := by
  have hc : 0 < c := lt_of_lt_of_le hx h
  obtain ⟨hp, hg⟩ := CrraGeneralSigma.crra_supergradient_general hσ hσ1 hc
  have := hg x hx
  nlinarith

section Path

variable (E : HEcon I κ J) (L : ℕ → ℝ)

/-- Household `j`'s hours at date `t`. -/
noncomputable def hoursP (j : I) (t : ℕ) : ℝ := nK E j (L t)

/-- Household `j`'s consumption: the chain's consumption plus the cost of work. -/
noncomputable def consP (j : I) (t : ℕ) : ℝ :=
  cjL (toEcon E) L j t + cost E.ψ (E.χ j) (hoursP E L j t)

/-- The part of the levy charged by labour share, for household `j`. -/
noncomputable def headP (j : I) (t : ℕ) : ℝ := ell E j * ((E.lam t - E.τ) * YH E (L t))

/-- What household `j` owes: the levy on its wages plus its head charge. -/
noncomputable def duesP (j : I) (t : ℕ) : ℝ :=
  E.τ / (1 - E.P.α - E.P.γ) * grossW E (L t) (LN E (L t)) * E.e j * hoursP E L j t + headP E L j t

/-- Discounted CRRA utility of consumption net of the cost of work. -/
noncomputable def utilH (j : I) (c n : ℕ → ℝ) (T : ℕ) : ℝ :=
  utilC (E.σ j) (E.P.β j) (fun t => c t - cost E.ψ (E.χ j) (n t)) T

end Path

/-- **A plan** of consumption, hours and claims is feasible for household `j`
up to `T`: it starts with the household's claims, never borrows, hours are
never negative, consumption exceeds the cost of work, and each budget holds
at the return and the net wage of the date. -/
structure Feasible (E : HEcon I κ J) (L : ℕ → ℝ) (j : I) (T : ℕ) (c n F : ℕ → ℝ) : Prop where
  start : F 0 = E.P.x0 j * E.P.K0
  claims : ∀ t, 0 ≤ F t
  hours : ∀ t, t < T → 0 ≤ n t
  above : ∀ t, t < T → cost E.ψ (E.χ j) (n t) < c t
  budget : ∀ t, t < T → c t + F (t + 1)
    = RL1 (toEcon E) L t * F t + wK E (L t) * E.e j * n t - headP E L j t

/-- **Consumption and hours are chosen together (PROVED).** On an
equilibrium path, no feasible plan of consumption, hours and claims gives
household `j` more discounted utility over the first `T` dates, up to the
chain's tail, which tends to zero. -/
theorem hours_plan_optimal {E : HEcon I κ J} (H : HReg E) (hσ : ∀ i, 0 < E.σ i)
    (hσ1 : ∀ i, E.σ i ≠ 1) {L : ℕ → ℝ} (hP : OneProps (toEcon E) L) (j : I) (T : ℕ)
    {c n F : ℕ → ℝ} (hF : Feasible E L j T c n F) :
    utilH E j c n T ≤ utilH E j (consP E L j) (hoursP E L j) T + tailJ (toEcon E) L j T := by
  obtain ⟨hstart, hplan, hall⟩ := hP
  have hL : ∀ t, 0 < L t := fun t => (hall t).1
  set v : ℝ → ℝ := cost E.ψ (E.χ j) with hv
  set y : ℕ → ℝ := fun t => wK E (L t) * E.e j with hy
  -- what the household gains by moving to its best hours
  set sl : ℕ → ℝ := fun t =>
    (y t * hoursP E L j t - v (hoursP E L j t)) - (y t * n t - v (n t)) with hsl
  have hsl0 : ∀ t, t < T → 0 ≤ sl t := fun t ht => by
    have := (hrs_best H.ψ_pos (H.χ_pos j) (mul_nonneg (wK_pos H (hL t)).le (H.e_nonneg j))
      (hF.hours t ht)).1
    exact sub_nonneg.mpr this
  have hopt := (hplan j).2 T (fun t => c t - v (n t) + sl t) F
    (by rw [hF.start, hstart j]; rfl) hF.claims
    (fun t ht => by have := hF.above t ht; have := hsl0 t ht; simp only [hv]; linarith)
    (fun t ht => by
      have hb := hF.budget t ht
      have hw := wage_reading H L t (hL t) j
      rw [hw]
      simp only [hsl, hy, hv, hoursP]
      unfold headP at hb
      linarith)
  have h1 : utilH E j c n T ≤ utilC (E.σ j) (E.P.β j) (fun t => c t - v (n t) + sl t) T := by
    unfold utilH utilC
    refine Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ?_
      (pow_nonneg (H.reg.β_pos j).le t)
    have ht' := Finset.mem_range.mp ht
    exact crra_mono (hσ j) (hσ1 j) (sub_pos.mpr (hF.above t ht'))
      (le_add_of_nonneg_right (hsl0 t ht'))
  have h2 : utilH E j (consP E L j) (hoursP E L j) T
      = utilC (E.σ j) (E.P.β j) (cjL (toEcon E) L j) T := by
    unfold utilH consP
    simp only [add_sub_cancel_right]
  rw [h2]
  exact h1.trans hopt

/-! ## What the economy delivers -/

/-- Everything the economy delivers on an equilibrium path when households
choose their hours. -/
def HoursProps [DecidableEq J] (E : HEcon I κ J) (L : ℕ → ℝ) : Prop :=
  (∀ j, FjL (toEcon E) L j 0 = E.P.x0 j * E.P.K0) ∧
  -- the plan over consumption and hours beats every feasible plan, up to a vanishing tail
  (∀ j, Tendsto (tailJ (toEcon E) L j) atTop (𝓝 0) ∧ ∀ T (c n F : ℕ → ℝ), Feasible E L j T c n F →
    utilH E j c n T ≤ utilH E j (consP E L j) (hoursP E L j) T + tailJ (toEcon E) L j T) ∧
  ∀ t,
    0 < L t ∧
    -- each household's hours are its one best choice at its net wage
    (∀ j n, 0 ≤ n →
      wK E (L t) * E.e j * n - cost E.ψ (E.χ j) n
        ≤ wK E (L t) * E.e j * hoursP E L j t - cost E.ψ (E.χ j) (hoursP E L j t) ∧
      (wK E (L t) * E.e j * n - cost E.ψ (E.χ j) n
        = wK E (L t) * E.e j * hoursP E L j t - cost E.ψ (E.χ j) (hoursP E L j t) →
        n = hoursP E L j t)) ∧
    -- the labour market clears, at one level of labour only
    (0 < LN E (L t) ∧ ∑ j, E.e j * hoursP E L j t = LN E (L t) ∧
      ∀ N, 0 < N → supply E (netW E (L t) N) = N → N = LN E (L t)) ∧
    -- output uses that labour, the wage is labour's marginal product, and pay is net of the levy
    (YH E (L t) = outR (atL E.P (LN E (L t))) (L t) ∧
      grossW E (L t) (LN E (L t)) = ComputeAugmentedProduction.wageC E.P.A E.P.α E.P.γ (L t)
        (LN E (L t)) (clearPC (atL E.P (LN E (L t))) (L t)).2 ∧
      wK E (L t) = (1 - E.τ / (1 - E.P.α - E.P.γ)) * grossW E (L t) (LN E (L t)) ∧
      0 < wK E (L t)) ∧
    -- capital is paid its share of output
    RL1 (toEcon E) L t * L t = E.P.α * YH E (L t) + (1 - E.P.δ) * L t ∧
    -- claims clear
    ∑ j, FjL (toEcon E) L j t = L t ∧
    -- every budget, in consumption, hours and claims
    (∀ j, consP E L j t + FjL (toEcon E) L j (t + 1)
      = RL1 (toEcon E) L t * FjL (toEcon E) L j t + wK E (L t) * E.e j * hoursP E L j t
        - headP E L j t) ∧
    -- hours are not negative and consumption exceeds the cost of work
    (∀ j, 0 ≤ hoursP E L j t ∧ cost E.ψ (E.χ j) (hoursP E L j t) < consP E L j t ∧
      0 < consP E L j t) ∧
    -- human wealth is the value of net pay less the cost of work
    (HhL (toEcon E) L (t + 1) = RL1 (toEcon E) L (t + 1) * (HhL (toEcon E) L t
        - ∑ j, (wK E (L t) * E.e j * hoursP E L j t - cost E.ψ (E.χ j) (hoursP E L j t)
          - headP E L j t)) ∧
      0 ≤ HhL (toEcon E) L t) ∧
    -- the two parts of the levy raise the levy
    (∑ j, duesP E L j t = E.lam t * YH E (L t)) ∧
    -- goods balance
    ((∑ j, consP E L j t) + L (t + 1) + E.lam t * YH E (L t) + E.P.γ * YH E (L t)
      = YH E (L t) + (1 - E.P.δ) * L t) ∧
    -- no borrowing with one curvature, labour with the most patient, and the start condition
    ((∀ i j, E.σ i = E.σ j) → CompleteLoopHouseholds.PatientLabour E.P (ell E) →
      (∀ j, 0 < ell E j → ell E j * (1 - 1 / gmax (toEcon E)) ≤ E.P.x0 j) →
      ∀ j, 0 ≤ FjL (toEcon E) L j t)

/-- The wage is labour's marginal product at the market's compute. -/
theorem grossW_marginal [DecidableEq J] {P : CanonicalPrimitives I κ J} (hP : Regular P)
    {K N : ℝ} (hK : 0 < K) (hN : 0 < N) :
    (1 - P.α - P.γ) * outR (atL P N) K / N
      = ComputeAugmentedProduction.wageC P.A P.α P.γ K N (clearPC (atL P N) K).2 := by
  rw [outR_market (atL_regular hP hN) hK]
  show (1 - P.α - P.γ) * (P.A * K ^ P.α * N ^ (1 - P.α - P.γ) * _ ^ P.γ) / N = _
  unfold ComputeAugmentedProduction.wageC
  rw [show (1 - P.α - P.γ) = (-P.α - P.γ) + 1 by ring, Real.rpow_add_one hN.ne']
  field_simp

/-- **The chain's properties, read with chosen hours (PROVED).** -/
theorem hoursProps_of [DecidableEq J] [Nonempty I] {E : HEcon I κ J} (H : HReg E)
    {m M ρlo k lbar : ℝ} (G : HRange E m M ρlo k lbar) {L : ℕ → ℝ}
    (hP : OneProps (toEcon E) L)
    (hc : ∀ j t, 0 < cjL (toEcon E) L j t) : HoursProps E L := by
  have hP' := hP
  obtain ⟨hstart, hplan, hall⟩ := hP
  refine ⟨hstart, fun j => ⟨(hplan j).1, fun T c n F hF =>
    hours_plan_optimal H G.σ_pos G.σ_ne_one hP' j T hF⟩, fun t => ?_⟩
  obtain ⟨hK, hclear, hbud, -, ⟨hhum, hhn⟩, hgoods, -, hnb⟩ := hall t
  have hN := LN_pos H hK
  have hw := wK_pos H hK
  have hag := one_sub_ag_pos H
  have hread := wage_reading H L t hK
  have hsumW : WwL (toEcon E) L t = ∑ j, (wK E (L t) * E.e j * hoursP E L j t
      - cost E.ψ (E.χ j) (hoursP E L j t) - headP E L j t) := by
    have : ∑ j, (toEcon E).ℓ j * WwL (toEcon E) L t = WwL (toEcon E) L t := by
      rw [← Finset.sum_mul, show ∑ j, (toEcon E).ℓ j = 1 from ell_sum H, one_mul]
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => hread j
  have hhead : ∑ j, headP E L j t = (E.lam t - E.τ) * YH E (L t) := by
    unfold headP; rw [← Finset.sum_mul, ell_sum H, one_mul]
  have hcost : ∑ j, cost E.ψ (E.χ j) (hoursP E L j t) = workShare E * YH E (L t) := by
    have : ∀ j, cost E.ψ (E.χ j) (hoursP E L j t) = ell E j * (workShare E * YH E (L t)) :=
      fun j => by unfold hoursP; rw [cost_share H hK]; unfold workShare; ring
    simp only [this]
    rw [← Finset.sum_mul, ell_sum H, one_mul]
  refine ⟨hK, fun j n hn => hrs_best H.ψ_pos (H.χ_pos j)
      (mul_nonneg hw.le (H.e_nonneg j)) hn,
    ⟨hN, labour_clears H hK, fun N hN' h => (labour_clears_iff H hK hN').mp h⟩,
    ⟨rfl, grossW_marginal H.reg hK hN, ?_, hw⟩, ?_, hclear, fun j => ?_, fun j => ?_,
    ⟨by rw [← hsumW]; exact hhum, hhn⟩, ?_, ?_, hnb⟩
  · unfold wK netW grossW nu
    field_simp
  · unfold RL1 retG
    show (E.P.α * YH E (L t) + (1 - E.P.δ) * L t) / L t * L t = _
    field_simp
  · have h1 := hbud j
    rw [hread j] at h1
    unfold consP headP hoursP
    linarith
  · have h1 := cost_nK_nonneg H hK j
    have h2 := hc j t
    refine ⟨nK_nonneg H hK j, ?_, ?_⟩ <;> unfold consP hoursP <;> linarith
  · unfold duesP
    rw [Finset.sum_add_distrib, hhead]
    have : ∀ j, E.τ / (1 - E.P.α - E.P.γ) * grossW E (L t) (LN E (L t)) * E.e j * hoursP E L j t
        = ell E j * (E.τ * YH E (L t)) := fun j => by
      rw [mul_assoc]
      unfold hoursP
      rw [ehours_share H hK]
      unfold grossW YH
      field_simp
    simp only [this]
    rw [← Finset.sum_mul, ell_sum H]
    ring
  · have e : ∑ j, consP E L j t
        = (∑ j, cjL (toEcon E) L j t) + workShare E * YH E (L t) := by
      unfold consP; rw [Finset.sum_add_distrib, hcost]
    have hf : fL (toEcon E) L t
        = (1 - E.P.γ - (E.lam t + workShare E)) * YH E (L t) + (1 - E.P.δ) * L t := rfl
    rw [e]
    rw [hf] at hgoods
    linarith

/-- **The single chain with chosen hours (PROVED).** -/
theorem hours_chain_closes [DecidableEq J] [Nonempty I] {E : HEcon I κ J} (H : HReg E)
    {m M ρlo k lbar : ℝ} (G : HRange E m M ρlo k lbar) :
    ∃ L : ℕ → ℝ, IsOneEq (toEcon E) L m M ∧ HoursProps E L := by
  have HO := toEcon_ohyp H G
  obtain ⟨L, hEq, hh, hB⟩ := one_chain_exists HO
  refine ⟨L, hEq, hoursProps_of H G (oneProps_of HO hEq hh hB) fun j t => ?_⟩
  exact mul_pos (sub_pos.mpr (phiL_lt HO hEq j t)) (OmjL_pos HO hEq hh j t)

/-- **The chosen plan is itself feasible** when the household never borrows,
so it is a best feasible plan. -/
theorem chosen_feasible [DecidableEq J] {E : HEcon I κ J} {L : ℕ → ℝ} (hP : HoursProps E L)
    (j : I) (hnn : ∀ t, 0 ≤ FjL (toEcon E) L j t) (T : ℕ) :
    Feasible E L j T (consP E L j) (hoursP E L j) (FjL (toEcon E) L j) := by
  obtain ⟨hstart, -, hall⟩ := hP
  refine ⟨hstart j, hnn, fun t _ => ?_, fun t _ => ?_, fun t _ => ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, h, -⟩ := hall t
    exact (h j).1
  · obtain ⟨-, -, -, -, -, -, -, h, -⟩ := hall t
    exact (h j).2.1
  · obtain ⟨-, -, -, -, -, -, h, -⟩ := hall t
    exact h j

/-! ## Hours stay below their level at the top of the range -/

/-- Hours never fall as capital rises, for every household. -/
theorem nK_mono {E : HEcon I κ J} (H : HReg E) {K K' : ℝ} (hK : 0 < K) (h : K ≤ K') (j : I) :
    nK E j K ≤ nK E j K' := by
  have hK' : 0 < K' := lt_of_lt_of_le hK h
  rcases (H.e_nonneg j).eq_or_lt with h0 | hpos
  · unfold nK hoursAt
    rw [← h0, mul_zero, mul_zero]
  · have h1 := ehours_share H hK j
    have h2 := ehours_share H hK' j
    have := mul_le_mul_of_nonneg_left (LN_mono H hK h) (ell_nonneg H j)
    rw [← h1, ← h2] at this
    exact le_of_mul_le_mul_left this hpos

/-- On a path in the range, hours never exceed hours at the top of the
range. So any daily limit on hours above that level never binds. -/
theorem hours_le_top {E : HEcon I κ J} (H : HReg E) {m M : ℝ} (hm : 0 < m) {L : ℕ → ℝ}
    (hEq : IsOneEq (toEcon E) L m M) (j : I) (t : ℕ) : hoursP E L j t ≤ nK E j M :=
  nK_mono H (lt_of_lt_of_le hm (hEq.2.1 t).1) (hEq.2.1 t).2 j

/-! ## The milestone chain with chosen hours -/

/-- The milestone chain at date `t` on the path `L`, with labour, output,
compute and pay all at the hours households choose. -/
def HoursChainAt [DecidableEq J] (E : HEcon I κ J) (u : ℝ) (x0 : InstitutionalState)
    (d : ℕ → Disturbance) (L : ℕ → ℝ) (t : ℕ) : Prop :=
  -- Events, Evidence, Recognition
  instPath x0 d (t + 1) = successorState (instPath x0 d t)
    (maintenanceAction (instPath x0 d t)) (d t) ∧
  KEvidence (instPath x0 d t) ∧
  ((instPath x0 d t).spec = x0.spec ∧
    InteroperableUnder (instPath x0 d t).standard (instPath x0 d t).spec
      (instPath x0 d t).financingSpec) ∧
  -- Contracts: what each household owes adds up to the levy, and nobody is owed
  -- anything when the levy is at least the part on wages
  (∑ j, duesP E L j t = lamI u x0 d t * YH E (L t) ∧
    (E.τ ≤ lamI u x0 d t → ∀ j, 0 ≤ duesP E L j t)) ∧
  -- Financing
  (lamI u x0 d t * YH E (L t)
    = u * YH E (L t) * ((4 * adminCost (instPath x0 d t) : ℕ) : ℝ)) ∧
  -- Production: compute clears at the market price given chosen labour, and earns its rent
  (ClearsAt (atL E.P (LN E (L t))) (L t) (clearPC (atL E.P (LN E (L t))) (L t)).1
      (clearPC (atL E.P (LN E (L t))) (L t)).2 ∧
    (clearPC (atL E.P (LN E (L t))) (L t)).1 * (clearPC (atL E.P (LN E (L t))) (L t)).2
      = E.P.γ * YH E (L t) ∧
    0 ≤ rent (atL E.P (LN E (L t))) (L t) ∧
    (0 < rent (atL E.P (LN E (L t))) (L t) ↔
      ¬ computeAt (atL E.P (LN E (L t))) (L t) ≤ capTot E.P)) ∧
  -- Household income: pay net of the whole levy exceeds the cost of work
  0 < ∑ j, (wK E (L t) * E.e j * hoursP E L j t - cost E.ψ (E.χ j) (hoursP E L j t)
    - headP E L j t) ∧
  -- the institution
  (InstitutionalViability (instPath x0 d t) ∧
    instPath x0 d t ∈ OWRV.RecursiveViability.Kern institutionalSys) ∧
  -- Settlement: goods balance with the levy and compute at the market price
  ((∑ j, consP E L j t) + L (t + 1) + lamI u x0 d t * YH E (L t)
      + (clearPC (atL E.P (LN E (L t))) (L t)).1 * (clearPC (atL E.P (LN E (L t))) (L t)).2
    = YH E (L t) + (1 - E.P.δ) * L t)

theorem hours_chain_of_props [DecidableEq J] {E : HEcon I κ J} (H : HReg E)
    {m M ρlo k lbar : ℝ} (G : HRange E m M ρlo k lbar) {u : ℝ} {x0 : InstitutionalState}
    {d : ℕ → Disturbance} (hlam : E.lam = lamI u x0 d) (hx0 : InstitutionalViability x0)
    {L : ℕ → ℝ} (hP : HoursProps E L) (t : ℕ) : HoursChainAt E u x0 d L t := by
  obtain ⟨-, -, hall⟩ := hP
  obtain ⟨hK, -, ⟨hN, -, -⟩, -, -, -, -, -, -, hdues, hgoods, -⟩ := hall t
  have hαγ : E.P.α + E.P.γ < 1 := by linarith [one_sub_ag_pos H]
  have hPt := atL_regular H.reg hN
  obtain ⟨hc, -, -, hnn, hrent⟩ := clearing_at hPt hK
  have hshare : (clearPC (atL E.P (LN E (L t))) (L t)).1
      * (clearPC (atL E.P (LN E (L t))) (L t)).2 = E.P.γ * YH E (L t) :=
    compute_share hPt hαγ hK
  have hviab := instPath_viable x0 hx0 d t
  refine ⟨rfl, hviab.1, ⟨CompleteLoopChain.spec_instPath x0 d t, hviab.2.1.2.2.2.2.1⟩,
    ⟨by rw [← hlam]; exact hdues, fun hτ j => ?_⟩, ?_,
    ⟨hc, hshare, hnn, hrent⟩, ?_, ⟨hviab, viable_subset_kernel hviab⟩, ?_⟩
  · rw [← hlam] at hτ
    have hag := one_sub_ag_pos H
    have hw : 0 < grossW E (L t) (LN E (L t)) :=
      div_pos (mul_pos hag (outN_pos H hK hN)) hN
    exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg H.τ_nonneg hag.le) hw.le)
      (H.e_nonneg j)) (nK_nonneg H hK j)) (mul_nonneg (ell_nonneg H j)
      (mul_nonneg (sub_nonneg.mpr hτ) (YH_pos H hK).le))
  · unfold lamI
    show u * ((4 * adminCost (instPath x0 d t) : ℕ) : ℝ) * _ = _
    ring
  · have e : ∀ j, wK E (L t) * E.e j * hoursP E L j t - cost E.ψ (E.χ j) (hoursP E L j t)
        - headP E L j t = ell E j * WwL (toEcon E) L t := fun j => (wage_reading H L t hK j).symm
    simp only [e]
    rw [← Finset.sum_mul, ell_sum H, one_mul]
    have hY := YH_pos H hK
    have h1 := G.levy
    have h2 := G.lam_le t
    rw [← workShare_eq H] at h1
    have h3 : 0 < (1 - E.P.γ - (E.lam t + workShare E) - E.P.α) * YH E (L t) :=
      mul_pos (by unfold nu at h1; linarith) hY
    show 0 < ((1 - E.P.γ - (E.lam t + workShare E)) * YH E (L t) + (1 - E.P.δ) * L t)
      - (E.P.α * YH E (L t) + (1 - E.P.δ) * L t)
    linarith
  · rw [hshare, ← hlam]
    exact hgoods

/-- **The milestone chain with chosen hours (PROVED).** -/
theorem hours_chain_milestone [DecidableEq J] [Nonempty I] {E : HEcon I κ J} (H : HReg E)
    {m M ρlo k lbar : ℝ} (G : HRange E m M ρlo k lbar) {u : ℝ} {x0 : InstitutionalState}
    {d : ℕ → Disturbance} (hlam : E.lam = lamI u x0 d) (hx0 : InstitutionalViability x0) :
    ∃ L : ℕ → ℝ, IsOneEq (toEcon E) L m M ∧ HoursProps E L ∧ ∀ t, HoursChainAt E u x0 d L t := by
  obtain ⟨L, hEq, hP⟩ := hours_chain_closes H G
  exact ⟨L, hEq, hP, hours_chain_of_props H G hlam hx0 hP⟩

/-! ## A wage levy lowers hours and output -/

/-- The same economy with another wage levy rate. -/
def withTau (E : HEcon I κ J) (τ' : ℝ) : HEcon I κ J := { E with τ := τ' }

theorem withTau_reg {E : HEcon I κ J} (H : HReg E) {τ' : ℝ} (h0 : 0 ≤ τ')
    (h1 : τ' < 1 - E.P.α - E.P.γ) : HReg (withTau E τ') :=
  { reg := H.reg, δ_nonneg := H.δ_nonneg, ψ_pos := H.ψ_pos, e_nonneg := H.e_nonneg,
    works := H.works, χ_pos := H.χ_pos, τ_nonneg := h0, wage_room := h1 }

/-- **A higher wage levy lowers labour, output and every worker's hours at
every capital level (PROVED).** With fixed labour none of them would move. -/
theorem wage_levy_lowers {E : HEcon I κ J} (H : HReg E) {τ' : ℝ} (h : E.τ < τ')
    (h1 : τ' < 1 - E.P.α - E.P.γ) {K : ℝ} (hK : 0 < K) :
    LN (withTau E τ') K < LN E K ∧ YH (withTau E τ') K < YH E K ∧
      ∀ j, 0 < E.e j → nK (withTau E τ') j K < nK E j K := by
  have H' := withTau_reg H (le_trans H.τ_nonneg h.le) h1
  have hg : gK (withTau E τ') < gK E := by
    unfold gK
    refine mul_lt_mul_of_pos_left ?_ (Real.rpow_pos_of_pos (Th_pos H) _)
    show 1 - E.P.α - E.P.γ - τ' < 1 - E.P.α - E.P.γ - E.τ
    linarith
  have hN : LN (withTau E τ') K < LN E K := by
    have a1 : N1 (withTau E τ') K < N1 E K := by
      refine Real.rpow_lt_rpow (c1_pos H' hK).le ?_ (one_div_pos.mpr (sub_pos.mpr (r1_lt H')))
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hg (D1_pos H.reg))
        (Real.rpow_pos_of_pos hK _)
    have a2 : N2 (withTau E τ') K < N2 E K := by
      refine Real.rpow_lt_rpow (c2_pos H' hK).le ?_ (one_div_pos.mpr (sub_pos.mpr (r2_lt H')))
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hg (D2_pos H.reg))
        (Real.rpow_pos_of_pos hK _)
    exact min_lt_min a1 a2
  have hN' := LN_pos H' hK
  refine ⟨hN, ?_, fun j hj => ?_⟩
  · have e1 : YH (withTau E τ') K = outR (atL E.P (LN (withTau E τ') K)) K := rfl
    rw [e1]
    unfold YH
    rw [outR_atL H.reg hK hN', outR_atL H.reg hK (LN_pos H hK)]
    have hr1 : 0 < r1 E.P := by rw [r1_eq H]; linarith [(theta_mem H).2]
    have hr2 : 0 < r2 E.P := one_sub_ag_pos H
    exact min_lt_min
      (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hN'.le hN hr1)
        (mul_pos (D1_pos H.reg) (Real.rpow_pos_of_pos hK _)))
      (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hN'.le hN hr2)
        (mul_pos (D2_pos H.reg) (Real.rpow_pos_of_pos hK _)))
  · have e1 : E.e j * nK (withTau E τ') j K = ell E j * LN (withTau E τ') K :=
      ehours_share H' hK j
    have e2 := ehours_share H hK j
    have hl : 0 < ell E j := div_pos (eff_pos H hj) (Th_pos H)
    have := mul_lt_mul_of_pos_left hN hl
    rw [← e1, ← e2] at this
    exact lt_of_mul_lt_mul_left this hj.le

/-! ## The fixed-labour chain is the limit of no response -/

/-- As the response of hours to pay goes to zero, hours at any positive pay
go to one and the share of output that covers work goes to zero. -/
theorem fixed_hours_limit {χ y : ℝ} (hχ : 0 < χ) (hy : 0 < y) (ν : ℝ) :
    Tendsto (fun ψ : ℝ => hrs ψ χ y) (𝓝 0) (𝓝 1) ∧
      Tendsto (fun ψ : ℝ => ν * (ψ / (1 + ψ))) (𝓝 0) (𝓝 0) := by
  constructor
  · have h : ContinuousAt (fun ψ : ℝ => (y / χ) ^ ψ) 0 :=
      Real.continuousAt_const_rpow (div_pos hy hχ).ne'
    simpa [hrs, ContinuousAt] using h
  · have h : ContinuousAt (fun ψ : ℝ => ν * (ψ / (1 + ψ))) 0 :=
      continuousAt_const.mul (continuousAt_id.div (continuousAt_const.add continuousAt_id)
        (by norm_num))
    simpa [ContinuousAt] using h

/-! ## NEGATIVE: preferences where wealth moves hours -/

/-- **NEGATIVE: drop utility over consumption net of the cost of work.**
With log utility of consumption and leisure (Stage 1003), a household with
other income `1/2` works `1/4` of the day at wage one, and one with none
works `1/2`. So hours that depend on the wage alone need this preference. -/
theorem wealth_moves_hours_NEGATIVE :
    LabourAllTypes.lopt 1 0 1 = 1 / 2 ∧ LabourAllTypes.lopt 1 (1 / 2) 1 = 1 / 4 := by
  constructor <;> norm_num [LabourAllTypes.lopt, LabourChoice.lstar]

/-! ## Witness -/

/-- The witness economy's primitives. -/
noncomputable def witP : CanonicalPrimitives (Fin 3) (Fin 1) (Fin 1) where
  β := ![1 / 16, 1 / 8, 1 / 8]
  A := 12
  α := 1 / 4
  γ := 1 / 2
  δ := 1 / 2
  lam := 1
  Lbar := 1
  K0 := 1
  x0 := ![1 / 5, 1 / 5, 3 / 5]
  q := fun _ => 6
  a := fun _ => 1
  cap := fun _ => 16
  retainedRate := 0
  floorRate := 0

theorem witP_regular : Regular witP where
  β_pos := fun i => by fin_cases i <;> norm_num [witP]
  A_pos := by norm_num [witP]
  α_pos := by norm_num [witP]
  α_lt_one := by norm_num [witP]
  δ_le_one := by norm_num [witP]
  K0_pos := by norm_num [witP]
  x0_pos := fun i => by fin_cases i <;> norm_num [witP]
  x0_sum := by norm_num [witP, Fin.sum_univ_three]
  Lbar_pos := by norm_num [witP]
  γ_pos := by norm_num [witP]
  γ_lt_one := by norm_num [witP]
  unitCost_pos := by norm_num [witP, JointComputeFactorChoice.unitCost]
  cap_nonneg := fun _ => by norm_num [witP]
  cap_pos := by norm_num [witP]

/-- **The witness economy.** An impatient owner who cannot work, and two
patient workers with efficiency `1` and `2`. Curvature is `2`, hours respond
one for one to pay, the wage levy is `1/8` of output, and the institution's
levy is the canonical institution's at rate `u`. -/
noncomputable def witH (u : ℝ) (d : ℕ → Disturbance) : HEcon (Fin 3) (Fin 1) (Fin 1) where
  P := witP
  σ := fun _ => 2
  e := ![0, 1, 2]
  χ := fun _ => 15 / 2
  ψ := 1
  τ := 1 / 8
  lam := lamI u canonicalInstitutionalState d
  shi := 1 / 4

theorem witH_reg (u : ℝ) (d : ℕ → Disturbance) : HReg (witH u d) where
  reg := witP_regular
  δ_nonneg := by norm_num [witH, witP]
  ψ_pos := by norm_num [witH]
  e_nonneg := fun j => by fin_cases j <;> norm_num [witH]
  works := ⟨1, by norm_num [witH]⟩
  χ_pos := fun _ => by norm_num [witH]
  τ_nonneg := by norm_num [witH]
  wage_room := by norm_num [witH, witP]

theorem witH_Th (u : ℝ) (d : ℕ → Disturbance) : Th (witH u d) = 2 / 3 := by
  norm_num [Th, eff, witH, Fin.sum_univ_three]

theorem witH_ell (u : ℝ) (d : ℕ → Disturbance) : ell (witH u d) = ![0, 1 / 5, 4 / 5] := by
  funext j
  unfold ell
  rw [witH_Th]
  fin_cases j <;> norm_num [eff, witH]

theorem witH_gK (u : ℝ) (d : ℕ → Disturbance) : gK (witH u d) = 1 / 12 := by
  unfold gK nu
  rw [witH_Th]
  norm_num [witH, witP]

/-- At capital `b³`, with `b ≤ 4`, labour is `b` and output is `12 b²`. -/
theorem witH_cube (u : ℝ) (d : ℕ → Disturbance) {b : ℝ} (hb : 0 < b) (hb4 : b ≤ 4) :
    LN (witH u d) (b ^ 3) = b ∧ YH (witH u d) (b ^ 3) = 12 * b ^ 2 := by
  have H := witH_reg u d
  have hK : (0 : ℝ) < b ^ 3 := by positivity
  have h4 : (0 : ℝ) < b ^ 4 := by positivity
  have hD1 : D1 witP = 12 := by
    unfold D1 uc JointComputeFactorChoice.unitCost
    norm_num [witP]
  have hD2 : D2 witP = 48 := by
    unfold D2 capTot
    have : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
      rw [show (16 : ℝ) = 4 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    show (12 : ℝ) * (∑ _j : Fin 1, (16 : ℝ)) ^ (1 / 2 : ℝ) = 48
    simp only [Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul]
    rw [this]; norm_num
  have hhalf : (b ^ 3) ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) = b ^ 2 := by
    rw [← Real.mul_rpow hK.le hb.le, show b ^ 3 * b = (b ^ 2) ^ (2 : ℕ) by ring,
      ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
  have hquart : (b ^ 3) ^ (1 / 4 : ℝ) * b ^ (1 / 4 : ℝ) = b := by
    rw [← Real.mul_rpow hK.le hb.le, show b ^ 3 * b = b ^ (4 : ℕ) by ring,
      ← Real.rpow_natCast b 4, ← Real.rpow_mul hb.le]
    norm_num
  have hout : outR (atL witP b) (b ^ 3) = 12 * b ^ 2 := by
    rw [outR_atL witP_regular hK hb, hD1, hD2,
      show theta witP = 1 / 2 by norm_num [theta, witP],
      show r1 witP = 1 / 2 by norm_num [r1, witP],
      show r2 witP = 1 / 4 by norm_num [r2, witP], show witP.α = 1 / 4 from rfl,
      mul_assoc, hhalf, mul_assoc, hquart]
    exact min_eq_left (by nlinarith)
  have hLN : b = LN (witH u d) (b ^ 3) := by
    refine (clear_iff H hK hb).mp ?_
    show b ^ qx (witH u d) = gK (witH u d) * outR (atL witP b) (b ^ 3)
    rw [witH_gK, hout, show qx (witH u d) = (2 : ℕ) by norm_num [qx, witH], Real.rpow_natCast]
    ring
  refine ⟨hLN.symm, ?_⟩
  unfold YH
  rw [← hLN]
  exact hout

theorem witH_range {u : ℝ} {d : ℕ → Disturbance}
    (hl : ∀ t, 0 ≤ lamI u canonicalInstitutionalState d t ∧
      lamI u canonicalInstitutionalState d t ≤ 1 / 8) :
    HRange (witH u d) (1 / 262144) 8 (1 / 56) (1 / 16) (1 / 8) := by
  have hYM : YH (witH u d) 8 = 48 := by
    have := (witH_cube u d (b := 2) (by norm_num) (by norm_num)).2
    norm_num at this; exact this
  have hYm : YH (witH u d) (1 / 262144) = 12 / 4096 := by
    have := (witH_cube u d (b := 1 / 64) (by norm_num) (by norm_num)).2
    norm_num at this ⊢; exact this
  have hret : ∀ K, retG (capI (toEcon (witH u d))) K
      = (1 / 4 * YH (witH u d) K + (1 - 1 / 2) * K) / K := fun K => rfl
  have hM : retG (capI (toEcon (witH u d))) 8 = 2 := by rw [hret, hYM]; norm_num
  have hm : retG (capI (toEcon (witH u d))) (1 / 262144) = 385 / 2 := by
    rw [hret, hYm]; norm_num
  have hβ : ∀ i : Fin 3, 1 / 16 ≤ witP.β i ∧ witP.β i ≤ 1 / 8 := fun i => by
    fin_cases i <;> norm_num [witP]
  have hamin : amin (toEcon (witH u d)) = 1 / 2 := by norm_num [amin, toEcon, witH, witP]
  have hgmax : gmax (toEcon (witH u d)) = 8 / 3 := by
    rw [gmax, hamin]; norm_num [toEcon, witH]
  have hnu : nu (witH u d) = 1 / 8 := by norm_num [nu, witH, witP]
  have hws : workShare (witH u d) = 1 / 16 := by
    unfold workShare; rw [hnu]; norm_num [witH]
  refine ⟨fun _ => by norm_num [witH], fun _ => by norm_num [witH], by norm_num,
    by norm_num [witH, witP], by norm_num [witH, witP], by norm_num, by norm_num,
    fun i R h1 _ => ?_, fun i R h1 h2 => ?_, fun t => (hl t).1,
    fun t => (hl t).2, ?_, fun i => ?_, ?_, ?_, ?_⟩
  · rw [hM] at h1
    show witP.β i * R ^ (1 - (2 : ℝ)) ≤ 1 / 16
    rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, ← div_eq_mul_inv,
      div_le_iff₀ (by linarith)]
    linarith [(hβ i).2]
  · rw [hM] at h1
    rw [hm] at h2
    have hRp : 0 < R := by linarith
    unfold rhoR
    show (1 / 56 : ℝ) ≤ (witP.β i * R ^ (1 - (2 : ℝ))) ^ (1 / (2 : ℝ))
    rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
    have h3 : (1 / 3136 : ℝ) ≤ witP.β i * R⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hRp]; nlinarith [(hβ i).1]
    calc (1 / 56 : ℝ) = (1 / 3136) ^ (1 / (2 : ℝ)) := by
          rw [show (1 / 3136 : ℝ) = (1 / 56) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) h3 (by norm_num)
  · rw [hnu]; norm_num [witH]
  · show (1 / 16 : ℝ) ^ (1 / (2 : ℝ)) ≤ 1 / 4
    rw [show (1 / 16 : ℝ) = (1 / 4) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  · norm_num [witH]
  · rw [hYM]; norm_num [witH, witP]
  · rw [hgmax, hws, hYm]; norm_num [witH, witP]

/-- What the witness economy delivers on a path `L`: every property and the
milestone chain at every date; the owner who cannot work never does, both
workers work, and the second works twice the hours of the first; claims are
never negative, and the workers' are strictly positive; and every household's
own plan is feasible, so it is a best feasible plan. -/
def WitProps (u : ℝ) (d : ℕ → Disturbance) (L : ℕ → ℝ) : Prop :=
  IsOneEq (toEcon (witH u d)) L (1 / 262144) 8 ∧ HoursProps (witH u d) L ∧
  (∀ t, HoursChainAt (witH u d) u canonicalInstitutionalState d L t) ∧
  (∀ t, hoursP (witH u d) L 0 t = 0 ∧ 0 < hoursP (witH u d) L 1 t ∧
    hoursP (witH u d) L 2 t = 2 * hoursP (witH u d) L 1 t) ∧
  (∀ t, 0 ≤ FjL (toEcon (witH u d)) L 0 t ∧ 0 < FjL (toEcon (witH u d)) L 1 t ∧
    0 < FjL (toEcon (witH u d)) L 2 t) ∧
  ∀ j T, Feasible (witH u d) L j T (consP (witH u d) L j) (hoursP (witH u d) L j)
    (FjL (toEcon (witH u d)) L j)

theorem witH_props {u : ℝ} {d : ℕ → Disturbance}
    (hl : ∀ t, 0 ≤ lamI u canonicalInstitutionalState d t ∧
      lamI u canonicalInstitutionalState d t ≤ 1 / 8) : ∃ L : ℕ → ℝ, WitProps u d L := by
  have H := witH_reg u d
  have G := witH_range hl
  have HO := toEcon_ohyp H G
  obtain ⟨L, hEq, hh, hB⟩ := one_chain_exists HO
  have hO : OneProps (toEcon (witH u d)) L := oneProps_of HO hEq hh hB
  have hP : HoursProps (witH u d) L := hoursProps_of H G hO fun j t =>
    mul_pos (sub_pos.mpr (phiL_lt HO hEq j t)) (OmjL_pos HO hEq hh j t)
  have hell : (toEcon (witH u d)).ℓ = ![0, 1 / 5, 4 / 5] := witH_ell u d
  have hPL : CompleteLoopHouseholds.PatientLabour (toEcon (witH u d)).P (toEcon (witH u d)).ℓ := by
    rw [hell]
    intro j hj i
    fin_cases j
    · simp at hj
    · fin_cases i <;> norm_num [toEcon, witH, witP]
    · fin_cases i <;> norm_num [toEcon, witH, witP]
  have hgmax : gmax (toEcon (witH u d)) = 8 / 3 := by
    rw [gmax, show amin (toEcon (witH u d)) = 1 / 2 by norm_num [amin, toEcon, witH, witP]]
    norm_num [toEcon, witH]
  have hst : ∀ j, 0 < (toEcon (witH u d)).ℓ j → (toEcon (witH u d)).ℓ j
      * (1 - 1 / gmax (toEcon (witH u d))) < (toEcon (witH u d)).P.x0 j := by
    rw [hell, hgmax]
    intro j _
    fin_cases j <;> norm_num [toEcon, witH, witP]
  have hnn : ∀ j t, 0 ≤ FjL (toEcon (witH u d)) L j t := fun j t =>
    no_borrowing HO hEq hh (fun _ _ => rfl) hPL (fun i hi => (hst i hi).le) j t
  refine ⟨L, hEq, hP, hours_chain_of_props H G rfl canonical_institutional_viability hP,
    fun t => ?_, fun t => ⟨hnn 0 t, ?_, ?_⟩, fun j T => chosen_feasible hP j (hnn j) T⟩
  · have hK : 0 < L t := (hP.2.2 t).1
    have hN := LN_pos H hK
    have h1 := ehours_share H hK 1
    have h2 := ehours_share H hK 2
    rw [witH_ell] at h1 h2
    have e1 : (witH u d).e 1 = 1 := rfl
    have e2 : (witH u d).e 2 = 2 := rfl
    rw [e1] at h1
    rw [e2] at h2
    simp at h1 h2
    refine ⟨?_, ?_, ?_⟩
    · show hrs 1 (15 / 2) (wK (witH u d) (L t) * 0) = 0
      rw [mul_zero]; exact hrs_zero one_pos
    · show 0 < nK (witH u d) 1 (L t)
      linarith
    · show nK (witH u d) 2 (L t) = 2 * nK (witH u d) 1 (L t)
      linarith
  · have hj : 0 < (toEcon (witH u d)).ℓ 1 := by rw [hell]; norm_num
    exact claims_pos HO hEq hh (fun _ _ => rfl) hPL 1 hj (hst 1 hj) t
  · have hj : 0 < (toEcon (witH u d)).ℓ 2 := by rw [hell]; norm_num
    exact claims_pos HO hEq hh (fun _ _ => rfl) hPL 2 hj (hst 2 hj) t

/-- **Witness (PROVED, non-vacuity).** Along any disturbance path without a
cost surge the levy is `1/8` at every date, all of it on wages, and the
economy has a path with everything in `WitProps`. -/
theorem hours_chain_witness {d : ℕ → Disturbance} (hd : ∀ t, d t ≠ Disturbance.costSurge) :
    (∀ t, lamI uW canonicalInstitutionalState d t = 1 / 8) ∧ ∃ L : ℕ → ℝ, WitProps uW d L := by
  have hl : ∀ t, lamI uW canonicalInstitutionalState d t = 1 / 8 := congrFun (witY_lamI hd)
  exact ⟨hl, witH_props fun t => by rw [hl]; norm_num⟩

/-- With one cost surge, at date `s`, the institution's cost doubles after `s`. -/
theorem adminCost_one_surge {d : ℕ → Disturbance} {s : ℕ}
    (hs : ∀ t, d t = Disturbance.costSurge ↔ t = s) (x0 : InstitutionalState) (t : ℕ) :
    adminCost (instPath x0 d t) = if t ≤ s then adminCost x0 else 2 * adminCost x0 := by
  induction t with
  | zero => simp [instPath]
  | succ t ih =>
    have e : instPath x0 d (t + 1) = successorState (instPath x0 d t)
      (maintenanceAction (instPath x0 d t)) (d t) := rfl
    by_cases h : t = s
    · have hd := (hs t).mpr h
      have : adminCost (instPath x0 d (t + 1)) = 2 * adminCost (instPath x0 d t) := by
        rw [e, hd]
        simp only [successorState, applyGovernanceAction, disturbedState, adminCost]
        omega
      rw [this, ih, ite_eq_left h.le, ite_eq_right (by omega)]
    · have hd : d t ≠ Disturbance.costSurge := fun hc => h ((hs t).mp hc)
      have : adminCost (instPath x0 d (t + 1)) = adminCost (instPath x0 d t) := by
        rw [e]
        revert hd
        cases d t <;> intro hd <;>
          first
          | exact absurd rfl hd
          | simp only [successorState, applyGovernanceAction, disturbedState, adminCost]
      rw [this, ih]
      by_cases h' : t ≤ s
      · rw [ite_eq_left h', ite_eq_left (by omega)]
      · rw [ite_eq_right h', ite_eq_right (by omega)]

/-- **Witness with a levy that changes (PROVED).** One cost surge arrives at
any date `s`, and rate `1/6400` funds the institution. The levy is `1/16` of
output up to `s` and `1/8` after it. The wage levy is `1/8` throughout, and
what the institution does not need before the surge goes back to households
by labour share. The economy has a path with everything in `WitProps`. -/
theorem surge_witness {d : ℕ → Disturbance} {s : ℕ}
    (hs : ∀ t, d t = Disturbance.costSurge ↔ t = s) :
    (∀ t, lamI (1 / 6400) canonicalInstitutionalState d t = if t ≤ s then 1 / 16 else 1 / 8) ∧
      ∃ L : ℕ → ℝ, WitProps (1 / 6400) d L := by
  have hl : ∀ t, lamI (1 / 6400) canonicalInstitutionalState d t
      = if t ≤ s then 1 / 16 else 1 / 8 := fun t => by
    unfold lamI
    show (1 / 6400 : ℝ) * ((4 * adminCost (instPath canonicalInstitutionalState d t) : ℕ) : ℝ) = _
    rw [adminCost_one_surge hs]
    split_ifs <;> norm_num [adminCost, canonicalInstitutionalState]
  refine ⟨hl, witH_props fun t => ?_⟩
  rw [hl]
  split_ifs <;> norm_num

/-! ## NEGATIVE: a levy that takes the whole wage -/

/-- **NEGATIVE: drop `wage_room`.** Take the witness economy and raise the
wage levy to labour's whole share of output, `1/4`. Every other condition of
`HReg` holds, but nobody works at any wage the levy leaves, so no positive
level of labour clears the market at any capital level. -/
theorem full_wage_levy_NEGATIVE (u : ℝ) (d : ℕ → Disturbance) :
    let E := withTau (witH u d) (1 / 4)
    (Regular E.P ∧ 0 ≤ E.P.δ ∧ 0 < E.ψ ∧ (∀ j, 0 ≤ E.e j) ∧ (∃ j, 0 < E.e j) ∧
      (∀ j, 0 < E.χ j) ∧ 0 ≤ E.τ) ∧
    ¬ E.τ < 1 - E.P.α - E.P.γ ∧
    ∀ K N : ℝ, 0 < N → supply E (netW E K N) ≠ N := by
  have H := witH_reg u d
  refine ⟨⟨H.reg, H.δ_nonneg, H.ψ_pos, H.e_nonneg, H.works, H.χ_pos, ?_⟩, ?_, ?_⟩
  · norm_num [withTau]
  · norm_num [withTau, witH, witP]
  · intro K N hN
    have hnu : nu (withTau (witH u d) (1 / 4)) = 0 := by norm_num [nu, withTau, witH, witP]
    have hw : netW (withTau (witH u d) (1 / 4)) K N = 0 := by unfold netW; rw [hnu]; simp
    have hs : supply (withTau (witH u d) (1 / 4)) 0 = 0 := by
      unfold supply hoursAt
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [zero_mul, hrs_zero (show 0 < (withTau (witH u d) (1 / 4)).ψ from H.ψ_pos), mul_zero]
    rw [hw, hs]
    exact hN.ne

end CompleteLoopHours

#print axioms CompleteLoopHours.hrs_nonneg
#print axioms CompleteLoopHours.exp_gt_one
#print axioms CompleteLoopHours.cost_nonneg
#print axioms CompleteLoopHours.hrs_zero
#print axioms CompleteLoopHours.hrs_foc
#print axioms CompleteLoopHours.cost_hrs
#print axioms CompleteLoopHours.net_hrs
#print axioms CompleteLoopHours.hrs_best
#print axioms CompleteLoopHours.hrs_mono
#print axioms CompleteLoopHours.branch_le
#print axioms CompleteLoopHours.branch_eq
#print axioms CompleteLoopHours.branch_min
#print axioms CompleteLoopHours.atL_regular
#print axioms CompleteLoopHours.D1_pos
#print axioms CompleteLoopHours.D2_pos
#print axioms CompleteLoopHours.outR_atL
#print axioms CompleteLoopHours.nu_pos
#print axioms CompleteLoopHours.one_sub_ag_pos
#print axioms CompleteLoopHours.eff_nonneg
#print axioms CompleteLoopHours.eff_pos
#print axioms CompleteLoopHours.Th_pos
#print axioms CompleteLoopHours.ell_nonneg
#print axioms CompleteLoopHours.ell_sum
#print axioms CompleteLoopHours.qx_gt
#print axioms CompleteLoopHours.gK_pos
#print axioms CompleteLoopHours.theta_mem
#print axioms CompleteLoopHours.r1_eq
#print axioms CompleteLoopHours.r1_lt
#print axioms CompleteLoopHours.r2_lt
#print axioms CompleteLoopHours.c1_pos
#print axioms CompleteLoopHours.c2_pos
#print axioms CompleteLoopHours.N1_pos
#print axioms CompleteLoopHours.N2_pos
#print axioms CompleteLoopHours.LN_pos
#print axioms CompleteLoopHours.outN_pos
#print axioms CompleteLoopHours.clear_iff
#print axioms CompleteLoopHours.LN_pow
#print axioms CompleteLoopHours.YH_eq
#print axioms CompleteLoopHours.YH_pos
#print axioms CompleteLoopHours.netW_pos
#print axioms CompleteLoopHours.wK_pos
#print axioms CompleteLoopHours.ehours
#print axioms CompleteLoopHours.supply_eq
#print axioms CompleteLoopHours.labour_clears_iff
#print axioms CompleteLoopHours.labour_clears
#print axioms CompleteLoopHours.ehours_share
#print axioms CompleteLoopHours.net_pay
#print axioms CompleteLoopHours.cost_share
#print axioms CompleteLoopHours.nK_nonneg
#print axioms CompleteLoopHours.cost_nK_nonneg
#print axioms CompleteLoopHours.N1_mono
#print axioms CompleteLoopHours.N2_mono
#print axioms CompleteLoopHours.LN_mono
#print axioms CompleteLoopHours.YH_mono
#print axioms CompleteLoopHours.LN_contOn
#print axioms CompleteLoopHours.YH_contOn
#print axioms CompleteLoopHours.branch_ratio
#print axioms CompleteLoopHours.min_rpow
#print axioms CompleteLoopHours.YH_ratio_anti
#print axioms CompleteLoopHours.one_add_psi
#print axioms CompleteLoopHours.workShare_eq
#print axioms CompleteLoopHours.workShare_nonneg
#print axioms CompleteLoopHours.toEcon_ohyp
#print axioms CompleteLoopHours.wage_reading
#print axioms CompleteLoopHours.crra_mono
#print axioms CompleteLoopHours.hours_plan_optimal
#print axioms CompleteLoopHours.grossW_marginal
#print axioms CompleteLoopHours.hoursProps_of
#print axioms CompleteLoopHours.hours_chain_closes
#print axioms CompleteLoopHours.chosen_feasible
#print axioms CompleteLoopHours.nK_mono
#print axioms CompleteLoopHours.hours_le_top
#print axioms CompleteLoopHours.hours_chain_of_props
#print axioms CompleteLoopHours.hours_chain_milestone
#print axioms CompleteLoopHours.withTau_reg
#print axioms CompleteLoopHours.wage_levy_lowers
#print axioms CompleteLoopHours.fixed_hours_limit
#print axioms CompleteLoopHours.wealth_moves_hours_NEGATIVE
#print axioms CompleteLoopHours.witP_regular
#print axioms CompleteLoopHours.witH_reg
#print axioms CompleteLoopHours.witH_Th
#print axioms CompleteLoopHours.witH_ell
#print axioms CompleteLoopHours.witH_gK
#print axioms CompleteLoopHours.witH_cube
#print axioms CompleteLoopHours.witH_range
#print axioms CompleteLoopHours.witH_props
#print axioms CompleteLoopHours.hours_chain_witness
#print axioms CompleteLoopHours.adminCost_one_surge
#print axioms CompleteLoopHours.surge_witness
#print axioms CompleteLoopHours.full_wage_levy_NEGATIVE
