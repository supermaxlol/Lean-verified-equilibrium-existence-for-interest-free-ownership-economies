/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import EndogenousLoopClosure

/-!
# The loop theorem's open gaps (loop closure, second form, PARTIAL)

**Status: PARTIAL.**

This file works on the two open gaps of
`EndogenousLoopClosure.endogenous_loop_closes_PARTIAL`, the dated
price gap `DatedPriceSlack` and the stock settlement gap
`StockSettlement`, and on the weak spot of that theorem's witness:
the retained escrow stock could grow without bound, so part of output
sat idle forever.

Nothing in `EndogenousLoopClosure` is changed or weakened. Every result
there still stands. This file adds a second form of the loop theorem.

## 1. The retained stock is now active

`activeStock`: each date the stock receives retention, pays the
financing draw (investment less new saving) and the institution's
funding, and any amount above a buffer `B` is paid out to owners pro
rata (`payout`). Nothing is held above the buffer, so the stock is
bounded (`activeStock_le_buffer`), and with `B = 0` it never holds a positive amount at
every date. Payouts are consumed. This is a modelling choice: the 1771
successor saves out of the dividend `m` only, so a pro-rata payout
leaves the share update unchanged. Saving out of payouts would change
the share law and is not claimed here.

Why paid out and not invested: the 1771 capital law pins next capital
to `(1 - δ) K + s(K, x) A K`. Any extra amount put into capital
breaks that law (`reinvestment_breaks_capital_law`), so on this core
retained funds beyond the draw can only be paid out or held. Holding
without bound was the weak spot. Paying out is the remaining option.

Goods balance with the payout counted as consumption is derived
(`goodsBalancePaid_of_legs`).

## 2. The price gap from primitives

On the 1771 path capital moves by `K' = x̄β · g · K`, where
`g = 1 - δ + α A` and `x̄β` is aggregate patience (`K_step`).

- `priceSlack_of_capacity`: the primitive condition `PriceCapacity`
  (every type has `β g ≤ 1`, and demand at the start capital fits
  capacity) implies `DatedPriceSlack`.
- `capacity_of_priceSlack`: with a uniquely most patient type the
  converse holds. If the most patient type has `β g > 1`, ownership
  concentrates on it (Stage 1181 through join W1), capital grows
  without bound and demand eventually exceeds the fixed capacity.

So with a uniquely most patient type, `DatedPriceSlack` holds exactly
when `PriceCapacity` holds (`priceSlack_iff_capacity`). The price gap
is closed: it is a condition on primitives only.

## 3. The settlement gap from primitives

- `draw_eq`: the draw is `K * ∑ x_i d_i` with `d_i = typeDraw P i`, a
  number from primitives only.
- `saving_le_investment_of_types`: if every `d_i ≥ 0` then new saving
  never exceeds investment.
- `stock_fails_when_shrinking`: if every type has `β g < 1` and the
  institution draws at least one unit of funding each date, then the
  stock settlement gap fails from every start: capital shrinks
  geometrically, retention with it, and the funding does not.
- `gaps_force_knife_edge`: with a uniquely most patient type `i` and
  a funding floor of one unit, the price gap and the settlement gap
  together force `β_i g = 1` exactly. Below it the stock runs dry;
  above it demand outgrows capacity. **This is a research wall on the
  1771 core:** with fixed compute capacity and positive institutional
  funding, the loop can close only on a knife edge of the primitives.
- `share_ratio_bound`, `one_sub_share_le`, `capital_floor`: other
  types' shares fall at rate `ρ` relative to type `i` (a new rate
  bound; Stage 1181 proves the limit but keeps the rate inside its
  proof), so on the knife edge capital stays above a positive floor.
- `activeSettlement_of_primitives`: on the knife edge, with a
  concentrated start (`Concentrated`), every `d_i ≥ 0`, and retention
  at the capital floor covering a funding bound (`Coverage`,
  `FundingBound`), the settlement gap holds. All of these are
  conditions on primitives and on the institutional events only.

The settlement gap is not derived in general: off the knife edge it
fails (with a funding floor), and on the knife edge the conditions
used are sufficient, not necessary.

## 4. The restated loop theorem

`endogenous_loop_closes_active_PARTIAL`: from the 1771 primitives,
under `PriceCapacity` (a primitive condition) and the one remaining
named gap `hSettle : ActiveSettlement P R0 B x0 d`, the whole loop
closes with the active stock: every link, institutions in K_I and the
OWRV kernel, the ownership law, dated price clearing, saving within
investment, a nonnegative stock that never exceeds the buffer,
nonnegative payouts, goods balance with payouts, and per-owner
financing.

`loop_closes_on_knife_edge`: on the knife edge every hypothesis is a
condition on primitives or events, and the same conclusion holds.

**Witness.** `knife_edge_witness`: the moving economy of
`EndogenousLoopClosure` (patience `1/4` and `1/2`, retained rate
`1/2`) with buffer zero. All primitive conditions hold, the loop
closes, the stock is zero at every date (nothing idle), and the
impatient type's share falls every date.

**NEGATIVEs (each drops one hypothesis of the restated headline and
keeps the other).**
- `active_fails_without_capacity`: capacity `1/2`, settlement holds
  from a zero stock, the price condition fails and so does the loop.
- `active_fails_without_settlement`: the moving economy with retained
  rate `1/10`, start stock and buffer `10000`. The price condition
  holds; the active stock is negative by date 13; the loop fails.

## 5. Capacity that grows with capital (model change)

The knife edge comes from fixed compute capacity. Section 5 changes
the model in one named place: the capacity law `grownCap θ K`, under
which operator `j`'s capacity at a date is `θ j` times that date's
capital. The 1771 core, its capital law and its share law are reused
unchanged; only the price leg reads capacity from the law
(`DatedPriceClearsGrown`).

- `cstar_le_linear`: with `α + γ ≤ 1` compute demand grows at most
  linearly in capital.
- `K0_le_K`: if no type shrinks (`NoShrink`, every `β g ≥ 1`), capital
  never falls below its start.
- `grownPriceSlack`, `grownPrice_clears`: under `CapacityGrowth` and
  `NoShrink` the dated price clears at every date under the law
  (Stage 1247 construction through `unitCost_clears_iff`).
- `retainedSettlement_of_floor`: settlement from a capital floor; here
  the floor is the start capital (`CoverageAtStart`).
- `loop_closes_with_capacity_growth` (**PROVED under the capacity
  law**): every hypothesis is a condition on primitives or on the
  institutional events, and both price and settlement hold with growth
  allowed, so the most patient type may sit strictly above the knife
  edge.
- `grown_witness`: patience `1/4` and `1/2`, `A = 8`, full
  depreciation, `g = 4`. The most patient type has `β g = 2` (off the
  knife edge), capital grows at least by `39/20` every date and
  without bound, the patient share tends to one, and the loop closes.
- `loop_fails_with_frozen_capacity` (NEGATIVE, drops the capacity law
  `hLaw` and keeps every other hypothesis): the same economy with the
  dated capacity frozen at its start level; the price fails and so
  does the loop conclusion.
- `loop_fails_without_coverage` (NEGATIVE, drops coverage): retained
  rate zero; the stock is negative by date 26 and the loop fails.

The conditions of section 5 are sufficient, not necessary. `NoShrink`
asks every type, not only the most patient, to have `β g ≥ 1`.

**Status.** Fixed capacity: PARTIAL, remaining named gap `hSettle`;
the price gap is gone (`PriceCapacity`, also necessary with a uniquely
most patient type); the settlement gap is discharged only on the
knife edge, which the two gaps force. Grown capacity (model change):
PROVED from primitive and event conditions, off the knife edge. Not
claimed in either form: household optimality (1108), kappa level
(1793), joint fixed point (Gate D).
-/

namespace EndogenousLoopGaps

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]

/-! ## 1. The active retained stock -/

/-- **The active retained stock.** It starts at `R0`; each date it
receives retention, pays the financing draw and the institution's
funding, and anything above the buffer `B` is paid out. -/
noncomputable def activeStock (P : CanonicalPrimitives I κ J) (R0 B : ℝ)
    (e : ℕ → JointState I κ J) (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => R0
  | t + 1 => min B (activeStock P R0 B e f t + (e t).retained - draw P (e t) - f t)

/-- The stock after the date's flows and before the payout. -/
noncomputable def preStock (P : CanonicalPrimitives I κ J) (R0 B : ℝ)
    (e : ℕ → JointState I κ J) (f : ℕ → ℝ) (t : ℕ) : ℝ :=
  activeStock P R0 B e f t + (e t).retained - draw P (e t) - f t

/-- The payout to owners at date `t`: everything above the buffer. -/
noncomputable def payout (P : CanonicalPrimitives I κ J) (R0 B : ℝ)
    (e : ℕ → JointState I κ J) (f : ℕ → ℝ) (t : ℕ) : ℝ :=
  preStock P R0 B e f t - activeStock P R0 B e f (t + 1)

omit [Fintype κ] [Fintype J] in
theorem activeStock_succ (P : CanonicalPrimitives I κ J) (R0 B : ℝ)
    (e : ℕ → JointState I κ J) (f : ℕ → ℝ) (t : ℕ) :
    activeStock P R0 B e f (t + 1) = min B (preStock P R0 B e f t) := rfl

omit [Fintype κ] [Fintype J] in
/-- Payouts are never negative. -/
theorem payout_nonneg (P : CanonicalPrimitives I κ J) (R0 B : ℝ)
    (e : ℕ → JointState I κ J) (f : ℕ → ℝ) (t : ℕ) :
    0 ≤ payout P R0 B e f t := by
  unfold payout
  rw [activeStock_succ]
  linarith [min_le_right B (preStock P R0 B e f t)]

omit [Fintype κ] [Fintype J] in
/-- The payout is exactly what exceeds the buffer. -/
theorem payout_eq (P : CanonicalPrimitives I κ J) (R0 B : ℝ)
    (e : ℕ → JointState I κ J) (f : ℕ → ℝ) (t : ℕ) :
    payout P R0 B e f t = max 0 (preStock P R0 B e f t - B) := by
  unfold payout
  rw [activeStock_succ]
  rcases le_total B (preStock P R0 B e f t) with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]
  · rw [min_eq_right h, max_eq_left (by linarith)]
    ring

omit [Fintype κ] [Fintype J] in
/-- **Nothing idle without bound.** From a start at or below the
buffer, the stock never exceeds the buffer. -/
theorem activeStock_le_buffer (P : CanonicalPrimitives I κ J) {R0 B : ℝ}
    (hR0B : R0 ≤ B) (e : ℕ → JointState I κ J) (f : ℕ → ℝ) :
    ∀ t, activeStock P R0 B e f t ≤ B := by
  intro t
  cases t with
  | zero => exact hR0B
  | succ t => exact min_le_left _ _

omit [Fintype κ] [Fintype J] in
/-- The active stock never exceeds the earlier stock: payouts only
take out. -/
theorem activeStock_le_retainedStock (P : CanonicalPrimitives I κ J) (R0 B : ℝ)
    (e : ℕ → JointState I κ J) (f : ℕ → ℝ) :
    ∀ t, activeStock P R0 B e f t ≤ retainedStock P R0 e f t := by
  intro t
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [activeStock_succ]
    refine le_trans (min_le_right _ _) ?_
    show activeStock P R0 B e f t + (e t).retained - draw P (e t) - f t
      ≤ retainedStock P R0 e f t + (e t).retained - draw P (e t) - f t
    linarith

/-- **Settlement gap, active form (the remaining hypothesis).** At
every date new saving does not exceed investment, and the active
stock, started at `R0` with buffer `B`, never goes negative. -/
def ActiveSettlement (P : CanonicalPrimitives I κ J) (R0 B : ℝ)
    (x0 : InstitutionalState) (d : ℕ → Disturbance) : Prop :=
  (∀ t, settledSaving (econPath P t) ≤ investment P (econPath P t)) ∧
    ∀ t, 0 ≤ activeStock P R0 B (econPath P) (fundingPath x0 d) t

/-- The active form implies the earlier stock form. -/
theorem stockSettlement_of_active {P : CanonicalPrimitives I κ J} {R0 B : ℝ}
    {x0 : InstitutionalState} {d : ℕ → Disturbance}
    (h : ActiveSettlement P R0 B x0 d) : StockSettlement P R0 x0 d :=
  ⟨h.1, fun t => le_trans (h.2 t) (activeStock_le_retainedStock P R0 B _ _ t)⟩

/-- When retention covers the draw and the funding at every date
(`RetainedSettlement`), the active stock never goes negative from any
start in `[0, B]`. -/
theorem activeSettlement_of_flow {P : CanonicalPrimitives I κ J} {R0 B : ℝ}
    {x0 : InstitutionalState} {d : ℕ → Disturbance} (hR0 : 0 ≤ R0) (hR0B : R0 ≤ B)
    (h : RetainedSettlement P x0 d) : ActiveSettlement P R0 B x0 d := by
  refine ⟨fun t => (h t).1, fun t => ?_⟩
  induction t with
  | zero => exact hR0
  | succ t ih =>
    rw [activeStock_succ]
    have h2 : investment P (econPath P t) - settledSaving (econPath P t)
        + fundingPath x0 d t ≤ (econPath P t).retained := (h t).2
    unfold preStock draw
    exact le_min (by linarith) (by linarith)

/-- **Goods balance with payouts.** Consumption (net of new saving and
escrow), the payout, investment, the institution's funding and the
stock's change use up output. -/
def GoodsBalancePaid (P : CanonicalPrimitives I κ J) (z : JointState I κ J)
    (f pay R R' : ℝ) : Prop :=
  consumptionNet P z + pay + investment P z + f + (R' - R) = P.A * z.K

/-- Goods balance with payouts, derived on any state satisfying the
1771 legs (from `goodsBalance_of_legs`). -/
theorem goodsBalancePaid_of_legs (P : CanonicalPrimitives I κ J)
    (hL : 0 < P.Lbar) {z : JointState I κ J} (hz : StateLegs P z) (f pay R R' : ℝ)
    (hR' : R' + pay = R + z.retained - draw P z - f) :
    GoodsBalancePaid P z f pay R R' := by
  have h := goodsBalance_of_legs P hL hz f R
  unfold GoodsBalance at h
  unfold GoodsBalancePaid
  linarith

/-- **Investing the surplus breaks the 1771 capital law.** On any 1771
equilibrium path, if next capital also took in an extra amount `u t`,
then `u t = 0` at every date: the core leaves no room to reinvest
retained funds beyond investment. -/
theorem reinvestment_breaks_capital_law (P : CanonicalPrimitives I κ J)
    {z : ℕ → JointState I κ J} (hEq : JointEquilibrium P z) (u : ℕ → ℝ)
    (hu : ∀ t, (z (t + 1)).K = (1 - P.δ) * (z t).K + (z t).s * (P.A * (z t).K) + u t) :
    ∀ t, u t = 0 := by
  intro t
  have h1 := hEq.2.1 t
  have h2 := hu t
  linarith

/-! ## 2. Capital growth and the price gap -/

/-- The growth factor `g = 1 - δ + α A`. -/
def growth (P : CanonicalPrimitives I κ J) : ℝ := 1 - P.δ + P.α * P.A

theorem growth_pos {P : CanonicalPrimitives I κ J} (hP : Regular P) : 0 < growth P := by
  unfold growth
  have := mul_pos hP.α_pos hP.A_pos
  linarith [hP.δ_le_one]

variable [Nonempty I]

/-- **Capital on the 1771 path.** Next capital is aggregate patience
times `g` times capital. -/
theorem K_step (P : CanonicalPrimitives I κ J) (hP : Regular P) (t : ℕ) :
    (econPath P (t + 1)).K
      = aggPatience P (econPath P t).x * growth P * (econPath P t).K := by
  obtain ⟨hK, -, -⟩ := pairPath_spec' P hP t
  show (stepPair P (pairPath P t)).1
    = aggPatience P (pairPath P t).2 * growth P * (pairPath P t).1
  simp only [stepPair]
  rw [sOf_mul_output P hP.A_pos hK]
  unfold growth
  ring

omit [Fintype κ] [Fintype J] [Nonempty I] in
/-- Aggregate patience times `g` is a share-weighted mean of the types'
`β g`. -/
theorem agg_growth_eq (P : CanonicalPrimitives I κ J) (x : I → ℝ) :
    aggPatience P x * growth P = ∑ i, x i * (P.β i * growth P) := by
  unfold aggPatience
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => by ring)

omit [Fintype κ] [Fintype J] [Nonempty I] in
/-- A share-weighted mean on the simplex lies below any common bound. -/
theorem wmean_le {x c : I → ℝ} {b : ℝ} (hx : ∀ i, 0 ≤ x i) (hsum : (∑ i, x i) = 1)
    (hc : ∀ i, c i ≤ b) : (∑ i, x i * c i) ≤ b := by
  calc (∑ i, x i * c i) ≤ ∑ i, x i * b :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hc i) (hx i))
    _ = b := by rw [← Finset.sum_mul, hsum, one_mul]

/-- No type grows: `β g ≤ 1` for every type. -/
def NoGrowth (P : CanonicalPrimitives I κ J) : Prop :=
  ∀ i, P.β i * growth P ≤ 1

/-- **The price condition on primitives.** No type grows, and compute
demand at the start capital and the unit-cost price fits capacity. -/
def PriceCapacity (P : CanonicalPrimitives I κ J) : Prop :=
  NoGrowth P ∧
    FirmOptimalComputeDemand.Cstar P.A P.α P.γ P.K0 P.Lbar
      (JointComputeFactorChoice.unitCost P.q P.a) ≤ ∑ j, P.cap j

theorem econPath_K_pos (P : CanonicalPrimitives I κ J) (hP : Regular P) (t : ℕ) :
    0 < (econPath P t).K := (pairPath_spec' P hP t).1

theorem econPath_x_pos (P : CanonicalPrimitives I κ J) (hP : Regular P) (t : ℕ) (i : I) :
    0 < (econPath P t).x i := (pairPath_spec' P hP t).2.1 i

theorem econPath_x_sum (P : CanonicalPrimitives I κ J) (hP : Regular P) (t : ℕ) :
    (∑ i, (econPath P t).x i) = 1 := (pairPath_spec' P hP t).2.2

/-- Under `NoGrowth`, capital never rises above its start. -/
theorem K_le_K0 (P : CanonicalPrimitives I κ J) (hP : Regular P) (hN : NoGrowth P) :
    ∀ t, (econPath P t).K ≤ P.K0 := by
  intro t
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [K_step P hP t]
    have hm : aggPatience P (econPath P t).x * growth P ≤ 1 := by
      rw [agg_growth_eq]
      exact wmean_le (fun i => (econPath_x_pos P hP t i).le) (econPath_x_sum P hP t) hN
    have hK := econPath_K_pos P hP t
    nlinarith

/-- **The price gap from primitives.** `PriceCapacity` implies
`DatedPriceSlack`. -/
theorem priceSlack_of_capacity (P : CanonicalPrimitives I κ J) (hP : Regular P)
    (hC : PriceCapacity P) : DatedPriceSlack P := by
  intro t
  refine le_trans ?_ hC.2
  exact cstar_mono_K hP.A_pos.le hP.α_pos.le hP.γ_pos.le hP.γ_lt_one hP.Lbar_pos.le
    hP.unitCost_pos (econPath_K_pos P hP t).le (K_le_K0 P hP hC.1 t)

omit [Nonempty I] in
/-- Compute demand grows without bound in capital. -/
theorem cstar_tendsto_atTop {A α γ L p : ℝ} (hA : 0 < A) (hα : 0 < α) (hγ : 0 < γ)
    (hγ1 : γ < 1) (hL : 0 < L) (hp : 0 < p) :
    Tendsto (fun K => FirmOptimalComputeDemand.Cstar A α γ K L p) atTop atTop := by
  have hc : 0 < γ * A * L ^ (1 - α - γ) / p :=
    div_pos (mul_pos (mul_pos hγ hA) (Real.rpow_pos_of_pos hL _)) hp
  have h1 : Tendsto (fun K : ℝ => K ^ α) atTop atTop := tendsto_rpow_atTop hα
  have h2 : Tendsto (fun K : ℝ => γ * FirmOptimalComputeDemand.base A α γ K L / p)
      atTop atTop := by
    refine (h1.atTop_mul_const hc).congr (fun K => ?_)
    unfold FirmOptimalComputeDemand.base
    ring
  have h3 : Tendsto (fun y : ℝ => y ^ (1 / (1 - γ))) atTop atTop :=
    tendsto_rpow_atTop (by
      have : 0 < 1 - γ := by linarith
      positivity)
  exact h3.comp h2

/-- Aggregate patience tends to the patience of a uniquely most patient
type (Stage 1181 concentration through join W1). -/
theorem agg_tendsto (P : CanonicalPrimitives I κ J) (hP : Regular P) {i : I}
    (hmax : ∀ j, j ≠ i → P.β j < P.β i) :
    Tendsto (fun t => aggPatience P (econPath P t).x) atTop (𝓝 (P.β i)) := by
  classical
  obtain ⟨hone, hzero⟩ := (ownership_law_econ P hP).2 i hmax
  have hterm : ∀ j ∈ (Finset.univ : Finset I),
      Tendsto (fun t => (econPath P t).x j * P.β j) atTop
        (𝓝 ((if j = i then 1 else 0) * P.β j)) := by
    intro j _
    by_cases hj : j = i
    · subst hj
      simpa using hone.mul_const (P.β j)
    · simpa [hj] using (hzero j hj).mul_const (P.β j)
  have h := tendsto_finsetSum (Finset.univ : Finset I) hterm
  have hlim : (∑ j, (if j = i then (1 : ℝ) else 0) * P.β j) = P.β i := by
    simp
  rw [hlim] at h
  exact h

/-- **The price condition is necessary** when one type is uniquely
most patient. If that type had `β g > 1`, ownership would concentrate
on it, capital would grow without bound and demand would outgrow the
fixed capacity. -/
theorem capacity_of_priceSlack (P : CanonicalPrimitives I κ J) (hP : Regular P) {i : I}
    (hmax : ∀ j, j ≠ i → P.β j < P.β i) (hS : DatedPriceSlack P) :
    PriceCapacity P := by
  have hg := growth_pos hP
  have hcap0 := hS 0
  refine ⟨?_, hcap0⟩
  have hi : P.β i * growth P ≤ 1 := by
    by_contra hgt
    push Not at hgt
    set c := (1 + P.β i * growth P) / 2 with hc
    have hc1 : 1 < c := by rw [hc]; linarith
    have hlim : Tendsto (fun t => aggPatience P (econPath P t).x * growth P) atTop
        (𝓝 (P.β i * growth P)) := (agg_tendsto P hP hmax).mul_const _
    have hev : ∀ᶠ t in atTop, c < aggPatience P (econPath P t).x * growth P :=
      hlim.eventually (lt_mem_nhds (by rw [hc]; linarith))
    obtain ⟨T, hT⟩ := eventually_atTop.mp hev
    have hKT := econPath_K_pos P hP T
    have hgrow : ∀ n : ℕ, c ^ n * (econPath P T).K ≤ (econPath P (T + n)).K := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [← add_assoc, K_step P hP (T + n)]
        have h1 := hT (T + n) (Nat.le_add_right T n)
        have hKn := econPath_K_pos P hP (T + n)
        rw [pow_succ]
        nlinarith
    have hpow : Tendsto (fun n : ℕ => c ^ n * (econPath P T).K) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hc1).atTop_mul_const hKT
    have hK : Tendsto (fun n : ℕ => (econPath P (T + n)).K) atTop atTop :=
      tendsto_atTop_mono hgrow hpow
    have hC := (cstar_tendsto_atTop hP.A_pos hP.α_pos hP.γ_pos hP.γ_lt_one hP.Lbar_pos
      hP.unitCost_pos).comp hK
    obtain ⟨n, hn⟩ := (hC.eventually_gt_atTop (∑ j, P.cap j)).exists
    exact absurd (hS (T + n)) (not_le.mpr hn)
  intro j
  by_cases hj : j = i
  · rw [hj]; exact hi
  · have := mul_le_mul_of_nonneg_right (hmax j hj).le hg.le
    linarith

/-- **The price gap, closed.** With a uniquely most patient type,
the dated price clears at every date exactly when the primitive
condition `PriceCapacity` holds. -/
theorem priceSlack_iff_capacity (P : CanonicalPrimitives I κ J) (hP : Regular P) {i : I}
    (hmax : ∀ j, j ≠ i → P.β j < P.β i) :
    DatedPriceSlack P ↔ PriceCapacity P :=
  ⟨capacity_of_priceSlack P hP hmax, priceSlack_of_capacity P hP⟩

/-! ## 3. The settlement gap -/

/-- The draw per unit of capital of a type at full ownership:
`α A (β - β/(1+β)) - (1 - β)(1 - δ)`. A number from primitives only. -/
noncomputable def typeDraw (P : CanonicalPrimitives I κ J) (i : I) : ℝ :=
  P.α * P.A * (P.β i - focKappa P i) - (1 - P.β i) * (1 - P.δ)

omit [Nonempty I] in
/-- Draw on any state with the 1771 legs at positive capital. -/
theorem draw_eq_of_legs (P : CanonicalPrimitives I κ J) (hP : Regular P)
    {z : JointState I κ J} (hz : StateLegs P z) :
    draw P z = z.K * ∑ i, z.x i * typeDraw P i := by
  obtain ⟨hK, -, hxsum, -, hk, hs, hm, -⟩ := hz
  unfold draw investment settledSaving
  rw [hs, sOf_mul_output P hP.A_pos hK, hk]
  have e1 : ∀ i, z.x i * typeDraw P i
      = P.α * P.A * (z.x i * P.β i) - P.α * P.A * (z.x i * focKappa P i)
        - (1 - P.δ) * z.x i + (1 - P.δ) * (z.x i * P.β i) := by
    intro i; unfold typeDraw; ring
  have e2 : ∀ i, focKappa P i * z.m i = P.α * (P.A * z.K) * (z.x i * focKappa P i) := by
    intro i; rw [hm i]; unfold dividendPool; ring
  rw [Finset.sum_congr rfl (fun i _ => e1 i), Finset.sum_congr rfl (fun i _ => e2 i)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hxsum]
  unfold aggPatience
  ring

/-- The draw on the 1771 path. -/
theorem draw_eq (P : CanonicalPrimitives I κ J) (hP : Regular P) (t : ℕ) :
    draw P (econPath P t) = (econPath P t).K * ∑ i, (econPath P t).x i * typeDraw P i :=
  draw_eq_of_legs P hP ((econPath_equilibrium P hP).1 t)

/-- Every type's draw is nonnegative: a condition on primitives only. -/
def SavingWithinInvestment (P : CanonicalPrimitives I κ J) : Prop :=
  ∀ i, 0 ≤ typeDraw P i

/-- **Saving within investment, from primitives.** -/
theorem saving_le_investment_of_types (P : CanonicalPrimitives I κ J) (hP : Regular P)
    (hD : SavingWithinInvestment P) :
    ∀ t, settledSaving (econPath P t) ≤ investment P (econPath P t) := by
  intro t
  have h := draw_eq P hP t
  unfold draw at h
  have hnn : 0 ≤ (econPath P t).K * ∑ i, (econPath P t).x i * typeDraw P i :=
    mul_nonneg (econPath_K_pos P hP t).le
      (Finset.sum_nonneg (fun i _ => mul_nonneg (econPath_x_pos P hP t i).le (hD i)))
  linarith

omit [Nonempty I] in
/-- Retention on the 1771 path. -/
theorem retained_eq (P : CanonicalPrimitives I κ J) (t : ℕ) :
    (econPath P t).retained = P.retainedRate * (P.α * (P.A * (econPath P t).K)) := rfl

/-- **The stock fails when every type shrinks.** If every type has
`β g < 1` and the institution draws at least one unit of funding at
every date, the settlement gap fails from every starting stock:
capital, and with it retention, shrinks geometrically while the
funding does not. -/
theorem stock_fails_when_shrinking (P : CanonicalPrimitives I κ J) (hP : Regular P)
    (hshrink : ∀ i, P.β i * growth P < 1) {x0 : InstitutionalState}
    {d : ℕ → Disturbance} (hfloor : ∀ t, 1 ≤ fundingPath x0 d t) (R0 : ℝ) :
    ¬ StockSettlement P R0 x0 d := by
  intro hS
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image (Finset.univ : Finset I)
    (fun i => P.β i * growth P) Finset.univ_nonempty
  set ρ := P.β i0 * growth P with hρ
  have hρ1 : ρ < 1 := hshrink i0
  have hρ0 : 0 ≤ ρ := (mul_pos (hP.β_pos i0) (growth_pos hP)).le
  have hKρ : ∀ t, (econPath P t).K ≤ P.K0 * ρ ^ t := by
    intro t
    induction t with
    | zero => simp; rfl
    | succ t ih =>
      rw [K_step P hP t]
      have hm : aggPatience P (econPath P t).x * growth P ≤ ρ := by
        rw [agg_growth_eq]
        exact wmean_le (fun i => (econPath_x_pos P hP t i).le) (econPath_x_sum P hP t)
          (fun i => hi0 i (Finset.mem_univ i))
      have hK := econPath_K_pos P hP t
      have hm0 : 0 ≤ aggPatience P (econPath P t).x * growth P := by
        rw [agg_growth_eq]
        exact Finset.sum_nonneg (fun i _ => mul_nonneg (econPath_x_pos P hP t i).le
          (mul_pos (hP.β_pos i) (growth_pos hP)).le)
      rw [pow_succ]
      calc aggPatience P (econPath P t).x * growth P * (econPath P t).K
          ≤ ρ * (P.K0 * ρ ^ t) := mul_le_mul hm ih hK.le hρ0
        _ = P.K0 * (ρ ^ t * ρ) := by ring
  set C := |P.retainedRate| * (P.α * P.A) * P.K0 with hC
  have hC0 : 0 ≤ C :=
    mul_nonneg (mul_nonneg (abs_nonneg _) (mul_pos hP.α_pos hP.A_pos).le) hP.K0_pos.le
  have hret : ∀ t, (econPath P t).retained ≤ C * ρ ^ t := by
    intro t
    rw [retained_eq]
    have hK := econPath_K_pos P hP t
    have hαA := mul_pos hP.α_pos hP.A_pos
    calc P.retainedRate * (P.α * (P.A * (econPath P t).K))
        ≤ |P.retainedRate| * (P.α * P.A * (econPath P t).K) := by
          rw [show P.α * (P.A * (econPath P t).K) = P.α * P.A * (econPath P t).K by ring]
          exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |P.retainedRate| * (P.α * P.A * (P.K0 * ρ ^ t)) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          exact mul_le_mul_of_nonneg_left (hKρ t) hαA.le
      _ = C * ρ ^ t := by rw [hC]; ring
  have hstep : ∀ t, retainedStock P R0 (econPath P) (fundingPath x0 d) (t + 1)
      ≤ retainedStock P R0 (econPath P) (fundingPath x0 d) t + C * ρ ^ t - 1 := by
    intro t
    show retainedStock P R0 (econPath P) (fundingPath x0 d) t
        + (econPath P t).retained - draw P (econPath P t) - fundingPath x0 d t ≤ _
    have hdraw : 0 ≤ draw P (econPath P t) := by
      unfold draw; linarith [hS.1 t]
    linarith [hret t, hfloor t]
  have h1ρ : 0 < 1 - ρ := by linarith
  have hinv : ∀ t : ℕ, retainedStock P R0 (econPath P) (fundingPath x0 d) t
      + C * ρ ^ t / (1 - ρ) + t ≤ R0 + C / (1 - ρ) := by
    intro t
    induction t with
    | zero => simp [retainedStock]
    | succ t ih =>
      have hs := hstep t
      have heq : C * ρ ^ (t + 1) / (1 - ρ) = C * ρ ^ t / (1 - ρ) - C * ρ ^ t := by
        field_simp
        ring
      push_cast
      rw [heq]
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (R0 + C / (1 - ρ))
  have h := hinv n
  have hpos : 0 ≤ C * ρ ^ n / (1 - ρ) := div_nonneg (mul_nonneg hC0 (pow_nonneg hρ0 n)) h1ρ.le
  have := hS.2 n
  linarith

/-- **The two gaps force a knife edge.** With a uniquely most patient
type `i` and at least one unit of institutional funding every date,
if the dated price clears at every date and the stock settles, then
`β_i g = 1` exactly. -/
theorem gaps_force_knife_edge (P : CanonicalPrimitives I κ J) (hP : Regular P) {i : I}
    (hmax : ∀ j, j ≠ i → P.β j < P.β i) {x0 : InstitutionalState}
    {d : ℕ → Disturbance} (hfloor : ∀ t, 1 ≤ fundingPath x0 d t) {R0 : ℝ}
    (hPrice : DatedPriceSlack P) (hSettle : StockSettlement P R0 x0 d) :
    P.β i * growth P = 1 := by
  have hle := (capacity_of_priceSlack P hP hmax hPrice).1 i
  by_contra hne
  have hlt : P.β i * growth P < 1 := lt_of_le_of_ne hle hne
  refine stock_fails_when_shrinking P hP (fun j => ?_) hfloor R0 hSettle
  by_cases hj : j = i
  · rw [hj]; exact hlt
  · have := mul_le_mul_of_nonneg_right (hmax j hj).le (growth_pos hP).le
    linarith

/-! ### Sufficient primitive conditions on the knife edge -/

/-- **Concentrated start.** Type `i`'s saving weight beats every other
type's by the factor `ρ < 1`, and the other types' start shares are
small: `(1 - x0_i)/x0_i < 1 - ρ`. Conditions on primitives only. -/
def Concentrated (P : CanonicalPrimitives I κ J) (i : I) (ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ ρ < 1 ∧ (∀ j, j ≠ i → shareWeights P j ≤ ρ * shareWeights P i) ∧
    (1 - P.x0 i) / P.x0 i < 1 - ρ

/-- **On the knife edge.** Type `i` has `β g = 1`. -/
def OnKnifeEdge (P : CanonicalPrimitives I κ J) (i : I) : Prop :=
  P.β i * growth P = 1

/-- The capital floor implied by a concentrated start on the knife
edge: `K0 * (1 - ((1 - x0_i)/x0_i)/(1 - ρ))`. -/
noncomputable def capitalFloor (P : CanonicalPrimitives I κ J) (i : I) (ρ : ℝ) : ℝ :=
  P.K0 * (1 - (1 - P.x0 i) / P.x0 i / (1 - ρ))

/-- The institution's funding never exceeds `F`. A condition on the
institutional start and the disturbances only. -/
def FundingBound (x0 : InstitutionalState) (d : ℕ → Disturbance) (F : ℝ) : Prop :=
  ∀ t, fundingPath x0 d t ≤ F

/-- **Coverage.** At the capital floor, every type's retention less
its draw covers `F`. A condition on primitives only. -/
def Coverage (P : CanonicalPrimitives I κ J) (i : I) (ρ F : ℝ) : Prop :=
  ∀ j, F ≤ capitalFloor P i ρ * (P.retainedRate * (P.α * P.A) - typeDraw P j)

omit [Fintype I] [Fintype κ] [Fintype J] [Nonempty I] in
theorem shareWeights_mono (P : CanonicalPrimitives I κ J) (hβ : ∀ i, 0 < P.β i)
    {i j : I} (h : shareWeights P j ≤ shareWeights P i) : P.β j ≤ P.β i := by
  by_contra hlt
  push Not at hlt
  have := (shareWeights_lt_iff P hβ j i).mpr hlt
  linarith

/-- Other types' shares shrink at rate `ρ` relative to type `i`. -/
theorem share_ratio_bound (P : CanonicalPrimitives I κ J) (hP : Regular P) {i : I}
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hw : ∀ j, j ≠ i → shareWeights P j ≤ ρ * shareWeights P i) :
    ∀ t j, j ≠ i →
      (econPath P t).x j ≤ ρ ^ t * (P.x0 j / P.x0 i) * (econPath P t).x i := by
  intro t
  induction t with
  | zero =>
    intro j _
    show P.x0 j ≤ ρ ^ 0 * (P.x0 j / P.x0 i) * P.x0 i
    rw [pow_zero, one_mul, div_mul_cancel₀ _ (hP.x0_pos i).ne']
  | succ t ih =>
    intro j hj
    obtain ⟨hK, hx, hxsum⟩ := pairPath_spec' P hP t
    have hsh : (econPath P (t + 1)).x
        = ConstrainedShares.saveStep (shareWeights P) (econPath P t).x := by
      show (pairPath P (t + 1)).2 = ConstrainedShares.saveStep (shareWeights P) (pairPath P t).2
      exact successorShares_eq_saveStep P hP.β_pos hP.A_pos hP.α_pos hK
        (fun i => (hx i).le) hxsum
    rw [hsh]
    unfold ConstrainedShares.saveStep
    set D := ∑ k, shareWeights P k * (econPath P t).x k with hDdef
    have hD : 0 < D :=
      Finset.sum_pos (fun k _ => mul_pos (shareWeights_pos P hP.β_pos k)
        (econPath_x_pos P hP t k)) Finset.univ_nonempty
    have hxi := econPath_x_pos P hP t i
    have hxj := econPath_x_pos P hP t j
    have h1 := ih j hj
    have h2 := hw j hj
    have key : shareWeights P j * (econPath P t).x j
        ≤ ρ * shareWeights P i * (ρ ^ t * (P.x0 j / P.x0 i) * (econPath P t).x i) :=
      mul_le_mul h2 h1 hxj.le (mul_nonneg hρ0 (shareWeights_pos P hP.β_pos i).le)
    have heq : ρ ^ (t + 1) * (P.x0 j / P.x0 i) * (shareWeights P i * (econPath P t).x i / D)
        = (ρ * shareWeights P i * (ρ ^ t * (P.x0 j / P.x0 i) * (econPath P t).x i)) / D := by
      ring
    rw [heq]
    exact div_le_div_of_nonneg_right key hD.le

/-- Type `i`'s share approaches one at rate `ρ`. -/
theorem one_sub_share_le (P : CanonicalPrimitives I κ J) (hP : Regular P) {i : I}
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hw : ∀ j, j ≠ i → shareWeights P j ≤ ρ * shareWeights P i)
    (t : ℕ) : 1 - (econPath P t).x i ≤ ρ ^ t * ((1 - P.x0 i) / P.x0 i) := by
  classical
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset I) (econPath P t).x
    (Finset.mem_univ i)
  rw [econPath_x_sum P hP t] at hsplit
  have hsplit0 := Finset.add_sum_erase (Finset.univ : Finset I) P.x0 (Finset.mem_univ i)
  rw [hP.x0_sum] at hsplit0
  have hrest : 0 ≤ ∑ j ∈ Finset.univ.erase i, (econPath P t).x j :=
    Finset.sum_nonneg (fun j _ => (econPath_x_pos P hP t j).le)
  have hxi1 : (econPath P t).x i ≤ 1 := by linarith
  have hx0i := hP.x0_pos i
  have hb : ∀ j ∈ Finset.univ.erase i,
      (econPath P t).x j ≤ ρ ^ t / P.x0 i * P.x0 j := by
    intro j hj
    have hji := Finset.ne_of_mem_erase hj
    have h := share_ratio_bound P hP hρ0 hw t j hji
    have hc : 0 ≤ ρ ^ t * (P.x0 j / P.x0 i) :=
      mul_nonneg (pow_nonneg hρ0 t) (div_nonneg (hP.x0_pos j).le hx0i.le)
    calc (econPath P t).x j ≤ ρ ^ t * (P.x0 j / P.x0 i) * (econPath P t).x i := h
      _ ≤ ρ ^ t * (P.x0 j / P.x0 i) * 1 := mul_le_mul_of_nonneg_left hxi1 hc
      _ = ρ ^ t / P.x0 i * P.x0 j := by ring
  have hs := Finset.sum_le_sum hb
  rw [← Finset.mul_sum] at hs
  have h0 : (∑ j ∈ Finset.univ.erase i, P.x0 j) = 1 - P.x0 i := by linarith
  rw [h0] at hs
  have : ρ ^ t / P.x0 i * (1 - P.x0 i) = ρ ^ t * ((1 - P.x0 i) / P.x0 i) := by ring
  linarith

omit [Nonempty I] in
/-- A concentrated start on the knife edge rules out growth. -/
theorem noGrowth_of_knife (P : CanonicalPrimitives I κ J) (hP : Regular P) {i : I}
    {ρ : ℝ} (hconc : Concentrated P i ρ) (hedge : OnKnifeEdge P i) : NoGrowth P := by
  obtain ⟨hρ0, hρ1, hw, -⟩ := hconc
  intro j
  by_cases hj : j = i
  · rw [hj]; exact hedge.le
  · have hwi := shareWeights_pos P hP.β_pos i
    have hle : shareWeights P j ≤ shareWeights P i := by
      have := hw j hj
      nlinarith
    have hβ := shareWeights_mono P hP.β_pos hle
    have := mul_le_mul_of_nonneg_right hβ (growth_pos hP).le
    unfold OnKnifeEdge at hedge
    linarith

/-- **Capital floor on the knife edge.** With a concentrated start,
capital never falls below `capitalFloor`, which is positive. -/
theorem capital_floor (P : CanonicalPrimitives I κ J) (hP : Regular P) {i : I}
    {ρ : ℝ} (hconc : Concentrated P i ρ) (hedge : OnKnifeEdge P i) :
    0 < capitalFloor P i ρ ∧ ∀ t, capitalFloor P i ρ ≤ (econPath P t).K := by
  obtain ⟨hρ0, hρ1, hw, hstart⟩ := hconc
  have hN := noGrowth_of_knife P hP ⟨hρ0, hρ1, hw, hstart⟩ hedge
  set C := (1 - P.x0 i) / P.x0 i with hC
  have h1ρ : 0 < 1 - ρ := by linarith
  have hx0i := hP.x0_pos i
  have hC0 : 0 ≤ C := by
    have hx1 : P.x0 i ≤ 1 := by
      classical
      have h := Finset.single_le_sum (fun j _ => (hP.x0_pos j).le) (Finset.mem_univ i)
      rwa [hP.x0_sum] at h
    exact div_nonneg (by linarith) hx0i.le
  have hK0 := hP.K0_pos
  have hfl : ∀ t, P.K0 * (1 - C * (1 - ρ ^ t) / (1 - ρ)) ≤ (econPath P t).K := by
    intro t
    induction t with
    | zero => simp; rfl
    | succ t ih =>
      rw [K_step P hP t]
      have hKt := econPath_K_pos P hP t
      have hKle := K_le_K0 P hP hN t
      have hxi := one_sub_share_le P hP hρ0 hw t
      have hag : (econPath P t).x i ≤ aggPatience P (econPath P t).x * growth P := by
        rw [agg_growth_eq]
        have h := Finset.single_le_sum (f := fun j => (econPath P t).x j * (P.β j * growth P))
          (fun j _ => mul_nonneg (econPath_x_pos P hP t j).le
            (mul_pos (hP.β_pos j) (growth_pos hP)).le) (Finset.mem_univ i)
        unfold OnKnifeEdge at hedge
        rw [hedge, mul_one] at h
        exact h
      have hCρ : 0 ≤ C * ρ ^ t := mul_nonneg hC0 (pow_nonneg hρ0 t)
      have hstep : (econPath P t).K - C * ρ ^ t * P.K0
          ≤ aggPatience P (econPath P t).x * growth P * (econPath P t).K := by
        have e1 : (1 - C * ρ ^ t) * (econPath P t).K
            ≤ (econPath P t).x i * (econPath P t).K :=
          mul_le_mul_of_nonneg_right (by linarith) hKt.le
        have e2 : (econPath P t).x i * (econPath P t).K
            ≤ aggPatience P (econPath P t).x * growth P * (econPath P t).K :=
          mul_le_mul_of_nonneg_right hag hKt.le
        have e3 : C * ρ ^ t * (econPath P t).K ≤ C * ρ ^ t * P.K0 :=
          mul_le_mul_of_nonneg_left hKle hCρ
        nlinarith
      have heq : P.K0 * (1 - C * (1 - ρ ^ (t + 1)) / (1 - ρ))
          = P.K0 * (1 - C * (1 - ρ ^ t) / (1 - ρ)) - C * ρ ^ t * P.K0 := by
        field_simp
        ring
      rw [heq]
      linarith
  have hfloor_pos : 0 < capitalFloor P i ρ := by
    unfold capitalFloor
    rw [← hC]
    have : C / (1 - ρ) < 1 := (div_lt_one h1ρ).mpr hstart
    exact mul_pos hK0 (by linarith)
  refine ⟨hfloor_pos, fun t => le_trans ?_ (hfl t)⟩
  unfold capitalFloor
  rw [← hC]
  apply mul_le_mul_of_nonneg_left _ hK0.le
  have hρt : 0 ≤ ρ ^ t := pow_nonneg hρ0 t
  have : C * (1 - ρ ^ t) / (1 - ρ) ≤ C / (1 - ρ) := by
    apply div_le_div_of_nonneg_right _ h1ρ.le
    nlinarith
  linarith

/-- Retention less the draw on the 1771 path, per type. -/
theorem retained_sub_draw (P : CanonicalPrimitives I κ J) (hP : Regular P) (t : ℕ) :
    (econPath P t).retained - draw P (econPath P t)
      = (econPath P t).K * ∑ j, (econPath P t).x j
          * (P.retainedRate * (P.α * P.A) - typeDraw P j) := by
  rw [retained_eq, draw_eq P hP t]
  have e : ∀ j, (econPath P t).x j * (P.retainedRate * (P.α * P.A) - typeDraw P j)
      = P.retainedRate * (P.α * P.A) * (econPath P t).x j
        - (econPath P t).x j * typeDraw P j := fun j => by ring
  rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_sub_distrib, ← Finset.mul_sum,
    econPath_x_sum P hP t]
  ring

/-- **The settlement gap from primitives, on the knife edge.** With a
concentrated start on the knife edge, every type's draw nonnegative,
coverage of a funding bound at the capital floor, and that funding
bound on the institutional path, retention covers the draw and the
funding at every date. -/
theorem retainedSettlement_of_primitives (P : CanonicalPrimitives I κ J) (hP : Regular P)
    {i : I} {ρ F : ℝ} (hconc : Concentrated P i ρ) (hedge : OnKnifeEdge P i)
    (hD : SavingWithinInvestment P) (hcov : Coverage P i ρ F)
    {x0 : InstitutionalState} {d : ℕ → Disturbance} (hF : FundingBound x0 d F) :
    RetainedSettlement P x0 d := by
  obtain ⟨hfl0, hfl⟩ := capital_floor P hP hconc hedge
  have hF0 : 0 ≤ F := le_trans (by unfold fundingPath; positivity) (hF 0)
  intro t
  refine ⟨saving_le_investment_of_types P hP hD t, ?_⟩
  have hflow := retained_sub_draw P hP t
  have he : ∀ j, F ≤ (econPath P t).K * (P.retainedRate * (P.α * P.A) - typeDraw P j) := by
    intro j
    have hc := hcov j
    have hej : 0 ≤ P.retainedRate * (P.α * P.A) - typeDraw P j := by
      by_contra hneg
      push Not at hneg
      have : capitalFloor P i ρ * (P.retainedRate * (P.α * P.A) - typeDraw P j) < 0 :=
        mul_neg_of_pos_of_neg hfl0 hneg
      linarith
    exact le_trans hc (mul_le_mul_of_nonneg_right (hfl t) hej)
  have hsum : F ≤ (econPath P t).K * ∑ j, (econPath P t).x j
      * (P.retainedRate * (P.α * P.A) - typeDraw P j) := by
    rw [Finset.mul_sum]
    have h2 : (∑ j, (econPath P t).x j * F) = F := by
      rw [← Finset.sum_mul, econPath_x_sum P hP t, one_mul]
    rw [← h2]
    refine Finset.sum_le_sum (fun j _ => ?_)
    have := mul_le_mul_of_nonneg_left (he j) (econPath_x_pos P hP t j).le
    linarith
  have hft := hF t
  unfold fundingPath at hft
  unfold draw at hflow
  linarith

/-- The active settlement gap from primitives, on the knife edge. -/
theorem activeSettlement_of_primitives (P : CanonicalPrimitives I κ J) (hP : Regular P)
    {i : I} {ρ F : ℝ} (hconc : Concentrated P i ρ) (hedge : OnKnifeEdge P i)
    (hD : SavingWithinInvestment P) (hcov : Coverage P i ρ F)
    {x0 : InstitutionalState} {d : ℕ → Disturbance} (hF : FundingBound x0 d F)
    {R0 B : ℝ} (hR0 : 0 ≤ R0) (hR0B : R0 ≤ B) : ActiveSettlement P R0 B x0 d :=
  activeSettlement_of_flow hR0 hR0B
    (retainedSettlement_of_primitives P hP hconc hedge hD hcov hF)

/-! ## 4. The restated loop theorem -/

/-- Funding drawn along a loop path. -/
def pathFunding (path : ℕ → LoopState I κ J) (s : ℕ) : ℝ :=
  ((maintenanceAction (path s).inst).funding : ℝ)

/-- **The loop conclusion with the active stock.** A dated path on
which every link holds, the institution stays in K_I and in its OWRV
kernel, ownership follows its law, the dated price clears, new saving
does not exceed investment, the active stock is nonnegative and never
exceeds the buffer, payouts are nonnegative, goods balance with
payouts included, and each owner's escrow plus its share of the stock
covers its share of the draw and of the funding. -/
def LoopConclusionActive (P : CanonicalPrimitives I κ J) (R0 B : ℝ)
    (x0 : InstitutionalState) (d : ℕ → Disturbance) : Prop :=
  ∃ path : ℕ → LoopState I κ J,
    JointEquilibrium P (fun t => (path t).econ) ∧
    (path 0).inst = x0 ∧
    (∀ t, LinksAt P (d t) (path t) (path (t + 1))) ∧
    (∀ t, InstitutionalViability (path t).inst ∧
      (path t).inst ∈ OWRV.RecursiveViability.Kern institutionalSys) ∧
    OwnershipLaw P path ∧
    (∀ t, DatedPriceClears P (path t).econ) ∧
    (∀ t, settledSaving (path t).econ ≤ investment P (path t).econ) ∧
    (∀ t, 0 ≤ activeStock P R0 B (fun s => (path s).econ) (pathFunding path) t) ∧
    (∀ t, activeStock P R0 B (fun s => (path s).econ) (pathFunding path) t ≤ B) ∧
    (∀ t, 0 ≤ payout P R0 B (fun s => (path s).econ) (pathFunding path) t) ∧
    (∀ t, GoodsBalancePaid P (path t).econ (pathFunding path t)
      (payout P R0 B (fun s => (path s).econ) (pathFunding path) t)
      (activeStock P R0 B (fun s => (path s).econ) (pathFunding path) t)
      (activeStock P R0 B (fun s => (path s).econ) (pathFunding path) (t + 1))) ∧
    (∀ t i, (path t).econ.x i * (draw P (path t).econ + pathFunding path t)
      ≤ (path t).econ.esc i
        + (path t).econ.x i * activeStock P R0 B (fun s => (path s).econ) (pathFunding path) t)

/-- On any path meeting the 1771 equilibrium and the institutional
links, the active stock is the canonical one. -/
theorem activeStock_path_eq {P : CanonicalPrimitives I κ J} (hP : Regular P)
    {R0 B : ℝ} {x0 : InstitutionalState} {d : ℕ → Disturbance}
    {path : ℕ → LoopState I κ J} (hEq : JointEquilibrium P (fun t => (path t).econ))
    (h0 : (path 0).inst = x0) (hl : ∀ t, LinksAt P (d t) (path t) (path (t + 1))) :
    ∀ t, activeStock P R0 B (fun s => (path s).econ) (pathFunding path) t
      = activeStock P R0 B (econPath P) (fundingPath x0 d) t := by
  have hinst := path_inst_eq h0 hl
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    obtain ⟨h1, h2⟩ := saving_investment_unique P hP hEq t
    have hret : (path t).econ.retained = (econPath P t).retained :=
      (equilibrium_path_unique P hEq (econPath_equilibrium P hP) t).2.2.2.2.2.2.2.2.1
    have e1 : draw P (path t).econ = draw P (econPath P t) := by
      unfold draw
      rw [h1, h2]
    simp only [activeStock]
    rw [ih, hret, e1]
    unfold pathFunding
    rw [hinst t]
    rfl

/-- **The remaining gap is necessary.** Any path meeting the active
conclusion gives back `ActiveSettlement`. -/
theorem activeSettlement_of_conclusion {P : CanonicalPrimitives I κ J} (hP : Regular P)
    {R0 B : ℝ} {x0 : InstitutionalState} {d : ℕ → Disturbance}
    (h : LoopConclusionActive P R0 B x0 d) : ActiveSettlement P R0 B x0 d := by
  obtain ⟨path, hEq, h0, hl, -, -, -, hsav, hstock, -⟩ := h
  refine ⟨fun t => ?_, fun t => ?_⟩
  · obtain ⟨h1, h2⟩ := saving_investment_unique P hP hEq t
    have := hsav t
    rwa [h1, h2] at this
  · rw [← activeStock_path_eq hP hEq h0 hl t]
    exact hstock t

/-- Any path meeting the active conclusion gives back
`DatedPriceSlack`. -/
theorem priceSlack_of_active_conclusion {P : CanonicalPrimitives I κ J} (hP : Regular P)
    {R0 B : ℝ} {x0 : InstitutionalState} {d : ℕ → Disturbance}
    (h : LoopConclusionActive P R0 B x0 d) : DatedPriceSlack P := by
  obtain ⟨path, hEq, -, -, -, -, hprice, -⟩ := h
  intro t
  have hc := (datedPrice_clears_iff P hP (hEq.1 t)).mp (hprice t)
  have hK : (path t).econ.K = (econPath P t).K := (loop_econ_unique P hP hEq t).1
  rwa [hK] at hc

/-- **The loop theorem, second form (PARTIAL).** From the Stage 1771
primitives, a viable institutional start, any named disturbances, the
primitive price condition `hCap` and the one remaining named gap
`hSettle`, the whole loop closes with the active stock: the earlier
headline's links, institutions, ownership law and price clearing, new
saving within investment, an active stock that is nonnegative and
never above the buffer, nonnegative payouts, goods balance with
payouts, and per-owner financing.

Remaining named gap: `hSettle`. `hCap` is a condition on primitives
only, and is also necessary with a uniquely most patient type
(`priceSlack_iff_capacity`). Not claimed: household optimality
(1108), kappa level (1793), joint fixed point (Gate D). -/
theorem endogenous_loop_closes_active_PARTIAL (P : CanonicalPrimitives I κ J)
    (hP : Regular P) {R0 B : ℝ} (hR0B : R0 ≤ B) (x0 : InstitutionalState)
    (hx0 : InstitutionalViability x0) (d : ℕ → Disturbance)
    (hCap : PriceCapacity P)
    (hSettle : ActiveSettlement P R0 B x0 d) :
    LoopConclusionActive P R0 B x0 d := by
  obtain ⟨path, hEq, h0, hl, hinst, hlaw, hprice, hsav, -⟩ :=
    endogenous_loop_closes_PARTIAL P hP R0 x0 hx0 d (priceSlack_of_capacity P hP hCap)
      (stockSettlement_of_active hSettle)
  have hst := activeStock_path_eq (R0 := R0) (B := B) hP hEq h0 hl
  refine ⟨path, hEq, h0, hl, hinst, hlaw, hprice, hsav, fun t => ?_,
    activeStock_le_buffer P hR0B _ _, payout_nonneg P R0 B _ _, fun t => ?_,
    fun t i => ?_⟩
  · rw [hst t]; exact hSettle.2 t
  · refine goodsBalancePaid_of_legs P hP.Lbar_pos (hEq.1 t) _ _ _ _ ?_
    unfold payout preStock
    ring
  · obtain ⟨-, hx, -, -, -, -, -, -, -, -, -, -, hesc, -, -⟩ := hEq.1 t
    have hnn : 0 ≤ activeStock P R0 B (fun s => (path s).econ) (pathFunding path) (t + 1) := by
      rw [hst (t + 1)]; exact hSettle.2 (t + 1)
    rw [activeStock_succ] at hnn
    have hpre := le_trans hnn (min_le_right _ _)
    unfold preStock at hpre
    rw [hesc i]
    nlinarith [mul_nonneg (hx i).le hpre]

/-- **The loop closes on the knife edge, from primitives.** Every
hypothesis here is a condition on primitives or on the institutional
events: a concentrated start on the knife edge, demand at the start
capital within capacity, every type's draw nonnegative, coverage of a
funding bound at the capital floor, and that funding bound. The
knife edge is forced: `gaps_force_knife_edge`. -/
theorem loop_closes_on_knife_edge (P : CanonicalPrimitives I κ J) (hP : Regular P)
    {i : I} {ρ F : ℝ} (hconc : Concentrated P i ρ) (hedge : OnKnifeEdge P i)
    (hcap0 : FirmOptimalComputeDemand.Cstar P.A P.α P.γ P.K0 P.Lbar
      (JointComputeFactorChoice.unitCost P.q P.a) ≤ ∑ j, P.cap j)
    (hD : SavingWithinInvestment P) (hcov : Coverage P i ρ F)
    {x0 : InstitutionalState} (hx0 : InstitutionalViability x0) {d : ℕ → Disturbance}
    (hF : FundingBound x0 d F) {R0 B : ℝ} (hR0 : 0 ≤ R0) (hR0B : R0 ≤ B) :
    LoopConclusionActive P R0 B x0 d :=
  endogenous_loop_closes_active_PARTIAL P hP hR0B x0 hx0 d
    ⟨noGrowth_of_knife P hP hconc hedge, hcap0⟩
    (activeSettlement_of_primitives P hP hconc hedge hD hcov hF hR0 hR0B)


/-! ## 5. Capacity that grows with capital (model change) -/

/-- **Capacity law (model change).** At a date with capital `K`,
operator `j`'s compute capacity is `θ j * K`. The 1771 core keeps a
fixed capacity record; this law replaces it in the price leg only. -/
def grownCap (θ : J → ℝ) (K : ℝ) : J → ℝ := fun j => θ j * K

/-- The compute market clears at the dated price coordinate against a
given capacity `c`. With `c = P.cap` this is `DatedPriceClears`. -/
def DatedPriceClearsCap (P : CanonicalPrimitives I κ J) (c : J → ℝ)
    (z : JointState I κ J) : Prop :=
  ∃ w r p C cons invG Mh : ℝ, ∃ alloc : J → ℝ,
    EndogenousFactorPriceClearing.FactorPriceClearing
      P.A P.α P.γ z.K P.Lbar P.q P.a c w r p C cons invG Mh alloc ∧
    ∀ k, z.p k = p

/-- The compute market clears at the dated price coordinate, with the
capacity law at the date's capital. -/
abbrev DatedPriceClearsGrown (P : CanonicalPrimitives I κ J) (θ : J → ℝ)
    (z : JointState I κ J) : Prop :=
  DatedPriceClearsCap P (grownCap θ z.K) z

/-- **The capacity law as a hypothesis.** The dated capacity path
`capPath` follows the law: at every date it is `θ` times that date's
capital on the 1771 path. -/
def CapacityLaw (P : CanonicalPrimitives I κ J) (θ : J → ℝ) (capPath : ℕ → J → ℝ) :
    Prop :=
  ∀ t, capPath t = grownCap θ (econPath P t).K

/-- No type shrinks: `β g ≥ 1` for every type. -/
def NoShrink (P : CanonicalPrimitives I κ J) : Prop :=
  ∀ i, 1 ≤ P.β i * growth P

/-- **The capacity-growth condition.** Capacity per unit of capital is
nonnegative with a positive total, capital and compute shares together
leave labour a nonnegative share (`α + γ ≤ 1`), and demand at the start
capital fits the start capacity. Conditions on primitives only. -/
structure CapacityGrowth (P : CanonicalPrimitives I κ J) (θ : J → ℝ) : Prop where
  θ_nonneg : ∀ j, 0 ≤ θ j
  θ_pos : 0 < ∑ j, θ j
  returns : P.α + P.γ ≤ 1
  start : FirmOptimalComputeDemand.Cstar P.A P.α P.γ P.K0 P.Lbar
    (JointComputeFactorChoice.unitCost P.q P.a) ≤ (∑ j, θ j) * P.K0

/-- **Coverage at the start capital.** Every type's retention less its
draw, at the start capital, covers `F`. A condition on primitives
only. -/
def CoverageAtStart (P : CanonicalPrimitives I κ J) (F : ℝ) : Prop :=
  ∀ j, F ≤ P.K0 * (P.retainedRate * (P.α * P.A) - typeDraw P j)

omit [Nonempty I] in
/-- Compute demand grows at most linearly in capital when `α + γ ≤ 1`. -/
theorem cstar_le_linear {A α γ L p K0 K : ℝ} (hA : 0 < A) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hL : 0 < L) (hp : 0 < p) (hαγ : α + γ ≤ 1) (hK0 : 0 < K0) (hK : K0 ≤ K) :
    FirmOptimalComputeDemand.Cstar A α γ K L p
      ≤ FirmOptimalComputeDemand.Cstar A α γ K0 L p * (K / K0) := by
  have hKpos : 0 < K := lt_of_lt_of_le hK0 hK
  set s := 1 / (1 - γ) with hs
  set c := γ * A * L ^ (1 - α - γ) / p with hc
  have hc0 : 0 < c := div_pos (mul_pos (mul_pos hγ hA) (Real.rpow_pos_of_pos hL _)) hp
  have hform : ∀ X : ℝ, 0 < X →
      FirmOptimalComputeDemand.Cstar A α γ X L p = c ^ s * X ^ (α * s) := by
    intro X hX
    unfold FirmOptimalComputeDemand.Cstar FirmOptimalComputeDemand.base
    rw [show γ * (A * X ^ α * L ^ (1 - α - γ)) / p = c * X ^ α by rw [hc]; ring]
    rw [Real.mul_rpow hc0.le (Real.rpow_nonneg hX.le _), ← Real.rpow_mul hX.le]
  rw [hform K hKpos, hform K0 hK0]
  have hr : 1 ≤ K / K0 := (one_le_div hK0).mpr hK
  have hexp : α * s ≤ 1 := by
    rw [hs, mul_one_div, div_le_one (by linarith)]
    linarith
  have h1 : (K / K0) ^ (α * s) ≤ K / K0 := by
    have := Real.rpow_le_rpow_of_exponent_le hr hexp
    rwa [Real.rpow_one] at this
  have hsplit : K ^ (α * s) = (K / K0) ^ (α * s) * K0 ^ (α * s) := by
    rw [← Real.mul_rpow (div_nonneg hKpos.le hK0.le) hK0.le, div_mul_cancel₀ _ hK0.ne']
  rw [hsplit]
  have hc' : 0 ≤ c ^ s := Real.rpow_nonneg hc0.le _
  have hK0' : 0 ≤ K0 ^ (α * s) := Real.rpow_nonneg hK0.le _
  calc c ^ s * ((K / K0) ^ (α * s) * K0 ^ (α * s))
      = c ^ s * K0 ^ (α * s) * (K / K0) ^ (α * s) := by ring
    _ ≤ c ^ s * K0 ^ (α * s) * (K / K0) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg hc' hK0')

/-- Under `NoShrink`, capital never falls below its start. -/
theorem K0_le_K (P : CanonicalPrimitives I κ J) (hP : Regular P) (hN : NoShrink P) :
    ∀ t, P.K0 ≤ (econPath P t).K := by
  intro t
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [K_step P hP t]
    have hm : 1 ≤ aggPatience P (econPath P t).x * growth P := by
      rw [agg_growth_eq]
      calc (1 : ℝ) = ∑ i, (econPath P t).x i * 1 := by
            rw [← Finset.sum_mul, econPath_x_sum P hP t, one_mul]
        _ ≤ ∑ i, (econPath P t).x i * (P.β i * growth P) :=
            Finset.sum_le_sum (fun i _ =>
              mul_le_mul_of_nonneg_left (hN i) (econPath_x_pos P hP t i).le)
    have hK := econPath_K_pos P hP t
    nlinarith

/-- **Price with the capacity law, from primitives.** Under
`CapacityGrowth` and `NoShrink`, demand at the unit-cost price fits the
grown capacity at every date. -/
theorem grownPriceSlack (P : CanonicalPrimitives I κ J) (hP : Regular P) {θ : J → ℝ}
    (hC : CapacityGrowth P θ) (hN : NoShrink P) (t : ℕ) :
    FirmOptimalComputeDemand.Cstar P.A P.α P.γ (econPath P t).K P.Lbar
      (JointComputeFactorChoice.unitCost P.q P.a) ≤ ∑ j, grownCap θ (econPath P t).K j := by
  have hK0 := hP.K0_pos
  have hle := K0_le_K P hP hN t
  have h := cstar_le_linear hP.A_pos hP.γ_pos hP.γ_lt_one hP.Lbar_pos hP.unitCost_pos
    hC.returns hK0 hle
  have hsum : (∑ j, grownCap θ (econPath P t).K j) = (∑ j, θ j) * (econPath P t).K := by
    unfold grownCap
    rw [Finset.sum_mul]
  rw [hsum]
  refine le_trans h ?_
  have hr : 0 ≤ (econPath P t).K / P.K0 := div_nonneg (econPath_K_pos P hP t).le hK0.le
  calc FirmOptimalComputeDemand.Cstar P.A P.α P.γ P.K0 P.Lbar
        (JointComputeFactorChoice.unitCost P.q P.a) * ((econPath P t).K / P.K0)
      ≤ (∑ j, θ j) * P.K0 * ((econPath P t).K / P.K0) := mul_le_mul_of_nonneg_right hC.start hr
    _ = (∑ j, θ j) * (econPath P t).K := by field_simp

omit [Nonempty I] in
/-- Regularity survives a change of the capacity record. -/
theorem regular_withCap {P : CanonicalPrimitives I κ J} (hP : Regular P) {c : J → ℝ}
    (hc : ∀ j, 0 ≤ c j) (hcpos : 0 < ∑ j, c j) : Regular { P with cap := c } where
  β_pos := hP.β_pos
  A_pos := hP.A_pos
  α_pos := hP.α_pos
  α_lt_one := hP.α_lt_one
  δ_le_one := hP.δ_le_one
  K0_pos := hP.K0_pos
  x0_pos := hP.x0_pos
  x0_sum := hP.x0_sum
  Lbar_pos := hP.Lbar_pos
  γ_pos := hP.γ_pos
  γ_lt_one := hP.γ_lt_one
  unitCost_pos := hP.unitCost_pos
  cap_nonneg := hc
  cap_pos := hcpos

/-- At every date of the 1771 path the dated price clears the compute
market under the capacity law (Stage 1247 construction through
`unitCost_clears_iff`). -/
theorem grownPrice_clears (P : CanonicalPrimitives I κ J) (hP : Regular P) {θ : J → ℝ}
    (hC : CapacityGrowth P θ) (hN : NoShrink P) (t : ℕ) :
    DatedPriceClearsGrown P θ (econPath P t) := by
  have hK := econPath_K_pos P hP t
  have hc : ∀ j, 0 ≤ grownCap θ (econPath P t).K j :=
    fun j => mul_nonneg (hC.θ_nonneg j) hK.le
  have hcpos : 0 < ∑ j, grownCap θ (econPath P t).K j := by
    unfold grownCap
    rw [← Finset.sum_mul]
    exact mul_pos hC.θ_pos hK
  have hPt := regular_withCap hP hc hcpos
  obtain ⟨w, r, C, cons, invG, Mh, alloc, h⟩ :=
    (unitCost_clears_iff { P with cap := grownCap θ (econPath P t).K } hPt hK).mpr
      (grownPriceSlack P hP hC hN t)
  exact ⟨w, r, _, C, cons, invG, Mh, alloc, h, fun k => rfl⟩

/-- **Settlement from a capital floor.** With capital never below
`Kf > 0`, every type's draw nonnegative, retention less draw at `Kf`
covering `F`, and funding at most `F`, retention covers the draw and
the funding at every date. -/
theorem retainedSettlement_of_floor (P : CanonicalPrimitives I κ J) (hP : Regular P)
    {Kf F : ℝ} (hKf : 0 < Kf) (hfl : ∀ t, Kf ≤ (econPath P t).K)
    (hD : SavingWithinInvestment P)
    (hcov : ∀ j, F ≤ Kf * (P.retainedRate * (P.α * P.A) - typeDraw P j))
    {x0 : InstitutionalState} {d : ℕ → Disturbance} (hF : FundingBound x0 d F) :
    RetainedSettlement P x0 d := by
  have hF0 : 0 ≤ F := le_trans (by unfold fundingPath; positivity) (hF 0)
  intro t
  refine ⟨saving_le_investment_of_types P hP hD t, ?_⟩
  have hflow := retained_sub_draw P hP t
  have he : ∀ j, F ≤ (econPath P t).K * (P.retainedRate * (P.α * P.A) - typeDraw P j) := by
    intro j
    have hc := hcov j
    have hej : 0 ≤ P.retainedRate * (P.α * P.A) - typeDraw P j := by
      by_contra hneg
      push Not at hneg
      have : Kf * (P.retainedRate * (P.α * P.A) - typeDraw P j) < 0 :=
        mul_neg_of_pos_of_neg hKf hneg
      linarith
    exact le_trans hc (mul_le_mul_of_nonneg_right (hfl t) hej)
  have hsum : F ≤ (econPath P t).K * ∑ j, (econPath P t).x j
      * (P.retainedRate * (P.α * P.A) - typeDraw P j) := by
    rw [Finset.mul_sum]
    have h2 : (∑ j, (econPath P t).x j * F) = F := by
      rw [← Finset.sum_mul, econPath_x_sum P hP t, one_mul]
    rw [← h2]
    refine Finset.sum_le_sum (fun j _ => ?_)
    have := mul_le_mul_of_nonneg_left (he j) (econPath_x_pos P hP t j).le
    linarith
  have hft := hF t
  unfold fundingPath at hft
  unfold draw at hflow
  linarith

/-- **The loop conclusion with a dated capacity path.** As
`LoopConclusionActive`, with the dated price clearing the compute
market against `capPath t` at date `t`. -/
def LoopConclusionGrown (P : CanonicalPrimitives I κ J) (capPath : ℕ → J → ℝ) (R0 B : ℝ)
    (x0 : InstitutionalState) (d : ℕ → Disturbance) : Prop :=
  ∃ path : ℕ → LoopState I κ J,
    JointEquilibrium P (fun t => (path t).econ) ∧
    (path 0).inst = x0 ∧
    (∀ t, LinksAt P (d t) (path t) (path (t + 1))) ∧
    (∀ t, InstitutionalViability (path t).inst ∧
      (path t).inst ∈ OWRV.RecursiveViability.Kern institutionalSys) ∧
    OwnershipLaw P path ∧
    (∀ t, DatedPriceClearsCap P (capPath t) (path t).econ) ∧
    (∀ t, settledSaving (path t).econ ≤ investment P (path t).econ) ∧
    (∀ t, 0 ≤ activeStock P R0 B (fun s => (path s).econ) (pathFunding path) t) ∧
    (∀ t, activeStock P R0 B (fun s => (path s).econ) (pathFunding path) t ≤ B) ∧
    (∀ t, 0 ≤ payout P R0 B (fun s => (path s).econ) (pathFunding path) t) ∧
    (∀ t, GoodsBalancePaid P (path t).econ (pathFunding path t)
      (payout P R0 B (fun s => (path s).econ) (pathFunding path) t)
      (activeStock P R0 B (fun s => (path s).econ) (pathFunding path) t)
      (activeStock P R0 B (fun s => (path s).econ) (pathFunding path) (t + 1))) ∧
    (∀ t i, (path t).econ.x i * (draw P (path t).econ + pathFunding path t)
      ≤ (path t).econ.esc i
        + (path t).econ.x i * activeStock P R0 B (fun s => (path s).econ) (pathFunding path) t)

/-- The settlement gap can be read back from the grown conclusion. -/
theorem activeSettlement_of_grown_conclusion {P : CanonicalPrimitives I κ J} (hP : Regular P)
    {capPath : ℕ → J → ℝ} {R0 B : ℝ} {x0 : InstitutionalState} {d : ℕ → Disturbance}
    (h : LoopConclusionGrown P capPath R0 B x0 d) : ActiveSettlement P R0 B x0 d := by
  obtain ⟨path, hEq, h0, hl, -, -, -, hsav, hstock, -⟩ := h
  refine ⟨fun t => ?_, fun t => ?_⟩
  · obtain ⟨h1, h2⟩ := saving_investment_unique P hP hEq t
    have := hsav t
    rwa [h1, h2] at this
  · rw [← activeStock_path_eq hP hEq h0 hl t]
    exact hstock t

/-- **The loop closes off the knife edge with growing capacity
(PROVED under the capacity law).** From the Stage 1771 primitives, the
capacity law as a named hypothesis (`hLaw`: the dated capacity path is
`grownCap θ` at each date's capital), a viable institutional start and
any named disturbances, under conditions on primitives and events only
(`CapacityGrowth`, `NoShrink`, `SavingWithinInvestment`,
`CoverageAtStart`, `FundingBound`) and `0 ≤ R0 ≤ B`, the whole loop
closes: every link, institutions in K_I and the OWRV kernel, the
ownership law, the dated price clearing under grown capacity, new
saving within investment, the active stock nonnegative and at most
`B`, nonnegative payouts, goods balance with payouts, and per-owner
financing. No outcome-level gap is assumed. Not claimed: household
optimality (1108), kappa level (1793), joint fixed point (Gate D). -/
theorem loop_closes_with_capacity_growth (P : CanonicalPrimitives I κ J) (hP : Regular P)
    {θ : J → ℝ} {capPath : ℕ → J → ℝ} (hLaw : CapacityLaw P θ capPath)
    (hC : CapacityGrowth P θ) (hN : NoShrink P) (hD : SavingWithinInvestment P)
    {F : ℝ} (hcov : CoverageAtStart P F) {x0 : InstitutionalState}
    (hx0 : InstitutionalViability x0) {d : ℕ → Disturbance} (hF : FundingBound x0 d F)
    {R0 B : ℝ} (hR0 : 0 ≤ R0) (hR0B : R0 ≤ B) :
    LoopConclusionGrown P capPath R0 B x0 d := by
  have hSettle : ActiveSettlement P R0 B x0 d :=
    activeSettlement_of_flow hR0 hR0B
      (retainedSettlement_of_floor P hP hP.K0_pos (K0_le_K P hP hN) hD hcov hF)
  have hEq := econPath_equilibrium P hP
  have hlegs : ∀ t, StateLegs P (econPath P t) := hEq.1
  refine ⟨loopPath P x0 d, hEq, rfl, fun t => ?_, fun t => ?_, ownership_law_econ P hP,
    fun t => by rw [hLaw t]; exact grownPrice_clears P hP hC hN t, hSettle.1, hSettle.2,
    activeStock_le_buffer P hR0B _ _, payout_nonneg P R0 B _ _, fun t => ?_, fun t i => ?_⟩
  · obtain ⟨hK, hx, hxsum, hbal, -, -, hm, -, -, -, -, -, hesc, -, -⟩ := hlegs t
    refine ⟨hm, income_exhausts_of_legs P hP.Lbar_pos (hlegs t),
      payout_split_of_legs P hP.Lbar_pos (hlegs t), hesc,
      hEq.2.1 t, ?_, hbal, rfl⟩
    show (econPath P (t + 1)).x = _
    rw [hEq.2.2.1 t]
    exact successorShares_eq_saveStep P hP.β_pos hP.A_pos hP.α_pos hK (fun i => (hx i).le) hxsum
  · have hv := instPath_viable x0 hx0 d t
    exact ⟨hv, viable_subset_kernel hv⟩
  · show GoodsBalancePaid P (econPath P t) (fundingPath x0 d t)
      (payout P R0 B (econPath P) (fundingPath x0 d) t)
      (activeStock P R0 B (econPath P) (fundingPath x0 d) t)
      (activeStock P R0 B (econPath P) (fundingPath x0 d) (t + 1))
    refine goodsBalancePaid_of_legs P hP.Lbar_pos (hlegs t) _ _ _ _ ?_
    unfold payout preStock
    ring
  · obtain ⟨-, hx, -, -, -, -, -, -, -, -, -, -, hesc, -, -⟩ := hlegs t
    have hnn := hSettle.2 (t + 1)
    rw [activeStock_succ] at hnn
    have hpre := le_trans hnn (min_le_right _ _)
    unfold preStock at hpre
    show (econPath P t).x i * (draw P (econPath P t) + fundingPath x0 d t)
      ≤ (econPath P t).esc i
        + (econPath P t).x i * activeStock P R0 B (econPath P) (fundingPath x0 d) t
    rw [hesc i]
    nlinarith [mul_nonneg (hx i).le hpre]

/-! ### Witness off the knife edge -/

/-- The growing economy: patience `1/4` and `1/2`, `A = 8`, `α = 1/2`,
`γ = 1/4`, full depreciation, `K0 = 10000`, shares `1/20` and `19/20`,
unit-cost price 200, fixed capacity record one, retained rate `r`.
Here `g = 4`: the impatient type has `β g = 1` and the patient type
`β g = 2`, so the most patient type is off the knife edge. -/
noncomputable def growParR (r : ℝ) : CanonicalPrimitives (Fin 2) (Fin 1) (Fin 1) where
  β := ![1 / 4, 1 / 2]
  A := 8
  α := 1 / 2
  γ := 1 / 4
  δ := 1
  lam := 1
  Lbar := 1
  K0 := 10000
  x0 := ![1 / 20, 19 / 20]
  q := fun _ => 200
  a := fun _ => 1
  cap := fun _ => 1
  retainedRate := r
  floorRate := 0

/-- Capacity per unit of capital in the growing witness. -/
noncomputable def growTheta : Fin 1 → ℝ := fun _ => 1 / 10000

/-- The dated capacity path that follows the law on the growing
economy. -/
noncomputable def growCapPath (r : ℝ) : ℕ → Fin 1 → ℝ :=
  fun t => grownCap growTheta (econPath (growParR r) t).K

/-- Capacity frozen at its start level `θ K0 = 1` at every date. -/
noncomputable def frozenCap : ℕ → Fin 1 → ℝ := fun _ _ => 1

theorem growPar_regular (r : ℝ) : Regular (growParR r) where
  β_pos := fun i => by fin_cases i <;> norm_num [growParR]
  A_pos := by norm_num [growParR]
  α_pos := by norm_num [growParR]
  α_lt_one := by norm_num [growParR]
  δ_le_one := by norm_num [growParR]
  K0_pos := by norm_num [growParR]
  x0_pos := fun i => by fin_cases i <;> norm_num [growParR]
  x0_sum := by norm_num [growParR, Fin.sum_univ_two]
  Lbar_pos := by norm_num [growParR]
  γ_pos := by norm_num [growParR]
  γ_lt_one := by norm_num [growParR]
  unitCost_pos := by norm_num [growParR, JointComputeFactorChoice.unitCost]
  cap_nonneg := fun _ => by norm_num [growParR]
  cap_pos := by norm_num [growParR]

theorem grow_cstar_start (r : ℝ) :
    FirmOptimalComputeDemand.Cstar (growParR r).A (growParR r).α (growParR r).γ
      (growParR r).K0 (growParR r).Lbar
      (JointComputeFactorChoice.unitCost (growParR r).q (growParR r).a) = 1 := by
  have h := famPar_demand_one (A := 8) (by norm_num)
  simp only [growParR, JointComputeFactorChoice.unitCost, Finset.univ_unique,
    Finset.sum_singleton]
  norm_num at h ⊢
  exact h

/-- The growing economy meets every primitive condition of the grown
headline, with funding bound `400`, at any retained rate `r ≥ 1/2`. -/
theorem grow_conditions :
    CapacityGrowth (growParR (1 / 2)) growTheta ∧ NoShrink (growParR (1 / 2)) ∧
      SavingWithinInvestment (growParR (1 / 2)) ∧ CoverageAtStart (growParR (1 / 2)) 400 ∧
      FundingBound canonicalInstitutionalState cutEveryDate 400 := by
  refine ⟨⟨fun _ => by norm_num [growTheta], by norm_num [growTheta],
    by norm_num [growParR], ?_⟩, fun i => ?_, fun i => ?_, fun j => ?_,
    fun t => (fundingPath_cut t).le⟩
  · rw [grow_cstar_start]
    norm_num [growTheta, growParR]
  · fin_cases i <;> norm_num [growth, growParR]
  · fin_cases i <;> norm_num [typeDraw, focKappa, growParR]
  · fin_cases j <;> norm_num [CoverageAtStart, typeDraw, focKappa, growParR]

/-- Capital on the growing economy: `K' = (1 + x_1) K`. -/
theorem grow_step (r : ℝ) (t : ℕ) :
    (econPath (growParR r) (t + 1)).K
      = (1 + (econPath (growParR r) t).x 1) * (econPath (growParR r) t).K := by
  have hP := growPar_regular r
  rw [K_step _ hP t]
  have hs := econPath_x_sum _ hP t
  rw [Fin.sum_univ_two] at hs
  have ha : aggPatience (growParR r) (econPath (growParR r) t).x * growth (growParR r)
      = 1 + (econPath (growParR r) t).x 1 := by
    unfold aggPatience growth
    rw [Fin.sum_univ_two]
    have h0 : (growParR r).β 0 = 1 / 4 := by simp [growParR]
    have h1 : (growParR r).β 1 = 1 / 2 := by simp [growParR]
    have h2 : (growParR r).δ = 1 := rfl
    have h3 : (growParR r).α = 1 / 2 := rfl
    have h4 : (growParR r).A = 8 := rfl
    rw [h0, h1, h2, h3, h4]
    linear_combination hs
  rw [ha]

/-- The patient share never falls below its start on the growing
economy (Stage 1181 monotonicity through join W1). -/
theorem grow_share_mono (r : ℝ) (t : ℕ) : 19 / 20 ≤ (econPath (growParR r) t).x 1 := by
  have hP := growPar_regular r
  have hsimp : VotedOwnership.Simplex (growParR r).x0 :=
    ⟨fun i => (hP.x0_pos i).le, hP.x0_sum⟩
  have hmax : ∀ j, j ≠ (1 : Fin 2) → (growParR r).β j < (growParR r).β 1 := by
    intro j hj
    fin_cases j
    · norm_num [growParR]
    · exact absurd rfl hj
  obtain ⟨hmono, -, -⟩ := UnequalPatienceComputeGE.patient_concentration
    (γ := 0) (β := shareWeights (growParR r)) (x0 := (growParR r).x0) (i := 1) le_rfl
    (shareWeights_pos _ hP.β_pos) hsimp (hP.x0_pos 1)
    (fun j hj => (shareWeights_lt_iff _ hP.β_pos 1 j).mpr (hmax j hj))
  have h := hmono (Nat.zero_le t)
  have hE := pairPath_shares_eq _ hP t
  have hE0 := pairPath_shares_eq _ hP 0
  show 19 / 20 ≤ (pairPath (growParR r) t).2 1
  rw [hE]
  have h0 : UnequalPatienceComputeGE.sharePath 0 1 (shareWeights (growParR r))
      (growParR r).x0 0 1 = 19 / 20 := by
    rw [← hE0]
    norm_num [pairPath, growParR]
  simp only at h
  linarith

/-- **Witness (off the knife edge, grown capacity).** Every primitive
condition of `loop_closes_with_capacity_growth` holds, the loop closes
from a zero stock and buffer, the most patient type has `β g = 2`
(off the knife edge), capital grows at least by the factor `39/20`
every date and without bound, and the patient type's share tends to
one. -/
theorem grown_witness :
    Regular (growParR (1 / 2)) ∧
      InstitutionalViability canonicalInstitutionalState ∧
      CapacityGrowth (growParR (1 / 2)) growTheta ∧ NoShrink (growParR (1 / 2)) ∧
      SavingWithinInvestment (growParR (1 / 2)) ∧ CoverageAtStart (growParR (1 / 2)) 400 ∧
      FundingBound canonicalInstitutionalState cutEveryDate 400 ∧
      CapacityLaw (growParR (1 / 2)) growTheta (growCapPath (1 / 2)) ∧
      LoopConclusionGrown (growParR (1 / 2)) (growCapPath (1 / 2)) 0 0
        canonicalInstitutionalState cutEveryDate ∧
      (growParR (1 / 2)).β 1 * growth (growParR (1 / 2)) = 2 ∧
      (∀ t, 39 / 20 * (econPath (growParR (1 / 2)) t).K
        ≤ (econPath (growParR (1 / 2)) (t + 1)).K) ∧
      Tendsto (fun t => (econPath (growParR (1 / 2)) t).K) atTop atTop ∧
      Tendsto (fun t => (econPath (growParR (1 / 2)) t).x 1) atTop (𝓝 1) := by
  have hP := growPar_regular (1 / 2)
  obtain ⟨hC, hN, hD, hcov, hF⟩ := grow_conditions
  have hstep : ∀ t, 39 / 20 * (econPath (growParR (1 / 2)) t).K
      ≤ (econPath (growParR (1 / 2)) (t + 1)).K := by
    intro t
    rw [grow_step]
    have := grow_share_mono (1 / 2) t
    have hK := econPath_K_pos _ hP t
    nlinarith
  have hpow : ∀ t : ℕ, (39 / 20 : ℝ) ^ t * 10000 ≤ (econPath (growParR (1 / 2)) t).K := by
    intro t
    induction t with
    | zero => norm_num; rfl
    | succ t ih =>
      rw [pow_succ]
      have := hstep t
      nlinarith
  have hlim : Tendsto (fun t : ℕ => (39 / 20 : ℝ) ^ t * 10000) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const (by norm_num)
  refine ⟨hP, canonical_institutional_viability, hC, hN, hD, hcov, hF, fun t => rfl,
    loop_closes_with_capacity_growth _ hP (fun t => rfl) hC hN hD hcov
      canonical_institutional_viability hF le_rfl le_rfl, by norm_num [growth, growParR], hstep, tendsto_atTop_mono hpow hlim, ?_⟩
  exact ((ownership_law_econ _ hP).2 1 (fun j hj => by
    fin_cases j
    · norm_num [growParR]
    · exact absurd rfl hj)).1

/-- **NEGATIVE: drop the capacity law.** The same growing economy,
with every other hypothesis of `loop_closes_with_capacity_growth`
kept (`CapacityGrowth` for `growTheta`, `NoShrink`, saving within
investment, coverage at start, the funding bound, the viable start,
`0 ≤ R0 ≤ B`), but the dated capacity path frozen at its start level
`θ K0 = 1` instead of following the law. The law fails from date 1,
the most patient type has `β g = 2 > 1`, demand outgrows the frozen
capacity, and the loop conclusion fails. -/
theorem loop_fails_with_frozen_capacity :
    Regular (growParR (1 / 2)) ∧
      InstitutionalViability canonicalInstitutionalState ∧
      CapacityGrowth (growParR (1 / 2)) growTheta ∧
      NoShrink (growParR (1 / 2)) ∧ SavingWithinInvestment (growParR (1 / 2)) ∧
      CoverageAtStart (growParR (1 / 2)) 400 ∧
      FundingBound canonicalInstitutionalState cutEveryDate 400 ∧
      frozenCap 0 = grownCap growTheta (growParR (1 / 2)).K0 ∧
      ¬ CapacityLaw (growParR (1 / 2)) growTheta frozenCap ∧
      ¬ LoopConclusionGrown (growParR (1 / 2)) frozenCap 0 0 canonicalInstitutionalState
        cutEveryDate := by
  have hP := growPar_regular (1 / 2)
  obtain ⟨hC, hN, hD, hcov, hF⟩ := grow_conditions
  have hmax : ∀ j, j ≠ (1 : Fin 2) → (growParR (1 / 2)).β j < (growParR (1 / 2)).β 1 := by
    intro j hj
    fin_cases j
    · norm_num [growParR]
    · exact absurd rfl hj
  have hnot : ¬ DatedPriceSlack (growParR (1 / 2)) := by
    intro h
    have := (capacity_of_priceSlack _ hP hmax h).1 1
    norm_num [growth, growParR] at this
  refine ⟨hP, canonical_institutional_viability, hC, hN, hD, hcov, hF, ?_, fun hlaw => ?_,
    fun hc => ?_⟩
  · funext j
    norm_num [frozenCap, grownCap, growTheta, growParR]
  · have h := congrFun (hlaw 1) 0
    have hK1 : (econPath (growParR (1 / 2)) 1).K
        = (1 + (econPath (growParR (1 / 2)) 0).x 1) * (econPath (growParR (1 / 2)) 0).K :=
      grow_step (1 / 2) 0
    have hx : (econPath (growParR (1 / 2)) 0).x 1 = 19 / 20 := by
      norm_num [econPath, stateOf, pairPath, growParR]
    have hK0 : (econPath (growParR (1 / 2)) 0).K = 10000 := rfl
    rw [hx, hK0] at hK1
    simp only [frozenCap, grownCap, growTheta] at h
    rw [hK1] at h
    norm_num at h
  · obtain ⟨path, hEq, -, -, -, -, hprice, -⟩ := hc
    refine hnot (fun t => ?_)
    have hcl : DatedPriceClears (growParR (1 / 2)) (path t).econ := hprice t
    have h := (datedPrice_clears_iff _ hP (hEq.1 t)).mp hcl
    have hK : (path t).econ.K = (econPath (growParR (1 / 2)) t).K :=
      (loop_econ_unique _ hP hEq t).1
    rwa [hK] at h

/-- **NEGATIVE: drop coverage.** The growing economy with retained rate
zero, start stock and buffer `10000`. Capacity growth, `NoShrink`,
saving within investment and the funding bound hold, but retention is
zero while the institution draws 400 every date: the active stock falls
by at least 400 every date, is negative by date 26, and the grown loop
conclusion fails. -/
theorem loop_fails_without_coverage :
    Regular (growParR 0) ∧
      InstitutionalViability canonicalInstitutionalState ∧
      CapacityGrowth (growParR 0) growTheta ∧ NoShrink (growParR 0) ∧
      SavingWithinInvestment (growParR 0) ∧
      FundingBound canonicalInstitutionalState cutEveryDate 400 ∧
      ¬ CoverageAtStart (growParR 0) 400 ∧
      activeStock (growParR 0) 10000 10000 (econPath (growParR 0))
        (fundingPath canonicalInstitutionalState cutEveryDate) 26 < 0 ∧
      CapacityLaw (growParR 0) growTheta (growCapPath 0) ∧
      ¬ LoopConclusionGrown (growParR 0) (growCapPath 0) 10000 10000
        canonicalInstitutionalState cutEveryDate := by
  have hP := growPar_regular 0
  have hC : CapacityGrowth (growParR 0) growTheta :=
    ⟨fun _ => by norm_num [growTheta], by norm_num [growTheta], by norm_num [growParR], by
      rw [grow_cstar_start]; norm_num [growTheta, growParR]⟩
  have hN : NoShrink (growParR 0) := fun i => by fin_cases i <;> norm_num [growth, growParR]
  have hD : SavingWithinInvestment (growParR 0) := fun i => by
    fin_cases i <;> norm_num [typeDraw, focKappa, growParR]
  have hbound : ∀ t : ℕ, activeStock (growParR 0) 10000 10000 (econPath (growParR 0))
      (fundingPath canonicalInstitutionalState cutEveryDate) t ≤ 10000 - 400 * t := by
    intro t
    induction t with
    | zero => norm_num [activeStock]
    | succ t ih =>
      rw [activeStock_succ]
      refine le_trans (min_le_right _ _) ?_
      unfold preStock
      have hret : (econPath (growParR 0) t).retained = 0 := by
        rw [retained_eq]; norm_num [growParR]
      have hdraw : 0 ≤ draw (growParR 0) (econPath (growParR 0) t) := by
        have := saving_le_investment_of_types _ hP hD t
        unfold draw; linarith
      rw [hret, fundingPath_cut]
      push_cast
      linarith
  have h26 : activeStock (growParR 0) 10000 10000 (econPath (growParR 0))
      (fundingPath canonicalInstitutionalState cutEveryDate) 26 < 0 := by
    have := hbound 26
    norm_num at this
    linarith
  refine ⟨hP, canonical_institutional_viability, hC, hN, hD,
    fun t => (fundingPath_cut t).le, fun h => ?_, h26, fun t => rfl, fun h => ?_⟩
  · have := h 1
    norm_num [CoverageAtStart, typeDraw, focKappa, growParR] at this
  · have := (activeSettlement_of_grown_conclusion hP h).2 26
    linarith


/-! ## Witness and NEGATIVEs -/

/-- The moving economy at retained rate `1/2` meets every primitive
condition on the knife edge, with type `1` (patience `1/2`), `ρ = 9/10`
and funding bound `400`. -/
theorem move_knife_conditions :
    Concentrated (moveParR (1 / 2)) 1 (9 / 10) ∧ OnKnifeEdge (moveParR (1 / 2)) 1 ∧
      FirmOptimalComputeDemand.Cstar (moveParR (1 / 2)).A (moveParR (1 / 2)).α
        (moveParR (1 / 2)).γ (moveParR (1 / 2)).K0 (moveParR (1 / 2)).Lbar
        (JointComputeFactorChoice.unitCost (moveParR (1 / 2)).q (moveParR (1 / 2)).a)
          ≤ ∑ j, (moveParR (1 / 2)).cap j ∧
      SavingWithinInvestment (moveParR (1 / 2)) ∧
      Coverage (moveParR (1 / 2)) 1 (9 / 10) 400 ∧
      FundingBound canonicalInstitutionalState cutEveryDate 400 := by
  refine ⟨⟨by norm_num, by norm_num, fun j hj => ?_, ?_⟩, ?_, move_priceSlack _ 0,
    fun j => ?_, fun j => ?_, fun t => (fundingPath_cut t).le⟩
  · fin_cases j
    · norm_num [shareWeights, focKappa, moveParR]
    · exact absurd rfl hj
  · norm_num [moveParR]
  · norm_num [OnKnifeEdge, growth, moveParR]
  · fin_cases j <;> norm_num [typeDraw, focKappa, moveParR]
  · fin_cases j <;> norm_num [Coverage, capitalFloor, typeDraw, focKappa, moveParR]

/-- The earlier stock hoards on the moving economy: it rises by at
least `4000` every date, so without the payout part of output would sit
idle without bound. -/
theorem old_stock_hoards :
    ∀ t : ℕ, 4000 * (t : ℝ) ≤ retainedStock (moveParR (1 / 2)) 0
      (econPath (moveParR (1 / 2))) (fundingPath canonicalInstitutionalState cutEveryDate) t := by
  intro t
  induction t with
  | zero => simp [retainedStock]
  | succ t ih =>
    obtain ⟨h1, h2, h3⟩ := move_flows (1 / 2) t
    obtain ⟨hKl, -, hx0, hx0u⟩ := move_bounds (1 / 2) t
    show _ ≤ retainedStock _ _ _ _ t + _ - _ - _
    unfold draw
    rw [h1, h2, h3, fundingPath_cut]
    push_cast
    nlinarith

/-- **Witness (knife edge, from primitives).** The moving economy with
retained rate `1/2`, starting stock and buffer zero. Every primitive
condition holds, the loop closes with the active stock, the stock is
zero at every date (nothing sits idle), patience is unequal and the
impatient type's share falls every date. The earlier stock on the same
economy hoards without bound. -/
theorem knife_edge_witness :
    Regular (moveParR (1 / 2)) ∧
      InstitutionalViability canonicalInstitutionalState ∧
      (moveParR (1 / 2)).β 0 ≠ (moveParR (1 / 2)).β 1 ∧
      Concentrated (moveParR (1 / 2)) 1 (9 / 10) ∧ OnKnifeEdge (moveParR (1 / 2)) 1 ∧
      PriceCapacity (moveParR (1 / 2)) ∧
      SavingWithinInvestment (moveParR (1 / 2)) ∧
      Coverage (moveParR (1 / 2)) 1 (9 / 10) 400 ∧
      FundingBound canonicalInstitutionalState cutEveryDate 400 ∧
      ActiveSettlement (moveParR (1 / 2)) 0 0 canonicalInstitutionalState cutEveryDate ∧
      LoopConclusionActive (moveParR (1 / 2)) 0 0 canonicalInstitutionalState cutEveryDate ∧
      (∀ t, activeStock (moveParR (1 / 2)) 0 0 (econPath (moveParR (1 / 2)))
        (fundingPath canonicalInstitutionalState cutEveryDate) t = 0) ∧
      (∀ t, (econPath (moveParR (1 / 2)) (t + 1)).x 0 < (econPath (moveParR (1 / 2)) t).x 0) ∧
      (∀ t : ℕ, 4000 * (t : ℝ) ≤ retainedStock (moveParR (1 / 2)) 0
        (econPath (moveParR (1 / 2))) (fundingPath canonicalInstitutionalState cutEveryDate) t) := by
  have hP := movePar_regular (1 / 2)
  obtain ⟨hconc, hedge, hcap0, hD, hcov, hF⟩ := move_knife_conditions
  have hS := activeSettlement_of_primitives _ hP hconc hedge hD hcov hF le_rfl le_rfl
  have hflow := retainedSettlement_of_primitives _ hP hconc hedge hD hcov hF
  have hzero : ∀ t, activeStock (moveParR (1 / 2)) 0 0 (econPath (moveParR (1 / 2)))
      (fundingPath canonicalInstitutionalState cutEveryDate) t = 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [activeStock_succ]
      unfold preStock
      rw [ih]
      have h2 := (hflow t).2
      unfold draw fundingPath at *
      exact min_eq_left (by linarith)
  have hmove := moving_witness
  refine ⟨hP, canonical_institutional_viability, by norm_num [moveParR], hconc, hedge,
    ⟨noGrowth_of_knife _ hP hconc hedge, hcap0⟩, hD, hcov, hF, hS,
    loop_closes_on_knife_edge _ hP hconc hedge hcap0 hD hcov
      canonical_institutional_viability hF le_rfl le_rfl, hzero,
    hmove.2.2.2.2.2.2.2.2.1, old_stock_hoards⟩

/-- **NEGATIVE: drop the price condition.** The balanced economy with
capacity `1/2`. The settlement gap holds from a zero stock and buffer,
but compute demand at the start exceeds capacity: `PriceCapacity`
fails and so does the loop conclusion. -/
theorem active_fails_without_capacity :
    Regular (famPar 3 (1 / 2) 10000 75 (1 / 2)) ∧
      InstitutionalViability canonicalInstitutionalState ∧
      ActiveSettlement (famPar 3 (1 / 2) 10000 75 (1 / 2)) 0 0
        canonicalInstitutionalState cutEveryDate ∧
      ¬ PriceCapacity (famPar 3 (1 / 2) 10000 75 (1 / 2)) ∧
      ¬ LoopConclusionActive (famPar 3 (1 / 2) 10000 75 (1 / 2)) 0 0
        canonicalInstitutionalState cutEveryDate := by
  set P := famPar 3 (1 / 2) 10000 75 (1 / 2) with hPdef
  obtain ⟨hP, hv, -, hnot, -⟩ := loop_fails_without_price
  have hbal : ∀ t, pairPath P t = (10000, ![1 / 4, 3 / 4]) := by
    refine famPar_pairPath (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_
    norm_num [sOf, aggPatience, famPar, Fin.sum_univ_two]
  have hS : SettlementMatchesInvestment P := fun t => by
    show settledSaving (stateOf P (pairPath P t))
      = investment P (stateOf P (pairPath P t))
    rw [hbal t]
    norm_num [settledSaving, investment, stateOf, sOf, aggPatience, focKappa,
      dividendPool, hPdef, famPar, Fin.sum_univ_two]
  have hF : RetainedFundsAdministration P canonicalInstitutionalState
      cutEveryDate := fun t => by
    show ((4 * adminCost (instPath canonicalInstitutionalState cutEveryDate t) : ℕ) : ℝ)
      ≤ (stateOf P (pairPath P t)).retained
    rw [(instPath_cut t).1, hbal t]
    norm_num [stateOf, dividendPool, hPdef, famPar]
  exact ⟨hP, hv, activeSettlement_of_flow le_rfl le_rfl (retainedSettlement_of_exact hS hF),
    fun h => hnot (priceSlack_of_capacity P hP h),
    fun h => hnot (priceSlack_of_active_conclusion hP h)⟩

/-- **NEGATIVE: drop the settlement gap.** The moving economy with
retained rate `1/10`, starting stock and buffer `10000`. The price
condition holds, but the active stock is negative by date `13`, so the
settlement gap and the loop conclusion fail. -/
theorem active_fails_without_settlement :
    Regular (moveParR (1 / 10)) ∧
      InstitutionalViability canonicalInstitutionalState ∧
      PriceCapacity (moveParR (1 / 10)) ∧
      activeStock (moveParR (1 / 10)) 10000 10000 (econPath (moveParR (1 / 10)))
        (fundingPath canonicalInstitutionalState cutEveryDate) 13 < 0 ∧
      ¬ ActiveSettlement (moveParR (1 / 10)) 10000 10000
        canonicalInstitutionalState cutEveryDate ∧
      ¬ LoopConclusionActive (moveParR (1 / 10)) 10000 10000
        canonicalInstitutionalState cutEveryDate := by
  have hP := movePar_regular (1 / 10)
  obtain ⟨-, hv, -, -, -, -, h13, -⟩ := stock_runs_dry_NEGATIVE
  have hcap : PriceCapacity (moveParR (1 / 10)) :=
    ⟨fun i => by fin_cases i <;> norm_num [growth, moveParR], move_priceSlack _ 0⟩
  have ha13 : activeStock (moveParR (1 / 10)) 10000 10000 (econPath (moveParR (1 / 10)))
      (fundingPath canonicalInstitutionalState cutEveryDate) 13 < 0 :=
    lt_of_le_of_lt (activeStock_le_retainedStock _ _ _ _ _ 13) h13
  have hnot : ¬ ActiveSettlement (moveParR (1 / 10)) 10000 10000
      canonicalInstitutionalState cutEveryDate := fun h => absurd (h.2 13) (not_le.mpr ha13)
  exact ⟨hP, hv, hcap, ha13, hnot, fun h => hnot (activeSettlement_of_conclusion hP h)⟩

/-- **The knife edge is needed (shrinking side).** On any economy where
every type has `β g < 1`, with at least one unit of funding each
date, no starting stock and buffer give the active settlement gap, and
the loop conclusion fails. -/
theorem active_fails_when_shrinking (P : CanonicalPrimitives I κ J) (hP : Regular P)
    (hshrink : ∀ i, P.β i * growth P < 1) {x0 : InstitutionalState}
    {d : ℕ → Disturbance} (hfloor : ∀ t, 1 ≤ fundingPath x0 d t) (R0 B : ℝ) :
    ¬ ActiveSettlement P R0 B x0 d ∧ ¬ LoopConclusionActive P R0 B x0 d := by
  have h := stock_fails_when_shrinking P hP hshrink hfloor R0
  exact ⟨fun hs => h (stockSettlement_of_active hs),
    fun hc => h (stockSettlement_of_active (activeSettlement_of_conclusion hP hc))⟩

/-- On the canonical start with budget cuts every date the institution
draws 400 every date, so the funding floor holds. -/
theorem cut_funding_floor : ∀ t, 1 ≤ fundingPath canonicalInstitutionalState cutEveryDate t :=
  fun t => by rw [fundingPath_cut]; norm_num


end EndogenousLoopGaps

#print axioms EndogenousLoopGaps.payout_nonneg
#print axioms EndogenousLoopGaps.payout_eq
#print axioms EndogenousLoopGaps.activeStock_le_buffer
#print axioms EndogenousLoopGaps.activeStock_le_retainedStock
#print axioms EndogenousLoopGaps.stockSettlement_of_active
#print axioms EndogenousLoopGaps.activeSettlement_of_flow
#print axioms EndogenousLoopGaps.goodsBalancePaid_of_legs
#print axioms EndogenousLoopGaps.reinvestment_breaks_capital_law
#print axioms EndogenousLoopGaps.K_step
#print axioms EndogenousLoopGaps.K_le_K0
#print axioms EndogenousLoopGaps.priceSlack_of_capacity
#print axioms EndogenousLoopGaps.cstar_tendsto_atTop
#print axioms EndogenousLoopGaps.agg_tendsto
#print axioms EndogenousLoopGaps.capacity_of_priceSlack
#print axioms EndogenousLoopGaps.priceSlack_iff_capacity
#print axioms EndogenousLoopGaps.draw_eq
#print axioms EndogenousLoopGaps.saving_le_investment_of_types
#print axioms EndogenousLoopGaps.stock_fails_when_shrinking
#print axioms EndogenousLoopGaps.gaps_force_knife_edge
#print axioms EndogenousLoopGaps.share_ratio_bound
#print axioms EndogenousLoopGaps.one_sub_share_le
#print axioms EndogenousLoopGaps.capital_floor
#print axioms EndogenousLoopGaps.retainedSettlement_of_primitives
#print axioms EndogenousLoopGaps.activeSettlement_of_primitives
#print axioms EndogenousLoopGaps.activeStock_path_eq
#print axioms EndogenousLoopGaps.activeSettlement_of_conclusion
#print axioms EndogenousLoopGaps.priceSlack_of_active_conclusion
#print axioms EndogenousLoopGaps.endogenous_loop_closes_active_PARTIAL
#print axioms EndogenousLoopGaps.loop_closes_on_knife_edge
#print axioms EndogenousLoopGaps.move_knife_conditions
#print axioms EndogenousLoopGaps.old_stock_hoards
#print axioms EndogenousLoopGaps.knife_edge_witness
#print axioms EndogenousLoopGaps.active_fails_without_capacity
#print axioms EndogenousLoopGaps.active_fails_without_settlement
#print axioms EndogenousLoopGaps.active_fails_when_shrinking
#print axioms EndogenousLoopGaps.cstar_le_linear
#print axioms EndogenousLoopGaps.K0_le_K
#print axioms EndogenousLoopGaps.grownPriceSlack
#print axioms EndogenousLoopGaps.grownPrice_clears
#print axioms EndogenousLoopGaps.retainedSettlement_of_floor
#print axioms EndogenousLoopGaps.activeSettlement_of_grown_conclusion
#print axioms EndogenousLoopGaps.loop_closes_with_capacity_growth
#print axioms EndogenousLoopGaps.grow_conditions
#print axioms EndogenousLoopGaps.grow_share_mono
#print axioms EndogenousLoopGaps.grown_witness
#print axioms EndogenousLoopGaps.loop_fails_with_frozen_capacity
#print axioms EndogenousLoopGaps.loop_fails_without_coverage
