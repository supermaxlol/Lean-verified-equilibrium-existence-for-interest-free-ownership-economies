/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ArrowDebreuGeneral
import DynamicEconomy
import SequentialEconomy

/-!
# General welfare, proportional spanning, and the debt-versus-ownership dichotomy

This module establishes **Module 2** of the General Theory of Productive Ownership (`docs/roadmap/GENERAL_OWNERSHIP_THEORY.md`). None of the results here restrict preferences to CRRA or technologies to Cobb-Douglas. Commodities range over an arbitrary finite space `S` (or dated/contingent pairs `D × G`), households `i ∈ I` have general continuous concave (or semi-strictly quasi-concave), locally non-satiated utilities `U_i : (S → ℝ) → ℝ`, and productive enterprises `j ∈ J` operate general compact convex production sets `Y_j` containing inaction.

## Main results

1. **General Concave Productive-Ownership Welfare and Price Positivity (`concave_ownership_efficient_equilibrium`)**
   - Every multi-good, multi-firm productive-ownership economy with continuous concave locally non-satiated utilities admits a Pareto-efficient competitive equilibrium `(p, x, y)` without debt contracts.
   - Ownership dividends exhaust 100% of firm profit (`∑ i, ∑ j, θ i j * val p (y j) = ∑ j, val p (y j)`), every owner's dividend is non-negative (`0 ≤ θ i j * val p (y j)`), and every desired commodity carries a strictly positive equilibrium price.

2. **Necessary and Sufficient Proportional Ownership Spanning (`proportional_spanning_iff` and `proportional_ray_unique`)**
   - Generalizes the proportional equity-allocation theorems (Stages 266, 275, and 281) from single-good CRRA preferences to arbitrary multi-good, multi-state space `S → ℝ` and arbitrary positive-ray-homogeneous utilities `U_i x = c_i * U_0 x`.
   - Under positive wealth shares `α_i > 0` summing to one, proportional productive ownership `x_i = α_i • Z` is globally utility-maximizing for every household if and only if aggregate net supply `Z` maximizes `U_0` on the aggregate budget `budgetU p (val p Z)`.
   - Conversely (`proportional_ray_unique`), whenever `Z` uniquely maximizes `U_0` on the aggregate budget (for instance under strict concavity transverse to rays), **every** competitive equilibrium allocation must take the proportional productive-ownership form `x_i = α_i • Z`.

3. **The Debt-Redundancy vs. Heterogeneous Risk-Sharing Trade Dichotomy**
   - `fixed_claim_redundant_at_spanning`: at any Pareto-efficient productive-ownership equilibrium `(p, x, y)`, introducing any zero-net-supply fixed-debt or financial claim `f : S → ℝ` priced by no-arbitrage (`q_f = val p f`) leaves zero trade (`z_i = 0`) globally optimal for every household, and no zero-sum claim trade can support a Pareto improvement.
   - `fixed_claim_trades_under_mrs_gap`: conversely, in an incomplete two-state sequential setting without state-contingent transfers, whenever two households have a strict gap in marginal valuation for a non-contingent fixed claim at price `q`, zero trade in the fixed claim is strictly Pareto-dominated by a positive resource-clearing trade.

4. **General Non-Parametric Debt-Overhang vs. Productive-Ownership Dichotomy**
   - `ad_debt_overhang_NEGATIVE`: in any general multi-good convex production economy `E : Economy I J S`, fixed physical liabilities `liab` exceeding a debtor's feasible endowment-plus-dividend value across the price simplex eliminate **all** competitive equilibria.
   - `seq_date_debt_overhang_NEGATIVE`: in a credit-free date-by-date sequential economy `E : SeqEconomy I J D G`, unpayable fixed obligations at **a single date `d_0`** eliminate **all** sequential equilibria even when the debtor holds arbitrarily large endowments at later dates.
   - `ownership_conversion_restores_both`: wiping out the fixed debt and assigning **any** valid ownership-share matrix `θ'` (such as transferring 100% of enterprise equity to creditors) on the exact same general utilities, endowments, and convex production technologies simultaneously restores **both** a Pareto-efficient Arrow-Debreu equilibrium and (under funded capital calls) a credit-free date-by-date sequential equilibrium with positive wealth at every date.
   - `general_dichotomy_witness`: concrete two-date, two-good (`Fin 2 × Fin 2`), non-CRRA, non-Cobb-Douglas economy with an active intertemporal linear transformation enterprise (`line`), demonstrating both `seq_date_debt_overhang_NEGATIVE` and `ad_debt_overhang_NEGATIVE` alongside full equilibrium restoration under creditor equity conversion (`ownership_conversion_restores_both`).
-/

noncomputable section

open scoped BigOperators
open Finset GEOverlap MaximumTheorem ArrowDebreu DynamicEconomy SequentialEconomy

namespace GeneralWelfareAndDebtDichotomy

/-! ## 1. General Concave Productive-Ownership Welfare and Price Positivity -/

section Welfare

variable {I J S : Type*} [Fintype I] [Fintype J] [Fintype S] [Nonempty S]

/-- **General concave productive-ownership equilibrium and First Welfare Theorem (PROVED).**
Requires no CRRA or Cobb-Douglas functional form: any continuous concave locally non-satiated utilities and compact convex production sets containing inaction admit a zero-debt Pareto-efficient equilibrium with non-negative value-exhausting dividends and positive prices on desired goods. -/
theorem concave_ownership_efficient_equilibrium [DecidableEq S]
    (E : Economy I J S)
    (hconc : ∀ i, ConcaveOn ℝ Set.univ (E.U i))
    (hns : ∀ (i : I) (x : S → ℝ), (∀ s, 0 ≤ x s) →
      ∃ x' : S → ℝ, (∀ s, 0 ≤ x' s) ∧ E.U i x < E.U i x') :
    ∃ p ∈ priceSimplex S, ∃ x : I → S → ℝ, ∃ y : J → S → ℝ,
      (∀ j, y j ∈ E.Y j ∧ ∀ y' ∈ E.Y j, val p y' ≤ val p (y j)) ∧
      (∀ i, x i ∈ budgetU p (val p (E.ω i) + ∑ j, E.θ i j * val p (y j)) ∧
        ∀ x' ∈ budgetU p (val p (E.ω i) + ∑ j, E.θ i j * val p (y j)),
          E.U i x' ≤ E.U i (x i)) ∧
      (∀ s, ∑ i, x i s ≤ ∑ i, E.ω i s + ∑ j, y j s) ∧
      (∀ (x' : I → S → ℝ) (y' : J → S → ℝ), (∀ j, y' j ∈ E.Y j) → (∀ i s, 0 ≤ x' i s) →
        (∀ s, ∑ i, x' i s ≤ ∑ i, E.ω i s + ∑ j, y' j s) →
        (∀ i, E.U i (x i) ≤ E.U i (x' i)) → ∀ i, ¬ E.U i (x i) < E.U i (x' i)) ∧
      (∑ i, ∑ j, E.θ i j * val p (y j) = ∑ j, val p (y j)) ∧
      (∀ i j, 0 ≤ E.θ i j * val p (y j)) ∧
      ∀ s, (∃ i, E.U i (x i) < E.U i (x i + Pi.single s 1)) → 0 < p s := by
  have hss : ∀ (i : I) (x x' : S → ℝ), E.U i x < E.U i x' → ∀ t : ℝ, 0 < t → t < 1 →
      E.U i x < E.U i ((1 - t) • x + t • x') :=
    fun i x x' h t ht0 ht1 => semistrict_of_concave (E.U i) (hconc i) x x' h t ht0 ht1
  obtain ⟨p, hp, x, y, hy, hx, hclear, heff⟩ := E.efficient_equilibrium hss hns
  refine ⟨p, hp, x, y, hy, hx, hclear, heff, E.dividends_exhaust_profit p y,
    fun i j => E.dividend_nonneg p y hy i j, fun s ⟨i, hmore⟩ => ?_⟩
  exact DynamicEconomy.price_pos hp.1 (hx i).1 (hx i).2 hmore

end Welfare

/-! ## 2. Proportional Productive-Ownership Spanning and Converse Characterization -/

section Spanning

variable {I J S : Type*} [Fintype I] [Fintype J] [Fintype S]

/-- Aggregate supply of each commodity `s ∈ S`: total endowment plus net enterprise output. -/
def aggSupply (E : Economy I J S) (y : J → S → ℝ) : S → ℝ :=
  fun s => ∑ i, E.ω i s + ∑ j, y j s

omit [Fintype J] in
/-- **Necessary and sufficient proportional productive-ownership spanning (PROVED).**
For arbitrary finite commodity/state space `S` and positive-ray-homogeneous utilities `U_i x = c_i * U_0 x` (`c_i > 0`), proportional ownership allocations `x_i = α_i • Z` (`α_i > 0`, `∑ i, α_i = 1`) are optimal on every household's ownership budget if and only if aggregate supply `Z` maximizes `U_0` on the aggregate budget `budgetU p (val p Z)`. -/
theorem proportional_spanning_iff [Nonempty I]
    {U : I → (S → ℝ) → ℝ} {U0 : (S → ℝ) → ℝ} {c : I → ℝ}
    (hc : ∀ i, 0 < c i)
    (hrep : ∀ i x, (∀ s, 0 ≤ x s) → U i x = c i * U0 x)
    (hhom : ∀ t : ℝ, 0 < t → ∀ z : S → ℝ, (∀ s, 0 ≤ z s) → U0 (t • z) = t * U0 z)
    {p Z : S → ℝ} (hZ : ∀ s, 0 ≤ Z s)
    {α : I → ℝ} (hα : ∀ i, 0 < α i) :
    (∀ i, ∀ x' ∈ budgetU p (α i * val p Z), U i x' ≤ U i (α i • Z)) ↔
      ∀ z ∈ budgetU p (val p Z), U0 z ≤ U0 Z := by
  have hαZ : ∀ i s, 0 ≤ (α i • Z) s := fun i s => mul_nonneg (hα i).le (hZ s)
  constructor
  · intro hall z hz
    obtain ⟨i0⟩ := ‹Nonempty I›
    have hmem : α i0 • z ∈ budgetU p (α i0 * val p Z) := by
      refine ⟨fun s => mul_nonneg (hα i0).le (hz.1 s), ?_⟩
      rw [DynamicEconomy.val_smul]
      exact mul_le_mul_of_nonneg_left hz.2 (hα i0).le
    have hopt := hall i0 (α i0 • z) hmem
    rw [hrep i0 _ hmem.1, hrep i0 _ (hαZ i0),
      hhom (α i0) (hα i0) z hz.1, hhom (α i0) (hα i0) Z hZ] at hopt
    have hpos : 0 < c i0 * α i0 := mul_pos (hc i0) (hα i0)
    nlinarith
  · intro hmax i x' hx'
    have hinv : 0 < (α i)⁻¹ := inv_pos.2 (hα i)
    have hmem : (α i)⁻¹ • x' ∈ budgetU p (val p Z) := by
      refine ⟨fun s => mul_nonneg hinv.le (hx'.1 s), ?_⟩
      rw [DynamicEconomy.val_smul]
      have := mul_le_mul_of_nonneg_left hx'.2 hinv.le
      rwa [inv_mul_cancel_left₀ (hα i).ne'] at this
    have hle := hmax ((α i)⁻¹ • x') hmem
    have hscale : α i • ((α i)⁻¹ • x') = x' := by
      funext s
      simp only [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (hα i).ne']
    have hUx' : U i x' = c i * (α i * U0 ((α i)⁻¹ • x')) :=
      calc U i x' = U i (α i • ((α i)⁻¹ • x')) := by rw [hscale]
        _ = c i * U0 (α i • ((α i)⁻¹ • x')) :=
            hrep i _ (fun s => mul_nonneg (hα i).le (hmem.1 s))
        _ = c i * (α i * U0 ((α i)⁻¹ • x')) := by rw [hhom (α i) (hα i) _ hmem.1]
    have hUZ : U i (α i • Z) = c i * (α i * U0 Z) := by
      rw [hrep i _ (hαZ i), hhom (α i) (hα i) Z hZ]
    rw [hUx', hUZ]
    have hpos : 0 ≤ c i * α i := mul_nonneg (hc i).le (hα i).le
    nlinarith

/-- **Converse proportional ownership characterization (PROVED).**
Whenever aggregate supply `Z` is the unique maximizer of `U_0` on `budgetU p (val p Z)`, every household's optimal bundle on `budgetU p (α_i * val p Z)` with `α_i > 0` must equal the proportional productive-ownership share `α_i • Z`. -/
theorem proportional_ray_unique
    {U : I → (S → ℝ) → ℝ} {U0 : (S → ℝ) → ℝ} {c : I → ℝ}
    (hc : ∀ i, 0 < c i)
    (hrep : ∀ i x, (∀ s, 0 ≤ x s) → U i x = c i * U0 x)
    (hhom : ∀ t : ℝ, 0 < t → ∀ z : S → ℝ, (∀ s, 0 ≤ z s) → U0 (t • z) = t * U0 z)
    {p Z : S → ℝ} (hZ : ∀ s, 0 ≤ Z s) (hZmem : Z ∈ budgetU p (val p Z))
    (huniq : ∀ z ∈ budgetU p (val p Z), U0 Z ≤ U0 z → z = Z)
    {α : I → ℝ} (hα : ∀ i, 0 < α i)
    {x : I → S → ℝ}
    (hx : ∀ i, x i ∈ budgetU p (α i * val p Z) ∧
      ∀ x' ∈ budgetU p (α i * val p Z), U i x' ≤ U i (x i)) :
    ∀ i, x i = α i • Z := by
  intro i
  have hinv : 0 < (α i)⁻¹ := inv_pos.2 (hα i)
  have hmem : (α i)⁻¹ • x i ∈ budgetU p (val p Z) := by
    refine ⟨fun s => mul_nonneg hinv.le ((hx i).1.1 s), ?_⟩
    rw [DynamicEconomy.val_smul]
    have := mul_le_mul_of_nonneg_left (hx i).1.2 hinv.le
    rwa [inv_mul_cancel_left₀ (hα i).ne'] at this
  have hαZ_mem : α i • Z ∈ budgetU p (α i * val p Z) := by
    refine ⟨fun s => mul_nonneg (hα i).le (hZ s), ?_⟩
    rw [DynamicEconomy.val_smul]
    exact mul_le_mul_of_nonneg_left hZmem.2 (hα i).le
  have hge : U i (α i • Z) ≤ U i (x i) := (hx i).2 (α i • Z) hαZ_mem
  have hscale : α i • ((α i)⁻¹ • x i) = x i := by
    funext s
    simp only [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (hα i).ne']
  have h1 : U i (x i) = c i * (α i * U0 ((α i)⁻¹ • x i)) :=
    calc U i (x i) = U i (α i • ((α i)⁻¹ • x i)) := by rw [hscale]
      _ = c i * U0 (α i • ((α i)⁻¹ • x i)) :=
          hrep i _ (fun s => mul_nonneg (hα i).le (hmem.1 s))
      _ = c i * (α i * U0 ((α i)⁻¹ • x i)) := by rw [hhom (α i) (hα i) _ hmem.1]
  have h2 : U i (α i • Z) = c i * (α i * U0 Z) := by
    rw [hrep i _ hαZ_mem.1, hhom (α i) (hα i) Z hZ]
  rw [h1, h2] at hge
  have hpos : 0 < c i * α i := mul_pos (hc i) (hα i)
  have hU0 : U0 Z ≤ U0 ((α i)⁻¹ • x i) := by nlinarith
  have heq := huniq ((α i)⁻¹ • x i) hmem hU0
  calc x i = α i • ((α i)⁻¹ • x i) := hscale.symm
    _ = α i • Z := by rw [heq]

end Spanning

/-! ## 3. Debt Redundancy vs. Heterogeneous Risk-Sharing Trade Dichotomy -/

section DebtDichotomy

variable {I J S : Type*} [Fintype I] [Fintype J] [Fintype S] [Nonempty S]

/-- **At any complete productive-ownership equilibrium, every no-arbitrage fixed-debt or derivative contract is redundant (PROVED).**
Introducing a zero-net-supply contract paying `f : S → ℝ` at no-arbitrage price `q_f = val p f` admits zero trade (`z_i = 0`) as globally optimal for every household and allows no Pareto-improving reallocation. -/
theorem fixed_claim_redundant_at_spanning
    (E : Economy I J S)
    (hss : ∀ (i : I) (x x' : S → ℝ), E.U i x < E.U i x' → ∀ t : ℝ, 0 < t → t < 1 →
      E.U i x < E.U i ((1 - t) • x + t • x'))
    (hns : ∀ (i : I) (x : S → ℝ), (∀ s, 0 ≤ x s) →
      ∃ x' : S → ℝ, (∀ s, 0 ≤ x' s) ∧ E.U i x < E.U i x')
    {p : S → ℝ} (hp : p ∈ priceSimplex S) {x : I → S → ℝ} {y : J → S → ℝ}
    (hy : ∀ j, y j ∈ E.Y j ∧ ∀ y' ∈ E.Y j, val p y' ≤ val p (y j))
    (hx : ∀ i, x i ∈ budgetU p (val p (E.ω i) + ∑ j, E.θ i j * val p (y j)) ∧
      ∀ x' ∈ budgetU p (val p (E.ω i) + ∑ j, E.θ i j * val p (y j)),
        E.U i x' ≤ E.U i (x i))
    (f : S → ℝ) :
    let q_f := val p f
    (∀ i (x' : S → ℝ) (z : ℝ), (∀ s, 0 ≤ x' s) →
      val p x' + z * q_f ≤ (val p (E.ω i) + ∑ j, E.θ i j * val p (y j)) + val p (z • f) →
      E.U i x' ≤ E.U i (x i)) ∧
    ∀ (x' : I → S → ℝ) (y' : J → S → ℝ) (z : I → ℝ),
      ∑ i, z i = 0 →
      (∀ j, y' j ∈ E.Y j) →
      (∀ i s, 0 ≤ x' i s) →
      (∀ s, ∑ i, x' i s ≤ ∑ i, E.ω i s + ∑ j, y' j s + ∑ i, z i * f s) →
      (∀ i, E.U i (x i) ≤ E.U i (x' i)) →
      ∀ i, ¬ E.U i (x i) < E.U i (x' i) := by
  refine ⟨fun i x' z hx'0 hbud => ?_, fun x' y' z hzsum hy' hx'0 hfeas hweak => ?_⟩
  · have hzf : val p (z • f) = z * val p f := DynamicEconomy.val_smul p f z
    have hmem : x' ∈ budgetU p (val p (E.ω i) + ∑ j, E.θ i j * val p (y j)) :=
      ⟨hx'0, by linarith⟩
    exact (hx i).2 x' hmem
  · have hzero : ∀ s, ∑ i, z i * f s = 0 := fun s => by
      rw [← Finset.sum_mul, hzsum, zero_mul]
    have hfeas' : ∀ s, ∑ i, x' i s ≤ ∑ i, E.ω i s + ∑ j, y' j s := fun s => by
      have := hfeas s
      rw [hzero s, add_zero] at this
      exact this
    exact E.first_welfare hss hns p hp x y hy hx x' y' hy' hx'0 hfeas' hweak

/-- **Under incomplete sequential markets with heterogeneous marginal valuations, a safe fixed claim strictly Pareto-improves over zero trade (PROVED).**
Two households hold date-0 and two-state date-1 bundles `(c0, cA, cB)` without contingent claims. Whenever household 1 values a safe unit tomorrow above price `q` and household 2 values `q` today above a safe unit tomorrow, trading `δ > 0` units of the fixed claim clears every date and state exactly and makes both households strictly better off. -/
theorem fixed_claim_trades_under_mrs_gap
    {U1 U2 : ℝ × ℝ × ℝ → ℝ}
    {x1 x2 : ℝ × ℝ × ℝ} {q δ : ℝ}
    (hδ : 0 < δ)
    (hpos1 : 0 ≤ x1.1 - q * δ ∧ 0 ≤ x1.2.1 + δ ∧ 0 ≤ x1.2.2 + δ)
    (hpos2 : 0 ≤ x2.1 + q * δ ∧ 0 ≤ x2.2.1 - δ ∧ 0 ≤ x2.2.2 - δ)
    (hg1 : U1 x1 < U1 (x1.1 - q * δ, x1.2.1 + δ, x1.2.2 + δ))
    (hg2 : U2 x2 < U2 (x2.1 + q * δ, x2.2.1 - δ, x2.2.2 - δ)) :
    ∃ z1 z2 : ℝ, z1 ≠ 0 ∧ z1 + z2 = 0 ∧
      let x1' := (x1.1 - q * z1, x1.2.1 + z1, x1.2.2 + z1)
      let x2' := (x2.1 - q * z2, x2.2.1 + z2, x2.2.2 + z2)
      (0 ≤ x1'.1 ∧ 0 ≤ x1'.2.1 ∧ 0 ≤ x1'.2.2) ∧
      (0 ≤ x2'.1 ∧ 0 ≤ x2'.2.1 ∧ 0 ≤ x2'.2.2) ∧
      x1'.1 + x2'.1 = x1.1 + x2.1 ∧
      x1'.2.1 + x2'.2.1 = x1.2.1 + x2.2.1 ∧
      x1'.2.2 + x2'.2.2 = x1.2.2 + x2.2.2 ∧
      U1 x1 < U1 x1' ∧ U2 x2 < U2 x2' := by
  refine ⟨δ, -δ, hδ.ne', by ring, hpos1, ?_, by ring, by ring, by ring, hg1, ?_⟩
  · refine ⟨by linarith [hpos2.1], by linarith [hpos2.2.1], by linarith [hpos2.2.2]⟩
  · have heq : (x2.1 - q * -δ, x2.2.1 + -δ, x2.2.2 + -δ) =
        (x2.1 + q * δ, x2.2.1 - δ, x2.2.2 - δ) :=
      Prod.ext (by ring) (Prod.ext (by ring) (by ring))
    rw [heq]
    exact hg2

end DebtDichotomy

/-! ## 4. General Non-Parametric Debt-Overhang vs. Productive-Ownership Dichotomy -/

section OverhangDichotomy

/-- **General Arrow-Debreu fixed-debt overhang non-existence (NEGATIVE).**
For arbitrary preferences and arbitrary convex production sets, if some debtor `i0` owes fixed commodity obligations `liab i0` whose value exceeds `i0`'s endowment plus dividend value at every simplex price and feasible firm plan, no competitive equilibrium exists under full debt enforcement. -/
theorem ad_debt_overhang_NEGATIVE
    {I J S : Type*} [Fintype I] [Fintype J] [Fintype S]
    (E : Economy I J S) (liab : I → S → ℝ) {i0 : I}
    (hover : ∀ p ∈ priceSimplex S, ∀ y : J → S → ℝ, (∀ j, y j ∈ E.Y j) →
      val p (E.ω i0) + ∑ j, E.θ i0 j * val p (y j) < val p (liab i0)) :
    ¬ ∃ p ∈ priceSimplex S, ∃ x : I → S → ℝ, ∃ y : J → S → ℝ,
        (∀ j, y j ∈ E.Y j) ∧
        ∀ i, x i ∈ budgetU p (val p (E.ω i) + ∑ j, E.θ i j * val p (y j) - val p (liab i)) := by
  rintro ⟨p, hp, x, y, hy, hx⟩
  have h0 : 0 ≤ val p (x i0) :=
    Finset.sum_nonneg fun s _ => mul_nonneg (hp.1 s) ((hx i0).1 s)
  have hbud := (hx i0).2
  have hlt := hover p hp y hy
  linarith

/-- **General sequential single-date fixed-debt overhang non-existence (NEGATIVE).**
In a credit-free sequential economy with date-by-date budgets, unpayable fixed obligations at a single date `d0` eliminate all sequential equilibria even when the debtor holds arbitrarily large endowments at other dates. -/
theorem seq_date_debt_overhang_NEGATIVE
    {I J D G : Type*} [Fintype I] [Fintype J] [Fintype D] [Fintype G] [DecidableEq D]
    (E : SeqEconomy I J D G) (d0 : D) (liab_d : I → G → ℝ) {i0 : I}
    (hover : ∀ p ∈ Pset D G, ∀ y : J → D × G → ℝ, (∀ j, y j ∈ E.Y j) →
      vd p d0 (E.ω i0) + ∑ j, E.θ i0 j * vd p d0 (y j) < val (block p d0) (liab_d i0)) :
    ¬ ∃ p ∈ Pset D G, ∃ x : I → D × G → ℝ, ∃ y : J → D × G → ℝ,
        (∀ j, y j ∈ E.Y j) ∧
        ∀ i, (∀ s, 0 ≤ x i s) ∧
          ∀ d, vd p d (x i) ≤ vd p d (E.ω i) + ∑ j, E.θ i j * vd p d (y j)
            - if d = d0 then val (block p d0) (liab_d i) else 0 := by
  rintro ⟨p, hp, x, y, hy, hx⟩
  have hpd0 : block p d0 ∈ priceSimplex G := hp d0
  have h0 : 0 ≤ vd p d0 (x i0) := by
    rw [vd_eq_val]
    exact Finset.sum_nonneg fun g _ => mul_nonneg (hpd0.1 g) ((hx i0).1 (d0, g))
  have hbud := (hx i0).2 d0
  simp only [↓reduceIte] at hbud
  have hlt := hover p hp y hy
  linarith

/-- **Converting unpayable fixed debt into any funded productive-ownership share matrix restores both Arrow-Debreu and sequential equilibria (PROVED).** -/
theorem ownership_conversion_restores_both
    {I J D G : Type*} [Fintype I] [Fintype J] [Fintype D] [Fintype G]
    [Nonempty D] [Nonempty G] [DecidableEq D] [DecidableEq G]
    (E : SeqEconomy I J D G)
    (hconc : ∀ i, ConcaveOn ℝ Set.univ (E.U i))
    (hns : ∀ (i : I) (x : D × G → ℝ), (∀ s, 0 ≤ x s) →
      ∃ x' : D × G → ℝ, (∀ s, 0 ≤ x' s) ∧ E.U i x < E.U i x')
    (θ' : I → J → ℝ)
    (hθ0 : ∀ i j, 0 ≤ θ' i j)
    (hθ1 : ∀ j, ∑ i, θ' i j = 1)
    (hfund : ∀ i s, ∑ j, θ' i j * E.c j s < E.ω i s) :
    let E' : SeqEconomy I J D G :=
      { E with θ := θ', θ_nonneg := hθ0, θ_sum := hθ1, funded := hfund }
    (∃ p ∈ priceSimplex (D × G), ∃ x : I → D × G → ℝ, ∃ y : J → D × G → ℝ,
      (∀ j, y j ∈ E'.Y j ∧ ∀ y' ∈ E'.Y j, val p y' ≤ val p (y j)) ∧
      (∀ i, x i ∈ budgetU p (val p (E'.ω i) + ∑ j, E'.θ i j * val p (y j)) ∧
        ∀ x' ∈ budgetU p (val p (E'.ω i) + ∑ j, E'.θ i j * val p (y j)),
          E'.U i x' ≤ E'.U i (x i)) ∧
      (∀ s, ∑ i, x i s ≤ ∑ i, E'.ω i s + ∑ j, y j s) ∧
      ∀ (x' : I → D × G → ℝ) (y' : J → D × G → ℝ), (∀ j, y' j ∈ E'.Y j) → (∀ i s, 0 ≤ x' i s) →
        (∀ s, ∑ i, x' i s ≤ ∑ i, E'.ω i s + ∑ j, y' j s) →
        (∀ i, E'.U i (x i) ≤ E'.U i (x' i)) → ∀ i, ¬ E'.U i (x i) < E'.U i (x' i)) ∧
    (∃ p ∈ Pset D G, ∃ x : I → D × G → ℝ, ∃ y : J → D × G → ℝ,
      (∀ j, y j ∈ E'.Y j ∧ ∀ y' ∈ E'.Y j, val p y' ≤ val p (y j)) ∧
      (∀ i, (∀ s, 0 ≤ x i s) ∧
        (∀ d, vd p d (x i) ≤ vd p d (E'.ω i) + ∑ j, E'.θ i j * vd p d (y j)) ∧
        ∀ x' : D × G → ℝ, (∀ s, 0 ≤ x' s) →
          (∀ d, vd p d x' ≤ vd p d (E'.ω i) + ∑ j, E'.θ i j * vd p d (y j)) →
          E'.U i x' ≤ E'.U i (x i)) ∧
      (∀ s, ∑ i, x i s ≤ ∑ i, E'.ω i s + ∑ j, y j s) ∧
      ∀ i d, 0 < vd p d (E'.ω i) + ∑ j, E'.θ i j * vd p d (y j)) := by
  intro E'
  have hss : ∀ (i : I) (x x' : D × G → ℝ), E'.U i x < E'.U i x' → ∀ t : ℝ, 0 < t → t < 1 →
      E'.U i x < E'.U i ((1 - t) • x + t • x') :=
    fun i x x' h t ht0 ht1 => semistrict_of_concave (E.U i) (hconc i) x x' h t ht0 ht1
  refine ⟨E'.toEconomy.efficient_equilibrium hss hns, ?_⟩
  obtain ⟨p, hp, x, y, hy, hx, hf⟩ := E'.sequential_equilibrium hss
  exact ⟨p, hp, x, y, hy, hx, hf, fun i d => E'.owner_solvent_each_date p hp y (fun j => (hy j).1) i d⟩

/-! ## Concrete Multi-Good Non-CRRA, Non-Cobb-Douglas Witness -/

/-- Intertemporal production direction turning `1/2` unit of date-0 good 0 into `1` unit of date-1 good 1. -/
def investDir : Fin 2 × Fin 2 → ℝ
  | (0, 0) => -(1 / 2 : ℝ)
  | (1, 1) => 1
  | _ => 0

/-- Two-household, two-firm, two-date, two-good (`Fin 2 × Fin 2`) non-CRRA, non-Cobb-Douglas sequential economy. Debtor `0` has small date-0 endowment `2` and large date-1 endowment `10`; enterprises invest date-0 good 0 to produce date-1 good 1 via `DynamicEconomy.line investDir 1`. -/
def witnessSeq : SeqEconomy (Fin 2) (Fin 2) (Fin 2) (Fin 2) where
  U := fun i x =>
    x (0, 0) + 2 * x (0, 1) + ((i.val : ℝ) + 1) * (x (1, 0) + 2 * x (1, 1))
  U_cont := by intro i; continuity
  U_qc := by
    intro i c x hx y hy a b ha hb hab
    refine ⟨trivial, ?_⟩
    have hlin :
        (a • x + b • y) (0, 0) + 2 * (a • x + b • y) (0, 1)
          + ((i.val : ℝ) + 1) * ((a • x + b • y) (1, 0) + 2 * (a • x + b • y) (1, 1))
        = a * (x (0, 0) + 2 * x (0, 1) + ((i.val : ℝ) + 1) * (x (1, 0) + 2 * x (1, 1)))
          + b * (y (0, 0) + 2 * y (0, 1) + ((i.val : ℝ) + 1) * (y (1, 0) + 2 * y (1, 1))) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    show c ≤ (a • x + b • y) (0, 0) + 2 * (a • x + b • y) (0, 1)
      + ((i.val : ℝ) + 1) * ((a • x + b • y) (1, 0) + 2 * (a • x + b • y) (1, 1))
    rw [hlin]
    have hx2 : c ≤ x (0, 0) + 2 * x (0, 1) + ((i.val : ℝ) + 1) * (x (1, 0) + 2 * x (1, 1)) := hx.2
    have hy2 : c ≤ y (0, 0) + 2 * y (0, 1) + ((i.val : ℝ) + 1) * (y (1, 0) + 2 * y (1, 1)) := hy.2
    have h1 := mul_le_mul_of_nonneg_left hx2 ha
    have h2 := mul_le_mul_of_nonneg_left hy2 hb
    have hc : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
    linarith
  ω := fun i s => if i = 0 then (if s.1 = 0 then 2 else 10) else 3
  ω_pos := by
    intro i s
    fin_cases i <;> rcases s with ⟨d, g⟩ <;> fin_cases d <;> fin_cases g <;> norm_num
  θ := fun _ _ => 1 / 2
  θ_nonneg := by intro _ _; norm_num
  θ_sum := by intro _; norm_num [Fin.sum_univ_two]
  Y := fun _ => DynamicEconomy.line investDir 1
  Y_compact := fun _ => DynamicEconomy.line_compact investDir 1
  Y_convex := fun _ => DynamicEconomy.line_convex investDir 1
  Y_zero := fun _ => DynamicEconomy.line_zero investDir (by norm_num)
  M := 40
  M_nonneg := by norm_num
  c := fun _ _ => 1 / 2
  Y_call := by
    intro j y hy s
    obtain ⟨t, ht, rfl⟩ := hy
    rcases s with ⟨d, g⟩
    fin_cases d <;> fin_cases g <;> simp [investDir, Pi.smul_apply, smul_eq_mul] <;> linarith [ht.1, ht.2]
  funded := by
    intro i s
    rw [Fin.sum_univ_two]
    fin_cases i <;> rcases s with ⟨d, g⟩ <;> fin_cases d <;> fin_cases g <;> norm_num

/-- **Concrete dichotomy witness (PROVED).**
1. A zero-sum date-0 fixed debt of `4` units in each date-0 good destroys **every** sequential equilibrium (`seq_date_debt_overhang_NEGATIVE`), even though debtor `0` holds `10` units of each good at date `1`.
2. A zero-sum fixed debt of `20` units across all dated goods destroys **every** Arrow-Debreu equilibrium (`ad_debt_overhang_NEGATIVE`).
3. Converting debt into 100% creditor equity ownership (`θ' = fun i _ => if i = 1 then 1 else 0`) on the exact same preferences, endowments, and production sets restores **both** a Pareto-efficient Arrow-Debreu equilibrium and a credit-free sequential equilibrium with strictly positive wealth at every date (`ownership_conversion_restores_both`). -/
theorem general_dichotomy_witness :
    let liab_d : Fin 2 → Fin 2 → ℝ := fun i _ => if i = 0 then 4 else -4
    let liab_all : Fin 2 → Fin 2 × Fin 2 → ℝ := fun i _ => if i = 0 then 20 else -20
    let θ' : Fin 2 → Fin 2 → ℝ := fun i _ => if i = 1 then 1 else 0
    (∀ g, ∑ i, liab_d i g = 0) ∧
    (∀ s, ∑ i, liab_all i s = 0) ∧
    (¬ ∃ p ∈ Pset (Fin 2) (Fin 2), ∃ x : Fin 2 → Fin 2 × Fin 2 → ℝ, ∃ y : Fin 2 → Fin 2 × Fin 2 → ℝ,
        (∀ j, y j ∈ witnessSeq.Y j) ∧
        ∀ i, (∀ s, 0 ≤ x i s) ∧
          ∀ d, vd p d (x i) ≤ vd p d (witnessSeq.ω i) + ∑ j, witnessSeq.θ i j * vd p d (y j)
            - if d = 0 then val (block p 0) (liab_d i) else 0) ∧
    (¬ ∃ p ∈ priceSimplex (Fin 2 × Fin 2), ∃ x : Fin 2 → Fin 2 × Fin 2 → ℝ, ∃ y : Fin 2 → Fin 2 × Fin 2 → ℝ,
        (∀ j, y j ∈ witnessSeq.Y j) ∧
        ∀ i, x i ∈ budgetU p (val p (witnessSeq.ω i) + ∑ j, witnessSeq.θ i j * val p (y j) - val p (liab_all i))) ∧
    let E' : SeqEconomy (Fin 2) (Fin 2) (Fin 2) (Fin 2) :=
      { witnessSeq with
        θ := θ'
        θ_nonneg := by intro i _; fin_cases i <;> norm_num [θ']
        θ_sum := by intro _; norm_num [Fin.sum_univ_two, θ']
        funded := by
          intro i s
          rw [Fin.sum_univ_two]
          fin_cases i <;> rcases s with ⟨d, g⟩ <;> fin_cases d <;> fin_cases g <;> norm_num [witnessSeq, θ'] }
    (∃ p ∈ priceSimplex (Fin 2 × Fin 2), ∃ x : Fin 2 → Fin 2 × Fin 2 → ℝ, ∃ y : Fin 2 → Fin 2 × Fin 2 → ℝ,
      (∀ j, y j ∈ E'.Y j ∧ ∀ y' ∈ E'.Y j, val p y' ≤ val p (y j)) ∧
      (∀ i, x i ∈ budgetU p (val p (E'.ω i) + ∑ j, E'.θ i j * val p (y j)) ∧
        ∀ x' ∈ budgetU p (val p (E'.ω i) + ∑ j, E'.θ i j * val p (y j)),
          E'.U i x' ≤ E'.U i (x i)) ∧
      (∀ s, ∑ i, x i s ≤ ∑ i, E'.ω i s + ∑ j, y j s) ∧
      ∀ (x' : Fin 2 → Fin 2 × Fin 2 → ℝ) (y' : Fin 2 → Fin 2 × Fin 2 → ℝ),
        (∀ j, y' j ∈ E'.Y j) → (∀ i s, 0 ≤ x' i s) →
        (∀ s, ∑ i, x' i s ≤ ∑ i, E'.ω i s + ∑ j, y' j s) →
        (∀ i, E'.U i (x i) ≤ E'.U i (x' i)) → ∀ i, ¬ E'.U i (x i) < E'.U i (x' i)) ∧
    (∃ p ∈ Pset (Fin 2) (Fin 2), ∃ x : Fin 2 → Fin 2 × Fin 2 → ℝ, ∃ y : Fin 2 → Fin 2 × Fin 2 → ℝ,
      (∀ j, y j ∈ E'.Y j ∧ ∀ y' ∈ E'.Y j, val p y' ≤ val p (y j)) ∧
      (∀ i, (∀ s, 0 ≤ x i s) ∧
        (∀ d, vd p d (x i) ≤ vd p d (E'.ω i) + ∑ j, E'.θ i j * vd p d (y j)) ∧
        ∀ x' : Fin 2 × Fin 2 → ℝ, (∀ s, 0 ≤ x' s) →
          (∀ d, vd p d x' ≤ vd p d (E'.ω i) + ∑ j, E'.θ i j * vd p d (y j)) →
          E'.U i x' ≤ E'.U i (x i)) ∧
      (∀ s, ∑ i, x i s ≤ ∑ i, E'.ω i s + ∑ j, y j s) ∧
      ∀ i d, 0 < vd p d (E'.ω i) + ∑ j, E'.θ i j * vd p d (y j)) := by
  intro liab_d liab_all θ'
  refine ⟨fun _ => by norm_num [Fin.sum_univ_two, liab_d],
    fun _ => by norm_num [Fin.sum_univ_two, liab_all], ?_, ?_, ?_⟩
  · refine seq_date_debt_overhang_NEGATIVE witnessSeq 0 liab_d (i0 := 0) ?_
    intro p hp y hy
    have hp0 : block p 0 ∈ priceSimplex (Fin 2) := hp 0
    have hpsum : p (0, 0) + p (0, 1) = 1 := by
      have := hp0.2
      rwa [Fin.sum_univ_two] at this
    have hpnn0 : 0 ≤ p (0, 0) := hp0.1 0
    have hpnn1 : 0 ≤ p (0, 1) := hp0.1 1
    have hy0 : ∀ j, vd p 0 (y j) ≤ 0 := fun j => by
      obtain ⟨t, ht, hyt⟩ := hy j
      rw [← hyt]
      unfold SequentialEconomy.vd
      rw [Fin.sum_univ_two]
      simp only [Pi.smul_apply, smul_eq_mul, investDir]
      nlinarith [ht.1]
    have hw : vd p 0 (witnessSeq.ω 0) = 2 * (p (0, 0) + p (0, 1)) := by
      unfold SequentialEconomy.vd
      rw [Fin.sum_univ_two]
      show p (0, 0) * 2 + p (0, 1) * 2 = _
      ring
    have hl : val (block p 0) (liab_d 0) = 4 * (p (0, 0) + p (0, 1)) := by
      unfold MaximumTheorem.val
      rw [Fin.sum_univ_two]
      show p (0, 0) * 4 + p (0, 1) * 4 = _
      ring
    have hdiv : ∑ j : Fin 2, witnessSeq.θ 0 j * vd p 0 (y j) ≤ 0 := by
      rw [Fin.sum_univ_two]
      have h0 := hy0 0
      have h1 := hy0 1
      show (1 / 2 : ℝ) * vd p 0 (y 0) + (1 / 2 : ℝ) * vd p 0 (y 1) ≤ 0
      linarith
    rw [hw, hl, hpsum]
    linarith
  · refine ad_debt_overhang_NEGATIVE witnessSeq.toEconomy liab_all (i0 := 0) ?_
    intro p hp y hy
    have hy_le : ∀ j, val p (y j) ≤ 1 := fun j => by
      obtain ⟨t, ht, hyt⟩ := hy j
      rw [← hyt]
      have h1 : ∀ s, (t • investDir) s ≤ 1 := fun s => by
        rcases s with ⟨d, g⟩
        fin_cases d <;> fin_cases g <;> simp [investDir, Pi.smul_apply, smul_eq_mul] <;> linarith [ht.1, ht.2]
      calc val p (t • investDir)
          ≤ ∑ s : Fin 2 × Fin 2, p s * 1 :=
            Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h1 s) (hp.1 s)
        _ = 1 := by simp only [mul_one]; exact hp.2
    have hw_le : val p (witnessSeq.ω 0) ≤ 10 := by
      have h1 : ∀ s, witnessSeq.ω 0 s ≤ 10 := fun s => by
        rcases s with ⟨d, g⟩
        fin_cases d <;> fin_cases g <;> norm_num [witnessSeq]
      calc val p (witnessSeq.ω 0)
          ≤ ∑ s : Fin 2 × Fin 2, p s * 10 :=
            Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h1 s) (hp.1 s)
        _ = 10 := by rw [← Finset.sum_mul, hp.2, one_mul]
    have hl_eq : val p (liab_all 0) = 20 := by
      unfold MaximumTheorem.val
      simp only [liab_all, ↓reduceIte]
      rw [← Finset.sum_mul, hp.2, one_mul]
    have hdiv : ∑ j : Fin 2, witnessSeq.θ 0 j * val p (y j) ≤ 1 := by
      rw [Fin.sum_univ_two]
      have h0 := hy_le 0
      have h1 := hy_le 1
      show (1 / 2 : ℝ) * val p (y 0) + (1 / 2 : ℝ) * val p (y 1) ≤ 1
      linarith
    rw [hl_eq]
    linarith
  · have hconc : ∀ i : Fin 2, ConcaveOn ℝ Set.univ (witnessSeq.U i) := by
      intro i
      refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
      show a * witnessSeq.U i x + b * witnessSeq.U i y ≤ witnessSeq.U i (a • x + b • y)
      unfold witnessSeq
      dsimp only
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    have hns : ∀ (i : Fin 2) (x : Fin 2 × Fin 2 → ℝ), (∀ s, 0 ≤ x s) →
        ∃ x' : Fin 2 × Fin 2 → ℝ, (∀ s, 0 ≤ x' s) ∧ witnessSeq.U i x < witnessSeq.U i x' := by
      intro i x hx
      refine ⟨fun s => x s + 1, fun s => by linarith [hx s], ?_⟩
      unfold witnessSeq
      dsimp only
      have hi : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
      linarith
    exact ownership_conversion_restores_both witnessSeq hconc hns θ'
      (by intro i _; fin_cases i <;> norm_num [θ'])
      (by intro _; norm_num [Fin.sum_univ_two, θ'])
      (by
        intro i s
        rw [Fin.sum_univ_two]
        fin_cases i <;> rcases s with ⟨d, g⟩ <;> fin_cases d <;> fin_cases g <;> norm_num [witnessSeq, θ'])

end OverhangDichotomy

end GeneralWelfareAndDebtDichotomy

end

#print axioms GeneralWelfareAndDebtDichotomy.concave_ownership_efficient_equilibrium
#print axioms GeneralWelfareAndDebtDichotomy.aggSupply
#print axioms GeneralWelfareAndDebtDichotomy.proportional_spanning_iff
#print axioms GeneralWelfareAndDebtDichotomy.proportional_ray_unique
#print axioms GeneralWelfareAndDebtDichotomy.fixed_claim_redundant_at_spanning
#print axioms GeneralWelfareAndDebtDichotomy.fixed_claim_trades_under_mrs_gap
#print axioms GeneralWelfareAndDebtDichotomy.ad_debt_overhang_NEGATIVE
#print axioms GeneralWelfareAndDebtDichotomy.seq_date_debt_overhang_NEGATIVE
#print axioms GeneralWelfareAndDebtDichotomy.ownership_conversion_restores_both
#print axioms GeneralWelfareAndDebtDichotomy.investDir
#print axioms GeneralWelfareAndDebtDichotomy.witnessSeq
#print axioms GeneralWelfareAndDebtDichotomy.general_dichotomy_witness
