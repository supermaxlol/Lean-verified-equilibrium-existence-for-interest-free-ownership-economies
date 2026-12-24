/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import EndogenousLoopGaps
import KappaIdentificationConditions


/-!
# The loop's remaining gaps on the current 1771 core

This file works on three of the loop theorem's remaining gaps on the
model as it stands: the kappa level, household optimality and
fixed-capacity settlement. Nothing in `EndogenousLoopClosure` or
`EndogenousLoopGaps` is changed. The fourth gap, the joint fixed
point, is taken up with the corrected core in `OptimalSavingCore`.

## One root

The 1771 capital law is `K' = x̄β g K` with `g = 1 - δ + α A`
(`EndogenousLoopGaps.K_step`). Read owner by owner, it says owner `i`
holds wealth `W_i = x_i g K` and keeps the fraction `β_i` of it. That
is the infinite-horizon log optimum (Stage 258
`BellmanContraction.saver_bellman_eq`, Stage 1257
`OwnershipShareMap.weights_derived_log`). The 1771 ownership update
saves the two-period fraction `β/(1+β)` of dividends (Stage 1786).
The two disagree whenever patience differs, and every remaining gap
on this core is a face of that one disagreement.

## 1. The kappa level

- `pinnedKappa`: `κ*_i = (β_i g - (1 - δ)) / (α A)`, a number from
  primitives only.
- `owner_holding_iff`: owner `i`'s next holding, undepreciated capital
  plus saving out of dividends, equals the optimal holding `β_i W_i`
  exactly when its saving rate out of dividends is `κ*_i`.
- `typeDraw_eq_wedge`: the settlement draw per unit of capital of each
  type is `α A (κ*_i - β_i/(1+β_i))`. The draw is the kappa wedge.
- `settlement_exact_iff_pinned` (**PROVED**): a saving-rate profile
  makes new saving equal investment at every capital and every
  interior distribution exactly when it is `κ*`. So the level is
  pinned, not only the ratios (contrast Stages 1668, 1674, 1679,
  where successor shares pin kappa only up to scale).
- `adopted_kappa_not_pinned_NEGATIVE`: with full depreciation the
  adopted `β/(1+β)` differs from `κ*` for every type of every regular
  economy, and new saving falls strictly short of investment at every
  date of the 1771 path (`adopted_kappa_underfunds`).

## 2. Household optimality

- `capital_law_sums_optimal_saving` (**PROVED**): on the 1771 path
  next capital is the sum over owners of the optimal saving `β_i W_i`
  out of gross wealth, at any `δ ≤ 1`.
- `owner_bellman`: at return `g`, consuming `(1 - β_i) W_i` attains
  the log saver's value and no other consumption does better
  (Stage 258, reused).
- `optimal_next_shares`: if every owner saves optimally, next wealth
  shares are `saveStep β x` (Stage 1257 `VotedOwnership.share_step`,
  reused).
- `successor_optimal_iff_equal_patience` (NEGATIVE as an iff): at
  interior shares the 1771 successor equals the optimal shares exactly
  when all types are equally patient. So individual ownership on the
  1771 path is not the owners' optimal plan under unequal patience
  (Stage 1679 `kappa_eq_of_saveStep_eq`, reused).

Not claimed here: workers. On this core workers hold no claims and
consume their wage. Stage 1131's NEGATIVE (zero-capital workers stay
at zero) still stands.

## 3. Fixed-capacity settlement

- `policy_stock_fails_when_shrinking`: if every type has `β g < 1` and
  the institution draws at least one unit every date, the stock fails
  under every dated retention policy that retains at most the whole
  dividend pool, including one chosen by governance date by date.
- `knife_edge_forced_any_policy` (NEGATIVE, strengthens
  `gaps_force_knife_edge`): with a uniquely most patient type, a
  funding floor of one unit, and fixed capacity, no retention policy
  avoids the knife edge `β_i g = 1`.
- `settlement_of_indexed_funding` and
  `loop_closes_fixed_capacity_indexed` (**PROVED** under one event
  condition): if the institution's funding is at most a fraction `φ`
  of the dividend pool at every date, and retention covers every
  type's draw plus `φ` per unit of dividends (`RetentionCovers`), the
  fixed-capacity loop closes off the knife edge from primitive and
  event conditions only.
- Witness `indexed_witness`: an economy where every type has
  `β g < 1`, capital shrinks to zero, and a zero-cost institution
  funds nothing; the loop closes. NEGATIVE
  `loop_fails_without_indexed_funding`: the same economy with the
  canonical institution, which draws a fixed positive amount, fails.

**Honest reading.** On the Stage 1862 institutional model funding is
`4 * adminCost`, a fixed amount. So with positive costs the indexed
condition holds only where capital stays bounded below, which with
fixed capacity is the knife edge. Indexing institutional costs to
output would be a model change, and is not made here.

**Status.** Kappa level: PROVED (pinned from primitives), with the
adopted level a NEGATIVE. Household optimality: aggregate PROVED,
individual NEGATIVE under unequal patience. Fixed-capacity settlement:
PROVED under indexed funding; NEGATIVE for any retention policy with a
fixed positive funding floor off the knife edge. The corrected core
(`OptimalSavingCore`) removes the individual NEGATIVE and the draw.
-/

namespace EndogenousLoopKappa

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure
  EndogenousLoopGaps

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]

/-! ## 1. The kappa level -/

/-- **The pinned saving rate out of dividends.** -/
noncomputable def pinnedKappa (P : CanonicalPrimitives I κ J) (i : I) : ℝ :=
  (P.β i * growth P - (1 - P.δ)) / (P.α * P.A)

/-- Owner `i`'s next holding equals its optimal holding `β_i W_i`
exactly at the pinned rate. -/
theorem owner_holding_iff (P : CanonicalPrimitives I κ J) (hP : Regular P) (i : I)
    {K xi k : ℝ} (hK : 0 < K) (hx : 0 < xi) :
    xi * (1 - P.δ) * K + k * (xi * dividendPool P K) = P.β i * (xi * growth P * K)
      ↔ k = pinnedKappa P i := by
  have hαA : 0 < P.α * P.A := mul_pos hP.α_pos hP.A_pos
  have hxK : 0 < xi * K := mul_pos hx hK
  unfold pinnedKappa dividendPool growth
  constructor
  · intro h
    rw [eq_div_iff hαA.ne']
    have : xi * K * (k * (P.α * P.A)) = xi * K * (P.β i * (1 - P.δ + P.α * P.A) - (1 - P.δ)) := by
      linarith
    exact mul_left_cancel₀ hxK.ne' this
  · intro h
    have hk : k * (P.α * P.A) = P.β i * (1 - P.δ + P.α * P.A) - (1 - P.δ) := by
      rw [h, div_mul_cancel₀ _ hαA.ne']
    linear_combination (xi * K) * hk

/-- **The draw is the kappa wedge.** -/
theorem typeDraw_eq_wedge (P : CanonicalPrimitives I κ J) (hP : Regular P) (i : I) :
    typeDraw P i = P.α * P.A * (pinnedKappa P i - focKappa P i) := by
  have hαA : 0 < P.α * P.A := mul_pos hP.α_pos hP.A_pos
  unfold typeDraw pinnedKappa growth
  have hk : P.α * P.A * ((P.β i * (1 - P.δ + P.α * P.A) - (1 - P.δ)) / (P.α * P.A))
      = P.β i * (1 - P.δ + P.α * P.A) - (1 - P.δ) := by
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hαA.ne']
  linear_combination -hk

/-- The draw on the 1771 path is capital times `α A` times the
share-weighted kappa wedge. -/
theorem draw_eq_wedge [Nonempty I] (P : CanonicalPrimitives I κ J) (hP : Regular P) (t : ℕ) :
    draw P (econPath P t)
      = (econPath P t).K * (P.α * P.A)
        * ∑ i, (econPath P t).x i * (pinnedKappa P i - focKappa P i) := by
  rw [draw_eq P hP t, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h := typeDraw_eq_wedge P hP i
  rw [h]
  ring

/-- Investment at a pair `(K, x)` with `x` on the simplex. -/
theorem investment_at (P : CanonicalPrimitives I κ J) (hP : Regular P) {K : ℝ} (hK : 0 < K)
    {x : I → ℝ} (hxsum : (∑ i, x i) = 1) :
    sOf P K x * (P.A * K) = ∑ i, x i * (P.β i * growth P - (1 - P.δ)) * K := by
  rw [sOf_mul_output P hP.A_pos hK]
  unfold aggPatience growth
  have e : ∀ i, x i * (P.β i * (1 - P.δ + P.α * P.A) - (1 - P.δ)) * K
      = P.α * P.A * K * (x i * P.β i) + (1 - P.δ) * K * (x i * P.β i)
        - (1 - P.δ) * K * x i := fun i => by ring
  rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hxsum]
  ring

/-- A linear form that vanishes on every interior point of the simplex
vanishes. -/
theorem coeffs_zero_of_interior [Nonempty I] {c : I → ℝ}
    (h : ∀ x : I → ℝ, (∀ i, 0 < x i) → (∑ i, x i) = 1 → (∑ i, x i * c i) = 0) :
    ∀ i, c i = 0 := by
  classical
  set n : ℝ := (Fintype.card I : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  have hu := h (fun _ => 1 / n) (fun _ => by positivity) (by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← hn]; field_simp)
  have hsum : (∑ j, c j) = 0 := by
    rw [← Finset.mul_sum] at hu
    have : (1 / n) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hu).resolve_left this
  intro i
  have hi := h (fun j => (if j = i then 2 else 1) / (n + 1))
    (fun j => by split_ifs <;> positivity) (by
      rw [← Finset.sum_div]
      have : (∑ j, (if j = i then (2 : ℝ) else 1)) = n + 1 := by
        rw [show (∑ j, (if j = i then (2 : ℝ) else 1)) = ∑ j, (1 + if j = i then 1 else 0) from
          Finset.sum_congr rfl (fun j _ => by split_ifs <;> norm_num)]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp [hn]
      rw [this]; field_simp)
  have e : ∀ j, (if j = i then (2 : ℝ) else 1) / (n + 1) * c j
      = (c j + if j = i then c j else 0) / (n + 1) := by
    intro j; split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun j _ => e j), ← Finset.sum_div, Finset.sum_add_distrib,
    Finset.sum_ite_eq'] at hi
  simp only [Finset.mem_univ, ite_true, hsum, zero_add] at hi
  rcases div_eq_zero_iff.mp hi with h0 | h0
  · exact h0
  · linarith

/-- **The kappa level is pinned (PROVED).** A profile of saving rates
out of dividends makes new saving equal investment at every positive
capital and every interior distribution exactly when it is `κ*`. -/
theorem settlement_exact_iff_pinned [Nonempty I] (P : CanonicalPrimitives I κ J)
    (hP : Regular P) (k : I → ℝ) :
    (∀ (K : ℝ) (x : I → ℝ), 0 < K → (∀ i, 0 < x i) → (∑ i, x i) = 1 →
        (∑ i, k i * (x i * dividendPool P K)) = sOf P K x * (P.A * K))
      ↔ k = pinnedKappa P := by
  have hαA : 0 < P.α * P.A := mul_pos hP.α_pos hP.A_pos
  have key : ∀ (K : ℝ) (x : I → ℝ), 0 < K → (∑ i, x i) = 1 →
      (∑ i, k i * (x i * dividendPool P K)) - sOf P K x * (P.A * K)
        = K * (P.α * P.A) * ∑ i, x i * (k i - pinnedKappa P i) := by
    intro K x hK hxsum
    rw [investment_at P hP hK hxsum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hk : P.α * P.A * pinnedKappa P i = P.β i * growth P - (1 - P.δ) := by
      unfold pinnedKappa
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hαA.ne']
    unfold dividendPool
    linear_combination (K * x i) * hk
  constructor
  · intro h
    funext i
    have hc := coeffs_zero_of_interior (c := fun i => k i - pinnedKappa P i)
      (fun x hx hxsum => by
        have h1 := h 1 x one_pos hx hxsum
        have h2 := key 1 x one_pos hxsum
        have h3 : (1 : ℝ) * (P.α * P.A) * ∑ i, x i * (k i - pinnedKappa P i) = 0 := by
          linarith
        rcases mul_eq_zero.mp h3 with h0 | h0
        · exfalso; linarith
        · exact h0) i
    linarith
  · intro hk K x hK _ hxsum
    subst hk
    have h := key K x hK hxsum
    simp only [sub_self, mul_zero, Finset.sum_const_zero] at h
    linarith

/-- With full depreciation the pinned rate is patience itself. -/
theorem pinnedKappa_full_depreciation (P : CanonicalPrimitives I κ J) (hP : Regular P)
    (hδ : P.δ = 1) (i : I) : pinnedKappa P i = P.β i := by
  have hαA : 0 < P.α * P.A := mul_pos hP.α_pos hP.A_pos
  unfold pinnedKappa growth
  rw [hδ, div_eq_iff hαA.ne']
  ring

/-- **NEGATIVE: the adopted level is not the pinned level.** With full
depreciation, `β/(1+β)` differs from `κ*` for every type of every
regular economy. -/
theorem adopted_kappa_not_pinned_NEGATIVE (P : CanonicalPrimitives I κ J) (hP : Regular P)
    (hδ : P.δ = 1) (i : I) : focKappa P i ≠ pinnedKappa P i := by
  have hβ := hP.β_pos i
  rw [pinnedKappa_full_depreciation P hP hδ i]
  unfold focKappa
  intro h
  rw [div_eq_iff (by linarith)] at h
  nlinarith

/-- **NEGATIVE: the adopted level underfunds investment.** With full
depreciation, new saving falls strictly short of investment at every
date of the 1771 path, in every regular economy. -/
theorem adopted_kappa_underfunds [Nonempty I] (P : CanonicalPrimitives I κ J) (hP : Regular P)
    (hδ : P.δ = 1) (t : ℕ) :
    settledSaving (econPath P t) < investment P (econPath P t) := by
  have hd := draw_eq_wedge P hP t
  have hpos : 0 < draw P (econPath P t) := by
    rw [hd]
    refine mul_pos (mul_pos (econPath_K_pos P hP t) (mul_pos hP.α_pos hP.A_pos)) ?_
    refine Finset.sum_pos (fun i _ => mul_pos (econPath_x_pos P hP t i) ?_)
      Finset.univ_nonempty
    have hβ := hP.β_pos i
    rw [pinnedKappa_full_depreciation P hP hδ i]
    unfold focKappa
    rw [sub_pos, div_lt_iff₀ (by linarith)]
    nlinarith
  unfold draw at hpos
  linarith

/-! ## 2. Household optimality -/

/-- Owner `i`'s gross wealth at a state: its share of capital and
dividends, `x_i g K`. -/
noncomputable def ownerWealth (P : CanonicalPrimitives I κ J) (z : JointState I κ J)
    (i : I) : ℝ :=
  z.x i * growth P * z.K

theorem ownerWealth_pos [Nonempty I] (P : CanonicalPrimitives I κ J) (hP : Regular P)
    (t : ℕ) (i : I) : 0 < ownerWealth P (econPath P t) i :=
  mul_pos (mul_pos (econPath_x_pos P hP t i) (growth_pos hP)) (econPath_K_pos P hP t)

/-- **The capital law is the sum of optimal savings (PROVED).** On the
1771 path next capital is `∑ β_i W_i`, the sum over owners of the log
optimum out of gross wealth, at any `δ ≤ 1`. -/
theorem capital_law_sums_optimal_saving [Nonempty I] (P : CanonicalPrimitives I κ J)
    (hP : Regular P) (t : ℕ) :
    (econPath P (t + 1)).K = ∑ i, P.β i * ownerWealth P (econPath P t) i := by
  rw [K_step P hP t]
  unfold aggPatience ownerWealth
  rw [Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- **Each owner's saving is optimal at return `g` (Stage 258).**
Consuming `(1 - β_i) W_i` attains the log saver's value, and no other
consumption in `(0, W_i)` does better. -/
theorem owner_bellman [Nonempty I] (P : CanonicalPrimitives I κ J) (hP : Regular P)
    (hβ1 : ∀ i, P.β i < 1) (t : ℕ) (i : I) :
    Real.log ((1 - P.β i) * ownerWealth P (econPath P t) i)
        + P.β i * BellmanContraction.saverValue (P.β i) (growth P)
            (growth P * (P.β i * ownerWealth P (econPath P t) i))
      = BellmanContraction.saverValue (P.β i) (growth P) (ownerWealth P (econPath P t) i) ∧
    ∀ c, 0 < c → c < ownerWealth P (econPath P t) i →
      Real.log c + P.β i * BellmanContraction.saverValue (P.β i) (growth P)
          (growth P * (ownerWealth P (econPath P t) i - c))
        ≤ BellmanContraction.saverValue (P.β i) (growth P) (ownerWealth P (econPath P t) i) :=
  ⟨BellmanContraction.saver_bellman_eq _ _ _ (hP.β_pos i) (hβ1 i) (growth_pos hP)
      (ownerWealth_pos P hP t i),
    fun _c hc hcW => BellmanContraction.saver_bellman_le _ _ _ _ (hP.β_pos i) (hβ1 i)
      (growth_pos hP) hc hcW⟩

/-- **The path follows every owner's optimal plan exactly when shares
move by the optimal step.** Owner `i`'s next wealth on the path equals
its optimal next wealth `g β_i W_i` for every owner exactly when next
shares are `saveStep β x`. -/
theorem optimal_path_iff [Nonempty I] (P : CanonicalPrimitives I κ J) (hP : Regular P)
    (t : ℕ) :
    (∀ i, ownerWealth P (econPath P (t + 1)) i
        = growth P * (P.β i * ownerWealth P (econPath P t) i))
      ↔ (econPath P (t + 1)).x = ConstrainedShares.saveStep P.β (econPath P t).x := by
  have hK := econPath_K_pos P hP t
  have hg := growth_pos hP
  have hagg : 0 < aggPatience P (econPath P t).x :=
    aggPatience_pos P hP.β_pos (econPath_x_pos P hP t)
  have hden : (∑ j, P.β j * (econPath P t).x j) = aggPatience P (econPath P t).x := by
    unfold aggPatience
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hKs := K_step P hP t
  unfold ownerWealth
  rw [hKs]
  constructor
  · intro h
    funext i
    unfold ConstrainedShares.saveStep
    rw [hden, eq_div_iff hagg.ne']
    have := h i
    have hpos : 0 < growth P * growth P * (econPath P t).K := by positivity
    have e : (econPath P (t + 1)).x i * aggPatience P (econPath P t).x
          * (growth P * growth P * (econPath P t).K)
        = P.β i * (econPath P t).x i * (growth P * growth P * (econPath P t).K) := by
      linear_combination this
    exact mul_right_cancel₀ hpos.ne' e
  · intro h i
    rw [h]
    unfold ConstrainedShares.saveStep
    rw [hden]
    field_simp

/-- **NEGATIVE as an iff: individual ownership is optimal only under
equal patience.** At positive capital and interior shares, the 1771
successor equals the optimal shares `saveStep β x` exactly when all
types are equally patient (Stage 1679 `kappa_eq_of_saveStep_eq`). -/
theorem successor_optimal_iff_equal_patience [Nonempty I] (P : CanonicalPrimitives I κ J)
    (hP : Regular P) {K : ℝ} (hK : 0 < K) {x : I → ℝ} (hx : ∀ i, 0 < x i)
    (hxsum : (∑ i, x i) = 1) :
    successorShares P K x = ConstrainedShares.saveStep P.β x ↔ ∀ i j, P.β i = P.β j := by
  rw [successorShares_eq_saveStep P hP.β_pos hP.A_pos hP.α_pos hK (fun i => (hx i).le) hxsum]
  have hβx : (∑ j, P.β j * x j) ≠ 0 :=
    (Finset.sum_pos (fun j _ => mul_pos (hP.β_pos j) (hx j)) Finset.univ_nonempty).ne'
  constructor
  · intro h i j
    obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ i, shareWeights P i = c * P.β i :=
      ⟨_, KappaIdentificationConditions.kappa_eq_of_saveStep_eq hx hβx h⟩
    have hi : 1 + P.β i / (1 + P.β i) = c * P.β i := hc i
    have hj : 1 + P.β j / (1 + P.β j) = c * P.β j := hc j
    have hbi := hP.β_pos i
    have hbj := hP.β_pos j
    have e1 : 1 + 2 * P.β i = c * P.β i * (1 + P.β i) := by
      have hd : P.β i / (1 + P.β i) * (1 + P.β i) = P.β i := div_mul_cancel₀ _ (by linarith)
      linear_combination (1 + P.β i) * hi - hd
    have e2 : 1 + 2 * P.β j = c * P.β j * (1 + P.β j) := by
      have hd : P.β j / (1 + P.β j) * (1 + P.β j) = P.β j := div_mul_cancel₀ _ (by linarith)
      linear_combination (1 + P.β j) * hj - hd
    have hfac : (P.β i - P.β j) * (c * (1 + P.β i + P.β j) - 2) = 0 := by
      linear_combination e2 - e1
    rcases mul_eq_zero.mp hfac with h0 | h0
    · linarith
    · exfalso
      have : 1 + P.β i + P.β j + 2 * P.β i * P.β j = 0 := by
        linear_combination (1 + P.β i + P.β j) * e1 + P.β i * (1 + P.β i) * h0
      nlinarith [mul_pos hbi hbj]
  · intro h
    obtain ⟨i0⟩ := (inferInstance : Nonempty I)
    have hβc : P.β = fun _ => P.β i0 := funext (fun i => h i i0)
    have hwc : shareWeights P = fun _ => shareWeights P i0 := by
      funext i
      unfold shareWeights focKappa
      rw [h i i0]
    rw [hwc, hβc, saveStep_const (shareWeights_pos P hP.β_pos i0) hxsum,
      saveStep_const (hP.β_pos i0) hxsum]

/-! ## 3. Fixed-capacity settlement -/

/-- **The stock under a dated retention policy.** Each date it receives
`r t` times the dividend pool, pays the draw and the funding `f t`. -/
noncomputable def policyStock [Nonempty I] (P : CanonicalPrimitives I κ J) (R0 : ℝ)
    (r f : ℕ → ℝ) : ℕ → ℝ
  | 0 => R0
  | t + 1 => policyStock P R0 r f t + r t * dividendPool P (econPath P t).K
      - draw P (econPath P t) - f t

/-- Capital on the 1771 path is at most `K0 ρ^t` when every type has
`β g ≤ ρ`. -/
theorem K_le_geometric [Nonempty I] (P : CanonicalPrimitives I κ J) (hP : Regular P)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ∀ i, P.β i * growth P ≤ ρ) (t : ℕ) :
    (econPath P t).K ≤ P.K0 * ρ ^ t := by
  induction t with
  | zero => simp; rfl
  | succ t ih =>
    rw [K_step P hP t]
    have hm : aggPatience P (econPath P t).x * growth P ≤ ρ := by
      rw [agg_growth_eq]
      exact wmean_le (fun i => (econPath_x_pos P hP t i).le) (econPath_x_sum P hP t) hρ
    have hK := econPath_K_pos P hP t
    rw [pow_succ]
    calc aggPatience P (econPath P t).x * growth P * (econPath P t).K
        ≤ ρ * (P.K0 * ρ ^ t) := mul_le_mul hm ih hK.le hρ0
      _ = P.K0 * (ρ ^ t * ρ) := by ring

/-- **No retention policy saves a shrinking economy.** If every type has
`β g < 1` and the institution draws at least one unit every date, then
under every dated retention policy retaining at most the whole
dividend pool, the stock goes negative at some date. -/
theorem policy_stock_fails_when_shrinking [Nonempty I] (P : CanonicalPrimitives I κ J)
    (hP : Regular P) (hshrink : ∀ i, P.β i * growth P < 1) (r : ℕ → ℝ) (hr : ∀ t, r t ≤ 1)
    (f : ℕ → ℝ) (hfloor : ∀ t, 1 ≤ f t) (R0 : ℝ) : ∃ t, policyStock P R0 r f t < 0 := by
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image (Finset.univ : Finset I)
    (fun i => P.β i * growth P) Finset.univ_nonempty
  set ρ := P.β i0 * growth P with hρ
  have hρ1 : ρ < 1 := hshrink i0
  have hρ0 : 0 ≤ ρ := (mul_pos (hP.β_pos i0) (growth_pos hP)).le
  have hKρ := K_le_geometric P hP hρ0 (fun i => hi0 i (Finset.mem_univ i))
  set D := ∑ i, |typeDraw P i| with hD
  have hD0 : 0 ≤ D := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hαA := mul_pos hP.α_pos hP.A_pos
  set C := (P.α * P.A + D) * P.K0 with hC
  have hC0 : 0 ≤ C := mul_nonneg (by linarith) hP.K0_pos.le
  have hflow : ∀ t, r t * dividendPool P (econPath P t).K - draw P (econPath P t)
      ≤ C * ρ ^ t := by
    intro t
    have hK := econPath_K_pos P hP t
    have hdp : r t * dividendPool P (econPath P t).K ≤ P.α * P.A * (econPath P t).K := by
      unfold dividendPool
      have : 0 < P.α * (P.A * (econPath P t).K) := mul_pos hP.α_pos (mul_pos hP.A_pos hK)
      nlinarith [hr t]
    have hdraw : -(D * (econPath P t).K) ≤ draw P (econPath P t) := by
      rw [draw_eq P hP t]
      have hx1 : ∀ i, (econPath P t).x i ≤ 1 := fun i => by
        rw [← econPath_x_sum P hP t]
        exact Finset.single_le_sum (fun j _ => (econPath_x_pos P hP t j).le)
          (Finset.mem_univ i)
      have hterm : ∀ i, -|typeDraw P i| ≤ (econPath P t).x i * typeDraw P i := fun i => by
        have hxi := econPath_x_pos P hP t i
        have h1 : -((econPath P t).x i * |typeDraw P i|) ≤ (econPath P t).x i * typeDraw P i := by
          have := neg_abs_le (typeDraw P i)
          nlinarith
        have h2 : (econPath P t).x i * |typeDraw P i| ≤ |typeDraw P i| := by
          have := abs_nonneg (typeDraw P i)
          nlinarith [hx1 i]
        linarith
      have hs : -D ≤ ∑ i, (econPath P t).x i * typeDraw P i := by
        rw [hD, ← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum (fun i _ => hterm i)
      nlinarith
    have hKb := hKρ t
    calc r t * dividendPool P (econPath P t).K - draw P (econPath P t)
        ≤ (P.α * P.A + D) * (econPath P t).K := by nlinarith
      _ ≤ (P.α * P.A + D) * (P.K0 * ρ ^ t) := mul_le_mul_of_nonneg_left hKb (by linarith)
      _ = C * ρ ^ t := by rw [hC]; ring
  have h1ρ : 0 < 1 - ρ := by linarith
  have hinv : ∀ t : ℕ, policyStock P R0 r f t + C * ρ ^ t / (1 - ρ) + t
      ≤ R0 + C / (1 - ρ) := by
    intro t
    induction t with
    | zero => simp [policyStock]
    | succ t ih =>
      have hs : policyStock P R0 r f (t + 1) ≤ policyStock P R0 r f t + C * ρ ^ t - 1 := by
        show policyStock P R0 r f t + r t * dividendPool P (econPath P t).K
          - draw P (econPath P t) - f t ≤ _
        linarith [hflow t, hfloor t]
      have heq : C * ρ ^ (t + 1) / (1 - ρ) = C * ρ ^ t / (1 - ρ) - C * ρ ^ t := by
        field_simp
        ring
      push_cast
      rw [heq]
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (R0 + C / (1 - ρ))
  refine ⟨n, ?_⟩
  have h := hinv n
  have hpos : 0 ≤ C * ρ ^ n / (1 - ρ) := div_nonneg (mul_nonneg hC0 (pow_nonneg hρ0 n)) h1ρ.le
  linarith

/-- **NEGATIVE: the knife edge is forced under every retention policy.**
With a uniquely most patient type `i`, at least one unit of funding
every date and fixed capacity, if the dated price clears and the stock
stays nonnegative under some retention policy retaining at most the
dividend pool, then `β_i g = 1`. -/
theorem knife_edge_forced_any_policy [Nonempty I] (P : CanonicalPrimitives I κ J)
    (hP : Regular P) {i : I} (hmax : ∀ j, j ≠ i → P.β j < P.β i) (r : ℕ → ℝ)
    (hr : ∀ t, r t ≤ 1) (f : ℕ → ℝ) (hfloor : ∀ t, 1 ≤ f t) {R0 : ℝ}
    (hPrice : DatedPriceSlack P) (hstock : ∀ t, 0 ≤ policyStock P R0 r f t) :
    P.β i * growth P = 1 := by
  have hle := (capacity_of_priceSlack P hP hmax hPrice).1 i
  by_contra hne
  have hlt : P.β i * growth P < 1 := lt_of_le_of_ne hle hne
  obtain ⟨t, ht⟩ := policy_stock_fails_when_shrinking P hP (fun j => by
    by_cases hj : j = i
    · rw [hj]; exact hlt
    · have := mul_le_mul_of_nonneg_right (hmax j hj).le (growth_pos hP).le
      linarith) r hr f hfloor R0
  linarith [hstock t]

/-- **Retention covers the draw and indexed funding.** Every type's
draw plus `φ` per unit of dividends fits in retention. A condition on
primitives only. -/
def RetentionCovers (P : CanonicalPrimitives I κ J) (φ : ℝ) : Prop :=
  ∀ i, typeDraw P i + φ * (P.α * P.A) ≤ P.retainedRate * (P.α * P.A)

/-- **Indexed funding.** The institution's funding is at most `φ` times
the dividend pool at every date. A condition on the institutional
events. -/
def IndexedFunding [Nonempty I] (P : CanonicalPrimitives I κ J) (x0 : InstitutionalState)
    (d : ℕ → Disturbance) (φ : ℝ) : Prop :=
  ∀ t, fundingPath x0 d t ≤ φ * dividendPool P (econPath P t).K

/-- **Settlement from indexed funding.** -/
theorem settlement_of_indexed_funding [Nonempty I] (P : CanonicalPrimitives I κ J)
    (hP : Regular P) {φ : ℝ} (hD : SavingWithinInvestment P) (hcov : RetentionCovers P φ)
    {x0 : InstitutionalState} {d : ℕ → Disturbance} (hidx : IndexedFunding P x0 d φ) :
    RetainedSettlement P x0 d := by
  intro t
  refine ⟨saving_le_investment_of_types P hP hD t, ?_⟩
  have hflow := retained_sub_draw P hP t
  have hK := econPath_K_pos P hP t
  have hsum : φ * (P.α * P.A) ≤ ∑ j, (econPath P t).x j
      * (P.retainedRate * (P.α * P.A) - typeDraw P j) := by
    have h2 : (∑ j, (econPath P t).x j * (φ * (P.α * P.A))) = φ * (P.α * P.A) := by
      rw [← Finset.sum_mul, econPath_x_sum P hP t, one_mul]
    rw [← h2]
    exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (by linarith [hcov j])
      (econPath_x_pos P hP t j).le)
  have hf := hidx t
  unfold fundingPath at hf
  unfold dividendPool at hf
  unfold draw at hflow
  have : φ * (P.α * P.A) * (econPath P t).K ≤ (econPath P t).K * ∑ j, (econPath P t).x j
      * (P.retainedRate * (P.α * P.A) - typeDraw P j) := by nlinarith
  nlinarith

/-- **The fixed-capacity loop closes under indexed funding (PROVED from
primitive and event conditions).** No knife edge is needed: every type
may have `β g < 1`. -/
theorem loop_closes_fixed_capacity_indexed [Nonempty I] (P : CanonicalPrimitives I κ J)
    (hP : Regular P) {R0 B : ℝ} (hR0 : 0 ≤ R0) (hR0B : R0 ≤ B) (x0 : InstitutionalState)
    (hx0 : InstitutionalViability x0) (d : ℕ → Disturbance) {φ : ℝ}
    (hCap : PriceCapacity P) (hD : SavingWithinInvestment P) (hcov : RetentionCovers P φ)
    (hidx : IndexedFunding P x0 d φ) : LoopConclusionActive P R0 B x0 d :=
  endogenous_loop_closes_active_PARTIAL P hP hR0B x0 hx0 d hCap
    (activeSettlement_of_flow hR0 hR0B (settlement_of_indexed_funding P hP hD hcov hidx))

/-! ## Witnesses and the NEGATIVE for indexed funding -/

/-- **The shrinking economy.** Two types with patience `1/4` and `1/2`,
`A = 2`, `α = 1/2`, `γ = 1/4`, full depreciation (so `g = 1`),
`K0 = 10000`, equal start shares, unit-cost price 50, capacity one,
retained rate `1/2`. Every type has `β g < 1`. -/
noncomputable def shrinkPar : CanonicalPrimitives (Fin 2) (Fin 1) (Fin 1) where
  β := ![1 / 4, 1 / 2]
  A := 2
  α := 1 / 2
  γ := 1 / 4
  δ := 1
  lam := 1
  Lbar := 1
  K0 := 10000
  x0 := ![1 / 2, 1 / 2]
  q := fun _ => 50
  a := fun _ => 1
  cap := fun _ => 1
  retainedRate := 1 / 2
  floorRate := 0

theorem shrinkPar_regular : Regular shrinkPar where
  β_pos := fun i => by fin_cases i <;> norm_num [shrinkPar]
  A_pos := by norm_num [shrinkPar]
  α_pos := by norm_num [shrinkPar]
  α_lt_one := by norm_num [shrinkPar]
  δ_le_one := by norm_num [shrinkPar]
  K0_pos := by norm_num [shrinkPar]
  x0_pos := fun i => by fin_cases i <;> norm_num [shrinkPar]
  x0_sum := by norm_num [shrinkPar, Fin.sum_univ_two]
  Lbar_pos := by norm_num [shrinkPar]
  γ_pos := by norm_num [shrinkPar]
  γ_lt_one := by norm_num [shrinkPar]
  unitCost_pos := by norm_num [shrinkPar, JointComputeFactorChoice.unitCost]
  cap_nonneg := fun _ => by norm_num [shrinkPar]
  cap_pos := by norm_num [shrinkPar]

theorem shrinkPar_growth : growth shrinkPar = 1 := by
  norm_num [growth, shrinkPar]

theorem shrinkPar_shrinks : ∀ i, shrinkPar.β i * growth shrinkPar < 1 := by
  intro i
  rw [shrinkPar_growth]
  fin_cases i <;> norm_num [shrinkPar]

theorem shrinkPar_priceCapacity : PriceCapacity shrinkPar := by
  refine ⟨fun i => (shrinkPar_shrinks i).le, ?_⟩
  have h := famPar_demand_one (A := 2) (by norm_num)
  simp only [shrinkPar, JointComputeFactorChoice.unitCost,
    Finset.univ_unique, Finset.sum_singleton]
  norm_num at h ⊢
  rw [h]

theorem shrinkPar_draws : SavingWithinInvestment shrinkPar := by
  intro i
  fin_cases i <;> norm_num [typeDraw, focKappa, shrinkPar]

theorem shrinkPar_covers : RetentionCovers shrinkPar 0 := by
  intro i
  fin_cases i <;> norm_num [typeDraw, focKappa, shrinkPar]

/-- The canonical institutional state with every administrative cost
set to zero. -/
def zeroCostState : InstitutionalState :=
  { canonicalInstitutionalState with
    costVerification := 0, costAudit := 0, costAppeal := 0, costMaintenance := 0 }

theorem zeroCostState_viable : InstitutionalViability zeroCostState := by
  obtain ⟨h1, ⟨a1, a2, a3, a4, a5, a6, -⟩, h3, h4, h5⟩ := canonical_institutional_viability
  exact ⟨h1, ⟨a1, a2, a3, a4, a5, a6, Nat.zero_le _⟩, h3, h4, h5⟩

/-- With no disturbance, administrative cost never changes. -/
theorem adminCost_instPath_none (x0 : InstitutionalState) (t : ℕ) :
    adminCost (instPath x0 (fun _ => Disturbance.none) t) = adminCost x0 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [← ih]; rfl

theorem fundingPath_none (x0 : InstitutionalState) (t : ℕ) :
    fundingPath x0 (fun _ => Disturbance.none) t = 4 * (adminCost x0 : ℝ) := by
  unfold fundingPath
  show ((4 * adminCost (instPath x0 (fun _ => Disturbance.none) t) : ℕ) : ℝ) = _
  rw [adminCost_instPath_none]
  push_cast
  ring

/-- **Witness (indexed funding).** In the shrinking economy every type
has `β g < 1`, capital is at most `10000 (1/2)^t` and so tends to
zero, the zero-cost institution funds nothing, and the fixed-capacity
loop closes with the active stock at buffer zero. -/
theorem indexed_witness :
    (∀ i, shrinkPar.β i * growth shrinkPar < 1) ∧
    (∀ t, (econPath shrinkPar t).K ≤ 10000 * (1 / 2) ^ t) ∧
    LoopConclusionActive shrinkPar 0 0 zeroCostState (fun _ => Disturbance.none) := by
  refine ⟨shrinkPar_shrinks, fun t => ?_, ?_⟩
  · have := K_le_geometric shrinkPar shrinkPar_regular (ρ := 1 / 2) (by norm_num)
      (fun i => by rw [shrinkPar_growth]; fin_cases i <;> norm_num [shrinkPar]) t
    simpa [shrinkPar] using this
  · refine loop_closes_fixed_capacity_indexed shrinkPar shrinkPar_regular le_rfl le_rfl
      zeroCostState zeroCostState_viable _ (φ := 0) shrinkPar_priceCapacity shrinkPar_draws
      shrinkPar_covers (fun t => ?_)
    rw [fundingPath_none]
    simp [zeroCostState, adminCost]

/-- **NEGATIVE (drops indexed funding, keeps every other hypothesis).**
The same economy with the canonical institution, which draws 400 units
at every date: price capacity, draws, coverage and a viable start all
hold, and the loop fails from every start stock and buffer. -/
theorem loop_fails_without_indexed_funding :
    (∀ t, fundingPath canonicalInstitutionalState (fun _ => Disturbance.none) t = 400) ∧
    PriceCapacity shrinkPar ∧ SavingWithinInvestment shrinkPar ∧ RetentionCovers shrinkPar 0 ∧
    InstitutionalViability canonicalInstitutionalState ∧
    ∀ R0 B : ℝ, ¬ LoopConclusionActive shrinkPar R0 B canonicalInstitutionalState
      (fun _ => Disturbance.none) := by
  have hf : ∀ t, fundingPath canonicalInstitutionalState (fun _ => Disturbance.none) t = 400 := by
    intro t
    rw [fundingPath_none]
    norm_num [canonicalInstitutionalState, adminCost]
  refine ⟨hf, shrinkPar_priceCapacity, shrinkPar_draws, shrinkPar_covers,
    canonical_institutional_viability, fun R0 B h => ?_⟩
  have hS := stockSettlement_of_active (activeSettlement_of_conclusion shrinkPar_regular h)
  exact stock_fails_when_shrinking shrinkPar shrinkPar_regular shrinkPar_shrinks
    (fun t => by rw [hf t]; norm_num) R0 hS

/-- **Witness (kappa and households).** In the shrinking economy the
pinned rates are the patiences `1/4, 1/2`, the pinned profile makes new
saving equal investment, the adopted rates `1/5, 1/3` do not, new saving
falls short of investment at every date, every owner's saving is the
log optimum, and the 1771 successor is not the optimal share step. -/
theorem kappa_household_witness :
    pinnedKappa shrinkPar = ![1 / 4, 1 / 2] ∧
    focKappa shrinkPar = ![1 / 5, 1 / 3] ∧
    (∀ (K : ℝ) (x : Fin 2 → ℝ), 0 < K → (∀ i, 0 < x i) → (∑ i, x i) = 1 →
        (∑ i, pinnedKappa shrinkPar i * (x i * dividendPool shrinkPar K))
          = sOf shrinkPar K x * (shrinkPar.A * K)) ∧
    (∀ t, settledSaving (econPath shrinkPar t) < investment shrinkPar (econPath shrinkPar t)) ∧
    (∀ t, (econPath shrinkPar (t + 1)).K
      = ∑ i, shrinkPar.β i * ownerWealth shrinkPar (econPath shrinkPar t) i) ∧
    successorShares shrinkPar shrinkPar.K0 shrinkPar.x0
      ≠ ConstrainedShares.saveStep shrinkPar.β shrinkPar.x0 := by
  have hP := shrinkPar_regular
  have hδ : shrinkPar.δ = 1 := rfl
  refine ⟨?_, ?_, (settlement_exact_iff_pinned shrinkPar hP _).mpr rfl,
    adopted_kappa_underfunds shrinkPar hP hδ, capital_law_sums_optimal_saving shrinkPar hP, ?_⟩
  · funext i
    rw [pinnedKappa_full_depreciation shrinkPar hP hδ i]
    rfl
  · funext i
    fin_cases i <;> norm_num [focKappa, shrinkPar]
  · intro h
    have := (successor_optimal_iff_equal_patience shrinkPar hP hP.K0_pos hP.x0_pos hP.x0_sum).mp h
      0 1
    norm_num [shrinkPar] at this

end EndogenousLoopKappa

#print axioms EndogenousLoopKappa.owner_holding_iff
#print axioms EndogenousLoopKappa.typeDraw_eq_wedge
#print axioms EndogenousLoopKappa.draw_eq_wedge
#print axioms EndogenousLoopKappa.investment_at
#print axioms EndogenousLoopKappa.coeffs_zero_of_interior
#print axioms EndogenousLoopKappa.settlement_exact_iff_pinned
#print axioms EndogenousLoopKappa.pinnedKappa_full_depreciation
#print axioms EndogenousLoopKappa.adopted_kappa_not_pinned_NEGATIVE
#print axioms EndogenousLoopKappa.adopted_kappa_underfunds
#print axioms EndogenousLoopKappa.ownerWealth_pos
#print axioms EndogenousLoopKappa.capital_law_sums_optimal_saving
#print axioms EndogenousLoopKappa.owner_bellman
#print axioms EndogenousLoopKappa.optimal_path_iff
#print axioms EndogenousLoopKappa.successor_optimal_iff_equal_patience
#print axioms EndogenousLoopKappa.K_le_geometric
#print axioms EndogenousLoopKappa.policy_stock_fails_when_shrinking
#print axioms EndogenousLoopKappa.knife_edge_forced_any_policy
#print axioms EndogenousLoopKappa.settlement_of_indexed_funding
#print axioms EndogenousLoopKappa.loop_closes_fixed_capacity_indexed
#print axioms EndogenousLoopKappa.shrinkPar_regular
#print axioms EndogenousLoopKappa.shrinkPar_growth
#print axioms EndogenousLoopKappa.shrinkPar_shrinks
#print axioms EndogenousLoopKappa.shrinkPar_priceCapacity
#print axioms EndogenousLoopKappa.shrinkPar_draws
#print axioms EndogenousLoopKappa.shrinkPar_covers
#print axioms EndogenousLoopKappa.zeroCostState_viable
#print axioms EndogenousLoopKappa.adminCost_instPath_none
#print axioms EndogenousLoopKappa.fundingPath_none
#print axioms EndogenousLoopKappa.indexed_witness
#print axioms EndogenousLoopKappa.loop_fails_without_indexed_funding
#print axioms EndogenousLoopKappa.kappa_household_witness
