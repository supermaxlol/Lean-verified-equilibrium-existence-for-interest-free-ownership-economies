/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import VotingRulesOnMenu
import CompleteLoopRulePath

/-!
# General non-parametric governance, single-peaked menus, and constitutional persistence

Roadmap: `docs/roadmap/GENERAL_OWNERSHIP_THEORY.md`, Module 3 (`GeneralGovernanceAndPersistence`).

The parametric core (`CompleteLoopVoteTree`, `CoreAboveStays`, `CoreLockCost`, `CoreForesight`, `CoreLaterVotes`) proves ballot existence, class-share ordering, capital-levy wage incidence, and constitutional persistence under CRRA utilities and Cobb-Douglas production. This module lifts all four governance laws to general non-parametric form with zero CRRA or Cobb-Douglas assumptions:

1. **General Single-Peaked Institutional Menu Equilibrium (`single_peaked_unbeaten_exists`)**
   - For any finite electorate `I`, any weighted quota rule `r : VotingRule I` with `1 / 2 ≤ r.quota` and positive total weight, any finite nonempty ordered institutional menu `menu : Finset α` (`[LinearOrder α]`, covering levy size, incidence split, public-capital share, or reserve ratio), and arbitrary non-parametric indirect utilities `V : I → α → ℝ` that are single-peaked on `menu`, the constructive weighted median `m*` is unbeaten by every alternative on `menu`.

2. **Multidimensional Institutional Ballot Cycling (`multidimensional_ballot_cycling_NEGATIVE`)**
   - Dropping ordered single-peakedness to a three-package multidimensional institutional menu (for example combining levy incidence and public-infrastructure spending on one ballot) allows every policy on the menu to be strictly beaten under simple majority rule, generalizing `CoreNoSurvivor` without parametric utility formulas.

3. **Non-Parametric Class-Share Ordering and Two-Date Constitutional Irreversibility (`nonparametric_above_stays` and `nonparametric_charter_irreversibility`)**
   - Consider any dynamic productive-ownership economy (with arbitrary CES, Leontief, or multi-sector concave production and arbitrary preferences) whose household saving transitions `A_next i` preserve strict per-labour-unit ordering (`A j * ℓ i < A i * ℓ j → A_next j * ℓ i < A_next i * ℓ j` and weak ordering within classes), a property satisfied by all homothetic preferences regardless of functional form or factor elasticity of substitution.
   - If class `G` begins with strictly higher claim-to-labour ratio than `univ \ G`, then at **every** date `t` and along **any** institutional history, every `i ∈ G` holds a strictly larger share of capital than of labour (`ℓ i < x_t i`) and every `j ∉ G` holds strictly less (`x_t j < ℓ j`).
   - Consequently, when `1 / 2 ≤ ∑_{i ∈ G} ℓ i` and `2 * G.card < card I`, adopting claims-weighted voting (`majorityRule`) at date `0` leaves `G` holding strictly more than half of all claims at every later re-vote date `T` (so `univ \ G` is never decisive to undo the charter), and adopting headcount voting (`headsRule`) leaves `G` non-decisive at every `T`.

4. **General Neoclassical Capital-Levy Wage Incidence (`general_capital_levy_lowers_wages`)**
   - For **any** neoclassical production technology (including CES for every elasticity of substitution `ε > 0`, not only Cobb-Douglas) whose marginal product of capital `mpk : ℝ → ℝ` is strictly decreasing on `(0, ∞)` and whose marginal product of labour `wage : ℝ → ℝ` is strictly increasing on `(0, ∞)`, raising the steady-state capital levy rate (`τ_1 < τ_2 < 1`) at any stationary discount pin `β * ((1 - τ) * mpk K + 1 - δ) = 1` strictly reduces steady-state capital (`K_2 < K_1`) and strictly reduces gross wages (`wage K_2 < wage K_1`).
-/

namespace GeneralGovernanceAndPersistence

open Finset BigOperators
open VotingRulesOnMenu (VotingRule majorityRule)

/-! ## 1. Weighted Median Existence on General Single-Peaked Institutional Menus -/

section SinglePeaked

variable {I α : Type*} [Fintype I] [DecidableEq I] [LinearOrder α]

/-- Indirect utility `v : α → ℝ` is single-peaked on `menu` with ideal policy `p ∈ menu`. -/
def SinglePeakedOn (menu : Finset α) (v : α → ℝ) (p : α) : Prop :=
  p ∈ menu ∧
    (∀ a ∈ menu, ∀ b ∈ menu, a ≤ b → b ≤ p → v a ≤ v b) ∧
    (∀ a ∈ menu, ∀ b ∈ menu, p ≤ a → a ≤ b → v b ≤ v a)

/-- Policy `m'` beats `m` under voting rule `r` at state weights `x` and non-parametric payoffs `V`. -/
def MenuBeats (r : VotingRule I) (x : I → ℝ) (V : I → α → ℝ) (m' m : α) : Prop :=
  ∃ G : Finset I, VotingPower.Decisive (r.weights x) r.quota G ∧ ∀ i ∈ G, V i m < V i m'

/-- **General single-peaked institutional menu equilibrium existence (PROVED).**
For any weighted voting rule with quota `≥ 1 / 2` and positive total weight, every finite nonempty single-peaked policy menu admits an unbeaten policy `m* ∈ menu`. -/
theorem single_peaked_unbeaten_exists
    (r : VotingRule I) (hq : 1 / 2 ≤ r.quota)
    {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) (hW : 0 < ∑ i, r.weights x i)
    {menu : Finset α} (hmenu : menu.Nonempty)
    {V : I → α → ℝ} {peak : I → α}
    (hsp : ∀ i, SinglePeakedOn menu (V i) (peak i)) :
    ∃ mStar ∈ menu, ∀ m' ∈ menu, ¬ MenuBeats r x V m' mStar := by
  classical
  set w : I → ℝ := r.weights x
  have hw : ∀ i, 0 ≤ w i := r.weights_nonneg x hx
  set Wtot : ℝ := ∑ i, w i
  let B : Finset α :=
    menu.filter fun m => 1 / 2 * Wtot < ∑ i ∈ univ.filter (fun i => m ≤ peak i), w i
  have hB : B.Nonempty := by
    let m0 := menu.min' hmenu
    refine ⟨m0, mem_filter.2 ⟨min'_mem menu hmenu, ?_⟩⟩
    have hall : univ.filter (fun i : I => m0 ≤ peak i) = univ := by
      ext i
      simp [min'_le menu (peak i) (hsp i).1]
    rw [hall]
    show 1 / 2 * Wtot < Wtot
    linarith
  let mStar := B.max' hB
  have hmStar_B : mStar ∈ B := max'_mem B hB
  have hmStar_menu : mStar ∈ menu := (mem_filter.1 hmStar_B).1
  have hmStar_half : 1 / 2 * Wtot < ∑ i ∈ univ.filter (fun i => mStar ≤ peak i), w i :=
    (mem_filter.1 hmStar_B).2
  refine ⟨mStar, hmStar_menu, fun m' hm' ⟨G, hdec, hpref⟩ => ?_⟩
  unfold VotingPower.Decisive VotingPower.weight at hdec
  have hqW : 1 / 2 * Wtot ≤ r.quota * Wtot := mul_le_mul_of_nonneg_right hq hW.le
  have hG_half : 1 / 2 * Wtot < ∑ i ∈ G, w i := lt_of_le_of_lt hqW hdec
  rcases lt_trichotomy m' mStar with hlt | rfl | hgt
  · set H : Finset I := univ.filter (fun i => mStar ≤ peak i)
    have hdisj : Disjoint G H := by
      rw [Finset.disjoint_left]
      intro i hiG hiH
      have h1 : mStar ≤ peak i := (mem_filter.1 hiH).2
      have hle := (hsp i).2.1 m' hm' mStar hmStar_menu hlt.le h1
      exact not_lt_of_ge hle (hpref i hiG)
    have hunion : ∑ i ∈ G, w i + ∑ i ∈ H, w i ≤ Wtot := by
      rw [← sum_union hdisj]
      exact sum_le_univ_sum_of_nonneg hw
    linarith
  · have hGne : G.Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty] at hne
      subst hne
      simp at hG_half
      linarith
    obtain ⟨i, hi⟩ := hGne
    exact lt_irrefl _ (hpref i hi)
  · let U : Finset α := menu.filter (fun m => mStar < m)
    have hU : U.Nonempty := ⟨m', mem_filter.2 ⟨hm', hgt⟩⟩
    let m1 := U.min' hU
    have hm1_U : m1 ∈ U := min'_mem U hU
    have hm1_menu : m1 ∈ menu := (mem_filter.1 hm1_U).1
    have hmStar_lt_m1 : mStar < m1 := (mem_filter.1 hm1_U).2
    have hsub : G ⊆ univ.filter (fun i => m1 ≤ peak i) := by
      intro i hiG
      rw [mem_filter]
      refine ⟨mem_univ i, ?_⟩
      have hgt_p : mStar < peak i := by
        by_contra hle_p
        push Not at hle_p
        have hle := (hsp i).2.2 mStar hmStar_menu m' hm' hle_p hgt.le
        exact not_lt_of_ge hle (hpref i hiG)
      exact min'_le U (peak i) (mem_filter.2 ⟨(hsp i).1, hgt_p⟩)
    have hle_sum : ∑ i ∈ G, w i ≤ ∑ i ∈ univ.filter (fun i => m1 ≤ peak i), w i :=
      sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hw i
    have hm1_B : m1 ∈ B := mem_filter.2 ⟨hm1_menu, lt_of_lt_of_le hG_half hle_sum⟩
    have hm1_le : m1 ≤ mStar := le_max' B m1 hm1_B
    exact not_lt_of_ge hm1_le hmStar_lt_m1

end SinglePeaked

/-- **Multidimensional three-package institutional menu cycling without single-peakedness (NEGATIVE).**
With three voters under equal-weight majority rule (`quota = 1 / 2`) and three two-dimensional policy packages `Fin 3`, cyclic preferences leave no unbeaten policy on `univ`. -/
theorem multidimensional_ballot_cycling_NEGATIVE :
    let r : VotingRule (Fin 3) :=
      { weights := fun _ _ => 1
        quota := 1 / 2
        weights_nonneg := fun _ _ _ => zero_le_one }
    let V : Fin 3 → Fin 3 → ℝ
      | 0 => ![3, 2, 1]
      | 1 => ![1, 3, 2]
      | 2 => ![2, 1, 3]
    ¬ ∃ mStar ∈ (univ : Finset (Fin 3)),
        ∀ m' ∈ (univ : Finset (Fin 3)), ¬ MenuBeats r (fun _ => 1) V m' mStar := by
  intro r V
  rintro ⟨mStar, -, hunb⟩
  fin_cases mStar
  · refine hunb 2 (mem_univ 2) ⟨{1, 2}, ?_, ?_⟩
    · unfold VotingPower.Decisive VotingPower.weight; norm_num [r]
    · intro i hi; fin_cases hi <;> norm_num [V]
  · refine hunb 0 (mem_univ 0) ⟨{0, 2}, ?_, ?_⟩
    · unfold VotingPower.Decisive VotingPower.weight; norm_num [r]
    · intro i hi; fin_cases hi <;> norm_num [V]
  · refine hunb 1 (mem_univ 1) ⟨{0, 1}, ?_, ?_⟩
    · unfold VotingPower.Decisive VotingPower.weight; norm_num [r]
    · intro i hi; fin_cases hi <;> norm_num [V]

/-! ## 2. Non-Parametric Class-Share Ordering and Constitutional Irreversibility -/

section NonParametricPersistence

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Headcount voting rule with quota `1 / 2`. -/
def headsCharter (I : Type*) [Fintype I] [DecidableEq I] : VotingRule I where
  weights := fun _ _ => 1
  quota := 1 / 2
  weights_nonneg := fun _ _ _ => zero_le_one

/-- **Non-parametric dynamic class-share persistence (PROVED).**
For any sequence of non-negative claim paths `A : ℕ → I → ℝ` with positive total capital `K t = ∑ i, A t i > 0` and positive labour shares `ℓ : I → ℝ` summing to `1`, if the saving transition preserves strict cross-class and weak all-pair per-labour-unit ordering (true for all homothetic preferences under arbitrary CES, Leontief, or multi-sector concave production), then every `i ∈ G` holds strictly more than `ℓ i` of all claims at every date `t`, and every `j ∉ G` holds strictly less. -/
theorem nonparametric_above_stays
    {ℓ : I → ℝ} (hℓ_pos : ∀ i, 0 < ℓ i) (hℓ_sum : ∑ i, ℓ i = 1)
    {G : Finset I} (hG_in : G.Nonempty) (hG_out : (univ \ G).Nonempty)
    {A : ℕ → I → ℝ}
    (hA_nonneg : ∀ t i, 0 ≤ A t i)
    (hK_pos : ∀ t, 0 < ∑ i, A t i)
    (h0_strict : ∀ i ∈ G, ∀ j ∉ G, A 0 j * ℓ i < A 0 i * ℓ j)
    (h0_weak : ∀ i ∈ G, ∀ j, A 0 j * ℓ i ≤ A 0 i * ℓ j)
    (h0_out : ∀ i ∉ G, ∀ j ∉ G, A 0 j * ℓ i ≤ A 0 i * ℓ j)
    (hstep_strict : ∀ t, ∀ i ∈ G, ∀ j ∉ G,
      A t j * ℓ i < A t i * ℓ j → A (t + 1) j * ℓ i < A (t + 1) i * ℓ j)
    (hstep_weak : ∀ t i j,
      A t j * ℓ i ≤ A t i * ℓ j → A (t + 1) j * ℓ i ≤ A (t + 1) i * ℓ j)
    (t : ℕ) :
    let K := ∑ k, A t k
    let x : I → ℝ := fun i => A t i / K
    (∀ i ∈ G, ℓ i < x i) ∧ (∀ j ∉ G, x j < ℓ j) ∧ ∑ k, x k = 1 ∧ ∀ k, 0 ≤ x k := by
  have hstrict_t : ∀ n, ∀ i ∈ G, ∀ j ∉ G, A n j * ℓ i < A n i * ℓ j := by
    intro n
    induction n with
    | zero => exact h0_strict
    | succ n ih => exact fun i hi j hj => hstep_strict n i hi j hj (ih i hi j hj)
  have hweak_in : ∀ n, ∀ i ∈ G, ∀ j, A n j * ℓ i ≤ A n i * ℓ j := by
    intro n
    induction n with
    | zero => exact h0_weak
    | succ n ih => exact fun i hi j => hstep_weak n i j (ih i hi j)
  have hweak_out : ∀ n, ∀ i ∉ G, ∀ j ∉ G, A n j * ℓ i ≤ A n i * ℓ j := by
    intro n
    induction n with
    | zero => exact h0_out
    | succ n ih => exact fun i hi j hj => hstep_weak n i j (ih i hi j hj)
  intro K x
  have hKp : 0 < K := hK_pos t
  obtain ⟨g0, hg0⟩ := hG_in
  obtain ⟨o0, ho0_mem⟩ := hG_out
  have ho0 : o0 ∉ G := (mem_sdiff.1 ho0_mem).2
  refine ⟨fun i hi => ?_, fun j hj => ?_, ?_, fun k => div_nonneg (hA_nonneg t k) hKp.le⟩
  · have hsum_lt : ∑ k, A t k * ℓ i < ∑ k, A t i * ℓ k :=
      sum_lt_sum (fun k _ => hweak_in t i hi k) ⟨o0, mem_univ o0, hstrict_t t i hi o0 ho0⟩
    rw [← sum_mul, ← mul_sum, hℓ_sum, mul_one] at hsum_lt
    show ℓ i < A t i / K
    rwa [lt_div_iff₀ hKp, mul_comm]
  · have hall : ∀ k, A t j * ℓ k ≤ A t k * ℓ j := fun k => by
      by_cases hk : k ∈ G
      · exact (hstrict_t t k hk j hj).le
      · exact hweak_out t k hk j hj
    have hsum_lt : ∑ k, A t j * ℓ k < ∑ k, A t k * ℓ j :=
      sum_lt_sum (fun k _ => hall k) ⟨g0, mem_univ g0, hstrict_t t g0 hg0 j hj⟩
    rw [← sum_mul, ← mul_sum, hℓ_sum, mul_one] at hsum_lt
    show A t j / K < ℓ j
    rwa [div_lt_iff₀ hKp, mul_comm]
  · show (∑ k, A t k / K) = 1
    rw [← sum_div, div_self hKp.ne']

/-- **Non-parametric constitutional irreversibility at any future re-vote date `T` (PROVED).**
Under the non-parametric class-ordering conditions of `nonparametric_above_stays`, if `1 / 2 ≤ ∑_{i ∈ G} ℓ i` and `2 * G.card < card I`, then at every date `T`:
1. `G` holds strictly more than half of all claims, so no coalition disjoint from `G` (including `univ \ G`) is decisive under `majorityRule` to overturn a claims-weighted charter.
2. No subset of `G` is decisive under `headsCharter` to overturn a headcount charter. -/
theorem nonparametric_charter_irreversibility
    {ℓ : I → ℝ} (hℓ_pos : ∀ i, 0 < ℓ i) (hℓ_sum : ∑ i, ℓ i = 1)
    {G : Finset I} (hG_in : G.Nonempty) (hG_out : (univ \ G).Nonempty)
    (hw_work : 1 / 2 ≤ ∑ i ∈ G, ℓ i) (hm_heads : 2 * G.card < Fintype.card I)
    {A : ℕ → I → ℝ}
    (hA_nonneg : ∀ t i, 0 ≤ A t i)
    (hK_pos : ∀ t, 0 < ∑ i, A t i)
    (h0_strict : ∀ i ∈ G, ∀ j ∉ G, A 0 j * ℓ i < A 0 i * ℓ j)
    (h0_weak : ∀ i ∈ G, ∀ j, A 0 j * ℓ i ≤ A 0 i * ℓ j)
    (h0_out : ∀ i ∉ G, ∀ j ∉ G, A 0 j * ℓ i ≤ A 0 i * ℓ j)
    (hstep_strict : ∀ t, ∀ i ∈ G, ∀ j ∉ G,
      A t j * ℓ i < A t i * ℓ j → A (t + 1) j * ℓ i < A (t + 1) i * ℓ j)
    (hstep_weak : ∀ t i j,
      A t j * ℓ i ≤ A t i * ℓ j → A (t + 1) j * ℓ i ≤ A (t + 1) i * ℓ j)
    (T : ℕ) :
    let x : I → ℝ := fun i => A T i / ∑ k, A T k
    1 / 2 < ∑ i ∈ G, x i ∧
      (∀ H : Finset I, Disjoint H G →
        ¬ VotingPower.Decisive ((majorityRule (I := I)).weights x) (majorityRule (I := I)).quota H) ∧
      ∀ H : Finset I, H ⊆ G →
        ¬ VotingPower.Decisive ((headsCharter I).weights x) (headsCharter I).quota H := by
  obtain ⟨habove, -, hx_sum, hx_nn⟩ :=
    nonparametric_above_stays hℓ_pos hℓ_sum hG_in hG_out hA_nonneg hK_pos
      h0_strict h0_weak h0_out hstep_strict hstep_weak T
  set x : I → ℝ := fun i => A T i / ∑ k, A T k
  have hmaj : 1 / 2 < ∑ i ∈ G, x i := hw_work.trans_lt (sum_lt_sum_of_nonempty hG_in habove)
  have hdecG : VotingPower.Decisive ((majorityRule (I := I)).weights x) (majorityRule (I := I)).quota G := by
    show 1 / 2 * ∑ i, x i < ∑ i ∈ G, x i
    rw [hx_sum]; linarith
  have hdecOut : VotingPower.Decisive ((headsCharter I).weights x) (headsCharter I).quota (univ \ G) := by
    show 1 / 2 * ∑ _i : I, (1 : ℝ) < ∑ _i ∈ univ \ G, (1 : ℝ)
    rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one, card_univ,
      card_sdiff_of_subset (subset_univ G), card_univ, Nat.cast_sub (card_le_univ G)]
    have : 2 * (G.card : ℝ) < Fintype.card I := by exact_mod_cast hm_heads
    linarith
  refine ⟨hmaj, fun H hdisj hdecH => ?_, fun H hsub hdecH => ?_⟩
  · exact VotingPower.quota_proper (fun i => (majorityRule (I := I)).weights_nonneg x hx_nn i)
      (le_rfl : (1 / 2 : ℝ) ≤ (majorityRule (I := I)).quota) hdisj ⟨hdecH, hdecG⟩
  · exact VotingPower.quota_proper (fun _ => zero_le_one)
      (le_rfl : (1 / 2 : ℝ) ≤ (headsCharter I).quota)
      (disjoint_sdiff_self_right.mono_left hsub) ⟨hdecH, hdecOut⟩

end NonParametricPersistence

/-! ## 3. General Neoclassical Capital-Levy Wage Incidence -/

section NeoclassicalIncidence

/-- **General non-Cobb-Douglas capital-levy steady-state wage incidence (PROVED).**
For any neoclassical production technology (including CES with arbitrary elasticity of substitution) where marginal product of capital `mpk` is strictly decreasing on `(0, ∞)` and gross wage `wage` is strictly increasing in capital on `(0, ∞)`, raising the steady-state capital tax share (`τ1 < τ2 < 1`) at any stationary discount condition `(1 - τ) * mpk K = r_star > 0` strictly reduces steady-state capital (`K2 < K1`) and strictly reduces gross wages (`wage K2 < wage K1`). -/
theorem general_capital_levy_lowers_wages
    {mpk wage : ℝ → ℝ}
    (hmpk_anti : StrictAntiOn mpk (Set.Ioi 0))
    (hwage_mono : StrictMonoOn wage (Set.Ioi 0))
    {r_star τ1 τ2 K1 K2 : ℝ}
    (hr : 0 < r_star)
    (hτ12 : τ1 < τ2) (hτ2 : τ2 < 1)
    (hK1 : 0 < K1) (hK2 : 0 < K2)
    (hpin1 : (1 - τ1) * mpk K1 = r_star)
    (hpin2 : (1 - τ2) * mpk K2 = r_star) :
    K2 < K1 ∧ wage K2 < wage K1 := by
  have h1m2 : 0 < 1 - τ2 := by linarith
  have h1m1 : 0 < 1 - τ1 := by linarith
  have hmpk1_pos : 0 < mpk K1 := by
    by_contra hnp
    push Not at hnp
    nlinarith
  have hmpk_lt : mpk K1 < mpk K2 := by
    have heq : (1 - τ2) * mpk K2 = (1 - τ1) * mpk K1 := hpin2.trans hpin1.symm
    have hdiff : (1 - τ2) * (mpk K2 - mpk K1) = (τ2 - τ1) * mpk K1 := by linarith
    have hpos : 0 < (τ2 - τ1) * mpk K1 := mul_pos (sub_pos.2 hτ12) hmpk1_pos
    nlinarith
  have hK_lt : K2 < K1 := by
    by_contra hge
    push Not at hge
    rcases hge.eq_or_lt with rfl | hlt
    · exact lt_irrefl _ hmpk_lt
    · exact not_le_of_gt hmpk_lt (hmpk_anti hK1 hK2 hlt).le
  exact ⟨hK_lt, hwage_mono hK2 hK1 hK_lt⟩

/-- **Concrete CES / non-Cobb-Douglas governance witness (PROVED).**
Applies `single_peaked_unbeaten_exists` and `general_capital_levy_lowers_wages` by name to an affine-reciprocal marginal-product schedule `mpk K = 1 / K + 1 / 10` and `wage K = K / 5` (neither is Cobb-Douglas), with three voters choosing from a five-point levy menu. -/
theorem witness_general_governance :
    (∃ mStar ∈ ({0, 1, 2, 3, 4} : Finset ℕ),
      ∀ m' ∈ ({0, 1, 2, 3, 4} : Finset ℕ),
        ¬ MenuBeats (headsCharter (Fin 3)) (fun _ => 1)
            (fun i m => -(((m : ℝ) - (i.val : ℝ)) ^ 2)) m' mStar) ∧
    ∃ K1 K2 : ℝ, 0 < K1 ∧ 0 < K2 ∧
      (1 - (0 : ℝ)) * (1 / K1 + 1 / 10) = 11 / 10 ∧
      (1 - (1 / 2 : ℝ)) * (1 / K2 + 1 / 10) = 11 / 10 ∧
      K2 < K1 ∧ (K2 / 5 < K1 / 5) := by
  constructor
  · have hsp : ∀ i : Fin 3,
        SinglePeakedOn ({0, 1, 2, 3, 4} : Finset ℕ)
          (fun m => -(((m : ℝ) - (i.val : ℝ)) ^ 2)) i.val := by
      intro i
      refine ⟨?_, ?_, ?_⟩
      · fin_cases i <;> decide
      · intro a _ b _ hab hbi
        have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
        have hbiR : (b : ℝ) ≤ i.val := by exact_mod_cast hbi
        nlinarith
      · intro a _ b _ hai hab
        have haiR : (i.val : ℝ) ≤ a := by exact_mod_cast hai
        have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
        nlinarith
    exact single_peaked_unbeaten_exists (headsCharter (Fin 3)) le_rfl
      (fun _ => zero_le_one) (by norm_num [headsCharter]) (by simp) hsp
  · have hanti : StrictAntiOn (fun K : ℝ => 1 / K + 1 / 10) (Set.Ioi 0) := by
      intro x hx y _ hxy
      have hxp : 0 < x := hx
      have : 1 / y < 1 / x := one_div_lt_one_div_of_lt hxp hxy
      linarith
    have hmono : StrictMonoOn (fun K : ℝ => K / 5) (Set.Ioi 0) := by
      intro x _ y _ hxy
      linarith
    have hinc := general_capital_levy_lowers_wages hanti hmono
      (r_star := 11 / 10) (τ1 := 0) (τ2 := 1 / 2) (K1 := 1) (K2 := 10 / 21)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    exact ⟨1, 10 / 21, by norm_num, by norm_num, by norm_num, by norm_num, hinc.1, hinc.2⟩

end NeoclassicalIncidence

end GeneralGovernanceAndPersistence

#print axioms GeneralGovernanceAndPersistence.SinglePeakedOn
#print axioms GeneralGovernanceAndPersistence.MenuBeats
#print axioms GeneralGovernanceAndPersistence.single_peaked_unbeaten_exists
#print axioms GeneralGovernanceAndPersistence.multidimensional_ballot_cycling_NEGATIVE
#print axioms GeneralGovernanceAndPersistence.headsCharter
#print axioms GeneralGovernanceAndPersistence.nonparametric_above_stays
#print axioms GeneralGovernanceAndPersistence.nonparametric_charter_irreversibility
#print axioms GeneralGovernanceAndPersistence.general_capital_levy_lowers_wages
#print axioms GeneralGovernanceAndPersistence.witness_general_governance
