/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopTreeEconomy
import CompleteLoopComputeRent


/-!
# Production on the event tree, with the capital range derived

`CompleteLoopTree.tree_equilibrium` gives an equilibrium in which no
household borrows, but its conditions (`THyp`) ask for bounded returns and
for income above zero on all of `[0, M]`. No economy with ordinary
production meets them near zero capital. This file proves existence for the
production economy `CompleteLoopTreeEconomy.prodTree` with no capital range
assumed, on every finite tree. Compute rent goes to the owners of capital.

## The argument

- **A band.** `clampE` reads returns and incomes at capital held between a
  floor at each node and one top level `M`. That economy meets `THyp`
  (`clamp_hyp`), so it has an equilibrium. If the equilibrium stays in the
  band it is one of the true economy (`treeEq_of_clamp`).
- **The first-order inequality** (`euler_ge`). At a node where a household
  carries out less than its limit, marginal utility there is at least the
  discounted expected marginal value of one more claim. It holds for a
  household at zero claims too. Since every child of a node has the same
  capital and so the same return, some child has consumption at least
  `(β R)^{1/σ}` times that at the node (`child_growth`). The chances drop out.
- **Lower edge at an open node.** If capital carried out were below its
  floor, the return there would be so high that every household would
  consume next to nothing now. Then goods left over would exceed the floor.
- **Lower edge at any other node.** Some household would carry out less than
  its undepreciated claims while consuming less than its own net wage. That
  breaks its budget. Here every household needs some labour.
- **Upper edge.** Goods alone keep capital below `M` when
  `Y(M) + (1-δ) M ≤ M`. Rent is at most compute's share of output.
- **The step down the tree** (`band_step`) carries the band from a node to
  its children, so the band is never left.

## Results

- `tree_edges_exist` (**PROVED**): technology and patience give `m` and `M`.
- `tree_range` (**PROVED**): existence for any profile of floors that meets
  `NodeFloor`. The levy is in goods, may differ by node and may move with
  capital. It must be at most the share `lbar` of output between the
  node's floor and `M`, so a fixed amount of goods fits if it is small enough at the
  floor.
- `tree_from_primitives` (**PROVED**): one `m` and one `M` serve every finite
  tree, whatever its length, chances, levies and closures. Capital at a node
  is at least `m (1-δ)^r`, with `r` the run of closures before it (`lowK`).
  An open node takes one closure off the run.
- `tree_from_plain` (**PROVED**): the same for rationed output with the
  core's compute rent, where the behaviour of output per unit of capital is
  a theorem.

In each, `TreeSolved` gives consumption above a positive level at every
node, and plans that are best for true CRRA utility among feasible plans with
positive consumption. The flattened utility is only a device of the proof.

The witness at yearly numbers and the NEGATIVEs are in
`CompleteLoopTreeRangeWitness`.

## Assumptions and gaps

- The tree is finite, so there is a last date, at which everything is
  consumed. `m` and `M` do not depend on its length. The level `d` below
  which no plan consumes does.
- Curvature is above one for every household. Curvature below one and log
  are not covered.
- Every household has some labour, `ℓ_j > 0`. A pure owner is not covered.
- Depreciation is strictly between zero and one.
- In `prodTree` the limit at a closed node is on each household, so it also
  stops one household selling old claims to another there.
- `m` and `M` are proved to exist and are not computed. Uniqueness is not
  claimed.
- The single chain (`CompleteLoopOneChain`, `CompleteLoopCapitalRange`) still
  pays compute rent to nobody.
-/

namespace CompleteLoopTreeRange

open Finset Filter Topology
open DatedJointExistence CompleteLoopProduction CompleteLoopOneChain CompleteLoopCapitalRange
  CompleteLoopTree CompleteLoopTreeEconomy CrraGeneralSigma

/-! ## CRRA utility, flattened below a floor -/

/-- CRRA utility, constant below `d`. -/
noncomputable def flat (σ d c : ℝ) : ℝ := crraUtility σ (max c d)

section Utility

variable {σ : ℝ}

theorem crra_mono (hσ : 0 < σ) (h1 : σ ≠ 1) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    crraUtility σ x ≤ crraUtility σ y := by
  have hy := lt_of_lt_of_le hx hxy
  obtain ⟨h0, h⟩ := crra_supergradient_general hσ h1 hy
  have := h x hx
  nlinarith

theorem crra_cont : ContinuousOn (crraUtility σ) (Set.Ioi 0) := by
  unfold crraUtility
  exact ((continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt hx)).sub
    continuousOn_const).div_const _

theorem crra_deriv (h1 : σ ≠ 1) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (crraUtility σ) (x ^ (-σ)) x := by
  unfold crraUtility
  have h := ((Real.hasDerivAt_rpow_const (p := 1 - σ) (Or.inl hx.ne')).sub_const 1).div_const
    (1 - σ)
  have hne : (1 - σ) ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  convert h using 1
  rw [mul_div_cancel_left₀ _ hne, show 1 - σ - 1 = -σ by ring]

theorem crra_sconc (hσ : 0 < σ) (h1 : σ ≠ 1) :
    StrictConcaveOn ℝ (Set.Ioi 0) (crraUtility σ) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi 0) crra_cont ?_
  rw [interior_Ioi]
  intro x hx y hy hxy
  rw [(crra_deriv h1 hx).deriv, (crra_deriv h1 hy).deriv]
  exact Real.rpow_lt_rpow_of_neg hx hxy (by linarith)

theorem flat_eq {d c : ℝ} (hc : d ≤ c) : flat σ d c = crraUtility σ c := by
  unfold flat; rw [max_eq_left hc]

theorem flat_cont {d : ℝ} (hd : 0 < d) : Continuous (flat σ d) :=
  crra_cont.comp_continuous (continuous_id.max continuous_const)
    fun c => lt_of_lt_of_le hd (le_max_right c d)

theorem flat_mono (hσ : 0 < σ) (h1 : σ ≠ 1) {d : ℝ} (hd : 0 < d) : Monotone (flat σ d) :=
  fun _ _ h => crra_mono hσ h1 (lt_of_lt_of_le hd (le_max_right _ _)) (max_le_max h le_rfl)

theorem crra_le_flat (hσ : 0 < σ) (h1 : σ ≠ 1) (d : ℝ) {c : ℝ} (hc : 0 < c) :
    crraUtility σ c ≤ flat σ d c := crra_mono hσ h1 hc (le_max_left _ _)

theorem flat_sconc (hσ : 0 < σ) (h1 : σ ≠ 1) {d : ℝ} (hd : 0 < d) :
    StrictConcaveOn ℝ (Set.Ici d) (flat σ d) := by
  have h := (crra_sconc hσ h1).subset (fun _ hx => lt_of_lt_of_le hd hx) (convex_Ici d)
  refine ⟨h.1, fun x hx y hy hxy a b ha hb hab => ?_⟩
  rw [flat_eq hx, flat_eq hy, flat_eq (h.1 hx hy ha.le hb.le hab)]
  exact h.2 hx hy hxy ha hb hab

theorem flat_le (hσ : 1 < σ) {d : ℝ} (hd : 0 < d) (c : ℝ) : flat σ d c ≤ 1 / (σ - 1) := by
  have hm : 0 < max c d := lt_of_lt_of_le hd (le_max_right _ _)
  have := Real.rpow_pos_of_pos hm (1 - σ)
  unfold flat crraUtility
  rw [← neg_div_neg_eq, neg_sub, neg_sub]
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

/-- Utility falls without bound as consumption goes to zero, when curvature is above one. -/
theorem crra_bot (hσ : 1 < σ) : Tendsto (crraUtility σ) (𝓝[>] 0) atBot := by
  unfold crraUtility
  exact (tendsto_atTop_add_const_right _ (-1) (tendsto_rpow_neg_nhdsGT_zero
    (by linarith : 1 - σ < 0))).atTop_div_const_of_neg (by linarith)

/-- Loss from cutting consumption by `ε`, under flattened utility. -/
theorem flat_loss (hσ : 0 < σ) (h1 : σ ≠ 1) {d c ε : ℝ} (hc : d ≤ c) (hc0 : 0 < c)
    (h : 0 < c - ε) : flat σ d c - (c - ε) ^ (-σ) * ε ≤ flat σ d (c - ε) := by
  have h2 := (crra_supergradient_general hσ h1 h).2 c hc0
  have h3 := crra_le_flat hσ h1 d h
  rw [flat_eq hc]
  nlinarith

/-- Gain from raising consumption by `e`. -/
theorem flat_gain (hσ : 0 < σ) (h1 : σ ≠ 1) {d c e : ℝ} (hd : 0 < d) (hc : d ≤ c) (he : 0 ≤ e) :
    flat σ d c + (c + e) ^ (-σ) * e ≤ flat σ d (c + e) := by
  have hc0 := lt_of_lt_of_le hd hc
  have h2 := (crra_supergradient_general hσ h1 (show 0 < c + e by linarith)).2 c hc0
  rw [flat_eq hc, flat_eq (by linarith)]
  nlinarith

end Utility

/-! ## The first-order inequality at a node where the household could save more -/

section Euler

variable {Nd I : Type*} [DecidableEq Nd] {T : TreeEcon Nd I} {S : Nd → ℝ} {j : I} {a : Nd → ℝ}

/-- Carry `ε` more claims out of node `n`. -/
def bump (a : Nd → ℝ) (n : Nd) (ε : ℝ) : Nd → ℝ := fun m => if m = n then a m + ε else a m

theorem ain_bump (n : Nd) (ε : ℝ) (k : Nd) :
    ain T j (bump a n ε) k = ain T j a k + if T.tr.par k = some n then ε else 0 := by
  unfold ain bump
  rcases T.tr.par k with _ | m
  · simp
  · simp only [Option.some.injEq]; split_ifs <;> simp

theorem VA_bump (n : Nd) (ε : ℝ) (k : Nd) : VA T S j (bump a n ε) k
    = VA T S j a k + if T.tr.par k = some n then T.R k (Kof T S k) * ε else 0 := by
  unfold VA Vof
  rw [ain_bump]
  split_ifs <;> ring

omit [DecidableEq Nd] in
theorem par_ne (n : Nd) : T.tr.par n ≠ some n := fun h => by
  have := T.tr.rank_par n n h; omega

theorem cns_bump_self (n : Nd) (ε : ℝ) :
    cnsA T S j (bump a n ε) n = cnsA T S j a n - ε := by
  unfold cnsA
  rw [VA_bump, ite_eq_right (par_ne n)]
  simp only [bump, ite_true]; ring

theorem cns_bump_child {n k : Nd} (ε : ℝ) (hk : T.tr.par k = some n) :
    cnsA T S j (bump a n ε) k = cnsA T S j a k + T.R k (Kof T S k) * ε := by
  have hne : k ≠ n := fun h => par_ne n (h ▸ hk)
  unfold cnsA
  rw [VA_bump, ite_eq_left hk]
  simp only [bump, hne, ite_false]; ring

theorem cns_bump_other {n k : Nd} (ε : ℝ) (h1 : k ≠ n) (h2 : T.tr.par k ≠ some n) :
    cnsA T S j (bump a n ε) k = cnsA T S j a k := by
  unfold cnsA
  rw [VA_bump, ite_eq_right h2]
  simp only [bump, h1, ite_false]; ring

theorem feas_bump (hκ0 : ∀ n, 0 ≤ T.κ n) (hκ1 : ∀ n, T.κ n ≤ 1) (hdep : T.dep ≤ 1)
    (hR : ∀ k, 0 ≤ T.R k (Kof T S k)) (ha : Feasible T S j a) {n : Nd} {ε : ℝ} (hε : 0 ≤ ε)
    (hn : a n + ε ≤ capA T S j a n) : Feasible T S j (bump a n ε) := fun k => by
  have hcap : capA T S j a k ≤ capA T S j (bump a n ε) k := by
    unfold capA capOf
    have hx : ain T j a k ≤ ain T j (bump a n ε) k := by
      rw [ain_bump]; split_ifs <;> linarith
    have hV : Vof T S j k (ain T j a k) ≤ Vof T S j k (ain T j (bump a n ε) k) := by
      unfold Vof; linarith [mul_le_mul_of_nonneg_left hx (hR k)]
    refine min_le_min (add_le_add (mul_le_mul_of_nonneg_left hV (hκ0 k))
      (mul_le_mul_of_nonneg_left hx (mul_nonneg (by linarith [hκ1 k]) (by linarith)))) hV
  by_cases h : k = n
  · subst h
    have e : bump a k ε k = a k + ε := by simp [bump]
    rw [e]
    exact ⟨by linarith [(ha k).1], le_trans hn hcap⟩
  · have e : bump a n ε k = a k := by simp [bump, h]
    rw [e]
    exact ⟨(ha k).1, le_trans (ha k).2 hcap⟩

/-- **The first-order inequality (PROVED).** Under a best plan, at a node
where the household carries out less than its limit, marginal utility there
is at least the discounted expected marginal value of one more claim. This
holds for a household at zero claims too. -/
theorem euler_ge [Fintype Nd] {σ d : ℝ} (hσ : 0 < σ) (h1 : σ ≠ 1) (hd : 0 < d)
    (hu : T.u j = flat σ d) (hπ : ∀ k, 0 < T.π j k) (hκ0 : ∀ n, 0 ≤ T.κ n)
    (hκ1 : ∀ n, T.κ n ≤ 1) (hdep : T.dep ≤ 1) (hR : ∀ k, 0 ≤ T.R k (Kof T S k))
    (ha : Feasible T S j a) (hbest : ∀ b, Feasible T S j b → valA T S j b ≤ valA T S j a)
    (hc : ∀ k, d ≤ cnsA T S j a k) {n : Nd} (hlt : a n < capA T S j a n) :
    ∑ k ∈ univ.filter (fun k => T.tr.par k = some n),
        T.π j k * (cnsA T S j a k ^ (-σ) * T.R k (Kof T S k))
      ≤ T.π j n * cnsA T S j a n ^ (-σ) := by
  have hc0 : ∀ k, 0 < cnsA T S j a k := fun k => lt_of_lt_of_le hd (hc k)
  -- the inequality for each small step
  have key : ∀ ε, 0 < ε → ε < cnsA T S j a n → ε ≤ capA T S j a n - a n →
      ∑ k ∈ univ.filter (fun k => T.tr.par k = some n),
        T.π j k * ((cnsA T S j a k + T.R k (Kof T S k) * ε) ^ (-σ) * T.R k (Kof T S k))
      ≤ T.π j n * (cnsA T S j a n - ε) ^ (-σ) := by
    intro ε hε h2 h3
    have hv := hbest _ (feas_bump hκ0 hκ1 hdep hR ha hε.le (by linarith : a n + ε ≤ _))
    have hpt : ∀ k, T.π j k * T.u j (cnsA T S j a k)
        + ((if T.tr.par k = some n then
            T.π j k * ((cnsA T S j a k + T.R k (Kof T S k) * ε) ^ (-σ) * T.R k (Kof T S k)) * ε
            else 0)
          - if k = n then T.π j n * (cnsA T S j a n - ε) ^ (-σ) * ε else 0)
        ≤ T.π j k * T.u j (cnsA T S j (bump a n ε) k) := by
      intro k
      rw [hu]
      by_cases hk : k = n
      · subst hk
        rw [ite_eq_right (par_ne k), ite_eq_left rfl, cns_bump_self]
        have := mul_le_mul_of_nonneg_left
          (flat_loss hσ h1 (hc k) (hc0 k) (by linarith : 0 < cnsA T S j a k - ε)) (hπ k).le
        linarith
      · rw [ite_eq_right hk]
        by_cases hp : T.tr.par k = some n
        · rw [ite_eq_left hp, cns_bump_child ε hp]
          have := mul_le_mul_of_nonneg_left
            (flat_gain hσ h1 hd (hc k) (mul_nonneg (hR k) hε.le)) (hπ k).le
          linarith
        · rw [ite_eq_right hp, cns_bump_other ε hk hp]; linarith
    have hs := sum_le_sum fun k (_ : k ∈ univ) => hpt k
    rw [sum_add_distrib, sum_sub_distrib, sum_ite_eq' univ n, ← sum_filter, ← sum_mul] at hs
    simp only [mem_univ, ite_true] at hs
    unfold valA at hv
    have h4 := le_trans hs hv
    refine le_of_mul_le_mul_right ?_ hε
    linarith
  -- the limit
  have hL : Tendsto (fun ε : ℝ => ∑ k ∈ univ.filter (fun k => T.tr.par k = some n),
        T.π j k * ((cnsA T S j a k + T.R k (Kof T S k) * ε) ^ (-σ) * T.R k (Kof T S k)))
      (𝓝[>] 0) (𝓝 (∑ k ∈ univ.filter (fun k => T.tr.par k = some n),
        T.π j k * (cnsA T S j a k ^ (-σ) * T.R k (Kof T S k)))) := by
    refine tendsto_finsetSum _ fun k _ => Tendsto.const_mul _ (Tendsto.mul_const _ ?_)
    have h : Tendsto (fun ε : ℝ => cnsA T S j a k + T.R k (Kof T S k) * ε) (𝓝[>] 0)
        (𝓝 (cnsA T S j a k)) := by
      have : Continuous fun ε : ℝ => cnsA T S j a k + T.R k (Kof T S k) * ε := by fun_prop
      have := this.tendsto 0
      rw [mul_zero, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact h.rpow_const (Or.inl (hc0 k).ne')
  have hRt : Tendsto (fun ε : ℝ => T.π j n * (cnsA T S j a n - ε) ^ (-σ)) (𝓝[>] 0)
      (𝓝 (T.π j n * cnsA T S j a n ^ (-σ))) := by
    refine Tendsto.const_mul _ (Tendsto.rpow_const ?_ (Or.inl (hc0 n).ne'))
    have : Continuous fun ε : ℝ => cnsA T S j a n - ε := by fun_prop
    have := this.tendsto 0
    rw [sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto hL hRt ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (hc0 n)),
    nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hlt))] with ε h2 h3 h4
  exact key ε h2 h3 (le_of_lt h4)

/-- **Consumption growth at one child.** When every child has the same
return `R`, some child has consumption at least `(β R)^{1/σ}` times
consumption at the node. -/
theorem child_growth [Fintype Nd] {σ β R : ℝ} {p c : Nd → ℝ} {tr : CompleteLoopTree.Tree Nd}
    (hσ : 0 < σ) (hβ : 0 < β) (hR : 0 < R) (hp : ∀ n, 0 < p n) (hc : ∀ n, 0 < c n) {n : Nd}
    (hch : ∃ k, tr.par k = some n)
    (hsum : ∑ k ∈ univ.filter (fun k => tr.par k = some n), p k = p n)
    (h : ∑ k ∈ univ.filter (fun k => tr.par k = some n),
        β ^ tr.rank k * p k * (c k ^ (-σ) * R) ≤ β ^ tr.rank n * p n * c n ^ (-σ)) :
    ∃ k, tr.par k = some n ∧ (β * R) ^ (1 / σ) * c n ≤ c k := by
  by_contra hne
  push Not at hne
  have hbR : 0 < β * R := mul_pos hβ hR
  have h2 : ∀ k ∈ univ.filter (fun k => tr.par k = some n),
      β ^ tr.rank n * p k * c n ^ (-σ) < β ^ tr.rank k * p k * (c k ^ (-σ) * R) := by
    intro k hk
    have hk' := (mem_filter.mp hk).2
    have h3 := Real.rpow_lt_rpow_of_neg (hc k) (hne k hk') (by linarith : -σ < 0)
    rw [Real.mul_rpow (Real.rpow_nonneg hbR.le _) (hc n).le, ← Real.rpow_mul hbR.le,
      show 1 / σ * -σ = -1 by field_simp, Real.rpow_neg_one] at h3
    have h4 : c n ^ (-σ) < β * (c k ^ (-σ) * R) := by
      rw [inv_mul_lt_iff₀ hbR] at h3; linarith
    rw [tr.rank_par k n hk', pow_succ]
    have := mul_lt_mul_of_pos_left h4 (mul_pos (pow_pos hβ (tr.rank n)) (hp k))
    linarith
  obtain ⟨k0, hk0⟩ := hch
  have h3 := sum_lt_sum_of_nonempty ⟨k0, mem_filter.mpr ⟨mem_univ _, hk0⟩⟩ h2
  have e : ∑ k ∈ univ.filter (fun k => tr.par k = some n), β ^ tr.rank n * p k * c n ^ (-σ)
      = β ^ tr.rank n * p n * c n ^ (-σ) := by
    rw [← sum_mul, ← mul_sum, hsum]
  rw [e] at h3
  linarith

end Euler

/-! ## The edges for a tree -/

section Edges

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]

/-- All output and undepreciated capital: more than households can ever
receive, whatever part of compute's share is rent. -/
noncomputable def fY (E : Econ I κ J) (K : ℝ) : ℝ := E.Y K + (1 - E.P.δ) * K

/-- **Rent paid to claims**: never negative, at most compute's share of
output, and continuous in capital. -/
structure RentHyp (E : Econ I κ J) (rn : ℝ → ℝ) : Prop where
  nonneg : ∀ {K}, 0 < K → 0 ≤ rn K
  le : ∀ {K}, 0 < K → rn K ≤ E.P.γ * E.Y K
  cont : ContinuousOn rn (Set.Ioi 0)

/-- The most household `j` would consume at a node whose children hold
capital `k`: all resources at `k`, discounted by the growth the return at
`k` asks for. -/
noncomputable def gj (E : Econ I κ J) (j : I) (k : ℝ) : ℝ :=
  fY E k / (E.P.β j * Rk E k) ^ (1 / E.σ j)

/-- **The edges for a tree**, conditions on technology and patience alone.
Nothing here mentions the tree, its length or its chances. -/
structure TEdges (E : Econ I κ J) (lbar m M : ℝ) : Prop where
  m_pos : 0 < m
  m_le : m ≤ E.P.K0
  le_M : E.P.K0 ≤ M
  /-- goods alone cannot push capital above `M` -/
  top : fY E M ≤ M
  /-- at low capital, goods left after wanted consumption make capital grow -/
  drift : ∀ k, 0 < k → k ≤ m → k + ∑ j, gj E j k ≤ flo E lbar ((1 - E.P.δ) * k)
  /-- at low capital, wanted consumption is below each household's net wage -/
  hold : ∀ j k, 0 < k → k ≤ m → gj E j k ≤ E.ℓ j * ((1 - E.P.α - E.P.γ - lbar) * E.Y k)

/-- A finite family of positive numbers has a positive lower bound. -/
theorem exists_pos_le {X : Type*} [Finite X] (f : X → ℝ) (h : ∀ x, 0 < f x) :
    ∃ e, 0 < e ∧ ∀ x, e ≤ f x := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨1, one_pos, fun x => (hX.false x).elim⟩
  · obtain ⟨x0, hx0⟩ := Finite.exists_min f
    exact ⟨f x0, h x0, hx0⟩

/-- **The edges for a tree exist (PROVED)**, when output per unit of capital is
unbounded near zero capital and vanishes at large capital, depreciation is
strictly between zero and one, and every household has some labour. -/
theorem tree_edges_exist [Nonempty I] {E : Econ I κ J} {lbar : ℝ} (p : Prim E lbar)
    (hδ : 0 < E.P.δ) (hδ1 : E.P.δ < 1) (hℓ : ∀ j, 0 < E.ℓ j)
    (h0 : Tendsto (fun K => E.Y K / K) (𝓝[>] 0) atTop)
    (hinf : Tendsto (fun K => E.Y K / K) atTop (𝓝 0)) :
    ∃ m M, TEdges E lbar m M := by
  obtain ⟨M, hM0, hMY⟩ : ∃ M, E.P.K0 ≤ M ∧ E.Y M / M < E.P.δ :=
    ((eventually_ge_atTop E.P.K0).and (hinf.eventually_lt_const hδ)).exists
  have htop : fY E M ≤ M := by
    rw [div_lt_iff₀ (lt_of_lt_of_le p.reg.K0_pos hM0)] at hMY
    unfold fY
    linarith
  have hα := p.reg.α_pos
  have hl := p.lbar_nonneg
  have hlv := p.levy
  have hw : 0 < 1 - E.P.α - E.P.γ - lbar := by linarith
  have hD : 0 < (1 - E.P.γ - lbar) * (1 - E.P.δ) := mul_pos (by linarith) (by linarith)
  have hret0 : Tendsto (Rk E) (𝓝[>] 0) atTop := by
    refine (tendsto_atTop_add_const_right _ (1 - E.P.δ) (h0.const_mul_atTop hα)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with K hK
    exact (Prim.ret_eq hK).symm
  obtain ⟨c, hc, hcℓ⟩ := exists_pos_le (fun j => E.ℓ j * (1 - E.P.α - E.P.γ - lbar))
    fun j => mul_pos (hℓ j) hw
  have hN : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  set B := max (2 / c) (4 * Fintype.card I / ((1 - E.P.γ - lbar) * (1 - E.P.δ))) with hB
  have hB0 : 0 < B := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hB1 : 2 / B ≤ c := by
    rw [div_le_iff₀ hB0]
    have := (div_le_iff₀ hc).mp (le_max_left (2 / c)
      (4 * Fintype.card I / ((1 - E.P.γ - lbar) * (1 - E.P.δ))))
    linarith
  have hB2 : Fintype.card I * (2 / B) ≤ (1 - E.P.γ - lbar) * (1 - E.P.δ) / 2 := by
    rw [mul_div_assoc', div_le_iff₀ hB0]
    have := (div_le_iff₀ hD).mp (le_max_right (2 / c)
      (4 * Fintype.card I / ((1 - E.P.γ - lbar) * (1 - E.P.δ))))
    linarith
  have hpow : ∀ j, ∀ᶠ K in 𝓝[>] (0 : ℝ), B ≤ (E.P.β j * Rk E K) ^ (1 / E.σ j) := fun j =>
    ((tendsto_rpow_atTop (one_div_pos.mpr (p.σ_pos j))).comp
      (hret0.const_mul_atTop (p.reg.β_pos j))).eventually_ge_atTop _
  obtain ⟨m, hm0, hmK, hmY, hmp⟩ : ∃ m, 0 < m ∧ m ≤ E.P.K0 ∧
      max 1 (2 / ((1 - E.P.γ - lbar) * (1 - E.P.δ))) ≤ E.Y m / m ∧
      ∀ j, B ≤ (E.P.β j * Rk E m) ^ (1 / E.σ j) :=
    ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
      (((eventually_le_nhds p.reg.K0_pos).filter_mono nhdsWithin_le_nhds).and
        ((h0.eventually_ge_atTop _).and (eventually_all.mpr hpow)))).exists
  have hg : ∀ j k, 0 < k → k ≤ m → gj E j k ≤ 2 / B * E.Y k := by
    intro j k hk hkm
    have hYk := p.Y_pos hk
    have h1 : 1 ≤ E.Y k / k := le_trans (le_trans (le_max_left _ _) hmY) (p.Y_anti hk hkm)
    rw [le_div_iff₀ hk, one_mul] at h1
    have h2 : fY E k ≤ 2 * E.Y k := by
      unfold fY
      nlinarith
    have h3 : B ≤ (E.P.β j * Rk E k) ^ (1 / E.σ j) :=
      le_trans (hmp j) (Real.rpow_le_rpow
        (mul_pos (p.reg.β_pos j) (p.ret_pos hm0)).le
        (mul_le_mul_of_nonneg_left (p.ret_anti hk hkm) (p.reg.β_pos j).le)
        (one_div_pos.mpr (p.σ_pos j)).le)
    calc gj E j k ≤ 2 * E.Y k / B := div_le_div₀ (by linarith) h2 hB0 h3
      _ = 2 / B * E.Y k := by ring
  refine ⟨m, M, hm0, hmK, hM0, htop, fun k hk hkm => ?_, fun j k hk hkm => ?_⟩
  · have hYk := p.Y_pos hk
    have hk' : 0 < (1 - E.P.δ) * k := mul_pos (by linarith) hk
    have h1 : 2 / ((1 - E.P.γ - lbar) * (1 - E.P.δ)) ≤ E.Y k / k :=
      le_trans (le_trans (le_max_right _ _) hmY) (p.Y_anti hk hkm)
    rw [div_le_div_iff₀ hD hk] at h1
    have h2 : (1 - E.P.δ) * E.Y k ≤ E.Y ((1 - E.P.δ) * k) := by
      have := p.Y_anti hk' (show (1 - E.P.δ) * k ≤ k by nlinarith)
      rw [div_le_div_iff₀ hk hk'] at this
      refine le_of_mul_le_mul_right ?_ hk
      linarith
    have h3 : ∑ j, gj E j k ≤ (1 - E.P.γ - lbar) * (1 - E.P.δ) / 2 * E.Y k := by
      calc ∑ j, gj E j k ≤ ∑ _j : I, 2 / B * E.Y k := sum_le_sum fun j _ => hg j k hk hkm
        _ = Fintype.card I * (2 / B) * E.Y k := by
            rw [sum_const, card_univ, nsmul_eq_mul]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hB2 hYk.le
    have h4 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - E.P.γ - lbar)
    have h5 : 0 ≤ (1 - E.P.δ) * ((1 - E.P.δ) * k) := mul_nonneg (by linarith) hk'.le
    unfold flo
    linarith
  · have hYk := p.Y_pos hk
    calc gj E j k ≤ 2 / B * E.Y k := hg j k hk hkm
      _ ≤ E.ℓ j * (1 - E.P.α - E.P.γ - lbar) * E.Y k :=
          mul_le_mul_of_nonneg_right (le_trans hB1 (hcℓ j)) hYk.le
      _ = _ := by ring

end Edges

/-! ## The economy with capital held in a band -/

section Clamp

variable {Nd I : Type*}

/-- Returns and incomes read at capital held between `lo n` and `hi`. -/
noncomputable def clampE (T : TreeEcon Nd I) (lo : Nd → ℝ) (hi : ℝ) : TreeEcon Nd I :=
  { T with
    R := fun n K => T.R n (max (lo n) (min K hi))
    y := fun j n K => T.y j n (max (lo n) (min K hi)) }

theorem clamp_id {l K h : ℝ} (h1 : l ≤ K) (h2 : K ≤ h) : max l (min K h) = K := by
  rw [min_eq_left h2, max_eq_right h1]

variable {T : TreeEcon Nd I} {lo : Nd → ℝ} {hi : ℝ} {S : Nd → ℝ}
  (hb : ∀ n, lo n ≤ Kof T S n ∧ Kof T S n ≤ hi)
include hb

theorem Vof_clamp (j : I) (n : Nd) (x : ℝ) : Vof (clampE T lo hi) S j n x = Vof T S j n x := by
  show T.R n (max (lo n) (min (Kof T S n) hi)) * x + T.y j n (max (lo n) (min (Kof T S n) hi)) = _
  rw [clamp_id (hb n).1 (hb n).2]
  rfl

theorem cnsA_clamp (j : I) (a : Nd → ℝ) (n : Nd) :
    cnsA (clampE T lo hi) S j a n = cnsA T S j a n := by
  unfold cnsA VA; rw [Vof_clamp hb]; rfl

theorem feasible_clamp (j : I) (a : Nd → ℝ) :
    Feasible (clampE T lo hi) S j a ↔ Feasible T S j a := by
  unfold Feasible capA capOf
  simp only [Vof_clamp hb]
  rfl

/-- **An equilibrium that stays in the band is one of the true economy (PROVED).** -/
theorem treeEq_of_clamp [Fintype Nd] [Fintype I] {a : I → Nd → ℝ}
    (h : TreeEq (clampE T lo hi) S a) : TreeEq T S a := by
  have hv : ∀ j b, valA (clampE T lo hi) S j b = valA T S j b := fun j b => by
    unfold valA
    exact sum_congr rfl fun n _ => by rw [cnsA_clamp hb]; rfl
  exact ⟨fun j => (feasible_clamp hb j _).mp (h.feas j),
    fun j b hf => by
      have := h.best j b ((feasible_clamp hb j b).mpr hf)
      rwa [hv, hv] at this, h.clear⟩

end Clamp

/-! ## The conditions on a tree -/

section Main

universe w

variable {Nd I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]

/-- A floor for the capital brought into a node: `ψ` at its parent, `K0` at the root. -/
def floorAt (E : Econ I κ J) (tr : CompleteLoopTree.Tree Nd) (ψ : Nd → ℝ) (n : Nd) : ℝ :=
  match tr.par n with
  | none => E.P.K0
  | some m => ψ m

/-- **A profile of floors** for the capital carried out of each node, at most
`m`. After an open node the floor may rise by the factor `1/(1-δ)`. After
any other it falls by the factor `1-δ`. -/
structure NodeFloor (E : Econ I κ J) (tr : CompleteLoopTree.Tree Nd) (kap : Nd → ℝ) (m : ℝ)
    (ψ : Nd → ℝ) : Prop where
  pos : ∀ n, 0 < ψ n
  le : ∀ n, ψ n ≤ m
  opn : ∀ n, kap n = 1 → (1 - E.P.δ) * ψ n ≤ floorAt E tr ψ n
  cls : ∀ n, kap n ≠ 1 → ψ n ≤ (1 - E.P.δ) * floorAt E tr ψ n

/-- **Conditions on the tree**: positive chances that add up over the
children of a node, a switch in `[0, 1]`, and a levy in goods, continuous in
capital and between zero and the share `lbar` of output whenever capital is
between the node's floor and `M`. -/
structure NodeHyp [Fintype Nd] [DecidableEq Nd] (E : Econ I κ J) (lbar M : ℝ)
    (tr : CompleteLoopTree.Tree Nd) (tx : Nd → ℝ → ℝ) (kap p ψ : Nd → ℝ) : Prop where
  p_pos : ∀ n, 0 < p n
  p_sum : ∀ m, (∃ n, tr.par n = some m) →
    ∑ n ∈ univ.filter (fun n => tr.par n = some m), p n = p m
  kap_nonneg : ∀ n, 0 ≤ kap n
  kap_le : ∀ n, kap n ≤ 1
  tx_cont : ∀ n, ContinuousOn (tx n) (Set.Ioi 0)
  tx_nonneg : ∀ n K, floorAt E tr ψ n ≤ K → K ≤ M → 0 ≤ tx n K
  tx_le : ∀ n K, floorAt E tr ψ n ≤ K → K ≤ M → tx n K ≤ lbar * E.Y K

variable {E : Econ I κ J} {lbar m M : ℝ} {rn : ℝ → ℝ} {tr : CompleteLoopTree.Tree Nd} {tx : Nd → ℝ → ℝ}
  {kap pr ψ : Nd → ℝ}

theorem floorAt_pos (p : Prim E lbar) (f : NodeFloor E tr kap m ψ) (n : Nd) :
    0 < floorAt E tr ψ n := by
  unfold floorAt
  rcases tr.par n with _ | k
  · exact p.reg.K0_pos
  · exact f.pos k

theorem floorAt_le (e : TEdges E lbar m M) (f : NodeFloor E tr kap m ψ) (n : Nd) :
    floorAt E tr ψ n ≤ M := by
  unfold floorAt
  rcases tr.par n with _ | k
  · exact e.le_M
  · exact le_trans (f.le k) (le_trans e.m_le e.le_M)

theorem ret_split (K : ℝ) : retN E rn K = Rk E K + rn K / K := by
  unfold retN Rk CompleteLoopCRRAGeneric.retG; ring

theorem Rk_le_ret (r : RentHyp E rn) {K : ℝ} (hK : 0 < K) : Rk E K ≤ retN E rn K := by
  rw [ret_split]; linarith [div_nonneg (r.nonneg hK) hK.le]

/-- The return with rent is at most the rent-free return plus compute's
share per unit of capital, which falls with capital. -/
theorem ret_le_of (p : Prim E lbar) (r : RentHyp E rn) {K K' : ℝ} (hK : 0 < K) (hKK : K ≤ K') :
    retN E rn K' ≤ Rk E K + E.P.γ * (E.Y K / K) := by
  have hK' := lt_of_lt_of_le hK hKK
  rw [ret_split]
  have h1 := p.ret_anti hK hKK
  have h2 := mul_le_mul_of_nonneg_left (p.Y_anti hK hKK) p.reg.γ_pos.le
  have h3 : rn K' / K' ≤ E.P.γ * (E.Y K' / K') := by
    rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (r.le hK') hK'.le
  linarith

theorem Btop_nonneg {Rb Yb K0 : ℝ} (hR : 0 ≤ Rb) (hY : 0 ≤ Yb) (hK : 0 ≤ K0) :
    ∀ k, 0 ≤ Btop Rb Yb K0 k
  | 0 => add_nonneg (mul_nonneg hR hK) hY
  | k + 1 => add_nonneg (mul_nonneg hR (Btop_nonneg hR hY hK k)) hY

/-- A level `d` low enough that consuming `d` at one node is worse than
consuming `ybar` at every node. -/
theorem exists_low_le [Fintype Nd] {σ : I → ℝ} (hσ : ∀ j, 1 < σ j) {π : I → Nd → ℝ}
    (hπ : ∀ j n, 0 < π j n) {ybar : ℝ} (hy : 0 < ybar) (Λ : ℝ) {d0 : ℝ} (hd0 : 0 < d0) :
    ∃ d, 0 < d ∧ d ≤ d0 ∧ d ≤ ybar ∧ ∀ j n, π j n * crraUtility (σ j) d
      + ((∑ k, π j k) - π j n) * Λ < (∑ k, π j k) * crraUtility (σ j) ybar := by
  have h : ∀ j n, ∀ᶠ d in 𝓝[>] (0 : ℝ), π j n * crraUtility (σ j) d
      + ((∑ k, π j k) - π j n) * Λ < (∑ k, π j k) * crraUtility (σ j) ybar := fun j n =>
    (tendsto_atBot_add_const_right _ _
      ((crra_bot (hσ j)).const_mul_atBot (hπ j n))).eventually_lt_atBot _
  obtain ⟨d, h1, h0, h2, h3⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
    (((eventually_le_nhds hd0).filter_mono nhdsWithin_le_nhds).and
      (((eventually_le_nhds hy).filter_mono nhdsWithin_le_nhds).and
        (eventually_all.mpr fun j => eventually_all.mpr (h j))))).exists
  exact ⟨d, h1, h0, h2, h3⟩

/-- The same with no upper bound asked for. -/
theorem exists_low [Fintype Nd] {σ : I → ℝ} (hσ : ∀ j, 1 < σ j) {π : I → Nd → ℝ}
    (hπ : ∀ j n, 0 < π j n) {ybar : ℝ} (hy : 0 < ybar) (Λ : ℝ) :
    ∃ d, 0 < d ∧ d ≤ ybar ∧ ∀ j n, π j n * crraUtility (σ j) d
      + ((∑ k, π j k) - π j n) * Λ < (∑ k, π j k) * crraUtility (σ j) ybar :=
  let ⟨d, h1, _, h2, h3⟩ := exists_low_le hσ hπ hy Λ one_pos
  ⟨d, h1, h2, h3⟩

/-- The clamped economy meets the conditions of the tree equilibrium. -/
theorem clamp_hyp [Fintype Nd] [DecidableEq Nd] (p : Prim E lbar) (r : RentHyp E rn)
    (hℓ : ∀ j, 0 < E.ℓ j) (hσ : ∀ j, 1 < E.σ j) (e : TEdges E lbar m M) (f : NodeFloor E tr kap m ψ)
    (h : NodeHyp E lbar M tr tx kap pr ψ) {d0 : ℝ} (hdp : 0 < d0) :
    ∃ d, 0 < d ∧ d ≤ d0 ∧ ∃ M' Λ ybar Rb Yb, THyp (clampE (prodTree E rn tr tx kap pr
      (fun j => flat (E.σ j) d)) (floorAt E tr ψ) M) M' d Λ ybar Rb Yb := by
  have hlo := floorAt_pos (Nd := Nd) p f
  have hloM := floorAt_le (Nd := Nd) e f
  have hα := p.reg.α_pos
  have hw : 0 < 1 - E.P.α - E.P.γ - lbar := by linarith [p.levy]
  have hl := p.lbar_nonneg
  -- capital read by the clamped economy
  have hc1 : ∀ n K, floorAt E tr ψ n ≤ max (floorAt E tr ψ n) (min K M) := fun _ _ => le_max_left _ _
  have hc2 : ∀ n K, max (floorAt E tr ψ n) (min K M) ≤ M := fun n _ =>
    max_le (hloM n) (min_le_right _ _)
  have hc0 : ∀ n K, 0 < max (floorAt E tr ψ n) (min K M) := fun n K => lt_of_lt_of_le (hlo n) (hc1 n K)
  have hcc : ∀ n, Continuous fun K => max (floorAt E tr ψ n) (min K M) := fun n => by fun_prop
  have hM0 : 0 < M := lt_of_lt_of_le p.reg.K0_pos e.le_M
  have hYM := p.Y_pos hM0
  obtain ⟨ybar, hy0, hy⟩ := exists_pos_le
    (fun q : I × Nd => E.ℓ q.1 * ((1 - E.P.α - E.P.γ - lbar) * E.Y (floorAt E tr ψ q.2)))
    fun q => mul_pos (hℓ q.1) (mul_pos hw (p.Y_pos (hlo q.2)))
  have hπ : ∀ j n, 0 < E.P.β j ^ tr.rank n * pr n := fun j n =>
    mul_pos (pow_pos (p.reg.β_pos j) _) (h.p_pos n)
  set Λ := ∑ j, 1 / (E.σ j - 1) with hΛ
  have hΛj : ∀ j, 1 / (E.σ j - 1) ≤ Λ := fun j =>
    single_le_sum (f := fun j => 1 / (E.σ j - 1))
      (fun i _ => (one_div_pos.mpr (by linarith [hσ i])).le) (mem_univ j)
  obtain ⟨d, hd0, hdd, hdy, hd⟩ := exists_low_le (Nd := Nd) hσ hπ hy0 Λ hdp
  set rb : Nd → ℝ := fun n => Rk E (floorAt E tr ψ n)
    + E.P.γ * (E.Y (floorAt E tr ψ n) / floorAt E tr ψ n) with hrb
  have hrb0 : ∀ n, 0 ≤ rb n := fun n => add_nonneg (p.ret_pos (hlo n)).le
    (mul_nonneg p.reg.γ_pos.le (div_pos (p.Y_pos (hlo n)) (hlo n)).le)
  set Rb := ∑ n, rb n with hRb
  set Yb := (1 - E.P.α - E.P.γ) * E.Y M with hYb
  have hRb0 : 0 ≤ Rb := sum_nonneg fun n _ => hrb0 n
  have hYb0 : 0 ≤ Yb := mul_nonneg (by linarith) hYM.le
  have hK0 := p.reg.K0_pos.le
  have hB := Btop_nonneg hRb0 hYb0 hK0
  refine ⟨d, hd0, hdd, E.P.K0 + ∑ n, Btop Rb Yb E.P.K0 (tr.rank n), Λ, ybar, Rb, Yb, ?_⟩
  exact
  { π_pos := hπ
    R_cont := fun n => (((p.capI_cont.add r.cont).div continuousOn_id
      fun K hK => ne_of_gt hK).comp_continuous (hcc n) (hc0 n) :)
    y_cont := fun j n => continuous_const.mul
      ((continuous_const.mul (p.Y_cont.comp_continuous (hcc n) (hc0 n))).sub
        ((h.tx_cont n).comp_continuous (hcc n) (hc0 n)))
    u_cont := fun j => flat_cont hd0
    u_mono := fun j => flat_mono (p.σ_pos j) (p.σ_ne_one j) hd0
    u_sconc := fun j => flat_sconc (p.σ_pos j) (p.σ_ne_one j) hd0
    δ_nonneg := hd0.le
    δ_le := hdy
    ybar_pos := hy0
    floor := Or.inr ⟨fun j c => le_trans (flat_le (hσ j) hd0 c) (hΛj j), fun j n => by
      show _ * flat (E.σ j) d d + _ < _ * flat (E.σ j) d ybar
      rw [flat_eq le_rfl, flat_eq hdy]
      exact hd j n⟩
    K0_nonneg := hK0
    K0_le := le_add_of_nonneg_right (sum_nonneg fun n _ => hB _)
    R_nonneg := fun n K _ _ => le_trans (p.ret_pos (hc0 n K)).le (Rk_le_ret r (hc0 n K))
    R_le := fun n K _ _ => le_trans (ret_le_of p r (hlo n) (hc1 n K))
      (single_le_sum (f := rb) (fun i _ => hrb0 i) (mem_univ n))
    y_ge := fun j n K _ _ => by
      refine le_trans (hy (j, n)) (mul_le_mul_of_nonneg_left ?_ (hℓ j).le)
      have h1 := h.tx_le n _ (hc1 n K) (hc2 n K)
      have h2 := mul_le_mul_of_nonneg_left (p.Y_mono (hlo n) (hc1 n K)) hw.le
      show _ ≤ (1 - E.P.α - E.P.γ) * E.Y (max (floorAt E tr ψ n) (min K M))
        - tx n (max (floorAt E tr ψ n) (min K M))
      linarith
    y_le := fun n K _ _ => by
      show ∑ j, E.ℓ j * ((1 - E.P.α - E.P.γ) * E.Y (max (floorAt E tr ψ n) (min K M))
        - tx n (max (floorAt E tr ψ n) (min K M))) ≤ _
      rw [← sum_mul, p.ℓ_sum, one_mul]
      have h1 := h.tx_nonneg n _ (hc1 n K) (hc2 n K)
      have h2 := mul_le_mul_of_nonneg_left (p.Y_mono (hc0 n K) (hc2 n K))
        (by linarith : 0 ≤ 1 - E.P.α - E.P.γ)
      linarith
    F0_nonneg := fun j => mul_nonneg (p.reg.x0_pos j).le hK0
    F0_sum := by
      show ∑ j, E.P.x0 j * E.P.K0 = E.P.K0
      rw [← sum_mul, p.reg.x0_sum, one_mul]
    κ_nonneg := h.kap_nonneg
    κ_le := h.kap_le
    dep_nonneg := p.δ_nonneg
    dep_le := p.reg.δ_le_one
    top := fun n => by
      have := single_le_sum (f := fun n => Btop Rb Yb E.P.K0 (tr.rank n))
        (fun i _ => hB (tr.rank i)) (mem_univ n)
      show Btop Rb Yb E.P.K0 (tr.rank n) ≤ _
      linarith }

section Step

variable [Fintype Nd] [DecidableEq Nd] {ut : I → ℝ → ℝ} {S : Nd → ℝ} {a : I → Nd → ℝ}

/-- **The step down the tree (PROVED).** In an equilibrium of the clamped
economy, if capital at a node with a child is in its band, so is the capital
carried out. -/
theorem band_step {d : ℝ} (p : Prim E lbar) (r : RentHyp E rn) (hd : 0 < d) (hδ1 : E.P.δ < 1)
    (e : TEdges E lbar m M) (f : NodeFloor E tr kap m ψ) (h : NodeHyp E lbar M tr tx kap pr ψ)
    (hEq : TreeEq (clampE (prodTree E rn tr tx kap pr (fun j => flat (E.σ j) d))
      (floorAt E tr ψ) M) S a)
    (hc : ∀ j n, d ≤ cnsA (clampE (prodTree E rn tr tx kap pr (fun j => flat (E.σ j) d))
      (floorAt E tr ψ) M) S j (a j) n)
    {n : Nd} (hch : ∃ k, tr.par k = some n)
    (hlo : floorAt E tr ψ n ≤ Kof (prodTree E rn tr tx kap pr (fun j => flat (E.σ j) d)) S n)
    (hhi : Kof (prodTree E rn tr tx kap pr (fun j => flat (E.σ j) d)) S n ≤ M) :
    ψ n ≤ S n ∧ S n ≤ M := by
  set P := prodTree E rn tr tx kap pr (fun j => flat (E.σ j) d) with hP
  set T := clampE P (floorAt E tr ψ) M with hT
  set K := Kof P S n with hK
  have hα := p.reg.α_pos
  have hl := p.lbar_nonneg
  have hw : 0 < 1 - E.P.α - E.P.γ - lbar := by linarith [p.levy]
  have hK0 : 0 < K := lt_of_lt_of_le (floorAt_pos p f n) hlo
  have hYK := p.Y_pos hK0
  have hfe := hEq.feas
  have hcl := hEq.clear
  -- claims brought in add up to capital, at every node
  have hin : ∀ k, ∑ j, ain T j (a j) k = Kof P S k := fun k => by
    show ∑ j, (match tr.par k with
        | none => E.P.x0 j * E.P.K0
        | some i => a j i) = match tr.par k with
        | none => E.P.K0
        | some i => S i
    rcases tr.par k with _ | i
    · show ∑ j, E.P.x0 j * E.P.K0 = E.P.K0
      rw [← sum_mul, p.reg.x0_sum, one_mul]
    · exact (hcl i).symm
  have hin0 : ∀ j k, 0 ≤ ain T j (a j) k := fun j k => by
    show 0 ≤ (match tr.par k with
        | none => E.P.x0 j * E.P.K0
        | some i => a j i)
    rcases tr.par k with _ | i
    · exact mul_nonneg (p.reg.x0_pos j).le p.reg.K0_pos.le
    · exact (hfe j i).1
  -- wealth at a node whose capital reads as `x`
  have hV : ∀ j k x, max (floorAt E tr ψ k) (min (Kof P S k) M) = x →
      VA T S j (a j) k = retN E rn x * ain T j (a j) k
        + E.ℓ j * ((1 - E.P.α - E.P.γ) * E.Y x - tx k x) := fun j k x hx => by
    subst hx; rfl
  have hVs : ∀ k x, max (floorAt E tr ψ k) (min (Kof P S k) M) = x →
      ∑ j, VA T S j (a j) k = retN E rn x * Kof P S k
        + ((1 - E.P.α - E.P.γ) * E.Y x - tx k x) := fun k x hx => by
    rw [sum_congr rfl fun j _ => hV j k x hx, sum_add_distrib, ← mul_sum, hin, ← sum_mul,
      p.ℓ_sum, one_mul]
  have hKn := clamp_id hlo hhi
  have hret : retN E rn K * K = E.P.α * E.Y K + (1 - E.P.δ) * K + rn K :=
    div_mul_cancel₀ _ hK0.ne'
  have hrn0 := r.nonneg hK0
  have hrn1 := r.le hK0
  have htx0 := h.tx_nonneg n K hlo hhi
  have htx1 := h.tx_le n K hlo hhi
  have hsum := hVs n K hKn
  have hcns : ∀ j k, VA T S j (a j) k = cnsA T S j (a j) k + a j k := fun j k => by
    unfold cnsA; ring
  have hc0 : ∀ j k, 0 < cnsA T S j (a j) k := fun j k => lt_of_lt_of_le hd (hc j k)
  have hgoods : ∑ j, cnsA T S j (a j) n + S n
      = E.P.α * E.Y K + (1 - E.P.δ) * K + rn K + ((1 - E.P.α - E.P.γ) * E.Y K - tx n K) := by
    rw [hcl n, ← sum_add_distrib, ← hret, ← hsum]
    exact sum_congr rfl fun j _ => (hcns j n).symm
  refine ⟨?_, ?_⟩
  swap
  · -- upper edge
    have h1 : 0 ≤ ∑ j, cnsA T S j (a j) n := sum_nonneg fun j _ => (hc0 j n).le
    have h2 := p.Y_mono hK0 hhi
    have h4 := mul_le_mul_of_nonneg_left hhi p.one_sub_delta
    have h3 := e.top
    unfold fY at h3
    linarith
  -- lower edge
  by_contra hlt
  push Not at hlt
  set k := ψ n with hk
  have hk0 : 0 < k := f.pos n
  have hkm : k ≤ m := f.le n
  have hkM : k ≤ M := le_trans hkm (le_trans e.m_le e.le_M)
  have hRk := lt_of_lt_of_le (p.ret_pos hk0) (Rk_le_ret r hk0)
  have hYk := p.Y_pos hk0
  -- at every child capital reads as `k`, and resources are at most `fY E k`
  have hpc : ∀ c, tr.par c = some n → floorAt E tr ψ c = k ∧ Kof P S c = S n := fun c hcp => by
    constructor
    · unfold floorAt; rw [hcp]
    · show (match tr.par c with
        | none => E.P.K0
        | some i => S i) = S n
      rw [hcp]
  have hrd : ∀ c, tr.par c = some n → max (floorAt E tr ψ c) (min (Kof P S c) M) = k :=
    fun c hcp => by
      rw [(hpc c hcp).1, (hpc c hcp).2]
      exact max_eq_left (le_trans (min_le_left _ _) hlt.le)
  have hch_le : ∀ j c, tr.par c = some n → cnsA T S j (a j) c ≤ fY E k := fun j c hcp => by
    have h1 := hVs c k (hrd c hcp)
    rw [(hpc c hcp).2] at h1
    have h2 : cnsA T S j (a j) c ≤ ∑ i, VA T S i (a i) c := by
      have h3 : ∀ i, cnsA T S i (a i) c ≤ VA T S i (a i) c := fun i => by
        rw [hcns]; linarith [(hfe i c).1]
      exact le_trans (single_le_sum (f := fun i => cnsA T S i (a i) c)
        (fun i _ => (hc0 i c).le) (mem_univ j)) (sum_le_sum fun i _ => h3 i)
    have h4 := h.tx_nonneg c k (hpc c hcp).1.le hkM
    have h5 : retN E rn k * k = E.P.α * E.Y k + (1 - E.P.δ) * k + rn k :=
      div_mul_cancel₀ _ hk0.ne'
    have h7 := r.le hk0
    have h6 := mul_le_mul_of_nonneg_left hlt.le hRk.le
    unfold fY
    linarith
  -- a household below its limit consumes at most `gj`
  have hlow : ∀ j, a j n < capA T S j (a j) n → cnsA T S j (a j) n ≤ gj E j k := fun j hja => by
    have hR0 : ∀ i, 0 ≤ T.R i (Kof T S i) := fun i =>
      have h0 := lt_of_lt_of_le (floorAt_pos p f i) (le_max_left _ (min (Kof T S i) M))
      le_trans (p.ret_pos h0).le (Rk_le_ret r h0)
    have he := euler_ge (T := T) (S := S) (j := j) (a := a j) (p.σ_pos j) (p.σ_ne_one j) hd rfl
      (fun i => mul_pos (pow_pos (p.reg.β_pos j) _) (h.p_pos i)) h.kap_nonneg h.kap_le
      p.reg.δ_le_one hR0 (hfe j) (hEq.best j) (hc j) hja
    have he' : ∑ c ∈ univ.filter (fun c => tr.par c = some n),
        E.P.β j ^ tr.rank c * pr c * (cnsA T S j (a j) c ^ (-E.σ j) * retN E rn k)
        ≤ E.P.β j ^ tr.rank n * pr n * cnsA T S j (a j) n ^ (-E.σ j) := by
      refine le_trans (le_of_eq (sum_congr rfl fun c hcf => ?_)) he
      have hcp := (mem_filter.mp hcf).2
      show _ = E.P.β j ^ tr.rank c * pr c * (cnsA T S j (a j) c ^ (-E.σ j)
        * retN E rn (max (floorAt E tr ψ c) (min (Kof P S c) M)))
      rw [hrd c hcp]
    obtain ⟨c, hcp, hcg⟩ := child_growth (p.σ_pos j) (p.reg.β_pos j) hRk h.p_pos (hc0 j) hch
      (h.p_sum n hch) he'
    have hR0 := mul_pos (p.reg.β_pos j) (p.ret_pos hk0)
    have hq := Real.rpow_pos_of_pos hR0 (1 / E.σ j)
    have hqq := Real.rpow_le_rpow hR0.le (mul_le_mul_of_nonneg_left (Rk_le_ret r hk0)
      (p.reg.β_pos j).le) (one_div_pos.mpr (p.σ_pos j)).le
    unfold gj
    rw [le_div_iff₀ hq, mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_right hqq (hc0 j n).le)
      (le_trans hcg (hch_le j c hcp))
  by_cases hopen : kap n = 1
  · -- open: every household is below its limit
    have hall : ∀ j, cnsA T S j (a j) n ≤ gj E j k := fun j => by
      refine hlow j ?_
      have hκ : T.κ n = 1 := hopen
      unfold capA capOf
      rw [hκ, one_mul, sub_self, zero_mul, zero_mul, add_zero, min_self]
      show a j n < VA T S j (a j) n
      rw [hcns]; linarith [hc0 j n]
    have h1 := sum_le_sum fun j (_ : j ∈ univ) => hall j
    have h2 := e.drift k hk0 hkm
    have h3 := p.flo_mono (mul_pos (by linarith : 0 < 1 - E.P.δ) hk0) (le_trans (f.opn n hopen) hlo)
    unfold flo at h2 h3
    linarith
  · -- not open: some household carries out less than its undepreciated claims
    have h1 := f.cls n hopen
    have h2 : (1 - E.P.δ) * floorAt E tr ψ n ≤ (1 - E.P.δ) * K :=
      mul_le_mul_of_nonneg_left hlo (by linarith)
    have hkK : k ≤ K := by nlinarith [p.δ_nonneg]
    obtain ⟨j, -, hj⟩ : ∃ j ∈ univ, a j n < (1 - E.P.δ) * ain T j (a j) n := by
      refine exists_lt_of_sum_lt ?_
      rw [← mul_sum, hin, ← hcl n]
      linarith
    have hx := hin0 j n
    have hY1 : 0 ≤ (1 - E.P.α - E.P.γ) * E.Y K - tx n K := by nlinarith
    have hR1 : 1 - E.P.δ ≤ retN E rn K := by
      refine le_trans ?_ (Rk_le_ret r hK0)
      rw [Prim.ret_eq hK0]
      have := mul_pos hα (div_pos hYK hK0)
      linarith
    have hVj := hV j n K hKn
    have hVx : (1 - E.P.δ) * ain T j (a j) n + E.ℓ j * ((1 - E.P.α - E.P.γ) * E.Y K - tx n K)
        ≤ VA T S j (a j) n := by
      rw [hVj]; linarith [mul_le_mul_of_nonneg_right hR1 hx]
    have hy0 := mul_nonneg (p.ℓ_nonneg j) hY1
    have hcap : a j n < capA T S j (a j) n := by
      refine lt_of_lt_of_le hj ?_
      show _ ≤ min (kap n * VA T S j (a j) n + (1 - kap n) * (1 - E.P.δ) * ain T j (a j) n)
        (VA T S j (a j) n)
      refine le_min ?_ (by linarith)
      have := mul_le_mul_of_nonneg_left (show (1 - E.P.δ) * ain T j (a j) n ≤ VA T S j (a j) n by
        linarith) (h.kap_nonneg n)
      linarith
    have h3 := le_trans (hlow j hcap) (e.hold j k hk0 hkm)
    have h4 : E.ℓ j * ((1 - E.P.α - E.P.γ - lbar) * E.Y k)
        ≤ E.ℓ j * ((1 - E.P.α - E.P.γ) * E.Y K - tx n K) := by
      refine mul_le_mul_of_nonneg_left ?_ (p.ℓ_nonneg j)
      have := mul_le_mul_of_nonneg_left (p.Y_mono hk0 hkK) hw.le
      linarith
    have h5 := hcns j n
    linarith

end Step

/-- **The conclusion on a tree.** A capital profile `S` and plans `a` that are
an equilibrium of the production economy, with capital at every node between
`lo n` and `M`. Utility is flattened below a level `d > 0` that no plan
reaches, and `d` can be taken as small as wanted. So consumption is positive
everywhere, and every plan is best for
true CRRA utility among the feasible plans with positive consumption. -/
def TreeSolved [Fintype Nd] (E : Econ I κ J) (rn : ℝ → ℝ) (tr : CompleteLoopTree.Tree Nd)
    (tx : Nd → ℝ → ℝ) (kap pr lo : Nd → ℝ) (M : ℝ) : Prop :=
  ∀ d0, 0 < d0 → ∃ d, 0 < d ∧ d ≤ d0 ∧ ∃ S a,
    TreeEq (prodTree E rn tr tx kap pr (fun j => flat (E.σ j) d)) S a ∧
    (∀ n, lo n ≤ Kof (prodTree E rn tr tx kap pr (fun j => flat (E.σ j) d)) S n ∧
      Kof (prodTree E rn tr tx kap pr (fun j => flat (E.σ j) d)) S n ≤ M) ∧
    (∀ j n, d ≤ cnsA (prodTree E rn tr tx kap pr (fun j => flat (E.σ j) d)) S j (a j) n) ∧
    ∀ j b, Feasible (prodTree E rn tr tx kap pr (fun j => crraUtility (E.σ j))) S j b →
      (∀ n, 0 < cnsA (prodTree E rn tr tx kap pr (fun j => crraUtility (E.σ j))) S j b n) →
      valA (prodTree E rn tr tx kap pr (fun j => crraUtility (E.σ j))) S j b
        ≤ valA (prodTree E rn tr tx kap pr (fun j => crraUtility (E.σ j))) S j (a j)

/-- **Equilibrium with production on the event tree (PROVED).** The capital
range is derived: capital at every node is between the node's floor and `M`. -/
theorem tree_range [Fintype Nd] [DecidableEq Nd] (p : Prim E lbar) (r : RentHyp E rn)
    (hδ1 : E.P.δ < 1) (hℓ : ∀ j, 0 < E.ℓ j) (hσ : ∀ j, 1 < E.σ j) (e : TEdges E lbar m M)
    (f : NodeFloor E tr kap m ψ) (h : NodeHyp E lbar M tr tx kap pr ψ) :
    TreeSolved E rn tr tx kap pr (floorAt E tr ψ) M := by
  intro d0 hd0
  obtain ⟨d, hd, hdd, M', Λ, ybar, Rb, Yb, H⟩ := clamp_hyp p r hℓ hσ e f h hd0
  obtain ⟨S, hS, s, hs, hclear, -⟩ := tree_equilibrium H
  set T := clampE (prodTree E rn tr tx kap pr (fun j => flat (E.σ j) d)) (floorAt E tr ψ) M with hT
  have hEq : TreeEq T S fun j => acl T S j (s j) :=
    ⟨fun j => feasible_acl H hS j (hs j).1, fun j b hb => (hs j).2.1 b hb, hclear⟩
  have hc : ∀ j n, d ≤ cnsA T S j (acl T S j (s j)) n := fun j n => (hs j).2.2.2 n
  have hband : ∀ n, floorAt E tr ψ n
        ≤ Kof (prodTree E rn tr tx kap pr (fun j => flat (E.σ j) d)) S n ∧
      Kof (prodTree E rn tr tx kap pr (fun j => flat (E.σ j) d)) S n ≤ M := by
    refine Tree.induction tr _ (fun n hn => ?_) (fun n i hni ih => ?_)
    · have h1 : floorAt E tr ψ n = E.P.K0 := by unfold floorAt; rw [hn]
      have h2 : Kof (prodTree E rn tr tx kap pr (fun j => flat (E.σ j) d)) S n = E.P.K0 := by
        show (match tr.par n with
          | none => E.P.K0
          | some i => S i) = _
        rw [hn]
      rw [h1, h2]
      exact ⟨le_rfl, e.le_M⟩
    · have h1 : floorAt E tr ψ n = ψ i := by unfold floorAt; rw [hni]
      have h2 : Kof (prodTree E rn tr tx kap pr (fun j => flat (E.σ j) d)) S n = S i := by
        show (match tr.par n with
          | none => E.P.K0
          | some i => S i) = _
        rw [hni]
      rw [h1, h2]
      exact band_step p r hd hδ1 e f h hEq hc ⟨n, hni⟩ ih.1 ih.2
  have hc' : ∀ j n, d ≤ cnsA (prodTree E rn tr tx kap pr (fun j => flat (E.σ j) d)) S j
      (acl T S j (s j)) n := fun j n => by
    rw [← cnsA_clamp hband]; exact hc j n
  have hE := treeEq_of_clamp hband hEq
  refine ⟨d, hd, hdd, S, _, hE, hband, hc', fun j b hb hb0 => ?_⟩
  have h1 := hE.best j b hb
  have h2 : valA (prodTree E rn tr tx kap pr (fun j => crraUtility (E.σ j))) S j b
      ≤ valA (prodTree E rn tr tx kap pr (fun j => flat (E.σ j) d)) S j b :=
    sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
      (crra_le_flat (p.σ_pos j) (p.σ_ne_one j) d (hb0 n))
      (mul_pos (pow_pos (p.reg.β_pos j) _) (h.p_pos n)).le
  have h3 : valA (prodTree E rn tr tx kap pr (fun j => flat (E.σ j) d)) S j (acl T S j (s j))
      = valA (prodTree E rn tr tx kap pr (fun j => crraUtility (E.σ j))) S j (acl T S j (s j)) :=
    sum_congr rfl fun n _ => congrArg _ (flat_eq (hc' j n))
  linarith

/-! ## Floors that count closures -/

/-- The run of closures behind a node, with `k` steps of history read: one
more after a node that is not open, one less after an open one. -/
noncomputable def runF (tr : CompleteLoopTree.Tree Nd) (kap : Nd → ℝ) : ℕ → Nd → ℕ
  | 0, _ => 0
  | k + 1, n =>
    let b := match tr.par n with
      | none => 0
      | some i => runF tr kap k i
    open Classical in if kap n = 1 then b - 1 else b + 1

/-- The run of closures up to and including node `n`. -/
noncomputable def run (tr : CompleteLoopTree.Tree Nd) (kap : Nd → ℝ) (n : Nd) : ℕ :=
  runF tr kap (tr.rank n + 1) n

/-- The run of closures before node `n`. -/
noncomputable def runBefore (tr : CompleteLoopTree.Tree Nd) (kap : Nd → ℝ) (n : Nd) : ℕ :=
  match tr.par n with
  | none => 0
  | some i => run tr kap i

open Classical in
theorem run_eq (tr : CompleteLoopTree.Tree Nd) (kap : Nd → ℝ) (n : Nd) :
    run tr kap n = if kap n = 1 then runBefore tr kap n - 1 else runBefore tr kap n + 1 := by
  unfold run runBefore
  rcases hp : tr.par n with _ | i
  · simp only [runF, hp]
  · simp only [runF, hp]
    rw [tr.rank_par n i hp]
    rfl

/-- **The floor of a node**: `m` cut by the factor `1 - δ` for each closure in
the run before it, and `K0` at the root. -/
noncomputable def lowK (E : Econ I κ J) (tr : CompleteLoopTree.Tree Nd) (kap : Nd → ℝ) (m : ℝ) :
    Nd → ℝ :=
  floorAt E tr fun n => m * (1 - E.P.δ) ^ run tr kap n

theorem lowK_pos (p : Prim E lbar) (hδ1 : E.P.δ < 1) (hm : 0 < m) (n : Nd) :
    0 < lowK E tr kap m n := by
  unfold lowK floorAt
  rcases tr.par n with _ | i
  · exact p.reg.K0_pos
  · exact mul_pos hm (pow_pos (by linarith) _)

/-- The floors that count closures meet the conditions, on every tree. -/
theorem run_floor (p : Prim E lbar) (hδ1 : E.P.δ < 1) (hm : 0 < m) (hmK : m ≤ E.P.K0) :
    NodeFloor E tr kap m fun n => m * (1 - E.P.δ) ^ run tr kap n := by
  classical
  have hq0 : 0 < 1 - E.P.δ := by linarith
  have hq1 : 1 - E.P.δ ≤ 1 := by linarith [p.δ_nonneg]
  have hb : ∀ n, m * (1 - E.P.δ) ^ runBefore tr kap n
      ≤ floorAt E tr (fun n => m * (1 - E.P.δ) ^ run tr kap n) n := fun n => by
    unfold floorAt runBefore
    rcases tr.par n with _ | i
    · simpa using hmK
    · exact le_rfl
  refine ⟨fun n => by positivity, fun n => ?_, fun n hn => le_trans ?_ (hb n), fun n hn => ?_⟩
  · have := pow_le_one₀ (n := run tr kap n) hq0.le hq1
    nlinarith
  · rw [run_eq, ite_eq_left hn]
    have h1 := pow_le_pow_of_le_one hq0.le hq1
      (show runBefore tr kap n ≤ runBefore tr kap n - 1 + 1 by omega)
    rw [pow_succ] at h1
    nlinarith [mul_le_mul_of_nonneg_left h1 hm.le]
  · rw [run_eq, ite_eq_right hn, pow_succ]
    have := mul_le_mul_of_nonneg_left (hb n) hq0.le
    linarith

/-! ## The headline -/

/-- Conditions on a tree with a levy that is at most the share `lbar` of
output at every capital level: nothing here mentions a floor or a range. -/
structure NodeData [Fintype Nd] [DecidableEq Nd] (E : Econ I κ J) (lbar : ℝ)
    (tr : CompleteLoopTree.Tree Nd) (tx : Nd → ℝ → ℝ) (kap p : Nd → ℝ) : Prop where
  p_pos : ∀ n, 0 < p n
  p_sum : ∀ m, (∃ n, tr.par n = some m) →
    ∑ n ∈ univ.filter (fun n => tr.par n = some m), p n = p m
  kap_nonneg : ∀ n, 0 ≤ kap n
  kap_le : ∀ n, kap n ≤ 1
  tx_cont : ∀ n, ContinuousOn (tx n) (Set.Ioi 0)
  tx_nonneg : ∀ n K, 0 < K → 0 ≤ tx n K
  tx_le : ∀ n K, 0 < K → tx n K ≤ lbar * E.Y K

/-- **Production on every event tree, from technology and patience (PROVED).**
One lower level `m` and one upper level `M` serve every finite tree, whatever
its length, its chances, its levies and its closures. Capital at a node is at
least `m` cut by `1 - δ` for each closure in the run before it. -/
theorem tree_from_primitives [Nonempty I] (p : Prim E lbar) (r : RentHyp E rn)
    (hδ : 0 < E.P.δ) (hδ1 : E.P.δ < 1) (hℓ : ∀ j, 0 < E.ℓ j) (hσ : ∀ j, 1 < E.σ j)
    (h0 : Tendsto (fun K => E.Y K / K) (𝓝[>] 0) atTop)
    (hinf : Tendsto (fun K => E.Y K / K) atTop (𝓝 0)) :
    ∃ m M, 0 < m ∧ m ≤ E.P.K0 ∧ E.P.K0 ≤ M ∧
      ∀ (Nd : Type w) [Fintype Nd] [DecidableEq Nd] (tr : CompleteLoopTree.Tree Nd)
        (tx : Nd → ℝ → ℝ) (kap pr : Nd → ℝ), NodeData E lbar tr tx kap pr →
        TreeSolved E rn tr tx kap pr (lowK E tr kap m) M := by
  obtain ⟨m, M, e⟩ := tree_edges_exist p hδ hδ1 hℓ h0 hinf
  refine ⟨m, M, e.m_pos, e.m_le, e.le_M, fun Nd _ _ tr tx kap pr h => ?_⟩
  have f := run_floor (tr := tr) (kap := kap) p hδ1 e.m_pos e.m_le
  have hpos := floorAt_pos p f
  exact tree_range p r hδ1 hℓ hσ e f
    { p_pos := h.p_pos
      p_sum := h.p_sum
      kap_nonneg := h.kap_nonneg
      kap_le := h.kap_le
      tx_cont := h.tx_cont
      tx_nonneg := fun n K hK _ => h.tx_nonneg n K (lt_of_lt_of_le (hpos n) hK)
      tx_le := fun n K hK _ => h.tx_le n K (lt_of_lt_of_le (hpos n) hK) }

open CompleteLoopJoins CompleteLoopRationed CompleteLoopComputeRent in
/-- The core's compute rent meets the conditions on rent. -/
theorem rent_hyp [DecidableEq J] (h : Plain E lbar) : RentHyp E (rent E.P) where
  nonneg := fun hK => rent_nonneg h.reg h.shares hK
  le := fun hK => by rw [h.out]; exact rent_le h.reg h.shares hK
  cont := rent_cont h.reg h.shares

/-- **The rationed economy on every event tree (PROVED)**, with compute rent
paid to claims. Output per unit of capital is a theorem here. -/
theorem tree_from_plain [DecidableEq J] [Nonempty I] (h : Plain E lbar) (hδ1 : E.P.δ < 1)
    (hℓ : ∀ j, 0 < E.ℓ j) (hσ : ∀ j, 1 < E.σ j) :
    ∃ m M, 0 < m ∧ m ≤ E.P.K0 ∧ E.P.K0 ≤ M ∧
      ∀ (Nd : Type w) [Fintype Nd] [DecidableEq Nd] (tr : CompleteLoopTree.Tree Nd)
        (tx : Nd → ℝ → ℝ) (kap pr : Nd → ℝ), NodeData E lbar tr tx kap pr →
        TreeSolved E (CompleteLoopJoins.rent E.P) tr tx kap pr (lowK E tr kap m) M :=
  tree_from_primitives h.toPrim (rent_hyp h) h.δ_pos hδ1 hℓ hσ
    (by rw [h.out]; exact outR_ratio_zero h.reg h.shares)
    (by rw [h.out]; exact outR_ratio_inf h.reg h.shares)

end Main

end CompleteLoopTreeRange

#print axioms CompleteLoopTreeRange.crra_mono
#print axioms CompleteLoopTreeRange.crra_cont
#print axioms CompleteLoopTreeRange.crra_deriv
#print axioms CompleteLoopTreeRange.crra_sconc
#print axioms CompleteLoopTreeRange.flat_eq
#print axioms CompleteLoopTreeRange.flat_cont
#print axioms CompleteLoopTreeRange.flat_mono
#print axioms CompleteLoopTreeRange.crra_le_flat
#print axioms CompleteLoopTreeRange.flat_sconc
#print axioms CompleteLoopTreeRange.flat_le
#print axioms CompleteLoopTreeRange.crra_bot
#print axioms CompleteLoopTreeRange.flat_loss
#print axioms CompleteLoopTreeRange.flat_gain
#print axioms CompleteLoopTreeRange.ain_bump
#print axioms CompleteLoopTreeRange.VA_bump
#print axioms CompleteLoopTreeRange.par_ne
#print axioms CompleteLoopTreeRange.cns_bump_self
#print axioms CompleteLoopTreeRange.cns_bump_child
#print axioms CompleteLoopTreeRange.cns_bump_other
#print axioms CompleteLoopTreeRange.feas_bump
#print axioms CompleteLoopTreeRange.euler_ge
#print axioms CompleteLoopTreeRange.child_growth
#print axioms CompleteLoopTreeRange.exists_pos_le
#print axioms CompleteLoopTreeRange.tree_edges_exist
#print axioms CompleteLoopTreeRange.clamp_id
#print axioms CompleteLoopTreeRange.Vof_clamp
#print axioms CompleteLoopTreeRange.cnsA_clamp
#print axioms CompleteLoopTreeRange.feasible_clamp
#print axioms CompleteLoopTreeRange.treeEq_of_clamp
#print axioms CompleteLoopTreeRange.floorAt_pos
#print axioms CompleteLoopTreeRange.floorAt_le
#print axioms CompleteLoopTreeRange.ret_split
#print axioms CompleteLoopTreeRange.Rk_le_ret
#print axioms CompleteLoopTreeRange.ret_le_of
#print axioms CompleteLoopTreeRange.Btop_nonneg
#print axioms CompleteLoopTreeRange.exists_low_le
#print axioms CompleteLoopTreeRange.exists_low
#print axioms CompleteLoopTreeRange.clamp_hyp
#print axioms CompleteLoopTreeRange.band_step
#print axioms CompleteLoopTreeRange.tree_range
#print axioms CompleteLoopTreeRange.run_eq
#print axioms CompleteLoopTreeRange.lowK_pos
#print axioms CompleteLoopTreeRange.run_floor
#print axioms CompleteLoopTreeRange.tree_from_primitives
#print axioms CompleteLoopTreeRange.rent_hyp
#print axioms CompleteLoopTreeRange.tree_from_plain
