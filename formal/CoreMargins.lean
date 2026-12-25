/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopGroupExit

/-!
# Saving at the margin in the complete core, with risk and no last date

The complete core (`CompleteLoopVoteTreeJoin.complete_no_last_date`) says that
each household's plan is best. The older joint theorems asked for conditions at
the margin instead, and took them as given: marginal values at every date, and
claims that fade in value. Here they are proved for the core's own plans.

## Results

- `saving_up` (**PROVED**): where a household may carry more, a unit consumed
  now is worth at least what the unit returns at the next nodes, valued there.
  This covers corners: a household that carries nothing.
- `saving_down` (**PROVED**): where it carries claims and no next node holds it
  to the limit of a closed node, the two are equal together with `saving_up`.
- `claims_fade` (**PROVED**): claims carried out at date `t`, valued at
  marginal utility and added over all histories, tend to zero. The household
  needs one plan of finite value.
- `core_margins` (**PROVED**): all three at every vote equilibrium of the core
  in its band, for every household.

## NEGATIVE

- `corner_NEGATIVE`: drop the condition that the household carries claims. The
  equality fails.

## Limits

- At a closed node, and at a node whose next node is closed and holds the
  household to its limit, only one side is proved.
- Curvature is above one, as in the core.
-/

namespace CoreMargins

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk CompleteLoopRepairInfinite
  CompleteLoopVoteTreeHouse CompleteLoopVoteTree CompleteLoopVoteTreeRange CompleteLoopVoteNode
  CompleteLoopVoteTreeCut CompleteLoopVoteTreeJoin CompleteLoopVoteTreeBounds
  CompleteLoopRationed CompleteLoopGroupExit CrraGeneralSigma
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par crraE crraE_eq IChance dat dat_succ dsum_eq)

universe u

variable {S : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- A function that is at least its value at zero on the right has a derivative
there that is not negative. -/
theorem deriv_nonneg_right {g : ℝ → ℝ} {D : ℝ} (hd : HasDerivAt g D 0)
    (h : ∀ᶠ x in 𝓝[>] (0 : ℝ), g 0 ≤ g x) : 0 ≤ D := by
  refine ge_of_tendsto hd.tendsto_slope_zero_right ?_
  filter_upwards [h, self_mem_nhdsWithin] with x hx h0
  rw [zero_add, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.2 (le_of_lt h0)) (sub_nonneg.2 hx)

/-- The same on the left. -/
theorem deriv_nonpos_left {g : ℝ → ℝ} {D : ℝ} (hd : HasDerivAt g D 0)
    (h : ∀ᶠ x in 𝓝[<] (0 : ℝ), g 0 ≤ g x) : D ≤ 0 := by
  refine le_of_tendsto hd.tendsto_slope_zero_left ?_
  filter_upwards [h, self_mem_nhdsWithin] with x hx h0
  rw [zero_add, smul_eq_mul]
  exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.2 (le_of_lt h0)) (sub_nonneg.2 hx)

section Plan

variable [Fintype S] {E : TreeEcon (IHist S) I} {σ : ℝ} {r : IHist S → ℝ} {y : I → IHist S → ℝ}
  {j : I} {a : IHist S → ℝ}

/-- **A best plan in the sense of the core**: it keeps the limits, consumes a
positive amount, and catches up with every such plan. -/
structure Best (E : TreeEcon (IHist S) I) (r : IHist S → ℝ) (y : I → IHist S → ℝ) (j : I)
    (a : IHist S → ℝ) : Prop where
  limits : Limits E j a
  pos : ∀ n, 0 < cN E r y j a n
  best : ∀ b, Limits E j b → (∀ n, 0 < cN E r y j b n) → ∀ ε > 0, ∀ᶠ N in atTop,
    valN (atNum E r y) 0 j b N ≤ valN (atNum E r y) 0 j a N + ε

/-- The weight of a node: the chance and the discount times `c ^ (1 - σ)`. For
curvature above one the best plan has the least sum of weights. -/
noncomputable def wt (E : TreeEcon (IHist S) I) (σ : ℝ) (r : IHist S → ℝ) (y : I → IHist S → ℝ)
    (j : I) (a : IHist S → ℝ) (n : IHist S) : ℝ := E.π j n * cN E r y j a n ^ (1 - σ)

/-- The marginal value of a unit at a node. -/
noncomputable def mv (E : TreeEcon (IHist S) I) (σ : ℝ) (r : IHist S → ℝ) (y : I → IHist S → ℝ)
    (j : I) (a : IHist S → ℝ) (n : IHist S) : ℝ := E.π j n * cN E r y j a n ^ (-σ)

variable (hu : E.u j = crraE σ) (hσ : 1 < σ) (hπ : ∀ n, 0 < E.π j n)
include hu hσ hπ

omit [Fintype I] [DecidableEq I] hπ in
/-- The best plan has the least sum of weights, up to any margin. -/
theorem wt_catch (h : Best E r y j a) {b : IHist S → ℝ} (hbl : Limits E j b)
    (hbp : ∀ n, 0 < cN E r y j b n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, dsum N (wt E σ r y j a) ≤ dsum N (wt E σ r y j b) + ε := by
  have hs : 0 < σ - 1 := by linarith
  have hcr : ∀ c, crraUtility σ c = 1 / (σ - 1) - c ^ (1 - σ) / (σ - 1) := fun c => by
    unfold crraUtility
    rw [← neg_div_neg_eq, neg_sub, neg_sub, ← sub_div]
  have hval : ∀ b, (∀ n, 0 < cN E r y j b n) → ∀ N, valN (atNum E r y) 0 j b N
      = 1 / (σ - 1) * dsum N (fun n => E.π j n) - 1 / (σ - 1) * dsum N (wt E σ r y j b) :=
    fun b hb N => by
      have e : valN (atNum E r y) 0 j b N = dsum N fun n => 1 / (σ - 1) * E.π j n
          - 1 / (σ - 1) * wt E σ r y j b n := dsum_congr fun n _ => by
        show E.π j n * E.u j (cN E r y j b n) = _
        rw [hu, crraE_eq (hb n), hcr]; unfold wt; ring
      rw [e]; unfold dsum
      simp only [sum_sub_distrib, mul_sum]
  filter_upwards [h.best b hbl hbp (ε / (σ - 1)) (div_pos hε hs)] with N h1
  rw [hval _ h.pos, hval _ hbp] at h1
  have h4 := mul_le_mul_of_nonneg_left h1 hs.le
  have e1 : (σ - 1) * (ε / (σ - 1)) = ε := by field_simp
  have e2 : (σ - 1) * (1 / (σ - 1)) = 1 := by field_simp
  nlinarith [h4, e1, e2]

open Classical in
omit [Fintype I] [DecidableEq I] hπ in
/-- **One more unit carried out of one node.** If the plan with `x` more at `n`
keeps the limits and consumes a positive amount, the weights at `n` and at the
next nodes do not fall. -/
theorem bump (htr : E.tr = itree S) (h : Best E r y j a) (n : IHist S) {x : ℝ}
    (hl : Limits E j (Function.update a n (a n + x))) (h0 : 0 < cN E r y j a n - x)
    (h1 : ∀ s, 0 < cN E r y j a (ich n s) + r (ich n s) * x) :
    E.π j n * cN E r y j a n ^ (1 - σ) + ∑ s, E.π j (ich n s) * cN E r y j a (ich n s) ^ (1 - σ)
      ≤ E.π j n * (cN E r y j a n - x) ^ (1 - σ)
        + ∑ s, E.π j (ich n s) * (cN E r y j a (ich n s) + r (ich n s) * x) ^ (1 - σ) := by
  classical
  set b := Function.update a n (a n + x) with hb
  have hne : ∀ s, ich n s ≠ n := fun s e => by
    have := congrArg Sigma.fst e; simp [ich] at this
  have hself : ∀ k, ipar k = some k → False := fun k hk => by
    have := (itree S).rank_par k k hk; omega
  have hain : ∀ k, ipar k ≠ some n → ain E j b k = ain E j a k := fun k hk => by
    unfold ain
    rw [htr]
    rcases hp : (itree S).par k with _ | m
    · rfl
    · exact Function.update_of_ne (fun e => hk (by rw [show ipar k = some m from hp, e])) _ _
  have hainc : ∀ s, ain E j b (ich n s) = ain E j a (ich n s) + x := fun s => by
    have hp : (itree S).par (ich n s) = some n := ipar_ich n s
    unfold ain
    rw [htr]; simp only [hp]
    exact Function.update_self _ _ _
  have hcn : cN E r y j b n = cN E r y j a n - x := by
    unfold cN
    rw [hain n fun e => hself n e, show b n = a n + x from Function.update_self _ _ _]; ring
  have hcc : ∀ s, cN E r y j b (ich n s) = cN E r y j a (ich n s) + r (ich n s) * x := fun s => by
    unfold cN
    rw [hainc, show b (ich n s) = a (ich n s) from Function.update_of_ne (hne s) _ _]; ring
  have hco : ∀ k, k ≠ n → ipar k ≠ some n → cN E r y j b k = cN E r y j a k := fun k h1 h2 => by
    unfold cN
    rw [hain k h2, show b k = a k from Function.update_of_ne h1 _ _]
  have hbp : ∀ k, 0 < cN E r y j b k := fun k => by
    by_cases hk : k = n
    · rw [hk, hcn]; exact h0
    · by_cases hk2 : ipar k = some n
      · obtain ⟨s, rfl⟩ := ich_of_par hk2
        rw [hcc]; exact h1 s
      · rw [hco k hk hk2]; exact h.pos k
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨N, h2, h3⟩ := ((wt_catch hu hσ h hl hbp hε).and (eventually_gt_atTop (n.1 + 1))).exists
  have e : dsum N (fun k => wt E σ r y j b k - wt E σ r y j a k)
      = (wt E σ r y j b n - wt E σ r y j a n)
        + ∑ s, (wt E σ r y j b (ich n s) - wt E σ r y j a (ich n s)) :=
    CompleteLoopVoteTreeCut.dsum_two h3 _ fun k h1 h2 => by
      unfold wt; rw [hco k h1 h2, sub_self]
  rw [dsum_sub, sum_sub_distrib] at e
  unfold wt at e h2
  simp only [hcn, hcc] at e
  linarith

omit [Fintype I] [DecidableEq I] hu hσ hπ in
/-- The two sides of the margin at a node, as the derivative of the weights. -/
theorem bump_deriv (h : Best E r y j a) (n : IHist S) :
    HasDerivAt (fun x : ℝ => E.π j n * (cN E r y j a n - x) ^ (1 - σ)
        + ∑ s, E.π j (ich n s) * (cN E r y j a (ich n s) + r (ich n s) * x) ^ (1 - σ))
      ((σ - 1) * (mv E σ r y j a n - ∑ s, r (ich n s) * mv E σ r y j a (ich n s))) 0 := by
  have e : ∀ {c d : ℝ}, 0 < c → HasDerivAt (fun x : ℝ => (c + d * x) ^ (1 - σ))
      ((1 - σ) * c ^ (-σ) * d) 0 := fun {c d} hc => by
    have f1 : HasDerivAt (fun x : ℝ => c + d * x) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul d).const_add c
    have f2 := f1.rpow_const (p := 1 - σ) (Or.inl (by simpa using hc.ne'))
    simp only [mul_zero, add_zero, show 1 - σ - 1 = -σ by ring] at f2
    convert f2 using 1; ring
  have h1 := (e (d := -1) (h.pos n)).const_mul (E.π j n)
  have h2 : HasDerivAt (fun x : ℝ => ∑ s, E.π j (ich n s)
      * (cN E r y j a (ich n s) + r (ich n s) * x) ^ (1 - σ))
      (∑ s, E.π j (ich n s) * ((1 - σ) * cN E r y j a (ich n s) ^ (-σ) * r (ich n s))) 0 :=
    HasDerivAt.fun_sum fun s _ => (e (h.pos (ich n s))).const_mul _
  have h3 := h1.add h2
  have e4 : ∑ s, E.π j (ich n s) * ((1 - σ) * cN E r y j a (ich n s) ^ (-σ) * r (ich n s))
      = (1 - σ) * ∑ s, r (ich n s) * mv E σ r y j a (ich n s) := by
    rw [mul_sum]; exact sum_congr rfl fun s _ => by unfold mv; ring
  rw [e4] at h3
  convert h3 using 1
  · funext x; simp only [Pi.add_apply, neg_mul, one_mul, sub_eq_add_neg]
  · unfold mv; ring

omit [Fintype I] [DecidableEq I] hu hσ hπ in
theorem bump_pos (h : Best E r y j a) (n : IHist S) :
    ∀ᶠ x in 𝓝 (0 : ℝ), 0 < cN E r y j a n - x ∧
      ∀ s, 0 < cN E r y j a (ich n s) + r (ich n s) * x := by
  have e1 : Continuous fun x : ℝ => cN E r y j a n - x := by fun_prop
  refine ((e1.tendsto 0).eventually_const_lt (by simpa using h.pos n)).and
    (eventually_all.2 fun s => ?_)
  have e2 : Continuous fun x : ℝ => cN E r y j a (ich n s) + r (ich n s) * x := by fun_prop
  exact (e2.tendsto 0).eventually_const_lt (by simpa using h.pos (ich n s))

omit [Fintype I] [DecidableEq I] hπ in
/-- **Carrying more is not worth more (PROVED).** At a node where financing is
open, or where the household is below the limit of a closed node, a unit
consumed is worth at least its return at the next nodes. This holds at a corner,
where nothing is carried. -/
theorem saving_up (htr : E.tr = itree S) (hdep : E.dep ≤ 1) (h : Best E r y j a) {n : IHist S}
    (ho : E.κ n ≠ 0 ∨ a n < (1 - E.dep) * ain E j a n) :
    ∑ s, r (ich n s) * mv E σ r y j a (ich n s) ≤ mv E σ r y j a n := by
  classical
  have hs : 0 < σ - 1 := by linarith
  have hroom : ∀ᶠ x in 𝓝[>] (0 : ℝ), E.κ n = 0 → a n + x ≤ (1 - E.dep) * ain E j a n := by
    rcases ho with ho | ho
    · exact Eventually.of_forall fun x hx => absurd hx ho
    · have e3 : Continuous fun x : ℝ => a n + x := by fun_prop
      have := ((e3.tendsto 0).eventually_lt_const (by simpa using ho)).filter_mono
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
      exact this.mono fun x hx _ => hx.le
  have hD := deriv_nonneg_right (bump_deriv h n) (by
    filter_upwards [(bump_pos h n).filter_mono nhdsWithin_le_nhds, hroom, self_mem_nhdsWithin]
      with x ⟨h1, h2⟩ h3 h4
    have h4' : 0 < x := h4
    simp only [sub_zero, mul_zero, add_zero]
    refine bump hu hσ htr h n (fun k => ?_) h1 h2
    by_cases hk : k = n
    · subst hk
      have hself : ain E j (Function.update a k (a k + x)) k = ain E j a k := by
        unfold ain; rw [htr]
        rcases hp : (itree S).par k with _ | m
        · rfl
        · exact Function.update_of_ne (fun e => by
            have := (itree S).rank_par k m hp; rw [e] at this; omega) _ _
      rw [hself, Function.update_self]
      exact ⟨by linarith [(h.limits k).1], h3⟩
    · rw [Function.update_of_ne hk]
      refine ⟨(h.limits k).1, fun h0 => ((h.limits k).2 h0).trans
        (mul_le_mul_of_nonneg_left ?_ (by linarith))⟩
      unfold ain
      rcases E.tr.par k with _ | m
      · exact le_rfl
      · show a m ≤ Function.update a n (a n + x) m
        by_cases hm : m = n
        · rw [hm, Function.update_self]; linarith
        · rw [Function.update_of_ne hm])
  have := nonneg_of_mul_nonneg_right hD hs
  linarith

omit [Fintype I] [DecidableEq I] hπ in
/-- **Carrying less is not worth more (PROVED).** Where the household carries
claims and each next node is open, or leaves it below the limit of a closed
node, a unit consumed is worth at most its return at the next nodes. -/
theorem saving_down (htr : E.tr = itree S) (h : Best E r y j a) {n : IHist S} (ha : 0 < a n)
    (hn : ∀ s, E.κ (ich n s) ≠ 0 ∨ a (ich n s) < (1 - E.dep) * a n) :
    mv E σ r y j a n ≤ ∑ s, r (ich n s) * mv E σ r y j a (ich n s) := by
  classical
  have hs : 0 < σ - 1 := by linarith
  have hroom : ∀ᶠ x in 𝓝 (0 : ℝ), ∀ s, E.κ (ich n s) = 0 →
      a (ich n s) ≤ (1 - E.dep) * (a n + x) := eventually_all.2 fun s => by
    rcases hn s with ho | ho
    · exact Eventually.of_forall fun x hx => absurd hx ho
    · have e3 : Continuous fun x : ℝ => (1 - E.dep) * (a n + x) := by fun_prop
      exact ((e3.tendsto 0).eventually_const_lt (by simpa using ho)).mono fun x hx _ => hx.le
  have hleft : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < a n + x := by
    have e3 : Continuous fun x : ℝ => a n + x := by fun_prop
    exact (e3.tendsto 0).eventually_const_lt (by simpa using ha)
  have hD := deriv_nonpos_left (bump_deriv h n) (by
    filter_upwards [(bump_pos h n).filter_mono nhdsWithin_le_nhds,
      hroom.filter_mono nhdsWithin_le_nhds, hleft.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with x ⟨h1, h2⟩ h3 h5 h4
    have h4' : x < 0 := h4
    simp only [sub_zero, mul_zero, add_zero]
    refine bump hu hσ htr h n (fun k => ?_) h1 h2
    by_cases hk : k = n
    · subst hk
      have hself : ain E j (Function.update a k (a k + x)) k = ain E j a k := by
        unfold ain; rw [htr]
        rcases hp : (itree S).par k with _ | m
        · rfl
        · exact Function.update_of_ne (fun e => by
            have := (itree S).rank_par k m hp; rw [e] at this; omega) _ _
      rw [hself, Function.update_self]
      exact ⟨h5.le, fun h0 => by linarith [(h.limits k).2 h0]⟩
    · rw [Function.update_of_ne hk]
      refine ⟨(h.limits k).1, fun h0 => ?_⟩
      by_cases hp : ipar k = some n
      · obtain ⟨s, rfl⟩ := ich_of_par hp
        have e : ain E j (Function.update a n (a n + x)) (ich n s) = a n + x := by
          have hp' : (itree S).par (ich n s) = some n := hp
          unfold ain; rw [htr]; simp only [hp']
          exact Function.update_self _ _ _
        rw [e]; exact h3 s h0
      · have e : ain E j (Function.update a n (a n + x)) k = ain E j a k := by
          unfold ain; rw [htr]
          rcases hq : (itree S).par k with _ | m
          · rfl
          · exact Function.update_of_ne (fun e => hp (by
              rw [show ipar k = some m from hq, e])) _ _
        rw [e]; exact (h.limits k).2 h0)
  have : mv E σ r y j a n - ∑ s, r (ich n s) * mv E σ r y j a (ich n s) ≤ 0 := by
    by_contra hc
    push Not at hc
    linarith [mul_pos hs hc]
  linarith

omit [Fintype I] [DecidableEq I] in
/-- **Claims fade (PROVED).** When incomes from work are not negative and the
household has one plan of finite value, the claims it carries out at date `t`,
valued at marginal utility and added over all histories, tend to zero. -/
theorem claims_fade (htr : E.tr = itree S) (hF : 0 ≤ E.F0 j)
    (h : Best E r y j a) (hy : ∀ n, 0 ≤ y j n) {p : IHist S → ℝ} (hpl : Limits E j p)
    (hpp : ∀ n, 0 < cN E r y j p n) {B : ℝ} (hB : ∀ N, dsum N (wt E σ r y j p) ≤ B) :
    Tendsto (fun t => dat t fun n => mv E σ r y j a n * a n) atTop (𝓝 0) := by
  have hs : 0 < σ - 1 := by linarith
  have hw0 : ∀ n, 0 ≤ wt E σ r y j a n := fun n =>
    mul_nonneg (hπ n).le (Real.rpow_nonneg (h.pos n).le _)
  have hbdd : ∀ N, dsum N (wt E σ r y j a) ≤ B + 1 := fun N => by
    obtain ⟨M, h1, h2⟩ := ((wt_catch hu hσ h hpl hpp one_pos).and (eventually_ge_atTop N)).exists
    exact (dsum_mono hw0 h2).trans (h1.trans (by linarith [hB M]))
  obtain ⟨P, hP⟩ : ∃ P, Tendsto (fun N => dsum N (wt E σ r y j a)) atTop (𝓝 P) :=
    ⟨_, tendsto_atTop_ciSup (dsum_mono hw0) ⟨B + 1, by rintro _ ⟨N, rfl⟩; exact hbdd N⟩⟩
  have hain0 : ∀ n, 0 ≤ ain E j a n := fun n => by
    unfold ain
    rcases E.tr.par n with _ | m
    · exact hF
    · exact (h.limits m).1
  -- the claims at `t` are worth at most what is left of the weights after `t`
  have key : ∀ t, dat t (fun n => mv E σ r y j a n * a n)
      ≤ P - dsum (t + 1) (wt E σ r y j a) := fun t => by
    set T := P - dsum (t + 1) (wt E σ r y j a) with hT
    have hT0 : 0 ≤ T := sub_nonneg.2 (dsum_le_lim hw0 hP _)
    -- from date `t` on, carry the part `1 - ε` of what the plan carries
    have hineq : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, dat t (wt E σ r y j a)
        ≤ dat t (fun n => E.π j n * (cN E r y j a n + a n * ε) ^ (1 - σ))
          + ((1 + -1 * ε) ^ (1 - σ) - 1) * T := fun ε ⟨h0, h1⟩ => by
      have hq0 : 0 < 1 + -1 * ε := by linarith
      set b : IHist S → ℝ := fun n => if t ≤ n.1 then (1 - ε) * a n else a n with hb
      have hainl : ∀ n : IHist S, n.1 ≤ t → ain E j b n = ain E j a n := fun n hn => by
        unfold ain; rw [htr]
        rcases hp : (itree S).par n with _ | m
        · rfl
        · have hr := (itree S).rank_par n m hp
          have hr' : n.1 = m.1 + 1 := hr
          exact ite_eq_right (by omega)
      have hainr : ∀ n : IHist S, t < n.1 → ain E j b n = (1 - ε) * ain E j a n := fun n hn => by
        unfold ain; rw [htr]
        rcases hp : (itree S).par n with _ | m
        · have := (itree S).rank_root n hp
          have hr' : n.1 = 0 := this
          omega
        · have hr := (itree S).rank_par n m hp
          have hr' : n.1 = m.1 + 1 := hr
          exact ite_eq_left (by omega)
      have hcl : ∀ n : IHist S, n.1 < t → cN E r y j b n = cN E r y j a n := fun n hn => by
        unfold cN; rw [hainl n hn.le, show b n = a n from ite_eq_right (by omega)]
      have hct : ∀ n : IHist S, n.1 = t → cN E r y j b n = cN E r y j a n + a n * ε :=
        fun n hn => by
          unfold cN
          rw [hainl n hn.le, show b n = (1 - ε) * a n from ite_eq_left (by omega)]; ring
      have hcr : ∀ n : IHist S, t < n.1 → (1 + -1 * ε) * cN E r y j a n ≤ cN E r y j b n :=
        fun n hn => by
          have : cN E r y j b n = (1 + -1 * ε) * cN E r y j a n + ε * y j n := by
            unfold cN
            rw [hainr n hn, show b n = (1 - ε) * a n from ite_eq_left (by omega)]; ring
          rw [this]
          linarith [mul_nonneg h0.le (hy n)]
      have hbp : ∀ n, 0 < cN E r y j b n := fun n => by
        rcases lt_trichotomy n.1 t with hn | hn | hn
        · rw [hcl n hn]; exact h.pos n
        · rw [hct n hn]
          exact add_pos_of_pos_of_nonneg (h.pos n) (mul_nonneg (h.limits n).1 h0.le)
        · exact (mul_pos hq0 (h.pos n)).trans_le (hcr n hn)
      have hbl : Limits E j b := fun n => by
        have h2 := h.limits n
        rcases lt_or_ge n.1 t with hn | hn
        · rw [hainl n hn.le, show b n = a n from ite_eq_right (by omega)]; exact h2
        · rw [show b n = (1 - ε) * a n from ite_eq_left hn]
          refine ⟨mul_nonneg (by linarith) h2.1, fun hk => ?_⟩
          rcases hn.eq_or_lt with hn | hn
          · rw [hainl n hn.symm.le]
            nlinarith [h2.2 hk, mul_nonneg h0.le h2.1]
          · rw [hainr n hn]
            nlinarith [mul_le_mul_of_nonneg_left (h2.2 hk) (by linarith : (0 : ℝ) ≤ 1 - ε)]
      set q := (1 + -1 * ε) ^ (1 - σ) with hq
      have hq1 : 0 ≤ q - 1 := by
        have := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hq0 (by linarith)
          (by linarith : 1 - σ ≤ 0)
        linarith
      refine le_of_forall_pos_le_add fun η hη => ?_
      obtain ⟨N, h2, h3⟩ := ((wt_catch hu hσ h hbl hbp hη).and
        (eventually_ge_atTop (t + 1))).exists
      rw [dsum_split h3, dsum_split h3] at h2
      have e1 : ∀ f : IHist S → ℝ, dsum (t + 1) f = dsum t f + dat t f := fun f => by
        rw [dsum_eq, dsum_eq, sum_range_succ]
      have e2 : dsum t (wt E σ r y j b) = dsum t (wt E σ r y j a) := dsum_congr fun n hn => by
        unfold wt; rw [hcl n hn]
      have e3 : dat t (wt E σ r y j b)
          = dat t (fun n => E.π j n * (cN E r y j a n + a n * ε) ^ (1 - σ)) :=
        sum_congr rfl fun v _ => by unfold wt; rw [hct _ rfl]
      have e4 : dIco (t + 1) N (wt E σ r y j b) ≤ q * dIco (t + 1) N (wt E σ r y j a) := by
        unfold dIco
        rw [mul_sum]
        refine sum_le_sum fun m hm => ?_
        rw [mul_sum]
        refine sum_le_sum fun v _ => ?_
        have hm' := (mem_Ico.1 hm).1
        unfold wt
        have h5 := Real.rpow_le_rpow_of_nonpos (mul_pos hq0 (h.pos ⟨m, v⟩))
          (hcr ⟨m, v⟩ (by show t < m; omega)) (by linarith : 1 - σ ≤ 0)
        rw [Real.mul_rpow hq0.le (h.pos _).le] at h5
        have := mul_le_mul_of_nonneg_left h5 (hπ ⟨m, v⟩).le
        linarith
      have e5 := mul_le_mul_of_nonneg_left (dIco_le hw0 hP h3) hq1
      rw [e1, e1, e2, e3] at h2
      linarith
    -- divide by `ε` and let it go to zero
    have hd1 : HasDerivAt (fun x : ℝ => dat t (fun n => E.π j n * (cN E r y j a n + a n * x) ^ (1 - σ))
        + ((1 + -1 * x) ^ (1 - σ) - 1) * T)
        ((σ - 1) * (T - dat t fun n => mv E σ r y j a n * a n)) 0 := by
      have e : ∀ {c d : ℝ}, 0 < c → HasDerivAt (fun x : ℝ => (c + d * x) ^ (1 - σ))
          ((1 - σ) * c ^ (-σ) * d) 0 := fun {c d} hc => by
        have f1 : HasDerivAt (fun x : ℝ => c + d * x) d 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_mul d).const_add c
        have f2 := f1.rpow_const (p := 1 - σ) (Or.inl (by simpa using hc.ne'))
        simp only [mul_zero, add_zero, show 1 - σ - 1 = -σ by ring] at f2
        convert f2 using 1; ring
      have g1 : HasDerivAt (fun x : ℝ => ∑ v : Fin t → S, E.π j ⟨t, v⟩
          * (cN E r y j a ⟨t, v⟩ + a ⟨t, v⟩ * x) ^ (1 - σ))
          (∑ v : Fin t → S, E.π j ⟨t, v⟩ * ((1 - σ) * cN E r y j a ⟨t, v⟩ ^ (-σ) * a ⟨t, v⟩)) 0 :=
        HasDerivAt.fun_sum fun v _ => (e (h.pos ⟨t, v⟩)).const_mul _
      have g2 := (((e (c := 1) (d := -1) one_pos).sub_const 1).mul_const T)
      have e4 : ∑ v : Fin t → S, E.π j ⟨t, v⟩ * ((1 - σ) * cN E r y j a ⟨t, v⟩ ^ (-σ) * a ⟨t, v⟩)
          = (1 - σ) * dat t fun n => mv E σ r y j a n * a n := by
        unfold dat; rw [mul_sum]; exact sum_congr rfl fun v _ => by unfold mv; ring
      rw [e4] at g1
      rw [Real.one_rpow] at g2
      refine (g1.add g2).congr_deriv ?_
      ring
    have hD := deriv_nonneg_right hd1 (by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with x hx
      have h2 := hineq x hx
      have e0 : dat t (fun n => E.π j n * (cN E r y j a n + a n * 0) ^ (1 - σ))
          = dat t (wt E σ r y j a) := sum_congr rfl fun v _ => by
        show E.π j ⟨t, v⟩ * (cN E r y j a ⟨t, v⟩ + a ⟨t, v⟩ * 0) ^ (1 - σ) = _
        rw [mul_zero, add_zero]; rfl
      rw [e0]
      simpa using h2)
    have := nonneg_of_mul_nonneg_right hD hs
    linarith
  refine squeeze_zero (fun t => sum_nonneg fun v _ => mul_nonneg
    (mul_nonneg (hπ _).le (Real.rpow_nonneg (h.pos _).le _)) (h.limits _).1) key ?_
  have := (hP.comp (tendsto_add_atTop_nat 1)).const_sub P
  rwa [sub_self] at this

end Plan

/-! ## The core -/

section Core

variable [Fintype S] {W : VInf S I κ J} {lbar c : ℝ} {k : ℕ} {z : Plan (IHist S)}
  {a : I → IHist S → ℝ}

/-- The marginal value of a unit to household `j` at a node of the core: the
discount, the chance and marginal utility. -/
noncomputable def margin (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ)
    (j : I) (n : IHist S) : ℝ :=
  W.P.β j ^ n.1 * W.pr n * cN (W.house c) (W.r c z) (W.y c z) j (a j) n ^ (-W.σ j)

/-- **Saving at the margin**: what the older theorems asked of a household. -/
structure Margins (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ) (j : I) :
    Prop where
  /-- Where financing is open, a unit consumed is worth at least its return. -/
  up : ∀ n, W.kap n = 1 →
    ∑ s, W.r c z (ich n s) * margin W c z a j (ich n s) ≤ margin W c z a j n
  /-- Where it also carries claims, and financing is open next, the two are equal. -/
  equal : ∀ n, W.kap n = 1 → 0 < a j n → (∀ s, W.kap (ich n s) = 1) →
    margin W c z a j n = ∑ s, W.r c z (ich n s) * margin W c z a j (ich n s)
  /-- The value of the claims carried out at date `t` tends to zero. -/
  fade : Tendsto (fun t => dat t fun n => margin W c z a j n * a j n) atTop (𝓝 0)

/-- **The core's plans satisfy the conditions at the margin and at infinity
(PROVED).** Take any vote equilibrium of the core with no last date, with
capital and capacity above a floor and accounts that hold at every node. The
condition on owners who never work is the core's own. -/
theorem core_margins [W.Plain] [Nonempty S] (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hj : ∀ j, 0 < W.ℓ j ∨ W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1) {m0 : ℝ} (h1 : 0 < m0)
    (hmK : m0 ≤ W.P.K0) (h2 : 0 < c) (hv : W.VoteEq c z a) (hband : ∀ n, m0 ≤ z n 0)
    (hcap : ∀ n, c ≤ z n 1) (hn : ∀ n, NodeLinks (W.full c) z a n) (j : I) :
    Margins W c z a j := by
  have hd : 0 ≤ 1 - W.P.δ := by linarith [b.δ_lt_one]
  have hr : ∀ n, 0 ≤ W.r c z n := fun n => hd.trans (return_left b (hn n))
  have hB : Best (W.house c) (W.r c z) (W.y c z) j (a j) := ⟨hv.limits j, hv.pos j, hv.best j⟩
  have hπ : ∀ n, 0 < (W.house c).π j n := fun n =>
    mul_pos (pow_pos (b.reg.β_pos j) _) (ho.pr_pos n)
  have hσ := b.σ_gt_one j
  have hdep : (W.house c).dep ≤ 1 := b.δ_lt_one.le
  have hm : ∀ n, mv (W.house c) (W.σ j) (W.r c z) (W.y c z) j (a j) n = margin W c z a j n :=
    fun _ => rfl
  have hup : ∀ n, W.kap n = 1 →
      ∑ s, W.r c z (ich n s) * margin W c z a j (ich n s) ≤ margin W c z a j n := fun n hk => by
    have := saving_up (E := W.house c) (σ := W.σ j) rfl hσ rfl hdep hB (n := n)
      (Or.inl (by show W.kap n ≠ 0; rw [hk]; exact one_ne_zero))
    simpa only [hm] using this
  refine ⟨hup, fun n hk hp hnx => le_antisymm ?_ (hup n hk), ?_⟩
  · have := saving_down (E := W.house c) (σ := W.σ j) rfl hσ rfl hB (n := n) hp
      fun s => Or.inl (by show W.kap _ ≠ 0; rw [hnx s]; exact one_ne_zero)
    simpa only [hm] using this
  · set w := wLow W.toVData lbar m0 (min c (capTot W.P)) with hw
    have hw0 : 0 < w := mul_pos (sub_pos.2 b.wage_ok)
      (b.mreg.Y_pos (lt_min h2 (capTot_pos b.reg)) h1)
    have hy : ∀ n, W.ℓ j * w ≤ W.y c z j n := fun n =>
      (floor_of_band b ho h1 hmK h2 hv hband hcap hr j n).1
    have hyl0 : 0 ≤ W.ℓ j * w := mul_nonneg (b.ℓ_nonneg j) hw0.le
    obtain ⟨p, low, Q, hpl, hlow, hple, hQ⟩ := safe_plan b ho c (j := j) (yl := W.ℓ j * w)
      (fun h => mul_pos h hw0) hyl0 (hj j)
    have hcp : ∀ n, low n ≤ cN (W.house c) (W.r c z) (W.y c z) j p n := fun n =>
      hple n _ _ (return_left b (hn n)) (hy n)
    have hw0' : ∀ n, 0 ≤ (W.house c).π j n * low n ^ (1 - W.σ j) := fun n =>
      mul_nonneg (hπ n).le (Real.rpow_nonneg (hlow n).le _)
    have hfade := claims_fade (E := W.house c) (σ := W.σ j) rfl hσ hπ rfl
      (mul_nonneg (b.x0_nonneg j) b.reg.K0_pos.le) hB (fun n => hyl0.trans (hy n)) hpl
      (fun n => (hlow n).trans_le (hcp n)) (B := Q) fun N =>
        (dsum_mono' (fun n => mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (hlow n) (hcp n) (by linarith)) (hπ n).le) N).trans
          (dsum_le_lim hw0' hQ N)
    simpa only [hm] using hfade

end Core

/-! ## NEGATIVE -/

section Neg

/-- One household on a line of dates whose claims return nothing. It has one unit
of income at every date. -/
noncomputable def idleE : TreeEcon (IHist Unit) Unit where
  tr := itree Unit
  K0 := 1
  R := fun _ _ => 0
  y := fun _ _ _ => 1
  F0 := fun _ => 0
  π := fun _ n => (1 / 2) ^ n.1
  u := fun _ => crraE 2
  κ := fun _ => 1
  dep := 0

/-- **NEGATIVE: without claims carried out, the equality fails (PROVED).** Carrying
nothing is the best plan here. A unit consumed is worth one, and its return is
worth nothing. So `saving_down` needs the household to carry claims. -/
theorem corner_NEGATIVE : ∃ a : IHist Unit → ℝ,
    Best idleE (fun _ => 0) (fun _ _ => 1) () a ∧ (∀ n, a n = 0) ∧
      (∀ n s, idleE.κ (ich n s) ≠ 0) ∧
      ¬ mv idleE 2 (fun _ => 0) (fun _ _ => 1) () a ⟨0, Fin.elim0⟩
        ≤ ∑ s, (0 : ℝ) * mv idleE 2 (fun _ => 0) (fun _ _ => 1) () a (ich ⟨0, Fin.elim0⟩ s) := by
  have hc : ∀ (b : IHist Unit → ℝ) n, cN idleE (fun _ => 0) (fun _ _ => 1) () b n = 1 - b n :=
    fun b n => by unfold cN; ring
  refine ⟨fun _ => 0, ⟨fun n => ⟨le_rfl, fun h => absurd h one_ne_zero⟩, fun n => ?_,
    fun b hbl hbp ε hε => Eventually.of_forall fun N => ?_⟩, fun _ => rfl, fun _ _ => one_ne_zero, ?_⟩
  · rw [hc]; norm_num
  · refine le_trans (dsum_mono' (fun n => ?_) N) (le_add_of_nonneg_right hε.le)
    show (1 / 2 : ℝ) ^ n.1 * crraE 2 (cN idleE (fun _ => 0) (fun _ _ => 1) () b n)
      ≤ (1 / 2 : ℝ) ^ n.1 * crraE 2 (cN idleE (fun _ => 0) (fun _ _ => 1) () (fun _ => 0) n)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 := hbp n
    have h2 := (hbl n).1
    rw [hc] at h1 ⊢
    rw [hc, crraE_eq h1, crraE_eq (by norm_num)]
    unfold crraUtility
    have h3 : (1 : ℝ) ≤ (1 - b n) ^ (1 - 2 : ℝ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos h1 (by linarith) (by norm_num)
    have h4 : (1 - 0 : ℝ) ^ (1 - 2 : ℝ) = 1 := by rw [sub_zero, Real.one_rpow]
    rw [h4]
    norm_num at h3 ⊢
    linarith
  · simp only [zero_mul, sum_const_zero, not_le]
    unfold mv
    rw [hc]
    simp [idleE]

end Neg

end CoreMargins

#print axioms CoreMargins.saving_up
#print axioms CoreMargins.saving_down
#print axioms CoreMargins.claims_fade
#print axioms CoreMargins.core_margins
#print axioms CoreMargins.corner_NEGATIVE
