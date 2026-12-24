/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopHoursBlock
import CompleteLoopVoteBallot

/-!
# The vote on who pays the levy, when the levy lowers hours

**Status: PROVED.**

At each date households vote on the split `s` of the levy `lam`: the part
`s lam` is charged on capital income and `(1-s) lam` on wages. In
`CompleteLoopVoteBallot` output does not react to the split. Here households
choose their hours, so a higher levy on wages lowers hours, output, rent and
the return of that date. This file asks whether some split is still unbeaten.

## The answer

Yes, for every rule with a quota of at least one half, and with no condition
on the shape of payoffs. A household's wealth is

  `x_j · (capital income) + ℓ_j · (net pay less the cost of work + later pay)`.

Both incomes depend on the split in a way that need not have one peak. But
households differ only in how they mix the two. So they can be put in one
order, by `ℓ_j/(x_j + ℓ_j)`. Of two splits, those who gain from a change lie
on one side of anyone who does not. The best split of the weighted median
household is therefore unbeaten. This argument for voters who can be put in
one order is a known one. What is proved here is that it covers this economy.

## Results

- `two_income_unbeaten` (**PROVED**): with two kinds of income, any compact
  menu has an unbeaten option for a quota of at least one half.
- `split_vote_unbeaten` (**PROVED**): the vote on the split has an unbeaten
  outcome, at any capital, capacity and coming prices.
- `payS_path`, `vote_ranks_utility` (**PROVED**): at the split in force the
  payoff is the household's wealth on the path of `CompleteLoopHoursBlock`,
  and wealth ranks its utility from consumption net of the cost of work.
- `owner_best_split` (**PROVED**): when capacity binds, a household that lives
  on claims alone has one best split. It is where wages keep the share
  `(1-α-γ)(1-lam)/(1+1/ψ)` of output after the levy. The owner may want to pay
  part of the levy, because a levy on wages lowers hours and with them output
  and rent. With fixed hours it would want to pay none.
- `two_peaks` (**PROVED**): an owner's payoff can have two peaks, one with
  slack capacity and one where it binds. So the condition `hpay` of
  `CompleteLoopVoteBallot.ballot_limit` can fail here.
- `vote_witness` (**PROVED**, non-vacuity): an equilibrium path with chosen
  hours on which each date's split is the one unbeaten split. The owner holds
  the majority and chooses to pay a quarter of the levy.

## NEGATIVE

- `low_quota_NEGATIVE`: drop only "the quota is at least one half". In the
  witness economy with a quota of one third every split is beaten.

## Limits

- **OPEN: a whole path with voted splits, for every economy.** The unbeaten
  split exists at given capital, capacity and coming prices. The vote moves
  saving, so capital and prices have to be matched to the votes. The median
  household can have two best splits and jump from one to the other, so the
  fixed point argument of the votes branch does not carry over as it stands.
  `vote_witness` gives one economy only.
- Voters take coming returns, wages and votes as given.
- No household votes with negative claims (`hx`).
- Unbeaten is under `Carries`: some coalition decisive under the rule strictly
  prefers the other option. The unbeaten split need not be unique.
- The levy itself, its part by labour share and invested rent are given.
- Wealth does not change hours. The preference rules it out.
-/

namespace CompleteLoopHoursVote

open Finset Filter Topology
open Set (Icc)
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopRationed
open CompleteLoopVoteEconomy CompleteLoopHours CompleteLoopHoursMarket CompleteLoopHoursBlock
open CompleteLoopVoteHouseholds CompleteLoopVoteBallot
open CompleteLoopOneChain (utilC)

/-! ## Two kinds of income leave no cycle -/

section Line

variable {I M : Type*} [Fintype I] [Nonempty I] [TopologicalSpace M]

/-- Of two options, everyone who gains lies on one side of a voter who does not. -/
theorem one_side {x y x' y' p q : ℝ} (h : 0 < x + y) (h' : 0 < x' + y') (hm : x' * p + y' * q ≤ 0)
    (hi : 0 < x * p + y * q) :
    (p < q → y' / (x' + y') < y / (x + y)) ∧ (q ≤ p → y / (x + y) < y' / (x' + y')) := by
  have key : 0 < (y * x' - y' * x) * (q - p) := by
    have h1 := mul_pos hi h'
    have h2 := mul_nonneg (neg_nonneg.mpr hm) h.le
    nlinarith
  constructor
  · intro hpq
    rw [div_lt_div_iff₀ h' h]
    have := (mul_pos_iff_of_pos_right (sub_pos.mpr hpq)).mp key
    linarith
  · intro hpq
    rw [div_lt_div_iff₀ h h']
    by_contra hc
    have h1 : 0 ≤ y * x' - y' * x := by linarith
    linarith [mul_nonpos_of_nonneg_of_nonpos h1 (sub_nonpos.mpr hpq)]

/-- **An unbeaten option always exists when there are only two kinds of
income (PROVED).** The menu is any compact set and the two incomes `P` and
`W` are any continuous functions on it. Household `i` gets `x_i P + y_i W`.
With a quota of at least one half, some option is beaten by no other. No
single peak and no concavity is assumed. The option is the best one of the
weighted median household, ordered by `y_i / (x_i + y_i)`. -/
theorem two_income_unbeaten {A : Set M} (hA : IsCompact A) (hne : A.Nonempty) {P W : M → ℝ}
    (hP : ContinuousOn P A) (hW : ContinuousOn W A) {x y w : I → ℝ} (hxy : ∀ i, 0 < x i + y i)
    (hw : ∀ i, 0 ≤ w i) {q : ℝ} (hq : 1 / 2 ≤ q) :
    ∃ s ∈ A, ∀ s' ∈ A, ∀ S : Finset I, VotingPower.Decisive w q S →
      ¬ ∀ i ∈ S, x i * P s + y i * W s < x i * P s' + y i * W s' := by
  obtain ⟨m, hup, hdn⟩ :=
    InfiniteAmendmentCycles.weighted_median_exists (fun i => y i / (x i + y i)) w hw
  obtain ⟨s, hs, hmax⟩ := hA.exists_isMaxOn hne
    ((continuousOn_const (c := x m).mul hP).add (continuousOn_const (c := y m).mul hW))
  refine ⟨s, hs, fun s' hs' S hdec hall => ?_⟩
  have hm : x m * (P s' - P s) + y m * (W s' - W s) ≤ 0 := by
    have : x m * P s' + y m * W s' ≤ x m * P s + y m * W s := hmax hs'
    linarith
  have hside := fun i (hi : i ∈ S) => one_side (hxy i) (hxy m) hm
    (by linarith [hall i hi] : 0 < x i * (P s' - P s) + y i * (W s' - W s))
  have hbound : ∑ i ∈ S, w i ≤ (∑ i, w i) / 2 := by
    rcases lt_or_ge (P s' - P s) (W s' - W s) with h | h
    · exact (sum_le_sum_of_subset_of_nonneg (fun i hi =>
        mem_filter.mpr ⟨mem_univ i, (hside i hi).1 h⟩) fun i _ _ => hw i).trans hup
    · exact (sum_le_sum_of_subset_of_nonneg (fun i hi =>
        mem_filter.mpr ⟨mem_univ i, (hside i hi).2 h⟩) fun i _ _ => hw i).trans hdn
  have h0 : 0 ≤ ∑ i, w i := sum_nonneg fun i _ => hw i
  have hd : q * ∑ i, w i < ∑ i ∈ S, w i := hdec
  nlinarith

end Line

/-! ## The vote on the split of the levy -/

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

section Defs

variable (E : HEcon I κ J) (K C lam η inv : ℝ)

/-- Capital income when the part `s` of the levy `lam` is on capital income
and the rest is on wages. Output and rent are those of the hours households
choose at that wage levy. -/
noncomputable def capS (s : ℝ) : ℝ :=
  (E.P.α - s * lam) * YM E K C ((1 - s) * lam) + (rentM E K C ((1 - s) * lam) - inv)
    + (1 - E.P.δ) * K

/-- Net pay less the cost of work, at the split `s`. -/
noncomputable def netS (s : ℝ) : ℝ :=
  ((1 - E.P.α - E.P.γ - (1 - s) * lam) / (1 + E.ψ) - η) * YM E K C ((1 - s) * lam)

/-- **Household `j`'s lifetime wealth at the split `s`**, net of the cost of
work, when it holds the share `x j` of claims. `Hu` is all households' human
wealth from the next date on. -/
noncomputable def payS (Hu : ℝ) (x : I → ℝ) (s : ℝ) (j : I) : ℝ :=
  x j * capS E K C lam inv s + ell E j * (netS E K C lam η s + Hu)

end Defs

section Vote

variable {E : HEcon I κ J} (H : HReg E) {K C lam η inv : ℝ} (hK : 0 < K) (hC : 0 < C)
  (hl : 0 ≤ lam) (hl1 : lam < 1 - E.P.α - E.P.γ)
include H hK hC hl hl1

omit H hK hC [DecidableEq I] in
theorem split_dom {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 ≤ (1 - s) * lam ∧ (1 - s) * lam < 1 - E.P.α - E.P.γ :=
  ⟨mul_nonneg (by linarith [hs.2]) hl, lt_of_le_of_lt (by nlinarith [hs.1]) hl1⟩

omit [DecidableEq I] in
theorem incomes_cont : ContinuousOn (capS E K C lam inv) (Icc 0 1) ∧
    ContinuousOn (netS E K C lam η) (Icc 0 1) := by
  have hin : ContinuousOn (fun s : ℝ => ((K, C, (1 - s) * lam) : ℝ × ℝ × ℝ)) (Icc 0 1) := by
    fun_prop
  have hm : Set.MapsTo (fun s : ℝ => ((K, C, (1 - s) * lam) : ℝ × ℝ × ℝ)) (Icc 0 1) (Dom E) :=
    fun s hs => ⟨hK, hC, split_dom hl hl1 hs⟩
  have hY : ContinuousOn (fun s => YM E K C ((1 - s) * lam)) (Icc 0 1) := by
    have := (YM_contOn H).comp hin hm
    simpa only [Function.comp_def] using this
  have hr : ContinuousOn (fun s => rentM E K C ((1 - s) * lam)) (Icc 0 1) := by
    have := (rentM_contOn H).comp hin hm
    simpa only [Function.comp_def] using this
  constructor
  · unfold capS
    exact (((by fun_prop : Continuous fun s : ℝ => E.P.α - s * lam).continuousOn.mul hY).add
      (hr.sub continuousOn_const)).add continuousOn_const
  · unfold netS
    exact ((by fun_prop : Continuous fun s : ℝ =>
      (1 - E.P.α - E.P.γ - (1 - s) * lam) / (1 + E.ψ) - η).continuousOn.mul hY)

/-- **The vote on the split has an unbeaten outcome although the levy moves
hours (PROVED).** Capital, capacity and coming prices are given. Any rule
with a quota of at least one half has a split that no other split carries
against. Households hold no negative claims. No single peak is assumed. -/
theorem split_vote_unbeaten [Nonempty I] (Hu : ℝ) {x : I → ℝ} (hx : ∀ j, 0 ≤ x j)
    (hown : ∀ j, 0 < x j + ell E j) (rule : VotingRulesOnMenu.VotingRule I)
    (hq : 1 / 2 ≤ rule.quota) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      ¬ Carries rule x (payS E K C lam η inv Hu x) s' s := by
  obtain ⟨h1, h2⟩ := incomes_cont H hK hC hl hl1 (η := η) (inv := inv)
  obtain ⟨s, hs, h⟩ := two_income_unbeaten (isCompact_Icc) ⟨0, by norm_num⟩ h1
    (h2.add (continuousOn_const (c := Hu))) hown (rule.weights_nonneg x hx) hq
  exact ⟨s, hs, fun s' hs' ⟨S, hdec, hpref⟩ => h s' hs' S hdec hpref⟩

end Vote

/-! ## The payoff is the household's wealth, and wealth ranks utility -/

section Path

variable {E : HEcon I κ J} (H : HReg E) {p : Paths} {k : ℝ} (G : PHyp E p k) {u : ℕ → ℝ}
include H G

omit [DecidableEq I] in
/-- **At the split in force the payoff is the household's wealth on the path
(PROVED).** -/
theorem payS_path [Nonempty I] {lam s : ℕ → ℝ} (hτ : ∀ t, p.τ t = (1 - s t) * lam t)
    (hκ : ∀ t, p.κ t = s t * lam t) (t : ℕ) (j : I) :
    payS E (p.K t) (p.C t) (lam t) (p.η t) (p.inv t) (Hw (blk E p) u t - netInc E p t)
      (fun j => Fj (blk E p) u j t / p.K t) (s t) j
      = th (blk E p) (u 0) j t * Om (blk E p) u t := by
  have B := blk_hyp H G
  have hc : capS E (p.K t) (p.C t) (lam t) (p.inv t) (s t) = capInc E p t := by
    unfold capS capInc Yt rt; rw [hτ, hκ]
  have hn : netS E (p.K t) (p.C t) (lam t) (p.η t) (s t) = netInc E p t := by
    unfold netS netInc Yt; rw [hτ]
  have hR := R_Fj (u := u) B j t
  have hR' : (blk E p).R t = capInc E p t / p.K t := rfl
  have hℓ : (blk E p).ℓ j = ell E j := rfl
  rw [hR', hℓ] at hR
  unfold payS
  rw [hc, hn]
  have e : Fj (blk E p) u j t / p.K t * capInc E p t
      = capInc E p t / p.K t * Fj (blk E p) u j t := by ring
  rw [e, hR]
  ring

end Path

section Utility

omit [DecidableEq I] in
/-- Later consumption net of the cost of work is wealth today times a number that does not
depend on wealth. -/
theorem plan_scales [Nonempty I] {B : HBlock I} {k : ℝ} (HB : BHyp B k) {u : ℕ → ℝ}
    (hu : IsBlockEq B u) (j : I) (t s : ℕ) :
    cj B u j (t + s) = th B (u 0) j t * Om B u t
      * ((1 - phi B j (t + s)) * ∏ r ∈ range s, phi B j (t + r) * B.R (t + r + 1)) := by
  have e : ∀ s, th B (u 0) j (t + s) * Om B u (t + s)
      = th B (u 0) j t * Om B u t * ∏ r ∈ range s, phi B j (t + r) * B.R (t + r + 1) := by
    intro s
    induction s with
    | zero => simp
    | succ s ih => rw [← add_assoc, Omj_succ HB hu j (t + s), ih, prod_range_succ]; ring
  unfold cj
  rw [e]; ring

/-- CRRA utility rises strictly with its argument. -/
theorem crra_strict {σ a b : ℝ} (hσ : σ ≠ 1) (ha : 0 < a) (hab : a < b) :
    CrraGeneralSigma.crraUtility σ a < CrraGeneralSigma.crraUtility σ b := by
  unfold CrraGeneralSigma.crraUtility
  rcases lt_or_gt_of_ne hσ with h | h
  · exact div_lt_div_of_pos_right (by linarith [Real.rpow_lt_rpow ha.le hab (sub_pos.mpr h)])
      (sub_pos.mpr h)
  · exact div_lt_div_of_neg_of_lt (sub_neg.mpr h)
      (by linarith [Real.rpow_lt_rpow_of_neg ha hab (sub_neg.mpr h)])

/-- **Wealth ranks utility (PROVED).** Of two plans that are the same
multiples of wealth, the one with more wealth is better. -/
theorem utility_ranks {σ β : ℝ} (hσ : σ ≠ 1) (hβ : 0 < β) {m : ℕ → ℝ} (hm : ∀ t, 0 < m t) {T : ℕ}
    (hT : 0 < T) {w w' : ℝ} (hw : 0 < w) (hw' : 0 < w') :
    utilC σ β (fun t => w * m t) T < utilC σ β (fun t => w' * m t) T ↔ w < w' := by
  have key : ∀ {a b : ℝ}, 0 < a → a < b →
      utilC σ β (fun t => a * m t) T < utilC σ β (fun t => b * m t) T := by
    intro a b ha hab
    unfold utilC
    exact sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hT.ne') fun t _ =>
      mul_lt_mul_of_pos_left (crra_strict hσ (mul_pos ha (hm t))
        (mul_lt_mul_of_pos_right hab (hm t))) (pow_pos hβ t)
  refine ⟨fun h => ?_, key hw⟩
  by_contra hc
  rcases (not_lt.mp hc).eq_or_lt with he | hlt
  · rw [he] at h; exact lt_irrefl _ h
  · exact lt_asymm h (key hw' hlt)

omit [DecidableEq I] in
/-- **A household's vote is its utility (PROVED).** Take its plan on the path
from date `t` on, as multiples of its wealth at `t`. At the split in force
those multiples give its plan net of the cost of work. Between two splits that
leave it positive wealth, it gets more utility from that plan, over any
horizon, exactly at the split with the higher payoff. -/
theorem vote_ranks_utility [Nonempty I] {E : HEcon I κ J} (H : HReg E) {p : Paths} {k : ℝ}
    (G : PHyp E p k) {u : ℕ → ℝ} (hu : IsBlockEq (blk E p) u) {lam s : ℕ → ℝ}
    (hτ : ∀ t, p.τ t = (1 - s t) * lam t) (hκ : ∀ t, p.κ t = s t * lam t) (t : ℕ) (j : I) :
    ∃ m : ℕ → ℝ, (∀ r, 0 < m r) ∧
      (∀ r, payS E (p.K t) (p.C t) (lam t) (p.η t) (p.inv t) (Hw (blk E p) u t - netInc E p t)
        (fun j => Fj (blk E p) u j t / p.K t) (s t) j * m r = cj (blk E p) u j (t + r)) ∧
      ∀ {T : ℕ}, 0 < T → ∀ {o o' : ℝ},
        0 < payS E (p.K t) (p.C t) (lam t) (p.η t) (p.inv t) (Hw (blk E p) u t - netInc E p t)
          (fun j => Fj (blk E p) u j t / p.K t) o j →
        0 < payS E (p.K t) (p.C t) (lam t) (p.η t) (p.inv t) (Hw (blk E p) u t - netInc E p t)
          (fun j => Fj (blk E p) u j t / p.K t) o' j →
        (utilC (E.σ j) (E.P.β j) (fun r => payS E (p.K t) (p.C t) (lam t) (p.η t) (p.inv t)
            (Hw (blk E p) u t - netInc E p t) (fun j => Fj (blk E p) u j t / p.K t) o j * m r) T
          < utilC (E.σ j) (E.P.β j) (fun r => payS E (p.K t) (p.C t) (lam t) (p.η t) (p.inv t)
            (Hw (blk E p) u t - netInc E p t) (fun j => Fj (blk E p) u j t / p.K t) o' j * m r) T
        ↔ payS E (p.K t) (p.C t) (lam t) (p.η t) (p.inv t) (Hw (blk E p) u t - netInc E p t)
            (fun j => Fj (blk E p) u j t / p.K t) o j
          < payS E (p.K t) (p.C t) (lam t) (p.η t) (p.inv t) (Hw (blk E p) u t - netInc E p t)
            (fun j => Fj (blk E p) u j t / p.K t) o' j) := by
  have B := blk_hyp H G
  have hm : ∀ r, 0 < (1 - phi (blk E p) j (t + r))
      * ∏ i ∈ range r, phi (blk E p) j (t + i) * (blk E p).R (t + i + 1) := fun r => by
    refine mul_pos ?_ (prod_pos fun i _ => mul_pos (phi_pos B j _) (R_pos B _))
    have h1 := cj_pos B hu j (t + r)
    exact (mul_pos_iff_of_pos_right (Omj_pos B hu j (t + r))).mp h1
  refine ⟨_, hm, fun r => ?_, fun hT _ _ h h' =>
    utility_ranks (G.path j).σ_ne_one (H.reg.β_pos j) hm hT h h'⟩
  rw [payS_path H G hτ hκ, plan_scales B hu]

end Utility

/-! ## What an owner wants -/

/-- `x^p (A - x)` is largest at `p A / (1 + p)` and only there. -/
theorem power_peak {p A x : ℝ} (hp : 0 < p) (hA : 0 < A) (hx : 0 < x) (hne : x ≠ p * A / (1 + p)) :
    x ^ p * (A - x) < (p * A / (1 + p)) ^ p * (A - p * A / (1 + p)) := by
  have h1 : 0 < 1 + p := by linarith
  set x0 := p * A / (1 + p) with hx0
  have h0 : 0 < x0 := div_pos (mul_pos hp hA) h1
  have hz : 0 < x / x0 := div_pos hx h0
  have hz1 : x / x0 ≠ 1 := fun h => hne ((div_eq_one_iff_eq h0.ne').mp h)
  have hlog := Real.log_lt_sub_one_of_pos hz hz1
  have hexp : 1 - p * Real.log (x / x0) ≤ (x / x0) ^ (-p) := by
    rw [Real.rpow_def_of_pos hz]
    have := Real.add_one_le_exp (Real.log (x / x0) * -p)
    linarith
  have hzp := Real.rpow_pos_of_pos hz p
  have h2 : (x / x0) ^ p * (1 + p - p * (x / x0)) < 1 := by
    have h3 : 1 + p - p * (x / x0) < (x / x0) ^ (-p) := by nlinarith
    calc _ < (x / x0) ^ p * (x / x0) ^ (-p) := mul_lt_mul_of_pos_left h3 hzp
      _ = 1 := by rw [← Real.rpow_add hz]; simp
  have e1 : x ^ p = x0 ^ p * (x / x0) ^ p := by
    rw [← Real.mul_rpow h0.le hz.le, mul_div_cancel₀ _ h0.ne']
  have e2 : A - x = A / (1 + p) * (1 + p - p * (x / x0)) := by
    rw [hx0]; field_simp
  have e3 : A - x0 = A / (1 + p) := by rw [hx0]; field_simp; ring
  rw [e1, e2, e3]
  have hc := mul_pos (Real.rpow_pos_of_pos h0 p) (div_pos hA h1)
  calc _ = x0 ^ p * (A / (1 + p)) * ((x / x0) ^ p * (1 + p - p * (x / x0))) := by ring
    _ < x0 ^ p * (A / (1 + p)) * 1 := mul_lt_mul_of_pos_left h2 hc
    _ = _ := by ring

section Owner

variable {E : HEcon I κ J} (H : HReg E) {K C lam inv : ℝ} (hK : 0 < K) (hC : 0 < C)
  (hl : 0 < lam) (hl1 : lam < 1 - E.P.α - E.P.γ)
  (hb : C ≤ computeAt (atL E.P (NM E K C lam)) K)
include H hK hC hl hl1 hb

omit [DecidableEq I] in
/-- If capacity binds when the whole levy is on wages, it binds at every split. -/
theorem binds_all [DecidableEq J] {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    C ≤ computeAt (atL E.P (NM E K C ((1 - s) * lam))) K := by
  obtain ⟨h0, h1⟩ := split_dom hl.le hl1 hs
  have hN : NM E K C lam ≤ NM E K C ((1 - s) * lam) := by
    rcases hs.1.eq_or_lt with h | h
    · rw [← h]; simp
    · exact (levy_moves_hours H hK hC h0 (by nlinarith) hl1).1.le
  refine hb.trans ?_
  have hNl := NM_pos H hK hC hl.le hl1
  have hu : 0 < uc E.P := H.reg.unitCost_pos
  refine Real.rpow_le_rpow (div_pos (mul_pos H.reg.γ_pos
    (bse_pos (atL_regular H.reg hNl) hK)) hu).le ?_
    (one_div_pos.mpr (by linarith [H.reg.γ_lt_one] : 0 < 1 - E.P.γ)).le
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (base_mono_N H.reg (one_sub_ag_pos H).le hK hNl hN) H.reg.γ_pos.le) hu.le

omit [DecidableEq I] in
/-- When capacity binds, output is a power of the wage share net of the levy. -/
theorem YM_power [DecidableEq J] : ∃ c, 0 < c ∧ ∀ s ∈ Icc (0 : ℝ) 1, YM E K C ((1 - s) * lam)
    = c * (1 - E.P.α - E.P.γ - (1 - s) * lam) ^ (r2 E.P / (qx E - r2 E.P)) := by
  have hT := Real.rpow_pos_of_pos (Th_pos H) (1 / E.ψ)
  have hD := D2_pos (atCap_regular H.reg hC)
  have hd : 0 < qx E - r2 E.P := sub_pos.mpr (r2_lt H)
  set T := Th E ^ (1 / E.ψ) with hTd
  refine ⟨(T * D2 (atCap E.P C)) ^ (1 / (qx E - r2 E.P) * qx E) / T
    * K ^ (E.P.α * qx E / (qx E - r2 E.P)), mul_pos (div_pos (Real.rpow_pos_of_pos
      (mul_pos hT hD) _) hT) (Real.rpow_pos_of_pos hK _), fun s hs => ?_⟩
  obtain ⟨h0, h1⟩ := split_dom hl.le hl1 hs
  rw [YM_binding H hK hC h0 h1 (binds_all H hK hC hl hl1 hb hs)]
  have hν : 0 < 1 - E.P.α - E.P.γ - (1 - s) * lam := by linarith
  have hg : gK (mkt E C ((1 - s) * lam)) = T * (1 - E.P.α - E.P.γ - (1 - s) * lam) := rfl
  rw [hg]
  set ν := 1 - E.P.α - E.P.γ - (1 - s) * lam
  rw [show T * ν * D2 (atCap E.P C) = (T * D2 (atCap E.P C)) * ν by ring,
    Real.mul_rpow (mul_pos hT hD).le hν.le,
    show 1 / (qx E - r2 E.P) * qx E = r2 E.P / (qx E - r2 E.P) + 1 by field_simp; ring,
    Real.rpow_add_one hν.ne']
  field_simp

omit [DecidableEq I] in
/-- **The owner's best split when capacity binds (PROVED).** A household that
lives on claims alone ranks splits by capital income. Its one best split `s0`
is the one at which wages keep the share `(1-α-γ)(1-lam)/q` of output after
the levy, with `q = 1 + 1/ψ`. When that share lies strictly between
`1-α-γ-lam` and `1-α-γ`, the owner wants to pay a part of the levy, and not
all of it. With fixed hours it would want to pay none. -/
theorem owner_best_split [DecidableEq J] {s0 : ℝ} (h0 : s0 ∈ Icc (0 : ℝ) 1)
    (he : 1 - E.P.α - E.P.γ - (1 - s0) * lam = r2 E.P * (1 - lam) / qx E)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hne : s ≠ s0) :
    capS E K C lam inv s < capS E K C lam inv s0 := by
  obtain ⟨c, hc, hY⟩ := YM_power H hK hC hl hl1 hb
  have hq := qx_gt H
  have hr : 0 < r2 E.P := one_sub_ag_pos H
  have hd : 0 < qx E - r2 E.P := sub_pos.mpr (r2_lt H)
  have hA : 0 < 1 - lam := by linarith [H.reg.α_pos, H.reg.γ_pos]
  set p := r2 E.P / (qx E - r2 E.P) with hp
  have hp0 : 0 < p := div_pos hr hd
  have hpk : r2 E.P * (1 - lam) / qx E = p * (1 - lam) / (1 + p) := by
    have : qx E ≠ 0 := by linarith
    rw [hp]; field_simp; ring
  have form : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → capS E K C lam inv s
      = c * ((1 - E.P.α - E.P.γ - (1 - s) * lam) ^ p
        * (1 - lam - (1 - E.P.α - E.P.γ - (1 - s) * lam)))
        - uc E.P * C - inv + (1 - E.P.δ) * K := by
    intro s hs
    obtain ⟨h1, h2⟩ := split_dom hl.le hl1 hs
    have hrent : rentM E K C ((1 - s) * lam)
        = E.P.γ * YM E K C ((1 - s) * lam) - uc E.P * C := by
      rw [YM_eq_outC H hK hC h1 h2]
      show E.P.γ * _ - uc E.P * min (computeAt (atL E.P (NM E K C ((1 - s) * lam))) K) C = _
      rw [min_eq_right (binds_all H hK hC hl hl1 hb hs)]
    unfold capS
    rw [hrent, hY s hs]; ring
  have hν : 0 < 1 - E.P.α - E.P.γ - (1 - s) * lam := by
    linarith [(split_dom hl.le hl1 hs).2]
  have hne' : 1 - E.P.α - E.P.γ - (1 - s) * lam ≠ p * (1 - lam) / (1 + p) := by
    rw [← hpk, ← he]
    intro h
    exact hne (mul_right_cancel₀ hl.ne' (by linarith))
  have := mul_lt_mul_of_pos_left (power_peak hp0 hA hν hne') hc
  rw [form hs, form h0, he, hpk]
  linarith

end Owner

/-! ## Numbers at capital one -/

section Numbers

/-- At capital one, the levy rates below labour's share. -/
theorem wroom {τ : ℝ} (h : τ < 1 / 4) : τ < 1 - witM.P.α - witM.P.γ := by
  show τ < 1 - witP.α - witP.γ
  norm_num [witP]; linarith

theorem wrent {C τ : ℝ} (hC : 0 < C) (h0 : 0 ≤ τ) (h1 : τ < 1 / 4) : rentM witM 1 C τ
    = 1 / 2 * YM witM 1 C τ - 6 * min (computeAt (atL witP (NM witM 1 C τ)) 1) C := by
  have hu : uc witP = 6 := by norm_num [uc, JointComputeFactorChoice.unitCost, witP]
  rw [YM_eq_outC witM_reg one_pos hC h0 (wroom h1), ← hu]
  rfl

/-- Capital income in the witness economy, with a levy of a fifth of output
and no invested rent. -/
theorem wcap {C : ℝ} (s : ℝ) : capS witM 1 C (1 / 5) 0 s
    = (1 / 4 - s * (1 / 5)) * YM witM 1 C ((1 - s) * (1 / 5))
      + rentM witM 1 C ((1 - s) * (1 / 5)) + 1 / 2 := by
  unfold capS
  rw [show witM.P.α = 1 / 4 from rfl, show witM.P.δ = 1 / 2 from rfl]
  ring

/-- With compute at `b^{1/2}` below capacity there is no rent. -/
theorem wslack {C τ b : ℝ} (hC : 0 < C) (hN : NM witM 1 C τ = b)
    (hb : 0 < b) (h : b ^ (1 / 2 : ℝ) ≤ C) : rentM witM 1 C τ = 0 := by
  have hN' : 0 < NM witM 1 C τ := by rw [hN]; exact hb
  refine rentC_slack (atL_regular witM_reg.reg hN') (αγ_lt witM_reg) hC one_pos ?_
  show computeAt (atL witP (NM witM 1 C τ)) 1 ≤ C
  rw [hN, witM_compute hb]; exact h

end Numbers

/-! ## Two peaks -/

/-- **An owner's ranking of splits can have two peaks (PROVED).** Capital is
one, capacity `9/10` and the levy a fifth of output. Capital income is lower
at the split `329/1600` than at `1/8` and than at `1/4`. Below that split
capacity is slack, and above it capacity binds. So the owner's payoff has no
supporting line there, which is what `CompleteLoopVoteBallot.ballot_limit`
asks of payoffs (its `hpay`). With fixed hours the payoff is linear in the
split. -/
theorem two_peaks :
    capS witM 1 (9 / 10) (1 / 5) 0 (329 / 1600) < capS witM 1 (9 / 10) (1 / 5) 0 (1 / 8) ∧
    capS witM 1 (9 / 10) (1 / 5) 0 (329 / 1600) < capS witM 1 (9 / 10) (1 / 5) 0 (1 / 4) ∧
    ¬ ∃ d : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, capS witM 1 (9 / 10) (1 / 5) 0 s
      - capS witM 1 (9 / 10) (1 / 5) 0 (329 / 1600) ≤ (s - 329 / 1600) * d := by
  have hC : (0 : ℝ) < 9 / 10 := by norm_num
  -- the split 1/8: labour is `a²` and output `12 a`, with `a³ = 3/5`
  obtain ⟨a, ha, ha3⟩ : ∃ a : ℝ, 0 < a ∧ a ^ 3 = 3 / 5 :=
    ⟨(3 / 5) ^ (1 / 3 : ℝ), by positivity, by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num⟩
  have ha1 : 1671 / 2000 < a := by
    by_contra h
    have := pow_le_pow_left₀ ha.le (not_lt.mp h) 3
    rw [ha3] at this; norm_num at this
  have ha9 : a ≤ 9 / 10 := by
    by_contra h
    have := pow_lt_pow_left₀ (not_le.mp h) (by norm_num) (three_ne_zero)
    rw [ha3] at this; norm_num at this
  have haa : (a ^ 2) ^ (1 / 2 : ℝ) = a := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq ha.le]
  have quart : ∀ {x : ℝ}, 0 < x → (x ^ 2) ^ (1 / 4 : ℝ) = x ^ (1 / 2 : ℝ) := fun {x} hx => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  have v1 : capS witM 1 (9 / 10) (1 / 5) 0 (1 / 8) = 27 / 10 * a + 1 / 2 := by
    obtain ⟨n, y⟩ := witM_point (C := 9 / 10) (τ := (1 - 1 / 8) * (1 / 5)) (b := a ^ 2)
      (y := 12 * a) hC (by positivity) (by norm_num) (by norm_num) (by
        rw [haa, quart ha, min_eq_left]
        have h1 : a ≤ (9 / 10 : ℝ) ^ (1 / 2 : ℝ) * a ^ (1 / 2 : ℝ) := by
          calc a = a ^ (1 / 2 : ℝ) * a ^ (1 / 2 : ℝ) := by
                rw [← Real.rpow_add ha]; norm_num
            _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha.le ha9 (by norm_num))
                (Real.rpow_nonneg ha.le _)
        linarith) (by
        have : (a ^ 2) ^ 2 = a ^ 3 * a := by ring
        rw [this, ha3]; ring)
    rw [wcap, wslack hC n (by positivity) (by rw [haa]; exact ha9), y]
    ring
  -- the split 329/1600: labour is `81/100` and output `54/5`, where capacity just binds
  have h9 : ((81 / 100 : ℝ)) ^ (1 / 2 : ℝ) = 9 / 10 := by
    rw [← Real.sqrt_eq_rpow, show (81 / 100 : ℝ) = (9 / 10) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have v2 : capS witM 1 (9 / 10) (1 / 5) 0 (329 / 1600) = 225585 / 100000 + 1 / 2 := by
    obtain ⟨n, y⟩ := witM_point (C := 9 / 10) (τ := (1 - 329 / 1600) * (1 / 5)) (b := 81 / 100)
      (y := 54 / 5) hC (by norm_num) (by norm_num) (by norm_num) (by
        have hq : ((81 / 100 : ℝ)) ^ (1 / 4 : ℝ) = (9 / 10) ^ (1 / 2 : ℝ) := by
          rw [show (81 / 100 : ℝ) = (9 / 10) ^ 2 by norm_num, quart (by norm_num)]
        rw [h9, hq, mul_assoc, ← Real.rpow_add (by norm_num)]
        norm_num) (by norm_num)
    rw [wcap, wslack hC n (by norm_num) h9.le, y]
    norm_num
  -- the split 1/4: capacity binds, labour is `g²` with `g^7 = 72/125`
  obtain ⟨g, hg, hg7⟩ : ∃ g : ℝ, 0 < g ∧ g ^ 7 = 72 / 125 :=
    ⟨(72 / 125) ^ (1 / 7 : ℝ), by positivity, by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num⟩
  have hg1 : 9241 / 10000 < g := by
    by_contra h
    have := pow_le_pow_left₀ hg.le (not_lt.mp h) 7
    rw [hg7] at this; norm_num at this
  have v3 : 7 / 10 * (15 * g ^ 4) - 54 / 10 + 1 / 2
      ≤ capS witM 1 (9 / 10) (1 / 5) 0 (1 / 4) := by
    have hs9 := Real.rpow_pos_of_pos hC (1 / 2)
    have hs2 : ((9 / 10 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 9 / 10 := by
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hC.le]
    have hgs := Real.rpow_pos_of_pos hg (1 / 2)
    have hgs2 : (g ^ (1 / 2 : ℝ)) ^ 2 = g := by rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hg.le]
    have e1 : (4 / 5 : ℝ) * (9 / 10 : ℝ) ^ (1 / 2 : ℝ) * g ^ (1 / 2 : ℝ) = g ^ 4 := by
      refine (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp ?_
      rw [mul_pow, mul_pow, hs2, hgs2, show (g ^ 4) ^ 2 = g ^ 7 * g by ring, hg7]; norm_num
    have e2 : (g ^ 2) ^ (1 / 2 : ℝ) = g := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hg.le]
    have hle : 15 * g ^ 4 ≤ 12 * g := by
      have : (g ^ 4) ^ 2 ≤ (4 / 5 * g) ^ 2 := by
        have h2 : 9 / 10 * g ≤ g ^ 2 := by nlinarith
        have h3 : (g ^ 4) ^ 2 = 72 / 125 * g := by rw [← hg7]; ring
        rw [h3]; nlinarith
      have := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp this
      linarith
    obtain ⟨n, y⟩ := witM_point (C := 9 / 10) (τ := (1 - 1 / 4) * (1 / 5)) (b := g ^ 2)
      (y := 15 * g ^ 4) hC (by positivity) (by norm_num) (by norm_num) (by
        rw [e2, quart hg, mul_assoc, show (9 / 10 : ℝ) ^ (1 / 2 : ℝ) * g ^ (1 / 2 : ℝ)
          = 5 / 4 * g ^ 4 by linarith, min_eq_right (by linarith)]
        ring) (by ring)
    rw [wcap, wrent hC (by norm_num) (by norm_num), y]
    have := min_le_right (computeAt (atL witP (NM witM 1 (9 / 10) ((1 - 1 / 4) * (1 / 5)))) 1)
      (9 / 10 : ℝ)
    linarith
  have hg4 : (9241 / 10000 : ℝ) ^ 4 < g ^ 4 := pow_lt_pow_left₀ hg1 (by norm_num) (by norm_num)
  have c1 : capS witM 1 (9 / 10) (1 / 5) 0 (329 / 1600)
      < capS witM 1 (9 / 10) (1 / 5) 0 (1 / 8) := by rw [v1, v2]; linarith
  have c2 : capS witM 1 (9 / 10) (1 / 5) 0 (329 / 1600)
      < capS witM 1 (9 / 10) (1 / 5) 0 (1 / 4) := by
    refine lt_of_lt_of_le ?_ v3
    rw [v2]; norm_num at hg4; linarith
  refine ⟨c1, c2, fun ⟨d, hd⟩ => ?_⟩
  have h1 := hd (1 / 8) (by norm_num)
  have h2 := hd (1 / 4) (by norm_num)
  have hd1 : d < 0 := by nlinarith
  nlinarith

/-! ## Witness: a voted split at every date of an equilibrium path -/

section Witness

/-- The economy of `witM` in which the owner, who cannot work, holds three
fifths of claims. Patience is that at which capital stays at one. -/
noncomputable def witV : HEcon (Fin 3) (Fin 1) (Fin 1) :=
  { witM with P := { witP with β := fun _ => 1024 / 1109, x0 := ![3 / 5, 1 / 5, 1 / 5] } }

theorem witV_reg : HReg witV :=
  { reg :=
      { β_pos := fun _ => by norm_num [witV]
        A_pos := witP_regular.A_pos
        α_pos := witP_regular.α_pos
        α_lt_one := witP_regular.α_lt_one
        δ_le_one := witP_regular.δ_le_one
        K0_pos := witP_regular.K0_pos
        x0_pos := fun i => by fin_cases i <;> norm_num [witV]
        x0_sum := by norm_num [witV, Fin.sum_univ_three]
        Lbar_pos := witP_regular.Lbar_pos
        γ_pos := witP_regular.γ_pos
        γ_lt_one := witP_regular.γ_lt_one
        unitCost_pos := witP_regular.unitCost_pos
        cap_nonneg := witP_regular.cap_nonneg
        cap_pos := witP_regular.cap_pos }
    δ_nonneg := witM_reg.δ_nonneg
    ψ_pos := witM_reg.ψ_pos
    e_nonneg := witM_reg.e_nonneg
    works := witM_reg.works
    χ_pos := witM_reg.χ_pos
    τ_nonneg := witM_reg.τ_nonneg
    wage_room := witM_reg.wage_room }

/-- The capacity of the witness. -/
noncomputable def wC : ℝ := 25 / 2048

/-- Capital one, scarce capacity, and a levy of a fifth of output, a quarter
of it on capital income. -/
noncomputable def votePaths : Paths where
  K := fun _ => 1
  C := fun _ => wC
  τ := fun _ => 3 / 20
  κ := fun _ => 1 / 20
  η := fun _ => 0
  inv := fun _ => 0

theorem wC_pos : 0 < wC := by norm_num [wC]

theorem ell_wit : ell witM = ![0, 1 / 5, 4 / 5] := witH_ell _ _

/-- Capacity binds even with the whole levy on wages. -/
theorem wbind : wC ≤ computeAt (atL witM.P (NM witM 1 wC (1 / 5))) 1 := by
  have hl : (1 / 5 : ℝ) < 1 - witM.P.α - witM.P.γ := wroom (by norm_num)
  have H' := mkt_reg witM_reg wC_pos (by norm_num) hl
  have hN := NM_pos witM_reg one_pos wC_pos (by norm_num) hl
  show wC ≤ computeAt (atL witP (NM witM 1 wC (1 / 5))) 1
  rw [witM_compute hN]
  by_contra hc
  push Not at hc
  set b := NM witM 1 wC (1 / 5) ^ (1 / 2 : ℝ) with hb
  have hb0 : 0 < b := Real.rpow_pos_of_pos hN _
  have hNb : NM witM 1 wC (1 / 5) = b ^ 2 := by
    rw [hb, ← Real.sqrt_eq_rpow, Real.sq_sqrt hN.le]
  -- slack capacity would give output `12 b`, and then labour is far too large
  have hY : YM witM 1 wC (1 / 5) = 12 * b := by
    have h1 := YM_eq_outC witM_reg one_pos wC_pos (by norm_num : (0 : ℝ) ≤ 1 / 5) hl
    rw [h1, outC_eq (atL_regular witM_reg.reg hN) wC 1]
    show outR (atL (atCap witP wC) (NM witM 1 wC (1 / 5))) 1 = _
    rw [outR_atL (atCap_regular witP_regular wC_pos) one_pos hN,
      show D1 (atCap witP wC) = 12 from witP_D1,
      show CompleteLoopJoins.theta (atCap witP wC) = 1 / 2 by
        norm_num [CompleteLoopJoins.theta, atCap, witP],
      show r1 (atCap witP wC) = 1 / 2 by norm_num [r1, atCap, witP],
      show r2 (atCap witP wC) = 1 / 4 by norm_num [r2, atCap, witP],
      show D2 (atCap witP wC) = 12 * wC ^ (1 / 2 : ℝ) by
        unfold D2; rw [capTot_atCap (capTot_pos witP_regular)]; rfl,
      Real.one_rpow, Real.one_rpow, mul_one, mul_one, ← hb, min_eq_left]
    have e : NM witM 1 wC (1 / 5) ^ (1 / 4 : ℝ) = b ^ (1 / 2 : ℝ) := by
      rw [hb, ← Real.rpow_mul hN.le]; norm_num
    rw [e, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc b = b ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hb0]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hb0.le hc.le (by norm_num))
          (Real.rpow_nonneg hb0.le _)
  have hcl : NM witM 1 wC (1 / 5) ^ qx (mkt witM wC (1 / 5))
      = gK (mkt witM wC (1 / 5)) * YM witM 1 wC (1 / 5) := LN_pow H' one_pos
  have hg : gK (mkt witM wC (1 / 5)) = 2 / 3 * (1 / 20) := by
    unfold gK
    rw [show Th (mkt witM wC (1 / 5)) = 2 / 3 from witH_Th 0 fun _ =>
        InstitutionalAccessControl.Disturbance.none,
      show nu (mkt witM wC (1 / 5)) = 1 / 20 by
        show 1 - witP.α - witP.γ - 1 / 5 = _
        norm_num [witP],
      show (mkt witM wC (1 / 5)).ψ = 1 from rfl]
    norm_num
  rw [hg, hY, hNb, show qx (mkt witM wC (1 / 5)) = (2 : ℕ) by norm_num [qx, mkt, witM, witH],
    Real.rpow_natCast] at hcl
  have h3 : b ^ 3 = 2 / 5 := mul_right_cancel₀ hb0.ne' (by linarith)
  have h4 := pow_lt_pow_left₀ hc hb0.le three_ne_zero
  rw [h3] at h4
  norm_num [wC] at h4

/-- At the split `1/4` labour is `1/4` and output `15/16`. -/
theorem wpoint : NM witM 1 wC (3 / 20) = 1 / 4 ∧ YM witM 1 wC (3 / 20) = 15 / 16 := by
  refine witM_point wC_pos (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num)
  have h1 : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
    rw [← Real.sqrt_eq_rpow, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have h2 : wC ^ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (1 / 4 : ℝ) = 5 / 64 := by
    rw [show (1 / 4 : ℝ) ^ (1 / 4 : ℝ) = (1 / 2) ^ (1 / 2 : ℝ) by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num,
      ← Real.mul_rpow wC_pos.le (by norm_num), ← Real.sqrt_eq_rpow,
      show wC * (1 / 2) = (5 / 64) ^ 2 by norm_num [wC], Real.sqrt_sq (by norm_num)]
  rw [h1, mul_assoc, h2]; norm_num

theorem wrent_point : rentM witM 1 wC (3 / 20) = 405 / 1024 := by
  rw [wrent wC_pos (by norm_num) (by norm_num), wpoint.2, wpoint.1, witM_compute (by norm_num),
    min_eq_right]
  · norm_num [wC]
  · have h1 : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
      rw [← Real.sqrt_eq_rpow, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [h1]; norm_num [wC]

/-- The owner's one best split is a quarter. -/
theorem wowner {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hne : s ≠ 1 / 4) :
    capS witM 1 wC (1 / 5) 0 s < capS witM 1 wC (1 / 5) 0 (1 / 4) := by
  refine owner_best_split witM_reg one_pos wC_pos (by norm_num) (wroom (by norm_num)) wbind
    (by norm_num) ?_ hs hne
  show 1 - witP.α - witP.γ - _ = r2 witP * _ / qx witM
  norm_num [witP, r2, qx, witM, witH]

/-- With no levy on wages output is above `25/24`. -/
theorem wtop : 25 / 24 < YM witM 1 wC 0 := by
  obtain ⟨c, hc, h⟩ := YM_power witM_reg one_pos wC_pos (by norm_num : (0 : ℝ) < 1 / 5)
    (wroom (by norm_num)) wbind
  have h1 := h 1 (by norm_num)
  have h4 := h (1 / 4) (by norm_num)
  have hp : r2 witM.P / (qx witM - r2 witM.P) = 1 / 7 := by
    show r2 witP / (qx witM - r2 witP) = _
    norm_num [witP, r2, qx, witM, witH]
  have hν : 1 - witM.P.α - witM.P.γ = 1 / 4 := by
    show 1 - witP.α - witP.γ = _
    norm_num [witP]
  rw [hp, hν] at h1 h4
  norm_num at h1 h4
  rw [wpoint.2] at h4
  rw [h1]
  have hx : (10 / 9 : ℝ) * (1 / 10) ^ (1 / 7 : ℝ) < (1 / 4) ^ (1 / 7 : ℝ) := by
    have e : (10 / 9 : ℝ) = ((10 / 9) ^ (7 : ℝ)) ^ (1 / 7 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]; norm_num
    rw [e, ← Real.mul_rpow (by positivity) (by norm_num)]
    refine Real.rpow_lt_rpow (by positivity) ?_ (by norm_num)
    rw [show (7 : ℝ) = (7 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
  have := mul_lt_mul_of_pos_left hx hc
  linarith

theorem vote_inc (t : ℕ) :
    capInc witV votePaths t = 1109 / 1024 ∧ netInc witV votePaths t = 3 / 64 := by
  have h1 : Yt witV votePaths t = 15 / 16 := wpoint.2
  have h2 : rt witV votePaths t = 405 / 1024 := wrent_point
  unfold capInc netInc
  rw [h1, h2]
  constructor
  · show ((1 / 4 : ℝ) - 1 / 20) * (15 / 16) + (405 / 1024 - 0) + (1 - 1 / 2) * 1 = _; norm_num
  · show ((1 - 1 / 4 - 1 / 2 - 3 / 20) / (1 + 1) - 0) * (15 / 16 : ℝ) = _; norm_num

theorem vote_R (t : ℕ) : (blk witV votePaths).R t = 1109 / 1024 := by
  show capInc witV votePaths t / 1 = _
  rw [(vote_inc t).1, div_one]

theorem vote_hyp : PHyp witV votePaths ((1024 / 1109) ^ 2) where
  K_pos := fun _ => one_pos
  C_pos := fun _ => wC_pos
  τ_nonneg := fun _ => by show (0 : ℝ) ≤ 3 / 20; norm_num
  τ_lt := fun _ => by show (3 / 20 : ℝ) < 1 - 1 / 4 - 1 / 2; norm_num
  κ_lt := fun _ => by show (1 / 20 : ℝ) < 1 / 4; norm_num
  η_lt := fun _ => by show (0 : ℝ) < (1 - 1 / 4 - 1 / 2 - 3 / 20) / (1 + 1); norm_num
  levy_nonneg := fun _ => by show (0 : ℝ) ≤ 3 / 20 + 1 / 20 + 0; norm_num
  inv_nonneg := fun _ => le_rfl
  inv_le := fun _ => by
    have h2 : rentM witM 1 wC (3 / 20) = 405 / 1024 := wrent_point
    show (0 : ℝ) ≤ rentM witM 1 wC (3 / 20)
    rw [h2]; norm_num
  path := fun j =>
    { σ_pos := by show (0 : ℝ) < 2; norm_num
      σ_ne_one := by show (2 : ℝ) ≠ 1; norm_num
      β_pos := by show (0 : ℝ) < 1024 / 1109; norm_num
      R_pos := fun t => by rw [vote_R]; norm_num
      k_lt_one := by norm_num
      bound := fun t => by
        rw [vote_R]
        show (1024 / 1109 : ℝ) * (1109 / 1024) ^ (1 - 2 : ℝ) ≤ _
        rw [show (1 - 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]; norm_num }

/-- Claim shares of the witness: the owner, then the two workers. -/
noncomputable def wx : Fin 3 → ℝ := ![3 / 5, 1 / 5, 1 / 5]

/-- The rule of one vote per claim with the quota `q`. -/
noncomputable def claimRule (q : ℝ) : VotingRulesOnMenu.VotingRule (Fin 3) :=
  { VotingRulesOnMenu.majorityRule with quota := q }

theorem wpay_owner (Hu s : ℝ) :
    payS witV 1 wC (1 / 5) 0 0 Hu wx s 0 = 3 / 5 * capS witM 1 wC (1 / 5) 0 s := by
  have h : ell witV 0 = 0 := by
    show ell witM 0 = 0
    rw [ell_wit]; rfl
  unfold payS
  rw [h, zero_mul, add_zero]
  rfl

theorem dec_iff {q : ℝ} {S : Finset (Fin 3)} :
    VotingPower.Decisive ((claimRule q).weights wx) (claimRule q).quota S ↔ q < ∑ i ∈ S, wx i := by
  have h : ∑ i, wx i = 1 := by norm_num [wx, Fin.sum_univ_three]
  show q * ∑ i, wx i < ∑ i ∈ S, wx i ↔ _
  rw [h, mul_one]

/-- **With a quota of one half, a quarter is the one unbeaten split (PROVED).** -/
theorem quarter_unbeaten_iff (Hu : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (∀ s' ∈ Icc (0 : ℝ) 1, ¬ Carries (claimRule (1 / 2)) wx
      (payS witV 1 wC (1 / 5) 0 0 Hu wx) s' s) ↔ s = 1 / 4 := by
  constructor
  · intro h
    by_contra hne
    refine h (1 / 4) (by norm_num) ⟨{0}, dec_iff.mpr ?_, fun i hi => ?_⟩
    · rw [sum_singleton]; norm_num [wx]
    · rw [mem_singleton.mp hi, wpay_owner, wpay_owner]
      exact mul_lt_mul_of_pos_left (wowner hs hne) (by norm_num)
  · rintro rfl s' hs' ⟨S, hdec, hpref⟩
    have h0 : (0 : Fin 3) ∈ S := by
      by_contra h0
      have hsub : S ⊆ {1, 2} := fun i hi => by
        fin_cases i
        · exact absurd hi h0
        · simp
        · simp
      have h1 : ∑ i ∈ S, wx i ≤ ∑ i ∈ ({1, 2} : Finset (Fin 3)), wx i :=
        sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => by fin_cases i <;> norm_num [wx]
      have h2 := dec_iff.mp hdec
      have h3 : ∑ i ∈ ({1, 2} : Finset (Fin 3)), wx i = 2 / 5 := by
        rw [sum_pair (by decide)]; norm_num [wx]
      linarith
    have := hpref 0 h0
    rw [wpay_owner, wpay_owner] at this
    rcases eq_or_ne s' (1 / 4) with he | hne
    · rw [he] at this; exact lt_irrefl _ this
    · linarith [wowner hs' hne]

/-- **Witness (PROVED, non-vacuity).** An equilibrium path with chosen hours on
which every date's split of the levy is voted. The levy is a fifth of output.
Compute is scarce at every date and its rent goes to claims. Votes go by
claims with a quota of one half, and the owner, who cannot work, holds three
fifths of claims. All of `HoursBlockProps` holds, claims never change, and at
each date the split in force, one quarter on capital income, is the one split
that no other carries against. So the owner chooses to pay part of the levy. -/
theorem vote_witness :
    HReg witV ∧ PHyp witV votePaths ((1024 / 1109) ^ 2) ∧
      IsBlockEq (blk witV votePaths) (fun _ => 85 / 133) ∧
      (∀ t, Kp (blk witV votePaths) (fun _ => 85 / 133) t = votePaths.K t) ∧
      HoursBlockProps witV votePaths (fun _ => 85 / 133) ∧
      ∀ t, 0 < rt witV votePaths t ∧
        votePaths.τ t = (1 - 1 / 4) * (1 / 5) ∧ votePaths.κ t = 1 / 4 * (1 / 5) ∧
        (∀ j, Fj (blk witV votePaths) (fun _ => 85 / 133) j t / votePaths.K t = wx j) ∧
        ∀ s ∈ Icc (0 : ℝ) 1,
          (∀ s' ∈ Icc (0 : ℝ) 1, ¬ Carries (claimRule (1 / 2))
            (fun j => Fj (blk witV votePaths) (fun _ => 85 / 133) j t / votePaths.K t)
            (payS witV (votePaths.K t) (votePaths.C t) (1 / 5) (votePaths.η t) (votePaths.inv t)
              (Hw (blk witV votePaths) (fun _ => 85 / 133) t - netInc witV votePaths t)
              (fun j => Fj (blk witV votePaths) (fun _ => 85 / 133) j t / votePaths.K t)) s' s)
          ↔ s = 1 / 4 := by
  have G := vote_hyp
  have B := blk_hyp witV_reg G
  have hv : (85 / 133 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hφ : ∀ j t, phi (blk witV votePaths) j t = 1024 / 1109 := fun j t => by
    refine (sOpt_const (G.path j) vote_R t).trans ?_
    show ((1024 / 1109 : ℝ) * (1109 / 1024) ^ (1 - 2 : ℝ)) ^ (1 / 2 : ℝ) = _
    rw [show (1 - 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one,
      show (1024 / 1109 * (1109 / 1024 : ℝ)⁻¹) = (1024 / 1109) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have ha : ∀ t, (blk witV votePaths).a t = 1109 / 1157 := fun t => by
    show capInc witV votePaths t / (capInc witV votePaths t + netInc witV votePaths t) = _
    rw [(vote_inc t).1, (vote_inc t).2]; norm_num
  have hB : ∀ t, Bt (blk witV votePaths) (85 / 133) t = 1024 / 1109 := Bt_const B hv hφ
  have hu : IsBlockEq (blk witV votePaths) (fun _ => 85 / 133) :=
    ⟨fun _ => by norm_num, fun t => by rw [ha, hB]; norm_num⟩
  have hK : ∀ t, Kp (blk witV votePaths) (fun _ => 85 / 133) t = 1 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      show Bt (blk witV votePaths) (85 / 133) t * (85 / 133)
        * ((blk witV votePaths).R t * Kp (blk witV votePaths) (fun _ => 85 / 133) t
          / (85 / 133)) = 1
      rw [ih, hB, vote_R]; norm_num
  have hF : ∀ j t, Fj (blk witV votePaths) (fun _ => 85 / 133) j t = wx j := fun j t => by
    have hpr : ∀ j t, pr (blk witV votePaths) j t = (1024 / 1109) ^ t := fun j t => by
      unfold pr; simp only [hφ, prod_const, card_range]
    have hth : th (blk witV votePaths) (85 / 133) j t = th0 (blk witV votePaths) (85 / 133) j := by
      unfold th Mn
      simp only [hpr]
      rw [← sum_mul, th0_sum B, one_mul, mul_div_cancel_right₀ _ (by positivity)]
    unfold Fj Hw Om
    rw [hth, hK, vote_R]
    have hx : th0 (blk witV votePaths) (85 / 133) j
        = wx j * (85 / 133) + (blk witV votePaths).ℓ j * (1 - 85 / 133) := rfl
    rw [hx]
    ring
  refine ⟨witV_reg, G, hu, hK, hours_join witV_reg G hu hK, fun t => ⟨?_, ?_, ?_, fun j => ?_,
    fun s hs => ?_⟩⟩
  · have h2 : rt witV votePaths t = 405 / 1024 := wrent_point
    rw [h2]; norm_num
  · show (3 / 20 : ℝ) = _; norm_num
  · show (1 / 20 : ℝ) = _; norm_num
  · rw [hF]; exact div_one _
  · have e : (fun j => Fj (blk witV votePaths) (fun _ => 85 / 133) j t / votePaths.K t) = wx :=
      funext fun j => by rw [hF]; exact div_one _
    rw [e]
    exact quarter_unbeaten_iff _ hs

/-! ## NEGATIVE: a quota below one half -/

/-- **NEGATIVE: drop only "the quota is at least one half" in
`split_vote_unbeaten`.** In the witness economy, with votes by claims and a
quota of one third, every split is beaten by another one. The owner alone
carries a quarter against any other split, and the two workers together carry
"all on capital income" against a quarter. Every other hypothesis holds. -/
theorem low_quota_NEGATIVE (Hu : ℝ) :
    HReg witV ∧ (0 : ℝ) < 1 ∧ 0 < wC ∧ (1 / 5 : ℝ) < 1 - witV.P.α - witV.P.γ ∧
      (∀ j, 0 ≤ wx j) ∧ (∀ j, 0 < wx j + ell witV j) ∧ (claimRule (1 / 3)).quota < 1 / 2 ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∃ s' ∈ Icc (0 : ℝ) 1,
        Carries (claimRule (1 / 3)) wx (payS witV 1 wC (1 / 5) 0 0 Hu wx) s' s := by
  have hell : ell witV = ![0, 1 / 5, 4 / 5] := ell_wit
  have hx : ∀ j, 0 < wx j := fun j => by fin_cases j <;> norm_num [wx]
  refine ⟨witV_reg, one_pos, wC_pos, wroom (by norm_num), fun j => (hx j).le,
    fun j => add_pos_of_pos_of_nonneg (hx j) (ell_nonneg witV_reg j), ?_, fun s hs => ?_⟩
  · show (1 / 3 : ℝ) < 1 / 2; norm_num
  · by_cases h : s = 1 / 4
    · subst h
      refine ⟨1, by norm_num, {1, 2}, dec_iff.mpr ?_, fun i hi => ?_⟩
      · rw [sum_pair (by decide)]; norm_num [wx]
      · have hY := wtop
        have c1 : capS witV 1 wC (1 / 5) 0 1 = 11 / 20 * YM witM 1 wC 0 - 75 / 1024 + 1 / 2 := by
          show capS witM 1 wC (1 / 5) 0 1 = _
          have hb := binds_all witM_reg one_pos wC_pos (by norm_num) (wroom (by norm_num)) wbind
            (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
          rw [show ((1 : ℝ) - 1) * (1 / 5) = 0 by norm_num] at hb
          have hb' : wC ≤ computeAt (atL witP (NM witM 1 wC 0)) 1 := hb
          rw [wcap, show ((1 : ℝ) - 1) * (1 / 5) = 0 by norm_num,
            wrent wC_pos le_rfl (by norm_num), min_eq_right hb']
          unfold wC; ring
        have c2 : capS witV 1 wC (1 / 5) 0 (1 / 4) = 1109 / 1024 := by
          show capS witM 1 wC (1 / 5) 0 (1 / 4) = _
          rw [wcap, show ((1 : ℝ) - 1 / 4) * (1 / 5) = 3 / 20 by norm_num, wpoint.2, wrent_point]
          norm_num
        have n1 : netS witV 1 wC (1 / 5) 0 1 = 1 / 8 * YM witM 1 wC 0 := by
          show ((1 - 1 / 4 - 1 / 2 - (1 - 1) * (1 / 5)) / (1 + 1) - 0)
            * YM witM 1 wC ((1 - 1) * (1 / 5)) = _
          rw [show ((1 : ℝ) - 1) * (1 / 5) = 0 by norm_num]; norm_num
        have n2 : netS witV 1 wC (1 / 5) 0 (1 / 4) = 3 / 64 := by
          show ((1 - 1 / 4 - 1 / 2 - (1 - 1 / 4) * (1 / 5)) / (1 + 1) - 0)
            * YM witM 1 wC ((1 - 1 / 4) * (1 / 5)) = _
          rw [show ((1 : ℝ) - 1 / 4) * (1 / 5) = 3 / 20 by norm_num, wpoint.2]; norm_num
        unfold payS
        rw [c1, c2, n1, n2, hell]
        rcases mem_insert.mp hi with h | h
        · subst h
          show (1 / 5 : ℝ) * _ + 1 / 5 * _ < 1 / 5 * _ + 1 / 5 * _
          linarith
        · rw [mem_singleton.mp h]
          show (1 / 5 : ℝ) * _ + 4 / 5 * _ < 1 / 5 * _ + 4 / 5 * _
          linarith
    · refine ⟨1 / 4, by norm_num, {0}, dec_iff.mpr ?_, fun i hi => ?_⟩
      · rw [sum_singleton]; norm_num [wx]
      · rw [mem_singleton.mp hi, wpay_owner, wpay_owner]
        exact mul_lt_mul_of_pos_left (wowner hs h) (by norm_num)

end Witness

end CompleteLoopHoursVote

#print axioms CompleteLoopHoursVote.one_side
#print axioms CompleteLoopHoursVote.two_income_unbeaten
#print axioms CompleteLoopHoursVote.split_dom
#print axioms CompleteLoopHoursVote.incomes_cont
#print axioms CompleteLoopHoursVote.split_vote_unbeaten
#print axioms CompleteLoopHoursVote.payS_path
#print axioms CompleteLoopHoursVote.plan_scales
#print axioms CompleteLoopHoursVote.crra_strict
#print axioms CompleteLoopHoursVote.utility_ranks
#print axioms CompleteLoopHoursVote.vote_ranks_utility
#print axioms CompleteLoopHoursVote.power_peak
#print axioms CompleteLoopHoursVote.binds_all
#print axioms CompleteLoopHoursVote.YM_power
#print axioms CompleteLoopHoursVote.owner_best_split
#print axioms CompleteLoopHoursVote.wroom
#print axioms CompleteLoopHoursVote.wrent
#print axioms CompleteLoopHoursVote.wcap
#print axioms CompleteLoopHoursVote.wslack
#print axioms CompleteLoopHoursVote.two_peaks
#print axioms CompleteLoopHoursVote.witV_reg
#print axioms CompleteLoopHoursVote.wC_pos
#print axioms CompleteLoopHoursVote.ell_wit
#print axioms CompleteLoopHoursVote.wbind
#print axioms CompleteLoopHoursVote.wpoint
#print axioms CompleteLoopHoursVote.wrent_point
#print axioms CompleteLoopHoursVote.wowner
#print axioms CompleteLoopHoursVote.wtop
#print axioms CompleteLoopHoursVote.vote_inc
#print axioms CompleteLoopHoursVote.vote_R
#print axioms CompleteLoopHoursVote.vote_hyp
#print axioms CompleteLoopHoursVote.wpay_owner
#print axioms CompleteLoopHoursVote.dec_iff
#print axioms CompleteLoopHoursVote.quarter_unbeaten_iff
#print axioms CompleteLoopHoursVote.vote_witness
#print axioms CompleteLoopHoursVote.low_quota_NEGATIVE
