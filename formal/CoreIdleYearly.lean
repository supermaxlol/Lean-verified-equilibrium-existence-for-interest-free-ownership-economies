/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopHoursVoteTight
import CompleteLoopHoursVoteCut
import CompleteLoopOutcomes

/-!
# The rule on idle compute is not needed at yearly numbers, while financing stays open

`CompleteLoopHoursVoteCut.idle_votes` has a rule: firms use at most the compute they would want
under the heaviest levy on wages, and the rest stands idle. Without the rule there may be no
equilibrium (`CompleteLoopHoursNoRule.no_rule_NEGATIVE`), in an economy whose numbers are far
from yearly ones. `split_votes` needs no rule when compute is scarce at the start and wears
out fast enough. But its condition looks one date ahead, and it is met here only when
compute loses about a third a year. **This file looks several dates ahead. Then a fifth a year is enough,
with everything else at yearly numbers, as long as financing is never shut.**

## The argument

1. A household values a unit today at least as it values what the unit returns next date.
   Its consumption is then at most `g` times its mean at the next nodes (`save_ge`, `margin_mean`).
   This is linear, so it holds for all people together. Consumption here is what is left after the
   cost of work.
2. Compute can stand idle at a next node only if capital fell a lot. Then people ate capital. By
   step 1 they go on eating at least that much, divided by `g` each date, in the mean.
3. Output later is at most what is made at full use of compute, however much compute is
   built meanwhile (`Y_le_top`). That is a power of capital below one. So its mean is at
   most the power of the mean (`ahead_pow`).
4. A few dates later the mean of capital would be below zero (`runs_down`). So capital never
   falls that far.

## Results

- `runs_down` (**PROVED**): the four steps, on any tree without a last date.
- `save_ge` (**PROVED**): the saving condition on the tree of all histories, at any returns and
  incomes, whether or not a household carries claims.
- `stays_scarce` (**PROVED**): compute is never above demand under the heaviest levy on wages.
- `split_votes_slow_wear` (**PROVED**): the conclusion of `split_votes`, with
  `WearsSlow` in place of `Wears` and financing open. A vote equilibrium with no last date and no rule
  on the use of compute. A voter compares every split on the ballot and every share of
  investment, and output and rent there are those of the economy's own labour market.
- `slow_witness` (**PROVED**, non-vacuity): capital's share a third, capital loses 8% a year and
  compute 20%, patience `0.96` and `0.94`, curvature two, hours that respond one for one to pay,
  a levy of 1% of output or 2% after a bad year. Three dates ahead are enough.

## NEGATIVE

- `one_date_NEGATIVE`: at these numbers the condition of `split_votes` cannot be met, whatever its two
  free numbers are. So looking further ahead is what does it.
- `CompleteLoopHoursVoteTight.no_wear_NEGATIVE`: with no wear at all compute does stand idle on a
  finite tree with a closure.

## Limits

- **Financing is open at every node.** Where it is shut, some people would like to save more and
  can't, so step 1 fails for them. By hand, those who still can may then eat into capital because the
  others will save later. With cuts the older condition stands: about a third a year at these numbers. Cuts
  with slower wear are **OPEN**.
- **Compute is scarce at the start.** A start with too much of it, without the rule, is **OPEN** at
  yearly numbers.
- Every household has some labour, or it is impatient enough: `β (1 - δ) ^ (1 - σ) < 1` (`hj`).
- `WearsSlow` is enough and is not shown to be needed. It depends on the shares and on the levy: with
  a heavier levy or a larger share of compute, compute has to wear out faster. The numbers are an
  example and are not fitted.
- The other limits are those of `split_votes`: the levy's size is given, households do not work
  less when they are richer, all have the same response of hours to pay, nobody borrows, and
  uniqueness is not claimed. This file proves no accounts. The uses of output are named in
  `CompleteLoopHoursVoteJoin`. No claim pays interest.
-/

namespace CoreIdleYearly

open Finset Filter Topology
open DatedJointExistence CompleteLoopProduction CompleteLoopTree CompleteLoopTreeInf
  CompleteLoopVoteTree CompleteLoopVoteTreeHouse CompleteLoopRationed CrraGeneralSigma
  CompleteLoopNodeRange CompleteLoopVoteTreeCut CompleteLoopHoursVoteTree CompleteLoopVoteEconomy
  CompleteLoopHoursVoteCut
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par crraE crraE_eq dat_succ dsum_eq)
open CompleteLoopHours CompleteLoopHoursMarket
open CompleteLoopHoursLasts (Ls low phi eD)
open CompleteLoopHoursScarce (pw demS)

universe u

/-! ## Means over the next nodes -/

section Mean

variable {N S : Type*} [Fintype S] (ch : N → S → N) (q : N → S → ℝ)

/-- The mean of `f` over the nodes that follow. -/
noncomputable def mean (f : N → ℝ) (n : N) : ℝ := ∑ s, q n s * f (ch n s)

/-- The mean `i` dates ahead. -/
noncomputable def ahead : ℕ → (N → ℝ) → N → ℝ
  | 0, f => f
  | i + 1, f => ahead i (mean ch q f)

variable {ch q} (h0 : ∀ n s, 0 ≤ q n s) (h1 : ∀ n, ∑ s, q n s = 1)

include h0 in
theorem ahead_mono (i : ℕ) {f f' : N → ℝ} (h : ∀ n, f n ≤ f' n) (n : N) :
    ahead ch q i f n ≤ ahead ch q i f' n := by
  induction i generalizing f f' with
  | zero => exact h n
  | succ i ih => exact ih fun n => sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h _) (h0 n s)

theorem ahead_lin (i : ℕ) (f f' : N → ℝ) (x y : ℝ) (n : N) :
    ahead ch q i (fun n => x * f n + y * f' n) n = x * ahead ch q i f n + y * ahead ch q i f' n := by
  induction i generalizing f f' with
  | zero => rfl
  | succ i ih =>
    show ahead ch q i (mean ch q _) n = _
    rw [show mean ch q (fun n => x * f n + y * f' n)
      = fun n => x * mean ch q f n + y * mean ch q f' n from funext fun n => by
        unfold mean
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun s _ => by ring]
    exact ih _ _

theorem ahead_zero (i : ℕ) (n : N) : ahead ch q i (fun _ => 0) n = 0 := by
  have := ahead_lin (ch := ch) (q := q) i (fun _ => 0) (fun _ => 0) 0 0 n
  simpa using this

include h0 h1 in
/-- The mean of a power below one is at most the power of the mean. -/
theorem ahead_pow (i : ℕ) {f : N → ℝ} (hf : ∀ n, 0 ≤ f n) {e : ℝ} (e0 : 0 ≤ e) (e1 : e ≤ 1) (n : N) :
    ahead ch q i (fun n => f n ^ e) n ≤ ahead ch q i f n ^ e := by
  induction i generalizing f with
  | zero => exact le_rfl
  | succ i ih =>
    have hm : ∀ n, 0 ≤ mean ch q f n := fun n => sum_nonneg fun s _ => mul_nonneg (h0 n s) (hf _)
    refine (ahead_mono h0 i (f' := fun n => mean ch q f n ^ e) (fun n => ?_) n).trans (ih hm)
    have := (Real.concaveOn_rpow e0 e1).le_map_sum (t := univ) (w := q n) (p := fun s => f (ch n s))
      (fun s _ => h0 n s) (h1 n) fun s _ => hf _
    simpa [mean, smul_eq_mul] using this

include h0 h1 in
/-- **Capital cannot fall far (PROVED).** `C` is consumption, `A` capital carried out, `Y`
what is made. Consumption is at most `g` times its mean a date later, and `Y` is at most
`b (A / k) ^ e`. What is left of capital `i` dates later is then at most `r i` parts of `k`. -/
theorem runs_down {C A Y : N → ℝ} {g d b k e U D : ℝ} {r : ℕ → ℝ} {n : N} {L : ℕ}
    (hg : 0 < g) (hd : 0 ≤ d) (hb : 0 ≤ b) (hk : 0 < k) (e0 : 0 ≤ e) (e1 : e ≤ 1)
    (hA : ∀ n, 0 ≤ A n) (hAn : A n = k)
    (hgrow : ∀ n, C n ≤ g * mean ch q C n)
    (hbud : ∀ n s, C (ch n s) ≤ Y (ch n s) + d * A n - A (ch n s))
    (hY : ∀ n s, Y (ch n s) ≤ b * (A n / k) ^ e)
    (hC : U + D * k ≤ C n) (r0 : r 0 = 1) (hr : ∀ i, r (i + 1) = d * r i - D / g ^ (i + 1))
    (hlate : ∀ i < L, 0 ≤ r i → b * r i ^ e ≤ U / g ^ (i + 1)) :
    ∀ i ≤ L, 0 ≤ r i := by
  -- the mean of consumption later
  have hc : ∀ i, C n / g ^ i ≤ ahead ch q i C n := by
    intro i
    induction i with
    | zero => simp [ahead]
    | succ i ih =>
      have h2 : ahead ch q i C n ≤ g * ahead ch q (i + 1) C n := by
        refine (ahead_mono h0 i (f' := fun n => g * mean ch q C n + 0 * 0)
          (fun n => by simpa using hgrow n) n).trans (le_of_eq ?_)
        rw [ahead_lin (f' := fun _ => 0)]; simp [ahead]
      rw [pow_succ, ← div_div, div_le_iff₀ hg]
      linarith
  have hm : ∀ i, 0 ≤ ahead ch q i A n := fun i => by
    have := ahead_mono (ch := ch) h0 i (f := fun _ => 0) hA n
    rwa [ahead_zero] at this
  have key : ∀ i ≤ L, ahead ch q i A n ≤ r i * k := by
    intro i
    induction i with
    | zero => intro _; rw [r0, one_mul, ← hAn]; exact le_rfl
    | succ i ih =>
      intro hi
      have h2 := ih (by omega)
      have hri : 0 ≤ r i := nonneg_of_mul_nonneg_left ((hm i).trans h2) hk
      -- what the mean budget says
      have h3 : ahead ch q (i + 1) C n ≤ b * ahead ch q i (fun n => (A n / k) ^ e) n
          + d * ahead ch q i A n - ahead ch q (i + 1) A n := by
        have h4 : ahead ch q (i + 1) C n ≤ ahead ch q i (fun n => 1 * (b * (A n / k) ^ e + d * A n)
            + (-1) * mean ch q A n) n := by
          refine ahead_mono h0 i (fun n => ?_) n
          have h5 : mean ch q C n ≤ ∑ s, q n s * (b * (A n / k) ^ e + d * A n - A (ch n s)) :=
            sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
              (by linarith [hbud n s, hY n s]) (h0 n s)
          refine h5.trans (le_of_eq ?_)
          unfold mean
          simp only [mul_sub, sum_sub_distrib, ← sum_mul, h1 n]
          ring
        rw [ahead_lin, ahead_lin] at h4
        refine h4.trans (le_of_eq ?_)
        show _ + _ * ahead ch q (i + 1) A n = _
        ring
      have h6 : ahead ch q i (fun n => (A n / k) ^ e) n ≤ r i ^ e := by
        refine (ahead_pow h0 h1 i (fun n => div_nonneg (hA n) hk.le) e0 e1 n).trans ?_
        have h7 : ahead ch q i (fun n => A n / k) n = ahead ch q i A n / k := by
          have := ahead_lin (ch := ch) (q := q) i A (fun _ => 0) (1 / k) 0 n
          simp only [mul_zero, zero_mul, add_zero] at this
          rw [show (fun n => A n / k) = fun n => 1 / k * A n from funext fun n => by ring, this]; ring
        rw [h7]
        exact Real.rpow_le_rpow (div_nonneg (hm i) hk.le) ((div_le_iff₀ hk).2 h2) e0
      have h8 := (hc (i + 1)).trans h3
      have h9 : (U + D * k) / g ^ (i + 1) ≤ C n / g ^ (i + 1) :=
        div_le_div_of_nonneg_right hC (pow_pos hg _).le
      have h10 := hlate i (by omega) hri
      have h11 := mul_le_mul_of_nonneg_left h6 hb
      have h12 := mul_le_mul_of_nonneg_left h2 hd
      rw [hr, sub_mul]
      have h13 : (U + D * k) / g ^ (i + 1) = U / g ^ (i + 1) + D / g ^ (i + 1) * k := by ring
      linarith
  intro i hi
  exact nonneg_of_mul_nonneg_left ((hm i).trans (key i hi)) hk

end Mean

/-! ## Saving on the tree of all histories -/

section Save

variable {S : Type u} [Fintype S] {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  {W : VInf S I κ J} {c : ℝ}

/-- **Saving is never worth less than it gives, at any returns and incomes (PROVED).** With
financing open at every node, a household values a unit at a node at least as it values what
the unit returns at the next nodes, whether or not it carries claims.
`CompleteLoopOutcomes.euler_tree` is the case with claims and with hours that do not move. -/
theorem save_ge {r : IHist S → ℝ} {y : I → IHist S → ℝ} {j : I} {a : IHist S → ℝ}
    (hβ : 0 < W.P.β j) (hσ : 1 < W.σ j) (hk : ∀ n, W.kap n = 1)
    (hlim0 : Limits (W.house c) j a) (hpos : ∀ n, 0 < cN (W.house c) r y j a n)
    (hbest : ∀ b, Limits (W.house c) j b → (∀ n, 0 < cN (W.house c) r y j b n) →
      ∀ ε > 0, ∀ᶠ N in atTop, worth W c r y j b N ≤ worth W c r y j a N + ε) (n : IHist S) :
    W.P.β j * ∑ s, W.pr (ich n s) * r (ich n s) * cN (W.house c) r y j a (ich n s) ^ (-W.σ j)
      ≤ W.pr n * cN (W.house c) r y j a n ^ (-W.σ j) := by
  classical
  have hne : W.σ j ≠ 1 := by linarith
  set ca := cN (W.house c) r y j a with hca
  have hcap : ∀ m, 0 < ca m := hpos
  set π : IHist S → ℝ := fun m => W.P.β j ^ m.1 * W.pr m with hπ
  set g : ℝ → ℝ := fun x => π n * crraUtility (W.σ j) (ca n - x)
    + ∑ s, π (ich n s) * crraUtility (W.σ j) (ca (ich n s) + r (ich n s) * x) with hg
  have hmax : ∀ᶠ x : ℝ in 𝓝 0, 0 ≤ a n + x → g x ≤ g 0 := by
    have e1 : Continuous fun x : ℝ => ca n - x := by fun_prop
    have hev : ∀ᶠ x : ℝ in 𝓝 0, ∀ s, 0 < ca (ich n s) + r (ich n s) * x :=
      eventually_all.2 fun s => by
        have e2 : Continuous fun x : ℝ => ca (ich n s) + r (ich n s) * x := by fun_prop
        exact (e2.tendsto 0).eventually_const_lt (by simpa using hcap _)
    filter_upwards [hev, (e1.tendsto 0).eventually_const_lt (by simpa using hcap n)] with x h2 h1 h3
    set p : IHist S → ℝ := Function.update a n (a n + x) with hp
    have hpn : p n = a n + x := Function.update_self _ _ _
    have hpo : ∀ m, m ≠ n → p m = a m := fun m hm => Function.update_of_ne hm _ _
    have hchn : ∀ s, ich n s ≠ n := fun s e => by
      have := congrArg Sigma.fst e
      exact absurd this (Nat.succ_ne_self n.1)
    set cp := cN (W.house c) r y j p with hcp
    have h_n : cp n = ca n - x := by
      have e : ain (W.house c) j p n = ain (W.house c) j a n := by
        unfold ain
        rcases hm : (W.house c).tr.par n with _ | i
        · rfl
        · refine hpo i fun e => ?_
          have := (itree S).rank_par _ _ hm
          rw [e] at this
          exact absurd this (Nat.succ_ne_self _).symm
      show r n * ain (W.house c) j p n + y j n - p n = r n * ain (W.house c) j a n
        + y j n - a n - x
      rw [e, hpn]; ring
    have h_ch : ∀ s, cp (ich n s) = ca (ich n s) + r (ich n s) * x := fun s => by
      have hm : (W.house c).tr.par (ich n s) = some n := ipar_ich n s
      have e1 : ain (W.house c) j p (ich n s) = a n + x := by unfold ain; rw [hm]; exact hpn
      have e2 : ain (W.house c) j a (ich n s) = a n := by unfold ain; rw [hm]
      show r _ * ain (W.house c) j p _ + y j _ - p _ = r _ * ain (W.house c) j a _
        + y j _ - a _ + _
      rw [e1, e2, hpo _ (hchn s)]; ring
    have h_o : ∀ m, m ≠ n → (∀ s, m ≠ ich n s) → cp m = ca m := fun m hm hs => by
      have e : ain (W.house c) j p m = ain (W.house c) j a m := by
        unfold ain
        rcases hi : (W.house c).tr.par m with _ | i
        · rfl
        · refine hpo i fun e => ?_
          rw [e] at hi
          obtain ⟨s, hs'⟩ := ich_of_par hi
          exact hs s hs'
      show r m * ain (W.house c) j p m + y j m - p m = r m * ain (W.house c) j a m
        + y j m - a m
      rw [e, hpo m hm]
    have hlim : Limits (W.house c) j p := fun m => by
      refine ⟨?_, fun h0 => absurd ((hk _).symm.trans h0) one_ne_zero⟩
      by_cases hm : m = n
      · rw [hm, hpn]; exact h3
      · rw [hpo m hm]; exact (hlim0 m).1
    have hposp : ∀ m, 0 < cp m := fun m => by
      by_cases hm : m = n
      · rw [hm, h_n]; exact h1
      · by_cases hs : ∃ s, m = ich n s
        · obtain ⟨s, rfl⟩ := hs
          rw [h_ch]; exact h2 s
        · push Not at hs
          rw [h_o m hm hs]; exact hcap m
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, hN, hNt⟩ := ((hbest p hlim hposp ε hε).and (eventually_gt_atTop (n.1 + 1))).exists
    have hval : ∀ q, (∀ m, 0 < cN (W.house c) r y j q m) →
        worth W c r y j q N = dsum N fun m => π m
          * crraUtility (W.σ j) (cN (W.house c) r y j q m) := fun q hq => by
      unfold worth
      refine dsum_congr fun m _ => ?_
      show W.P.β j ^ m.1 * W.pr m * crraE (W.σ j) (cN (W.house c) r y j q m) = _
      rw [crraE_eq (hq m)]
    rw [hval p hposp, hval a hcap] at hN
    set D : IHist S → ℝ := fun m => π m * crraUtility (W.σ j) (cp m) - π m * crraUtility (W.σ j) (ca m)
      with hD
    have hDz : ∀ m, m ≠ n → (∀ s, m ≠ ich n s) → D m = 0 := fun m hm hs => by
      rw [hD]; dsimp only; rw [h_o m hm hs, sub_self]
    have hDs : dsum N D = D n + ∑ s, D (ich n s) := by
      rw [dsum_eq, ← sum_subset (s₁ := {n.1, n.1 + 1}) (fun t ht => by
        simp only [mem_insert, mem_singleton] at ht
        exact mem_range.2 (by omega)) (fun t _ ht => ?_), sum_pair (by omega)]
      · congr 1
        · refine dat_one rfl _ fun m hm hne' => hDz m hne' fun s e => ?_
          have : m.1 = n.1 + 1 := congrArg Sigma.fst e
          omega
        · rw [dat_succ]
          refine dat_one (n := n) rfl _ fun m hm hne' => sum_eq_zero fun s _ => hDz _ (fun e => ?_) fun s' e => ?_
          · have : m.1 + 1 = n.1 := congrArg Sigma.fst e
            omega
          · have e1 : ipar (ich m s) = ipar (ich n s') := by rw [e]
            rw [ipar_ich, ipar_ich] at e1
            exact hne' (Option.some.inj e1)
      · simp only [mem_insert, mem_singleton, not_or] at ht
        refine sum_eq_zero fun v _ => hDz _ (fun e => ht.1 (congrArg Sigma.fst e)) fun s e =>
          ht.2 (congrArg Sigma.fst e)
    have hd : dsum N (fun m => π m * crraUtility (W.σ j) (cp m))
        - dsum N (fun m => π m * crraUtility (W.σ j) (ca m)) = g x - g 0 := by
      have e : dsum N (fun m => π m * crraUtility (W.σ j) (cp m))
        - dsum N (fun m => π m * crraUtility (W.σ j) (ca m)) = dsum N D := by
        rw [hD]; unfold dsum; simp only [sum_sub_distrib]
      rw [e, hDs, hg, hD]
      simp only [h_n, h_ch, sub_zero, mul_zero, add_zero, sum_sub_distrib]
      ring
    linarith
  have hd1 : HasDerivAt g (π n * (ca n ^ (-W.σ j) * (-1))
      + ∑ s, π (ich n s) * (ca (ich n s) ^ (-W.σ j) * r (ich n s))) 0 := by
    have e1 : HasDerivAt (fun x : ℝ => ca n - x) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub (ca n)
    have f1 := CompleteLoopTreeRange.crra_deriv hne (x := ca n - 0) (by simpa using hcap n)
    have f3 := (f1.comp (0 : ℝ) e1).const_mul (π n)
    have f4 : HasDerivAt (fun x => ∑ s, π (ich n s) * crraUtility (W.σ j) (ca (ich n s) + r (ich n s) * x))
        (∑ s, π (ich n s) * (ca (ich n s) ^ (-W.σ j) * r (ich n s))) 0 := by
      refine HasDerivAt.fun_sum fun s _ => ?_
      have e2 : HasDerivAt (fun x : ℝ => ca (ich n s) + r (ich n s) * x) (r (ich n s)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (r (ich n s))).const_add (ca (ich n s))
      have f2 := CompleteLoopTreeRange.crra_deriv hne (x := ca (ich n s) + r (ich n s) * 0)
        (by simpa using hcap (ich n s))
      have f5 := (f2.comp (0 : ℝ) e2).const_mul (π (ich n s))
      rwa [mul_zero, add_zero] at f5
    rw [sub_zero] at f3
    exact f3.add f4
  have hb := pow_pos hβ n.1
  have e : ∑ s, π (ich n s) * (ca (ich n s) ^ (-W.σ j) * r (ich n s))
      = W.P.β j ^ n.1 * (W.P.β j * ∑ s, W.pr (ich n s) * r (ich n s) * ca (ich n s) ^ (-W.σ j)) := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    show W.P.β j ^ (n.1 + 1) * W.pr (ich n s) * _ = _
    rw [pow_succ]; ring
  by_contra hlt
  push Not at hlt
  have hs : 0 < π n * (ca n ^ (-W.σ j) * (-1))
      + ∑ s, π (ich n s) * (ca (ich n s) ^ (-W.σ j) * r (ich n s)) := by
    rw [e]
    have e2 : π n = W.P.β j ^ n.1 * W.pr n := rfl
    rw [e2]
    have := mul_pos hb (sub_pos.2 hlt)
    linarith
  have h1 := hd1.hasDerivWithinAt (s := Set.Ioi 0)
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at h1
  have h2 := h1.eventually_const_lt hs
  have h3 := hmax.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨x, h4, h5, h6⟩ := (h2.and (h3.and self_mem_nhdsWithin)).exists
  have hx : 0 < x := h6
  have h7 := h5 (add_nonneg (hlim0 n).1 hx.le)
  rw [slope_def_field, sub_zero] at h4
  exact absurd h4 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) hx.le))

/-- The mean marginal utility is at least the marginal utility of the mean. -/
theorem margin_mean {σ : ℝ} (hσ : 0 < σ) {q x : S → ℝ} (h0 : ∀ s, 0 ≤ q s) (h1 : ∑ s, q s = 1)
    (hx : ∀ s, 0 < x s) : 0 < ∑ s, q s * x s ∧ (∑ s, q s * x s) ^ (-σ) ≤ ∑ s, q s * x s ^ (-σ) := by
  have hm : 0 < ∑ s, q s * x s := by
    obtain ⟨s, -, hs⟩ : ∃ s ∈ univ, 0 < q s := by
      by_contra hno
      push Not at hno
      have := sum_nonpos hno
      rw [h1] at this; linarith
    exact sum_pos' (fun s _ => mul_nonneg (h0 s) (hx s).le) ⟨s, mem_univ s, mul_pos hs (hx s)⟩
  refine ⟨hm, ?_⟩
  set m := ∑ s, q s * x s with hmd
  have h2 : ∀ s, m ^ (-σ) - σ * m ^ (-(σ + 1)) * (x s - m) ≤ x s ^ (-σ) := fun s => by
    have h3 := (crra_supergradient_general (σ := σ + 1) (by linarith) (by linarith) hm).2 (x s) (hx s)
    unfold crraUtility at h3
    rw [show 1 - (σ + 1) = -σ by ring] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 hσ.le
    have e1 : ∀ y : ℝ, σ * ((y - 1) / -σ) = 1 - y := fun y => by field_simp; ring
    rw [mul_add, e1, e1] at h4
    linarith
  calc m ^ (-σ) = ∑ s, q s * (m ^ (-σ) - σ * m ^ (-(σ + 1)) * (x s - m)) := by
        have e : ∀ s, q s * (m ^ (-σ) - σ * m ^ (-(σ + 1)) * (x s - m))
            = q s * (m ^ (-σ) + σ * m ^ (-(σ + 1)) * m) - σ * m ^ (-(σ + 1)) * (q s * x s) :=
          fun s => by ring
        simp only [e, sum_sub_distrib, ← sum_mul, ← mul_sum, h1, ← hmd]
        ring
    _ ≤ _ := sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h2 s) (h0 s)

end Save

/-! ## Compute stays scarce when it wears out slowly -/

section Hours

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- The part of capital that is left `i` dates after people ate into it, if they then go on
eating. `g` bounds how fast consumption can fall, and `t` is the part left at first. -/
noncomputable def left (E : HEcon I κ J) (t g : ℝ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => (1 - E.P.δ) * left E t g i - ((1 - E.P.δ) / t - 1) / g ^ (i + 1)

/-- **Compute wears out fast enough next to capital, seen `L` dates ahead.** As
`CompleteLoopHoursLasts.Wears`, which looks one date ahead. `t` is a part of capital whose demand
for compute is at least what is left of old capacity. `g` bounds how much a household cuts
its consumption growth. If capital fell below the part `t`, output would be low enough at
each of the next `L` dates (`later`), and people would run out of capital (`spent`). -/
structure WearsSlow (E : HEcon I κ J) (dc zb τb t g : ℝ) (L : ℕ) : Prop where
  t_pos : 0 < t
  g_pos : 0 < g
  wear : 1 - dc ≤ t ^ eD E
  grow : ∀ j, 1 ≤ (E.P.β j * (1 - E.P.δ)) ^ (1 / E.σ j) * g
  later : ∀ i < L, (E.P.α + E.P.γ + omE E * Ls E) * (phi E τb 0 * (1 - dc)) * left E t g i ^ eD E
    ≤ (E.P.α - zb + omE E * (Ls E - τb)) / g ^ (i + 1)
  spent : left E t g L < 0

omit [DecidableEq I] in
theorem eD_mem {E : HEcon I κ J} (H : HReg E) : 0 ≤ eD E ∧ eD E ≤ 1 := by
  have hq : 1 < qx E := by
    unfold qx; have := H.ψ_pos; have := one_div_pos.2 this; linarith
  have hr := r1_lt H
  have hg : 0 < 1 - E.P.γ := by linarith [H.reg.γ_lt_one]
  have hθ : 0 < CompleteLoopJoins.theta E.P := div_pos H.reg.α_pos hg
  have hd : 0 < qx E - r1 E.P := sub_pos.2 hr
  have e : r1 E.P = 1 - CompleteLoopJoins.theta E.P := by
    unfold r1 CompleteLoopJoins.theta; field_simp; ring
  have h1 : 0 ≤ r1 E.P := div_nonneg (one_sub_ag_pos H).le hg.le
  refine ⟨div_nonneg (mul_pos hθ (by linarith)).le hd.le, (div_le_one hd).2 ?_⟩
  rw [e] at h1 ⊢
  nlinarith [mul_nonneg h1 (sub_nonneg.2 hq.le)]

variable {S : Type u} [Fintype S] [DecidableEq S] [Nonempty S] {E : HEcon I κ J} {x0 : I → ℝ}
  {dc bc tlo thi lbar t g0 : ℝ} {r : VotingRulesOnMenu.VotingRule I}

omit [DecidableEq S] [Nonempty S] in
/-- **No compute is ever idle, however people vote (PROVED).** Compute is scarce at the start and
`WearsSlow` holds. Then at every node of the tree with no last date compute is at most what
firms want under the heaviest levy on wages. -/
theorem stays_scarce {W : VInf S I κ J} {c m0 M ch : ℝ} {k L : ℕ} {z : Plan (IHist S)}
    {a : I → IHist S → ℝ} (b : SplitCore E x0 dc bc tlo thi r lbar)
    (h0 : capTot E.P ≤ demS E E.P.K0 ((1 - tlo) * lbar))
    (w : WearsSlow E dc (thi * lbar) ((1 - tlo) * lbar) t g0 L)
    (hW : W.toVData = splitD E x0 dc bc tlo thi r lbar) (h : InfOK W lbar k)
    (hopen : ∀ n, W.kap n = 1)
    (hv : VoteEqI (simW W (pw E) lbar) (omE E) W c z a) (hB : InBand W c m0 M ch z)
    (hf : VHypT (W.full c) lbar M ch (fun _ => m0)) (g : Moves (W.full c) (pw E) (omE E))
    (hz : z ∈ ZBox (W.full c) M ch) (n : IHist S) :
    cap (W.full c) z n ≤ W.prod.D (kN (W.full c) plain z n) := by
  obtain ⟨D', lam, kap, pr, lq, lab, lo, hi, rl, keep⟩ := W
  obtain rfl : D' = _ := hW
  set W : VInf S I κ J := ⟨splitD E x0 dc bc tlo thi r lbar, lam, kap, pr,
    lq, lab, lo, hi, rl, keep⟩ with hWd
  have H := b.hreg
  have hb0 := b.tau0
  have hb1 : (1 - tlo) * lbar < Ls E := b.wage_ok
  have hk := kH_plain (W := W) (c := c) hB.capital
  obtain ⟨hnum, -, -, hout⟩ := numsT_plain (W := W) (c := c) (om := omE E) hB.capital
    (simW W (pw E) lbar)
  have hD0 : ∀ {K : ℝ}, 0 < K → 0 < W.prod.D K := fun hK => hf.mreg.D_pos hK
  have hδ : 0 < 1 - E.P.δ := sub_pos.2 b.δ_lt_one
  have hKc : ∀ m s, kN (W.full c) plain z (ich m s) = z m 0 := fun m s => by
    unfold kN; rw [show (W.full c).tr.par (ich m s) = some m from ipar_ich m s]; rfl
  have hA0 : ∀ m, 0 < z m 0 := fun m => hf.ψ_pos m |>.trans_le (hB.capital m).1
  -- output at full use is a power of capital
  have hscale : ∀ {K s : ℝ}, 0 < K → 0 < s → W.prod.top (s * K) = s ^ eD E * W.prod.top K := by
    intro K s hK hs
    have h1 := CompleteLoopVoteTreeRange.demand_top hf.mreg (CompleteLoopHoursLasts.low_top H hb1) hK
    have h2 := CompleteLoopVoteTreeRange.demand_top hf.mreg (CompleteLoopHoursLasts.low_top H hb1) (mul_pos hs hK)
    have h3 : W.prod.D (s * K) = s ^ eD E * W.prod.D K :=
      CompleteLoopHoursLasts.low_scale H hb0 hb1 hK hs
    have h4 : W.prod.uc * W.prod.D K = W.prod.γ * W.prod.top K := h1
    have h5 : W.prod.uc * W.prod.D (s * K) = W.prod.γ * W.prod.top (s * K) := h2
    refine mul_left_cancel₀ hf.mreg.γ_pos.ne' ?_
    show W.prod.γ * _ = W.prod.γ * _
    rw [← h5, h3, mul_left_comm, h4]; ring
  have hroot : ∀ n, (W.full c).tr.par n = none →
      cap (W.full c) z n ≤ W.prod.D (kN (W.full c) plain z n) := fun n hn => by
    unfold cap kN; rw [hn]
    exact h0.trans (CompleteLoopHoursLasts.low_D H hb0 hb1 H.reg.K0_pos).ge
  refine Tree.induction (itree S) _ hroot (fun n m hp hm => ?_) n
  obtain ⟨s, rfl⟩ := ich_of_par hp
  by_contra hlt
  push Not at hlt
  have hKm := hB.K_pos m
  have hCm := hB.C_pos m
  rw [hKc] at hlt
  set K' := z m 0 with hK'
  have hK'0 : 0 < K' := hA0 m
  set K := kN (W.full c) plain z m with hK
  set C := cap (W.full c) z m with hC
  have hin : Inner (W.full c) m := ⟨ich m s, ipar_ich m s⟩
  -- too much old capacity
  have h1 : W.prod.D K' < (1 - dc) * C := by
    have e1 : cap (W.full c) z (ich m s)
        = capThT (simW W (pw E) lbar) (W.full c) (hold (fun _ => m0) M) z m (z m 3) := by
      have e2 : cap (W.full c) z (ich m s) = z m 1 := by
        unfold cap; rw [show (W.full c).tr.par (ich m s) = some m from ipar_ich m s]
      rw [e2, hv.build m, ← hout]; unfold capOutT; exact ite_eq_left hin
    have h2 := capThT_le hf g hz hin (hz m).2.2.2
    erw [← e1] at h2
    have e3 : hold (fun _ : IHist S => m0) M m (z m 0) = K' := by
      unfold hold; rw [min_eq_left (hB.capital m).2, max_eq_right (hB.capital m).1]
    rw [e3] at h2
    rcases le_max_iff.mp h2 with h3 | h3
    · exact absurd h3 (not_le.mpr hlt)
    · exact hlt.trans_le h3
  -- so capital fell far
  have h2 : K' < t * K := by
    by_contra hh
    push Not at hh
    have h3 := hf.mreg.D_mono (mul_pos w.t_pos hKm) hh
    have h4 : W.prod.D (t * K) = t ^ eD E * W.prod.D K :=
      CompleteLoopHoursLasts.low_scale H hb0 hb1 hKm w.t_pos
    have h5 := mul_le_mul_of_nonneg_right w.wear (hD0 hKm).le
    have h6 := mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr b.dc_lt_one.le : 0 ≤ 1 - dc)
    have h3' : W.prod.D (t * K) ≤ W.prod.D K' := h3
    linarith
  -- and later output is low
  have h3 : W.prod.top K' ≤ (1 - dc) * yN (W.full c) plain z m := by
    have e1 : W.prod.uc * W.prod.D K' = W.prod.γ * W.prod.top K' :=
      CompleteLoopVoteTreeRange.demand_top hf.mreg (CompleteLoopHoursLasts.low_top H hb1) hK'0
    have h5 := hf.mreg.rn_nonneg hCm hKm
    rw [hf.mreg.rn_eq hCm hKm] at h5
    have h5' : 0 ≤ W.prod.γ * yN (W.full c) plain z m - W.prod.uc * min (W.prod.D K) C := h5
    rw [min_eq_right hm] at h5'
    have h7 := mul_lt_mul_of_pos_left h1 (show 0 < W.prod.uc from hf.mreg.uc_pos)
    have h9 := mul_le_mul_of_nonneg_left h5' (sub_nonneg.mpr b.dc_lt_one.le : 0 ≤ 1 - dc)
    refine le_of_mul_le_mul_left ?_ (show 0 < W.prod.γ from hf.mreg.γ_pos)
    linarith
  have hYm : 0 < yN (W.full c) plain z m := hf.mreg.Y_pos hCm hKm
  -- names for what people consume together
  set R := rI (simW W (pw E) lbar) (omE E) W c z with hR
  set y := yI (simW W (pw E) lbar) (omE E) W c z with hy
  set cs : IHist S → ℝ := fun n => ∑ j, cN (W.house c) R y j (a j) n with hcs
  set Yo : IHist S → ℝ := yT (simW W (pw E) lbar) (W.full c) plain z with hYo
  have hYoe : ∀ n, yT (simW W (pw E) lbar) (W.full c) (hold (fun _ => m0) M) z n = Yo n := fun n => by
    rw [hYo]; unfold yT; rw [hk]
  set v := E.P.α + E.P.γ + omE E * Ls E with hv0
  have hvp : 0 < v := add_pos (add_pos H.reg.α_pos H.reg.γ_pos)
    (mul_pos g.om_pos (one_sub_ag_pos H))
  have hown := fun n => CompleteLoopAmendForever.owned_inf (W := W) (c := c) b.voteBase hv.clear n
  have hsum : ∀ n, cs n = capT (simW W (pw E) lbar) (W.full c) (hold (fun _ => m0) M) z n
      + wgT (simW W (pw E) lbar) (omE E) (W.full c) (hold (fun _ => m0) M) z n - z n 0 := by
    intro n
    have e1 : R = _ := (congrArg Prod.fst hnum).symm
    have e2 : y = _ := (congrArg Prod.snd hnum).symm
    rw [hcs]
    show ∑ j, (R n * ain (W.house c) j (a j) n + y j n - a j n) = _
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, hown n, ← hv.clear n, e1, e2]
    show capT _ _ _ _ n / kN _ _ _ n * _ + ∑ j, W.lab j n * _ - _ = _
    rw [← sum_mul, W.keep.lab_sum (ell_sum H) n, one_mul, hk, div_mul_cancel₀ _ (hB.K_pos n).ne']
  -- the saving condition, added up
  have hq0 : ∀ n s, 0 ≤ W.pr (ich n s) / W.pr n := fun n s =>
    (div_pos (h.pr_pos _) (h.pr_pos _)).le
  have hq1 : ∀ n, ∑ s, W.pr (ich n s) / W.pr n = 1 := fun n => by
    rw [← sum_div, h.pr_sum, div_self (h.pr_pos n).ne']
  have hret : ∀ n, 1 - E.P.δ ≤ R n := fun n => by
    have e1 : R n = _ := (congrFun (congrArg Prod.fst hnum) n).symm
    rw [e1]
    show _ ≤ capT _ _ _ _ n / kN _ _ _ n
    have hKn := kN_pos hf z n
    rw [le_div_iff₀ hKn]
    have h4 := mul_nonneg (sub_nonneg.mpr hf.cap_ok.le) (yT_low hf g hz n).2.1.le
    exact (le_add_of_nonneg_left h4).trans (incomes_low hf g hz n).1
  have hgrow : ∀ n, cs n ≤ g0 * mean ich (fun n s => W.pr (ich n s) / W.pr n) cs n := by
    intro n
    have hj : ∀ j, cN (W.house c) R y j (a j) n
        ≤ g0 * ∑ s, W.pr (ich n s) / W.pr n * cN (W.house c) R y j (a j) (ich n s) := by
      intro j
      have hβ := H.reg.β_pos j
      have hσ : 0 < E.σ j := one_pos.trans (b.σ_gt_one j)
      have hc0 := hv.pos j
      have h4 := save_ge (W := W) (c := c) (r := R) (y := y) (j := j) (a := a j) hβ (b.σ_gt_one j)
        hopen (hv.limits j) hc0 (hv.best j) n
      obtain ⟨hmp, h5⟩ := margin_mean (S := S) hσ (hq0 n) (hq1 n) fun s => hc0 (ich n s)
      set mn := ∑ s, W.pr (ich n s) / W.pr n * cN (W.house c) R y j (a j) (ich n s) with hmn
      have hbd : 0 < E.P.β j * (1 - E.P.δ) := mul_pos hβ hδ
      have h6 : E.P.β j * (1 - E.P.δ) * mn ^ (-E.σ j) ≤ cN (W.house c) R y j (a j) n ^ (-E.σ j) := by
        have h7 : ∑ s, W.pr (ich n s) * ((1 - E.P.δ) * cN (W.house c) R y j (a j) (ich n s) ^ (-E.σ j))
            ≤ ∑ s, W.pr (ich n s) * R (ich n s) * cN (W.house c) R y j (a j) (ich n s) ^ (-E.σ j) :=
          sum_le_sum fun s _ => by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hret _)
              (Real.rpow_nonneg (hc0 _).le _)) (h.pr_pos _).le
        have h8 : W.pr n * ∑ s, W.pr (ich n s) / W.pr n * cN (W.house c) R y j (a j) (ich n s) ^ (-E.σ j)
            = ∑ s, W.pr (ich n s) * cN (W.house c) R y j (a j) (ich n s) ^ (-E.σ j) := by
          rw [mul_sum]
          refine sum_congr rfl fun s _ => ?_
          have := (h.pr_pos n).ne'
          field_simp
        have h9 : ∑ s, W.pr (ich n s) * ((1 - E.P.δ) * cN (W.house c) R y j (a j) (ich n s) ^ (-E.σ j))
            = (1 - E.P.δ) * ∑ s, W.pr (ich n s) * cN (W.house c) R y j (a j) (ich n s) ^ (-E.σ j) := by
          rw [mul_sum]; exact sum_congr rfl fun s _ => by ring
        refine le_of_mul_le_mul_left ?_ (h.pr_pos n)
        refine le_trans ?_ h4
        refine le_trans ?_ (mul_le_mul_of_nonneg_left h7 hβ.le)
        rw [h9, ← h8]
        have h10 := mul_le_mul_of_nonneg_left h5 (mul_pos hbd (h.pr_pos n)).le
        refine le_trans (le_of_eq ?_) (h10.trans (le_of_eq ?_))
        · show W.pr n * (E.P.β j * (1 - E.P.δ) * mn ^ (-E.σ j)) = _
          ring
        · show _ = E.P.β j * ((1 - E.P.δ) * _)
          ring
      have h7 : (E.P.β j * (1 - E.P.δ)) ^ (1 / E.σ j) * cN (W.house c) R y j (a j) n ≤ mn := by
        by_contra hno
        push Not at hno
        have h8 := Real.rpow_lt_rpow_of_neg hmp hno (by linarith : -E.σ j < 0)
        rw [Real.mul_rpow (Real.rpow_nonneg hbd.le _) (hc0 n).le, ← Real.rpow_mul hbd.le,
          show 1 / E.σ j * -E.σ j = -1 by field_simp, Real.rpow_neg_one, inv_mul_lt_iff₀ hbd] at h8
        linarith
      have h8 := mul_le_mul_of_nonneg_right (w.grow j) (hc0 n).le
      have h9 := mul_le_mul_of_nonneg_left h7 w.g_pos.le
      linarith
    refine (sum_le_sum fun j _ => hj j).trans (le_of_eq ?_)
    rw [← mul_sum, sum_comm]
    unfold mean
    simp only [hcs, mul_sum]
  -- what is consumed at `m`
  have hfirst : (E.P.α - thi * lbar + omE E * (Ls E - (1 - tlo) * lbar)) * yN (W.full c) plain z m
      + ((1 - E.P.δ) / t - 1) * K' ≤ cs m := by
    rw [hsum]
    obtain ⟨i1, i2, -⟩ := incomes_low hf g hz m
    have l1 := (yT_low hf g hz m).1
    have e4 : yN (W.full c) (hold (fun _ => m0) M) z m = yN (W.full c) plain z m := by
      unfold yN; rw [hk]
    rw [e4] at l1
    rw [hk] at i1
    have j1 := mul_le_mul_of_nonneg_left l1 (sub_nonneg.mpr hf.cap_ok.le)
    have j2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l1
      (sub_nonneg.mpr hf.wage_ok.le)) g.om_pos.le
    have j3 : (1 - E.P.δ) / t * K' ≤ (1 - E.P.δ) * K := by
      rw [div_mul_eq_mul_div, div_le_iff₀ w.t_pos]
      have := mul_le_mul_of_nonneg_left h2.le hδ.le
      linarith
    have i1' : (E.P.α - thi * lbar) * yT (simW W (pw E) lbar) (W.full c) (hold (fun _ => m0) M) z m
      + (1 - E.P.δ) * K ≤ capT (simW W (pw E) lbar) (W.full c) (hold (fun _ => m0) M) z m := i1
    have j1' : (E.P.α - thi * lbar) * yN (W.full c) plain z m ≤ (E.P.α - thi * lbar)
      * yT (simW W (pw E) lbar) (W.full c) (hold (fun _ => m0) M) z m := j1
    have j2' : omE E * ((Ls E - (1 - tlo) * lbar) * yN (W.full c) plain z m)
      ≤ wgT (simW W (pw E) lbar) (omE E) (W.full c) (hold (fun _ => m0) M) z m := j2.trans i2
    linarith
  have hφ : 0 ≤ phi E ((1 - tlo) * lbar) 0 :=
    zero_le_one.trans (ph_facts hf g le_rfl hb0).1
  have htop : 0 ≤ W.prod.top K' := by
    have := hf.mreg.Y_le_top (C := 1) one_pos hK'0
    exact (hf.mreg.Y_pos one_pos hK'0).le.trans this
  obtain ⟨e0, e1⟩ := eD_mem H
  have hend := runs_down (ch := ich) (q := fun n s => W.pr (ich n s) / W.pr n) hq0 hq1
    (C := cs) (A := fun n => z n 0) (Y := fun n => v * Yo n) (g := g0) (d := 1 - E.P.δ)
    (b := v * (phi E ((1 - tlo) * lbar) 0 * W.prod.top K')) (k := K') (e := eD E)
    (U := (E.P.α - thi * lbar + omE E * (Ls E - (1 - tlo) * lbar)) * yN (W.full c) plain z m)
    (D := (1 - E.P.δ) / t - 1) (r := left E t g0) (n := m) (L := L)
    w.g_pos hδ.le (mul_nonneg hvp.le (mul_nonneg hφ htop)) hK'0 e0 e1 (fun n => (hA0 n).le) rfl
    hgrow (fun n s => ?_) (fun n s => ?_) hfirst rfl (fun i => rfl) (fun i hi hr => ?_) L le_rfl
  · exact absurd hend (not_le.2 w.spent)
  · rw [hsum]
    obtain ⟨-, -, -, i4, i5⟩ := incomes_low hf g hz (ich n s)
    rw [hk, hKc] at i4
    have i4' : capT (simW W (pw E) lbar) (W.full c) (hold (fun _ => m0) M) z (ich n s)
      ≤ (E.P.α + E.P.γ) * Yo (ich n s) + (1 - E.P.δ) * z n 0 := by
      rw [← hYoe]; exact i4
    have i5' : wgT (simW W (pw E) lbar) (omE E) (W.full c) (hold (fun _ => m0) M) z (ich n s)
      ≤ omE E * (Ls E * Yo (ich n s)) := by rw [← hYoe]; exact i5
    rw [hv0]; linarith
  · have h4 := (yT_low hf g hz (ich n s)).2.2
    rw [hk, hKc] at h4
    have h5 := hscale hK'0 (div_pos (hA0 n) hK'0)
    rw [div_mul_cancel₀ _ hK'0.ne'] at h5
    have h4' : Yo (ich n s) ≤ phi E ((1 - tlo) * lbar) 0 * W.prod.top (z n 0) := by
      rw [← hYoe]; exact h4
    rw [h5] at h4'
    calc v * Yo (ich n s) ≤ v * _ := mul_le_mul_of_nonneg_left h4' hvp.le
      _ = _ := by ring
  · have h4 := mul_le_mul_of_nonneg_right (w.later i hi) hYm.le
    have hl : 0 ≤ left E t g0 i ^ eD E := Real.rpow_nonneg hr _
    have h5 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hvp.le (mul_nonneg hφ hl))
    have h6 : (E.P.α - thi * lbar + omE E * (Ls E - (1 - tlo) * lbar)) / g0 ^ (i + 1)
        * yN (W.full c) plain z m = (E.P.α - thi * lbar + omE E * (Ls E - (1 - tlo) * lbar))
        * yN (W.full c) plain z m / g0 ^ (i + 1) := by ring
    rw [← h6]
    refine le_trans ?_ h4
    calc _ = v * (phi E ((1 - tlo) * lbar) 0 * left E t g0 i ^ eD E) * W.prod.top K' := by ring
      _ ≤ _ := h5
      _ = _ := by rw [hv0]; ring

/-- With no closures in a row, financing is open at every node. -/
theorem open_of_zero {S : Type u} [Fintype S] {W : VInf S I κ J} (h : InfOK W lbar 0)
    (n : IHist S) : W.kap n = 1 := by
  by_contra hne
  have := h.rows n
  rw [CompleteLoopNodeRange.row_eq, ite_eq_right hne] at this
  omega

variable [Nonempty I]

/-- **Votes that move hours, with no last date, and no rule on the use of compute (PROVED).** As
`CompleteLoopHoursVoteCut.split_votes`, where compute may wear out more slowly (`WearsSlow`), and
financing is never shut. Compute is scarce at every node. -/
theorem split_votes_slow_wear {L : ℕ} (b : SplitCore E x0 dc bc tlo thi r lbar)
    (h0 : capTot E.P ≤ demS E E.P.K0 ((1 - tlo) * lbar))
    (w : WearsSlow E dc (thi * lbar) ((1 - tlo) * lbar) t g0 L)
    (hj : ∀ j, 0 < E.e j ∨ E.P.β j * (1 - E.P.δ) ^ (1 - E.σ j) < 1) :
    ∃ m0 M c ch, 0 < m0 ∧ m0 ≤ E.P.K0 ∧ E.P.K0 ≤ M ∧ 0 < c ∧
      ∀ (S : Type u) [Fintype S] [DecidableEq S] [Nonempty S] (W : VInf S I κ J),
        W.toVData = splitD E x0 dc bc tlo thi r lbar → InfOK W lbar 0 →
        ∃ z a, VoteEqI (market E) (omE E) W c z a ∧ InBand W c m0 M ch z ∧
          ∀ n, cap (W.full c) z n ≤ demS E (kN (W.full c) plain z n) ((1 - tlo) * lbar) := by
  obtain ⟨m0, M, c, ch, h1, h2, h3, h4, hall⟩ := hours_limit.{u} b hj 0
  refine ⟨m0, M, c, ch, h1, h2, h3, h4, fun S _ _ _ W hW h => ?_⟩
  obtain ⟨z, a, hv, hB, hf, g, hz, -⟩ := hall S W hW h
  have hs1 := stays_scarce b h0 w hW h (open_of_zero h) hv hB hf g hz
  obtain ⟨D', lam, kap, pr, lq, lab, lo, hi, rl, keep⟩ := W
  obtain rfl : D' = _ := hW
  set W : VInf S I κ J := ⟨splitD E x0 dc bc tlo thi r lbar, lam, kap, pr,
    lq, lab, lo, hi, rl, keep⟩ with hWd
  have hτ0 := b.tau0
  have hτ1 : (1 - tlo) * lbar < Ls E := b.wage_ok
  have hτm : ∀ n, ∀ s ∈ Set.Icc tlo thi, 0 ≤ (1 - s) * W.lam n ∧
      (1 - s) * W.lam n ≤ (1 - tlo) * lbar := fun n s hs' =>
    levy_between b (h.lam_nonneg n) (h.lam_le n) hs'
  have ect : capThT (simW W (pw E) lbar) (W.full c) (hold (fun _ => m0) M) z
      = capThT (simW W (pw E) lbar) (W.full c) plain z := by
    funext m θ; unfold capThT
    rw [(numsT_plain (W := W) (c := c) (om := omE E) hB.capital _).2.1]
  have hs2 : ∀ n, cap (W.full c) z n ≤ demS E (kN (W.full c) plain z n) ((1 - tlo) * lbar) :=
    fun n => (hs1 n).trans (CompleteLoopHoursLasts.low_D b.hreg hτ0 hτ1 (hB.K_pos n)).le
  refine ⟨z, a, voteEqI_congr (fun n s hs' => ?_) (fun n i hi θ hθ => ?_) hv, hB, hs2⟩
  · obtain ⟨t0, t1⟩ := hτm n s ((W.full c).wide hs')
    exact ⟨(CompleteLoopHoursLasts.YM_low b.hreg hτ0 hτ1 (hB.K_pos n) (hB.C_pos n) (hs1 n) t0 t1).symm,
      (CompleteLoopHoursLasts.rentM_low b.hreg hτ0 hτ1 (hB.K_pos n) (hB.C_pos n) (hs1 n) t0 t1).symm⟩
  · obtain ⟨t0, t1⟩ := hτm i _ ((W.full c).wide (hz i).2.2.1)
    have hin : Inner (W.full c) n := ⟨i, hi⟩
    have hKe : hold (fun _ : IHist S => m0) M n (z n 0) = kN (W.full c) plain z i := by
      unfold hold kN
      rw [hi, min_eq_left (hB.capital n).2, max_eq_right (hB.capital n).1]; rfl
    have hC0 : 0 < capThT (simW W (pw E) lbar) (W.full c) plain z n θ := by
      rw [← ect]; exact capThT_pos hf g hz hθ
    -- what is left of old compute is wanted, because all compute is
    have hold' : (1 - W.dc) * cap (W.full c) z n ≤ W.prod.D (kN (W.full c) plain z i) := by
      have e1 : cap (W.full c) z i
          = capThT (simW W (pw E) lbar) (W.full c) (hold (fun _ => m0) M) z n (z n 3) := by
        have e2 : cap (W.full c) z i = z n 1 := by unfold cap; rw [hi]
        rw [e2, hv.build n, ect]; unfold capOutT; exact ite_eq_left hin
      have h6 := div_nonneg (spT_bounds hf g hz n (hz n).2.2.2).1 hf.bc_pos.le
      have h7 := hs1 i
      rw [e1] at h7
      exact (le_add_of_nonneg_right h6).trans h7
    have hCD : capThT (simW W (pw E) lbar) (W.full c) plain z n θ
        ≤ W.prod.D (kN (W.full c) plain z i) := by
      rw [← ect]
      refine (capThT_le hf g hz hin hθ).trans (max_le ?_ hold')
      rw [hKe]; exact le_rfl
    exact ⟨(CompleteLoopHoursLasts.YM_low b.hreg hτ0 hτ1 (hB.K_pos i) hC0 hCD t0 t1).symm,
      (CompleteLoopHoursLasts.rentM_low b.hreg hτ0 hτ1 (hB.K_pos i) hC0 hCD t0 t1).symm⟩

end Hours

/-! ## Yearly numbers -/

section Witness

open CompleteLoopTreeRangeWitness CompleteLoopCapitalRange CompleteLoopHoursTree
  CompleteLoopHoursVoteTight
open CompleteLoopHoursLasts (Wears)

theorem yearS_om : omE yearH = 1 / 2 := by
  show 1 / (1 + (1 : ℝ)) = _; norm_num

/-- `x ^ (33/64)` is at most `y` when `x` is at most `y ^ 2` and `y` is at most one. -/
theorem pow_e {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y ^ 2) (hy : 0 ≤ y) (h1 : y ≤ 1) :
    x ^ (33 / 64 : ℝ) ≤ y := by
  calc x ^ (33 / 64 : ℝ) ≤ (y ^ 2) ^ (33 / 64 : ℝ) := Real.rpow_le_rpow hx h (by norm_num)
    _ = y ^ (33 / 32 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num
    _ ≤ y ^ (1 : ℝ) := by
      rcases hy.eq_or_lt with h0 | h0
      · rw [← h0, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
      · exact Real.rpow_le_rpow_of_exponent_ge h0 h1 (by norm_num)
    _ = y := Real.rpow_one y

/-- The growth bound at patience of at least `0.94` and a return of at least `0.92`. -/
theorem yearS_grow (j : Fin 2) :
    1 ≤ (yearH.P.β j * (1 - yearH.P.δ)) ^ (1 / yearH.σ j) * (27 / 25) :=
  yearS_wears.grow j

/-- **`WearsSlow` holds with compute losing a fifth a year (PROVED).** Three dates ahead. -/
theorem yearS_slow : WearsSlow yearH (1 / 5) (1 / 50) (1 / 50) (13 / 20) (27 / 25) 3 := by
  obtain ⟨hL, hD, hp⟩ := yearS_shares
  have hφ0 : 0 ≤ phi yearH (1 / 50) 0 := by
    unfold phi; rw [hL]; exact Real.rpow_nonneg (by norm_num) _
  have hφ : phi yearH (1 / 50) 0 ≤ 61 / 60 := by
    unfold phi; rw [hL, hp]
    calc ((31 / 50 - 0) / (31 / 50 - 1 / 50) : ℝ) ^ (31 / 69 : ℝ)
        ≤ ((31 / 50 - 0) / (31 / 50 - 1 / 50)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ ≤ ((61 / 60) ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      _ = 61 / 60 := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by norm_num)]
  have e1 : yearH.P.α = 33 / 100 := rfl
  have e2 : yearH.P.γ = 1 / 20 := rfl
  have e3 : yearH.P.δ = 2 / 25 := rfl
  have l0 : left yearH (13 / 20) (27 / 25) 0 = 1 := rfl
  have l1 : left yearH (13 / 20) (27 / 25) 1 = 174 / 325 := by
    show (1 - yearH.P.δ) * left yearH _ _ 0 - ((1 - yearH.P.δ) / _ - 1) / _ = _
    rw [l0, e3]; norm_num
  have l2 : left yearH (13 / 20) (27 / 25) 2 < 14 / 100 ∧ 13 / 100 < left yearH (13 / 20) (27 / 25) 2 := by
    have : left yearH (13 / 20) (27 / 25) 2
      = (1 - yearH.P.δ) * left yearH (13 / 20) (27 / 25) 1 - ((1 - yearH.P.δ) / (13 / 20) - 1)
        / (27 / 25) ^ 2 := rfl
    rw [this, l1, e3]; norm_num
  refine ⟨by norm_num, by norm_num, ?_, yearS_grow, fun i hi => ?_, ?_⟩
  · rw [hD]
    have h : (1 - 1 / 5 : ℝ) = ((4 / 5 : ℝ) ^ (64 : ℕ)) ^ (1 / 64 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have h' : (13 / 20 : ℝ) ^ (33 / 64 : ℝ) = ((13 / 20 : ℝ) ^ (33 : ℕ)) ^ (1 / 64 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h, h']
    exact Real.rpow_le_rpow (by positivity) (by norm_num) (by norm_num)
  · rw [hL, hD, yearS_om, e1, e2]
    interval_cases i
    · rw [l0, Real.one_rpow]; linarith
    · have h2 := pow_e (x := left yearH (13 / 20) (27 / 25) 1) (y := 3 / 4) (by rw [l1]; norm_num)
        (by rw [l1]; norm_num) (by norm_num) (by norm_num)
      have h3 := mul_le_mul hφ h2 (Real.rpow_nonneg (by rw [l1]; norm_num) _) (by norm_num)
      norm_num at h3 ⊢; linarith
    · have h2 := pow_e (x := left yearH (13 / 20) (27 / 25) 2) (y := 3 / 4) (by linarith [l2.2])
        (by linarith [l2.1]) (by norm_num) (by norm_num)
      have h3 := mul_le_mul hφ h2 (Real.rpow_nonneg (by linarith [l2.2]) _) (by norm_num)
      norm_num at h3 ⊢; linarith
  · have : left yearH (13 / 20) (27 / 25) 3
      = (1 - yearH.P.δ) * left yearH (13 / 20) (27 / 25) 2 - ((1 - yearH.P.δ) / (13 / 20) - 1)
        / (27 / 25) ^ 3 := rfl
    rw [this, e3]
    have := l2.1
    norm_num at this ⊢; linarith

/-- **NEGATIVE: one date ahead is not enough at a fifth a year.** The condition of
`CompleteLoopHoursVoteCut.split_votes` cannot be met at these numbers, whatever `t` and `g0`. -/
theorem one_date_NEGATIVE : ¬ ∃ t g0, Wears yearH (1 / 5) (1 / 50) (1 / 50) t g0 := by
  rintro ⟨t, g0, W⟩
  obtain ⟨-, hD, -⟩ := yearS_shares
  have e3 : yearH.P.δ = 2 / 25 := rfl
  have hg : 1 ≤ g0 := by
    have h1 := W.grow 0
    have h2 : (yearH.P.β 0 * (1 - yearH.P.δ)) ^ (1 / yearH.σ 0) ≤ 1 := by
      refine Real.rpow_le_one ?_ ?_ (by rw [show yearH.σ 0 = 2 from rfl]; norm_num)
      · exact mul_nonneg (yearH_reg.reg.β_pos 0).le (by rw [e3]; norm_num)
      · have h3 : yearH.P.β 0 < 1 := yearE_plain.β_lt_one 0
        rw [e3]; linarith
    nlinarith [W.g0_pos]
  have h1 := W.capital
  have h2 := W.wear
  rw [e3] at h1
  rw [hD] at h2
  have ht := W.t_pos
  have h3 : t ≤ (7 / 10) ^ 2 := by nlinarith
  have h4 := pow_e ht.le h3 (by norm_num) (by norm_num)
  linarith

/-- An economy of good and bad years, each with chance one half. The levy is 1% of output, and
2% in the year after a bad one. Financing is never shut. -/
noncomputable def yearO : VInf (Fin 2) (Fin 2) (Fin 1) (Fin 1) :=
  { splitD yearH ![3 / 4, 1 / 4] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule (1 / 50) with
    lam := fun n => if ∃ h : 0 < n.1, n.2 ⟨n.1 - 1, by omega⟩ = 1 then 1 / 50 else 1 / 100
    kap := fun _ => 1
    pr := fun n => (1 / 2) ^ n.1 }

theorem yearO_ok : InfOK yearO (1 / 50) 0 where
  lam_nonneg := fun n => by
    show (0 : ℝ) ≤ if _ then 1 / 50 else 1 / 100
    split_ifs <;> norm_num
  lam_le := fun n => by
    show (if _ then (1 / 50 : ℝ) else 1 / 100) ≤ 1 / 50
    split_ifs <;> norm_num
  open_or := fun _ => Or.inr rfl
  rows := fun n => by rw [CompleteLoopNodeRange.row_eq]; simp [yearO]
  pr_pos := fun n => by show (0 : ℝ) < (1 / 2) ^ n.1; positivity
  pr_root := fun _ => rfl
  pr_sum := fun n => by
    show ∑ _s : Fin 2, (1 / 2 : ℝ) ^ (n.1 + 1) = (1 / 2) ^ n.1
    rw [Fin.sum_univ_two, pow_succ]; ring

/-- **Witness at yearly numbers (PROVED, non-vacuity).** Capital loses 8% a year and compute a
fifth. There is a vote equilibrium with no last date and no rule on the use of compute, compute
is scarce at every node, and the levy after a good year and after a bad one differ. The condition of
`split_votes` fails here. -/
theorem slow_witness : ∃ c > 0, ∃ z a, VoteEqI (market yearH) (omE yearH) yearO c z a ∧
    (∀ n, 0 < cap (yearO.full c) z n ∧
      cap (yearO.full c) z n ≤ demS yearH (kN (yearO.full c) plain z n) (1 / 50)) ∧
    (∀ n, 0 < yearO.lam n) ∧ (∀ n, yearO.lam (ich n 0) < yearO.lam (ich n 1)) ∧
    ¬ ∃ t g0, Wears yearH (1 / 5) (1 / 50) (1 / 50) t g0 := by
  have b := yearS_core (dc := 1 / 5) (by norm_num) (by norm_num)
  have e : ((1 : ℝ) - 0) * (1 / 50) = 1 / 50 := by norm_num
  have e' : (1 : ℝ) * (1 / 50) = 1 / 50 := by norm_num
  have h0 : capTot yearH.P ≤ demS yearH yearH.P.K0 ((1 - 0) * (1 / 50)) := by
    have hc : capTot yearH.P = 1 / 4 := by simp [capTot, yearH, scarceP]
    rw [hc, e]; exact yearS_start
  have w : WearsSlow yearH (1 / 5) (1 * (1 / 50)) ((1 - 0) * (1 / 50)) (13 / 20) (27 / 25) 3 := by
    rw [e, e']; exact yearS_slow
  obtain ⟨m0, M, c, ch, -, -, -, hc, hall⟩ := split_votes_slow_wear.{0} b h0 w fun j =>
    Or.inl (by fin_cases j <;> norm_num [yearH])
  obtain ⟨z, a, hv, hB, hs⟩ := hall (Fin 2) yearO rfl yearO_ok
  rw [e] at hs
  have hl : ∀ n s, yearO.lam (ich n s) = if s = 1 then 1 / 50 else 1 / 100 := fun n s => by
    show (if _ then (1 / 50 : ℝ) else 1 / 100) = _
    refine if_congr ⟨fun ⟨_, h⟩ => ?_, fun h => ⟨Nat.succ_pos _, ?_⟩⟩ rfl rfl
    · simpa [ich, Fin.snoc] using h
    · simpa [ich, Fin.snoc] using h
  refine ⟨c, hc, z, a, hv, fun n => ⟨hB.C_pos n, hs n⟩, fun n => ?_, fun n => ?_, one_date_NEGATIVE⟩
  · show (0 : ℝ) < if _ then 1 / 50 else 1 / 100
    split_ifs <;> norm_num
  · rw [hl, hl]; norm_num

end Witness

end CoreIdleYearly

#print axioms CoreIdleYearly.ahead_pow
#print axioms CoreIdleYearly.runs_down
#print axioms CoreIdleYearly.save_ge
#print axioms CoreIdleYearly.margin_mean
#print axioms CoreIdleYearly.eD_mem
#print axioms CoreIdleYearly.stays_scarce
#print axioms CoreIdleYearly.open_of_zero
#print axioms CoreIdleYearly.split_votes_slow_wear
#print axioms CoreIdleYearly.yearS_slow
#print axioms CoreIdleYearly.one_date_NEGATIVE
#print axioms CoreIdleYearly.yearO_ok
#print axioms CoreIdleYearly.slow_witness
