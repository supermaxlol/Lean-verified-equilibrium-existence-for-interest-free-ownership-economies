/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreProportionUnlikeCurvature
import CompleteLoopLongShare

/-!
# Who runs out of claims, and whether they stay out

`CoreUnlikeCurvature.somebody_runs_out_unlike_curvature` proves that when
patience differs, somebody holds no claims at some date, whatever the
curvatures are. It does not say who, and it does not say they stay out.
This file is the exact attempt at the two outcomes question through that
door: who runs out, whether they stay out, and what that leaves for a
second outcome with differing savers.

## PROVED

- `weighted_step_le`: the weighted ratio of what the less patient eats,
  to the power of its own curvature, over what the more patient eats, to
  the power of its own, is multiplied by at most the ratio of the
  patiences at the next date, as long as the less patient holds claims
  at this date. The more patient need not hold anything: its margin
  condition is only the inequality `CompleteLoopLongShare.euler_ge`,
  and the less patient's is the equality
  `CompleteLoopLongShare.euler_line`. This is
  `CoreUnlikeCurvature.weighted_step` with one equality dropped to the
  inequality every household satisfies, and the return still cancels.
  Nothing about the split, the vote or the path of compute is used.
- `less_patient_runs_out_unlike_curvature`: so it is the less patient
  household that runs out, and it runs out again and again. In the
  setting of `CoreOneWhenUnlike`, a certain future with financing open,
  two households of unlike patience, curvatures anything, and the less
  patient doing some of the work: after every date there is a later date
  at which the less patient holds no claims. This names the somebody of
  `somebody_runs_out_unlike_curvature` and makes it infinitely often,
  with no equality of curvatures asked. The floor under what the less
  patient eats is paid for by its pay
  (`CompleteLoopAmendForever.income_floor` and `even_floor`, with its
  own curvature). The top on what the more patient eats is paid for by
  the band (`Givens.eat_top`, with the claims added up by
  `CoreReads.ain_sum`). No other quantity is received, so nothing is
  left unpaid. Reuse, not re-proof: with one curvature this is the
  who of `CompleteLoopLongShareWorkers.runs_out`, whose step is
  `loses_ground`; here the step is weighted, so unlike curvature is
  allowed, and the floor is the band floor above rather than an assumed
  income floor.
- `pair_less_patient_runs_out`: the same read on two outcomes at once.
  Two outcomes in one band, with the same split and the same path of
  compute, savers differing in patience, the less patient doing some of
  the work. In each outcome the less patient holds no claims at dates
  that never stop coming. So a second outcome, if there is one, is not
  an outcome in which the less patient eventually holds claims for
  good, in either outcome. That class is empty. This is a corollary of
  the theorem above applied twice; it neither gives two outcomes nor
  rules two outcomes out.
- `weighted_step_ge` and `weighted_step_eq`: the reverse step. When
  the more patient holds claims at a date, the weighted ratio is
  multiplied by at least the ratio of the patiences at the next date,
  the less patient holding or not; when both hold it is multiplied by
  exactly that ratio. This is `weighted_step_le` with the equality
  and the inequality swapped between the two households, reusing
  `CompleteLoopLongShare.euler_line` and `euler_ge`; the return
  cancels the same way. So the ratio falls by the full factor on
  dates the less patient holds, and can climb back only on dates the
  more patient holds and the less patient does not.
- `somebody_holds` and `two_person_out_step_ge`: somebody holds
  claims at every date of an outcome in the band, paid for by
  clearing (`VoteEq.clear`) against the floor of the band
  (`Out.band`, `Givens.m0_pos`); nothing is received from nowhere.
  With only the two households, a date the less patient is out is a
  date the more patient holds, so the reverse step applies there.
- `come_back_eats_below_pay`: coming back has an exact price. If the
  less patient holds nothing at a date and holds claims at the next,
  then at the next date it eats less than its pay there, because no
  claims come into that date (`CompleteLoopLongShare.ain_succ`) and
  the claims it carries out are taken off its pay in its budget, and
  its patience times the return into that date is at most what it
  eats there over what it ate at the date it was out, to its
  curvature, by `euler_ge`. A return into the comeback date that is
  too high against that eating ratio rules the comeback out. The pay
  and the return are the outcome's own; no quantity is assumed.
- `pair_out_for_good_or_back`: the exact classification of a pair.
  In each of two outcomes the less patient is out at dates that never
  stop coming, and in each it either stays out from some date on or
  comes back at dates that never stop coming. There is no third
  shape. Which shape occurs in an outcome is not decided here.
- `holder_return_eq`: a holder pins the return to its eating growth.
  Patience times the return into the next date is exactly eating at
  the next date over eating at this date, to its curvature, by
  `euler_line`. Two outcomes in which the same household holds at a
  date and the returns into the next date differ are outcomes in
  which its eating growth differs there.
- `two_person_more_patient_holds_often` and
  `pair_more_patient_holds_often`: with only the two households, the
  more patient holds claims at dates that never stop coming, in one
  outcome and in each of two outcomes, because the less patient is
  out at such dates and somebody holds at each of them. Holding at
  every late date is not shown.

## NEGATIVE

- `stays_out_NEGATIVE`: infinitely often cannot be upgraded to stays
  out from the margin equations, the bounds and the less patient's
  budget alone. Two paths meeting the margin equations at returns that
  alternate between `2` and `81 / 128`, patiences `8 / 9` and `25 / 32`,
  one curvature `2`. The more patient eats `3`, then `4`, then `3`
  again, meeting its margin equation at every date. The less patient
  eats `4`, then `5`, then `4` again, on a fixed pay of `13 / 3`,
  carrying `1 / 3` of claims at even dates and none at odd dates. Its
  margin equation holds at every date it carries claims, and the
  margin inequality holds at every date. What each eats stays between
  a fixed floor and a fixed top. So the less patient runs out again
  and again and comes back again and again: there is no date from
  which it stays out. These are paths meeting the equations, not an
  outcome of the core. The pay is assumed, not paid for by production;
  the more patient's budget, the clearing of claims, the vote and the
  link from capital to the return are all absent. That absence is the
  point: a stays-out proof in an outcome must use one of those, and
  the alternating return is what such a proof has to rule out.
- Dropping unlike patience, or the floor, or the top, breaks the who
  theorem the ways already shown: `equal_patience_witness_unlike_curvature`,
  `drift_witness_unlike_curvature` and the proportion counterexamples
  of `CoreProportionUnlikeCurvature`. No separate examples are claimed.
- `stays_out_witness`: the other shape also occurs at the margin
  level. At a fixed return of `9 / 8`, patiences `8 / 9` and
  `25 / 32`, one curvature `2`, the more patient eats `3` at every
  date and meets its margin equation, the less patient eats its pay
  of `4` and holds nothing at any date, meeting the margin
  inequality. So both shapes of `pair_out_for_good_or_back` occur
  for paths meeting the margin equations and the less patient's
  budget, with the pay and the return assumed as in
  `stays_out_NEGATIVE`; neither shape is ruled out there, and
  neither path is an outcome of the core.

## Limits

- The less patient runs out again and again. It is not shown that it
  stays out in an outcome, and by `stays_out_NEGATIVE` that cannot
  follow from the margin equations and bounds alone.
- That an outcome in the band exists at all, with unlike patience, is
  not shown here, as in `CoreUnlikeCurvature`. The counterexample
  paths show the margin hypotheses are not empty; they are not an
  outcome and no outcome is claimed from them.
- A certain future with financing open is used. Real risk, and nodes
  where financing closes, are not covered.

## OPEN

- Whether savers who differ in patience, or in curvature, can give two
  outcomes with the split fixed, in a certain future or under real
  risk. By `pair_out_for_good_or_back`, in a certain future any such
  pair has the less patient out of claims at dates that never stop
  coming in both outcomes, and in each outcome it either stays out
  from some date on or comes back at dates that never stop coming.
  Which of those two shapes an outcome can take is OPEN: both occur
  at the margin level (`stays_out_witness`, `stays_out_NEGATIVE`),
  so deciding it needs the return tied to capital in the band, or
  the vote, or clearing beyond `somebody_holds`, none of which the
  margin equations carry. By `come_back_eats_below_pay` a comeback
  needs the return into the comeback date held down against the
  eating ratio there; whether capital in the band can keep doing
  that, again and again, is the exact point left. Even with stays
  out, one outcome from that date on, with the more patient as sole
  saver, is not proved here. No example of two outcomes is known
  here, and none is claimed.
-/

namespace CoreWhoRunsOut

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopRationed
  CompleteLoopTree CompleteLoopTreeInf CompleteLoopNodeRange CompleteLoopVoteTreeHouse
  CompleteLoopVoteTree CompleteLoopVoteTreeRange CompleteLoopVoteNode CompleteLoopVoteTreeCut
  CompleteLoopVoteMarket CompleteLoopOneOutcome CompleteLoopOutcomes CrraGeneralSigma
  CorePriceWhenShut CoreOneWhenUnlike CoreUnlikePatience CoreUnlikeCurvature
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par dat dat_succ dat_mono dat_add dat_mul dsum_eq crraE crraE_eq)
open CorePartPrices (eatN)
open CompleteLoopLongShare (at' euler_line euler_ge)

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  {W : VInf Unit I κ J} {lbar c m0 M cT e : ℝ} {k : ℕ}
  {z z' : Plan (IHist Unit)} {a a' : I → IHist Unit → ℝ}

/-- **The weighted ratio falls while the less patient holds (PROVED).**
Two households, unlike patience and unlike curvature allowed. The less
patient `j` holds claims at date `t`; the more patient `i` need not
hold anything. What `j` eats, to the power of its own curvature, over
what `i` eats, to the power of its own, is multiplied by at most the
ratio of the patiences at the next date. The return is the same for
both, so it cancels. -/
theorem weighted_step_le (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (h : W.VoteEq c z a) (hk : ∀ n, W.kap n = 1) {i j : I} {t : ℕ}
    (hj : 0 < a j (at' t)) :
    eatN W c z a j (at' (t + 1)) ^ W.σ j / eatN W c z a i (at' (t + 1)) ^ W.σ i
      ≤ (W.P.β j / W.P.β i)
        * (eatN W c z a j (at' t) ^ W.σ j / eatN W c z a i (at' t) ^ W.σ i) := by
  have hci : ∀ m, 0 < eatN W c z a i m := h.pos i
  have hcj : ∀ m, 0 < eatN W c z a j m := h.pos j
  have hβi : 0 < W.P.β i := b.reg.β_pos i
  have hβj : 0 < W.P.β j := b.reg.β_pos j
  -- the less patient holds, so its margin condition is an equality;
  -- the more patient's is the inequality every household satisfies
  have ej : eatN W c z a j (at' t) ^ (-W.σ j)
      = W.P.β j * W.r c z (at' (t + 1)) * eatN W c z a j (at' (t + 1)) ^ (-W.σ j) :=
    euler_line b ho hk h hj
  have ei : W.P.β i * W.r c z (at' (t + 1)) * eatN W c z a i (at' (t + 1)) ^ (-W.σ i)
      ≤ eatN W c z a i (at' t) ^ (-W.σ i) :=
    euler_ge b ho hk h i t
  have hR : 0 < W.r c z (at' (t + 1)) := by
    have h1 : (0 : ℝ) < W.P.β j * W.r c z (at' (t + 1))
        * eatN W c z a j (at' (t + 1)) ^ (-W.σ j) := by
      rw [← ej]; exact Real.rpow_pos_of_pos (hcj _) _
    exact pos_of_mul_pos_right
      (pos_of_mul_pos_left h1 (Real.rpow_pos_of_pos (hcj _) _).le) hβj.le
  -- both margin conditions read forwards
  have gj : eatN W c z a j (at' (t + 1)) ^ W.σ j
      = W.P.β j * W.r c z (at' (t + 1)) * eatN W c z a j (at' t) ^ W.σ j := by
    have key : ∀ {A B β : ℝ}, 0 < β →
        A⁻¹ = β * W.r c z (at' (t + 1)) * B⁻¹ → B = β * W.r c z (at' (t + 1)) * A := by
      intro A B β hβ h1
      have h2 : B⁻¹ = A⁻¹ / (β * W.r c z (at' (t + 1))) := by
        rw [eq_div_iff (mul_ne_zero hβ.ne' hR.ne'), h1]
        ring
      calc B = (B⁻¹)⁻¹ := (inv_inv B).symm
        _ = (A⁻¹ / (β * W.r c z (at' (t + 1))))⁻¹ := congrArg Inv.inv h2
        _ = (β * W.r c z (at' (t + 1))) / A⁻¹ := inv_div _ _
        _ = β * W.r c z (at' (t + 1)) * A := div_inv_eq_mul _ _
    refine key hβj ?_
    rwa [Real.rpow_neg (hcj _).le, Real.rpow_neg (hcj _).le] at ej
  have gi : W.P.β i * W.r c z (at' (t + 1)) * eatN W c z a i (at' t) ^ W.σ i
      ≤ eatN W c z a i (at' (t + 1)) ^ W.σ i := by
    rw [Real.rpow_neg (hci _).le, Real.rpow_neg (hci _).le] at ei
    have ei2 : (W.P.β i * W.r c z (at' (t + 1))) / eatN W c z a i (at' (t + 1)) ^ W.σ i
        ≤ 1 / eatN W c z a i (at' t) ^ W.σ i := by
      simpa [div_eq_mul_inv, one_div, mul_assoc] using ei
    have h3 := (div_le_div_iff₀ (Real.rpow_pos_of_pos (hci _) _)
      (Real.rpow_pos_of_pos (hci _) _)).1 ei2
    linarith
  calc eatN W c z a j (at' (t + 1)) ^ W.σ j / eatN W c z a i (at' (t + 1)) ^ W.σ i
      = (W.P.β j * W.r c z (at' (t + 1)) * eatN W c z a j (at' t) ^ W.σ j)
          / eatN W c z a i (at' (t + 1)) ^ W.σ i := by rw [gj]
    _ ≤ (W.P.β j * W.r c z (at' (t + 1)) * eatN W c z a j (at' t) ^ W.σ j)
          / (W.P.β i * W.r c z (at' (t + 1)) * eatN W c z a i (at' t) ^ W.σ i) := by
        refine (div_le_div_iff₀ (Real.rpow_pos_of_pos (hci _) _)
          (mul_pos (mul_pos hβi hR) (Real.rpow_pos_of_pos (hci _) _))).2 ?_
        exact mul_le_mul_of_nonneg_left gi
          (mul_nonneg (mul_nonneg hβj.le hR.le)
            (Real.rpow_nonneg (hcj _).le _))
    _ = (W.P.β j / W.P.β i)
          * (eatN W c z a j (at' t) ^ W.σ j / eatN W c z a i (at' t) ^ W.σ i) := by
        field_simp [hR.ne', hβi.ne', (Real.rpow_pos_of_pos (hci (at' t)) (W.σ i)).ne']

/-- **The less patient runs out of claims, again and again (PROVED).**
The setting of `CoreOneWhenUnlike`, a certain future with financing
open. Two households have unlike patience, curvatures anything, and
the less patient does some of the work. In every outcome in the band,
after every date there is a later date at which the less patient
holds no claims. This is who the somebody of
`somebody_runs_out_unlike_curvature` is, and it is infinitely often. -/
theorem less_patient_runs_out_unlike_curvature [W.Plain]
    (G : Givens W lbar k m0 M cT e) (h : Out W c z a m0 M cT)
    (hk : ∀ n, W.kap n = 1) {i j : I} (hβ : W.P.β j < W.P.β i)
    (hℓj : 0 < W.ℓ j) (T : ℕ) :
    ∃ t, T ≤ t ∧ a j (at' t) = 0 := by
  by_contra hno
  push Not at hno
  have hj : ∀ t, T ≤ t → 0 < a j (at' t) := fun t ht =>
    lt_of_le_of_ne (h.votes.limits j _).1 (Ne.symm (hno t ht))
  have hσi0 : 0 < W.σ i := by linarith [G.base.σ_gt_one i]
  have hσj0 : 0 < W.σ j := by linarith [G.base.σ_gt_one j]
  have hq0 : 0 < W.P.β j / W.P.β i :=
    div_pos (G.base.reg.β_pos j) (G.base.reg.β_pos i)
  have hq1 : W.P.β j / W.P.β i < 1 :=
    (div_lt_one (G.base.reg.β_pos i)).2 hβ
  -- the floor under what the less patient eats, paid for by its pay,
  -- with its own curvature
  obtain ⟨ylow, hylow, hy⟩ := CompleteLoopAmendForever.income_floor G.base G.ok
    G.m0_pos G.cT_pos h.votes.split_mem (fun n => (h.band n).1)
    (fun n => (h.cap n)) j hℓj
  have hr : ∀ n, 0 ≤ W.r c z n := fun n => by
    have h1 := (G.ret_le h n).1
    linarith [G.base.δ_lt_one]
  set fl : ℝ := ylow * (1 - W.P.β j) ^ (1 / (W.σ j - 1)) with hfl_def
  have hfl : 0 < fl :=
    mul_pos hylow (Real.rpow_pos_of_pos (by linarith [G.base.β_lt_one j]) _)
  have hflj : ∀ n, fl ≤ eatN W c z a j n :=
    fun n => even_floor G.base G.ok h.votes hr hylow hy n
  -- the top on what the more patient eats, paid for by the band
  have hain : ∀ n, ain (W.house c) i (a i) n ≤ M := by
    intro n
    have h1 : ain (W.house c) i (a i) n ≤ ∑ t, ain (W.house c) t (a t) n :=
      single_le_sum (f := fun t => ain (W.house c) t (a t) n)
        (fun t _ => CoreReads.ain_nonneg G.base
          (fun m => (h.votes.limits t m).1) n) (mem_univ i)
    rw [CoreReads.ain_sum G.base h.votes.clear n] at h1
    exact h1.trans (G.K_in h n).2
  set top : ℝ := ((W.prod.α + W.prod.γ) * W.prod.top M / m0 + 1) * M
    + W.prod.ω * W.prod.top M with htop_def
  have htop : ∀ n, eatN W c z a i n ≤ top :=
    fun n => G.eat_top h i n (hain n)
  -- the weighted ratio falls by the ratio of the patiences at every
  -- date the less patient holds, which by assumption is every date
  -- from `T` on
  set u : ℕ → ℝ := fun t =>
    eatN W c z a j (at' t) ^ W.σ j / eatN W c z a i (at' t) ^ W.σ i with hu
  have hu0 : ∀ t, 0 < u t := fun t =>
    div_pos (Real.rpow_pos_of_pos (h.votes.pos j _) _)
      (Real.rpow_pos_of_pos (h.votes.pos i _) _)
  have hiter : ∀ s, u (T + s) ≤ (W.P.β j / W.P.β i) ^ s * u T := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      have hstep := weighted_step_le G.base G.ok h.votes hk
        (i := i) (j := j) (t := T + s) (hj (T + s) (by omega))
      have heq : T + (s + 1) = (T + s) + 1 := by omega
      rw [heq]
      have hstep' : u ((T + s) + 1) ≤ (W.P.β j / W.P.β i) * u (T + s) := hstep
      refine hstep'.trans ?_
      rw [pow_succ]
      have h2 := mul_le_mul_of_nonneg_left ih hq0.le
      linarith
  -- so what the less patient eats, to its curvature, falls below the
  -- floor its pay pays for
  have hbound : ∀ s, fl ^ W.σ j
      ≤ (top ^ W.σ i * u T) * (W.P.β j / W.P.β i) ^ s := by
    intro s
    have h1 : fl ^ W.σ j ≤ eatN W c z a j (at' (T + s)) ^ W.σ j :=
      Real.rpow_le_rpow hfl.le (hflj _) hσj0.le
    have h2 : eatN W c z a j (at' (T + s)) ^ W.σ j
        = u (T + s) * eatN W c z a i (at' (T + s)) ^ W.σ i := by
      rw [hu]
      exact (div_mul_cancel₀ _
        (Real.rpow_pos_of_pos (h.votes.pos i _) _).ne').symm
    have h3 : u (T + s) * eatN W c z a i (at' (T + s)) ^ W.σ i
        ≤ ((W.P.β j / W.P.β i) ^ s * u T) * top ^ W.σ i :=
      mul_le_mul (hiter s)
        (Real.rpow_le_rpow (h.votes.pos i _).le (htop _) hσi0.le)
        (Real.rpow_nonneg (h.votes.pos i _).le _)
        (mul_nonneg (pow_nonneg hq0.le s) (hu0 T).le)
    refine h1.trans (h2.le.trans (h3.trans (le_of_eq ?_)))
    ring
  obtain ⟨s, hs⟩ : ∃ s : ℕ,
      (top ^ W.σ i * u T) * (W.P.β j / W.P.β i) ^ s < fl ^ W.σ j := by
    have h1 : Tendsto (fun s : ℕ => (top ^ W.σ i * u T) * (W.P.β j / W.P.β i) ^ s)
        atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul
        (top ^ W.σ i * u T)
    exact (h1.eventually_lt_const (Real.rpow_pos_of_pos hfl _)).exists
  linarith [hbound s]

/-- **In two outcomes, the less patient runs out in both (PROVED).**
Two outcomes in one band, with the same split and the same path of
compute, savers differing in patience, curvatures anything, the less
patient doing some of the work. After every date, in each outcome
there is a later date at which the less patient holds no claims. A
second outcome in which the less patient eventually holds claims for
good does not exist, in either outcome. Two outcomes themselves are
neither given nor ruled out. -/
theorem pair_less_patient_runs_out [W.Plain]
    (G : Givens W lbar k m0 M cT e) (hk : ∀ n, W.kap n = 1)
    {i j : I} (hβ : W.P.β j < W.P.β i) (hℓj : 0 < W.ℓ j)
    (h : Pair W c z a z' a' m0 M cT) (T : ℕ) :
    (∃ t, T ≤ t ∧ a j (at' t) = 0) ∧ ∃ t, T ≤ t ∧ a' j (at' t) = 0 :=
  ⟨less_patient_runs_out_unlike_curvature G h.one hk hβ hℓj T,
    less_patient_runs_out_unlike_curvature G h.two hk hβ hℓj T⟩

/-- **Stays out does not follow from the margin equations (NEGATIVE,
for the margin equations).** Paths at returns alternating between
`2` and `81 / 128`, patiences `8 / 9` and `25 / 32`, curvature `2`.
The more patient meets its margin equation at every date. The less
patient, on fixed pay `13 / 3`, carries claims at even dates and none
at odd dates, meets its margin equation at every date it carries, and
the margin inequality at every date. What each eats stays between a
fixed floor and a fixed top. The less patient runs out again and
again and comes back again and again. These are paths meeting the
equations, not an outcome of the core: the pay is assumed, and the
more patient's budget, clearing, the vote and the link from capital
to the return are absent. -/
theorem stays_out_NEGATIVE :
    ∃ ci cj aj r : ℕ → ℝ, ∃ βi βj σ y : ℝ,
      0 < βj ∧ βj < βi ∧ βi < 1 ∧ 1 < σ ∧ 0 < y ∧ (∀ t, 0 < r t) ∧
      (∀ t, 3 ≤ ci t ∧ ci t ≤ 4) ∧ (∀ t, 4 ≤ cj t ∧ cj t ≤ 5) ∧
      (∀ t, 0 ≤ aj t) ∧
      (∀ t, ci t ^ (-σ) = βi * r (t + 1) * ci (t + 1) ^ (-σ)) ∧
      (∀ t, βj * r (t + 1) * cj (t + 1) ^ (-σ) ≤ cj t ^ (-σ)) ∧
      (∀ t, 0 < aj t → cj t ^ (-σ) = βj * r (t + 1) * cj (t + 1) ^ (-σ)) ∧
      cj 0 = y - aj 0 ∧
      (∀ t, cj (t + 1) = y + r (t + 1) * aj t - aj (t + 1)) ∧
      (∀ T, ∃ t, T ≤ t ∧ aj t = 0) ∧ (∀ T, ∃ t, T ≤ t ∧ 0 < aj t) := by
  refine ⟨fun t => if Even t then 3 else 4,
    fun t => if Even t then 4 else 5,
    fun t => if Even t then 1 / 3 else 0,
    fun t => if Even t then 81 / 128 else 2,
    8 / 9, 25 / 32, 2, 13 / 3,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun t => by by_cases ht : Even t <;> simp [ht],
    fun t => by by_cases ht : Even t <;> simp [ht] <;> norm_num,
    fun t => by by_cases ht : Even t <;> simp [ht] <;> norm_num,
    fun t => by by_cases ht : Even t <;> simp [ht],
    ?_, ?_, ?_, by simp only [show Even (0 : ℕ) from ⟨0, by ring⟩, ite_true]; norm_num, ?_, ?_, ?_⟩
  · -- the more patient's margin equation at every date
    intro t
    have he : ∀ x : ℝ, 0 < x → x ^ (-(2 : ℝ)) = 1 / (x * x) := fun x hx => by
      rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hx.le, Real.rpow_natCast, pow_two, one_div]
    by_cases ht : Even t
    · have ht1 : ¬ Even (t + 1) := by
        rw [Nat.even_add_one]; exact not_not_intro ht
      simp only [ht, ht1, ite_true, ite_false]
      rw [he 3 (by norm_num), he 4 (by norm_num)]
      norm_num
    · have ht1 : Even (t + 1) := by
        rw [Nat.even_add_one]; exact ht
      simp only [ht, ht1, ite_true, ite_false]
      rw [he 4 (by norm_num), he 3 (by norm_num)]
      norm_num
  · -- the less patient's margin inequality at every date
    intro t
    have he : ∀ x : ℝ, 0 < x → x ^ (-(2 : ℝ)) = 1 / (x * x) := fun x hx => by
      rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hx.le, Real.rpow_natCast, pow_two, one_div]
    by_cases ht : Even t
    · have ht1 : ¬ Even (t + 1) := by
        rw [Nat.even_add_one]; exact not_not_intro ht
      simp only [ht, ht1, ite_true, ite_false]
      rw [he 4 (by norm_num), he 5 (by norm_num)]
      norm_num
    · have ht1 : Even (t + 1) := by
        rw [Nat.even_add_one]; exact ht
      simp only [ht, ht1, ite_true, ite_false]
      rw [he 5 (by norm_num), he 4 (by norm_num)]
      norm_num
  · -- and its margin equation at every date it carries claims
    intro t ht0
    have he : ∀ x : ℝ, 0 < x → x ^ (-(2 : ℝ)) = 1 / (x * x) := fun x hx => by
      rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hx.le, Real.rpow_natCast, pow_two, one_div]
    by_cases ht : Even t
    · have ht1 : ¬ Even (t + 1) := by
        rw [Nat.even_add_one]; exact not_not_intro ht
      simp only [ht, ht1, ite_true, ite_false]
      rw [he 4 (by norm_num), he 5 (by norm_num)]
      norm_num
    · simp only [ht, ite_false] at ht0
      exact absurd ht0 (lt_irrefl 0)
  · -- the less patient's budget at every date
    intro t
    by_cases ht : Even t
    · have ht1 : ¬ Even (t + 1) := by
        rw [Nat.even_add_one]; exact not_not_intro ht
      simp only [ht, ht1, ite_true, ite_false]
      norm_num
    · have ht1 : Even (t + 1) := by
        rw [Nat.even_add_one]; exact ht
      simp only [ht, ht1, ite_true, ite_false]
      norm_num
  · -- out of claims at dates that never stop coming
    intro T
    refine ⟨2 * T + 1, by omega, ?_⟩
    have ht : ¬ Even (2 * T + 1) := by
      rintro ⟨k, hk⟩
      omega
    simp [ht]
  · -- and back in claims at dates that never stop coming
    intro T
    refine ⟨2 * (T + 1), by omega, ?_⟩
    have ht : Even (2 * (T + 1)) := ⟨T + 1, by ring⟩
    simp [ht]

/-- **The weighted ratio falls by at least the patience ratio while
the more patient holds (PROVED).** The reverse of `weighted_step_le`:
the more patient `i` holds claims at date `t`; the less patient `j`
need not hold anything. What `j` eats, to the power of its own
curvature, over what `i` eats, to the power of its own, is multiplied
by at least the ratio of the patiences at the next date. The return
is the same for both, so it cancels. -/
theorem weighted_step_ge (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (h : W.VoteEq c z a) (hk : ∀ n, W.kap n = 1) {i j : I} {t : ℕ}
    (hi : 0 < a i (at' t)) :
    (W.P.β j / W.P.β i)
        * (eatN W c z a j (at' t) ^ W.σ j / eatN W c z a i (at' t) ^ W.σ i)
      ≤ eatN W c z a j (at' (t + 1)) ^ W.σ j
        / eatN W c z a i (at' (t + 1)) ^ W.σ i := by
  have hci : ∀ m, 0 < eatN W c z a i m := h.pos i
  have hcj : ∀ m, 0 < eatN W c z a j m := h.pos j
  have hβi : 0 < W.P.β i := b.reg.β_pos i
  have hβj : 0 < W.P.β j := b.reg.β_pos j
  -- the more patient holds, so its margin condition is an equality;
  -- the less patient's is the inequality every household satisfies
  have ei : eatN W c z a i (at' t) ^ (-W.σ i)
      = W.P.β i * W.r c z (at' (t + 1)) * eatN W c z a i (at' (t + 1)) ^ (-W.σ i) :=
    euler_line b ho hk h hi
  have ej : W.P.β j * W.r c z (at' (t + 1)) * eatN W c z a j (at' (t + 1)) ^ (-W.σ j)
      ≤ eatN W c z a j (at' t) ^ (-W.σ j) :=
    euler_ge b ho hk h j t
  have hR : 0 < W.r c z (at' (t + 1)) := by
    have h1 : (0 : ℝ) < W.P.β i * W.r c z (at' (t + 1))
        * eatN W c z a i (at' (t + 1)) ^ (-W.σ i) := by
      rw [← ei]; exact Real.rpow_pos_of_pos (hci _) _
    exact pos_of_mul_pos_right
      (pos_of_mul_pos_left h1 (Real.rpow_pos_of_pos (hci _) _).le) hβi.le
  -- both margin conditions read forwards
  have gi : eatN W c z a i (at' (t + 1)) ^ W.σ i
      = W.P.β i * W.r c z (at' (t + 1)) * eatN W c z a i (at' t) ^ W.σ i := by
    have key : ∀ {A B β : ℝ}, 0 < β →
        A⁻¹ = β * W.r c z (at' (t + 1)) * B⁻¹ → B = β * W.r c z (at' (t + 1)) * A := by
      intro A B β hβ h1
      have h2 : B⁻¹ = A⁻¹ / (β * W.r c z (at' (t + 1))) := by
        rw [eq_div_iff (mul_ne_zero hβ.ne' hR.ne'), h1]
        ring
      calc B = (B⁻¹)⁻¹ := (inv_inv B).symm
        _ = (A⁻¹ / (β * W.r c z (at' (t + 1))))⁻¹ := congrArg Inv.inv h2
        _ = (β * W.r c z (at' (t + 1))) / A⁻¹ := inv_div _ _
        _ = β * W.r c z (at' (t + 1)) * A := div_inv_eq_mul _ _
    refine key hβi ?_
    rwa [Real.rpow_neg (hci _).le, Real.rpow_neg (hci _).le] at ei
  have gj : W.P.β j * W.r c z (at' (t + 1)) * eatN W c z a j (at' t) ^ W.σ j
      ≤ eatN W c z a j (at' (t + 1)) ^ W.σ j := by
    rw [Real.rpow_neg (hcj _).le, Real.rpow_neg (hcj _).le] at ej
    have ej2 : (W.P.β j * W.r c z (at' (t + 1))) / eatN W c z a j (at' (t + 1)) ^ W.σ j
        ≤ 1 / eatN W c z a j (at' t) ^ W.σ j := by
      simpa [div_eq_mul_inv, one_div, mul_assoc] using ej
    have h3 := (div_le_div_iff₀ (Real.rpow_pos_of_pos (hcj _) _)
      (Real.rpow_pos_of_pos (hcj _) _)).1 ej2
    linarith
  calc (W.P.β j / W.P.β i)
        * (eatN W c z a j (at' t) ^ W.σ j / eatN W c z a i (at' t) ^ W.σ i)
      = (W.P.β j * W.r c z (at' (t + 1)) * eatN W c z a j (at' t) ^ W.σ j)
          / (W.P.β i * W.r c z (at' (t + 1)) * eatN W c z a i (at' t) ^ W.σ i) := by
        field_simp [hR.ne', hβi.ne', (Real.rpow_pos_of_pos (hci (at' t)) (W.σ i)).ne']
    _ ≤ eatN W c z a j (at' (t + 1)) ^ W.σ j
          / (W.P.β i * W.r c z (at' (t + 1)) * eatN W c z a i (at' t) ^ W.σ i) :=
        div_le_div_of_nonneg_right gj
          (mul_pos (mul_pos hβi hR) (Real.rpow_pos_of_pos (hci _) _)).le
    _ = eatN W c z a j (at' (t + 1)) ^ W.σ j
          / eatN W c z a i (at' (t + 1)) ^ W.σ i := by rw [gi]

/-- **Both holding, the weighted ratio falls by exactly the patience
ratio (PROVED).** `weighted_step_le` and `weighted_step_ge` together.
The ratio can climb back only on dates the more patient holds and the
less patient does not. -/
theorem weighted_step_eq (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (h : W.VoteEq c z a) (hk : ∀ n, W.kap n = 1) {i j : I} {t : ℕ}
    (hi : 0 < a i (at' t)) (hj : 0 < a j (at' t)) :
    eatN W c z a j (at' (t + 1)) ^ W.σ j / eatN W c z a i (at' (t + 1)) ^ W.σ i
      = (W.P.β j / W.P.β i)
        * (eatN W c z a j (at' t) ^ W.σ j / eatN W c z a i (at' t) ^ W.σ i) :=
  le_antisymm (weighted_step_le b ho h hk hj) (weighted_step_ge b ho h hk hi)

/-- **Somebody holds claims at every date (PROVED).** In an outcome in
the band, the claims carried out at a date add up to a number at
least the floor of the band, by clearing, so they are not all zero.
The floor is paid for by the band; nothing is received from nowhere. -/
theorem somebody_holds (G : Givens W lbar k m0 M cT e)
    (h : Out W c z a m0 M cT) (t : ℕ) : ∃ m, 0 < a m (at' t) := by
  by_contra hno
  push Not at hno
  have hz : ∀ m, a m (at' t) = 0 := fun m =>
    le_antisymm (hno m) (h.votes.limits m _).1
  have hclear := h.votes.clear (at' t)
  rw [sum_eq_zero fun m _ => hz m] at hclear
  have hband := (h.band (at' t)).1
  linarith [G.m0_pos]

/-- **With two households, a date the less patient is out is a
reverse-step date (PROVED).** Somebody holds at that date by
`somebody_holds`, and it is not the less patient, so it is the more
patient, and `weighted_step_ge` applies: the weighted ratio is
multiplied by at least the ratio of the patiences. -/
theorem two_person_out_step_ge [W.Plain]
    (G : Givens W lbar k m0 M cT e) (h : Out W c z a m0 M cT)
    (hk : ∀ n, W.kap n = 1) {i j : I} (h2 : ∀ m, m = i ∨ m = j)
    {t : ℕ} (hj : a j (at' t) = 0) :
    (W.P.β j / W.P.β i)
        * (eatN W c z a j (at' t) ^ W.σ j / eatN W c z a i (at' t) ^ W.σ i)
      ≤ eatN W c z a j (at' (t + 1)) ^ W.σ j
        / eatN W c z a i (at' (t + 1)) ^ W.σ i := by
  obtain ⟨m, hm⟩ := somebody_holds G h t
  rcases h2 m with rfl | rfl
  · exact weighted_step_ge G.base G.ok h.votes hk hm
  · rw [hj] at hm
    exact absurd hm (lt_irrefl 0)

/-- **Coming back eats below pay, and needs the return held down
(PROVED).** If the less patient holds nothing at date `t` and holds
claims at date `t + 1`, then at date `t + 1` it eats less than its
pay there: no claims come into that date, and the claims it carries
out are taken off its pay in its budget. And its patience times the
return into date `t + 1` is at most what it eats there over what it
ate at date `t`, to its curvature, by its margin inequality. A return
into the comeback date above that eating ratio rules the comeback
out. The pay and the return are the outcome's own. -/
theorem come_back_eats_below_pay (b : VoteBase W.toVData lbar)
    (ho : InfOK W lbar k) (h : W.VoteEq c z a) (hk : ∀ n, W.kap n = 1)
    {j : I} {t : ℕ} (hj : a j (at' t) = 0) (hj1 : 0 < a j (at' (t + 1))) :
    eatN W c z a j (at' (t + 1)) < W.y c z j (at' (t + 1))
      ∧ W.P.β j * W.r c z (at' (t + 1))
        ≤ (eatN W c z a j (at' (t + 1)) / eatN W c z a j (at' t)) ^ W.σ j := by
  have hcj : ∀ m, 0 < eatN W c z a j m := h.pos j
  constructor
  · show W.r c z (at' (t + 1)) * ain (W.house c) j (a j) (at' (t + 1))
        + W.y c z j (at' (t + 1)) - a j (at' (t + 1)) < W.y c z j (at' (t + 1))
    rw [CompleteLoopLongShare.ain_succ, hj]
    simp
    exact hj1
  · have ej : W.P.β j * W.r c z (at' (t + 1)) * eatN W c z a j (at' (t + 1)) ^ (-W.σ j)
        ≤ eatN W c z a j (at' t) ^ (-W.σ j) :=
      euler_ge b ho hk h j t
    rw [Real.rpow_neg (hcj _).le, Real.rpow_neg (hcj _).le] at ej
    have ej2 : (W.P.β j * W.r c z (at' (t + 1))) / eatN W c z a j (at' (t + 1)) ^ W.σ j
        ≤ 1 / eatN W c z a j (at' t) ^ W.σ j := by
      simpa [div_eq_mul_inv, one_div, mul_assoc] using ej
    have h3 := (div_le_div_iff₀ (Real.rpow_pos_of_pos (hcj _) _)
      (Real.rpow_pos_of_pos (hcj _) _)).1 ej2
    rw [Real.div_rpow (hcj _).le (hcj _).le,
      le_div_iff₀ (Real.rpow_pos_of_pos (hcj _) _)]
    linarith

/-- **In two outcomes, out for good or back again and again, in each
(PROVED).** Two outcomes in one band, with the same split and the
same path of compute, savers differing in patience, curvatures
anything, the less patient doing some of the work. In each outcome
the less patient holds no claims at dates that never stop coming,
and in each it either stays out from some date on or comes back at
dates that never stop coming. There is no third shape, and which
shape occurs is not decided here. Two outcomes themselves are
neither given nor ruled out. -/
theorem pair_out_for_good_or_back [W.Plain]
    (G : Givens W lbar k m0 M cT e) (hk : ∀ n, W.kap n = 1)
    {i j : I} (hβ : W.P.β j < W.P.β i) (hℓj : 0 < W.ℓ j)
    (h : Pair W c z a z' a' m0 M cT) :
    ((∃ T, ∀ t, T ≤ t → a j (at' t) = 0)
      ∨ (∀ T, ∃ t, T ≤ t ∧ 0 < a j (at' t)))
    ∧ ((∃ T, ∀ t, T ≤ t → a' j (at' t) = 0)
      ∨ (∀ T, ∃ t, T ≤ t ∧ 0 < a' j (at' t)))
    ∧ (∀ T, ∃ t, T ≤ t ∧ a j (at' t) = 0)
    ∧ (∀ T, ∃ t, T ≤ t ∧ a' j (at' t) = 0) := by
  have shape : ∀ {z : Plan (IHist Unit)} {a : I → IHist Unit → ℝ},
      Out W c z a m0 M cT →
      (∃ T, ∀ t, T ≤ t → a j (at' t) = 0)
        ∨ (∀ T, ∃ t, T ≤ t ∧ 0 < a j (at' t)) := by
    intro z a ha
    by_cases hstay : ∃ T, ∀ t, T ≤ t → a j (at' t) = 0
    · exact Or.inl hstay
    · refine Or.inr fun T => ?_
      push Not at hstay
      obtain ⟨t, htT, ht0⟩ := hstay T
      exact ⟨t, htT, lt_of_le_of_ne (ha.votes.limits j _).1 (Ne.symm ht0)⟩
  exact ⟨shape h.one, shape h.two,
    fun T => (pair_less_patient_runs_out G hk hβ hℓj h T).1,
    fun T => (pair_less_patient_runs_out G hk hβ hℓj h T).2⟩

/-- **Stays out also occurs at the margin level (witness).** Paths at
a fixed return of `9 / 8`, patiences `8 / 9` and `25 / 32`,
curvature `2`. The more patient eats `3` at every date and meets its
margin equation at every date. The less patient eats its pay of `4`
and holds nothing at any date, meeting the margin inequality and its
budget at every date. What each eats stays between the same floor
and top as in `stays_out_NEGATIVE`. These are paths meeting the
equations, not an outcome of the core: the pay is assumed, and the
more patient's budget, clearing, the vote and the link from capital
to the return are absent. With `stays_out_NEGATIVE`, both shapes of
`pair_out_for_good_or_back` occur at the margin level. -/
theorem stays_out_witness :
    ∃ ci cj aj r : ℕ → ℝ, ∃ βi βj σ y : ℝ,
      0 < βj ∧ βj < βi ∧ βi < 1 ∧ 1 < σ ∧ 0 < y ∧ (∀ t, 0 < r t) ∧
      (∀ t, 3 ≤ ci t ∧ ci t ≤ 4) ∧ (∀ t, 4 ≤ cj t ∧ cj t ≤ 5) ∧
      (∀ t, 0 ≤ aj t) ∧
      (∀ t, ci t ^ (-σ) = βi * r (t + 1) * ci (t + 1) ^ (-σ)) ∧
      (∀ t, βj * r (t + 1) * cj (t + 1) ^ (-σ) ≤ cj t ^ (-σ)) ∧
      (∀ t, 0 < aj t → cj t ^ (-σ) = βj * r (t + 1) * cj (t + 1) ^ (-σ)) ∧
      cj 0 = y - aj 0 ∧
      (∀ t, cj (t + 1) = y + r (t + 1) * aj t - aj (t + 1)) ∧
      (∀ T, ∃ t, T ≤ t ∧ aj t = 0) ∧ (∀ t, aj t = 0) := by
  have he : ∀ x : ℝ, 0 < x → x ^ (-(2 : ℝ)) = 1 / (x * x) := fun x hx => by
    rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hx.le, Real.rpow_natCast, pow_two, one_div]
  refine ⟨fun _ => 3, fun _ => 4, fun _ => 0, fun _ => 9 / 8,
    8 / 9, 25 / 32, 2, 4,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun t => by norm_num,
    fun t => by norm_num,
    fun t => by norm_num,
    fun t => le_rfl,
    fun t => by rw [he 3 (by norm_num)]; norm_num,
    fun t => by rw [he 4 (by norm_num)]; norm_num,
    fun t ht0 => absurd ht0 (lt_irrefl 0),
    by norm_num,
    fun t => by norm_num,
    fun T => ⟨T, le_rfl, rfl⟩,
    fun t => rfl⟩

/-- **A holder pins the return to its eating growth (PROVED).** If a
household holds claims at date `t`, its patience times the return
into date `t + 1` is exactly what it eats at date `t + 1` over what
it eats at date `t`, to its curvature, by its margin equation
`CompleteLoopLongShare.euler_line`. So two outcomes in which the
same household holds at a date and the returns into the next date
differ are outcomes in which that household's eating growth differs
there; the return is the outcome's own, nothing is assumed. -/
theorem holder_return_eq (b : VoteBase W.toVData lbar)
    (ho : InfOK W lbar k) (h : W.VoteEq c z a) (hk : ∀ n, W.kap n = 1)
    {j : I} {t : ℕ} (hj : 0 < a j (at' t)) :
    W.P.β j * W.r c z (at' (t + 1))
      = (eatN W c z a j (at' (t + 1)) / eatN W c z a j (at' t)) ^ W.σ j := by
  have hcj : ∀ m, 0 < eatN W c z a j m := h.pos j
  have ej : eatN W c z a j (at' t) ^ (-W.σ j)
      = W.P.β j * W.r c z (at' (t + 1)) * eatN W c z a j (at' (t + 1)) ^ (-W.σ j) :=
    euler_line b ho hk h hj
  rw [Real.rpow_neg (hcj _).le, Real.rpow_neg (hcj _).le] at ej
  have ej2 : (1 : ℝ) / eatN W c z a j (at' t) ^ W.σ j
      = (W.P.β j * W.r c z (at' (t + 1))) / eatN W c z a j (at' (t + 1)) ^ W.σ j := by
    simpa [div_eq_mul_inv, one_div, mul_assoc] using ej
  have h3 := (div_eq_div_iff (Real.rpow_pos_of_pos (hcj _) _).ne'
    (Real.rpow_pos_of_pos (hcj _) _).ne').1 ej2
  rw [Real.div_rpow (hcj _).le (hcj _).le,
    eq_div_iff (Real.rpow_pos_of_pos (hcj _) _).ne']
  linarith

/-- **With two households, the more patient holds again and again
(PROVED).** The less patient is out at dates that never stop coming
by `less_patient_runs_out_unlike_curvature`, somebody holds at each
such date by `somebody_holds`, and with only the two households that
somebody is the more patient. It is not shown that the more patient
holds at every late date, and no such claim is made. -/
theorem two_person_more_patient_holds_often [W.Plain]
    (G : Givens W lbar k m0 M cT e) (h : Out W c z a m0 M cT)
    (hk : ∀ n, W.kap n = 1) {i j : I} (h2 : ∀ m, m = i ∨ m = j)
    (hβ : W.P.β j < W.P.β i) (hℓj : 0 < W.ℓ j) (T : ℕ) :
    ∃ t, T ≤ t ∧ 0 < a i (at' t) := by
  obtain ⟨t, htT, ht0⟩ :=
    less_patient_runs_out_unlike_curvature G h hk hβ hℓj T
  obtain ⟨m, hm⟩ := somebody_holds G h t
  rcases h2 m with rfl | rfl
  · exact ⟨t, htT, hm⟩
  · rw [ht0] at hm
    exact absurd hm (lt_irrefl 0)

/-- **In two outcomes with two households, the more patient holds
again and again in both (PROVED).**
`two_person_more_patient_holds_often` applied to each outcome of the
pair. -/
theorem pair_more_patient_holds_often [W.Plain]
    (G : Givens W lbar k m0 M cT e) (hk : ∀ n, W.kap n = 1)
    {i j : I} (h2 : ∀ m, m = i ∨ m = j)
    (hβ : W.P.β j < W.P.β i) (hℓj : 0 < W.ℓ j)
    (h : Pair W c z a z' a' m0 M cT) (T : ℕ) :
    (∃ t, T ≤ t ∧ 0 < a i (at' t)) ∧ ∃ t, T ≤ t ∧ 0 < a' i (at' t) :=
  ⟨two_person_more_patient_holds_often G h.one hk h2 hβ hℓj T,
    two_person_more_patient_holds_often G h.two hk h2 hβ hℓj T⟩

end CoreWhoRunsOut

#print axioms CoreWhoRunsOut.weighted_step_le
#print axioms CoreWhoRunsOut.less_patient_runs_out_unlike_curvature
#print axioms CoreWhoRunsOut.pair_less_patient_runs_out
#print axioms CoreWhoRunsOut.stays_out_NEGATIVE
#print axioms CoreWhoRunsOut.weighted_step_ge
#print axioms CoreWhoRunsOut.weighted_step_eq
#print axioms CoreWhoRunsOut.somebody_holds
#print axioms CoreWhoRunsOut.two_person_out_step_ge
#print axioms CoreWhoRunsOut.come_back_eats_below_pay
#print axioms CoreWhoRunsOut.pair_out_for_good_or_back
#print axioms CoreWhoRunsOut.stays_out_witness
#print axioms CoreWhoRunsOut.holder_return_eq
#print axioms CoreWhoRunsOut.two_person_more_patient_holds_often
#print axioms CoreWhoRunsOut.pair_more_patient_holds_often
