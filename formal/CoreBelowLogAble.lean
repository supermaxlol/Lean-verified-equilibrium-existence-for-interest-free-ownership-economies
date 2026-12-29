/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreBelowLogForever
/-!
# Curvature below log on a finite tree: a household that does not work

`CoreBelowLog` proves the finite vote equilibrium below log when every
household works (`BandsA`, `bandsA_of_voteBaseA`). This file removes
everybody working on a finite tree. A household may have no labour,
`ℓ j = 0`, provided it starts with some claims, `0 < x0 j`, which is
exactly the `able` field `VoteBaseA` and `VHypTA` already carry. The
route is the mix limit of `CompleteLoopVoteTree.held_equilibrium_exists`,
ported below log: give every household a small equal part `ε` of
labour (`mix`), take the all-working held equilibrium there
(`held_exists_workersA` at `mix_hypA`), and let `ε = 1 / (N + 2)` go
to zero along a diagonal subsequence in the box. What has to survive
the limit is positive consumption, and below log that is paid by one
uniform floor, `mix_floorA`: at the mix numbers, every best plan of
household `j` consumes at least a pinned `c n > 0` at every node,
with `c` independent of `ε`, of the plan in the box and of the best
plan. The floor is `best_floor_of_safe` against the carry rival that
carries out the fraction `q = (1 - δ) / 2` of what may be carried,
repeatedly: that rival consumes at least `lowAble` at every node,
the sum of half its carried claims and half the labour income floor.
`lowAble` is positive exactly by `able`: a worker is paid by the
labour term, a non-worker by the claims term `q ^ rank * (x0 j * K0)`.
Best plans then pass to the limit by continuity of utility on
`x ≥ 0` (`CoreBelowLog.continuousOn_Ici`), slopes pass by hand
from the continuity facts of `CoreBelowLog`, and the ballots close by
`voteEq_of_slopesA`. The range and the node bounds are reused
unchanged (`ballot_range_fromA`, `node_boundsA`): neither ever asked
everybody to work.

## Results
- PROVED `lowAble_pos`: the rival's consumption floor is positive
  from `VHypTA.able` alone; no everybody-working hypothesis.
- PROVED `mix_hypA`: the mixed economy meets `VHypTA` and everybody
  works there.
- PROVED `mix_floorA`: one consumption floor `c n > 0` for every
  `0 < ε ≤ 1 / 2`, every plan in the box and every best plan at the mix
  numbers, at every curvature below one. Its one named extra
  hypothesis is `∀ n, b n ≤ claimTop V mm M` on the best plan's
  claims, which pays the consumption cap; `held_ableA` discharges it
  by clearing and the box, so no cap is supplied from outside there.
- PROVED `held_ableA`: a held vote equilibrium with slopes below log
  when a household may not work, from `able` and every `σ j < 1`.
- PROVED `vote_equilibrium_on_treeA_able`: the same read plain once
  `RangeIn` holds, as in `vote_equilibrium_on_treeA`.
- PROVED `bands_sigA_able`, `bandsA_able_of_voteBaseA`: one band
  serves every nonempty finite tree and every curvature below log,
  with no everybody-working hypothesis. Ability is carried by
  `VoteBaseA.able`; the income floor `yLow` is positive only
  conditionally, where `0 < ℓ j`.
- PROVED `witness_yearly_owner_half`: the yearly town at curvature
  `1 / 2`, labour `![0, 1]` and first claims `![1, 0]`: household
  `0` does not work and starts with all the claims, and one band
  serves every finite tree in the statement.
- NEGATIVE `no_able_no_floor_NEGATIVE`: dropping `able` at a
  household, `ℓ j = 0` and `x0 j = 0`, the floor `lowAble` is
  exactly zero. Compare `CoreBelowLog.no_income_no_positivity_NEGATIVE`
  (no income floor, best plan eats nothing) and
  `CoreBelowLog.nonworker_floor_zero_NEGATIVE` (the pinned worker
  floor of `NodeBoundsA` is zero at `ℓ j = 0`): positivity is paid
  by labour or by starting claims, not by utility alone.

## Limits
- PARTIAL in two named respects. First, the consumption floor inside
  `NodeBoundsA` remains worker-conditional: at `ℓ j = 0` its pinned
  formula is zero, and no pinned owner floor is added to the bounds
  structure here. The equilibrium's positive consumption for a
  non-worker is proved (`held_ableA`, through `mix_floorA`), but it
  is not recorded as a formula in `NodeBoundsA`. Second,
  `BandsA_able` quantifies over nonempty trees only, `[Nonempty Nd]`
  in its statement; the empty tree is excluded, not proved.
- The infinite horizon with a non-worker is OPEN. The diagonal of
  `CoreBelowLogForever` pays limit positivity and bestness by a
  stopped rival that eats its income from some date on, and that
  rival dies at `ℓ j = 0`; no forever form is claimed here.
- Mixed curvature across log is OPEN: one common `δ` and `Λ` in
  `NHyp` cannot serve both sides, the flattening above log and the
  floor at zero below it. Log itself in this route is OPEN and not
  needed: curvature one and above is `CoreAnyCurvature`.
- `CoreBelowLog.patient_automatic` is not spent on the finite tree
  and does not pay this floor. The payer is the carry-`q` rival
  out of starting claims and the labour floor, `lowAble`.
- Each ballot changes one node's split or investment share, at given
  later returns. The levy rule itself is not chosen here, and
  uniqueness and long-run shares below log are not claimed.

## Leak check
| Quantity | Paid by |
| --- | --- |
| Rival floor `lowAble` | PAID: `VHypTA.able`; worker by `lq * ℓ j / 2` times the wage floor at `cFl`, `kFl`, non-worker by `q * (q ^ rank * (x0 j * K0))` with `δ < 1` from `able`; at `ℓ j = x0 j = 0` it is zero, `no_able_no_floor_NEGATIVE` |
| Rival consumption at mix numbers | PAID: returns at least `1 - δ` by `pay_posA`, income by the mix labour floor and `split_posA`; the rival carries out half of what may be carried, so it keeps the other half |
| Consumption cap in `mix_floorA` | PAID: `RbV V mm M * claimTop V mm M + YbV V M + 1`, from `nums_memA` at income floor zero and the named hypothesis `∀ n, b n ≤ claimTop V mm M`; in `held_ableA` that hypothesis is discharged by clearing and the box, not supplied |
| Weights sum in `mix_floorA` | PAID: `β' = 1 - 1 / (1 + S)` for the finite sum `S` of discounted chances, so `1 / (1 - β') = 1 + S`; no chance-accounting hypothesis is spent |
| Uniform floor `c n > 0` | PAID: `best_floor_of_safe` against the carry rival at the constant `low0 ≤ lowAble` from `exists_pos_le`; independent of `ε`, the box plan and the best plan |
| Positive consumption in the limit | PAID: the uniform floor `mix_floorA` at every `ε = 1 / (N + 2)`, passed by `ge_of_tendsto'`; not by `patient_automatic`, which is not spent |
| Best plans in the limit | PAID: `continuousOn_Ici` below log, corner included, with the rival eventually positive at the mix numbers |
| Ballots in the limit | PAID: slopes pass by hand with the `A` continuity facts and `voteEq_of_slopesA`; no ballot claim beyond the finite tree |
| Capital band and node bounds | PAID: `bands_sigA_hyp`, `ballot_range_fromA`, `node_boundsA`, all already free of everybody working |
| Owner floor inside `NodeBoundsA` | NOWHERE: the bounds floor stays worker-conditional and zero at `ℓ j = 0`; PARTIAL in that named respect |
| Empty tree | NOWHERE: `[Nonempty Nd]` is in `BandsA_able`; excluded, not proved |
| Infinite non-worker, mixed curvature, log in this route | NOWHERE: OPEN, not in `BandsA_able` |
-/
namespace CoreBelowLogAble
open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopTree CompleteLoopTreeInf CompleteLoopVoteTree CompleteLoopVoteTreeHouse CrraGeneralSigma
  CompleteLoopNodeRange CompleteLoopVoteTreeRange CompleteLoopTreeRange
  CompleteLoopVoteTreeCut CompleteLoopVoteTreeBounds CompleteLoopVoteMarket
  CompleteLoopRationed CompleteLoopVoteNode CompleteLoopVoteTreeJoin
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par crraE crraE_eq dat dat_succ)
open CompleteLoopBorrowFloor CompleteLoopBorrowTree CompleteLoopBorrowForever
open CoreMargins (Best wt)
open CoreLateMeals CoreAnyCurvature CoreBelowLog CoreBelowLogForever
universe u
variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
variable {Nd : Type*} [Fintype Nd] [DecidableEq Nd]

/-- **The carry rival's consumption floor (PROVED positive below).**
Half of what may be carried out of the starting claims, carried at
the fraction `q = (1 - δ) / 2` each date, plus half the labour
income floor at the least capacity and capital. A worker is paid by
the second term, a non-worker with starting claims by the first. -/
noncomputable def lowAble (V : VTree Nd I κ J) (lbar : ℝ) (ψ : Nd → ℝ)
    (j : I) (n : Nd) : ℝ :=
  ((1 - V.P.δ) / 2) * (((1 - V.P.δ) / 2) ^ V.tr.rank n * (V.x0 j * V.P.K0))
    + V.lq * V.ℓ j / 2 * ((V.prod.ω - (1 - V.tlo) * lbar)
      * V.prod.Y (cFl V n) (kFl V ψ n))

omit [Fintype Nd] [DecidableEq Nd] in
/-- **The floor is positive from `able` alone (PROVED).** No
everybody-working hypothesis: `VHypTA.able` says each household has
some labour, or some starting claims that can be carried on. -/
theorem lowAble_pos {V : VTree Nd I κ J} {lbar M ch : ℝ} {ψ : Nd → ℝ}
    (h : VHypTA V lbar M ch ψ) (j : I) (n : Nd) :
    0 < lowAble V lbar ψ j n := by
  set q : ℝ := (1 - V.P.δ) / 2 with hqdef
  have hq0 : 0 ≤ q := by
    rw [hqdef]; linarith [h.reg.δ_le_one]
  have hF : 0 ≤ V.x0 j * V.P.K0 :=
    mul_nonneg (h.x0_nonneg j) h.reg.K0_pos.le
  have hY : 0 < (V.prod.ω - (1 - V.tlo) * lbar)
      * V.prod.Y (cFl V n) (kFl V ψ n) :=
    mul_pos (sub_pos.mpr h.wage_ok)
      (h.mreg.Y_pos (cFl_posA h n) (kFl_posA h n))
  have h1 : 0 ≤ q * (q ^ V.tr.rank n * (V.x0 j * V.P.K0)) :=
    mul_nonneg hq0 (mul_nonneg (pow_nonneg hq0 _) hF)
  have h2 : 0 ≤ V.lq * V.ℓ j / 2 * ((V.prod.ω - (1 - V.tlo) * lbar)
      * V.prod.Y (cFl V n) (kFl V ψ n)) :=
    mul_nonneg (div_nonneg (mul_nonneg V.keep.lq_pos.le (h.ℓ_nonneg j))
      zero_le_two) hY.le
  unfold lowAble
  rw [← hqdef]
  rcases h.able j with h3 | ⟨h3, h4⟩
  · exact add_pos_of_nonneg_of_pos h1
      (mul_pos (half_pos (mul_pos V.keep.lq_pos h3)) hY)
  · have hq1 : 0 < q := by rw [hqdef]; linarith
    exact add_pos_of_pos_of_nonneg
      (mul_pos hq1 (mul_pos (pow_pos hq1 _) (mul_pos h3 h.reg.K0_pos))) h2

omit [Fintype Nd] [DecidableEq Nd] in
/-- **NEGATIVE: neither labour nor claims, no floor.** Dropping
`able` at household `j` kills `lowAble` exactly: both terms are
zero. Positivity below log is paid by labour or by starting
claims; compare `CoreBelowLog.no_income_no_positivity_NEGATIVE` and
`CoreBelowLog.nonworker_floor_zero_NEGATIVE`. -/
theorem no_able_no_floor_NEGATIVE {V : VTree Nd I κ J} {lbar : ℝ}
    {ψ : Nd → ℝ} {j : I} {n : Nd} (hℓ : V.ℓ j = 0) (hx : V.x0 j = 0) :
    lowAble V lbar ψ j n = 0 := by
  unfold lowAble
  rw [hℓ, hx]
  simp

omit [Fintype Nd] [DecidableEq Nd] in
/-- The household frame does not see the mix: `mix` changes only
labour shares and labour by node, and the frame reads neither. -/
theorem frame_mix [Nonempty I] (V : VTree Nd I κ J) (ε : ℝ)
    (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) (ut : I → ℝ → ℝ) :
    frame (mix V ε h0 h1) ut = frame V ut := rfl

omit [Fintype Nd] [DecidableEq Nd] in
/-- **The mixed economy meets the standing conditions (PROVED)**,
and everybody works there: `mix_hyp` with `VHypTA` in place of
`VHypT`. Only the labour fields change. -/
theorem mix_hypA [Nonempty I] {V : VTree Nd I κ J} {lbar M ch : ℝ}
    {ψ : Nd → ℝ} (h : VHypTA V lbar M ch ψ) {ε : ℝ} (h0 : 0 < ε)
    (h1 : ε ≤ 1 / 2) :
    VHypTA (mix V ε h0 h1) lbar M ch ψ
      ∧ ∀ j, 0 < (mix V ε h0 h1).ℓ j := by
  have hI : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hp : ∀ j, 0 < (mix V ε h0 h1).ℓ j := fun j =>
    add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (h.ℓ_nonneg j))
      (div_pos h0 hI)
  refine ⟨{ h with
    ℓ_nonneg := fun j => (hp j).le
    able := fun j => Or.inl (hp j)
    ℓ_sum := ?_ }, hp⟩
  show ∑ j, ((1 - ε) * V.ℓ j + ε / Fintype.card I) = 1
  rw [sum_add_distrib, ← mul_sum, h.ℓ_sum, sum_const, card_univ, nsmul_eq_mul,
    mul_div_cancel₀ _ hI.ne']
  ring

omit [DecidableEq Nd] in
/-- **One floor of consumption for every small `ε` below log
(PROVED).** At the mix numbers, every best plan of household `j`
consumes at least `c n > 0` at every node, with `c` independent of
`ε`, of the plan in the box and of the best plan. The safe rival
carries out half of what may be carried and consumes at least
`lowAble`; the floor is `best_floor_of_safe` at the constant
`low0 ≤ lowAble`, the goods cap
`RbV V mm M * claimTop V mm M + YbV V M + 1` and the weights
`β' = 1 - 1 / (1 + S)`. The cap is paid by `nums_memA` at income
floor zero together with the named hypothesis
`∀ n, b n ≤ claimTop V mm M` on the best plan's claims;
`held_ableA` discharges that hypothesis by clearing and the box. -/
theorem mix_floorA [Nonempty I] {V : VTree Nd I κ J} {lbar M ch : ℝ}
    {ψ : Nd → ℝ} (h : VHypTA V lbar M ch ψ) (hσ : ∀ j, V.σ j < 1)
    {mm : ℝ} (hmm : 0 < mm) (hm : ∀ n, mm ≤ kFl V ψ n) (j : I) :
    ∃ c : Nd → ℝ, (∀ n, 0 < c n) ∧ ∀ ε (h0 : 0 < ε) (h1 : ε ≤ 1 / 2),
      ∀ z ∈ ZBox V (claimTop V mm M) ch, ∀ b,
        BestN (frame V fun j => crraUtility (V.σ j)) (V.σ j)
          (nums (mix V ε h0 h1) (hold ψ M) z).1
          (nums (mix V ε h0 h1) (hold ψ M) z).2 j b →
        (∀ n, b n ≤ claimTop V mm M) →
        ∀ n, c n ≤ cN (frame V fun j => crraUtility (V.σ j))
          (nums (mix V ε h0 h1) (hold ψ M) z).1
          (nums (mix V ε h0 h1) (hold ψ M) z).2 j b n := by
  obtain ⟨low0, hlow0, hlow⟩ := CompleteLoopTreeRange.exists_pos_le
    (fun p : I × Nd => lowAble V lbar ψ p.1 p.2)
    (fun p => lowAble_pos h p.1 p.2)
  have hπ : ∀ n, 0 < (frame V fun j => crraUtility (V.σ j)).π j n :=
    fun n => mul_pos (pow_pos (h.reg.β_pos j) _) (h.pr_pos n)
  set S : ℝ := ∑ n, (frame V fun j => crraUtility (V.σ j)).π j n with hSdef
  have hS : 0 ≤ S := by
    rw [hSdef]; exact sum_nonneg fun n _ => (hπ n).le
  set β' : ℝ := 1 - 1 / (1 + S) with hβ'def
  have hβ' : β' < 1 := by
    rw [hβ'def]
    have hpos : 0 < 1 / (1 + S) := one_div_pos.mpr (by linarith)
    linarith
  have hsum : ∑ n, (frame V fun j => crraUtility (V.σ j)).π j n
      ≤ 1 / (1 - β') := by
    have h1β : (1 : ℝ) - β' = 1 / (1 + S) := by rw [hβ'def]; ring
    rw [← hSdef, h1β, one_div_one_div]
    linarith
  have hRb : 0 ≤ RbV V mm M := RbV_nonnegA h hmm
  have hYb : 0 ≤ YbV V M := YbV_nonnegA h
  have hclaim : 0 ≤ claimTop V mm M := by
    unfold claimTop
    exact add_nonneg h.reg.K0_pos.le
      (sum_nonneg fun n _ =>
        CompleteLoopTreeRange.Btop_nonneg hRb hYb h.reg.K0_pos.le _)
  set cap : ℝ := RbV V mm M * claimTop V mm M + YbV V M + 1 with hcapdef
  have hcap0 : 0 < cap := by
    rw [hcapdef]
    have hmul := mul_nonneg hRb hclaim
    linarith
  refine ⟨fun n => cLowA (V.σ j)
      ((frame V fun j => crraUtility (V.σ j)).π j n)
      (cap ^ (1 - V.σ j) / (2 ^ (V.σ j) * (1 - β') * low0)),
    fun n => cLowA_pos (h.σ_pos j) (hπ n)
      (div_pos (Real.rpow_pos_of_pos hcap0 _)
        (mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos _)
          (sub_pos.mpr hβ')) hlow0)),
    fun ε h0 h1 z hz b hb hbtop n => ?_⟩
  obtain ⟨hmix, -⟩ := mix_hypA h h0 h1
  have hlabmix : ∀ i n, 0 ≤ (1 - ε) * V.lab i n
      + ε / (Fintype.card I : ℝ) := fun i n =>
    add_nonneg (mul_nonneg (by linarith) (lab_nonnegA h i n))
      (div_nonneg h0.le (Nat.cast_nonneg _))
  have hz' : z ∈ ZBox (mix V ε h0 h1) (claimTop V mm M) ch := hz
  have hnum := nums_memA (ybar := 0) hmix hmm hm (fun i n =>
    mul_nonneg (hlabmix i n)
      (mul_nonneg (sub_pos.mpr h.wage_ok).le
        (h.mreg.Y_pos (cFl_posA h n) (kFl_posA h n)).le)) hz'
  -- the rival that carries out half of what may be carried
  set q : ℝ := (1 - V.P.δ) / 2 with hqdef
  have hq0 : 0 ≤ q := by rw [hqdef]; linarith [h.reg.δ_le_one]
  have hF : 0 ≤ V.x0 j * V.P.K0 :=
    mul_nonneg (h.x0_nonneg j) h.reg.K0_pos.le
  set pl : Nd → ℝ := fun n => q * (q ^ V.tr.rank n * (V.x0 j * V.P.K0))
    with hpldef
  have hain : ∀ n, ain (frame V fun j => crraUtility (V.σ j)) j pl n
      = q ^ V.tr.rank n * (V.x0 j * V.P.K0) := fun n => by
    show (match V.tr.par n with
      | none => V.x0 j * V.P.K0
      | some m => pl m) = _
    rcases hp : V.tr.par n with _ | m
    · simp [V.tr.rank_root n hp]
    · rw [V.tr.rank_par n m hp, pow_succ]; simp only [hpldef]; ring
  have hx : ∀ n, 0 ≤ q ^ V.tr.rank n * (V.x0 j * V.P.K0) := fun n =>
    mul_nonneg (pow_nonneg hq0 _) hF
  have hlim : Limits (frame V fun j => crraUtility (V.σ j)) j pl :=
    fun n => ⟨mul_nonneg hq0 (hx n), fun _ => by
      rw [hain n]
      exact mul_le_mul_of_nonneg_right
        (by show q ≤ 1 - V.P.δ; rw [hqdef]; linarith [h.reg.δ_le_one])
        (hx n)⟩
  have hrival : ∀ n, lowAble V lbar ψ j n
      ≤ cN (frame V fun j => crraUtility (V.σ j))
        (nums (mix V ε h0 h1) (hold ψ M) z).1
        (nums (mix V ε h0 h1) (hold ψ M) z).2 j pl n := fun n => by
    have hK : 0 < kN V (hold ψ M) z n := kN_posA h z n
    have hr : 1 - V.P.δ ≤ (nums (mix V ε h0 h1) (hold ψ M) z).1 n := by
      show _ ≤ capI V (hold ψ M) z n / kN V (hold ψ M) z n
      rw [le_div_iff₀ hK]
      have h2 := pay_posA h hz n (hz n).2.2.2
      unfold capI iN
      linarith
    have hy : V.lq * V.ℓ j / 2 * ((V.prod.ω - (1 - V.tlo) * lbar)
          * V.prod.Y (cFl V n) (kFl V ψ n))
        ≤ (nums (mix V ε h0 h1) (hold ψ M) z).2 j n := by
      have hY : 0 < (V.prod.ω - (1 - V.tlo) * lbar)
          * V.prod.Y (cFl V n) (kFl V ψ n) :=
        mul_pos (sub_pos.mpr h.wage_ok)
          (h.mreg.Y_pos (cFl_posA h n) (kFl_posA h n))
      have h2 : V.prod.Y (cFl V n) (kFl V ψ n) ≤ yN V (hold ψ M) z n :=
        h.mreg.Y_mono (cFl_posA h n) (cap_memA h hz n).1 (kFl_posA h n)
          (kN_memA h z n).1
      have h3 : V.lq * V.ℓ j / 2
          ≤ (1 - ε) * V.lab j n + ε / Fintype.card I := by
        have hle1 := mul_le_mul_of_nonneg_right
          (show (1 : ℝ) / 2 ≤ 1 - ε by linarith) (lab_nonnegA h j n)
        have hle2 := V.keep.lab_low j n
        have hle3 : (0 : ℝ) ≤ ε / Fintype.card I := by positivity
        linarith
      have h4 := mul_le_mul (split_posA h hz n).2.1 h2
        (h.mreg.Y_pos (cFl_posA h n) (kFl_posA h n)).le
        (split_posA h hz n).2.2.2.le
      exact mul_le_mul h3 h4 hY.le
        ((div_nonneg (mul_nonneg V.keep.lq_pos.le (h.ℓ_nonneg j))
          zero_le_two).trans h3)
    have h5 := mul_le_mul_of_nonneg_right hr (hx n)
    unfold cN lowAble
    rw [hain n, ← hqdef]
    show q * (q ^ V.tr.rank n * (V.x0 j * V.P.K0))
        + V.lq * V.ℓ j / 2 * ((V.prod.ω - (1 - V.tlo) * lbar)
          * V.prod.Y (cFl V n) (kFl V ψ n))
      ≤ _ * _ + _ - q * (q ^ V.tr.rank n * (V.x0 j * V.P.K0))
    have h6 : (1 : ℝ) - V.P.δ = q + q := by rw [hqdef]; ring
    rw [h6] at h5
    linarith
  -- the consumption cap, paid by the numbers range and the named bound
  have hcapb : ∀ n, cN (frame V fun j => crraUtility (V.σ j))
        (nums (mix V ε h0 h1) (hold ψ M) z).1
        (nums (mix V ε h0 h1) (hold ψ M) z).2 j b n ≤ cap := fun n => by
    have hr := hnum.1 n
    have hyj : (nums (mix V ε h0 h1) (hold ψ M) z).2 j n ≤ YbV V M :=
      le_trans (single_le_sum
        (f := fun i => (nums (mix V ε h0 h1) (hold ψ M) z).2 i n)
        (fun i _ => mul_nonneg (hlabmix i n)
          (mul_pos (split_posA h hz n).2.2.2 (yN_posA h hz n)).le)
        (mem_univ j)) (hnum.2.2 n)
    have hainb : ain (frame V fun j => crraUtility (V.σ j)) j b n
        ≤ claimTop V mm M := by
      show (match V.tr.par n with
        | none => V.x0 j * V.P.K0
        | some m => b m) ≤ claimTop V mm M
      rcases V.tr.par n with _ | m
      · have hx1 : V.x0 j ≤ 1 :=
          (single_le_sum (f := V.x0) (fun i _ => h.x0_nonneg i)
            (mem_univ j)).trans_eq h.x0_sum
        have hle : V.x0 j * V.P.K0 ≤ V.P.K0 := by
          have := mul_le_mul_of_nonneg_right hx1 h.reg.K0_pos.le
          rwa [one_mul] at this
        refine hle.trans ?_
        unfold claimTop
        exact le_add_of_nonneg_right
          (sum_nonneg fun k _ =>
            CompleteLoopTreeRange.Btop_nonneg hRb hYb h.reg.K0_pos.le _)
      · exact hbtop m
    have hain0 : 0 ≤ ain (frame V fun j => crraUtility (V.σ j)) j b n := by
      show 0 ≤ (match V.tr.par n with
        | none => V.x0 j * V.P.K0
        | some m => b m)
      rcases V.tr.par n with _ | m
      · exact hF
      · exact (hb.1 m).1
    have hb0 : 0 ≤ b n := (hb.1 n).1
    have h1 : (nums (mix V ε h0 h1) (hold ψ M) z).1 n
          * ain (frame V fun j => crraUtility (V.σ j)) j b n
        ≤ RbV V mm M * claimTop V mm M :=
      mul_le_mul hr.2 hainb hain0 hRb
    unfold cN
    rw [hcapdef]
    linarith
  exact best_floor_of_safe (h.σ_pos j) (hσ j) hπ hβ' hsum hb hlim hlow0
    (fun n => (hlow (j, n)).trans (hrival n)) hcap0 hcapb n

/-- **A vote equilibrium on the tree under the reading, below log,
when a household may not work (PROVED).** Capital is read in the
band. That the band is never left is the separate input `RangeIn`.
The all-working equilibria of the mixed economies converge along a
diagonal; positive consumption in the limit is `mix_floorA`, best
plans pass by `continuousOn_Ici`, slopes pass by hand, and the
ballots close by `voteEq_of_slopesA`. -/
theorem held_ableA [Nonempty I] {V : VTree Nd I κ J} {lbar M ch : ℝ}
    {ψ : Nd → ℝ} (h : VHypTA V lbar M ch ψ) (hσ : ∀ j, V.σ j < 1) :
    ∃ MM z a, z ∈ ZBox V MM ch ∧ VoteEq V (hold ψ M) z a
      ∧ Slopes V (hold ψ M) z a := by
  classical
  obtain ⟨mm, hmm, hm⟩ :=
    CompleteLoopTreeRange.exists_pos_le (kFl V ψ) (kFl_posA h)
  set MM : ℝ := claimTop V mm M with hMMdef
  set T : TreeEcon Nd I := frame V fun j => crraUtility (V.σ j) with hTdef
  have he : ∀ N : ℕ, 0 < 1 / ((N : ℝ) + 2) ∧ 1 / ((N : ℝ) + 2) ≤ 1 / 2 :=
    fun N => ⟨by positivity,
      one_div_le_one_div_of_le two_pos
        (by linarith [Nat.cast_nonneg (α := ℝ) N])⟩
  set e : ℕ → ℝ := fun N => 1 / ((N : ℝ) + 2) with hedef
  have hex : ∀ N, ∃ z a, z ∈ ZBox V MM ch
      ∧ VoteEq (mix V (e N) (he N).1 (he N).2) (hold ψ M) z a
      ∧ Slopes (mix V (e N) (he N).1 (he N).2) (hold ψ M) z a := fun N => by
    obtain ⟨h1, h2⟩ := mix_hypA h (he N).1 (he N).2
    exact held_exists_workersA h1 hσ h2 hmm hm
  choose w b hw hv hs using hex
  have hb0 : ∀ N j n, 0 ≤ b N j n := fun N j n => (((hv N).best j).1 n).1
  have hbM : ∀ N j n, b N j n ≤ MM := fun N j n =>
    (single_le_sum (f := fun j => b N j n) (fun i _ => hb0 N i n)
      (mem_univ j)).trans (((hv N).clear n).symm.le.trans (hw N n).1.2)
  have hcomp : IsCompact (ZBox V MM ch ×ˢ
      Set.pi Set.univ fun _ : I => Set.pi Set.univ fun _ : Nd =>
        Set.Icc 0 MM) := by
    rw [zbox_eqA]
    exact (isCompact_univ_pi fun _ =>
      isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ =>
        isCompact_univ_pi fun _ => isCompact_Icc)
  obtain ⟨⟨z, a⟩, ⟨hz, -⟩, φ, hφ, hlim⟩ := hcomp.tendsto_subseq
    (x := fun N => (w N, b N))
    fun N => ⟨hw N, fun j _ n _ => ⟨hb0 N j n, hbM N j n⟩⟩
  have hlz : Tendsto (fun N => w (φ N)) atTop (𝓝 z) :=
    (continuous_fst.tendsto _).comp hlim
  have hla : ∀ j n, Tendsto (fun N => b (φ N) j n) atTop (𝓝 (a j n)) :=
    fun j n => tendsto_pi_nhds.mp
      (tendsto_pi_nhds.mp ((continuous_snd.tendsto _).comp hlim) j) n
  have lim : ∀ {f : Plan Nd → ℝ}, ContinuousOn f (ZBox V MM ch) →
      Tendsto (fun N => f (w (φ N))) atTop (𝓝 (f z)) := fun hf =>
    (hf z hz).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hlz, Eventually.of_forall fun N => hw (φ N)⟩)
  have hle : ∀ j n, Tendsto
      (fun N => (mix V (e (φ N)) (he _).1 (he _).2).lab j n) atTop
      (𝓝 (V.lab j n)) := fun j n => by
    have h1 : Tendsto e atTop (𝓝 0) := by
      have h2 := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
        (tendsto_const_nhds (x := (2 : ℝ)))
      exact h2.inv_tendsto_atTop.congr fun N => by simp [hedef]
    have h2 := h1.comp hφ.tendsto_atTop
    have h3 := ((h2.const_sub 1).mul_const (V.lab j n)).add
      (h2.div_const (Fintype.card I : ℝ))
    rw [sub_zero, one_mul, zero_div, add_zero] at h3
    exact h3
  -- returns and incomes
  have hr : ∀ n, Tendsto
      (fun N => (nums (mix V (e (φ N)) (he _).1 (he _).2)
        (hold ψ M) (w (φ N))).1 n) atTop
      (𝓝 ((nums V (hold ψ M) z).1 n)) := fun n =>
    lim ((capI_contA h n).div (kN_contA n)
      fun z _ => (kN_posA h z n).ne')
  have hy : ∀ j n, Tendsto
      (fun N => (nums (mix V (e (φ N)) (he _).1 (he _).2)
        (hold ψ M) (w (φ N))).2 j n) atTop
      (𝓝 ((nums V (hold ψ M) z).2 j n)) := fun j n =>
    (hle j n).mul (lim (wgN_contA h n))
  have hcl : ∀ j (p : ℕ → Nd → ℝ) (p0 : Nd → ℝ),
      (∀ n, Tendsto (fun N => p N n) atTop (𝓝 (p0 n))) →
      ∀ n, Tendsto (fun N => ain T j (p N) n) atTop
        (𝓝 (ain T j p0 n)) := fun j p p0 hp n => by
    unfold ain
    rcases T.tr.par n with _ | m
    · exact tendsto_const_nhds
    · exact hp m
  have hcn : ∀ j (p : ℕ → Nd → ℝ) (p0 : Nd → ℝ),
      (∀ n, Tendsto (fun N => p N n) atTop (𝓝 (p0 n))) →
      ∀ n, Tendsto (fun N => cN T
        (nums (mix V (e (φ N)) (he _).1 (he _).2) (hold ψ M) (w (φ N))).1
        (nums (mix V (e (φ N)) (he _).1 (he _).2) (hold ψ M) (w (φ N))).2
        j (p N) n) atTop
        (𝓝 (cN T (nums V (hold ψ M) z).1 (nums V (hold ψ M) z).2
          j p0 n)) := fun j p p0 hp n =>
    (((hr n).mul (hcl j p p0 hp n)).add (hy j n)).sub (hp n)
  have hu : ∀ j (p : ℕ → Nd → ℝ) (p0 : Nd → ℝ),
      (∀ n, Tendsto (fun N => p N n) atTop (𝓝 (p0 n))) →
      (∀ n, 0 < cN T (nums V (hold ψ M) z).1 (nums V (hold ψ M) z).2
        j p0 n) →
      Tendsto (fun N => uN T (V.σ j)
        (nums (mix V (e (φ N)) (he _).1 (he _).2) (hold ψ M) (w (φ N))).1
        (nums (mix V (e (φ N)) (he _).1 (he _).2) (hold ψ M) (w (φ N))).2
        j (p N)) atTop
        (𝓝 (uN T (V.σ j) (nums V (hold ψ M) z).1
          (nums V (hold ψ M) z).2 j p0)) :=
    fun j p p0 hp hpos => tendsto_finsetSum _ fun n _ =>
      Tendsto.const_mul _
        (((CoreBelowLog.continuousOn_Ici (hσ j)).continuousAt
          (Ici_mem_nhds (hpos n))).tendsto.comp (hcn j p p0 hp n))
  -- plans stay best, positive consumption by the uniform floor
  have hpos : ∀ j n, 0 < cN T (nums V (hold ψ M) z).1
      (nums V (hold ψ M) z).2 j (a j) n := fun j n => by
    obtain ⟨c, hc0, hc⟩ := mix_floorA h hσ hmm hm j
    exact (hc0 n).trans_le
      (ge_of_tendsto' (hcn j (fun N => b (φ N) j) (a j) (hla j) n)
        fun N => hc _ (he _).1 (he _).2 _ (hw _) _ ((hv (φ N)).best j)
          (fun n => hbM (φ N) j n) n)
  have hbest : ∀ j, BestN T (V.σ j) (nums V (hold ψ M) z).1
      (nums V (hold ψ M) z).2 j (a j) := fun j => by
    refine ⟨fun n => ⟨ge_of_tendsto' (hla j n) fun N => hb0 _ j n,
      fun hκ => le_of_tendsto_of_tendsto' (hla j n)
        ((hcl j _ _ (hla j) n).const_mul _)
        fun N => (((hv (φ N)).best j).1 n).2 hκ⟩,
      hpos j, fun p hp hpc => ?_⟩
    have h1 := hu j (fun _ => p) p (fun n => tendsto_const_nhds) hpc
    refine le_of_tendsto_of_tendsto h1
      (hu j (fun N => b (φ N) j) (a j) (hla j) (hpos j)) ?_
    filter_upwards [eventually_all.mpr fun n =>
      (hcn j (fun _ => p) p (fun n => tendsto_const_nhds) n).eventually_const_lt
        (hpc n)] with N hN
    exact ((hv (φ N)).best j).2.2 p hp hN
  -- the slopes of the ballots
  have hx : ∀ n j, Tendsto
      (fun N => xN V (hold ψ M) (w (φ N)) (b (φ N)) n j) atTop
      (𝓝 (xN V (hold ψ M) z a n j)) := fun n j =>
    (hcl j _ _ (hla j) n).div (lim (kN_contA n)) (kN_posA h z n).ne'
  have hmu : ∀ j n, Tendsto
      (fun N => mu (mix V (e (φ N)) (he _).1 (he _).2)
        (hold ψ M) (w (φ N)) (b (φ N)) j n) atTop
      (𝓝 (mu V (hold ψ M) z a j n)) := fun j n =>
    Tendsto.const_mul _
      ((hcn j _ _ (hla j) n).rpow_const (Or.inl (hpos j n).ne'))
  have hd1 : ∀ n j, Tendsto
      (fun N => dSplit (mix V (e (φ N)) (he _).1 (he _).2)
        (hold ψ M) (w (φ N)) (b (φ N)) n j) atTop
      (𝓝 (dSplit V (hold ψ M) z a n j)) := fun n j =>
    (hmu j n).mul ((hle j n).sub (hx n j))
  have hmi : ∀ k j, Tendsto
      (fun N => mInc (mix V (e (φ N)) (he _).1 (he _).2)
        (hold ψ M) (w (φ N)) (b (φ N)) k j) atTop
      (𝓝 (mInc V (hold ψ M) z a k j)) := fun k j => by
    have hm2 := mpc_contA (MM := MM) h k
    exact ((hx k j).mul (lim
      (((continuousOn_const.sub ((zcA k 2).mul continuousOn_const)).mul
        hm2).add ((continuousOn_const.mul hm2).sub
          continuousOn_const)))).add
      ((hle j k).mul (lim ((continuousOn_const.sub
        ((continuousOn_const.sub (zcA k 2)).mul continuousOn_const)).mul
        hm2)))
  have hd2 : ∀ n j, Tendsto
      (fun N => dInv (mix V (e (φ N)) (he _).1 (he _).2)
        (hold ψ M) (w (φ N)) (b (φ N)) n j) atTop
      (𝓝 (dInv V (hold ψ M) z a n j)) := fun n j => by
    refine ((hmu j n).mul (hx n j)).neg.add
      (tendsto_finsetSum _ fun k _ => ?_)
    show Tendsto (fun N => if V.tr.par k = some n then _ else _) _ _
    by_cases hk : V.tr.par k = some n
    · simp only [ite_eq_left hk]
      exact ((hmu j k).mul (hmi k j)).div_const _
    · simp only [ite_eq_right hk]
      exact tendsto_const_nhds
  have hdec : ∀ n G, VotingPower.Decisive
        ((V.rl n).weights (xN V (hold ψ M) z a n)) (V.rl n).quota G →
      ∀ᶠ N in atTop, VotingPower.Decisive
        ((V.rl n).weights (xN V (hold ψ M) (w (φ N)) (b (φ N)) n))
        (V.rl n).quota G := fun n G hG => by
    have h1 : ∀ j, Tendsto
        (fun N => (V.rl n).weights
          (xN V (hold ψ M) (w (φ N)) (b (φ N)) n) j) atTop
        (𝓝 ((V.rl n).weights (xN V (hold ψ M) z a n) j)) := fun j =>
      ((V.keep.cont h.weights_cont n j).tendsto _).comp
        (tendsto_pi_nhds.mpr (hx n))
    exact ((tendsto_finsetSum _ fun j _ => h1 j).const_mul _).eventually_lt
      (tendsto_finsetSum _ fun j _ => h1 j) hG
  have hup : ∀ (d : I → ℝ) (dN : ℕ → I → ℝ),
      (∀ j, Tendsto (fun N => dN N j) atTop (𝓝 (d j))) →
      ∀ G : Finset I, ((∀ i ∈ G, 0 < d i) →
          ∀ᶠ N in atTop, ∀ i ∈ G, 0 < dN N i) ∧
        ((∀ i ∈ G, d i < 0) → ∀ᶠ N in atTop, ∀ i ∈ G, dN N i < 0) :=
    fun d dN hd G =>
      ⟨fun hG => (eventually_all_finset G).mpr
          fun i hi => (hd i).eventually_const_lt (hG i hi),
        fun hG => (eventually_all_finset G).mpr
          fun i hi => (hd i).eventually_lt_const (hG i hi)⟩
  have hend : ∀ (n : Nd) (i : Fin 4) (o : ℝ),
      (∀ᶠ N in atTop, w (φ N) n i = o) → z n i = o :=
    fun n i o ho => tendsto_nhds_unique (lim (zcA n i))
      ((tendsto_const_nhds (x := o)).congr' (ho.mono fun N hN => hN.symm))
  have hsl : Slopes V (hold ψ M) z a :=
    { split_up := fun n G hG hd => hend n 2 _
        (((hdec n G hG).and ((hup _ _ (hd1 n) G).1 hd)).mono
          fun N hN => (hs (φ N)).split_up n G hN.1 hN.2)
      split_down := fun n G hG hd => hend n 2 _
        (((hdec n G hG).and ((hup _ _ (hd1 n) G).2 hd)).mono
          fun N hN => (hs (φ N)).split_down n G hN.1 hN.2)
      invest_up := fun n G hG hd => hend n 3 _
        (((hdec n G hG).and ((hup _ _ (hd2 n) G).1 hd)).mono
          fun N hN => (hs (φ N)).invest_up n G hN.1 hN.2)
      invest_down := fun n G hG hd => hend n 3 _
        (((hdec n G hG).and ((hup _ _ (hd2 n) G).2 hd)).mono
          fun N hN => (hs (φ N)).invest_down n G hN.1 hN.2) }
  have e0 : ∀ n, z n 0 = ∑ j, a j n := fun n =>
    tendsto_nhds_unique (lim (zcA n 0))
      ((tendsto_finsetSum _ fun j _ => hla j n).congr
        fun N => ((hv (φ N)).clear n).symm)
  have e1 : ∀ n, z n 1 = capOut V (hold ψ M) z n := fun n =>
    tendsto_nhds_unique (lim (zcA n 1))
      ((lim (capOut_contA h n)).congr fun N => ((hv (φ N)).build n).symm)
  exact ⟨MM, z, a, hz, voteEq_of_slopesA h hz hbest e0 e1 hsl, hsl⟩

/-- **Votes on the event tree below log, a household may not work
(PROVED, range as input).** A held equilibrium from `held_ableA`,
read plain by `voteEq_hold_iff` once `RangeIn` says capital stays
in the band: `vote_equilibrium_on_treeA` with everybody working
replaced by `able`, carried in `VHypTA`. -/
theorem vote_equilibrium_on_treeA_able [Nonempty I]
    {V : VTree Nd I κ J} {lbar M ch : ℝ} {ψ : Nd → ℝ}
    (h : VHypTA V lbar M ch ψ) (hσ : ∀ j, V.σ j < 1)
    (hrange : RangeIn V ψ M) :
    ∃ z a, VoteEq V plain z a ∧ Slopes V plain z a ∧
      ∀ n, Inner V n → ψ n ≤ z n 0 ∧ z n 0 ≤ M := by
  obtain ⟨-, z, a, -, hv, hs⟩ := held_ableA h hσ
  have hr := hrange z a hv
  exact ⟨z, a, (voteEq_hold_iff hr).1.mp hv,
    (voteEq_hold_iff hr).2.mp hs, hr⟩

/-- **Constants that serve every nonempty finite tree below log,
a household may not work.** `BandsA` with the everybody-working
field deleted: ability is carried by `VoteBaseA.able`, and the
income floor `yLow` is positive only where `0 < D.ℓ j`. The empty
tree is excluded by `[Nonempty Nd]`, named here and in the header;
the consumption floor inside `NodeBoundsA` remains
worker-conditional, so this is PARTIAL in those two named respects.
Proved by `bands_sigA_able` and `bandsA_able_of_voteBaseA`. -/
def BandsA_able (D : VData I κ J) (lbar : ℝ) (k : ℕ)
    (m0 M c cT ch : ℝ) : Prop :=
  VoteBaseA D lbar ∧
    (∀ j, 0 < D.σ j ∧ D.σ j < 1) ∧
    0 < m0 ∧ m0 ≤ D.P.K0 ∧ D.P.K0 ≤ M ∧ 0 < c ∧ c ≤ cT ∧
    (∀ j, 0 < D.ℓ j → 0 < yLow D lbar m0 c j) ∧
    ∀ (Nd : Type u) [Fintype Nd] [DecidableEq Nd] [Nonempty Nd]
      (V : VTree Nd I κ J),
      V.toVData = D →
      V.cl = (fun _ => cT) → TreeOK V.tr V.lam V.kap V.pr lbar k →
      ∑ n ∈ Finset.univ.filter (fun n => V.tr.par n = none), V.pr n ≤ 1 →
      VHypTA V lbar M ch (fun _ => m0) ∧
      (∃ z a, VoteEq V plain z a ∧ Slopes V plain z a ∧
        ∀ n, Inner V n → m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
      ∀ z a, VoteEq V plain z a →
        (∀ n, Inner V n → m0 ≤ z n 0 ∧ z n 0 ≤ M) →
        ∀ n, NodeBoundsA V lbar m0 M c ch z a n

/-- **One band for all curvatures below log, a household may not
work (PROVED).** `bands_sigA` with everybody working deleted: the
band found once from `VoteBaseA` serves every economy that differs
from `D` only in curvatures `0 < s j < 1` at most `D.σ j`, on
every nonempty finite tree at the `Bands` universe. Composed from
`bands_sigA_hyp`, `ballot_range_fromA`, `held_ableA` through
`vote_equilibrium_on_treeA_able`, and `node_boundsA`, none of which
asks everybody to work. -/
theorem bands_sigA_able [Nonempty I] {D : VData I κ J} {lbar : ℝ}
    (b : VoteBaseA D lbar) (k : ℕ) :
    ∃ m0 M c cT ch, ∀ s : I → ℝ, (∀ j, 0 < s j ∧ s j < 1 ∧ s j ≤ D.σ j) →
      BandsA_able.{u} (sigD D s) lbar k m0 M c cT ch := by
  obtain ⟨m0, M, c, cT, ch, q, m, hm, hmK, hKM, hc, hccT, hq0, hq1, hmpos,
    hm0eq, hmK0, hcTeq, hqcap, hsig⟩ := bands_sigA_hyp.{u} b k
  refine ⟨m0, M, c, cT, ch, fun s hs => ?_⟩
  obtain ⟨e_m, -, hypV⟩ := hsig s
    (fun j => ⟨(hs j).1, (hs j).2.1.ne, (hs j).2.2⟩)
  have hbS : VoteBaseA (sigD D s) lbar :=
    voteBaseA_sig b (fun j => ⟨(hs j).1, (hs j).2.1.ne⟩)
  refine ⟨hbS, fun j => ⟨(hs j).1, (hs j).2.1⟩, hm, hmK, hKM, hc, hccT,
    fun j hj => ?_, fun Nd _ _ _ V hV hcl t hroot => ?_⟩
  · show 0 < yLow (sigD D s) lbar m0 c j
    unfold yLow
    exact mul_pos hj
      (mul_pos (sub_pos.mpr b.wage_ok) (b.mreg.Y_pos hc hm))
  · obtain ⟨D', tr, lam, kap, pr, cl, lq, lab, lo', hi', rl, keep⟩ := V
    obtain rfl : D' = sigD D s := hV
    set V : VTree Nd I κ J :=
      ⟨sigD D s, tr, lam, kap, pr, cl, lq, lab, lo', hi', rl, keep⟩ with hVd
    have h : VHypTA V lbar M ch (fun _ => m0) := hypV Nd V rfl hcl t
    have hbV : VoteBaseA V.toVData lbar := hbS
    have hσV : ∀ j, V.σ j < 1 := fun j => (hs j).2.1
    have hrange : RangeIn V (fun _ => m0) M := by
      have h' : VHypTA V lbar M ch (fun _ => m * (1 - V.P.δ) ^ k) := by
        have h2 := h
        rw [hm0eq] at h2
        exact h2
      have hr0 : RangeIn V (fun _ => m * (1 - V.P.δ) ^ k) M :=
        ballot_range_fromA hbV.toBaseA le_rfl le_rfl hbV.cap_ok
          hbV.wage_ok hq0 hq1 e_m hmpos le_rfl h' (fun _ _ => Or.inl hmK0)
          t.rows t.pr_sum
          (by show q * D.prod.D (m * (1 - D.P.δ) ^ k) ≤ capTot D.P
              rw [← hm0eq]; exact hqcap)
          (by intro n
              show q * D.prod.D (m * (1 - D.P.δ) ^ k) ≤ V.cl n
              rw [hcl, ← hm0eq, ← hcTeq])
      intro z a hv n hn
      have hv' : VoteEq V (hold (fun _ => m * (1 - V.P.δ) ^ k) M) z a := by
        show VoteEq V (hold (fun _ => m * (1 - D.P.δ) ^ k) M) z a
        rw [← hm0eq]; exact hv
      have hle := hr0 z a hv' n hn
      exact ⟨by show m0 ≤ z n 0; rw [hm0eq]; exact hle.1, hle.2⟩
    refine ⟨h, vote_equilibrium_on_treeA_able h hσV hrange,
      fun z a hv hr n => ?_⟩
    exact node_boundsA h hm hmK (fun _ => le_rfl) hc
      (hccT.trans (by show cT ≤ capTot D.P; rw [hcTeq]; exact hqcap))
      (fun n => by show c ≤ V.cl n; rw [hcl]; exact hccT)
      hbV.β_lt_one hσV t.pr_sum hroot hv hr n

/-- **The band below log at the economy's own curvatures, a
household may not work (PROVED)**, composed from `bands_sigA_able`
at `s = D.σ`: from `VoteBaseA` and every curvature below one,
constants serve every nonempty finite tree at the `Bands` universe,
with a vote equilibrium, slopes, capital in the band and
`NodeBoundsA` at every node. -/
theorem bandsA_able_of_voteBaseA [Nonempty I] {D : VData I κ J}
    {lbar : ℝ} (b : VoteBaseA D lbar) (hσ : ∀ j, D.σ j < 1) (k : ℕ) :
    ∃ m0 M c cT ch, BandsA_able.{u} D lbar k m0 M c cT ch := by
  have hband : ∃ m0 M c cT ch, ∀ s : I → ℝ,
      (∀ j, 0 < s j ∧ s j < 1 ∧ s j ≤ D.σ j) →
      BandsA_able.{u} (sigD D s) lbar k m0 M c cT ch :=
    bands_sigA_able b k
  obtain ⟨m0, M, c, cT, ch, h⟩ := hband
  exact ⟨m0, M, c, cT, ch,
    h D.σ (fun j => ⟨b.σ_pos j, hσ j, le_rfl⟩)⟩

/-- The yearly town with an owner who does not work: curvature
`1 / 2` for both households, labour `![0, 1]`, first claims
`![1, 0]` as in `CompleteLoopVoteTreeWitness.yearD`. Household `0`
has no labour and all the starting claims; household `1` works and
starts with none. -/
noncomputable def ownerYearD : VData (Fin 2) (Fin 1) (Fin 1) :=
  { sigD CompleteLoopVoteTreeWitness.yearD (fun _ => 1 / 2) with
    ℓ := ![0, 1] }

/-- **Witness: the yearly town, an owner who does not work, at
curvature `1 / 2` (PROVED).** Levy at most `1 / 50`, at most one
closure in a row: one band serves every nonempty finite tree, with
vote equilibria and `NodeBoundsA`, by `bandsA_able_of_voteBaseA`
applied by name. The standing conditions are
`VoteBaseA.of_voteBase CompleteLoopVoteTreeWitness.yearD_base` with
the curvature and labour fields replaced; ability at household `0`
is paid by its starting claims. The infinite horizon is not
claimed. -/
theorem witness_yearly_owner_half :
    ∃ m0 M c cT ch,
      BandsA_able.{0} ownerYearD (1 / 50) 1 m0 M c cT ch ∧
      ownerYearD.ℓ 0 = 0 ∧ ownerYearD.x0 0 = 1 ∧
      ∀ j, ownerYearD.σ j = 1 / 2 := by
  have hb : VoteBaseA ownerYearD (1 / 50) :=
    { VoteBaseA.of_voteBase CompleteLoopVoteTreeWitness.yearD_base with
      σ_pos := fun _ => by show (0 : ℝ) < 1 / 2; norm_num
      σ_ne_one := fun _ => by show (1 / 2 : ℝ) ≠ 1; norm_num
      ℓ_nonneg := fun j => by fin_cases j <;> simp [ownerYearD]
      ℓ_sum := by simp [ownerYearD, Fin.sum_univ_two]
      able := fun j => by
        fin_cases j
        · exact Or.inr (by
            simp [ownerYearD, sigD, CompleteLoopVoteTreeWitness.yearD])
        · exact Or.inl (by simp [ownerYearD]) }
  obtain ⟨m0, M, c, cT, ch, hband⟩ :=
    bandsA_able_of_voteBaseA.{0} hb
      (fun _ => by show (1 / 2 : ℝ) < 1; norm_num) 1
  exact ⟨m0, M, c, cT, ch, hband, by simp [ownerYearD],
    by simp [ownerYearD, sigD, CompleteLoopVoteTreeWitness.yearD],
    fun _ => rfl⟩

/-! ## Mixed curvature across log, and a household that does not work

The sections below remove the two remaining restrictions of the
finite result above and of `CoreBelowLogForever`: curvatures may
sit on both sides of one, `0 < σ j`, `σ j ≠ 1`, and a household
may not work. The one extra condition is patience for a household
that does not work, `PatientOrWork`. Below log it is automatic
(`patient_automatic_below`, from `CoreBelowLog.patient_automatic`);
above log it can fail (`patient_fails_above_NEGATIVE`), and
`CompleteLoopPatientOwner.patient_owner_NEGATIVE` is an economy
with no equilibrium when it fails, so it is not dropped. -/

/-- **Patience for a household that does not work.** Each household
works, or is impatient enough that living off carried claims
loses value: `β j * (1 - δ) ^ (1 - σ j) < 1`. -/
def PatientOrWork (D : VData I κ J) : Prop :=
  ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1

/-- **Below log the patience condition is automatic (PROVED)**,
for every household, working or not, by
`CoreBelowLog.patient_automatic` applied by name. -/
theorem patient_automatic_below {D : VData I κ J} {lbar : ℝ}
    (b : VoteBaseA D lbar) (hσ : ∀ j, D.σ j < 1) :
    PatientOrWork D :=
  fun j => Or.inr (patient_automatic (hσ j) (b.reg.β_pos j)
    (b.β_lt_one j) b.δ_pos b.δ_lt_one)

/-- **NEGATIVE: above log patience can fail.** At `β = 9 / 10`,
`δ = 1 / 2`, `σ = 2` the product is `9 / 5`, not below one, so
`PatientOrWork` is a real condition above log. Compare
`CompleteLoopPatientOwner.patient_owner_NEGATIVE`: there the
failure kills every equilibrium with no last date. -/
theorem patient_fails_above_NEGATIVE :
    ¬ ∀ β δ σ : ℝ, 0 < β → β < 1 → 0 < δ → δ < 1 → 1 < σ →
      β * (1 - δ) ^ (1 - σ) < 1 := by
  intro hcon
  have h := hcon (9 / 10) (1 / 2) 2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one] at h
  norm_num at h

/-- The same tree economy with curvatures `s`. Only `σ` changes:
prices, incomes, labour and the ballots do not see it. -/
def sigV (V : VTree Nd I κ J) (s : I → ℝ) : VTree Nd I κ J :=
  { V with σ := s }

/-- Changing curvatures keeps `VHypTA`, at any curvature but log. -/
theorem hypTA_sigV {V : VTree Nd I κ J} {lbar M ch : ℝ} {ψ : Nd → ℝ}
    (h : VHypTA V lbar M ch ψ) {s : I → ℝ}
    (hs : ∀ j, 0 < s j ∧ s j ≠ 1) :
    VHypTA (sigV V s) lbar M ch ψ :=
  { h with
    σ_pos := fun j => (hs j).1
    σ_ne_one := fun j => (hs j).2 }

/-- Above log, the parallel conditions give the old ones at the
same tree with curvatures `s` above one. -/
theorem hypT_sigV {V : VTree Nd I κ J} {lbar M ch : ℝ} {ψ : Nd → ℝ}
    (h : VHypTA V lbar M ch ψ) {s : I → ℝ} (hs : ∀ j, 1 < s j) :
    VHypT (sigV V s) lbar M ch ψ where
  reg := h.reg
  mreg := h.mreg
  x0_nonneg := h.x0_nonneg
  x0_sum := h.x0_sum
  work_nonneg := h.work_nonneg
  work_sum := h.work_sum
  σ_gt_one := hs
  ℓ_nonneg := h.ℓ_nonneg
  able := h.able
  ℓ_sum := h.ℓ_sum
  δ_nonneg := h.δ_nonneg
  lam_nonneg := h.lam_nonneg
  lam_le := h.lam_le
  kap_open := h.kap_open
  pr_pos := h.pr_pos
  dc_nonneg := h.dc_nonneg
  dc_lt_one := h.dc_lt_one
  bc_pos := h.bc_pos
  tlo_nonneg := h.tlo_nonneg
  tlo_le := h.tlo_le
  thi_le_one := h.thi_le_one
  cap_ok := h.cap_ok
  wage_ok := h.wage_ok
  quota := h.quota
  weights_cont := h.weights_cont
  K0_le := h.K0_le
  ψ_pos := h.ψ_pos
  ψ_le := h.ψ_le
  le_ch := h.le_ch
  demand_ch := h.demand_ch
  cl_pos := h.cl_pos
  cl_le := h.cl_le
  cl_demand := h.cl_demand
  floor_rent := h.floor_rent

/-- **One household's problem at mixed curvature (PROVED).** When
everybody works, household `j` has a well posed problem at its
own curvature, on whichever side of log it sits: below log by
`house_hypA` and `clm_bestN_below` read at the constant curvature
`σ j`, above log by `house_hyp` and `clm_bestN` read the same
way. The household side of the frame reads only its own
curvature, so the best claims, their continuity in the numbers
and their feasibility transfer to `V` unchanged. -/
theorem house_data_mixed {V : VTree Nd I κ J} {lbar M ch : ℝ}
    {ψ : Nd → ℝ} (h : VHypTA V lbar M ch ψ)
    (hℓ : ∀ j, 0 < V.ℓ j) (j : I) :
    ∃ (E : TreeEcon Nd I) (δ Λ ybar : ℝ) (H : NHyp E δ Λ ybar),
      0 < ybar ∧
      (∀ i n, ybar ≤ V.lab i n * ((V.prod.ω - (1 - V.tlo) * lbar)
        * V.prod.Y (cFl V n) (kFl V ψ n))) ∧
      ∀ Rb Yb : ℝ, 0 ≤ Rb → 0 ≤ Yb →
        (∀ p ∈ Num Nd I ybar Rb Yb,
          BestN (frame V fun j => crraUtility (V.σ j)) (V.σ j)
            p.1 p.2 j (clm H.u_cont p j) ∧
          Feasible (atNum E p.1 p.2) 0 j (clm H.u_cont p j)) ∧
        ∀ n, ContinuousOn (fun p => clm H.u_cont p j n)
          (Num Nd I ybar Rb Yb) := by
  by_cases hσj : V.σ j < 1
  · obtain ⟨ybar, hy0, hy, H⟩ := house_hypA
      (hypTA_sigV h (s := fun _ => V.σ j)
        fun _ => ⟨h.σ_pos j, h.σ_ne_one j⟩)
      (fun _ => hσj) hℓ
    refine ⟨_, 0, 0, ybar, H, hy0, hy, fun Rb Yb hRb hYb =>
      ⟨fun p hp => ⟨?_, clm_feas H hp hRb hYb j⟩,
        fun n => clm_cont H hRb hYb j n⟩⟩
    exact clm_bestN_below H (fun _ => h.σ_pos j) (fun _ => hσj)
      (fun _ => rfl) h.kap_open hp hRb hYb j
  · have hσj1 : 1 < V.σ j :=
      lt_of_le_of_ne (le_of_not_lt hσj) (Ne.symm (h.σ_ne_one j))
    obtain ⟨δ, Λ, ybar, hδ, hy, H⟩ := house_hyp
      (h := hypT_sigV h (s := fun _ => V.σ j) fun _ => hσj1) hℓ
    refine ⟨_, δ, Λ, ybar, H, H.ybar_pos, hy, fun Rb Yb hRb hYb =>
      ⟨fun p hp => ⟨?_, clm_feas H hp hRb hYb j⟩,
        fun n => clm_cont H hRb hYb j n⟩⟩
    exact clm_bestN H hδ h.kap_open (fun _ => h.σ_pos j)
      (fun _ => h.σ_ne_one j) (fun _ => rfl) hp hRb hYb j

/-- **A vote equilibrium under the reading when every household
works, at mixed curvature (PROVED).** The fixed point of
`held_exists_workersA`, with the household side assembled one
household at a time by `house_data_mixed`: each household's best
claims are read at its own curvature, below or above log. The
claims cap is `tot_bound` at one household's frame, whose
feasible set is the same for every household. -/
theorem held_exists_workers_mixed [Nonempty I]
    {V : VTree Nd I κ J} {lbar M ch : ℝ} {ψ : Nd → ℝ}
    (h : VHypTA V lbar M ch ψ) (hℓ : ∀ j, 0 < V.ℓ j) {mm : ℝ}
    (hmm : 0 < mm) (hm : ∀ n, mm ≤ kFl V ψ n) :
    ∃ z a, z ∈ ZBox V (claimTop V mm M) ch ∧ VoteEq V (hold ψ M) z a ∧
      Slopes V (hold ψ M) z a := by
  classical
  choose E δ Λ ybar H hy0 hy hdata using
    fun j => house_data_mixed h hℓ j
  have hRb := RbV_nonnegA h hmm
  have hYb := YbV_nonnegA h
  set MM := claimTop V mm M with hMM
  have hnum : ∀ j, ∀ {z}, z ∈ ZBox V MM ch →
      nums V (hold ψ M) z ∈ Num Nd I (ybar j) _ _ :=
    fun j hz => nums_memA h hmm hm (hy j) hz
  set a : Plan Nd → I → Nd → ℝ :=
    fun z j => clm (H j).u_cont (nums V (hold ψ M) z) j with hadef
  have ha : ∀ j n, ContinuousOn (fun z => a z j n) (ZBox V MM ch) :=
    fun j n => ((hdata j _ _ hRb hYb).2 n).comp (nums_contA h)
      fun z hz => hnum j hz
  have hbest : ∀ z ∈ ZBox V MM ch, ∀ j,
      BestN (frame V fun j => crraUtility (V.σ j)) (V.σ j)
        (nums V (hold ψ M) z).1 (nums V (hold ψ M) z).2 j (a z j) :=
    fun z hz j => ((hdata j _ _ hRb hYb).1 _ (hnum j hz)).1
  have hpos : ∀ z ∈ ZBox V MM ch, ∀ j n,
      0 < cN (frame V fun j => crraUtility (V.σ j))
        (nums V (hold ψ M) z).1 (nums V (hold ψ M) z).2 j (a z j) n :=
    fun z hz j => (hbest z hz j).2.1
  have hx : ∀ z ∈ ZBox V MM ch, ∀ n j,
      0 ≤ xN V (hold ψ M) z (a z) n j := fun z hz n j =>
    xN_nonnegA h (hbest z hz) n j
  have hwc : ∀ n j, ContinuousOn
      (fun z => (V.rl n).weights (xN V (hold ψ M) z (a z) n) j)
      (ZBox V MM ch) := fun n j =>
    (V.keep.cont h.weights_cont n j).comp_continuousOn
      (continuousOn_pi.mpr fun i => xN_contA h ha n i)
  have hcl : ∀ lo hi : ℝ,
      Continuous (CompleteLoopVoteBallot.clamp lo hi) := fun lo hi =>
    continuous_const.max (continuous_const.min continuous_id)
  have hstep : ∀ N n i,
      ContinuousOn (fun z => step V (hold ψ M) a N z n i)
        (ZBox V MM ch) := by
    intro N n i
    fin_cases i
    · exact continuousOn_finsetSum _ fun j _ => ha j n
    · exact capOut_contA h n
    · exact (hcl _ _).comp_continuousOn ((zcA n 2).add
        (continuousOn_finsetSum _ fun j _ =>
          (hwc n j).mul ((CompleteLoopVoteBallot.sg_cont N).comp_continuousOn
            (dSplit_contA h ha hpos n j))))
    · exact (hcl _ _).comp_continuousOn ((zcA n 3).add
        (continuousOn_finsetSum _ fun j _ =>
          (hwc n j).mul ((CompleteLoopVoteBallot.sg_cont N).comp_continuousOn
            (dInv_contA h ha hpos n j))))
  have hsum_le : ∀ z ∈ ZBox V MM ch, ∀ n, ∑ j, a z j n ≤ MM := by
    intro z hz n
    obtain ⟨j0⟩ := ‹Nonempty I›
    have hfeas : ∀ j, Feasible (atNum (E j0)
        (nums V (hold ψ M) z).1 (nums V (hold ψ M) z).2) 0 j (a z j) :=
      fun j => ((hdata j _ _ hRb hYb).1 _ (hnum j hz)).2
    have hTH := num_hyp (H j0) (hnum j0 hz) hRb hYb
    have hle : ∑ j, a z j n ≤ topM (E j0) (RbV V mm M) (YbV V M) :=
      le_trans (sum_le_sum fun j _ => by
        have h2 := (hfeas j n).2
        unfold capA capOf at h2
        exact le_trans h2 (min_le_right _ _))
        (le_trans (tot_bound hTH (zero_box (H j0) (hnum j0 hz) hRb hYb)
          hfeas n) (hTH.top n))
    exact hle
  have hmaps : ∀ N, ∀ z ∈ ZBox V MM ch,
      step V (hold ψ M) a N z ∈ ZBox V MM ch := by
    intro N z hz n
    exact ⟨⟨sum_nonneg fun j _ => ((hbest z hz j).1 n).1,
      hsum_le z hz n⟩, capOut_memA h hz n,
      CompleteLoopVoteBallot.clamp_mem (V.keep.lo_le h.tlo_le n) _,
      CompleteLoopVoteBallot.clamp_mem zero_le_one _⟩
  have hcomp : IsCompact (ZBox V MM ch) := by
    rw [zbox_eqA]
    exact isCompact_univ_pi fun _ =>
      isCompact_univ_pi fun _ => isCompact_Icc
  have hconv : Convex ℝ (ZBox V MM ch) := by
    rw [zbox_eqA]
    exact convex_pi fun _ _ => convex_pi fun _ _ => convex_Icc _ _
  have hMM0 : 0 ≤ MM := add_nonneg h.reg.K0_pos.le
    (sum_nonneg fun n _ => Btop_nonneg hRb hYb h.reg.K0_pos.le _)
  have hne : (ZBox V MM ch).Nonempty :=
    ⟨fun n => ![0, V.cl n, V.lo n, 0], fun n =>
      ⟨⟨le_rfl, hMM0⟩, ⟨le_rfl, h.cl_le n⟩,
        ⟨le_rfl, V.keep.lo_le h.tlo_le n⟩, le_rfl, zero_le_one⟩⟩
  have hfix : ∀ N, ∃ z ∈ ZBox V MM ch, step V (hold ψ M) a N z = z := by
    intro N
    obtain ⟨x, hx⟩ := FixedPointToolkit.brouwer_interface
      (ZBox V MM ch) hconv hcomp hne
      ⟨fun z => ⟨step V (hold ψ M) a N z, hmaps N z z.2⟩,
        ((continuousOn_iff_continuous_domRestrict.mp
          (continuousOn_pi.mpr fun n => continuousOn_pi.mpr fun i =>
            hstep N n i))).subtype_mk _⟩
    exact ⟨x, x.2, congrArg Subtype.val hx⟩
  choose w hw hwf using hfix
  obtain ⟨z, hz, φ, hφ, hlim⟩ := hcomp.tendsto_subseq hw
  have lim : ∀ {f : Plan Nd → ℝ}, ContinuousOn f (ZBox V MM ch) →
      Tendsto (fun n => f (w (φ n))) atTop (𝓝 (f z)) := fun hf =>
    (hf z hz).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hlim, Eventually.of_forall fun n => hw _⟩)
  have pass : ∀ (n : Nd) (i : Fin 4) {f : Plan Nd → ℝ},
      ContinuousOn f (ZBox V MM ch) →
      (∀ N, w N n i = f (w N)) → z n i = f z := fun n i f hf he =>
    tendsto_nhds_unique (lim (zcA n i))
      ((lim hf).congr fun N => (he (φ N)).symm)
  have e0 : ∀ n, z n 0 = ∑ j, a z j n := fun n =>
    pass n 0 (continuousOn_finsetSum _ fun j _ => ha j n) fun N =>
      (congrFun (congrFun (hwf N) n) 0).symm
  have e1 : ∀ n, z n 1 = capOut V (hold ψ M) z n := fun n =>
    pass n 1 (capOut_contA h n) fun N =>
      (congrFun (congrFun (hwf N) n) 1).symm
  have hsp := fun n G => slopes_limit (N := φ) hφ.tendsto_atTop
    (V.rl n) (V.keep.quota h.quota n) (V.keep.lo_le h.tlo_le n)
    (lim (zcA n 2)) (hz n).2.2.1
    (x := fun N => xN V (hold ψ M) (w (φ N)) (a (w (φ N))) n)
    (fun N j => hx _ (hw _) n j) (hx z hz n) (fun j => lim (hwc n j))
    (d := fun N j => dSplit V (hold ψ M) (w (φ N)) (a (w (φ N))) n j)
    (d0 := dSplit V (hold ψ M) z (a z) n)
    (fun j => lim (dSplit_contA h ha hpos n j))
    (Eventually.of_forall fun N =>
      (congrFun (congrFun (hwf (φ N)) n) 2).symm) (G := G)
  have hin := fun n G => slopes_limit (N := φ) hφ.tendsto_atTop
    (V.rl n) (V.keep.quota h.quota n) zero_le_one
    (lim (zcA n 3)) (hz n).2.2.2
    (x := fun N => xN V (hold ψ M) (w (φ N)) (a (w (φ N))) n)
    (fun N j => hx _ (hw _) n j) (hx z hz n) (fun j => lim (hwc n j))
    (d := fun N j => dInv V (hold ψ M) (w (φ N)) (a (w (φ N))) n j)
    (d0 := dInv V (hold ψ M) z (a z) n)
    (fun j => lim (dInv_contA h ha hpos n j))
    (Eventually.of_forall fun N =>
      (congrFun (congrFun (hwf (φ N)) n) 3).symm) (G := G)
  have hs : Slopes V (hold ψ M) z (a z) :=
    ⟨fun n G hG => (hsp n G hG).1, fun n G hG => (hsp n G hG).2,
      fun n G hG => (hin n G hG).1, fun n G hG => (hin n G hG).2⟩
  exact ⟨z, a z, hz, voteEq_of_slopesA h hz (hbest z hz) e0 e1 hs, hs⟩

end CoreBelowLogAble

#print axioms CoreBelowLogAble.lowAble_pos
#print axioms CoreBelowLogAble.no_able_no_floor_NEGATIVE
#print axioms CoreBelowLogAble.frame_mix
#print axioms CoreBelowLogAble.mix_hypA
#print axioms CoreBelowLogAble.mix_floorA
#print axioms CoreBelowLogAble.held_ableA
#print axioms CoreBelowLogAble.vote_equilibrium_on_treeA_able
#print axioms CoreBelowLogAble.bands_sigA_able
#print axioms CoreBelowLogAble.bandsA_able_of_voteBaseA
#print axioms CoreBelowLogAble.witness_yearly_owner_half
#print axioms CoreBelowLogAble.patient_automatic_below
#print axioms CoreBelowLogAble.patient_fails_above_NEGATIVE
#print axioms CoreBelowLogAble.hypTA_sigV
#print axioms CoreBelowLogAble.hypT_sigV
#print axioms CoreBelowLogAble.house_data_mixed
#print axioms CoreBelowLogAble.held_exists_workers_mixed
