/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreBelowLogForever
/-!
# Mixed curvature across log, finite and with no last date: a household that does not work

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

## Mixed curvature and no last date (second half of the file)
- PROVED `patient_automatic_below`: below log patience
  `β j * (1 - δ) ^ (1 - σ j) < 1` is automatic, working or not,
  by `CoreBelowLog.patient_automatic` by name. NEGATIVE
  `patient_fails_above_NEGATIVE`: above log it can fail
  (`β = 9 / 10`, `δ = 1 / 2`, `σ = 2` gives `9 / 5`), and
  `CompleteLoopPatientOwner.patient_owner_NEGATIVE` is an economy
  with no equilibrium when it fails, so `PatientOrWork` is a real
  condition above log, not dropped. At log itself the condition
  reads `β j < 1`, which holds, but curvature one is not in this
  route: `σ j ≠ 1` throughout, log is `CoreAnyCurvature`.
- PROVED finite mixed: `held_exists_workers_mixed` (everybody
  works, curvatures on both sides of one, each household's house
  data at its own constant curvature), `mix_floor_mixed` (one
  floor at every curvature, the above-log floor paid by the
  utility cap `crra_le_inv`), `held_mixed_able` and
  `vote_equilibrium_on_tree_mixed_able` (a household may not
  work), `node_boundsM`, `bands_sigM`, `bandsM_of_voteBaseA`:
  one band serves every nonempty finite tree at mixed curvature
  from `VoteBaseA` alone. The finite tree needs no patience:
  `PatientOrWork` is spent only with no last date.
- PROVED no last date mixed: `safe_plan_mixed` (a safe rival for
  every household under `PatientOrWork`, carrying `q` close to
  `1 - δ` when it does not work), `best_floor_at_node` (the
  floor at one node), `best_below_of_limit_mixed` (the stopped
  rival mixed with a small weight of the safe rival),
  `limitM_from`, `slopesM_of_limit`, `bestM_of_limit`,
  `mixed_in_band`, `loop_mixed`: a vote equilibrium with no last
  date and the complete loop, curvatures on both sides of one,
  a household may not work where patience pays.
- PROVED `witness_mixed_owner`: the yearly town, household `0`
  works at curvature `1 / 2` with no claims, household `1` does
  not work at curvature `3 / 2` with all the claims, patience
  `(47 / 50) * (23 / 25) ^ (-1 / 2) < 1` checked at the numbers:
  finite band and complete loop with no last date, by
  `bandsM_of_voteBaseA` and `loop_mixed` applied by name.

## Limits
- PARTIAL in named respects. First, the consumption floor inside
  `NodeBoundsA` and `NodeBoundsM` remains worker-conditional and
  below-log-conditional: at `ℓ j = 0` or `σ j > 1` no pinned
  formula is recorded in the bounds structure. Positive
  consumption of a non-worker is proved in the equilibrium
  (`held_mixed_able`, `limitM_from`), not recorded as a formula
  in the bounds. Second, the bands quantify over nonempty trees
  only, `[Nonempty Nd]`; the empty tree is excluded, not proved.
- Curvature one is OPEN in this route and not claimed:
  `σ j ≠ 1` throughout. Uniqueness, long-run ownership shares
  and the choice of levy rule are not claimed; each ballot
  changes one node's split or investment share at given later
  returns.
- `CoreBelowLog.patient_automatic` is not spent on the finite
  tree and does not pay its floor. The payer there is the
  carry-`q` rival out of starting claims and the labour floor.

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
| Owner floor inside `NodeBoundsA`/`NodeBoundsM` | NOWHERE: the bounds floor stays worker-conditional and below-log-conditional; PARTIAL in that named respect |
| Empty tree | NOWHERE: `[Nonempty Nd]` is in the bands; excluded, not proved |
| Patience above log | PAID: `PatientOrWork`, a hypothesis of `safe_plan_mixed`, `limitM_from`, `mixed_in_band`, `loop_mixed`; below log it CANCELS, automatic by `patient_automatic_below`; above log it can fail, `patient_fails_above_NEGATIVE`, and failure has no equilibrium in `patient_owner_NEGATIVE` |
| Safe rival with no last date | PAID: `safe_plan_mixed`; worker by least income `lq * yLow`, non-worker by carrying `q` close to `1 - δ` of starting claims, discounted safe consumption summable exactly under patience |
| Limit positivity below log | PAID: `best_floor_at_node` against the safe rival on each cut, floor at the one node, cap `gTop`, weights `1 / (1 - β)` |
| Limit positivity and bestness above log | PAID: `CompleteLoopTreeCatch.catch_limit` against the same safe rival |
| Bestness below log with no last date | PAID: stopped rival mixed with weight `θ` of the safe rival, chord bound `crra_chord`, utility floor and goods cap; the mix loses at most `ε / 2` |
| Log curvature `σ j = 1` in this route | NOWHERE: OPEN here, `σ j ≠ 1` throughout; log is `CoreAnyCurvature` |
| Uniqueness, long-run shares, levy choice | NOWHERE: not claimed |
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
    {ψ : Nd → ℝ} (h : VHypTA V lbar M ch ψ)
    {mm : ℝ} (hmm : 0 < mm) (hm : ∀ n, mm ≤ kFl V ψ n) (j : I)
    (hσ : V.σ j < 1) :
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
  exact best_floor_of_safe (h.σ_pos j) hσ hπ hβ' hsum hb hlim hlow0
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
    obtain ⟨c, hc0, hc⟩ := mix_floorA h hmm hm j (hσ j)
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
    by_cases hk : V.tr.par k = some n
    · simp only [show ∀ ε (h0 : 0 < ε) (h1 : ε ≤ 1 / 2),
          (mix V ε h0 h1).tr = V.tr from fun _ _ _ => rfl,
        ite_eq_left hk]
      exact ((hmu j k).mul (hmi k j)).div_const _
    · simp only [show ∀ ε (h0 : 0 < ε) (h1 : ε ≤ 1 / 2),
          (mix V ε h0 h1).tr = V.tr from fun _ _ _ => rfl,
        ite_eq_right hk]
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

omit [Fintype Nd] [DecidableEq Nd] in
/-- Changing curvatures keeps `VHypTA`, at any curvature but log. -/
theorem hypTA_sigV {V : VTree Nd I κ J} {lbar M ch : ℝ} {ψ : Nd → ℝ}
    (h : VHypTA V lbar M ch ψ) {s : I → ℝ}
    (hs : ∀ j, 0 < s j ∧ s j ≠ 1) :
    VHypTA (sigV V s) lbar M ch ψ :=
  { h with
    σ_pos := fun j => (hs j).1
    σ_ne_one := fun j => (hs j).2 }

omit [Fintype Nd] [DecidableEq Nd] in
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

omit [DecidableEq Nd] in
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
      E.tr = V.tr ∧ E.K0 = V.P.K0 ∧
      (∀ i, E.F0 i = V.x0 i * V.P.K0) ∧ E.dep = V.P.δ ∧ E.κ = V.kap ∧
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
    refine ⟨_, 0, 0, ybar, H, rfl, rfl, fun _ => rfl, rfl, rfl, hy0, hy,
      fun Rb Yb hRb hYb =>
      ⟨fun p hp => ⟨?_, clm_feas H hp hRb hYb j⟩,
        fun n => clm_cont H hRb hYb j n⟩⟩
    exact clm_bestN_below H (fun _ => h.σ_pos j) (fun _ => hσj)
      (fun _ => rfl) h.kap_open hp hRb hYb j
  · have hσj1 : 1 < V.σ j :=
      lt_of_le_of_ne (le_of_not_gt hσj) (Ne.symm (h.σ_ne_one j))
    obtain ⟨δ, Λ, ybar, hδ, hy, H⟩ := house_hyp
      (h := hypT_sigV h (s := fun _ => V.σ j) fun _ => hσj1) hℓ
    refine ⟨_, δ, Λ, ybar, H, rfl, rfl, fun _ => rfl, rfl, rfl,
      H.ybar_pos, hy, fun Rb Yb hRb hYb =>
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
  choose E δ Λ ybar H hEtr hEK0 hEF0 hEdep hEκ hy0 hy hdata using
    fun j => house_data_mixed h hℓ j
  have hRb := RbV_nonnegA h hmm
  have hYb := YbV_nonnegA h
  set MM := claimTop V mm M with hMM
  have hnum : ∀ j, ∀ {z}, z ∈ ZBox V MM ch →
      nums V (hold ψ M) z ∈ Num Nd I (ybar j) _ _ :=
    fun j {_z} hz => nums_memA h hmm hm (hy j) hz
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
      fun j n => by
        have h2 := ((hdata j _ _ hRb hYb).1 _ (hnum j hz)).2 n
        have heq : capA (atNum (E j) (nums V (hold ψ M) z).1
              (nums V (hold ψ M) z).2) 0 j (a z j) n
            = capA (atNum (E j0) (nums V (hold ψ M) z).1
              (nums V (hold ψ M) z).2) 0 j (a z j) n := by
          unfold capA capOf Vof ain atNum
          simp [hEtr j, hEtr j0, hEF0 j, hEF0 j0, hEdep j,
            hEdep j0, hEκ j, hEκ j0]
        exact ⟨h2.1, heq ▸ h2.2⟩
    have hTH := num_hyp (H j0) (hnum j0 hz) hRb hYb
    have hle : ∑ j, a z j n ≤ topM (E j0) (RbV V mm M) (YbV V M) :=
      le_trans (sum_le_sum fun j _ => by
        have h2 := (hfeas j n).2
        unfold capA capOf at h2
        exact le_trans h2 (min_le_right _ _))
        (le_trans (tot_bound hTH (zero_box (H j0) (hnum j0 hz) hRb hYb)
          hfeas n) (hTH.top n))
    refine hle.trans_eq ?_
    rw [hMM]
    unfold topM claimTop
    rw [hEK0 j0, hEtr j0]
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

/-- **Utility above log is bounded above (PROVED).** At curvature
above one, `crraUtility σ x ≤ 1 / (σ - 1)` at every positive
consumption: the cap that replaces the goods cap in the floor
argument above log. -/
theorem crra_le_inv {σ x : ℝ} (hσ : 1 < σ) (hx : 0 < x) :
    crraUtility σ x ≤ 1 / (σ - 1) := by
  have he : crraUtility σ x = (1 - x ^ (1 - σ)) / (σ - 1) := by
    unfold crraUtility
    rw [div_eq_div_iff (by linarith : (1 : ℝ) - σ ≠ 0)
      (by linarith : σ - 1 ≠ 0)]
    ring
  rw [he]
  exact div_le_div_of_nonneg_right
    (by linarith [Real.rpow_pos_of_pos hx (1 - σ)]) (by linarith)

/-- **One floor of consumption for every small `ε`, at mixed
curvature (PROVED).** `mix_floorA` with the curvature restriction
removed, for the one household `j`: below log it is
`mix_floorA` by name; above log the floor is paid by utility
comparison against the same carry rival. The rival consumes at
least `lowAble` at every node, so its utility is at least the
pinned sum over `lowAble`; a best plan's utility at the other
nodes is at most `1 / (σ j - 1)` each by `crra_le_inv`, so
utility at node `n` is bounded below, and inverting utility
above log gives the pinned positive floor. No patience
condition is spent on the finite tree. -/
theorem mix_floor_mixed [Nonempty I] {V : VTree Nd I κ J}
    {lbar M ch : ℝ} {ψ : Nd → ℝ} (h : VHypTA V lbar M ch ψ)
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
  by_cases hσj : V.σ j < 1
  · exact mix_floorA h hmm hm j hσj
  have hσj1 : 1 < V.σ j :=
    lt_of_le_of_ne (le_of_not_gt hσj) (Ne.symm (h.σ_ne_one j))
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
  set πw : Nd → ℝ :=
    fun m => (frame V fun j => crraUtility (V.σ j)).π j m with hπw
  set L0 : ℝ := ∑ m, πw m * crraUtility (V.σ j) (lowAble V lbar ψ j m)
    with hL0
  refine ⟨fun n => (max (1 + (1 - V.σ j) *
        ((L0 - (∑ m, πw m) / (V.σ j - 1)) / πw n) + 1) 1)
      ^ (1 / (1 - V.σ j)),
    fun n => Real.rpow_pos_of_pos
      (lt_of_lt_of_le one_pos (le_max_right _ _)) _,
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
  -- utility comparison against the carry rival, above log
  have hbest := hb.2.2 pl hlim
    (fun m => (lowAble_pos h j m).trans_le (hrival m))
  have hlowU : L0 ≤ uN (frame V fun j => crraUtility (V.σ j)) (V.σ j)
      (nums (mix V ε h0 h1) (hold ψ M) z).1
      (nums (mix V ε h0 h1) (hold ψ M) z).2 j pl := by
    unfold uN
    exact sum_le_sum fun m _ => mul_le_mul_of_nonneg_left
      (crra_mono (h.σ_pos j) (h.σ_ne_one j) (lowAble_pos h j m)
        (hrival m)) (hπ m).le
  have hupU : uN (frame V fun j => crraUtility (V.σ j)) (V.σ j)
        (nums (mix V ε h0 h1) (hold ψ M) z).1
        (nums (mix V ε h0 h1) (hold ψ M) z).2 j b
      ≤ πw n * crraUtility (V.σ j)
          (cN (frame V fun j => crraUtility (V.σ j))
            (nums (mix V ε h0 h1) (hold ψ M) z).1
            (nums (mix V ε h0 h1) (hold ψ M) z).2 j b n)
        + (∑ m, πw m) / (V.σ j - 1) := by
    have hterm : ∀ m ∈ Finset.univ,
        πw m * crraUtility (V.σ j)
          (cN (frame V fun j => crraUtility (V.σ j))
            (nums (mix V ε h0 h1) (hold ψ M) z).1
            (nums (mix V ε h0 h1) (hold ψ M) z).2 j b m)
        ≤ πw m / (V.σ j - 1)
          + (if m = n then πw n * crraUtility (V.σ j)
              (cN (frame V fun j => crraUtility (V.σ j))
                (nums (mix V ε h0 h1) (hold ψ M) z).1
                (nums (mix V ε h0 h1) (hold ψ M) z).2 j b n)
            else 0) := by
      intro m _
      by_cases hmn : m = n
      · subst hmn
        rw [ite_eq_left rfl]
        have hpos1 : (0 : ℝ) ≤ πw m / (V.σ j - 1) :=
          div_nonneg (hπ m).le (by linarith)
        linarith
      · rw [ite_eq_right hmn, add_zero]
        have h1 := mul_le_mul_of_nonneg_left
          (crra_le_inv hσj1 (hb.2.1 m)) (hπ m).le
        rwa [mul_one_div] at h1
    unfold uN
    refine le_trans (sum_le_sum hterm) (le_of_eq ?_)
    rw [sum_add_distrib, Finset.sum_ite_eq' Finset.univ n
      (fun _ => πw n * crraUtility (V.σ j)
        (cN (frame V fun j => crraUtility (V.σ j))
          (nums (mix V ε h0 h1) (hold ψ M) z).1
          (nums (mix V ε h0 h1) (hold ψ M) z).2 j b n)),
      ← Finset.sum_div]
    simp [add_comm]
  set L : ℝ := (L0 - (∑ m, πw m) / (V.σ j - 1)) / πw n with hL
  have hU : L ≤ crraUtility (V.σ j)
      (cN (frame V fun j => crraUtility (V.σ j))
        (nums (mix V ε h0 h1) (hold ψ M) z).1
        (nums (mix V ε h0 h1) (hold ψ M) z).2 j b n) := by
    rw [hL, div_le_iff₀ (hπ n)]
    have hπw : πw n = (frame V fun j => crraUtility (V.σ j)).π j n := rfl
    linarith [hlowU, hbest, hupU]
  have hcn : 0 < cN (frame V fun j => crraUtility (V.σ j))
      (nums (mix V ε h0 h1) (hold ψ M) z).1
      (nums (mix V ε h0 h1) (hold ψ M) z).2 j b n := hb.2.1 n
  have hR : cN (frame V fun j => crraUtility (V.σ j))
        (nums (mix V ε h0 h1) (hold ψ M) z).1
        (nums (mix V ε h0 h1) (hold ψ M) z).2 j b n ^ (1 - V.σ j)
      ≤ 1 + (1 - V.σ j) * L := by
    unfold crraUtility at hU
    rw [le_div_iff_of_neg (by linarith : (1 : ℝ) - V.σ j < 0)] at hU
    have hU2 := hU
    rw [mul_comm L] at hU2
    show cN (frame V fun j x => (x ^ (1 - V.σ j) - 1) / (1 - V.σ j))
          (nums (mix V ε h0 h1) (hold ψ M) z).1
          (nums (mix V ε h0 h1) (hold ψ M) z).2 j b n
        ^ (1 - V.σ j) ≤ 1 + (1 - V.σ j) * L
    linarith [hU2]
  have hmax : ((max (1 + (1 - V.σ j) * L + 1) 1)
      ^ (1 / (1 - V.σ j))) ^ (1 - V.σ j)
      = max (1 + (1 - V.σ j) * L + 1) 1 := by
    rw [one_div, Real.rpow_inv_rpow
      (le_trans zero_le_one (le_max_right _ _))
      (sub_ne_zero.mpr (Ne.symm (h.σ_ne_one j)))]
  have hlt : cN (frame V fun j => crraUtility (V.σ j))
        (nums (mix V ε h0 h1) (hold ψ M) z).1
        (nums (mix V ε h0 h1) (hold ψ M) z).2 j b n ^ (1 - V.σ j)
      < ((max (1 + (1 - V.σ j) * L + 1) 1)
        ^ (1 / (1 - V.σ j))) ^ (1 - V.σ j) := by
    rw [hmax]
    exact lt_of_le_of_lt hR (lt_of_lt_of_le (by linarith)
      (le_max_left _ _))
  exact le_of_lt ((Real.rpow_lt_rpow_iff_of_neg hcn
    (Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) _)
    (by linarith : (1 : ℝ) - V.σ j < 0)).mp hlt)

/-- **A vote equilibrium on the tree under the reading, at mixed
curvature, when a household may not work (PROVED).** Capital is
read in the band. That the band is never left is the separate
input `RangeIn`. The all-working equilibria of the mixed
economies converge along a diagonal; positive consumption in
the limit is `mix_floor_mixed` on both sides of log, best plans
pass by continuity of utility at positive consumption
(`crra_cont`), slopes pass by hand, and the ballots close by
`voteEq_of_slopesA`. No patience condition is spent on the
finite tree. -/
theorem held_mixed_able [Nonempty I] {V : VTree Nd I κ J} {lbar M ch : ℝ}
    {ψ : Nd → ℝ} (h : VHypTA V lbar M ch ψ) :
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
    exact held_exists_workers_mixed h1 h2 hmm hm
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
        ((crra_cont.continuousAt
          (Ioi_mem_nhds (hpos n))).tendsto.comp (hcn j p p0 hp n))
  -- plans stay best, positive consumption by the uniform floor
  have hpos : ∀ j n, 0 < cN T (nums V (hold ψ M) z).1
      (nums V (hold ψ M) z).2 j (a j) n := fun j n => by
    obtain ⟨c, hc0, hc⟩ := mix_floor_mixed h hmm hm j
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
    by_cases hk : V.tr.par k = some n
    · simp only [show ∀ ε (h0 : 0 < ε) (h1 : ε ≤ 1 / 2),
          (mix V ε h0 h1).tr = V.tr from fun _ _ _ => rfl,
        ite_eq_left hk]
      exact ((hmu j k).mul (hmi k j)).div_const _
    · simp only [show ∀ ε (h0 : 0 < ε) (h1 : ε ≤ 1 / 2),
          (mix V ε h0 h1).tr = V.tr from fun _ _ _ => rfl,
        ite_eq_right hk]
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


/-- **Votes on the event tree at mixed curvature, a household
may not work (PROVED, range as input).** A held equilibrium from
`held_mixed_able`, read plain by `voteEq_hold_iff` once
`RangeIn` says capital stays in the band. -/
theorem vote_equilibrium_on_tree_mixed_able [Nonempty I]
    {V : VTree Nd I κ J} {lbar M ch : ℝ} {ψ : Nd → ℝ}
    (h : VHypTA V lbar M ch ψ) (hrange : RangeIn V ψ M) :
    ∃ z a, VoteEq V plain z a ∧ Slopes V plain z a ∧
      ∀ n, Inner V n → ψ n ≤ z n 0 ∧ z n 0 ≤ M := by
  obtain ⟨-, z, a, -, hv, hs⟩ := held_mixed_able h
  have hr := hrange z a hv
  exact ⟨z, a, (voteEq_hold_iff hr).1.mp hv,
    (voteEq_hold_iff hr).2.mp hs, hr⟩

/-- **Bounds at a node at mixed curvature.** `NodeBoundsA` with
the consumption floor stated only where it is proved: a working
household below log. Above log and for a non-worker the floor
inside the bounds is not recorded; positive consumption in the
equilibrium is `mix_floor_mixed`, and in the limit with no last
date it is the per-node floor of the diagonal. That is PARTIAL
in this named respect, as in `BandsA_able`. -/
structure NodeBoundsM (V : VTree Nd I κ J) (lbar m0 M c ch : ℝ)
    (z : Plan Nd) (a : I → Nd → ℝ) (n : Nd) : Prop where
  capital : m0 ≤ kN V plain z n ∧ kN V plain z n ≤ M
  capacity : c ≤ cap V z n ∧ cap V z n ≤ ch
  returns : 0 ≤ (nums V plain z).1 n ∧ (nums V plain z).1 n ≤ RbV V m0 M
  income : ∀ j, V.lq * yLow V.toVData lbar m0 c j ≤ (nums V plain z).2 j n ∧
    (nums V plain z).2 j n ≤ YbV V M
  consumption : ∀ j, (0 < V.ℓ j → V.σ j < 1 →
      cLowA (V.σ j) (V.P.β j ^ V.tr.rank n * V.pr n) (KbA V lbar m0 c M j)
        ≤ CompleteLoopVoteTreeChain.cons V z a j n) ∧ CompleteLoopVoteTreeChain.cons V z a j n ≤ gTop V.toVData M
  claims : ∀ j, 0 ≤ a j n ∧ a j n ≤ gTop V.toVData M

/-- **Every vote equilibrium in the band has these bounds at
mixed curvature (PROVED).** The proof of `node_boundsA`, with
the consumption floor read only for a working household below
log, where `cons_floor_worker` pays it. -/
theorem node_boundsM {V : VTree Nd I κ J} {lbar m0 M c ch : ℝ}
    {ψ : Nd → ℝ} (h : VHypTA V lbar M ch ψ) (hm : 0 < m0) (hmK : m0 ≤ V.P.K0)
    (hψ : ∀ n, m0 ≤ ψ n) (hc : 0 < c) (hcT : c ≤ capTot V.P) (hcl : ∀ n, c ≤ V.cl n)
    (hβ1 : ∀ j, V.P.β j < 1)
    (hsum : ∀ n, (∃ k, V.tr.par k = some n) →
      ∑ k ∈ univ.filter (fun k => V.tr.par k = some n), V.pr k = V.pr n)
    (hroot : ∑ n ∈ univ.filter (fun n => V.tr.par n = none), V.pr n ≤ 1) {z : Plan Nd}
    {a : I → Nd → ℝ} (hv : VoteEq V plain z a)
    (hr : ∀ n, CompleteLoopVoteTree.Inner V n → ψ n ≤ z n 0 ∧ z n 0 ≤ M) (n : Nd) :
    NodeBoundsM V lbar m0 M c ch z a n := by
  obtain ⟨MM, hz⟩ := in_boxA h ((voteEq_hold_iff hr).1.mpr hv)
  have ek := kN_plain (V := V) hr
  have es := spN_plain (V := V) hr
  have hk : ∀ n, m0 ≤ kFl V ψ n := fun n => by
    unfold kFl
    rcases V.tr.par n with _ | i
    · exact hmK
    · exact hψ i
  have hcf : ∀ n, c ≤ cFl V n := fun n => by
    unfold cFl
    rcases V.tr.par n with _ | i
    · exact hcT
    · exact hcl i
  have hn := nums_plain hr
  have hw0 : 0 < V.prod.ω - (1 - V.tlo) * lbar := sub_pos.mpr h.wage_ok
  have hY0 := h.mreg.Y_pos hc hm
  have hylow : ∀ j, 0 ≤ V.lq * yLow V.toVData lbar m0 c j := fun j =>
    mul_nonneg V.keep.lq_pos.le (mul_nonneg (h.ℓ_nonneg j) (mul_pos hw0 hY0).le)
  have hinc : ∀ j n, V.lq * yLow V.toVData lbar m0 c j ≤ (nums V plain z).2 j n := fun j n => by
    have h1 := (split_posA h hz n).2.1
    have h2 : V.prod.Y c m0 ≤ yN V (hold ψ M) z n :=
      h.mreg.Y_mono hc ((hcf n).trans (cap_memA h hz n).1) hm ((hk n).trans (kN_memA h z n).1)
    rw [← hn]
    show V.lq * (V.ℓ j * _) ≤ V.lab j n * _
    rw [← mul_assoc]
    exact mul_le_mul (V.keep.lab_low j n) (mul_le_mul h1 h2 hY0.le (split_posA h hz n).2.2.2.le)
      (mul_pos hw0 hY0).le (lab_nonnegA h j n)
  have hnum : ∀ n, (0 ≤ (nums V plain z).1 n ∧ (nums V plain z).1 n ≤ RbV V m0 M) ∧
      ∑ j, (nums V plain z).2 j n ≤ YbV V M := fun n => by
    have h1 := nums_memA (ybar := 0) h hm hk (fun j n => mul_nonneg (lab_nonnegA h j n) (mul_nonneg hw0.le
      (h.mreg.Y_pos (cFl_posA h n) (kFl_posA h n)).le)) hz
    rw [hn] at h1
    exact ⟨h1.1 n, h1.2.2 n⟩
  have hK := kN_memA h z n
  rw [ek] at hK
  have hK0 : 0 < kN V plain z n := by rw [← ek]; exact kN_posA h z n
  have hclaim : ∀ j n, 0 ≤ a j n := fun j n => ((hv.best j).1 n).1
  have hcons : ∀ j n, 0 < CompleteLoopVoteTreeChain.cons V z a j n := fun j n => (hv.best j).2.1 n
  -- all consumption and all claims carried out are at most the goods
  -- there, at every node: the cap `cons_floor_worker` spends
  have hgoods : ∀ n, ∑ j, CompleteLoopVoteTreeChain.cons V z a j n + ∑ j, a j n ≤ gTop V.toVData M := fun n => by
    have hK := kN_memA h z n
    rw [ek] at hK
    have hK0 : 0 < kN V plain z n := by rw [← ek]; exact kN_posA h z n
    have h1 := CompleteLoopVoteTreeChain.goods_cons h.x0_sum h.ℓ_sum h.mreg hv n hK0 (cap_posA h hz n)
    have h2 := spN_boundsA h hz n (hz n).2.2.2
    rw [es] at h2
    have hY : 0 < yN V plain z n := h.mreg.Y_pos (cap_posA h hz n) hK0
    have h3 := mul_nonneg (h.lam_nonneg n) hY.le
    have h4 := mul_nonneg h.mreg.uc_pos.le (lt_min (h.mreg.D_pos hK0) (cap_posA h hz n)).le
    have h5 := mul_nonneg (show 0 ≤ 1 - V.prod.α - V.prod.γ - V.prod.ω by linarith [h.mreg.shares]) hY.le
    have h6 : yN V plain z n ≤ V.prod.top M :=
      (h.mreg.Y_le_top (cap_posA h hz n) hK0).trans (h.mreg.top_mono hK0 hK.2)
    have h7 := mul_le_mul_of_nonneg_left hK.2 (sub_nonneg.mpr h.reg.δ_le_one)
    have h8 : 0 ≤ iN V plain z n := h2.1
    rw [← hv.clear n]
    unfold gTop
    linarith
  have hScons : ∀ n, 0 ≤ ∑ j, CompleteLoopVoteTreeChain.cons V z a j n :=
    fun n => sum_nonneg fun i _ => (hcons i n).le
  have hSclaim : ∀ n, 0 ≤ ∑ j, a j n :=
    fun n => sum_nonneg fun i _ => hclaim i n
  have hcapCons : ∀ j n, CompleteLoopVoteTreeChain.cons V z a j n ≤ gTop V.toVData M := fun j n =>
    le_trans (single_le_sum (f := fun j => CompleteLoopVoteTreeChain.cons V z a j n)
      (fun i _ => (hcons i n).le) (mem_univ j))
      (by linarith [hgoods n, hSclaim n])
  have hcapClaim : ∀ j n, a j n ≤ gTop V.toVData M := fun j n =>
    le_trans (single_le_sum (f := fun j => a j n)
      (fun i _ => hclaim i n) (mem_univ j))
      (by linarith [hgoods n, hScons n])
  refine ⟨⟨(hk n).trans hK.1, hK.2⟩, ⟨(hcf n).trans (cap_memA h hz n).1, (cap_memA h hz n).2⟩,
    (hnum n).1, fun j => ⟨hinc j n, ?_⟩,
    fun j => ⟨fun hℓ hσj => cons_floor_worker h hv hm hc j hℓ hσj (hβ1 j)
      (hinc j) (fun n => (hnum n).1.1) (fun n => hcapCons j n) hsum hroot n,
      hcapCons j n⟩,
    fun j => ⟨hclaim j n, hcapClaim j n⟩⟩
  · exact (single_le_sum (f := fun j => (nums V plain z).2 j n)
      (fun i _ => (hylow i).trans (hinc i n)) (mem_univ j)).trans (hnum n).2


/-- **Constants that serve every nonempty finite tree at mixed
curvature, a household may not work.** `BandsA_able` with
curvatures on both sides of one and `NodeBoundsM` in place of
`NodeBoundsA`. Ability is carried by `VoteBaseA.able`; the
income floor `yLow` is positive only where `0 < D.ℓ j`. The
empty tree is excluded by `[Nonempty Nd]`, named here; the
consumption floor inside `NodeBoundsM` remains worker and
below-log conditional, so this is PARTIAL in those two named
respects. No patience condition is needed on a finite tree.
Proved by `bands_sigM` and `bandsM_of_voteBaseA`. -/
def BandsM (D : VData I κ J) (lbar : ℝ) (k : ℕ)
    (m0 M c cT ch : ℝ) : Prop :=
  VoteBaseA D lbar ∧
    (∀ j, 0 < D.σ j ∧ D.σ j ≠ 1) ∧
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
        ∀ n, NodeBoundsM V lbar m0 M c ch z a n

/-- **One band for all mixed curvatures, a household may not
work (PROVED).** The band found once from `VoteBaseA` serves
every economy that differs from `D` only in curvatures
`0 < s j`, `s j ≠ 1`, at most `D.σ j`, on every nonempty finite
tree at the `Bands` universe. Composed from `bands_sigA_hyp`,
`ballot_range_fromA`, `held_mixed_able` through
`vote_equilibrium_on_tree_mixed_able`, and `node_boundsM`, none
of which asks everybody to work or every curvature below one. -/
theorem bands_sigM [Nonempty I] {D : VData I κ J} {lbar : ℝ}
    (b : VoteBaseA D lbar) (k : ℕ) :
    ∃ m0 M c cT ch, ∀ s : I → ℝ, (∀ j, 0 < s j ∧ s j ≠ 1 ∧ s j ≤ D.σ j) →
      BandsM.{u} (sigD D s) lbar k m0 M c cT ch := by
  obtain ⟨m0, M, c, cT, ch, q, m, hm, hmK, hKM, hc, hccT, hq0, hq1, hmpos,
    hm0eq, hmK0, hcTeq, hqcap, hsig⟩ := bands_sigA_hyp.{u} b k
  refine ⟨m0, M, c, cT, ch, fun s hs => ?_⟩
  obtain ⟨e_m, -, hypV⟩ := hsig s hs
  have hbS : VoteBaseA (sigD D s) lbar :=
    voteBaseA_sig b (fun j => ⟨(hs j).1, (hs j).2.1⟩)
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
    refine ⟨h, vote_equilibrium_on_tree_mixed_able h hrange,
      fun z a hv hr n => ?_⟩
    exact node_boundsM h hm hmK (fun _ => le_rfl) hc
      (hccT.trans (by show cT ≤ capTot D.P; rw [hcTeq]; exact hqcap))
      (fun n => by show c ≤ V.cl n; rw [hcl]; exact hccT)
      hbV.β_lt_one t.pr_sum hroot hv hr n


/-- **The band at mixed curvature at the economy's own
curvatures, a household may not work (PROVED)**, composed from
`bands_sigM` at `s = D.σ`: from `VoteBaseA` alone, constants
serve every nonempty finite tree at the `Bands` universe, with
a vote equilibrium, slopes, capital in the band and
`NodeBoundsM` at every node. -/
theorem bandsM_of_voteBaseA [Nonempty I] {D : VData I κ J}
    {lbar : ℝ} (b : VoteBaseA D lbar) (k : ℕ) :
    ∃ m0 M c cT ch, BandsM.{u} D lbar k m0 M c cT ch := by
  obtain ⟨m0, M, c, cT, ch, h⟩ := bands_sigM b k
  exact ⟨m0, M, c, cT, ch,
    h D.σ (fun j => ⟨b.σ_pos j, b.σ_ne_one j, le_rfl⟩)⟩


section ForeverMixed

variable {S : Type u} [Fintype S] [DecidableEq S] [Nonempty S]
  {W : VInf S I κ J} {lbar m0 M c cT ch : ℝ} {k : ℕ}

omit [DecidableEq S] [Nonempty S] in
/-- **A safe plan for every household at mixed curvature
(PROVED).** `CompleteLoopVoteTreeCut.safe_plan` with
`VoteBaseA` in place of `VoteBase`: with some labour it carries
nothing and consumes at least its least income `yl`; without
labour it starts with some claims, carries the part `q` of them
with `q` close enough to `1 - δ` that patience pays, and
consumes a part of the rest. The discounted weights
`π n * low n ^ (1 - σ j)` add up exactly under
`PatientOrWork`. -/
theorem safe_plan_mixed (hb : VoteBaseA W.toVData lbar) (h : InfOK W lbar k) (c : ℝ) {j : I} {yl : ℝ}
    (hyl : 0 < W.ℓ j → 0 < yl) (hyl0 : 0 ≤ yl)
    (hj : 0 < W.ℓ j ∨ W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1) :
    ∃ (pl low : IHist S → ℝ) (Q : ℝ), Limits (houseA W c) j pl ∧ (∀ n, 0 < low n) ∧
      (∀ n r y, 1 - W.P.δ ≤ r → yl ≤ y → low n ≤ r * ain (houseA W c) j pl n + y - pl n) ∧
      Tendsto (fun N => dsum N fun n => (houseA W c).π j n * low n ^ (1 - W.σ j)) atTop (𝓝 Q) := by
  have hβ0 := hb.reg.β_pos j
  have hd : 0 < 1 - W.P.δ := by linarith [hb.δ_lt_one]
  have hF0 : 0 ≤ W.x0 j * W.P.K0 := mul_nonneg (hb.x0_nonneg j) hb.reg.K0_pos.le
  by_cases hl : 0 < W.ℓ j
  · have hx : ∀ n, 0 ≤ ain (houseA W c) j (fun _ => (0 : ℝ)) n := fun n => by
      unfold ain
      rcases (houseA W c).tr.par n with _ | m
      · exact hF0
      · exact le_rfl
    obtain ⟨Q, hQ⟩ := disc_sum (chance_of h) hβ0 (hb.β_lt_one j)
    refine ⟨fun _ => 0, fun _ => yl, yl ^ (1 - W.σ j) * Q,
      fun n => ⟨le_rfl, fun _ => mul_nonneg hd.le (hx n)⟩, fun _ => hyl hl, fun n r y hr hy => ?_, ?_⟩
    · linarith [mul_nonneg (hd.le.trans hr) (hx n)]
    · refine (hQ.const_mul _).congr fun N => ?_
      rw [← dsum_cmul]
      exact dsum_congr fun n _ => mul_comm _ _
  · have hx0 : 0 < W.x0 j * W.P.K0 := mul_pos ((hb.able j).resolve_left hl) hb.reg.K0_pos
    obtain ⟨q, ⟨hq0, hq1⟩, hqb⟩ : ∃ q, (0 < q ∧ q < 1 - W.P.δ) ∧
        W.P.β j * q ^ (1 - W.σ j) < 1 := by
      have h1 : Tendsto (fun q : ℝ => W.P.β j * q ^ (1 - W.σ j)) (𝓝[<] (1 - W.P.δ))
          (𝓝 (W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j))) :=
        ((Real.continuousAt_rpow_const _ _ (Or.inl hd.ne')).tendsto.mono_left
          nhdsWithin_le_nhds).const_mul _
      have h2 : ∀ᶠ q : ℝ in 𝓝[<] (1 - W.P.δ), q < 1 - W.P.δ := self_mem_nhdsWithin
      exact ((((eventually_gt_nhds hd).filter_mono nhdsWithin_le_nhds).and h2).and
        (h1.eventually_lt_const (hj.resolve_left hl))).exists
    set F := W.x0 j * W.P.K0 with hF
    set s := 1 - W.P.δ - q with hs
    have hs0 : 0 < s := by rw [hs]; linarith
    have hx : ∀ n, 0 < q ^ (itree S).rank n * F := fun n => mul_pos (pow_pos hq0 _) hx0
    have hain : ∀ n, ain (houseA W c) j (fun n => q * (q ^ (itree S).rank n * F)) n
        = q ^ (itree S).rank n * F := fun n => by
      unfold ain
      rw [show (houseA W c).tr = itree S from rfl]
      rcases hp : (itree S).par n with _ | m
      · rw [(itree S).rank_root n hp, pow_zero, one_mul]; rfl
      · rw [(itree S).rank_par n m hp, pow_succ]; ring
    obtain ⟨Q, hQ⟩ := disc_sum (chance_of h) (mul_pos hβ0 (Real.rpow_pos_of_pos hq0 _)) hqb
    refine ⟨fun n => q * (q ^ (itree S).rank n * F), fun n => s * (q ^ (itree S).rank n * F),
      (s * F) ^ (1 - W.σ j) * Q, fun n => ⟨(mul_pos hq0 (hx n)).le, fun _ => ?_⟩,
      fun n => mul_pos hs0 (hx n), fun n r y hr hy => ?_, ?_⟩
    · rw [hain]; exact mul_le_mul_of_nonneg_right hq1.le (hx n).le
    · rw [hain]
      have h1 := mul_le_mul_of_nonneg_right hr (hx n).le
      have h2 : s * (q ^ (itree S).rank n * F) = (1 - W.P.δ) * (q ^ (itree S).rank n * F)
          - q * (q ^ (itree S).rank n * F) := by rw [hs]; ring
      linarith
    · refine (hQ.const_mul _).congr fun N => ?_
      rw [← dsum_cmul]
      refine dsum_congr fun n _ => ?_
      show _ = W.P.β j ^ (itree S).rank n * W.pr n
        * (s * (q ^ (itree S).rank n * F)) ^ (1 - W.σ j)
      have e1 : (q ^ (itree S).rank n) ^ (1 - W.σ j) = (q ^ (1 - W.σ j)) ^ (itree S).rank n := by
        rw [← Real.rpow_natCast q, ← Real.rpow_natCast (q ^ (1 - W.σ j)), ← Real.rpow_mul hq0.le,
          ← Real.rpow_mul hq0.le, mul_comm]
      rw [show s * (q ^ (itree S).rank n * F) = (s * F) * q ^ (itree S).rank n by ring,
        Real.mul_rpow (mul_pos hs0 hx0).le (pow_pos hq0 _).le, e1, mul_pow]
      ring


/-- **Returns are at least what is left after depreciation
(PROVED)**, at mixed curvature: `return_ge` with `VHypTA` and
the `A` lemmas. This is what the safe rival is paid by on a
cut. -/
theorem return_ge_mixed {Nd' : Type*} [Fintype Nd'] [DecidableEq Nd']
    {V : VTree Nd' I κ J} {ψ : Nd' → ℝ}
    (h : VHypTA V lbar M ch ψ) {z : Plan Nd'} {a : I → Nd' → ℝ}
    (hv : VoteEq V plain z a)
    (hr : ∀ n, Inner V n → ψ n ≤ z n 0 ∧ z n 0 ≤ M) (n : Nd') :
    1 - V.P.δ ≤ (nums V plain z).1 n := by
  obtain ⟨MM, hz⟩ := in_boxA h ((voteEq_hold_iff hr).1.mpr hv)
  rw [← nums_plain (V := V) hr]
  have hK := kN_posA h z n
  show _ ≤ capI V (hold ψ M) z n / kN V (hold ψ M) z n
  rw [le_div_iff₀ hK]
  have h2 := pay_posA h hz n (hz n).2.2.2
  unfold capI iN
  linarith

/-- **The consumption floor at one node below log (PROVED).**
`best_floor_of_safe` with the rival's floor asked only at the
one node `n0`, and nonnegative consumption elsewhere: the
first-order sum spends the rival's consumption at `n0` alone.
This is what survives the diagonal with no last date, where a
floor uniform over a whole cut dies as the cut grows. -/
theorem best_floor_at_node {Nd' I' : Type*} [Fintype Nd']
    {E : TreeEcon Nd' I'} {σ : ℝ} {r : Nd' → ℝ} {y : I' → Nd' → ℝ}
    {j : I'} {a b : Nd' → ℝ} {β low cap : ℝ}
    (hσ0 : 0 < σ) (hσ : σ < 1)
    (hπ : ∀ n, 0 < E.π j n) (hβ : β < 1)
    (hsum : ∑ n, E.π j n ≤ 1 / (1 - β))
    (hBest : BestN E σ r y j a) (hb : Limits E j b)
    (n0 : Nd') (hlow0 : 0 < low) (hlow : low ≤ cN E r y j b n0)
    (hbnn : ∀ n, 0 ≤ cN E r y j b n)
    (hcap0 : 0 < cap) (hcap : ∀ n, cN E r y j a n ≤ cap) :
    cLowA σ (E.π j n0) (cap ^ (1 - σ) / (2 ^ σ * (1 - β) * low))
      ≤ cN E r y j a n0 := by
  have hca : ∀ n, 0 < cN E r y j a n := hBest.2.1
  have hfo := first_order hσ0 hσ.ne hπ hBest hb
  have hdir : ∀ n, dir E r j a b n = cN E r y j b n - cN E r y j a n :=
    fun n => by unfold dir cN; ring
  have h1 : (∑ n, E.π j n * (cN E r y j a n ^ (-σ) * cN E r y j b n))
      ≤ ∑ n, E.π j n * (cN E r y j a n ^ (-σ) * cN E r y j a n) := by
    have h2 : (∑ n, E.π j n * (cN E r y j a n ^ (-σ) * dir E r j a b n))
        = (∑ n, E.π j n * (cN E r y j a n ^ (-σ) * cN E r y j b n))
          - ∑ n, E.π j n * (cN E r y j a n ^ (-σ) * cN E r y j a n) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun n _ => by rw [hdir n]; ring
    linarith [hfo, h2.le]
  have h2 : (∑ n, E.π j n * (cN E r y j a n ^ (-σ) * cN E r y j a n))
      = ∑ n, E.π j n * cN E r y j a n ^ (1 - σ) :=
    Finset.sum_congr rfl fun n _ => by
      have hpow : cN E r y j a n ^ (1 - σ)
          = cN E r y j a n ^ (-σ) * cN E r y j a n := by
        rw [show (1 : ℝ) - σ = -σ + 1 by ring,
          Real.rpow_add_one (hca n).ne']
      rw [hpow]
  have h3 : (∑ n, E.π j n * cN E r y j a n ^ (1 - σ))
      ≤ cap ^ (1 - σ) / (1 - β) := by
    have h4 : (∑ n, E.π j n * cN E r y j a n ^ (1 - σ))
        ≤ (∑ n, E.π j n) * cap ^ (1 - σ) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hca n).le (hcap n) (by linarith)) (hπ n).le
    have h5 : (∑ n, E.π j n) * cap ^ (1 - σ)
        ≤ (1 / (1 - β)) * cap ^ (1 - σ) :=
      mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hcap0.le _)
    have h6 : (1 / (1 - β)) * cap ^ (1 - σ) = cap ^ (1 - σ) / (1 - β) := by
      field_simp
    linarith [h4, h5, h6.le]
  have hsingle : E.π j n0 * (cN E r y j a n0 ^ (-σ) * cN E r y j b n0)
      ≤ ∑ n, E.π j n * (cN E r y j a n ^ (-σ) * cN E r y j b n) :=
    Finset.single_le_sum (f := fun n => E.π j n
        * (cN E r y j a n ^ (-σ) * cN E r y j b n))
      (fun n _ => mul_nonneg (hπ n).le (mul_nonneg
        (Real.rpow_nonneg (hca n).le _) (hbnn n)))
      (Finset.mem_univ n0)
  have hlowterm : E.π j n0 * low * cN E r y j a n0 ^ (-σ)
      ≤ E.π j n0 * (cN E r y j a n0 ^ (-σ) * cN E r y j b n0) := by
    have h7 : low * cN E r y j a n0 ^ (-σ)
        ≤ cN E r y j a n0 ^ (-σ) * cN E r y j b n0 := by
      rw [mul_comm low]
      exact mul_le_mul_of_nonneg_left hlow
        (Real.rpow_nonneg (hca n0).le _)
    calc E.π j n0 * low * cN E r y j a n0 ^ (-σ)
        = E.π j n0 * (low * cN E r y j a n0 ^ (-σ)) := by ring
      _ ≤ E.π j n0 * (cN E r y j a n0 ^ (-σ) * cN E r y j b n0) :=
          mul_le_mul_of_nonneg_left h7 (hπ n0).le
  have hkey : E.π j n0 * low * cN E r y j a n0 ^ (-σ)
      ≤ cap ^ (1 - σ) / (1 - β) := by
    linarith [hlowterm, hsingle, h1, h2.le, h3]
  -- solve for consumption
  set x : ℝ := cN E r y j a n0 with hx
  have hx0 : 0 < x := hca n0
  have hK : (0 : ℝ) < cap ^ (1 - σ) / (2 ^ σ * (1 - β) * low) :=
    div_pos (Real.rpow_pos_of_pos hcap0 _)
      (mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos σ) (sub_pos.mpr hβ))
        hlow0)
  have hkey2 : E.π j n0 * ((1 - β) * low) ≤ x ^ σ * cap ^ (1 - σ) := by
    have h8 := mul_le_mul_of_nonneg_right hkey
      (mul_nonneg (sub_nonneg.mpr hβ.le) (Real.rpow_nonneg hx0.le σ))
    have hpow : x ^ (-σ) * x ^ σ = 1 := by
      rw [← Real.rpow_add hx0, show -σ + σ = (0 : ℝ) by ring, Real.rpow_zero]
    have he1 : E.π j n0 * low * x ^ (-σ) * ((1 - β) * x ^ σ)
        = E.π j n0 * ((1 - β) * low) := by
      have : E.π j n0 * low * x ^ (-σ) * ((1 - β) * x ^ σ)
          = (E.π j n0 * ((1 - β) * low)) * (x ^ (-σ) * x ^ σ) := by ring
      rw [this, hpow, mul_one]
    have he2 : cap ^ (1 - σ) / (1 - β) * ((1 - β) * x ^ σ)
        = x ^ σ * cap ^ (1 - σ) := by
      field_simp
    rw [he1, he2] at h8
    exact h8
  have hkey3 : E.π j n0 / (2 ^ σ * (cap ^ (1 - σ) / (2 ^ σ * (1 - β) * low)))
      ≤ x ^ σ := by
    rw [div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos two_pos σ) hK)]
    have he : x ^ σ * (2 ^ σ * (cap ^ (1 - σ) / (2 ^ σ * (1 - β) * low)))
        = (x ^ σ * cap ^ (1 - σ)) / ((1 - β) * low) := by
      field_simp
    rw [he, le_div_iff₀ (mul_pos (sub_pos.mpr hβ) hlow0)]
    linarith [hkey2]
  unfold cLowA
  have h9 := Real.rpow_le_rpow
    (div_nonneg (hπ n0).le (mul_pos (Real.rpow_pos_of_pos two_pos σ) hK).le)
    hkey3 (by positivity : (0 : ℝ) ≤ 1 / σ)
  rwa [← Real.rpow_mul hx0.le, mul_one_div_cancel hσ0.ne', Real.rpow_one] at h9

omit [DecidableEq S] [Nonempty S] in
/-- **Best plans pass to the limit below log, a household may
not work (PROVED).** `bestA_of_limit` with everybody working
removed: the stopped rival is mixed with a small weight `θ` of
the safe plan `pl`, whose consumption is at least `low > 0` on
every cut, so the rival is admissible where the stopped rival
alone eats nothing. The mix loses at most `ε / 2` by the chord
bound `crra_chord`, the utility floor below log and the goods
cap; the rest is the two-sided tail bound of
`bestA_of_limit`. -/
theorem best_below_of_limit_mixed (h : InfOK W lbar k)
    (hb : VoteBaseA W.toVData lbar)
    {zT : ∀ T, Plan (Hist S T)} {aT : ∀ T, I → Hist S T → ℝ} {φ : ℕ → ℕ}
    {z : Plan (IHist S)} {a : I → IHist S → ℝ} (hφ : StrictMono φ)
    (hT : ∀ T, VHypTA (W.cut T cT) lbar M ch (fun _ => m0) ∧ VoteEq (W.cut T cT) plain (zT T) (aT T) ∧ Slopes (W.cut T cT) plain (zT T) (aT T) ∧
      ∀ n, NodeBoundsM (W.cut T cT) lbar m0 M c ch (zT T) (aT T) n)
    (hrTend : ∀ n, Tendsto (fun q => ext (φ q) (nums (W.cut (φ q) cT) plain (zT (φ q))).1 n) atTop (𝓝 (W.r cT z n)))
    (hyTend : ∀ j n, Tendsto (fun q => ext (φ q) ((nums (W.cut (φ q) cT) plain (zT (φ q))).2 j) n) atTop (𝓝 (W.y cT z j n)))
    (ha : ∀ j n, Tendsto (fun q => ext (φ q) (aT (φ q) j) n) atTop (𝓝 (a j n)))
    (hpos : ∀ j n, 0 < cN (houseA W cT) (W.r cT z) (W.y cT z) j (a j) n)
    {pl low : I → IHist S → ℝ}
    (hpl : ∀ j, Limits (houseA W cT) j (pl j))
    (hl0 : ∀ j n, 0 < low j n)
    (hlowcut : ∀ j T n, low j (emb T n) ≤
      cN (frame (W.cut T cT) fun j => crraUtility ((W.cut T cT).σ j))
        (nums (W.cut T cT) plain (zT T)).1
        (nums (W.cut T cT) plain (zT T)).2 j (fun m => pl j (emb T m)) n)
    (hyl0 : ∀ j, 0 ≤ W.lq * yLow W.toVData lbar m0 c j) :
    ∀ j, W.σ j < 1 → ∀ b, Limits (houseA W cT) j b → (∀ n, 0 < cN (houseA W cT) (W.r cT z) (W.y cT z) j b n) → ∀ ε > 0, ∀ᶠ N in atTop, valN (atNum (houseA W cT) (W.r cT z) (W.y cT z)) 0 j b N
        ≤ valN (atNum (houseA W cT) (W.r cT z) (W.y cT z)) 0 j (a j) N + ε := by
  classical
  intro j hσj b hbl hbpos ε hε; set σ := W.σ j with hσdef; set β := W.P.β j with hβdef; set π : IHist S → ℝ := fun n => β ^ n.1 * W.pr n with hπdef
  set C := |crraUtility σ (gTop W.toVData M)| + 1 / (1 - σ) with hCdef; have hσ0 : 0 < σ := hb.σ_pos j; have hσ1 : σ < 1 := hσj; have hβ0 : 0 < β := hb.reg.β_pos j
  have hβ1 : β < 1 := hb.β_lt_one j; have hπpos : ∀ n, 0 < π n := fun n => mul_pos (pow_pos hβ0 _) (h.pr_pos n); have hF : 0 ≤ (houseA W cT).F0 j := mul_nonneg (hb.x0_nonneg j) hb.reg.K0_pos.le
  set C2 : ℝ := |crraUtility σ (gTop W.toVData M)| / (1 - β)
    + 1 / ((1 - β) * (1 - σ)) with hC2def
  have hC2 : 0 ≤ C2 := add_nonneg
    (div_nonneg (abs_nonneg _) (by linarith))
    (by positivity)
  set θ : ℝ := min (1 / 2) (ε / (4 * (C2 + 1))) with hθdef
  have hθ0 : 0 < θ := lt_min (by norm_num)
    (div_pos hε (by positivity))
  have hθ1 : θ ≤ 1 / 2 := min_le_left _ _
  have hθerr : 2 * θ * C2 ≤ ε / 2 := by
    have h1 : θ ≤ ε / (4 * (C2 + 1)) := min_le_right _ _
    have h2 : θ * (4 * (C2 + 1)) ≤ ε :=
      (le_div_iff₀ (by positivity : (0:ℝ) < 4 * (C2 + 1))).mp h1
    nlinarith [hC2, hθ0.le]
  have hainTend : ∀ n, Tendsto (fun q => ain (houseA W cT) j (ext (φ q) (aT (φ q) j)) n)
      atTop (𝓝 (ain (houseA W cT) j (a j) n)) := fun n => by
    simp only [ain_eq (E := houseA W cT) rfl]
    rcases ipar n with _ | p
    · exact tendsto_const_nhds
    · exact ha j p
  have hval : ∀ (p : IHist S → ℝ), (∀ n, 0 < cN (houseA W cT) (W.r cT z) (W.y cT z) j p n) → ∀ N, valN (atNum (houseA W cT) (W.r cT z) (W.y cT z)) 0 j p N = dsum N (fun n => π n * crraUtility σ
            (cN (houseA W cT) (W.r cT z) (W.y cT z) j p n)) := fun p hp N => dsum_congr fun n _ => by
      show π n * uE σ (cN (houseA W cT) (W.r cT z) (W.y cT z) j p n) = _; rw [uE_eq (hp n)]; unfold uAny; rw [ite_eq_right hσ1.ne]
  have key : ∀ Mm, dsum Mm (fun n => π n * crraUtility σ (cN (houseA W cT) (W.r cT z) (W.y cT z) j b n)) ≤ dsum Mm (fun n => π n * crraUtility σ
        (cN (houseA W cT) (W.r cT z) (W.y cT z) j (a j) n))
        + C * β ^ Mm / (1 - β) + ε / 2 := by
    intro Mm; set Fb : ℕ → IHist S → ℝ := fun q n => π n * crraUtility σ (ext (φ q) (nums (W.cut (φ q) cT) plain (zT (φ q))).1 n * ain (houseA W cT) j b n
        + ext (φ q) ((nums (W.cut (φ q) cT) plain (zT (φ q))).2 j) n - b n) with hFb
    set Fa : ℕ → IHist S → ℝ := fun q n => π n * crraUtility σ (ext (φ q) (nums (W.cut (φ q) cT) plain (zT (φ q))).1 n * ain (houseA W cT) j (ext (φ q) (aT (φ q) j)) n
        + ext (φ q) ((nums (W.cut (φ q) cT) plain (zT (φ q))).2 j) n
        - ext (φ q) (aT (φ q) j) n) with hFa
    have hcbTend : ∀ n, Tendsto (fun q => ext (φ q) (nums (W.cut (φ q) cT) plain (zT (φ q))).1 n * ain (houseA W cT) j b n + ext (φ q) ((nums (W.cut (φ q) cT) plain (zT (φ q))).2 j) n - b n)
        atTop (𝓝 (cN (houseA W cT) (W.r cT z) (W.y cT z) j b n)) := fun n => (((hrTend n).mul tendsto_const_nhds).add (hyTend j n)).sub tendsto_const_nhds
    have hcaTend : ∀ n, Tendsto (fun q => ext (φ q) (nums (W.cut (φ q) cT) plain (zT (φ q))).1 n * ain (houseA W cT) j (ext (φ q) (aT (φ q) j)) n
          + ext (φ q) ((nums (W.cut (φ q) cT) plain (zT (φ q))).2 j) n
          - ext (φ q) (aT (φ q) j) n)
        atTop (𝓝 (cN (houseA W cT) (W.r cT z) (W.y cT z) j (a j) n)) := fun n => (((hrTend n).mul (hainTend n)).add (hyTend j n)).sub (ha j n)
    have hheadB : Tendsto (fun q => dsum Mm (Fb q)) atTop (𝓝 (dsum Mm (fun n => π n * crraUtility σ (cN (houseA W cT) (W.r cT z) (W.y cT z) j b n)))) := by
      unfold dsum; refine tendsto_finsetSum _ fun t _ => tendsto_finsetSum _ fun hh _ => ?_
      exact tendsto_const_nhds.mul (((continuousOn_Ici hσ1).continuousAt (Ici_mem_nhds (hbpos ⟨t, hh⟩))).tendsto.comp (hcbTend ⟨t, hh⟩))
    have hheadA : Tendsto (fun q => dsum Mm (Fa q)) atTop (𝓝 (dsum Mm (fun n => π n * crraUtility σ (cN (houseA W cT) (W.r cT z) (W.y cT z) j (a j) n)))) := by
      unfold dsum; refine tendsto_finsetSum _ fun t _ => tendsto_finsetSum _ fun hh _ => ?_
      exact tendsto_const_nhds.mul (((continuousOn_Ici hσ1).continuousAt (Ici_mem_nhds (hpos j ⟨t, hh⟩))).tendsto.comp (hcaTend ⟨t, hh⟩))
    refine le_of_tendsto_of_tendsto hheadB ((hheadA.add (tendsto_const_nhds (x := C * β ^ Mm / (1 - β)))).add (tendsto_const_nhds (x := ε / 2))) ?_
    have hevM : ∀ᶠ q in atTop, Mm < φ q := eventually_atTop.2 ⟨Mm + 1, fun q hq => lt_of_lt_of_le (show Mm < q by omega) (hφ.id_le q)⟩
    have hposHead : ∀ᶠ q in atTop, ∀ n : IHist S, n.1 < Mm → 0 < ext (φ q) (nums (W.cut (φ q) cT) plain (zT (φ q))).1 n * ain (houseA W cT) j b n
          + ext (φ q) ((nums (W.cut (φ q) cT) plain (zT (φ q))).2 j) n - b n := by
      have hev := (eventually_all_finset (Finset.range Mm)).2 fun t ht => (eventually_all_finset Finset.univ).2 fun hh _ => (hcbTend ⟨t, hh⟩).eventually (lt_mem_nhds (hbpos ⟨t, hh⟩))
      filter_upwards [hev] with q hq n hn
      exact hq n.1 (Finset.mem_range.2 hn) n.2 (Finset.mem_univ _)
    filter_upwards [hevM, hposHead] with q hq hqpos
    set T := φ q with hTdef; set bT : Hist S T → ℝ := fun m => stopAt Mm b (emb T m) with hbT
    have hstop : Limits (houseA W cT) j (stopAt Mm b) := stop_limits rfl hF (by show (0 : ℝ) ≤ 1 - W.P.δ; linarith [hb.δ_lt_one]) hbl Mm
    have hainStop : ∀ m : Hist S T, ain (houseA W cT) j (stopAt Mm b) (emb T m) = ain (frame (W.cut T cT) fun j => crraUtility ((W.cut T cT).σ j))
            j bT m := fun m => by
      have e1 := ain_loc W cT j bT m (fun j => uE (W.σ j)) (fun j => crraUtility ((W.cut T cT).σ j)); rw [← e1, ain_eq rfl, ain_eq rfl]; rcases hp : ipar (emb T m) with _ | p
      · rfl
      · have hple : p.1 ≤ T := by
          have hr : m.1.val = p.1 + 1 := by
            simpa [itree, emb] using (itree S).rank_par (emb T m) p hp
          have hmT : m.1.val ≤ T := Nat.lt_succ_iff.mp m.1.isLt; omega
        show stopAt Mm b p = CompleteLoopTreeInf.ext T bT p; rw [ext_cut _ hple]; rfl
    have hconsB : ∀ m : Hist S T, cN (frame (W.cut T cT) fun j => crraUtility ((W.cut T cT).σ j)) (nums (W.cut T cT) plain (zT T)).1 (nums (W.cut T cT) plain (zT T)).2
            j bT m
          = (nums (W.cut T cT) plain (zT T)).1 m * ain (houseA W cT) j (stopAt Mm b) (emb T m) + (nums (W.cut T cT) plain (zT T)).2 j m - stopAt Mm b (emb T m) :=
      fun m => by unfold cN; rw [← hainStop m]
    have hlimT : Limits (frame (W.cut T cT) fun j => crraUtility ((W.cut T cT).σ j)) j bT := fun m => ⟨(hstop (emb T m)).1, fun hk => by
        show bT m ≤ _; rw [show bT m = stopAt Mm b (emb T m) from rfl, ← hainStop m]; exact (hstop (emb T m)).2 hk⟩
    have hposTNN : ∀ m : Hist S T, 0 ≤ cN (frame (W.cut T cT) fun j => crraUtility ((W.cut T cT).σ j)) (nums (W.cut T cT) plain (zT T)).1 (nums (W.cut T cT) plain (zT T)).2
          j bT m := fun m => by
      rw [hconsB m]
      by_cases hm : m.1.val < Mm
      · rw [ain_stop rfl (show (emb T m).1 ≤ Mm from hm.le), show stopAt Mm b (emb T m) = b (emb T m) from ite_eq_left hm]
        have h1 := hqpos (emb T m) hm; rw [ext_emb, ext_emb] at h1; exact h1.le
      · rw [show stopAt Mm b (emb T m) = 0 from ite_eq_right hm, sub_zero]
        have hy : W.lq * yLow W.toVData lbar m0 c j ≤ (nums (W.cut T cT) plain (zT T)).2 j m := (((hT T).2.2.2 m).income j).1
        have hr0 : 0 ≤ (nums (W.cut T cT) plain (zT T)).1 m := ((hT T).2.2.2 m).returns.1
        have hain0 : 0 ≤ ain (houseA W cT) j (stopAt Mm b) (emb T m) := ain_nonneg rfl hF (fun n => (hstop n).1) _
        linarith [hyl0 j, mul_nonneg hr0 hain0]
    have hainGen : ∀ (p : IHist S → ℝ) (m : Hist S T),
        ain (houseA W cT) j p (emb T m)
        = ain (frame (W.cut T cT) fun j => crraUtility ((W.cut T cT).σ j))
            j (fun ν => p (emb T ν)) m := fun p m => by
      have e1 := ain_loc W cT j (fun ν => p (emb T ν)) m
        (fun j => uE (W.σ j)) (fun j => crraUtility ((W.cut T cT).σ j))
      rw [← e1, ain_eq rfl, ain_eq rfl]
      rcases hp : ipar (emb T m) with _ | pp
      · rfl
      · have hple : pp.1 ≤ T := by
          have hr : m.1.val = pp.1 + 1 := by
            simpa [itree, emb] using (itree S).rank_par (emb T m) pp hp
          have hmT : m.1.val ≤ T := Nat.lt_succ_iff.mp m.1.isLt; omega
        show p pp = CompleteLoopTreeInf.ext T (fun ν => p (emb T ν)) pp
        rw [ext_cut _ hple]
        rfl
    have hlimPlT : Limits (frame (W.cut T cT)
        fun j => crraUtility ((W.cut T cT).σ j)) j
        (fun m => pl j (emb T m)) := fun m =>
      ⟨(hpl j (emb T m)).1, fun hk => by
        show pl j (emb T m) ≤ _
        rw [← hainGen (pl j) m]; exact (hpl j (emb T m)).2 hk⟩
    set rT : Hist S T → ℝ :=
      fun m => bT m + θ * ((fun ν => pl j (emb T ν)) m - bT m) with hrTdef
    have hlimR : Limits (frame (W.cut T cT)
        fun j => crraUtility ((W.cut T cT).σ j)) j rT :=
      limits_mix hlimT hlimPlT hθ0.le (by linarith)
    have hposR : ∀ m : Hist S T, 0 < cN (frame (W.cut T cT)
        fun j => crraUtility ((W.cut T cT).σ j))
        (nums (W.cut T cT) plain (zT T)).1
        (nums (W.cut T cT) plain (zT T)).2 j rT m := fun m => by
      rw [hrTdef, cN_mix_eq]
      have h1 : (0:ℝ) ≤ (1 - θ) * cN (frame (W.cut T cT)
          fun j => crraUtility ((W.cut T cT).σ j))
          (nums (W.cut T cT) plain (zT T)).1
          (nums (W.cut T cT) plain (zT T)).2 j bT m :=
        mul_nonneg (by linarith) (hposTNN m)
      have h2 : 0 < θ * cN (frame (W.cut T cT)
          fun j => crraUtility ((W.cut T cT).σ j))
          (nums (W.cut T cT) plain (zT T)).1
          (nums (W.cut T cT) plain (zT T)).2 j
          (fun ν => pl j (emb T ν)) m :=
        mul_pos hθ0 ((hl0 j _).trans_le (hlowcut j T m))
      linarith
    have hbestT := ((hT T).2.1.best j).2.2 rT hlimR hposR
    have huN : ∀ p : Hist S T → ℝ, uN (frame (W.cut T cT) fun j => crraUtility ((W.cut T cT).σ j)) σ (nums (W.cut T cT) plain (zT T)).1 (nums (W.cut T cT) plain (zT T)).2 j p
          = dsum (T + 1) (ext T (fun m => (frame (W.cut T cT) fun j => crraUtility ((W.cut T cT).σ j)).π j m * crraUtility σ (cN (frame (W.cut T cT) fun j => crraUtility ((W.cut T cT).σ j))
                (nums (W.cut T cT) plain (zT T)).1
                (nums (W.cut T cT) plain (zT T)).2 j p m))) := fun p => by
      rw [← sum_trunc]
      unfold uN; exact sum_congr rfl fun m _ => by rw [ext_emb]
    have hπsum : ∑ m, (frame (W.cut T cT)
        fun j => crraUtility ((W.cut T cT).σ j)).π j m
        ≤ 1 / (1 - β) := by
      have h1 := weights_le hβ0 hβ1 ((hT T).1.pr_pos)
        (cut_ok h T cT).pr_sum (root_sum h T cT)
      exact h1
    have huPl : -(1 / ((1 - β) * (1 - σ)))
        ≤ uN (frame (W.cut T cT) fun j => crraUtility ((W.cut T cT).σ j))
          σ (nums (W.cut T cT) plain (zT T)).1
          (nums (W.cut T cT) plain (zT T)).2 j
          (fun ν => pl j (emb T ν)) := by
      unfold uN
      have hterm : ∀ m ∈ Finset.univ,
          (frame (W.cut T cT) fun j => crraUtility ((W.cut T cT).σ j)).π j m
            * (-(1 / (1 - σ)))
          ≤ (frame (W.cut T cT) fun j => crraUtility ((W.cut T cT).σ j)).π j m
            * crraUtility σ (cN (frame (W.cut T cT)
              fun j => crraUtility ((W.cut T cT).σ j))
              (nums (W.cut T cT) plain (zT T)).1
              (nums (W.cut T cT) plain (zT T)).2 j
              (fun ν => pl j (emb T ν)) m) := fun m _ =>
        mul_le_mul_of_nonneg_left (by
          have hfl := floor_le hσ1 ((hl0 j _).trans_le (hlowcut j T m)).le
          rwa [neg_div] at hfl)
          (mul_pos (pow_pos hβ0 _) ((hT T).1.pr_pos m)).le
      refine le_trans ?_ (sum_le_sum hterm)
      rw [← Finset.sum_mul]
      have h1 : (∑ m, (frame (W.cut T cT)
          fun j => crraUtility ((W.cut T cT).σ j)).π j m)
          * (1 / (1 - σ)) ≤ (1 / (1 - β)) * (1 / (1 - σ)) :=
        mul_le_mul_of_nonneg_right hπsum (by positivity)
      have h2 : (1 / (1 - β)) * (1 / (1 - σ))
          = 1 / ((1 - β) * (1 - σ)) := by rw [one_div, one_div, one_div,
        ← mul_inv]
      linarith
    have huA : uN (frame (W.cut T cT)
          fun j => crraUtility ((W.cut T cT).σ j)) σ
          (nums (W.cut T cT) plain (zT T)).1
          (nums (W.cut T cT) plain (zT T)).2 j (aT T j)
        ≤ |crraUtility σ (gTop W.toVData M)| / (1 - β) := by
      unfold uN
      have hterm : ∀ m ∈ Finset.univ,
          (frame (W.cut T cT) fun j => crraUtility ((W.cut T cT).σ j)).π j m
            * crraUtility σ (cN (frame (W.cut T cT)
              fun j => crraUtility ((W.cut T cT).σ j))
              (nums (W.cut T cT) plain (zT T)).1
              (nums (W.cut T cT) plain (zT T)).2 j (aT T j) m)
          ≤ (frame (W.cut T cT) fun j => crraUtility ((W.cut T cT).σ j)).π j m
            * |crraUtility σ (gTop W.toVData M)| := fun m _ => by
        refine mul_le_mul_of_nonneg_left ?_
          (mul_pos (pow_pos hβ0 _) ((hT T).1.pr_pos m)).le
        have hcons := ((hT T).2.2.2 m).consumption j
        have hposc := ((hT T).2.1.best j).2.1 m
        exact le_trans (monoOn hσ1 hposc.le
          (le_trans hposc.le hcons.2) hcons.2) (le_abs_self _)
      refine le_trans (sum_le_sum hterm) ?_
      rw [← Finset.sum_mul]
      have h1 := mul_le_mul_of_nonneg_right hπsum
        (abs_nonneg (crraUtility σ (gTop W.toVData M)))
      refine le_trans h1 (le_of_eq ?_)
      ring
    have hchord : (1 - θ) * uN (frame (W.cut T cT)
          fun j => crraUtility ((W.cut T cT).σ j)) σ
          (nums (W.cut T cT) plain (zT T)).1
          (nums (W.cut T cT) plain (zT T)).2 j bT
        + θ * uN (frame (W.cut T cT)
          fun j => crraUtility ((W.cut T cT).σ j)) σ
          (nums (W.cut T cT) plain (zT T)).1
          (nums (W.cut T cT) plain (zT T)).2 j
          (fun ν => pl j (emb T ν))
        ≤ uN (frame (W.cut T cT) fun j => crraUtility ((W.cut T cT).σ j))
          σ (nums (W.cut T cT) plain (zT T)).1
          (nums (W.cut T cT) plain (zT T)).2 j rT := by
      unfold uN
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine sum_le_sum fun m _ => ?_
      rw [hrTdef, cN_mix_eq]
      have h1 := crra_chord hσ0 hσ1 (hposTNN m)
        ((hl0 j _).trans_le (hlowcut j T m)).le hθ0.le (by linarith)
      have hπm : (0:ℝ) ≤ (frame (W.cut T cT)
          fun j => crraUtility ((W.cut T cT).σ j)).π j m :=
        (mul_pos (pow_pos hβ0 _) ((hT T).1.pr_pos m)).le
      have h2 := mul_le_mul_of_nonneg_left h1 hπm
      linarith [h2]
    have hbestT' : uN (frame (W.cut T cT) fun j => crraUtility ((W.cut T cT).σ j)) σ (nums (W.cut T cT) plain (zT T)).1 (nums (W.cut T cT) plain (zT T)).2
          j bT
        ≤ uN (frame (W.cut T cT) fun j => crraUtility ((W.cut T cT).σ j)) σ (nums (W.cut T cT) plain (zT T)).1 (nums (W.cut T cT) plain (zT T)).2
          j (aT T j) + ε / 2 := by
      have h1 : (1 - θ) * uN (frame (W.cut T cT)
            fun j => crraUtility ((W.cut T cT).σ j)) σ
            (nums (W.cut T cT) plain (zT T)).1
            (nums (W.cut T cT) plain (zT T)).2 j bT
          ≤ uN (frame (W.cut T cT) fun j => crraUtility ((W.cut T cT).σ j))
            σ (nums (W.cut T cT) plain (zT T)).1
            (nums (W.cut T cT) plain (zT T)).2 j (aT T j)
            + θ / ((1 - β) * (1 - σ)) := by
        have h4 := mul_le_mul_of_nonneg_left huPl hθ0.le
        have h5 : θ * (1 / ((1 - β) * (1 - σ)))
            = θ / ((1 - β) * (1 - σ)) := by ring
        have h6 : θ * (-(1 / ((1 - β) * (1 - σ))))
            = -(θ / ((1 - β) * (1 - σ))) := by ring
        have hbestT2 : uN (frame (W.cut T cT)
              fun j => crraUtility ((W.cut T cT).σ j)) σ
              (nums (W.cut T cT) plain (zT T)).1
              (nums (W.cut T cT) plain (zT T)).2 j rT
            ≤ uN (frame (W.cut T cT)
              fun j => crraUtility ((W.cut T cT).σ j)) σ
              (nums (W.cut T cT) plain (zT T)).1
              (nums (W.cut T cT) plain (zT T)).2 j (aT T j) := hbestT
        linarith [hchord, hbestT2, h4, h5.le, h6.le]
      have h2 : uN (frame (W.cut T cT)
            fun j => crraUtility ((W.cut T cT).σ j)) σ
            (nums (W.cut T cT) plain (zT T)).1
            (nums (W.cut T cT) plain (zT T)).2 j bT
          ≤ uN (frame (W.cut T cT) fun j => crraUtility ((W.cut T cT).σ j))
            σ (nums (W.cut T cT) plain (zT T)).1
            (nums (W.cut T cT) plain (zT T)).2 j (aT T j)
            + θ * C2 / (1 - θ) := by
        have hθ' : (0 : ℝ) < 1 - θ := by linarith
        have h3 : θ * C2 = θ * (|crraUtility σ (gTop W.toVData M)| / (1 - β))
            + θ / ((1 - β) * (1 - σ)) := by
          rw [hC2def]; field_simp
        have h4 := mul_le_mul_of_nonneg_left huA hθ0.le
        have h6 : (uN (frame (W.cut T cT)
              fun j => crraUtility ((W.cut T cT).σ j)) σ
              (nums (W.cut T cT) plain (zT T)).1
              (nums (W.cut T cT) plain (zT T)).2 j bT
            - uN (frame (W.cut T cT)
              fun j => crraUtility ((W.cut T cT).σ j)) σ
              (nums (W.cut T cT) plain (zT T)).1
              (nums (W.cut T cT) plain (zT T)).2 j (aT T j))
            * (1 - θ) ≤ θ * C2 := by
          nlinarith [h1, h4, h3.le, hθ0.le, hθ1]
        have h7 := (le_div_iff₀ hθ').mpr h6
        linarith [h7]
      have h8 : θ * C2 / (1 - θ) ≤ ε / 2 := by
        rw [div_le_iff₀ (by linarith : (0:ℝ) < 1 - θ)]
        nlinarith [hθerr, hC2, hθ0.le, hθ1, hε.le]
      linarith [h2, h8]
    rw [huN bT, huN (aT T j), dsum_split (by omega : Mm ≤ T + 1), dsum_split (by omega : Mm ≤ T + 1)] at hbestT'
    set hbestT := hbestT' with hbestTdef
    have hheadBeq : dsum Mm (ext T (fun m => (frame (W.cut T cT) fun j => crraUtility ((W.cut T cT).σ j)).π j m * crraUtility σ (cN (frame (W.cut T cT) fun j => crraUtility ((W.cut T cT).σ j))
            (nums (W.cut T cT) plain (zT T)).1
            (nums (W.cut T cT) plain (zT T)).2 j bT m))) = dsum Mm (Fb q) := dsum_congr fun n hn => by
        have hemb : emb T (cutN T n (hn.le.trans hq.le)) = n := rfl
        rw [ext_cut _ (hn.le.trans hq.le), hconsB, hemb, ain_stop rfl hn.le, show stopAt Mm b n = b n from ite_eq_left hn, show (frame (W.cut T cT) fun j => crraUtility ((W.cut T cT).σ j)).π j
              (cutN T n (hn.le.trans hq.le)) = π n from rfl, ← ext_cut (nums (W.cut T cT) plain (zT T)).1 (hn.le.trans hq.le),
          ← ext_cut ((nums (W.cut T cT) plain (zT T)).2 j) (hn.le.trans hq.le)]
    have hheadAeq : dsum Mm (ext T (fun m => (frame (W.cut T cT) fun j => crraUtility ((W.cut T cT).σ j)).π j m * crraUtility σ (cN (frame (W.cut T cT) fun j => crraUtility ((W.cut T cT).σ j))
            (nums (W.cut T cT) plain (zT T)).1
            (nums (W.cut T cT) plain (zT T)).2 j (aT T j) m))) = dsum Mm (Fa q) := dsum_congr fun n hn => by
        have hain : ain (houseA W cT) j (ext T (aT T j)) n = ain (frame (W.cut T cT) fun j => crraUtility ((W.cut T cT).σ j))
              j (aT T j) (cutN T n (hn.le.trans hq.le)) := ain_loc W cT j (aT T j) (cutN T n (hn.le.trans hq.le)) _ _
        rw [ext_cut _ (hn.le.trans hq.le)]
        show π n * crraUtility σ (cN (frame (W.cut T cT) fun j => crraUtility ((W.cut T cT).σ j)) (nums (W.cut T cT) plain (zT T)).1 (nums (W.cut T cT) plain (zT T)).2
          j (aT T j) (cutN T n (hn.le.trans hq.le))) = Fa q n
        unfold cN; simp only [hFa]
        rw [← hain, ← ext_cut (nums (W.cut T cT) plain (zT T)).1 (hn.le.trans hq.le), ← ext_cut ((nums (W.cut T cT) plain (zT T)).2 j) (hn.le.trans hq.le), ← ext_cut (aT T j) (hn.le.trans hq.le)]
    have htailW : dIco Mm (T + 1) π ≤ β ^ Mm / (1 - β) := tail_weight_le h hβ0 hβ1 Mm (T + 1)
    have htailB : -(1 / (1 - σ)) * (β ^ Mm / (1 - β)) ≤ dIco Mm (T + 1) (ext T (fun m => (frame (W.cut T cT) fun j => crraUtility ((W.cut T cT).σ j)).π j m * crraUtility σ (cN (frame (W.cut T cT)
              fun j => crraUtility ((W.cut T cT).σ j))
            (nums (W.cut T cT) plain (zT T)).1
            (nums (W.cut T cT) plain (zT T)).2 j bT m))) := by
      have h1 : dIco Mm (T + 1) (fun n => π n * (-(1 / (1 - σ)))) ≤ dIco Mm (T + 1) (ext T (fun m => (frame (W.cut T cT) fun j => crraUtility ((W.cut T cT).σ j)).π j m
            * crraUtility σ (cN (frame (W.cut T cT) fun j => crraUtility ((W.cut T cT).σ j)) (nums (W.cut T cT) plain (zT T)).1 (nums (W.cut T cT) plain (zT T)).2 j bT m))) :=
        dIco_mono (fun n => by
          by_cases hn : n.1 ≤ T
          · rw [ext_cut _ hn]
            refine mul_le_mul_of_nonneg_left ?_ (hπpos n).le
            have hfl := floor_le hσ1 (hposTNN (cutN T n hn)); rwa [neg_div] at hfl
          · unfold CompleteLoopTreeInf.ext; rw [dite_eq_right hn]; exact mul_nonpos_of_nonneg_of_nonpos (hπpos n).le (neg_nonpos.mpr (by positivity : (0:ℝ) ≤ 1 / (1 - σ)))) Mm (T + 1)
      have h2 : dIco Mm (T + 1) (fun n => π n * (-(1 / (1 - σ)))) = -(1 / (1 - σ)) * dIco Mm (T + 1) π := by
        unfold dIco; rw [Finset.mul_sum]; exact sum_congr rfl fun t _ => by
          rw [Finset.mul_sum]
          exact sum_congr rfl fun hh _ => by ring
      rw [h2] at h1
      refine le_trans ?_ h1
      have hc0 : (0:ℝ) ≤ 1 / (1 - σ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left htailW hc0]
    have htailA : dIco Mm (T + 1) (ext T (fun m => (frame (W.cut T cT) fun j => crraUtility ((W.cut T cT).σ j)).π j m * crraUtility σ (cN (frame (W.cut T cT)
              fun j => crraUtility ((W.cut T cT).σ j))
            (nums (W.cut T cT) plain (zT T)).1
            (nums (W.cut T cT) plain (zT T)).2 j (aT T j) m)))
        ≤ |crraUtility σ (gTop W.toVData M)| * (β ^ Mm / (1 - β)) := by
      have h1 : dIco Mm (T + 1) (ext T (fun m => (frame (W.cut T cT) fun j => crraUtility ((W.cut T cT).σ j)).π j m * crraUtility σ (cN (frame (W.cut T cT)
                fun j => crraUtility ((W.cut T cT).σ j))
              (nums (W.cut T cT) plain (zT T)).1
              (nums (W.cut T cT) plain (zT T)).2 j (aT T j) m)))
          ≤ dIco Mm (T + 1) (fun n => π n * |crraUtility σ (gTop W.toVData M)|) := dIco_mono (fun n => by
          by_cases hn : n.1 ≤ T
          · rw [ext_cut _ hn]
            refine mul_le_mul_of_nonneg_left ?_ (hπpos n).le
            have hcons := ((hT T).2.2.2 (cutN T n hn)).consumption j
            have hposc : 0 < cN (frame (W.cut T cT) fun j => crraUtility ((W.cut T cT).σ j)) (nums (W.cut T cT) plain (zT T)).1 (nums (W.cut T cT) plain (zT T)).2 j (aT T j) (cutN T n hn) :=
              ((hT T).2.1.best j).2.1 _
            exact le_trans (monoOn hσ1 hposc.le (le_trans hposc.le hcons.2) hcons.2) (le_abs_self _)
          · unfold CompleteLoopTreeInf.ext; rw [dite_eq_right hn]; exact mul_nonneg (hπpos n).le (abs_nonneg _)) Mm (T + 1)
      have h2 : dIco Mm (T + 1) (fun n => π n * |crraUtility σ (gTop W.toVData M)|) = |crraUtility σ (gTop W.toVData M)| * dIco Mm (T + 1) π := by
        unfold dIco; rw [Finset.mul_sum]; exact sum_congr rfl fun t _ => by
          rw [Finset.mul_sum]
          exact sum_congr rfl fun hh _ => by ring
      rw [h2] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_left htailW (abs_nonneg _))
    rw [hheadBeq, hheadAeq] at hbestT
    have hCX : C * β ^ Mm / (1 - β) = |crraUtility σ (gTop W.toVData M)| * (β ^ Mm / (1 - β)) + (1 / (1 - σ)) * (β ^ Mm / (1 - β)) := by ring
    linarith [hbestT, htailB, htailA, hCX.le]
  have htend : Tendsto (fun N => C * β ^ N / (1 - β)) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).const_mul C; have h2 := h1.div_const (1 - β); simpa using h2
  filter_upwards [htend.eventually_lt_const (half_pos hε)] with N hN
  rw [hval b hbpos N, hval (a j) (hpos j) N]
  linarith [key N, hN.le]
/-- **The diagonal limit at mixed curvature, a household may
not work (PROVED).** `limitA_from` with `BandsM` in place of
`BandsA` and `PatientOrWork` added. Positivity in the limit is
paid per household: below log by `best_floor_at_node` against
the safe rival on each cut, a floor at the one node that does
not die as the cut grows; above log by
`CompleteLoopTreeCatch.catch_limit`, whose discounted safe
consumption adds up exactly under patience. The safe plans are
returned for the best-plan step. -/
theorem limitM_from [Nonempty I] (h : InfOK W lbar k)
    (B : BandsM.{u} W.toVData lbar k m0 M c cT ch)
    (hpat : PatientOrWork W.toVData) :
    ∃ (zT : ∀ T, Plan (Hist S T)) (aT : ∀ T, I → Hist S T → ℝ) (φ : ℕ → ℕ) (z : Plan (IHist S)) (a : I → IHist S → ℝ), StrictMono φ ∧ (∀ T, VHypTA (W.cut T cT) lbar M ch (fun _ => m0) ∧
        VoteEq (W.cut T cT) plain (zT T) (aT T) ∧ Slopes (W.cut T cT) plain (zT T) (aT T) ∧ ∀ n, NodeBoundsM (W.cut T cT) lbar m0 M c ch (zT T) (aT T) n) ∧
      (∀ n i, Tendsto (fun q => ext (φ q) (fun m => zT (φ q) m i) n) atTop (𝓝 (z n i))) ∧ (∀ j n, Tendsto (fun q => ext (φ q) (aT (φ q) j) n) atTop (𝓝 (a j n))) ∧
      (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧ z ∈ ZBox (W.full cT) M ch ∧ VHypTA (W.full cT) lbar M ch (fun _ => m0) ∧ (∀ T (m : Hist S T), m.1.val < T → ∀ i,
        zT T m i ∈ Set.Icc (W.zlo m0 cT (emb T m) i) (W.zhi M ch (emb T m) i)) ∧ (∀ n i, W.zlo m0 cT n i ≤ W.zhi M ch n i) ∧ (∀ n i, z n i ∈ Set.Icc (W.zlo m0 cT n i) (W.zhi M ch n i)) ∧
      (∀ n, z n 0 = ∑ j, a j n) ∧ (∀ n, z n 1 = capOut (W.full cT) plain z n) ∧ (∀ n, z n 2 ∈ Set.Icc (W.lo n) (W.hi n)) ∧ (∀ n, z n 3 ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ n, Tendsto (fun q => ext (φ q) (nums (W.cut (φ q) cT) plain (zT (φ q))).1 n) atTop (𝓝 (W.r cT z n))) ∧
      (∀ j n, Tendsto (fun q => ext (φ q) ((nums (W.cut (φ q) cT) plain (zT (φ q))).2 j) n) atTop (𝓝 (W.y cT z j n))) ∧ (∀ j, Limits (houseA W cT) j (a j)) ∧
      (∀ j n, 0 < cN (houseA W cT) (W.r cT z) (W.y cT z) j (a j) n) ∧
      ∃ (pl low : I → IHist S → ℝ),
        (∀ j, Limits (houseA W cT) j (pl j)) ∧ (∀ j n, 0 < low j n) ∧
        (∀ j T n, low j (emb T n) ≤
          cN (frame (W.cut T cT) fun j => crraUtility ((W.cut T cT).σ j))
            (nums (W.cut T cT) plain (zT T)).1
            (nums (W.cut T cT) plain (zT T)).2 j
            (fun m => pl j (emb T m)) n) ∧
        (∀ j T n, low j (emb T n) ≤
          (nums (W.cut T cT) plain (zT T)).1 n
            * ain (houseA W cT) j (pl j) (emb T n)
            + (nums (W.cut T cT) plain (zT T)).2 j n - pl j (emb T n)) ∧
        ∀ j, ∃ Q, Tendsto (fun N => dsum N fun n =>
          (houseA W cT).π j n * low j n ^ (1 - W.σ j)) atTop (𝓝 Q) := by
  obtain ⟨hb, hσ, h1, h2, h3, h4, h5, h6, hV⟩ := B; have hT := fun T => @hV (Hist S T) _ _ ⟨⟨⟨0, Nat.succ_pos T⟩, Fin.elim0⟩⟩
      (W.cut T cT) rfl rfl (cut_ok h T cT) (root_sum h T cT)
  have hyp := fun T => (hT T).1
  choose zT aT hv hs hbd using fun T => (hT T).2.1
  have hnb := fun T => (hT T).2.2 (zT T) (aT T) (hv T) (hbd T); set lo := W.zlo m0 cT; set hi := W.zhi M ch; have hmM : m0 ≤ M := h2.trans h3
  have hcch : cT ≤ ch := (hyp 0).cl_le ⟨⟨0, Nat.succ_pos 0⟩, Fin.elim0⟩; have hlohi : ∀ n i, lo n i ≤ hi n i := by
    intro n i; fin_cases i
    · exact hmM
    · exact hcch
    · exact W.keep.lo_le hb.tlo_le n
    · show (0 : ℝ) ≤ 1; norm_num
  have hg0 : 0 ≤ gTop W.toVData M := by
    obtain ⟨e1, e2⟩ := (hnb 0 ⟨⟨0, Nat.succ_pos 0⟩, Fin.elim0⟩).claims (Classical.arbitrary I); exact e1.trans e2
  have hg0pos : 0 < gTop W.toVData M := by
    obtain ⟨j0⟩ := ‹Nonempty I›
    have : Nonempty (Hist S 0) := ⟨⟨⟨0, Nat.succ_pos 0⟩, Fin.elim0⟩⟩
    have hcons := (hnb 0 ⟨⟨0, Nat.succ_pos 0⟩, Fin.elim0⟩).consumption j0
    exact ((hv 0).best j0).2.1 _ |>.trans_le hcons.2
  have hab : ∀ T j n, ext T (aT T j) n ∈ Set.Icc 0 (gTop W.toVData M) := fun T j n => by
    unfold CompleteLoopTreeInf.ext; split_ifs
    · exact (hnb T _).claims j
    · exact ⟨le_rfl, hg0⟩
  have hyl0 : ∀ j, 0 ≤ W.lq * yLow W.toVData lbar m0 c j := fun j => by
    by_cases hl : 0 < W.ℓ j
    · exact (mul_pos W.keep.lq_pos (h6 j hl)).le
    · have hℓ0 : W.ℓ j = 0 := le_antisymm (le_of_not_gt hl) (hb.ℓ_nonneg j)
      simp [yLow, hℓ0]
  choose pl low Q hpl hl0 hlowQ hQ using fun j =>
    safe_plan_mixed hb h cT
      (yl := W.lq * yLow W.toVData lbar m0 c j)
      (fun hl => mul_pos W.keep.lq_pos (h6 j hl)) (hyl0 j) (hpat j)
  have hlowcut : ∀ j T n, low j (emb T n) ≤
      cN (frame (W.cut T cT) fun j => crraUtility ((W.cut T cT).σ j))
        (nums (W.cut T cT) plain (zT T)).1
        (nums (W.cut T cT) plain (zT T)).2 j
        (fun m => pl j (emb T m)) n := fun j T n => by
    have hr := return_ge_mixed (hyp T) (hv T) (hbd T) n
    have hy : W.lq * yLow W.toVData lbar m0 c j
        ≤ (nums (W.cut T cT) plain (zT T)).2 j n :=
      ((hnb T n).income j).1
    have h1 := hlowQ j (emb T n) ((nums (W.cut T cT) plain (zT T)).1 n)
      ((nums (W.cut T cT) plain (zT T)).2 j n) hr hy
    have hain : ain (houseA W cT) j (pl j) (emb T n)
        = ain (frame (W.cut T cT) fun j => crraUtility ((W.cut T cT).σ j))
            j (fun m => pl j (emb T m)) n := by
      have e1 := ain_loc W cT j (fun m => pl j (emb T m)) n
        (fun j => uE (W.σ j)) (fun j => crraUtility ((W.cut T cT).σ j))
      rw [← e1, ain_eq rfl, ain_eq rfl]
      rcases hp : ipar (emb T n) with _ | pp
      · rfl
      · have hple : pp.1 ≤ T := by
          have hr2 : n.1.val = pp.1 + 1 := by
            simpa [itree, emb] using (itree S).rank_par (emb T n) pp hp
          have hmT : n.1.val ≤ T := Nat.lt_succ_iff.mp n.1.isLt; omega
        show pl j pp = CompleteLoopTreeInf.ext T (fun m => pl j (emb T m)) pp
        rw [ext_cut _ hple]
        rfl
    unfold cN
    rwa [← hain]
  have hlowR : ∀ j T n, low j (emb T n) ≤
      (nums (W.cut T cT) plain (zT T)).1 n
        * ain (houseA W cT) j (pl j) (emb T n)
        + (nums (W.cut T cT) plain (zT T)).2 j n - pl j (emb T n) :=
    fun j T n => hlowQ j (emb T n) _ _
      (return_ge_mixed (hyp T) (hv T) (hbd T) n)
      ((hnb T n).income j).1
  have hK : IsCompact ((Set.pi Set.univ fun _ : I => Set.pi Set.univ fun _ : IHist S => Set.Icc 0 (gTop W.toVData M)) ×ˢ Set.pi Set.univ fun n : IHist S => Set.pi Set.univ
        fun i : Fin 4 => Set.Icc (lo n i) (hi n i)) := (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc)
  obtain ⟨⟨a, z⟩, ⟨-, hzbox⟩, φ, hφ, hl⟩ := hK.tendsto_subseq (x := fun T => ((fun j => ext T (aT T j)), fun n i => clampR (lo n i) (hi n i) (ext T (fun m => zT T m i) n)))
    fun T => ⟨fun j _ n _ => hab T j n, fun n _ i _ => clampR_mem (hlohi n i) _⟩
  have ha : ∀ j n, Tendsto (fun q => ext (φ q) (aT (φ q) j) n) atTop (𝓝 (a j n)) := fun j n => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ((continuous_fst.tendsto _).comp hl) j) n
  set zc : ℕ → Plan (IHist S) := fun q n i => clampR (lo n i) (hi n i) (ext (φ q) (fun m => zT (φ q) m i) n) with hzcdef
  have hzc : ∀ n i, Tendsto (fun q => zc q n i) atTop (𝓝 (z n i)) := fun n i => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp hl) n) i
  have hzbox' : ∀ n i, z n i ∈ Set.Icc (lo n i) (hi n i) := fun n i => hzbox n trivial i trivial; have hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M := fun n => hzbox' n 0
  have hcapband : ∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch := fun n => hzbox' n 1; have hzcB : ∀ q, zc q ∈ ZBox (W.full cT) M ch := fun q n => by
    have hb' : ∀ i, zc q n i ∈ Set.Icc (lo n i) (hi n i) := fun i => clampR_mem (hlohi n i) _; exact ⟨⟨h1.le.trans (hb' 0).1, (hb' 0).2⟩, hb' 1, hb' 2, hb' 3⟩
  have hzB : z ∈ ZBox (W.full cT) M ch := fun n => ⟨⟨h1.le.trans (hzbox' n 0).1, (hzbox' n 0).2⟩, hzbox' n 1, hzbox' n 2, hzbox' n 3⟩; have hfull := full_hypA h hyp
  have hmem : ∀ T (m : Hist S T), m.1.val < T → ∀ i, zT T m i ∈ Set.Icc (lo (emb T m) i) (hi (emb T m) i) := by
    intro T m hm i; fin_cases i
    · exact hbd T m (inner_cut hm)
    · obtain ⟨MM, hbox⟩ := in_boxA (hyp T) ((voteEq_hold_iff (hbd T)).1.mpr (hv T)); exact (hbox m).2.1
    · exact (hv T).split_mem m
    · exact (hv T).share_mem m
  have hev : ∀ n : IHist S, ∀ᶠ q in atTop, n.1 < φ q := fun n => eventually_atTop.2 ⟨n.1 + 1, fun q hq => lt_of_lt_of_le (show n.1 < q by omega) (hφ.id_le q)⟩
  have hhere : ∀ q (m : Hist S (φ q)), m.1.val < φ q → ∀ i, zc q (emb (φ q) m) i = zT (φ q) m i := fun q m hm i => by
    show clampR (lo _ i) (hi _ i) (ext (φ q) (fun m => zT (φ q) m i) (emb (φ q) m)) = _; rw [ext_emb, clampR_eq (hmem _ m hm i)]
  have hAg' : ∀ q (m : Hist S (φ q)), m.1.val < φ q → Agree (zT (φ q)) (zc q) m0 M m := fun q m hm => ⟨hhere q m hm, ⟨(hmem _ m hm 0).1, (hmem _ m hm 0).2⟩, fun p hp => by
      have hr : m.1.val = p.1.val + 1 := (histTree S (φ q)).rank_par _ _ hp; have hp' : p.1.val < φ q := by omega
      exact ⟨hhere q p hp', (hmem _ p hp' 0).1, (hmem _ p hp' 0).2⟩⟩
  have hAg : ∀ q (n : IHist S) (hq : n.1 < φ q), Agree (zT (φ q)) (zc q) m0 M (cutN (φ q) n hq.le) := fun q n hq => hAg' q _ hq
  have hzct : Tendsto zc atTop (𝓝 z) := tendsto_pi_nhds.2 fun n => tendsto_pi_nhds.2 fun i => hzc n i
  have hzw : Tendsto zc atTop (𝓝[ZBox (W.full cT) M ch] z) := tendsto_nhdsWithin_iff.2 ⟨hzct, Eventually.of_forall hzcB⟩
  have hnums := ((nums_contA (MM := M) hfull).continuousWithinAt hzB).tendsto.comp hzw
  obtain ⟨hnp, hcp⟩ := nums_hold_plain (V := W.full cT) (ψ := fun _ => m0) (M := M) (z := z) fun n _ => hband n
  have hrTend : ∀ n, Tendsto (fun q => ext (φ q) (nums (W.cut (φ q) cT) plain (zT (φ q))).1 n)
      atTop (𝓝 (W.r cT z n)) := fun n => by
    have t2 : Tendsto (fun q => (nums (W.full cT) (hold (fun _ => m0) M) (zc q)).1 n)
        atTop (𝓝 (W.r cT z n)) := by
      have t := tendsto_pi_nhds.1 ((continuous_fst.tendsto _).comp hnums) n; rw [hnp] at t; exact t
    refine t2.congr' ?_
    filter_upwards [hev n] with q hq
    exact (nums_loc (hAg q n hq) hq).1.trans (ext_cut _ hq.le).symm
  have hyTend : ∀ j n, Tendsto (fun q => ext (φ q) ((nums (W.cut (φ q) cT) plain (zT (φ q))).2 j) n)
      atTop (𝓝 (W.y cT z j n)) := fun j n => by
    have t2 : Tendsto (fun q => (nums (W.full cT) (hold (fun _ => m0) M) (zc q)).2 j n)
        atTop (𝓝 (W.y cT z j n)) := by
      have t := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp hnums) j) n; rw [hnp] at t; exact t
    refine t2.congr' ?_
    filter_upwards [hev n] with q hq
    exact ((nums_loc (hAg q n hq) hq).2 j).trans (ext_cut _ hq.le).symm
  have hclear : ∀ n, z n 0 = ∑ j, a j n := fun n => by
    have t2 : Tendsto (fun q => ∑ j, ext (φ q) (aT (φ q) j) n) atTop (𝓝 (∑ j, a j n)) := tendsto_finsetSum _ fun j _ => ha j n
    have t3 : ∀ᶠ q in atTop, zc q n 0 = ∑ j, ext (φ q) (aT (φ q) j) n := by
      filter_upwards [hev n] with q hq
      refine ((hAg q n hq).here 0).trans ?_
      rw [(hv _).clear]
      exact sum_congr rfl fun j _ => (ext_cut _ hq.le).symm
    exact tendsto_nhds_unique (hzc n 0) (t2.congr' (t3.mono fun q e => e.symm))
  have hbuild : ∀ n, z n 1 = capOut (W.full cT) plain z n := fun n => by
    have hco := ((capOut_contA (MM := M) hfull n).continuousWithinAt hzB).tendsto.comp hzw; have t3 : ∀ᶠ q in atTop, zc q n 1 = capOut (W.full cT) (hold (fun _ => m0) M) (zc q) n := by
      filter_upwards [hev n] with q hq
      refine ((hAg q n hq).here 1).trans ?_
      rw [(hv _).build]
      exact (capOut_loc (hAg q n hq) hq).symm
    have hlim := tendsto_nhds_unique (hzc n 1) (hco.congr' (t3.mono fun q e => e.symm)); rw [hlim, hcp]
  have hainTend : ∀ j n, Tendsto (fun q => ain (houseA W cT) j (ext (φ q) (aT (φ q) j)) n)
      atTop (𝓝 (ain (houseA W cT) j (a j) n)) := fun j n => by
    simp only [ain_eq (E := houseA W cT) rfl]
    rcases ipar n with _ | p
    · exact tendsto_const_nhds
    · exact ha j p
  have hlim : ∀ j, Limits (houseA W cT) j (a j) := fun j n => by
    refine ⟨ge_of_tendsto' (ha j n) fun q => (hab (φ q) j n).1, fun hk => ?_⟩
    refine le_of_tendsto_of_tendsto (ha j n) (tendsto_const_nhds.mul (hainTend j n)) ?_
    filter_upwards [hev n] with q hq
    have hfin := ((hv (φ q)).best j).1 (cutN (φ q) n hq.le); have hain : ain (houseA W cT) j (ext (φ q) (aT (φ q) j)) n = ain (frame (W.cut (φ q) cT) fun j => crraUtility ((W.cut (φ q) cT).σ j))
          j (aT (φ q) j) (cutN (φ q) n hq.le) := ain_loc W cT j (aT (φ q) j) (cutN (φ q) n hq.le) _ _
    rw [hain, ext_cut _ hq.le]
    exact hfin.2 hk
  have hpos : ∀ j n, 0 < cN (houseA W cT) (W.r cT z) (W.y cT z) j (a j) n := by
    intro j n
    by_cases hσj : W.σ j < 1
    · set fl := cLowA (W.σ j) (W.P.β j ^ n.1 * W.pr n)
        ((gTop W.toVData M) ^ (1 - W.σ j)
          / (2 ^ W.σ j * (1 - W.P.β j) * low j n)) with hfl
      have hfl0 : 0 < fl := cLowA_pos (hb.σ_pos j)
        (mul_pos (pow_pos (hb.reg.β_pos j) _) (h.pr_pos n))
        (div_pos (Real.rpow_pos_of_pos hg0pos _)
          (mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos _)
            (by linarith [hb.β_lt_one j])) (hl0 j n)))
      have hE : Tendsto (fun q => ext (φ q) (nums (W.cut (φ q) cT) plain (zT (φ q))).1 n * ain (houseA W cT) j (ext (φ q) (aT (φ q) j)) n
            + ext (φ q) ((nums (W.cut (φ q) cT) plain (zT (φ q))).2 j) n
            - ext (φ q) (aT (φ q) j) n)
          atTop (𝓝 (cN (houseA W cT) (W.r cT z) (W.y cT z) j (a j) n)) :=
        (((hrTend n).mul (hainTend j n)).add (hyTend j n)).sub (ha j n)
      refine hfl0.trans_le (ge_of_tendsto hE ?_)
      filter_upwards [hev n] with q hq
      have hain : ain (houseA W cT) j (ext (φ q) (aT (φ q) j)) n
          = ain (frame (W.cut (φ q) cT)
              fun j => crraUtility ((W.cut (φ q) cT).σ j))
              j (aT (φ q) j) (cutN (φ q) n hq.le) :=
        ain_loc W cT j (aT (φ q) j) (cutN (φ q) n hq.le) _ _
      rw [hain, ext_cut _ hq.le, ext_cut _ hq.le, ext_cut _ hq.le]
      have hfloor := best_floor_at_node (hb.σ_pos j) hσj
        (E := frame (W.cut (φ q) cT)
          fun j => crraUtility ((W.cut (φ q) cT).σ j))
        (r := (nums (W.cut (φ q) cT) plain (zT (φ q))).1)
        (y := (nums (W.cut (φ q) cT) plain (zT (φ q))).2)
        (a := aT (φ q) j) (b := fun m => pl j (emb (φ q) m))
        (β := W.P.β j) (low := low j n) (cap := gTop W.toVData M)
        (fun m => mul_pos (pow_pos (hb.reg.β_pos j) _)
          ((hyp (φ q)).pr_pos m))
        (hb.β_lt_one j)
        (weights_le (hb.reg.β_pos j) (hb.β_lt_one j)
          (hyp (φ q)).pr_pos (cut_ok h (φ q) cT).pr_sum
          (root_sum h (φ q) cT))
        ((hv (φ q)).best j) ?_ (cutN (φ q) n hq.le) (hl0 j n) ?_ ?_
        hg0pos ?_
      · exact hfloor
      · intro m
        refine ⟨(hpl j (emb (φ q) m)).1, fun hk => ?_⟩
        show pl j (emb (φ q) m) ≤ _
        have hain2 : ain (houseA W cT) j (pl j) (emb (φ q) m)
            = ain (frame (W.cut (φ q) cT)
                fun j => crraUtility ((W.cut (φ q) cT).σ j))
                j (fun ν => pl j (emb (φ q) ν)) m := by
          have e1 := ain_loc W cT j (fun ν => pl j (emb (φ q) ν)) m
            (fun j => uE (W.σ j))
            (fun j => crraUtility ((W.cut (φ q) cT).σ j))
          rw [← e1, ain_eq rfl, ain_eq rfl]
          rcases hp : ipar (emb (φ q) m) with _ | pp
          · rfl
          · have hple : pp.1 ≤ φ q := by
              have hr2 : m.1.val = pp.1 + 1 := by
                simpa [itree, emb] using
                  (itree S).rank_par (emb (φ q) m) pp hp
              have hmT : m.1.val ≤ φ q := Nat.lt_succ_iff.mp m.1.isLt
              omega
            show pl j pp
              = CompleteLoopTreeInf.ext (φ q)
                  (fun ν => pl j (emb (φ q) ν)) pp
            rw [ext_cut _ hple]
            rfl
        rw [← hain2]
        exact (hpl j (emb (φ q) m)).2 hk
      · have h1 := hlowcut j (φ q) (cutN (φ q) n hq.le)
        rwa [show emb (φ q) (cutN (φ q) n hq.le) = n from rfl] at h1
      · intro m
        exact ((hl0 j _).trans_le (hlowcut j (φ q) m)).le
      · intro m
        exact ((hnb (φ q) m).consumption j).2
    · have hσ1 : 1 < W.σ j :=
        lt_of_le_of_ne (le_of_not_gt hσj) (Ne.symm (hb.σ_ne_one j))
      have hcatch := CompleteLoopTreeCatch.catch_limit (E := houseA W cT) (σ := W.σ j)
        rfl hσ1
        (fun m => mul_pos (pow_pos (hb.reg.β_pos j) _) (h.pr_pos m))
        (mul_nonneg (hb.x0_nonneg j) hb.reg.K0_pos.le)
        (by show (0:ℝ) ≤ 1 - W.P.δ; linarith [hb.δ_lt_one])
        hφ
        (rT := fun T => (nums (W.cut T cT) plain (zT T)).1)
        (yT := fun T => (nums (W.cut T cT) plain (zT T)).2)
        (aT := fun T => aT T j)
        (fun T m => ((hnb T m).returns).1)
        (fun T m => (hyl0 j).trans ((hnb T m).income j).1)
        (fun T => (hv T).best j)
        hrTend (fun m => hyTend j m) (fun m => ha j m)
        (hpl j) (hl0 j) (fun T m => hlowR j T m) (hQ j)
      exact hcatch.2.1 n
  refine ⟨zT, aT, φ, z, a, hφ, fun T => ⟨hyp T, hv T, hs T, hnb T⟩, fun n i => ?_, ha, hband, hcapband, hzB, hfull, hmem, hlohi, hzbox', hclear, hbuild, fun n => hzbox' n 2, fun n => hzbox' n 3,
    hrTend, hyTend, hlim, hpos, pl, low, hpl, hl0, hlowcut, hlowR, fun j => ⟨Q j, hQ j⟩⟩
  refine (hzc n i).congr' ?_
  filter_upwards [hev n] with q hq
  show clampR _ _ _ = _; rw [ext_cut _ hq.le]; exact clampR_eq (hmem _ (cutN (φ q) n hq.le) hq i)
/-- **The slopes pass to the limit at mixed curvature
(PROVED).** `slopesA_of_limit` with `NodeBoundsM` in place of
`NodeBoundsA`; the proof reads only the slopes component of
the bounds, so no consumption floor is spent here. -/
theorem slopesM_of_limit {zT : ∀ T, Plan (Hist S T)} {aT : ∀ T, I → Hist S T → ℝ}
    {φ : ℕ → ℕ} {z : Plan (IHist S)} {a : I → IHist S → ℝ} (hφ : StrictMono φ)
    (hT : ∀ T, VHypTA (W.cut T cT) lbar M ch (fun _ => m0) ∧ VoteEq (W.cut T cT) plain (zT T) (aT T) ∧ Slopes (W.cut T cT) plain (zT T) (aT T) ∧
      ∀ n, NodeBoundsM (W.cut T cT) lbar m0 M c ch (zT T) (aT T) n)
    (hzext : ∀ n i, Tendsto (fun q => ext (φ q) (fun m => zT (φ q) m i) n) atTop (𝓝 (z n i)))
    (ha : ∀ j n, Tendsto (fun q => ext (φ q) (aT (φ q) j) n) atTop (𝓝 (a j n)))
    (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) (hzB : z ∈ ZBox (W.full cT) M ch)
    (hfull : VHypTA (W.full cT) lbar M ch (fun _ => m0))
    (hmem : ∀ T (m : Hist S T), m.1.val < T → ∀ i, zT T m i ∈ Set.Icc (W.zlo m0 cT (emb T m) i) (W.zhi M ch (emb T m) i))
    (hlohi : ∀ n i, W.zlo m0 cT n i ≤ W.zhi M ch n i)
    (hzbox : ∀ n i, z n i ∈ Set.Icc (W.zlo m0 cT n i) (W.zhi M ch n i))
    (hpos : ∀ j n, 0 < cN (houseA W cT) (W.r cT z) (W.y cT z) j (a j) n)
    (hm0 : 0 < m0) : W.Slopes cT z a := by
  set lo := W.zlo m0 cT; set hi := W.zhi M ch; set zc : ℕ → Plan (IHist S) := fun q n i => clampR (lo n i) (hi n i) (ext (φ q) (fun m => zT (φ q) m i) n) with hzcdef
  set ac : ℕ → I → IHist S → ℝ := fun q j => ext (φ q) (aT (φ q) j) with hacdef; set ρ : IHist S → ℝ → ℝ := hold (fun _ => m0) M
  have hev : ∀ (n : IHist S) (d : ℕ), ∀ᶠ q in atTop, n.1 + d < φ q := fun n d => eventually_atTop.2 ⟨n.1 + d + 1, fun q hq => lt_of_lt_of_le (show n.1 + d < q by omega) (hφ.id_le q)⟩
  have hzc : ∀ n i, Tendsto (fun q => zc q n i) atTop (𝓝 (z n i)) := fun n i => by
    have hcl : Continuous (clampR (lo n i) (hi n i)) := continuous_const.max (continuous_id.min continuous_const); have h1 := (hcl.tendsto _).comp (hzext n i); rwa [clampR_eq (hzbox n i)] at h1
  have hzct : Tendsto zc atTop (𝓝 z) := tendsto_pi_nhds.2 fun n => tendsto_pi_nhds.2 fun i => hzc n i; have hzcB : ∀ q, zc q ∈ ZBox (W.full cT) M ch := fun q n => by
    have hb' : ∀ i, zc q n i ∈ Set.Icc (lo n i) (hi n i) := fun i => clampR_mem (hlohi n i) _; exact ⟨⟨hm0.le.trans (hb' 0).1, (hb' 0).2⟩, hb' 1, hb' 2, hb' 3⟩
  have hbandq : ∀ q n, m0 ≤ zc q n 0 ∧ zc q n 0 ≤ M := fun q n => clampR_mem (hlohi n 0) _
  have hhere : ∀ q (m : Hist S (φ q)), m.1.val < φ q → ∀ i, zc q (emb (φ q) m) i = zT (φ q) m i := fun q m hm i => by
    show clampR (lo _ i) (hi _ i) (ext (φ q) (fun m => zT (φ q) m i) (emb (φ q) m)) = _; rw [ext_emb, clampR_eq (hmem _ m hm i)]
  have hAg' : ∀ q (m : Hist S (φ q)), m.1.val < φ q → Agree (zT (φ q)) (zc q) m0 M m := fun q m hm => ⟨hhere q m hm, ⟨(hmem _ m hm 0).1, (hmem _ m hm 0).2⟩, fun p hp => by
      have hr : m.1.val = p.1.val + 1 := (histTree S (φ q)).rank_par _ _ hp; have hp' : p.1.val < φ q := by omega
      exact ⟨hhere q p hp', (hmem _ p hp' 0).1, (hmem _ p hp' 0).2⟩⟩
  have hAg : ∀ q (n : IHist S) (hq : n.1 < φ q), Agree (zT (φ q)) (zc q) m0 M (cutN (φ q) n hq.le) := fun q n hq => hAg' q _ hq
  have hzw : Tendsto zc atTop (𝓝[ZBox (W.full cT) M ch] z) := tendsto_nhdsWithin_iff.2 ⟨hzct, Eventually.of_forall hzcB⟩
  have hnums := ((nums_contA (MM := M) hfull).continuousWithinAt hzB).tendsto.comp hzw; have hN1 : ∀ m, Tendsto (fun q => (nums (W.full cT) ρ (zc q)).1 m)
      atTop (𝓝 ((nums (W.full cT) ρ z).1 m)) := fun m => tendsto_pi_nhds.1 ((continuous_fst.tendsto _).comp hnums) m
  have hN2 : ∀ j m, Tendsto (fun q => (nums (W.full cT) ρ (zc q)).2 j m)
      atTop (𝓝 ((nums (W.full cT) ρ z).2 j m)) := fun j m => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp hnums) j) m
  have hkN : ∀ m, Tendsto (fun q => kN (W.full cT) ρ (zc q) m)
      atTop (𝓝 (kN (W.full cT) ρ z m)) := fun m => ((continuousOn_univ.1 (kN_contA (V := W.full cT) (ψ := fun _ => m0) (M := M) m)).tendsto z).comp hzct
  have hcap : ∀ m, Tendsto (fun q => cap (W.full cT) (zc q) m)
      atTop (𝓝 (cap (W.full cT) z m)) := fun m => ((continuousOn_univ.1 (cap_contA (V := W.full cT) m)).tendsto z).comp hzct
  have hain : ∀ (u : I → ℝ → ℝ) j m, Tendsto (fun q => ain (frame (W.full cT) u) j (ac q j) m)
      atTop (𝓝 (ain (frame (W.full cT) u) j (a j) m)) := fun u j m => by
    unfold ain; rcases (frame (W.full cT) u).tr.par m with _ | p
    · exact tendsto_const_nhds
    · exact ha j p
  have hKp : ∀ m, 0 < kN (W.full cT) ρ z m := fun m => kN_posA hfull z m; have hCp : ∀ m, 0 < cap (W.full cT) z m := fun m => cap_posA hfull hzB m
  have hxNρ : ∀ m j, Tendsto (fun q => xN (W.full cT) ρ (zc q) (ac q) m j)
      atTop (𝓝 (xN (W.full cT) ρ z a m j)) := fun m j => (hain _ j m).div (hkN m) (hKp m).ne'
  obtain ⟨ex, emu, eds, edi⟩ := marg_hold_plain (W := W) (c := cT) (a := a) hband; have hxN : ∀ m j, Tendsto (fun q => xN (W.full cT) plain (zc q) (ac q) m j)
      atTop (𝓝 (xN (W.full cT) plain z a m j)) := fun m j => by
    have h1 := hxNρ m j; rw [ex] at h1; exact h1.congr fun q => congrArg (fun f => f m j) (marg_hold_plain (W := W) (c := cT) (z := zc q) (a := ac q) (hbandq q)).1
  have hcN : ∀ j m, Tendsto (fun q => cN (frame (W.full cT) fun j => crraUtility ((W.full cT).σ j)) (nums (W.full cT) ρ (zc q)).1 (nums (W.full cT) ρ (zc q)).2 j (ac q j) m)
      atTop (𝓝 (cN (frame (W.full cT) fun j => crraUtility ((W.full cT).σ j)) (nums (W.full cT) ρ z).1 (nums (W.full cT) ρ z).2 j (a j) m)) := fun j m =>
    (((hN1 m).mul (hain _ j m)).add (hN2 j m)).sub (ha j m)
  have hcNp : ∀ j m, 0 < cN (frame (W.full cT) fun j => crraUtility ((W.full cT).σ j)) (nums (W.full cT) ρ z).1 (nums (W.full cT) ρ z).2 j (a j) m := fun j m => by
    rw [(nums_hold_plain (V := W.full cT) (ψ := fun _ => m0) (M := M) (z := z) fun n _ => hband n).1]
    exact hpos j m
  have hmu : ∀ j m, Tendsto (fun q => mu (W.full cT) plain (zc q) (ac q) j m)
      atTop (𝓝 (mu (W.full cT) plain z a j m)) := fun j m => by
    have h1 : Tendsto (fun q => mu (W.full cT) ρ (zc q) (ac q) j m)
        atTop (𝓝 (mu (W.full cT) ρ z a j m)) := tendsto_const_nhds.mul ((hcN j m).rpow_const (Or.inl (hcNp j m).ne'))
    rw [emu] at h1
    exact h1.congr fun q => congrArg (fun f => f j m) (marg_hold_plain (W := W) (c := cT) (z := zc q) (a := ac q) (hbandq q)).2.1
  have hdS : ∀ m j, Tendsto (fun q => dSplit (W.full cT) plain (zc q) (ac q) m j)
      atTop (𝓝 (dSplit (W.full cT) plain z a m j)) := fun m j => (hmu j m).mul (tendsto_const_nhds.sub (hxN m j))
  have hmpc : ∀ m, Tendsto (fun q => mpc (W.full cT) ρ (zc q) m)
      atTop (𝓝 (mpc (W.full cT) ρ z m)) := fun m => tendsto_const_nhds.mul
      (((hfull.mreg.bs_cont.continuousAt (Ioi_mem_nhds (hKp m))).tendsto.comp (hkN m)).mul ((hcap m).rpow_const (Or.inl (hCp m).ne')))
  have hmInc : ∀ m j, Tendsto (fun q => mInc (W.full cT) plain (zc q) (ac q) m j)
      atTop (𝓝 (mInc (W.full cT) plain z a m j)) := fun m j => by
    have h1 : Tendsto (fun q => mInc (W.full cT) ρ (zc q) (ac q) m j)
        atTop (𝓝 (mInc (W.full cT) ρ z a m j)) := ((hxNρ m j).mul ((((tendsto_const_nhds.sub ((hzc m 2).mul tendsto_const_nhds)).mul (hmpc m)).add
        ((tendsto_const_nhds.mul (hmpc m)).sub tendsto_const_nhds)))).add
        (tendsto_const_nhds.mul (((tendsto_const_nhds.sub ((tendsto_const_nhds.sub (hzc m 2)).mul tendsto_const_nhds)).mul (hmpc m))))
    have hp : ∀ (w : Plan (IHist S)) (bb : I → IHist S → ℝ), (∀ n, m0 ≤ w n 0 ∧ w n 0 ≤ M) → mInc (W.full cT) ρ w bb = mInc (W.full cT) plain w bb := fun w bb hw => by
      funext k j
      unfold mInc mpc; rw [(marg_hold_plain (W := W) (c := cT) (a := bb) hw).1, kN_plain (V := W.full cT) fun n _ => hw n]
    simp only [hp _ _ (hbandq _), hp _ _ hband] at h1
    exact h1
  have hdI : ∀ m j, Tendsto (fun q => W.dInv cT plain (zc q) (ac q) m j)
      atTop (𝓝 (W.dInv cT plain z a m j)) := fun m j => (((hmu j m).mul (hxN m j)).neg).add
      (tendsto_finsetSum _ fun s _ => ((hmu j (ich m s)).mul (hmInc (ich m s) j)).div_const _)
  have hwt : ∀ m j, Tendsto (fun q => (W.rl m).weights (xN (W.full cT) plain (zc q) (ac q) m) j)
      atTop (𝓝 ((W.rl m).weights (xN (W.full cT) plain z a m) j)) := fun m j => ((W.keep.cont hfull.weights_cont m j).tendsto _).comp
      (tendsto_pi_nhds.2 fun j => hxN m j)
  have hcut : ∀ (n : IHist S) q (hq : n.1 < φ q), xN (W.full cT) plain (zc q) (ac q) n = xN (W.cut (φ q) cT) plain (zT (φ q)) (aT (φ q)) (cutN (φ q) n hq.le) ∧
      dSplit (W.full cT) plain (zc q) (ac q) n = dSplit (W.cut (φ q) cT) plain (zT (φ q)) (aT (φ q)) (cutN (φ q) n hq.le) := fun n q hq => by
      have e1 := (marg_hold_plain (W := W) (c := cT) (a := ac q) (hbandq q)).1; have e3 := (marg_hold_plain (W := W) (c := cT) (a := ac q) (hbandq q)).2.2.1
      exact ⟨by rw [← e1]; funext j; exact xN_loc (hAg q n hq) j, by rw [← e3]; funext j; exact dSplit_loc (hAg q n hq) hq j⟩
  have hcutI : ∀ (n : IHist S) q (hq : n.1 + 1 < φ q), W.dInv cT plain (zc q) (ac q) n = dInv (W.cut (φ q) cT) plain (zT (φ q)) (aT (φ q)) (cutN (φ q) n (by omega)) := fun n q hq => by
    have e4 := (marg_hold_plain (W := W) (c := cT) (a := ac q) (hbandq q)).2.2.2; rw [← e4]; funext j; exact dInv_loc (n := cutN (φ q) n (by omega)) hq (hAg q n (by omega)) (fun s => hAg' q _ (by
        show (CompleteLoopRepairRisk.child (cutN (φ q) n (by omega)) (by show n.1 < φ q; omega) s).1.val < φ q; exact hq)) j
  refine ⟨fun n G hG hp => ?_, fun n G hG hp => ?_, fun n G hG hp => ?_, fun n G hG hp => ?_⟩
  · refine lim_of_ev (hzc n 2) ?_
    filter_upwards [hev n 0, decisive_ev (hwt n) hG, (eventually_all_finset G).2 fun i hi => (hdS n i).eventually (lt_mem_nhds (hp i hi))] with q hq hd hgain
    have hq' : n.1 < φ q := by omega
    obtain ⟨e1, e2⟩ := hcut n q hq'; refine Eq.trans (hhere q (cutN (φ q) n hq'.le) hq' 2) ?_; rw [e1] at hd; exact (hT (φ q)).2.2.1.split_up _ G hd fun i hi => by rw [← e2]; exact hgain i hi
  · refine lim_of_ev (hzc n 2) ?_
    filter_upwards [hev n 0, decisive_ev (hwt n) hG, (eventually_all_finset G).2 fun i hi => (hdS n i).eventually (gt_mem_nhds (hp i hi))] with q hq hd hgain
    have hq' : n.1 < φ q := by omega
    obtain ⟨e1, e2⟩ := hcut n q hq'; refine Eq.trans (hhere q (cutN (φ q) n hq'.le) hq' 2) ?_; rw [e1] at hd; exact (hT (φ q)).2.2.1.split_down _ G hd fun i hi => by rw [← e2]; exact hgain i hi
  · refine lim_of_ev (hzc n 3) ?_
    filter_upwards [hev n 1, decisive_ev (hwt n) hG, (eventually_all_finset G).2 fun i hi => (hdI n i).eventually (lt_mem_nhds (hp i hi))] with q hq hd hgain
    have hq' : n.1 < φ q := by omega
    obtain ⟨e1, -⟩ := hcut n q hq'; refine Eq.trans (hhere q (cutN (φ q) n hq'.le) hq' 3) ?_; rw [e1] at hd; exact (hT (φ q)).2.2.1.invest_up _ G hd fun i hi => by
      rw [← hcutI n q hq]; exact hgain i hi
  · refine lim_of_ev (hzc n 3) ?_
    filter_upwards [hev n 1, decisive_ev (hwt n) hG, (eventually_all_finset G).2 fun i hi => (hdI n i).eventually (gt_mem_nhds (hp i hi))] with q hq hd hgain
    have hq' : n.1 < φ q := by omega
    obtain ⟨e1, -⟩ := hcut n q hq'; refine Eq.trans (hhere q (cutN (φ q) n hq'.le) hq' 3) ?_; rw [e1] at hd; exact (hT (φ q)).2.2.1.invest_down _ G hd fun i hi => by
      rw [← hcutI n q hq]; exact hgain i hi
omit [DecidableEq S] [Nonempty S] in
/-- **Best plans pass to the limit at mixed curvature
(PROVED).** Below log by `best_below_of_limit_mixed`, above log
by `CompleteLoopTreeCatch.catch_limit` read in the `valN`
form: at positive consumption `uE` is `crraUtility` away from
log, by `uE_eq`. -/
theorem bestM_of_limit [Nonempty I] (h : InfOK W lbar k)
    (hb : VoteBaseA W.toVData lbar)
    {zT : ∀ T, Plan (Hist S T)} {aT : ∀ T, I → Hist S T → ℝ}
    {φ : ℕ → ℕ} {z : Plan (IHist S)} {a : I → IHist S → ℝ}
    (hφ : StrictMono φ)
    (hT : ∀ T, VHypTA (W.cut T cT) lbar M ch (fun _ => m0) ∧
      VoteEq (W.cut T cT) plain (zT T) (aT T) ∧
      Slopes (W.cut T cT) plain (zT T) (aT T) ∧
      ∀ n, NodeBoundsM (W.cut T cT) lbar m0 M c ch (zT T) (aT T) n)
    (hrTend : ∀ n, Tendsto
      (fun q => ext (φ q) (nums (W.cut (φ q) cT) plain (zT (φ q))).1 n)
      atTop (𝓝 (W.r cT z n)))
    (hyTend : ∀ j n, Tendsto
      (fun q => ext (φ q)
        ((nums (W.cut (φ q) cT) plain (zT (φ q))).2 j) n)
      atTop (𝓝 (W.y cT z j n)))
    (ha : ∀ j n, Tendsto (fun q => ext (φ q) (aT (φ q) j) n)
      atTop (𝓝 (a j n)))
    (hpos : ∀ j n, 0 < cN (houseA W cT) (W.r cT z) (W.y cT z) j (a j) n)
    {pl low : I → IHist S → ℝ}
    (hpl : ∀ j, Limits (houseA W cT) j (pl j))
    (hl0 : ∀ j n, 0 < low j n)
    (hlowcut : ∀ j T n, low j (emb T n) ≤
      cN (frame (W.cut T cT) fun j => crraUtility ((W.cut T cT).σ j))
        (nums (W.cut T cT) plain (zT T)).1
        (nums (W.cut T cT) plain (zT T)).2 j
        (fun m => pl j (emb T m)) n)
    (hlowR : ∀ j T n, low j (emb T n) ≤
      (nums (W.cut T cT) plain (zT T)).1 n
        * ain (houseA W cT) j (pl j) (emb T n)
        + (nums (W.cut T cT) plain (zT T)).2 j n - pl j (emb T n))
    (hQ : ∀ j, ∃ Q, Tendsto (fun N => dsum N fun n =>
      (houseA W cT).π j n * low j n ^ (1 - W.σ j)) atTop (𝓝 Q))
    (hyl0 : ∀ j, 0 ≤ W.lq * yLow W.toVData lbar m0 c j) :
    ∀ j b, Limits (houseA W cT) j b →
      (∀ n, 0 < cN (houseA W cT) (W.r cT z) (W.y cT z) j b n) →
      ∀ ε > 0, ∀ᶠ N in atTop,
        valN (atNum (houseA W cT) (W.r cT z) (W.y cT z)) 0 j b N
        ≤ valN (atNum (houseA W cT) (W.r cT z) (W.y cT z)) 0 j (a j) N
          + ε := by
  classical
  intro j b hbl hbpos ε hε
  by_cases hσj : W.σ j < 1
  · exact best_below_of_limit_mixed h hb hφ hT hrTend hyTend ha hpos
      hpl hl0 hlowcut hyl0 j hσj b hbl hbpos ε hε
  · have hσ1 : 1 < W.σ j :=
      lt_of_le_of_ne (le_of_not_gt hσj) (Ne.symm (hb.σ_ne_one j))
    obtain ⟨Q, hQj⟩ := hQ j
    have hcatch := CompleteLoopTreeCatch.catch_limit (E := houseA W cT) (σ := W.σ j)
      rfl hσ1
      (fun m => mul_pos (pow_pos (hb.reg.β_pos j) _) (h.pr_pos m))
      (mul_nonneg (hb.x0_nonneg j) hb.reg.K0_pos.le)
      (by show (0:ℝ) ≤ 1 - W.P.δ; linarith [hb.δ_lt_one])
      hφ
      (rT := fun T => (nums (W.cut T cT) plain (zT T)).1)
      (yT := fun T => (nums (W.cut T cT) plain (zT T)).2)
      (aT := fun T => aT T j)
      (fun T m => ((hT T).2.2.2 m).returns.1)
      (fun T m => (hyl0 j).trans (((hT T).2.2.2 m).income j).1)
      (fun T => (hT T).2.1.best j)
      hrTend (fun m => hyTend j m) (fun m => ha j m)
      (hpl j) (hl0 j) (fun T m => hlowR j T m) hQj
    have hval : ∀ (p : IHist S → ℝ),
        (∀ n, 0 < cN (houseA W cT) (W.r cT z) (W.y cT z) j p n) →
        ∀ N, valN (atNum (houseA W cT) (W.r cT z) (W.y cT z)) 0 j p N
          = dsum N (fun n => (houseA W cT).π j n
              * crraUtility (W.σ j)
                (cN (houseA W cT) (W.r cT z) (W.y cT z) j p n)) :=
      fun p hp N => dsum_congr fun n _ => by
        show (houseA W cT).π j n
            * uE (W.σ j) (cN (houseA W cT) (W.r cT z) (W.y cT z) j p n)
          = _
        rw [uE_eq (hp n)]
        unfold uAny
        rw [ite_eq_right (hb.σ_ne_one j)]
    filter_upwards [hcatch.2.2 b hbl hbpos ε hε] with N hN
    rw [hval b hbpos N, hval (a j) (hpos j) N]
    exact hN

end ForeverMixed

section Assembly

variable {D : VData I κ J} {lbar : ℝ} {k : ℕ}

/-- **A vote equilibrium with no last date at mixed curvature,
a household may not work (PROVED)**, under `PatientOrWork`:
curvatures on both sides of one, `0 < σ j`, `σ j ≠ 1`, labour
may be zero where patience pays. Composed from
`bandsM_of_voteBaseA`, `limitM_from`, `bestM_of_limit`,
`slopesM_of_limit` and `voteEqA_of_slopes`, by name, as
`below_log_in_band` composes its pieces. The levy rule is not
chosen here; `loop_mixed` joins the chain. -/
theorem mixed_in_band [Nonempty I] (b : VoteBaseA D lbar)
    (hpat : PatientOrWork D) (k : ℕ) :
    ∃ m0 M cT ch, 0 < m0 ∧ 0 < cT ∧
      ∀ (S : Type u) [Fintype S] [DecidableEq S] [Nonempty S]
        (W : VInf S I κ J), W.toVData = D → InfOK W lbar k →
        ∃ z a, VoteEqA W cT z a ∧
          (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
          (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧
          ∀ n, baseN (W.full cT) z n ≤ topN (W.full cT) plain z n := by
  obtain ⟨m0, M, c, cT, ch, B⟩ := bandsM_of_voteBaseA b k
  have hm0 : 0 < m0 := B.2.2.1
  have hcT : 0 < cT := B.2.2.2.2.2.1.trans_le B.2.2.2.2.2.2.1
  refine ⟨m0, M, cT, ch, hm0, hcT, fun S _ _ _ W hW h => ?_⟩
  subst hW
  obtain ⟨zT, aT, φ, z, a, hφ, hT, hzext, ha, hband, hcapband, hzB,
    hfull, hmem, hlohi, hzbox, hclear, hbuild, hsplit, hshare,
    hrTend, hyTend, hlim, hpos, pl, low, hpl, hl0, hlowcut, hlowR,
    hQ⟩ := limitM_from h B hpat
  have hyl0 : ∀ j, 0 ≤ W.lq * yLow W.toVData lbar m0 c j := fun j => by
    by_cases hl : 0 < W.ℓ j
    · exact (mul_pos W.keep.lq_pos (B.2.2.2.2.2.2.2.1 j hl)).le
    · have hℓ0 : W.ℓ j = 0 :=
        le_antisymm (le_of_not_gt hl) (b.ℓ_nonneg j)
      simp [yLow, hℓ0]
  have hbest := bestM_of_limit h b hφ hT hrTend hyTend ha hpos
    hpl hl0 hlowcut hlowR hQ hyl0
  have hslopes := slopesM_of_limit hφ hT hzext ha hband hzB hfull
    hmem hlohi hzbox hpos hm0
  have hv := voteEqA_of_slopes b h hfull hzB hband hm0 B.2.2.2.1
    hlim hpos hbest hclear hbuild hsplit hshare hslopes
  refine ⟨z, a, hv, hband, hcapband, fun n => ?_⟩
  have h1 := base_le_topA hfull hzB n
  rwa [topN_plain (V := W.full cT) (ψ := fun _ => m0) (M := M)
    (fun n _ => hband n) (inner_full n)] at h1

section LoopMixed

open InstitutionalAccessControl CompleteLoopRepairRisk
  CompleteLoopRepairTree CompleteLoopRepairLedger
  CompleteLoopRepairInfinite CompleteLoopVoteTreeChain
  CompleteLoopVoteTight CompleteLoopVoteTreeOwners

variable {St : Type u} [Fintype St] {e : St → Disturbance}
  {x0 : InstitutionalState} {f : LevyRule St}
  {P : List St → St → ℝ} {u : ℝ}

/-- **The complete loop with no last date at mixed curvature,
a household may not work (PROVED)**, under `PatientOrWork`.
The chain is `node_links` at curvature two joined by
`node_chain`, as in `loop_below_log`; the equilibrium is
`mixed_in_band`. Uniqueness and long-run ownership shares are
not claimed. -/
theorem loop_mixed [DecidableEq St] [Nonempty St] [Nonempty I]
    (b : VoteBaseA D lbar) (hpat : PatientOrWork D) (hu : 0 ≤ u)
    (hx0 : InstitutionalViability x0)
    (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hlev : ∀ n : IHist St,
      (levyAt e x0 f (ihl n) : ℝ) * u ≤ lbar)
    (hrow : ∀ n, row (itree St)
      (fun n => switchAt e x0 f (ihl n)) n ≤ k) :
    ∃ (m0 M cT ch : ℝ) (z : Plan (IHist St))
      (a : I → IHist St → ℝ), 0 < m0 ∧ 0 < cT ∧
      CompleteA e x0 f P D u cT z a ∧
      (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
      ∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch := by
  obtain ⟨m0, M, cT, ch, hm0, hcT, H⟩ := mixed_in_band b hpat k
  obtain ⟨z, a, hv, hband, hcap, hbase⟩ :=
    H St (onTree e x0 f P D u) rfl (onTree_ok hu hP hP1 hlev hrow)
  set V' := voteOn (itree St) ihl e x0 f P (sigD D fun _ => 2) u
    fun _ => cT
  have hb2 := voteBase_two b
  have hK : ∀ n, 0 < kN V' plain z n := fun n => by
    unfold kN
    rcases V'.tr.par n with _ | p
    · show 0 < D.P.K0; exact hb2.reg.K0_pos
    · exact hm0.trans_le (hband p).1
  have hC : ∀ n, 0 < cap V' z n := fun n => by
    unfold cap
    rcases V'.tr.par n with _ | p
    · exact CompleteLoopRationed.capTot_pos hb2.reg
    · exact hcT.trans_le (hcap p).1
  have hkept : Kept V' z a :=
    ⟨hv.limits, hv.pos, hv.clear, hv.build, hv.split_mem,
      hv.share_mem⟩
  have hn := node_links hb2 (fun n => mul_nonneg (Nat.cast_nonneg _) hu)
    hlev hkept hK hC fun n _ => hbase n
  obtain ⟨hch, hsp⟩ := node_chain (D := D) (cl := fun _ => cT)
    (infinite_follows hP) hx0
    ⟨hv.limits, hv.pos, hv.clear, hv.build, hv.split_mem,
      hv.share_mem⟩
    fun n => by
      obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := hn n
      exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩
  exact ⟨m0, M, cT, ch, z, a, hm0, hcT, ⟨hv, hch, hsp⟩, hband, hcap⟩

end LoopMixed

end Assembly
section WitnessMixed

open InstitutionalAccessControl CompleteLoopRepairRisk
  CompleteLoopRepairTree CompleteLoopRepairLedger
  CompleteLoopRepairInfinite CompleteLoopVoteTreeChain
  CompleteLoopVoteTight CompleteLoopVoteTreeOwners
  CompleteLoopVoteTreeHours CompleteLoopTreeRangeWitness
  CompleteLoopVoteTreeWitness

/-- The yearly town at mixed curvature with an owner who does
not work: household `0` works, curvature `1 / 2`, labour `1`,
no starting claims; household `1` does not work, curvature
`3 / 2`, labour `0`, all the starting claims. Patience of the
owner is `(47 / 50) * (23 / 25) ^ (-1 / 2) < 1`, since
`(47 / 50) ^ 2 = 2209 / 2500 < 23 / 25`. -/
noncomputable def mixedOwnerYearD : VData (Fin 2) (Fin 1) (Fin 1) :=
  { sigD CompleteLoopVoteTreeWitness.yearD ![1 / 2, 3 / 2] with
    ℓ := ![1, 0]
    x0 := ![0, 1] }

/-- **Witness: the yearly town at mixed curvature, an owner who
does not work, finite and with no last date (PROVED).** Levy at
most `1 / 50`, at most one closure in a row: one band serves
every nonempty finite tree by `bandsM_of_voteBaseA` applied by
name, and the complete loop with no last date holds by
`loop_mixed` applied by name, under `PatientOrWork` checked at
the numbers. -/
theorem witness_mixed_owner :
    (∃ m0 M c cT ch,
      BandsM.{0} mixedOwnerYearD (1 / 50) 1 m0 M c cT ch) ∧
    (∃ (m0 M cT ch : ℝ) (z : Plan (IHist Bool))
      (a : Fin 2 → IHist Bool → ℝ), 0 < m0 ∧ 0 < cT ∧
      CompleteA shock canonicalInstitutionalState
        (tightRule canonicalInstitutionalState) cutP
        mixedOwnerYearD (1 / 10000) cT z a ∧
      (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
      (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch)) ∧
    mixedOwnerYearD.ℓ 1 = 0 ∧ mixedOwnerYearD.x0 1 = 1 ∧
    mixedOwnerYearD.σ 0 = 1 / 2 ∧ mixedOwnerYearD.σ 1 = 3 / 2 ∧
    PatientOrWork mixedOwnerYearD := by
  have hb : VoteBaseA mixedOwnerYearD (1 / 50) :=
    { VoteBaseA.of_voteBase CompleteLoopVoteTreeWitness.yearD_base with
      σ_pos := fun j => by
        fin_cases j <;> simp [mixedOwnerYearD, sigD]
      σ_ne_one := fun j => by
        fin_cases j <;> norm_num [mixedOwnerYearD, sigD]
      ℓ_nonneg := fun j => by
        fin_cases j <;> simp [mixedOwnerYearD]
      ℓ_sum := by simp [mixedOwnerYearD, Fin.sum_univ_two]
      x0_nonneg := fun j => by
        fin_cases j <;> simp [mixedOwnerYearD]
      x0_sum := by simp [mixedOwnerYearD, Fin.sum_univ_two]
      able := fun j => by
        fin_cases j
        · exact Or.inl (by simp [mixedOwnerYearD])
        · exact Or.inr (by simp [mixedOwnerYearD]) }
  have hpat : PatientOrWork mixedOwnerYearD := fun j => by
    fin_cases j
    · exact Or.inl (by simp [mixedOwnerYearD])
    · refine Or.inr ?_
      show mixedOwnerYearD.P.β 1
          * (1 - mixedOwnerYearD.P.δ) ^ (1 - mixedOwnerYearD.σ 1) < 1
      have hβ : mixedOwnerYearD.P.β 1 = 47 / 50 := by
        simp [mixedOwnerYearD, sigD,
          CompleteLoopVoteTreeWitness.yearD, scarceP, CompleteLoopCapitalRange.ordP]
      have hδ : mixedOwnerYearD.P.δ = 2 / 25 := by
        simp [mixedOwnerYearD, sigD,
          CompleteLoopVoteTreeWitness.yearD, scarceP, CompleteLoopCapitalRange.ordP]
      have hσ : mixedOwnerYearD.σ 1 = 3 / 2 := by
        simp [mixedOwnerYearD, sigD]
      rw [hβ, hδ, hσ]
      have h1 : (47 / 50 : ℝ) * (1 - 2 / 25) ^ (1 - 3 / 2 : ℝ)
          = (47 / 50) / Real.sqrt (23 / 25) := by
        rw [show (1 - 2 / 25 : ℝ) = 23 / 25 by norm_num,
          show (1 - 3 / 2 : ℝ) = -(1 / 2) by norm_num,
          Real.rpow_neg (by norm_num : (0:ℝ) ≤ 23 / 25),
          ← Real.sqrt_eq_rpow]
        field_simp
      rw [h1, div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
      rw [Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 47 / 50)]
      norm_num
  refine ⟨bandsM_of_voteBaseA.{0} hb 1, ?_,
    by simp [mixedOwnerYearD], by simp [mixedOwnerYearD],
    by simp [mixedOwnerYearD, sigD],
    by simp [mixedOwnerYearD, sigD], hpat⟩
  obtain ⟨m0, M, cT, ch, z, a, hm0, hcT, hcomp, hband, hcap⟩ :=
    loop_mixed (St := Bool) (e := shock)
      (x0 := canonicalInstitutionalState) (P := cutP)
      (u := 1 / 10000) (k := 1) hb hpat (by norm_num)
      canonical_institutional_viability
      (fun _ s => by cases s <;> norm_num [cutP])
      (fun _ => by norm_num [cutP]) tight_there.1 tight_there.2
  exact ⟨m0, M, cT, ch, z, a, hm0, hcT, hcomp, hband, hcap⟩

end WitnessMixed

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
#print axioms CoreBelowLogAble.crra_le_inv
#print axioms CoreBelowLogAble.mix_floor_mixed
#print axioms CoreBelowLogAble.held_mixed_able
#print axioms CoreBelowLogAble.vote_equilibrium_on_tree_mixed_able
#print axioms CoreBelowLogAble.node_boundsM
#print axioms CoreBelowLogAble.bands_sigM
#print axioms CoreBelowLogAble.bandsM_of_voteBaseA
#print axioms CoreBelowLogAble.safe_plan_mixed
#print axioms CoreBelowLogAble.return_ge_mixed
#print axioms CoreBelowLogAble.best_floor_at_node
#print axioms CoreBelowLogAble.best_below_of_limit_mixed
#print axioms CoreBelowLogAble.limitM_from
#print axioms CoreBelowLogAble.slopesM_of_limit
#print axioms CoreBelowLogAble.bestM_of_limit
#print axioms CoreBelowLogAble.mixed_in_band
#print axioms CoreBelowLogAble.loop_mixed
#print axioms CoreBelowLogAble.witness_mixed_owner
