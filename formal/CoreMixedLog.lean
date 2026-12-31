/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreBelowLogAble
/-!
# Curvature exactly one beside below and above log, finite and with no last date

`CoreBelowLogAble` proves the finite band `BandsM` and the complete
loop `loop_mixed` when every curvature is positive and not one, a
household may not work, and patience `PatientOrWork` pays with no
last date. This file adds curvature exactly one, where utility is
`log`, by `uAny` of `CoreLateMeals`. It does not delete `σ j ≠ 1`
from the old route: `crraUtility 1 x = 0` for every `x`, so that
route at one is hollow, `crra_one_hollow_NEGATIVE` below. Log is a
new branch, not a deleted hypothesis.

## Results
- PROVED `VoteBaseAny`, `VHypTAny`: the standing conditions with
  `0 < σ j` only. Conversions to `VoteBaseA` at curvatures not one,
  to `VoteBase` at curvature two, and from `VoteBaseA`.
- PROVED `VoteEqAny`, `BestAny`, `GainsAny`: the finite vote
  equilibrium with utility `uAny`, log at one. Where no curvature
  is one it is the old `VoteEq`, `voteEqAny_iff`.
- PROVED `first_order_any`, `gain_le_any`, `voteEqAny_of_slopes`:
  the first-order inequality, the gain bound and ballots from
  slopes at every positive curvature, log included, from
  `uAny_support`, which needs only `0 < σ`.
- PROVED `best_floor_at_node_any`: the consumption floor at one
  node for `0 < σ ≤ 1`, log included, against a safe rival.
- PROVED `best_floor_ge_one_any` and
  `best_floor_uniform_near_log`: a floor at or above log by
  utility comparison against a rival consuming at least `low`
  at every node, uniform for curvature in `[1, 2]`, where the
  above-log utility cap `1 / (σ - 1)` of `mix_floor_mixed`
  blows up as `σ` falls to one. The uniform floor is paid by
  `uAny_le_log`, the goods cap and the rival floor, not by that
  cap. Below log the floor is `best_floor_at_node_any`.
- PROVED `bandsAny_of_voteBaseAny`: one band serves every nonempty
  finite tree at mixed curvature with log allowed, a household may
  not work. The route perturbs log households from above,
  `1 + 1 / (q + 2)`, inside one envelope band found at
  curvature `3 / 2` for them, and takes a diagonal limit. Best
  plans pass by the first-order inequality, slopes by continuity
  of marginal utility at the uniform floor, ballots by
  `voteEqAny_of_slopes`. No patience condition is spent on a
  finite tree.
- PROVED `patient_automatic_le`: at `σ j ≤ 1` patience is
  automatic, log included, where it reads `β j < 1`. Above log it
  is a real condition, `patient_fails_above_NEGATIVE` and
  `patient_owner_NEGATIVE` as before.
- PROVED no last date and the complete loop at mixed curvature
  with log allowed, under `PatientOrWork` and the named `InfOK`:
  `mixed_log_in_band`, `loop_mixed_log`. Exact-curvature finite
  bands on cuts, then the cut diagonal of `limitM_from` with a
  third branch at log: positivity by `best_floor_at_node_any`,
  bestness by the stopped rival mixed with a small weight of the
  safe rival, the head cost `|log (1 - θ)| / (1 - β j)`, the `Qlog`
  tail and the goods cap, tail `β j < 1`. Below log and above log are the branches of
  `bestM_of_limit`, restated at `VoteBaseAny`.
- PROVED `witness_mixed_log_owner`: the yearly town, household `0`
  works at curvature `1 / 2` with no claims, household `1` does
  not work at curvature one, log, with all the claims: finite
  band and complete loop with no last date, by
  `bandsAny_of_voteBaseAny` and `loop_mixed_log` applied by name.
  This witness shows below log beside log in one economy. It does
  not show below, log and above in one economy; that is the
  general theorem, not this witness.
- NEGATIVE `crra_one_hollow_NEGATIVE`: `crraUtility 1 x = 0` for
  every `x`, and no constant floors `log` on positive consumption.
  Deleting `σ j ≠ 1` without the log branch proves nothing at
  one. Compare `no_able_no_floor_NEGATIVE`, reused by name: with
  neither labour nor claims the rival floor is exactly zero.

## Limits
- PARTIAL in named respects. First, the consumption floor inside
  `NodeBoundsM` remains worker-conditional and below-log
  conditional: at `ℓ j = 0` or `σ j ≥ 1` no pinned formula is
  recorded in the bounds structure. Positive consumption of a
  non-worker and of a log household is proved in the equilibrium,
  not recorded as a formula in the bounds. Second, the bands
  quantify over nonempty trees only, `[Nonempty Nd]`; the empty
  tree is excluded, not proved.
- `InfOK` is supplied and named with no last date, as in
  `loop_mixed`. Uniqueness, long-run ownership shares and the
  choice of levy rule are not claimed; each ballot changes one
  node's split or investment share at given later returns.

## Leak check
| Quantity | Paid by |
| --- | --- |
| Envelope band | PAID: `bands_sigM` at `VoteBaseA (sigD D t)`, `t j = 3 / 2` at log and `σ j` else; one set of constants serves every approximating curvature at most `t` |
| Uniform floor near log | PAID: `best_floor_uniform_near_log`; utility comparison against the carry rival at the least `lowAble` over the finite tree, `uAny_le_log`, goods cap `gTop`, weights `1 / (1 - β j)`; not the cap `1 / (σ - 1)`, which dies at one |
| Rival floor `lowAble` | PAID: `able`; worker by labour income at the wage floor, non-worker by carried starting claims; at `ℓ j = x0 j = 0` it is zero, `no_able_no_floor_NEGATIVE` |
| Best plans in the finite limit | PAID: `first_order_any` at each approximating curvature, passed to the limit at the uniform floor, then `uAny_support` at the limit curvature |
| Ballots in the finite limit | PAID: slopes pass by continuity of `c ^ (-σ)` at positive consumption, ballots close by `voteEqAny_of_slopes` |
| Capital band and node bounds | PAID: envelope constants and `node_bounds_any`; no `RangeIn` is claimed for `VoteEqAny` beyond the band the equilibrium is found in |
| Owner and log floor inside `NodeBoundsM` | NOWHERE: the bounds floor stays worker-conditional and below-log-conditional; PARTIAL in that named respect |
| Empty tree | NOWHERE: `[Nonempty Nd]` is in the bands; excluded, not proved |
| Patience above log | PAID: `PatientOrWork`, a hypothesis with no last date; at `σ j ≤ 1` it CANCELS, automatic by `patient_automatic_le`; above log it can fail |
| Safe rival with no last date | PAID: `safe_plan_any`; worker by least income, non-worker by carrying `q` close to `1 - δ` of starting claims; at log the discounted absolute log of the floor adds up by `dsum_abs_log_tendsto`, a discount between `β j` and one paying for the rank; the exponent-zero sum alone does not pay it |
| Limit positivity at log | PAID: `best_floor_at_node_any` against the safe rival on each cut |
| Bestness at log with no last date | PAID: stopped rival mixed with weight `θ` of the safe rival, head cost `|log (1 - θ)| / (1 - β j)`, `Qlog` tail, goods cap, tail `β j < 1` |
| Uniqueness, long-run shares, levy choice | NOWHERE: not claimed |
-/
namespace CoreMixedLog
open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopTree CompleteLoopTreeInf CompleteLoopVoteTree CompleteLoopVoteTreeHouse CrraGeneralSigma
  CompleteLoopNodeRange CompleteLoopVoteTreeRange CompleteLoopTreeRange
  CompleteLoopVoteTreeCut CompleteLoopVoteTreeBounds CompleteLoopVoteMarket
  CompleteLoopRationed CompleteLoopVoteNode CompleteLoopVoteTreeJoin
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par crraE crraE_eq dat dat_succ)
open CompleteLoopBorrowFloor CompleteLoopBorrowTree CompleteLoopBorrowForever
open CoreMargins (Best wt)
open CoreLateMeals CoreAnyCurvature CoreBelowLog CoreBelowLogForever CoreBelowLogAble
universe u
variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
variable {Nd : Type*} [Fintype Nd] [DecidableEq Nd]

/-! ## Standing conditions with log allowed -/

/-- **The conditions that do not mention a tree, log allowed.**
`BaseA` with `σ_ne_one` dropped; `σ_pos` stays. -/
structure BaseAny (D : VData I κ J) (lbar : ℝ) : Prop where
  reg : Regular D.P
  mreg : MktReg D.prod
  top : TopReg D.prod
  β_lt_one : ∀ j, D.P.β j < 1
  σ_pos : ∀ j, 0 < D.σ j
  ℓ_nonneg : ∀ j, 0 ≤ D.ℓ j
  ℓ_sum : ∑ j, D.ℓ j = 1
  δ_pos : 0 < D.P.δ
  δ_lt_one : D.P.δ < 1
  lbar_nonneg : 0 ≤ lbar
  tlo_nonneg : 0 ≤ D.tlo
  tlo_le : D.tlo ≤ D.thi
  thi_le_one : D.thi ≤ 1
  cap_ok : D.thi * lbar < D.prod.α
  wage_ok : (1 - D.tlo) * lbar < D.prod.ω

/-- **All conditions that do not mention a tree, log allowed.**
`VoteBaseA` with `σ_ne_one` dropped. -/
structure VoteBaseAny (D : VData I κ J) (lbar : ℝ) : Prop extends BaseAny D lbar where
  x0_nonneg : ∀ j, 0 ≤ D.x0 j
  able : ∀ j, 0 < D.ℓ j ∨ 0 < D.x0 j
  x0_sum : ∑ j, D.x0 j = 1
  work_nonneg : ∀ j C K, 0 < C → 0 < K → 0 ≤ D.work j C K
  work_sum : ∀ C K, 0 < C → 0 < K →
    ∑ j, D.work j C K = (1 - D.prod.α - D.prod.γ - D.prod.ω) * D.prod.Y C K
  dc_nonneg : 0 ≤ D.dc
  dc_lt_one : D.dc < 1
  bc_pos : 0 < D.bc
  quota : 1 / 2 ≤ D.rule.quota
  weights_cont : ∀ j, Continuous fun x => D.rule.weights x j

/-- **The standing conditions on a tree, log allowed.** `VHypTA`
with `σ_ne_one` dropped. -/
structure VHypTAny {Nd : Type*} (V : VTree Nd I κ J) (lbar M ch : ℝ) (ψ : Nd → ℝ) : Prop where
  reg : Regular V.P
  mreg : MktReg V.prod
  x0_nonneg : ∀ j, 0 ≤ V.x0 j
  x0_sum : ∑ j, V.x0 j = 1
  work_nonneg : ∀ j C K, 0 < C → 0 < K → 0 ≤ V.work j C K
  work_sum : ∀ C K, 0 < C → 0 < K →
    ∑ j, V.work j C K = (1 - V.prod.α - V.prod.γ - V.prod.ω) * V.prod.Y C K
  σ_pos : ∀ j, 0 < V.σ j
  ℓ_nonneg : ∀ j, 0 ≤ V.ℓ j
  able : ∀ j, 0 < V.ℓ j ∨ 0 < V.x0 j ∧ V.P.δ < 1
  ℓ_sum : ∑ j, V.ℓ j = 1
  δ_nonneg : 0 ≤ V.P.δ
  lam_nonneg : ∀ n, 0 ≤ V.lam n
  lam_le : ∀ n, V.lam n ≤ lbar
  kap_open : ∀ n, V.kap n = 0 ∨ V.kap n = 1
  pr_pos : ∀ n, 0 < V.pr n
  dc_nonneg : 0 ≤ V.dc
  dc_lt_one : V.dc < 1
  bc_pos : 0 < V.bc
  tlo_nonneg : 0 ≤ V.tlo
  tlo_le : V.tlo ≤ V.thi
  thi_le_one : V.thi ≤ 1
  cap_ok : V.thi * lbar < V.prod.α
  wage_ok : (1 - V.tlo) * lbar < V.prod.ω
  quota : 1 / 2 ≤ V.rule.quota
  weights_cont : ∀ j, Continuous fun x => V.rule.weights x j
  K0_le : V.P.K0 ≤ M
  ψ_pos : ∀ n, 0 < ψ n
  ψ_le : ∀ n, ψ n ≤ M
  le_ch : capTot V.P ≤ ch
  demand_ch : V.prod.D M ≤ ch
  cl_pos : ∀ n, 0 < V.cl n
  cl_le : ∀ n, V.cl n ≤ ch
  cl_demand : ∀ n, V.cl n ≤ V.prod.D (ψ n)
  floor_rent : ∀ n C K, cFl V n ≤ C → C ≤ ch → kFl V ψ n ≤ K → K ≤ M →
    V.bc * (V.cl n - (1 - V.dc) * C) ≤ V.prod.rn C K

/-- Away from log the old conditions give the new ones. -/
theorem VoteBaseAny.of_voteBaseA {D : VData I κ J} {lbar : ℝ}
    (b : VoteBaseA D lbar) : VoteBaseAny D lbar where
  reg := b.reg
  mreg := b.mreg
  top := b.top
  β_lt_one := b.β_lt_one
  σ_pos := b.σ_pos
  ℓ_nonneg := b.ℓ_nonneg
  ℓ_sum := b.ℓ_sum
  δ_pos := b.δ_pos
  δ_lt_one := b.δ_lt_one
  lbar_nonneg := b.lbar_nonneg
  tlo_nonneg := b.tlo_nonneg
  tlo_le := b.tlo_le
  thi_le_one := b.thi_le_one
  cap_ok := b.cap_ok
  wage_ok := b.wage_ok
  x0_nonneg := b.x0_nonneg
  able := b.able
  x0_sum := b.x0_sum
  work_nonneg := b.work_nonneg
  work_sum := b.work_sum
  dc_nonneg := b.dc_nonneg
  dc_lt_one := b.dc_lt_one
  bc_pos := b.bc_pos
  quota := b.quota
  weights_cont := b.weights_cont

/-- Changing curvatures keeps `VoteBaseAny`, at positive curvature. -/
theorem voteBaseAny_sig {D : VData I κ J} {lbar : ℝ} (b : VoteBaseAny D lbar)
    {s : I → ℝ} (hs : ∀ j, 0 < s j) : VoteBaseAny (sigD D s) lbar :=
  { b with σ_pos := hs }

/-- At curvatures not one, the new conditions give the old ones. -/
theorem voteBaseA_of_any_sig {D : VData I κ J} {lbar : ℝ} (b : VoteBaseAny D lbar)
    {s : I → ℝ} (hs : ∀ j, 0 < s j ∧ s j ≠ 1) : VoteBaseA (sigD D s) lbar where
  reg := b.reg
  mreg := b.mreg
  top := b.top
  β_lt_one := b.β_lt_one
  σ_pos := fun j => (hs j).1
  σ_ne_one := fun j => (hs j).2
  ℓ_nonneg := b.ℓ_nonneg
  ℓ_sum := b.ℓ_sum
  δ_pos := b.δ_pos
  δ_lt_one := b.δ_lt_one
  lbar_nonneg := b.lbar_nonneg
  tlo_nonneg := b.tlo_nonneg
  tlo_le := b.tlo_le
  thi_le_one := b.thi_le_one
  cap_ok := b.cap_ok
  wage_ok := b.wage_ok
  x0_nonneg := b.x0_nonneg
  able := b.able
  x0_sum := b.x0_sum
  work_nonneg := b.work_nonneg
  work_sum := b.work_sum
  dc_nonneg := b.dc_nonneg
  dc_lt_one := b.dc_lt_one
  bc_pos := b.bc_pos
  quota := b.quota
  weights_cont := b.weights_cont

/-- At curvature two, the new conditions give the core conditions. -/
theorem voteBase_two_any {D : VData I κ J} {lbar : ℝ} (b : VoteBaseAny D lbar) :
    VoteBase (sigD D fun _ => 2) lbar where
  reg := b.reg
  mreg := b.mreg
  top := b.top
  β_lt_one := b.β_lt_one
  σ_gt_one := fun _ => one_lt_two
  ℓ_nonneg := b.ℓ_nonneg
  ℓ_sum := b.ℓ_sum
  δ_pos := b.δ_pos
  δ_lt_one := b.δ_lt_one
  lbar_nonneg := b.lbar_nonneg
  tlo_nonneg := b.tlo_nonneg
  tlo_le := b.tlo_le
  thi_le_one := b.thi_le_one
  cap_ok := b.cap_ok
  wage_ok := b.wage_ok
  x0_nonneg := b.x0_nonneg
  able := b.able
  x0_sum := b.x0_sum
  work_nonneg := b.work_nonneg
  work_sum := b.work_sum
  dc_nonneg := b.dc_nonneg
  dc_lt_one := b.dc_lt_one
  bc_pos := b.bc_pos
  quota := b.quota
  weights_cont := b.weights_cont

omit [Fintype Nd] [DecidableEq Nd] in
/-- Changing curvatures keeps `VHypTAny`, at positive curvature. -/
theorem hypTAny_sigV {V : VTree Nd I κ J} {lbar M ch : ℝ} {ψ : Nd → ℝ}
    (h : VHypTAny V lbar M ch ψ) {s : I → ℝ} (hs : ∀ j, 0 < s j) :
    VHypTAny (sigV V s) lbar M ch ψ :=
  { h with σ_pos := hs }

omit [Fintype Nd] [DecidableEq Nd] in
/-- At curvature two the tree conditions are the old ones. Prices,
incomes, labour and the ballots do not see curvature, so facts
that never spent `σ ≠ 1` are read there. -/
theorem hypTA_two_any {V : VTree Nd I κ J} {lbar M ch : ℝ} {ψ : Nd → ℝ}
    (h : VHypTAny V lbar M ch ψ) :
    VHypTA (sigV V fun _ => 2) lbar M ch ψ where
  reg := h.reg
  mreg := h.mreg
  x0_nonneg := h.x0_nonneg
  x0_sum := h.x0_sum
  work_nonneg := h.work_nonneg
  work_sum := h.work_sum
  σ_pos := fun _ => by show (0 : ℝ) < 2; norm_num
  σ_ne_one := fun _ => by show (2 : ℝ) ≠ 1; norm_num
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

omit [Fintype Nd] [DecidableEq Nd] in
/-- The old tree conditions at changed curvatures give the new
ones at the tree itself, once curvature is positive there. -/
theorem hypTAny_of_hypTA_sigV {V : VTree Nd I κ J} {lbar M ch : ℝ} {ψ : Nd → ℝ}
    {s : I → ℝ} (h : VHypTA (sigV V s) lbar M ch ψ)
    (hσ : ∀ j, 0 < V.σ j) : VHypTAny V lbar M ch ψ where
  reg := h.reg
  mreg := h.mreg
  x0_nonneg := h.x0_nonneg
  x0_sum := h.x0_sum
  work_nonneg := h.work_nonneg
  work_sum := h.work_sum
  σ_pos := hσ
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

/-- **At or below log patience is automatic (PROVED)**, log
included, where it reads `β j < 1`. Extends
`patient_automatic_below` to `σ j ≤ 1`. -/
theorem patient_automatic_le {D : VData I κ J} {lbar : ℝ}
    (b : VoteBaseAny D lbar) (hσ : ∀ j, D.σ j ≤ 1) :
    PatientOrWork D := by
  intro j
  refine Or.inr ?_
  have hd : (0 : ℝ) < 1 - D.P.δ := by linarith [b.δ_lt_one]
  have hle : (1 - D.P.δ) ^ (1 - D.σ j) ≤ 1 :=
    Real.rpow_le_one hd.le (by linarith [b.δ_pos]) (by linarith [hσ j])
  calc D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j)
      ≤ D.P.β j * 1 :=
        mul_le_mul_of_nonneg_left hle (b.reg.β_pos j).le
    _ = D.P.β j := mul_one _
    _ < 1 := b.β_lt_one j

/-! ## The finite equilibrium with log allowed -/

section DefsAny
variable {E : TreeEcon Nd I} {σ : ℝ} {r : Nd → ℝ} {y : I → Nd → ℝ} {j : I} {a b : Nd → ℝ}

/-- Expected utility at given numbers, log at curvature one. -/
noncomputable def uNAny (E : TreeEcon Nd I) (σ : ℝ) (r : Nd → ℝ) (y : I → Nd → ℝ) (j : I)
    (a : Nd → ℝ) : ℝ := ∑ n, E.π j n * uAny σ (cN E r y j a n)

/-- Plan `a` is best for utility `uAny` among the plans that keep
the limits and consume a positive amount everywhere. -/
def BestAny (E : TreeEcon Nd I) (σ : ℝ) (r : Nd → ℝ) (y : I → Nd → ℝ) (j : I)
    (a : Nd → ℝ) : Prop :=
  Limits E j a ∧ (∀ n, 0 < cN E r y j a n) ∧
    ∀ b, Limits E j b → (∀ n, 0 < cN E r y j b n) → uNAny E σ r y j b ≤ uNAny E σ r y j a

omit [Fintype I] [DecidableEq I] [DecidableEq Nd] in
/-- Away from log, best for `uAny` is best for the core utility. -/
theorem bestAny_iff_bestN (hσ : σ ≠ 1) :
    BestAny E σ r y j a ↔ BestN E σ r y j a := by
  have he : ∀ p : Nd → ℝ, uNAny E σ r y j p = uN E σ r y j p := fun p => by
    unfold uNAny uN uAny
    exact sum_congr rfl fun n _ => by rw [ite_eq_right hσ]
  unfold BestAny BestN
  rw [he a]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun p => imp_congr_right fun _ => imp_congr_right fun _ => by rw [he p]

end DefsAny

omit [Fintype Nd] [DecidableEq Nd] in
/-- Consumption does not see the utility in the frame. -/
theorem frame_cN (V : VTree Nd I κ J) (ut₁ ut₂ : I → ℝ → ℝ) (r : Nd → ℝ)
    (y : I → Nd → ℝ) (j : I) (a : Nd → ℝ) (n : Nd) :
    cN (frame V ut₁) r y j a n = cN (frame V ut₂) r y j a n := rfl

omit [Fintype Nd] [DecidableEq Nd] in
/-- Weights do not see the utility in the frame. -/
theorem frame_pi (V : VTree Nd I κ J) (ut₁ ut₂ : I → ℝ → ℝ) (j : I) (n : Nd) :
    (frame V ut₁).π j n = (frame V ut₂).π j n := rfl


section VoteAny
variable (V : VTree Nd I κ J) (ρ : Nd → ℝ → ℝ) (z : Plan Nd) (a : I → Nd → ℝ)

/-- **Household `j` gains when its incomes become `y'`, log
allowed.** `Gains` with utility `uAny`. -/
def GainsAny (j : I) (n : Nd) (r : Nd → ℝ) (y y' : I → Nd → ℝ) : Prop :=
  ∃ b, Limits (frame V fun j => uAny (V.σ j)) j b ∧
    (∀ k, ¬ Below V.tr n k → b k = a j k) ∧
    (∀ k, 0 < cN (frame V fun j => uAny (V.σ j)) r y' j b k) ∧
    uNAny (frame V fun j => uAny (V.σ j)) (V.σ j) r y j (a j)
      < uNAny (frame V fun j => uAny (V.σ j)) (V.σ j) r y' j b

/-- A coalition carries a change, log allowed. -/
def MovesAny (n : Nd) (y' : I → Nd → ℝ) : Prop :=
  ∃ G : Finset I, VotingPower.Decisive ((V.rl n).weights (xN V ρ z a n)) (V.rl n).quota G ∧
    ∀ i ∈ G, GainsAny V a i n (nums V ρ z).1 (nums V ρ z).2 y'

/-- **A vote equilibrium on the tree, log allowed**, under the
reading `ρ`. `VoteEq` with utility `uAny`. -/
structure VoteEqAny : Prop where
  best : ∀ j, BestAny (frame V fun j => uAny (V.σ j)) (V.σ j) (nums V ρ z).1 (nums V ρ z).2 j (a j)
  clear : ∀ n, z n 0 = ∑ j, a j n
  build : ∀ n, z n 1 = capOut V ρ z n
  split_mem : ∀ n, z n 2 ∈ Set.Icc (V.lo n) (V.hi n)
  share_mem : ∀ n, z n 3 ∈ Set.Icc (0 : ℝ) 1
  split_unbeaten : ∀ n, ∀ τ ∈ Set.Icc (V.lo n) (V.hi n), ¬ MovesAny V ρ z a n (ySplit V ρ z a n τ)
  invest_unbeaten : ∀ n, ∀ θ ∈ Set.Icc (0 : ℝ) 1, ¬ MovesAny V ρ z a n (yInv V ρ z a n θ)

variable {V ρ z a}

omit [DecidableEq Nd] in
/-- **Where no curvature is one it is the old equilibrium
(PROVED).** -/
theorem voteEqAny_iff (hσ : ∀ j, V.σ j ≠ 1) :
    VoteEqAny V ρ z a ↔ VoteEq V ρ z a := by
  have hbest : ∀ j, BestAny (frame V fun j => uAny (V.σ j)) (V.σ j)
        (nums V ρ z).1 (nums V ρ z).2 j (a j) ↔
      BestN (frame V fun j => crraUtility (V.σ j)) (V.σ j)
        (nums V ρ z).1 (nums V ρ z).2 j (a j) := fun j =>
    bestAny_iff_bestN (hσ j)
  have hgain : ∀ (j : I) (n : Nd) (y' : I → Nd → ℝ),
      GainsAny V a j n (nums V ρ z).1 (nums V ρ z).2 y' ↔
      Gains V a j n (nums V ρ z).1 (nums V ρ z).2 y' := by
    intro j n y'
    unfold GainsAny Gains
    refine exists_congr fun b => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => ?_
    have he : ∀ (yy : I → Nd → ℝ) (p : Nd → ℝ),
        uNAny (frame V fun j => uAny (V.σ j)) (V.σ j) (nums V ρ z).1 yy j p =
        uN (frame V fun j => crraUtility (V.σ j)) (V.σ j) (nums V ρ z).1 yy j p :=
      fun yy p => by
        unfold uNAny uN uAny
        exact sum_congr rfl fun m _ => by
          rw [ite_eq_right (hσ j), frame_pi, frame_cN]
    rw [he, he]
  have hmove : ∀ (n : Nd) (y' : I → Nd → ℝ),
      MovesAny V ρ z a n y' ↔ Moves V ρ z a n y' := fun n y' => by
    unfold MovesAny Moves
    exact exists_congr fun G => and_congr_right fun _ =>
      forall_congr' fun i => imp_congr_right fun _ => hgain i n y'
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨fun j => (hbest j).1 (h1 j), h2, h3, h4, h5,
      fun n τ hτ h => h6 n τ hτ ((hmove n _).2 h),
      fun n θ hθ h => h7 n θ hθ ((hmove n _).2 h)⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨fun j => (hbest j).2 (h1 j), h2, h3, h4, h5,
      fun n τ hτ h => h6 n τ hτ ((hmove n _).1 h),
      fun n θ hθ h => h7 n θ hθ ((hmove n _).1 h)⟩

end VoteAny

/-! ## Facts that never spent curvature not one, read at curvature two -/

section Transfers
variable {V : VTree Nd I κ J} {lbar M ch MM : ℝ} {ψ : Nd → ℝ} {z : Plan Nd}

omit [Fintype Nd] [DecidableEq Nd] in
theorem lab_nonneg_any (h : VHypTAny V lbar M ch ψ) (j : I) (n : Nd) :
    0 ≤ V.lab j n :=
  lab_nonnegA (hypTA_two_any h) j n

omit [Fintype Nd] [DecidableEq Nd] in
theorem kFl_pos_any (h : VHypTAny V lbar M ch ψ) (n : Nd) : 0 < kFl V ψ n :=
  kFl_posA (hypTA_two_any h) n

omit [Fintype Nd] [DecidableEq Nd] in
theorem cFl_pos_any (h : VHypTAny V lbar M ch ψ) (n : Nd) : 0 < cFl V n :=
  cFl_posA (hypTA_two_any h) n

omit [Fintype Nd] [DecidableEq Nd] in
theorem kN_mem_any (h : VHypTAny V lbar M ch ψ) (z : Plan Nd) (n : Nd) :
    kFl V ψ n ≤ kN V (hold ψ M) z n ∧ kN V (hold ψ M) z n ≤ M :=
  kN_memA (hypTA_two_any h) z n

omit [Fintype Nd] [DecidableEq Nd] in
theorem kN_pos_any (h : VHypTAny V lbar M ch ψ) (z : Plan Nd) (n : Nd) :
    0 < kN V (hold ψ M) z n :=
  kN_posA (hypTA_two_any h) z n

omit [Fintype Nd] [DecidableEq Nd] in
theorem cap_mem_any (h : VHypTAny V lbar M ch ψ) (hz : z ∈ ZBox V MM ch) (n : Nd) :
    cFl V n ≤ cap V z n ∧ cap V z n ≤ ch :=
  cap_memA (hypTA_two_any h) hz n

omit [Fintype Nd] [DecidableEq Nd] in
theorem cap_pos_any (h : VHypTAny V lbar M ch ψ) (hz : z ∈ ZBox V MM ch) (n : Nd) :
    0 < cap V z n :=
  cap_posA (hypTA_two_any h) hz n

omit [Fintype Nd] [DecidableEq Nd] in
theorem yN_pos_any (h : VHypTAny V lbar M ch ψ) (hz : z ∈ ZBox V MM ch) (n : Nd) :
    0 < yN V (hold ψ M) z n :=
  yN_posA (hypTA_two_any h) hz n

omit [Fintype Nd] [DecidableEq Nd] in
theorem split_pos_any (h : VHypTAny V lbar M ch ψ) (hz : z ∈ ZBox V MM ch) (n : Nd) :
    V.prod.α - V.thi * lbar ≤ V.prod.α - z n 2 * V.lam n ∧
    V.prod.ω - (1 - V.tlo) * lbar ≤ V.prod.ω - (1 - z n 2) * V.lam n ∧
    0 < V.prod.α - z n 2 * V.lam n ∧ 0 < V.prod.ω - (1 - z n 2) * V.lam n :=
  split_posA (hypTA_two_any h) hz n

omit [Fintype Nd] [DecidableEq Nd] in
theorem base_le_top_any (h : VHypTAny V lbar M ch ψ) (hz : z ∈ ZBox V MM ch) (n : Nd) :
    baseN V z n ≤ topN V (hold ψ M) z n :=
  base_le_topA (hypTA_two_any h) hz n

omit [Fintype Nd] [DecidableEq Nd] in
theorem spN_bounds_any (h : VHypTAny V lbar M ch ψ) (hz : z ∈ ZBox V MM ch) (n : Nd)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ spN V (hold ψ M) z n θ ∧
    spN V (hold ψ M) z n θ ≤ rnN V (hold ψ M) z n + topUpN V (hold ψ M) z n ∧
    (Inner V n → baseN V z n ≤ spN V (hold ψ M) z n θ ∧
      spN V (hold ψ M) z n θ ≤ topN V (hold ψ M) z n) :=
  spN_boundsA (hypTA_two_any h) hz n hθ

omit [Fintype Nd] [DecidableEq Nd] in
theorem pay_pos_any (h : VHypTAny V lbar M ch ψ) (hz : z ∈ ZBox V MM ch) (n : Nd)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    0 < (V.prod.α - z n 2 * V.lam n) * yN V (hold ψ M) z n +
      (rnN V (hold ψ M) z n - spN V (hold ψ M) z n θ) :=
  pay_posA (hypTA_two_any h) hz n hθ

omit [Fintype Nd] [DecidableEq Nd] in
theorem capOut_mem_any (h : VHypTAny V lbar M ch ψ) (hz : z ∈ ZBox V MM ch) (n : Nd) :
    V.cl n ≤ capOut V (hold ψ M) z n ∧ capOut V (hold ψ M) z n ≤ ch :=
  capOut_memA (hypTA_two_any h) hz n

omit [Fintype Nd] [DecidableEq Nd] in
theorem capTh_dem_any (h : VHypTAny V lbar M ch ψ) (hz : z ∈ ZBox V MM ch)
    {n : Nd} (hi : Inner V n)
    (hJ : 0 < topN V (hold ψ M) z n - baseN V z n) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    0 < capTh V (hold ψ M) z n θ ∧
      capTh V (hold ψ M) z n θ ≤ V.prod.D (hold ψ M n (z n 0)) :=
  capTh_demA (hypTA_two_any h) hz hi hJ hθ

omit [Fintype Nd] [DecidableEq Nd] in
theorem yN_le_top_any (h : VHypTAny V lbar M ch ψ) (hz : z ∈ ZBox V MM ch) (n : Nd) :
    yN V (hold ψ M) z n ≤ V.prod.top M :=
  yN_le_topA (hypTA_two_any h) hz n

omit [Fintype Nd] [DecidableEq Nd] in
theorem nums_mem_any (h : VHypTAny V lbar M ch ψ) {mm ybar : ℝ} (hmm : 0 < mm)
    (hm : ∀ n, mm ≤ kFl V ψ n)
    (hy : ∀ j n, ybar ≤ V.lab j n * ((V.prod.ω - (1 - V.tlo) * lbar)
      * V.prod.Y (cFl V n) (kFl V ψ n)))
    (hz : z ∈ ZBox V MM ch) :
    nums V (hold ψ M) z ∈ Num Nd I ybar (RbV V mm M) (YbV V M) :=
  nums_memA (hypTA_two_any h) hmm hm hy hz

omit [Fintype Nd] [DecidableEq Nd] in
theorem nums_cont_any (h : VHypTAny V lbar M ch ψ) :
    ContinuousOn (fun z => nums V (hold ψ M) z) (ZBox V MM ch) :=
  nums_contA (V := sigV V fun _ => 2) (hypTA_two_any h)

omit [Fintype Nd] [DecidableEq Nd] in
theorem capOut_cont_any (h : VHypTAny V lbar M ch ψ) (n : Nd) :
    ContinuousOn (fun z => capOut V (hold ψ M) z n) (ZBox V MM ch) :=
  capOut_contA (V := sigV V fun _ => 2) (hypTA_two_any h) n

omit [Fintype Nd] [DecidableEq Nd] in
theorem kN_cont_any (n : Nd) {S : Set (Plan Nd)} :
    ContinuousOn (fun z => kN V (hold ψ M) z n) S :=
  kN_contA n

omit [Fintype Nd] [DecidableEq Nd] in
theorem cap_cont_any (n : Nd) {S : Set (Plan Nd)} :
    ContinuousOn (fun z => cap V z n) S :=
  cap_contA n

end Transfers

/-! ## First order and ballots at log -/

section FirstAny
variable {E : TreeEcon Nd I} {r : Nd → ℝ} {y : I → Nd → ℝ} {j : I} {a b : Nd → ℝ}
variable {σ : ℝ} (hσ : 0 < σ) (hπ : ∀ n, 0 < E.π j n)
include hσ hπ

omit [Fintype I] [DecidableEq I] [DecidableEq Nd] in
/-- **The first-order inequality at a best plan, log allowed
(PROVED).** `first_order` with `uAny_support` in place of the
supergradient away from log; only `0 < σ` is spent. -/
theorem first_order_any (h : BestAny E σ r y j a) (hb : Limits E j b) :
    ∑ n, E.π j n * (cN E r y j a n ^ (-σ) * dir E r j a b n) ≤ 0 := by
  obtain ⟨ha, hc, hbest⟩ := h
  have hcont : ∀ n, Tendsto (fun ε : ℝ => cN E r y j a n + ε * dir E r j a b n) (𝓝[>] 0)
      (𝓝 (cN E r y j a n)) := fun n => by
    have h1 : Continuous fun ε : ℝ => cN E r y j a n + ε * dir E r j a b n := by fun_prop
    have h2 := h1.tendsto 0
    rw [zero_mul, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have hL : Tendsto (fun ε : ℝ => ∑ n, E.π j n
      * ((cN E r y j a n + ε * dir E r j a b n) ^ (-σ) * dir E r j a b n)) (𝓝[>] 0)
      (𝓝 (∑ n, E.π j n * (cN E r y j a n ^ (-σ) * dir E r j a b n))) :=
    tendsto_finsetSum _ fun n _ =>
      (((hcont n).rpow_const (Or.inl (hc n).ne')).mul_const _).const_mul _
  refine le_of_tendsto hL ?_
  filter_upwards [self_mem_nhdsWithin,
    (nhdsWithin_le_nhds (Iic_mem_nhds one_pos) : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ≤ 1),
    eventually_all.mpr fun n => (hcont n).eventually_const_lt (hc n)] with ε h0 h1 h2
  have h0 : 0 < ε := h0
  have h3 := hbest _ (limits_mix ha hb h0.le h1) (fun n => by rw [cN_mix]; exact h2 n)
  have h4 : ∀ n, E.π j n * uAny σ (cN E r y j a n)
      + ε * (E.π j n * ((cN E r y j a n + ε * dir E r j a b n) ^ (-σ) * dir E r j a b n))
      ≤ E.π j n * uAny σ (cN E r y j (fun m => a m + ε * (b m - a m)) n) := fun n => by
    rw [cN_mix]
    have h5 := uAny_support hσ (h2 n) (hc n)
    have h6 := mul_le_mul_of_nonneg_left h5 (hπ n).le
    linarith
  have h7 := sum_le_sum fun n (_ : n ∈ univ) => h4 n
  rw [sum_add_distrib, ← mul_sum] at h7
  have h8 := h7.trans h3
  unfold uNAny at h8
  by_contra hne
  push Not at hne
  linarith [mul_pos h0 hne]

omit [Fintype I] [DecidableEq I] [DecidableEq Nd] in
/-- **What a change in incomes is worth at most, log allowed
(PROVED).** -/
theorem gain_le_any (h : BestAny E σ r y j a) {y' : I → Nd → ℝ} (hb : Limits E j b)
    (hbc : ∀ n, 0 < cN E r y' j b n) :
    uNAny E σ r y' j b - uNAny E σ r y j a
      ≤ ∑ n, E.π j n * (cN E r y j a n ^ (-σ) * (y' j n - y j n)) := by
  have h1 := first_order_any hσ hπ h hb
  have h2 : ∀ n, E.π j n * uAny σ (cN E r y' j b n)
      ≤ E.π j n * uAny σ (cN E r y j a n)
        + (E.π j n * (cN E r y j a n ^ (-σ) * dir E r j a b n)
          + E.π j n * (cN E r y j a n ^ (-σ) * (y' j n - y j n))) := fun n => by
    have h3 := uAny_support hσ (h.2.1 n) (hbc n)
    have h4 := mul_le_mul_of_nonneg_left h3 (hπ n).le
    have e : cN E r y' j b n - cN E r y j a n = dir E r j a b n + (y' j n - y j n) := by
      unfold cN dir; ring
    rw [e] at h4
    linarith
  have h5 := sum_le_sum fun n (_ : n ∈ univ) => h2 n
  rw [sum_add_distrib, sum_add_distrib] at h5
  unfold uNAny
  linarith

end FirstAny

section GainsAny
variable {V : VTree Nd I κ J} {lbar M ch MM : ℝ} {ψ : Nd → ℝ}
  (h : VHypTAny V lbar M ch ψ) {z : Plan Nd} (hz : z ∈ ZBox V MM ch) {a : I → Nd → ℝ}
  (hb : ∀ j, BestAny (frame V fun j => uAny (V.σ j)) (V.σ j) (nums V (hold ψ M) z).1
    (nums V (hold ψ M) z).2 j (a j))
include h hb

omit [DecidableEq Nd] in
/-- **A household that gains has a positive income gain at its own
marginal utility, log allowed (PROVED).** -/
theorem gains_pos_any {j : I} {n : Nd} {y' : I → Nd → ℝ}
    (hg : GainsAny V a j n (nums V (hold ψ M) z).1 (nums V (hold ψ M) z).2 y') :
    0 < ∑ k, mu V (hold ψ M) z a j k * (y' j k - (nums V (hold ψ M) z).2 j k) := by
  obtain ⟨b, hbl, -, hbc, hlt⟩ := hg
  have h1 := gain_le_any (h.σ_pos j)
    (fun k => mul_pos (pow_pos (h.reg.β_pos j) _) (h.pr_pos k)) (hb j) hbl hbc
  refine lt_of_lt_of_le (sub_pos.mpr hlt) (h1.trans (le_of_eq (sum_congr rfl fun k _ => ?_)))
  unfold mu
  have hπ : (frame V fun j => uAny (V.σ j)).π j k
      = V.P.β j ^ V.tr.rank k * V.pr k := rfl
  rw [hπ, ← frame_cN V (fun j => uAny (V.σ j))
    (fun j => crraUtility (V.σ j))]
  ring

omit [DecidableEq Nd] in
/-- **Who gains from another split, log allowed (PROVED).** -/
theorem split_gain_any {j : I} {n : Nd} {τ : ℝ}
    (hg : GainsAny V a j n (nums V (hold ψ M) z).1 (nums V (hold ψ M) z).2
      (ySplit V (hold ψ M) z a n τ)) :
    0 < (τ - z n 2) * (V.lam n * yN V (hold ψ M) z n * dSplit V (hold ψ M) z a n j) := by
  classical
  have h1 := gains_pos_any h hb hg
  have e : ∑ k, mu V (hold ψ M) z a j k
        * (ySplit V (hold ψ M) z a n τ j k - (nums V (hold ψ M) z).2 j k)
      = (τ - z n 2) * (V.lam n * yN V (hold ψ M) z n * dSplit V (hold ψ M) z a n j) := by
    rw [sum_eq_single n]
    · unfold ySplit dSplit; rw [ite_eq_left rfl]; ring
    · intro k _ hk; unfold ySplit; rw [ite_eq_right hk]; ring
    · intro hn; exact absurd (mem_univ n) hn
  rwa [e] at h1

omit [DecidableEq Nd] in
theorem mu_pos_any (j : I) (n : Nd) : 0 < mu V (hold ψ M) z a j n :=
  mul_pos (mul_pos (pow_pos (h.reg.β_pos j) _) (h.pr_pos n))
    (Real.rpow_pos_of_pos ((hb j).2.1 n) _)

omit [DecidableEq Nd] in
theorem xN_nonneg_any (n : Nd) (j : I) : 0 ≤ xN V (hold ψ M) z a n j := by
  refine div_nonneg ?_ (kN_pos_any h z n).le
  unfold ain
  show 0 ≤ (match V.tr.par n with
    | none => V.x0 j * V.P.K0
    | some m => a j m)
  rcases V.tr.par n with _ | m
  · exact mul_nonneg (h.x0_nonneg j) h.reg.K0_pos.le
  · exact ((hb j).1 m).1

include hz

omit [DecidableEq Nd] in
/-- More capacity at a next node adds at most its marginal income
there, log allowed. The proof of `inc_leA`, whose curvature
hypotheses were never spent. -/
theorem inc_le_any (hcap : ∀ n, z n 1 = capOut V (hold ψ M) z n) {n k : Nd}
    (hk : V.tr.par k = some n) (hJ : 0 < topN V (hold ψ M) z n - baseN V z n) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (j : I) :
    incN V (hold ψ M) z a j k (capTh V (hold ψ M) z n θ)
        - incN V (hold ψ M) z a j k (capTh V (hold ψ M) z n (z n 3))
      ≤ mInc V (hold ψ M) z a k j
        * ((θ - z n 3) * (topN V (hold ψ M) z n - baseN V z n) / V.bc) := by
  have hi : Inner V n := ⟨k, hk⟩
  have hP := h.mreg
  have hK := kN_pos_any h z k
  have hKe : kN V (hold ψ M) z k = hold ψ M n (z n 0) := by unfold kN; rw [hk]
  have hCe : cap V z k = capTh V (hold ψ M) z n (z n 3) := by
    have e1 : cap V z k = z n 1 := by unfold cap; rw [hk]
    have e2 : capOut V (hold ψ M) z n = capTh V (hold ψ M) z n (z n 3) := by
      unfold capOut; exact ite_eq_left hi
    rw [e1, hcap n, e2]
  obtain ⟨hC, hD⟩ := capTh_dem_any h hz hi hJ hθ
  obtain ⟨hC2, hD2⟩ := capTh_dem_any h hz hi hJ (hz n).2.2.2
  rw [← hKe] at hD hD2
  have hsp : ∀ t, spN V (hold ψ M) z n t
      = baseN V z n + t * (topN V (hold ψ M) z n - baseN V z n) := fun t => by
    unfold spN; exact ite_eq_left hi
  set dC := capTh V (hold ψ M) z n θ - capTh V (hold ψ M) z n (z n 3) with hdC
  have hdC' : dC = (θ - z n 3) * (topN V (hold ψ M) z n - baseN V z n) / V.bc := by
    rw [hdC]; unfold capTh; rw [hsp, hsp]; ring
  have hbse := hP.bs_pos hK
  have o1 := hP.Y_binding hC hK hD
  have o2 := hP.Y_binding hC2 hK hD2
  have r1 := hP.rn_eq hC hK
  have r2 := hP.rn_eq hC2 hK
  rw [min_eq_right hD] at r1
  rw [min_eq_right hD2] at r2
  have hY : V.prod.Y (capTh V (hold ψ M) z n θ) (kN V (hold ψ M) z k)
      - V.prod.Y (capTh V (hold ψ M) z n (z n 3)) (kN V (hold ψ M) z k)
      ≤ mpc V (hold ψ M) z k * dC := by
    have ht := CompleteLoopVoteBallot.rpow_tangent (hP.γ_pos.trans_le hP.γ_le_g) hP.g_lt_one hC2 hC
    have := mul_le_mul_of_nonneg_left ht hbse.le
    rw [o1, o2]
    unfold mpc
    rw [hCe, hdC]
    linarith
  set Y1 := V.prod.Y (capTh V (hold ψ M) z n θ) (kN V (hold ψ M) z k)
  set Y2 := V.prod.Y (capTh V (hold ψ M) z n (z n 3)) (kN V (hold ψ M) z k)
  have hx := xN_nonneg_any h hb k j
  obtain ⟨-, -, hc1, hc2⟩ := split_pos_any h hz k
  rw [← hdC']
  have e : incN V (hold ψ M) z a j k (capTh V (hold ψ M) z n θ)
        - incN V (hold ψ M) z a j k (capTh V (hold ψ M) z n (z n 3))
      = (xN V (hold ψ M) z a k j * ((V.prod.α - z k 2 * V.lam k) + V.prod.γ)
          + V.lab j k * (V.prod.ω - (1 - z k 2) * V.lam k)) * (Y1 - Y2)
        - xN V (hold ψ M) z a k j * V.prod.uc * dC := by
    unfold incN; rw [r1, r2, hdC]; ring
  rw [e]
  have hcoef : 0 ≤ xN V (hold ψ M) z a k j * ((V.prod.α - z k 2 * V.lam k) + V.prod.γ)
      + V.lab j k * (V.prod.ω - (1 - z k 2) * V.lam k) :=
    add_nonneg (mul_nonneg hx (by linarith [hP.γ_pos])) (mul_nonneg (lab_nonneg_any h j k) hc2.le)
  have h1 := mul_le_mul_of_nonneg_left hY hcoef
  refine (sub_le_sub_right h1 _).trans (le_of_eq ?_)
  unfold mInc; ring

end GainsAny

section InvestAny
variable {V : VTree Nd I κ J} {lbar M ch MM : ℝ} {ψ : Nd → ℝ}
  (h : VHypTAny V lbar M ch ψ) {z : Plan Nd} (hz : z ∈ ZBox V MM ch) {a : I → Nd → ℝ}
  (hb : ∀ j, BestAny (frame V fun j => uAny (V.σ j)) (V.σ j) (nums V (hold ψ M) z).1
    (nums V (hold ψ M) z).2 j (a j))
include h hz hb

/-- **Who gains from another investment share, log allowed (PROVED).** -/
theorem invest_gain_any (hcap : ∀ n, z n 1 = capOut V (hold ψ M) z n) {j : I} {n : Nd} {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hg : GainsAny V a j n (nums V (hold ψ M) z).1 (nums V (hold ψ M) z).2
      (yInv V (hold ψ M) z a n θ)) :
    0 < (θ - z n 3)
      * (max 0 (topN V (hold ψ M) z n - baseN V z n) * dInv V (hold ψ M) z a n j) := by
  classical
  have h1 := gains_pos_any h hb hg
  have hgap := sub_nonneg.mpr (base_le_top_any h hz n)
  rw [max_eq_right hgap]
  by_cases hi : Inner V n
  · have hsp : ∀ t, spN V (hold ψ M) z n t
        = baseN V z n + t * (topN V (hold ψ M) z n - baseN V z n) := fun t => by
      unfold spN; exact ite_eq_left hi
    rcases hgap.eq_or_lt with hJ | hJ
    · exfalso
      have hs : ∀ t, spN V (hold ψ M) z n t = spN V (hold ψ M) z n (z n 3) := fun t => by
        rw [hsp, hsp, ← hJ]; ring
      refine absurd h1 (not_lt.mpr (le_of_eq (sum_eq_zero fun k _ => ?_)))
      have e : yInv V (hold ψ M) z a n θ j k = (nums V (hold ψ M) z).2 j k := by
        unfold yInv capTh iN; rw [hs θ]; simp
      rw [e, sub_self, mul_zero]
    · set Jn := topN V (hold ψ M) z n - baseN V z n with hJn
      have h2 : ∀ k, mu V (hold ψ M) z a j k
            * (yInv V (hold ψ M) z a n θ j k - (nums V (hold ψ M) z).2 j k)
          ≤ (if k = n then -((θ - z n 3) * Jn * (mu V (hold ψ M) z a j n
              * xN V (hold ψ M) z a n j)) else 0)
            + (θ - z n 3) * Jn * (if V.tr.par k = some n then
              mu V (hold ψ M) z a j k * mInc V (hold ψ M) z a k j / V.bc else 0) := fun k => by
        have hm := (mu_pos_any h hb j k).le
        have e : yInv V (hold ψ M) z a n θ j k - (nums V (hold ψ M) z).2 j k
            = (if k = n then xN V (hold ψ M) z a n j
                * (iN V (hold ψ M) z n - spN V (hold ψ M) z n θ) else 0)
              + if V.tr.par k = some n then
                incN V (hold ψ M) z a j k (capTh V (hold ψ M) z n θ)
                  - incN V (hold ψ M) z a j k (capTh V (hold ψ M) z n (z n 3)) else 0 := by
          unfold yInv; ring
        rw [e, mul_add]
        refine add_le_add (le_of_eq ?_) ?_
        · by_cases hkn : k = n
          · rw [ite_eq_left hkn, ite_eq_left hkn, hkn]; unfold iN; rw [hsp, hsp]; ring
          · rw [ite_eq_right hkn, ite_eq_right hkn, mul_zero]
        · by_cases hkn : V.tr.par k = some n
          · rw [ite_eq_left hkn, ite_eq_left hkn]
            refine (mul_le_mul_of_nonneg_left (inc_le_any h hz hb hcap hkn hJ hθ j) hm).trans
              (le_of_eq ?_)
            ring
          · rw [ite_eq_right hkn, ite_eq_right hkn, mul_zero, mul_zero]
      have h3 := h1.trans_le (sum_le_sum fun k (_ : k ∈ univ) => h2 k)
      rw [sum_add_distrib, sum_ite_eq' univ n, ite_eq_left (mem_univ n), ← mul_sum] at h3
      refine h3.trans_le (le_of_eq ?_)
      unfold dInv
      have hS : (∑ k, if V.tr.par k = some n then
            mu V (hold ψ M) z a j k * mInc V (hold ψ M) z a k j / V.bc else 0)
          = ∑ k, if V.tr.par k = some n then
            V.bc⁻¹ * mu V (hold ψ M) z a j k * mInc V (hold ψ M) z a k j else 0 :=
        Finset.sum_congr rfl fun k _ => by
          by_cases hk : V.tr.par k = some n
          · rw [ite_eq_left hk, ite_eq_left hk]; ring
          · rw [ite_eq_right hk, ite_eq_right hk]
      rw [hS]; ring
  · exfalso
    have hs : ∀ t, spN V (hold ψ M) z n t = 0 := fun t => by unfold spN; exact ite_eq_right hi
    refine absurd h1 (not_lt.mpr (le_of_eq (sum_eq_zero fun k _ => ?_)))
    have e : yInv V (hold ψ M) z a n θ j k = (nums V (hold ψ M) z).2 j k := by
      unfold yInv iN
      rw [hs, hs, ite_eq_right (fun hk => hi ⟨k, hk⟩)]; simp
    rw [e, sub_self, mul_zero]

end InvestAny

/-- **From slopes to ballots, log allowed (PROVED).** Best plans,
clearing, the rule for capacity and the slope conditions make a
vote equilibrium. `voteEq_of_slopesA` with the log branch. -/
theorem voteEqAny_of_slopes {V : VTree Nd I κ J} {lbar M ch MM : ℝ} {ψ : Nd → ℝ}
    (h : VHypTAny V lbar M ch ψ) {z : Plan Nd} (hz : z ∈ ZBox V MM ch) {a : I → Nd → ℝ}
    (hb : ∀ j, BestAny (frame V fun j => uAny (V.σ j)) (V.σ j) (nums V (hold ψ M) z).1
      (nums V (hold ψ M) z).2 j (a j)) (hc : ∀ n, z n 0 = ∑ j, a j n)
    (hcap : ∀ n, z n 1 = capOut V (hold ψ M) z n) (hs : Slopes V (hold ψ M) z a) :
    VoteEqAny V (hold ψ M) z a := by
  refine ⟨hb, hc, hcap, fun n => (hz n).2.2.1, fun n => (hz n).2.2.2, fun n τ hτ => ?_,
    fun n θ hθ => ?_⟩
  · rintro ⟨G, hG, hg⟩
    exact ballot_of_slopes (decisive_nonempty (V.keep.quota h.quota n) (xN_nonneg_any h hb n) hG) hτ
      (mul_nonneg (h.lam_nonneg n) (yN_pos_any h hz n).le) (hs.split_up n G hG) (hs.split_down n G hG)
      fun i hi => split_gain_any h hb (hg i hi)
  · rintro ⟨G, hG, hg⟩
    exact ballot_of_slopes (decisive_nonempty (V.keep.quota h.quota n) (xN_nonneg_any h hb n) hG) hθ
      (le_max_left _ _) (hs.invest_up n G hG) (hs.invest_down n G hG)
      fun i hi => invest_gain_any h hz hb hcap hθ (hg i hi)

omit [DecidableEq Nd] in
/-- **When capital stays in the band, the reading changes nothing,
log allowed (PROVED).** `voteEq_hold_iff` with `MovesAny`. -/
theorem voteEqAny_hold_iff {V : VTree Nd I κ J} {ψ : Nd → ℝ} {M : ℝ} {z : Plan Nd}
    {a : I → Nd → ℝ} (hr : ∀ n, Inner V n → ψ n ≤ z n 0 ∧ z n 0 ≤ M) :
    (VoteEqAny V (hold ψ M) z a ↔ VoteEqAny V plain z a) ∧
    (Slopes V (hold ψ M) z a ↔ Slopes V plain z a) := by
  have hk := kN_plain (V := V) hr
  have hs := spN_plain (V := V) hr
  have hi : iN V (hold ψ M) z = iN V plain z := by funext n; unfold iN; rw [hs]
  have hy : yN V (hold ψ M) z = yN V plain z := by funext n; unfold yN; rw [hk]
  have hrn : rnN V (hold ψ M) z = rnN V plain z := by funext n; unfold rnN; rw [hk]
  have hc : capI V (hold ψ M) z = capI V plain z := by
    funext n; unfold capI; rw [hk, hi, hy, hrn]
  have hw : wgN V (hold ψ M) z = wgN V plain z := by funext n; unfold wgN; rw [hy]
  have hn : nums V (hold ψ M) z = nums V plain z := by unfold nums; rw [hk, hc, hw]
  have hx : xN V (hold ψ M) z a = xN V plain z a := by funext n j; unfold xN; rw [hk]
  have ho : capOut V (hold ψ M) z = capOut V plain z := by funext n; unfold capOut; rw [hi]
  have ht : capTh V (hold ψ M) z = capTh V plain z := by funext n θ; unfold capTh; rw [hs]
  have hinc : incN V (hold ψ M) z a = incN V plain z a := by
    funext j k C; unfold incN; rw [hx, hk]
  have h1 : ySplit V (hold ψ M) z a = ySplit V plain z a := by
    funext n τ j k; unfold ySplit; rw [hn, hy, hx]
  have h2 : yInv V (hold ψ M) z a = yInv V plain z a := by
    funext n θ j k; unfold yInv; rw [hn, hx, hi, hs, hinc, ht]
  have hm : MovesAny V (hold ψ M) z a = MovesAny V plain z a := by
    funext n y'; unfold MovesAny; rw [hx, hn]
  have hmu : mu V (hold ψ M) z a = mu V plain z a := by funext j n; unfold mu; rw [hn]
  have hd1 : dSplit V (hold ψ M) z a = dSplit V plain z a := by
    funext n j; unfold dSplit; rw [hmu, hx]
  have hmp : mpc V (hold ψ M) z = mpc V plain z := by funext k; unfold mpc; rw [hk]
  have hmi : mInc V (hold ψ M) z a = mInc V plain z a := by
    funext k j; unfold mInc; rw [hx, hmp]
  have hd2 : dInv V (hold ψ M) z a = dInv V plain z a := by
    funext n j; unfold dInv; rw [hmu, hx, hmi]
  refine ⟨?_, by
    constructor <;> rintro ⟨s1, s2, s3, s4⟩
    · rw [hx, hd1] at s1 s2
      rw [hx, hd2] at s3 s4
      exact ⟨s1, s2, s3, s4⟩
    · rw [← hx, ← hd1] at s1 s2
      rw [← hx, ← hd2] at s3 s4
      exact ⟨s1, s2, s3, s4⟩⟩
  constructor <;> rintro ⟨v1, v2, v3, v4, v5, v6, v7⟩
  · rw [hn] at v1
    rw [ho] at v3
    rw [hm, h1] at v6
    rw [hm, h2] at v7
    exact ⟨v1, v2, v3, v4, v5, v6, v7⟩
  · rw [← hn] at v1
    rw [← ho] at v3
    rw [← hm, ← h1] at v6
    rw [← hm, ← h2] at v7
    exact ⟨v1, v2, v3, v4, v5, v6, v7⟩

/-! ## Consumption floors -/

section FloorsAny
variable {E : TreeEcon Nd I} {σ : ℝ} {r : Nd → ℝ} {y : I → Nd → ℝ} {j : I} {a b : Nd → ℝ} {β low cap : ℝ}

omit [Fintype I] [DecidableEq I] [DecidableEq Nd] in
theorem best_floor_of_safe_any (hσ0 : 0 < σ) (hσ : σ ≤ 1)
    (hπ : ∀ n, 0 < E.π j n) (hβ : β < 1)
    (hsum : ∑ n, E.π j n ≤ 1 / (1 - β))
    (hBest : BestAny E σ r y j a) (hb : Limits E j b)
    (hlow0 : 0 < low) (hlow : ∀ n, low ≤ cN E r y j b n)
    (hcap0 : 0 < cap) (hcap : ∀ n, cN E r y j a n ≤ cap) (n0 : Nd) :
    cLowA σ (E.π j n0) (cap ^ (1 - σ) / (2 ^ σ * (1 - β) * low))
      ≤ cN E r y j a n0 := by
  have hca : ∀ n, 0 < cN E r y j a n := hBest.2.1
  have hfo := first_order_any hσ0 hπ hBest hb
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
        (Real.rpow_nonneg (hca n).le _) (hlow0.le.trans (hlow n))))
      (Finset.mem_univ n0)
  have hlowterm : E.π j n0 * low * cN E r y j a n0 ^ (-σ)
      ≤ E.π j n0 * (cN E r y j a n0 ^ (-σ) * cN E r y j b n0) := by
    have h7 : low * cN E r y j a n0 ^ (-σ)
        ≤ cN E r y j a n0 ^ (-σ) * cN E r y j b n0 := by
      rw [mul_comm low]
      exact mul_le_mul_of_nonneg_left (hlow n0)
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

/-- **The consumption floor at one node at or below log (PROVED).**
`best_floor_of_safe_any` with the rival floor asked only at the
one node `n0`, and nonnegative consumption elsewhere: the
first-order sum spends the rival's consumption at `n0` alone.
This is what survives the diagonal with no last date, where a
floor uniform over a whole cut dies as the cut grows. -/
theorem best_floor_at_node_any {Nd' I' : Type*} [Fintype Nd']
    {E : TreeEcon Nd' I'} {σ : ℝ} {r : Nd' → ℝ} {y : I' → Nd' → ℝ}
    {j : I'} {a b : Nd' → ℝ} {β low cap : ℝ}
    (hσ0 : 0 < σ) (hσ : σ ≤ 1)
    (hπ : ∀ n, 0 < E.π j n) (hβ : β < 1)
    (hsum : ∑ n, E.π j n ≤ 1 / (1 - β))
    (hBest : BestAny E σ r y j a) (hb : Limits E j b)
    (n0 : Nd') (hlow0 : 0 < low) (hlow : low ≤ cN E r y j b n0)
    (hbnn : ∀ n, 0 ≤ cN E r y j b n)
    (hcap0 : 0 < cap) (hcap : ∀ n, cN E r y j a n ≤ cap) :
    cLowA σ (E.π j n0) (cap ^ (1 - σ) / (2 ^ σ * (1 - β) * low))
      ≤ cN E r y j a n0 := by
  have hca : ∀ n, 0 < cN E r y j a n := hBest.2.1
  have hfo := first_order_any hσ0 hπ hBest hb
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

end FloorsAny

/-- **Utility at or above log is at most `log` (PROVED).** For
`1 ≤ σ` and `x > 0`, `uAny σ x ≤ log x`: at one equality, above
one `(1 - exp (-t)) / (σ - 1) ≤ t / (σ - 1)` with
`t = (σ - 1) * log x`. -/
theorem uAny_le_log {σ x : ℝ} (hσ : 1 ≤ σ) (hx : 0 < x) :
    uAny σ x ≤ Real.log x := by
  unfold uAny
  by_cases h : σ = 1
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    have hσ1 : 1 < σ := lt_of_le_of_ne hσ (Ne.symm h)
    unfold crraUtility
    have he : x ^ (1 - σ) = Real.exp (Real.log x * (1 - σ)) :=
      Real.rpow_def_of_pos hx _
    rw [he]
    have h1 : Real.log x * (1 - σ) + 1
        ≤ Real.exp (Real.log x * (1 - σ)) :=
      Real.add_one_le_exp _
    rw [div_le_iff_of_neg (by linarith : (1 : ℝ) - σ < 0)]
    nlinarith [h1]

/-- **A consumption floor at or above log (PROVED).** By utility
comparison against a rival consuming at least `low` at every
node: the rival's utility is at least `-low ^ (-σ)` a node by
`uAny_support` at one, the best plan's utility at other nodes
is at most `|log cap|` by `uAny_le_log` and the goods cap, and
`uAny σ x ≤ log x` turns the resulting bound at `n0` into an
exponential floor. No cap `1 / (σ - 1)` is spent, so the floor
does not die as `σ` falls to one. -/
theorem best_floor_ge_one_any {Nd' I' : Type*} [Fintype Nd'] [DecidableEq Nd']
    {E : TreeEcon Nd' I'} {σ : ℝ} {r : Nd' → ℝ} {y : I' → Nd' → ℝ}
    {j : I'} {a b : Nd' → ℝ} {β low cap : ℝ}
    (hσ : 1 ≤ σ) (hπ : ∀ n, 0 < E.π j n) (hβ : β < 1)
    (hsum : ∑ n, E.π j n ≤ 1 / (1 - β))
    (hBest : BestAny E σ r y j a) (hb : Limits E j b)
    (n0 : Nd') (hlow0 : 0 < low)
    (hlow : ∀ n, low ≤ cN E r y j b n)
    (_hcap0 : 0 < cap) (hcap : ∀ n, cN E r y j a n ≤ cap) :
    Real.exp (-(low ^ (-σ) + |Real.log cap|)
        / ((1 - β) * E.π j n0))
      ≤ cN E r y j a n0 := by
  have hσ0 : 0 < σ := one_pos.trans_le hσ
  have hca : ∀ n, 0 < cN E r y j a n := hBest.2.1
  have hcb : ∀ n, 0 < cN E r y j b n :=
    fun n => hlow0.trans_le (hlow n)
  have hbest := hBest.2.2 b hb hcb
  have hub : ∀ n, -(low ^ (-σ)) ≤ uAny σ (cN E r y j b n) := by
    intro n
    have h1 := uAny_support hσ0 (hcb n) (x := (1 : ℝ)) one_pos
    have h2 : uAny σ (1 : ℝ) = 0 := by
      unfold uAny
      by_cases h : σ = 1
      · rw [ite_eq_left h, Real.log_one]
      · rw [ite_eq_right h]
        unfold crraUtility
        simp
    rw [h2] at h1
    have h3 : cN E r y j b n ^ (-σ) ≤ low ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos hlow0 (hlow n) (by linarith)
    have h4 : cN E r y j b n ^ (-σ) * (1 - cN E r y j b n)
        ≤ low ^ (-σ) := by
      by_cases hx : cN E r y j b n ≤ 1
      · calc cN E r y j b n ^ (-σ) * (1 - cN E r y j b n)
            ≤ cN E r y j b n ^ (-σ) * 1 :=
              mul_le_mul_of_nonneg_left (by linarith [hcb n])
                (Real.rpow_nonneg (hcb n).le _)
          _ ≤ low ^ (-σ) := by rw [mul_one]; exact h3
      · have h5 : (0 : ℝ) ≤ cN E r y j b n ^ (-σ) :=
          Real.rpow_nonneg (hcb n).le _
        have h6 : (0 : ℝ) < low ^ (-σ) :=
          Real.rpow_pos_of_pos hlow0 _
        nlinarith [mul_nonneg h5 (sub_nonneg.mpr (le_of_not_ge hx))]
    linarith [h1, h4]
  have hua : ∀ n, n ≠ n0 →
      uAny σ (cN E r y j a n) ≤ |Real.log cap| := by
    intro n _
    refine le_trans (uAny_le_log hσ (hca n)) ?_
    by_cases hg : 1 ≤ cap
    · exact le_trans (Real.log_le_log (hca n) (hcap n))
        (le_abs_self _)
    · have h1 : Real.log (cN E r y j a n) < 0 :=
        Real.log_neg (hca n)
          (lt_of_le_of_lt (hcap n) (lt_of_not_ge hg))
      linarith [abs_nonneg (Real.log cap)]
  have hsumpos : (0 : ℝ) ≤ ∑ n, E.π j n :=
    sum_nonneg fun n _ => (hπ n).le
  have hβ' : (0 : ℝ) < 1 - β := sub_pos.mpr hβ
  have hlb : -(low ^ (-σ)) / (1 - β)
      ≤ ∑ n, E.π j n * uAny σ (cN E r y j b n) := by
    have h1 : (∑ n, E.π j n) * (-(low ^ (-σ)))
        ≤ ∑ n, E.π j n * uAny σ (cN E r y j b n) := by
      rw [Finset.sum_mul]
      exact sum_le_sum fun n _ =>
        mul_le_mul_of_nonneg_left (hub n) (hπ n).le
    have h2 : -(low ^ (-σ)) / (1 - β)
        ≤ (∑ n, E.π j n) * (-(low ^ (-σ))) := by
      have h3 := mul_le_mul_of_nonpos_right hsum
        (show -(low ^ (-σ)) ≤ 0 from
          neg_nonpos.mpr (Real.rpow_nonneg hlow0.le _))
      rwa [one_div, inv_mul_eq_div] at h3
    linarith [h1, h2]
  have hub2 : ∑ n, E.π j n * uAny σ (cN E r y j a n)
      ≤ E.π j n0 * uAny σ (cN E r y j a n0)
        + |Real.log cap| / (1 - β) := by
    have h1 : ∑ n, E.π j n * uAny σ (cN E r y j a n)
        = E.π j n0 * uAny σ (cN E r y j a n0)
          + ∑ n ∈ univ \ {n0}, E.π j n * uAny σ (cN E r y j a n) := by
      rw [← Finset.add_sum_erase univ _ (mem_univ n0)]
      congr 1
      rw [Finset.sum_sdiff_eq_sub (Finset.singleton_subset_iff.mpr
        (mem_univ n0))]
      simp
    have h2 : ∑ n ∈ univ \ {n0}, E.π j n * uAny σ (cN E r y j a n)
        ≤ |Real.log cap| / (1 - β) := by
      have h3 : ∑ n ∈ univ \ {n0}, E.π j n * uAny σ (cN E r y j a n)
          ≤ (∑ n ∈ univ \ {n0}, E.π j n) * |Real.log cap| := by
        rw [Finset.sum_mul]
        refine sum_le_sum fun n hn => ?_
        have hn0 : n ≠ n0 := by
          simpa using (Finset.mem_sdiff.1 hn).2
        exact mul_le_mul_of_nonneg_left (hua n hn0) (hπ n).le
      have h4 : ∑ n ∈ univ \ {n0}, E.π j n ≤ 1 / (1 - β) :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.sdiff_subset)
          (fun n _ _ => (hπ n).le)) hsum
      refine le_trans h3 ?_
      have h5 := mul_le_mul_of_nonneg_right h4 (abs_nonneg (Real.log cap))
      rwa [one_div, inv_mul_eq_div] at h5
    linarith [h1.le, h2]
  have hkey : -(low ^ (-σ) + |Real.log cap|) / (1 - β)
      ≤ E.π j n0 * uAny σ (cN E r y j a n0) := by
    unfold uNAny at hbest
    have h1 : -(low ^ (-σ) + |Real.log cap|) / (1 - β)
        = -(low ^ (-σ)) / (1 - β) - |Real.log cap| / (1 - β) := by
      ring
    linarith [hlb, hub2, hbest, h1.le]
  have hlog : -(low ^ (-σ) + |Real.log cap|)
        / ((1 - β) * E.π j n0)
      ≤ Real.log (cN E r y j a n0) := by
    have h1 : E.π j n0 * uAny σ (cN E r y j a n0)
        ≤ E.π j n0 * Real.log (cN E r y j a n0) :=
      mul_le_mul_of_nonneg_left (uAny_le_log hσ (hca n0)) (hπ n0).le
    rw [div_le_iff₀ (mul_pos hβ' (hπ n0))]
    have h2 : -(low ^ (-σ) + |Real.log cap|) / (1 - β)
        ≤ E.π j n0 * Real.log (cN E r y j a n0) :=
      le_trans hkey h1
    have h3 := mul_le_mul_of_nonneg_right h2 hβ'.le
    rw [div_mul_cancel₀ _ hβ'.ne'] at h3
    linarith [h3]
  calc Real.exp (-(low ^ (-σ) + |Real.log cap|)
        / ((1 - β) * E.π j n0))
      ≤ Real.exp (Real.log (cN E r y j a n0)) :=
        Real.exp_le_exp.mpr hlog
    _ = cN E r y j a n0 := Real.exp_log (hca n0)

/-- **One floor near log (PROVED).** For curvature in `[1, 2]`
the floor of `best_floor_ge_one_any` is at least the same
exponential with `low ^ (-σ)` read at `1 + low ^ (-2)`,
independent of curvature. This is the uniform floor the finite
diagonal spends at log households perturbed from above. -/
theorem best_floor_uniform_near_log {Nd' I' : Type*} [Fintype Nd'] [DecidableEq Nd']
    {E : TreeEcon Nd' I'} {σ : ℝ} {r : Nd' → ℝ} {y : I' → Nd' → ℝ}
    {j : I'} {a b : Nd' → ℝ} {β low cap : ℝ}
    (hσ1 : 1 ≤ σ) (hσ2 : σ ≤ 2) (hπ : ∀ n, 0 < E.π j n) (hβ : β < 1)
    (hsum : ∑ n, E.π j n ≤ 1 / (1 - β))
    (hBest : BestAny E σ r y j a) (hb : Limits E j b)
    (n0 : Nd') (hlow0 : 0 < low)
    (hlow : ∀ n, low ≤ cN E r y j b n)
    (hcap0 : 0 < cap) (hcap : ∀ n, cN E r y j a n ≤ cap) :
    Real.exp (-(1 + low ^ (-2 : ℝ) + |Real.log cap|)
        / ((1 - β) * E.π j n0))
      ≤ cN E r y j a n0 := by
  have hfl := best_floor_ge_one_any hσ1 hπ hβ hsum hBest hb n0
    hlow0 hlow hcap0 hcap
  refine le_trans ?_ hfl
  apply Real.exp_le_exp.mpr
  have hlowσ : low ^ (-σ) ≤ 1 + low ^ (-2 : ℝ) := by
    by_cases hl : 1 ≤ low
    · have h1 : low ^ (-σ) ≤ 1 := by
        have h2 := Real.rpow_le_one_of_one_le_of_nonpos hl (by linarith : -σ ≤ 0)
        exact h2
      have h3 : (0 : ℝ) ≤ low ^ (-2 : ℝ) :=
        Real.rpow_nonneg hlow0.le _
      linarith
    · have h1 : low ^ (-σ) ≤ low ^ (-2 : ℝ) := by
        have h2 : (0 : ℝ) < low⁻¹ := inv_pos.mpr hlow0
        have h3 : (1 : ℝ) ≤ low⁻¹ := by
          rw [one_le_inv₀ hlow0]; exact le_of_not_ge hl
        have h4 : (low⁻¹) ^ σ ≤ (low⁻¹) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h3 hσ2
        rwa [Real.inv_rpow hlow0.le, Real.inv_rpow hlow0.le,
          ← Real.rpow_neg hlow0.le, ← Real.rpow_neg hlow0.le] at h4
      linarith [Real.rpow_nonneg hlow0.le (-2 : ℝ)]
  have hden : (0 : ℝ) < (1 - β) * E.π j n0 :=
    mul_pos (sub_pos.mpr hβ) (hπ n0)
  have hle : -(1 + low ^ (-2 : ℝ) + |Real.log cap|)
      ≤ -(low ^ (-σ) + |Real.log cap|) := by linarith [hlowσ]
  have hmul := mul_le_mul_of_nonneg_right hle
    (inv_nonneg.mpr hden.le)
  simpa [div_eq_mul_inv] using hmul

section GoodsAny
variable {V : VTree Nd I κ J} {z : Plan Nd} {a : I → Nd → ℝ}

omit [DecidableEq Nd] in
theorem owned_all_any (hx : ∑ j, V.x0 j = 1) (hv : VoteEqAny V plain z a) (n : Nd) :
    ∑ j, ain (frame V fun j => crraUtility (V.σ j)) j (a j) n = kN V plain z n := by
  show ∑ j, (match V.tr.par n with
      | none => V.x0 j * V.P.K0
      | some m => a j m) = match V.tr.par n with
      | none => V.P.K0
      | some m => plain m (z m 0)
  rcases V.tr.par n with _ | m
  · show ∑ j, V.x0 j * V.P.K0 = V.P.K0
    rw [← sum_mul, hx, one_mul]
  · exact (hv.clear m).symm



omit [DecidableEq Nd] in
/-- What households consume beyond the cost of work, with everything else that
uses goods, is short of output by the part of output that is paid to nobody. -/
theorem goods_cons_any (hx : ∑ j, V.x0 j = 1) (hℓ : ∑ j, V.ℓ j = 1) (hP : MktReg V.prod)
    (hv : VoteEqAny V plain z a) (n : Nd) (hK : 0 < kN V plain z n) (hC : 0 < cap V z n) :
    ∑ j, CompleteLoopVoteTreeChain.cons V z a j n + z n 0 + iN V plain z n + V.lam n * yN V plain z n
        + V.prod.uc * min (V.prod.D (kN V plain z n)) (cap V z n)
        + (1 - V.prod.α - V.prod.γ - V.prod.ω) * yN V plain z n
      = yN V plain z n + (1 - V.P.δ) * kN V plain z n := by
  have h1 : ∑ j, CompleteLoopVoteTreeChain.cons V z a j n = capI V plain z n + wgN V plain z n - z n 0 := by
    show ∑ j, (capI V plain z n / kN V plain z n
      * ain (frame V fun j => crraUtility (V.σ j)) j (a j) n + V.lab j n * wgN V plain z n - a j n) = _
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, owned_all_any hx hv n, ← sum_mul, V.keep.lab_sum hℓ n, one_mul,
      div_mul_cancel₀ _ hK.ne', hv.clear n]
  have h2 : rnN V plain z n = V.prod.γ * yN V plain z n
      - V.prod.uc * min (V.prod.D (kN V plain z n)) (cap V z n) := hP.rn_eq hC hK
  rw [h1]
  unfold capI wgN
  rw [h2]
  ring

end GoodsAny

/-- **The consumption floor of a working household below log, in
an equilibrium with log allowed elsewhere (PROVED).**
`cons_floor_worker` with `best_floor_of_safe_any`. -/
theorem cons_floor_worker_any {V : VTree Nd I κ J} {lbar M ch m0 c : ℝ} {ψ : Nd → ℝ}
    (h : VHypTAny V lbar M ch ψ) {z : Plan Nd} {a : I → Nd → ℝ}
    (hv : VoteEqAny V plain z a) (hm0 : 0 < m0) (hc : 0 < c) (j : I)
    (hℓ : 0 < V.ℓ j) (hσj : V.σ j < 1) (hβ1 : V.P.β j < 1)
    (hinc : ∀ n, V.lq * yLow V.toVData lbar m0 c j ≤ (nums V plain z).2 j n)
    (hr : ∀ n, 0 ≤ (nums V plain z).1 n)
    (hcap : ∀ n, CompleteLoopVoteTreeChain.cons V z a j n ≤ gTop V.toVData M)
    (hsum : ∀ n, (∃ k, V.tr.par k = some n) →
      ∑ k ∈ Finset.univ.filter (fun k => V.tr.par k = some n), V.pr k = V.pr n)
    (hroot : ∑ n ∈ Finset.univ.filter (fun n => V.tr.par n = none), V.pr n ≤ 1)
    (n : Nd) :
    cLowA (V.σ j) (V.P.β j ^ V.tr.rank n * V.pr n) (KbA V lbar m0 c M j)
      ≤ CompleteLoopVoteTreeChain.cons V z a j n := by
  have hyLow : 0 < yLow V.toVData lbar m0 c j :=
    mul_pos hℓ (mul_pos (sub_pos.mpr h.wage_ok) (h.mreg.Y_pos hc hm0))
  have hF : (0 : ℝ) ≤ V.x0 j * V.P.K0 :=
    mul_nonneg (h.x0_nonneg j) h.reg.K0_pos.le
  exact best_floor_of_safe_any (h.σ_pos j) hσj.le
    (fun n => mul_pos (pow_pos (h.reg.β_pos j) _) (h.pr_pos n)) hβ1
    (weights_le (h.reg.β_pos j) hβ1 h.pr_pos hsum hroot)
    (hv.best j) (limits_zero hF h.reg.δ_le_one)
    (mul_pos V.keep.lq_pos hyLow)
    (fun n => cN_zero_ge hF (hr n) (hinc n))
    ((hv.best j).2.1 n |>.trans_le (hcap n)) hcap n


section InBoxAny
variable {V : VTree Nd I κ J} {lbar M ch : ℝ} {ψ : Nd → ℝ}
  (h : VHypTAny V lbar M ch ψ) {z : Plan Nd} {a : I → Nd → ℝ}
include h

omit [DecidableEq Nd] in
/-- The capacity, the split and the share are in the box, whatever carried
capital does. -/
theorem in_box_any (hv : VoteEqAny V (hold ψ M) z a) : ∃ MM, z ∈ ZBox V MM ch := by
  have hS : ∀ n, 0 ≤ z n 0 := fun n => by
    rw [hv.clear n]; exact sum_nonneg fun j _ => ((hv.best j).1 n).1
  -- up the ranks: capacity below rank `r` is in its range, so at `r` too
  have key : ∀ r n, V.tr.rank n = r → z n 1 ∈ Set.Icc (V.cl n) ch := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro n hn
      classical
      set w : Plan Nd := fun m => if V.tr.rank m < r then z m else ![0, V.cl m, z m 2, z m 3] with hw
      set z' : Plan Nd := fun m => ![z m 0, w m 1, z m 2, z m 3] with hz'
      have hz'b : z' ∈ ZBox V (∑ m, z m 0) ch := fun m => by
        refine ⟨⟨hS m, single_le_sum (f := fun m => z m 0) (fun i _ => hS i) (mem_univ m)⟩, ?_,
          hv.split_mem m, hv.share_mem m⟩
        show w m 1 ∈ _
        by_cases hm : V.tr.rank m < r
        · rw [hw]; simp only [ite_eq_left hm]; exact ih _ hm m rfl
        · rw [hw]; simp only [ite_eq_right hm]
          exact ⟨le_rfl, h.cl_le m⟩
      have hk : ∀ m, kN V (hold ψ M) z' m = kN V (hold ψ M) z m := fun m => rfl
      have hc : cap V z' n = cap V z n := by
        unfold cap
        rcases hp : V.tr.par n with _ | m
        · rfl
        · have : V.tr.rank m < r := by have := V.tr.rank_par n m hp; omega
          show w m 1 = z m 1
          rw [hw]; simp only [ite_eq_left this]
      have ho : capOut V (hold ψ M) z' n = capOut V (hold ψ M) z n := by
        unfold capOut iN spN topN topUpN yN rnN baseN
        rw [hc, hk]
        rfl
      rw [hv.build n, ← ho]
      exact capOut_mem_any h hz'b n
  exact ⟨∑ m, z m 0, fun n => ⟨⟨hS n, single_le_sum (f := fun m => z m 0) (fun i _ => hS i)
    (mem_univ n)⟩, key _ n rfl, hv.split_mem n, hv.share_mem n⟩⟩
end InBoxAny


/-- **Every vote equilibrium in the band has these bounds at
mixed curvature (PROVED).** The proof of `node_boundsM`, with
the consumption floor read only for a working household below
log, where `cons_floor_worker` pays it. -/
theorem node_bounds_any {V : VTree Nd I κ J} {lbar m0 M c ch : ℝ}
    {ψ : Nd → ℝ} (h : VHypTAny V lbar M ch ψ) (hm : 0 < m0) (hmK : m0 ≤ V.P.K0)
    (hψ : ∀ n, m0 ≤ ψ n) (hc : 0 < c) (hcT : c ≤ capTot V.P) (hcl : ∀ n, c ≤ V.cl n)
    (hβ1 : ∀ j, V.P.β j < 1)
    (hsum : ∀ n, (∃ k, V.tr.par k = some n) →
      ∑ k ∈ univ.filter (fun k => V.tr.par k = some n), V.pr k = V.pr n)
    (hroot : ∑ n ∈ univ.filter (fun n => V.tr.par n = none), V.pr n ≤ 1) {z : Plan Nd}
    {a : I → Nd → ℝ} (hv : VoteEqAny V plain z a)
    (hr : ∀ n, CompleteLoopVoteTree.Inner V n → ψ n ≤ z n 0 ∧ z n 0 ≤ M) (n : Nd) :
    NodeBoundsM V lbar m0 M c ch z a n := by
  obtain ⟨MM, hz⟩ := in_box_any h ((voteEqAny_hold_iff hr).1.mpr hv)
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
    have h1 := (split_pos_any h hz n).2.1
    have h2 : V.prod.Y c m0 ≤ yN V (hold ψ M) z n :=
      h.mreg.Y_mono hc ((hcf n).trans (cap_mem_any h hz n).1) hm ((hk n).trans (kN_mem_any h z n).1)
    rw [← hn]
    show V.lq * (V.ℓ j * _) ≤ V.lab j n * _
    rw [← mul_assoc]
    exact mul_le_mul (V.keep.lab_low j n) (mul_le_mul h1 h2 hY0.le (split_pos_any h hz n).2.2.2.le)
      (mul_pos hw0 hY0).le (lab_nonneg_any h j n)
  have hnum : ∀ n, (0 ≤ (nums V plain z).1 n ∧ (nums V plain z).1 n ≤ RbV V m0 M) ∧
      ∑ j, (nums V plain z).2 j n ≤ YbV V M := fun n => by
    have h1 := nums_mem_any (ybar := 0) h hm hk (fun j n => mul_nonneg (lab_nonneg_any h j n) (mul_nonneg hw0.le
      (h.mreg.Y_pos (cFl_pos_any h n) (kFl_pos_any h n)).le)) hz
    rw [hn] at h1
    exact ⟨h1.1 n, h1.2.2 n⟩
  have hK := kN_mem_any h z n
  rw [ek] at hK
  have hK0 : 0 < kN V plain z n := by rw [← ek]; exact kN_pos_any h z n
  have hclaim : ∀ j n, 0 ≤ a j n := fun j n => ((hv.best j).1 n).1
  have hcons : ∀ j n, 0 < CompleteLoopVoteTreeChain.cons V z a j n := fun j n => (hv.best j).2.1 n
  -- all consumption and all claims carried out are at most the goods
  -- there, at every node: the cap `cons_floor_worker` spends
  have hgoods : ∀ n, ∑ j, CompleteLoopVoteTreeChain.cons V z a j n + ∑ j, a j n ≤ gTop V.toVData M := fun n => by
    have hK := kN_mem_any h z n
    rw [ek] at hK
    have hK0 : 0 < kN V plain z n := by rw [← ek]; exact kN_pos_any h z n
    have h1 := goods_cons_any h.x0_sum h.ℓ_sum h.mreg hv n hK0 (cap_pos_any h hz n)
    have h2 := spN_bounds_any h hz n (hz n).2.2.2
    rw [es] at h2
    have hY : 0 < yN V plain z n := h.mreg.Y_pos (cap_pos_any h hz n) hK0
    have h3 := mul_nonneg (h.lam_nonneg n) hY.le
    have h4 := mul_nonneg h.mreg.uc_pos.le (lt_min (h.mreg.D_pos hK0) (cap_pos_any h hz n)).le
    have h5 := mul_nonneg (show 0 ≤ 1 - V.prod.α - V.prod.γ - V.prod.ω by linarith [h.mreg.shares]) hY.le
    have h6 : yN V plain z n ≤ V.prod.top M :=
      (h.mreg.Y_le_top (cap_pos_any h hz n) hK0).trans (h.mreg.top_mono hK0 hK.2)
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
  refine ⟨⟨(hk n).trans hK.1, hK.2⟩, ⟨(hcf n).trans (cap_mem_any h hz n).1, (cap_mem_any h hz n).2⟩,
    (hnum n).1, fun j => ⟨hinc j n, ?_⟩,
    fun j => ⟨fun hℓ hσj => cons_floor_worker_any h hv hm hc j hℓ hσj (hβ1 j)
      (hinc j) (fun n => (hnum n).1.1) (fun n => hcapCons j n) hsum hroot n,
      hcapCons j n⟩,
    fun j => ⟨hclaim j n, hcapClaim j n⟩⟩
  · exact (single_le_sum (f := fun j => (nums V plain z).2 j n)
      (fun i _ => (hylow i).trans (hinc i n)) (mem_univ j)).trans (hnum n).2


/-! ## The finite band with log allowed -/

/-- **Constants that serve every nonempty finite tree at mixed
curvature with log allowed, a household may not work.** `BandsM`
with `VoteBaseAny`, `VoteEqAny` and no `σ j ≠ 1`. Ability is
carried by `VoteBaseAny.able`; the income floor `yLow` is positive
only where `0 < D.ℓ j`. The empty tree is excluded by
`[Nonempty Nd]`, named here; the consumption floor inside
`NodeBoundsM` remains worker and below-log conditional, so this
is PARTIAL in those two named respects. No patience condition is
needed on a finite tree. Proved by `bandsAny_of_voteBaseAny`. -/
def BandsAny (D : VData I κ J) (lbar : ℝ) (k : ℕ)
    (m0 M c cT ch : ℝ) : Prop :=
  VoteBaseAny D lbar ∧
    (∀ j, 0 < D.σ j) ∧
    0 < m0 ∧ m0 ≤ D.P.K0 ∧ D.P.K0 ≤ M ∧ 0 < c ∧ c ≤ cT ∧
    (∀ j, 0 < D.ℓ j → 0 < yLow D lbar m0 c j) ∧
    ∀ (Nd : Type u) [Fintype Nd] [DecidableEq Nd] [Nonempty Nd]
      (V : VTree Nd I κ J),
      V.toVData = D →
      V.cl = (fun _ => cT) → TreeOK V.tr V.lam V.kap V.pr lbar k →
      ∑ n ∈ Finset.univ.filter (fun n => V.tr.par n = none), V.pr n ≤ 1 →
      VHypTAny V lbar M ch (fun _ => m0) ∧
      (∃ z a, VoteEqAny V plain z a ∧ Slopes V plain z a ∧
        ∀ n, Inner V n → m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
      ∀ z a, VoteEqAny V plain z a →
        (∀ n, Inner V n → m0 ≤ z n 0 ∧ z n 0 ≤ M) →
        ∀ n, NodeBoundsM V lbar m0 M c ch z a n

/-- The envelope curvature: log households read at `3 / 2`, every
other household at its own curvature. -/
noncomputable def capSig (D : VData I κ J) (j : I) : ℝ := if D.σ j = 1 then 3 / 2 else D.σ j

theorem capSig_pos {D : VData I κ J} {lbar : ℝ} (b : VoteBaseAny D lbar) (j : I) :
    0 < capSig D j ∧ capSig D j ≠ 1 := by
  unfold capSig
  by_cases h : D.σ j = 1
  · rw [ite_eq_left h]; norm_num
  · rw [ite_eq_right h]; exact ⟨b.σ_pos j, h⟩

/-- **One envelope band (PROVED).** The band found once from
`VoteBaseA` at the envelope curvature serves every approximating
curvature at most the envelope, not one, by `bands_sigM` applied
by name. -/
theorem bands_any_envelope [Nonempty I] {D : VData I κ J} {lbar : ℝ}
    (b : VoteBaseAny D lbar) (k : ℕ) :
    ∃ m0 M c cT ch, 0 < m0 ∧ m0 ≤ D.P.K0 ∧ D.P.K0 ≤ M ∧ 0 < c ∧ c ≤ cT ∧
      (∀ j, 0 < D.ℓ j → 0 < yLow D lbar m0 c j) ∧
      ∀ s : I → ℝ, (∀ j, 0 < s j ∧ s j ≠ 1 ∧ s j ≤ capSig D j) →
        BandsM.{u} (sigD D s) lbar k m0 M c cT ch := by
  obtain ⟨m0, M, c, cT, ch, hB⟩ :=
    bands_sigM (voteBaseA_of_any_sig b (fun j => capSig_pos b j)) k
  have ht := hB (capSig D) (fun j => ⟨(capSig_pos b j).1, (capSig_pos b j).2, le_rfl⟩)
  refine ⟨m0, M, c, cT, ch, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1,
    ht.2.2.2.2.2.1, ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1, fun s hs => ?_⟩
  exact hB s hs

/-- **The band at mixed curvature with log allowed, a household may
not work (PROVED)**, composed from `bands_any_envelope`: log
households are perturbed from above inside the envelope band, a
diagonal subsequence converges, best plans pass by
`first_order_any` at the uniform floor
`best_floor_uniform_near_log`, slopes pass by continuity of
marginal utility, and ballots close by `voteEqAny_of_slopes`.
No patience condition is spent on a finite tree. -/
theorem bandsAny_of_voteBaseAny [Nonempty I] {D : VData I κ J} {lbar : ℝ}
    (b : VoteBaseAny D lbar) (k : ℕ) :
    ∃ m0 M c cT ch, BandsAny.{u} D lbar k m0 M c cT ch := by
  obtain ⟨m0, M, c, cT, ch, hm0, hmK, hKM, hc, hccT, hyLow, hB⟩ :=
    bands_any_envelope b k
  refine ⟨m0, M, c, cT, ch, b, b.σ_pos, hm0, hmK, hKM, hc, hccT, hyLow,
    fun Nd _ _ _ V hV hcl t hroot => ?_⟩
  classical
  -- approximating curvatures, log perturbed from above
  set s : ℕ → I → ℝ := fun q j => if D.σ j = 1 then 1 + 1 / (q + 2 : ℝ) else D.σ j with hsdef
  have hspos : ∀ q j, 0 < s q j ∧ s q j ≠ 1 ∧ s q j ≤ capSig D j := by
    intro q j
    by_cases h : D.σ j = 1
    · have h1 : s q j = 1 + 1 / (q + 2 : ℝ) := by rw [hsdef]; simp [h]
      have hq : (0 : ℝ) < 1 / (q + 2 : ℝ) := by positivity
      have hq2 : 1 / (q + 2 : ℝ) ≤ 1 / 2 := by
        apply one_div_le_one_div_of_le (by norm_num)
        have : (0 : ℝ) ≤ q := Nat.cast_nonneg q
        linarith
      refine ⟨by rw [h1]; linarith, by rw [h1]; exact ne_of_gt (by linarith), ?_⟩
      show s q j ≤ capSig D j
      unfold capSig
      rw [ite_eq_left h, h1]
      linarith
    · have h1 : s q j = D.σ j := by rw [hsdef]; simp [h]
      refine ⟨by rw [h1]; exact b.σ_pos j, by rw [h1]; exact h, ?_⟩
      show s q j ≤ capSig D j
      unfold capSig
      rw [ite_eq_right h, h1]
  have hslim : ∀ j, Tendsto (fun q => s q j) atTop (𝓝 (D.σ j)) := by
    intro j
    by_cases h : D.σ j = 1
    · have he : (fun q => s q j) = fun q : ℕ => 1 + 1 / (q + 2 : ℝ) := by
        funext q; rw [hsdef]; simp [h]
      rw [he, h]
      have h1 : Tendsto (fun q : ℕ => (1 : ℝ) / (q + 2 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.add h1
    · have he : (fun q => s q j) = fun _ => D.σ j := by
        funext q; rw [hsdef]; simp [h]
      rw [he]; exact tendsto_const_nhds
  -- the tree at approximating curvatures
  have htree : ∀ q, VHypTA (sigV V (s q)) lbar M ch (fun _ => m0) ∧
      (∃ z a, VoteEq (sigV V (s q)) plain z a ∧ Slopes (sigV V (s q)) plain z a ∧
        ∀ n, Inner (sigV V (s q)) n → m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
      ∀ z a, VoteEq (sigV V (s q)) plain z a →
        (∀ n, Inner (sigV V (s q)) n → m0 ≤ z n 0 ∧ z n 0 ≤ M) →
        ∀ n, NodeBoundsM (sigV V (s q)) lbar m0 M c ch z a n := by
    intro q
    have hBq := (hB (s q) (hspos q)).2.2.2.2.2.2.2.2 Nd (sigV V (s q))
    refine hBq ?_ hcl t hroot
    show (sigV V (s q)).toVData = sigD D (s q)
    rw [← hV]
    rfl
  have hypq : ∀ q, VHypTA (sigV V (s q)) lbar M ch (fun _ => m0) :=
    fun q => (htree q).1
  choose zq aq hvq hsq hbandq using fun q => (htree q).2.1
  have hnbq : ∀ q n, NodeBoundsM (sigV V (s q)) lbar m0 M c ch (zq q) (aq q) n :=
    fun q => (htree q).2.2 (zq q) (aq q) (hvq q) (hbandq q)
  -- standing conditions at the tree itself
  have hVany : VHypTAny V lbar M ch (fun _ => m0) :=
    hypTAny_of_hypTA_sigV (hypq 0) (fun j => by
      have h1 : V.σ j = D.σ j := by rw [← hV]
      rw [h1]; exact b.σ_pos j)
  have hσV : ∀ j, V.σ j = D.σ j := fun j => by rw [← hV]
  have hPV : V.P = D.P := by rw [← hV]
  obtain ⟨j0⟩ := ‹Nonempty I›
  obtain ⟨n0⟩ := ‹Nonempty Nd›
  have hcTch : cT ≤ ch := by
    have h1 := (hypq 0).cl_le n0
    rwa [show (sigV V (s 0)).cl n0 = cT from congrFun hcl n0] at h1
  have hgTopEq : ∀ q, gTop (sigV V (s q)).toVData M = gTop D M := fun q => by
    unfold gTop; rw [← hV]; rfl
  have hgTop : 0 < gTop D M := by
    have h1 := (hvq 0).best j0 |>.2.1 n0
    have h2 := (hnbq 0 n0).consumption j0 |>.2
    rw [hgTopEq 0] at h2
    exact h1.trans_le h2
  set MM : ℝ := (Fintype.card I : ℝ) * gTop D M + M + ch + 1 with hMMdef
  have hMM0 : 0 ≤ MM := by
    rw [hMMdef]
    have h1 : 0 ≤ (Fintype.card I : ℝ) * gTop D M :=
      mul_nonneg (Nat.cast_nonneg _) hgTop.le
    have h2 : 0 < M := hm0.trans_le (hmK.trans hKM)
    have h3 : cT ≤ ch := hcTch
    linarith [hc, hccT]
  have haq : ∀ q j n, aq q j n ∈ Set.Icc 0 (gTop D M) := fun q j n => by
    have h1 := (hnbq q n).claims j
    rwa [hgTopEq q] at h1
  have hzboxq : ∀ q, zq q ∈ ZBox V MM ch := by
    intro q
    obtain ⟨MMq, hbox⟩ := in_boxA (hypq q)
      ((voteEq_hold_iff (hbandq q)).1.mpr (hvq q))
    intro n
    refine ⟨⟨?_, ?_⟩, (hbox n).2.1, (hbox n).2.2.1, (hbox n).2.2.2⟩
    · rw [(hvq q).clear n]
      exact sum_nonneg fun j _ => (haq q j n).1
    · rw [(hvq q).clear n]
      calc ∑ j, aq q j n ≤ ∑ _j : I, gTop D M :=
            sum_le_sum fun j _ => (haq q j n).2
        _ = (Fintype.card I : ℝ) * gTop D M := by
            rw [sum_const, card_univ, nsmul_eq_mul]
        _ ≤ MM := by
            rw [hMMdef]
            have h2 : 0 < M := hm0.trans_le (hmK.trans hKM)
            have h3 : cT ≤ ch := hcTch
            linarith [hc, hccT]
  -- diagonal subsequence
  set MM' : ℝ := MM + ch + 1 with hMM'def
  have hK : IsCompact ((Set.pi Set.univ fun _ : I => Set.pi Set.univ fun _ : Nd =>
        Set.Icc 0 (gTop D M)) ×ˢ
      Set.pi Set.univ fun _ : Nd => Set.pi Set.univ fun _ : Fin 4 =>
        Set.Icc (-MM') MM') :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc)
  have hboxMem : ∀ q n i, zq q n i ∈ Set.Icc (-MM') MM' := by
    intro q n i
    have hch0 : 0 < ch := hc.trans_le (hccT.trans hcTch)
    have hMM'1 : (1 : ℝ) ≤ MM' := by rw [hMM'def]; linarith [hMM0, hch0]
    have hMM'ge : MM + ch + 1 ≤ MM' := le_of_eq hMM'def.symm
    have hcln : V.cl n = cT := congrFun hcl n
    fin_cases i
    · show zq q n 0 ∈ Set.Icc (-MM') MM'
      exact ⟨by linarith [(hzboxq q n).1.1, hMM0, hch0, hMM'ge],
        by linarith [(hzboxq q n).1.2, hch0, hMM'ge]⟩
    · show zq q n 1 ∈ Set.Icc (-MM') MM'
      exact ⟨by linarith [(hzboxq q n).2.1.1, hc, hccT, hMM0, hch0, hMM'ge, hcln.le],
        by linarith [(hzboxq q n).2.1.2, hMM0, hMM'ge]⟩
    · have h1 := (hzboxq q n).2.2.1
      have h2 : V.tlo ≤ zq q n 2 := (V.keep.lo_ge n).trans h1.1
      have h3 : zq q n 2 ≤ V.thi := h1.2.trans (V.keep.hi_le n)
      show zq q n 2 ∈ Set.Icc (-MM') MM'
      exact ⟨by linarith [hVany.tlo_nonneg, hMM'1],
        by linarith [hVany.thi_le_one, hMM'1]⟩
    · have h1 := (hzboxq q n).2.2.2
      show zq q n 3 ∈ Set.Icc (-MM') MM'
      exact ⟨by linarith [h1.1, hMM'1], by linarith [h1.2, hMM'1]⟩
  obtain ⟨⟨a, z⟩, ⟨haBox, hzBox'⟩, φ, hφ, hl⟩ := hK.tendsto_subseq
    (x := fun q => (aq q, zq q))
    (fun q => ⟨fun j _ n _ => haq q j n, fun n _ i _ => hboxMem q n i⟩)
  -- pointwise convergence along the subsequence
  set Z : ℕ → Plan Nd := fun q => zq (φ q) with hZdef
  set A : ℕ → I → Nd → ℝ := fun q => aq (φ q) with hAdef
  have haLim : ∀ j n, Tendsto (fun q => A q j n) atTop (𝓝 (a j n)) :=
    fun j n => tendsto_pi_nhds.1 (tendsto_pi_nhds.1
      ((continuous_fst.tendsto _).comp hl) j) n
  have hzLim : ∀ n i, Tendsto (fun q => Z q n i) atTop (𝓝 (z n i)) :=
    fun n i => tendsto_pi_nhds.1 (tendsto_pi_nhds.1
      ((continuous_snd.tendsto _).comp hl) n) i
  have hzPi : Tendsto Z atTop (𝓝 z) :=
    tendsto_pi_nhds.2 fun n => tendsto_pi_nhds.2 fun i => hzLim n i
  have hband : ∀ n, Inner V n → m0 ≤ z n 0 ∧ z n 0 ≤ M := fun n hn =>
    ⟨ge_of_tendsto' (hzLim n 0) fun q => (hbandq (φ q) n hn).1,
     le_of_tendsto' (hzLim n 0) fun q => (hbandq (φ q) n hn).2⟩
  have haMem : ∀ j n, a j n ∈ Set.Icc 0 (gTop D M) :=
    fun j n => haBox j trivial n trivial
  have hzB : z ∈ ZBox V MM ch := by
    intro n
    have hclearq : ∀ q, Z q n 0 = ∑ j, A q j n := fun q => (hvq (φ q)).clear n
    have hclearLim : z n 0 = ∑ j, a j n :=
      tendsto_nhds_unique (hzLim n 0)
        ((tendsto_finsetSum _ fun j _ => haLim j n).congr fun q => (hclearq q).symm)
    refine ⟨⟨by rw [hclearLim]; exact sum_nonneg fun j _ => (haMem j n).1, ?_⟩,
      ⟨ge_of_tendsto' (hzLim n 1) fun q => (hzboxq (φ q) n).2.1.1,
       le_of_tendsto' (hzLim n 1) fun q => (hzboxq (φ q) n).2.1.2⟩,
      ⟨ge_of_tendsto' (hzLim n 2) fun q => (hzboxq (φ q) n).2.2.1.1,
       le_of_tendsto' (hzLim n 2) fun q => (hzboxq (φ q) n).2.2.1.2⟩,
      ⟨ge_of_tendsto' (hzLim n 3) fun q => (hzboxq (φ q) n).2.2.2.1,
       le_of_tendsto' (hzLim n 3) fun q => (hzboxq (φ q) n).2.2.2.2⟩⟩
    rw [hclearLim]
    calc ∑ j, a j n ≤ ∑ _j : I, gTop D M :=
          sum_le_sum fun j _ => (haMem j n).2
      _ = (Fintype.card I : ℝ) * gTop D M := by
          rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ MM := by
          rw [hMMdef]
          have h2 : 0 < M := hm0.trans_le (hmK.trans hKM)
          have h3 : cT ≤ ch := hcTch
          linarith [hc, hccT]
  have hzw : Tendsto Z atTop (𝓝[ZBox V MM ch] z) :=
    tendsto_nhdsWithin_iff.2 ⟨hzPi, Eventually.of_forall fun q => hzboxq (φ q)⟩
  have hnums : Tendsto (fun q => nums V (hold (fun _ => m0) M) (Z q)) atTop
      (𝓝 (nums V (hold (fun _ => m0) M) z)) :=
    ((nums_cont_any hVany).continuousWithinAt hzB).tendsto.comp hzw
  have hrLim : ∀ n, Tendsto (fun q => (nums V (hold (fun _ => m0) M) (Z q)).1 n)
      atTop (𝓝 ((nums V (hold (fun _ => m0) M) z).1 n)) :=
    fun n => tendsto_pi_nhds.1 ((continuous_fst.tendsto _).comp hnums) n
  have hyLim : ∀ j n, Tendsto (fun q => (nums V (hold (fun _ => m0) M) (Z q)).2 j n)
      atTop (𝓝 ((nums V (hold (fun _ => m0) M) z).2 j n)) :=
    fun j n => tendsto_pi_nhds.1 (tendsto_pi_nhds.1
      ((continuous_snd.tendsto _).comp hnums) j) n
  have hainLim : ∀ (u : I → ℝ → ℝ) j n,
      Tendsto (fun q => ain (frame V u) j (A q j) n) atTop
        (𝓝 (ain (frame V u) j (a j) n)) := fun u j n => by
    unfold ain
    rcases (frame V u).tr.par n with _ | p
    · exact tendsto_const_nhds
    · exact haLim j p
  -- consumption along the subsequence and in the limit
  set consQ : ℕ → I → Nd → ℝ := fun q j n =>
    cN (frame V fun j => uAny (V.σ j)) (nums V (hold (fun _ => m0) M) (Z q)).1
      (nums V (hold (fun _ => m0) M) (Z q)).2 j (A q j) n with hconsQdef
  set consLim : I → Nd → ℝ := fun j n =>
    cN (frame V fun j => uAny (V.σ j)) (nums V (hold (fun _ => m0) M) z).1
      (nums V (hold (fun _ => m0) M) z).2 j (a j) n with hconsLimdef
  have hconsLim : ∀ j n, Tendsto (fun q => consQ q j n) atTop (𝓝 (consLim j n)) :=
    fun j n => (((hrLim n).mul (hainLim _ j n)).add (hyLim j n)).sub (haLim j n)
  -- the carry rival and its floor
  set qq : ℝ := (1 - V.P.δ) / 2 with hqqdef
  have hδ1 : V.P.δ < 1 := by rw [hPV]; exact b.δ_lt_one
  have hqq0 : 0 ≤ qq := by rw [hqqdef]; linarith [hVany.reg.δ_le_one]
  set pl : I → Nd → ℝ := fun j n => qq * (qq ^ V.tr.rank n * (V.x0 j * V.P.K0)) with hpldef
  have hainPl : ∀ j n, ain (frame V fun j => uAny (V.σ j)) j (pl j) n
      = qq ^ V.tr.rank n * (V.x0 j * V.P.K0) := fun j n => by
    show (match V.tr.par n with
      | none => V.x0 j * V.P.K0
      | some m => pl j m) = _
    rcases hp : V.tr.par n with _ | m
    · simp [V.tr.rank_root n hp]
    · rw [V.tr.rank_par n m hp, pow_succ]; simp only [hpldef]; ring
  have hplLim : ∀ j, Limits (frame V fun j => uAny (V.σ j)) j (pl j) := by
    intro j n
    have hx : 0 ≤ qq ^ V.tr.rank n * (V.x0 j * V.P.K0) :=
      mul_nonneg (pow_nonneg hqq0 _)
        (mul_nonneg (hVany.x0_nonneg j) hVany.reg.K0_pos.le)
    refine ⟨mul_nonneg hqq0 hx, fun _ => ?_⟩
    rw [hainPl j n]
    exact mul_le_mul_of_nonneg_right
      (by show qq ≤ 1 - V.P.δ; rw [hqqdef]; linarith [hVany.reg.δ_le_one]) hx
  have hlowPos : ∀ j n, 0 < lowAble V lbar (fun _ => m0) j n :=
    fun j n => lowAble_pos (hypq 0) j n
  have hrival : ∀ q j n, lowAble V lbar (fun _ => m0) j n ≤
      cN (frame V fun j => uAny (V.σ j)) (nums V (hold (fun _ => m0) M) (Z q)).1
        (nums V (hold (fun _ => m0) M) (Z q)).2 j (pl j) n := by
    intro q j n
    have hr : 1 - V.P.δ ≤ (nums V (hold (fun _ => m0) M) (Z q)).1 n := by
      have h1 := return_ge_mixed (hypq (φ q)) (hvq (φ q)) (hbandq (φ q)) n
      rwa [← nums_plain (hbandq (φ q))] at h1
    have hy : V.lq * V.ℓ j / 2 * ((V.prod.ω - (1 - V.tlo) * lbar)
          * V.prod.Y (cFl V n) (kFl V (fun _ => m0) n))
        ≤ (nums V (hold (fun _ => m0) M) (Z q)).2 j n := by
      have hY0 : 0 < V.prod.Y (cFl V n) (kFl V (fun _ => m0) n) :=
        hVany.mreg.Y_pos (cFl_pos_any hVany n) (kFl_pos_any hVany n)
      have hw0 : 0 < V.prod.ω - (1 - V.tlo) * lbar := sub_pos.mpr hVany.wage_ok
      have hY : V.prod.Y (cFl V n) (kFl V (fun _ => m0) n)
          ≤ yN V (hold (fun _ => m0) M) (Z q) n :=
        hVany.mreg.Y_mono (cFl_pos_any hVany n)
          (cap_mem_any hVany (hzboxq (φ q)) n).1 (kFl_pos_any hVany n)
          (kN_mem_any hVany (Z q) n).1
      have hwg : (V.prod.ω - (1 - V.tlo) * lbar)
            * V.prod.Y (cFl V n) (kFl V (fun _ => m0) n)
          ≤ wgN V (hold (fun _ => m0) M) (Z q) n := by
        unfold wgN
        exact mul_le_mul (split_pos_any hVany (hzboxq (φ q)) n).2.1 hY hY0.le
          (split_pos_any hVany (hzboxq (φ q)) n).2.2.2.le
      have hlab : V.lq * V.ℓ j ≤ V.lab j n := V.keep.lab_low j n
      have hcoef : 0 ≤ V.lq * V.ℓ j / 2 :=
        div_nonneg (mul_nonneg V.keep.lq_pos.le (hVany.ℓ_nonneg j)) zero_le_two
      calc V.lq * V.ℓ j / 2 * ((V.prod.ω - (1 - V.tlo) * lbar)
              * V.prod.Y (cFl V n) (kFl V (fun _ => m0) n))
          ≤ V.lab j n * wgN V (hold (fun _ => m0) M) (Z q) n :=
            mul_le_mul (by linarith [hlab, hcoef]) hwg
              (mul_nonneg hw0.le hY0.le) (lab_nonneg_any hVany j n)
        _ = (nums V (hold (fun _ => m0) M) (Z q)).2 j n := rfl
    have hain0 : 0 ≤ ain (frame V fun j => uAny (V.σ j)) j (pl j) n := by
      rw [hainPl j n]
      exact mul_nonneg (pow_nonneg hqq0 _)
        (mul_nonneg (hVany.x0_nonneg j) hVany.reg.K0_pos.le)
    have h5 := mul_le_mul_of_nonneg_right hr hain0
    unfold cN lowAble
    rw [hainPl j n]
    show qq * (qq ^ V.tr.rank n * (V.x0 j * V.P.K0))
        + V.lq * V.ℓ j / 2 * ((V.prod.ω - (1 - V.tlo) * lbar)
          * V.prod.Y (cFl V n) (kFl V (fun _ => m0) n))
      ≤ _ * _ + _ - qq * (qq ^ V.tr.rank n * (V.x0 j * V.P.K0))
    have h6 : (1 : ℝ) - V.P.δ = qq + qq := by rw [hqqdef]; ring
    rw [h6, hainPl j n] at h5
    linarith [hy, h5]
  -- best plans along the subsequence, read with uAny
  have hbestQ : ∀ q j, BestAny (frame V fun j => uAny (V.σ j)) (s (φ q) j)
      (nums V (hold (fun _ => m0) M) (Z q)).1
      (nums V (hold (fun _ => m0) M) (Z q)).2 j (A q j) := by
    intro q j
    have h1 := (bestAny_iff_bestN (hspos (φ q) j).2.1).2 ((hvq (φ q)).best j)
    rwa [← nums_plain (hbandq (φ q))] at h1
  have hπpos : ∀ j n, 0 < (frame V fun j => uAny (V.σ j)).π j n :=
    fun j n => mul_pos (pow_pos (hVany.reg.β_pos j) _) (hVany.pr_pos n)
  have hπsum : ∀ j, ∑ n, (frame V fun j => uAny (V.σ j)).π j n
      ≤ 1 / (1 - V.P.β j) := fun j =>
    weights_le (hVany.reg.β_pos j) (by rw [hPV]; exact b.β_lt_one j)
      hVany.pr_pos t.pr_sum hroot
  have hcapQ : ∀ q j n, consQ q j n ≤ gTop D M := by
    intro q j n
    have h1 := (hnbq (φ q) n).consumption j |>.2
    rw [hgTopEq (φ q)] at h1
    show cN (frame V fun j => uAny (V.σ j))
        (nums V (hold (fun _ => m0) M) (Z q)).1
        (nums V (hold (fun _ => m0) M) (Z q)).2 j (A q j) n ≤ gTop D M
    rw [nums_plain (V := V) (ψ := fun _ => m0) (M := M) (z := Z q)
      (hbandq (φ q))]
    exact h1
  -- the uniform floor
  choose mJ hmJ using fun j =>
    Finset.exists_min_image univ (lowAble V lbar (fun _ => m0) j)
      ⟨n0, mem_univ n0⟩
  set lowMin : I → ℝ := fun j => lowAble V lbar (fun _ => m0) j (mJ j)
    with hlowMindef
  have hlowMinPos : ∀ j, 0 < lowMin j := fun j => hlowPos j (mJ j)
  have hlowMinLe : ∀ j m, lowMin j ≤ lowAble V lbar (fun _ => m0) j m :=
    fun j m => (hmJ j).2 m (mem_univ m)
  set fl : I → Nd → ℝ := fun j n =>
    if D.σ j = 1 then
      Real.exp (-(1 + (lowMin j) ^ (-2 : ℝ)
          + |Real.log (gTop D M)|)
        / ((1 - V.P.β j)
          * (frame V fun j => uAny (V.σ j)).π j n))
    else if D.σ j < 1 then
      cLowA (D.σ j) ((frame V fun j => uAny (V.σ j)).π j n)
        ((gTop D M) ^ (1 - D.σ j)
          / (2 ^ D.σ j * (1 - V.P.β j)
            * lowAble V lbar (fun _ => m0) j n))
    else
      Real.exp (-((lowMin j) ^ (-D.σ j)
          + |Real.log (gTop D M)|)
        / ((1 - V.P.β j)
          * (frame V fun j => uAny (V.σ j)).π j n))
    with hfldef
  have hflPos : ∀ j n, 0 < fl j n := by
    intro j n
    simp only [hfldef]
    by_cases h : D.σ j = 1
    · rw [ite_eq_left h]; exact Real.exp_pos _
    · rw [ite_eq_right h]
      by_cases h2 : D.σ j < 1
      · rw [ite_eq_left h2]
        exact cLowA_pos (b.σ_pos j) (hπpos j n)
          (div_pos (Real.rpow_pos_of_pos hgTop _)
            (mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos _)
              (sub_pos.mpr (by rw [hPV]; exact b.β_lt_one j)))
              (hlowPos j n)))
      · rw [ite_eq_right h2]; exact Real.exp_pos _
  have hfloorQ : ∀ q j n, fl j n ≤ consQ q j n := by
    intro q j n
    by_cases h : D.σ j = 1
    · have hs1 : s (φ q) j = 1 + 1 / ((φ q : ℝ) + 2) := by
        rw [hsdef]; simp [h]
      have hq2 : 1 / ((φ q : ℝ) + 2) ≤ 1 / 2 := by
        apply one_div_le_one_div_of_le (by norm_num)
        have : (0 : ℝ) ≤ φ q := Nat.cast_nonneg _
        linarith
      have h1 := best_floor_uniform_near_log (σ := s (φ q) j)
        (by rw [hs1]
            have hpos1 : (0 : ℝ) < 1 / ((φ q : ℝ) + 2) := by positivity
            linarith)
        (by rw [hs1]; linarith [hq2])
        (hπpos j) (by rw [hPV]; exact b.β_lt_one j) (hπsum j)
        (hbestQ q j) (hplLim j) n (hlowMinPos j)
        (fun m => (hlowMinLe j m).trans (hrival q j m))
        hgTop (hcapQ q j)
      simp only [hfldef]
      rw [ite_eq_left h]
      exact h1
    · have hs1 : s (φ q) j = D.σ j := by rw [hsdef]; simp [h]
      by_cases h2 : D.σ j < 1
      · have h1 := best_floor_at_node_any (σ := s (φ q) j)
          (by rw [hs1]; exact b.σ_pos j)
          (by rw [hs1]; exact h2.le) (hπpos j)
          (by rw [hPV]; exact b.β_lt_one j) (hπsum j)
          (hbestQ q j) (hplLim j) n (hlowPos j n) (hrival q j n)
          (fun m => (hlowPos j m).le.trans (hrival q j m))
          hgTop (hcapQ q j)
        simp only [hfldef]
        rw [ite_eq_right h, ite_eq_left h2, ← hs1]
        exact h1
      · have hσ1 : 1 ≤ D.σ j := le_of_not_gt h2
        have h1 := best_floor_ge_one_any (σ := s (φ q) j)
          (by rw [hs1]; exact hσ1) (hπpos j)
          (by rw [hPV]; exact b.β_lt_one j) (hπsum j)
          (hbestQ q j) (hplLim j) n (hlowMinPos j)
          (fun m => (hlowMinLe j m).trans (hrival q j m))
          hgTop (hcapQ q j)
        simp only [hfldef]
        rw [ite_eq_right h, ite_eq_right h2, ← hs1]
        exact h1
  have hconsPos : ∀ j n, 0 < consLim j n := fun j n =>
    (hflPos j n).trans_le (ge_of_tendsto' (hconsLim j n) fun q => hfloorQ q j n)
  -- limits, clearing, build
  have hlimA : ∀ j, Limits (frame V fun j => uAny (V.σ j)) j (a j) := by
    intro j n
    refine ⟨ge_of_tendsto' (haLim j n) fun q => (haq (φ q) j n).1, fun hk => ?_⟩
    refine le_of_tendsto_of_tendsto (haLim j n)
      (tendsto_const_nhds.mul (hainLim _ j n)) ?_
    filter_upwards with q
    exact ((hvq (φ q)).best j).1 n |>.2 hk
  have hclear : ∀ n, z n 0 = ∑ j, a j n := fun n =>
    tendsto_nhds_unique (hzLim n 0)
      ((tendsto_finsetSum _ fun j _ => haLim j n).congr
        fun q => ((hvq (φ q)).clear n).symm)
  have hbuild : ∀ n, z n 1 = capOut V (hold (fun _ => m0) M) z n := by
    intro n
    have hco : Tendsto (fun q => capOut V (hold (fun _ => m0) M) (Z q) n) atTop
        (𝓝 (capOut V (hold (fun _ => m0) M) z n)) :=
      ((capOut_cont_any hVany n).continuousWithinAt hzB).tendsto.comp hzw
    refine tendsto_nhds_unique (hzLim n 1) (hco.congr fun q => ?_)
    have h1 := (hvq (φ q)).build n
    have h2 : capOut (sigV V (s (φ q))) plain (Z q) n
        = capOut V (hold (fun _ => m0) M) (Z q) n := by
      show capOut V plain (Z q) n = capOut V (hold (fun _ => m0) M) (Z q) n
      unfold capOut iN
      rw [← spN_plain (V := V) (ψ := fun _ => m0) (M := M) (z := Z q)
        (hbandq (φ q))]
    rw [h2] at h1
    exact h1.symm
  have hσposV : ∀ j, 0 < V.σ j := fun j => by
    rw [hσV j]; exact b.σ_pos j
  -- best plans in the limit, by the first-order inequality
  have hbestLim : ∀ j, BestAny (frame V fun j => uAny (V.σ j)) (V.σ j)
      (nums V (hold (fun _ => m0) M) z).1
      (nums V (hold (fun _ => m0) M) z).2 j (a j) := by
    intro j
    refine ⟨hlimA j, hconsPos j, fun b hbLim hbPos => ?_⟩
    have hfoQ : ∀ q, ∑ n, (frame V fun j => uAny (V.σ j)).π j n
          * (consQ q j n ^ (-s (φ q) j)
            * (cN (frame V fun j => uAny (V.σ j))
                (nums V (hold (fun _ => m0) M) (Z q)).1
                (nums V (hold (fun _ => m0) M) (Z q)).2 j b n - consQ q j n)) ≤ 0 := by
      intro q
      have h1 := first_order_any (hspos (φ q) j).1 (hπpos j) (hbestQ q j) hbLim
      refine le_trans (le_of_eq (sum_congr rfl fun n _ => ?_)) h1
      congr 1
      congr 1
      simp only [hconsQdef]
      unfold dir cN
      ring
    have htermLim : ∀ n, Tendsto (fun q =>
          (frame V fun j => uAny (V.σ j)).π j n
          * (consQ q j n ^ (-s (φ q) j)
            * (cN (frame V fun j => uAny (V.σ j))
                (nums V (hold (fun _ => m0) M) (Z q)).1
                (nums V (hold (fun _ => m0) M) (Z q)).2 j b n - consQ q j n))) atTop
        (𝓝 ((frame V fun j => uAny (V.σ j)).π j n
          * (consLim j n ^ (-V.σ j)
            * (cN (frame V fun j => uAny (V.σ j))
                (nums V (hold (fun _ => m0) M) z).1
                (nums V (hold (fun _ => m0) M) z).2 j b n - consLim j n)))) := by
      intro n
      have hsqLim : Tendsto (fun q => -s (φ q) j) atTop (𝓝 (-V.σ j)) := by
        rw [hσV j]
        exact ((hslim j).comp hφ.tendsto_atTop).neg
      have hpow : Tendsto (fun q => consQ q j n ^ (-s (φ q) j)) atTop
          (𝓝 (consLim j n ^ (-V.σ j))) :=
        (hconsLim j n).rpow hsqLim (Or.inl (hconsPos j n).ne')
      have hcb : Tendsto (fun q => cN (frame V fun j => uAny (V.σ j))
            (nums V (hold (fun _ => m0) M) (Z q)).1
            (nums V (hold (fun _ => m0) M) (Z q)).2 j b n) atTop
          (𝓝 (cN (frame V fun j => uAny (V.σ j))
            (nums V (hold (fun _ => m0) M) z).1
            (nums V (hold (fun _ => m0) M) z).2 j b n)) :=
        (((hrLim n).mul tendsto_const_nhds).add (hyLim j n)).sub tendsto_const_nhds
      exact tendsto_const_nhds.mul (hpow.mul (hcb.sub (hconsLim j n)))
    have hfoLim : ∑ n, (frame V fun j => uAny (V.σ j)).π j n
          * (consLim j n ^ (-V.σ j)
            * (cN (frame V fun j => uAny (V.σ j))
                (nums V (hold (fun _ => m0) M) z).1
                (nums V (hold (fun _ => m0) M) z).2 j b n - consLim j n)) ≤ 0 :=
      le_of_tendsto' (tendsto_finsetSum _ fun n _ => htermLim n) hfoQ
    have hsup : ∀ n, (frame V fun j => uAny (V.σ j)).π j n
          * uAny (V.σ j) (cN (frame V fun j => uAny (V.σ j))
              (nums V (hold (fun _ => m0) M) z).1
              (nums V (hold (fun _ => m0) M) z).2 j b n)
        ≤ (frame V fun j => uAny (V.σ j)).π j n
          * uAny (V.σ j) (consLim j n)
          + (frame V fun j => uAny (V.σ j)).π j n
          * (consLim j n ^ (-V.σ j)
            * (cN (frame V fun j => uAny (V.σ j))
                (nums V (hold (fun _ => m0) M) z).1
                (nums V (hold (fun _ => m0) M) z).2 j b n - consLim j n)) := by
      intro n
      have h1 := uAny_support (σ := V.σ j) (c := consLim j n)
        (x := cN (frame V fun j => uAny (V.σ j))
          (nums V (hold (fun _ => m0) M) z).1
          (nums V (hold (fun _ => m0) M) z).2 j b n)
        (hσposV j) (hconsPos j n) (hbPos n)
      have h2 := mul_le_mul_of_nonneg_left h1 (hπpos j n).le
      linarith
    have h3 := sum_le_sum fun n (_ : n ∈ univ) => hsup n
    rw [sum_add_distrib] at h3
    unfold uNAny
    linarith [h3, hfoLim]
  -- slopes in the limit
  have hkNLim : ∀ n, Tendsto (fun q => kN V (hold (fun _ => m0) M) (Z q) n) atTop
      (𝓝 (kN V (hold (fun _ => m0) M) z n)) := fun n =>
    ((continuousOn_univ.1 (kN_cont_any (V := V) (ψ := fun _ => m0) (M := M) n)).tendsto z).comp hzPi
  have hcapLim : ∀ n, Tendsto (fun q => cap V (Z q) n) atTop (𝓝 (cap V z n)) :=
    fun n => ((continuousOn_univ.1 (cap_cont_any (V := V) n)).tendsto z).comp hzPi
  have hxNLim : ∀ n j, Tendsto (fun q => xN V (hold (fun _ => m0) M) (Z q) (A q) n j)
      atTop (𝓝 (xN V (hold (fun _ => m0) M) z a n j)) := fun n j =>
    (hainLim _ j n).div (hkNLim n) (kN_pos_any hVany z n).ne'
  have hmuLim : ∀ j n, Tendsto (fun q => mu (sigV V (s (φ q)))
        (hold (fun _ => m0) M) (Z q) (A q) j n) atTop
      (𝓝 (mu V (hold (fun _ => m0) M) z a j n)) := by
    intro j n
    have hsqLim : Tendsto (fun q => -s (φ q) j) atTop (𝓝 (-V.σ j)) := by
      rw [hσV j]
      exact ((hslim j).comp hφ.tendsto_atTop).neg
    have hpow : Tendsto (fun q => consQ q j n ^ (-s (φ q) j)) atTop
        (𝓝 (consLim j n ^ (-V.σ j))) :=
      (hconsLim j n).rpow hsqLim (Or.inl (hconsPos j n).ne')
    exact tendsto_const_nhds.mul hpow
  have hdSLim : ∀ n j, Tendsto (fun q => dSplit (sigV V (s (φ q)))
        (hold (fun _ => m0) M) (Z q) (A q) n j) atTop
      (𝓝 (dSplit V (hold (fun _ => m0) M) z a n j)) := fun n j =>
    (hmuLim j n).mul (tendsto_const_nhds.sub (hxNLim n j))
  have hmpcLim : ∀ n, Tendsto (fun q => mpc V (hold (fun _ => m0) M) (Z q) n) atTop
      (𝓝 (mpc V (hold (fun _ => m0) M) z n)) := fun n =>
    tendsto_const_nhds.mul
      (((hVany.mreg.bs_cont.continuousAt
          (Ioi_mem_nhds (kN_pos_any hVany z n))).tendsto.comp (hkNLim n)).mul
        ((hcapLim n).rpow_const (Or.inl (cap_pos_any hVany hzB n).ne')))
  have hmIncLim : ∀ n j, Tendsto (fun q => mInc V (hold (fun _ => m0) M) (Z q) (A q) n j)
      atTop (𝓝 (mInc V (hold (fun _ => m0) M) z a n j)) := fun n j =>
    ((hxNLim n j).mul ((((tendsto_const_nhds.sub
        ((hzLim n 2).mul tendsto_const_nhds)).mul (hmpcLim n)).add
      ((tendsto_const_nhds.mul (hmpcLim n)).sub tendsto_const_nhds)))).add
      (tendsto_const_nhds.mul (((tendsto_const_nhds.sub
        ((tendsto_const_nhds.sub (hzLim n 2)).mul tendsto_const_nhds)).mul
        (hmpcLim n))))
  have hmIncSig : ∀ q k j,
      mInc (sigV V (s (φ q))) (hold (fun _ => m0) M) (Z q) (A q) k j
        = mInc V (hold (fun _ => m0) M) (Z q) (A q) k j :=
    fun q k j => rfl
  have hdILim : ∀ n j, Tendsto
      (fun q => dInv (sigV V (s (φ q)))
        (hold (fun _ => m0) M) (Z q) (A q) n j) atTop
      (𝓝 (dInv V (hold (fun _ => m0) M) z a n j)) := by
    intro n j
    have heq : ∀ q, dInv (sigV V (s (φ q)))
          (hold (fun _ => m0) M) (Z q) (A q) n j
        = -(mu (sigV V (s (φ q))) (hold (fun _ => m0) M)
              (Z q) (A q) j n * xN V (hold (fun _ => m0) M) (Z q) (A q) n j)
          + ∑ k, if V.tr.par k = some n then
              mu (sigV V (s (φ q))) (hold (fun _ => m0) M)
                  (Z q) (A q) j k
                * mInc V (hold (fun _ => m0) M) (Z q) (A q) k j / V.bc
            else 0 := fun q => by
      unfold dInv
      simp only [hmIncSig]
      rfl
    refine Tendsto.congr (fun q => (heq q).symm) ?_
    refine (((hmuLim j n).mul (hxNLim n j)).neg).add ?_
    refine tendsto_finsetSum _ fun k _ => ?_
    by_cases hk : V.tr.par k = some n
    · simp only [ite_eq_left hk]
      exact ((hmuLim j k).mul (hmIncLim k j)).div_const _
    · simp only [ite_eq_right hk]
      exact tendsto_const_nhds
  have hwtLim : ∀ n j, Tendsto (fun q =>
        (V.rl n).weights (xN V (hold (fun _ => m0) M) (Z q) (A q) n) j) atTop
      (𝓝 ((V.rl n).weights (xN V (hold (fun _ => m0) M) z a n) j)) := fun n j =>
    ((V.keep.cont hVany.weights_cont n j).tendsto _).comp
      (tendsto_pi_nhds.2 fun j => hxNLim n j)
  have hslopesQ : ∀ q, Slopes (sigV V (s (φ q))) (hold (fun _ => m0) M) (Z q) (A q) :=
    fun q => (voteEq_hold_iff (hbandq (φ q))).2.2 (hsq (φ q))
  have hslopes : Slopes V (hold (fun _ => m0) M) z a := by
    refine ⟨fun n G hG hp => ?_, fun n G hG hp => ?_,
      fun n G hG hp => ?_, fun n G hG hp => ?_⟩
    · refine lim_of_ev (hzLim n 2) ?_
      filter_upwards [decisive_ev (hwtLim n) hG,
        (eventually_all_finset G).2 fun i hi =>
          (hdSLim n i).eventually (lt_mem_nhds (hp i hi))] with q hd hgain
      exact (hslopesQ q).split_up n G hd hgain
    · refine lim_of_ev (hzLim n 2) ?_
      filter_upwards [decisive_ev (hwtLim n) hG,
        (eventually_all_finset G).2 fun i hi =>
          (hdSLim n i).eventually (gt_mem_nhds (hp i hi))] with q hd hgain
      exact (hslopesQ q).split_down n G hd hgain
    · refine lim_of_ev (hzLim n 3) ?_
      filter_upwards [decisive_ev (hwtLim n) hG,
        (eventually_all_finset G).2 fun i hi =>
          (hdILim n i).eventually (lt_mem_nhds (hp i hi))] with q hd hgain
      exact (hslopesQ q).invest_up n G hd hgain
    · refine lim_of_ev (hzLim n 3) ?_
      filter_upwards [decisive_ev (hwtLim n) hG,
        (eventually_all_finset G).2 fun i hi =>
          (hdILim n i).eventually (gt_mem_nhds (hp i hi))] with q hd hgain
      exact (hslopesQ q).invest_down n G hd hgain
  have hvHold : VoteEqAny V (hold (fun _ => m0) M) z a :=
    voteEqAny_of_slopes hVany hzB hbestLim hclear hbuild hslopes
  have hvPlain : VoteEqAny V plain z a :=
    (voteEqAny_hold_iff hband).1.1 hvHold
  have hsPlain : Slopes V plain z a :=
    (voteEqAny_hold_iff hband).2.1 hslopes
  refine ⟨hVany, ⟨z, a, hvPlain, hsPlain, hband⟩, fun z' a' hv' hr' n => ?_⟩
  obtain ⟨nR, -, hmin⟩ := Finset.exists_min_image univ (fun n => V.tr.rank n)
    ⟨n0, mem_univ n0⟩
  have hrootPar : V.tr.par nR = none := by
    rcases hp : V.tr.par nR with _ | m
    · rfl
    · exfalso
      have h1 := hmin m (mem_univ m)
      rw [V.tr.rank_par nR m hp] at h1
      omega
  have hcCap : c ≤ capTot V.P := by
    have h1 := (hnbq 0 nR).capacity.1
    unfold cap at h1
    change c ≤ (match V.tr.par nR with
      | none => capTot V.P
      | some m => zq 0 m 1) at h1
    rw [hrootPar] at h1
    exact h1
  exact node_bounds_any hVany hm0 (by rw [hPV]; exact hmK) (fun _ => le_rfl) hc hcCap
    (fun m => by rw [hcl]; exact hccT)
    (by rw [hPV]; exact b.β_lt_one) t.pr_sum hroot hv' hr' n

/-- **NEGATIVE: deleting `σ ≠ 1` is hollow at log.** The core
utility at curvature one is zero at every consumption, and no
constant floors `log` on positive consumption. Log must enter
through `uAny`, as here, not by deleting a hypothesis. Compare
`no_able_no_floor_NEGATIVE`: with neither labour nor claims the
rival floor is exactly zero. -/
theorem crra_one_hollow_NEGATIVE :
    (∀ x : ℝ, crraUtility 1 x = 0) ∧
    ¬ ∃ B : ℝ, ∀ x : ℝ, 0 < x → B ≤ Real.log x := by
  refine ⟨fun x => by unfold crraUtility; norm_num, ?_⟩
  rintro ⟨B, hB⟩
  have h1 := hB (Real.exp (B - 1)) (Real.exp_pos _)
  rw [Real.log_exp] at h1
  linarith


/-! ## No last date, log allowed -/

section ForeverAny

variable {S : Type u} [Fintype S] [DecidableEq S] [Nonempty S]
  {W : VInf S I κ J} {lbar m0 M c cT ch : ℝ} {k : ℕ}

/-- Away from log, expected utility at `uAny` is the core one. -/
theorem uNAny_eq_uN_of_ne {Nd' I' : Type*} [Fintype Nd']
    {E : TreeEcon Nd' I'} {σ : ℝ} (hσ : σ ≠ 1)
    (r : Nd' → ℝ) (y : I' → Nd' → ℝ) (j : I') (a : Nd' → ℝ) :
    uNAny E σ r y j a = uN E σ r y j a := by
  unfold uNAny uN uAny
  exact sum_congr rfl fun n _ => by rw [ite_eq_right hσ]

/-- At log, expected utility at `uAny` is discounted `log`. -/
theorem uNAny_one_eq {Nd' I' : Type*} [Fintype Nd']
    {E : TreeEcon Nd' I'}
    (r : Nd' → ℝ) (y : I' → Nd' → ℝ) (j : I') (a : Nd' → ℝ) :
    uNAny E 1 r y j a
      = ∑ n, E.π j n * Real.log (cN E r y j a n) := by
  unfold uNAny uAny
  exact sum_congr rfl fun n _ => by rw [ite_eq_left rfl]

omit [DecidableEq S] [Nonempty S] in
/-- **The discounted absolute log of a geometric floor adds up
(PROVED).** For `0 < β < 1`, `0 < c0` and `0 < q`, the sums of
`β ^ rank * pr * |log (c0 * q ^ rank)|` converge. The log grows
at most linearly in the rank, and a discount strictly between
`β` and one pays for the rank: at each date the chances add to
one. This is the summability the log branch spends; the
exponent-zero sum at curvature one does not pay it. -/
theorem dsum_abs_log_tendsto (h : InfOK W lbar k)
    {β c0 q : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hc0 : 0 < c0) (hq : 0 < q) :
    ∃ Q, Tendsto (fun N => dsum N fun n =>
      β ^ (itree S).rank n * W.pr n
        * |Real.log (c0 * q ^ (itree S).rank n)|) atTop (𝓝 Q) := by
  set β2 : ℝ := (1 + β) / 2 with hβ2def
  have hβ2 : β < β2 := by rw [hβ2def]; linarith
  have hβ20 : 0 < β2 := hβ0.trans hβ2
  have hβ21 : β2 < 1 := by rw [hβ2def]; linarith
  set r : ℝ := β / β2 with hrdef
  have hr0 : 0 < r := div_pos hβ0 hβ20
  have hr1 : r < 1 := by
    rw [hrdef, div_lt_one hβ20]; exact hβ2
  have htr : ∀ t : ℕ, (t : ℝ) * r ^ t ≤ 1 / (1 - r) := by
    intro t
    have hbern : 1 + t * ((1 - r) / r) ≤ (1 + (1 - r) / r) ^ t :=
      one_add_mul_le_pow (by
        have h1 : (0 : ℝ) ≤ (1 - r) / r :=
          div_nonneg (by linarith) hr0.le
        linarith) t
    have he : 1 + (1 - r) / r = r⁻¹ := by field_simp; ring
    rw [he, inv_pow] at hbern
    have h2 : (t : ℝ) * ((1 - r) / r) ≤ (r ^ t)⁻¹ := by linarith
    have h3 : (t : ℝ) * r ^ t * ((1 - r) / r) ≤ 1 := by
      have h4 := mul_le_mul_of_nonneg_right h2 (pow_pos hr0 t).le
      rw [inv_mul_cancel₀ (pow_pos hr0 t).ne'] at h4
      have heq : (t : ℝ) * r ^ t * ((1 - r) / r)
          = (t : ℝ) * ((1 - r) / r) * r ^ t := by ring
      rw [heq]; exact h4
    have h5 : (0 : ℝ) < (1 - r) / r := div_pos (by linarith) hr0
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < 1 - r)]
    have h6 : (t : ℝ) * r ^ t * (1 - r)
        = ((t : ℝ) * r ^ t * ((1 - r) / r)) * r := by field_simp
    rw [h6]
    calc ((t : ℝ) * r ^ t * ((1 - r) / r)) * r
        ≤ 1 * r := mul_le_mul_of_nonneg_right h3 hr0.le
      _ ≤ 1 := by rw [one_mul]; exact hr1.le
  set A : ℝ := |Real.log c0| with hAdef
  set B : ℝ := |Real.log q| with hBdef
  set C3 : ℝ := A + B / (1 - r) with hC3def
  have hC30 : 0 ≤ C3 :=
    add_nonneg (abs_nonneg _)
      (div_nonneg (abs_nonneg _) (by linarith))
  refine CompleteLoopTreeRangeInfinite.dsum_tendsto
    (fun n => mul_nonneg
      (mul_nonneg (pow_nonneg hβ0.le _) (h.pr_pos n).le)
      (abs_nonneg _))
    (B := C3 / (1 - β2)) fun N => ?_
  have hdat : ∀ t, dat t (fun n =>
        β ^ (itree S).rank n * W.pr n
          * |Real.log (c0 * q ^ (itree S).rank n)|)
      ≤ C3 * β2 ^ t := by
    intro t
    refine le_trans (CompleteLoopTreeRangeInfinite.dat_mono
      (g := fun n => C3 * β2 ^ t * W.pr n) fun n hn => ?_) ?_
    · have hrank : (itree S).rank n = t := hn
      rw [hrank]
      have hlog : |Real.log (c0 * q ^ t)| ≤ A + t * B := by
        rw [Real.log_mul hc0.ne' (pow_ne_zero t hq.ne'),
          Real.log_pow]
        refine le_trans (abs_add_le _ _) ?_
        rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ t from Nat.cast_nonneg t)]
      have hβt : β ^ t * (A + t * B) ≤ C3 * β2 ^ t := by
        have eβ : β = r * β2 := by rw [hrdef]; field_simp
        have hA1 : β ^ t * A ≤ β2 ^ t * A :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ hβ0.le hβ2.le t) (abs_nonneg _)
        have hB1 : β ^ t * (t * B) ≤ β2 ^ t * (B / (1 - r)) := by
          have e1 : β ^ t * (t * B)
              = β2 ^ t * ((t * r ^ t) * B) := by
            rw [eβ, mul_pow]; ring
          rw [e1]
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hβ20.le t)
          calc (t * r ^ t) * B ≤ (1 / (1 - r)) * B :=
                mul_le_mul_of_nonneg_right (htr t) (abs_nonneg _)
            _ = B / (1 - r) := by ring
        calc β ^ t * (A + t * B)
            = β ^ t * A + β ^ t * (t * B) := by ring
          _ ≤ β2 ^ t * A + β2 ^ t * (B / (1 - r)) :=
              add_le_add hA1 hB1
          _ = C3 * β2 ^ t := by rw [hC3def]; ring
      calc β ^ t * W.pr n * |Real.log (c0 * q ^ t)|
          = W.pr n * (β ^ t * |Real.log (c0 * q ^ t)|) := by ring
        _ ≤ W.pr n * (β ^ t * (A + t * B)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hlog (pow_nonneg hβ0.le t))
              (h.pr_pos n).le
        _ ≤ W.pr n * (C3 * β2 ^ t) :=
            mul_le_mul_of_nonneg_left hβt (h.pr_pos n).le
        _ = C3 * β2 ^ t * W.pr n := by ring
    · have e : dat t (fun n => C3 * β2 ^ t * W.pr n)
          = C3 * β2 ^ t * dat t W.pr := by
        unfold dat; rw [mul_sum]
      rw [e, CompleteLoopTreeRangeInfinite.dat_p (chance_of h) t,
        mul_one]
  rw [CompleteLoopTreeRangeInfinite.dsum_eq]
  refine le_trans (sum_le_sum fun t _ => hdat t) ?_
  rw [← Finset.mul_sum]
  have hgeo : ∑ t ∈ range N, β2 ^ t ≤ 1 / (1 - β2) := by
    rw [one_div, ← tsum_geometric_of_lt_one hβ20.le hβ21]
    exact (summable_geometric_of_lt_one hβ20.le hβ21).sum_le_tsum
      (range N) fun t _ => pow_nonneg hβ20.le t
  calc C3 * ∑ t ∈ range N, β2 ^ t
      ≤ C3 * (1 / (1 - β2)) :=
        mul_le_mul_of_nonneg_left hgeo hC30
    _ = C3 / (1 - β2) := by ring

omit [DecidableEq S] [Nonempty S] in
/-- **A safe plan at mixed curvature with log allowed
(PROVED).** `safe_plan_mixed` at `VoteBaseAny`, with the log
summability `Qlog` added by `dsum_abs_log_tendsto`: the
discounted absolute log of the floor adds up, for a worker at a
constant floor and for an owner at a geometric floor. The
exponent sum is kept for above log. -/
theorem safe_plan_any (hb : VoteBaseAny W.toVData lbar) (h : InfOK W lbar k) (c : ℝ) {j : I} {yl : ℝ}
    (hyl : 0 < W.ℓ j → 0 < yl) (hyl0 : 0 ≤ yl)
    (hj : 0 < W.ℓ j ∨ W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1) :
    ∃ (pl low : IHist S → ℝ) (Q Qlog : ℝ), Limits (houseA W c) j pl ∧ (∀ n, 0 < low n) ∧
      (∀ n r y, 1 - W.P.δ ≤ r → yl ≤ y → low n ≤ r * ain (houseA W c) j pl n + y - pl n) ∧
      Tendsto (fun N => dsum N fun n => (houseA W c).π j n * low n ^ (1 - W.σ j)) atTop (𝓝 Q) ∧
      Tendsto (fun N => dsum N fun n =>
        (houseA W c).π j n * |Real.log (low n)|) atTop (𝓝 Qlog) := by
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
    obtain ⟨Qlog, hQlog⟩ := dsum_abs_log_tendsto h hβ0 (hb.β_lt_one j)
      (hyl hl) (q := 1) one_pos
    refine ⟨fun _ => 0, fun _ => yl, yl ^ (1 - W.σ j) * Q, Qlog,
      fun n => ⟨le_rfl, fun _ => mul_nonneg hd.le (hx n)⟩, fun _ => hyl hl, fun n r y hr hy => ?_, ?_, ?_⟩
    · linarith [mul_nonneg (hd.le.trans hr) (hx n)]
    · refine (hQ.const_mul _).congr fun N => ?_
      rw [← dsum_cmul]
      exact dsum_congr fun n _ => mul_comm _ _
    · refine hQlog.congr fun N => ?_
      exact dsum_congr fun n _ => by
        show W.P.β j ^ (itree S).rank n * W.pr n
            * |Real.log (yl * 1 ^ (itree S).rank n)|
          = W.P.β j ^ (itree S).rank n * W.pr n * |Real.log yl|
        rw [one_pow, mul_one]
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
    obtain ⟨Qlog, hQlog⟩ := dsum_abs_log_tendsto h hβ0 (hb.β_lt_one j)
      (mul_pos hs0 hx0) hq0
    refine ⟨fun n => q * (q ^ (itree S).rank n * F), fun n => s * (q ^ (itree S).rank n * F),
      (s * F) ^ (1 - W.σ j) * Q, Qlog, fun n => ⟨(mul_pos hq0 (hx n)).le, fun _ => ?_⟩,
      fun n => mul_pos hs0 (hx n), fun n r y hr hy => ?_, ?_, ?_⟩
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
    · refine hQlog.congr fun N => ?_
      refine dsum_congr fun n _ => ?_
      show W.P.β j ^ (itree S).rank n * W.pr n
          * |Real.log (s * F * q ^ (itree S).rank n)| = _
      congr 2
      congr 1
      ring


/-- **Returns are at least what is left after depreciation,
log allowed (PROVED).** `return_ge_mixed` at `VHypTAny` and
`VoteEqAny`. -/
theorem return_ge_any {Nd' : Type*} [Fintype Nd'] [DecidableEq Nd']
    {V : VTree Nd' I κ J} {ψ : Nd' → ℝ}
    (h : VHypTAny V lbar M ch ψ) {z : Plan Nd'} {a : I → Nd' → ℝ}
    (hv : VoteEqAny V plain z a)
    (hr : ∀ n, Inner V n → ψ n ≤ z n 0 ∧ z n 0 ≤ M) (n : Nd') :
    1 - V.P.δ ≤ (nums V plain z).1 n := by
  obtain ⟨MM, hz⟩ := in_box_any h ((voteEqAny_hold_iff hr).1.mpr hv)
  rw [← nums_plain (V := V) hr]
  have hK := kN_pos_any h z n
  show _ ≤ capI V (hold ψ M) z n / kN V (hold ψ M) z n
  rw [le_div_iff₀ hK]
  have h2 := pay_pos_any h hz n (hz n).2.2.2
  unfold capI iN
  linarith

omit [DecidableEq S] [Nonempty S] in
/-- **The standing conditions on the whole tree, log allowed
(PROVED).** `full_hypA` with `σ_ne_one` dropped. -/
theorem full_hypAny (h : InfOK W lbar k) (hyp : ∀ T, VHypTAny (W.cut T cT) lbar M ch (fun _ => m0)) :
    VHypTAny (W.full cT) lbar M ch (fun _ => m0) := by
  have h0 := hyp 0; let r0 : Hist S 0 := ⟨⟨0, Nat.succ_pos 0⟩, Fin.elim0⟩; exact
  { reg := h0.reg, mreg := h0.mreg, x0_nonneg := h0.x0_nonneg, x0_sum := h0.x0_sum
    work_nonneg := h0.work_nonneg, work_sum := h0.work_sum, σ_pos := h0.σ_pos
    ℓ_nonneg := h0.ℓ_nonneg, able := h0.able
    ℓ_sum := h0.ℓ_sum, δ_nonneg := h0.δ_nonneg, lam_nonneg := h.lam_nonneg
    lam_le := h.lam_le, kap_open := h.open_or, pr_pos := h.pr_pos
    dc_nonneg := h0.dc_nonneg, dc_lt_one := h0.dc_lt_one, bc_pos := h0.bc_pos
    tlo_nonneg := h0.tlo_nonneg, tlo_le := h0.tlo_le, thi_le_one := h0.thi_le_one
    cap_ok := h0.cap_ok, wage_ok := h0.wage_ok, quota := h0.quota
    weights_cont := h0.weights_cont, K0_le := h0.K0_le
    ψ_pos := fun _ => h0.ψ_pos r0, ψ_le := fun _ => h0.ψ_le r0
    le_ch := h0.le_ch, demand_ch := h0.demand_ch, cl_pos := fun _ => h0.cl_pos r0
    cl_le := fun _ => h0.cl_le r0, cl_demand := fun _ => h0.cl_demand r0
    floor_rent := fun n C K hC hC' hK hK' => (hyp n.1).floor_rent ⟨⟨n.1, Nat.lt_succ_self _⟩, n.2⟩ C K (by rw [← cFl_loc]; exact hC) hC' (by rw [← kFl_loc]; exact hK) hK' }

omit [Fintype S] [DecidableEq S] [Nonempty S] in
/-- **The standing conditions at curvature two on the whole
tree, from log allowed (PROVED).** `hypT_two` at `VHypTAny`. -/
theorem hypT_two_any_full (hfull : VHypTAny (W.full cT) lbar M ch (fun _ => m0)) :
    VHypT ((sigW W fun _ => 2).full cT) lbar M ch (fun _ => m0) := {
  reg := hfull.reg, mreg := hfull.mreg, x0_nonneg := hfull.x0_nonneg, x0_sum := hfull.x0_sum, work_nonneg := hfull.work_nonneg, work_sum := hfull.work_sum, σ_gt_one := fun _ => one_lt_two,
  ℓ_nonneg := hfull.ℓ_nonneg, able := hfull.able, ℓ_sum := hfull.ℓ_sum, δ_nonneg := hfull.δ_nonneg, lam_nonneg := hfull.lam_nonneg, lam_le := hfull.lam_le, kap_open := hfull.kap_open,
  pr_pos := hfull.pr_pos, dc_nonneg := hfull.dc_nonneg, dc_lt_one := hfull.dc_lt_one, bc_pos := hfull.bc_pos, tlo_nonneg := hfull.tlo_nonneg, tlo_le := hfull.tlo_le, thi_le_one :=
  hfull.thi_le_one, cap_ok := hfull.cap_ok, wage_ok := hfull.wage_ok, quota := hfull.quota, weights_cont := hfull.weights_cont, K0_le := hfull.K0_le, ψ_pos := hfull.ψ_pos, ψ_le :=
  hfull.ψ_le, le_ch := hfull.le_ch, demand_ch := hfull.demand_ch, cl_pos := hfull.cl_pos, cl_le := hfull.cl_le, cl_demand := hfull.cl_demand, floor_rent := hfull.floor_rent }

omit [Nonempty S] in
/-- **Best plans pass to the limit below log, log allowed
elsewhere (PROVED).** `best_below_of_limit_mixed` at
`VoteBaseAny`, `VHypTAny` and `VoteEqAny`; on a cut the best
plan is read through `uNAny_eq_uN_of_ne` at this household's
curvature below one. -/
theorem best_below_any (h : InfOK W lbar k)
    (hb : VoteBaseAny W.toVData lbar)
    {zT : ∀ T, Plan (Hist S T)} {aT : ∀ T, I → Hist S T → ℝ} {φ : ℕ → ℕ}
    {z : Plan (IHist S)} {a : I → IHist S → ℝ} (hφ : StrictMono φ)
    (hT : ∀ T, VHypTAny (W.cut T cT) lbar M ch (fun _ => m0) ∧ VoteEqAny (W.cut T cT) plain (zT T) (aT T) ∧ Slopes (W.cut T cT) plain (zT T) (aT T) ∧
      ∀ n, NodeBoundsM (W.cut T cT) lbar m0 M c ch (zT T) (aT T) n)
    (hrTend : ∀ n, Tendsto (fun q => ext (φ q) (nums (W.cut (φ q) cT) plain (zT (φ q))).1 n) atTop (𝓝 (W.r cT z n)))
    (hyTend : ∀ j n, Tendsto (fun q => ext (φ q) ((nums (W.cut (φ q) cT) plain (zT (φ q))).2 j) n) atTop (𝓝 (W.y cT z j n)))
    (ha : ∀ j n, Tendsto (fun q => ext (φ q) (aT (φ q) j) n) atTop (𝓝 (a j n)))
    (hpos : ∀ j n, 0 < cN (houseA W cT) (W.r cT z) (W.y cT z) j (a j) n)
    {pl low : I → IHist S → ℝ}
    (hpl : ∀ j, Limits (houseA W cT) j (pl j))
    (hl0 : ∀ j n, 0 < low j n)
    (hlowcut : ∀ j T n, low j (emb T n) ≤
      cN (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j))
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
    have hainStop : ∀ m : Hist S T, ain (houseA W cT) j (stopAt Mm b) (emb T m) = ain (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j))
            j bT m := fun m => by
      have e1 := ain_loc W cT j bT m (fun j => uE (W.σ j)) (fun j => uAny ((W.cut T cT).σ j)); rw [← e1, ain_eq rfl, ain_eq rfl]; rcases hp : ipar (emb T m) with _ | p
      · rfl
      · have hple : p.1 ≤ T := by
          have hr : m.1.val = p.1 + 1 := by
            simpa [itree, emb] using (itree S).rank_par (emb T m) p hp
          have hmT : m.1.val ≤ T := Nat.lt_succ_iff.mp m.1.isLt; omega
        show stopAt Mm b p = CompleteLoopTreeInf.ext T bT p; rw [ext_cut _ hple]; rfl
    have hconsB : ∀ m : Hist S T, cN (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j)) (nums (W.cut T cT) plain (zT T)).1 (nums (W.cut T cT) plain (zT T)).2
            j bT m
          = (nums (W.cut T cT) plain (zT T)).1 m * ain (houseA W cT) j (stopAt Mm b) (emb T m) + (nums (W.cut T cT) plain (zT T)).2 j m - stopAt Mm b (emb T m) :=
      fun m => by unfold cN; rw [← hainStop m]
    have hlimT : Limits (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j)) j bT := fun m => ⟨(hstop (emb T m)).1, fun hk => by
        show bT m ≤ _; rw [show bT m = stopAt Mm b (emb T m) from rfl, ← hainStop m]; exact (hstop (emb T m)).2 hk⟩
    have hposTNN : ∀ m : Hist S T, 0 ≤ cN (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j)) (nums (W.cut T cT) plain (zT T)).1 (nums (W.cut T cT) plain (zT T)).2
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
        = ain (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j))
            j (fun ν => p (emb T ν)) m := fun p m => by
      have e1 := ain_loc W cT j (fun ν => p (emb T ν)) m
        (fun j => uE (W.σ j)) (fun j => uAny ((W.cut T cT).σ j))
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
        fun j => uAny ((W.cut T cT).σ j)) j
        (fun m => pl j (emb T m)) := fun m =>
      ⟨(hpl j (emb T m)).1, fun hk => by
        show pl j (emb T m) ≤ _
        rw [← hainGen (pl j) m]; exact (hpl j (emb T m)).2 hk⟩
    set rT : Hist S T → ℝ :=
      fun m => bT m + θ * ((fun ν => pl j (emb T ν)) m - bT m) with hrTdef
    have hlimR : Limits (frame (W.cut T cT)
        fun j => uAny ((W.cut T cT).σ j)) j rT :=
      limits_mix hlimT hlimPlT hθ0.le (by linarith)
    have hposR : ∀ m : Hist S T, 0 < cN (frame (W.cut T cT)
        fun j => uAny ((W.cut T cT).σ j))
        (nums (W.cut T cT) plain (zT T)).1
        (nums (W.cut T cT) plain (zT T)).2 j rT m := fun m => by
      rw [hrTdef, cN_mix_eq]
      have h1 : (0:ℝ) ≤ (1 - θ) * cN (frame (W.cut T cT)
          fun j => uAny ((W.cut T cT).σ j))
          (nums (W.cut T cT) plain (zT T)).1
          (nums (W.cut T cT) plain (zT T)).2 j bT m :=
        mul_nonneg (by linarith) (hposTNN m)
      have h2 : 0 < θ * cN (frame (W.cut T cT)
          fun j => uAny ((W.cut T cT).σ j))
          (nums (W.cut T cT) plain (zT T)).1
          (nums (W.cut T cT) plain (zT T)).2 j
          (fun ν => pl j (emb T ν)) m :=
        mul_pos hθ0 ((hl0 j _).trans_le (hlowcut j T m))
      linarith
    have hbestT : uN (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j)) σ
          (nums (W.cut T cT) plain (zT T)).1
          (nums (W.cut T cT) plain (zT T)).2 j rT
        ≤ uN (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j)) σ
          (nums (W.cut T cT) plain (zT T)).1
          (nums (W.cut T cT) plain (zT T)).2 j (aT T j) := by
      rw [← uNAny_eq_uN_of_ne hσ1.ne, ← uNAny_eq_uN_of_ne hσ1.ne]
      exact ((hT T).2.1.best j).2.2 rT hlimR hposR
    have huN : ∀ p : Hist S T → ℝ, uN (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j)) σ (nums (W.cut T cT) plain (zT T)).1 (nums (W.cut T cT) plain (zT T)).2 j p
          = dsum (T + 1) (ext T (fun m => (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j)).π j m * crraUtility σ (cN (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j))
                (nums (W.cut T cT) plain (zT T)).1
                (nums (W.cut T cT) plain (zT T)).2 j p m))) := fun p => by
      rw [← sum_trunc]
      unfold uN; exact sum_congr rfl fun m _ => by rw [ext_emb]
    have hπsum : ∑ m, (frame (W.cut T cT)
        fun j => uAny ((W.cut T cT).σ j)).π j m
        ≤ 1 / (1 - β) := by
      have h1 := weights_le hβ0 hβ1 ((hT T).1.pr_pos)
        (cut_ok h T cT).pr_sum (root_sum h T cT)
      exact h1
    have huPl : -(1 / ((1 - β) * (1 - σ)))
        ≤ uN (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j))
          σ (nums (W.cut T cT) plain (zT T)).1
          (nums (W.cut T cT) plain (zT T)).2 j
          (fun ν => pl j (emb T ν)) := by
      unfold uN
      have hterm : ∀ m ∈ Finset.univ,
          (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j)).π j m
            * (-(1 / (1 - σ)))
          ≤ (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j)).π j m
            * crraUtility σ (cN (frame (W.cut T cT)
              fun j => uAny ((W.cut T cT).σ j))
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
          fun j => uAny ((W.cut T cT).σ j)).π j m)
          * (1 / (1 - σ)) ≤ (1 / (1 - β)) * (1 / (1 - σ)) :=
        mul_le_mul_of_nonneg_right hπsum (by positivity)
      have h2 : (1 / (1 - β)) * (1 / (1 - σ))
          = 1 / ((1 - β) * (1 - σ)) := by rw [one_div, one_div, one_div,
        ← mul_inv]
      linarith
    have huA : uN (frame (W.cut T cT)
          fun j => uAny ((W.cut T cT).σ j)) σ
          (nums (W.cut T cT) plain (zT T)).1
          (nums (W.cut T cT) plain (zT T)).2 j (aT T j)
        ≤ |crraUtility σ (gTop W.toVData M)| / (1 - β) := by
      unfold uN
      have hterm : ∀ m ∈ Finset.univ,
          (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j)).π j m
            * crraUtility σ (cN (frame (W.cut T cT)
              fun j => uAny ((W.cut T cT).σ j))
              (nums (W.cut T cT) plain (zT T)).1
              (nums (W.cut T cT) plain (zT T)).2 j (aT T j) m)
          ≤ (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j)).π j m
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
          fun j => uAny ((W.cut T cT).σ j)) σ
          (nums (W.cut T cT) plain (zT T)).1
          (nums (W.cut T cT) plain (zT T)).2 j bT
        + θ * uN (frame (W.cut T cT)
          fun j => uAny ((W.cut T cT).σ j)) σ
          (nums (W.cut T cT) plain (zT T)).1
          (nums (W.cut T cT) plain (zT T)).2 j
          (fun ν => pl j (emb T ν))
        ≤ uN (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j))
          σ (nums (W.cut T cT) plain (zT T)).1
          (nums (W.cut T cT) plain (zT T)).2 j rT := by
      unfold uN
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine sum_le_sum fun m _ => ?_
      rw [hrTdef, cN_mix_eq]
      have h1 := crra_chord hσ0 hσ1 (hposTNN m)
        ((hl0 j _).trans_le (hlowcut j T m)).le hθ0.le (by linarith)
      have hπm : (0:ℝ) ≤ (frame (W.cut T cT)
          fun j => uAny ((W.cut T cT).σ j)).π j m :=
        (mul_pos (pow_pos hβ0 _) ((hT T).1.pr_pos m)).le
      have h2 := mul_le_mul_of_nonneg_left h1 hπm
      linarith [h2]
    have hbestT' : uN (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j)) σ (nums (W.cut T cT) plain (zT T)).1 (nums (W.cut T cT) plain (zT T)).2
          j bT
        ≤ uN (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j)) σ (nums (W.cut T cT) plain (zT T)).1 (nums (W.cut T cT) plain (zT T)).2
          j (aT T j) + ε / 2 := by
      have h1 : (1 - θ) * uN (frame (W.cut T cT)
            fun j => uAny ((W.cut T cT).σ j)) σ
            (nums (W.cut T cT) plain (zT T)).1
            (nums (W.cut T cT) plain (zT T)).2 j bT
          ≤ uN (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j))
            σ (nums (W.cut T cT) plain (zT T)).1
            (nums (W.cut T cT) plain (zT T)).2 j (aT T j)
            + θ / ((1 - β) * (1 - σ)) := by
        have h4 := mul_le_mul_of_nonneg_left huPl hθ0.le
        have h5 : θ * (1 / ((1 - β) * (1 - σ)))
            = θ / ((1 - β) * (1 - σ)) := by ring
        have h6 : θ * (-(1 / ((1 - β) * (1 - σ))))
            = -(θ / ((1 - β) * (1 - σ))) := by ring
        have hbestT2 : uN (frame (W.cut T cT)
              fun j => uAny ((W.cut T cT).σ j)) σ
              (nums (W.cut T cT) plain (zT T)).1
              (nums (W.cut T cT) plain (zT T)).2 j rT
            ≤ uN (frame (W.cut T cT)
              fun j => uAny ((W.cut T cT).σ j)) σ
              (nums (W.cut T cT) plain (zT T)).1
              (nums (W.cut T cT) plain (zT T)).2 j (aT T j) := hbestT
        linarith [hchord, hbestT2, h4, h5.le, h6.le]
      have h2 : uN (frame (W.cut T cT)
            fun j => uAny ((W.cut T cT).σ j)) σ
            (nums (W.cut T cT) plain (zT T)).1
            (nums (W.cut T cT) plain (zT T)).2 j bT
          ≤ uN (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j))
            σ (nums (W.cut T cT) plain (zT T)).1
            (nums (W.cut T cT) plain (zT T)).2 j (aT T j)
            + θ * C2 / (1 - θ) := by
        have hθ' : (0 : ℝ) < 1 - θ := by linarith
        have h3 : θ * C2 = θ * (|crraUtility σ (gTop W.toVData M)| / (1 - β))
            + θ / ((1 - β) * (1 - σ)) := by
          rw [hC2def]; field_simp
        have h4 := mul_le_mul_of_nonneg_left huA hθ0.le
        have h6 : (uN (frame (W.cut T cT)
              fun j => uAny ((W.cut T cT).σ j)) σ
              (nums (W.cut T cT) plain (zT T)).1
              (nums (W.cut T cT) plain (zT T)).2 j bT
            - uN (frame (W.cut T cT)
              fun j => uAny ((W.cut T cT).σ j)) σ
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
    have hheadBeq : dsum Mm (ext T (fun m => (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j)).π j m * crraUtility σ (cN (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j))
            (nums (W.cut T cT) plain (zT T)).1
            (nums (W.cut T cT) plain (zT T)).2 j bT m))) = dsum Mm (Fb q) := dsum_congr fun n hn => by
        have hemb : emb T (cutN T n (hn.le.trans hq.le)) = n := rfl
        rw [ext_cut _ (hn.le.trans hq.le), hconsB, hemb, ain_stop rfl hn.le, show stopAt Mm b n = b n from ite_eq_left hn, show (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j)).π j
              (cutN T n (hn.le.trans hq.le)) = π n from rfl, ← ext_cut (nums (W.cut T cT) plain (zT T)).1 (hn.le.trans hq.le),
          ← ext_cut ((nums (W.cut T cT) plain (zT T)).2 j) (hn.le.trans hq.le)]
    have hheadAeq : dsum Mm (ext T (fun m => (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j)).π j m * crraUtility σ (cN (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j))
            (nums (W.cut T cT) plain (zT T)).1
            (nums (W.cut T cT) plain (zT T)).2 j (aT T j) m))) = dsum Mm (Fa q) := dsum_congr fun n hn => by
        have hain : ain (houseA W cT) j (ext T (aT T j)) n = ain (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j))
              j (aT T j) (cutN T n (hn.le.trans hq.le)) := ain_loc W cT j (aT T j) (cutN T n (hn.le.trans hq.le)) _ _
        rw [ext_cut _ (hn.le.trans hq.le)]
        show π n * crraUtility σ (cN (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j)) (nums (W.cut T cT) plain (zT T)).1 (nums (W.cut T cT) plain (zT T)).2
          j (aT T j) (cutN T n (hn.le.trans hq.le))) = Fa q n
        unfold cN; simp only [hFa]
        rw [← hain, ← ext_cut (nums (W.cut T cT) plain (zT T)).1 (hn.le.trans hq.le), ← ext_cut ((nums (W.cut T cT) plain (zT T)).2 j) (hn.le.trans hq.le), ← ext_cut (aT T j) (hn.le.trans hq.le)]
    have htailW : dIco Mm (T + 1) π ≤ β ^ Mm / (1 - β) := tail_weight_le h hβ0 hβ1 Mm (T + 1)
    have htailB : -(1 / (1 - σ)) * (β ^ Mm / (1 - β)) ≤ dIco Mm (T + 1) (ext T (fun m => (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j)).π j m * crraUtility σ (cN (frame (W.cut T cT)
              fun j => uAny ((W.cut T cT).σ j))
            (nums (W.cut T cT) plain (zT T)).1
            (nums (W.cut T cT) plain (zT T)).2 j bT m))) := by
      have h1 : dIco Mm (T + 1) (fun n => π n * (-(1 / (1 - σ)))) ≤ dIco Mm (T + 1) (ext T (fun m => (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j)).π j m
            * crraUtility σ (cN (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j)) (nums (W.cut T cT) plain (zT T)).1 (nums (W.cut T cT) plain (zT T)).2 j bT m))) :=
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
    have htailA : dIco Mm (T + 1) (ext T (fun m => (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j)).π j m * crraUtility σ (cN (frame (W.cut T cT)
              fun j => uAny ((W.cut T cT).σ j))
            (nums (W.cut T cT) plain (zT T)).1
            (nums (W.cut T cT) plain (zT T)).2 j (aT T j) m)))
        ≤ |crraUtility σ (gTop W.toVData M)| * (β ^ Mm / (1 - β)) := by
      have h1 : dIco Mm (T + 1) (ext T (fun m => (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j)).π j m * crraUtility σ (cN (frame (W.cut T cT)
                fun j => uAny ((W.cut T cT).σ j))
              (nums (W.cut T cT) plain (zT T)).1
              (nums (W.cut T cT) plain (zT T)).2 j (aT T j) m)))
          ≤ dIco Mm (T + 1) (fun n => π n * |crraUtility σ (gTop W.toVData M)|) := dIco_mono (fun n => by
          by_cases hn : n.1 ≤ T
          · rw [ext_cut _ hn]
            refine mul_le_mul_of_nonneg_left ?_ (hπpos n).le
            have hcons := ((hT T).2.2.2 (cutN T n hn)).consumption j
            have hposc : 0 < cN (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j)) (nums (W.cut T cT) plain (zT T)).1 (nums (W.cut T cT) plain (zT T)).2 j (aT T j) (cutN T n hn) :=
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

omit [DecidableEq S] [Nonempty S] in
/-- **Best plans pass to the limit at log (PROVED).** The third
branch beside `best_below_any` and `catch_limit`. On a cut the
stopped rival is mixed with a small weight `θ` of the safe
rival. On the head, mixed consumption is at least `1 - θ` of
the rival's, costing `|log (1 - θ)| / (1 - β)`; on the tail it
is at least `θ` of the safe floor, costing the discounted
absolute log of the floor, paid by `Qlog` from
`safe_plan_any`, and the equilibrium tail is capped by the
goods cap. No log chord at zero consumption is used. -/
theorem best_log_of_limit (h : InfOK W lbar k)
    (hb : VoteBaseAny W.toVData lbar)
    {zT : ∀ T, Plan (Hist S T)} {aT : ∀ T, I → Hist S T → ℝ} {φ : ℕ → ℕ}
    {z : Plan (IHist S)} {a : I → IHist S → ℝ} (hφ : StrictMono φ)
    (hT : ∀ T, VHypTAny (W.cut T cT) lbar M ch (fun _ => m0) ∧
      VoteEqAny (W.cut T cT) plain (zT T) (aT T) ∧
      Slopes (W.cut T cT) plain (zT T) (aT T) ∧
      ∀ n, NodeBoundsM (W.cut T cT) lbar m0 M c ch (zT T) (aT T) n)
    (hrTend : ∀ n, Tendsto (fun q => ext (φ q) (nums (W.cut (φ q) cT) plain (zT (φ q))).1 n)
      atTop (𝓝 (W.r cT z n)))
    (hyTend : ∀ j n, Tendsto (fun q => ext (φ q)
        ((nums (W.cut (φ q) cT) plain (zT (φ q))).2 j) n)
      atTop (𝓝 (W.y cT z j n)))
    (ha : ∀ j n, Tendsto (fun q => ext (φ q) (aT (φ q) j) n)
      atTop (𝓝 (a j n)))
    (hpos : ∀ j n, 0 < cN (houseA W cT) (W.r cT z) (W.y cT z) j (a j) n)
    {pl low : I → IHist S → ℝ}
    (hpl : ∀ j, Limits (houseA W cT) j (pl j))
    (hl0 : ∀ j n, 0 < low j n)
    (hlowcut : ∀ j T n, low j (emb T n) ≤
      cN (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j))
        (nums (W.cut T cT) plain (zT T)).1
        (nums (W.cut T cT) plain (zT T)).2 j
        (fun m => pl j (emb T m)) n)
    (hQlog : ∀ j, ∃ Qlog, Tendsto (fun N => dsum N fun n =>
      (houseA W cT).π j n * |Real.log (low j n)|) atTop (𝓝 Qlog))
    (hyl0 : ∀ j, 0 ≤ W.lq * yLow W.toVData lbar m0 c j) :
    ∀ j, W.σ j = 1 → ∀ b, Limits (houseA W cT) j b →
      (∀ n, 0 < cN (houseA W cT) (W.r cT z) (W.y cT z) j b n) →
      ∀ ε > 0, ∀ᶠ N in atTop,
        valN (atNum (houseA W cT) (W.r cT z) (W.y cT z)) 0 j b N
        ≤ valN (atNum (houseA W cT) (W.r cT z) (W.y cT z)) 0 j (a j) N
          + ε := by
  classical
  intro j hσj b hbl hbpos ε hε
  set β := W.P.β j with hβdef
  set π : IHist S → ℝ := fun n => β ^ n.1 * W.pr n with hπdef
  have hβ0 : 0 < β := hb.reg.β_pos j
  have hβ1 : β < 1 := hb.β_lt_one j
  have hπpos : ∀ n, 0 < π n :=
    fun n => mul_pos (pow_pos hβ0 _) (h.pr_pos n)
  have hF : 0 ≤ (houseA W cT).F0 j :=
    mul_nonneg (hb.x0_nonneg j) hb.reg.K0_pos.le
  obtain ⟨Qlog, hQlogj⟩ := hQlog j
  set θ : ℝ := min (1 / 2) (ε * (1 - β) / 16) with hθdef
  have hθ0 : 0 < θ := lt_min (by norm_num)
    (div_pos (mul_pos hε (by linarith)) (by norm_num))
  have hθ1 : θ ≤ 1 / 2 := min_le_left _ _
  have hθerr : |Real.log (1 - θ)| / (1 - β) ≤ ε / 8 := by
    have hlog : |Real.log (1 - θ)| ≤ 2 * θ := by
      have h1 : Real.log (1 - θ) ≤ 0 :=
        Real.log_nonpos (by linarith) (by linarith)
      rw [abs_of_nonpos h1, ← Real.log_inv]
      have h2 : (1 - θ)⁻¹ ≤ 1 + 2 * θ := by
        rw [inv_le_iff_one_le_mul₀ (by linarith : (0 : ℝ) < 1 - θ)]
        nlinarith [hθ0.le, hθ1]
      have h3 := Real.log_le_sub_one_of_pos
        (inv_pos.mpr (by linarith : (0 : ℝ) < 1 - θ))
      linarith
    have hθ2 : θ ≤ ε * (1 - β) / 16 := min_le_right _ _
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - β)]
    nlinarith [hlog, hθ2, hε.le, hβ1]
  have htailTend : Tendsto (fun Mm =>
        |Real.log (gTop W.toVData M)| * (β ^ Mm / (1 - β))
        + |Real.log θ| * (β ^ Mm / (1 - β))
        + (Qlog - dsum Mm fun n =>
            (houseA W cT).π j n * |Real.log (low j n)|))
      atTop (𝓝 0) := by
    have hpow : Tendsto (fun Mm => β ^ Mm / (1 - β)) atTop (𝓝 0) := by
      have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one
        hβ0.le hβ1).div_const (1 - β)
      simpa using h1
    have hdiff : Tendsto (fun Mm => Qlog - dsum Mm fun n =>
          (houseA W cT).π j n * |Real.log (low j n)|)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun Mm => Qlog - dsum Mm fun n =>
            (houseA W cT).π j n * |Real.log (low j n)|)
          atTop (𝓝 (Qlog - Qlog)) :=
        tendsto_const_nhds.sub hQlogj
      simpa using h1
    simpa using ((hpow.const_mul
        |Real.log (gTop W.toVData M)|).add
        (hpow.const_mul |Real.log θ|)).add hdiff
  obtain ⟨Mm0, hMm0⟩ := eventually_atTop.1
    (htailTend.eventually_lt_const (half_pos hε))
  have hainTend : ∀ n, Tendsto
      (fun q => ain (houseA W cT) j (ext (φ q) (aT (φ q) j)) n)
      atTop (𝓝 (ain (houseA W cT) j (a j) n)) := fun n => by
    simp only [ain_eq (E := houseA W cT) rfl]
    rcases ipar n with _ | p
    · exact tendsto_const_nhds
    · exact ha j p
  have hval : ∀ (p : IHist S → ℝ),
      (∀ n, 0 < cN (houseA W cT) (W.r cT z) (W.y cT z) j p n) →
      ∀ N, valN (atNum (houseA W cT) (W.r cT z) (W.y cT z)) 0 j p N
        = dsum N (fun n => π n * Real.log
            (cN (houseA W cT) (W.r cT z) (W.y cT z) j p n)) :=
    fun p hp N => dsum_congr fun n _ => by
      show π n * uE (W.σ j)
          (cN (houseA W cT) (W.r cT z) (W.y cT z) j p n) = _
      rw [uE_eq (hp n), hσj]
      unfold uAny
      rw [ite_eq_left rfl]
  have key : ∀ Mm, Mm0 ≤ Mm →
      dsum Mm (fun n => π n * Real.log
          (cN (houseA W cT) (W.r cT z) (W.y cT z) j b n))
        ≤ dsum Mm (fun n => π n * Real.log
            (cN (houseA W cT) (W.r cT z) (W.y cT z) j (a j) n))
          + ε := by
    intro Mm hMm
    set Fb : ℕ → IHist S → ℝ := fun q n => π n * Real.log
      (ext (φ q) (nums (W.cut (φ q) cT) plain (zT (φ q))).1 n
        * ain (houseA W cT) j b n
        + ext (φ q) ((nums (W.cut (φ q) cT) plain (zT (φ q))).2 j) n
        - b n) with hFb
    set Fa : ℕ → IHist S → ℝ := fun q n => π n * Real.log
      (ext (φ q) (nums (W.cut (φ q) cT) plain (zT (φ q))).1 n
        * ain (houseA W cT) j (ext (φ q) (aT (φ q) j)) n
        + ext (φ q) ((nums (W.cut (φ q) cT) plain (zT (φ q))).2 j) n
        - ext (φ q) (aT (φ q) j) n) with hFa
    have hcbTend : ∀ n, Tendsto (fun q =>
          ext (φ q) (nums (W.cut (φ q) cT) plain (zT (φ q))).1 n
            * ain (houseA W cT) j b n
            + ext (φ q) ((nums (W.cut (φ q) cT) plain (zT (φ q))).2 j) n
            - b n)
        atTop (𝓝 (cN (houseA W cT) (W.r cT z) (W.y cT z) j b n)) :=
      fun n => (((hrTend n).mul tendsto_const_nhds).add
        (hyTend j n)).sub tendsto_const_nhds
    have hcaTend : ∀ n, Tendsto (fun q =>
          ext (φ q) (nums (W.cut (φ q) cT) plain (zT (φ q))).1 n
            * ain (houseA W cT) j (ext (φ q) (aT (φ q) j)) n
            + ext (φ q) ((nums (W.cut (φ q) cT) plain (zT (φ q))).2 j) n
            - ext (φ q) (aT (φ q) j) n)
        atTop (𝓝 (cN (houseA W cT) (W.r cT z) (W.y cT z) j (a j) n)) :=
      fun n => (((hrTend n).mul (hainTend n)).add
        (hyTend j n)).sub (ha j n)
    have hheadB : Tendsto (fun q => dsum Mm (Fb q)) atTop
        (𝓝 (dsum Mm (fun n => π n * Real.log
          (cN (houseA W cT) (W.r cT z) (W.y cT z) j b n)))) := by
      unfold dsum
      refine tendsto_finsetSum _ fun t _ =>
        tendsto_finsetSum _ fun hh _ => ?_
      exact tendsto_const_nhds.mul
        ((Real.continuousAt_log (hbpos ⟨t, hh⟩).ne').tendsto.comp
          (hcbTend ⟨t, hh⟩))
    have hheadA : Tendsto (fun q => dsum Mm (Fa q)) atTop
        (𝓝 (dsum Mm (fun n => π n * Real.log
          (cN (houseA W cT) (W.r cT z) (W.y cT z) j (a j) n)))) := by
      unfold dsum
      refine tendsto_finsetSum _ fun t _ =>
        tendsto_finsetSum _ fun hh _ => ?_
      exact tendsto_const_nhds.mul
        ((Real.continuousAt_log (hpos j ⟨t, hh⟩).ne').tendsto.comp
          (hcaTend ⟨t, hh⟩))
    refine le_of_tendsto_of_tendsto hheadB
      (hheadA.add tendsto_const_nhds) ?_
    have hevM : ∀ᶠ q in atTop, Mm < φ q :=
      eventually_atTop.2 ⟨Mm + 1, fun q hq =>
        lt_of_lt_of_le (show Mm < q by omega) (hφ.id_le q)⟩
    have hposHead : ∀ᶠ q in atTop, ∀ n : IHist S, n.1 < Mm →
        0 < ext (φ q) (nums (W.cut (φ q) cT) plain (zT (φ q))).1 n
          * ain (houseA W cT) j b n
          + ext (φ q) ((nums (W.cut (φ q) cT) plain (zT (φ q))).2 j) n
          - b n := by
      have hev := (eventually_all_finset (Finset.range Mm)).2
        fun t ht => (eventually_all_finset Finset.univ).2
          fun hh _ => (hcbTend ⟨t, hh⟩).eventually
            (lt_mem_nhds (hbpos ⟨t, hh⟩))
      filter_upwards [hev] with q hq n hn
      exact hq n.1 (Finset.mem_range.2 hn) n.2 (Finset.mem_univ _)
    filter_upwards [hevM, hposHead] with q hq hqpos
    set T := φ q with hTdef
    set bT : Hist S T → ℝ := fun m => stopAt Mm b (emb T m) with hbT
    have hstop : Limits (houseA W cT) j (stopAt Mm b) :=
      stop_limits rfl hF
        (by show (0 : ℝ) ≤ 1 - W.P.δ; linarith [hb.δ_lt_one]) hbl Mm
    have hainStop : ∀ m : Hist S T,
        ain (houseA W cT) j (stopAt Mm b) (emb T m)
        = ain (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j))
            j bT m := fun m => by
      have e1 := ain_loc W cT j bT m (fun j => uE (W.σ j))
        (fun j => uAny ((W.cut T cT).σ j))
      rw [← e1, ain_eq rfl, ain_eq rfl]
      rcases hp : ipar (emb T m) with _ | p
      · rfl
      · have hple : p.1 ≤ T := by
          have hr : m.1.val = p.1 + 1 := by
            simpa [itree, emb] using (itree S).rank_par (emb T m) p hp
          have hmT : m.1.val ≤ T := Nat.lt_succ_iff.mp m.1.isLt
          omega
        show stopAt Mm b p = CompleteLoopTreeInf.ext T bT p
        rw [ext_cut _ hple]; rfl
    have hconsB : ∀ m : Hist S T,
        cN (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j))
            (nums (W.cut T cT) plain (zT T)).1
            (nums (W.cut T cT) plain (zT T)).2 j bT m
          = (nums (W.cut T cT) plain (zT T)).1 m
            * ain (houseA W cT) j (stopAt Mm b) (emb T m)
            + (nums (W.cut T cT) plain (zT T)).2 j m
            - stopAt Mm b (emb T m) :=
      fun m => by unfold cN; rw [← hainStop m]
    have hlimT : Limits (frame (W.cut T cT)
        fun j => uAny ((W.cut T cT).σ j)) j bT := fun m =>
      ⟨(hstop (emb T m)).1, fun hk => by
        show bT m ≤ _
        rw [show bT m = stopAt Mm b (emb T m) from rfl,
          ← hainStop m]
        exact (hstop (emb T m)).2 hk⟩
    have hposTNN : ∀ m : Hist S T, 0 ≤
        cN (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j))
          (nums (W.cut T cT) plain (zT T)).1
          (nums (W.cut T cT) plain (zT T)).2 j bT m := fun m => by
      rw [hconsB m]
      by_cases hm : m.1.val < Mm
      · rw [ain_stop rfl (show (emb T m).1 ≤ Mm from hm.le),
          show stopAt Mm b (emb T m) = b (emb T m) from ite_eq_left hm]
        have h1 := hqpos (emb T m) hm
        rw [ext_emb, ext_emb] at h1
        exact h1.le
      · rw [show stopAt Mm b (emb T m) = 0 from ite_eq_right hm,
          sub_zero]
        have hy : W.lq * yLow W.toVData lbar m0 c j
            ≤ (nums (W.cut T cT) plain (zT T)).2 j m :=
          (((hT T).2.2.2 m).income j).1
        have hr0 : 0 ≤ (nums (W.cut T cT) plain (zT T)).1 m :=
          ((hT T).2.2.2 m).returns.1
        have hain0 : 0 ≤ ain (houseA W cT) j (stopAt Mm b) (emb T m) :=
          ain_nonneg rfl hF (fun n => (hstop n).1) _
        linarith [hyl0 j, mul_nonneg hr0 hain0]
    have hainGen : ∀ (p : IHist S → ℝ) (m : Hist S T),
        ain (houseA W cT) j p (emb T m)
        = ain (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j))
            j (fun ν => p (emb T ν)) m := fun p m => by
      have e1 := ain_loc W cT j (fun ν => p (emb T ν)) m
        (fun j => uE (W.σ j)) (fun j => uAny ((W.cut T cT).σ j))
      rw [← e1, ain_eq rfl, ain_eq rfl]
      rcases hp : ipar (emb T m) with _ | pp
      · rfl
      · have hple : pp.1 ≤ T := by
          have hr : m.1.val = pp.1 + 1 := by
            simpa [itree, emb] using (itree S).rank_par (emb T m) pp hp
          have hmT : m.1.val ≤ T := Nat.lt_succ_iff.mp m.1.isLt
          omega
        show p pp = CompleteLoopTreeInf.ext T (fun ν => p (emb T ν)) pp
        rw [ext_cut _ hple]; rfl
    have hlimPlT : Limits (frame (W.cut T cT)
        fun j => uAny ((W.cut T cT).σ j)) j
        (fun m => pl j (emb T m)) := fun m =>
      ⟨(hpl j (emb T m)).1, fun hk => by
        show pl j (emb T m) ≤ _
        rw [← hainGen (pl j) m]
        exact (hpl j (emb T m)).2 hk⟩
    set rT : Hist S T → ℝ :=
      fun m => bT m + θ * ((fun ν => pl j (emb T ν)) m - bT m) with hrTdef
    have hlimR : Limits (frame (W.cut T cT)
        fun j => uAny ((W.cut T cT).σ j)) j rT :=
      limits_mix hlimT hlimPlT hθ0.le (by linarith)
    have hposR : ∀ m : Hist S T, 0 <
        cN (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j))
          (nums (W.cut T cT) plain (zT T)).1
          (nums (W.cut T cT) plain (zT T)).2 j rT m := fun m => by
      rw [hrTdef, cN_mix_eq]
      have h1 : (0 : ℝ) ≤ (1 - θ) *
          cN (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j))
            (nums (W.cut T cT) plain (zT T)).1
            (nums (W.cut T cT) plain (zT T)).2 j bT m :=
        mul_nonneg (by linarith) (hposTNN m)
      have h2 : 0 < θ *
          cN (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j))
            (nums (W.cut T cT) plain (zT T)).1
            (nums (W.cut T cT) plain (zT T)).2 j
            (fun ν => pl j (emb T ν)) m :=
        mul_pos hθ0 ((hl0 j _).trans_le (hlowcut j T m))
      linarith
    have hbestT : dsum (T + 1) (ext T (fun m =>
          (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j)).π j m
            * Real.log (cN (frame (W.cut T cT)
                fun j => uAny ((W.cut T cT).σ j))
              (nums (W.cut T cT) plain (zT T)).1
              (nums (W.cut T cT) plain (zT T)).2 j rT m)))
        ≤ dsum (T + 1) (ext T (fun m =>
          (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j)).π j m
            * Real.log (cN (frame (W.cut T cT)
                fun j => uAny ((W.cut T cT).σ j))
              (nums (W.cut T cT) plain (zT T)).1
              (nums (W.cut T cT) plain (zT T)).2 j (aT T j) m))) := by
      have h1 := ((hT T).2.1.best j).2.2 rT hlimR hposR
      have hσT : (W.cut T cT).σ j = 1 := hσj
      rw [hσT, uNAny_one_eq, uNAny_one_eq] at h1
      rw [← sum_trunc, ← sum_trunc]
      simp only [ext_emb]
      exact h1
    rw [dsum_split (by omega : Mm ≤ T + 1),
      dsum_split (by omega : Mm ≤ T + 1)] at hbestT
    have hheadAeq : dsum Mm (ext T (fun m =>
          (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j)).π j m
            * Real.log (cN (frame (W.cut T cT)
                fun j => uAny ((W.cut T cT).σ j))
              (nums (W.cut T cT) plain (zT T)).1
              (nums (W.cut T cT) plain (zT T)).2 j (aT T j) m)))
        = dsum Mm (Fa q) := dsum_congr fun n hn => by
      have hain : ain (houseA W cT) j (ext T (aT T j)) n
          = ain (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j))
              j (aT T j) (cutN T n (hn.le.trans hq.le)) :=
        ain_loc W cT j (aT T j) (cutN T n (hn.le.trans hq.le)) _ _
      rw [ext_cut _ (hn.le.trans hq.le)]
      show π n * Real.log (cN (frame (W.cut T cT)
            fun j => uAny ((W.cut T cT).σ j))
          (nums (W.cut T cT) plain (zT T)).1
          (nums (W.cut T cT) plain (zT T)).2
          j (aT T j) (cutN T n (hn.le.trans hq.le))) = Fa q n
      unfold cN
      simp only [hFa]
      rw [← hain, ← ext_cut (nums (W.cut T cT) plain (zT T)).1
          (hn.le.trans hq.le),
        ← ext_cut ((nums (W.cut T cT) plain (zT T)).2 j)
          (hn.le.trans hq.le),
        ← ext_cut (aT T j) (hn.le.trans hq.le)]
    have htailW : dIco Mm (T + 1) π ≤ β ^ Mm / (1 - β) :=
      tail_weight_le h hβ0 hβ1 Mm (T + 1)
    have hheadR : dsum Mm (Fb q) + Real.log (1 - θ) / (1 - β)
        ≤ dsum Mm (ext T (fun m =>
          (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j)).π j m
            * Real.log (cN (frame (W.cut T cT)
                fun j => uAny ((W.cut T cT).σ j))
              (nums (W.cut T cT) plain (zT T)).1
              (nums (W.cut T cT) plain (zT T)).2 j rT m))) := by
      have hterm : ∀ n : IHist S, n.1 < Mm →
          Fb q n + π n * Real.log (1 - θ)
            ≤ ext T (fun m =>
              (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j)).π j m
                * Real.log (cN (frame (W.cut T cT)
                    fun j => uAny ((W.cut T cT).σ j))
                  (nums (W.cut T cT) plain (zT T)).1
                  (nums (W.cut T cT) plain (zT T)).2 j rT m)) n := by
        intro n hn
        have hnT : n.1 ≤ T := hn.le.trans hq.le
        rw [ext_cut _ hnT]
        have hconsb : cN (frame (W.cut T cT)
              fun j => uAny ((W.cut T cT).σ j))
            (nums (W.cut T cT) plain (zT T)).1
            (nums (W.cut T cT) plain (zT T)).2 j bT (cutN T n hnT)
            = ext T (nums (W.cut T cT) plain (zT T)).1 n
              * ain (houseA W cT) j b n
              + ext T ((nums (W.cut T cT) plain (zT T)).2 j) n
              - b n := by
          rw [hconsB]
          show (nums (W.cut T cT) plain (zT T)).1 (cutN T n hnT)
              * ain (houseA W cT) j (stopAt Mm b) n
              + (nums (W.cut T cT) plain (zT T)).2 j (cutN T n hnT)
              - stopAt Mm b n = _
          rw [ain_stop rfl hn.le,
            show stopAt Mm b n = b n from ite_eq_left hn,
            ← ext_cut (nums (W.cut T cT) plain (zT T)).1 hnT,
            ← ext_cut ((nums (W.cut T cT) plain (zT T)).2 j) hnT]
        have hconsr : (1 - θ) *
              (ext T (nums (W.cut T cT) plain (zT T)).1 n
                * ain (houseA W cT) j b n
                + ext T ((nums (W.cut T cT) plain (zT T)).2 j) n
                - b n)
            ≤ cN (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j))
                (nums (W.cut T cT) plain (zT T)).1
                (nums (W.cut T cT) plain (zT T)).2 j rT (cutN T n hnT) := by
          rw [hrTdef, cN_mix_eq, hconsb]
          have hplpos : 0 < θ *
              cN (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j))
                (nums (W.cut T cT) plain (zT T)).1
                (nums (W.cut T cT) plain (zT T)).2 j
                (fun ν => pl j (emb T ν)) (cutN T n hnT) :=
            mul_pos hθ0 ((hl0 j _).trans_le (hlowcut j T _))
          linarith [hplpos.le]
        have hbposn := hqpos n hn
        have hlog : Real.log (ext T (nums (W.cut T cT) plain (zT T)).1 n
              * ain (houseA W cT) j b n
              + ext T ((nums (W.cut T cT) plain (zT T)).2 j) n - b n)
            + Real.log (1 - θ)
            ≤ Real.log (cN (frame (W.cut T cT)
                fun j => uAny ((W.cut T cT).σ j))
              (nums (W.cut T cT) plain (zT T)).1
              (nums (W.cut T cT) plain (zT T)).2 j rT (cutN T n hnT)) := by
          rw [← Real.log_mul hbposn.ne' (by linarith : (1 - θ) ≠ 0)]
          exact Real.log_le_log
            (mul_pos hbposn (by linarith)) (by linarith [hconsr])
        show Fb q n + π n * Real.log (1 - θ) ≤ π n * _
        simp only [hFb]
        have h1 := mul_le_mul_of_nonneg_left hlog (hπpos n).le
        linarith [h1]
      have hsumπ : dsum Mm π ≤ 1 / (1 - β) := by
        have h1 := tail_weight_le h hβ0 hβ1 0 Mm
        have h2 : dsum Mm π = dIco 0 Mm π := by
          rw [dsum_split (Nat.zero_le Mm)]
          simp [dsum]
        rw [h2]
        refine h1.trans_eq ?_
        rw [pow_zero]
      have hlogθ : Real.log (1 - θ) ≤ 0 :=
        Real.log_nonpos (by linarith) (by linarith)
      have hsplit : dsum Mm (fun n => Fb q n + π n * Real.log (1 - θ))
          = dsum Mm (Fb q) + Real.log (1 - θ) * dsum Mm π := by
        unfold dsum
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact sum_congr rfl fun t _ => by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact sum_congr rfl fun hh _ => by ring
      have hle : dsum Mm (fun n => Fb q n + π n * Real.log (1 - θ))
          ≤ dsum Mm (ext T (fun m =>
            (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j)).π j m
              * Real.log (cN (frame (W.cut T cT)
                  fun j => uAny ((W.cut T cT).σ j))
                (nums (W.cut T cT) plain (zT T)).1
                (nums (W.cut T cT) plain (zT T)).2 j rT m))) := by
        unfold dsum
        exact sum_le_sum fun t ht => sum_le_sum fun hh _ =>
          hterm ⟨t, hh⟩ (Finset.mem_range.1 ht)
      rw [hsplit] at hle
      have h2 : Real.log (1 - θ) / (1 - β)
          ≤ Real.log (1 - θ) * dsum Mm π := by
        have h3 := mul_le_mul_of_nonpos_left hsumπ hlogθ
        rwa [mul_one_div] at h3
      linarith [hle, h2]
    have htailR : -(|Real.log θ| * (β ^ Mm / (1 - β))
          + (Qlog - dsum Mm fun n =>
              (houseA W cT).π j n * |Real.log (low j n)|))
        ≤ dIco Mm (T + 1) (ext T (fun m =>
          (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j)).π j m
            * Real.log (cN (frame (W.cut T cT)
                fun j => uAny ((W.cut T cT).σ j))
              (nums (W.cut T cT) plain (zT T)).1
              (nums (W.cut T cT) plain (zT T)).2 j rT m))) := by
      have hterm : ∀ n : IHist S,
          π n * (Real.log θ - |Real.log (low j n)|)
            ≤ ext T (fun m =>
              (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j)).π j m
                * Real.log (cN (frame (W.cut T cT)
                    fun j => uAny ((W.cut T cT).σ j))
                  (nums (W.cut T cT) plain (zT T)).1
                  (nums (W.cut T cT) plain (zT T)).2 j rT m)) n := by
        intro n
        by_cases hn : n.1 ≤ T
        · rw [ext_cut _ hn]
          have hconsr : θ * low j n
              ≤ cN (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j))
                  (nums (W.cut T cT) plain (zT T)).1
                  (nums (W.cut T cT) plain (zT T)).2 j rT
                  (cutN T n hn) := by
            rw [hrTdef, cN_mix_eq]
            have h1 : (0 : ℝ) ≤ (1 - θ) *
                cN (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j))
                  (nums (W.cut T cT) plain (zT T)).1
                  (nums (W.cut T cT) plain (zT T)).2 j bT
                  (cutN T n hn) :=
              mul_nonneg (by linarith) (hposTNN _)
            have h2 : θ * low j n ≤ θ *
                cN (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j))
                  (nums (W.cut T cT) plain (zT T)).1
                  (nums (W.cut T cT) plain (zT T)).2 j
                  (fun ν => pl j (emb T ν)) (cutN T n hn) :=
              mul_le_mul_of_nonneg_left
                (hlowcut j T (cutN T n hn)) hθ0.le
            linarith
          have hlog : Real.log θ - |Real.log (low j n)|
              ≤ Real.log (cN (frame (W.cut T cT)
                  fun j => uAny ((W.cut T cT).σ j))
                (nums (W.cut T cT) plain (zT T)).1
                (nums (W.cut T cT) plain (zT T)).2 j rT
                (cutN T n hn)) := by
            have h1 : Real.log (θ * low j n)
                ≤ Real.log (cN (frame (W.cut T cT)
                    fun j => uAny ((W.cut T cT).σ j))
                  (nums (W.cut T cT) plain (zT T)).1
                  (nums (W.cut T cT) plain (zT T)).2 j rT
                  (cutN T n hn)) :=
              Real.log_le_log (mul_pos hθ0 (hl0 j n)) hconsr
            rw [Real.log_mul hθ0.ne' (hl0 j n).ne'] at h1
            have h2 := neg_abs_le (Real.log (low j n))
            linarith
          show π n * _ ≤ π n * _
          exact mul_le_mul_of_nonneg_left hlog (hπpos n).le
        · unfold CompleteLoopTreeInf.ext
          rw [dite_eq_right hn]
          have hlogθ : Real.log θ ≤ 0 :=
            Real.log_nonpos hθ0.le (by linarith)
          exact mul_nonpos_of_nonneg_of_nonpos (hπpos n).le
            (by linarith [abs_nonneg (Real.log (low j n))])
      have hle := dIco_mono hterm Mm (T + 1)
      have hsplit : dIco Mm (T + 1)
            (fun n => π n * (Real.log θ - |Real.log (low j n)|))
          = Real.log θ * dIco Mm (T + 1) π
            - dIco Mm (T + 1) (fun n =>
                π n * |Real.log (low j n)|) := by
        unfold dIco
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact sum_congr rfl fun t _ => by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact sum_congr rfl fun hh _ => by ring
      rw [hsplit] at hle
      have hlogθ : Real.log θ ≤ 0 :=
        Real.log_nonpos hθ0.le (by linarith)
      have h1 : Real.log θ * (β ^ Mm / (1 - β))
          ≤ Real.log θ * dIco Mm (T + 1) π :=
        mul_le_mul_of_nonpos_left htailW hlogθ
      have h2 : dIco Mm (T + 1) (fun n =>
            (houseA W cT).π j n * |Real.log (low j n)|)
          ≤ Qlog - dsum Mm (fun n =>
            (houseA W cT).π j n * |Real.log (low j n)|) :=
        dIco_le (fun n => mul_nonneg
          (mul_pos (pow_pos hβ0 _) (h.pr_pos n)).le (abs_nonneg _))
          hQlogj (by omega)
      have h3 : |Real.log θ| = -Real.log θ := abs_of_nonpos hlogθ
      have h2' : dIco Mm (T + 1) (fun n =>
            π n * |Real.log (low j n)|)
          ≤ Qlog - dsum Mm (fun n =>
            (houseA W cT).π j n * |Real.log (low j n)|) := h2
      have h3' : |Real.log θ| * (β ^ Mm / (1 - β))
          = -(Real.log θ * (β ^ Mm / (1 - β))) := by
        rw [h3]; ring
      linarith [hle, h1, h2', h3'.le]
    have htailA : dIco Mm (T + 1) (ext T (fun m =>
          (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j)).π j m
            * Real.log (cN (frame (W.cut T cT)
                fun j => uAny ((W.cut T cT).σ j))
              (nums (W.cut T cT) plain (zT T)).1
              (nums (W.cut T cT) plain (zT T)).2 j (aT T j) m)))
        ≤ |Real.log (gTop W.toVData M)| * (β ^ Mm / (1 - β)) := by
      have hterm : ∀ n : IHist S,
          ext T (fun m =>
            (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j)).π j m
              * Real.log (cN (frame (W.cut T cT)
                  fun j => uAny ((W.cut T cT).σ j))
                (nums (W.cut T cT) plain (zT T)).1
                (nums (W.cut T cT) plain (zT T)).2 j (aT T j) m)) n
            ≤ π n * |Real.log (gTop W.toVData M)| := by
        intro n
        by_cases hn : n.1 ≤ T
        · rw [ext_cut _ hn]
          have hcons := ((hT T).2.2.2 (cutN T n hn)).consumption j
          have hposc : 0 < cN (frame (W.cut T cT)
                fun j => uAny ((W.cut T cT).σ j))
              (nums (W.cut T cT) plain (zT T)).1
              (nums (W.cut T cT) plain (zT T)).2 j (aT T j)
              (cutN T n hn) := ((hT T).2.1.best j).2.1 _
          have hlog : Real.log (cN (frame (W.cut T cT)
                fun j => uAny ((W.cut T cT).σ j))
              (nums (W.cut T cT) plain (zT T)).1
              (nums (W.cut T cT) plain (zT T)).2 j (aT T j)
              (cutN T n hn))
              ≤ |Real.log (gTop W.toVData M)| := by
            by_cases hg : 1 ≤ gTop W.toVData M
            · exact le_trans (Real.log_le_log hposc hcons.2)
                (le_abs_self _)
            · have h1 : Real.log (cN (frame (W.cut T cT)
                    fun j => uAny ((W.cut T cT).σ j))
                  (nums (W.cut T cT) plain (zT T)).1
                  (nums (W.cut T cT) plain (zT T)).2 j (aT T j)
                  (cutN T n hn)) < 0 :=
                Real.log_neg hposc (lt_of_le_of_lt hcons.2
                  (lt_of_not_ge hg))
              linarith [abs_nonneg (Real.log (gTop W.toVData M))]
          show π n * _ ≤ π n * _
          exact mul_le_mul_of_nonneg_left hlog (hπpos n).le
        · unfold CompleteLoopTreeInf.ext
          rw [dite_eq_right hn]
          exact mul_nonneg (hπpos n).le (abs_nonneg _)
      have hle := dIco_mono hterm Mm (T + 1)
      have hsplit : dIco Mm (T + 1)
            (fun n => π n * |Real.log (gTop W.toVData M)|)
          = |Real.log (gTop W.toVData M)| * dIco Mm (T + 1) π := by
        unfold dIco
        rw [Finset.mul_sum]
        exact sum_congr rfl fun t _ => by
          rw [Finset.mul_sum]
          exact sum_congr rfl fun hh _ => by ring
      rw [hsplit] at hle
      exact le_trans hle (mul_le_mul_of_nonneg_left htailW
        (abs_nonneg _))
    rw [hheadAeq] at hbestT
    have hE := hMm0 Mm hMm
    have hθabs : |Real.log (1 - θ)| = -Real.log (1 - θ) :=
      abs_of_nonpos (Real.log_nonpos (by linarith) (by linarith))
    have hθabs' : |Real.log (1 - θ)| / (1 - β)
        = -(Real.log (1 - θ) / (1 - β)) := by
      rw [hθabs]; ring
    linarith [hbestT, hheadR, htailR, htailA, hE.le, hθerr,
      hθabs'.le, hε.le]
  filter_upwards [eventually_atTop.2 ⟨Mm0, fun N hN => hN⟩]
    with N hN
  rw [hval b hbpos N, hval (a j) (hpos j) N]
  exact key N hN

/-- **The diagonal limit at mixed curvature with log
allowed, a household may not work (PROVED).** `limitM_from`
with `BandsAny` in place of `BandsM`. Positivity in the limit
is paid per household: at or below log by
`best_floor_at_node_any` against the safe rival on each cut,
above log by `CompleteLoopTreeCatch.catch_limit`. The safe
plans are returned with both summabilities, exponent and
`Qlog`, for the best-plan step. -/
theorem limitAny_from [Nonempty I] (h : InfOK W lbar k)
    (B : BandsAny.{u} W.toVData lbar k m0 M c cT ch)
    (hpat : PatientOrWork W.toVData) :
    ∃ (zT : ∀ T, Plan (Hist S T)) (aT : ∀ T, I → Hist S T → ℝ) (φ : ℕ → ℕ) (z : Plan (IHist S)) (a : I → IHist S → ℝ), StrictMono φ ∧ (∀ T, VHypTAny (W.cut T cT) lbar M ch (fun _ => m0) ∧
        VoteEqAny (W.cut T cT) plain (zT T) (aT T) ∧ Slopes (W.cut T cT) plain (zT T) (aT T) ∧ ∀ n, NodeBoundsM (W.cut T cT) lbar m0 M c ch (zT T) (aT T) n) ∧
      (∀ n i, Tendsto (fun q => ext (φ q) (fun m => zT (φ q) m i) n) atTop (𝓝 (z n i))) ∧ (∀ j n, Tendsto (fun q => ext (φ q) (aT (φ q) j) n) atTop (𝓝 (a j n))) ∧
      (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧ z ∈ ZBox (W.full cT) M ch ∧ VHypTAny (W.full cT) lbar M ch (fun _ => m0) ∧ (∀ T (m : Hist S T), m.1.val < T → ∀ i,
        zT T m i ∈ Set.Icc (W.zlo m0 cT (emb T m) i) (W.zhi M ch (emb T m) i)) ∧ (∀ n i, W.zlo m0 cT n i ≤ W.zhi M ch n i) ∧ (∀ n i, z n i ∈ Set.Icc (W.zlo m0 cT n i) (W.zhi M ch n i)) ∧
      (∀ n, z n 0 = ∑ j, a j n) ∧ (∀ n, z n 1 = capOut (W.full cT) plain z n) ∧ (∀ n, z n 2 ∈ Set.Icc (W.lo n) (W.hi n)) ∧ (∀ n, z n 3 ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ n, Tendsto (fun q => ext (φ q) (nums (W.cut (φ q) cT) plain (zT (φ q))).1 n) atTop (𝓝 (W.r cT z n))) ∧
      (∀ j n, Tendsto (fun q => ext (φ q) ((nums (W.cut (φ q) cT) plain (zT (φ q))).2 j) n) atTop (𝓝 (W.y cT z j n))) ∧ (∀ j, Limits (houseA W cT) j (a j)) ∧
      (∀ j n, 0 < cN (houseA W cT) (W.r cT z) (W.y cT z) j (a j) n) ∧
      ∃ (pl low : I → IHist S → ℝ),
        (∀ j, Limits (houseA W cT) j (pl j)) ∧ (∀ j n, 0 < low j n) ∧
        (∀ j T n, low j (emb T n) ≤
          cN (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j))
            (nums (W.cut T cT) plain (zT T)).1
            (nums (W.cut T cT) plain (zT T)).2 j
            (fun m => pl j (emb T m)) n) ∧
        (∀ j T n, low j (emb T n) ≤
          (nums (W.cut T cT) plain (zT T)).1 n
            * ain (houseA W cT) j (pl j) (emb T n)
            + (nums (W.cut T cT) plain (zT T)).2 j n - pl j (emb T n)) ∧
        (∀ j, ∃ Q, Tendsto (fun N => dsum N fun n =>
          (houseA W cT).π j n * low j n ^ (1 - W.σ j)) atTop (𝓝 Q)) ∧
        ∀ j, ∃ Qlog, Tendsto (fun N => dsum N fun n =>
          (houseA W cT).π j n * |Real.log (low j n)|) atTop (𝓝 Qlog) := by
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
  choose pl low Q Qlog hpl hl0 hlowQ hQ hQlog using fun j =>
    safe_plan_any hb h cT
      (yl := W.lq * yLow W.toVData lbar m0 c j)
      (fun hl => mul_pos W.keep.lq_pos (h6 j hl)) (hyl0 j) (hpat j)
  have hlowcut : ∀ j T n, low j (emb T n) ≤
      cN (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j))
        (nums (W.cut T cT) plain (zT T)).1
        (nums (W.cut T cT) plain (zT T)).2 j
        (fun m => pl j (emb T m)) n := fun j T n => by
    have hr := return_ge_any (hyp T) (hv T) (hbd T) n
    have hy : W.lq * yLow W.toVData lbar m0 c j
        ≤ (nums (W.cut T cT) plain (zT T)).2 j n :=
      ((hnb T n).income j).1
    have h1 := hlowQ j (emb T n) ((nums (W.cut T cT) plain (zT T)).1 n)
      ((nums (W.cut T cT) plain (zT T)).2 j n) hr hy
    have hain : ain (houseA W cT) j (pl j) (emb T n)
        = ain (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j))
            j (fun m => pl j (emb T m)) n := by
      have e1 := ain_loc W cT j (fun m => pl j (emb T m)) n
        (fun j => uE (W.σ j)) (fun j => uAny ((W.cut T cT).σ j))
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
      (return_ge_any (hyp T) (hv T) (hbd T) n)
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
  have hzB : z ∈ ZBox (W.full cT) M ch := fun n => ⟨⟨h1.le.trans (hzbox' n 0).1, (hzbox' n 0).2⟩, hzbox' n 1, hzbox' n 2, hzbox' n 3⟩; have hfull := full_hypAny h hyp
  have hmem : ∀ T (m : Hist S T), m.1.val < T → ∀ i, zT T m i ∈ Set.Icc (lo (emb T m) i) (hi (emb T m) i) := by
    intro T m hm i; fin_cases i
    · exact hbd T m (inner_cut hm)
    · obtain ⟨MM, hbox⟩ := in_box_any (hyp T) ((voteEqAny_hold_iff (hbd T)).1.mpr (hv T)); exact (hbox m).2.1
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
  have hnums := ((nums_cont_any (MM := M) hfull).continuousWithinAt hzB).tendsto.comp hzw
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
    have hco := ((capOut_cont_any (MM := M) hfull n).continuousWithinAt hzB).tendsto.comp hzw; have t3 : ∀ᶠ q in atTop, zc q n 1 = capOut (W.full cT) (hold (fun _ => m0) M) (zc q) n := by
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
    have hfin := ((hv (φ q)).best j).1 (cutN (φ q) n hq.le); have hain : ain (houseA W cT) j (ext (φ q) (aT (φ q) j)) n = ain (frame (W.cut (φ q) cT) fun j => uAny ((W.cut (φ q) cT).σ j))
          j (aT (φ q) j) (cutN (φ q) n hq.le) := ain_loc W cT j (aT (φ q) j) (cutN (φ q) n hq.le) _ _
    rw [hain, ext_cut _ hq.le]
    exact hfin.2 hk
  have hpos : ∀ j n, 0 < cN (houseA W cT) (W.r cT z) (W.y cT z) j (a j) n := by
    intro j n
    by_cases hσj : W.σ j ≤ 1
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
              fun j => uAny ((W.cut (φ q) cT).σ j))
              j (aT (φ q) j) (cutN (φ q) n hq.le) :=
        ain_loc W cT j (aT (φ q) j) (cutN (φ q) n hq.le) _ _
      rw [hain, ext_cut _ hq.le, ext_cut _ hq.le, ext_cut _ hq.le]
      have hfloor := best_floor_at_node_any (hb.σ_pos j) hσj
        (E := frame (W.cut (φ q) cT)
          fun j => uAny ((W.cut (φ q) cT).σ j))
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
                fun j => uAny ((W.cut (φ q) cT).σ j))
                j (fun ν => pl j (emb (φ q) ν)) m := by
          have e1 := ain_loc W cT j (fun ν => pl j (emb (φ q) ν)) m
            (fun j => uE (W.σ j))
            (fun j => uAny ((W.cut (φ q) cT).σ j))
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
    · have hσ1 : 1 < W.σ j := lt_of_not_ge hσj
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
        (fun T => (bestAny_iff_bestN (ne_of_gt hσ1)).1 ((hv T).best j))
        hrTend (fun m => hyTend j m) (fun m => ha j m)
        (hpl j) (hl0 j) (fun T m => hlowR j T m) (hQ j)
      exact hcatch.2.1 n
  refine ⟨zT, aT, φ, z, a, hφ, fun T => ⟨hyp T, hv T, hs T, hnb T⟩, fun n i => ?_, ha, hband, hcapband, hzB, hfull, hmem, hlohi, hzbox', hclear, hbuild, fun n => hzbox' n 2, fun n => hzbox' n 3,
    hrTend, hyTend, hlim, hpos, pl, low, hpl, hl0, hlowcut, hlowR, fun j => ⟨Q j, hQ j⟩, fun j => ⟨Qlog j, hQlog j⟩⟩
  refine (hzc n i).congr' ?_
  filter_upwards [hev n] with q hq
  show clampR _ _ _ = _; rw [ext_cut _ hq.le]; exact clampR_eq (hmem _ (cutN (φ q) n hq.le) hq i)

/-- **The slopes pass to the limit, log allowed
(PROVED).** `slopesM_of_limit` at `VHypTAny` and `VoteEqAny`;
slopes do not see curvature except through marginal utility at
positive consumption. -/
theorem slopesAny_of_limit {zT : ∀ T, Plan (Hist S T)} {aT : ∀ T, I → Hist S T → ℝ}
    {φ : ℕ → ℕ} {z : Plan (IHist S)} {a : I → IHist S → ℝ} (hφ : StrictMono φ)
    (hT : ∀ T, VHypTAny (W.cut T cT) lbar M ch (fun _ => m0) ∧ VoteEqAny (W.cut T cT) plain (zT T) (aT T) ∧ Slopes (W.cut T cT) plain (zT T) (aT T) ∧
      ∀ n, NodeBoundsM (W.cut T cT) lbar m0 M c ch (zT T) (aT T) n)
    (hzext : ∀ n i, Tendsto (fun q => ext (φ q) (fun m => zT (φ q) m i) n) atTop (𝓝 (z n i)))
    (ha : ∀ j n, Tendsto (fun q => ext (φ q) (aT (φ q) j) n) atTop (𝓝 (a j n)))
    (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) (hzB : z ∈ ZBox (W.full cT) M ch)
    (hfull : VHypTAny (W.full cT) lbar M ch (fun _ => m0))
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
  have hnums := ((nums_cont_any (MM := M) hfull).continuousWithinAt hzB).tendsto.comp hzw; have hN1 : ∀ m, Tendsto (fun q => (nums (W.full cT) ρ (zc q)).1 m)
      atTop (𝓝 ((nums (W.full cT) ρ z).1 m)) := fun m => tendsto_pi_nhds.1 ((continuous_fst.tendsto _).comp hnums) m
  have hN2 : ∀ j m, Tendsto (fun q => (nums (W.full cT) ρ (zc q)).2 j m)
      atTop (𝓝 ((nums (W.full cT) ρ z).2 j m)) := fun j m => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp hnums) j) m
  have hkN : ∀ m, Tendsto (fun q => kN (W.full cT) ρ (zc q) m)
      atTop (𝓝 (kN (W.full cT) ρ z m)) := fun m => ((continuousOn_univ.1 (kN_cont_any (V := W.full cT) (ψ := fun _ => m0) (M := M) m)).tendsto z).comp hzct
  have hcap : ∀ m, Tendsto (fun q => cap (W.full cT) (zc q) m)
      atTop (𝓝 (cap (W.full cT) z m)) := fun m => ((continuousOn_univ.1 (cap_cont_any (V := W.full cT) m)).tendsto z).comp hzct
  have hain : ∀ (u : I → ℝ → ℝ) j m, Tendsto (fun q => ain (frame (W.full cT) u) j (ac q j) m)
      atTop (𝓝 (ain (frame (W.full cT) u) j (a j) m)) := fun u j m => by
    unfold ain; rcases (frame (W.full cT) u).tr.par m with _ | p
    · exact tendsto_const_nhds
    · exact ha j p
  have hKp : ∀ m, 0 < kN (W.full cT) ρ z m := fun m => kN_pos_any hfull z m; have hCp : ∀ m, 0 < cap (W.full cT) z m := fun m => cap_pos_any hfull hzB m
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

omit [Nonempty S] in
/-- **Best plans pass to the limit at mixed curvature
with log allowed (PROVED).** Three branches: below log by
`best_below_any`, at log by `best_log_of_limit` paid by
`Qlog`, above log by `CompleteLoopTreeCatch.catch_limit` read
in the `valN` form. -/
theorem bestAny_of_limit [Nonempty I] (h : InfOK W lbar k)
    (hb : VoteBaseAny W.toVData lbar)
    {zT : ∀ T, Plan (Hist S T)} {aT : ∀ T, I → Hist S T → ℝ}
    {φ : ℕ → ℕ} {z : Plan (IHist S)} {a : I → IHist S → ℝ}
    (hφ : StrictMono φ)
    (hT : ∀ T, VHypTAny (W.cut T cT) lbar M ch (fun _ => m0) ∧
      VoteEqAny (W.cut T cT) plain (zT T) (aT T) ∧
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
      cN (frame (W.cut T cT) fun j => uAny ((W.cut T cT).σ j))
        (nums (W.cut T cT) plain (zT T)).1
        (nums (W.cut T cT) plain (zT T)).2 j
        (fun m => pl j (emb T m)) n)
    (hlowR : ∀ j T n, low j (emb T n) ≤
      (nums (W.cut T cT) plain (zT T)).1 n
        * ain (houseA W cT) j (pl j) (emb T n)
        + (nums (W.cut T cT) plain (zT T)).2 j n - pl j (emb T n))
    (hQ : ∀ j, ∃ Q, Tendsto (fun N => dsum N fun n =>
      (houseA W cT).π j n * low j n ^ (1 - W.σ j)) atTop (𝓝 Q))
    (hQlog : ∀ j, ∃ Qlog, Tendsto (fun N => dsum N fun n =>
      (houseA W cT).π j n * |Real.log (low j n)|) atTop (𝓝 Qlog))
    (hyl0 : ∀ j, 0 ≤ W.lq * yLow W.toVData lbar m0 c j) :
    ∀ j b, Limits (houseA W cT) j b →
      (∀ n, 0 < cN (houseA W cT) (W.r cT z) (W.y cT z) j b n) →
      ∀ ε > 0, ∀ᶠ N in atTop,
        valN (atNum (houseA W cT) (W.r cT z) (W.y cT z)) 0 j b N
        ≤ valN (atNum (houseA W cT) (W.r cT z) (W.y cT z)) 0 j (a j) N
          + ε := by
  classical
  intro j b hbl hbpos ε hε
  rcases lt_trichotomy (W.σ j) 1 with hσj | hσj | hσj
  · exact best_below_any h hb hφ hT hrTend hyTend ha hpos
      hpl hl0 hlowcut hyl0 j hσj b hbl hbpos ε hε
  · exact best_log_of_limit h hb hφ hT hrTend hyTend ha hpos
      hpl hl0 hlowcut hQlog hyl0 j hσj b hbl hbpos ε hε
  · have hσ1 : 1 < W.σ j := hσj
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
      (fun T => (bestAny_iff_bestN (ne_of_gt hσ1)).1 ((hT T).2.1.best j))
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
        rw [ite_eq_right (ne_of_gt hσ1)]
    filter_upwards [hcatch.2.2 b hbl hbpos ε hε] with N hN
    rw [hval b hbpos N, hval (a j) (hpos j) N]
    exact hN


omit [DecidableEq S] in
/-- **Ballots from slopes with no last date, log allowed
(PROVED).** `voteEqA_of_slopes` at `VoteBaseAny` and
`VHypTAny`; `gain_posA` spends only `0 < σ j`, and the ballot
lemmas are read at curvature two. -/
theorem voteEqA_of_slopes_any (hb : VoteBaseAny W.toVData lbar) (h : InfOK W lbar k)
    {z : Plan (IHist S)} {a : I → IHist S → ℝ}
    (hfull : VHypTAny (W.full cT) lbar M ch (fun _ => m0))
    (hzB : z ∈ ZBox (W.full cT) M ch) (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M)
    (hm0 : 0 < m0) (hmK : m0 ≤ W.P.K0)
    (hlim : ∀ j, Limits (houseA W cT) j (a j))
    (hpos : ∀ j n, 0 < cN (houseA W cT) (W.r cT z) (W.y cT z) j (a j) n)
    (hbest : ∀ j b, Limits (houseA W cT) j b → (∀ n, 0 < cN (houseA W cT) (W.r cT z) (W.y cT z) j b n) → ∀ ε > 0, ∀ᶠ N in atTop, valN (atNum (houseA W cT) (W.r cT z) (W.y cT z)) 0 j b N
        ≤ valN (atNum (houseA W cT) (W.r cT z) (W.y cT z)) 0 j (a j) N + ε)
    (hclear : ∀ n, z n 0 = ∑ j, a j n)
    (hbuild : ∀ n, z n 1 = capOut (W.full cT) plain z n)
    (hsplit : ∀ n, z n 2 ∈ Set.Icc (W.lo n) (W.hi n))
    (hshare : ∀ n, z n 3 ∈ Set.Icc (0 : ℝ) 1)
    (hslopes : W.Slopes cT z a) : VoteEqA W cT z a := by
  set U := sigW W (fun _ => 2) with hU; have hfull2 := hypT_two_any_full hfull; have hzB2 : z ∈ ZBox (U.full cT) M ch := hzB
  have hπ : ∀ j n, 0 < (houseA W cT).π j n := fun j n => mul_pos (pow_pos (hb.reg.β_pos j) _) (h.pr_pos n)
  have hF : ∀ j, 0 ≤ (houseA W cT).F0 j := fun j => mul_nonneg (hb.x0_nonneg j) hb.reg.K0_pos.le; set m : I → IHist S → ℝ := mu (W.full cT) plain z a with hmdef
  have hm : ∀ j n, 0 < m j n := fun j n => mul_pos (hπ j n) (Real.rpow_pos_of_pos (hpos j n) _); have hx0 : ∀ n j, 0 ≤ xN (W.full cT) plain z a n j := fun n j => by
    rw [← (marg_hold_plain (W := W) (c := cT) (a := a) hband).1]
    refine div_nonneg ?_ (kN_pos_any hfull z n).le
    exact ain_nonneg (E := houseA W cT) rfl (hF j) (fun m => (hlim j m).1) n
  have hvw : ∀ n, vw (U.full cT) plain z a n = xN (W.full cT) plain z a n := fun n => funext fun j => max_eq_right (hx0 n j)
  have hgain := fun {i n y' N0} => gain_posA (W := W) (c := cT) (z := z) (a := a) (y' := y') (N0 := N0) (n := n) hb.σ_pos hπ h.open_or (hlim i) (hpos i) (hbest i)
  have hl0 : LoanOK (U.full cT) lbar M m0 4 (fun _ => m0) (fun _ _ => 0) :=
    { nonneg := fun _ _ => le_rfl
      carry := fun j n => by
        have hbef : bef (U.full cT).tr (fun (_ : I) (_ : IHist S) => (0 : ℝ)) j n = 0 := by unfold bef; split <;> rfl
        rw [hbef, mul_zero, mul_zero]
        exact mul_nonneg (lab_nonneg hfull2 j n) (low_pos hfull2 n).le }
  refine ⟨hlim, hpos, hbest, hclear, hbuild, hsplit, hshare, ?_, ?_⟩
  · rintro n τ hτ ⟨G, hG, hg⟩; refine split_no_move_at (W := U) (c := cT) (a := a) hm (fun n G _ hG' hp => hslopes.split_up n G (by rwa [hvw] at hG') fun i hi => mul_pos (hm i n) (hp i hi))
      (fun n G _ hG' hp => hslopes.split_down n G (by rwa [hvw] at hG') fun i hi => mul_neg_of_pos_of_neg (hm i n) (hp i hi))
      hfull2 hzB2 hband n τ hτ G (by rw [hvw]; exact hG)
      fun i hi => hgain (fun k hk => ?_) (hg i hi)
    show ySplit (W.full cT) plain z a n τ i k - W.y cT z i k = 0; unfold ySplit VInf.y; rw [ite_eq_right fun e => by rw [e] at hk; omega]; ring
  · rintro n θ hθ ⟨G, hG, hg⟩; refine invest_no_move_at (W := U) (c := cT) (a := a) hm hbuild (fun j n => by
        have hbef : bef (U.full cT).tr (fun (_ : I) (_ : IHist S) => (0 : ℝ)) j n = 0 := by unfold bef; split <;> rfl
        rw [hbef, neg_zero]
        exact ain_nonneg (E := houseA W cT) rfl (hF j) (fun m => (hlim j m).1) n)
      (fun n G _ hG' hp => hslopes.invest_up n G (by rwa [hvw] at hG') fun i hi => hp i hi)
      (fun n G _ hG' hp => hslopes.invest_down n G (by rwa [hvw] at hG') fun i hi => hp i hi)
      hfull2 hl0 hm0 hmK hzB2 hband n θ hθ G (by rw [hvw]; exact hG)
      fun i hi => hgain (fun k hk => ?_) (hg i hi)
    show yInv (W.full cT) plain z a n θ i k - W.y cT z i k = 0; unfold yInv VInf.y
    rw [ite_eq_right fun e => by rw [e] at hk; omega, ite_eq_right (show ¬ (W.full cT).tr.par k = some n from fun e => by
        have hr : k.1 = n.1 + 1 := (itree S).rank_par k n e; omega)]
    ring

end ForeverAny

section AssemblyAny

variable {D : VData I κ J} {lbar : ℝ} {k : ℕ}

/-- **A vote equilibrium with no last date at mixed curvature
with log allowed, a household may not work (PROVED)**, under
`PatientOrWork`: curvatures on both sides of one and at one,
`0 < σ j`, labour may be zero where patience pays. Composed
from `bandsAny_of_voteBaseAny`, `limitAny_from`,
`bestAny_of_limit`, `slopesAny_of_limit` and
`voteEqA_of_slopes_any`, by name. The levy rule is not chosen
here; `loop_mixed_log` joins the chain. -/
theorem mixed_log_in_band [Nonempty I] (b : VoteBaseAny D lbar)
    (hpat : PatientOrWork D) (k : ℕ) :
    ∃ m0 M cT ch, 0 < m0 ∧ 0 < cT ∧
      ∀ (S : Type u) [Fintype S] [DecidableEq S] [Nonempty S]
        (W : VInf S I κ J), W.toVData = D → InfOK W lbar k →
        ∃ z a, VoteEqA W cT z a ∧
          (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
          (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧
          ∀ n, baseN (W.full cT) z n ≤ topN (W.full cT) plain z n := by
  obtain ⟨m0, M, c, cT, ch, B⟩ := bandsAny_of_voteBaseAny b k
  have hm0 : 0 < m0 := B.2.2.1
  have hcT : 0 < cT := B.2.2.2.2.2.1.trans_le B.2.2.2.2.2.2.1
  refine ⟨m0, M, cT, ch, hm0, hcT, fun S _ _ _ W hW h => ?_⟩
  subst hW
  obtain ⟨zT, aT, φ, z, a, hφ, hT, hzext, ha, hband, hcapband, hzB,
    hfull, hmem, hlohi, hzbox, hclear, hbuild, hsplit, hshare,
    hrTend, hyTend, hlim, hpos, pl, low, hpl, hl0, hlowcut, hlowR,
    hQ, hQlog⟩ := limitAny_from h B hpat
  have hyl0 : ∀ j, 0 ≤ W.lq * yLow W.toVData lbar m0 c j := fun j => by
    by_cases hl : 0 < W.ℓ j
    · exact (mul_pos W.keep.lq_pos (B.2.2.2.2.2.2.2.1 j hl)).le
    · have hℓ0 : W.ℓ j = 0 :=
        le_antisymm (le_of_not_gt hl) (b.ℓ_nonneg j)
      simp [yLow, hℓ0]
  have hbest := bestAny_of_limit h b hφ hT hrTend hyTend ha hpos
    hpl hl0 hlowcut hlowR hQ hQlog hyl0
  have hslopes := slopesAny_of_limit hφ hT hzext ha hband hzB hfull
    hmem hlohi hzbox hpos hm0
  have hv := voteEqA_of_slopes_any b h hfull hzB hband hm0 B.2.2.2.1
    hlim hpos hbest hclear hbuild hsplit hshare hslopes
  refine ⟨z, a, hv, hband, hcapband, fun n => ?_⟩
  have h1 := base_le_top_any hfull hzB n
  rwa [topN_plain (V := W.full cT) (ψ := fun _ => m0) (M := M)
    (fun n _ => hband n) (inner_full n)] at h1

section LoopMixedLog

open InstitutionalAccessControl CompleteLoopRepairRisk
  CompleteLoopRepairTree CompleteLoopRepairLedger
  CompleteLoopRepairInfinite CompleteLoopVoteTreeChain
  CompleteLoopVoteTight CompleteLoopVoteTreeOwners

variable {St : Type u} [Fintype St] {e : St → Disturbance}
  {x0 : InstitutionalState} {f : LevyRule St}
  {P : List St → St → ℝ} {u : ℝ}

/-- **The complete loop with no last date at mixed curvature
with log allowed, a household may not work (PROVED)**, under
`PatientOrWork`. The chain is `node_links` at curvature two
joined by `node_chain`, as in `loop_mixed`; the equilibrium is
`mixed_log_in_band`. Uniqueness and long-run ownership shares
are not claimed. -/
theorem loop_mixed_log [DecidableEq St] [Nonempty St] [Nonempty I]
    (b : VoteBaseAny D lbar) (hpat : PatientOrWork D) (hu : 0 ≤ u)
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
  obtain ⟨m0, M, cT, ch, hm0, hcT, H⟩ := mixed_log_in_band b hpat k
  obtain ⟨z, a, hv, hband, hcap, hbase⟩ :=
    H St (onTree e x0 f P D u) rfl (onTree_ok hu hP hP1 hlev hrow)
  set V' := voteOn (itree St) ihl e x0 f P (sigD D fun _ => 2) u
    fun _ => cT
  have hb2 := voteBase_two_any b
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

end LoopMixedLog

end AssemblyAny

section WitnessMixedLog

open InstitutionalAccessControl CompleteLoopRepairRisk
  CompleteLoopRepairTree CompleteLoopRepairLedger
  CompleteLoopRepairInfinite CompleteLoopVoteTreeChain
  CompleteLoopVoteTight CompleteLoopVoteTreeOwners
  CompleteLoopVoteTreeHours CompleteLoopTreeRangeWitness
  CompleteLoopVoteTreeWitness

/-- **Witness: the yearly town, below log beside log, an owner
who does not work, finite and with no last date (PROVED).**
Household `0` works at curvature `1 / 2` with no claims;
household `1` does not work at curvature one, log, with all the
claims. Levy at most `1 / 50`, at most one closure in a row:
one band serves every nonempty finite tree by
`bandsAny_of_voteBaseAny` applied by name, and the complete
loop with no last date holds by `loop_mixed_log` applied by
name, under `PatientOrWork` checked at the numbers: at log
patience is `47 / 50 < 1`. This witness shows below log beside
log in one economy. It does not show below, log and above in
one economy; that is the general theorem, not this witness. -/
theorem witness_mixed_log_owner :
    (∃ m0 M c cT ch,
      BandsAny.{0} (sigD mixedOwnerYearD ![1 / 2, 1]) (1 / 50) 1
        m0 M c cT ch) ∧
    (∃ (m0 M cT ch : ℝ) (z : Plan (IHist Bool))
      (a : Fin 2 → IHist Bool → ℝ), 0 < m0 ∧ 0 < cT ∧
      CompleteA shock canonicalInstitutionalState
        (tightRule canonicalInstitutionalState) cutP
        (sigD mixedOwnerYearD ![1 / 2, 1]) (1 / 10000) cT z a ∧
      (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
      (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch)) ∧
    (sigD mixedOwnerYearD ![1 / 2, 1]).ℓ 1 = 0 ∧
    (sigD mixedOwnerYearD ![1 / 2, 1]).x0 1 = 1 ∧
    (sigD mixedOwnerYearD ![1 / 2, 1]).σ 0 = 1 / 2 ∧
    (sigD mixedOwnerYearD ![1 / 2, 1]).σ 1 = 1 ∧
    PatientOrWork (sigD mixedOwnerYearD ![1 / 2, 1]) := by
  have hbA : VoteBaseA mixedOwnerYearD (1 / 50) :=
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
  have hb : VoteBaseAny (sigD mixedOwnerYearD ![1 / 2, 1]) (1 / 50) :=
    voteBaseAny_sig (VoteBaseAny.of_voteBaseA hbA)
      (fun j => by fin_cases j <;> simp)
  have hpat : PatientOrWork (sigD mixedOwnerYearD ![1 / 2, 1]) :=
    fun j => by
      fin_cases j
      · exact Or.inl (by simp [mixedOwnerYearD, sigD])
      · refine Or.inr ?_
        have hβ : (sigD mixedOwnerYearD ![1 / 2, 1]).P.β 1
            = 47 / 50 := by
          simp [mixedOwnerYearD, sigD,
            CompleteLoopVoteTreeWitness.yearD, scarceP,
            CompleteLoopCapitalRange.ordP]
        have hσ : (sigD mixedOwnerYearD ![1 / 2, 1]).σ 1 = 1 := by
          simp [sigD]
        show (sigD mixedOwnerYearD ![1 / 2, 1]).P.β 1
            * (1 - (sigD mixedOwnerYearD ![1 / 2, 1]).P.δ)
              ^ (1 - (sigD mixedOwnerYearD ![1 / 2, 1]).σ 1) < 1
        rw [hβ, hσ]
        norm_num
  refine ⟨bandsAny_of_voteBaseAny.{0} hb 1, ?_,
    by simp [mixedOwnerYearD, sigD], by simp [mixedOwnerYearD, sigD],
    by simp [sigD], by simp [sigD], hpat⟩
  obtain ⟨m0, M, cT, ch, z, a, hm0, hcT, hcomp, hband, hcap⟩ :=
    loop_mixed_log (St := Bool) (e := shock)
      (x0 := canonicalInstitutionalState) (P := cutP)
      (u := 1 / 10000) (k := 1) hb hpat (by norm_num)
      canonical_institutional_viability
      (fun _ s => by cases s <;> norm_num [cutP])
      (fun _ => by norm_num [cutP]) tight_there.1 tight_there.2
  exact ⟨m0, M, cT, ch, z, a, hm0, hcT, hcomp, hband, hcap⟩

end WitnessMixedLog

end CoreMixedLog

#print axioms CoreMixedLog.voteEqAny_iff
#print axioms CoreMixedLog.first_order_any
#print axioms CoreMixedLog.gain_le_any
#print axioms CoreMixedLog.voteEqAny_of_slopes
#print axioms CoreMixedLog.best_floor_at_node_any
#print axioms CoreMixedLog.uAny_le_log
#print axioms CoreMixedLog.best_floor_ge_one_any
#print axioms CoreMixedLog.best_floor_uniform_near_log
#print axioms CoreMixedLog.node_bounds_any
#print axioms CoreMixedLog.bandsAny_of_voteBaseAny
#print axioms CoreMixedLog.patient_automatic_le
#print axioms CoreMixedLog.crra_one_hollow_NEGATIVE
#print axioms CoreMixedLog.uNAny_eq_uN_of_ne
#print axioms CoreMixedLog.uNAny_one_eq
#print axioms CoreMixedLog.dsum_abs_log_tendsto
#print axioms CoreMixedLog.safe_plan_any
#print axioms CoreMixedLog.return_ge_any
#print axioms CoreMixedLog.full_hypAny
#print axioms CoreMixedLog.hypT_two_any_full
#print axioms CoreMixedLog.best_below_any
#print axioms CoreMixedLog.best_log_of_limit
#print axioms CoreMixedLog.limitAny_from
#print axioms CoreMixedLog.slopesAny_of_limit
#print axioms CoreMixedLog.bestAny_of_limit
#print axioms CoreMixedLog.voteEqA_of_slopes_any
#print axioms CoreMixedLog.mixed_log_in_band
#print axioms CoreMixedLog.loop_mixed_log
#print axioms CoreMixedLog.witness_mixed_log_owner
