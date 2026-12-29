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
    (hcap0 : 0 < cap) (hcap : ∀ n, cN E r y j a n ≤ cap) :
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
