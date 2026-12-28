/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteTreeHouse
import CompleteLoopVoteMarket
import CompleteLoopVoteCRRAExistence

/-!
# Votes on the event tree

On a finite tree of shocks, households save, two ballots are held at every
node, and capital, capacity, returns and incomes follow. One ballot splits
the levy between claims and labour. The other sets how much of the compute
rent is invested in new capacity.

## Results

- `held_equilibrium_exists` (**PROVED**): a vote equilibrium exists when
  capital is read in a band. Each plan is best against the risk, markets
  clear, and at every node no decisive coalition gains from another split or
  another investment.
- `held_exists_workers` (**PROVED**): the case where every household works.
  `held_equilibrium_exists` takes it to the limit, with `mix_floor` as the floor
  of consumption on the way.
- `voteEq_of_slopes`, `slopes_limit` (**PROVED**): ballots through the slopes
  of the members' gains, as limits of smoothed majority steps.
- `voteEq_hold_iff` (**PROVED**): if capital stays in the band, the reading
  changes nothing.
- `vote_equilibrium_on_tree` (**PARTIAL**): the band is the one input,
  `RangeIn`. `CompleteLoopVoteTreeRange.votes_range` proves it from
  primitives, and `votes_on_every_tree` there has no such input.

## Data by node

Labour, the limits of the ballot and the voting rule may differ from node to node
(`NodeData`). When they are not named, they are those of `VData` everywhere, by
`nodeData_same`. The core with no last date and data by node is `CoreByPlace.by_place`.

## Who pays for new compute

The compute rent pays first. `topUp` in `VData` is a part of claims' other earnings that may be added, below one. It is
zero unless an economy says otherwise, and then the rent alone pays, as before. The part counts the whole levy as if it fell on
claims, so no vote on the split moves it. Whatever is built, claims still get something out of output (`pay_low`).
The files with chosen hours have their own rule for investment and do not read `topUp`. `CoreInvestMore` says what `topUp` changes.

## The cost of work

`work j C K` in `VData` stands for what household `j`'s own hours cost it, at
the hours it chooses at capacity `C` and capital `K`. The condition
`work_sum` says only that these costs add up to the output that is not paid
to capital, compute or labour's net pay. By itself it does not show where
that output goes, so a use has to give the real cost. It is proved in two
cases.

- Fixed hours: the cost is zero, and labour gets all that capital and compute
  leave. See `CompleteLoopVoteTreeWitness.yearD` and
  `CompleteLoopVoteTreeChain.fixed_hours_shares`.
- Chosen hours: the cost is that of the hours each household chooses on the
  cleared labour market. See `CompleteLoopVoteTreeHours.hoursD`.

`CompleteLoopVoteTreeChain.lost_share_NEGATIVE` shows that goods go missing
when hours are fixed and the shares do not add up.

## Limits

- The tree is finite.
- The split divides a given levy. Labour's part is owed by labour share, so
  the split does not change hours.
- The levy itself is given at each node. Votes do not set it.
- Curvature is above one. Every household has some labour, or starts with some
  claims. `able` in `VHypT` says so.
- Uniqueness is not claimed.
-/

namespace CompleteLoopVoteTree

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopTree
  CompleteLoopVoteTreeHouse CompleteLoopVoteMarket CompleteLoopVoteEconomy
  CompleteLoopVoteBallot CompleteLoopRationed CrraGeneralSigma
open CompleteLoopTreeRange (flat flat_cont flat_mono flat_sconc flat_eq flat_le exists_low
  exists_pos_le Btop_nonneg)

variable {Nd I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-! ## The economy -/

/-- What does not depend on the tree: technology, preferences, labour shares,
production as an input, how compute capacity wears out and what a unit costs,
the ballot's limits on the split, and the voting rule. -/
structure VData (I κ J : Type*) [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] where
  P : CanonicalPrimitives I κ J
  /-- First shares of capital. They take the place of `P.x0`, so that a
  household may start with nothing. -/
  x0 : I → ℝ
  σ : I → ℝ
  ℓ : I → ℝ
  prod : Mkt
  /-- What the hours that household `j` works cost it in goods, at capacity
  `C` and capital `K`. It is zero when hours are fixed. -/
  work : I → ℝ → ℝ → ℝ
  dc : ℝ
  bc : ℝ
  tlo : ℝ
  thi : ℝ
  rule : VotingRulesOnMenu.VotingRule I
  /-- The part of what claims earn, counted as if they bore the whole levy, that may pay for compute on top of the
  compute rent. It is zero unless an economy says otherwise. -/
  topUp : ℝ := 0
  topUp_ok : 0 ≤ topUp ∧ topUp < 1 := by exact ⟨le_rfl, one_pos⟩

/-- **What may differ by node.** `lab` is labour by household and node, `lo` and `hi` the
ballot's limits on the split at a node, and `rl` the voting rule there. The numbers of
`VData` bound them: labour is at least the part `lq` of `ℓ`, the limits lie inside
`tlo` and `thi`, and quotas stay at one half or above. After a node with financing closed nobody's
part of labour is larger than it was there. Each line asks only for what `VData` has. -/
structure NodeData {Nd I : Type*} [Fintype I] [DecidableEq I] (ℓ : I → ℝ) (tlo thi : ℝ)
    (rule : VotingRulesOnMenu.VotingRule I) (tr : CompleteLoopTree.Tree Nd) (kap : Nd → ℝ)
    (lq : ℝ) (lab : I → Nd → ℝ) (lo hi : Nd → ℝ) (rl : Nd → VotingRulesOnMenu.VotingRule I) :
    Prop where
  lq_pos : 0 < lq
  lq_le : lq ≤ 1
  lab_low : ∀ j n, lq * ℓ j ≤ lab j n
  lab_sum : ∑ j, ℓ j = 1 → ∀ n, ∑ j, lab j n = 1
  lab_shut : ∀ j n k, kap n = 0 → tr.par k = some n → lab j k ≤ lab j n
  lo_ge : ∀ n, tlo ≤ lo n
  lo_le : tlo ≤ thi → ∀ n, lo n ≤ hi n
  hi_le : ∀ n, hi n ≤ thi
  quota : 1 / 2 ≤ rule.quota → ∀ n, 1 / 2 ≤ (rl n).quota
  cont : (∀ j, Continuous fun x => rule.weights x j) →
    ∀ n j, Continuous fun x => (rl n).weights x j

/-- Data that never differ by node are one case. -/
theorem nodeData_same {Nd I : Type*} [Fintype I] [DecidableEq I] (ℓ : I → ℝ) (tlo thi : ℝ)
    (rule : VotingRulesOnMenu.VotingRule I) (tr : CompleteLoopTree.Tree Nd) (kap : Nd → ℝ) :
    NodeData ℓ tlo thi rule tr kap 1 (fun j _ => ℓ j) (fun _ => tlo) (fun _ => thi)
      (fun _ => rule) where
  lq_pos := one_pos
  lq_le := le_rfl
  lab_low := fun j _ => (one_mul (ℓ j)).le
  lab_sum := fun h _ => h
  lab_shut := fun _ _ _ _ _ => le_rfl
  lo_ge := fun _ => le_rfl
  lo_le := fun h _ => h
  hi_le := fun _ => le_rfl
  quota := fun h _ => h
  cont := fun h _ j => h j

/-- **The voting economy on an event tree.** `lam n` is the levy at a node,
as a share of output there. `kap n` is one where financing is open and zero
where a failed repair has closed it, and `pr n` is the chance of the node.
`cl n` is the least capacity that must be carried out of the node. Labour, the ballot's
limits and the voting rule may differ by node. When they are not named they are those
of `VData` everywhere. -/
structure VTree (Nd I κ J : Type*) [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
    extends VData I κ J where
  tr : CompleteLoopTree.Tree Nd
  lam : Nd → ℝ
  kap : Nd → ℝ
  pr : Nd → ℝ
  cl : Nd → ℝ
  lq : ℝ := 1
  lab : I → Nd → ℝ := fun j _ => ℓ j
  lo : Nd → ℝ := fun _ => tlo
  hi : Nd → ℝ := fun _ => thi
  rl : Nd → VotingRulesOnMenu.VotingRule I := fun _ => rule
  keep : NodeData ℓ tlo thi rule tr kap lq lab lo hi rl := by exact nodeData_same _ _ _ _ _ _

/-- A split allowed at a node is inside the widest ballot. -/
theorem VTree.wide (V : VTree Nd I κ J) {n : Nd} {t : ℝ} (ht : t ∈ Set.Icc (V.lo n) (V.hi n)) :
    t ∈ Set.Icc V.tlo V.thi :=
  ⟨(V.keep.lo_ge n).trans ht.1, ht.2.trans (V.keep.hi_le n)⟩

/-- What is decided at each node: capital carried out, capacity carried out,
the split of the levy, and the share of the useful investment. -/
abbrev Plan (Nd : Type*) := Nd → Fin 4 → ℝ

section Defs

variable (V : VTree Nd I κ J) (ρ : Nd → ℝ → ℝ) (z : Plan Nd)

/-- The households' side. `ut` is the utility used in the proof. -/
noncomputable def frame (ut : I → ℝ → ℝ) : TreeEcon Nd I where
  tr := V.tr
  K0 := V.P.K0
  R := fun _ _ => 0
  y := fun _ _ _ => 0
  F0 := fun j => V.x0 j * V.P.K0
  π := fun j n => V.P.β j ^ V.tr.rank n * V.pr n
  u := ut
  κ := V.kap
  dep := V.P.δ

/-- Another date can follow the node. -/
def Inner (n : Nd) : Prop := ∃ k, V.tr.par k = some n

/-- Capital at a node. The reading `ρ` is the identity in the economy, and
holds capital in a band inside the proof. -/
noncomputable def kN (n : Nd) : ℝ :=
  match V.tr.par n with
  | none => V.P.K0
  | some m => ρ m (z m 0)

/-- Capacity at a node. -/
noncomputable def cap (n : Nd) : ℝ :=
  match V.tr.par n with
  | none => capTot V.P
  | some m => z m 1

/-- Output at a node. -/
noncomputable def yN (n : Nd) : ℝ := V.prod.Y (cap V z n) (kN V ρ z n)
/-- Compute rent at a node. -/
noncomputable def rnN (n : Nd) : ℝ := V.prod.rn (cap V z n) (kN V ρ z n)
/-- The first call on the rent: what keeps capacity at the floor. -/
noncomputable def baseN (n : Nd) : ℝ := V.bc * max 0 (V.cl n - (1 - V.dc) * cap V z n)
/-- What claims may add to the rent to pay for compute. It counts the whole levy as theirs, so neither the vote on
the split nor the ballot's limits move it. -/
noncomputable def topUpN (n : Nd) : ℝ := V.topUp * (max 0 (V.prod.α - V.lam n) * yN V ρ z n)
/-- When `topUp` is zero nothing is added to the rent. -/
theorem topUpN_zero (h0 : V.topUp = 0) (n : Nd) : topUpN V ρ z n = 0 := by unfold topUpN; rw [h0, zero_mul]
/-- The most useful investment: at most the rent and what `topUp` adds, and never beyond the demand
of the next nodes, which all have the same capital. -/
noncomputable def topN (n : Nd) : ℝ :=
  min (rnN V ρ z n + topUpN V ρ z n) (V.bc * max 0 (V.prod.D (ρ n (z n 0)) - (1 - V.dc) * cap V z n))
open Classical in
/-- Investment at a node when the voted share is `θ`. Nothing is invested at
a last date. -/
noncomputable def spN (n : Nd) (θ : ℝ) : ℝ :=
  if Inner V n then baseN V z n + θ * (topN V ρ z n - baseN V z n) else 0
/-- Investment at a node. -/
noncomputable def iN (n : Nd) : ℝ := spN V ρ z n (z n 3)
/-- Capital income: capital's share less its part of the levy, the rent that
is paid out, and undepreciated capital. -/
noncomputable def capI (n : Nd) : ℝ :=
  (V.prod.α - z n 2 * V.lam n) * yN V ρ z n + (rnN V ρ z n - iN V ρ z n)
    + (1 - V.P.δ) * kN V ρ z n
/-- Net wages, labour's part of the levy taken out. -/
noncomputable def wgN (n : Nd) : ℝ := (V.prod.ω - (1 - z n 2) * V.lam n) * yN V ρ z n
/-- **The returns and incomes** the households face. -/
noncomputable def nums : (Nd → ℝ) × (I → Nd → ℝ) :=
  (fun n => capI V ρ z n / kN V ρ z n, fun j n => V.lab j n * wgN V ρ z n)

open Classical in
/-- Capacity that a node carries out. -/
noncomputable def capOut (n : Nd) : ℝ :=
  if Inner V n then (1 - V.dc) * cap V z n + iN V ρ z n / V.bc else V.cl n

end Defs

/-! ## Votes -/

section Votes

variable (V : VTree Nd I κ J) (ρ : Nd → ℝ → ℝ) (z : Plan Nd) (a : I → Nd → ℝ)

/-- Household `j`'s share of the claims brought into a node. -/
noncomputable def xN (n : Nd) (j : I) : ℝ :=
  ain (frame V fun j => crraUtility (V.σ j)) j (a j) n / kN V ρ z n

/-- `k` is `n` or comes after it. -/
inductive Below (tr : CompleteLoopTree.Tree Nd) (n : Nd) : Nd → Prop
  | refl : Below tr n n
  | step {m k : Nd} : Below tr n m → tr.par k = some m → Below tr n k

variable [Fintype Nd]

/-- **Household `j` gains when its incomes become `y'`.** From node `n` on it
has a plan that keeps the limits, consumes a positive amount everywhere, and
gives strictly more expected utility than its plan in force. What it did
elsewhere on the tree stays. -/
def Gains (j : I) (n : Nd) (r : Nd → ℝ) (y y' : I → Nd → ℝ) : Prop :=
  ∃ b, Limits (frame V fun j => crraUtility (V.σ j)) j b ∧
    (∀ k, ¬ Below V.tr n k → b k = a j k) ∧
    (∀ k, 0 < cN (frame V fun j => crraUtility (V.σ j)) r y' j b k) ∧
    uN (frame V fun j => crraUtility (V.σ j)) (V.σ j) r y j (a j)
      < uN (frame V fun j => crraUtility (V.σ j)) (V.σ j) r y' j b

omit [Fintype Nd] in
open Classical in
/-- Incomes when the split at node `n` becomes `τ`: each household's part of
the levy there changes. -/
noncomputable def ySplit (n : Nd) (τ : ℝ) (j : I) (k : Nd) : ℝ :=
  (nums V ρ z).2 j k
    + if k = n then (τ - z n 2) * (V.lam n * yN V ρ z n) * (V.lab j n - xN V ρ z a n j) else 0

omit [Fintype Nd] in
/-- Household `j`'s income from output and rent at node `k`, if capacity
there were `C`. -/
noncomputable def incN (j : I) (k : Nd) (C : ℝ) : ℝ :=
  xN V ρ z a k j * ((V.prod.α - z k 2 * V.lam k) * V.prod.Y C (kN V ρ z k)
      + V.prod.rn C (kN V ρ z k))
    + V.lab j k * ((V.prod.ω - (1 - z k 2) * V.lam k) * V.prod.Y C (kN V ρ z k))

omit [Fintype Nd] in
/-- Capacity carried out of `n` when the investment share there is `θ`. -/
noncomputable def capTh (n : Nd) (θ : ℝ) : ℝ :=
  (1 - V.dc) * cap V z n + spN V ρ z n θ / V.bc

omit [Fintype Nd] in
open Classical in
/-- Incomes when the investment share at node `n` becomes `θ`: the owners of
claims pay for it there, and incomes at the next nodes move with capacity. -/
noncomputable def yInv (n : Nd) (θ : ℝ) (j : I) (k : Nd) : ℝ :=
  (nums V ρ z).2 j k
    + ((if k = n then xN V ρ z a n j * (iN V ρ z n - spN V ρ z n θ) else 0)
      + if V.tr.par k = some n then
          incN V ρ z a j k (capTh V ρ z n θ) - incN V ρ z a j k (capTh V ρ z n (z n 3)) else 0)

/-- **A coalition carries a change** when it is decisive under the rule and
every member gains. -/
def Moves (n : Nd) (y' : I → Nd → ℝ) : Prop :=
  ∃ G : Finset I, VotingPower.Decisive ((V.rl n).weights (xN V ρ z a n)) (V.rl n).quota G ∧
    ∀ i ∈ G, Gains V a i n (nums V ρ z).1 (nums V ρ z).2 y'

/-- **A vote equilibrium on the tree**, under the reading `ρ`. -/
structure VoteEq : Prop where
  /-- each plan is best against the risk, among plans that never borrow -/
  best : ∀ j, BestN (frame V fun j => crraUtility (V.σ j)) (V.σ j) (nums V ρ z).1 (nums V ρ z).2 j (a j)
  /-- capital carried out is the claims carried out -/
  clear : ∀ n, z n 0 = ∑ j, a j n
  /-- capacity is what the floor rule and the voted investment build -/
  build : ∀ n, z n 1 = capOut V ρ z n
  split_mem : ∀ n, z n 2 ∈ Set.Icc (V.lo n) (V.hi n)
  share_mem : ∀ n, z n 3 ∈ Set.Icc (0 : ℝ) 1
  /-- no split beats the one in force -/
  split_unbeaten : ∀ n, ∀ τ ∈ Set.Icc (V.lo n) (V.hi n), ¬ Moves V ρ z a n (ySplit V ρ z a n τ)
  /-- no investment share beats the one in force -/
  invest_unbeaten : ∀ n, ∀ θ ∈ Set.Icc (0 : ℝ) 1, ¬ Moves V ρ z a n (yInv V ρ z a n θ)

end Votes

/-! ## Conditions -/

/-- The least capital at a node, when `ψ m` is the least that `m` carries out. -/
noncomputable def kFl (V : VTree Nd I κ J) (ψ : Nd → ℝ) (n : Nd) : ℝ :=
  match V.tr.par n with
  | none => V.P.K0
  | some m => ψ m

/-- The least capacity at a node. -/
noncomputable def cFl (V : VTree Nd I κ J) (n : Nd) : ℝ :=
  match V.tr.par n with
  | none => capTot V.P
  | some m => V.cl m

/-- **The standing conditions.** `ψ n` is the least capital carried out of a
node, `M` is the most capital and `ch` the most capacity. No constant here
depends on how long the tree is. -/
structure VHypT (V : VTree Nd I κ J) (lbar M ch : ℝ) (ψ : Nd → ℝ) : Prop where
  reg : Regular V.P
  mreg : MktReg V.prod
  x0_nonneg : ∀ j, 0 ≤ V.x0 j
  x0_sum : ∑ j, V.x0 j = 1
  /-- the cost of work is never negative -/
  work_nonneg : ∀ j C K, 0 < C → 0 < K → 0 ≤ V.work j C K
  /-- **No output is left over**: whatever part of output is not paid to
  capital, compute or labour's net pay is the households' own cost of work -/
  work_sum : ∀ C K, 0 < C → 0 < K →
    ∑ j, V.work j C K = (1 - V.prod.α - V.prod.γ - V.prod.ω) * V.prod.Y C K
  σ_gt_one : ∀ j, 1 < V.σ j
  ℓ_nonneg : ∀ j, 0 ≤ V.ℓ j
  /-- each household has some labour, or some claims that can be carried on -/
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
  -- the floor on capacity is useful to the next nodes
  cl_demand : ∀ n, V.cl n ≤ V.prod.D (ψ n)
  -- what is left after depreciation and what the rent can pay reach the floor,
  -- at any capacity and capital the node can have
  floor_rent : ∀ n C K, cFl V n ≤ C → C ≤ ch → kFl V ψ n ≤ K → K ≤ M →
    V.bc * (V.cl n - (1 - V.dc) * C) ≤ V.prod.rn C K

/-- The reading that holds capital in the band. -/
noncomputable def hold (ψ : Nd → ℝ) (M : ℝ) (n : Nd) (x : ℝ) : ℝ := max (ψ n) (min x M)

/-- **The range, as one named input.** In every vote equilibrium read in the
band, capital carried out of a node with a next date is in the band. -/
def RangeIn [Fintype Nd] (V : VTree Nd I κ J) (ψ : Nd → ℝ) (M : ℝ) : Prop :=
  ∀ z a, VoteEq V (hold ψ M) z a → ∀ n, Inner V n → ψ n ≤ z n 0 ∧ z n 0 ≤ M

/-! ## Facts on the box -/

/-- Capacity, the split and the share are in their ranges. -/
def ZBox (V : VTree Nd I κ J) (MM ch : ℝ) : Set (Plan Nd) :=
  {z | ∀ n, z n 0 ∈ Set.Icc 0 MM ∧ z n 1 ∈ Set.Icc (V.cl n) ch ∧ z n 2 ∈ Set.Icc (V.lo n) (V.hi n) ∧
    z n 3 ∈ Set.Icc (0 : ℝ) 1}

section Facts

variable [Fintype Nd] {V : VTree Nd I κ J} {lbar M ch MM : ℝ} {ψ : Nd → ℝ}
  (h : VHypT V lbar M ch ψ)
include h

omit [Fintype Nd] in
theorem lab_nonneg (j : I) (n : Nd) : 0 ≤ V.lab j n :=
  (mul_nonneg V.keep.lq_pos.le (h.ℓ_nonneg j)).trans (V.keep.lab_low j n)

omit [Fintype Nd] h in
/-- Whoever has some labour has some at every node. -/
theorem lab_pos {j : I} (hj : 0 < V.ℓ j) (n : Nd) : 0 < V.lab j n :=
  (mul_pos V.keep.lq_pos hj).trans_le (V.keep.lab_low j n)

omit [Fintype Nd] in
theorem M_pos : 0 < M := h.reg.K0_pos.trans_le h.K0_le

omit [Fintype Nd] in
theorem hold_mem (n : Nd) (x : ℝ) : ψ n ≤ hold ψ M n x ∧ hold ψ M n x ≤ M :=
  ⟨le_max_left _ _, max_le (h.ψ_le n) (min_le_right _ _)⟩

omit [Fintype Nd] in
theorem hold_pos (n : Nd) (x : ℝ) : 0 < hold ψ M n x := (h.ψ_pos n).trans_le (hold_mem h n x).1

omit [Fintype Nd] in
theorem kFl_pos (n : Nd) : 0 < kFl V ψ n := by
  unfold kFl
  rcases V.tr.par n with _ | m
  · exact h.reg.K0_pos
  · exact h.ψ_pos m

omit [Fintype Nd] in
theorem cFl_pos (n : Nd) : 0 < cFl V n := by
  unfold cFl
  rcases V.tr.par n with _ | m
  · exact capTot_pos h.reg
  · exact h.cl_pos m

omit [Fintype Nd] in
theorem kN_mem (z : Plan Nd) (n : Nd) :
    kFl V ψ n ≤ kN V (hold ψ M) z n ∧ kN V (hold ψ M) z n ≤ M := by
  unfold kN kFl
  rcases V.tr.par n with _ | m
  · exact ⟨le_rfl, h.K0_le⟩
  · exact hold_mem h m _

omit [Fintype Nd] in
theorem kN_pos (z : Plan Nd) (n : Nd) : 0 < kN V (hold ψ M) z n :=
  (kFl_pos h n).trans_le (kN_mem h z n).1

omit [Fintype Nd] in
theorem lbar_nonneg [Nonempty Nd] : 0 ≤ lbar := by
  obtain ⟨n⟩ := (inferInstance : Nonempty Nd)
  exact (h.lam_nonneg n).trans (h.lam_le n)

variable {z : Plan Nd} (hz : z ∈ ZBox V MM ch)
include hz

omit [Fintype Nd] in
theorem cap_mem (n : Nd) : cFl V n ≤ cap V z n ∧ cap V z n ≤ ch := by
  unfold cap cFl
  rcases V.tr.par n with _ | m
  · exact ⟨le_rfl, h.le_ch⟩
  · exact (hz m).2.1

omit [Fintype Nd] in
theorem cap_pos (n : Nd) : 0 < cap V z n := (cFl_pos h n).trans_le (cap_mem h hz n).1

omit [Fintype Nd] in
theorem yN_pos (n : Nd) : 0 < yN V (hold ψ M) z n :=
  h.mreg.Y_pos (cap_pos h hz n) (kN_pos h z n)

omit [Fintype Nd] in
theorem split_pos (n : Nd) : V.prod.α - V.thi * lbar ≤ V.prod.α - z n 2 * V.lam n ∧
    V.prod.ω - (1 - V.tlo) * lbar ≤ V.prod.ω - (1 - z n 2) * V.lam n ∧
    0 < V.prod.α - z n 2 * V.lam n ∧ 0 < V.prod.ω - (1 - z n 2) * V.lam n := by
  have hτ : z n 2 ∈ Set.Icc V.tlo V.thi :=
    ⟨(V.keep.lo_ge n).trans (hz n).2.2.1.1, (hz n).2.2.1.2.trans (V.keep.hi_le n)⟩
  have hl := h.lam_nonneg n
  have hl' := h.lam_le n
  have hthi := h.thi_le_one
  have h0 : 0 ≤ V.thi := h.tlo_nonneg.trans h.tlo_le
  have h1 : z n 2 * V.lam n ≤ V.thi * lbar := mul_le_mul hτ.2 hl' hl h0
  have h2 : (1 - z n 2) * V.lam n ≤ (1 - V.tlo) * lbar :=
    mul_le_mul (by linarith [hτ.1]) hl' hl (by linarith [h.tlo_le])
  exact ⟨by linarith, by linarith, by linarith [h.cap_ok], by linarith [h.wage_ok]⟩

omit [Fintype Nd] in
theorem rnN_bounds (n : Nd) : 0 ≤ rnN V (hold ψ M) z n ∧
    rnN V (hold ψ M) z n ≤ V.prod.γ * yN V (hold ψ M) z n :=
  ⟨h.mreg.rn_nonneg (cap_pos h hz n) (kN_pos h z n), rn_le h.mreg (cap_pos h hz n) (kN_pos h z n)⟩

omit [Fintype Nd] in
theorem topUpN_nonneg (n : Nd) : 0 ≤ topUpN V (hold ψ M) z n := by
  exact mul_nonneg V.topUp_ok.1 (mul_nonneg (le_max_left _ _) (yN_pos h hz n).le)

omit [Fintype Nd] in
/-- The part of what claims earn that stays theirs, whatever is built and whatever the split. -/
theorem topUp_le (n : Nd) : (1 - V.topUp) * (V.prod.α - V.thi * lbar) * yN V (hold ψ M) z n
    ≤ (V.prod.α - z n 2 * V.lam n) * yN V (hold ψ M) z n - topUpN V (hold ψ M) z n := by
  have h1 := mul_le_mul_of_nonneg_left (h.lam_le n) (h.tlo_nonneg.trans h.tlo_le)
  have h2 := mul_le_mul_of_nonneg_right ((hz n).2.2.1.2.trans (V.keep.hi_le n)) (h.lam_nonneg n)
  have h3 := mul_le_mul_of_nonneg_left (show V.prod.α - V.thi * lbar ≤ V.prod.α - V.thi * V.lam n by linarith)
    (sub_nonneg.2 V.topUp_ok.2.le)
  have h5 : max 0 (V.prod.α - V.lam n) ≤ V.prod.α - V.thi * V.lam n :=
    max_le (by linarith [h.cap_ok]) (by linarith [mul_le_mul_of_nonneg_right h.thi_le_one (h.lam_nonneg n)])
  have h6 := mul_le_mul_of_nonneg_left h5 V.topUp_ok.1
  have h4 := mul_le_mul_of_nonneg_right (show (1 - V.topUp) * (V.prod.α - V.thi * lbar)
      ≤ V.prod.α - z n 2 * V.lam n - V.topUp * max 0 (V.prod.α - V.lam n) by linarith) (yN_pos h hz n).le
  unfold topUpN
  linarith

omit hz [Fintype Nd] in
theorem baseN_nonneg (z : Plan Nd) (n : Nd) : 0 ≤ baseN V z n :=
  mul_nonneg h.bc_pos.le (le_max_left _ _)

omit [Fintype Nd] in
/-- **The rent covers the floor** at every node. -/
theorem base_le_rent (n : Nd) : baseN V z n ≤ rnN V (hold ψ M) z n := by
  unfold baseN
  rcases le_total (V.cl n - (1 - V.dc) * cap V z n) 0 with hs | hs
  · rw [max_eq_left hs, mul_zero]; exact (rnN_bounds h hz n).1
  · rw [max_eq_right hs]
    exact h.floor_rent n _ _ (cap_mem h hz n).1 (cap_mem h hz n).2 (kN_mem h z n).1
      (kN_mem h z n).2

omit [Fintype Nd] in
theorem base_le_top (n : Nd) : baseN V z n ≤ topN V (hold ψ M) z n := by
  refine le_min ((base_le_rent h hz n).trans (le_add_of_nonneg_right (topUpN_nonneg h hz n))) (mul_le_mul_of_nonneg_left ?_ h.bc_pos.le)
  exact max_le_max le_rfl (sub_le_sub_right
    ((h.cl_demand n).trans (h.mreg.D_mono (h.ψ_pos n) (hold_mem h n _).1)) _)

omit [Fintype Nd] in
theorem spN_bounds (n : Nd) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ spN V (hold ψ M) z n θ ∧ spN V (hold ψ M) z n θ ≤ rnN V (hold ψ M) z n + topUpN V (hold ψ M) z n ∧
      (Inner V n → baseN V z n ≤ spN V (hold ψ M) z n θ ∧
        spN V (hold ψ M) z n θ ≤ topN V (hold ψ M) z n) := by
  have h1 := base_le_top h hz n
  have h2 := baseN_nonneg h z n
  have h3 : topN V (hold ψ M) z n ≤ rnN V (hold ψ M) z n + topUpN V (hold ψ M) z n := min_le_left _ _
  have h4 := mul_nonneg hθ.1 (sub_nonneg.mpr h1)
  have h5 := mul_le_mul_of_nonneg_right hθ.2 (sub_nonneg.mpr h1)
  by_cases hi : Inner V n
  · have e : spN V (hold ψ M) z n θ
        = baseN V z n + θ * (topN V (hold ψ M) z n - baseN V z n) := by
      unfold spN; exact ite_eq_left hi
    rw [e]
    exact ⟨by linarith, by linarith, fun _ => ⟨by linarith, by linarith⟩⟩
  · have e : spN V (hold ψ M) z n θ = 0 := by unfold spN; exact ite_eq_right hi
    rw [e]
    exact ⟨le_rfl, add_nonneg (rnN_bounds h hz n).1 (topUpN_nonneg h hz n), fun hh => absurd hh hi⟩

omit [Fintype Nd] in
/-- **Claims always pay something out of output**, at any investment on the ballot. -/
theorem pay_low (n : Nd) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (1 - V.topUp) * (V.prod.α - V.thi * lbar) * yN V (hold ψ M) z n
      ≤ (V.prod.α - z n 2 * V.lam n) * yN V (hold ψ M) z n + (rnN V (hold ψ M) z n - spN V (hold ψ M) z n θ) := by
  have h1 := topUp_le h hz n
  have h2 := (spN_bounds h hz n hθ).2.1
  linarith

omit [Fintype Nd] in
theorem pay_pos (n : Nd) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    0 < (V.prod.α - z n 2 * V.lam n) * yN V (hold ψ M) z n + (rnN V (hold ψ M) z n - spN V (hold ψ M) z n θ) :=
  (mul_pos (mul_pos (sub_pos.2 V.topUp_ok.2) (sub_pos.2 h.cap_ok)) (yN_pos h hz n)).trans_le (pay_low h hz n hθ)

omit [Fintype Nd] in
/-- Capacity carried out stays in its range. -/
theorem capOut_mem (n : Nd) : V.cl n ≤ capOut V (hold ψ M) z n ∧ capOut V (hold ψ M) z n ≤ ch := by
  have hb := h.bc_pos
  by_cases hi : Inner V n
  · have e : capOut V (hold ψ M) z n
        = (1 - V.dc) * cap V z n + iN V (hold ψ M) z n / V.bc := by
      unfold capOut; exact ite_eq_left hi
    obtain ⟨-, -, h3⟩ := spN_bounds h hz n (hz n).2.2.2
    obtain ⟨h3, h4⟩ := h3 hi
    rw [e]
    constructor
    · have h5 : V.cl n - (1 - V.dc) * cap V z n ≤ iN V (hold ψ M) z n / V.bc := by
        rw [le_div_iff₀ hb]
        refine le_trans ?_ h3
        unfold baseN
        have := mul_le_mul_of_nonneg_left (le_max_right 0 (V.cl n - (1 - V.dc) * cap V z n)) hb.le
        linarith
      linarith
    · have h5 : iN V (hold ψ M) z n / V.bc
          ≤ max 0 (V.prod.D (hold ψ M n (z n 0)) - (1 - V.dc) * cap V z n) := by
        rw [div_le_iff₀ hb]
        have h6 : topN V (hold ψ M) z n ≤ V.bc * _ := min_le_right _ _
        unfold iN
        linarith
      have hD : V.prod.D (hold ψ M n (z n 0)) ≤ ch :=
        (h.mreg.D_mono (hold_pos h n _) (hold_mem h n _).2).trans h.demand_ch
      rcases le_total (V.prod.D (hold ψ M n (z n 0)) - (1 - V.dc) * cap V z n) 0 with h7 | h7
      · rw [max_eq_left h7] at h5
        have := mul_nonneg h.dc_nonneg (cap_pos h hz n).le
        linarith [(cap_mem h hz n).2]
      · rw [max_eq_right h7] at h5
        linarith
  · have e : capOut V (hold ψ M) z n = V.cl n := by unfold capOut; exact ite_eq_right hi
    rw [e]; exact ⟨le_rfl, h.cl_le n⟩

omit [Fintype Nd] in
/-- Less capacity than the next nodes want, if there is anything useful to
build. -/
theorem capTh_dem {n : Nd} (hi : Inner V n)
    (hJ : 0 < topN V (hold ψ M) z n - baseN V z n) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    0 < capTh V (hold ψ M) z n θ ∧
      capTh V (hold ψ M) z n θ ≤ V.prod.D (hold ψ M n (z n 0)) := by
  have hb := h.bc_pos
  obtain ⟨h1, -, h2⟩ := spN_bounds h hz n hθ
  obtain ⟨-, h2⟩ := h2 hi
  have h3 : topN V (hold ψ M) z n
      ≤ V.bc * max 0 (V.prod.D (hold ψ M n (z n 0)) - (1 - V.dc) * cap V z n) := min_le_right _ _
  have hpos : 0 < V.prod.D (hold ψ M n (z n 0)) - (1 - V.dc) * cap V z n := by
    by_contra hn
    rw [max_eq_left (not_lt.mp hn), mul_zero] at h3
    linarith [baseN_nonneg h z n]
  rw [max_eq_right hpos.le] at h3
  constructor
  · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith [h.dc_lt_one]) (cap_pos h hz n))
      (div_nonneg h1 hb.le)
  · have : spN V (hold ψ M) z n θ / V.bc
        ≤ V.prod.D (hold ψ M n (z n 0)) - (1 - V.dc) * cap V z n := by
      rw [div_le_iff₀ hb]; linarith
    unfold capTh; linarith

end Facts

/-! ## The numbers the households face -/

section Numbers

variable [Fintype Nd] {V : VTree Nd I κ J} {lbar M ch MM : ℝ} {ψ : Nd → ℝ}

/-- A bound on returns. -/
noncomputable def RbV (V : VTree Nd I κ J) (mm M : ℝ) : ℝ :=
  (V.prod.α + V.prod.γ) * V.prod.top M / mm + 1
/-- A bound on all incomes from work together. -/
noncomputable def YbV (V : VTree Nd I κ J) (M : ℝ) : ℝ := V.prod.ω * V.prod.top M

variable (h : VHypT V lbar M ch ψ)
include h

omit [Fintype Nd] in
theorem top_pos : 0 < V.prod.top M := by
  have hC := capTot_pos h.reg
  exact (h.mreg.Y_pos hC (M_pos h)).trans_le (h.mreg.Y_le_top hC (M_pos h))

omit [Fintype Nd] in
theorem RbV_nonneg {mm : ℝ} (hmm : 0 < mm) : 0 ≤ RbV V mm M := by
  have := top_pos h
  have := h.mreg.α_pos
  have := h.mreg.γ_pos
  unfold RbV; positivity

omit [Fintype Nd] in
theorem YbV_nonneg : 0 ≤ YbV V M := mul_nonneg h.mreg.ω_pos.le (top_pos h).le

omit [Fintype Nd] in
theorem yN_le_top {z : Plan Nd} (hz : z ∈ ZBox V MM ch) (n : Nd) :
    yN V (hold ψ M) z n ≤ V.prod.top M :=
  (h.mreg.Y_le_top (cap_pos h hz n) (kN_pos h z n)).trans
    (h.mreg.top_mono (kN_pos h z n) (kN_mem h z n).2)

omit [Fintype Nd] in
theorem capI_nonneg {z : Plan Nd} (hz : z ∈ ZBox V MM ch) (n : Nd) :
    0 ≤ capI V (hold ψ M) z n := by
  have h1 := pay_pos h hz n (hz n).2.2.2
  have h3 := mul_nonneg (sub_nonneg.mpr h.reg.δ_le_one) (kN_pos h z n).le
  unfold capI iN
  linarith

omit [Fintype Nd] in
/-- **The numbers stay in one range (PROVED).** -/
theorem nums_mem {mm ybar : ℝ} (hmm : 0 < mm) (hm : ∀ n, mm ≤ kFl V ψ n)
    (hy : ∀ j n, ybar ≤ V.lab j n * ((V.prod.ω - (1 - V.tlo) * lbar)
      * V.prod.Y (cFl V n) (kFl V ψ n)))
    {z : Plan Nd} (hz : z ∈ ZBox V MM ch) :
    nums V (hold ψ M) z ∈ Num Nd I ybar (RbV V mm M) (YbV V M) := by
  refine ⟨fun n => ?_, fun j n => ?_, fun n => ?_⟩
  · have hK := kN_pos h z n
    have hKm := (hm n).trans (kN_mem h z n).1
    refine ⟨div_nonneg (capI_nonneg h hz n) hK.le, ?_⟩
    show capI V (hold ψ M) z n / kN V (hold ψ M) z n ≤ _
    have ht := top_pos h
    have hαγ : 0 < V.prod.α + V.prod.γ := add_pos h.mreg.α_pos h.mreg.γ_pos
    have h1 : capI V (hold ψ M) z n
        ≤ (V.prod.α + V.prod.γ) * V.prod.top M + kN V (hold ψ M) z n := by
      have h2 := (rnN_bounds h hz n).2
      have h3 := (spN_bounds h hz n (hz n).2.2.2).1
      have h4 := mul_nonneg h.δ_nonneg hK.le
      have h5 := mul_nonneg (mul_nonneg (h.tlo_nonneg.trans ((V.keep.lo_ge n).trans (hz n).2.2.1.1)) (h.lam_nonneg n))
        (yN_pos h hz n).le
      have h6 := mul_le_mul_of_nonneg_left (yN_le_top h hz n) hαγ.le
      unfold capI iN
      linarith
    rw [div_le_iff₀ hK]
    refine h1.trans ?_
    unfold RbV
    rw [add_mul (_ / mm), one_mul]
    refine add_le_add ?_ le_rfl
    rw [div_mul_eq_mul_div, le_div_iff₀ hmm]
    exact mul_le_mul_of_nonneg_left hKm (mul_pos hαγ ht).le
  · refine (hy j n).trans (mul_le_mul_of_nonneg_left ?_ (lab_nonneg h j n))
    have h1 := (split_pos h hz n).2.1
    have h2 : V.prod.Y (cFl V n) (kFl V ψ n) ≤ yN V (hold ψ M) z n :=
      h.mreg.Y_mono (cFl_pos h n) (cap_mem h hz n).1 (kFl_pos h n) (kN_mem h z n).1
    exact mul_le_mul h1 h2 (h.mreg.Y_pos (cFl_pos h n) (kFl_pos h n)).le (split_pos h hz n).2.2.2.le
  · show ∑ j, V.lab j n * wgN V (hold ψ M) z n ≤ _
    rw [← sum_mul, V.keep.lab_sum h.ℓ_sum n, one_mul]
    have h1 : V.prod.ω - (1 - z n 2) * V.lam n ≤ V.prod.ω := by
      have := mul_nonneg (sub_nonneg.mpr (((hz n).2.2.1.2.trans (V.keep.hi_le n)).trans h.thi_le_one)) (h.lam_nonneg n)
      linarith
    exact mul_le_mul h1 (yN_le_top h hz n) (yN_pos h hz n).le h.mreg.ω_pos.le

/-- **The households' problem is well posed** when every household works: one
flat level of utility and one least income serve every reading on the box. -/
theorem house_hyp (hℓ : ∀ j, 0 < V.ℓ j) : ∃ δ Λ ybar : ℝ, 0 < δ ∧
    (∀ j n, ybar ≤ V.lab j n * ((V.prod.ω - (1 - V.tlo) * lbar)
      * V.prod.Y (cFl V n) (kFl V ψ n))) ∧
    NHyp (frame V fun j => flat (V.σ j) δ) δ Λ ybar := by
  have hσ0 : ∀ j, 0 < V.σ j := fun j => one_pos.trans (h.σ_gt_one j)
  obtain ⟨ybar, hy0, hy⟩ := exists_pos_le
    (fun q : I × Nd => V.lab q.1 q.2 * ((V.prod.ω - (1 - V.tlo) * lbar)
      * V.prod.Y (cFl V q.2) (kFl V ψ q.2))) fun q =>
      mul_pos (lab_pos (hℓ q.1) q.2) (mul_pos (sub_pos.mpr h.wage_ok)
        (h.mreg.Y_pos (cFl_pos h q.2) (kFl_pos h q.2)))
  have hπ : ∀ (j : I) (n : Nd), 0 < V.P.β j ^ V.tr.rank n * V.pr n := fun j n =>
    mul_pos (pow_pos (h.reg.β_pos j) _) (h.pr_pos n)
  set Λ := ∑ j, 1 / (V.σ j - 1)
  have hΛ : ∀ j, 1 / (V.σ j - 1) ≤ Λ := fun j =>
    single_le_sum (f := fun j => 1 / (V.σ j - 1))
      (fun i _ => (one_div_pos.mpr (sub_pos.mpr (h.σ_gt_one i))).le) (mem_univ j)
  obtain ⟨d, hd0, hdy, -, hd⟩ := exists_low h.σ_gt_one hπ hy0 Λ hy0
  refine ⟨d, Λ, ybar, hd0, fun j n => hy (j, n), ?_⟩
  exact
    { π_pos := hπ
      u_cont := fun j => flat_cont hd0
      u_mono := fun j => flat_mono (hσ0 j) (h.σ_gt_one j).ne' hd0
      u_sconc := fun j => flat_sconc (hσ0 j) (h.σ_gt_one j).ne' hd0
      δ_nonneg := hd0.le
      δ_le := hdy
      ybar_pos := hy0
      floor := Or.inr ⟨fun j c => (flat_le (h.σ_gt_one j) hd0 c).trans (hΛ j), fun j n => by
        show _ * flat (V.σ j) d d + _ < _ * flat (V.σ j) d ybar
        rw [flat_eq le_rfl, flat_eq hdy]; exact hd j n⟩
      K0_nonneg := h.reg.K0_pos.le
      F0_nonneg := fun j => mul_nonneg (h.x0_nonneg j) h.reg.K0_pos.le
      F0_sum := by
        show ∑ j, V.x0 j * V.P.K0 = V.P.K0
        rw [← sum_mul, h.x0_sum, one_mul]
      κ_nonneg := fun n => by
        show 0 ≤ V.kap n
        rcases h.kap_open n with e | e <;> rw [e]
        exact zero_le_one
      κ_le := fun n => by
        show V.kap n ≤ 1
        rcases h.kap_open n with e | e <;> rw [e]
        exact zero_le_one
      dep_nonneg := h.δ_nonneg
      dep_le := h.reg.δ_le_one }

end Numbers

/-! ## Marginal gains from a vote -/

section Marginal

variable (V : VTree Nd I κ J) (ρ : Nd → ℝ → ℝ) (z : Plan Nd) (a : I → Nd → ℝ)

/-- What one more unit of income at a node is worth to a household. -/
noncomputable def mu (j : I) (n : Nd) : ℝ :=
  V.P.β j ^ V.tr.rank n * V.pr n * cN (frame V fun j => crraUtility (V.σ j))
    (nums V ρ z).1 (nums V ρ z).2 j (a j) n ^ (-V.σ j)

/-- What capital's bearing a little more of the levy is worth. -/
noncomputable def dSplit (n : Nd) (j : I) : ℝ := mu V ρ z a j n * (V.lab j n - xN V ρ z a n j)

/-- Output from one more unit of capacity. -/
noncomputable def mpc (k : Nd) : ℝ :=
  V.prod.g * (V.prod.bs (kN V ρ z k) * cap V z k ^ (V.prod.g - 1))

/-- Household `j`'s income at `k` from one more unit of capacity there. -/
noncomputable def mInc (k : Nd) (j : I) : ℝ :=
  xN V ρ z a k j * ((V.prod.α - z k 2 * V.lam k) * mpc V ρ z k
      + (V.prod.γ * mpc V ρ z k - V.prod.uc))
    + V.lab j k * ((V.prod.ω - (1 - z k 2) * V.lam k) * mpc V ρ z k)

variable [Fintype Nd]

open Classical in
/-- What one more unit of investment at `n` is worth: the owners pay now, and
incomes rise at the next nodes, each valued by the household's own marginal
utility and chances. -/
noncomputable def dInv (n : Nd) (j : I) : ℝ :=
  -(mu V ρ z a j n * xN V ρ z a n j)
    + ∑ k, if V.tr.par k = some n then mu V ρ z a j k * mInc V ρ z a k j / V.bc else 0

end Marginal

section Gains

variable [Fintype Nd] {V : VTree Nd I κ J} {lbar M ch MM : ℝ} {ψ : Nd → ℝ}
  (h : VHypT V lbar M ch ψ) {z : Plan Nd} (hz : z ∈ ZBox V MM ch) {a : I → Nd → ℝ}
  (hb : ∀ j, BestN (frame V fun j => crraUtility (V.σ j)) (V.σ j) (nums V (hold ψ M) z).1
    (nums V (hold ψ M) z).2 j (a j))
include h hb

/-- **A household that gains has a positive income gain at its own marginal
utility (PROVED).** -/
theorem gains_pos {j : I} {n : Nd} {y' : I → Nd → ℝ}
    (hg : Gains V a j n (nums V (hold ψ M) z).1 (nums V (hold ψ M) z).2 y') :
    0 < ∑ k, mu V (hold ψ M) z a j k * (y' j k - (nums V (hold ψ M) z).2 j k) := by
  obtain ⟨b, hbl, -, hbc, hlt⟩ := hg
  have hσ0 := one_pos.trans (h.σ_gt_one j)
  have h1 := gain_le hσ0 (h.σ_gt_one j).ne'
    (fun k => mul_pos (pow_pos (h.reg.β_pos j) _) (h.pr_pos k)) (hb j) hbl hbc
  refine lt_of_lt_of_le (sub_pos.mpr hlt) (h1.trans (le_of_eq (sum_congr rfl fun k _ => ?_)))
  unfold mu
  show V.P.β j ^ V.tr.rank k * V.pr k * _ = _
  ring

/-- **Who gains from another split (PROVED).** -/
theorem split_gain {j : I} {n : Nd} {τ : ℝ}
    (hg : Gains V a j n (nums V (hold ψ M) z).1 (nums V (hold ψ M) z).2
      (ySplit V (hold ψ M) z a n τ)) :
    0 < (τ - z n 2) * (V.lam n * yN V (hold ψ M) z n * dSplit V (hold ψ M) z a n j) := by
  classical
  have h1 := gains_pos h hb hg
  have e : ∑ k, mu V (hold ψ M) z a j k
        * (ySplit V (hold ψ M) z a n τ j k - (nums V (hold ψ M) z).2 j k)
      = (τ - z n 2) * (V.lam n * yN V (hold ψ M) z n * dSplit V (hold ψ M) z a n j) := by
    rw [sum_eq_single n]
    · unfold ySplit dSplit; rw [ite_eq_left rfl]; ring
    · intro k _ hk; unfold ySplit; rw [ite_eq_right hk]; ring
    · intro hn; exact absurd (mem_univ n) hn
  rwa [e] at h1

theorem mu_pos (j : I) (n : Nd) : 0 < mu V (hold ψ M) z a j n :=
  mul_pos (mul_pos (pow_pos (h.reg.β_pos j) _) (h.pr_pos n))
    (Real.rpow_pos_of_pos ((hb j).2.1 n) _)

theorem xN_nonneg (n : Nd) (j : I) : 0 ≤ xN V (hold ψ M) z a n j := by
  refine div_nonneg ?_ (kN_pos h z n).le
  unfold ain
  show 0 ≤ (match V.tr.par n with
    | none => V.x0 j * V.P.K0
    | some m => a j m)
  rcases V.tr.par n with _ | m
  · exact mul_nonneg (h.x0_nonneg j) h.reg.K0_pos.le
  · exact ((hb j).1 m).1

include hz

/-- More capacity at a next node adds at most its marginal income there. -/
theorem inc_le (hcap : ∀ n, z n 1 = capOut V (hold ψ M) z n) {n k : Nd}
    (hk : V.tr.par k = some n) (hJ : 0 < topN V (hold ψ M) z n - baseN V z n) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (j : I) :
    incN V (hold ψ M) z a j k (capTh V (hold ψ M) z n θ)
        - incN V (hold ψ M) z a j k (capTh V (hold ψ M) z n (z n 3))
      ≤ mInc V (hold ψ M) z a k j
        * ((θ - z n 3) * (topN V (hold ψ M) z n - baseN V z n) / V.bc) := by
  have hi : Inner V n := ⟨k, hk⟩
  have hP := h.mreg
  have hK := kN_pos h z k
  have hKe : kN V (hold ψ M) z k = hold ψ M n (z n 0) := by unfold kN; rw [hk]
  have hCe : cap V z k = capTh V (hold ψ M) z n (z n 3) := by
    have e1 : cap V z k = z n 1 := by unfold cap; rw [hk]
    have e2 : capOut V (hold ψ M) z n = capTh V (hold ψ M) z n (z n 3) := by
      unfold capOut; exact ite_eq_left hi
    rw [e1, hcap n, e2]
  obtain ⟨hC, hD⟩ := capTh_dem h hz hi hJ hθ
  obtain ⟨hC2, hD2⟩ := capTh_dem h hz hi hJ (hz n).2.2.2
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
    have ht := rpow_tangent (hP.γ_pos.trans_le hP.γ_le_g) hP.g_lt_one hC2 hC
    have := mul_le_mul_of_nonneg_left ht hbse.le
    rw [o1, o2]
    unfold mpc
    rw [hCe, hdC]
    linarith
  set Y1 := V.prod.Y (capTh V (hold ψ M) z n θ) (kN V (hold ψ M) z k)
  set Y2 := V.prod.Y (capTh V (hold ψ M) z n (z n 3)) (kN V (hold ψ M) z k)
  have hx := xN_nonneg h hb k j
  obtain ⟨-, -, hc1, hc2⟩ := split_pos h hz k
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
    add_nonneg (mul_nonneg hx (by linarith [hP.γ_pos])) (mul_nonneg (lab_nonneg h j k) hc2.le)
  have h1 := mul_le_mul_of_nonneg_left hY hcoef
  refine (sub_le_sub_right h1 _).trans (le_of_eq ?_)
  unfold mInc; ring

/-- **Who gains from another investment share (PROVED).** -/
theorem invest_gain (hcap : ∀ n, z n 1 = capOut V (hold ψ M) z n) {j : I} {n : Nd} {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hg : Gains V a j n (nums V (hold ψ M) z).1 (nums V (hold ψ M) z).2
      (yInv V (hold ψ M) z a n θ)) :
    0 < (θ - z n 3)
      * (max 0 (topN V (hold ψ M) z n - baseN V z n) * dInv V (hold ψ M) z a n j) := by
  classical
  have h1 := gains_pos h hb hg
  have hgap := sub_nonneg.mpr (base_le_top h hz n)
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
        have hm := (mu_pos h hb j k).le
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
            refine (mul_le_mul_of_nonneg_left (inc_le h hz hb hcap hkn hJ hθ j) hm).trans
              (le_of_eq ?_)
            ring
          · rw [ite_eq_right hkn, ite_eq_right hkn, mul_zero, mul_zero]
      have h3 := h1.trans_le (sum_le_sum fun k (_ : k ∈ univ) => h2 k)
      rw [sum_add_distrib, sum_ite_eq' univ n, ite_eq_left (mem_univ n), ← mul_sum] at h3
      refine h3.trans_le (le_of_eq ?_)
      unfold dInv; ring
  · exfalso
    have hs : ∀ t, spN V (hold ψ M) z n t = 0 := fun t => by unfold spN; exact ite_eq_right hi
    refine absurd h1 (not_lt.mpr (le_of_eq (sum_eq_zero fun k _ => ?_)))
    have e : yInv V (hold ψ M) z a n θ j k = (nums V (hold ψ M) z).2 j k := by
      unfold yInv iN
      rw [hs, hs, ite_eq_right (fun hk => hi ⟨k, hk⟩)]; simp
    rw [e, sub_self, mul_zero]

end Gains

/-! ## The votes in closed form -/

/-- **The ballots through their slopes.** When every member of a decisive
coalition would gain from a higher split, the split is at its top, and at its
bottom when every member would gain from a lower one. The same holds for the
investment share. These are conditions on continuous slopes. -/
structure Slopes [Fintype Nd] (V : VTree Nd I κ J) (ρ : Nd → ℝ → ℝ) (z : Plan Nd)
    (a : I → Nd → ℝ) : Prop where
  split_up : ∀ n G, VotingPower.Decisive ((V.rl n).weights (xN V ρ z a n)) (V.rl n).quota G →
    (∀ i ∈ G, 0 < dSplit V ρ z a n i) → z n 2 = V.hi n
  split_down : ∀ n G, VotingPower.Decisive ((V.rl n).weights (xN V ρ z a n)) (V.rl n).quota G →
    (∀ i ∈ G, dSplit V ρ z a n i < 0) → z n 2 = V.lo n
  invest_up : ∀ n G, VotingPower.Decisive ((V.rl n).weights (xN V ρ z a n)) (V.rl n).quota G →
    (∀ i ∈ G, 0 < dInv V ρ z a n i) → z n 3 = 1
  invest_down : ∀ n G, VotingPower.Decisive ((V.rl n).weights (xN V ρ z a n)) (V.rl n).quota G →
    (∀ i ∈ G, dInv V ρ z a n i < 0) → z n 3 = 0

/-- A decisive coalition has a member. -/
theorem decisive_nonempty {rule : VotingRulesOnMenu.VotingRule I} (hq : 1 / 2 ≤ rule.quota)
    {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) {G : Finset I}
    (hG : VotingPower.Decisive (rule.weights x) rule.quota G) : G.Nonempty := by
  rw [nonempty_iff_ne_empty]
  rintro rfl
  have h0 : 0 ≤ ∑ i, rule.weights x i := sum_nonneg fun i _ => rule.weights_nonneg x hx i
  unfold VotingPower.Decisive VotingPower.weight at hG
  rw [sum_empty] at hG
  nlinarith

omit [Fintype I] [DecidableEq I] in
/-- One ballot: when the slopes put the choice at an end, no other choice has
a coalition whose gains, at most `(o' - o) * (c * d i)`, are all positive. -/
theorem ballot_of_slopes {o o' lo hi c : ℝ} {d : I → ℝ} {G : Finset I} (hne : G.Nonempty)
    (ho' : o' ∈ Set.Icc lo hi) (hc : 0 ≤ c) (hup : (∀ i ∈ G, 0 < d i) → o = hi)
    (hdown : (∀ i ∈ G, d i < 0) → o = lo) (hall : ∀ i ∈ G, 0 < (o' - o) * (c * d i)) : False := by
  obtain ⟨i0, hi0⟩ := hne
  rcases lt_trichotomy o' o with h | h | h
  · have := hdown fun i hi => by
      by_contra hn
      have := mul_nonneg hc (not_lt.mp hn)
      nlinarith [hall i hi]
    linarith [ho'.1]
  · have := hall i0 hi0
    rw [h, sub_self, zero_mul] at this
    exact lt_irrefl _ this
  · have := hup fun i hi => by
      by_contra hn
      have := mul_nonpos_of_nonneg_of_nonpos hc (not_lt.mp hn)
      nlinarith [hall i hi]
    linarith [ho'.2]

/-- **From slopes to ballots (PROVED).** Best plans, clearing, the rule for
capacity and the slope conditions make a vote equilibrium. -/
theorem voteEq_of_slopes [Fintype Nd] {V : VTree Nd I κ J} {lbar M ch MM : ℝ} {ψ : Nd → ℝ}
    (h : VHypT V lbar M ch ψ) {z : Plan Nd} (hz : z ∈ ZBox V MM ch) {a : I → Nd → ℝ}
    (hb : ∀ j, BestN (frame V fun j => crraUtility (V.σ j)) (V.σ j) (nums V (hold ψ M) z).1
      (nums V (hold ψ M) z).2 j (a j)) (hc : ∀ n, z n 0 = ∑ j, a j n)
    (hcap : ∀ n, z n 1 = capOut V (hold ψ M) z n) (hs : Slopes V (hold ψ M) z a) :
    VoteEq V (hold ψ M) z a := by
  refine ⟨hb, hc, hcap, fun n => (hz n).2.2.1, fun n => (hz n).2.2.2, fun n τ hτ => ?_,
    fun n θ hθ => ?_⟩
  · rintro ⟨G, hG, hg⟩
    exact ballot_of_slopes (decisive_nonempty (V.keep.quota h.quota n) (xN_nonneg h hb n) hG) hτ
      (mul_nonneg (h.lam_nonneg n) (yN_pos h hz n).le) (hs.split_up n G hG) (hs.split_down n G hG)
      fun i hi => split_gain h hb (hg i hi)
  · rintro ⟨G, hG, hg⟩
    exact ballot_of_slopes (decisive_nonempty (V.keep.quota h.quota n) (xN_nonneg h hb n) hG) hθ
      (le_max_left _ _) (hs.invest_up n G hG) (hs.invest_down n G hG)
      fun i hi => invest_gain h hz hb hcap hθ (hg i hi)

/-- **The limit of smoothed majority steps, through slopes (PROVED).** -/
theorem slopes_limit {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (rule : VotingRulesOnMenu.VotingRule I) (hq : 1 / 2 ≤ rule.quota) {lo hi : ℝ} (hle : lo ≤ hi)
    {o : ℕ → ℝ} {o0 : ℝ} (ho : Tendsto o atTop (𝓝 o0)) (hm : o0 ∈ Set.Icc lo hi)
    {x : ℕ → I → ℝ} {x0 : I → ℝ} (hxn : ∀ n j, 0 ≤ x n j) (hx0 : ∀ j, 0 ≤ x0 j)
    (hw : ∀ j, Tendsto (fun n => rule.weights (x n) j) atTop (𝓝 (rule.weights x0 j)))
    {d : ℕ → I → ℝ} {d0 : I → ℝ} (hd : ∀ j, Tendsto (fun n => d n j) atTop (𝓝 (d0 j)))
    (hfix : ∀ᶠ n in atTop, o n = clamp lo hi (o n + ∑ j, rule.weights (x n) j * sg (N n) (d n j)))
    {G : Finset I} (hG : VotingPower.Decisive (rule.weights x0) rule.quota G) :
    ((∀ i ∈ G, 0 < d0 i) → o0 = hi) ∧ ((∀ i ∈ G, d0 i < 0) → o0 = lo) := by
  have key := fun {o'} (ho' : o' ∈ Set.Icc lo hi) =>
    ballot_limit hN rule hq ho hxn hx0 hw hd hfix (c := 1)
      (pay := fun o j => (o - o0) * (1 * d0 j)) zero_le_one ho' fun j => by simp
  constructor <;> intro hall <;> by_contra hne
  · refine key ⟨hle, le_rfl⟩ ⟨G, hG, fun i hi => ?_⟩
    have := mul_pos (sub_pos.mpr (lt_of_le_of_ne hm.2 hne)) (hall i hi)
    simpa using this
  · refine key ⟨le_rfl, hle⟩ ⟨G, hG, fun i hi => ?_⟩
    have := mul_pos_of_neg_of_neg (sub_neg.mpr (lt_of_le_of_ne hm.1 (Ne.symm hne))) (hall i hi)
    simpa using this

/-! ## Continuity on the box -/

section Cont

variable [Fintype Nd] {V : VTree Nd I κ J} {lbar M ch MM : ℝ} {ψ : Nd → ℝ}

omit [Fintype Nd] in
theorem zc (n : Nd) (i : Fin 4) {S : Set (Plan Nd)} : ContinuousOn (fun z : Plan Nd => z n i) S :=
  ((continuous_apply i).comp (continuous_apply n)).continuousOn

omit [Fintype Nd] in
theorem hold_cont (n : Nd) (i : Fin 4) {S : Set (Plan Nd)} :
    ContinuousOn (fun z : Plan Nd => hold ψ M n (z n i)) S :=
  continuousOn_const.sup ((zc n i).inf continuousOn_const)

omit [Fintype Nd] in
theorem kN_cont (n : Nd) {S : Set (Plan Nd)} : ContinuousOn (fun z => kN V (hold ψ M) z n) S := by
  unfold kN
  rcases V.tr.par n with _ | m
  · exact continuousOn_const
  · exact hold_cont m 0

omit [Fintype Nd] in
theorem cap_cont (n : Nd) {S : Set (Plan Nd)} : ContinuousOn (fun z => cap V z n) S := by
  unfold cap
  rcases V.tr.par n with _ | m
  · exact continuousOn_const
  · exact zc m 1

variable (h : VHypT V lbar M ch ψ)
include h

omit [Fintype Nd] in
theorem yN_cont (n : Nd) : ContinuousOn (fun z => yN V (hold ψ M) z n) (ZBox V MM ch) :=
  h.mreg.Y_cont.comp ((cap_cont n).prodMk (kN_cont n)) fun z hz => ⟨cap_pos h hz n, kN_pos h z n⟩

omit [Fintype Nd] in
theorem rnN_cont (n : Nd) : ContinuousOn (fun z => rnN V (hold ψ M) z n) (ZBox V MM ch) :=
  (rn_cont h.mreg).comp ((cap_cont n).prodMk (kN_cont n)) fun z hz =>
    ⟨cap_pos h hz n, kN_pos h z n⟩

omit [Fintype Nd] in
theorem topUpN_cont (n : Nd) : ContinuousOn (fun z => topUpN V (hold ψ M) z n) (ZBox V MM ch) :=
  continuousOn_const.mul (continuousOn_const.mul (yN_cont h n))

omit h [Fintype Nd] in
theorem baseN_cont (n : Nd) {S : Set (Plan Nd)} : ContinuousOn (fun z => baseN V z n) S :=
  continuousOn_const.mul (continuousOn_const.sup
    (continuousOn_const.sub (continuousOn_const.mul (cap_cont n))))

omit [Fintype Nd] in
theorem topN_cont (n : Nd) : ContinuousOn (fun z => topN V (hold ψ M) z n) (ZBox V MM ch) :=
  ((rnN_cont h n).add (topUpN_cont h n)).inf (continuousOn_const.mul (continuousOn_const.sup
    ((h.mreg.D_cont.comp (hold_cont n 0) fun _ _ => hold_pos h n _).sub
      (continuousOn_const.mul (cap_cont n)))))

omit [Fintype Nd] in
theorem iN_cont (n : Nd) : ContinuousOn (fun z => iN V (hold ψ M) z n) (ZBox V MM ch) := by
  unfold iN spN
  by_cases hi : Inner V n
  · simp only [ite_eq_left hi]
    exact (baseN_cont n).add ((zc n 3).mul ((topN_cont h n).sub (baseN_cont n)))
  · simp only [ite_eq_right hi]
    exact continuousOn_const

omit [Fintype Nd] in
theorem capOut_cont (n : Nd) : ContinuousOn (fun z => capOut V (hold ψ M) z n) (ZBox V MM ch) := by
  unfold capOut
  by_cases hi : Inner V n
  · simp only [ite_eq_left hi]
    exact (continuousOn_const.mul (cap_cont n)).add ((iN_cont h n).div_const _)
  · simp only [ite_eq_right hi]
    exact continuousOn_const

omit [Fintype Nd] in
theorem capI_cont (n : Nd) : ContinuousOn (fun z => capI V (hold ψ M) z n) (ZBox V MM ch) :=
  (((continuousOn_const.sub ((zc n 2).mul continuousOn_const)).mul (yN_cont h n)).add
    ((rnN_cont h n).sub (iN_cont h n))).add (continuousOn_const.mul (kN_cont n))

omit [Fintype Nd] in
theorem wgN_cont (n : Nd) : ContinuousOn (fun z => wgN V (hold ψ M) z n) (ZBox V MM ch) :=
  (continuousOn_const.sub ((continuousOn_const.sub (zc n 2)).mul continuousOn_const)).mul
    (yN_cont h n)

omit [Fintype Nd] in
/-- The numbers move continuously with the whole plan. -/
theorem nums_cont : ContinuousOn (fun z => nums V (hold ψ M) z) (ZBox V MM ch) :=
  (continuousOn_pi.mpr fun n => (capI_cont h n).div (kN_cont n) fun z _ => (kN_pos h z n).ne').prodMk
    (continuousOn_pi.mpr fun _ => continuousOn_pi.mpr fun n => continuousOn_const.mul (wgN_cont h n))

omit [Fintype Nd] in
theorem mpc_cont (k : Nd) : ContinuousOn (fun z => mpc V (hold ψ M) z k) (ZBox V MM ch) :=
  continuousOn_const.mul ((h.mreg.bs_cont.comp (kN_cont k) fun z _ => kN_pos h z k).mul
    ((cap_cont k).rpow_const fun _ hz => Or.inl (cap_pos h hz k).ne'))

variable {a : Plan Nd → I → Nd → ℝ}
  (ha : ∀ j n, ContinuousOn (fun z => a z j n) (ZBox V MM ch))
include ha

omit [Fintype Nd] h in
theorem ain_cont (j : I) (n : Nd) : ContinuousOn (fun z =>
    ain (frame V fun j => crraUtility (V.σ j)) j (a z j) n) (ZBox V MM ch) := by
  show ContinuousOn (fun z => match V.tr.par n with
    | none => V.x0 j * V.P.K0
    | some m => a z j m) _
  rcases V.tr.par n with _ | m
  · exact continuousOn_const
  · exact ha j m

omit [Fintype Nd] in
theorem xN_cont (n : Nd) (j : I) :
    ContinuousOn (fun z => xN V (hold ψ M) z (a z) n j) (ZBox V MM ch) :=
  (ain_cont ha j n).div (kN_cont n) fun z _ => (kN_pos h z n).ne'

omit [Fintype Nd] in
theorem mInc_cont (k : Nd) (j : I) :
    ContinuousOn (fun z => mInc V (hold ψ M) z (a z) k j) (ZBox V MM ch) := by
  have hm := mpc_cont (MM := MM) h k
  exact ((xN_cont h ha k j).mul (((continuousOn_const.sub ((zc k 2).mul continuousOn_const)).mul
    hm).add ((continuousOn_const.mul hm).sub continuousOn_const))).add
      (continuousOn_const.mul ((continuousOn_const.sub
        ((continuousOn_const.sub (zc k 2)).mul continuousOn_const)).mul hm))

variable (hpos : ∀ z ∈ ZBox V MM ch, ∀ j n, 0 < cN (frame V fun j => crraUtility (V.σ j))
  (nums V (hold ψ M) z).1 (nums V (hold ψ M) z).2 j (a z j) n)
include hpos

omit [Fintype Nd] in
theorem mu_cont (j : I) (n : Nd) :
    ContinuousOn (fun z => mu V (hold ψ M) z (a z) j n) (ZBox V MM ch) := by
  have h1 : ContinuousOn (fun z => (nums V (hold ψ M) z).1 n) (ZBox V MM ch) :=
    continuousOn_pi.mp (nums_cont h).fst n
  have h2 : ContinuousOn (fun z => (nums V (hold ψ M) z).2 j n) (ZBox V MM ch) :=
    continuousOn_pi.mp (continuousOn_pi.mp (nums_cont h).snd j) n
  exact continuousOn_const.mul ((((h1.mul (ain_cont ha j n)).add h2).sub (ha j n)).rpow_const
    fun z hz => Or.inl (hpos z hz j n).ne')

omit [Fintype Nd] in
theorem dSplit_cont (n : Nd) (j : I) :
    ContinuousOn (fun z => dSplit V (hold ψ M) z (a z) n j) (ZBox V MM ch) :=
  (mu_cont h ha hpos j n).mul (continuousOn_const.sub (xN_cont h ha n j))

theorem dInv_cont (n : Nd) (j : I) :
    ContinuousOn (fun z => dInv V (hold ψ M) z (a z) n j) (ZBox V MM ch) := by
  classical
  unfold dInv
  refine ((mu_cont h ha hpos j n).mul (xN_cont h ha n j)).neg.add
    (continuousOn_finsetSum _ fun k _ => ?_)
  by_cases hk : V.tr.par k = some n
  · simp only [ite_eq_left hk]
    exact ((mu_cont h ha hpos j k).mul (mInc_cont h ha k j)).div_const _
  · simp only [ite_eq_right hk]
    exact continuousOn_const

end Cont

/-! ## Existence under the reading -/

section Exists

variable [Fintype Nd] {V : VTree Nd I κ J} {lbar M ch MM : ℝ} {ψ : Nd → ℝ}

omit [Fintype Nd] in
theorem zbox_eq : ZBox V MM ch = Set.pi Set.univ fun n : Nd => Set.pi Set.univ
    fun i : Fin 4 => Set.Icc (![0, V.cl n, V.lo n, 0] i) (![MM, ch, V.hi n, 1] i) := by
  ext z
  simp only [ZBox, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
  refine forall_congr' fun n => ⟨fun hh i => ?_, fun hh => ⟨hh 0, hh 1, hh 2, hh 3⟩⟩
  fin_cases i
  exacts [hh.1, hh.2.1, hh.2.2.1, hh.2.2.2]

/-- One step: households choose claims, capacity is built, and each ballot
moves toward the side with more votes. -/
noncomputable def step (V : VTree Nd I κ J) (ρ : Nd → ℝ → ℝ) (a : Plan Nd → I → Nd → ℝ) (N : ℕ)
    (z : Plan Nd) : Plan Nd := fun n =>
  ![∑ j, a z j n, capOut V ρ z n,
    clamp (V.lo n) (V.hi n) (z n 2 + ∑ j, (V.rl n).weights (xN V ρ z (a z) n) j
      * sg N (dSplit V ρ z (a z) n j)),
    clamp 0 1 (z n 3 + ∑ j, (V.rl n).weights (xN V ρ z (a z) n) j
      * sg N (dInv V ρ z (a z) n j))]

/-- A bound on all claims together, from the bounds on returns and incomes. -/
noncomputable def claimTop (V : VTree Nd I κ J) (mm M : ℝ) : ℝ :=
  V.P.K0 + ∑ n, Btop (RbV V mm M) (YbV V M) V.P.K0 (V.tr.rank n)

/-- **A vote equilibrium under the reading when every household works
(PROVED).** -/
theorem held_exists_workers (h : VHypT V lbar M ch ψ) (hℓ : ∀ j, 0 < V.ℓ j) {mm : ℝ}
    (hmm : 0 < mm) (hm : ∀ n, mm ≤ kFl V ψ n) :
    ∃ z a, z ∈ ZBox V (claimTop V mm M) ch ∧ VoteEq V (hold ψ M) z a ∧
      Slopes V (hold ψ M) z a := by
  classical
  obtain ⟨δ, Λ, ybar, hδ, hy, H⟩ := house_hyp h hℓ
  have hRb := RbV_nonneg h hmm
  have hYb := YbV_nonneg h
  set E := frame V fun j => flat (V.σ j) δ with hE
  set MM := claimTop V mm M with hMM
  have hnum : ∀ {z}, z ∈ ZBox V MM ch → nums V (hold ψ M) z ∈ Num Nd I ybar _ _ := fun hz =>
    nums_mem h hmm hm hy hz
  set a : Plan Nd → I → Nd → ℝ := fun z j => clm H.u_cont (nums V (hold ψ M) z) j with hadef
  have ha : ∀ j n, ContinuousOn (fun z => a z j n) (ZBox V MM ch) := fun j n =>
    (clm_cont H hRb hYb j n).comp (nums_cont h) fun z hz => hnum hz
  have hbest : ∀ z ∈ ZBox V MM ch, ∀ j, BestN (frame V fun j => crraUtility (V.σ j)) (V.σ j)
      (nums V (hold ψ M) z).1 (nums V (hold ψ M) z).2 j (a z j) := fun z hz j =>
    clm_bestN H hδ h.kap_open (fun j => one_pos.trans (h.σ_gt_one j))
      (fun j => (h.σ_gt_one j).ne') (fun _ => rfl) (hnum hz) hRb hYb j
  have hpos : ∀ z ∈ ZBox V MM ch, ∀ j n, 0 < cN (frame V fun j => crraUtility (V.σ j))
      (nums V (hold ψ M) z).1 (nums V (hold ψ M) z).2 j (a z j) n := fun z hz j =>
    (hbest z hz j).2.1
  have hx : ∀ z ∈ ZBox V MM ch, ∀ n j, 0 ≤ xN V (hold ψ M) z (a z) n j := fun z hz n j =>
    xN_nonneg h (hbest z hz) n j
  have hwc : ∀ n j, ContinuousOn (fun z => (V.rl n).weights (xN V (hold ψ M) z (a z) n) j)
      (ZBox V MM ch) := fun n j =>
    (V.keep.cont h.weights_cont n j).comp_continuousOn (continuousOn_pi.mpr fun i => xN_cont h ha n i)
  have hcl : ∀ lo hi : ℝ, Continuous (clamp lo hi) := fun lo hi =>
    continuous_const.max (continuous_const.min continuous_id)
  have hstep : ∀ N n i, ContinuousOn (fun z => step V (hold ψ M) a N z n i) (ZBox V MM ch) := by
    intro N n i
    fin_cases i
    · exact continuousOn_finsetSum _ fun j _ => ha j n
    · exact capOut_cont h n
    · exact (hcl _ _).comp_continuousOn ((zc n 2).add (continuousOn_finsetSum _ fun j _ =>
        (hwc n j).mul ((sg_cont N).comp_continuousOn (dSplit_cont h ha hpos n j))))
    · exact (hcl _ _).comp_continuousOn ((zc n 3).add (continuousOn_finsetSum _ fun j _ =>
        (hwc n j).mul ((sg_cont N).comp_continuousOn (dInv_cont h ha hpos n j))))
  have hmaps : ∀ N, ∀ z ∈ ZBox V MM ch, step V (hold ψ M) a N z ∈ ZBox V MM ch := by
    intro N z hz n
    exact ⟨⟨sum_nonneg fun j _ => clm_nonneg H (hnum hz) hRb hYb j n,
      clm_sum_le H (hnum hz) hRb hYb n⟩, capOut_mem h hz n, clamp_mem (V.keep.lo_le h.tlo_le n) _,
      clamp_mem zero_le_one _⟩
  have hcomp : IsCompact (ZBox V MM ch) := by
    rw [zbox_eq]; exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hconv : Convex ℝ (ZBox V MM ch) := by
    rw [zbox_eq]; exact convex_pi fun _ _ => convex_pi fun _ _ => convex_Icc _ _
  have hMM0 : 0 ≤ MM := add_nonneg H.K0_nonneg
    (sum_nonneg fun n _ => Btop_nonneg hRb hYb H.K0_nonneg _)
  have hne : (ZBox V MM ch).Nonempty := ⟨fun n => ![0, V.cl n, V.lo n, 0], fun n =>
    ⟨⟨le_rfl, hMM0⟩, ⟨le_rfl, h.cl_le n⟩, ⟨le_rfl, V.keep.lo_le h.tlo_le n⟩, le_rfl, zero_le_one⟩⟩
  have hfix : ∀ N, ∃ z ∈ ZBox V MM ch, step V (hold ψ M) a N z = z := by
    intro N
    obtain ⟨x, hx⟩ := FixedPointToolkit.brouwer_interface (ZBox V MM ch) hconv hcomp hne
      ⟨fun z => ⟨step V (hold ψ M) a N z, hmaps N z z.2⟩,
        ((continuousOn_iff_continuous_domRestrict.mp
          (continuousOn_pi.mpr fun n => continuousOn_pi.mpr fun i => hstep N n i))).subtype_mk _⟩
    exact ⟨x, x.2, congrArg Subtype.val hx⟩
  choose w hw hwf using hfix
  obtain ⟨z, hz, φ, hφ, hlim⟩ := hcomp.tendsto_subseq hw
  have lim : ∀ {f : Plan Nd → ℝ}, ContinuousOn f (ZBox V MM ch) →
      Tendsto (fun n => f (w (φ n))) atTop (𝓝 (f z)) := fun hf =>
    (hf z hz).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall fun n => hw _⟩)
  have pass : ∀ (n : Nd) (i : Fin 4) {f : Plan Nd → ℝ}, ContinuousOn f (ZBox V MM ch) →
      (∀ N, w N n i = f (w N)) → z n i = f z := fun n i f hf he =>
    tendsto_nhds_unique (lim (zc n i)) ((lim hf).congr fun N => (he (φ N)).symm)
  have e0 : ∀ n, z n 0 = ∑ j, a z j n := fun n =>
    pass n 0 (continuousOn_finsetSum _ fun j _ => ha j n) fun N =>
      (congrFun (congrFun (hwf N) n) 0).symm
  have e1 : ∀ n, z n 1 = capOut V (hold ψ M) z n := fun n =>
    pass n 1 (capOut_cont h n) fun N => (congrFun (congrFun (hwf N) n) 1).symm
  have hsp := fun n G => slopes_limit (N := φ) hφ.tendsto_atTop (V.rl n) (V.keep.quota h.quota n) (V.keep.lo_le h.tlo_le n)
      (lim (zc n 2)) (hz n).2.2.1 (x := fun N => xN V (hold ψ M) (w (φ N)) (a (w (φ N))) n)
      (fun N j => hx _ (hw _) n j) (hx z hz n) (fun j => lim (hwc n j))
      (d := fun N j => dSplit V (hold ψ M) (w (φ N)) (a (w (φ N))) n j)
      (d0 := dSplit V (hold ψ M) z (a z) n) (fun j => lim (dSplit_cont h ha hpos n j))
      (Eventually.of_forall fun N => (congrFun (congrFun (hwf (φ N)) n) 2).symm) (G := G)
  have hin := fun n G => slopes_limit (N := φ) hφ.tendsto_atTop (V.rl n) (V.keep.quota h.quota n) zero_le_one
      (lim (zc n 3)) (hz n).2.2.2 (x := fun N => xN V (hold ψ M) (w (φ N)) (a (w (φ N))) n)
      (fun N j => hx _ (hw _) n j) (hx z hz n) (fun j => lim (hwc n j))
      (d := fun N j => dInv V (hold ψ M) (w (φ N)) (a (w (φ N))) n j)
      (d0 := dInv V (hold ψ M) z (a z) n) (fun j => lim (dInv_cont h ha hpos n j))
      (Eventually.of_forall fun N => (congrFun (congrFun (hwf (φ N)) n) 3).symm) (G := G)
  have hs : Slopes V (hold ψ M) z (a z) :=
    ⟨fun n G hG => (hsp n G hG).1, fun n G hG => (hsp n G hG).2,
      fun n G hG => (hin n G hG).1, fun n G hG => (hin n G hG).2⟩
  exact ⟨z, a z, hz, voteEq_of_slopes h hz (hbest z hz) e0 e1 hs, hs⟩

/-! ## Households that do not work

A household with no labour and some claims is reached as a limit. Give every
household a small equal part of labour, take equilibria, and let the part go
to zero. Each household's consumption stays above one floor on the way. -/

omit [Fintype Nd] in
theorem mix_keep [Nonempty I] (V : VTree Nd I κ J) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) :
    NodeData (fun j => (1 - ε) * V.ℓ j + ε / Fintype.card I) V.tlo V.thi V.rule V.tr V.kap V.lq
      (fun j n => (1 - ε) * V.lab j n + ε / Fintype.card I) V.lo V.hi V.rl := by
  have hI : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have h2 : 0 < 1 - ε := by linarith
  have hs : ∀ f : I → ℝ, ∑ j, ((1 - ε) * f j + ε / Fintype.card I) = (1 - ε) * ∑ j, f j + ε :=
    fun f => by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hI.ne']
  refine { V.keep with lab_low := fun j n => ?_, lab_sum := fun h n => ?_, lab_shut := ?_ }
  · have h3 := mul_le_mul_of_nonneg_left (V.keep.lab_low j n) h2.le
    have h4 := mul_le_mul_of_nonneg_right V.keep.lq_le (div_pos h0 hI).le
    linarith
  · rw [hs] at h ⊢
    have h5 : ∑ j, V.ℓ j = 1 := mul_left_cancel₀ h2.ne' (by linarith)
    rw [V.keep.lab_sum h5 n]; ring
  · intro j n k hk hp
    have := mul_le_mul_of_nonneg_left (V.keep.lab_shut j n k hk hp) h2.le
    show (1 - ε) * _ + _ ≤ (1 - ε) * _ + _
    linarith

/-- The economy with a part `ε` of labour shared out equally. -/
noncomputable def mix [Nonempty I] (V : VTree Nd I κ J) (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) :
    VTree Nd I κ J :=
  { V with
    toVData := { V.toVData with ℓ := fun j => (1 - ε) * V.ℓ j + ε / Fintype.card I }
    lab := fun j n => (1 - ε) * V.lab j n + ε / Fintype.card I
    keep := mix_keep V h0 h1 }

omit [Fintype Nd] in
theorem mix_hyp [Nonempty I] (h : VHypT V lbar M ch ψ) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) :
    VHypT (mix V ε h0 h1) lbar M ch ψ ∧ ∀ j, 0 < (mix V ε h0 h1).ℓ j := by
  have hI : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hp : ∀ j, 0 < (mix V ε h0 h1).ℓ j := fun j =>
    add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (h.ℓ_nonneg j)) (div_pos h0 hI)
  refine ⟨{ h with
    ℓ_nonneg := fun j => (hp j).le
    able := fun j => Or.inl (hp j)
    ℓ_sum := ?_ }, hp⟩
  show ∑ j, ((1 - ε) * V.ℓ j + ε / Fintype.card I) = 1
  rw [sum_add_distrib, ← mul_sum, h.ℓ_sum, sum_const, card_univ, nsmul_eq_mul,
    mul_div_cancel₀ _ hI.ne']
  ring

/-- **One floor of consumption for every small `ε` (PROVED).** The household
could always carry out half of what may be carried, and consume the rest. -/
theorem mix_floor [Nonempty I] (h : VHypT V lbar M ch ψ) (j : I) :
    ∃ c : Nd → ℝ, (∀ n, 0 < c n) ∧ ∀ ε (h0 : 0 < ε) (h1 : ε ≤ 1 / 2), ∀ z ∈ ZBox V MM ch,
      ∀ b, BestN (frame V fun j => crraUtility (V.σ j)) (V.σ j) (nums (mix V ε h0 h1) (hold ψ M) z).1
        (nums (mix V ε h0 h1) (hold ψ M) z).2 j b →
      ∀ n, c n ≤ cN (frame V fun j => crraUtility (V.σ j)) (nums (mix V ε h0 h1) (hold ψ M) z).1
        (nums (mix V ε h0 h1) (hold ψ M) z).2 j b n := by
  set T := frame V fun j => crraUtility (V.σ j) with hT
  set q := (1 - V.P.δ) / 2 with hq
  have hd : 0 ≤ 1 - V.P.δ := sub_nonneg.mpr h.reg.δ_le_one
  have hq0 : 0 ≤ q := by positivity
  have hF : 0 ≤ V.x0 j * V.P.K0 := mul_nonneg (h.x0_nonneg j) h.reg.K0_pos.le
  have hw0 : 0 < V.prod.ω - (1 - V.tlo) * lbar := sub_pos.mpr h.wage_ok
  have hY : ∀ n, 0 < (V.prod.ω - (1 - V.tlo) * lbar) * V.prod.Y (cFl V n) (kFl V ψ n) := fun n =>
    mul_pos hw0 (h.mreg.Y_pos (cFl_pos h n) (kFl_pos h n))
  set low : Nd → ℝ := fun n => q * (q ^ V.tr.rank n * (V.x0 j * V.P.K0))
    + V.lq * V.ℓ j / 2 * ((V.prod.ω - (1 - V.tlo) * lbar) * V.prod.Y (cFl V n) (kFl V ψ n)) with hlow
  have hl : ∀ n, 0 < low n := fun n => by
    have h1 : 0 ≤ q * (q ^ V.tr.rank n * (V.x0 j * V.P.K0)) :=
      mul_nonneg hq0 (mul_nonneg (pow_nonneg hq0 _) hF)
    have h2 := mul_nonneg (div_nonneg (mul_nonneg V.keep.lq_pos.le (h.ℓ_nonneg j)) zero_le_two) (hY n).le
    rcases h.able j with h3 | ⟨h3, h4⟩
    · exact add_pos_of_nonneg_of_pos h1 (mul_pos (half_pos (mul_pos V.keep.lq_pos h3)) (hY n))
    · have hq1 : 0 < q := by rw [hq]; linarith
      exact add_pos_of_pos_of_nonneg
        (mul_pos hq1 (mul_pos (pow_pos hq1 _) (mul_pos h3 h.reg.K0_pos))) h2
  have hπ : ∀ n, 0 < T.π j n := fun n => mul_pos (pow_pos (h.reg.β_pos j) _) (h.pr_pos n)
  set B := ∑ k, T.π j k * low k ^ (1 - V.σ j) with hB
  have hBn : ∀ n, 0 < T.π j n * low n ^ (1 - V.σ j) := fun n =>
    mul_pos (hπ n) (Real.rpow_pos_of_pos (hl n) _)
  refine ⟨fun n => (T.π j n / B) ^ (1 / (V.σ j - 1)), fun n => Real.rpow_pos_of_pos
    (div_pos (hπ n) (sum_pos (fun k _ => hBn k) ⟨n, mem_univ n⟩)) _, fun ε h0 h1 z hz b hb n => ?_⟩
  -- the plan that carries out half of what may be carried
  set pl : Nd → ℝ := fun n => q * (q ^ V.tr.rank n * (V.x0 j * V.P.K0)) with hpl
  have hain : ∀ n, ain T j pl n = q ^ V.tr.rank n * (V.x0 j * V.P.K0) := fun n => by
    show (match V.tr.par n with
      | none => V.x0 j * V.P.K0
      | some m => pl m) = _
    rcases hp : V.tr.par n with _ | m
    · simp [V.tr.rank_root n hp]
    · rw [V.tr.rank_par n m hp, pow_succ]; simp only [hpl]; ring
  have hx : ∀ n, 0 ≤ q ^ V.tr.rank n * (V.x0 j * V.P.K0) := fun n =>
    mul_nonneg (pow_nonneg hq0 _) hF
  refine best_low (b := pl) (h.σ_gt_one j) hπ hb (fun n => ⟨mul_nonneg hq0 (hx n), fun _ => ?_⟩) hl
    (fun n => ?_) hB.ge n
  · rw [hain]
    exact mul_le_mul_of_nonneg_right (by show q ≤ 1 - V.P.δ; rw [hq]; linarith) (hx n)
  · have hK := kN_pos h z n
    have hr : 1 - V.P.δ ≤ (nums (mix V ε h0 h1) (hold ψ M) z).1 n := by
      show _ ≤ capI V (hold ψ M) z n / kN V (hold ψ M) z n
      rw [le_div_iff₀ hK]
      have h2 := pay_pos h hz n (hz n).2.2.2
      unfold capI iN
      linarith
    have hy : V.lq * V.ℓ j / 2 * ((V.prod.ω - (1 - V.tlo) * lbar) * V.prod.Y (cFl V n) (kFl V ψ n))
        ≤ (nums (mix V ε h0 h1) (hold ψ M) z).2 j n := by
      have h2 : V.prod.Y (cFl V n) (kFl V ψ n) ≤ yN V (hold ψ M) z n :=
        h.mreg.Y_mono (cFl_pos h n) (cap_mem h hz n).1 (kFl_pos h n) (kN_mem h z n).1
      have h3 : V.lq * V.ℓ j / 2 ≤ (1 - ε) * V.lab j n + ε / Fintype.card I := by
        have := mul_le_mul_of_nonneg_right (show 1 / 2 ≤ 1 - ε by linarith) (lab_nonneg h j n)
        have := V.keep.lab_low j n
        have : 0 ≤ ε / Fintype.card I := by positivity
        linarith
      have h4 := mul_le_mul (split_pos h hz n).2.1 h2
        (h.mreg.Y_pos (cFl_pos h n) (kFl_pos h n)).le (split_pos h hz n).2.2.2.le
      exact mul_le_mul h3 h4 (hY n).le ((div_nonneg (mul_nonneg V.keep.lq_pos.le (h.ℓ_nonneg j)) zero_le_two).trans h3)
    have h5 := mul_le_mul_of_nonneg_right hr (hx n)
    unfold cN
    rw [hain]
    show q * _ + _ ≤ _ * _ + _ - q * _
    have h6 : (1 - V.P.δ) = q + q := by rw [hq]; ring
    rw [h6] at h5
    linarith

/-- **A vote equilibrium on the tree under the reading (PROVED).** Capital is
read in the band. That the band is never left is the separate input
`RangeIn`. A household may have no labour, when it starts with some claims. -/
theorem held_equilibrium_exists [Nonempty I] (h : VHypT V lbar M ch ψ) :
    ∃ MM z a, z ∈ ZBox V MM ch ∧ VoteEq V (hold ψ M) z a ∧ Slopes V (hold ψ M) z a := by
  classical
  obtain ⟨mm, hmm, hm⟩ := exists_pos_le (kFl V ψ) (kFl_pos h)
  set MM := claimTop V mm M
  set T := frame V fun j => crraUtility (V.σ j) with hT
  have he : ∀ N : ℕ, 0 < 1 / ((N : ℝ) + 2) ∧ 1 / ((N : ℝ) + 2) ≤ 1 / 2 := fun N =>
    ⟨by positivity, one_div_le_one_div_of_le two_pos (by linarith [N.cast_nonneg (α := ℝ)])⟩
  set e : ℕ → ℝ := fun N => 1 / ((N : ℝ) + 2) with hedef
  have hex : ∀ N, ∃ z a, z ∈ ZBox V MM ch ∧ VoteEq (mix V (e N) (he N).1 (he N).2) (hold ψ M) z a ∧
      Slopes (mix V (e N) (he N).1 (he N).2) (hold ψ M) z a := fun N => by
    obtain ⟨h1, h2⟩ := mix_hyp h (he N).1 (he N).2
    exact held_exists_workers h1 h2 hmm hm
  choose w b hw hv hs using hex
  have hb0 : ∀ N j n, 0 ≤ b N j n := fun N j n => (((hv N).best j).1 n).1
  have hbM : ∀ N j n, b N j n ≤ MM := fun N j n =>
    (single_le_sum (f := fun j => b N j n) (fun i _ => hb0 N i n) (mem_univ j)).trans
      (((hv N).clear n).symm.le.trans (hw N n).1.2)
  have hcomp : IsCompact (ZBox V MM ch ×ˢ
      Set.pi Set.univ fun _ : I => Set.pi Set.univ fun _ : Nd => Set.Icc 0 MM) := by
    rw [zbox_eq]
    exact (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc)
  obtain ⟨⟨z, a⟩, ⟨hz, -⟩, φ, hφ, hlim⟩ := hcomp.tendsto_subseq (x := fun N => (w N, b N))
    fun N => ⟨hw N, fun j _ n _ => ⟨hb0 N j n, hbM N j n⟩⟩
  have hlz : Tendsto (fun N => w (φ N)) atTop (𝓝 z) := (continuous_fst.tendsto _).comp hlim
  have hla : ∀ j n, Tendsto (fun N => b (φ N) j n) atTop (𝓝 (a j n)) := fun j n =>
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ((continuous_snd.tendsto _).comp hlim) j) n
  have lim : ∀ {f : Plan Nd → ℝ}, ContinuousOn f (ZBox V MM ch) →
      Tendsto (fun N => f (w (φ N))) atTop (𝓝 (f z)) := fun hf =>
    (hf z hz).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hlz, Eventually.of_forall fun n => hw _⟩)
  have hle : ∀ j n, Tendsto (fun N => (mix V (e (φ N)) (he _).1 (he _).2).lab j n) atTop
      (𝓝 (V.lab j n)) := fun j n => by
    have h1 : Tendsto e atTop (𝓝 0) := by
      have := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ)))
      exact this.inv_tendsto_atTop.congr fun N => by simp [hedef]
    have h2 := h1.comp hφ.tendsto_atTop
    have h3 := ((h2.const_sub 1).mul_const (V.lab j n)).add (h2.div_const (Fintype.card I : ℝ))
    rw [sub_zero, one_mul, zero_div, add_zero] at h3
    exact h3
  -- returns and incomes
  have hr : ∀ n, Tendsto (fun N => (nums (mix V (e (φ N)) (he _).1 (he _).2) (hold ψ M) (w (φ N))).1 n) atTop
      (𝓝 ((nums V (hold ψ M) z).1 n)) := fun n =>
    lim ((capI_cont h n).div (kN_cont n) fun z _ => (kN_pos h z n).ne')
  have hy : ∀ j n, Tendsto (fun N => (nums (mix V (e (φ N)) (he _).1 (he _).2) (hold ψ M) (w (φ N))).2 j n) atTop
      (𝓝 ((nums V (hold ψ M) z).2 j n)) := fun j n => (hle j n).mul (lim (wgN_cont h n))
  have hcl : ∀ j (p : ℕ → Nd → ℝ) (p0 : Nd → ℝ), (∀ n, Tendsto (fun N => p N n) atTop (𝓝 (p0 n))) →
      ∀ n, Tendsto (fun N => ain T j (p N) n) atTop (𝓝 (ain T j p0 n)) := fun j p p0 hp n => by
    unfold ain
    rcases T.tr.par n with _ | m
    · exact tendsto_const_nhds
    · exact hp m
  have hcn : ∀ j (p : ℕ → Nd → ℝ) (p0 : Nd → ℝ), (∀ n, Tendsto (fun N => p N n) atTop (𝓝 (p0 n))) →
      ∀ n, Tendsto (fun N => cN T (nums (mix V (e (φ N)) (he _).1 (he _).2) (hold ψ M) (w (φ N))).1
        (nums (mix V (e (φ N)) (he _).1 (he _).2) (hold ψ M) (w (φ N))).2 j (p N) n) atTop
        (𝓝 (cN T (nums V (hold ψ M) z).1 (nums V (hold ψ M) z).2 j p0 n)) := fun j p p0 hp n =>
    (((hr n).mul (hcl j p p0 hp n)).add (hy j n)).sub (hp n)
  have hu : ∀ j (p : ℕ → Nd → ℝ) (p0 : Nd → ℝ), (∀ n, Tendsto (fun N => p N n) atTop (𝓝 (p0 n))) →
      (∀ n, 0 < cN T (nums V (hold ψ M) z).1 (nums V (hold ψ M) z).2 j p0 n) →
      Tendsto (fun N => uN T (V.σ j) (nums (mix V (e (φ N)) (he _).1 (he _).2) (hold ψ M) (w (φ N))).1
        (nums (mix V (e (φ N)) (he _).1 (he _).2) (hold ψ M) (w (φ N))).2 j (p N)) atTop
        (𝓝 (uN T (V.σ j) (nums V (hold ψ M) z).1 (nums V (hold ψ M) z).2 j p0)) :=
      fun j p p0 hp hpos => tendsto_finsetSum _ fun n _ => Tendsto.const_mul _ (by
    unfold crraUtility
    exact (((hcn j p p0 hp n).rpow_const (Or.inl (hpos n).ne')).sub_const 1).div_const _)
  -- plans stay best
  have hpos : ∀ j n, 0 < cN T (nums V (hold ψ M) z).1 (nums V (hold ψ M) z).2 j (a j) n :=
      fun j n => by
    obtain ⟨c, hc0, hc⟩ := mix_floor (MM := MM) h j
    exact (hc0 n).trans_le (ge_of_tendsto' (hcn j (fun N => b (φ N) j) (a j) (hla j) n) fun N =>
      hc _ (he _).1 (he _).2 _ (hw _) _ ((hv (φ N)).best j) n)
  have hbest : ∀ j, BestN T (V.σ j) (nums V (hold ψ M) z).1 (nums V (hold ψ M) z).2 j (a j) :=
      fun j => by
    refine ⟨fun n => ⟨ge_of_tendsto' (hla j n) fun N => hb0 _ j n, fun hκ =>
      le_of_tendsto_of_tendsto' (hla j n) ((hcl j _ _ (hla j) n).const_mul _) fun N =>
        (((hv (φ N)).best j).1 n).2 hκ⟩, hpos j, fun p hp hpc => ?_⟩
    have h1 := hu j (fun _ => p) p (fun n => tendsto_const_nhds) hpc
    refine le_of_tendsto_of_tendsto h1 (hu j (fun N => b (φ N) j) (a j) (hla j) (hpos j)) ?_
    filter_upwards [eventually_all.mpr fun n => (hcn j (fun _ => p) p
      (fun n => tendsto_const_nhds) n).eventually_const_lt (hpc n)] with N hN
    exact ((hv (φ N)).best j).2.2 p hp hN
  -- the slopes of the ballots
  have hx : ∀ n j, Tendsto (fun N => xN V (hold ψ M) (w (φ N)) (b (φ N)) n j) atTop
      (𝓝 (xN V (hold ψ M) z a n j)) := fun n j =>
    (hcl j _ _ (hla j) n).div (lim (kN_cont n)) (kN_pos h z n).ne'
  have hmu : ∀ j n, Tendsto (fun N => mu (mix V (e (φ N)) (he _).1 (he _).2) (hold ψ M) (w (φ N)) (b (φ N)) j n)
      atTop (𝓝 (mu V (hold ψ M) z a j n)) := fun j n =>
    Tendsto.const_mul _ ((hcn j _ _ (hla j) n).rpow_const (Or.inl (hpos j n).ne'))
  have hd1 : ∀ n j, Tendsto (fun N => dSplit (mix V (e (φ N)) (he _).1 (he _).2) (hold ψ M) (w (φ N)) (b (φ N)) n j)
      atTop (𝓝 (dSplit V (hold ψ M) z a n j)) := fun n j =>
    (hmu j n).mul ((hle j n).sub (hx n j))
  have hmi : ∀ k j, Tendsto (fun N => mInc (mix V (e (φ N)) (he _).1 (he _).2) (hold ψ M) (w (φ N)) (b (φ N)) k j)
      atTop (𝓝 (mInc V (hold ψ M) z a k j)) := fun k j => by
    have hm := mpc_cont (MM := MM) h k
    exact ((hx k j).mul (lim (((continuousOn_const.sub ((zc k 2).mul continuousOn_const)).mul
      hm).add ((continuousOn_const.mul hm).sub continuousOn_const)))).add
        ((hle j k).mul (lim ((continuousOn_const.sub
          ((continuousOn_const.sub (zc k 2)).mul continuousOn_const)).mul hm)))
  have hd2 : ∀ n j, Tendsto (fun N => dInv (mix V (e (φ N)) (he _).1 (he _).2) (hold ψ M) (w (φ N)) (b (φ N)) n j)
      atTop (𝓝 (dInv V (hold ψ M) z a n j)) := fun n j => by
    refine ((hmu j n).mul (hx n j)).neg.add (tendsto_finsetSum _ fun k _ => ?_)
    show Tendsto (fun N => if V.tr.par k = some n then _ else _) _ _
    by_cases hk : V.tr.par k = some n
    · simp only [ite_eq_left hk]
      exact ((hmu j k).mul (hmi k j)).div_const _
    · simp only [ite_eq_right hk]
      exact tendsto_const_nhds
  have hdec : ∀ n G, VotingPower.Decisive ((V.rl n).weights (xN V (hold ψ M) z a n)) (V.rl n).quota G →
      ∀ᶠ N in atTop, VotingPower.Decisive ((V.rl n).weights
        (xN V (hold ψ M) (w (φ N)) (b (φ N)) n)) (V.rl n).quota G := fun n G hG => by
    have h1 : ∀ j, Tendsto (fun N => (V.rl n).weights (xN V (hold ψ M) (w (φ N)) (b (φ N)) n) j)
        atTop (𝓝 ((V.rl n).weights (xN V (hold ψ M) z a n) j)) := fun j =>
      ((V.keep.cont h.weights_cont n j).tendsto _).comp (tendsto_pi_nhds.mpr (hx n))
    exact ((tendsto_finsetSum _ fun j _ => h1 j).const_mul _).eventually_lt
      (tendsto_finsetSum _ fun j _ => h1 j) hG
  have hup : ∀ (d : I → ℝ) (dN : ℕ → I → ℝ), (∀ j, Tendsto (fun N => dN N j) atTop (𝓝 (d j))) →
      ∀ G : Finset I, ((∀ i ∈ G, 0 < d i) → ∀ᶠ N in atTop, ∀ i ∈ G, 0 < dN N i) ∧
        ((∀ i ∈ G, d i < 0) → ∀ᶠ N in atTop, ∀ i ∈ G, dN N i < 0) := fun d dN hd G =>
    ⟨fun hG => (eventually_all_finset G).mpr fun i hi => (hd i).eventually_const_lt (hG i hi),
      fun hG => (eventually_all_finset G).mpr fun i hi => (hd i).eventually_lt_const (hG i hi)⟩
  have hend : ∀ (n : Nd) (i : Fin 4) (o : ℝ), (∀ᶠ N in atTop, w (φ N) n i = o) → z n i = o :=
    fun n i o ho => tendsto_nhds_unique (lim (zc n i))
      ((tendsto_const_nhds (x := o)).congr' (ho.mono fun N hN => hN.symm))
  have hsl : Slopes V (hold ψ M) z a :=
    { split_up := fun n G hG hd => hend n 2 _ (((hdec n G hG).and
        ((hup _ _ (hd1 n) G).1 hd)).mono fun N hN => (hs (φ N)).split_up n G hN.1 hN.2)
      split_down := fun n G hG hd => hend n 2 _ (((hdec n G hG).and
        ((hup _ _ (hd1 n) G).2 hd)).mono fun N hN => (hs (φ N)).split_down n G hN.1 hN.2)
      invest_up := fun n G hG hd => hend n 3 _ (((hdec n G hG).and
        ((hup _ _ (hd2 n) G).1 hd)).mono fun N hN => (hs (φ N)).invest_up n G hN.1 hN.2)
      invest_down := fun n G hG hd => hend n 3 _ (((hdec n G hG).and
        ((hup _ _ (hd2 n) G).2 hd)).mono fun N hN => (hs (φ N)).invest_down n G hN.1 hN.2) }
  have e0 : ∀ n, z n 0 = ∑ j, a j n := fun n =>
    tendsto_nhds_unique (lim (zc n 0)) ((tendsto_finsetSum _ fun j _ => hla j n).congr fun N =>
      ((hv (φ N)).clear n).symm)
  have e1 : ∀ n, z n 1 = capOut V (hold ψ M) z n := fun n =>
    tendsto_nhds_unique (lim (zc n 1)) ((lim (capOut_cont h n)).congr fun N =>
      ((hv (φ N)).build n).symm)
  exact ⟨MM, z, a, hz, voteEq_of_slopes h hz hbest e0 e1 hsl, hsl⟩

/-! ## The band is not needed when the range holds -/

/-- The economy's own reading: capital is what it is. -/
def plain : Nd → ℝ → ℝ := fun _ x => x

section Plain

variable {z : Plan Nd} (hr : ∀ n, Inner V n → ψ n ≤ z n 0 ∧ z n 0 ≤ M)
include hr

omit [Fintype Nd] in
theorem hold_id {n : Nd} (hn : Inner V n) : hold ψ M n (z n 0) = z n 0 := by
  unfold hold; rw [min_eq_left (hr n hn).2, max_eq_right (hr n hn).1]

omit [Fintype Nd] in
theorem kN_plain : kN V (hold ψ M) z = kN V plain z := by
  funext n
  unfold kN
  rcases hp : V.tr.par n with _ | m
  · rfl
  · exact hold_id hr ⟨n, hp⟩

omit [Fintype Nd] in
theorem topN_plain {n : Nd} (hi : Inner V n) : topN V (hold ψ M) z n = topN V plain z n := by
  unfold topN topUpN yN rnN; rw [kN_plain hr, hold_id hr hi]; rfl

omit [Fintype Nd] in
theorem spN_plain : spN V (hold ψ M) z = spN V plain z := by
  funext n θ
  unfold spN
  by_cases hi : Inner V n
  · simp only [ite_eq_left hi]
    rw [topN_plain hr hi]
  · simp only [ite_eq_right hi]

/-- **When capital stays in the band, the reading changes nothing (PROVED).**
An equilibrium under it is an equilibrium of the economy, and the other way
round. -/
theorem voteEq_hold_iff {a : I → Nd → ℝ} : (VoteEq V (hold ψ M) z a ↔ VoteEq V plain z a) ∧
    (Slopes V (hold ψ M) z a ↔ Slopes V plain z a) := by
  have hk := kN_plain hr
  have hs := spN_plain hr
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
  have hm : Moves V (hold ψ M) z a = Moves V plain z a := by
    funext n y'; unfold Moves; rw [hx, hn]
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

end Plain

/-- **Votes on the event tree (PARTIAL: the range is an input).** Under the
standing conditions, and if no vote equilibrium read in the band leaves it,
the economy has a vote equilibrium. Capital stays in the band at every node
that has a next date. -/
theorem vote_equilibrium_on_tree [Nonempty I] (h : VHypT V lbar M ch ψ) (hrange : RangeIn V ψ M) :
    ∃ z a, VoteEq V plain z a ∧ Slopes V plain z a ∧
      ∀ n, Inner V n → ψ n ≤ z n 0 ∧ z n 0 ≤ M := by
  obtain ⟨-, z, a, -, hv, hs⟩ := held_equilibrium_exists h
  have hr := hrange z a hv
  exact ⟨z, a, (voteEq_hold_iff hr).1.mp hv, (voteEq_hold_iff hr).2.mp hs, hr⟩

end Exists

end CompleteLoopVoteTree

#print axioms CompleteLoopVoteTree.M_pos
#print axioms CompleteLoopVoteTree.hold_mem
#print axioms CompleteLoopVoteTree.hold_pos
#print axioms CompleteLoopVoteTree.kFl_pos
#print axioms CompleteLoopVoteTree.cFl_pos
#print axioms CompleteLoopVoteTree.kN_mem
#print axioms CompleteLoopVoteTree.kN_pos
#print axioms CompleteLoopVoteTree.lbar_nonneg
#print axioms CompleteLoopVoteTree.cap_mem
#print axioms CompleteLoopVoteTree.cap_pos
#print axioms CompleteLoopVoteTree.yN_pos
#print axioms CompleteLoopVoteTree.split_pos
#print axioms CompleteLoopVoteTree.rnN_bounds
#print axioms CompleteLoopVoteTree.baseN_nonneg
#print axioms CompleteLoopVoteTree.base_le_rent
#print axioms CompleteLoopVoteTree.base_le_top
#print axioms CompleteLoopVoteTree.spN_bounds
#print axioms CompleteLoopVoteTree.pay_low
#print axioms CompleteLoopVoteTree.capOut_mem
#print axioms CompleteLoopVoteTree.capTh_dem
#print axioms CompleteLoopVoteTree.top_pos
#print axioms CompleteLoopVoteTree.RbV_nonneg
#print axioms CompleteLoopVoteTree.YbV_nonneg
#print axioms CompleteLoopVoteTree.yN_le_top
#print axioms CompleteLoopVoteTree.capI_nonneg
#print axioms CompleteLoopVoteTree.nums_mem
#print axioms CompleteLoopVoteTree.house_hyp
#print axioms CompleteLoopVoteTree.gains_pos
#print axioms CompleteLoopVoteTree.split_gain
#print axioms CompleteLoopVoteTree.mu_pos
#print axioms CompleteLoopVoteTree.xN_nonneg
#print axioms CompleteLoopVoteTree.inc_le
#print axioms CompleteLoopVoteTree.invest_gain
#print axioms CompleteLoopVoteTree.decisive_nonempty
#print axioms CompleteLoopVoteTree.ballot_of_slopes
#print axioms CompleteLoopVoteTree.voteEq_of_slopes
#print axioms CompleteLoopVoteTree.slopes_limit
#print axioms CompleteLoopVoteTree.zc
#print axioms CompleteLoopVoteTree.hold_cont
#print axioms CompleteLoopVoteTree.kN_cont
#print axioms CompleteLoopVoteTree.cap_cont
#print axioms CompleteLoopVoteTree.yN_cont
#print axioms CompleteLoopVoteTree.rnN_cont
#print axioms CompleteLoopVoteTree.baseN_cont
#print axioms CompleteLoopVoteTree.topN_cont
#print axioms CompleteLoopVoteTree.iN_cont
#print axioms CompleteLoopVoteTree.capOut_cont
#print axioms CompleteLoopVoteTree.capI_cont
#print axioms CompleteLoopVoteTree.wgN_cont
#print axioms CompleteLoopVoteTree.nums_cont
#print axioms CompleteLoopVoteTree.mpc_cont
#print axioms CompleteLoopVoteTree.ain_cont
#print axioms CompleteLoopVoteTree.xN_cont
#print axioms CompleteLoopVoteTree.mInc_cont
#print axioms CompleteLoopVoteTree.mu_cont
#print axioms CompleteLoopVoteTree.dSplit_cont
#print axioms CompleteLoopVoteTree.dInv_cont
#print axioms CompleteLoopVoteTree.zbox_eq
#print axioms CompleteLoopVoteTree.held_exists_workers
#print axioms CompleteLoopVoteTree.mix_hyp
#print axioms CompleteLoopVoteTree.mix_floor
#print axioms CompleteLoopVoteTree.held_equilibrium_exists
#print axioms CompleteLoopVoteTree.hold_id
#print axioms CompleteLoopVoteTree.kN_plain
#print axioms CompleteLoopVoteTree.topN_plain
#print axioms CompleteLoopVoteTree.spN_plain
#print axioms CompleteLoopVoteTree.voteEq_hold_iff
#print axioms CompleteLoopVoteTree.vote_equilibrium_on_tree
#print axioms CompleteLoopVoteTree.nodeData_same
#print axioms CompleteLoopVoteTree.VTree.wide
#print axioms CompleteLoopVoteTree.mix_keep
