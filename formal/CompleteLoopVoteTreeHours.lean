/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteTreeWitness

/-!
# Chosen hours and votes on every finite tree of shocks

This joins chosen hours to the votes and the institution on the tree. The
production side is the cleared labour market of `CompleteLoopHoursMarket`, as
in `CompleteLoopVoteHours`. The cost of work in the goods balance is each
household's own cost at the hours it chooses.

## Results

- `hours_base` (**PROVED**): chosen hours meet every condition of the votes. The
  output that is not paid out equals the households' costs of work because
  the labour market clears.
- `hours_node` (**PROVED**): at every node the labour market clears, hours are
  each household's one best choice, and every budget holds in goods, hours
  and claims.
- `hours_best` (**PROVED**): no plan of consumption, hours and claims does
  better.
- `hours_votes_chain` (**PROVED**): all of this with the milestone chain at every
  node of every finite tree of shocks, from `HoursBase`. No range is assumed.
- `hours_votes_witness` (**PROVED**): yearly numbers, where the household that is
  twice as efficient works twice as long.

## What moves hours here

Hours respond to the capital and the capacity at a node, and so to the voted
investment. They do **not** respond to the levy or to its voted split,
because labour's part of the levy is a head charge, owed by labour share
whatever hours are worked. A levy collected on hours, where output moves with
the split, is **OPEN** on the tree.

## Limits

- The wage levy rate `G.τ` of `HEcon` is not used. The labour market is read at a
  wage levy of zero.
- Wealth does not change hours.
- Every household has efficiency above zero or some claims at the start. For
  owners who never work see `CompleteLoopVoteTreeOwners`.
- The tree is finite, and the levy counts as used up.
-/

namespace CompleteLoopVoteTreeHours

open Finset
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopJoins CompleteLoopTree CompleteLoopRepairRisk
  CompleteLoopRepairTree CompleteLoopHours CompleteLoopHoursMarket CompleteLoopVoteHours
  CompleteLoopNodeRange CompleteLoopVoteEconomy CompleteLoopVoteMarket
  CompleteLoopVoteTreeHouse CompleteLoopVoteTree CompleteLoopVoteTreeChain
  CompleteLoopVoteTreeRange CompleteLoopVoteTreeWitness CompleteLoopTreeRangeWitness
  CompleteLoopRepairEquilibrium CrraGeneralSigma
open CompleteLoopCapitalRange (ordP)

universe w

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- **The voting data when households choose their hours.** Production is
output at the cleared labour market, and the cost of work is household `j`'s
own cost at the hours it chooses there. -/
noncomputable def hoursD (G : HEcon I κ J) (x0 : I → ℝ) (dc bc tlo thi : ℝ)
    (r : VotingRulesOnMenu.VotingRule I) : VData I κ J where
  P := G.P
  x0 := x0
  σ := G.σ
  ℓ := ell G
  prod := hoursMkt G
  work := fun j C K => cost G.ψ (G.χ j) (hM G K C 0 j)
  dc := dc
  bc := bc
  tlo := tlo
  thi := thi
  rule := r

/-- **The conditions with chosen hours**, on technology, patience, efficiency,
the levy bound, capacity and the voting rule. Labour's part of the largest
levy has to stay below its pay net of the cost of work. -/
structure HoursBase (G : HEcon I κ J) (x0 : I → ℝ) (dc bc tlo thi : ℝ)
    (r : VotingRulesOnMenu.VotingRule I) (lbar : ℝ) : Prop where
  hreg : HReg G
  β_lt_one : ∀ j, G.P.β j < 1
  σ_gt_one : ∀ j, 1 < G.σ j
  δ_pos : 0 < G.P.δ
  δ_lt_one : G.P.δ < 1
  lbar_nonneg : 0 ≤ lbar
  tlo_nonneg : 0 ≤ tlo
  tlo_le : tlo ≤ thi
  thi_le_one : thi ≤ 1
  cap_ok : thi * lbar < G.P.α
  wage_ok : (1 - tlo) * lbar < (1 - G.P.α - G.P.γ) / (1 + G.ψ)
  x0_nonneg : ∀ j, 0 ≤ x0 j
  x0_sum : ∑ j, x0 j = 1
  /-- each household can work or has some claims at the start -/
  able : ∀ j, 0 < G.e j ∨ 0 < x0 j
  dc_nonneg : 0 ≤ dc
  dc_lt_one : dc < 1
  bc_pos : 0 < bc
  quota : 1 / 2 ≤ r.quota
  weights_cont : ∀ j, Continuous fun x => r.weights x j

variable {G : HEcon I κ J} {x0 : I → ℝ} {dc bc tlo thi lbar u : ℝ}
  {r : VotingRulesOnMenu.VotingRule I}

/-- **Chosen hours meet every condition of the votes (PROVED).** The cost of
work adds up to the gap because the labour market clears (`hours_work`). -/
theorem hours_base (h : HoursBase G x0 dc bc tlo thi r lbar) :
    VoteBase (hoursD G x0 dc bc tlo thi r) lbar where
  reg := h.hreg.reg
  mreg := hoursMkt_reg h.hreg
  top := hoursMkt_top h.hreg
  β_lt_one := h.β_lt_one
  σ_gt_one := h.σ_gt_one
  ℓ_nonneg := ell_nonneg h.hreg
  ℓ_sum := ell_sum h.hreg
  δ_pos := h.δ_pos
  δ_lt_one := h.δ_lt_one
  lbar_nonneg := h.lbar_nonneg
  tlo_nonneg := h.tlo_nonneg
  tlo_le := h.tlo_le
  thi_le_one := h.thi_le_one
  cap_ok := h.cap_ok
  wage_ok := h.wage_ok
  x0_nonneg := h.x0_nonneg
  x0_sum := h.x0_sum
  able := fun j => (h.able j).imp_left fun he => div_pos (eff_pos h.hreg he) (Th_pos h.hreg)
  work_nonneg := fun j _ _ hC hK => (hours_work h.hreg hC hK).1 j
  work_sum := fun _ _ hC hK => (hours_work h.hreg hC hK).2
  dc_nonneg := h.dc_nonneg
  dc_lt_one := h.dc_lt_one
  bc_pos := h.bc_pos
  quota := h.quota
  weights_cont := h.weights_cont

/-! ## What chosen hours add at a node -/

section Node

variable [DecidableEq J] {Nd : Type*} [Fintype Nd] {V : VTree Nd I κ J}

/-- Hours of household `j` at a node. -/
noncomputable def hoursN (G : HEcon I κ J) (V : VTree Nd I κ J) (z : Plan Nd) (j : I) (n : Nd) : ℝ :=
  hM G (kN V plain z n) (cap V z n) 0 j

/-- The wage at a node, for one unit of effective labour. -/
noncomputable def wageN (G : HEcon I κ J) (V : VTree Nd I κ J) (z : Plan Nd) (n : Nd) : ℝ :=
  wM G (kN V plain z n) (cap V z n) 0

/-- Household `j`'s head charge at a node: its share of labour's part of the levy. -/
noncomputable def headN (V : VTree Nd I κ J) (z : Plan Nd) (j : I) (n : Nd) : ℝ :=
  V.lab j n * ((1 - z n 2) * V.lam n * yN V plain z n)

/-- **Hours at a node.** The labour market clears at this node's capital and
capacity, each household's hours are its one best choice, output and rent are
those of that market, and every budget holds in goods, hours and claims. -/
structure HoursAt (G : HEcon I κ J) (V : VTree Nd I κ J) (z : Plan Nd) (a : I → Nd → ℝ) (n : Nd) :
    Prop where
  market : MarketProps G (kN V plain z n) (cap V z n) 0
  output : yN V plain z n = YM G (kN V plain z n) (cap V z n) 0 ∧
    rnN V plain z n = rentM G (kN V plain z n) (cap V z n) 0
  budget : ∀ j, eats V z a j n + a j n
    = (nums V plain z).1 n * ain (frame V fun j => crraUtility (V.σ j)) j (a j) n
      + wageN G V z n * G.e j * hoursN G V z j n - headN V z j n

/-- No plan of consumption, hours and claims does better: whatever hours a
household would work at each node and whatever claims it would carry, within
the limits and with positive consumption net of the cost of work, its
expected utility is at most that of its plan in force. `hours_best` proves
it. -/
def HoursBest (G : HEcon I κ J) (V : VTree Nd I κ J) (z : Plan Nd) (a : I → Nd → ℝ) : Prop :=
  ∀ j (b h : Nd → ℝ), Limits (frame V fun j => crraUtility (V.σ j)) j b → (∀ n, 0 ≤ h n) →
    (∀ n, 0 < (nums V plain z).1 n * ain (frame V fun j => crraUtility (V.σ j)) j b n
      + wageN G V z n * G.e j * h n - headN V z j n - cost G.ψ (G.χ j) (h n) - b n) →
    ∑ n, V.P.β j ^ V.tr.rank n * V.pr n * crraUtility (V.σ j)
      ((nums V plain z).1 n * ain (frame V fun j => crraUtility (V.σ j)) j b n
        + wageN G V z n * G.e j * h n - headN V z j n - cost G.ψ (G.χ j) (h n) - b n)
      ≤ ∑ n, V.P.β j ^ V.tr.rank n * V.pr n * crraUtility (V.σ j) (CompleteLoopVoteTreeChain.cons V z a j n)

omit [Fintype Nd] in
/-- **The labour market and the budgets at a node (PROVED).** -/
theorem hours_node (H : HReg G) (hV : V.toVData = hoursD G x0 dc bc tlo thi r)
    (hL : V.lab = fun j _ => V.ℓ j) {z : Plan Nd}
    {a : I → Nd → ℝ} {n : Nd} (hK : 0 < kN V plain z n) (hC : 0 < cap V z n) :
    HoursAt G V z a n := by
  obtain ⟨D', tr, lam, kap, pr, cl, lq, lab, lo, hi, rl, keep⟩ := V
  obtain rfl : D' = _ := hV
  obtain rfl : lab = fun j _ => (hoursD G x0 dc bc tlo thi r).ℓ j := hL
  refine ⟨market_clears H hK hC le_rfl (one_sub_ag_pos H), ⟨hours_out H hK hC, hours_rent H hK hC⟩,
    fun j => ?_⟩
  have h1 := work_income H hK hC j
  unfold eats CompleteLoopVoteTreeChain.cons cN headN wageN hoursN
  show _ * _ + ell G j * (((hoursMkt G).ω - (1 - z n 2) * lam n) * (hoursMkt G).Y _ _) - a j n
    + cost G.ψ (G.χ j) (hM G _ _ 0 j) + a j n = _ - ell G j * ((1 - z n 2) * lam n
      * (hoursMkt G).Y _ _)
  linarith

omit [Fintype Nd] in
/-- Other hours leave a household with no more than its chosen ones. -/
theorem hours_net_le (H : HReg G) (hV : V.toVData = hoursD G x0 dc bc tlo thi r)
    (hL : V.lab = fun j _ => V.ℓ j) {z : Plan Nd}
    {n : Nd} (hK : 0 < kN V plain z n) (hC : 0 < cap V z n) (j : I) (b : Nd → ℝ) {h : ℝ}
    (hh : 0 ≤ h) :
    (nums V plain z).1 n * ain (frame V fun j => crraUtility (V.σ j)) j b n
        + wageN G V z n * G.e j * h - headN V z j n - cost G.ψ (G.χ j) h - b n
      ≤ cN (frame V fun j => crraUtility (V.σ j)) (nums V plain z).1 (nums V plain z).2 j b n := by
  obtain ⟨D', tr, lam, kap, pr, cl, lq, lab, lo, hi, rl, keep⟩ := V
  obtain rfl : D' = _ := hV
  obtain rfl : lab = fun j _ => (hoursD G x0 dc bc tlo thi r).ℓ j := hL
  have h2 := ((market_clears H hK hC le_rfl (one_sub_ag_pos H)).1 j h hh).1
  have h3 := work_income H hK hC j
  unfold cN headN wageN
  show _ - ell G j * ((1 - z n 2) * lam n * (hoursMkt G).Y _ _) - _ - _
    ≤ _ + ell G j * (((hoursMkt G).ω - (1 - z n 2) * lam n) * (hoursMkt G).Y _ _) - b n
  linarith

/-- **No other plan does better (PROVED)**, in any vote equilibrium. -/
theorem hours_best (H : HReg G) (hV : V.toVData = hoursD G x0 dc bc tlo thi r)
    (hL : V.lab = fun j _ => V.ℓ j) (hσ : ∀ j, 1 < V.σ j) (hπ : ∀ j n, 0 < V.P.β j ^ V.tr.rank n * V.pr n) {z : Plan Nd}
    {a : I → Nd → ℝ} (hv : VoteEq V plain z a) (hK : ∀ n, 0 < kN V plain z n)
    (hC : ∀ n, 0 < cap V z n) : HoursBest G V z a := by
  intro j b h hb hh hpos
  have h1 := fun n => hours_net_le H hV hL (hK n) (hC n) j b (hh n)
  refine le_trans (sum_le_sum fun n _ => ?_) ((hv.best j).2.2 b hb fun n => (hpos n).trans_le (h1 n))
  exact mul_le_mul_of_nonneg_left (CompleteLoopTreeRange.crra_mono (one_pos.trans (hσ j))
    (hσ j).ne' (hpos n) (h1 n)) (hπ j n).le

end Node

/-! ## The chain -/

/-- **Chosen hours, votes and the milestone chain on every finite tree of
shocks, from primitives (PROVED).** One floor of capital, one top and one
floor of capacity serve every finite set of shocks, every law, every levy
rule that costs at most `lbar` of output, and every length of the tree, given
the bound `k` on failed repairs in a row. At every node the chain holds, the
labour market clears at hours that each household chooses, and goods balance
with the households' own cost of work in them. No household has a better plan
of consumption, hours and claims. -/
theorem hours_votes_chain [Nonempty I] [DecidableEq J]
    (h : HoursBase G x0 dc bc tlo thi r lbar) (hu : 0 ≤ u) (k : ℕ) :
    ∃ m0 M c, 0 < m0 ∧ m0 ≤ G.P.K0 ∧ G.P.K0 ≤ M ∧ 0 < c ∧
      ∀ (St : Type w) [Fintype St] (e : St → Disturbance) (s0 : InstitutionalState)
        (f : LevyRule St) (P : List St → St → ℝ) (T : ℕ) [Fintype (RHist P T)]
        [DecidableEq (RHist P T)], InstitutionalViability s0 → (∀ h s, 0 ≤ P h s) →
        (∀ h, ∑ s, P h s = 1) → (∀ n : RHist P T, levyAt e s0 f (nodeList n.1) * u ≤ lbar) →
        (∀ n, row (reachTree P T) (fun n => switchAt e s0 f (nodeList n.1)) n ≤ k) →
        ∃ z a, VoteEq (voteOn (reachTree P T) (fun n => nodeList n.1) e s0 f P
            (hoursD G x0 dc bc tlo thi r) u fun _ => c) plain z a ∧
          (∀ n, (∃ c, (reachTree P T).par c = some n) → m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
          (∀ n, FullChainAt (reachTree P T) (fun n => nodeList n.1) e s0 f P
            (voteOn (reachTree P T) (fun n => nodeList n.1) e s0 f P
              (hoursD G x0 dc bc tlo thi r) u fun _ => c) z a n) ∧
          (∀ n, HoursAt G (voteOn (reachTree P T) (fun n => nodeList n.1) e s0 f P
            (hoursD G x0 dc bc tlo thi r) u fun _ => c) z a n) ∧
          HoursBest G (voteOn (reachTree P T) (fun n => nodeList n.1) e s0 f P
            (hoursD G x0 dc bc tlo thi r) u fun _ => c) z a := by
  obtain ⟨m0, M, c, h1, h2, h3, h4, hall⟩ := votes_chain_from_primitives (hours_base h) hu k
  refine ⟨m0, M, c, h1, h2, h3, h4, fun St _ e s0 f P T _ _ hs hP0 hP1 hl hr => ?_⟩
  obtain ⟨z, a, e1, e2, e3⟩ := hall St e s0 f P T hs hP0 hP1 hl hr
  have hK := fun n => (e3 n).1.owned.1
  have hC := fun n => (e3 n).1.room
  exact ⟨z, a, e1, e2, e3, fun n => hours_node h.hreg rfl rfl (hK n) (hC n),
    hours_best h.hreg rfl rfl h.σ_gt_one (fun j n => mul_pos (pow_pos (h.hreg.reg.β_pos j) _)
      ((histProb_pos_iff hP0 _).2 n.2)) e1 hK hC⟩

/-! ## Witness -/

/-- The yearly economy with chosen hours: technology and patience of `scarceP`,
a labour supply elasticity of one, and a second household twice as efficient
as the first. -/
noncomputable def yearG : HEcon (Fin 2) (Fin 1) (Fin 1) where
  P := scarceP
  σ := fun _ => 2
  e := ![1, 2]
  χ := fun _ => 1
  ψ := 1
  τ := 0
  lam := fun _ => 0
  shi := 0

theorem yearG_base :
    HoursBase yearG ![1, 0] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule (1 / 50) where
  hreg :=
    { reg := scarceP_regular
      δ_nonneg := yearE_plain.δ_pos.le
      ψ_pos := one_pos
      e_nonneg := fun j => by fin_cases j <;> norm_num [yearG]
      works := ⟨0, by norm_num [yearG]⟩
      χ_pos := fun _ => one_pos
      τ_nonneg := le_rfl
      wage_room := by norm_num [yearG, scarceP, ordP] }
  β_lt_one := yearE_plain.β_lt_one
  σ_gt_one := fun _ => by norm_num [yearG]
  δ_pos := yearE_plain.δ_pos
  δ_lt_one := by show yearE.P.δ < 1; rw [year_num.1]; norm_num
  lbar_nonneg := by norm_num
  tlo_nonneg := le_rfl
  tlo_le := zero_le_one
  thi_le_one := le_rfl
  cap_ok := by norm_num [yearG, scarceP, ordP]
  wage_ok := by norm_num [yearG, scarceP, ordP]
  x0_nonneg := fun j => by fin_cases j <;> norm_num
  x0_sum := by simp
  able := fun j => Or.inl (by fin_cases j <;> norm_num [yearG])
  dc_nonneg := by norm_num
  dc_lt_one := by norm_num
  bc_pos := by norm_num
  quota := le_rfl
  weights_cont := fun j => continuous_apply j

/-- **Witness (PROVED).** Yearly numbers with chosen hours, votes by claims,
a budget cut with chance `1/4` a year and the levy that reacts. On trees of
every length there is a vote equilibrium in which the chain holds, the labour
market clears at every node, and no plan of consumption, hours and claims does
better. The household that is twice as efficient works twice as long. -/
theorem hours_votes_witness (T : ℕ) [Fintype (RHist (cutLaw (1 / 4)) T)]
    [DecidableEq (RHist (cutLaw (1 / 4)) T)] :
    ∃ (V : VTree (RHist (cutLaw (1 / 4)) T) (Fin 2) (Fin 1) (Fin 1)) (z : Plan _)
      (a : Fin 2 → RHist (cutLaw (1 / 4)) T → ℝ),
      V.toVData = hoursD yearG ![1, 0] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule ∧
      VoteEq V plain z a ∧
      (∀ n, FullChainAt (reachTree (cutLaw (1 / 4)) T) (fun n => nodeList n.1) id
        canonicalInstitutionalState (raiseRule 150 200) (cutLaw (1 / 4)) V z a n) ∧
      (∀ n, HoursAt yearG V z a n) ∧ HoursBest yearG V z a ∧
      ∀ n, 0 < hoursN yearG V z 0 n ∧ hoursN yearG V z 1 n = 2 * hoursN yearG V z 0 n := by
  obtain ⟨m0, M, c, -, -, -, -, h⟩ := hours_votes_chain yearG_base (u := 1 / 10000) (by norm_num) 1
  have hv := canonical_institutional_viability
  obtain ⟨z, a, e1, -, e3, e4, e5⟩ := h Disturbance id canonicalInstitutionalState (raiseRule 150 200)
    (cutLaw (1 / 4)) T hv (cutLaw_nonneg quarter0 quarter1) (cutLaw_sum _) (fun n => by
      have hl : (levyAt id canonicalInstitutionalState (raiseRule 150 200) (nodeList n.1) : ℝ)
          ≤ 200 := by
        exact_mod_cast raise_le _ _
      linarith) (raise_row hv fun h s hr _ => wit_le _ hr)
  refine ⟨_, z, a, rfl, e1, e3, e4, e5, fun n => ?_⟩
  have hw := (e4 n).market.2.2.2.1.1
  have hh : ∀ j, hoursN yearG (voteOn (reachTree (cutLaw (1 / 4)) T) (fun n => nodeList n.1) id
      canonicalInstitutionalState (raiseRule 150 200) (cutLaw (1 / 4))
      (hoursD yearG ![1, 0] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule) (1 / 10000)
      fun _ => c) z j n = wageN yearG (voteOn (reachTree (cutLaw (1 / 4)) T)
      (fun n => nodeList n.1) id canonicalInstitutionalState (raiseRule 150 200) (cutLaw (1 / 4))
      (hoursD yearG ![1, 0] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule) (1 / 10000)
      fun _ => c) z n * yearG.e j := fun j => by
    show (_ * yearG.e j / 1) ^ (1 : ℝ) = _
    rw [Real.rpow_one, div_one]; rfl
  rw [hh, hh]
  have e0 : yearG.e 0 = 1 := rfl
  have e1' : yearG.e 1 = 2 := rfl
  rw [e0, e1']
  refine ⟨by rw [mul_one]; exact hw, by ring⟩

end CompleteLoopVoteTreeHours

#print axioms CompleteLoopVoteTreeHours.hours_base
#print axioms CompleteLoopVoteTreeHours.hours_node
#print axioms CompleteLoopVoteTreeHours.hours_net_le
#print axioms CompleteLoopVoteTreeHours.hours_best
#print axioms CompleteLoopVoteTreeHours.hours_votes_chain
#print axioms CompleteLoopVoteTreeHours.yearG_base
#print axioms CompleteLoopVoteTreeHours.hours_votes_witness
