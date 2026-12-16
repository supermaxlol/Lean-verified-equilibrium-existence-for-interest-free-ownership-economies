/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ESCBookBudgetDynamics
import GovernanceFeedbackAndAmendment
import FundingPortfolioAndGoodsClosure
import OperatorSupplyAttainability
import EndogenousLabourAndHours
import ComputeFeasibleStateInvariant
import ComputeProjectViabilityPath
import ComputeEquilibriumViability
import StochasticComputeCapitalPolicy
import ComputeTransitionStability
import StationaryProductiveComputePath
import ManySaverInvariant
import ForwardVoting

/-!
# Invariant domain and truncation (Stage 1254)

Stage 1247 proved that Stage 1244's consistency hypothesis, quantified
over every feasible state, is unsatisfiable: the feasible set allows
`K = 0` and all-idle hours, which contradict the consistency clauses
themselves. This stage repairs that defect constructively. It defines
the domain on which Stages 1248–1253 generate the consistency
conditions — stock bounds, capacity adequacy at the derived labour
aggregate, the share simplex, cash and reserve floors on the dated
stocks of Stage 1252, governance inside the finite menu of Stage
1253, budget/book coherence — and proves the successor construction
preserves it, clause by clause, at the interval conditions Stages
1250–1252 supply. Truncation caps are then read off the domain bounds
with a degenerate price box at unit cost (Stage 1247 showed any wider
box makes the boundary signs unsatisfiable), and domain membership
is the terminal floor.

**Clause discipline.** Every clause of `InvariantStates` traces to a
clause-map row and carries a preservation argument in
`successor_preserves_domain`, with one flagged exception: capacity
adequacy at the successor. Replacement investment preserves the
compute-stock floor, but firm compute demand at the successor depends
on successor capital and labour, which no landed stage bounds by
current demand; adequacy of the successor is therefore a named
hypothesis of the preservation theorem, not a derived clause. The
return-equalisation regime is deliberately not a domain clause:
Stage 1251 `equalisation_not_persistent` shows an interior portfolio
allocation can leave the best-response set when returns move, so no
preservation proof exists for it; it is carried as a per-date regime
condition in Stage 1255 instead.

**Supplied:** the bounds and their relation to the parameters, the
governance menu, the initial state in the domain, successor adequacy,
and the per-date interval/solvency conditions of Stages 1251–1252.
**Derived:** preservation, the truncation, feasibility of domain
states, the terminal floor in viability-slack form.

* `domain_nonempty_witness`: an explicit parameter/state/menu/bounds
  instance lies in the domain — the domain is not vacuous somewhere.
  General-parameter nonemptiness is not claimed. Note the Stage 1186
  worked-example aggregates do not themselves satisfy adequacy
  (`Cstar` at those numbers exceeds the compute stock), which is why
  the witness is a separate instance.
* `successor_preserves_domain`: the successor of Stages 1237/1252/
  1253 maps the domain to itself at stated investment intervals
  (Stage 1251 fundable form), solvency conditions (Stage 1252) and
  menu successor (Stage 1253); shares stay on the simplex at either
  rule in the `StepWith` disjunction.
* `truncation_derived`: caps from bounds, degenerate price box at
  unit cost, domain states feasible, investment bounds from the
  fundable interval.
* `terminal_floor`: domain membership gives the capacity floor, the
  cash/reserve floors and non-negative viability slack (Stage 1246)
  at the derived budget identification, with the Stage 1156
  cumulative criterion carried in quantified form.
* `domain_not_attracting` (NEGATIVE): feasible stepping paths decay
  below any positive capacity floor (Stage 1238
  `feasible_not_viable` transported), and clearing paths need not
  converge (Stage 1185). The invariant domain is a restriction with
  a named basin question open, not global existence.
* `return_regime_not_in_domain` (NEGATIVE): Stage 1251's
  non-persistence exhibit, restated as the reason no return clause
  enters the domain.
* Regressions: stationary aggregates in the domain are the Stage
  1175 unique pair; the Stage 1190 invariant band is the compute
  bound pair in path form.

**Built on.** Stage 1237 (state, `StepWith`, `ParamsValid`), Stage
1238 (feasibility, governance ranges, `feasible_not_viable`), Stage
1247 (vacuity and degeneracy audits), Stage 1248 (derived labour),
Stage 1250 (adequacy as the slack-regime condition), Stage 1251
(fundable interval, equalisation boundary), Stage 1252 (dated
stocks, solvency preservation), Stage 1253 (menu successor), Stage
1156 (cumulative viability), Stage 1246 (viability slack), Stage
1190 (invariant band), Stage 1185 (clearing is not stability),
Stage 1175 (stationary uniqueness), many-saver simplex invariance.

**Status: PARTIAL.** Preservation is proved at named per-date
conditions and named successor adequacy; the domain is nonempty at
an explicit instance, not for arbitrary parameters; the basin of
attraction is open. Integrated in the integrated library, compiled in the library; CI compiles the integrated library. Manifest, lakefile and axiom-log entries follow CI
confirmation.

**Not claimed.** That every feasible state enters the domain; that
adequacy or return equalisation persists unaided; infinite-horizon
existence; any number about a real economy.
-/

noncomputable section

namespace InvariantDomainAndTruncation

open Finset
open scoped Topology
open DynamicComputeEquilibriumState

-- RELEASE-NOTES RESTATEMENT: the `[Fintype κ]` instance argument is
-- added to the section variables. `unitCost` sums over the input
-- index `κ`, and `feasible_not_viable` carries the same instance, so
-- `Adequate`, `InvariantStates`, `truncationOf` and the theorems
-- citing them gain that instance argument. No clause is weakened.
variable {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] [Nonempty I]

/-- Domain bounds: goods-capital and compute-capital intervals and
cash/reserve floors. Parameters with named inequalities relating
them to the economy, not magic numbers; the witness instance states
its bounds explicitly. -/
structure DomainBounds where
  Kmin : ℝ
  Kmax : ℝ
  Kcmin : ℝ
  Kcmax : ℝ
  cashMin : ℝ
  reserveMin : ℝ

#print axioms InvariantDomainAndTruncation.DomainBounds

/-- Aggregate labour of a state at its stored hours, mass-weighted:
the quantity Stage 1248 derives as a fixed point and Stage 1237's
`StepWith` aggregates. -/
def labourOf (par : ComputeEquilibriumParams I κ J)
    (s : ESCBookBudgetDynamics.EndogenousState I P J) : ℝ :=
  ∑ i, par.μ i * s.ℓ i

#print axioms InvariantDomainAndTruncation.labourOf

/-- Capacity adequacy in the slack identical-technology regime of
Stage 1250: firm compute demand at unit cost, at the state's capital
and derived labour aggregate, does not exceed the compute stock.
This is the condition Stage 1250 `slack_supply_attainable` consumes
and Stage 1247 showed fails at zero compute stock. -/
def Adequate (par : ComputeEquilibriumParams I κ J)
    (s : ESCBookBudgetDynamics.EndogenousState I P J) : Prop :=
  FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K (labourOf par s)
      (JointComputeFactorChoice.unitCost par.q par.a)
    ≤ s.Kc

#print axioms InvariantDomainAndTruncation.Adequate

/-- The invariant domain: stock bounds, capacity adequacy, share
simplex, dated cash/reserve floors with reserve inside cash,
non-negative escrow, governance inside the finite menu with Stage
1238 ranges, budget/book coherence, positive saving fractions.
Every clause is preserved in `successor_preserves_domain` except
adequacy, whose successor form is a named hypothesis there; the
return-equalisation regime is absent by design
(`return_regime_not_in_domain`). -/
def InvariantStates (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : DomainBounds) :
    Set (ESCBookBudgetDynamics.EndogenousState I P J) :=
  {s | b.Kmin ≤ s.K ∧ s.K ≤ b.Kmax ∧
    b.Kcmin ≤ s.Kc ∧ s.Kc ≤ b.Kcmax ∧
    Adequate par s ∧
    VotedOwnership.Simplex s.x ∧
    b.cashMin ≤ s.stocks.cash ∧
    b.reserveMin ≤ s.stocks.reserve ∧
    s.stocks.reserve ≤ s.stocks.cash ∧
    0 ≤ s.stocks.escrow ∧
    s.constitution ∈ menu.constitutions ∧
    s.access ∈ menu.accessRegimes ∧
    ComputeFeasibleStateInvariant.GovRanges s.constitution s.access ∧
    s.budget.receipts = RecognisedReceipts.receipts s.book ∧
    ∀ i, 0 < par.κ i}

#print axioms InvariantDomainAndTruncation.InvariantStates

/-- **The domain is not vacuous somewhere.** An explicit instance —
two household types, one input, one operator type, unit stocks,
adequacy `Cstar = 1 / 4 ≤ 1` at unit cost — lies in the domain at
stated bounds and a singleton menu. General-parameter nonemptiness
is not claimed, and the Stage 1186 aggregates are not used: adequacy
fails there, so they are not a domain witness without a larger
compute stock. -/
theorem domain_nonempty_witness :
    ∃ (par : ComputeEquilibriumParams Bool (Fin 1) (Fin 1))
      (menu : GovernanceFeedbackAndAmendment.GovernanceMenu Bool)
      (b : DomainBounds)
      (s : ESCBookBudgetDynamics.EndogenousState Bool Unit (Fin 1)),
      s ∈ InvariantStates par menu b ∧ s.K = 1 ∧ s.Kc = 1 := by
  refine ⟨⟨⟨fun _ => 1, fun _ => 1, fun _ => 0, fun _ => 1 / 2, false,
        1, 1 / 4, 1 / 2, 1 / 2, 1 / 2, 0, 1, fun _ => 1 / 2⟩,
        1 / 2, 1 / 2, 0, 0, 1 / 4, 2, 1, 1,
        fun _ => 1 / 2, fun _ => 1, fun _ => 1, 0⟩,
      ⟨{⟨0, 1 / 2, 2 / 3, 1, 0, 0, 0, 0⟩}, {⟨∅, ∅, 1 / 2, 0⟩},
        id, id, fun _ => 0, fun _ => 0, fun _ => 0⟩,
      ⟨1, 1, 1, 1, 0, 0⟩,
      ⟨⟨1, 1, fun _ => 1 / 2, fun _ => 1 / 2,
        ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
          fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
          0, 0⟩,
        ⟨0, 1 / 2, 2 / 3, 1, 0, 0, 0, 0⟩,
        ⟨∅, ∅, 1 / 2, 0⟩,
        ⟨(), (), 0, 0, fun _ => [], fun _ => DisputeFinality.init⟩⟩,
        ⟨0, 0, 0, 0, fun _ => 1, [], DisputeFinality.init⟩⟩,
      ⟨le_refl 1, le_refl 1, le_refl 1, le_refl 1, ?_,
        ⟨fun _ => by norm_num, by norm_num [Fintype.sum_bool]⟩,
        le_refl 0, le_refl 0, le_refl 0, le_refl 0,
        Finset.mem_singleton_self _, Finset.mem_singleton_self _,
        ⟨by norm_num, by norm_num, by norm_num, by norm_num,
          by norm_num, by norm_num, by norm_num, by norm_num,
          by norm_num, by norm_num⟩,
        ?_, fun _ => by norm_num⟩, rfl, rfl⟩
  · show FirmOptimalComputeDemand.Cstar 1 (1 / 4) (1 / 2) 1
        (∑ _b : Bool, (1 : ℝ) * (1 / 2))
        (JointComputeFactorChoice.unitCost (fun _ : Fin 1 => (1 : ℝ))
          (fun _ : Fin 1 => (1 : ℝ)))
      ≤ 1
    rw [Fintype.sum_bool]
    norm_num [FirmOptimalComputeDemand.Cstar,
      FirmOptimalComputeDemand.base,
      JointComputeFactorChoice.unitCost, Fin.sum_univ_one]
  · funext t
    simp [RecognisedReceipts.receipts, RecognisedReceipts.settledDone,
      RecognisedReceipts.settledOutage, EscPrimitives.triggered,
      RightsObligations.total]

#print axioms InvariantDomainAndTruncation.domain_nonempty_witness

omit [Fintype J] in
/-- **Successor preservation.** The joined successor — Stage 1237
`StepWith` on the projected state, Stage 1252 dated-stock update,
Stage 1253 menu successor for governance — maps the domain to
itself. Goods and compute stocks stay in bounds at the investment
intervals Stage 1251's fundable form supplies
(`invG ∈ [δ * Kmin, δ * Kmax]`,
`invC ∈ [outflow * Kcmin, outflow * Kcmax]`; the lower compute bound
is the replacement lower bound, so the floor is preserved, not
assumed). Shares stay on the simplex at either rule. Cash, reserve
and escrow clauses are Stage 1252 `solvency_preserved` plus the
floor conditions. Budget/book coherence persists because `StepWith`
fixes both path objects. The one flagged clause is successor
adequacy `hadequate'`: replacement preserves the stock floor, but
successor firm demand depends on successor capital and labour, and
no landed stage bounds it by current demand. -/
theorem successor_preserves_domain
    (par : ComputeEquilibriumParams I κ J) (V : ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : DomainBounds)
    (s s' : ESCBookBudgetDynamics.EndogenousState I P J)
    (hs : s ∈ InvariantStates par menu b)
    (sel : Selection)
    (hstep : StepWith par sel s.toDynamicState s'.toDynamicState)
    (hγi : 0 ≤ sel.γi)
    (hinvG : par.δ * b.Kmin ≤ sel.invG ∧ sel.invG ≤ par.δ * b.Kmax)
    (hinvC : outflowRate par * b.Kcmin ≤ sel.invC ∧
      sel.invC ≤ outflowRate par * b.Kcmax)
    (hadequate' : Adequate par s')
    (ψ : ℝ) (q : ESCBookBudgetDynamics.ClearingQuantities J)
    (hstocks : s'.stocks
      = ESCBookBudgetDynamics.stepStocks ψ q s.stocks)
    (hearmark : q.reserveIn - q.reserveDraw
      ≤ ESCBookBudgetDynamics.netOf
        (ESCBookBudgetDynamics.budgetLinesOf ψ q))
    (hdraw : q.reserveDraw ≤ s.stocks.reserve + q.reserveIn)
    (hcap : -(s.stocks.cash - s.stocks.reserve)
      ≤ ESCBookBudgetDynamics.netOf
        (ESCBookBudgetDynamics.budgetLinesOf ψ q))
    (hescout : q.escrowOut ≤ s.stocks.escrow + q.escrowIn)
    (hcashfloor : b.cashMin ≤ s.stocks.cash
      + ESCBookBudgetDynamics.netOf
        (ESCBookBudgetDynamics.budgetLinesOf ψ q))
    (hresfloor : b.reserveMin
      ≤ s.stocks.reserve + q.reserveIn - q.reserveDraw)
    (hgov : s'.constitution
        = (GovernanceFeedbackAndAmendment.ruleSuccessor menu s.x
            s.constitution s.access).1 ∧
      s'.access
        = (GovernanceFeedbackAndAmendment.ruleSuccessor menu s.x
            s.constitution s.access).2)
    (hresMin0 : 0 ≤ b.reserveMin)
    (hranges : ∀ c' ∈ menu.constitutions,
      ∀ r' ∈ menu.accessRegimes,
        ComputeFeasibleStateInvariant.GovRanges c' r') :
    s' ∈ InvariantStates par menu b := by
  obtain ⟨hKmin, hKmax, hKcmin, hKcmax, -, hsimplex, hcash, hres,
    hresle, hesc, hconst, hacc, -, hcoh, hκ⟩ := hs
  obtain ⟨-, hK', hKc', hx', hrule, hbudget, hbook, -, -⟩ := hstep
  have hδ0 : 0 < par.δ := V.toValid.hδ
  have hδ1 : par.δ < 1 := V.toValid.hδ1
  have hout0 : 0 < outflowRate par := V.hδc_pos
  have hout1 : outflowRate par < 1 := V.hδc_lt
  have hlam0 : 0 ≤ sel.lamUsed := by
    rcases hrule with h | h
    · rw [h]; exact V.toValid.hl0
    · rw [h]
      exact VotedOwnership.votedRule_nonneg par.lo s.x s.x V.hlo0
  have hlam1 : sel.lamUsed ≤ 1 := by
    rcases hrule with h | h
    · rw [h]; exact V.toValid.hl1
    · rw [h]
      exact ForwardVoting.votedRule_le_one par.lo s.x s.x V.hlo1
  have hsimplex' : VotedOwnership.Simplex s'.x := by
    rw [hx']
    exact ManySaverInvariant.step_simplex sel.γi sel.lamUsed par.κ s.x
      hγi hlam0 hlam1 hκ hsimplex
  have hsolv := ESCBookBudgetDynamics.solvency_preserved ψ q s.stocks
    (le_trans hresMin0 hres)
    hresle hearmark hdraw hcap hesc hescout
  obtain ⟨-, hresle', -, hesc', -⟩ := hsolv
  have hmenu := GovernanceFeedbackAndAmendment.menu_successor_valid
    menu s.x s.constitution s.access hconst hacc hranges
  refine ⟨?_, ?_, ?_, ?_, hadequate', hsimplex', ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, hκ⟩
  · rw [hK']; nlinarith [hinvG.1, hKmin, hδ1.le]
  · rw [hK']; nlinarith [hinvG.2, hKmax, hδ1.le]
  · rw [hKc']; nlinarith [hinvC.1, hKcmin, hout1.le]
  · rw [hKc']; nlinarith [hinvC.2, hKcmax, hout1.le]
  · rw [hstocks]
    show b.cashMin ≤ (ESCBookBudgetDynamics.stepStocks ψ q
      s.stocks).cash
    simp only [ESCBookBudgetDynamics.stepStocks]
    exact hcashfloor
  · rw [hstocks]
    show b.reserveMin ≤ (ESCBookBudgetDynamics.stepStocks ψ q
      s.stocks).reserve
    simp only [ESCBookBudgetDynamics.stepStocks]
    linarith [hresfloor]
  · rw [hstocks]; exact hresle'
  · rw [hstocks]; exact hesc'
  · rw [hgov.1]; exact hmenu.1
  · rw [hgov.2]; exact hmenu.2.1
  · rw [hgov.1, hgov.2]; exact hmenu.2.2.1
  · rw [hbudget, hbook]; exact hcoh

#print axioms InvariantDomainAndTruncation.successor_preserves_domain

/-- Truncation read off the domain bounds, with the price box
degenerate at unit cost: Stage 1247 `boundary_signs_degenerate`
showed the boundary signs force `pmin = pmax`, and Stage 1250
identifies the surviving price as unit cost in the slack regime. -/
def truncationOf (par : ComputeEquilibriumParams I κ J)
    (b : DomainBounds) : ComputeFeasibleStateInvariant.Truncation where
  Kmax := b.Kmax
  Kcmax := b.Kcmax
  pmin := JointComputeFactorChoice.unitCost par.q par.a
  pmax := JointComputeFactorChoice.unitCost par.q par.a

#print axioms InvariantDomainAndTruncation.truncationOf

omit [Fintype J] [Nonempty I] in
/-- **Truncation derived.** Domain states are Stage 1238 feasible
at the derived truncation (given the budget solvency path clause,
which the dated-stock floors give date by date in the joined
construction but which is stated here in its landed path form), the
price box is the singleton at unit cost, and the investment bounds
`alloc ≤ δ * Kmax`, `invC ≤ outflow * Kcmax` with the replacement
lower bound are exactly Stage 1251's fundable interval at the domain
caps. -/
theorem truncation_derived
    (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : DomainBounds)
    (s : ESCBookBudgetDynamics.EndogenousState I P J)
    (hs : s ∈ InvariantStates par menu b)
    (hKmin0 : 0 ≤ b.Kmin) (hKcmin0 : 0 ≤ b.Kcmin)
    (hsolvpath : ∀ t, 0 ≤ s.budget.cash0
      + ∑ u ∈ Finset.range t, s.budget.net u) :
    s.toDynamicState
        ∈ ComputeFeasibleStateInvariant.FeasibleStates par
          (truncationOf par b) ∧
    ComputeFeasibleStateInvariant.PriceBox (truncationOf par b)
      = {JointComputeFactorChoice.unitCost par.q par.a} ∧
    ∀ (funds : ℝ), 0 < par.ph →
      ((∃ alloc : ℝ, 0 ≤ alloc ∧ alloc ≤ funds ∧
          alloc ≤ par.δ * b.Kmax ∧
          funds - alloc ≤ par.ph * outflowRate par * b.Kcmax ∧
          outflowRate par * s.Kc
            ≤ FundingPortfolioAndGoodsClosure.invCOf par.ph funds alloc)
        ↔ max 0 (funds - par.ph * outflowRate par * b.Kcmax)
            ≤ min (par.δ * b.Kmax)
              (funds - par.ph * outflowRate par * s.Kc) ∧
          max 0 (funds - par.ph * outflowRate par * b.Kcmax)
            ≤ funds) := by
  obtain ⟨hKmin, hKmax, hKcmin, hKcmax, -, hsimplex, -, -, -, -,
    -, -, hgov, hcoh, hκ⟩ := hs
  refine ⟨⟨hsimplex, le_trans hKmin0 hKmin, hKmax,
      le_trans hKcmin0 hKcmin, hKcmax, hcoh, hsolvpath, hgov, hκ⟩,
    ?_, fun funds hph =>
      FundingPortfolioAndGoodsClosure.fundable_interval par.ph
        (outflowRate par) par.δ funds b.Kmax b.Kcmax s.Kc hph⟩
  ext p
  simp [ComputeFeasibleStateInvariant.PriceBox, truncationOf]

#print axioms InvariantDomainAndTruncation.truncation_derived

omit [Fintype J] [Nonempty I] in
/-- **Terminal floor.** Domain membership is the terminal condition
in earned form: capacity at or above the floor, cash and reserve at
or above their floors with reserve inside cash, and non-negative
Stage 1246 viability slack at any date where the budget path is
identified with the dated stocks (the Stage 1252 `budgetOf`
identification). The Stage 1156 cumulative criterion is carried in
quantified form for the path construction of Stage 1256. No value
function or transversality condition is claimed. -/
theorem terminal_floor
    (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : DomainBounds)
    (s : ESCBookBudgetDynamics.EndogenousState I P J)
    (hs : s ∈ InvariantStates par menu b)
    (hcashMin0 : 0 ≤ b.cashMin) (t : ℕ)
    (hcash : s.budget.cash0
        + ∑ u ∈ Finset.range t, s.budget.net u = s.stocks.cash)
    (hres : s.budget.reserve t = s.stocks.reserve) :
    b.Kcmin ≤ s.Kc ∧ b.cashMin ≤ s.stocks.cash ∧
    b.reserveMin ≤ s.stocks.reserve ∧
    s.stocks.reserve ≤ s.stocks.cash ∧
    0 ≤ ComputeEquilibriumViability.viabilitySlack s.budget t ∧
    ∀ (Kc I δw δr δo : ℕ → ℝ)
      (bb : ComputeFirmBudgetPath.Budget) (Clearing : ℕ → Prop)
      (B : ℝ) (T : ℕ),
      (∀ u, Kc (u + 1) = (1 - (δw u + δr u + δo u)) * Kc u + I u) →
      (ComputeProjectViabilityPath.Viable bb Kc I δw δr δo Clearing
          B T ↔
        (∀ u < T, Clearing u) ∧
        (∀ u ≤ T, ∑ v ∈ Finset.range u,
            ComputeReplacementPolicy.shortfall Kc I δw δr δo v
          ≤ Kc 0 - B) ∧
        (∀ u ≤ T, 0 ≤ bb.cash0 + ∑ v ∈ Finset.range u, bb.net v) ∧
        ∀ u ≤ T, bb.reserve u ≤ bb.cash u) := by
  obtain ⟨-, -, hKcmin, -, -, -, hcashfloor, hresfloor, hresle,
    -, -, -, -, -, -⟩ := hs
  refine ⟨hKcmin, hcashfloor, hresfloor, hresle, ?_,
    fun Kc I δw δr δo bb Clearing B T hKc =>
      ComputeProjectViabilityPath.viable_iff_cumulative hKc T⟩
  unfold ComputeEquilibriumViability.viabilitySlack
  rw [hcash, hres]
  exact le_min (le_trans hcashMin0 hcashfloor)
    (by linarith [hresle])

#print axioms InvariantDomainAndTruncation.terminal_floor

omit [DecidableEq I] [Fintype κ] [Fintype J] [Nonempty I] in
/-- **The domain is not attracting (NEGATIVE).** Feasible stepping
paths decay below any positive capacity floor — Stage 1238
`feasible_not_viable` transported to the domain's capacity clause —
and clearing paths at the boundary gain are exact two-cycles that
do not converge (Stage 1185). The invariant domain is a restriction
with a named basin question open; existence on it is not global
existence, and feasibility is not viability. -/
theorem domain_not_attracting
    (par : ComputeEquilibriumParams I κ J) (V : ParamsValid par)
    (tr : ComputeFeasibleStateInvariant.Truncation)
    (s0 : DynamicState I P)
    (hs0 : s0 ∈ ComputeFeasibleStateInvariant.FeasibleStates par tr)
    (hx : ConstrainedShares.saveStep par.κ s0.x = s0.x)
    (hKc0 : 0 < s0.Kc) (b : DomainBounds) (hfloor : 0 < b.Kcmin) :
    (∃ σ : ℕ → DynamicState I P, σ 0 = s0 ∧
      (∀ t, σ t
        ∈ ComputeFeasibleStateInvariant.FeasibleStates par tr) ∧
      (∀ t, Step par (σ t) (σ (t + 1))) ∧
      ∃ T, (σ T).Kc < b.Kcmin) ∧
    ∀ {δc Kcstar Kc0 _M : ℝ}, Kc0 ≠ Kcstar →
      ¬ Filter.Tendsto
        (fun t => ComputeCapacityCycles.cycleK δc (2 - δc) Kcstar
          Kc0 t)
        Filter.atTop (𝓝 Kcstar) := by
  classical
  obtain ⟨σ, hσ0, hσfeas, hσstep, hdecay, -⟩ :=
    ComputeFeasibleStateInvariant.feasible_not_viable par V tr s0 hs0
      hx hKc0
  obtain ⟨T, hT⟩ := hdecay b.Kcmin hfloor
  exact ⟨⟨σ, hσ0, hσfeas, hσstep, T, hT⟩,
    fun {δc Kcstar Kc0 M} hd => (ComputeTransitionStability.clearing_not_stability
      (M := M) hd).2⟩

#print axioms InvariantDomainAndTruncation.domain_not_attracting

/-- **No return clause in the domain (NEGATIVE).** An interior
portfolio allocation that is a best response at equal returns leaves
the best-response set when either return moves (Stage 1251
`equalisation_not_persistent`). Return equalisation therefore has
no preservation proof and does not enter `InvariantStates`; Stage
1255 carries it as a per-date regime condition with corner tracking.
The same discipline is why successor adequacy is a named hypothesis
of `successor_preserves_domain` rather than a derived clause. -/
theorem return_regime_not_in_domain :
    (1 : ℝ) ∈ HouseholdBestResponseCorrespondence.portfolioBR 1 1 2 ∧
    (1 : ℝ) ∉ HouseholdBestResponseCorrespondence.portfolioBR 2 1 2 ∧
    (1 : ℝ) ∉ HouseholdBestResponseCorrespondence.portfolioBR 1 2 2 :=
  FundingPortfolioAndGoodsClosure.equalisation_not_persistent

#print axioms InvariantDomainAndTruncation.return_regime_not_in_domain

/-- **Regressions.** Stationary aggregates meeting the domain bounds
are the Stage 1175 unique pair, so a stationary state in the domain
has its stocks pinned by parameters; and the Stage 1190 invariant
band is the compute bound pair in path form, with band endpoints as
`Kcmin`/`Kcmax` candidates. -/
theorem domain_regressions :
    (∀ (A α β γ uc K C : ℝ), 0 < A → 0 < α → 0 < β → 0 < γ →
        γ < 1 → α + γ < 1 → 0 < uc → 0 < K → 0 < C →
        uc * C = γ * ComputeAugmentedProduction.Y A α γ K 1 C →
        K = α * β * (1 - γ)
          * ComputeAugmentedProduction.Y A α γ K 1 C →
        K = StationaryProductiveComputePath.KsC A α β γ uc ∧
        C = StationaryProductiveComputePath.Cs A α β γ uc) ∧
    ∀ {S : Type*} [Fintype S] (tech : ComputeTechnologyMarkovShocks.TechShock S)
      (π : StochasticComputeCapitalPolicy.Policy S) (h : ℕ → S)
      (Kc0 Ilo Ihi δlo δhi : ℝ),
      0 < δlo → δlo ≤ δhi → δhi < 1 →
      (∀ s, δlo ≤ ComputeTechnologyMarkovShocks.δcS tech s ∧
        ComputeTechnologyMarkovShocks.δcS tech s ≤ δhi) →
      0 ≤ Ilo → Ilo ≤ Ihi →
      (∀ s Kc, Ilo ≤ π s Kc ∧ π s Kc ≤ Ihi) →
      Ilo / δhi ≤ Kc0 → Kc0 ≤ Ihi / δlo →
      ∀ t, Ilo / δhi
          ≤ StochasticComputeCapitalPolicy.pathKc tech π h Kc0 t ∧
        StochasticComputeCapitalPolicy.pathKc tech π h Kc0 t
          ≤ Ihi / δlo := by
  refine ⟨fun A α β γ uc K C hA hα hβ hγ hγ1 hαγ huc hK hC hbill
      hKeq =>
    StationaryProductiveComputePath.stationary_unique A α β γ uc K C
      hA hα hβ hγ hγ1 hαγ huc hK hC hbill hKeq, ?_⟩
  intro S instS tech π h Kc0 Ilo Ihi δlo δhi hδlo hδle hδhi hδ hIlo
    hIhi hI hK0lo hK0hi t
  exact ⟨(StochasticComputeCapitalPolicy.band_invariant_compute tech π
    h Kc0 Ilo Ihi δlo δhi hδlo hδle hδhi hδ hIlo hIhi hI
    ⟨hK0lo, hK0hi⟩ t).1,
    (StochasticComputeCapitalPolicy.band_invariant_compute tech π h
      Kc0 Ilo Ihi δlo δhi hδlo hδle hδhi hδ hIlo hIhi hI
      ⟨hK0lo, hK0hi⟩ t).2.1⟩

#print axioms InvariantDomainAndTruncation.domain_regressions

/-- Successor witness parameters. One household type. One input.
One operator type. Unit cost is one. -/
def successorWitnessParams :
    ComputeEquilibriumParams (Fin 1) (Fin 1) (Fin 1) :=
  ⟨⟨fun _ => 1, fun _ => 2, fun _ => 0, fun _ => 1 / 2, 0, 8,
      1 / 4, 1 / 2, 1 / 2, 0, 0, 1, fun _ => 1⟩,
    1 / 4, 1 / 2, 0, 0, 1 / 4, 2, 1, 1, fun _ => 1 / 2,
    fun _ => 1, fun _ => 1, 0⟩

#print axioms InvariantDomainAndTruncation.successorWitnessParams

/-- Successor witness menu. Singleton constitution and access
regime. Identity agendas. Zero payoff channels. -/
def successorWitnessMenu :
    GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1) :=
  ⟨{⟨0, 1 / 2, 2 / 3, 1, 0, 0, 0, 0⟩}, {⟨∅, ∅, 1 / 2, 0⟩},
    id, id, fun _ => 0, fun _ => 0, fun _ => 0⟩

#print axioms InvariantDomainAndTruncation.successorWitnessMenu

/-- Successor witness bounds. -/
def successorWitnessBounds : DomainBounds :=
  ⟨1, 4, 1, 2, 0, 0⟩

#print axioms InvariantDomainAndTruncation.successorWitnessBounds

/-- Successor witness state. Unit stocks. Full ownership.
Hours are one quarter. Budget, book and dated stocks are zero
apart from the serviceable slice. -/
def successorWitnessState :
    ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit (Fin 1) :=
  ⟨⟨1, 1, fun _ => 1, fun _ => 1 / 4,
      ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
        fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
        0, 0⟩,
      ⟨0, 1 / 2, 2 / 3, 1, 0, 0, 0, 0⟩,
      ⟨∅, ∅, 1 / 2, 0⟩,
      ⟨(), (), 0, 0, fun _ => [], fun _ => DisputeFinality.init⟩⟩,
    ⟨0, 0, 0, 0, fun _ => 1, [], DisputeFinality.init⟩⟩

#print axioms InvariantDomainAndTruncation.successorWitnessState

/-- Successor witness selection. Labour is one quarter.
Investment replaces depreciation and outflow. -/
def successorWitnessSelection : Selection :=
  ⟨1 / 4, 1 / 2, 1 / 2, 0, 0⟩

#print axioms InvariantDomainAndTruncation.successorWitnessSelection

/-- Successor witness clearing quantities. All bills are zero.
The serviceable slice is one. -/
def successorWitnessQuantities :
    ESCBookBudgetDynamics.ClearingQuantities (Fin 1) :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    fun _ => 1, [], DisputeFinality.init⟩

#print axioms InvariantDomainAndTruncation.successorWitnessQuantities

/-- Cash floor bounds. The cash floor is six. -/
def cashFloorBounds : DomainBounds :=
  ⟨1, 4, 1, 2, 6, 0⟩

#print axioms InvariantDomainAndTruncation.cashFloorBounds

/-- Cash floor state. Cash is ten. Reserve is five. -/
def cashFloorState :
    ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit (Fin 1) :=
  ⟨successorWitnessState.toDynamicState,
    ⟨10, 5, 0, 0, fun _ => 1, [], DisputeFinality.init⟩⟩

#print axioms InvariantDomainAndTruncation.cashFloorState

/-- Cash floor quantities. Distributions are five.
The reserve draw is five. Other bills are zero. -/
def cashFloorQuantities :
    ESCBookBudgetDynamics.ClearingQuantities (Fin 1) :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 5, 0, 0, 0,
    fun _ => 1, [], DisputeFinality.init⟩

#print axioms InvariantDomainAndTruncation.cashFloorQuantities

/-- Successor witness parameters are valid. -/
theorem successorWitness_valid :
    ParamsValid successorWitnessParams :=
  ⟨⟨fun _ => by norm_num [successorWitnessParams],
      fun _ => by norm_num [successorWitnessParams],
      fun _ => by norm_num [successorWitnessParams],
      fun _ => by norm_num [successorWitnessParams],
      by norm_num [successorWitnessParams],
      by norm_num [successorWitnessParams],
      by norm_num [successorWitnessParams],
      by norm_num [successorWitnessParams],
      by norm_num [successorWitnessParams],
      by norm_num [successorWitnessParams],
      by norm_num [successorWitnessParams],
      by norm_num [successorWitnessParams],
      by norm_num [successorWitnessParams],
      by norm_num [successorWitnessParams],
      by norm_num [successorWitnessParams],
      by norm_num [successorWitnessParams],
      by norm_num [successorWitnessParams],
      by norm_num [successorWitnessParams],
      ⟨fun _ => by norm_num [successorWitnessParams],
        by simp [successorWitnessParams]⟩⟩,
    by norm_num [successorWitnessParams],
    by norm_num [successorWitnessParams],
    by norm_num [successorWitnessParams],
    by norm_num [successorWitnessParams],
    by norm_num [successorWitnessParams],
    by norm_num [successorWitnessParams],
    by unfold outflowRate; norm_num [successorWitnessParams],
    by unfold outflowRate; norm_num [successorWitnessParams],
    by norm_num [successorWitnessParams],
    by norm_num [successorWitnessParams],
    by norm_num [successorWitnessParams],
    by norm_num [successorWitnessParams],
    by norm_num [successorWitnessParams],
    fun _ => by norm_num [successorWitnessParams],
    fun _ => by norm_num [successorWitnessParams],
    fun _ => by norm_num [successorWitnessParams],
    fun _ => by norm_num [successorWitnessParams],
    by norm_num [successorWitnessParams],
    by norm_num [successorWitnessParams]⟩

#print axioms InvariantDomainAndTruncation.successorWitness_valid

/-- Successor witness state is adequate. Firm demand is one.
Compute stock is one. -/
theorem successorWitness_adequate :
    Adequate successorWitnessParams successorWitnessState := by
  have hpow : ((1 / 4 : ℝ)) ^ (1 / 2 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = ((1 / 2 : ℝ)) ^ 2 by norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
  have hucost : JointComputeFactorChoice.unitCost
      successorWitnessParams.q successorWitnessParams.a = 1 := by
    unfold JointComputeFactorChoice.unitCost
    simp [successorWitnessParams]
  have hlabour : labourOf successorWitnessParams
      successorWitnessState = 1 / 4 := by
    unfold labourOf
    simp [successorWitnessParams, successorWitnessState]
  unfold Adequate
  rw [hlabour, hucost]
  show FirmOptimalComputeDemand.Cstar 8 (1 / 4) (1 / 4) 1 (1 / 4) 1
    ≤ 1
  unfold FirmOptimalComputeDemand.Cstar
    FirmOptimalComputeDemand.base
  show ((1 / 4 : ℝ) * (8 * (1 : ℝ) ^ (1 / 4 : ℝ)
      * (1 / 4 : ℝ) ^ (1 - 1 / 4 - 1 / 4)) / 1)
    ^ (1 / (1 - 1 / 4 : ℝ)) ≤ 1
  rw [show (1 : ℝ) - 1 / 4 - 1 / 4 = 1 / 2 by norm_num, hpow]
  norm_num

#print axioms InvariantDomainAndTruncation.successorWitness_adequate

/-- Successor witness state lies in the domain. -/
theorem successorWitness_mem :
    successorWitnessState ∈ InvariantStates successorWitnessParams
      successorWitnessMenu successorWitnessBounds := by
  refine ⟨by norm_num [successorWitnessBounds, successorWitnessState],
    by norm_num [successorWitnessBounds, successorWitnessState],
    by norm_num [successorWitnessBounds, successorWitnessState],
    by norm_num [successorWitnessBounds, successorWitnessState],
    successorWitness_adequate,
    ⟨fun _ => by norm_num [successorWitnessState],
      by simp [successorWitnessState]⟩,
    by norm_num [successorWitnessBounds, successorWitnessState],
    by norm_num [successorWitnessBounds, successorWitnessState],
    by norm_num [successorWitnessState],
    by norm_num [successorWitnessState],
    Finset.mem_singleton_self _, Finset.mem_singleton_self _,
    ⟨by norm_num [successorWitnessState],
      by norm_num [successorWitnessState],
      by norm_num [successorWitnessState],
      by norm_num [successorWitnessState],
      by norm_num [successorWitnessState],
      by norm_num [successorWitnessState],
      by norm_num [successorWitnessState],
      by norm_num [successorWitnessState],
      by norm_num [successorWitnessState],
      by norm_num [successorWitnessState]⟩,
    ?_, fun _ => by norm_num [successorWitnessParams]⟩
  funext t
  simp [successorWitnessState, RecognisedReceipts.receipts,
    RecognisedReceipts.settledDone, RecognisedReceipts.settledOutage,
    EscPrimitives.triggered, RightsObligations.total]

#print axioms InvariantDomainAndTruncation.successorWitness_mem

/-- Cash floor state lies in its domain. Cash is ten.
The cash floor is six. Reserve is five. -/
theorem cashFloor_mem :
    cashFloorState ∈ InvariantStates successorWitnessParams
      successorWitnessMenu cashFloorBounds := by
  refine ⟨by norm_num [cashFloorBounds, cashFloorState,
      successorWitnessState],
    by norm_num [cashFloorBounds, cashFloorState,
      successorWitnessState],
    by norm_num [cashFloorBounds, cashFloorState,
      successorWitnessState],
    by norm_num [cashFloorBounds, cashFloorState,
      successorWitnessState],
    successorWitness_adequate,
    ⟨fun _ => by norm_num [cashFloorState, successorWitnessState],
      by simp [cashFloorState, successorWitnessState]⟩,
    by norm_num [cashFloorBounds, cashFloorState],
    by norm_num [cashFloorBounds, cashFloorState],
    by norm_num [cashFloorState],
    by norm_num [cashFloorState],
    Finset.mem_singleton_self _, Finset.mem_singleton_self _,
    ⟨by norm_num [cashFloorState, successorWitnessState],
      by norm_num [cashFloorState, successorWitnessState],
      by norm_num [cashFloorState, successorWitnessState],
      by norm_num [cashFloorState, successorWitnessState],
      by norm_num [cashFloorState, successorWitnessState],
      by norm_num [cashFloorState, successorWitnessState],
      by norm_num [cashFloorState, successorWitnessState],
      by norm_num [cashFloorState, successorWitnessState],
      by norm_num [cashFloorState, successorWitnessState],
      by norm_num [cashFloorState, successorWitnessState]⟩,
    ?_, fun _ => by norm_num [successorWitnessParams]⟩
  funext t
  simp [cashFloorState, successorWitnessState,
    RecognisedReceipts.receipts, RecognisedReceipts.settledDone,
    RecognisedReceipts.settledOutage, EscPrimitives.triggered,
    RightsObligations.total]

#print axioms InvariantDomainAndTruncation.cashFloor_mem

/-- **Successor preservation witness.** Every hypothesis of
`successor_preserves_domain` holds at the explicit instance.
The successor stocks are the dated-stock update. The headline
gives domain membership at the successor. -/
theorem successor_preserves_domain_witness :
    ∃ (par : ComputeEquilibriumParams (Fin 1) (Fin 1) (Fin 1))
      (_V : ParamsValid par)
      (menu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1))
      (b : DomainBounds)
      (s s' : ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit
        (Fin 1))
      (sel : Selection) (ψ : ℝ)
      (q : ESCBookBudgetDynamics.ClearingQuantities (Fin 1)),
      s ∈ InvariantStates par menu b ∧
      StepWith par sel s.toDynamicState s'.toDynamicState ∧
      0 ≤ sel.γi ∧
      (par.δ * b.Kmin ≤ sel.invG ∧ sel.invG ≤ par.δ * b.Kmax) ∧
      (outflowRate par * b.Kcmin ≤ sel.invC ∧
        sel.invC ≤ outflowRate par * b.Kcmax) ∧
      Adequate par s' ∧
      s'.stocks = ESCBookBudgetDynamics.stepStocks ψ q s.stocks ∧
      q.reserveIn - q.reserveDraw
        ≤ ESCBookBudgetDynamics.netOf
          (ESCBookBudgetDynamics.budgetLinesOf ψ q) ∧
      q.reserveDraw ≤ s.stocks.reserve + q.reserveIn ∧
      -(s.stocks.cash - s.stocks.reserve)
        ≤ ESCBookBudgetDynamics.netOf
          (ESCBookBudgetDynamics.budgetLinesOf ψ q) ∧
      q.escrowOut ≤ s.stocks.escrow + q.escrowIn ∧
      b.cashMin ≤ s.stocks.cash
        + ESCBookBudgetDynamics.netOf
          (ESCBookBudgetDynamics.budgetLinesOf ψ q) ∧
      b.reserveMin ≤ s.stocks.reserve + q.reserveIn
        - q.reserveDraw ∧
      (s'.constitution
          = (GovernanceFeedbackAndAmendment.ruleSuccessor menu s.x
              s.constitution s.access).1 ∧
        s'.access
          = (GovernanceFeedbackAndAmendment.ruleSuccessor menu s.x
              s.constitution s.access).2) ∧
      0 ≤ b.reserveMin ∧
      (∀ c' ∈ menu.constitutions, ∀ r' ∈ menu.accessRegimes,
        ComputeFeasibleStateInvariant.GovRanges c' r') ∧
      s' ∈ InvariantStates par menu b := by
  have hstep : StepWith successorWitnessParams
      successorWitnessSelection successorWitnessState.toDynamicState
      successorWitnessState.toDynamicState := by
    refine ⟨by simp [successorWitnessParams, successorWitnessState,
        successorWitnessSelection],
      by norm_num [successorWitnessParams, successorWitnessState,
        successorWitnessSelection],
      by norm_num [outflowRate, successorWitnessParams,
        successorWitnessState, successorWitnessSelection],
      ?_, Or.inl rfl, rfl, rfl, Or.inl rfl, Or.inl rfl⟩
    funext i
    fin_cases i
    simp [ConstrainedShares.stepK, ConstrainedShares.saveStep,
      VotedOwnership.issue, successorWitnessParams,
      successorWitnessState, successorWitnessSelection]
  have hranges : ∀ c' ∈ successorWitnessMenu.constitutions,
      ∀ r' ∈ successorWitnessMenu.accessRegimes,
        ComputeFeasibleStateInvariant.GovRanges c' r' := by
    intro c' hc' r' hr'
    unfold successorWitnessMenu at hc' hr'
    rw [Finset.mem_singleton] at hc' hr'
    subst hc'
    subst hr'
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num⟩
  have hgov : successorWitnessState.constitution
        = (GovernanceFeedbackAndAmendment.ruleSuccessor
            successorWitnessMenu successorWitnessState.x
            successorWitnessState.constitution
            successorWitnessState.access).1 ∧
      successorWitnessState.access
        = (GovernanceFeedbackAndAmendment.ruleSuccessor
            successorWitnessMenu successorWitnessState.x
            successorWitnessState.constitution
            successorWitnessState.access).2 := by
    unfold GovernanceFeedbackAndAmendment.ruleSuccessor
      successorWitnessMenu
    split_ifs <;> exact ⟨rfl, rfl⟩
  refine ⟨successorWitnessParams, successorWitness_valid,
    successorWitnessMenu, successorWitnessBounds,
    successorWitnessState,
    ⟨successorWitnessState.toDynamicState,
      ESCBookBudgetDynamics.stepStocks 0 successorWitnessQuantities
        successorWitnessState.stocks⟩,
    successorWitnessSelection, 0, successorWitnessQuantities,
    successorWitness_mem, hstep, by norm_num [successorWitnessSelection],
    ⟨by norm_num [successorWitnessParams, successorWitnessBounds,
        successorWitnessSelection],
      by norm_num [successorWitnessParams, successorWitnessBounds,
        successorWitnessSelection]⟩,
    ⟨by norm_num [outflowRate, successorWitnessParams,
        successorWitnessBounds, successorWitnessSelection],
      by norm_num [outflowRate, successorWitnessParams,
        successorWitnessBounds, successorWitnessSelection]⟩,
    successorWitness_adequate, rfl,
    by norm_num [successorWitnessQuantities,
      ESCBookBudgetDynamics.netOf,
      ESCBookBudgetDynamics.budgetLinesOf],
    by norm_num [successorWitnessQuantities, successorWitnessState],
    by norm_num [successorWitnessQuantities, successorWitnessState,
      ESCBookBudgetDynamics.netOf,
      ESCBookBudgetDynamics.budgetLinesOf],
    by norm_num [successorWitnessQuantities, successorWitnessState],
    by norm_num [successorWitnessBounds, successorWitnessState,
      successorWitnessQuantities, ESCBookBudgetDynamics.netOf,
      ESCBookBudgetDynamics.budgetLinesOf],
    by norm_num [successorWitnessBounds, successorWitnessState,
      successorWitnessQuantities],
    hgov, by norm_num [successorWitnessBounds], hranges, ?_⟩
  exact successor_preserves_domain successorWitnessParams
    successorWitness_valid successorWitnessMenu
    successorWitnessBounds successorWitnessState
    ⟨successorWitnessState.toDynamicState,
      ESCBookBudgetDynamics.stepStocks 0 successorWitnessQuantities
        successorWitnessState.stocks⟩
    successorWitness_mem successorWitnessSelection hstep
    (by norm_num [successorWitnessSelection])
    ⟨by norm_num [successorWitnessParams, successorWitnessBounds,
        successorWitnessSelection],
      by norm_num [successorWitnessParams, successorWitnessBounds,
        successorWitnessSelection]⟩
    ⟨by norm_num [outflowRate, successorWitnessParams,
        successorWitnessBounds, successorWitnessSelection],
      by norm_num [outflowRate, successorWitnessParams,
        successorWitnessBounds, successorWitnessSelection]⟩
    successorWitness_adequate 0 successorWitnessQuantities rfl
    (by norm_num [successorWitnessQuantities,
      ESCBookBudgetDynamics.netOf,
      ESCBookBudgetDynamics.budgetLinesOf])
    (by norm_num [successorWitnessQuantities, successorWitnessState])
    (by norm_num [successorWitnessQuantities, successorWitnessState,
      ESCBookBudgetDynamics.netOf,
      ESCBookBudgetDynamics.budgetLinesOf])
    (by norm_num [successorWitnessQuantities, successorWitnessState])
    (by norm_num [successorWitnessBounds, successorWitnessState,
      successorWitnessQuantities, ESCBookBudgetDynamics.netOf,
      ESCBookBudgetDynamics.budgetLinesOf])
    (by norm_num [successorWitnessBounds, successorWitnessState,
      successorWitnessQuantities])
    hgov (by norm_num [successorWitnessBounds]) hranges

#print axioms InvariantDomainAndTruncation.successor_preserves_domain_witness

/-- **NEGATIVE: the cash floor cannot be dropped.** Every
other hypothesis of `successor_preserves_domain` holds.
Opening cash is ten. Net flow is minus five. Successor cash
is five. The cash floor is six. The successor is outside the
domain. -/
theorem successor_cashfloor_necessary :
    ∃ (par : ComputeEquilibriumParams (Fin 1) (Fin 1) (Fin 1))
      (_V : ParamsValid par)
      (menu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1))
      (b : DomainBounds)
      (s s' : ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit
        (Fin 1))
      (sel : Selection) (ψ : ℝ)
      (q : ESCBookBudgetDynamics.ClearingQuantities (Fin 1)),
      s ∈ InvariantStates par menu b ∧
      StepWith par sel s.toDynamicState s'.toDynamicState ∧
      0 ≤ sel.γi ∧
      (par.δ * b.Kmin ≤ sel.invG ∧ sel.invG ≤ par.δ * b.Kmax) ∧
      (outflowRate par * b.Kcmin ≤ sel.invC ∧
        sel.invC ≤ outflowRate par * b.Kcmax) ∧
      Adequate par s' ∧
      s'.stocks = ESCBookBudgetDynamics.stepStocks ψ q s.stocks ∧
      q.reserveIn - q.reserveDraw
        ≤ ESCBookBudgetDynamics.netOf
          (ESCBookBudgetDynamics.budgetLinesOf ψ q) ∧
      q.reserveDraw ≤ s.stocks.reserve + q.reserveIn ∧
      -(s.stocks.cash - s.stocks.reserve)
        ≤ ESCBookBudgetDynamics.netOf
          (ESCBookBudgetDynamics.budgetLinesOf ψ q) ∧
      q.escrowOut ≤ s.stocks.escrow + q.escrowIn ∧
      ¬ b.cashMin ≤ s.stocks.cash
        + ESCBookBudgetDynamics.netOf
          (ESCBookBudgetDynamics.budgetLinesOf ψ q) ∧
      b.reserveMin ≤ s.stocks.reserve + q.reserveIn
        - q.reserveDraw ∧
      (s'.constitution
          = (GovernanceFeedbackAndAmendment.ruleSuccessor menu s.x
              s.constitution s.access).1 ∧
        s'.access
          = (GovernanceFeedbackAndAmendment.ruleSuccessor menu s.x
              s.constitution s.access).2) ∧
      0 ≤ b.reserveMin ∧
      (∀ c' ∈ menu.constitutions, ∀ r' ∈ menu.accessRegimes,
        ComputeFeasibleStateInvariant.GovRanges c' r') ∧
      s' ∉ InvariantStates par menu b := by
  have hstep : StepWith successorWitnessParams
      successorWitnessSelection cashFloorState.toDynamicState
      cashFloorState.toDynamicState := by
    refine ⟨by simp [successorWitnessParams, cashFloorState,
        successorWitnessState, successorWitnessSelection],
      by norm_num [successorWitnessParams, cashFloorState,
        successorWitnessState, successorWitnessSelection],
      by norm_num [outflowRate, successorWitnessParams,
        cashFloorState, successorWitnessState,
        successorWitnessSelection],
      ?_, Or.inl rfl, rfl, rfl, Or.inl rfl, Or.inl rfl⟩
    funext i
    fin_cases i
    simp [ConstrainedShares.stepK, ConstrainedShares.saveStep,
      VotedOwnership.issue, successorWitnessParams, cashFloorState,
      successorWitnessState, successorWitnessSelection]
  have hranges : ∀ c' ∈ successorWitnessMenu.constitutions,
      ∀ r' ∈ successorWitnessMenu.accessRegimes,
        ComputeFeasibleStateInvariant.GovRanges c' r' := by
    intro c' hc' r' hr'
    unfold successorWitnessMenu at hc' hr'
    rw [Finset.mem_singleton] at hc' hr'
    subst hc'
    subst hr'
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num⟩
  have hgov : cashFloorState.constitution
        = (GovernanceFeedbackAndAmendment.ruleSuccessor
            successorWitnessMenu cashFloorState.x
            cashFloorState.constitution cashFloorState.access).1 ∧
      cashFloorState.access
        = (GovernanceFeedbackAndAmendment.ruleSuccessor
            successorWitnessMenu cashFloorState.x
            cashFloorState.constitution cashFloorState.access).2 := by
    unfold GovernanceFeedbackAndAmendment.ruleSuccessor
      successorWitnessMenu
    split_ifs <;> exact ⟨rfl, rfl⟩
  refine ⟨successorWitnessParams, successorWitness_valid,
    successorWitnessMenu, cashFloorBounds, cashFloorState,
    ⟨cashFloorState.toDynamicState,
      ESCBookBudgetDynamics.stepStocks 0 cashFloorQuantities
        cashFloorState.stocks⟩,
    successorWitnessSelection, 0, cashFloorQuantities,
    cashFloor_mem, hstep, by norm_num [successorWitnessSelection],
    ⟨by norm_num [successorWitnessParams, cashFloorBounds,
        successorWitnessSelection],
      by norm_num [successorWitnessParams, cashFloorBounds,
        successorWitnessSelection]⟩,
    ⟨by norm_num [outflowRate, successorWitnessParams,
        cashFloorBounds, successorWitnessSelection],
      by norm_num [outflowRate, successorWitnessParams,
        cashFloorBounds, successorWitnessSelection]⟩,
    successorWitness_adequate, rfl,
    by norm_num [cashFloorQuantities, ESCBookBudgetDynamics.netOf,
      ESCBookBudgetDynamics.budgetLinesOf],
    by norm_num [cashFloorQuantities, cashFloorState],
    by norm_num [cashFloorQuantities, cashFloorState,
      ESCBookBudgetDynamics.netOf,
      ESCBookBudgetDynamics.budgetLinesOf],
    by norm_num [cashFloorQuantities, cashFloorState],
    by norm_num [cashFloorBounds, cashFloorState,
      cashFloorQuantities, ESCBookBudgetDynamics.netOf,
      ESCBookBudgetDynamics.budgetLinesOf],
    by norm_num [cashFloorBounds, cashFloorState,
      cashFloorQuantities],
    hgov, by norm_num [cashFloorBounds], hranges, ?_⟩
  intro h
  have hcash := h.2.2.2.2.2.2.1
  norm_num [cashFloorBounds, cashFloorState, cashFloorQuantities,
    ESCBookBudgetDynamics.stepStocks, ESCBookBudgetDynamics.netOf,
    ESCBookBudgetDynamics.budgetLinesOf] at hcash

#print axioms InvariantDomainAndTruncation.successor_cashfloor_necessary


end InvariantDomainAndTruncation

end
