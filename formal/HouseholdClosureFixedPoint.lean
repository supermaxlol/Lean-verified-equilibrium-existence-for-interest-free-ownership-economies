/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import HouseholdOptimalityBinding
import DeterministicEndogenousEquilibrium

/-!
# Household closure fixed point (Stage 1636, Gate B capstone)

Roadmap Joint Endogenous Equilibrium 1617--1666, Stage 1636:
`HouseholdClosureFixedPoint`. Integrated stage; integrated into the
formal library and integrated. Classified COMPOSE by the overlap
audit, and the first stopping point: new only if dividends, wages,
returns and ownership are consistent at one tuple with `s`, `κ_i`,
`m_i` derived there, differentiated from the compute-regime household
leg of Stage 1321. This file composes at one date `t` of one Stage
1321 deterministic equilibrium tuple: Stage 1318
`binding_and_field_projections_at_supplied_equilibrium` and `kappa_pinned`, Stage 1321
`same_tuple_legs`, the Stage 1248 dividend aggregate, and Stage 1318
`kappa_not_identified_on_path` carried inside the headline. No state,
selection, saving concept or successor map is redefined.

**What is derived at the tuple, and what is not.** Non-labour income
is derived: `m_i` is `dividendIncome` at the tuple's own shares, rent,
capital, labour and compute quantity, it enters the labour optimality
condition and type income, and its mass-weighted aggregate is exactly
the rent bill. Aggregate saving is derived as a level: `savingsAt` at
the tuple equals the mass-weighted sum of type saving, each type
saving the Stage 1249 marginal rate at its own patience `βi i` and the
tuple's goods return times its derived income, alongside the spending
identity `θ * expenditureAt = γ * outputAt`. Ownership weights are
derived only conditionally: `par.κ = par.βi`, the saving best response
is the patience singleton, and the successor shares are the Stage 1257
patience-weighted `shareSuccessor`, but only under the named
identification hypotheses `par.σ = 1`, `par.κ = weightsOf par` and the
used-rule agreement `hlam`. The headline therefore also carries the
scale NEGATIVE: the successor shares alone do not identify `κ`, since
rescaled patience weights give the same saving step. Gate B is met
only in this conditional form.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters `par` (including fields `par.s`, `par.κ`, `par.m`, `par.βi`, `par.μ`), validity `V`, menu, domain bounds `b`, horizon `T`, date `t < T` | Supplied |
| Equilibrium tuple `eq` itself | Supplied hypothesis; existence under a closed good set is Stage 1321 `deterministic_exists`, not reproved here |
| Strictly positive masses `hμ` (Stage 1024 validity gives only `0 ≤ par.μ i`) | Supplied hypothesis, needed for the rent-bill aggregate |
| Identification `hσ : par.σ = 1`, `hκ : par.κ = weightsOf par`, used-rule agreement `hlam` | Supplied hypotheses in the headline; the `κ` conclusion is conditional on them, and `witness_concrete` discharges all three, with `hμ`, `hbK`, `hbKc` and `t < T`, at one equilibrium tuple |
| Distribution `sel.D` inside type income, retained earnings `sel.retained` in funding | Supplied selection coordinates; transfers beyond dividends are not derived here |
| `m_i = dividendIncome … i` at the tuple, in labour optimality and income; aggregate `∑ i, par.μ i * m_i = rent bill` | Derived (Stages 1318, 1248) |
| Wage at the tuple inside labour optimality; aggregate labour `sel.L` as stored hours and as the labour-map fixed point | Derived (Stages 1318, 1321) |
| Type saving `= marginalSavingRate (par.βi i) (goodsReturn …) * incomeOf … i`, income non-negative | Derived (Stage 1318 `Binding.income_saving`) |
| Aggregate saving level `savingsAt` as the mass-weighted sum of derived type saving, non-negative; `θ * expenditureAt = γ * outputAt`, both positive | Derived (Stages 1318, 1321) |
| Saving share of output equal to the supplied field `par.s` or to the Stage 1106 stationary pin `s*` | Not claimed; no such identification is proved at this transition tuple |
| `par.κ = par.βi`, saving best response `= {par.βi i}`, successor `= shareSuccessor …`, successor also in `stepK … par.κ` form | Derived conditionally on `hσ`, `hκ`, `hlam` (Stage 1318 `kappa_pinned`) |
| Identification of `κ` from successor shares alone | NEGATIVE, inside the headline: a distinct positive weight profile and every nonzero rescaling of `par.βi` give the same saving step (Stage 1318) |
| Price `= unitCost par.q par.a`, settlement cash `= investmentCash`, funding of the allocation from derived saving plus retained earnings, capital successor, simplex shares | Derived (Stage 1321 `same_tuple_legs`) |
| Price formation beyond the unit-cost pin, issuance from derived saving, firm/ownership block closure | Not claimed; Stages 1638--1646 |

**NEGATIVE.** `kappa_doubling_not_identified_NEGATIVE`: doubling every
patience weight changes the weight profile but not the saving step at
the tuple's shares, so successor ownership cannot by itself pin the
level of `κ`. This is the exact residual keeping Gate B conditional.

**Non-vacuity.** `witness_concrete` discharges every headline
hypothesis at one tuple. It starts from the Stage 1256 stationary
witness economy exported by `equilibrium_witness` (labour `1/4`,
compute quantity `1`, output `4`, capitals `1`) and moves only the
coordinates the identification hypotheses name: curvature `σ` is set
to `1`, saving weights `κ` are set to patience `βi`, the supplied rule
`lam` and the selection used rule are set to the governance rule at
the witness constitution and shares, and the issuance rate is set to
`0`. Validity, domain membership, the derived regime, clearing and
the stationary step are rebuilt clause by clause at the moved
coordinates; no clause reads `σ`, and the clauses reading `κ`, `lam`
or the used rule are the positivity, rule-agreement and share-step
clauses discharged explicitly in the proof. The headline is then
applied at that tuple, and the doubling NEGATIVE is applied at the
same tuple. The identification is therefore inhabited, not derived:
it is imposed by the choice of witness coordinates, exactly as the
headline hypotheses require, and the PARTIAL label below is
unchanged.

**Status: PARTIAL (COMPOSE, Gate B conditional).** At one tuple,
`m_i` and aggregate saving are derived and `κ_i` is derived as
patience exactly under the named identification, with the scale
non-identification proved in the same statement. This is not an
unconditional derivation of `s`, `κ_i`, `m_i` in the Stage 1024
economy: the tuple, the identification, the distribution coordinate
and the saving-share pin remain supplied or open exactly as tabled,
and firm/issuance/price closure is Milestone 43.

**Composition correction.** `kappa_pinned` is related and NOT used in the proof in this file. Wording above saying this file composes or joins it should be read that way.
-/

namespace HouseholdClosureFixedPoint

/-- **Headline (COMPOSE, Gate B capstone, PARTIAL).** At one date of
one deterministic equilibrium tuple, the household block closes in the
following exact sense: the Stage 1318 binding package holds; dividend
income `m_i` derived at the tuple enters labour optimality at the
tuple wage and aggregates to the rent bill; aggregate labour is the
labour-map fixed point; each type saves its marginal rate at its own
patience times its derived income and aggregate saving is the
mass-weighted sum of that derived saving, with the spending identity
at derived expenditure and output; under the named identification
hypotheses `par.κ = par.βi` with patience-singleton saving best
responses and patience-weighted successor shares, which also appear
in `stepK … par.κ` form; price, settlement, funding and the capital
successor are consistent at the same tuple; and, as the carried
NEGATIVE, successor shares alone do not identify the weights, by
rescaling. -/
theorem household_closure_at_supplied_kappa {I κ J P : Type*}
    [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J]
    [Nonempty I] [Nonempty J]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (V : DynamicComputeEquilibriumState.ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) (T : ℕ)
    (eq : DeterministicEndogenousEquilibrium.DeterministicEquilibrium
      (P := P) par menu b T)
    (hbK : 0 < b.Kmin) (hbKc : 0 ≤ b.Kcmin) (t : ℕ) (ht : t < T)
    (hμ : ∀ i, 0 < par.μ i)
    (hσ : par.σ = 1)
    (hκ : par.κ = OwnershipShareMap.weightsOf par)
    (hlam : (eq.eq.sel t).lamUsed
      = GovernanceFeedbackAndAmendment.lamUsed
          (eq.eq.state t).constitution (eq.eq.state t).x) :
    HouseholdOptimalityBinding.Binding par (eq.eq.state t)
        (eq.eq.sel t) ∧
      (∀ i : I, HouseholdPlan.Intra
        (ComputeAugmentedProduction.wageC par.A par.α par.γ
          (eq.eq.state t).K (eq.eq.sel t).L
          (EndogenousDateConsistency.computeQty par (eq.eq.state t)
            (eq.eq.sel t).L))
        (par.φ i)
        (EndogenousLabourAndHours.dividendIncome par
            (eq.eq.state t).toDynamicState (eq.eq.sel t).L
            (EndogenousDateConsistency.computeQty par (eq.eq.state t)
              (eq.eq.sel t).L) i
          + ComputeAugmentedProduction.wageC par.A par.α par.γ
              (eq.eq.state t).K (eq.eq.sel t).L
              (EndogenousDateConsistency.computeQty par (eq.eq.state t)
                (eq.eq.sel t).L)
            * EndogenousLabourAndHours.hoursOf par
                (eq.eq.state t).toDynamicState (eq.eq.sel t).L
                (EndogenousDateConsistency.computeQty par
                  (eq.eq.state t) (eq.eq.sel t).L) i)
        (EndogenousLabourAndHours.hoursOf par
          (eq.eq.state t).toDynamicState (eq.eq.sel t).L
          (EndogenousDateConsistency.computeQty par (eq.eq.state t)
            (eq.eq.sel t).L) i)) ∧
      (∑ i, par.μ i * EndogenousLabourAndHours.dividendIncome par
          (eq.eq.state t).toDynamicState (eq.eq.sel t).L
          (EndogenousDateConsistency.computeQty par (eq.eq.state t)
            (eq.eq.sel t).L) i
        = ComputeAugmentedProduction.rentC par.A par.α par.γ
            (eq.eq.state t).toDynamicState.K (eq.eq.sel t).L
            (EndogenousDateConsistency.computeQty par (eq.eq.state t)
              (eq.eq.sel t).L)
          * (eq.eq.state t).toDynamicState.K) ∧
      (eq.eq.sel t).L = ∑ i, par.μ i * (eq.eq.state t).ℓ i ∧
      (eq.eq.sel t).L
        = EndogenousLabourAndHours.labourMap par
            (eq.eq.state t).toDynamicState
            (EndogenousDateConsistency.computeQty par (eq.eq.state t)
              (eq.eq.sel t).L) (eq.eq.sel t).L ∧
      (∀ i : I,
        0 ≤ EndogenousIncomeExpenditureSaving.incomeOf par
            (eq.eq.state t).toDynamicState (eq.eq.sel t).L
            (EndogenousDateConsistency.computeQty par (eq.eq.state t)
              (eq.eq.sel t).L) (eq.eq.sel t).D i ∧
        EndogenousIncomeExpenditureSaving.savingOf par
            (eq.eq.state t).toDynamicState (eq.eq.sel t).L
            (EndogenousDateConsistency.computeQty par (eq.eq.state t)
              (eq.eq.sel t).L) (eq.eq.sel t).D
            (EndogenousDateConsistency.goodsReturn par (eq.eq.state t)
              (eq.eq.sel t).L) i
          = EndogenousIncomeExpenditureSaving.marginalSavingRate
              (par.βi i)
              (EndogenousDateConsistency.goodsReturn par (eq.eq.state t)
                (eq.eq.sel t).L)
            * EndogenousIncomeExpenditureSaving.incomeOf par
                (eq.eq.state t).toDynamicState (eq.eq.sel t).L
                (EndogenousDateConsistency.computeQty par
                  (eq.eq.state t) (eq.eq.sel t).L) (eq.eq.sel t).D i) ∧
      EndogenousDateConsistency.savingsAt par (eq.eq.state t)
          (eq.eq.sel t)
        = ∑ i, par.μ i
            * (EndogenousIncomeExpenditureSaving.marginalSavingRate
                (par.βi i)
                (EndogenousDateConsistency.goodsReturn par
                  (eq.eq.state t) (eq.eq.sel t).L)
              * EndogenousIncomeExpenditureSaving.incomeOf par
                  (eq.eq.state t).toDynamicState (eq.eq.sel t).L
                  (EndogenousDateConsistency.computeQty par
                    (eq.eq.state t) (eq.eq.sel t).L) (eq.eq.sel t).D i) ∧
      0 ≤ EndogenousDateConsistency.savingsAt par (eq.eq.state t)
          (eq.eq.sel t) ∧
      par.θ * EndogenousDateConsistency.expenditureAt par
            (eq.eq.state t) (eq.eq.sel t)
        = par.γ * EndogenousDateConsistency.outputAt par
            (eq.eq.state t) (eq.eq.sel t) ∧
      0 < EndogenousDateConsistency.expenditureAt par (eq.eq.state t)
          (eq.eq.sel t) ∧
      0 < EndogenousDateConsistency.outputAt par (eq.eq.state t)
          (eq.eq.sel t) ∧
      OwnershipShareMap.weightsOf par = par.βi ∧
      (∀ i : I,
        HouseholdBestResponseCorrespondence.savingBR par.σ (par.βi i)
            (EndogenousDateConsistency.goodsReturn par (eq.eq.state t)
              (eq.eq.sel t).L)
          = {par.βi i}) ∧
      (eq.eq.state (t + 1)).x
        = OwnershipShareMap.shareSuccessor par
            (eq.eq.state t).constitution (eq.eq.sel t).γi
            (eq.eq.state t).x ∧
      par.κ = par.βi ∧
      (eq.eq.state (t + 1)).x
        = ConstrainedShares.stepK (eq.eq.sel t).γi (eq.eq.sel t).lamUsed
            par.κ (eq.eq.state t).x ∧
      eq.eq.price t = JointComputeFactorChoice.unitCost par.q par.a ∧
      DeterministicEndogenousEquilibrium.settlementCash par
            (eq.eq.state t) (eq.eq.sel t)
        = DeterministicEndogenousEquilibrium.investmentCash par
            (eq.eq.state t) (eq.eq.sel t) ∧
      FirmComputeInvestmentFunding.Funding
        (EndogenousDateConsistency.savingsAt par (eq.eq.state t)
          (eq.eq.sel t))
        (eq.eq.sel t).retained (eq.eq.sel t).alloc
        (DeterministicEndogenousEquilibrium.settlementCash par
          (eq.eq.state t) (eq.eq.sel t)) ∧
      (eq.eq.state (t + 1)).K
        = (1 - par.δ) * (eq.eq.state t).K + (eq.eq.sel t).alloc ∧
      VotedOwnership.Simplex (eq.eq.state t).x ∧
      ((∃ w : I → ℝ, (∀ i, 0 < w i) ∧ w ≠ par.βi ∧
          ConstrainedShares.saveStep w (eq.eq.state t).x
            = ConstrainedShares.saveStep par.βi (eq.eq.state t).x) ∧
        ∀ c : ℝ, c ≠ 0 →
          ConstrainedShares.saveStep (fun i => c * par.βi i)
              (eq.eq.state t).x
            = ConstrainedShares.saveStep par.βi (eq.eq.state t).x) := by
  obtain ⟨hbind, -, -, -⟩ :=
    HouseholdOptimalityBinding.binding_and_field_projections_at_supplied_equilibrium par V menu
      b T eq.eq hbK hbKc t ht
  obtain ⟨-, hsettle, hfund, hprice, -, -, hsimplex, hLagg, hLfix,
    -, -, -, -, -, -, hsuccK, -, hsuccX⟩ :=
    DeterministicEndogenousEquilibrium.same_tuple_legs par V menu b T eq
      hbK hbKc t ht
  obtain ⟨hweights, hsavingBR, hsuccShare, hκβ⟩ :=
    HouseholdOptimalityBinding.kappa_equality_from_supplied_identification par V menu b T eq.eq hbK t ht
      hσ hκ hlam
  have hrent := EndogenousLabourAndHours.dividendIncome_aggregate par
    (eq.eq.state t).toDynamicState (eq.eq.sel t).L
    (EndogenousDateConsistency.computeQty par (eq.eq.state t)
      (eq.eq.sel t).L) hμ hsimplex
  have hsavings : EndogenousDateConsistency.savingsAt par (eq.eq.state t)
        (eq.eq.sel t)
      = ∑ i, par.μ i
          * (EndogenousIncomeExpenditureSaving.marginalSavingRate
              (par.βi i)
              (EndogenousDateConsistency.goodsReturn par (eq.eq.state t)
                (eq.eq.sel t).L)
            * EndogenousIncomeExpenditureSaving.incomeOf par
                (eq.eq.state t).toDynamicState (eq.eq.sel t).L
                (EndogenousDateConsistency.computeQty par (eq.eq.state t)
                  (eq.eq.sel t).L) (eq.eq.sel t).D i) := by
    unfold EndogenousDateConsistency.savingsAt
      EndogenousIncomeExpenditureSaving.savingsAgg
    exact Finset.sum_congr rfl
      (fun i _ => congrArg (fun y => par.μ i * y)
        (hbind.income_saving i).2)
  exact ⟨hbind, hbind.labour_intra, hrent, hLagg, hLfix,
    hbind.income_saving, hsavings, hbind.aggregate_saving_nonneg,
    hbind.spending.1, hbind.spending.2.1, hbind.spending.2.2,
    hweights, hsavingBR, hsuccShare, hκβ, hsuccX, hprice, hsettle,
    hfund, hsuccK, hsimplex,
    HouseholdOptimalityBinding.kappa_not_identified_on_path par V menu b
      T eq.eq t ht⟩

/-- **NEGATIVE.** Doubling every patience weight gives a different
weight profile with the same saving step at the tuple's shares:
successor ownership alone does not identify the level of `κ`. -/
theorem kappa_doubling_not_identified_NEGATIVE {I κ J P : Type*}
    [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J]
    [Nonempty I] [Nonempty J]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (V : DynamicComputeEquilibriumState.ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) (T : ℕ)
    (eq : EndogenousFiniteHorizonExistence.EndogenousEquilibrium
      (P := P) par menu b T)
    (t : ℕ) (ht : t < T) :
    (fun i => 2 * par.βi i) ≠ par.βi ∧
      ConstrainedShares.saveStep (fun i => 2 * par.βi i)
          (eq.state t).x
        = ConstrainedShares.saveStep par.βi (eq.state t).x := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  refine ⟨fun h => ?_,
    (HouseholdOptimalityBinding.kappa_not_identified_on_path par V menu b
      T eq t ht).2 2 (by norm_num)⟩
  have hi : 2 * par.βi i₀ = par.βi i₀ := congrFun h i₀
  have hβ := V.hβi i₀
  linarith

/-- **Non-vacuity witness, every headline hypothesis discharged.**
From the Stage 1256 stationary witness economy, move only the
coordinates named by the identification hypotheses: `σ := 1`,
`κ := βi`, supplied and used rule set to the governance rule at the
witness constitution and shares, issuance rate `0`. Validity, domain,
regime, clearing and the stationary step are rebuilt at the moved
coordinates, the headline is applied at the resulting tuple at
`t = 0 < T = 1`, and the doubling NEGATIVE is applied at the same
tuple. Concrete coordinates: labour `1 / 4`, compute quantity `1`,
output `4`, capitals `1`. -/
theorem witness_concrete :
    ∃ (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
        (Fin 1) (Fin 1) (Fin 1))
      (_V : DynamicComputeEquilibriumState.ParamsValid par)
      (menu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1))
      (b : InvariantDomainAndTruncation.DomainBounds)
      (s0 : ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit (Fin 1))
      (sel : EndogenousDateConsistency.DerivedSelection (Fin 1))
      (T : ℕ)
      (eq : DeterministicEndogenousEquilibrium.DeterministicEquilibrium
        (P := Unit) par menu b T)
      (t : ℕ),
      t < T ∧
      0 < b.Kmin ∧
      0 ≤ b.Kcmin ∧
      (∀ i, 0 < par.μ i) ∧
      par.σ = 1 ∧
      par.κ = OwnershipShareMap.weightsOf par ∧
      (eq.eq.sel t).lamUsed
        = GovernanceFeedbackAndAmendment.lamUsed
            (eq.eq.state t).constitution (eq.eq.state t).x ∧
      eq.eq.state t = s0 ∧
      eq.eq.sel t = sel ∧
      sel.L = 1 / 4 ∧
      EndogenousDateConsistency.computeQty par s0 sel.L = 1 ∧
      EndogenousDateConsistency.outputAt par s0 sel = 4 ∧
      s0.K = 1 ∧ s0.Kc = 1 ∧
      DeterministicEndogenousEquilibrium.settlementCash par
            (eq.eq.state t) (eq.eq.sel t)
        = DeterministicEndogenousEquilibrium.investmentCash par
            (eq.eq.state t) (eq.eq.sel t) ∧
      VotedOwnership.Simplex (eq.eq.state t).x ∧
      eq.eq.price t = JointComputeFactorChoice.unitCost par.q par.a ∧
      par.κ = par.βi ∧
      ((fun i => 2 * par.βi i) ≠ par.βi ∧
        ConstrainedShares.saveStep (fun i => 2 * par.βi i)
            (eq.eq.state t).x
          = ConstrainedShares.saveStep par.βi (eq.eq.state t).x) := by
  obtain ⟨par, V, menu, b, _Good, s0, sel, _hGood, _hs0, hbK, hbKc,
    hdom, hr, hstep, _hfin, hL, hCqty, hY, hK, hKc⟩ :=
    EndogenousFiniteHorizonExistence.equilibrium_witness
  obtain ⟨hKmin, hKmax, hKcmin, hKcmax, hadeq, hsimplex, hcash,
    hreserve0, hreserve, hescrow, hconst, haccess, hgov, hreceipts,
    _hκpos⟩ := hdom
  have hgovcopy := hgov
  obtain ⟨hc0, hc1, -, -, -, -, -, -, -, -⟩ := hgovcopy
  set gov := GovernanceFeedbackAndAmendment.lamUsed s0.constitution
    s0.x with hgovdef
  have hgov0 : 0 ≤ gov := by
    rw [hgovdef]
    unfold GovernanceFeedbackAndAmendment.lamUsed
      VotedOwnership.votedRule
    split_ifs <;> linarith
  have hgov1 : gov ≤ 1 := by
    rw [hgovdef]
    unfold GovernanceFeedbackAndAmendment.lamUsed
      VotedOwnership.votedRule
    split_ifs <;> linarith
  set par' : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      (Fin 1) (Fin 1) (Fin 1) :=
    { par with
      toProductiveOwnershipEconomy :=
        { par.toProductiveOwnershipEconomy with
          κ := par.βi, lam := gov },
      σ := 1 } with hpar'def
  set sel' : EndogenousDateConsistency.DerivedSelection (Fin 1) :=
    { sel with γi := 0, lamUsed := gov } with hsel'def
  have hV' : DynamicComputeEquilibriumState.ParamsValid par' :=
    ⟨⟨V.toValid.hμ, V.toValid.hm, V.toValid.hφ, V.hβi, V.toValid.hα,
        V.toValid.hα1, V.toValid.hA, V.toValid.hm0, V.toValid.hμ0,
        V.toValid.hδ, V.toValid.hδ1, V.toValid.hs, V.toValid.hs1,
        hgov0, hgov1, V.toValid.hg, V.toValid.hdg, V.toValid.hK0,
        V.toValid.hx0⟩,
      V.hγ, V.hγ1, V.hαγ, V.hδw, V.hδr, V.hδo, V.hδc_pos, V.hδc_lt,
      V.hθ0, V.hθ1, one_pos, V.huc, V.hph, V.hβi, V.hβi1, V.hq, V.ha,
      V.hlo0, V.hlo1⟩
  have hdom' : s0 ∈ InvariantDomainAndTruncation.InvariantStates
      par' menu b :=
    ⟨hKmin, hKmax, hKcmin, hKcmax, hadeq, hsimplex, hcash, hreserve0,
      hreserve, hescrow, hconst, haccess, hgov, hreceipts, V.hβi⟩
  have hr' : EndogenousDateConsistency.DerivedRegime par' b s0 sel' :=
    ⟨hr.hμ, hr.hμsum, hr.hθ0, hr.hθ1, hr.hucost, hr.hLpos, hr.hLeq,
      hr.hfix, hr.hD, hr.hspend, hr.hallocReq, hr.hallocBR,
      hr.hallocLe, hr.hret, hr.hinvCLe, le_refl 0, Or.inl rfl,
      hr.hxsum, hr.hxBR⟩
  obtain ⟨hstepWith, ψ, q, hstocks⟩ := hstep
  obtain ⟨hlab, hKsucc, hKcsucc, _hxsucc, _hlamstep, hbudget, hbook,
    hconststep, haccessstep⟩ := hstepWith
  have hx0 : s0.x 0 = 1 := by
    have hsum := hsimplex.2
    simpa using hsum
  have hβ0 : par.βi 0 ≠ 0 := ne_of_gt (V.hβi 0)
  have hx' : s0.x = ConstrainedShares.stepK sel'.γi sel'.lamUsed
      par'.κ s0.x := by
    funext i
    fin_cases i
    simp [hsel'def, hpar'def, ConstrainedShares.stepK,
      ConstrainedShares.saveStep, VotedOwnership.issue, hx0, hβ0]
  have hstep' : EndogenousFiniteHorizonExistence.Step' par' sel' s0
      s0 :=
    ⟨⟨hlab, hKsucc, hKcsucc, hx', Or.inl rfl, hbudget, hbook,
        hconststep, haccessstep⟩,
      ψ, q, hstocks⟩
  set eq' : DeterministicEndogenousEquilibrium.DeterministicEquilibrium
      (P := Unit) par' menu b 1 :=
    ⟨⟨fun _ => s0, fun _ => sel',
      fun _ => JointComputeFactorChoice.unitCost par'.q par'.a,
      fun _ _ => hdom', fun _ _ => hr',
      fun _ _ => EndogenousDateConsistency.derived_clearing par' hV'
        menu b s0 sel' hdom' hbK hbKc hr',
      fun _ _ => hstep', fun _ _ => rfl, hdom'⟩⟩ with heq'def
  have hκ' : par'.κ = OwnershipShareMap.weightsOf par' := by
    funext i
    rfl
  have hhead := household_closure_at_supplied_kappa par' hV' menu b 1 eq'
    hbK hbKc 0 (by norm_num) hr.hμ rfl hκ' rfl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hκβ, -, hprice,
    hsettle, -, -, hsimplex', -⟩ := hhead
  have hneg := kappa_doubling_not_identified_NEGATIVE par' hV' menu b
    1 eq'.eq 0 (by norm_num)
  exact ⟨par', hV', menu, b, s0, sel', 1, eq', 0, by norm_num, hbK,
    hbKc, hr.hμ, rfl, hκ', rfl, rfl, rfl, hL, hCqty, hY, hK, hKc,
    hsettle, hsimplex', hprice, hκβ, hneg⟩

end HouseholdClosureFixedPoint

#print axioms HouseholdClosureFixedPoint.household_closure_at_supplied_kappa
#print axioms HouseholdClosureFixedPoint.kappa_doubling_not_identified_NEGATIVE
#print axioms HouseholdClosureFixedPoint.witness_concrete
