/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import NaturalCapitalAndClimateTransition
import ExternalitiesAndCommonResources

/-!
# Climate stock coupling (Stage 1767)

Integrated in v2.34. Scope block 1759--1769 of
`GAP_SWEEP2_1759_PLUS.md` §6/§11: carbon stock as a state variable
with accumulation, damage coupled to the stock, and a tipping
irreversibility NEGATIVE. Composes exact named base theorems
in-proof (`NaturalCapitalAndClimateTransition.carbon_stock_and_budget`,
`sequestration_requirement`, `carbon_budget_exceeded_NEGATIVE`;
`ExternalitiesAndCommonResources.pigouvian_internalisation`); imports
no neighbouring stage and redefines no equilibrium predicate. The
iterated stock path and stock-damage coordinate below are interface
definitions over base primitives, not a new equilibrium concept.

**Headline.** `carbon_path_closed_form`: iterating the base one-step
carbon transition at constant per-period emissions/sequestration
gives stock `carbonStock + n * (emissions - sequestration)` after
`n` periods -- accumulation is exact, with no decay term in the base
transition to discharge it. `damage_coupled_to_stock`: damage priced
on the *next stock* (not only on the flow) splits into damage on the
inherited stock plus damage on net emissions, and at levy rate equal
to damage per unit the base Pigouvian levy equals flow damage
exactly. `breach_not_self_correcting_NEGATIVE`: once the stock is
above budget, sequestration merely equal to emissions leaves it
above budget forever along the path -- returning inside the budget
requires strictly net-negative emissions, quantified exactly by
`return_condition`.

**Kill criterion applied.** Emissions, sequestration, damage per
unit and the carbon budget enter as supplied fields/hypotheses.
Deriving emissions from production in the Stage 1656/1716 joint
tuple, deriving damage per unit from a temperature/damage function,
and identifying this stock coordinate with a tuple coordinate are
not discharged here; each is a supplied coordinate, so the label is
PARTIAL and the stage stops there. No Hotelling scarcity rent is
claimed: the base has no exhaustible-resource rent leg to compose.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Carbon stock, emissions, sequestration, budget, damage per unit, levy rate | Supplied (base fields / hypotheses) |
| Iterated stock path and closed form; stock-damage split; breach persistence; exact return condition | Derived in-proof from named base theorems |
| Emissions derived from joint production; temperature/damage function; tipping threshold derived (vs budget supplied); identification with joint tuple | Not claimed; PARTIAL residual |

**NEGATIVE.** `breach_not_self_correcting_NEGATIVE` and
`positive_net_emissions_breach_eventually_NEGATIVE`: at any strictly
positive net emissions the path exceeds any fixed budget at an
explicit period bound.

**Non-vacuity.** `witness_concrete`: base witness stock `500`,
net emissions `30`, path value `590` after 3 periods, inside budget
`600`; one further period breaches it.

**Strict witness/NEGATIVE (fix pass).** `headline_witness` applies the closed form at stock `500`, emissions `80`, sequestration `50`, three periods, and the return condition at the witness system. `levy_rate_drop_NEGATIVE` drops the levy rate equality condition in the damage leg at the same externality witness system with levy rate `1`; levy due no longer equals net damage. Hollow leg: the closed form is the unfolded iteration definition of `carbonPath` with supplied constant flows, so that leg is PARTIAL as climate content.

**Status: PARTIAL.** Stock accumulation, damage coupling and
irreversibility are exact as stated; the supplied-coordinate
residual above is not discharged and must not be quoted as closed.

**Composition correction.** `sequestration_requirement`, `carbon_budget_exceeded_NEGATIVE` are related and NOT used in the proof in this file. Wording above saying this file composes or joins them should be read that way.
-/

namespace ClimateStockCoupling

open NaturalCapitalAndClimateTransition

/-- Iterated carbon stock: base one-step transition
`carbonNextOf` applied `n` times at constant flows. Interface
definition over the base primitive; flows are supplied. -/
def carbonPath (stock emissions sequestration : ℝ) : ℕ → ℝ
  | 0 => stock
  | n + 1 => carbonNextOf (carbonPath stock emissions sequestration n)
      emissions sequestration

/-- **Headline (accumulation).** Closed form of the iterated base
transition: no decay term discharges accumulated net emissions. -/
theorem carbon_path_closed_form (stock emissions sequestration : ℝ)
    (n : ℕ) :
    carbonPath stock emissions sequestration n
      = stock + n * (emissions - sequestration) := by
  induction n with
  | zero => simp [carbonPath]
  | succ k ih =>
    show carbonNextOf (carbonPath stock emissions sequestration k)
        emissions sequestration = _
    rw [ih]
    unfold carbonNextOf
    push_cast
    ring

/-- One step of the path is exactly the base system's `carbonNext`
at the base witness fields generalised: path step from a base
system's stock equals its `carbonNext`. -/
theorem carbon_path_one_step (c : NaturalCapitalSystem) :
    carbonPath c.carbonStock c.emissions c.sequestration 1
      = carbonNext c := rfl

/-- **Damage coupled to the stock.** Damage priced on the next stock
splits into inherited-stock damage plus net-emission damage; and the
base Pigouvian leg: at levy rate equal to damage per unit, levy due
equals flow damage exactly (composed, not reproved). -/
theorem damage_coupled_to_stock (c : NaturalCapitalSystem)
    (e : ExternalitiesAndCommonResources.ExternalitySystem) :
    (ExternalitiesAndCommonResources.damageOf e.damagePerUnit
        (carbonNext c)
      = ExternalitiesAndCommonResources.damageOf e.damagePerUnit
          c.carbonStock
        + ExternalitiesAndCommonResources.damageOf e.damagePerUnit
          (c.emissions - c.sequestration))
    ∧ (e.levyRate = e.damagePerUnit →
        ExternalitiesAndCommonResources.levyDue e
          = ExternalitiesAndCommonResources.netDamage e) := by
  constructor
  · have h := (carbon_stock_and_budget c).1
    rw [h]
    unfold ExternalitiesAndCommonResources.damageOf
    ring
  · exact (ExternalitiesAndCommonResources.pigouvian_internalisation
      e).2.1

/-- **Exact return condition.** The path is back inside budget after
`n` periods iff cumulative net emissions fit the headroom. Composes
the base budget iff at one step, generalised by the closed form. -/
theorem return_condition (c : NaturalCapitalSystem) (n : ℕ) :
    carbonPath c.carbonStock c.emissions c.sequestration n
        ≤ c.carbonBudget
      ↔ n * (c.emissions - c.sequestration) ≤ carbonHeadroom c := by
  rw [carbon_path_closed_form]
  unfold carbonHeadroom
  constructor <;> intro h <;> linarith

/-- **NEGATIVE (tipping irreversibility).** Above budget, balancing
sequestration against emissions never returns inside the budget:
the stock is frozen above it at every period. Return requires
strictly net-negative emissions (see `return_condition`). -/
theorem breach_not_self_correcting_NEGATIVE
    {stock budget emissions : ℝ} (hbreach : budget < stock)
    (n : ℕ) :
    budget < carbonPath stock emissions emissions n := by
  rw [carbon_path_closed_form]
  simp only [sub_self, mul_zero, add_zero]
  exact hbreach

/-- **NEGATIVE (eventual breach).** At strictly positive net
emissions the path exceeds any fixed budget: explicitly, at any
period `n` with `budget - stock < n * (emissions - sequestration)`.
This is the base `carbon_budget_exceeded_NEGATIVE` one-step leg
iterated; no supplied decay rescues it. -/
theorem positive_net_emissions_breach_eventually_NEGATIVE
    {stock budget emissions sequestration : ℝ} {n : ℕ}
    (h : budget - stock < n * (emissions - sequestration)) :
    budget < carbonPath stock emissions sequestration n := by
  rw [carbon_path_closed_form]
  linarith

/-- **Non-vacuity witness.** Base witness: stock `500`, emissions
`80`, sequestration `50`, budget `600`. Three periods: `590`,
inside budget; four periods: `620`, breached. -/
theorem witness_concrete :
    carbonPath witnessSystem.carbonStock witnessSystem.emissions
        witnessSystem.sequestration 3 = 590
      ∧ carbonPath witnessSystem.carbonStock witnessSystem.emissions
          witnessSystem.sequestration 3 ≤ witnessSystem.carbonBudget
      ∧ witnessSystem.carbonBudget
          < carbonPath witnessSystem.carbonStock
              witnessSystem.emissions witnessSystem.sequestration 4 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [carbon_path_closed_form, witnessSystem]


/-- **Strict headline witness.** Closed form applied at stock
`500`, emissions `80`, sequestration `50`, three periods;
return condition applied at the base witness system. -/
theorem headline_witness :
    carbonPath 500 80 50 3 = 500 + 3 * (80 - 50) ∧
    (carbonPath witnessSystem.carbonStock witnessSystem.emissions
          witnessSystem.sequestration 3
        ≤ witnessSystem.carbonBudget ↔
      3 * (witnessSystem.emissions - witnessSystem.sequestration)
        ≤ carbonHeadroom witnessSystem) :=
  ⟨carbon_path_closed_form 500 80 50 3,
    return_condition witnessSystem 3⟩

/-- **Strict NEGATIVE (drop the levy rate condition).** Same
base externality witness system with levy rate lowered to
`1`, below damage per unit `2`: the rate equality condition
in the damage leg is false and levy due no longer equals
net damage. -/
theorem levy_rate_drop_NEGATIVE :
    ({ ExternalitiesAndCommonResources.witnessSystem with
        levyRate := 1 } :
        ExternalitiesAndCommonResources.ExternalitySystem).levyRate
      ≠ ({ ExternalitiesAndCommonResources.witnessSystem with
          levyRate := 1 } :
          ExternalitiesAndCommonResources.ExternalitySystem).damagePerUnit ∧
    ExternalitiesAndCommonResources.levyDue
        { ExternalitiesAndCommonResources.witnessSystem with
          levyRate := 1 }
      ≠ ExternalitiesAndCommonResources.netDamage
          { ExternalitiesAndCommonResources.witnessSystem with
            levyRate := 1 } := by
  norm_num [ExternalitiesAndCommonResources.levyDue,
    ExternalitiesAndCommonResources.netDamage,
    ExternalitiesAndCommonResources.levyDueOf,
    ExternalitiesAndCommonResources.damageOf,
    ExternalitiesAndCommonResources.totalNetEmissions,
    ExternalitiesAndCommonResources.netEmissionOf,
    ExternalitiesAndCommonResources.witnessSystem]

end ClimateStockCoupling

#print axioms ClimateStockCoupling.carbon_path_closed_form
#print axioms ClimateStockCoupling.damage_coupled_to_stock
#print axioms ClimateStockCoupling.return_condition
#print axioms ClimateStockCoupling.breach_not_self_correcting_NEGATIVE
#print axioms ClimateStockCoupling.positive_net_emissions_breach_eventually_NEGATIVE
#print axioms ClimateStockCoupling.witness_concrete
#print axioms ClimateStockCoupling.headline_witness
#print axioms ClimateStockCoupling.levy_rate_drop_NEGATIVE
