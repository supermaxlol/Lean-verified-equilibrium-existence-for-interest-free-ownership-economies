# Stage 1632 — JointConsumptionLabourPortfolio

# Joint consumption, labour and portfolio choice (Stage 1632)

Roadmap Joint Endogenous Equilibrium 1617--1666, Milestone 42,
Stage 1632: `JointConsumptionLabourPortfolio`. stage integrated in v2.33; not
integrated into the formal library and integrated in v2.33. Classified
COMPOSE by the overlap audit, with the stated condition: new only
if it proves joint choice, one argmax over consumption, hours,
saving and portfolio, rather than re-reading the Stage 1318 binding
package, which is a read-off of separate legs at a regime tuple.
This file proves the joint argmax and, in
`binding_hours_not_joint_at_lower_expenditure_NEGATIVE`, why the
Stage 1318 legs do not already give it. Stage 1633 is dropped as a
duplicate and is not created.

The joint problem is one household, two dates. A `JointChoice`
carries goods and compute consumption, hours, saving and the
goods-capital allocation of funds `saving + retained` in one tuple.
`Feasible` is the single budget
`goods + p * compute + saving = m + w * hours` with positive
consumption, hours in `[0, 1)`, non-negative saving and an
allocation inside funds. `payoff` is the Stage 1172 log bundle
utility, leisure `φ * Real.log (1 - hours)`, and discounted log
future consumption `β * Real.log (portfolioValue Rg Rc funds alloc
+ mNext)` with the Stage 1182 portfolio value. Every coordinate
moves every margin: hours move income, saving moves both
expenditure and funds, the allocation moves future consumption at
the two returns. That coupling is exactly what the sequential
legs do not state.

**Headline.** `joint_argmax_of_compatibility`: a feasible tuple
whose bundle is the Stage 1240 log best response at its own
expenditure `e`, whose hours satisfy `HouseholdPlan.Intra` at
expenditure `e` (not at income), whose allocation is in the Stage
1240 portfolio best response at its own funds, and whose future
consumption satisfies the Euler equation
`z = β * max Rg Rc * e` (or the zero-saving corner inequality),
is a joint argmax: no feasible tuple varying consumption, hours,
saving and allocation simultaneously beats it. The proof composes
Stage 1240 `householdDemandBR_singleton_continuous` (bundle shares
at expenditure `e`), Stage 1240 `portfolioBR_interval` and Stage
1182 `corner_characterisation` (portfolio value at the candidate
equals `max Rg Rc * funds`, and no feasible allocation beats that
rate), and Stage 297 `LucasTransversality.log_sg` at the three log
margins. `joint_argmax_bundle_leg` is the reverse reading for the
bundle coordinate: a joint argmax bundle is optimal at its own
expenditure, so the sequential leg is recovered from joint choice,
not assumed into it.

**Why Stage 1318 does not already prove this.** In
`HouseholdOptimalityBinding.Binding` the labour leg is `Intra` at
dividend income plus wage income, the demand leg is at aggregate
expenditure, saving is the Stage 1249 two-date rate at stationary
income, and the allocation is aggregate. With positive saving,
expenditure is below income, and
`binding_hours_not_joint_at_lower_expenditure_NEGATIVE` proves
from `binding_of_regime` that the binding hours then fail the
joint hours condition `Intra` at any lower expenditure: the two
conditions force two different values of `w * (1 - hours)`. The
compatibility conditions in the headline are therefore additional
economic content, not a restatement of the binding package.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Taste `θ`, compute price `p`, wage `w`, non-labour income `m`, leisure weight `φ`, discount `β` | Supplied scalars |
| Returns `Rg`, `Rc`; retained funds `retained`; next-date non-labour income `mNext > 0` | Supplied scalars; returns and prices are not formed here (Stages 1636--1646) |
| Candidate tuple `x` and expenditure `e = x.goods + p * x.compute` | Supplied tuple; feasibility is a hypothesis |
| Bundle in Stage 1240 `householdDemandBR θ p e` | Supplied compatibility condition |
| Hours `Intra w φ e x.hours` at expenditure | Supplied compatibility condition; Stage 1318 supplies `Intra` at income instead, and the NEGATIVE shows the two differ when saving is positive |
| Allocation in Stage 1240 `portfolioBR Rg Rc (x.saving + retained)` | Supplied compatibility condition |
| Euler equation `z = β * max Rg Rc * e`, or zero saving with `β * max Rg Rc * e ≤ z` | Supplied compatibility condition |
| Bundle shares `x.goods = (1 - θ) * e`, `p * x.compute = θ * e` | Derived (Stage 1240 singleton) |
| Portfolio value `= max Rg Rc * (x.saving + retained)` | Derived (Stages 1240 and 1182) |
| Joint argmax over all feasible tuples | Derived (headline) |
| Existence of a compatible tuple at general parameters | Not proved; inhabited at the concrete witness. Solving the compatibility system in general, and the equilibrium fixed point that would form `p`, `w`, `Rg`, `Rc`, `m`, are Stages 1636--1656 |
| CRRA bundle with curvature `σ ≠ 1` inside the joint payoff | Not claimed. `crra_bundle_at_expenditure` records the Stage 1240 CRRA membership at the same expenditure; its joint argmax needs the CRRA scaling and Euler coefficients, not the log ones proved here |
| Per-type joint choice inside the Stage 1318 tuple; aggregate welfare | Not claimed; the binding tuple mixes per-type hours and saving with aggregate demand and allocation, and no aggregate payoff is invented here |

**NEGATIVE.** `supplied_split_not_joint_argmax_NEGATIVE`: a
supplied fixed allocation share `s ∈ (0, 1)` of positive funds is
not a joint argmax when returns differ, by Stage 1182
`supplied_allocation_suboptimal` composed into the joint payoff:
moving only the allocation to the dominating corner strictly
raises future consumption and hence payoff, with every other
coordinate held at the candidate. Sequentially supplied portfolio
shares therefore fail joint choice exactly when return
equalisation fails. The binding-hours NEGATIVE above is the
labour-side boundary.

**Non-vacuity.** `witness_concrete`: at `θ = 1 / 2`, `p = 1`,
`w = 2`, `m = 1`, `φ = 1`, `β = 1 / 2`, `Rg = Rc = 2`,
`retained = 0`, `mNext = 1`, the tuple goods `7 / 10`, compute
`7 / 10`, hours `3 / 10`, saving `1 / 5`, allocation `1 / 10`
satisfies every compatibility condition with positive hours,
positive saving and an interior allocation, and is a joint argmax
by the headline. The compatibility hypotheses are inhabited away
from every boundary.

**Status: PARTIAL (COMPOSE).** Joint choice is proved as one
argmax from the named compatibility conditions, composing Stages
1240, 1182 and 297, with the Stage 1318 sequential package shown
insufficient on the labour margin. Existence of compatible tuples
in general, price and return formation, CRRA curvature inside the
joint payoff, and the common fixed point remain supplied or
later-stage objects exactly as tabled.
