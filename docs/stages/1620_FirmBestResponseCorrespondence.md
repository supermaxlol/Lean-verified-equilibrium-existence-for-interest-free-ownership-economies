# Stage 1620 — FirmBestResponseCorrespondence

# Firm best-response correspondence (Stage 1620)

Roadmap Joint Endogenous Equilibrium 1617--1666, Stage 1620:
`FirmBestResponseCorrespondence`. stage integrated in v2.33; integrated in v2.33 into
the formal library and integrated in v2.33. Classified BRIDGE by the overlap
audit: the firm/operator correspondence already exists (Stage 1239),
joint firm-operator optimality already exists (Stage 1319), and
continuous production-set supply already exists (Stage 248). This file
redefines no state, choice tuple or correspondence. It only identifies
production, factor demand, dispatch, capacity/investment, replacement
and retained-earnings funding as coordinates read off those existing
objects, in one headline statement. Investment choice itself is
Stage 1637; price formation and market clearing are not here.

**Headline.** `firm_best_response_coordinates` composes, inside its
proof, `FirmOperatorJointOptimality.joint_pinned` (Stage 1319),
`OperatorBestResponseCorrespondence.supplyBR_characterisation`
(Stage 1239, applied to the jointly optimal dispatch at its own
capacity profile and price) and `FirmSupply.firm_supply_continuous`
(Stage 248). The dispatch regime (below price at capacity, above
price shut down, bounded between) is the characterisation read at the
joint tuple, not a restated correspondence. The continuous supply
`η` is the Stage 248 production-set object; no identification of `η`
with the Stage 1319 output coordinate is supplied or claimed, since
the two firm models share no common state in the base.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Environment prices `e.p`, `e.q`, rent, wage; requirements `e.req`; shared inputs `e.X` | Supplied (Stage 1319 `Environment` fields) |
| Production parameters `e.A`, `e.α`, `e.γ`, fixed factors `e.K`, `e.L` | Supplied |
| Capacity-game data `e.M`, `e.c`, `e.u`, capacity price `e.capPrice` | Supplied |
| Stock/investment/depreciation paths `e.Kc`, `e.I`, `e.δw`, `e.δr`, `e.δo`, date `e.t`, and the stock law `hstock` | Supplied |
| Funding sources `e.savings`, `e.retained`, goods investment `e.invGoods` | Supplied; retained earnings enter as a funding source, not as a chosen distribution (Stage 1645) |
| Joint optimality `hjoint` of the tuple `ch` | Supplied hypothesis (construction is Stage 1319) |
| Production set `Y`, cost `Cost`, compactness/closedness/nonemptiness, strict concavity of profit on `Y` | Supplied (Stage 248 hypotheses) |
| Compute coordinate `ch.compute = Cstar … e.p`, output at `Cstar`, expenditure share `e.p * ch.compute = e.γ * ch.output`, marginal product `= e.p` | Derived (Stage 1319 `joint_pinned`) |
| Dispatch bounds and below/above-price regime at `ch.capacity`, `e.p` | Derived (Stage 1239 `supplyBR_characterisation` at the joint dispatch) |
| Factor demand `ch.inputs` cost-minimal and unique at equal cost, per operator | Derived (Stage 1319 `joint_pinned`) |
| Capacity corner-or-marginal-revenue dichotomy per operator | Derived (Stage 1319 `joint_pinned`) |
| Replacement `= required …`, stock preserved `e.Kc (e.t+1) = e.Kc e.t`, funding identity `e.invGoods + e.capPrice * ch.replacement = e.savings + e.retained` | Derived (Stage 1319 `joint_pinned`) |
| Continuous profit-maximising supply `η` on the price simplex, valued in `Y` | Derived (Stage 248 `firm_supply_continuous`) |
| Identification of `η` with `ch.output`; derivation of prices; household/issuance consistency; common fixed point | Not claimed; Stages 1637--1646 and 1647 |

**NEGATIVE.** `below_price_shutdown_not_best_response_NEGATIVE`: an
operator whose unit cost is below price with positive capacity cannot
be shut down in a supply best response, by the Stage 1239
characterisation. The correspondence does not contain the zero
dispatch in that regime, so a joint tuple cannot be assembled there
by shutting the cheap operator down.

**Non-vacuity.** `witness_concrete` reuses Stage 1319
`witness_joint`: a jointly optimal tuple exists at the witness
environment with compute `1`, output `2`, dispatch `(1, 0)`, capacity
`(2, 2)` and replacement `1`, so the joint-optimality hypothesis of
the headline is inhabited. The Stage 248 production-set hypotheses
remain supplied data and are not witnessed here.

**Status: PARTIAL (BRIDGE).** The coordinate identification is proved
as stated from the three named base theorems. This is not a new firm
correspondence, not an equilibrium existence theorem, and not the
joint fixed point: prices, retained-earnings choice, investment
demand at derived saving and clearing remain supplied or later-stage
objects exactly as tabled above.


## Priority 2 hollow headline audit

Status: PARTIAL. The headline is a supplied, projection, consistency or bridge bundle where the name now says so.
It is not a derivation of the supplied objects.
Deriving those objects at one tuple, or proving the sharp form where a margin form is used, is OPEN.
