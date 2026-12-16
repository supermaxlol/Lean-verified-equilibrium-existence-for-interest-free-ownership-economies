# Stage 1622 — MarketClearingResidualMap

# Market-clearing residual map (Stage 1622)

Author: Shehzad Ahmed

Roadmap Joint Endogenous Equilibrium 1617--1666, Milestone 41,
Stage 1622: `MarketClearingResidualMap`. stage integrated in v2.33 in
`drafts-1617-1666/`; integrated into the formal library in v2.33, not
published, and no neighbouring Stage is claimed.

**Classification: BRIDGE.** The excess-demand correspondence, its
regularity, the derived clearing selection and the joint
goods/labour/capital-service consistency identities already exist in
the published base and are imported and read off, never redefined:
Stage 1242 `ComputeMarketClearingMap.excessDemand` with
`excessDemand_nonempty_convex_closed`, Stage 1255
`EndogenousDateConsistency.derived_clearing` at the derived context
`ctxOf`, and Stage 1174
`JointGoodsLabourComputeClearing.joint_clearing_consistent`. A fresh
excess-demand map would duplicate Stage 1242 and is not built here.

**What is new, and only this.** A five-component residual vector whose
first four components are exactly the Stage 1242 excess-demand tuple
(goods excess, household-versus-firm compute excess,
firm-versus-operator-supply compute excess, funding excess) and whose
fifth component is the claim/issuance residual of the Stage 1024
economy, which Stage 1242 does not carry. The headline theorem
composes the three base theorems at one tuple -- derived context,
derived truncation, unit-cost price, state stocks `s.K` and aggregate
labour `sel.L` -- and shows the residual vector vanishes there
exactly when the supplied claim/issuance residual vanishes. The
NEGATIVE shows Stage 1242 clearing alone does not discharge the
claim/issuance component: four-component zero with a nonzero claim
residual is not five-component clearing. Closing that fifth
component from derived saving and issuance is Stages 1638/1643/1646,
not this bridge.

**Supplied-vs-derived table.**

| Object | Status in this stage |
| --- | --- |
| Parameters `par`, validity `V`, governance menu, domain bounds `b` | Supplied, as in Stages 1242/1255 |
| State `s` in the Stage 1254 invariant domain, selection `sel`, regime `DerivedRegime` | Supplied hypotheses, exactly as Stage 1255 requires them |
| Clearing context | Derived: Stage 1255 `ctxOf par s sel`, not a supplied context |
| Price | Derived: unit cost `unitCost par.q par.a`, the slack-regime price of Stages 1174/1255; no price discovery away from unit cost is claimed |
| Expenditure/capacity/funds positivity for regularity | Supplied as named hypotheses `he`, `hcap`, `hF` |
| Joint clearing tuple `C w r cons invG Mh` with `JointClearing` | Supplied hypothesis `hJoint` at the same stocks, labour and price |
| Claim/issuance residual | Supplied scalar, and its vanishing `hclaim` is a supplied hypothesis: this is the new Stage 1024 component and it is **not** derived here |
| Residual vector, its zero characterisation, regularity, clearing selection, Euler-exhaustion identities | Derived, by composing the three named base theorems in the headline proof |

**Status: PARTIAL.** The bridge is complete as stated: residual
interface over existing clearing, with the claim/issuance component
named and its non-discharge by Stage 1242 proved. The full roadmap
content -- goods, labour, capital-service and claim residuals
vanishing at a common fixed point of the Stage 1024 economy with
derived saving, issuance and prices -- is not proved here and is not
claimed. In particular `s`, `kappa_i`, `m_i` of Stage 1028 are not
derived in this file, and the compute-regime base composed here is
differentiated from that economy exactly by the supplied fifth
residual.

**Not claimed.** Existence of a joint equilibrium; price formation
beyond the unit-cost pin; chosen-hours labour-market clearing in the
Stage 1024 economy (labour enters through the Stage 1255 selection
and regime); any number about a real economy. The witness numbers
are stated numbers, not measurements.
