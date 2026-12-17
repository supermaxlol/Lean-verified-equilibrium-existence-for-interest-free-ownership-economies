# Stage 1641 — DividendWageDerivationJoint

# Dividend and wage derivation, joint reading (Stage 1641)

Roadmap Joint Endogenous Equilibrium 1617--1666, Milestone 43,
Stage 1641: `DividendWageDerivationJoint`. stage integrated in v2.33; not
integrated into the formal library and integrated in v2.33. Classified
BRIDGE by the overlap audit: rent and wage as marginal products
already exist (Stage 1130, on Stage 966 `FactorPrices`),
wage/rent consistency with aggregate dividend income already
exists (Stage 1248), and dated dividend income inside chosen
hours already exists (Stage 1179). This file redefines no price,
dividend or hours object. It only identifies dividends and wages
as read off one production/ownership state in each of the three
existing readings, in one headline. Simultaneous clearing of
goods, labour, capital-service and claim prices at the
derived-saving tuple is Stage 1643; the common fixed point is
Stage 1646; neither is claimed here.

**Headline.** `dividend_wage_from_one_state (name only; the models are disconnected)` composes, inside its
proof, `JointHouseholdSaving.rent_eq` and
`JointHouseholdSaving.wage_eq` (Stage 1130: the return households
face is `FactorPrices.rent` and labour income is the endowment
times `FactorPrices.wage`, at the same capital stock),
`EndogenousLabourAndHours.wage_rent_consistency` (Stage 1248:
positive rent and wage, factor bills exhausting output, and
mass-weighted dividend income equal to the capital share of
output, at the same state `s` and aggregates `L`, `C`) and
`TransitionDividendLabour.hours_path` (Stage 1179, applied at
dated dividend income, whose non-negativity is derived from the
sign hypotheses on the dividend primitives, not supplied as a
free income path). The dated mass-weighted dividend aggregate is
identified as `ρ t * Kpath t` from shares summing to one, the
dated counterpart of the Stage 1248 capital-share aggregate. No
identification is supplied or claimed between the dated paths
`w`, `ρ`, `x`, `Kpath`, the Stage 1248 state `s` and parameters
`par`, and the Stage 1130 capital path: the three base models
share no common state, so the headline is an identification of
what the dividend and the wage are in each reading, not a proof
that the three readings coincide at one tuple. That coincidence
would be part of a joint fixed point. No joint fixed point is proved here.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Production parameters `A`, `α`, discount `β`, initial capital `K0`, labour endowment `ℓ`, date `t` | Supplied (Stage 1130 primitives; unit labour, full depreciation, one discount factor there) |
| Stage 1248 parameters `par`, state `s`, aggregates `L`, `C`, validity `V`, simplex shares `s.x` | Supplied |
| Masses `μ`, tastes `φ`, wage path `w`, net-return path `ρ`, ownership shares `x`, capital path `Kpath` | Supplied paths; endogenising them at the joint tuple is Stages 1636 and 1646 |
| Shares summing to one at date `t`, `hxsum` | Supplied hypothesis for the dated aggregate identification |
| Return `= FactorPrices.rent`, labour income `= ℓ * FactorPrices.wage`, at `Kp … t` | Derived (Stage 1130 `rent_eq`, `wage_eq`) |
| Positive `rentC` and `wageC`; wage, rent and compute bills exhaust output; aggregate dividend income `= par.α * Y` | Derived (Stage 1248 `wage_rent_consistency`) |
| Dated dividend income `ρ t * (x t i * Kpath t) / μ i` and its non-negativity | Derived from the dividend primitives (Stage 1179 definition) |
| Dated chosen hours at that dividend income, in `[0, 1)`, aggregating to mass-weighted labour | Derived (Stage 1179 `hours_path`) |
| Dated aggregate dividend income `∑ i, μ i * dividend … i t = ρ t * Kpath t` | Derived here from `hxsum` by algebra only |
| Coincidence of the dated, Stage 1248 and Stage 1130 readings at one tuple; wage path equal to `wageC` or `FactorPrices.wage`; net return equal to rent net of depreciation at clearing prices | Not claimed; Stages 1643, 1646, 1647 |

**NEGATIVE.**
`wage_rent_bills_do_not_exhaust_with_compute_NEGATIVE`: with
compute present, the wage bill plus the rent bill is strictly
below output, by Stage 1248 factor exhaustion together with a
positive compute bill. Dividends and wages do not exhaust output
once the compute share is paid; asserting two-factor exhaustion
in the compute-augmented reading is false, and the missing share
is exactly the compute bill.

**Non-vacuity.** `witness_concrete` inhabits the dated leg at
concrete values on `Fin 1`: unit mass, taste, net return, share
and capital, wage `2`, so dated dividend income is `1`, chosen
hours lie in `[0, 1)` and aggregate dividend income is `1`. The
Stage 1130 primitives and the Stage 1248 parameters/state remain
supplied data and are not witnessed here.

**Status: PARTIAL (BRIDGE).** The dividend/wage identification
is proved as stated from the named base theorems. This is not a
derivation of the wage or return paths, not simultaneous price
clearing, and not the joint fixed point: those remain supplied
or later-stage objects exactly as tabled above.


## Priority 2 hollow headline audit

Status: PARTIAL. The headline is a supplied, projection, consistency or bridge bundle where the name now says so.
It is not a derivation of the supplied objects.
Deriving those objects at one tuple, or proving the sharp form where a margin form is used, is OPEN.
