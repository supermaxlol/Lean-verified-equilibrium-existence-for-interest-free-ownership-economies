# Stage 1668 -- KappaFromEulerBudget

# Kappa from Euler and budget (Stage 1668)

Roadmap Closure 1667--1716, Milestone 46, Stage 1668:
`KappaFromEulerBudget`. Integrated in v2.34. Classified COMPOSE by the overlap audit.

Stage 1656 left `par.κ` a supplied field, derived as patience only
under the named identification `par.σ = 1`,
`par.κ = weightsOf par`, and identified by successor shares only up
to scale. Stage 1630 joined derivation and non-identification at
one equilibrium tuple. This stage defines the derived object once,
`derivedKappa par := OwnershipShareMap.weightsOf par` (patience
weights, Stage 1257), and states its Euler-plus-budget
characterisation for the derived object itself, without routing
through the supplied field: at log curvature each type's saving
best response at any positive return is the singleton
`{derivedKappa par i}` (Euler leg, Stage 1257
`weights_derived_log`), wealth shares after optimal saving are
`saveStep (derivedKappa par)` of current wealth shares (budget
leg, same theorem), the equilibrium successor is `shareSuccessor`
at the derived fractions and the supplied field equals the derived
object under the named identification (Stage 1318 `kappa_pinned`),
and the CRRA form factors as a common return factor times
`weightsCRRA` which cancels in the saving step (Stage 1257
`weights_derived_crra`).

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters `par` (patience, curvature, technology), validity `V` | Supplied |
| Identification `par.κ = weightsOf par`, log curvature `par.σ = 1`, vote agreement | Supplied hypotheses, named; not discharged |
| Menu, bounds, horizon, equilibrium tuple, date; return `R > 0`, wealth split `W` | Supplied |
| `derivedKappa par = par.βi`; saving best response singleton; wealth-share budget step | Derived (Stage 1257 in the proof) |
| Successor shares at derived fractions; `par.κ = derivedKappa par` under identification | Derived (Stage 1318 `kappa_pinned`) |
| CRRA factorisation and cancellation; positivity of `weightsCRRA` | Derived (Stage 1257 `weights_derived_crra`) |
| Level of `κ` from successor shares alone | Not derived; NEGATIVE below, M47 |
| Date/wealth-varying fractions; supergradients beyond interior CRRA | Not claimed; M47 |

**NEGATIVE.** `kappa_level_not_identified_NEGATIVE`: positive
weights different from patience and every rescaling of patience
give the identical saving step at the equilibrium shares (Stage
1318 `kappa_not_identified_on_path`, Stage 1249
`saving_weights_not_identified`). The Euler/budget legs select the
level; the share path alone never does.

**Non-vacuity.** `witness_concrete` reuses Stage 1257
`share_map_witness`: validity and the identification hold at
patience `(1/2, 5/6)`, successor at equal shares is `(3/8, 5/8)`,
saving best response at return `2` is the patience singleton.

**Status: PARTIAL (COMPOSE).** `κ` is derived from Euler and
budget as patience weights at log curvature (CRRA: up to the common
return factor), under the named identification. Removing the
identification and pinning the level from observables is M47;
quoting derived `κ` without the scale qualification overclaims by
exactly that freedom.

Strict witness: OPEN. The headline needs a supplied equilibrium tuple `eq` with no concrete inhabitant in the imports. Hollow legs: `derivedKappa par = par.βi` is the unfolded definition, and `par.κ = derivedKappa par` restates the supplied identification. Strict NEGATIVE: `identification_drop_NEGATIVE` drops that identification at restamped witness parameters.
