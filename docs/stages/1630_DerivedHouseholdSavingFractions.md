# Stage 1630 — DerivedHouseholdSavingFractions

# Derived household saving fractions (Stage 1630)

Roadmap Joint Endogenous Equilibrium 1617--1666, Milestone 42,
Stage 1630: `DerivedHouseholdSavingFractions`. stage integrated in v2.33; not
integrated into the formal library and integrated in v2.33. Classified
COMPOSE by the overlap audit: derive `κ_i,t` from optimisation,
wealth, patience and constraints, or prove the exact
non-identification boundary. This file does the second half as well
as the first, and the label stays PARTIAL for that reason.

The boundary being closed is the supplied `e.κ` of the Stage 1024
economy, carried into Stage 1028 `productive_ownership` and never
pinned by Stage 1106 (stationary Euler pinning of `s` only, split
explicitly unpinned) or Stage 1117 (aggregate owners, no `κ_i`).
What the base already proves, at separate tuples, is: Stage 1257
`OwnershipShareMap.weights_derived_log` / `weights_derived_crra`
(saving weights derived from patience, log and CRRA), Stage 1318
`HouseholdOptimalityBinding.kappa_equality_from_supplied_identification` (the equilibrium
successor shares and the saving best response at patience weights,
under the named identification `par.κ = weightsOf par`), Stage 1318
`kappa_not_identified_on_path` and Stage 1249
`EndogenousIncomeExpenditureSaving.saving_weights_not_identified`
(the successor identifies the weights only up to positive scale).
No stage joins derivation and non-identification at one equilibrium
tuple; that join is the headline here. Nothing is redefined: the
derived fraction of type `i` is `par.βi i` itself, read through
Stage 1257 `weightsOf`, and the successor is Stage 1257
`shareSuccessor`.

**Headline.** `derived_household_saving_fractions_PARTIAL` composes,
inside its proof, Stage 1318 `kappa_pinned`, Stage 1257
`weights_derived_log` and Stage 1318
`kappa_not_identified_on_path`, all at the same Stage 1256
equilibrium tuple and date `t < T`: under the named identification
and vote agreement, `par.κ = par.βi`, each type's Stage 1240 saving
best response at log curvature and the derived goods return is the
singleton `{par.βi i}`, the successor shares are `shareSuccessor`
at those fractions, wealth shares after optimal saving at a common
positive return are `saveStep par.κ` of current wealth shares --
and, in the same statement, positive weights different from
patience and every rescaling of patience give the same saving step
at the tuple's shares. Derivation and its exact boundary are one
theorem, so no later stage can cite the derivation without the
scale qualification. `crra_saving_fractions_up_to_common_factor`
is the CRRA companion: Stage 1257 `weights_derived_crra` composed
with Stage 1249 `saving_weights_not_identified`, so the CRRA
saving share factors as a common return factor times
`weightsCRRA`, the common factor cancels in the saving step and
the issuance successor, and rescaling the CRRA weights again
changes nothing.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters `par` (patience `par.βi`, curvature `par.σ`, technology, prices fields), validity `V` | Supplied |
| Governance menu, domain bounds `b` with `0 < b.Kmin`, horizon `T`, equilibrium tuple `eq`, date `t < T` | Supplied (existence is Stage 1256, not reproved) |
| Identification `par.κ = OwnershipShareMap.weightsOf par` | Supplied hypothesis, named; this is the modelling choice Stage 1318 flags, not a theorem of this stage |
| Vote agreement `hlam`, log curvature `hσ : par.σ = 1`, issuance rate sign `hγi` | Supplied hypotheses |
| Common return `R > 0` and wealth split `W` in the wealth-share leg | Supplied |
| Constitution, issuance rate, shares `x`, dynamic state `s` with simplex shares in the CRRA companion | Supplied |
| Derived fractions `par.κ = par.βi`; saving best response singleton `{par.βi i}` at the derived goods return | Derived (Stage 1318 `kappa_pinned` in the headline proof) |
| Successor shares `= shareSuccessor par …` at the derived fractions | Derived (Stage 1318 `kappa_pinned`) |
| Wealth shares after optimal saving `= saveStep par.κ` of wealth shares | Derived (Stage 1257 `weights_derived_log`, identification rewritten in) |
| CRRA share factorisation, cancellation in `saveStep`, CRRA issuance successor, positivity of `weightsCRRA` | Derived (Stage 1257 `weights_derived_crra`) |
| Identification of `κ` from successor shares alone, beyond positive scale | Not derived; NEGATIVE below |
| `κ_i,t` varying with date, wealth or constraints beyond patience/curvature; derivation in the Stage 1024 economy without the identification hypothesis; household closure | Not claimed; Stages 1632, 1635, 1636 |

**NEGATIVE.** `kappa_scale_not_identified_NEGATIVE` is Stage 1318
`kappa_not_identified_on_path` read at the tuple: some positive
weights different from patience, and every rescaling of patience,
produce the identical saving step at the equilibrium shares. The
successor path therefore cannot select the level of `κ_i`; only
the optimisation leg (best-response singleton at patience) plus
the named identification does. Any capstone quoting derived
`κ_i` without that identification overclaims by exactly this
scale freedom.

**Non-vacuity.** `witness_concrete` reuses Stage 1257
`share_map_witness`: at `witnessParamsOf 1` validity holds, the
identification `par.κ = weightsOf par` holds with patience
`(1/2, 5/6)`, the successor at equal shares is `(3/8, 5/8)` --
unequal, so the derived fractions visibly move shares -- and the
saving best response at return `2` is each type's patience
singleton. The equilibrium-tuple hypotheses of the headline are
supplied data and are not witnessed here.

**Status: PARTIAL (COMPOSE).** The join is proved as stated from
the named base theorems. `κ_i` is derived from optimisation only
under the named identification `par.κ = weightsOf par` at log
curvature (CRRA: up to the common return factor), and only up to
positive scale as far as the successor shares can see. Removing
the identification, dating the fractions, and closing the
household block are Stages 1632--1636; Gate B inherits this
residual exactly as tabled.


## Priority 2 hollow headline audit

Status: PARTIAL. The headline is a supplied, projection, consistency or bridge bundle where the name now says so.
It is not a derivation of the supplied objects.
Deriving those objects at one tuple, or proving the sharp form where a margin form is used, is OPEN.
