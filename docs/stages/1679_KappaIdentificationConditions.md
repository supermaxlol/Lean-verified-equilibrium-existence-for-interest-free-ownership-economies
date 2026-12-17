# Stage 1679 -- KappaIdentificationConditions

# Kappa identification conditions (Stage 1679)

Roadmap closure 1667--1696, Milestone 47, Stage 1679:
`KappaIdentificationConditions`. Integrated in v2.34. Classified COMPOSE by the overlap audit. Stage 1318
`HouseholdOptimalityBinding.kappa_equality_from_supplied_identification` derives `par.κ = par.βi`
only under the named identification `par.κ = weightsOf par`, and
`kappa_not_identified_on_path` shows successor shares alone pin
`κ` only up to scale. This stage states the exact extra conditions
under which the successor does identify `κ`: positive shares, a
nonzero normalising sum, and one level condition (equal total
weight) -- and proves identification from them, with the level
condition shown load-bearing.

**Results.** `kappa_eq_of_saveStep_eq`: if two weight profiles give
the same saving step at strictly positive shares, each is a common
rescaling of the other. `kappa_identified`: with additionally
equal total weight and nonzero total patience, the profiles are
equal -- `κ` is identified, not merely up to scale.

**Built on.** Stage 909 `ConstrainedShares.saveStep` unfolded in
proof; the on-path fibre and the named identification are Stage
1318 `kappa_not_identified_on_path` / `kappa_pinned`, bridged not
re-proved. Draft Stages 1630/1636 carry the tuple form.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Profiles `κ`, `β`; shares `x` strictly positive | Supplied |
| Equal saving steps `saveStep κ x = saveStep β x` | Supplied hypothesis (the observable) |
| Equal total weight `∑ κ = ∑ β`, `∑ β ≠ 0` | Supplied level condition; load-bearing by NEGATIVE |
| `κ` a rescaling of `β`; under the level condition `κ = β` | Derived |
| That an equilibrium tuple imposes equal total weight | Not claimed; that is the modelling choice Stage 1318 names |

**NEGATIVE.** `level_condition_load_bearing_NEGATIVE`: without the
level condition, `(2, 4)` and `(1, 2)` give the same saving step
at positive shares yet differ. Dropping the condition reopens
exactly the Stage 1318 scale fibre.

**Non-vacuity.** `witness_concrete`: at `κ = β = (1, 2)` and equal
shares every hypothesis holds and the conclusion is equality.

**Status: PROVED (COMPOSE), identification conditional.** `κ` is
identified from successor shares plus one level condition. The
Stage 1656 residual is thereby made exact: what remains supplied
is the level condition itself (equivalently Stage 1318's named
identification), not an unexplained gap.

**Not claimed.** Identification from successor shares alone, or
that the level condition holds in the Stage 1024/1321 tuple.
