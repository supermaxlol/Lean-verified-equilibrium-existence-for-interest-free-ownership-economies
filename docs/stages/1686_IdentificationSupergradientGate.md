# Stage 1686 -- IdentificationSupergradientGate

# Identification and supergradient gate (Stage 1686, Gate M47)

Roadmap closure 1667--1696, Milestone 47, Stage 1686:
`IdentificationSupergradientGate`. Integrated in v2.34. Classified COMPOSE by the overlap audit; sibling
drafts 1677--1685 are not imported, so the gate restates their
conclusions from the published base in one statement with the
supplied-vs-derived table updated leg by leg. A gate that merely
conjoined subsystem theorems without the residuals would not be
closure; the residuals are inside the statement's hypotheses and
the NEGATIVEs.

**Results.** `m47_gate_PARTIAL`: (i) `κ` identified from equal
saving steps at positive shares plus one level condition;
(ii) CRRA supergradient at general `σ ∈ (0, 1)` on the Stage 1119
domain `x ≥ 0` (Stage 297 composed), i.e. the `σ < 1` leg of
Stage 1682; (iii) one Stage 1119 direction at a supplied
supergradient sequence satisfying Euler/transversality, with the
supergradient leg itself discharged in Stages 1680/1685 for
concave interior-differentiable utility.

**Built on.** Stage 909 `ConstrainedShares.saveStep`; Stage 297
`LucasTransversality.power_sg_nonneg`; Stage 1119
`ConcaveDecentral.planner_is_equilibrium`, all composed in proof.

**Supplied vs derived (Gate M47 table).**

| Object | Status after M47 |
| --- | --- |
| `κ` level | Derived given successor shares + level condition (1679); scale fibre exact (1677--1678); level condition itself supplied |
| Supergradients, concave interior differentiable | Derived (1680/1685) |
| Supergradients, CRRA general `σ > 0`, `σ ≠ 1` | Derived interiorly (1682); `x ≥ 0` only `σ < 1`; log as limit (1683) |
| Supergradients at corners | Can fail (1681 NEGATIVE) |
| Transversality on infinite tuple | Derived (1684, Stage 1272) |
| Ramsey Euler growth + TVC in Stage 1119 | Supplied; envelope theorem open |
| Interiority of Class B optimum | Open |

**NEGATIVE.** `gate_residuals_NEGATIVE`: scale fibre (distinct
profiles, same step) and corner non-existence, in one statement --
the two residuals the gate does not close.

**Non-vacuity.** `witness_concrete`: identification hypotheses at
`κ = β = (1, 2)` and CRRA support at `σ = 1/2`, `c = 4`.

**Status: PARTIAL (COMPOSE, Gate M47 conditional).** Identification
is exact modulo one named level condition; supergradient existence
is general-concave interior, not CRRA-only; tuple transversality
is derived. Euler growth, Ramsey TVC, interiority and the level
condition remain supplied/open exactly as tabled.

**Not claimed.** Unconditional joint fixed point, envelope
theorem, or identification from successor shares alone.

Strict witness: `headline_witness` applies the gate at concrete identification, curvature and zero-utility data. Strict NEGATIVE: the level-condition leg of `gate_residuals_NEGATIVE` already drops the level condition at concrete weights.
