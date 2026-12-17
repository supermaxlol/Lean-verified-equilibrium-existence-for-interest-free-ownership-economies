# Stage 1766 -- EquilibriumComputationComplexity

# Equilibrium computation complexity (Stage 1766)

Integrated in v2.34. Gap-sweep-2 stage
(`GAP_SWEEP2_1759_PLUS.md` §9): approximation guarantees for
computing the equilibrium, composing the exact published base
`CertifiedAlgorithms` (Stage 1090; radii-polynomial 858,
computational ownership 1146, implementation 1387, price
discovery 1388 and the 1737 bridge are cited, not reproved --
the local olean bundle cannot co-import 1090 and 1388, so only
1090 is composed in-proof). No equilibrium predicate is redefined and no separate
draft is imported.

**Headline.** Approximation is certified with exact error
control, in three separate legs. (i) Bisection leg: for every
initial width `w > 0` and tolerance `ε > 0` some finite number
of halvings reaches width at most `ε`
(`bisection_reaches_epsilon`, composing
`CertifiedAlgorithms.bisection_width`). (ii) Certificate leg:
lower/upper certificates within `ε` pin the true gross output
within `ε` of each (`certified_epsilon_pin`, composing
`CertifiedAlgorithms.certified_bounds`). (iii) Iterate leg: the
`n`-th iterate is itself a lower certificate, so against any
upper certificate it bounds true gross output from below
(`iterate_certificate_pin`, composing
`CertifiedAlgorithms.iterate_lower` with `certified_bounds`) --
the computable iterate needs no trust, only the certificate
check.

**Kill criterion applied.** A runtime model, cost per step,
dimension dependence, and any polynomial-time / PPAD-type
classification of the joint tuple would each be a new supplied
field; they are labelled PARTIAL below and the stage stops
there. Step counts here count halvings only; no complexity-class
claim is made.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Matrix `A`, demand `c`, certificates `lo/up`, iterate count `n` | Supplied (base hypotheses/fields) |
| Width `w`, tolerance `ε` | Supplied hypotheses |
| Finite halving count for `ε`; `ε`-pinning by certificates; iterate as lower certificate | Derived in-proof from the named base theorems |
| Runtime/cost model; poly-time or hardness classification; joint-tuple computation | Not claimed; PARTIAL residual |

**NEGATIVE.** `finite_precision_not_exact_NEGATIVE`: whenever
`lo < up`, two distinct candidates both satisfy the certificate
bounds `lo ≤ x ≤ up` -- an `ε`-certificate at finite precision
does not identify the exact equilibrium value.

**Non-vacuity.** `witness_concrete`: width `100` after `7`
halvings is `100/128 ≤ 1`.

**Strict witness/NEGATIVE (fix pass).** `headline_witness` applies the bisection leg at width `100`, tolerance `1`, and the certificate and iterate legs on the concrete `Fin 1` zero-matrix model. `hε_drop_NEGATIVE` drops positive tolerance at tolerance `0` in the same width model; that hypothesis and the bisection conclusion are both false. No hollow leg identified in the headline conclusions.

**Status: PARTIAL.** The approximation guarantees are exact; the
complexity-classification residual above is not discharged.
