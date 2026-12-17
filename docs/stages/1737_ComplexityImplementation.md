# Stage 1737 -- ComplexityImplementation

# Computational complexity / implementation (Stage 1737)

Integrated in v2.34. Scope block 1729--1738 of
`ROADMAP_COMPLETE_1667_1758.md`. This file composes exact named
published base theorems in-proof; it redefines no equilibrium
predicate and imports no neighbouring stage. Duplicate handling:
BRIDGE only -- where the base already proves the scope statement,
this stage names and extracts it, it does not reprove it.

**Headline.** Implementation is certified, not trusted: any bundle between a lower certificate `lo ≤ A lo + c` and an upper certificate `A up + c ≤ up` bounds the true gross output componentwise (`certified_bounds_bridge`, composing `CertifiedAlgorithms.certified_bounds`), and bisection width halves exactly, `width w n = w / 2^n` (`bisection_width_bridge`). No complexity class bound (polynomial-time equilibrium computation) is in the base; a supplied runtime field would breach the kill criterion, so complexity classification is PARTIAL -- certification and width are what is proved.

**Kill criterion applied.** Any coordinate this scope would need
beyond the named base hypotheses (a new supplied field, or an
identification of this leg with the Stage 1656/1716 joint tuple)
is labelled PARTIAL below and the stage stops there. Legs are
stated separately; unidentified tuples are never conjoined into
one equilibrium claim.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Productive matrix `A`, demand `c`, certificates `lo/up`, initial width `w` | Supplied (base hypotheses/fields) |
| Componentwise certified bounds; exact bisection width | Derived in-proof from the named base theorem |
| Polynomial-time / complexity-class claim for equilibrium computation; implementation runtime on real inputs | Not claimed; PARTIAL residual |

**NEGATIVE.** `width_positive_NEGATIVE`: at positive initial width every finite bisection width is positive -- no finite number of halvings reaches exact zero width; exactness is a limit, not a finite iterate.

**Non-vacuity.** `witness_concrete`: `width 8 3 = 1` by the width formula.

**Strict witness/NEGATIVE (fix pass).** `headline_witness` applies `certified_bounds_bridge` on `Fin 1` with zero matrix, demand `1`, output `1`, certificates `0` and `2`. `hup_drop_NEGATIVE` drops the upper-certificate hypothesis in the same model with upper certificate `1/2`; that hypothesis and the upper-bound leg are both false. No hollow leg identified in the headline conclusion.

**Status: PARTIAL (BRIDGE).** The base leg is exact; the scope
residual named above is not discharged and must not be quoted
as closed.
