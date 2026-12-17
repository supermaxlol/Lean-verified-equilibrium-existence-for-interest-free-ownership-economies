# Stage 1754 -- CiCacheSequence

# CI cache sequence (Stage 1754)

Integrated in v2.34. Base is v2.33 through
Stage 1666 plus stages integrated in the v2.34 candidate 1667--1725 in this directory. Verdicts
for Stages 1726--1748 (extension/scope/generality) were not in evidence
when this block was drafted, so no stage here certifies them closed.
Kill criterion throughout: a coordinate that is supplied, residual, or
uncertified makes the relevant label PARTIAL; unidentified tuples are
never conjoined to manufacture completeness. This file imports no
stage integrated in the v2.34 candidate; exact base module/theorem reuse is recorded in
`OVERLAP_AUDIT_1749_1758.md`.

**Headline.** `ci_cache_sequence_PARTIAL`: the cache/sequence
specification, formalised as a checklist predicate. A cache hit is
sound only if toolchain, manifest and lakefile all match the key;
a lakefile-hash-only key with a changed manifest is **not** a hit
(the cold-miss / stale-hit failure mode behind the ~60m branch+main
cost noted in the programme checkpoint). The required sequence is:
key on toolchain+manifest+lakefile, pre-harvest manifest/docs count
prediction before the expensive build, roots checklist before
push, lane verdicts before gate, gate before main, and no duplicated
gate+main full build when the gate verdict already covers the same
tree. This draft changes no workflow file and runs no CI; applying
the sequence is a process task at integration, and the zero
error/warning/axiom gate (`FormulaReleaseGate.releaseGate`) remains
the verdict, not this specification.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Cache-key match booleans; sequence checklist booleans; error/warning/axiom counts | Supplied (process inputs) |
| Hit implies all key components match; gate implies total zero | Derived in-proof / from named base theorem |
| Actual workflow edit, cache behaviour and CI verdicts | Not done here; PARTIAL process residual |

**NEGATIVE.** Lakefile-only match with manifest mismatch is not a
sound hit; one warning blocks the release gate.

**Non-vacuity.** All-match key is a hit; zero gate is satisfiable.

**Strict witness/NEGATIVE (fix pass).** `headline_witness` applies the headline at zero gate counts. `hgate_drop_NEGATIVE` drops the gate hypothesis at counts `0, 1, 0`; the gate hypothesis and the total leg are both false. Hollow legs: the `soundHit` conjuncts are projections of the checklist definition `soundHit`, so those legs are PARTIAL process bookkeeping.

**Status: PARTIAL (process bridge). Specification proved; CI
sequence itself unearned until the workflow is changed and run.**
