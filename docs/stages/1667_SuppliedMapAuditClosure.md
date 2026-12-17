# Stage 1667 -- SuppliedMapAuditClosure

# Supplied-map audit, closure reading (Stage 1667)

Roadmap Closure 1667--1716, Milestone 46, Stage 1667:
`SuppliedMapAuditClosure`. Integrated in v2.34. Classified COMPOSE by the overlap
audit. This is the M46 starting audit: after Stage 1656's PARTIAL
capstone, exactly which coordinates of the Stage 1028 economy are
still supplied, and what does the Stage 1028 assembly fail to pin?

Stage 1618 audited the supplied pair `(s, κ_i)`. This stage audits
the full supplied map `(s, κ, m)`: the ten components of Stage 1028
`EndToEnd.productive_ownership` hold for `e` and for a second valid
economy with a strictly larger saving share, every saving fraction
doubled, and non-labour income raised at every type other than the
reference type, at the same sold fraction and growth rate. The
assembly therefore pins none of the three coordinates; deriving them
is Stages 1668--1670. Where each coordinate enters is read off
Stage 1027: stationary intensity is a function of supplied `s`
(`DomainAtlas.intensity_eq`), stationary shares are ordered by
supplied `κ` (`DomainAtlas.share_order`), and the share floor is
positive on the domain (`DomainAtlas.floor_pos`).

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Economy `e` (including `e.s`, `e.κ`, `e.m`, `e.lam`, `e.g`), validity, `e.lam < 1` | Supplied |
| Domain `D`, stationary tuple, second type `j ≠ e.i0` | Supplied hypotheses |
| Ten components for `e` and for the restamped `e'` | Derived (Stage 1028 `productive_ownership` in the proof) |
| Stationary intensity `= ks e.A e.α e.s e.δ`; share order by `e.κ`; positive floor | Derived (Stage 1027 read off) |
| Any pinning of `s`, `κ` or `m` by the ten components | Not derived; NEGATIVE headline below |
| Derivation of `s`, `κ`, `m` | Not claimed; Stages 1668--1670 |

**NEGATIVE.** `supplied_map_not_pinned_NEGATIVE` is the headline:
the fibre of the supplied map over the ten components contains
economies differing in all three coordinates. The `lam = 1`
boundary (`DomainAtlas.lambda_one_not_unique`) and vacuous supplied
consistency (`SuppliedConsistencyAudit.hcons_unsatisfiable`) are
read off alongside, so no later stage can quote the assembly
without its hypotheses.

**Non-vacuity.** `witness_concrete` exhibits a valid one-type
economy with `lam < 1` whose ten components hold, so the audited
class is inhabited. The `m`-movement leg needs a second type and is
not witnessed on `Fin 1`, exactly as stated.

**Status: PARTIAL (COMPOSE).** The audit is proved as stated; it
derives nothing. Its content is the exact starting point of M46:
`(s, κ, m)` are inputs to Stage 1028, and Stages 1668--1676 must
derive them or prove the obstruction.

Strict witness: `headline_witness` applies the headline at a concrete two-type economy. Strict NEGATIVE: `second_type_drop_NEGATIVE` drops the second-type hypothesis on one type and falsifies the `m`-movement leg there.
