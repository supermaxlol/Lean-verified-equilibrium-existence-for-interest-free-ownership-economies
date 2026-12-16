# Stage 1618 — SuppliedPrimitiveAudit1028

# Supplied-primitive audit of Stage 1028 (Stage 1618)

Roadmap Joint Endogenous Equilibrium 1617--1666, Milestone 41,
Stage 1618: `SuppliedPrimitiveAudit1028`. stage integrated in v2.33; not
integrated into the formal library and integrated in v2.33.
Classification: BRIDGE. This stage proves no new economics. It puts
on record, as theorems, exactly where the supplied primitives of
the Stage 1024 economy enter Stage 1028's ten components, so every
later gate of Stages 1617--1666 is checked against this table and
no supplied object is silently read as derived.

**Where each supplied primitive enters.**

| Primitive | Supplied as | Enters Stage 1028 through | Derived in 1028? |
| --- | --- | --- | --- |
| `e.s` | economy field, `0 < e.s < 1` in `Valid` | `IssuanceFinances` goods split `(1 - e.s) * output + invest = output`; `StationaryUnique` intensity `ks e.A e.α e.s e.δ` (Stage 1027 `intensity_eq`, read off below); `PatientRamsey`/`StationaryPlanner` only under the further supplied equality `e.s = sstar` | No. Stationary pin is Stage 1106, transition derivation Stage 1631 |
| `e.κ i` | economy field, `0 < e.κ i` in `Valid` | share dynamics inside every equilibrium/stationary predicate; `StationaryUnique` share order by `κ` (Stage 1027 `share_order`, read off below); `ShareFloor` split | No. Identification boundary Stages 1249/1318; derivation Stage 1630 |
| `e.m i` | economy field, `0 ≤ e.m i`, `e.m e.i0 = 0` in `Valid` | `OutputDerived` hours `lopt (w t) (e.m i) (e.φ i)` at every date | No. Stationary dividends Stage 1107, dated dividends Stage 1179, identification Stage 1628 |
| `e.lam` | economy field, `0 ≤ e.lam ≤ 1`; headline needs `e.lam < 1` | `ShareFloor` floor `(1 - e.lam) * e.δ / card I`, positive on the Stage 1027 domain (`floor_pos`, read off below); issuance split in every equilibrium predicate | No. Boundary `lam = 1` loses uniqueness and the floor (Stage 1027, NEGATIVE below); issuance from derived saving is Stage 1638 |
| `e.g` | economy field, `0 < 1 + e.g`, `0 < e.δ + e.g` in `Valid` | `BalancedGrowth` only: detrended stationary state, growth equilibrium at exogenous rate `g`, issuance rate `(e.δ + e.g) / (1 - e.δ)` | No. Exogenous throughout; no stage of 1617--1666 endogenises growth |
| `β`, Euler/transversality data | not economy fields; quantified hypotheses inside components | `PatientRamsey`, `StationaryPlanner` quantify over `β` with `e.s = sstar`; `RepresentativePlanner` assumes its Euler equation and transversality | No. Supergradient existence Stage 1634 |

**Headline NEGATIVE.** `supplied_primitives_not_pinned_NEGATIVE`
composes Stage 1028 `EndToEnd.productive_ownership` twice: the ten
components hold for `e`, and they also hold for a second valid
economy with a strictly larger saving share and every saving
fraction doubled, at the same `m`, `lam` and `g`. Stage 1028
therefore does not pin, select or derive `s` or `κ_i`; they are
inputs the theorem is conditional on, exactly as its scope note
states. `m_i` is not varied in that exhibit because `Valid`
normalises `e.m e.i0 = 0`; its supplied status is the
`OutputDerived` hours leg above, and deriving it is Stage 1628.

**Two boundary warnings carried with the table.**
`supplied_consistency_can_be_vacuous_NEGATIVE` is Stage 1247
`SuppliedConsistencyAudit.hcons_unsatisfiable` read off whole: a
supplied-consistency package quantified over all feasible states
can be contradictory, so later stages must state consistency on a
named domain, never over all feasible states.
`lambda_one_boundary_NEGATIVE` is Stage 1027
`DomainAtlas.lambda_one_not_unique` read off whole: at `lam = 1`
the stationary split is not unique, so the `e.lam < 1` hypothesis
of Stage 1028 is a real boundary, and the grant-transfer leg at
`lam < 1` must stay visible at Stage 1638.

**Status: PARTIAL.** The audit bridge is proved as stated; the
economics it audits is PARTIAL in exactly the table's right-hand
column. Nothing here derives `s`, `κ_i`, `m_i`, `lam`, `g` or any
Euler supergradient, and no later stage may cite this file as
doing so.
