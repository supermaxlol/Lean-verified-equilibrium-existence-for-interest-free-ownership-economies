# Stage 1779 - StochasticJointGeneral

# Stochastic joint, general parameters (Stage 1779)

Integrated in v2.34. Residual 4 of
`RESIDUAL_FEASIBILITY_AUDIT.md`, roadmap stage 1779. This file
imports no neighbouring stage; in particular the canonical joint tuple
of Stage 1770 and the deterministic existence theorem of
Stage 1771 are not available to import, so the degenerate
restriction below is proved for the derived objects themselves
and must be re-stated as restriction to that tuple at
integration. Legs proved in draft Stages 1697--1699, 1705, 1720
are recomposed here from the published base, not imported.

**Canonical discipline.** Primitives (supplied, legitimately): the
shock process and technology inside the Stage 1193 economy `E`,
parameters `α, γ, β, δ, δc`, heterogeneous patience `βi` with
distribution `dist`, and CRRA curvature `σ`. Derived outcomes
(never supplied fields): the history-contingent saving share
`shareAt`, aggregate patience `aggPatience βi dist`, factor
payments on every history, and the CRRA supergradient `c ^ (-σ)`.
The paths `E.K, E.L, E.C` inside `E` remain supplied fields of
the base structure; deriving them is the residual, and is not
hidden by this stage.

**Headline (PARTIAL).** `stochastic_joint_general_PARTIAL`, at
general `0 < δ < 1` (not only full depreciation, not only Markov):
(i) factor payments exhaust output on every history and date
(Stage 1193 `clearing_every_history`); (ii) the derived
history-contingent saving share equals the supplied-path share
expression and is strictly below the full-depreciation constant
`α * β` when `β < 1` (Stage 1193
`saving_share_state_contingent`); (iii) degenerate restriction:
when productivity is constant across states and capital is
history-independent, `shareAt` and output are history-independent
and equal their deterministic values; (iv) heterogeneous patience
aggregates inside the type bounds (Stage 1181
`aggregate_saving_heterogeneous`), and under the named
identification hypothesis `E.β = aggPatience βi dist` the share
formula holds at aggregate patience; (v) general-`σ` CRRA
supergradient support at interior consumption for every
`σ > 0`, `σ ≠ 1` (Stage 297 `crra_supergradient` at `p = 1 - σ`).

**Kill criterion applied.** A history-contingent joint fixed
point deriving the paths `E.K, E.L, E.C`, ownership successors
and prices from primitives, with heterogeneous patience and
general `σ` inside one equilibrium predicate and degenerate
restriction identified with the Stage 1771 deterministic tuple,
requires measurable-selection / correspondence existence over
histories that is not in the base. Per the kill criterion no
supplied path, selection or identification field is introduced
to fake it: the identification `E.β = aggPatience βi dist` is a
named hypothesis, the legs live on their named objects, and the
label is PARTIAL. Decision gate G3 (stochastic in the core
capstone vs deterministic core first) is not decided by this
draft; the audit recommendation is deterministic core first.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Economy `E` incl. shock process, `α, γ, β, δ`, paths `E.K, E.L, E.C` | Supplied (base structure fields); paths not derived |
| Patience profile `βi`, distribution `dist`, bounds `b, B` | Supplied primitives |
| Curvature `σ > 0`, `σ ≠ 1`, interior `c > 0` | Supplied primitives |
| Identification `E.β = aggPatience βi dist` | Named hypothesis, not derived |
| `shareAt` formula, strict deviation below `α * β` at general `δ` | Derived (Stage 1193) |
| Factor exhaustion every history/date | Derived (Stage 1193) |
| Degenerate restriction of `shareAt` and output | Derived in-proof |
| Aggregate patience between type bounds | Derived (Stage 1181) |
| CRRA supergradient `c ^ (-σ)` support, all `σ ≠ 1` | Derived (Stage 297) |
| Joint fixed point deriving paths/successors/prices; tuple identification; `σ = 1` log case in-equilibrium | Not claimed; PARTIAL residual (kill criterion) |

**NEGATIVE.** The constant share `α * β` is false at general
partial depreciation: `shareAt ≠ α * β` whenever `β < 1` and
`δ < 1`, on every history. Full-depreciation intuition does not
extend, and any capstone claiming a history-independent share at
general `δ` is claiming a false theorem.

**Non-vacuity.** At `α = β = δ = 1 / 2` the derived share at
unit capital and output is `0`, strictly below `α * β = 1 / 4`;
aggregate patience at `βi = (1 / 2, 3 / 4)`, equal distribution,
is `5 / 8`; at `σ = 2, c = 1` the supergradient is `1`.

**Status: PARTIAL. General-`δ` history-contingent legs,
degenerate restriction, heterogeneous-patience aggregation and
general-`σ` supergradient proved on their named objects; the
stochastic joint fixed point and tuple identification not
claimed.**


Fix batch 1667 to 1781: Imports Stage 1770 for witness bridge. Headline gained degenerate restriction conjunct. Label PARTIAL.
## Composition update: Stages 1770 and 1771 imported

`deterministic_restriction_targets` states a Stage 1770
canonical joint equilibrium with derived coordinates, from
`witness_equilibrium` and `equilibrium_derived_coordinates`,
and a Stage 1771 dated joint equilibrium, from
`dated_joint_existence_PARTIAL`. Identification of the
stochastic economy with either deterministic tuple is OPEN:
the stochastic state is history-indexed, neither deterministic
tuple is, and its capital, labour and consumption paths are
supplied base fields. Label remains PARTIAL.
