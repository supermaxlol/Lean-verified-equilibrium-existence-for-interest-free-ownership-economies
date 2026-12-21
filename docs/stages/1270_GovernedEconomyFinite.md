# Stage 1270 — GovernedEconomyFinite

**Label: PARTIAL.** 16 declarations (6 definitions/structures,
10 theorems), each with `#print axioms`. Integrated in v2.31, compiled in the library;
CI compiles the integrated library. Manifest, lakefile and axiom-log entries
follow CI confirmation.

## Objective

Milestone 4 in full: Wave A (1247–1256) joined to Milestone 3
governance (1264–1269) in one finite-horizon loop, only the menu
of constitutions/access regimes, agenda, voting rule and payoff
channels as governance primitives. Release point.

## Shares-consistency join (route taken)

Stage 1266 backward induction takes `game.shares` as an interface;
Wave A generates shares. No free `shares_consistent` field is
assumed. `realisedGame game state` replaces the share interface by
`fun t => (state t).x`, so share consistency is definitional
(`shares_realised`, proved by `rfl`) and adoption tests compare
continuation payoffs at realised shares. The remaining join is the
named hypothesis `GovernedCompatibility`: a Wave A path (domain,
regime, derived step every date) whose constitution/access
successors are the backward-induction successors of the realised
game. This is design route (b) with route (a)'s realised-share
evaluation definitional; deriving compatibility from the menu alone
is not derived here and remains open.

## Results

- `governed_equilibrium_from_supplied_compatibility_path` (principal): validity + positive
  floors + compatibility ⇒ `GovernedEquilibrium` at the game
  horizon, governance path subgame-perfect for the realised game,
  Stage 1266 value-sum identity at realised shares.
- `governed_identification`: per-date `JointClearing` / `ClearsAt`
  / `Funding` (1256), spending equation, unit-cost price, Stage
  1254 viability floor, subgame perfection.
- `govSuccessor_witness`: adoption computation at full ownership —
  challenger adopted against status quo, kept thereafter, access
  unchanged (distribution channel reads constitution version).
- `governed_clearing_can_fail` (legacy name, not a clearing-failure
  proof): adoption moves the constitution; Stage 1253 median
  coalition refuses every distribution in `[3/4, 1]`, cited
  separately.
- `acceptance_tests_milestone3`: quantified legs of 1264–1269
  (menu multiplicity, backward induction, cycle + supermajority
  stability, safeguarded closure).
- `boundaries_milestone3` (NEGATIVE): agenda dependence, majority
  cycle, rule not chosen, safeguards amendable, median refusal.
- `governed_witness`: non-vacuity (below).

## Non-vacuity witness

Stage 1256 stationary witness economy (unit stocks, labour `1/4`,
compute quantity `1`, output `4`, full ownership) extended to a
two-constitution menu (distribution = constitution version,
majority rule, zero discount, horizon two). Challenger adopted at
date 0, clearing both dates, shares realised, all principal
hypotheses discharged. The concrete regime/domain/step computations
are adapted from Stage 1256's witness proof at the two-constitution
menu, since `equilibrium_witness` is existential and does not
identify the constitution.

## Supplied / derived

Supplied: parameters + validity, bounds + floors, menu, agenda,
rule, payoff channels, discount, initial state, compatibility
path. Derived: governed equilibrium, constitution/access path
(backward induction at realised shares), clearing, shares, values,
identification, viability floor.

## Not claimed

Existence for arbitrary menus/agendas; uniqueness; channel/rule
correctness; welfare; infinite-horizon or stochastic governance;
identity behind weights; metering truth.

## Risks for CI

- `govSuccessor_witness`: `simp [realisedGame, …]` unfolding of the
  structure-valued definition in payoff computation; `adoptStep`
  `if_pos`/`if_neg` component reduction; decisive-weight `simp`.
- Governance induction `show` defeq through `govPath`/`govPathFrom`
  pattern matching and `rw [← hih.1, ← hih.2]` matching.
- Witness: regime transport `hr1 := hr` by defeq across
  constitution-only state change; adapted Stage 1256 computations
  at `govMenu2` membership; `show` defeq for successor goals.
- Unused-import lint: all six imports used by qualified name or
  opened namespace.

## Stricter audit fix

`constant_governance_not_governed` is added.
The governed witness moves constitution at date one.
No governed equilibrium from the witness start stays constant.
`governed_clearing_can_fail` is relabelled as a legacy name.
Its statement proves adoption and median refusal.
It does not prove clearing fails.
Acceptance uses the renamed Stage 1264 theorem.
The median leg is cited separately. Status remains PARTIAL.


## Priority 2 hollow headline audit

Status: PARTIAL. The headline is a supplied, projection, consistency or bridge bundle where the name now says so.
It is not a derivation of the supplied objects.
Deriving those objects at one tuple, or proving the sharp form where a margin form is used, is OPEN.

## Backfill check (witness + NEGATIVE pair)

Pair already present; no formal addition made. Witness
`governed_witness` applies the headline
`governed_equilibrium_from_supplied_compatibility_path` by name at
the two-constitution witness economy (adoption at date 0/1,
compatibility discharged). NEGATIVE
`constant_governance_not_governed` is in the same witness model:
every governed equilibrium from the witness start adopts the
challenger at date one, so dropping the adoption/compatibility
successor condition in favour of constant governance fails there;
it does not prove clearing fails, and menu-only derivation of
compatibility remains OPEN. Qualified `#print axioms` lines: 17
(supersedes the count at the top of this note). Label unchanged:
PARTIAL, no upgrade.
