# Stage 1280: StochasticInfinite

**Label: PARTIAL.** Infinite-horizon limit of Stage 1278, by the
Stage 1271 coherence route: one clearing pair per dated economy,
chosen once, restrictions coherent by construction; compactness
used only for the diagonal subsequence and closed-graph limit
preservation. No infinite-dimensional fixed-point theorem.

**Name collision (integration action required).** An older module
`formal/StochasticInfinite.lean` (Stage 739, planner/Bellman
contraction and greedy policy) already exists. This draft is in
namespace `StochasticCRRAInfinite`; one of the two files must be
renamed at integration. Planner optimality is not equilibrium
existence, and the two claims must not be confused.

## Declarations (10)

- `InfiniteEquilibrium` — dated price/excess paths, simplex,
  excess selection, nonpositivity, floor-regime split per date;
  no terminal field.
- `finite_family_coherence` — fixed per-date selection (Stage
  1278 existence) assembles into one infinite path; horizon
  restrictions agree at common dates.
- `stochastic_infinite_exists` (main) — per-date validity plus
  uniform-in-date cap/endowment bounds give an infinite
  equilibrium with prices in `[0,1]` and excess uniformly bounded
  by `2 * card I * B`. Uniformity is spent on the bound, named.
- `diagonal_subsequence` — uniformly bounded paths have a
  subsequence converging at every date (product compactness).
- `clearing_preserved_under_limit` — Stage 1278 closed graph:
  limits of clearing pairs clear at a fixed economy.
- `transversality_leg` — bounded positions discounted at rate in
  `[0,1)` vanish (Stage 1272 squeeze, dated form).
- NEGATIVE `horizon_dependence_breaks_coherence` — two distinct
  demand selections at one clearing price (Stage 1278
  `existence_not_uniqueness`); horizon-parity selection alternates,
  coherence fails. Coherence has content.
- NEGATIVE `limit_not_stationary` -- the capital path `K t = t` is unrelated to the equilibrium in `limit_not_stationary`. It does not show that the equilibrium clears along that path. No stationary law is manufactured.
- `finite_regression` — restriction to dates `≤ T` is Stage
  1278-form clearing at each date; selection non-uniqueness named.
- `infinite_witness` — non-vacuity: Stage 1278 witness economy
  every date, `B = 5` checked with numbers, explicit constant
  clearing path, excess exactly zero; all main-theorem hypotheses
  discharged.

## Supplied vs derived

Supplied: dated economies `E : ℕ → Economy S I`, per-date validity,
uniform bound `B`. Derived: coherence, infinite existence with
uniform excess bound, diagonal extraction, limit preservation,
transversality leg. Not claimed: intertemporal budget linkage
across dated economies (1279 derives one date's context; joining
dates by budgets is not modelled), uniqueness, stationarity or
invariant law, welfare.

## Built on

Stage 1278 `stochastic_crra_equilibrium_exists`,
`excessDemand_values`, `excessDemand_closedGraph`,
`existence_not_uniqueness`, `crra_witness`, `witnessEconomy`,
`demandOf`; Stage 1271 coherence route; Stage 1272 transversality
squeeze; Stage 739 planner module as regression note only.
Imports trimmed to `StochasticFiniteCRRA` (1271/1272 enter as
route/prose, avoiding unused-import lint).

## Risks

Integrated in the library. Main fix-forward spots:
`IsCompact.tendsto_subseq` argument/result shape and
`tendsto_pi_nhds` direction in `diagonal_subsequence`;
`IsClosed.mem_of_tendsto` argument order in
`clearing_preserved_under_limit`; anonymous-constructor flattening
in `InfiniteEquilibrium` exhibits and `existence_not_uniqueness`
destructuring; `norm_num [witnessEconomy]` unfolding for the floor
leg; `nlinarith` closing the uniform excess bound. Manifest,
lakefile root (after rename decision) and axiom-log entries
follow CI confirmation.

## Priority 1 and 3 fix

NEGATIVE replaced. `limit_not_stationary` now uses alternating demand selections inside one infinite equilibrium. The allocation path is not constant. No unrelated capital path is used. Status remains PARTIAL.

## Backfill check

Witness pair check: `infinite_witness` already applies the
headline `stochastic_infinite_exists` by name at the witness
economy with `B = 5`, so no new witness was added. The
existing NEGATIVEs did not drop a single named hypothesis of
the headline. New `hB_necessary_same_model`: the witness
economy with cap `M = t` at date `t` is valid at every date,
so `hV` holds, and only `hB` fails, since no real `B` bounds
every cap. Date-by-date clearing is not denied. Qualified
`#print axioms` on the new theorem; 11 declarations.
Status remains PARTIAL; intertemporal budget linkage,
uniqueness and stationarity remain not claimed.
