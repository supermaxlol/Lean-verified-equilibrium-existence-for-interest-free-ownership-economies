# Stage 715 — ImpactBound

Status: PARTIAL

File: [`formal/ImpactBound.lean`](../../formal/ImpactBound.lean). Axiom audits: 4 qualified `#print axioms` (`ImpactBound.exists_opt`, `ImpactBound.rate_band`, `ImpactBound.rate_band_witness`, `ImpactBound.rate_band_hW0_drop_NEGATIVE`); `evidence/axioms/ImpactBound.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 2, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round. (This note previously said PROVED; the file header label is PARTIAL, and the note now matches it.)

C1: how far the rate moves under small price impact (708's open item).

## Results
1. `obj_eq`, `exists_opt`: closed form of 708's objective; an optimal rate exists on [0,1].
2. `rate_band`: for `0 < W ≤ 1` every optimal rate satisfies `1/2 ≤ κ* ≤ 1/2 + W/8`. As price impact vanishes the rate tends to the price-taking 1/2, at most linearly in W.

## Witness and NEGATIVE

`rate_band_witness`: at `W = 1`, `exists_opt` supplies an optimal `κ ∈ [0, 1]`, `rate_band` applied by name puts it in `[1/2, 1/2 + 1/8]`, and `obj 1 (1/2) = 3/8` by `obj_eq`. `rate_band_hW0_drop_NEGATIVE`: same objective at `W = 0`, `κ = 0`; `hW1`, `hκ`, optimality retained (objective identically `0`), named `hW0 : 0 < W` dropped, and `1/2 ≤ κ` fails, so the band conclusion fails.

Limits (actual): log utility, one period, linear price impact, `0 < W ≤ 1`; general utility, general impact functions and multiple periods are not claimed (header). The file header label is PARTIAL; this note previously said PROVED and now matches the header.
