# Stage 721 — GreatestProfile

Status: PARTIAL

File: [`formal/GreatestProfile.lean`](../../formal/GreatestProfile.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 1 clean audit, no sorryAx; 2 linter warnings, not errors).

Closes 707's "greatest foreseen profile: symmetric, PROVED ON PAPER only".

## Results
1. `refl_low`, `refl_high`: reflecting favourites and the median candidate (`t ↦ 1 − t`, `m ↦ 1 − m`) swaps the
   lower and upper median conditions.
2. `fwd`, `bwd`: τ is foreseen for the reflected favourites `1 − fav(1 − τ)` iff `1 − τ` is foreseen originally.
3. `greatest_foreseen`: with monotone favourites in [0,1] and fixed weights, a foreseen profile exists that lies
   above every foreseen profile. Together with 707, the foreseen set has a least and a greatest element.

## Witness / NEGATIVE backfill (check-first)

Label aligned to the file header: PARTIAL (this note previously said PROVED; mismatch flagged, no label upgrade).
`greatest_foreseen_witness` applies `greatest_foreseen` by name on `Unit` with constant favourites `fav = 1 / 2` and unit weight `wc = 1` (mirroring 707).
`greatest_foreseen_hmono_drop_NEGATIVE` drops the named hypothesis `hmono` with `fav τ = if τ () < 1 / 2 then 1 else 0`, retaining `hw` and `hI`; no profile is foreseen, so the greatest-profile conclusion fails.
Added this round and not yet compiled; the qualified `#print axioms` audits for both new declarations are in the file but their output is not yet in evidence.
