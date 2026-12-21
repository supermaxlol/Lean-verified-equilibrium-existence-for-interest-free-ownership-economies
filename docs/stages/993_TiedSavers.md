# Stage 993: TiedSavers (no borrowing with several most patient households: the path the shares take)

Status: PROVED

File: [`formal/TiedSavers.lean`](../../formal/TiedSavers.lean) (17 audited declarations; imports Mathlib, `ManySaverReduce`). Not compiled in this backfill round; no CI verdict in evidence.

Under the no-borrowing limit, the stationary state of Stage 908 has only the most patient
households saving. The others save nothing. Stage 919 showed that when several households tie at
the top patience the split of capital among them is not pinned down, and Stage 930 showed that
there is then a continuum of resting ownership splits, one for each way the tied households
divide their saving. Neither stage says which split a path reaches.

This stage follows the share path when a set `P` of tied households all save the same fraction
`k > 0` and everyone else saves nothing (Stage 909's map with `κ_i = k` on `P`, `κ_i = 0` off
`P`). Write `θ = (1 + λγ)/(1 + γ)`, `f = (1 - λ)γ/n/(1 + γ)` (the floor),
`S* = θ + |P| f` and `e = S*/|P|`.

* `tie_mass`, `tie_step_out`, `tie_step_in`: one step. A household outside `P` holds exactly the
  floor `f` after one step. A household in `P` moves to `θ s_i / S_P + f`, where `S_P` is the
  share held by `P`.
* `tie_step_mass`: after one step `P` holds exactly `S*`, whatever it held before (if positive).
* `tie_path_pos`, `tie_path_mass`: so `P` holds `S*` at every date from date one on.
* `tie_exact`: for `i` in `P`, `x_{t+1,i} - e = (θ/S*)^t (x_{1,i} - e)`. The path is exactly
  geometric.
* `tie_converges`: with `γ > 0` and `λ < 1`, every household in `P` tends to the equal share `e`.
* `tie_out_floor`: every household outside `P` holds `f` at every date from date one.
* `tie_fixed_unique`: with `γ > 0` and `λ < 1` this is the only resting split with `S_P > 0`.
* `tie_continuum`: with `λ = 1` every split held only by `P` is a resting split. So the
  continuum of Stage 930 appears at `λ = 1` even with equal saving fractions.

So once the tied households save at the same rate, the model does say where ownership goes: to
an equal split among them, at the geometric rate `θ/S* < 1`, with everyone else at the floor.
The indeterminacy of Stage 930 comes from unequal saving fractions among the tied households,
which Stage 919 leaves open, or from `λ = 1`.

## Not claimed

That the tied households save at the same rate along a transition. The saving fractions are taken
as given, not derived from one price path. Unequal fractions among the tied set.

## Builds on

Stage 967 (`ManySaverReduce`, imported), Stage 908 (`StationaryHolder`), Stage 909
(`ConstrainedShares`), Stage 919 (`TopTieSplit`) and Stage 930 (`TieContinuum`).

## Backfill audit

Witness: `tie_converges_witness` applies `tie_converges` by name with
both households tied (`P` is everyone) saving `1 / 2`, `γ = 1`,
`λ = 0`, starting split `![1, 0]`, household `0`: its share tends to
the equal share. NEGATIVE: `tie_converges_NEGATIVE` drops the named
hypothesis `hl1` (`lam < 1`) in the same model with `λ = 1`; the path
stays at `![1, 0]`, household `0` keeps share `1` against an equal
share of `1 / 2`, and the conclusion fails.
Label: the formal header carries no explicit status label, so the note
label PROVED is retained and flagged as unmatched in the header, not
upgraded. Not compiled in this backfill round; no CI verdict in
evidence.
