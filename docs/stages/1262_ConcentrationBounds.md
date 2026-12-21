# Stage 1262 — ConcentrationBounds

**Label: PARTIAL.** Bounds on top share and Herfindahl index along the
joined share path (Stages 1257/1259) from a share floor, patience gaps
and vote caps. Index is Stage 1083 `CaptureConcentration.herf` only;
Stage 422 `hhi` and Stage 881 `herf` bridged, not redefined.

## Results

- `herf_eq_hhi`, `herf_eq_reciprocal`: three definitions agree.
- `floor_bounds_top`: floor `f` for all holders ⇒ every share and
  `herf` at most `1 - (card I - 1) * f`; `herf ≥ 1 / card I`
  (Stage 1083 cited). Floor is a named hypothesis (grant Stages
  1259/1260, levy Stage 1261 — not yet drafted at writing, so no
  import; deviation from design's exact-import list recorded).
- `patience_gap_rate`: ratio bound from Stage 1259
  `ratio_step_joined`, plus explicit lower bound on a positive
  holder's share along the path.
- `herf_tendsto_one`: unique patience maximum ⇒ `herf → 1` (new
  statement; share limits Stage 1259).
- `cap_bounds_vote_not_shares` (NEGATIVE): cap holds, no decisive
  singleton, yet top share `3/5 > 1/2`, `herf = 11/25 > 1/4`
  (Stage 1231 exhibit). Vote caps do not bound cash-flow
  concentration.
- `cap_holds_pathwise_joined`: pathwise floor + Stage 1231
  cap/quota inequality ⇒ no decisive singleton at capped weights
  any date; no decisive singleton at raw shares ⇒ `herf ≤ q`
  (Stage 1229).
- `cap_breaks_joined`: converse — full pro rata unique maximum,
  eventually decisive and `herf > q` for any `q < 1`.
- `no_exact_herf_recursion` (NEGATIVE): Stage 881 `macro_not_exact`
  in `herf` vocabulary; bounds only, no exact index recursion.
- `bounds_regressions`: 1083/1229 restated; Stage 422 turnover bound
  stated and distinguished (different dynamics, not applied).
- `concentration_witness` (non-vacuity): Fin 3 cap exhibit computed;
  Fin 2 floor instance `![9/10, 1/10]`, `f = 1/10`, bounds evaluated,
  `herf = 41/50`.

## Supplied vs derived

Derived: floor→top/herf join, ratio/top lower bound, `herf → 1`,
pathwise cap transport form, quota-break eventual form.
Supplied/named: share floor itself and its derivation (1259–1261),
cap/quota inequality, identity assignment behind caps, date-varying
rule/rate (open, inherited from 1259).

## Not claimed

Cap decentralises control; exact concentration recursion; verified
identities; welfare ranking.

Draft, not compiled; CI compiles the integrated library. Manifest/lakefile/axiom-log
entries follow CI confirmation.

## Stricter audit fix

`herf_tendsto_one_witness` and `cap_holds_pathwise_joined_witness` apply their headlines at explicit numbers. `floor_bounds_top_hf_necessary` drops `hf`. The top and index bounds fail. Status remains PARTIAL.

Check-first backfill: witness+NEGATIVE pair already present (headline witnesses applying `herf_tendsto_one` / `cap_holds_pathwise_joined` by name, `concentration_witness` applying `floor_bounds_top`; `floor_bounds_top_hf_necessary` dropping `hf` in the same two-holder model). No formal change this round; label remains PARTIAL, no upgrade.
