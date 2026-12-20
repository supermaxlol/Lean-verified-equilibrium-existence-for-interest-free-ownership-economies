# Stage 963: TwoSaverMonotone (the two-saver share map is increasing and keeps shares in [0, 1])

Status: PROVED

File: [`formal/TwoSaverMonotone.lean`](../../formal/TwoSaverMonotone.lean) (10 audited declarations; imports Mathlib, `TwoSaverSplit`). Not compiled in this backfill round; no CI verdict in evidence.

The share map `g` of Stage 961, with `κ₁, κ₂ > 0`, `γ ≥ 0` and `0 ≤ λ ≤ 1`.

* `ratio_mono`: the saving-weighted share `κ₁ x / (κ₁ x + κ₂ (1 - x))` is increasing on `[0, 1]`.
* `g_mono`: `g` is increasing on `[0, 1]`.
* `g_mem`: `g` maps `[0, 1]` into `[0, 1]`.
* `g_cont`: `g` is continuous at every point of `[0, 1]`.
* `path_mem`, `path_up`, `path_down`: the share path `x_{t+1} = g(x_t)` stays in `[0, 1]`. It is
  increasing if its first step goes up, and decreasing if its first step goes down.

## Not claimed

The limit. That is Stage 964.

## Backfill audit

Witness: `g_mono_witness` applies `g_mono` by name at `κ₁ = 1 / 2`,
`κ₂ = 1 / 4`, `γ = 1`, `λ = 1 / 2`, comparing shares one quarter and
one half. NEGATIVE: `g_mono_NEGATIVE` drops the named hypothesis `hl0`
(`0 ≤ λ`) at the same saving fractions and issuance growth with
`λ = -3`; the share map then sends zero to one and one to zero, so it
is not increasing. Label: the formal header carries no explicit status
label, so the note label PROVED is retained and flagged as unmatched in
the header, not upgraded. Not compiled in this backfill round; no CI
verdict in evidence.
