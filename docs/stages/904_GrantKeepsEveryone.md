# Stage 904 — GrantKeepsEveryone (the equal grant keeps every household in)

Status: PROVED

File: [`formal/GrantKeepsEveryone.lean`](../../formal/GrantKeepsEveryone.lean) (5 audited declarations; imports Mathlib, `NoGrantConcentration`). Status: **not compiled in this backfill evidence; no CI verdict**.

Label check (backfill): the formal header carries no PROVED/PARTIAL/NEGATIVE label, so the note label **PROVED** above is retained unchanged and flagged as a header/note mismatch; it is not upgraded.

Stage 903 showed that without the grant (`λ = 1`) a less patient household's share goes to zero.
Here any grant at all (`λ < 1`, `γ > 0`) stops that, whatever the patience weights.

* `floor_pos`: the Stage 885 floor `(1 - λ)γ / n / (1 + γ)` is strictly positive.
* `not_vanish`: no household's share converges to zero.
* `grant_contrast`: for the same patience weights and start, `λ = 1` sends the less patient
  share to zero, while every `λ < 1` keeps it above the floor from date 1 on.

## Not claimed

Where the shares settle with unequal patience and three or more households.

## Backfill witness and NEGATIVE

`grant_contrast_witness` applies `grant_contrast` by name at `Fin 2`, `γ = 1`, `lam = 1 / 2`, patience `1 / 2` against `1`, equal initial shares `1 / 2`. `grant_contrast_NEGATIVE` drops the single named hypothesis `hl1` (`lam < 1`) in the same model with `lam = 1`, where the conclusion is a statement conjoined with its own negation. No existing statement was changed or weakened. Not compiled in this evidence; no CI verdict.
