# Stage 959: SolowBridge (the optimal path is a fixed-share path)

Status: PROVED

File: [`formal/SolowBridge.lean`](../../formal/SolowBridge.lean) (5 audited declarations; imports Mathlib, `SolowConverge`, `TransitionPath`). Not compiled in this backfill round; no CI verdict in evidence.

Stage 945 solved the optimal path when capital wears out fully (`δ = 1`). Stages 951 and 952 studied
paths that invest a fixed share `s` of output. The two meet here.

* `step_eq`: with `δ = 1` and `s = αβ`, one step of the fixed-share rule is one step of the optimal
  path.
* `path_eq`: the two paths agree at every date.
* `rest_eq`: their rest stocks agree, `K_s = K*`.

So the optimal path of Stage 945 invests the share `αβ` of output at every date, and Stage 952's
convergence covers it as a special case.

## Not claimed

That a fixed share is optimal when `δ < 1`. It is not, in general.

## Backfill audit

Witness: `path_eq_witness` applies `path_eq` by name at `α = β = 1 / 2`,
`A = 2`, `K0 = 1`, for every date. NEGATIVE: `path_eq_NEGATIVE` drops the
named condition `δ = 1` (full depreciation, built into `path_eq` rather
than a hypothesis binder — `path_eq` has no hypothesis binders) at the
same capital share, productivity, patience, share `αβ` and starting
stock, with depreciation one half; the paths already differ after one
step (one versus one half). Label: the formal header carries no explicit
status label, so the note label PROVED is retained and flagged as
unmatched in the header, not upgraded. Not compiled in this backfill
round; no CI verdict in evidence.
