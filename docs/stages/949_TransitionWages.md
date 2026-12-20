# Stage 949: TransitionWages (the transition with wages and one capital holder)

Status: PROVED

File: [`formal/TransitionWages.lean`](../../formal/TransitionWages.lean) (8 audited declarations; imports Mathlib, `TransitionEuler`, `PathResources`). Not compiled in this backfill round; no CI verdict in evidence.

Stages 945 to 948 describe a planner. This stage splits income. With `δ = 1` the gross return is
the marginal product, `R(K) = α A K^(α-1)`. One household holds all capital and earns `R(K) K`.
Every household earns its wage `ℓ i (1 - α) A K^α`.

* `rgross_one`: with `δ = 1`, `R(K)` is the marginal product.
* `capital_income`: the holder's capital income is `α A K^α`.
* `holder_saves`: the path of Stage 945 is the holder saving the share `β` of capital income,
  `K_{t+1} = β R(K_t) K_t`. This is the log-utility saving rule.
* `holder_euler`: the holder's consumption `(1 - β) R(K_t) K_t` meets the Euler equation
  `c_{t+1} = β R(K_{t+1}) c_t` at every date.
* `cons_split`: holder consumption plus all wages equals the planner's consumption `c_t`.
* `decentralised`: with the budgets of Stage 943, total household consumption at every date is
  `c_t`. So the split economy and the planner use the same resources along the whole path.

## Not claimed

That the other households are right not to save along the path. Stage 950 shows this fails when capital starts low.

## Backfill audit

Witness: `decentralised_witness` applies `decentralised` by name at
`α = β = 1 / 2`, `A = 2`, `K0 = 1`, two households with labour weights
`1 / 2` each, holder household zero, date zero. NEGATIVE:
`decentralised_NEGATIVE` drops the named hypothesis `hℓ` (labour weights
sum to one) at the same technology, patience and starting stock, with one
household of labour weight zero; total consumption then differs from
planner consumption. Label: the formal header carries no explicit status
label, so the note label PROVED is retained and flagged as unmatched in
the header, not upgraded. Not compiled in this backfill round; no CI
verdict in evidence.
