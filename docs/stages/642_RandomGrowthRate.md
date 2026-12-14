# Stage 642 — RandomGrowthRate

Status: PROVED

File: [`formal/RandomGrowthRate.lean`](../../formal/RandomGrowthRate.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 4 clean audits, no sorryAx; 5 linter warnings, not errors).

**Closes:** stage 522's stated limit. With output varying across states and incomplete pooling, 522 proved only bounds; "the exact rate is then a growth rate of a product of random matrices."

## Model

In state `s = ω n`, savings follow

`S_{n+1,k} = g_s(k) S_{n,k} + e_s(k) ∑ S_n`.

`link522` shows this is stage 522's step, with `g = own` and `e = common`.

## Results

- **`share_step`:** the shares `x_n = S_n / ∑ S_n` follow stage 531's `next`.
- **`tot_step`:** the total grows by the factor `Γ_s(x_n) = ∑_k (x_n(k) g_s(k) + e_s(k))`.
- **`rate_gap`** (every path, any dependence): `log ∑ S_n − ∑_{t<n} log Γ_{ω t}(X_t)` stays bounded, where `X` is stage 640's stationary share process. The proof combines share forgetting (611/640) with `logΓ_close`, which bounds `|log Γ(x) − log Γ(y)|` by `(G/ε) ∑ |x − y|`.
- **`average_ae`:** if the states are stationary and ergodic, the time average of `log Γ_{ω t}(X_t)` tends to `Λ = E[log Γ_{ω 0}(X_0)]` almost surely. This uses stage 635's ergodic theorem; `log Γ` lies in `[log ε, log D]`.
- **`growth_rate`:** almost surely, every savings path grows at the exact rate `log(∑ S_n)/n → Λ`, whatever its starting distribution.

So the rate stage 522 left open is the top Lyapunov exponent of `diag(g_s) + e_s 1ᵀ`, and it equals `Λ`.

## Hypotheses

- **Stage 612 `Bounds`:** in particular `common ≥ ε > 0` in every state, which needs `τ > 0` or positive surplus shares.
- **Floor at time 0:** shares start above the floor `ε / D`. The floor holds automatically from time 1 onward.
- **Measurability:** `ω ↦ log Γ_{ω 0}(X_0)` is measurable. This is routine and is assumed rather than proved.

**Not claimed:** a closed form for `Λ`.
