# Stage 642 — RandomGrowthRate

Status: PARTIAL (aligned to the `formal/RandomGrowthRate.lean` file header, which says PARTIAL; this note previously said PROVED — label mismatch flagged)

File: [`formal/RandomGrowthRate.lean`](../../formal/RandomGrowthRate.lean). Axiom audits: 6 qualified `#print axioms` (`RandomGrowthRate.rate_gap`, `RandomGrowthRate.average_ae`, `RandomGrowthRate.growth_rate`, `RandomGrowthRate.link522`, `RandomGrowthRate.rate_gap_witness`, `RandomGrowthRate.rate_gap_hstep_drop_NEGATIVE`); `evidence/axioms/RandomGrowthRate.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first four, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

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

Limits (actual): `rate_gap` assumes stage-612 `Bounds` (in particular a common contribution of at least `ε > 0` in every state), starting shares above the floor `ε / D`, a positive savings path and the savings step `hstep`; `average_ae`/`growth_rate` additionally assume a stationary ergodic state law and measurability of `ω ↦ log Γ_{ω 0}(X_0)`, which is assumed, not proved. No closed form for `Λ` is claimed.

## Witness and NEGATIVE

Added in this round (none was present), for the headline `rate_gap`. `rate_gap_witness`: one household (`Fin 1`), one state (`Unit`), `g = 0`, `e = 1`, `Bounds` with `G = 0`, `ε = 1`, `D = 1`, growth factor `Γ = 1`, constant savings path `S n = 1`; headline applied by name. `rate_gap_hstep_drop_NEGATIVE`: same `g`, `e`, bounds, starting shares and window sequence, positivity and floor retained, named hypothesis `hstep` dropped via `S n = Real.exp n` (already `exp 1 ≠ 1` at `n = 0`); the normalised gap is constantly `1` for `n ≥ 1`, so the conclusion fails. The singleton model checks non-vacuity of `rate_gap` and the necessity of `hstep`; it does not instantiate the ergodic conclusions `average_ae`/`growth_rate` or the stage-522 link `link522`.
