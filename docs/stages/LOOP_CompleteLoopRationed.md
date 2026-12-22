# Production when compute capacity binds

Module: `CompleteLoopRationed.lean`. Label: **PROVED**. Author: Shehzad Ahmed.

Output is `outR K = min (outY K) (capY K)`: compute at unit-cost demand below the switch, at total
capacity above it. Resources `resR K = (1 - δ) K + α outR K`.

| Result | Content |
| --- | --- |
| `clearQ`, `outR_market` | The compute market's clearing quantity (B1) is `min (computeAt K) capacity`, and `outR` is output at that quantity. |
| `compute_share` | At the market price compute is paid its output share `γ outR` (Stage 1247 `clearing_identities`). |
| `resR_props` | `resR` is positive, increasing, continuous and falls per unit of capital. |
| `rationed_equilibrium` | CRRA owners in equilibrium forever on rationed output; at every date the compute market clears at the date's price, compute is paid its share, the rent is nonnegative and positive exactly when capacity binds, and it pays a Stage 1139 project's upkeep exactly when it covers it (W4). |
| `rationed_chain_closes` | The milestone chain on one path with rationed output: institution under disturbances, evidence, recognition, escrow by share, levy, wages, compute at the market price, rent, shares, governance, capital law, goods balance with compute paid at the market price. |
| `rationed_witness`, `rationed_chain_witness` | `witY` (capacity 16), curvature 2, band `[1/64, 256]`; capacity binds inside the band (positive rent at capital 256). |
| `pinned_price_fails_in_band_NEGATIVE` | At capital 256 there is no clearing at unit cost, so unrationed output is not feasible there. |
