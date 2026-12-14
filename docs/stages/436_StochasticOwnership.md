# Stage 436: ownership over two uncertain dates under alternative rules

Status: PROVED

File: [`formal/StochasticOwnership.lean`](../../formal/StochasticOwnership.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 5 clean audits).

## Setup
- The economy has 3 households. The top holder starts with share 1/2.
- Two dates. Each date is Good (issuance rate γ = 1) or Bad (γ = 1/2), so there are four paths.
- Three rules for allocating new units, using the share law of stage 435: equal split (`lam = 0`), mixed (`lam = 1/2`) and pro rata (`lam = 1`).
- Every share below is computed exactly.

## Top holder's share after two dates

| Path | Equal split (`lam = 0`) | Mixed (`lam = 1/2`) | Pro rata (`lam = 1`) |
|---|---|---|---|
| GG | 3/8 | 41/96 | 1/2 |
| GB | 7/18 | 7/16 | 1/2 |
| BG | 7/18 | 7/16 | 1/2 |
| BB | 11/27 | 97/216 | 1/2 |

## Share of a household that starts with nothing

| Path | Equal split (`lam = 0`) | Mixed (`lam = 1/2`) | Pro rata (`lam = 1`) |
|---|---|---|---|
| GG | 1/4 | 7/48 | 0 |
| GB | 2/9 | 1/8 | 0 |
| BG | 2/9 | 1/8 | 0 |
| BB | 5/27 | 11/108 | 0 |

## What the example shows
- Pro rata freezes concentration on every path, and a household that starts with nothing stays at zero.
- Any `lam < 1` lowers concentration on every path (`deconcentrates`). It falls faster after Good dates.
- Paths GB and BG give the same shares: the order of the shocks does not matter here.
- Payout and loss accounting for the same economy is in stage 434.
- The numbers are an illustrative fixture, not data about any real economy.
