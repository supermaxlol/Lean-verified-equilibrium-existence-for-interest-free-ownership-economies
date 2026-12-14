# Stage 873 — FundedProducedPath (a constitutional fund inside the produced-capital path)

Status: PROVED

File: [`formal/FundedProducedPath.lean`](../../formal/FundedProducedPath.lean) (3 audited declarations; imports ProducedCapitalPath). Status: **compiled** (0 errors, standard axioms only, no sorryAx).

## Why this stage

Places a pass-through fund in every date budget of Stage 872. Household `i` pays the share `τ i ∈ [0, 1)` of its date wealth into the fund. The fund pays the pool out by evidence shares `σ i ≥ 0` with `∑ σ = 1`. This is Step B of the plan.

## Proved

- **Funded wealth identity (`fund_budget`)**: household `i`'s funded date wealth is `(1 - τ i) * W i t + σ i * ∑ k, τ k * W k t` for all prices and states. Date wealth is linear in endowments and founding stakes, so the funded budgets are the budgets of a pooled economy.
- **Balance (`fund_balanced`)**: the fund pays out exactly what it collects at every date.
- **Existence (`funded_equilibrium_exists`)**: a perfect-foresight equilibrium with the fund in every date budget, and goods markets clearing on the original endowments.

## Not claimed

- A fund that keeps reserves across dates, or contribution rates that vary by date.
