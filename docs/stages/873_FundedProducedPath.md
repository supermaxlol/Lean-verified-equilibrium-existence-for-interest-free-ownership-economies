# Stage 873 — FundedProducedPath (a constitutional fund inside the produced-capital path)

Status: PROVED

File: [`formal/FundedProducedPath.lean`](../../formal/FundedProducedPath.lean) (5 audited declarations; imports ProducedCapitalPath). Status: **not compiled in this backfill round** — no local compile was run and no CI verdict is in evidence here; qualified `#print axioms` lines are present for the audited declarations, but their audit output is not in evidence.

## Why this stage

Places a pass-through fund in every date budget of Stage 872. Household `i` pays the share `τ i ∈ [0, 1)` of its date wealth into the fund. The fund pays the pool out by evidence shares `σ i ≥ 0` with `∑ σ = 1`. This is Step B of the plan.

## Proved

- **Funded wealth identity (`fund_budget`)**: household `i`'s funded date wealth is `(1 - τ i) * W i t + σ i * ∑ k, τ k * W k t` for all prices and states. Date wealth is linear in endowments and founding stakes, so the funded budgets are the budgets of a pooled economy.
- **Balance (`fund_balanced`)**: the fund pays out exactly what it collects at every date.
- **Existence (`funded_equilibrium_exists`)**: a perfect-foresight equilibrium with the fund in every date budget, and goods markets clearing on the original endowments.

## Not claimed

- A fund that keeps reserves across dates, or contribution rates that vary by date.

## Witness and NEGATIVE (backfill)

Added in this backfill round: concrete `stage873WitnessFund` (`τ = fun _ => 1/2`, `σ = fun _ => 1` on `Unit`) and `funded_equilibrium_exists_witness` applying `funded_equilibrium_exists` by name to Stage 872's `stage872WitnessEconomy` and that fund; `pool_sum_NEGATIVE` retains `τ_nonneg`, `τ_lt_one`, `σ_nonneg`, dropping the single named field `σ_sum : ∑ i, σ i = 1` (`σ = fun _ => 2`), where pool conservation fails at wealth `fun _ => 2` (pays out `3 ≠ 2`). Qualified `#print axioms` lines added for both new theorems (audited count 3 → 5; the witness-fund definition is not an audited declaration). No existing statement was weakened or changed. **Label mismatch flagged:** the formal header carries no `Status:` label, so the note label **PROVED** cannot be aligned to a formal-header label; it is left unchanged and not upgraded.
