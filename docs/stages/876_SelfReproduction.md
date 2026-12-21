# Stage 876 — SelfReproduction (the physical and price core of a reproducing economy)

Status: PROVED

File: [`formal/SelfReproduction.lean`](../../formal/SelfReproduction.lean) (9 audited declarations; imports Mathlib only). This backfill edit was not compiled and no CI verdict for it is in evidence.

## Why this stage

Asks when an economy can reproduce itself. The only things given are the technology `(A, l)`, labour in each period, and one initial stock of goods. Nothing else enters from outside. This is Step D of the plan.

## Proved

- **Gross output (`leontief_solution`)**: if `A` is productive, every non-negative consumption `c` has a non-negative gross output `x = A x + c`. It is built as the limit of the increasing iteration `u (n+1) = A u n + c`.
- **Reproduction (`reproduction_path`)**: with that `x` as the single initial stock, the economy reproduces itself forever. Each date splits `x` into inputs `A x` and consumption `c`, and next period's output is again `x`.
- **Ownership prices (`ownership_prices`, `owner_receipt`)**: if `(1 + π) A` is productive by rows, there are non-negative prices with `p j = (1 + π) (p A) j + w l j`. Owners receive exactly `(1 + π)` times their advance. The return `π` is a residual claim on output, not a contracted payment. `π = 0` gives zero-surplus prices.
- **Failure boundary (`no_reproduction`, `no_reproduction_one_good`, `one_good_stock`)**: if some row vector `q` has `q A ≥ q` and `q · c > 0`, no non-negative `x` meets `x = A x + c`. A one-good economy with `A = 1` cannot reproduce any positive consumption.

## Not claimed

- Household optimisation along the reproduction path, balanced growth at a positive rate, or uniqueness of the stationary state.

Update (Stage 1109): household optimisation along the reproduction path and uniqueness of the stationary state are now PROVED for the one-good produced-capital economy at the patient saving share. Balanced growth at a positive rate stays OPEN.

## Batch H 600 to 899

reproduction_witness_composition applies leontief_solution and ownership_prices at one good with coefficient 1 / 2. unit_coefficient_no_reproduction_NEGATIVE names the coefficient 1 boundary in the same model.
