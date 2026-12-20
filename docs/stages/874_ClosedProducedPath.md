# Stage 874 — ClosedProducedPath (equilibrium with zero outside endowments)

Status: PROVED

File: [`formal/ClosedProducedPath.lean`](../../formal/ClosedProducedPath.lean) (8 audited declarations and two concrete economy definitions; imports ProducedCapitalPath). This backfill edit was not compiled and no CI verdict for it is in evidence.

## Why this stage

Stage 872 assumed strictly positive outside endowments of every good at every date. Here outside endowments may be zero, at every date and for every good. The only primitive inflow left is enterprise operating capacity `Y`, owned through founding stakes. This is Step C of the plan.

## Proved

- **Perturbed economies (`perturb_budRHS`, `wealth_pos`)**: adding `1/(n+1)` of every good to every endowment gives a Stage 872 economy. Under a survival condition (at every date some enterprise can produce a strictly positive amount of every good), every household's wealth is strictly positive, because each holds a positive founding core stake in every enterprise.
- **Uniform bound (`uniform_bound`)**: the perturbed equilibria lie in one compact set that does not depend on `n`.
- **Limit (`opt_limit`, `seq_limit`)**: a convergent subsequence exists. Clearing, enterprise optimality, non-negativity and budgets pass to the limit. Household optimality passes by a shrinking argument: a plan meeting the limit budget is shrunk toward zero, it was affordable along the sequence, and continuity of utility lets the shrink factor go to one.
- **Existence (`closed_equilibrium_exists`)**: the closed economy has a perfect-foresight equilibrium with produced capital, shares at most one and strictly positive household wealth.

## Not claimed

- The economy does not start from nothing: enterprise capacity `Y` is a primitive. The horizon is finite. Uniqueness is not claimed.

## Witness and NEGATIVE

- `closed_equilibrium_exists_witness` gives a concrete economy.
  It is `closedWitnessEconomy`.
  There is one household, one enterprise and one good.
  The horizon has two dates.
  Utility is linear in consumption at the two dates.
  Endowments are zero everywhere.
  Enterprise output lies between `0` and `1`.
  Strict quasi-concavity and survival both hold.
  The headline is applied by name.
- `closed_equilibrium_exists_NEGATIVE` uses `closedZeroEconomy`.
  It differs only by zero enterprise output.
  This drops the named survival hypothesis `hsurv`.
  Terminal share price, output and endowments are zero.
  So terminal wealth is zero, not positive.
  The full headline conclusion is false.
