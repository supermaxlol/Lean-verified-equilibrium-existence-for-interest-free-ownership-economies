# Stage 872 — ProducedCapitalPath (perfect-foresight ownership economy with an input-output technology)

Status: PROVED

File: [`formal/ProducedCapitalPath.lean`](../../formal/ProducedCapitalPath.lean) (2 audited declarations; imports DynamicIntegratedEconomy). Status: **compiled** (0 errors, standard axioms only, no sorryAx).

## Why this stage

Stage 869 moved value across dates only by storing each good on its own. Here that diagonal storage is replaced by a general non-negative input-output matrix `A`. A household that puts the input bundle `k` into the technology at date `t` receives `∑ g', A g g' * k g'` units of good `g` at date `t + 1`. Goods can now be turned into other goods, so capital is produced at one date and used at the next. This is Step A of the self-reproducing economy plan.

## Proved

- **Existence (`produced_capital_equilibrium_exists`)**: for finite households, enterprises, goods and horizon, continuous quasi-concave preferences over whole consumption paths, compact convex non-negative output sets, a float `μ ∈ (0, 1)` and any non-negative `A`, there is a perfect-foresight equilibrium. Every enterprise maximises spot value. Every household maximises over all unbounded non-negative consumption, capital-input and share plans, with a budget at every date. Every goods market and every ownership market clears, and the terminal share price is zero. There is no loan, bond or forward contract.
- **Stage 869 as a special case (`diag_case`)**: `A = diag γ` gives the storage technology of Stage 869.

## Not claimed

- Removing outside endowments of produced goods (Stage 874), uniqueness, stability, efficiency, or an infinite horizon.
