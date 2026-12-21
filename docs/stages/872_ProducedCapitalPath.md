# Stage 872 — ProducedCapitalPath (perfect-foresight ownership economy with an input-output technology)

Status: PROVED

File: [`formal/ProducedCapitalPath.lean`](../../formal/ProducedCapitalPath.lean) (4 audited declarations; imports DynamicIntegratedEconomy). Status: **not compiled in this backfill round** — no local compile was run and no CI verdict is in evidence here; qualified `#print axioms` lines are present for the audited declarations, but their audit output is not in evidence.

## Why this stage

Stage 869 moved value across dates only by storing each good on its own. Here that diagonal storage is replaced by a general non-negative input-output matrix `A`. A household that puts the input bundle `k` into the technology at date `t` receives `∑ g', A g g' * k g'` units of good `g` at date `t + 1`. Goods can now be turned into other goods, so capital is produced at one date and used at the next. This is Step A of the self-reproducing economy plan.

## Proved

- **Existence (`produced_capital_equilibrium_exists`)**: for finite households, enterprises, goods and horizon, continuous quasi-concave preferences over whole consumption paths, compact convex non-negative output sets, a float `μ ∈ (0, 1)` and any non-negative `A`, there is a perfect-foresight equilibrium. Every enterprise maximises spot value. Every household maximises over all unbounded non-negative consumption, capital-input and share plans, with a budget at every date. Every goods market and every ownership market clears, and the terminal share price is zero. There is no loan, bond or forward contract.
- **Stage 869 as a special case (`diag_case`)**: `A = diag γ` gives the storage technology of Stage 869.

## Not claimed

- Removing outside endowments of produced goods (Stage 874), uniqueness, stability, efficiency, or an infinite horizon.

## Witness and NEGATIVE (backfill)

Added in this backfill round: concrete `stage872WitnessEconomy` (`I = J = G = Unit`, `T = 1`, `U _ c = c 0 ()`, unit endowments/founding stake, `A = fun _ _ => 1/2`, `μ = 1/2`, `Y _ _ = {0}`) and `produced_capital_equilibrium_exists_witness` applying `produced_capital_equilibrium_exists` by name to it; `pf_bounded_NEGATIVE` is the same economy dropping the single named hypothesis `hM : 0 ≤ M` of `PFHorizonEconomy.pf_bounded` (`M = -1`), where no plan lies in `hhBud (-1)`. Qualified `#print axioms` lines added for both new theorems (audited count 2 → 4; the witness-economy definition is not an audited declaration). No existing statement was weakened or changed. **Label mismatch flagged:** the formal header carries no `Status:` label, so the note label **PROVED** cannot be aligned to a formal-header label; it is left unchanged and not upgraded.
