# Stage 877 — ReproducibleFundedEconomy (joining the funded closed equilibrium and reproduction)

Status: PARTIAL

File: [`formal/ReproducibleFundedEconomy.lean`](../../formal/ReproducibleFundedEconomy.lean) (6 audited declarations and two concrete definitions; imports ClosedProducedPath, FundedProducedPath, HawkinsSimon, SelfReproduction). This backfill edit was not compiled and no CI verdict for it is in evidence.

## Why this stage

Stages 872 to 876 were proved one by one. This stage states them together for one technology `A`.

## Proved

- **Fund in the closed economy (`fund_wealth`, `fund_balancedC`)**: the Stage 873 fund pools the date-0 stock and the founding stakes of the Stage 874 economy. Each household's wealth obeys the funded identity, and the fund balances.
- **Bridge (`productive_bridge`)**: Hawkins–Simon productivity of `A` gives the productivity used in Stage 876.
- **Joined statement (`joined_economy`)**: for one productive `A`, (I) the funded closed economy has an equilibrium with the funded wealth identity and a balanced fund; (II) `1 - A` is invertible with a non-negative inverse, and quantities and prices are unique; (III) every non-negative consumption has a reproducing gross output.

## Not claimed

- That the equilibrium path of (I) is the reproduction path of (III). This is the main open item.
- An infinite horizon, or production sets `Y` derived from `A`. `Y` is still a primitive.

Update (Stage 1109): on the infinite horizon the main open item is now PROVED in the produced-capital economy. At the patient saving share the unique stationary equilibrium is a Stage 876 reproduction, ownership prices exist with `β (1 + π) = 1`, and each household's constant plan is optimal. The identity for the finite-horizon Stage 874 allocation stays OPEN, because its terminal share price is zero.

## Witness and NEGATIVE

- `joined_economy_witness` applies `joined_economy` by name at `joinedWitnessEconomy` (the Stage 874 witness economy with input coefficient `1 / 2`) and `joinedWitnessFund` (contribution rate `1 / 2`, evidence share `1`), proving `hss`, `hsurv` and productivity `hA` inline.
- `joined_economy_NEGATIVE` drops the single named hypothesis `hA`: the same model with coefficient `1` (`closedWitnessEconomy`, same fund), where `hss` and `hsurv` still hold. The joined conclusion is false, since its reproduction component at unit net demand would need `x 0 = x 0 + 1`.
- Label: PARTIAL, aligned with the formal header, which keeps the equilibrium-path/reproduction-path identity and the infinite horizon OPEN. No upgrade.
