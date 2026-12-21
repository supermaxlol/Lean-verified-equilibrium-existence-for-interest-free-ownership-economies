# Stage 878 — StationaryOwnershipEquilibrium (the stationary equilibrium is the reproduction path)

Status: **PARTIAL** (relabelled from PROVED: the headline leans on a supplied input listed in this line). Fixed basket, fixed labour and linear technology. Wage is given. The return is tied to patience by an assumed equation. It is not derived from a market for the advance.

File: [`formal/StationaryOwnershipEquilibrium.lean`](../../formal/StationaryOwnershipEquilibrium.lean) (6 audited declarations; imports Mathlib and Stage 876). This backfill edit was not compiled and no CI verdict for it is in evidence.

## Why this stage

Stage 876 built a stock that reproduces itself forever and ownership prices with a residual return `π`. But no household chose anything there. This stage adds households over an infinite horizon and asks whether the reproduction path is an equilibrium. This is Step E of the plan.

## The economy

Goods are made from goods by a non-negative matrix `A`, with labour coefficients `l j > 0`. Households supply fixed labour `L i > 0` and own shares `θ₀ i` of the capital advanced. Each consumes a fixed basket `cb` and has utility `∑ β ^ t log z_t`, where `z_t` is the number of baskets at date `t`. The only asset is ownership of the advance. One unit of value advanced at date `t` returns `1 + π` at date `t + 1`, as a residual after workers are paid. There is no loan, bond or forward contract.

## Proved

- **Income identity (`value_identity`)**: at ownership prices, the value of consumption equals the owners' residual `π K` plus wages, where `K` is the capital advanced.
- **Stationary plans are optimal (`stationary_dominance`)**: with `β R = 1`, any other path that meets the date budgets gains at most `β ^ N / (P zs) (a₀ - a_N)` in discounted log utility up to date `N`. Every limit of these gains is `≤ 0`.
- **Equilibrium (`stationary_ownership_equilibrium`)**: if `A` is productive, `(1 + π) A` is productive by rows and `β (1 + π) = 1`, there are prices, a stock `x`, a scale `Z > 0` and consumption `zs i > 0` such that
  - the stock is the Stage 876 reproduction path, `x = A x + Z cb`;
  - labour, goods and ownership clear at every date;
  - each household's stationary plan meets its budget with equality and beats every feasible debt-free path.
- **Failure side (`no_stationary_equilibrium`)**: if some `q` has `q A ≥ q` and `q · cb > 0`, no stock reproduces any positive multiple of the basket, so there is no stationary equilibrium with positive consumption.

## Not claimed

- Tastes are a fixed basket and labour supply is fixed.
- The return `π` is tied to patience by `β (1 + π) = 1`; it is not derived from a market for the advance.
- That the finite-horizon equilibrium of Stage 874 converges to this state.
- Enterprise capacity is not modelled here; the technology is linear.

Update (Stage 1109): in the one-good produced-capital economy, `β (1 + π) = 1` is no longer assumed. With `π = r - δ` the net rent set in the capital market, it holds at the unique stationary state at the patient saving share, households choose hours as well as saving, and the constant plan is optimal. Convergence of the Stage 874 finite-horizon equilibrium to this state stays OPEN.

## Witness and NEGATIVE

- `stationary_ownership_equilibrium_witness` applies `stationary_ownership_equilibrium` by name at one good and one household, input coefficient `1 / 2`, `β = 2 / 3`, `π = 1 / 2`, wage `1`, and unit labour coefficient, basket, labour supply and ownership share, proving productivity `hP` and row productivity `hPπ` inline.
- `stationary_ownership_equilibrium_NEGATIVE` drops the single named hypothesis `hcb1` (`0 < ∑ g, cb g`): the same model with the zero basket. The conclusion is false, since it requires `0 < P` with `P = ∑ g, p g * cb g = 0`.
- Label mismatch flagged: the formal header says "Proved (`stationary_ownership_equilibrium`)", while this note keeps PARTIAL because the headline leans on the supplied equation `β (1 + π) = 1`. The label is not upgraded.
