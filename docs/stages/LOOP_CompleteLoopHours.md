# One economy where households choose their hours

Module: `CompleteLoopHours.lean`. Label: **PROVED** under an assumed capital range (named gap below). Author: Shehzad Ahmed.

The single chain (`CompleteLoopOneChain`) fixes labour. Here each household picks its hours from the
wage it is paid, and output uses those hours. The fixed point of the single chain is reused, not rebuilt.

Each household has CRRA utility over consumption net of the cost of work,
`X = c - χ_j n^(1+1/ψ)/(1+1/ψ)`. At the net wage `w` per efficiency hour its best hours are
`(w e_j/χ_j)^ψ`, whatever its wealth. At those hours the cost of work is the share `ψ/(1+ψ)` of net
pay. So the resources left for `X` and new capital are those of the single chain with output at chosen
hours and levy `λ_t + ν ψ/(1+ψ)`, `ν = 1 - α - γ - τ`.

| Result | Content |
| --- | --- |
| `hrs_best` | The chosen hours are the one best choice at the net wage. |
| `labour_clears_iff` | At every capital level the labour market clears at `LN K` and at no other positive level, also when compute capacity binds. |
| `YH_pos`, `YH_mono`, `YH_contOn`, `YH_ratio_anti` | Output at chosen hours is positive, increasing and continuous, and output per unit of capital falls with capital. |
| `toEcon_ohyp` | The reduction: the economy meets every condition of the single chain once the range conditions hold. |
| `hours_plan_optimal` | No plan of consumption, hours and claims with the same start, no borrowing and the same prices beats the household's plan over any horizon, up to a tail that tends to zero. |
| `hours_chain_closes` | An infinite-horizon path with `HoursProps`: best hours; labour clears; the wage is labour's marginal product, less the wage levy; claims clear; budgets; human wealth is the value of net pay less the cost of work; whole-plan optimality; the levy is raised in full; goods balance with actual consumption; consumption exceeds the cost of work; no borrowing under the single chain's conditions. |
| `chosen_feasible` | A household that never borrows has a feasible plan of its own, so its plan is a best feasible plan. |
| `hours_chain_milestone` | The milestone chain at every date on the same path, with compute cleared at chosen labour. The Contracts link is what each household owes, adding up to the levy. Dues are nonnegative when the levy is at least the part on wages. |
| `hours_le_top` | Hours never exceed hours at the top of the capital range. |
| `wage_levy_lowers` | A higher wage levy lowers labour, output and every worker's hours at every capital level. |
| `fixed_hours_limit` | As `ψ` goes to zero, hours at given pay go to one and the cost of work vanishes as a share of output. |
| `hours_chain_witness` | An impatient owner who cannot work and two patient workers with efficiency 1 and 2. Curvature 2, `ψ = 1`, depreciation `1/2`, levy `1/8` on wages, no cost surge. Both workers always work and always hold positive claims, the second works twice the hours of the first, and every household's own plan is feasible. |
| `surge_witness` | The same households with one cost surge at any date `s`. The levy is `1/16` of output up to `s` and `1/8` after it, and the wage levy is `1/8` throughout. The same conclusions hold. |
| `full_wage_levy_NEGATIVE` | Drop `wage_room`: a wage levy that takes all of labour's share leaves no positive labour that clears the market. |
| `wealth_moves_hours_NEGATIVE` | Drop this preference: with log utility of consumption and leisure (Stage 1003), other income lowers hours. |

The levy has two parts. A constant part `τ` is a proportional levy on wages, and hours respond to it.
The rest, `λ_t - τ`, is charged by labour share whatever hours are worked, and may change by date.

Remaining gap: the capital range. `HRange` assumes `[m, M]`, `ρlo`, `k`, `shi`, `top` and `bot`.

Limits:
- Wealth does not change hours. The preference rules it out.
- A wage levy that itself changes by date is not covered, because the single chain's output function
  has no date.
- `ψ` is common to all households. Efficiencies and cost weights are given.
- Hours have no upper limit in the household's choice.
- Capacity does not bind in the witnesses.
- Compute rent goes to nobody. When capacity binds, the rent in compute's share is counted as used up,
  as in the single chain. `CompleteLoopHoursMarket` states the return with the rent paid to claims.

Base used: `CompleteLoopOneChain`, `CompleteLoopRationed`, `CompleteLoopJoins`,
`ComputeAugmentedProduction` (the wage), `LabourAllTypes` (Stage 1003, for the NEGATIVE). Stages 1004 to
1006, 1024 and 1248 choose hours under log leisure, where wealth moves hours, so their supply functions
do not carry over.
