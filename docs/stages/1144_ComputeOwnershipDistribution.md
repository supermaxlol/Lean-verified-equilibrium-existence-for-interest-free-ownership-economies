# Stage 1144: ComputeOwnershipDistribution (who owns the compute firm, and what reaches them)

File: [`formal/ComputeOwnershipDistribution.lean`](../../formal/ComputeOwnershipDistribution.lean) (5 audited declarations; imports `AdversarialComputeEvidence`, `NoArbitrageIssue`, `HardwareObsolescenceShocks`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Status: **PARTIAL**. Corollary bundle. One issue at a time, known firm value, given shares and fee. Behavioural holding claims are not proved.

**Results.**

* Setting: a compute firm worth `V₀ > 0` issues new units to fund hardware, pays dividends from free cash, may charge a platform fee, and bears losses.
* `fair_issue`: when every new unit is sold (`λ = 1`) the no-arbitrage price is `V₀` (Stage 887). An owner who buys nothing holds `s/(1 + γ)`, worth exactly what it was worth before; an owner who buys its pro-rata part keeps `s`.
* `grant_dilutes` (NEGATIVE): with a grant (`λ < 1`, `γ > 0`) new units sell below `V₀`, and existing owners lose `V₀ - p*`, exactly the value of the grant (Stage 887).
* `dividends_by_share`: a dividend paid out of free cash (Stage 1140) keeps every later bill affordable, is split by shares, adds up, and gives each owner a nonnegative amount.
* `fee_wedge` (NEGATIVE): a platform fee `φ ∈ (0, 1]` leaves owners `(1 - φ)ρ < ρ`. At Stage 1137's competitive price, where `ρ` is the households' rate, owners then earn below their patience; the gross rate must rise to `ρ/(1 - φ)` to keep them holding.
* `losses_by_share`: an obsolescence loss is borne by owners in proportion to their shares, and by nobody else (Stage 1138).

**Built on.** Stage 887 (`pstar_one`, `pstar_lt`, `dilution_equals_grant`), Stage 1140 (`free_cash_safe`), Stage 1138 (`loss_shared`), Stage 1137 (owners' rate), `EnergyComputeOwnership` (allocation identity).


## Not claimed

Who chooses `λ`, `γ` and the fee (Stage 1145, governance). Uncertain firm value.

## Batch F hollow audit

PARTIAL corollary bundle. Issue terms, firm value, shares and fee are supplied. Behavioural holding and governance choice are OPEN here.
