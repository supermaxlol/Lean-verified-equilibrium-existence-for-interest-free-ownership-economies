# Stage 1144: ComputeOwnershipDistribution (who owns the compute firm, and what reaches them)

File: [`formal/ComputeOwnershipDistribution.lean`](../../formal/ComputeOwnershipDistribution.lean) (8 audited declarations; imports `NoArbitrageIssue`, `HardwareObsolescenceShocks`, `ComputeProjectFinanceability`, `ComputeIndustryGE`). The witness/NEGATIVE backfill below is not compiled in this round and has no CI verdict in evidence.

Status: **PARTIAL**. Corollary bundle. One issue at a time, known firm value, given shares and fee. Behavioural holding claims are not proved.

**Results.**

* Setting: a compute firm worth `V₀ > 0` issues new units to fund hardware, pays dividends from free cash, may charge a platform fee, and bears losses.
* `fair_issue`: when every new unit is sold (`λ = 1`) the no-arbitrage price is `V₀` (Stage 887). An owner who buys nothing holds `s/(1 + γ)`, worth exactly what it was worth before; an owner who buys its pro-rata part keeps `s`.
* `grant_dilutes` (NEGATIVE): with a grant (`λ < 1`, `γ > 0`) new units sell below `V₀`, and existing owners lose `V₀ - p*`, exactly the value of the grant (Stage 887).
* `dividends_by_share`: a dividend paid out of free cash (Stage 1140) keeps every later bill affordable, is split by shares, adds up, and gives each owner a nonnegative amount.
* `fee_wedge` (NEGATIVE): a platform fee `φ ∈ (0, 1]` leaves owners `(1 - φ)ρ < ρ`. The gross rate must rise to `ρ/(1 - φ)` to keep them holding.
* `composition_rho_from_households`: Stage 1137 sets the owners' rate from households, `ρ = 1/β - 1`, inside the holding cost. At that same rate a platform fee leaves owners below their patience, with the gross-up stated exactly.
* `losses_by_share`: an obsolescence loss is borne by owners in proportion to their shares, and by nobody else (Stage 1138).

* `dividends_by_share_witness`: witness applying `dividends_by_share` by name with two owners holding shares `![1 / 4, 3 / 4]`, cash `b = 10`, dividend `d = 3`, dated net cash `[-2, 5]` (buffer `2`); `dividends_by_share_NEGATIVE_dropping_hd` (NEGATIVE) is the same shares, cash and dated net cash with dividend `d = 9`, dropping the single named hypothesis `hd : d ≤ b - bufferNeeded xs`: the remaining cash `1` does not cover the buffer `2`, so the free-cash conclusion fails. Backfill pair not compiled in this round; no CI verdict in evidence.

**Built on.** Stage 887 (`NoArbitrageIssue.pstar_one`, `pstar_lt`, `dilution_equals_grant` and `unitValue_pstar`, applied in `fair_issue` and `grant_dilutes`), Stage 1140 (`ComputeProjectFinanceability.free_cash_safe`, applied in `dividends_by_share`), Stage 1138 (`HardwareObsolescenceShocks.loss_shared`, applied in `losses_by_share`), Stage 1137 (`ComputeIndustryGE.rho_from_households`, applied in `composition_rho_from_households`), and `EnergyComputeOwnership` (allocation identity). No evidence theorem is applied here. The earlier `AdversarialComputeEvidence` import was unused and has been removed.


## Not claimed

Who chooses `λ`, `γ` and the fee (Stage 1145, governance). Uncertain firm value.

## Batch F hollow audit

PARTIAL corollary bundle. Issue terms, firm value, shares and fee are supplied. Behavioural holding and governance choice are OPEN here.
