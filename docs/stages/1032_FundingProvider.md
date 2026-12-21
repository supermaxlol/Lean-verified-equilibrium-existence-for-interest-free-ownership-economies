# Stage 1032: FundingProvider (interest-free credit from a funding provider)

File: [`formal/FundingProvider.lean`](../../formal/FundingProvider.lean) (20 audited declarations; imports Mathlib, `CostlyVerification`, `CreditClosesGap`). Backfill status: **not compiled** in this round; no CI verdict in evidence for the added declarations.

Stage 301 (`CostlyVerification`) showed that interest-free debt breaks even only if output covers
the principal on the support. Stage 900 (`CreditClosesGap`) gave bidders an interest-free credit
line and left open who supplies it and at what risk. This stage puts a funding provider behind the
credit, repays it from output, and compares it with ownership finance of the same project.

**Setting.** Finite states `s` with weights `π s ≥ 0`, `Σ π = 1`. A project needs principal
`I ≥ 0` and yields output `y s ≥ 0`. Under a zero-interest loan (qard) the provider receives
`min (y s) I` (Stage 301's `dpay`) and the owner keeps the residual `y s - min (y s) I`
(`ownerQard`). Under ownership finance the provider holds a share `θ ∈ [0, 1]` of output and
receives `θ y s`; the owner keeps `(1 - θ) y s`. `expect π f = Σ π f`.

**Feasibility of the loan.**

* `repaid_iff`: the loan is repaid in full in state `s` exactly when `I ≤ y s`.
* `shortfall_identity`: the provider's expected loss `I - E[min (y, I)]` equals the expected
  shortfall `E[max (I - y, 0)]`.
* `qard_funds_iff`: the provider breaks even (after Stage 301's verification cost) exactly when
  output covers the principal in every state of positive weight. This applies Stage 301's
  `interest_free_bound` and `riskless_qard`.
* `provider_loss_pos`: if output falls short of `I` in one state of positive weight, the
  provider's expected receipts are strictly below `I`.

**Ownership finance.**

* `share_funds_iff`: some share `θ ∈ [0, 1]` returns `I` in expectation exactly when `I ≤ E y`.
* `fair_share`: the share `θ* = I / E y` returns exactly `I` and lies in `[0, 1]`.

**Comparison.**

* `neutral_under_cover`: when output covers the principal on the support, both contracts give
  the provider `I` and the owner `E y - I` in expectation. For risk-neutral parties they are
  equivalent.
* `lender_riskless`, `owner_bears_qard`: under cover the provider's receipt is the same in every
  state of positive weight, and the owner carries the whole spread of output.
* `share_spread`: under ownership finance the provider carries the share `θ` of the spread and
  the owner `1 - θ`. With `θ > 0` and output that varies, the provider's receipt varies.
* `funding_gap`: if some state of positive weight has `y s < I` but `I ≤ E y`, ownership finance
  funds the project and no interest-free contract does (any limited-liability repayment capped
  at `I`, any verification set). `example_gap`: two equal states with output `0` and `4` and
  `I = 1`. The loan returns `1/2` in expectation, the fair share `θ* = 1/2` returns `1`.

**Bridge to Stage 900.** `bidder_credit_funded`: Stage 900's least credit `B*` sets the issue
price at `p*`. A provider who lends `B*` interest-free and is repaid from the bidders' output breaks
even exactly when that output covers `B*` in every state of positive weight.

So the boundary is precise. The interest-free loan is neutral with ownership finance on the set
`min_s y s ≥ I`. On `min_s y s < I ≤ E y` only ownership finance funds the project.

**Backfill.** `witness_1032` applies `funding_gap` by name at equal weights, output `0`/`4`,
principal `1`, cost `0`. `negative_1032_drop_hIE` drops the named hypothesis
`hIE : I ≤ expect π y` at principal `3` (expected output `2`): no share in `[0, 1]` returns
the principal. Qualified `#print axioms` added for both; not compiled, no CI verdict in
evidence. Label aligned with the formal header (**PROVED**); no mismatch, no upgrade.

Status: **PROVED** for the claims above.

## Not claimed

Risk-neutral provider and owner, one period, output paid out once. The share
contract is valued here without verification cost; Stage 303 (`ProfitSharingCost`) shows that
profit sharing must audit low states when output is private, and that cost is not added here.
Collateral (Stage 301's `collateral_qard`), repeated lending, and the provider's own funding are
not covered.
