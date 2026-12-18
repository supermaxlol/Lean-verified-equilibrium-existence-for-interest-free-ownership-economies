# Connect bridge Join1812PolicyOwnership

Author: Shehzad Ahmed
Status: PARTIAL. Counts unchanged 0 / 2 / 10. No label
upgraded. Not a numbered stage.

## Semantic specification

Stage 1812 saving is out of disposable income; the Stage
1810 successor allocates by pre-policy saving: two saving
vectors, unjoined. This bridge implements the join as an
explicit proposed successor: `policySuccessor` is the Stage
1803 successor with policy saving amounts,
`policyInvestment = aggregatePolicySaving + retained`,
`policyClaimPrice` clearing and below 1, successor shares
nonnegative and summing to 1 (Stage 1791
`postIssuanceShares_sum` composed), dated policy-path
simplex preservation, and one goods plus public-budget
identity (Stage 1803 `goods_accounting`, Stage 1812
`aggregate_disposable`, `policy_budget` composed) with
balanced-budget exhaustion. Adoption of `policySuccessor`
is a modelling decision, not a theorem about the existing
Stage 1803 successor; that is why the label is PARTIAL.
No-policy recovery: tax 0 and transfers 0 give the Stage
1803 successor exactly.

## Supplied vs derived

Supplied: Model A policy vector, public state and
depreciation, domain hypotheses. Derived: policy successor
shares, investment, claim price, goods/public accounting
at the same dated state.

## Witness and NEGATIVE

Witness: aggregate policy saving 43/75, policy investment
397/300, claim price 172/397, successor K = 697/600,
holder-0 share 2007/2788, public balance 0, goods exhaust
output 3. NEGATIVE: the pre-policy share 23/32 differs from
2007/2788 (mixed-tuple warning); `floorRule` is still inert
in this join (operationalised separately in
`Connect1811_1812`).

## Not claimed

Endogenous policy, firm/sector/production feedback, floor
enforcement in this module, general equilibrium existence
under policy.
