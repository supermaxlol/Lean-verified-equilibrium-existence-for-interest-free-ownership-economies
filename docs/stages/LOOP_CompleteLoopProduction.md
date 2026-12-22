# Complete core with the price leg's production (reversal 7)

Module: `CompleteLoopProduction.lean`. Label: **PROVED** (log owners). Author: Shehzad Ahmed.

Reversed choice: output as the reduced form `A K`. Output is now the price leg's own
`Y = A K^α L^(1-α-γ) C*^γ` at firm-optimal compute. Factor payments are marginal products
(`factor_payments`): capital `α Y`, labour `(1-α-γ) Y`, compute bill `γ Y`.

| Result | Content |
| --- | --- |
| `capital_band` | Under `Band m M` (primitive), capital stays in `[m, M]`. Only monotone output is used. |
| `dated_value` | Dated log value constants `a_t = ∑ β^k c_{t+k}` exist and satisfy `a_t = c_t + β a_{t+1}`. |
| `dated_bellman` | Consuming `(1-β) W` attains the dated value; nothing does better, at any return. |
| `loop_closes_production` | All links; price clears; saving equals investment; goods balance with the compute bill; workers' net consumption nonnegative; owners' dated Bellman; issuance at book value; 1181 concentration. |
| `prod_joint_fixed_point` | Unique fixed point of the joint map, satisfying the conclusion. |
| `production_witness` | Patience `1/8, 1/2`, `A = 16`: output `16 K^(2/3)`, band `[1, 64]`, capital 64 then 40, return changes. |
| `production_fails_without_demand_bound` | Capacity 15: price fails at date 0. |
| `production_fails_without_levy_bound` | Levy above the wage bill. |
| `ak_income_not_marginal_product_NEGATIVE` | Old choice: `α A K = 512` against marginal product `128`. |
