# Stage 536: LogPortfolio

File: [`formal/LogPortfolio.lean`](../../formal/LogPortfolio.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 4 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

Deriving stage 528's portfolio rule.

Stage 528 assumed that a log-utility household spends on each state in proportion to belief divided by price. Here
that rule is derived. A household with savings `S > 0` and belief `π` (positive, summing to one) buys state-contingent
claims `x s` at prices `p s > 0`, subject to `∑ p s x s = S`, and maximises `∑ π s log x s`.

(i) `opt_budget`: the candidate `x* s = S π s / p s` meets the budget.
(ii) `log_optimal`: every positive plan on the budget gives expected log utility at most that of `x*` (Gibbs-type
     inequality `log z ≤ z − 1`).
(iii) `log_unique`: any other positive plan on the budget does strictly worse.
(iv) `market_rule`: at state prices `P s / R s`, stage 528's next-period wealth `W h s` is exactly household `h`'s
     optimal plan, and these plans clear (`clears`).

Status: PROVED for the one-period log-utility claims market. Stage 544 (`SpannedPortfolio`) links it to firm
shares under spanning and state-price share prices; that stage 522's prices have this form remains OPEN.

Four tests: `log_optimal_witness` constructs savings `10`, belief `(1/2,1/2)`, state prices `(1,2)` and the budget plan `(5,5/2)`, then applies `log_optimal`. `log_optimal_NEGATIVE` drops the named hypothesis `hbud` (the plan is on the budget): the plan `(20,20)` beats the candidate optimum. Composition: OPEN for the headline — `log_optimal` is proved from this module's own `term_le`; stage 528 is composed in `market_rule`, not in the headline proof. Hollow: optimality is derived from the per-state log bound, not supplied.
