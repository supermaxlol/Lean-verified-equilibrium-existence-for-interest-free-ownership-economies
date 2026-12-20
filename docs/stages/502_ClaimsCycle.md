# Stage 502: ClaimsCycle

Status: PROVED

File: [`formal/ClaimsCycle.lean`](../../formal/ClaimsCycle.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 14 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

Claims, disputes and insolvency inside the recurring cycle.

Two layers of claims act after the state is known.

*Claims on projects.* Third parties hold claims of `D s j` per unit against project `j`; adjudication
allows the fraction `φ s j`. A project pays allowed claims up to its whole payoff and no more, so a
unit holder receives `net = max (R − φ D) 0` and is never liable for more. Households investing know
`net`. Amounts paid go to claimants, household `h` receiving the share `ρ_h`.

*Claims on the pool.* Household `h` loses the fraction `1 − z h s` of its portfolio payoff and the pool
allows the fraction `d h s` of that loss. Everybody contributes `τ` of income. Allowed claims are paid
in full if the pool can; otherwise all are paid in one proportion. What is left is split equally.

(i) `net_split`: payments on project claims and the owners' receipts exhaust the payoff; neither is negative.
(ii) `frac_le_one`, `pay_le_pool`, `paid_in_full`, `pro_rata`: no claim is overpaid, the pool never pays
     more than it holds, claims are met in full when it is solvent, and it is emptied when it is not.
(iii) `pool_accounts`, `kaccounts`: the pool pays out what it collects, and the period's accounts balance
      with gross payoffs.
(iv) `kstep_exists`, `kstep_pos`, `kstep_unique`, `kpath_exists_unique`: one period and one path.
(v) `ktotal_step`: total savings stay bounded.

Project capacity is paid for out of the issue, so no project owes anything except allowed claims.

Limits: `D`, the adjudication outcomes `φ` and `d`, the shares `ρ` and the rate `τ < 1` are given
functions of the state; filing, evidence, delay and cost of disputes are not modelled. In every
state some project must remain solvent after claims (`hcov`), and every project must pay its owners
in some state (`hpay`). Households do not foresee pool payments or their receipts as claimants.
## Witness/NEGATIVE backfill
- `kpath_exists_unique_witness`: stage-491 `EndogenousCycle.witnessEconomy` with concrete `witnessClaims` (`D = φ = z = d = τ = 1/2`, `ρ = 1`), so net payoffs are `![![3/4, 11/4], ![3/4, 0]]` and `hcov`/`hpay` are checked; `γ = 1`, initial savings `4`, constant realised state `0`; `kpath_exists_unique` applied.
- `kpath_exists_unique_NEGATIVE`: same model with named hypothesis `hS0` dropped at initial savings `-4`; the conclusion's positivity clause already fails at `t = 0`.
- Composition: `kpath_exists_unique` composes `kstep_exists`/`kstep_pos`/`kstep_unique` on net payoffs from `net_split`. Filing/evidence/delay/cost of disputes remain unmodelled as above.
