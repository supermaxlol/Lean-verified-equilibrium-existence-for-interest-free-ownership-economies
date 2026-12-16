# Stage 1121: IssuanceSettlement (settlement defined from the investment share)

File: [`formal/IssuanceSettlement.lean`](../../formal/IssuanceSettlement.lean) (5 audited declarations; imports `InstitutionalFinance`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Status: **PARTIAL**. Settlement is defined from investment shares. Equilibrium is assumed. Independent settlement equal to investment is not derived.

**Results.**

* `settled_is_invest`: when every unit is sold (`λ = 1`), each household's bid is investment times its saving-weighted share. The bids sum to investment, clear the unit market at the price `p_t`, and the priced issue gives next period's shares `x (t + 1)`.
* `settlement_derived`: the amount settled on those bids buys exactly `γ_t` units at `p_t`, equals the saving share of output and is positive. This is Stage 1105's link, with its matching amount defined from investment.
* `book_matches`: if the obligations in an ESC book are the bids, measured in a unit `u > 0`, the paid amount of that book, in that unit, is investment, `p_t γ_t` and the saving share of output.
* `grant_shortfall` (NEGATIVE): with `0 < λ < 1`, the bids that clear the market sum to `λ` times investment, which is strictly less than investment. The rest is granted, not settled.
* `settlement_derived_witness`: joint-hypothesis witness. Stage 1105's concrete two-type witness economy is valid with `lam = 1`, its constructed path is an equilibrium (Stage 1024 `Valid.equilibrium`), and at date `0` the settled bids buy exactly the issued units at the unit price, equal the saving share of output, and are positive. The witness shows the hypotheses are inhabited; equilibrium is still assumed in the headline and no independent settlement amount is derived, so the status stays PARTIAL.

**Built on.** Stage 1105 (`settlement_finances_issuance`), Stage 1026 (`no_transfer_one`, `grant_transfer`, `financed`), Stage 1028 (`issuanceFinances`), Stage 909 (`saveStep_simplex`), Stage 967 (`mass_pos`), Stage 1013 (`price`).


## Not claimed

That the saving share `s` is chosen by households away from the stationary state (Stage 1106 covers the stationary state only). That bids are whole numbers of a unit, or that a real platform books them this way: entering each bid as one obligation is a hypothesis of `book_matches`.
