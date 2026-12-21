# Stage 1105: InstitutionalFinance (end-to-end institutional-finance theorem)

File: [`formal/InstitutionalFinance.lean`](../../formal/InstitutionalFinance.lean) (6 audited declarations; imports `EventsToStates`, `ContractsToProduction`, `DynamicSettlement`, `EndToEnd`). Not compiled in this backfill round; no CI verdict in evidence. Label **PARTIAL** aligned to the formal header; no mismatch, no upgrade. Witness and NEGATIVE already present, so no formal change in this round.

Status: **PARTIAL**. Settlement financing assumes validity, equilibrium and the investment identity. Stage 1121 defines bids from investment. It does not derive independent settlement.

**Results.**

* `institutional_finance`: under honesty of the evidence system, productivity of the network, and investment of the settled amount `F`, every recognised and paid event happened; paid is at most final, at most recognised; settlement never falls and no reversed event is paid; traded claims keep total `F`; units issued at value are worth `F`; capacity converges to `F / δ`; the network has one gross output for `c0 + F b`, and the value of demand is owners' residual plus wages, with no interest.
* `settlement_finances_issuance`: in any equilibrium of a valid Stage 1024 economy, if the settled amount at a date equals that date's investment, it equals the saving share of output, it is positive, and it buys exactly the issued units `γ_t` at the unit price `p_t`.
* `settlement_finances_issuance_witness`: joint-hypothesis witness. A concrete two-type economy (`InstitutionalFinance.witnessEconomy`, equal masses, leisure weights, saving weights and initial shares, no non-labour income, `lam = 1`) is valid (`witnessEconomy_valid`), its constructed path is an equilibrium (Stage 1024 `Valid.equilibrium`), and at date `0` the settled amount taken to be that date's investment satisfies the headline conclusion: it buys exactly the issued units at the unit price, equals the saving share of output, and is positive. The witness shows the hypotheses are inhabited; it does not derive the investment identity for an independently given settled amount, so the status stays PARTIAL.
* `settlement_identity_needed_NEGATIVE` (NEGATIVE): drop the identity between the settled amount and investment. The conclusion of `settlement_finances_issuance` can then fail.

**Built on.** Stages 1100-1104, and through them 1062, 1064, 1067, 1068, 1069, 1073, 1079, 1088; Stage 1028 (`issuanceFinances`). `ArrowDebreuGeneral` now imports `MaximumTheorem` instead of carrying a copy of it, so Stage 1028 and the ESC chain can be imported together.


## Not claimed

Two gaps. The settled amount is a given investment stream, and its match with Stage 1024 investment is assumed, not derived from household choice (targets 1106 and 1107). Disputes need not end.

Update (Stage 1121): the matching amount is defined from investment. With every unit sold, the households' paid bids sum to investment and clear the unit market (`IssuanceSettlement.settlement_derived`). With grants (`λ < 1`), settlement is `λ` times investment (NEGATIVE).
