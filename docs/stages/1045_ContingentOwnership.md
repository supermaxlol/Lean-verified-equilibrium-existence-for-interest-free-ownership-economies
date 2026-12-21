# Stage 1045: ContingentOwnership (state-contingent ownership and risk sharing)

File: [`formal/ContingentOwnership.lean`](../../formal/ContingentOwnership.lean) (10 audited declarations; imports Mathlib, `StateContingentIssues`, `StateContingentCRRA`, `ConvexOrderRiskSharing`). Evidence status for this backfill round: not compiled, no CI verdict in evidence.

Log households, common beliefs, weights `w i > 0`.

**Results.**

* `share_optimal`: in each state, the fixed split `w i / W` of output maximises weighted log utility.
* `risk_sharing_optimal`: constant ownership shares of output share risk optimally across states. No debt is needed.
* `shares_feasible`: the shares exhaust output.

* `shares_contingent_composition`: `shares_feasible` composed with Stage 453's `contingent_log_453`, applied in the proof (not merely cited); witness with one household and one outcome. Flagged: the pre-existing `shares_contingent_composition_NEGATIVE` drops positive total weight at `w = 0`, so its share term is `0 / 0`; it is left unchanged but is not counted as a valid NEGATIVE for this backfill. Backfill NEGATIVE `shares_contingent_composition_NEGATIVE_dropping_hyT` drops the single named hypothesis `hyT` (`∑ j, y j = T`) in the same one-household/one-outcome model (`π = x = q = 1`, `T = 1`, `y = 2`, all other hypotheses holding): expected utility is `log 2 > 0`, above the claimed optimum `0`, so the optimality bound fails. PARTIAL integration: `contingent_crra_453` and `convex_order_862` remain aliases not used in proofs.

**Built on.** Stage 453 (`contingent_log_453`), Stage 477 (`contingent_crra_453`), Stage 862 (`convex_order_862`).

Status: the formal header states no PROVED/PARTIAL label (optimal risk sharing for differing CRRA utilities or different beliefs is not claimed there). Label mismatch flagged: this note previously said **PROVED**, which has no counterpart in the formal header; no label is upgraded or asserted beyond the header. The witness was already in-file; this round added the `hyT` NEGATIVE above (count 9 to 10).

## Not claimed

Optimal sharing with different CRRA utilities or different beliefs.
