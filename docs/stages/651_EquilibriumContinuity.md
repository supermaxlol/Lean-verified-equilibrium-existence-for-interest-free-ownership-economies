# Stage 651: EquilibriumContinuity

Status: PARTIAL (label mismatch flagged: the `formal/EquilibriumContinuity.lean` file header says (i)–(iii) and the stage-516 instance verification are PROVED ON PAPER with the Lean draft compiled; this note keeps PARTIAL because the 516 closed-graph/compact-range instance is not proved in Lean here)

Scope check: Answers yes, assumption removed, but replaces it with uniqueness, closed graph and compact range hypotheses. The claims below are limited to what the Lean states.


File: [`formal/EquilibriumContinuity.lean`](../../formal/EquilibriumContinuity.lean). Axiom audits: 5 qualified `#print axioms` (`EquilibriumContinuity.closed_graph_cont`, `EquilibriumContinuity.cont_of_unique`, `EquilibriumContinuity.foreseen_vote_unique`, `EquilibriumContinuity.witness_cont_of_unique`, `EquilibriumContinuity.closed_graph_cont_NEGATIVE`); `evidence/axioms/EquilibriumContinuity.txt` records only `propext`, `Classical.choice`, `Quot.sound` for all 5, no `sorryAx`. No compile was run in the backfill round; the witness and NEGATIVE below were already present and were checked, not added.

**Question:** Stage 645 (BeliefVote) assumes that incomes and voting weights move continuously with the anticipated design τ. Can that assumption be removed?

**Answer:** Yes, by using uniqueness of equilibrium.

- `closed_graph_cont`: a map into a compact Hausdorff space whose graph is closed is continuous. The proof uses `isClosedMap_fst_of_compactSpace`.
- `cont_of_unique`: suppose the equilibrium set is closed, each τ has exactly one equilibrium outcome, and all outcomes lie in one compact set. Then the outcome moves continuously with τ.
- `foreseen_vote_unique`: stage 645's conclusion holds with continuity replaced by these three conditions.

**Checking the conditions for stage 516 (on paper):** payoffs are `(1−τ)D0 + τD1`.
- *Uniqueness:* state wealth is unique (`mixed_unique`), and holdings are unique when payoff columns are independent (`hinj`).
- *Closed set:* the conditions in `CEq` are finitely many equalities and weak inequalities in functions that are continuous wherever wealth is positive.
- *Compact range:* holdings lie in [0, K] and prices lie in the bounded supply-inverse range. Wealth is bounded above by output, and bounded below by 516's interior bound uniformly in τ, because that bound is continuous in the payoffs.

**Closes:** the continuity input that 645 left as a hypothesis. Together with 645, prices anticipate a share-weighted majority vote on design when owners hold different beliefs and risk aversions.

**Not claimed:** a Lean proof of the 516 closed-graph and compact-range conditions.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 722, 724, 729: closed graph + compact range in Lean (B3).
- Nothing in this note stays OPEN.

Limits (actual): `cont_of_unique` assumes the closed equilibrium set (`hE`), uniqueness (`hU`: `Eq τ x ↔ x = f τ`) and compact range (`hK`, `hfK`) as hypotheses; `foreseen_vote_unique` additionally assumes `hδ`, `hπ`, positive incomes (`hA`, `hB`), a differing state (`hdiff`) and nonnegative weights (`hw0`). The stage-516 closed-graph and compact-range conditions are verified on paper only in this stage.

## Witness and NEGATIVE

`witness_cont_of_unique` (already present): `cont_of_unique` applied to the constant equilibrium correspondence `Eq τ x := x = 0` on `ℝ` with compact range `{0}`. `closed_graph_cont_NEGATIVE` (already present): dropping the named hypothesis `hG` (closed graph) in `closed_graph_cont`, the jump function `fun x => if x = 0 then 1 else 0` is not continuous. The witness instantiates (ii), not the headline (iii) `foreseen_vote_unique`, and the NEGATIVE is for (i); neither instantiates the stage-516 instance.
