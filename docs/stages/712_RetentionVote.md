# Stage 712 — RetentionVote

Status: **PARTIAL**. Ideal retention rates, weights and single peaked preferences are supplied. Deriving ideal points from household optimisation is OPEN. Later stages partly close it.

File: [`formal/RetentionVote.lean`](../../formal/RetentionVote.lean). Axiom audits: 4 qualified `#print axioms` (`RetentionVote.rmed_undefeated`, `RetentionVote.voted_path`, `RetentionVote.voted_path_witness`, `RetentionVote.voted_path_hd1_drop_NEGATIVE`); `evidence/axioms/RetentionVote.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 2, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round. The file header label is PARTIAL and this note already said PARTIAL.

A2: the retention rate is voted, not given.

## Results
1. `rmed`: the least weighted median of households' ideal retention rates in [0,1]; `rmed_mem`, `rmed_low`, `rmed_high`: it is in [0,1] and is a weighted median.
2. `rmed_undefeated`: with single-peaked preferences no rate beats it by weighted majority.
3. `voted_path`: plugging the voted rate (a function of the state) into 711 gives a unique loop path.

## Not claimed / OPEN
- Ideal points are taken as given functions of the state; deriving them from household optimisation is not done.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Partly closed by 723, 745: ideal points taken as given (723), derived for CRRA with one-period affine payouts (745).
- Concavity of continuation values inside the 711 loop stays OPEN.

## Update 2026-12-02 (stage 755)
Strategic voting on the retention rate is settled by 755 `MedianStrategyProof` (compiled): under single-peaked (or concave, 723/745) values, no household gains by misreporting its ideal rate; the voted rate is the truthful one. Coalitional manipulation is not formalised.

## Update 2026-12-02 (stage 757)
757 `BellmanConcave` (compiled): the Bellman operator preserves concavity (convex feasible graph, jointly concave
reward, affine transitions). The limit of value iteration from a concave start is concave. So inside the loop the value of
the retention rate is concave, and the median vote is strategy-proof and undefeated (`loop_vote`). Still open:
convergence of value iteration for CRRA γ ≠ 1 on a continuum of states.

## Witness and NEGATIVE

`voted_path_witness`: one state/project/household/shock/voter (`Fin 1`), menu `univ` with 682's `menuUnitSetup`, operating cost `0`, outside share `1/2`, no failure, depreciation/learning `1/2`, vote weight `1`, ideal rate `1/2`, initial savings/holdings/reserve `1`, contract value `8`; `voted_path` applied by name. `voted_path_hd1_drop_NEGATIVE`: same model with depreciation `dS = 2`; `hr0`, `hr1`, `hw`, `ht`, `hp0` retained, named `hd1 : ∀ s j, dS s j ≤ 1` dropped, first step forces next holdings `(1 − 2)(1 + u) ≤ −1`, contradicting admissibility, so the path conclusion fails.
