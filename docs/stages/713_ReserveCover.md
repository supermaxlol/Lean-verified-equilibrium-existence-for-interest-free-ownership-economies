# Stage 713 — ReserveCover

Status: PARTIAL (household level proved in Lean; the period equilibrium with reserve income is not proved in this stage)

File: [`formal/ReserveCover.lean`](../../formal/ReserveCover.lean). Axiom audits: 3 qualified `#print axioms` (`ReserveCover.opt_exists`, `ReserveCover.opt_exists_witness`, `ReserveCover.wealth_pos_hy_drop_NEGATIVE`); `evidence/axioms/ReserveCover.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round. (The file header label is now PARTIAL (21 Dec relabel), and this note matches it. The household-level results are proved; the period equilibrium with reserve income is not proved in this file, see below.)

Attempt at A3: can a carried reserve, paid out in every state, replace 698's storage asset under joint failure?

## Results
1. `wealth_pos`: with reserve income `y > 0`, state wealth `Σ_j R_{sj} u_j + y` is positive in every state for every
   nonnegative portfolio, even in a state where every project pays zero.
2. `opt_exists`: the household's log-portfolio problem on `{u ≥ 0, q·u = S}` has an optimum whatever the payoffs
   (compact budget set, continuous objective). No covering condition is needed at the household level.

## What fails / OPEN
- The period EQUILIBRIUM (490/680, `SelEq`/`Kelly`) is proved only for wealth coming from asset payoffs. With the
  income term `y` the first-order conditions change (Kelly with an endowment), and 490's existence and uniqueness
  proofs must be redone. Not done. So in the loops storage (703 `storage_cov`) remains the proved route under joint
  failure; the reserve works at the household level only.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Partly closed by 748, 749, 751, 752: reserve replaces storage: period equilibrium (748/749), path (751), uniqueness for one issue (752).
- Uniqueness with two or more issues and the merge into the 703/711 loops stay OPEN.

## Witness and NEGATIVE

`opt_exists_witness`: one state/project (`Fin 1`) under joint failure, `R = 0`, reserve income `y = 1`, price `q = 1`, savings `S = 1`, weights `π = 1`; `opt_exists` applied by name, and `wealth` at the unit portfolio equals `1`, hence positive. `wealth_pos_hy_drop_NEGATIVE`: same zero payoffs and unit portfolio with `y = 0`; `hR`, `hu` retained, named `hy : 0 < y` of `wealth_pos` dropped, wealth is `0` so positivity (i) fails. This does not falsify `opt_exists` in this model — at `y = 0` the objective is identically `0` (Lean's `Real.log 0 = 0`), so an optimum still exists; `hy` is what makes wealth and the log objective genuinely positive rather than a junk value.
