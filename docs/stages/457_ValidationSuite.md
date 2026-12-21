# Stage 457: the validation suite as one checked theorem

Status: PROVED

File: [`formal/ValidationSuite.lean`](../../formal/ValidationSuite.lean). Status: **proved** (full compile: 0 errors, 0 warnings; `validation` audits clean: `[propext, Classical.choice, Quot.sound]`, no sorryAx).

Required outcome 8 is restated as a single theorem, `ValidationSuite.validation`. One axiom check covers all of the following:

| Part | Content | Source |
|---|---|---|
| A. Initial funding | accepted voluntary formation; shares (1/2, 1/2) | 405/438 |
| B. Full cycle, alternative rules | for every shock path, evidence pattern and two governance rules, resources stay positive at every date | 433/438 |
| C. Three-household multi-date trace | see below | 423 |
| D. Uncertainty | good/bad state; expected total 28 | 434 |
| E. Alternative rules | equal split beats pro rata on log welfare in both states; with no reserve the bad state pays (10, 7, 5) | 434 |
| F. Failure condition | a loss of 30 makes the workshop's net return −1; limited liability and write-off apply | 423/427 |
| G. Counterexamples | see below | 442/454/456 |

**C. Trace details (stage 423):**
- Date 1 is normal: net returns (2, 1), distributions (10, 11, 9).
- Date 2 has a workshop loss of 14, absorbed by the reserve (4), the pool (6) and the owners (4).
- Date-2 distributions are (10, 9, 7), totalling 26.
- Reinvestment buys a new farm issue with proceeds of 13. The new shares are (5/11, 7/22, 5/22).
- Next-cycle resources are (6, 11/2, 9/2), all positive.

**G. Counterexamples and trade-offs:**
- Equal split leads to free riding under linear cost (442).
- With high risk aversion, full pro rata brings in less contribution than equal split: 1/5 < 1/4 (454).
- Pro rata gives future resources of 7 against 6 for equal split, while giving lower current log welfare (456).

All figures are fixtures or theorems over all paths, not data about real enterprises. The formation fixture's evidence predicates are `True`.

Four tests: `validation_witness` extracts components of `validation` (formation shares `1/2`, date-1 net returns `(2,1)`). `validation_NEGATIVE` is a falsified variant — the date-1 distribution is `(10,11,9)`, not `(10,11,10)` — because `validation` has no hypotheses, so a hypothesis-drop NEGATIVE is OPEN for this stage. Composition: `validation` composes stages 405/423/433/434/438/442/454/456 in one statement. Hollow: the extracted values are the concrete fixtures of those stages, checked component by component.
