# Stage 596: WealthSplit

Status: PARTIAL. Different beliefs across households with correlated projects (incomplete markets) and CRRA remain OPEN.

File: [`formal/WealthSplit.lean`](../../formal/WealthSplit.lean). Status: previously **compiled** (full compile against the repository imports: 0 errors, no sorryAx; 7 linter warnings, not errors); with the witness and NEGATIVE below there are now 5 `#print axioms` audits, pending a compile verdict for the two new declarations in this round.

Extends stage 595 to many log households with different wealth w_i (common beliefs). Final wealth scales:
wealth(w, b) = (w/W)·wealth(W, b/(w/W)), and log(λx) = log λ + log x, so the representative optimum (stage 595
`optimal`) transfers: holding the share w/W of every project is optimal, and the shares sum to one, so all markets clear
at the stage 595 prices. Covariance pricing and the aggregate discount carry over unchanged.

Still OPEN: households with different beliefs over correlated projects (incomplete markets), CRRA.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Partly closed by 599, 602: pricing part (incomplete markets with different beliefs still OPEN).
- Whatever the list does not cover stays OPEN.

## Witness and NEGATIVE

Witness: `split_optimal_witness`.
The stage 595 model (probabilities `![1 / 2, 1 / 2]`, projects
`![![0, 1], ![0, 2]]`, total wealth `W = 8 / 5`, clearing cash
`m = 1`, prices `![1 / 5, 2 / 5]`) with a household of wealth
`w = 4 / 5`, half the total.
Every headline hypothesis (`hp`, `hp1`, `hW`, `hc`, `hr`, `hw`,
`hb` for the holding `![1, 0]`, final wealth `![3 / 5, 8 / 5]`) is
checked, and `split_optimal` is applied by name: holding `![1, 0]`
is no better than holding the wealth share `1 / 2` of every project.

NEGATIVE: `split_optimal_hb_drop_NEGATIVE`.
The same model and prices with the holding `![10, 10]`, dropping
the named hypothesis
`hb : ∀ s, 0 < wealth w (price p W X m) X b s`; `hp`, `hp1`, `hW`,
`hc`, `hr` and `hw` are retained.
Final wealth is `![-26 / 5, 124 / 5]`, so `hb` indeed fails, and
since `Real.log` of a negative number is the log of its absolute
value, the formal utility of `![10, 10]` is positive while that of
the wealth share (final wealth `![1 / 2, 2]`) is `0`: the
optimality conclusion fails without `hb`.

Limits: the witness checks one alternative holding for one wealth
level; it does not re-witness `scale` or `split_clears`. The
NEGATIVE exploits the formal `Real.log` extension to negative
wealth, not an economically admissible holding. The file header
labels the stage PARTIAL: the theorems are proved under the stated
assumptions, and the OPEN extensions above (different beliefs with
incomplete markets, CRRA) remain OPEN except as the update records.
