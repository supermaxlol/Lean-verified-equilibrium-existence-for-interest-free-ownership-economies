# Stage 655: SurplusPositive

Status: PARTIAL (aligned to the `formal/SurplusPositive.lean` file header)

File: [`formal/SurplusPositive.lean`](../../formal/SurplusPositive.lean). Axiom audits: 5 qualified `#print axioms` (`SurplusPositive.V_deriv`, `SurplusPositive.opt_pos`, `SurplusPositive.cycle_pos`, `SurplusPositive.cycle_pos_witness`, `SurplusPositive.cycle_pos_hp_drop_NEGATIVE`); `evidence/axioms/SurplusPositive.txt` records only `propext`, `Classical.choice`, `Quot.sound` for `opt_pos` and `cycle_pos`, no `sorryAx`. The `V_deriv`, witness and NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

**Question (654 open item):** Does the 654 step have positive aggregate saving? Stage 510's admissible states (`Good`) need this.

**Answer:** Yes, under a marginal-value condition.
- `V_deriv` gives the derivative of the one-period-ahead value.
- `opt_pos`: if saving the first unit is worth more than consuming it, every optimal saving is strictly positive. Formally the condition is `1/y < γ Σ π_t a_t / c_t`. The proof: a best choice at zero would need a nonpositive right derivative there.
- `cycle_pos`: suppose some household saves a positive amount when the anticipated aggregate is 0. Then 654's fixed point has `A > 0`, because the intermediate-value root cannot be at 0.

**Reading the condition:** at `A = 0`, next period's lump sum `c` is only the household's surplus share. So the condition says the foreseen surplus is small relative to `γ · y ·` the expected return. It holds whenever the foreseen surplus is small enough, since the right-hand side grows without bound as `c → 0`.

**Not claimed:** uniqueness of the step.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Partly closed by 656: step uniqueness under monotone ratio.
- Whatever the list does not cover stays OPEN.

Limits (actual): `opt_pos` assumes positive returns and lump sums (`_ha`, `hc`), `hy`, and the marginal-value condition `hmarg : 1 / y < γ * ∑ t, π t * (a t / c t)`; `cycle_pos` assumes `hY`, continuity (`hσ`), nonnegativity (`hσ0`), the aggregate bound (`hσY`) and some household saving a positive amount at anticipated aggregate `0` (`hp`). That `hp` follows from `hmarg` at `A = 0` in the stage-654 model is the reading above, not a Lean composition here; uniqueness of the step is not claimed.

## Witness and NEGATIVE

`cycle_pos_witness`: one household (`Fin 1`), `Y = 1`, constant saving rule `σ = fun _ _ => 1 / 2`, positive at `0`; `cycle_pos` applied by name. `cycle_pos_hp_drop_NEGATIVE`: the same constant rule lowered to `0`; `hY`, `hσ`, `hσ0` and `hσY` are retained, the named hypothesis `hp` is dropped, and no positive fixed point exists. The witness saving rule is constant: it is not derived from `opt_pos` or the value `V`.
