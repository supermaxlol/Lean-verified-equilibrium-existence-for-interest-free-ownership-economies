# Stage 788 — FundedReturn (the fund owns a share of production)

Status: **PROVED**. The floor is conditional on a supplied dividend lower bound at every equilibrium. No primitive condition for a positive bound is proved. Joint failure gives zero. Kappa is a rule parameter. Its level is not pinned. Kappa level is OPEN.

File: [`formal/FundedReturn.lean`](../../formal/FundedReturn.lean). Status: **compiled** (fresh build of the release in CI: 0 errors, 14 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx).

**Mechanism.** For every unit of project `j` issued, the fund holds `g_j ≥ 0` further units, paid out of the
project's output (a levy on production; household payoffs are net of it). The tranche `g` may depend on the state
and the shock. Dividend at state `s`: `D = Σ_j g_j R_{s j} V_j`. Next fund: `(1−ρ)B − claims + contributions + D`.

**Proved.**
- `GatedPath.*`: a generic evidence-gated path for any step relation with existence, admissibility and uniqueness.
  It gives exactly one path, every executed date certified, an append-only log and exact replay. 790 and 791 reuse it.
- `rstep_exists`, `rstep_pos`, `rstep_unique`: each date is well defined and the fund stays above zero.
- `return_accounts`: savings + consumption + next fund = net income + fund + dividend. Also
  `B' − B = τ·income + D − (1−τ)(ρB + claims)`.
- `return_lower`: `B' ≥ (1−ρ)(1−κ)B + D`.
- `dividend_zero_of_fail` (proved limit): in a joint-failure state the dividend is 0.
- `long_floor` (this was the planned 789): if every equilibrium's dividend is at least `d ≥ 0`, the fund never
  falls below `min(B₀, d/(1−(1−ρ)(1−κ)))` along the gated path. Held dates keep the fund.
- `long_income_floor`: with `d > 0`, every household's reserve income is at least
  `ω_h ρ min(B₀, d/(1−(1−ρ)(1−κ))) > 0` at every date. This floor does not decay.

**Not claimed.**
- The fund trading at market prices; its tranche is set by rule.
- A condition on primitives alone that guarantees `d > 0`. That needs output in every state, and joint failure
  gives `d = 0`.
- Optimal `g`, `ρ`, `κ`, `τ`.

## Backfill witness and NEGATIVE

- `witness_788`: one-issue tranche, rate `2`, payoff `3` (then `0` in the failure leg), volume
  `4`; applies `div_nonneg` and `dividend_zero_of_fail` by name.
- `negative_788_drop_tranche_nonneg`: same payoff and volume with rate `-2`, dropping
  `div_nonneg`'s named hypothesis `hg : ∀ j, 0 ≤ g j`; the dividend is `-24`.
- Qualified `#print axioms` lines for both declarations were added.
- Label alignment: formal header and this note both say PROVED (with the header's stated
  conditionality on a supplied dividend lower bound); aligned, no mismatch.
- Verification honesty: these backfill additions are **not compiled** (no local build run for
  them) and their axiom audits are **not in evidence**; the compiled/audited counts above
  predate the additions and do not cover them. CI is the verdict.
