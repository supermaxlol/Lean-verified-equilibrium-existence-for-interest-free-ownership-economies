# Stage 807 — ShockIncidence (debt and ownership under the same physical shock)

Status: PROVED

File: [`formal/ShockIncidence.lean`](../../formal/ShockIncidence.lean) (9 theorems; imports Mathlib only). Status: **compiled** (fresh build of the release in CI: 0 errors, 0 warnings, 9 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx)

## Setting

One enterprise. There are finitely many states `s`, each with probability `π s ≥ 0` and revenue `R s ≥ 0` after a physical
shock (for example a fuel shortfall, idle hardware or failed demand). The enterprise is financed in one of two ways:

- **Debt** with face `D ≥ 0`. The creditor receives `min D (R s)` and the owner keeps `max (R s − D) 0`. The enterprise
  defaults exactly when `R s < D`. The shortfall `max (D − R s) 0` is a loss someone must bear: the creditor, or the
  public if the debt is guaranteed.
- **Ownership** with share `α ∈ [0, 1]`. The investor receives `α R s`.

## Proved

- **(i) `debt_split`, `shortfall_pos_iff`.** Under debt, creditor and owner together receive exactly `R s`. The shortfall
  is positive exactly in the states where the enterprise defaults.
- **(ii) `own_le`, `own_shortfall_zero`, `own_no_default`.** The ownership obligation never exceeds revenue. So there is no
  default state and no shortfall, whatever the revenue.
- **(iii) `equal_value`.** Suppose `E R > 0`. For every debt face `D ≥ 0` there is a share `α = E[min D R] / E[R] ∈ [0, 1]`
  that pays the investor the same expected amount. Every comparison is made at this equal expected value.
- **(iv) `shock_default_mono`, `shock_cost_mono`.** Take a shock that is worse in every state, `R' ≤ R`. It enlarges the
  set of debt default states and raises the expected shortfall. Under ownership both stay empty and zero.
- **(v) `public_cost_pos_iff`.** If the debt is publicly guaranteed, the expected public cost `E[max (D − R) 0]` is positive
  exactly when some state with positive probability has `R s < D`.

## Not claimed

- Revenue is assumed verifiable. With hidden effort and the monotone likelihood ratio property, debt can be the optimal
  contract (Stage 327, Innes).
- This is a statement about where default and loss fall. It is not a welfare comparison.
- Ownership moves risk to the investor; it does not remove it. Stage 808 states this exactly.

## Backfill witness and NEGATIVE

- Check-first: a witness and NEGATIVE were already present, so none were added.
  `witness_equal_value` applies `equal_value` (iii) by name at two equally likely
  states, revenues `![0, 10]`, debt face `5` (equal-value share exactly `1/2`);
  `own_shortfall_zero_NEGATIVE` drops `own_shortfall_zero`'s named hypothesis
  `hα1` (`α ≤ 1`) in the same model (claim `2 * 10` against revenue `10` has
  shortfall `10`, not `0`). Qualified `#print axioms` lines for both were already
  present; this round only pinned binder and vector-literal types in them.
- Label alignment: **mismatch flagged** — this note says PROVED, but the formal header
  carries no Status label to align it to, so the note label is retained only as flagged,
  not as header-confirmed.
- Verification honesty: the type-pinning edits in this round are **not compiled**
  (no local build run for them) and the witness/NEGATIVE axiom audits are **not in
  evidence** here; the compiled/audited counts above cover the 9 headline
  declarations and do not cover them. CI is the verdict.
