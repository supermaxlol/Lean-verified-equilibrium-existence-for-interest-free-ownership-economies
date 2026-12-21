# Stage 610 — IntermittentContrib

Status: PARTIAL (aligned to the Lean file header; this note previously said PROVED)

File: [`formal/IntermittentContrib.lean`](../../formal/IntermittentContrib.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx). Witness/NEGATIVE backfill below adds 2 further `#print axioms` lines (5 in source); those two audits and any new linter warnings are pending CI verification, not yet clean.

It imports stage 607.

Households that contribute only some of the time. Assume returns `g ≥ g_min > 0` and `∑ g + ∑ e ≤ D` each period.
Beyond these bounds the returns may be anything: random, correlated, or adversarial.

* `step_lower`: one period costs a share at most the factor `g_h / D`.
* `contrib_floor`: after a contribution of at least `ε`, the share is at least `ε / D`.
* `intermittent_floor`: if household `h` contributes at least `ε` in every window of `K` periods, then from period
  `K` on its share is at least `(ε / D)(g_min / D)^(K−1)`, on every path.

Bounded gaps between contributions therefore keep a household in. A household that never contributes vanishes
against a higher expected log return (607 iii).

Still OPEN: contribution gaps that grow without bound (the outcome depends on the growth rate); returns that are not
i.i.d. in 605/607 (needs an ergodic theorem, which is not in Mathlib); and the stationary law of 608 in Lean.

## Witness and NEGATIVE (backfill)

* `intermittent_floor_witness`: alternating contributions (household `0` contributes `1` at even dates,
  `0` at odd dates; household `1` the reverse), `g t = ![1, 1]`, share path alternating
  `![1/3, 2/3]` / `![2/3, 1/3]`, `gmin = ε = 1`, `D = 3`, `K = 2`. `intermittent_floor` applied by
  name gives the floor `1/9` for household `0`; `contrib_floor` is also applied by name (one-step
  floor `1/3`).
* `intermittent_floor_hD_drop_NEGATIVE`: same path, returns and contributions with `D = 1`, dropping
  `hD : ∀ t, ∑ k, g t k + ∑ k, e t k ≤ D` (actual sum `3`; all other hypotheses retained in the
  statement). The claimed floor becomes `1`, above the actual share `1/3` at date `2`: the conclusion
  fails, so the bound `D` cannot be understated.

Limits: the witness has bounded gaps (`K = 2`) only; unbounded gaps, non-i.i.d. returns in 605/607 and
the stationary law remain as stated above. Label stays PROVED for the three stated theorems.
Audit count in source: 5 `#print axioms` lines (3 previously clean, 2 new pending CI).
