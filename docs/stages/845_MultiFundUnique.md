# Stage 845 — MultiFundUnique (when the several-fund returns are unique)

Status: PROVED (the formal header carries no explicit status label — mismatch flagged; the label is retained as the header makes no PARTIAL/OPEN claim, and no label is upgraded).

File: [`formal/MultiFundUnique.lean`](../../formal/MultiFundUnique.lean) (7 audited declarations; imports MultiFund). Status: **not compiled in this backfill round** — no local compile was run and no CI verdict is in evidence here; qualified `#print axioms` lines are present for the audited declarations, but their audit output is not in evidence.

## Proved

- **`tau_lip`, `Sf_lip`**: for returns of at least one, contributions are Lipschitz in returns with explicit
  constants `L_f`.
- **`returns_unique`**: if `n_f L_f < m_f²` in every fund, two return vectors with `R ≥ 1` that are fulfilled in
  every fund are equal.
- **`multi_fund_unique`**: under the conditions of Stage 834 and this one, there is exactly one fulfilled return
  vector, and every household's split is optimal at it.

## Not claimed

- The condition is sufficient; it is not shown to be necessary.
- It holds when inflows are small; with `n = 0` the return is `R = 1`.

## Witness and NEGATIVE (backfill)

The formal file carried no witness/NEGATIVE pair and there is no separate `Witness845` module, so an in-file pair was added. `multi_fund_unique_witness` applies `multi_fund_unique` by name at one household and one fund with `δ = 1`, `y = 1`, `w = 3` and inflow `n = 0` (so `m = 1 / 2`), exporting the full exactly-one fulfilled return vector conclusion. `multi_fund_unique_NEGATIVE` keeps the same primitives with `n = -1`, dropping the single named hypothesis `hn` (`0 ≤ n f`, while `hsmall` still holds); at any `R ≥ 1` contributions are `3 / 2 - 1 / (2 * R ()) > 0`, so `(R () - 1) * Sf R ≥ 0 ≠ -1` and the headline conclusion is false.
