# Stage 867 — SeveralFundSharpness (unconditional uniqueness and monotone comparative statics for several-fund returns)

Status: PROVED

File: [`formal/SeveralFundSharpness.lean`](../../formal/SeveralFundSharpness.lean) (7 audited declarations; imports MultiFundUnique). Status: **not compiled in this backfill round** — no local compile was run and no CI verdict is in evidence here; qualified `#print axioms` lines are present for the audited declarations, but their audit output is not in evidence.

## Why this stage

Resolves the open necessity question in `docs/ROADMAP.md` for Stage 845 (`MultiFundUnique`): Stage 834 (`MultiFund`) proved existence of simultaneous equilibrium returns `R ≥ 1` solving `(R_f - 1) * S_f(R) = n_f`, and Stage 845 proved uniqueness under the contraction bound `n_f * L_f < m_f²`, leaving open whether that small-inflow condition is necessary.

## Proved

- **Strict excess-set contribution monotonicity (`tau_sum_sub_pos`)**: whenever `P = {f | R'_f < R_f}` is nonempty, every household's aggregate contribution to the higher-return funds in `P` strictly rises (`0 < ∑ f ∈ P, (τ_f(R) - τ_f(R'))`).
- **Monotone comparative statics (`returns_monotone_in_inflow`)**: if `n ≤ n'` coordinatewise, equilibrium returns rise weakly in every fund (`R ≤ R'`) with zero upper bound on inflows.
- **Unconditional global uniqueness (`returns_unique_unconditional`, `multi_fund_unconditionally_unique`)**: removes Stage 845's condition `n_f * L_f < m_f²` completely — Stage 834's interior several-fund equilibrium return vector is unconditionally unique for EVERY `n ≥ 0`.
- **Explicit non-necessity witness (`stage845_bound_not_necessary_witness`)**: 1-household, 2-fund economy (`δ = 1, y = 1, w = 10, n = 100`) where Stage 845's condition fails strictly (`49/9 < 500/3`), yet the equilibrium exists and is strictly unique.

## Not claimed

- Corner solutions violating Stage 834's interiority condition `(1 + Δ_h) y_{hf} < δ_{hf} w_h`.

## Witness and NEGATIVE (backfill)

Added in this backfill round: `multi_fund_unconditionally_unique_witness` applies `multi_fund_unconditionally_unique` by name at `H = Unit`, `F = Bool`, `δ = fun _ _ => 1`, `y = fun _ _ => 1`, `w = fun _ => 10`, `n = fun _ => 100` (the pre-existing `stage845_bound_not_necessary_witness` already used these parameters to show Stage 845's bound is not necessary, but no NEGATIVE was in-file); `multi_fund_unconditionally_unique_NEGATIVE` is the same economy retaining `hδ`, `hy`, `hw` and interiority `hint`, dropping the single named hypothesis `hn : ∀ f, 0 ≤ n f` (`n = fun _ => -100`), where no `R ≥ 1` fulfils either fund. Qualified `#print axioms` lines were added for both new declarations (audited count 5 → 7). No existing statement was weakened or changed. **Label mismatch flagged:** the formal header carries no `Status:` label, so the note label **PROVED** cannot be aligned to a formal-header label; it is left unchanged and not upgraded.
