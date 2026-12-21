# Stage 313: Random audits with a bounded penalty

Status: PROVED

Lean 4.35 + Mathlib. 14 audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings.

A detected misreport pays the true repayment plus a fine `F`; a lie saves gap `D` unless audited (probability `a`).
- `ic_iff`: truth-telling ⟺ `(1−a)D ≤ aF`.
- `ic_of_need`, `need_le_of_ic`: the least audit probability is exactly `D/(D+F)`.
- `need_lt_one`: any positive fine makes certain audits unnecessary.
- `need_zero_fine`: with no fine, audits must be certain.
- `need_anti`, `need_tendsto`: the requirement falls in F and tends to 0 (Becker).
- `need_mono`: the requirement rises with the gap.
- `ps_uniform_ic`: under profit sharing (gap ≤ θΔ) a uniform audit probability `θΔ/(θΔ+F)` is incentive compatible.
- `ps_cost_le_debt`: its cost is below debt's `cG/(G+F)` whenever θΔ ≤ G.
- `ps_need_tendsto`: as θ → 0 the audit requirement → 0.

Reading: this extends 308 from maximal to bounded penalties. Profit sharing's verification burden scales with θ.

Honest limits:
- The fine is assumed collectable.
- Commitment to audit is assumed.
- Uniform rules, not the optimal report-dependent rule.

## Witness and NEGATIVE (four tests)
- `ps_uniform_ic_witness`: outputs `0`/`10`, share `1/2`, gap bound `10`, fine `5`, lie "true `1`, report `0`". Every hypothesis of `ps_uniform_ic` holds and the headline is applied.
- `ps_uniform_ic_NEGATIVE_without_hΔ`: the false gap bound `Δ = 2` drops `hΔ`; the uniform audit probability is too small and incentive compatibility fails.
- OPEN: the other headlines of this stage still have no named witness/NEGATIVE pair.
