# Stage 834 — MultiFund (several funds, joint contributions, returns fulfilled in every fund at once)

Status: PROVED (the formal header carries no explicit status label — mismatch flagged; the label is retained as the header makes no PARTIAL/OPEN claim, and no label is upgraded)

File: [`formal/MultiFund.lean`](../../formal/MultiFund.lean) (11 theorems; imports IncomeFixedPoint, EffortFixedPoint). Status: **not compiled in this backfill round** — no local compile was run and no CI verdict is in evidence here; qualified `#print axioms` lines are present for all declarations, but their audit output is not in evidence.

## Setting

827 has one fund. Here there are finitely many funds `f`. Household `h` has wealth `w_h > 0` now and other income
`y_hf > 0` later in each fund's payout good. It splits saving across funds at returns `R_f ≥ 1` with utility

`log(w_h − Σ_f τ_f) + Σ_f δ_hf log(y_hf + R_f τ_f)`.

What goes into one fund is neither consumed nor available to the others.

## Proved

**`tau_opt`.** At returns `R ≥ 1`, the split `τ_hf(R) = δ_hf (w_h − T_h(R)) − y_hf/R_f`, with total
`T_h(R) = (Δ_h w_h − Σ_f y_hf/R_f)/(1 + Δ_h)` and `Δ_h = Σ_f δ_hf`, is at least as good as every feasible split
(`τ ≥ 0`, `Σ τ < w`). **`tau_ge`**: each contribution is at least `δ_hf w_h/(1+Δ_h) − y_hf`, which is positive under
the interior condition `(1 + Δ_h) y_hf < δ_hf w_h`.

**`cross`.** If the return in other funds rises and fund `f`'s return is unchanged, the household's total saving
rises and its contribution to `f` falls: the funds compete for savings.

**`multi_fund`.** Given each fund's net productive inflow `n_f ≥ 0`, there are returns `R*` with
`(R*_f − 1) S_f(R*) = n_f` in every fund simultaneously, where `S_f = Σ_h τ_hf`. So every fund pays out exactly its
contributions plus its inflow, `R*_f S_f = S_f + n_f`; every contribution is positive; every household's split is
optimal at `R*`; and `1 ≤ R*_f ≤ 1 + n_f/m_f` with `m_f = Σ_h (δ_hf w_h/(1+Δ_h) − y_hf) > 0`. The proof applies
Brouwer's theorem (704 `effort_fixed`) to `R ↦ 1 + n/S(R)` on that box.

## Not claimed

- Uniqueness of `R*` (with one fund it holds, 833; with several the cross effects can go either way).
- Corner solutions, where a household would put nothing in some fund.
- The inflows `n_f` are inputs here; 832 derives one fund's inflow, not several jointly.

## Witness and NEGATIVE (backfill)

The formal file carried no witness/NEGATIVE pair and there is no separate `Witness834` module, so an in-file pair was added. `multi_fund_witness` applies `multi_fund` by name at two households and two funds with `δ = 1`, `y = 1 / 4`, `w = 2` and inflow `n = 1` in each fund. `multi_fund_NEGATIVE` keeps the same primitives with `n = -1`, dropping the single named hypothesis `hn` (`0 ≤ n f`); positive contributions and `R f ≥ 1` make `(R f - 1) * Sf = -1` impossible.
