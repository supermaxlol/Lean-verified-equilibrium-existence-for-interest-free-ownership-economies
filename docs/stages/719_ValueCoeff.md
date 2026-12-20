# Stage 719 — ValueCoeff

Status: PARTIAL

File: [`formal/ValueCoeff.lean`](../../formal/ValueCoeff.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx).

695's value coefficient `C(n, e)`.

## Results
1. `kap_split`: `κ(β B^{1−ρ}, ρ, m) = a·B`, `a = (β m^ρ)^{1/(1−ρ)}` (effective discount factor).
2. `Aseq_closed`: with a non-reacting return, `A_n = (1 + a + … + aⁿ)^{1−ρ}` for every `ρ < 1` (log case `ρ = 0`: `a = β`).
3. `c0_closed`: consumption out of wealth `y` with `n` continuation periods is `y / (1 + a + … + a^{n+1})`, the
   finite-horizon annuity share.
4. `c0_limit`: when `a < 1` the share tends to `(1 − a) y` as `n → ∞` (geometric series).
5. (paper) Under reaction, wealth drops out of the Bellman equation (695 `best_scale`), so `C(n, e)` solves a recursion
   on `(n, e)` alone.

## Not claimed / OPEN
- A closed form of `C(n, e)` for general reaction.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 725, 733, 741: value coefficient: dated, Markov, ρ≠0 limit.
- Nothing in this note stays OPEN.

## Update 2026-12-02
No closed form is expected for the value coefficient under general or persistent reaction. It solves a nonlinear
finite fixed-point system. The answer is the characterisation already proved: the exact `Σ_{k≤n} a^k` when reaction
is linear on constants (719/733 `Bm_exact`), the bounds `Σ alo^k ≤ B_n ≤ Σ ahi^k` (733), and the limit as the unique
fixed point (741). Labelled "no closed form expected", not OPEN.

## Witness / NEGATIVE backfill (check-first)

Label aligned to the file header: PARTIAL (this note previously said PROVED; mismatch flagged, no label upgrade).
`closed_form_witness` applies `Aseq_closed` and `c0_closed` by name in the log case `ρ = 0`, `β = 1 / 2`, `m = 1` (`aeff = 1 / 2`): `Aseq 0 (1 / 2) 1 1 = 3 / 2` and consumption out of wealth `7` is `4`.
`limit_without_aeff_lt_one_NEGATIVE` drops the named hypothesis `ha1 : aeff ρ β m < 1` in `c0_limit`, same log-case model with `β = 2` (`aeff 0 2 1 = 2`): every term is positive, so the sequence cannot tend to `(1 - aeff) * 1 = -1`.
Added this round and not yet compiled; the qualified `#print axioms` audits for both new declarations are in the file but their output is not yet in evidence.
