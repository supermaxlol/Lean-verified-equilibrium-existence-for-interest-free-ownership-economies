# Stage 586: GapBAllN

File: [`formal/GapBAllN.lean`](../../formal/GapBAllN.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx).

Label: **PROVED.**

**Gap B at every horizon `N ≥ 1`**, for every issuance level `e ∈ [0, ē]`, any number of household
classes, any patience profile (`B_j > 0`), and `π ≥ 0` with `∑π > 0`. There is no nondegeneracy
hypothesis (contrast 580), no uniform-patience hypothesis (contrast 581), and no bound on `N`
(contrast 582 at N = 2 and 584 at N = 3).

Argument:
1. **The δ-basis (`u_repr`, `V_repr`, `bracket`).** Write `u_t = v_t/x_t` and `δ_s = u_s − u_{s−1}` (with `u_0 = 0`). The tail sums of `v` are `T_v(t) = Σ_s δ_s T_x(max(t, s))`, proved by downward induction on `t`.
2. **Row `i` of `Lin` (`lin_repr`).** Substitute the equilibrium equation `Φ_i = 0` for `x_i^p`. Then row `i` becomes `Σ_s R_is δ_s` exactly, with `R_i = Σ_j π_j bc_j(0, i) + e Σ_{1≤l<i} x_l^p Σ_j w_j bc_j(l, i)`. No row scaling is needed.
3. **Signs (`bc_step`, `bc_diag`, `bc_last`, `bc_last0`).** The consecutive row differences `Q_k = R_{k+1} − R_k` (with `R_0 = 0`) have nonpositive off-diagonal entries. Their column sums telescope to row `N` of `R`, which is entrywise positive.
4. **Kernel (`zmat_kernel`).** A Z-matrix with positive column sums has trivial kernel. The proof is a sign-vector argument (Σ_i σ_i (Qδ)_i ≥ Σ_s |δ_s| · colsum_s) and needs no determinant. So δ = 0, then u = 0, then v = 0 (`kernel_all`).
5. Stage 583's `unique_of_kernel` then gives `unique_all_N`.

This closes the "Lin → L(N) reduction" caveat that was attached to the paper proof. **Gap B is PROVED in Lean for every N.** It supersedes the N = 4 and N = 5 paper certificates; stages 582 and 584 remain as independent special cases.

## Why stage 566's argument was not used

Stage 566 proves nondegeneracy only at `e = 0`. There, the signs of a kernel direction propagate strictly along the
horizon (inverse positivity of the recursion part, then stage 397's `core_general`). Before writing 586 we tested
whether that argument extends to `e > 0`. It does not.

Test (2026-11-30):
- Setup: equilibria of `CohortBox.IsFix` solved to residual ≤ 1e-9.
- Split used: `Lin = M + (tail-functional forcing)`, exact to 4e-11. The kernel is trivial iff `det(I + P) ≠ 0`.

| Split | Result |
|---|---|
| `e = 0` (566's case) | `M⁻¹ ≥ 0` entrywise and `spec(P)` real and ≥ 0 in every draw (N = 3–6). This is 566's sign propagation in matrix form. |
| `e > 0`, all issuance terms in the forcing | **Fails.** `M⁻¹` has negative entries in 25–55% of draws, `spec(P)` is complex in 10–90%, and `det(I + P) < 0` occurs. |
| `e > 0`, issuance terms kept in `M₀`, forcing = the `e = 0`-type part only | `det M₀ > 0`, `det(I + P₀) ≥ 1`, `spec(P₀)` real and ≥ 0 in about 5,000 equilibria (N = 3–8, e up to 5). But `M₀⁻¹ ≥ 0` **fails** in 2 of about 1,400 draws (N = 7, 8; e.g. N = 8, p = 1.31, e = 9.9e-3, row-scaled entry −1.6e-2). |

So strict sign propagation along the horizon does not survive positive issuance as stated. In every draw,
`det Lin > 0`.

## What carried it instead

A different sign argument works on the differences of consecutive rows, not along the horizon.
- In the δ-basis, row `i` of `Lin` is `Σ_s R_is δ_s`.
- The differences `Q_k = R_{k+1} − R_k` form a Z-matrix.
- Its column sums telescope to `R_N > 0`.
- The issuance terms `e·x_l^p` enter `R` with nonnegative weights. They never spoil a sign, which is exactly what failed in the split above.

Order of work:
1. It was tested numerically first.
   - a numerical script: N = 2, 3, 5, 8, 12, 20; 1,500 draws each; up to 4 classes; `p − 1` from 1e-5 to 10; issuance weights over ±3 log-decades. Max off-diagonal of `Q` = 0, min column sum > 0, `|log det R − log det Q|` ≤ 2e-11.
   - The `Lin → R` reduction itself was checked to 1e-12 on 400 equilibria.
2. Only then was it written in Lean (this stage).

## Witness and NEGATIVE

Witness: `unique_all_N_witness`.
The horizon is `2`. Two classes have patience `1` and `2`.
Weights and multiplicities are `1`. Here `p = 2`.
The issuance bound is `1`.
Every headline hypothesis is checked. The headline is then applied.

NEGATIVE: `unique_all_N_NEGATIVE`.
This drops the hypothesis `hp : 1 < p` and sets `p = 1 / 2`.
One class has patience `1`, weight `5 / 2` and multiplicity `1`.
The horizon is `1` and issuance is `0`.
Positive zeros with date `1` values `4` and `1 / 4` both occur.
So uniqueness fails.

Limits: the witness has horizon `2` and two classes; the NEGATIVE is horizon `1` at `p = 1 / 2`. Neither exercises a heterogeneous multiplicity profile.
