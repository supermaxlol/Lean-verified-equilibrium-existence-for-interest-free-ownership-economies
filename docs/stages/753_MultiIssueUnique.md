# Stage 753: uniqueness with reserve income for any number of issues

Status: PROVED

File: [`formal/MultiIssueUnique.lean`](../../formal/MultiIssueUnique.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx; 9 linter warnings, not errors).

Closes the open item of 749, 751 and 752: uniqueness of the A3 equilibrium with reserve income y > 0 when there are two
or more issues, and uniqueness of the 751 path.

## The key inequality (`two_eq_ineq`)

Let p > 0 be weights, a, b ≥ 0 state wealths, y > 0, and write
X = Σ p b/(a+y), Y = Σ p a/(a+y), U = Σ p a/(b+y), V = Σ p b/(b+y), with Y, V > 0. Then

  X/Y + U/V ≥ 2, and the inequality is strict unless a = b.

Proof. Put d = b − a, x_t = a + t d and g(t) = N(t)/m(t), where N = Σ p d/(x_t+y) and m = Σ p x_t/(x_t+y). Then
X/Y − 1 = g(0) and U/V − 1 = −g(1), so the claim is g(0) ≥ g(1). On [0,1], x_t ≥ 0, so x_t + y > 0 and m > 0. Write
z = d/(x+y) and ρ = x/(x+y) ∈ [0,1). Then N' = −Σ p z², m' = Σ p z(1−ρ), and the numerator of g' is
−(A B + M(M − C)), where A = Σ p ρ, B = Σ p z², M = Σ p z and C = Σ p zρ.
By Cauchy–Schwarz and ρ² ≤ ρ, C² ≤ A B. Hence 4(AB + M² − MC) = 4(AB − C²) + (2M − C)² + 3C² ≥ 3AB, which is
> 0 when d ≠ 0 (B > 0) because A > 0. So g' < 0 on (0,1), and g is strictly decreasing on [0,1] by the mean value
theorem (Mathlib `strictAntiOn_of_deriv_neg`).

Rejected routes (recorded so they are not retried): pairwise symmetrisation over two states fails numerically (minimum
−0.03 after scaling); X U ≥ Y V is false (a = (1,10), b = (2,15), y > 1.25).

## Uniqueness (`multi_unique`)

Take two A3 equilibria (`ReserveLoop.IsEq`) at the same savings S. For household h, the first-order conditions and the
budget give w·φ(u) = S (`budget_phi`), and for any bundle v ≥ 0, q·v ≥ w Σ π W(v)/(W(u)+y) (`spend_ge`, via
`spend_cross`). So Σ_j (u_j − u'_j)(q_j − q'_j) ≤ S(2 − X/Y − U/V) ≤ 0 (`house_Y`), with a = W(u), b = W(u'). Summed
over households the same expression equals Σ_j (supply(q_j) − supply(q'_j))(q_j − q'_j) ≥ 0, because supply is
nondecreasing. So every household term is 0, and the strict part of the inequality gives:
- every household's state wealth is the same in both equilibria;
- the weights w_h are the same;
- the price of every issue held in either equilibrium is the same;
- every aggregate volume is the same.

With one issue this gives 752's `eq_unique`: the price is the same because the issue is held, and the budgets then fix
holdings.

## Path (`path_unique_multi`)

The 751 savings rule S_{t+1} = β(W(u_t)(σ_t) + y) uses only state wealth. So two 751 paths with the same initial savings
have the same savings, the same state wealth and the same weights at every date, for any number of issues.

## Not claimed (facts, not gaps)
- Individual holdings when issues are redundant (666): only state wealth is pinned down.
- The price of an issue held in neither equilibrium: any price at or below cost clears with zero supply.

## Witness / NEGATIVE backfill (check-first, this round)
No witness/NEGATIVE pair was present in `formal/MultiIssueUnique.lean`;
added `MultiIssueUnique.multi_unique_witness` (two households/issues
`Fin 2`, one state `Unit`, `θ = 1/8`, `K = 2`, `c = 0`, `π = R = y = S = 1`;
equilibrium from 749 `a3_hetero`, conclusion by `multi_unique` applied by
name) and `MultiIssueUnique.multi_unique_without_positive_savings_NEGATIVE`
(same model with `S = ![0,1]`, dropping the named hypothesis
`hS : ∀ h, 0 < S h`; household 0 holds/spends nothing so its weight is
unpinned — weights `![1,3]` and `![2,3]` both give equilibria), each with
a qualified `#print axioms`. Note label PROVED aligns with the module
header (Status: PROVED); no mismatch. Honest status of this round: the
additions are **not compiled** (no local compile run) and the new axiom
audits are **not in evidence** until a compile/CI verdict covers them.
