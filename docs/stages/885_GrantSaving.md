# Stage 885 — GrantSaving (saving and issuance on one path)

Status: PARTIAL

File: [`formal/GrantSaving.lean`](../../formal/GrantSaving.lean) (13 audited declarations; imports Mathlib, `FixedPointTheorems.brouwer`, `VotedOwnership`). This backfill edit was not compiled and no CI verdict for it is in evidence.

Stage 882 had households save optimally, and it had issuance with an equal grant. It did not put
the two on one path. The difficulty is that a grant is income. A household that expects grants
does not save the fraction `β` of its financial wealth. This stage handles that and then studies
the joint path of shares.

**Part A. Grants are wealth.** Let `g_t` be the grant at date `t` and `H_t` the value of future
grants, with `R H_t = g_{t+1} + H_{t+1}`. Financial wealth moves by
`W_{t+1} = R (W_t - c_t) + g_{t+1}`.
* `grant_total_wealth`: total wealth `X = W + H` moves by `X_{t+1} = R (X_t - c_t)`, with no
  grant term.
* `grant_rule_optimal`: every plan with `0 < c_t < W_t + H_t` has utility at most the saver
  value at `W_0 + H_0`. `grant_rule_value`: consuming `1 - β` of total wealth reaches it.
So the log saver saves the fraction `β` of total wealth, grants included. Stage 882's
`impatient_share_vanishes` then applies to total wealth.

**Part B. The no-debt limit must bind.** `forced_binding`: take two households following the
total-wealth rule, `k` less patient than `h`. If the value of grants to `k` stays at least a fixed
fraction `η > 0` of the total wealth of `h`, then at some date the financial wealth of `k`
(`X_k - H`) is negative. Equal grants make this the generic case. So a household that cannot
borrow against future grants cannot follow the unconstrained rule. Its borrowing limit binds.

**Part C. The joint share path.** One date of the joint path applies the patience step
`s ↦ β s / Σ β s` (the share update of Stage 882 when every household saves its rule) and then
issuance with rule `λ`.
* `jointStep_simplex`, `jointPath_simplex`: shares stay a distribution.
* `joint_floor`: from date one on, every household holds at least `(1 - λ) γ / n / (1 + γ)`.
* `stationary_exists`: for `0 ≤ λ ≤ 1`, a stationary distribution of shares exists (Brouwer on
  the simplex), and every household holds at least the floor in it. With `λ < 1` and `γ > 0`
  the floor is positive, so no household vanishes in the long run, whatever its patience.
  Compare Stage 884, where `λ = 1` and impatient households vanish.

## Not claimed

The joint path with the borrowing limit binding (Part C uses the unconstrained patience step), uniqueness of the stationary distribution, and convergence to it.

## Witness and NEGATIVE

- `stationary_exists_witness` applies `stationary_exists` by name at two households (`Fin 2`), `γ = 1`, `λ = 1 / 2` and equal patience `β = fun _ : Fin 2 => 1 / 2`: a stationary distribution exists with every household at or above the equal-grant floor.
- `stationary_exists_NEGATIVE` drops the single named hypothesis `hl0` (`0 ≤ lam`): the same model with `λ = -1` (`hl1` still holds). The joint step sends every share to `1 / 4`, so a fixed distribution would sum to `1 / 2`, not one.
- Label mismatch flagged: the formal header states no PROVED/PARTIAL label, while this note keeps PARTIAL (Part C uses the unconstrained patience step; uniqueness and convergence are not claimed). The label is not upgraded.
