# Stage 1019: ReproductionBridge (from produced-capital equilibrium to stationary reproduction)

File: [`formal/ReproductionBridge.lean`](../../formal/ReproductionBridge.lean) (28 audited declarations; imports Mathlib, `DerivedOutput`, `IntegratedStationary`, `SelfReproduction`, `HawkinsSimon`). Label: **PARTIAL**, aligned with the formal header. The witness/NEGATIVE backfill below is not compiled in this round and has no CI verdict in evidence.

## The two frameworks

Stage 876 is linear Leontief: a reproduction is a stock `x ≥ 0` with `x = A x + c`, labour
`l · x`, prices `p = (1 + π) p A + w l`. Stage 1015 is one-good Cobb-Douglas: a stationary state
has `K = s Y + (1 - δ) K` with `Y = A K^α L^(1-α)`, `L = Leq K`. They meet on the ray of the
stationary activity. Each period the gross stock `X = Y + (1 - δ) K` is split into capital
carried forward `K` and consumption `C = (1 - s) Y`. Cobb-Douglas has constant returns, so along
that ray the technology is exactly a fixed-coefficient process with `a = K / X`, `l = L / X`.

## Proved

* `gross_ray`, `coef_ray`: `X(cK, cL) = c X(K, L)` for `c > 0`, and the coefficients `(a, l)`
  are the same at every point of the ray.
* `stationary_leontief`: every Stage 1015 stationary state satisfies `X = a X + C`, `a X = K`.
* `a_lt_one_iff`, `hawkins_simon_iff`, `selfrep_productive`: Stage 875's Hawkins-Simon
  condition, and Stage 876's productivity, hold for the stationary activity **iff `s < 1`**
  (iff stationary consumption is positive). This is the one extra condition the bridge needs.
* `stationary_reproduction`: with `s < 1` the stationary state is a Stage 876 reproduction
  (`X ≥ 0`, `X = A X + C`, `C ≥ 0`, labour `l X = L`), and by Stage 875's `leontief_unique` every
  non-negative reproducing stock equals `X`; so Stage 876's `leontief_solution` returns `X`.
* `multi_reproduction`: with a composition `v > 0`, `Σ v = 1`, the rank-one `G`-good matrix
  `A_G g j = a v g` reproduces `C v` from `X v`, and is Stage 876-productive iff `s < 1`.
* `price_identity`, `price_unique_one`, `owner_lt_one`: at the unit goods price
  `1 = (1 + π) a + w l` with `π = r - δ`, and the unit price is the only solution of Stage 876's
  price equation. The ownership return of Stage 876 is the net rent of Stage 1015.
  `owner_receipt_stationary`: Stage 876's `owner_receipt` at this price.
* `pi_formula`, `pi_nonneg_iff`: `π = δ (α - s) / s`, so `π ≥ 0` iff `s ≤ α`.
  `ownership_prices_apply`: under `s ≤ α`, Stage 876's `ownership_prices` applies to the
  stationary activity. `pi_sstar`: at `s = s*`, `β (1 + π) = 1`.
* `Yd_stationary`, `derived_stationary_capacity`, `integrated_stationary_capacity`: at the
  stationary capital the Stage 1018 capacity level is the stationary output at every date (also
  along Stage 1014's path started there), so the derived Stage 874 economy has date-invariant
  capacity sets, with total capacity `X - (1 - δ) K = Y`.
* `derived_stationary_equilibrium`: that date-invariant Stage 874 economy has an equilibrium
  (only `hss` assumed), with every enterprise producing to capacity in value and positive wealth.

Status: **PARTIAL.**

**Backfill witness and NEGATIVE** (not compiled, no CI verdict in evidence).

* `witness_stationary_reproduction`: `stationary_reproduction` applied by name at one type
  (`Fin 1`) of mass `2`, income `0`, leisure weight `1`, `κ = 1`, `A = 1`,
  `α = s = δ = lam = 1 / 2`, stationary `K = L = 1`, `w = r = 1 / 2`, `γ = 1`, hours `1 / 2`,
  shares `1`.
* `stationary_reproduction_NEGATIVE_dropping_hs1`: same one-type model with `K = L = 1`,
  `δ = lam = 1 / 2`, `γ = 1`, hours `1 / 2`, shares `1`, but `s = 1` (with `A = 1 / 2`,
  `w = r = 1 / 4`, so the stationary state still exists), dropping the named hypothesis
  `hs1` (`s < 1`); the one-good process is then not productive.

## The gap

The correspondence that holds is exact at the level of the stationary state: it reproduces in
Stage 876's sense (one good, or `G` goods with the rank-one recipe matrix) iff `s < 1`, with
Stage 876's ownership return equal to the net rent. What is not proved is that the Stage 874
equilibrium allocation on those stationary primitives (consumption, storage through Stage 874's
matrix `A`, share holdings, prices) is the constant reproduction path. Stage 874 has a finite
horizon with a zero terminal share price, so its allocation cannot be constant to the end, while
Stage 876 runs forever. Stage 877's main open item (the equilibrium path is the reproduction path)
therefore stays open. The multi-good correspondence uses the recipe's rank-one matrix, not the
general input-output matrix of Stage 874.

Update (Stage 1109): at `s = s*` the conditions `s < 1` and `s ≤ α` hold by themselves, and the infinite-horizon equilibrium is the reproduction path with optimal households. Only the finite-horizon Stage 874 identity stays OPEN.
