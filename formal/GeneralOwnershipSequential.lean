/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import GeneralOwnershipEconomy
import InfiniteSequential
set_option linter.unusedSectionVars false
/-!
# Sequential ownership: finite production bridge and infinite blocks
Status: PROVED as stated, PARTIAL as general Module 1. This file does not
claim an endogenous claim market. Holdings are supplied shares renamed
`alpha k i j := theta i j`; the identity that they sum to one is accounting
and CANCELS by the supplied share primitive. Portfolio choice, claim trade,
issuance, and capital gains are OPEN. No household chooses holdings here,
no claim price clears a market, and nobody trades at the valuation
`claimValue` defined below.
Two results, built on the existing base without reproving existence.

1. Finite sequential production bridge. A `GeneralOwnership.ProdEconomy`
over dates `Fin T` is fed into a `SeqEconomy I K (Fin T) G` with net-output
set `flatten '' pathSet`, capital-call bound `cap`, and the funded-call
primitive `sum_k theta i k * cap k g < omega i t g` at every date and good.
Composing `SeqEconomy.sequential_equilibrium` by name gives per-date
budgets (not one budget over all dates), per-date clearing, production
maximising total dated value, and recovery of the stock, investment and
output tuple behind each sector net-output path. Per-date dividends
`theta i k * vd p t (y k)` can be negative at a capital-call date; no sign
is claimed for them. Per-date budget exhaustion is derived from strict
monotonicity `U_mono`: unspent wealth at a date would buy a small uniform
increase at that date and raise utility, contradicting optimality.
Complementary slackness at every date and good is derived from aggregate
budget exhaustion, the holdings accounting identity, and clearing. This is
a bridge to sequential budgets, not an equivalence theorem between dated
and sequential equilibrium: no converse is proved.

2. Infinite sequence of finite blocks. Periods `k : Nat`, each a
`SeqEconomy I J D G` where `D` is a finite type of contingent shock or date
nodes inside the period. Budgets and clearing hold at every node, so nodes
are not dates relabelled without content. There is still no shock tree: no
parent node, no measurability of portfolios with respect to a filtration,
and no ex ante claim trade before the node is known. Trade and budgets are
node by node ex post. Stock resets every block: no production, storage,
saving or claim trade links one period to the next, and shares are the same
supplied `theta` in every period.

The utility bound is repaired relative to
`InfiniteSequential.infinite_sequential`: boundedness is assumed only on
nonnegative bundles, `0 <= U i x <= B` when `x` is pointwise nonnegative.
Assuming the bound on all bundles together with concave strictly monotone
utilities on the whole space would be vacuous, so ProdEconomy utilities are
not fed into an all-bundle bound anywhere in this file. The infinite
headline is proved here by composing per-block
`SeqEconomy.sequential_equilibrium` with
`InfiniteSequential.summable_disc`, rather than by applying
`infinite_sequential` with its stronger bound.

Valuation layer. Node weights `pi d >= 0` with `sum_d pi d = 1` and a
uniform production bound `YB` on every feasible plan give a pi-weighted
sector node value per period, bounded in absolute value by `YB` because
node prices lie in the simplex. The valuation
`claimValue pi beta p y k j = sum'_m beta^m * weightedNodeValue pi p y (k+m) j`
is summable for `beta` in `[0, 1)` and satisfies the recursion
`claimValue k = weightedNodeValue k + beta * claimValue (k+1)`. This
recursion is a valuation identity and CANCELS by the definition of the
series. It is not a market recursion: there is no resale receiver, no
buyer at `claimValue`, and no capital gain is paid to anyone. The unweighted
sum over nodes is called `nodeValueSum`, not a claim price, because `D`
indexes shock nodes and nobody trades a claim at that sum. It equals total
sector value and is nonnegative by maximisation against inaction.

Leak table.
* Node dividends: PAID by sector node net-output value, split by supplied
  holdings summing to one. The split identity CANCELS by accounting.
* Household node or date budget: PAID by endowment value at that node or
  date plus dividends there. No borrowing across nodes, dates or periods.
* Holdings summing to one: CANCELS. Supplied shares renamed, not clearing
  by price, not portfolio choice. Portfolio choice is NOWHERE.
* `claimValue` recursion: CANCELS as a series identity. Resale receiver
  NOWHERE, trade at `claimValue` NOWHERE, capital gains NOWHERE.
* Clearing slack value: complementary slackness is derived in the finite
  bridge, so slack value is zero there. In the infinite blocks slack is an
  inequality only; physical slack receiver NOWHERE.
* Cross-period production, storage, saving, stock carry-over: NOWHERE.
  Stock resets each finite block and each infinite period.
* Shock tree, filtration, measurability, ex ante trade: NOWHERE, OPEN.

Witness. Two households holding one half each, one sector, shock nodes
`Bool`, one good, node weights one half each, production set the box
`0 <= y s <= 1` at both nodes, unit endowments, constant utility `1 / 2`
satisfying the repaired orthant bound. Production maximisation forces
output one at both nodes, so each household dividend is one half at each
node and one summed over nodes, the pi-weighted sector value is one every
period, and `claimValue` at discount factor one half is exactly two.

NEGATIVE suite, exact scope. At `beta = 1` the claim valuation series for
the witness diverges, since every term is one; this kills the valuation
series at `beta = 1`, not equilibrium existence. Dropping holdings summing
to one leaks: aggregate dividends equal total holdings times sector node
value, so with two quarter holdings and sector value eight, aggregate
dividends are four. The accounting identity is load-bearing for dividends
being paid exactly once.
-/

noncomputable section

open scoped BigOperators
open MaximumTheorem SequentialEconomy

namespace GeneralOwnershipSequential

variable {I J D G : Type*} [Fintype I] [Fintype J] [Fintype D] [Fintype G]
  [Nonempty D] [Nonempty G] [DecidableEq D] [DecidableEq G]

/-! ### Holdings, dividends, node value sums, valuation -/

/-- Holdings of sector `j` by household `i` in period `k`: the supplied
shares `theta`, renamed and held unchanged. Not a chosen portfolio. -/
def holdings (theta : I -> J -> ℝ) (_k : ℕ) (i : I) (j : J) : ℝ :=
  theta i j

/-- Dividend at one node: holdings share of sector node net-output value.
Can be negative at a capital-call node. -/
def nodeDividend (theta : I -> J -> ℝ) (p : D × G -> ℝ)
    (y : J -> D × G -> ℝ) (i : I) (j : J) (d : D) : ℝ :=
  theta i j * vd p d (y j)

/-- Dividend in period `k` at shock node `d`. -/
def dividend (theta : I -> J -> ℝ) (p : ℕ -> D × G -> ℝ)
    (y : ℕ -> J -> D × G -> ℝ) (k : ℕ) (i : I) (j : J) (d : D) : ℝ :=
  nodeDividend theta (p k) (y k) i j d

/-- Unweighted sum of sector node values over the shock nodes of a period.
Not a claim price: nobody trades at this sum. -/
def nodeValueSum (p : ℕ -> D × G -> ℝ) (y : ℕ -> J -> D × G -> ℝ)
    (k : ℕ) (j : J) : ℝ :=
  ∑ d, vd (p k) d (y k j)

/-- Pi-weighted sector node value in period `k`. -/
def weightedNodeValue (pi : D -> ℝ) (p : ℕ -> D × G -> ℝ)
    (y : ℕ -> J -> D × G -> ℝ) (k : ℕ) (j : J) : ℝ :=
  ∑ d, pi d * vd (p k) d (y k j)

/-- Discounted valuation of future pi-weighted sector node values. A
valuation identity only: no trade, resale or capital gain at this number. -/
def claimValue (pi : D -> ℝ) (beta : ℝ) (p : ℕ -> D × G -> ℝ)
    (y : ℕ -> J -> D × G -> ℝ) (k : ℕ) (j : J) : ℝ :=
  ∑' m, beta ^ m * weightedNodeValue pi p y (k + m) j

theorem holdings_nonneg {theta : I -> J -> ℝ}
    (htheta : ∀ i j, 0 ≤ theta i j) (k : ℕ) (i : I) (j : J) :
    0 ≤ holdings theta k i j :=
  htheta i j

/-- Holdings sum to one in every period and sector. Accounting identity
inherited from supplied shares; it CANCELS and is not market clearing. -/
theorem holdings_sum_one {theta : I -> J -> ℝ}
    (htheta : ∀ j, ∑ i, theta i j = 1) (k : ℕ) (j : J) :
    ∑ i, holdings theta k i j = 1 :=
  htheta j

/-- Aggregate node dividends are total holdings times sector node value:
the leak formula behind the share-sum NEGATIVE. -/
theorem aggregate_nodeDividend_formula (theta : I -> J -> ℝ)
    (p : D × G -> ℝ) (y : J -> D × G -> ℝ) (j : J) (d : D) :
    ∑ i, nodeDividend theta p y i j d
      = (∑ i, theta i j) * vd p d (y j) := by
  unfold nodeDividend
  rw [← Finset.sum_mul]

/-- With supplied shares summing to one, aggregate node dividends equal
sector node value exactly. -/
theorem aggregate_nodeDividend {theta : I -> J -> ℝ}
    (htheta : ∀ j, ∑ i, theta i j = 1)
    (p : D × G -> ℝ) (y : J -> D × G -> ℝ) (j : J) (d : D) :
    ∑ i, nodeDividend theta p y i j d = vd p d (y j) := by
  rw [aggregate_nodeDividend_formula, htheta j, one_mul]

theorem aggregate_dividend_node {theta : I -> J -> ℝ}
    (htheta : ∀ j, ∑ i, theta i j = 1)
    (p : ℕ -> D × G -> ℝ) (y : ℕ -> J -> D × G -> ℝ)
    (k : ℕ) (j : J) (d : D) :
    ∑ i, dividend theta p y k i j d = vd (p k) d (y k j) :=
  aggregate_nodeDividend htheta (p k) (y k) j d

/-- Aggregate dividends over households and nodes equal `nodeValueSum`.
Accounting identity, given supplied shares summing to one. -/
theorem aggregate_dividend_nodeValueSum {theta : I -> J -> ℝ}
    (htheta : ∀ j, ∑ i, theta i j = 1)
    (p : ℕ -> D × G -> ℝ) (y : ℕ -> J -> D × G -> ℝ)
    (k : ℕ) (j : J) :
    ∑ i, ∑ d, dividend theta p y k i j d = nodeValueSum p y k j := by
  rw [Finset.sum_comm]
  unfold nodeValueSum
  exact Finset.sum_congr rfl
    (fun d _ => aggregate_dividend_node htheta p y k j d)

/-- Aggregate pi-weighted dividends equal pi-weighted sector node value. -/
theorem aggregate_weighted_dividend {theta : I -> J -> ℝ}
    (htheta : ∀ j, ∑ i, theta i j = 1) (pi : D -> ℝ)
    (p : ℕ -> D × G -> ℝ) (y : ℕ -> J -> D × G -> ℝ)
    (k : ℕ) (j : J) :
    ∑ i, ∑ d, pi d * dividend theta p y k i j d
      = weightedNodeValue pi p y k j := by
  rw [Finset.sum_comm]
  unfold weightedNodeValue
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [← Finset.mul_sum, aggregate_dividend_node htheta p y k j d]

/-- Summing node values reassembles total sector value. -/
theorem nodeValueSum_eq_val (p : ℕ -> D × G -> ℝ)
    (y : ℕ -> J -> D × G -> ℝ) (k : ℕ) (j : J) :
    nodeValueSum p y k j = val (p k) (y k j) := by
  unfold nodeValueSum val vd
  rw [Fintype.sum_prod_type]

/-- Bridge to the finite dated value of `GeneralOwnershipEconomy`: dated
value is the sum over dates of node values of the flattened paths. -/
theorem value_eq_sum_vd {T : ℕ} [NeZero T]
    (p x : Fin T -> G -> ℝ) :
    GeneralOwnership.value p x
      = ∑ t, vd (GeneralOwnership.flatten p) t
          (GeneralOwnership.flatten x) :=
  rfl

/-- `nodeValueSum` is nonnegative when the sector plan maximises total
value and inaction is feasible. Node dividends may still be negative. -/
theorem nodeValueSum_nonneg_of_max (p : ℕ -> D × G -> ℝ)
    (y : ℕ -> J -> D × G -> ℝ) (k : ℕ) (j : J)
    (Yj : Set (D × G -> ℝ))
    (hmax : ∀ y' ∈ Yj, val (p k) y' ≤ val (p k) (y k j))
    (hzero : (0 : D × G -> ℝ) ∈ Yj) :
    0 ≤ nodeValueSum p y k j := by
  have h0 := hmax 0 hzero
  simp only [MaximumTheorem.val, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero] at h0
  rw [nodeValueSum_eq_val]
  exact h0

/-- Node value is bounded by the uniform production bound, since node
prices are nonnegative and sum to one over goods. -/
theorem abs_vd_le {p : D × G -> ℝ} (hp : p ∈ Pset D G)
    {z : D × G -> ℝ} {YB : ℝ} (hz : ∀ s, |z s| ≤ YB) (d : D) :
    |vd p d z| ≤ YB := by
  have hp0 : ∀ g, 0 ≤ p (d, g) := fun g => (hp d).1 g
  have hpsum : ∑ g, p (d, g) = 1 := (hp d).2
  have h1 : |vd p d z| ≤ ∑ g, p (d, g) * YB := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum (fun g _ => ?_)
    rw [abs_mul, abs_of_nonneg (hp0 g)]
    exact mul_le_mul_of_nonneg_left (hz (d, g)) (hp0 g)
  have h2 : ∑ g, p (d, g) * YB = YB := by
    rw [← Finset.sum_mul, hpsum, one_mul]
  rwa [h2] at h1

/-- Pi-weighted node value is bounded by the uniform production bound. -/
theorem abs_weightedNodeValue_le {pi : D -> ℝ}
    (hpi0 : ∀ d, 0 ≤ pi d) (hpi1 : ∑ d, pi d = 1)
    {p : ℕ -> D × G -> ℝ} (hp : ∀ k, p k ∈ Pset D G)
    {y : ℕ -> J -> D × G -> ℝ} {YB : ℝ}
    (hy : ∀ k j s, |y k j s| ≤ YB) (k : ℕ) (j : J) :
    |weightedNodeValue pi p y k j| ≤ YB := by
  have h1 : |weightedNodeValue pi p y k j| ≤ ∑ d, pi d * YB := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum (fun d _ => ?_)
    rw [abs_mul, abs_of_nonneg (hpi0 d)]
    exact mul_le_mul_of_nonneg_left
      (abs_vd_le (hp k) (fun s => hy k j s) d) (hpi0 d)
  have h2 : ∑ d, pi d * YB = YB := by
    rw [← Finset.sum_mul, hpi1, one_mul]
  rwa [h2] at h1

/-- The valuation series is summable under the uniform production bound. -/
theorem claimValue_summable {pi : D -> ℝ}
    (hpi0 : ∀ d, 0 ≤ pi d) (hpi1 : ∑ d, pi d = 1)
    {beta YB : ℝ} (hbeta0 : 0 ≤ beta) (hbeta1 : beta < 1)
    {p : ℕ -> D × G -> ℝ} (hp : ∀ k, p k ∈ Pset D G)
    {y : ℕ -> J -> D × G -> ℝ}
    (hy : ∀ k j s, |y k j s| ≤ YB) (k : ℕ) (j : J) :
    Summable (fun m => beta ^ m * weightedNodeValue pi p y (k + m) j) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hbeta0 hbeta1).mul_right YB)
    (fun m => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hbeta0 m)]
  exact mul_le_mul_of_nonneg_left
    (abs_weightedNodeValue_le hpi0 hpi1 hp hy (k + m) j)
    (pow_nonneg hbeta0 m)

/-- Valuation recursion. This identity CANCELS by the definition of the
series: no resale receiver, no trade at `claimValue`, no capital gain. -/
theorem claimValue_recursion (pi : D -> ℝ) (beta : ℝ)
    (p : ℕ -> D × G -> ℝ) (y : ℕ -> J -> D × G -> ℝ) (k : ℕ) (j : J)
    (hsum : Summable
      (fun m => beta ^ m * weightedNodeValue pi p y (k + m) j)) :
    claimValue pi beta p y k j
      = weightedNodeValue pi p y k j
        + beta * claimValue pi beta p y (k + 1) j := by
  unfold claimValue
  rw [hsum.tsum_eq_zero_add]
  have hshift : (fun m => beta ^ (m + 1)
        * weightedNodeValue pi p y (k + (m + 1)) j)
      = fun m => beta * (beta ^ m
        * weightedNodeValue pi p y (k + 1 + m) j) := by
    funext m
    have hidx : k + (m + 1) = k + 1 + m := by ring
    rw [hidx, pow_succ]
    ring
  simp only [pow_zero, one_mul, Nat.add_zero]
  rw [hshift, tsum_mul_left]

/-! ### Finite sequential production bridge -/

section FiniteBridge

variable {K : Type*} [Fintype K] [Nonempty I] {T : ℕ} [NeZero T]

/-- The sequential economy underneath a production economy: net-output set
`flatten '' pathSet`, capital-call bound `cap`, funded calls supplied as a
primitive hypothesis. Dates are `Fin T`; budgets will hold date by date. -/
def prodSeqEconomy (P : GeneralOwnership.ProdEconomy G I K T)
    (hfunded : ∀ i t g, ∑ k, P.θ i k * P.cap k g < P.ω i t g) :
    SeqEconomy I K (Fin T) G where
  toEconomy := P.toEconomy.toArrow
  c := fun k s => P.cap k s.2
  Y_call := by
    intro k z hz s
    obtain ⟨y0, hy0, rfl⟩ := hz
    obtain ⟨w, hw, rfl⟩ := hy0
    rw [P.mem_pathTupleSet] at hw
    have hcap := hw.2.2.2.1 s.1 s.2
    have hout := P.Φ_nonneg k _ _ _ (hw.2.2.2.2.1 s.1) s.2
    show -P.cap k s.2
      ≤ GeneralOwnership.flatten (w.2.2 - w.2.1) s
    simp only [GeneralOwnership.flatten, Pi.sub_apply]
    linarith
  funded := fun i s => hfunded i s.1 s.2

/-- **Finite sequential production equilibrium.** Composes
`SeqEconomy.sequential_equilibrium` by name on `prodSeqEconomy`. Per-date
budgets with per-date dividends (possibly negative), per-date clearing,
per-date budget exhaustion derived from `U_mono`, complementary slackness
derived from aggregate exhaustion, and the stock, investment and output
tuple recovered behind each net-output path. No equivalence with the dated
equilibrium is claimed, and shares are supplied, not chosen. -/
theorem prod_sequential_equilibrium
    (P : GeneralOwnership.ProdEconomy G I K T)
    (hfunded : ∀ i t g, ∑ k, P.θ i k * P.cap k g < P.ω i t g) :
    ∃ p : Fin T × G -> ℝ, ∃ x : I -> Fin T × G -> ℝ,
      ∃ y : K -> Fin T × G -> ℝ,
      ∃ s : K -> Fin (T + 1) -> G -> ℝ,
      ∃ inv out : K -> Fin T -> G -> ℝ,
      (p ∈ Pset (Fin T) G) ∧
      (∀ k, y k ∈ GeneralOwnership.flatten '' P.pathSet k ∧
        ∀ y' ∈ GeneralOwnership.flatten '' P.pathSet k,
          val p y' ≤ val p (y k)) ∧
      (∀ k, y k = GeneralOwnership.flatten (out k - inv k)) ∧
      (∀ k, (s k, inv k, out k) ∈ P.pathTupleSet k) ∧
      (∀ k, s k 0 = P.stock0 k ∧ (∀ n g, 0 ≤ s k n g) ∧
        (∀ t g, 0 ≤ inv k t g) ∧ (∀ t g, inv k t g ≤ P.cap k g) ∧
        (∀ t, out k t ∈ P.Φ k (s k t.castSucc) (inv k t)) ∧
        ∀ t g, s k t.succ g ≤ P.Δ k (s k t.castSucc) g + inv k t g) ∧
      (∀ t g, ∑ i, x i (t, g)
        ≤ ∑ i, GeneralOwnership.flatten (P.ω i) (t, g)
          + ∑ k, y k (t, g)) ∧
      (∀ i, (∀ u, 0 ≤ x i u) ∧
        ∀ t, vd p t (x i)
          = vd p t (GeneralOwnership.flatten (P.ω i))
            + ∑ k, nodeDividend P.θ p y i k t) ∧
      (∀ i, ∀ x' : Fin T × G -> ℝ, (∀ u, 0 ≤ x' u) ->
        (∀ t, vd p t x'
          ≤ vd p t (GeneralOwnership.flatten (P.ω i))
            + ∑ k, nodeDividend P.θ p y i k t) ->
        P.U i (GeneralOwnership.unflatten x')
          ≤ P.U i (GeneralOwnership.unflatten (x i))) ∧
      (∀ t g, p (t, g)
        * (∑ i, GeneralOwnership.flatten (P.ω i) (t, g)
          + ∑ k, y k (t, g) - ∑ i, x i (t, g)) = 0) ∧
      (∀ k t, ∑ i, nodeDividend P.θ p y i k t = vd p t (y k)) ∧
      (∀ k, ∑ i, P.θ i k = 1) := by
  obtain ⟨p, hp, x, y, hy, hx, hf⟩ :=
    (prodSeqEconomy P hfunded).sequential_equilibrium
      P.toEconomy.toArrow_hss
  -- Recover the production tuple behind each net-output path.
  have htuple : ∀ k, ∃ (sk : Fin (T + 1) -> G -> ℝ)
      (invk outk : Fin T -> G -> ℝ),
      (sk, invk, outk) ∈ P.pathTupleSet k ∧
        y k = GeneralOwnership.flatten (outk - invk) := by
    intro k
    obtain ⟨y0, hy0, hy0eq⟩ := (hy k).1
    obtain ⟨w, hw, hweq⟩ := hy0
    exact ⟨w.1, w.2.1, w.2.2, hw, by rw [← hy0eq, ← hweq]⟩
  choose s inv out hmem hy_eq using htuple
  have htuple_props : ∀ k, s k 0 = P.stock0 k ∧
      (∀ n g, 0 ≤ s k n g) ∧ (∀ t g, 0 ≤ inv k t g) ∧
      (∀ t g, inv k t g ≤ P.cap k g) ∧
      (∀ t, out k t ∈ P.Φ k (s k t.castSucc) (inv k t)) ∧
      ∀ t g, s k t.succ g ≤ P.Δ k (s k t.castSucc) g + inv k t g := by
    intro k
    have h := hmem k
    rw [P.mem_pathTupleSet] at h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  -- Per-date budget exhaustion from strict monotonicity.
  have hexhaust : ∀ i t, vd p t (x i)
      = vd p t (GeneralOwnership.flatten (P.ω i))
        + ∑ k, nodeDividend P.θ p y i k t := by
    intro i t
    set wealth := vd p t (GeneralOwnership.flatten (P.ω i))
      + ∑ k, nodeDividend P.θ p y i k t with hwealth
    refine le_antisymm ((hx i).2.1 t) ?_
    by_contra hcon
    have hlt : vd p t (x i) < wealth := not_le.1 hcon
    set eps := (wealth - vd p t (x i)) / 2 with heps
    have heps_pos : 0 < eps := by
      rw [heps]
      linarith
    set x' : Fin T × G -> ℝ :=
      fun u => x i u + (if u.1 = t then eps else 0) with hx'
    have hx'0 : ∀ u, 0 ≤ x' u := by
      intro u
      show 0 ≤ x i u + (if u.1 = t then eps else 0)
      split_ifs <;> linarith [(hx i).1 u, heps_pos.le]
    have hvd : ∀ t', vd p t' x'
        = vd p t' (x i) + (if t' = t then eps else 0) := by
      intro t'
      by_cases h : t' = t
      · split_ifs with h2
        swap
        · exact absurd h h2
        have hpsum : ∑ g, p (t', g) = 1 := (hp t').2
        unfold vd
        have hterm : ∀ g : G, p (t', g) * x' (t', g)
            = p (t', g) * x i (t', g) + p (t', g) * eps := by
          intro g
          show p (t', g) * (x i (t', g)
              + (if (t', g).1 = t then eps else 0))
            = p (t', g) * x i (t', g) + p (t', g) * eps
          split_ifs with h2
          · rw [mul_add]
          · exact absurd h h2
        rw [Finset.sum_congr rfl (fun g _ => hterm g),
          Finset.sum_add_distrib, ← Finset.sum_mul, hpsum, one_mul]
      · split_ifs with h2
        · exact absurd h2 h
        rw [add_zero]
        unfold vd
        refine Finset.sum_congr rfl (fun g _ => ?_)
        show p (t', g) * (x i (t', g)
            + (if (t', g).1 = t then eps else 0))
          = p (t', g) * x i (t', g)
        split_ifs with h3
        · exact absurd h3 h
        rw [add_zero]
    have hbud : ∀ t', vd p t' x'
        ≤ vd p t' (GeneralOwnership.flatten (P.ω i))
          + ∑ k, nodeDividend P.θ p y i k t' := by
      intro t'
      rw [hvd t']
      by_cases h : t' = t
      · split_ifs with h2
        swap
        · exact absurd h h2
        rw [heps]
        have hbud_t := (hx i).2.1 t
        rw [← h] at hbud_t
        have hwealth_t : wealth
            = vd p t' (GeneralOwnership.flatten (P.ω i))
              + ∑ k, nodeDividend P.θ p y i k t' := by
          rw [hwealth, h]
        linarith
      · split_ifs with h2
        · exact absurd h2 h
        rw [add_zero]
        exact (hx i).2.1 t'
    have hopt := (hx i).2.2 x' hx'0 hbud
    have hmono : P.U i (GeneralOwnership.unflatten (x i))
        < P.U i (GeneralOwnership.unflatten x') := by
      refine P.U_mono i _ _ (fun t' g => ?_) ⟨t, Classical.arbitrary G, ?_⟩
      · show x i (t', g)
          ≤ x i (t', g) + (if (t', g).1 = t then eps else 0)
        split_ifs <;> linarith [heps_pos.le]
      · show x i (t, Classical.arbitrary G)
          < x i (t, Classical.arbitrary G)
            + (if (t, Classical.arbitrary G).1 = t then eps else 0)
        split_ifs with h2
        · linarith
        · exact absurd rfl h2
    exact absurd hopt (not_le.2 hmono)
  -- Complementary slackness from aggregate exhaustion and clearing.
  have hcs : ∀ t g, p (t, g)
      * (∑ i, GeneralOwnership.flatten (P.ω i) (t, g)
        + ∑ k, y k (t, g) - ∑ i, x i (t, g)) = 0 := by
    intro t
    have hagg : ∑ i, vd p t (x i)
        = vd p t (∑ i, GeneralOwnership.flatten (P.ω i))
          + ∑ k, vd p t (y k) := by
      rw [vd_sum]
      have h1 : ∀ i, vd p t (x i)
          = vd p t (GeneralOwnership.flatten (P.ω i))
            + ∑ k, P.θ i k * vd p t (y k) := fun i => hexhaust i t
      rw [Finset.sum_congr rfl (fun i _ => h1 i),
        Finset.sum_add_distrib, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [← Finset.sum_mul, P.θ_sum k, one_mul]
    have hvd_slack : ∑ g, p (t, g)
          * (∑ i, GeneralOwnership.flatten (P.ω i) (t, g)
            + ∑ k, y k (t, g) - ∑ i, x i (t, g)) = 0 := by
      have h2 : vd p t ((∑ i, GeneralOwnership.flatten (P.ω i))
            + ∑ k, y k - ∑ i, x i) = 0 := by
        rw [vd_sub, vd_sum]
        have hadd : vd p t ((∑ i, GeneralOwnership.flatten (P.ω i))
              + ∑ k, y k)
            = vd p t (∑ i, GeneralOwnership.flatten (P.ω i))
              + ∑ k, vd p t (y k) := by
          have h := vd_lin p (∑ i, GeneralOwnership.flatten (P.ω i))
            (∑ k, y k) t 1 1
          simpa [vd_sum] using h
        rw [hadd, ← hagg]
        simp
      have h3 : vd p t ((∑ i, GeneralOwnership.flatten (P.ω i))
            + ∑ k, y k - ∑ i, x i)
          = ∑ g, p (t, g)
            * (∑ i, GeneralOwnership.flatten (P.ω i) (t, g)
              + ∑ k, y k (t, g) - ∑ i, x i (t, g)) := by
        unfold vd
        refine Finset.sum_congr rfl (fun g _ => ?_)
        simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply]
      rwa [h3] at h2
    have hnonneg : ∀ g ∈ Finset.univ, 0 ≤ p (t, g)
        * (∑ i, GeneralOwnership.flatten (P.ω i) (t, g)
          + ∑ k, y k (t, g) - ∑ i, x i (t, g)) := by
      intro g _
      have hp0 : 0 ≤ p (t, g) := (hp t).1 g
      refine mul_nonneg hp0 ?_
      have hfg : ∑ i, x i (t, g)
          ≤ ∑ i, GeneralOwnership.flatten (P.ω i) (t, g)
            + ∑ k, y k (t, g) := hf (t, g)
      linarith
    exact fun g =>
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hvd_slack g
        (Finset.mem_univ g)
  exact ⟨p, x, y, s, inv, out, hp, hy, hy_eq, hmem, htuple_props,
    fun t g => hf (t, g),
    fun i => ⟨(hx i).1, fun t => hexhaust i t⟩,
    fun i x' hx'0 hbud => (hx i).2.2 x' hx'0 hbud,
    hcs,
    fun k t => aggregate_nodeDividend P.θ_sum p y k t,
    P.θ_sum⟩

end FiniteBridge

/-! ### Infinite sequence of finite shock-node blocks -/

/-- **Infinite sequential shock-node equilibrium with valuation.**
Periods are finite shock-node blocks with node budgets and node clearing,
the same supplied shares every period, semistrict quasiconcavity, discount
factor in `[0, 1)`, utility bounded on nonnegative bundles only, node
weights `pi`, and a uniform production bound `YB`. Composes per-block
`SeqEconomy.sequential_equilibrium` and
`InfiniteSequential.summable_disc` by name. Exported: prices, production
maximisation, node clearing, node budgets with dividends, solvency,
discounted optimality, holdings accounting, aggregate dividend identities,
`nodeValueSum` nonnegative and equal to total sector value, and the
`claimValue` series summability and recursion. The recursion is a valuation
identity that CANCELS; holdings are supplied; stock resets each period; no
shock tree, measurability, ex ante trade, resale or capital gain. -/
theorem infinite_sequential_shock_valuation
    (E : ℕ -> SeqEconomy I J D G) (htheta : ∀ k, (E k).θ = (E 0).θ)
    (hss : ∀ k (i : I) (x x' : D × G -> ℝ),
      (E k).U i x < (E k).U i x' -> ∀ t : ℝ, 0 < t -> t < 1 ->
        (E k).U i x < (E k).U i ((1 - t) • x + t • x'))
    {beta B YB : ℝ} (hbeta0 : 0 ≤ beta) (hbeta1 : beta < 1)
    (hU : ∀ k i x, (∀ s, 0 ≤ x s) ->
      0 ≤ (E k).U i x ∧ (E k).U i x ≤ B)
    {pi : D -> ℝ} (hpi0 : ∀ d, 0 ≤ pi d) (hpi1 : ∑ d, pi d = 1)
    (hYB : ∀ k j, ∀ z ∈ (E k).Y j, ∀ s, |z s| ≤ YB) :
    ∃ p : ℕ -> D × G -> ℝ, ∃ x : ℕ -> I -> D × G -> ℝ,
      ∃ y : ℕ -> J -> D × G -> ℝ,
      (∀ k, p k ∈ Pset D G) ∧
      (∀ k j, y k j ∈ (E k).Y j ∧
        ∀ y' ∈ (E k).Y j, val (p k) y' ≤ val (p k) (y k j)) ∧
      (∀ k d g, ∑ i, x k i (d, g)
        ≤ ∑ i, (E k).ω i (d, g) + ∑ j, y k j (d, g)) ∧
      (∀ k i, (∀ s, 0 ≤ x k i s) ∧
        ∀ d, vd (p k) d (x k i) ≤ vd (p k) d ((E k).ω i)
          + ∑ j, dividend (E 0).θ p y k i j d) ∧
      (∀ k i d, 0 < vd (p k) d ((E k).ω i)
        + ∑ j, dividend (E 0).θ p y k i j d) ∧
      (∀ i, Summable (fun k => beta ^ k * (E k).U i (x k i)) ∧
        ∀ x' : ℕ -> D × G -> ℝ, (∀ k s, 0 ≤ x' k s) ->
          (∀ k d, vd (p k) d (x' k) ≤ vd (p k) d ((E k).ω i)
            + ∑ j, dividend (E 0).θ p y k i j d) ->
          ∑' k, beta ^ k * (E k).U i (x' k)
            ≤ ∑' k, beta ^ k * (E k).U i (x k i)) ∧
      (∀ k i j, 0 ≤ holdings (E 0).θ k i j) ∧
      (∀ k j, ∑ i, holdings (E 0).θ k i j = 1) ∧
      (∀ k j d, ∑ i, dividend (E 0).θ p y k i j d
        = vd (p k) d (y k j)) ∧
      (∀ k j, ∑ i, ∑ d, dividend (E 0).θ p y k i j d
        = nodeValueSum p y k j) ∧
      (∀ k j, ∑ i, ∑ d, pi d * dividend (E 0).θ p y k i j d
        = weightedNodeValue pi p y k j) ∧
      (∀ k j, 0 ≤ nodeValueSum p y k j) ∧
      (∀ k j, nodeValueSum p y k j = val (p k) (y k j)) ∧
      (∀ k j, Summable
        (fun m => beta ^ m * weightedNodeValue pi p y (k + m) j)) ∧
      (∀ k j, claimValue pi beta p y k j
        = weightedNodeValue pi p y k j
          + beta * claimValue pi beta p y (k + 1) j) := by
  choose p hp x y hy hx hf using
    fun k => (E k).sequential_equilibrium (hss k)
  have hyb : ∀ k j s, |y k j s| ≤ YB :=
    fun k j s => hYB k j (y k j) (hy k j).1 s
  have hbudget : ∀ k i, (∀ s, 0 ≤ x k i s) ∧
      ∀ d, vd (p k) d (x k i) ≤ vd (p k) d ((E k).ω i)
        + ∑ j, dividend (E 0).θ p y k i j d := by
    intro k i
    refine ⟨(hx k i).1, fun d => ?_⟩
    have h := (hx k i).2.1 d
    rwa [htheta k] at h
  have hsolv : ∀ k i d, 0 < vd (p k) d ((E k).ω i)
      + ∑ j, dividend (E 0).θ p y k i j d := by
    intro k i d
    have h := (E k).owner_solvent_each_date (p k) (hp k) (y k)
      (fun j => (hy k j).1) i d
    rwa [htheta k] at h
  have hopt : ∀ i, Summable (fun k => beta ^ k * (E k).U i (x k i)) ∧
      ∀ x' : ℕ -> D × G -> ℝ, (∀ k s, 0 ≤ x' k s) ->
        (∀ k d, vd (p k) d (x' k) ≤ vd (p k) d ((E k).ω i)
          + ∑ j, dividend (E 0).θ p y k i j d) ->
        ∑' k, beta ^ k * (E k).U i (x' k)
          ≤ ∑' k, beta ^ k * (E k).U i (x k i) := by
    intro i
    refine ⟨InfiniteSequential.summable_disc hbeta0 hbeta1 _
      (fun k => hU k i _ (hx k i).1), fun x' hx'0 hx'b => ?_⟩
    refine Summable.tsum_le_tsum (fun k => ?_)
      (InfiniteSequential.summable_disc hbeta0 hbeta1 _
        (fun k => hU k i _ (hx'0 k)))
      (InfiniteSequential.summable_disc hbeta0 hbeta1 _
        (fun k => hU k i _ (hx k i).1))
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hbeta0 k)
    refine (hx k i).2.2 (x' k) (hx'0 k) (fun d => ?_)
    have h := hx'b k d
    rwa [htheta k]
  exact ⟨p, x, y, hp, hy, fun k d g => hf k (d, g), hbudget, hsolv, hopt,
    fun k i j => holdings_nonneg (E 0).θ_nonneg k i j,
    fun k j => holdings_sum_one (E 0).θ_sum k j,
    fun k j d => aggregate_dividend_node (E 0).θ_sum p y k j d,
    fun k j => aggregate_dividend_nodeValueSum (E 0).θ_sum p y k j,
    fun k j => aggregate_weighted_dividend (E 0).θ_sum pi p y k j,
    fun k j => nodeValueSum_nonneg_of_max p y k j ((E k).Y j)
      (hy k j).2 ((E k).Y_zero j),
    fun k j => nodeValueSum_eq_val p y k j,
    fun k j => claimValue_summable hpi0 hpi1 hbeta0 hbeta1 hp hyb k j,
    fun k j => claimValue_recursion pi beta p y k j
      (claimValue_summable hpi0 hpi1 hbeta0 hbeta1 hp hyb k j)⟩

/-! ### Witness: forced production and dividends -/

/-- Two households, one sector, shock nodes `Bool`, one good. Each household
holds one half, production is the box between zero and one at both nodes,
endowments are one, utility is constant one half, satisfying the repaired
orthant bound. -/
def witnessEconomy : SeqEconomy (Fin 2) Unit Bool Unit where
  U := fun _ _ => 1 / 2
  U_cont := fun _ => continuous_const
  U_qc := fun _ r x hx _y _hy _a _b _ha _hb _hab => ⟨Set.mem_univ _, hx.2⟩
  ω := fun _ _ => 1
  ω_pos := fun _ _ => by norm_num
  θ := fun _ _ => 1 / 2
  θ_nonneg := fun _ _ => by norm_num
  θ_sum := fun _ => by norm_num [Fin.sum_univ_two]
  Y := fun _ => Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)
  Y_compact := fun _ =>
    isCompact_univ_pi (fun _ => isCompact_Icc)
  Y_convex := fun _ =>
    convex_pi (fun _ _ => convex_Icc (0 : ℝ) 1)
  Y_zero := by
    intro _
    simp
  M := 1
  M_nonneg := by norm_num
  c := fun _ _ => 0
  Y_call := by
    intro _ z hz s
    have h := hz s (Set.mem_univ s)
    simp only [Set.mem_Icc] at h
    linarith [h.1]
  funded := by
    intro i s
    simp

/-- At any production-maximising plan of the witness, output is one at both
nodes: node prices are one since there is one good, total value is the sum
of outputs, each at most one, and the all-ones plan is feasible. -/
theorem witness_output_forced {p : Bool × Unit -> ℝ}
    (hp : p ∈ Pset Bool Unit) {z : Bool × Unit -> ℝ}
    (hz : z ∈ witnessEconomy.Y ())
    (hmax : ∀ z' ∈ witnessEconomy.Y (), val p z' ≤ val p z) :
    ∀ d, z (d, ()) = 1 := by
  have hp1 : ∀ d, p (d, ()) = 1 := by
    intro d
    have h := (hp d).2
    simpa [SequentialEconomy.block] using h
  have hzle : ∀ d, z (d, ()) ≤ 1 := by
    intro d
    have h := hz (d, ()) (Set.mem_univ _)
    simp only [Set.mem_Icc] at h
    exact h.2
  have hones : (fun _ => (1 : ℝ)) ∈ witnessEconomy.Y () := by
    intro s _
    simp [Set.mem_Icc]
  have hval : val p z = z (false, ()) + z (true, ()) := by
    unfold val
    rw [Fintype.sum_prod_type]
    simp [Fintype.sum_bool, hp1]
  have hval1 : val p (fun _ => (1 : ℝ)) = 2 := by
    unfold val
    rw [Fintype.sum_prod_type]
    simp [Fintype.sum_bool, hp1]
  have hge := hmax _ hones
  rw [hval, hval1] at hge
  intro d
  have h1 := hzle false
  have h2 := hzle true
  cases d <;> linarith

/-- Witness: the infinite headline applied by name to the constant witness
sequence, node weights one half, discount factor one half, production bound
one. Exported: forced output one at both nodes, each household dividend one
half at each node and one summed over nodes, holdings accounting, node
budgets, node clearing, pi-weighted sector value one, valuation series
summable, recursion, and `claimValue` exactly two. -/
theorem infinite_sequential_shock_valuation_witness :
    ∃ p : ℕ -> Bool × Unit -> ℝ, ∃ x : ℕ -> Fin 2 -> Bool × Unit -> ℝ,
      ∃ y : ℕ -> Unit -> Bool × Unit -> ℝ,
      (∀ k, p k ∈ Pset Bool Unit) ∧
      (∀ k d, y k () (d, ()) = 1) ∧
      (∀ k d g, ∑ i, x k i (d, g)
        ≤ ∑ i, witnessEconomy.ω i (d, g) + ∑ j, y k j (d, g)) ∧
      (∀ k i d, vd (p k) d (x k i)
        ≤ vd (p k) d (witnessEconomy.ω i)
          + ∑ j, dividend witnessEconomy.θ p y k i j d) ∧
      (∀ k j, ∑ i, holdings witnessEconomy.θ k i j = 1) ∧
      (∀ k i d, dividend witnessEconomy.θ p y k i () d = 1 / 2) ∧
      (∀ k i, ∑ d, dividend witnessEconomy.θ p y k i () d = 1) ∧
      (∀ k, weightedNodeValue (fun _ => (1 / 2 : ℝ)) p y k () = 1) ∧
      (∀ k, Summable (fun m => (1 / 2 : ℝ) ^ m
        * weightedNodeValue (fun _ => (1 / 2 : ℝ)) p y (k + m) ())) ∧
      (∀ k, claimValue (fun _ => (1 / 2 : ℝ)) (1 / 2) p y k ()
        = weightedNodeValue (fun _ => (1 / 2 : ℝ)) p y k ()
          + (1 / 2) * claimValue (fun _ => (1 / 2 : ℝ)) (1 / 2) p y
              (k + 1) ()) ∧
      (claimValue (fun _ => (1 / 2 : ℝ)) (1 / 2) p y 0 () = 2) := by
  obtain ⟨p, x, y, hp, hy, hf, hx, _hsolv, _hopt, _hnn, hhold, _hdiv,
      _hagg, _hwagg, _hnvs, _hnvsval, hsum, hrec⟩ :=
    infinite_sequential_shock_valuation (I := Fin 2) (J := Unit)
      (D := Bool) (G := Unit) (beta := (1 / 2 : ℝ)) (B := (1 : ℝ))
      (YB := (1 : ℝ)) (pi := fun _ => (1 / 2 : ℝ))
      (fun _ => witnessEconomy) (fun _ => rfl)
      (fun _k _i _x _x' h _t _ht0 _ht1 => absurd h (lt_irrefl (1 / 2 : ℝ)))
      (by norm_num) (by norm_num)
      (fun _k _i _x _hx => ⟨by show (0 : ℝ) ≤ 1 / 2; norm_num,
        by show (1 / 2 : ℝ) ≤ 1; norm_num⟩)
      (fun _ => by norm_num)
      (by norm_num [Fintype.sum_bool])
      (by
        intro _k _j z hz s
        have h := hz s (Set.mem_univ s)
        simp only [Set.mem_Icc] at h
        rw [abs_le]
        constructor <;> linarith [h.1, h.2])
  have hforced : ∀ k d, y k () (d, ()) = 1 :=
    fun k d => witness_output_forced (hp k) (hy k ()).1 (hy k ()).2 d
  have hp1 : ∀ k d, p k (d, ()) = 1 := by
    intro k d
    have h := (hp k d).2
    simpa [SequentialEconomy.block] using h
  have hvd : ∀ k d, vd (p k) d (y k ()) = 1 := by
    intro k d
    unfold vd
    simp [hp1 k d, hforced k d]
  have hdividend : ∀ k i d,
      dividend witnessEconomy.θ p y k i () d = 1 / 2 := by
    intro k i d
    unfold dividend nodeDividend
    rw [hvd k d]
    show (1 / 2 : ℝ) * 1 = 1 / 2
    norm_num
  have hweighted : ∀ k,
      weightedNodeValue (fun _ => (1 / 2 : ℝ)) p y k () = 1 := by
    intro k
    unfold weightedNodeValue
    rw [Fintype.sum_bool, hvd k false, hvd k true]
    norm_num
  have hclaim : claimValue (fun _ => (1 / 2 : ℝ)) (1 / 2) p y 0 () = 2 := by
    unfold claimValue
    have hterm : ∀ m, (1 / 2 : ℝ) ^ m
        * weightedNodeValue (fun _ => (1 / 2 : ℝ)) p y (0 + m) ()
        = (1 / 2 : ℝ) ^ m := by
      intro m
      rw [hweighted (0 + m), mul_one]
    rw [tsum_congr hterm, tsum_geometric_of_lt_one]
    · norm_num
    · norm_num
    · norm_num
  exact ⟨p, x, y, hp, hforced, hf, fun k i d => (hx k i).2 d, hhold,
    hdividend,
    fun k i => by
      rw [Fintype.sum_bool, hdividend k i false, hdividend k i true]
      norm_num,
    hweighted, fun k => hsum k (), fun k => hrec k (), hclaim⟩

/-! ### NEGATIVE suite -/

/-- NEGATIVE at `beta = 1`, exact scope: for any production-maximising
witness plans, every pi-weighted sector value term is one, so the valuation
series at discount factor one diverges. This kills the valuation series,
not equilibrium existence. -/
theorem claimValue_NEGATIVE_beta_one
    {p : ℕ -> Bool × Unit -> ℝ} (hp : ∀ k, p k ∈ Pset Bool Unit)
    {y : ℕ -> Unit -> Bool × Unit -> ℝ}
    (hy : ∀ k, y k () ∈ witnessEconomy.Y ()
      ∧ ∀ z' ∈ witnessEconomy.Y (), val (p k) z' ≤ val (p k) (y k ())) :
    ¬ Summable (fun m => (1 : ℝ) ^ m
      * weightedNodeValue (fun _ => (1 / 2 : ℝ)) p y (0 + m) ()) := by
  have hweighted : ∀ m,
      weightedNodeValue (fun _ => (1 / 2 : ℝ)) p y (0 + m) () = 1 := by
    intro m
    have hforced := witness_output_forced (hp (0 + m)) (hy (0 + m)).1
      (hy (0 + m)).2
    have hp1 : ∀ d, p (0 + m) (d, ()) = 1 := by
      intro d
      have h := (hp (0 + m) d).2
      simpa [SequentialEconomy.block] using h
    have hvd : ∀ d, vd (p (0 + m)) d (y (0 + m) ()) = 1 := by
      intro d
      simp only [zero_add] at hp1 hforced
      unfold vd
      simp [hp1 d, hforced d]
    unfold weightedNodeValue
    rw [Fintype.sum_bool, hvd false, hvd true]
    norm_num
  intro hsum
  have hconst : Summable (fun _ : ℕ => (1 : ℝ)) := by
    have h := hsum
    simp only [one_pow, hweighted, one_mul] at h
    exact h
  have hlim := hconst.tendsto_atTop_zero
  have heq : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  norm_num at heq

/-- NEGATIVE, dropping holdings summing to one: if total holdings differ
from one and sector node value is nonzero, aggregate node dividends differ
from sector node value. -/
theorem aggregate_nodeDividend_NEGATIVE_share_sum (theta : I -> J -> ℝ)
    (p : D × G -> ℝ) (y : J -> D × G -> ℝ) (j : J) (d : D)
    (hsum : ∑ i, theta i j ≠ 1) (hvd : vd p d (y j) ≠ 0) :
    ∑ i, nodeDividend theta p y i j d ≠ vd p d (y j) := by
  intro h
  rw [aggregate_nodeDividend_formula] at h
  have hone : (∑ i, theta i j) = 1 := by
    apply mul_right_cancel₀ hvd
    rw [h, one_mul]
  exact hsum hone

/-- Concrete leak numbers: two quarter holdings sum to one half, sector
node value is eight, aggregate dividends are four. Half the sector value
has no receiver. -/
theorem share_sum_leak_example :
    (∑ i : Fin 2, nodeDividend (fun _ _ => (1 / 4 : ℝ))
        ((fun _ => (1 : ℝ)) : Unit × Unit -> ℝ)
        ((fun _ _ => (8 : ℝ)) : Unit -> Unit × Unit -> ℝ) i () () = 4) ∧
    (vd ((fun _ => (1 : ℝ)) : Unit × Unit -> ℝ) () (fun _ => (8 : ℝ))
      = 8) ∧
    (∑ i : Fin 2, nodeDividend (fun _ _ => (1 / 4 : ℝ))
        ((fun _ => (1 : ℝ)) : Unit × Unit -> ℝ)
        ((fun _ _ => (8 : ℝ)) : Unit -> Unit × Unit -> ℝ) i () ()
      ≠ vd ((fun _ => (1 : ℝ)) : Unit × Unit -> ℝ) ()
          (fun _ => (8 : ℝ))) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [nodeDividend, vd, Fin.sum_univ_two]

end GeneralOwnershipSequential

end

#print axioms GeneralOwnershipSequential.aggregate_dividend_nodeValueSum
#print axioms GeneralOwnershipSequential.aggregate_weighted_dividend
#print axioms GeneralOwnershipSequential.value_eq_sum_vd
#print axioms GeneralOwnershipSequential.claimValue_summable
#print axioms GeneralOwnershipSequential.claimValue_recursion
#print axioms GeneralOwnershipSequential.prod_sequential_equilibrium
#print axioms GeneralOwnershipSequential.infinite_sequential_shock_valuation
#print axioms GeneralOwnershipSequential.infinite_sequential_shock_valuation_witness
#print axioms GeneralOwnershipSequential.claimValue_NEGATIVE_beta_one
#print axioms GeneralOwnershipSequential.aggregate_nodeDividend_NEGATIVE_share_sum
#print axioms GeneralOwnershipSequential.share_sum_leak_example
