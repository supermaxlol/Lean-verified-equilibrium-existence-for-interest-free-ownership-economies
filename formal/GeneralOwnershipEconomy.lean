/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ArrowDebreuGeneral

set_option linter.unusedSectionVars false

/-!
# General productive-ownership economy, finite horizon (Module 1)

Roadmap: `docs/roadmap/GENERAL_OWNERSHIP_THEORY.md`, Module 1.

Primitives, with no CRRA and no Cobb-Douglas functional form anywhere:

* arbitrary finite commodity space `G`, finite households `I`, finite
  productive sectors `K`, finite horizon `Fin T` with `T > 0`;
* household utilities `U i : (Fin T -> G -> Real) -> Real`, continuous,
  concave and strictly monotone in every dated commodity;
* sector net-output path sets `Y k`, compact and convex, containing
  inaction. Compactness is the bounded form of closedness used by the
  landed existence engine; unbounded constant-returns technology is
  not included;
* a multi-stock depreciation operator `Delta k` per sector, continuous,
  monotone, concave (`Delta_concave`), nonnegative on nonnegative
  stocks and never above the stock it depreciates, with initial
  stocks `stock0 k`;
* technology consistency `Y_decomp`: every feasible net-output path
  `y` decomposes as `y = out - inv` with nonnegative output and
  investment paths and a stock path starting at `stock0 k` with
  `s (t+1) <= Delta k (s t) + inv t` at every date. The inequality
  is free disposal of stock. In `Economy` this field is supplied,
  not derived from a production function. `ProdEconomy` below
  derives it from a production map;
* ownership shares `theta i k`, supplied, nonnegative, summing to one
  over households for each sector. Ownership trade, portfolio choice
  and issuance are not in this module: shares do not clear here.

There is no primitive interest-bearing loan contract in the structure:
household income is endowment value plus dividends, and dividends are
shares of sector net-output value.

Headline `general_ownership_equilibrium_exists` composes
`ArrowDebreu.Economy.competitive_equilibrium` by name on dated
commodities `Fin T x G` (itself Gale-Nikaido-Debreu via the pinned
Kakutani theorem) and derives the ownership layer on top: dated
prices split into date weights `lam t` and spot prices `spot t` in
the simplex over `G`; a claim price `q k >= 0` per sector equal to
sector net-output value; dividends `d i k = theta i k * q k`
exhausting `q k` over households; budget exhaustion; and the stock
recursion at the equilibrium net-output path.

`ProdEconomy` replaces the supplied net-output set by production
primitives: a production map `Phi k s inv`, the set of outputs
feasible from stock `s` and investment `inv`, whose graph
`{(s, inv, out)}` over nonnegative `s` and `inv` is convex and
closed, with a uniform output bound and an investment cap.
`pathTupleSet` is the set of stock, investment and output paths
with `s 0 = stock0 k`, `inv` at or below the cap,
`out t` in `Phi k (s t) (inv t)` and
`s (t+1) <= Delta k (s t) + inv t`. It is proved convex (graph
convexity plus `Delta_concave`) and compact (closed graph plus the
cap and the output bound), and it contains a zero net-output path.
`pathSet` is its image under `out - inv`, hence convex and compact
and containing zero. `ProdEconomy.toEconomy` feeds `pathSet` into
`Economy`, and `production_ownership_equilibrium_exists` composes
`general_ownership_equilibrium_exists` by name and adds
`out t` in `Phi k (s t) (inv t)` and `inv` at or below the cap at
the equilibrium tuple. The cap and the output bound are primitives
of this module: unbounded investment is not included, and the
NEGATIVE below shows only that compactness fails without a cap,
not that equilibrium fails.

Status: PROVED as stated, PARTIAL as Module 1 of the roadmap.
Named OPEN items, none of them proved here. Infinite horizon: the
diagonal limit for general utilities and technologies is OPEN, and
an infinite horizon is not one more finite round. Sequential
trading: equivalence between the dated-commodity equilibrium here
and a sequential spot and claim market equilibrium is OPEN.
Shocks: dates are deterministic, there is no shock tree, and
relabelling a date as a shock node would not add shocks; a
shock-tree version is OPEN. Claim-market clearing: ownership
shares are supplied and do not clear here, so claim clearing is
OPEN. The claim price `q k` is defined as the dated value of sector
net output and dividends exhaust it by construction; that present
value identity cancels by definition and is not a sequential claim
price recursion with capital gains, which is OPEN. Physical slack
in clearing has no named receiver; complementary slackness makes
its value zero. Unspent budget is excluded by budget exhaustion,
which is derived from strict monotonicity.

Witness: two households, two goods, one sector, two dates, kinked
non-CRRA utilities, a Leontief-proportions segment technology (not
Cobb-Douglas), and two depreciation rates. The equilibrium sector
value and net output are proved positive and nonzero there.

NEGATIVE suite, with exact scope. Nonconvex technology is a genuine
no-equilibrium example dropping convexity of the net-output set.
Zero survival endowment is arithmetic forcing of consumption to
zero under inaction production; existence at zero consumption is
not killed. Flat desirability drops strict monotonicity to a
constant utility and kills budget exhaustion and positive
consumption, not existence. Unbounded investment kills compactness
of the net-output ray only. Nonconvex production exhibits a
midpoint outside the production graph; the no-equilibrium
conclusion for nonconvex technology is the separate existing
example `nonconvex_technology_NEGATIVE`, cited there, and is not
claimed for the midpoint example itself.
-/

noncomputable section

open Finset BigOperators Topology

namespace GeneralOwnership

variable {G I K : Type*} [Fintype G] [Fintype I] [Fintype K]
  [Nonempty G] [Nonempty I] {T : ℕ} [NeZero T]

/-- Dated value of a path at dated prices. -/
def value (p x : Fin T -> G -> ℝ) : ℝ := ∑ t, ∑ g, p t g * x t g

/-- Flatten a path to dated commodities. -/
def flatten (x : Fin T -> G -> ℝ) : Fin T × G -> ℝ := fun s => x s.1 s.2

/-- Unflatten dated commodities to a path. -/
def unflatten (z : Fin T × G -> ℝ) : Fin T -> G -> ℝ := fun t g => z (t, g)

theorem unflatten_flatten (x : Fin T -> G -> ℝ) : unflatten (flatten x) = x := rfl

theorem flatten_unflatten (z : Fin T × G -> ℝ) : flatten (unflatten z) = z := rfl

theorem flatten_continuous : Continuous (flatten : (Fin T -> G -> ℝ) -> Fin T × G -> ℝ) :=
  continuous_pi fun s => (continuous_apply s.2).comp (continuous_apply s.1)

theorem unflatten_continuous : Continuous (unflatten : (Fin T × G -> ℝ) -> Fin T -> G -> ℝ) :=
  continuous_pi fun t => continuous_pi fun g => continuous_apply (t, g)

theorem unflatten_add (z z' : Fin T × G -> ℝ) :
    unflatten (z + z') = unflatten z + unflatten z' := rfl

theorem unflatten_smul (a : ℝ) (z : Fin T × G -> ℝ) :

    unflatten (a • z) = a • unflatten z := rfl

theorem value_eq_val (p x : Fin T -> G -> ℝ) :
    value p x = MaximumTheorem.val (flatten p) (flatten x) := by
  unfold value MaximumTheorem.val flatten
  rw [Fintype.sum_prod_type]

theorem value_zero (p : Fin T -> G -> ℝ) : value p 0 = 0 := by
  simp [value]

theorem val_unflatten (z w : Fin T × G -> ℝ) :
    MaximumTheorem.val z w = value (unflatten z) (unflatten w) := by
  rw [value_eq_val, flatten_unflatten, flatten_unflatten]

theorem val_flatten_right (z : Fin T × G -> ℝ) (x : Fin T -> G -> ℝ) :
    MaximumTheorem.val z (flatten x) = value (unflatten z) x := by
  rw [value_eq_val, flatten_unflatten]

/-- A general finite-horizon productive-ownership economy. -/
structure Economy (G I K : Type*) [Fintype G] [Fintype I] [Fintype K] (T : ℕ) where
  U : I -> (Fin T -> G -> ℝ) -> ℝ
  U_cont : ∀ i, Continuous (U i)
  U_concave : ∀ i, ConcaveOn ℝ Set.univ (U i)
  U_mono : ∀ i (x y : Fin T -> G -> ℝ),
    (∀ t g, x t g ≤ y t g) -> (∃ t g, x t g < y t g) -> U i x < U i y
  ω : I -> Fin T -> G -> ℝ
  ω_pos : ∀ i t g, 0 < ω i t g
  θ : I -> K -> ℝ
  θ_nonneg : ∀ i k, 0 ≤ θ i k
  θ_sum : ∀ k, ∑ i, θ i k = 1
  Y : K -> Set (Fin T -> G -> ℝ)
  Y_compact : ∀ k, IsCompact (Y k)
  Y_convex : ∀ k, Convex ℝ (Y k)
  Y_zero : ∀ k, (0 : Fin T -> G -> ℝ) ∈ Y k
  Δ : K -> (G -> ℝ) -> G -> ℝ
  Δ_cont : ∀ k, Continuous (Δ k)
  Δ_mono : ∀ k (s s' : G -> ℝ), (∀ g, s g ≤ s' g) -> ∀ g, Δ k s g ≤ Δ k s' g
  Δ_nonneg : ∀ k (s : G -> ℝ), (∀ g, 0 ≤ s g) -> ∀ g, 0 ≤ Δ k s g
  Δ_le : ∀ k (s : G -> ℝ), (∀ g, 0 ≤ s g) -> ∀ g, Δ k s g ≤ s g
  Δ_concave : ∀ k (s s' : G -> ℝ) (a b : ℝ), 0 ≤ a -> 0 ≤ b ->
    a + b = 1 -> ∀ g, a * Δ k s g + b * Δ k s' g ≤ Δ k (a • s + b • s') g
  stock0 : K -> G -> ℝ
  stock0_nonneg : ∀ k g, 0 ≤ stock0 k g
  Y_decomp : ∀ k (y : Fin T -> G -> ℝ), y ∈ Y k ->
    ∃ (s : Fin (T + 1) -> G -> ℝ) (inv out : Fin T -> G -> ℝ),
      s 0 = stock0 k ∧ (∀ n g, 0 ≤ s n g) ∧
      (∀ t g, 0 ≤ inv t g) ∧ (∀ t g, 0 ≤ out t g) ∧ y = out - inv ∧
      ∀ t g, s t.succ g ≤ Δ k (s t.castSucc) g + inv t g

namespace Economy

variable (E : Economy G I K T)

/-- The dated-commodity Arrow-Debreu economy underneath `E`. -/
def toArrow : ArrowDebreu.Economy I K (Fin T × G) where
  U := fun i z => E.U i (unflatten z)
  U_cont := fun i => (E.U_cont i).comp unflatten_continuous
  U_qc := by
    intro i c x hx y hy a b ha hb hab
    refine ⟨trivial, ?_⟩
    have hconc := (E.U_concave i).2 (Set.mem_univ (unflatten x))
      (Set.mem_univ (unflatten y)) ha hb hab
    rw [← unflatten_smul, ← unflatten_smul, ← unflatten_add] at hconc
    have hc : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
    simp only [smul_eq_mul] at hconc
    have hx2 : c ≤ E.U i (unflatten x) := hx.2
    have hy2 : c ≤ E.U i (unflatten y) := hy.2
    show c ≤ E.U i (unflatten (a • x + b • y))
    have h1 : a * c ≤ a * E.U i (unflatten x) :=
      mul_le_mul_of_nonneg_left hx2 ha
    have h2 : b * c ≤ b * E.U i (unflatten y) :=
      mul_le_mul_of_nonneg_left hy2 hb
    linarith
  ω := fun i => flatten (E.ω i)
  ω_pos := fun i s => E.ω_pos i s.1 s.2
  θ := E.θ
  θ_nonneg := E.θ_nonneg
  θ_sum := E.θ_sum
  Y := fun k => flatten '' E.Y k
  Y_compact := fun k => (E.Y_compact k).image flatten_continuous
  Y_convex := by
    intro k z hz z' hz' a b ha hb hab
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨y', hy', rfl⟩ := hz'
    refine ⟨a • y + b • y', E.Y_convex k hy hy' ha hb hab, ?_⟩
    funext s
    simp [flatten, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  Y_zero := fun k => ⟨0, E.Y_zero k, rfl⟩
  M := 0
  M_nonneg := le_rfl

theorem toArrow_U_concave (i : I) :
    ConcaveOn ℝ Set.univ (E.toArrow.U i) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have hconc := (E.U_concave i).2 (Set.mem_univ (unflatten x))
    (Set.mem_univ (unflatten y)) ha hb hab
  rw [← unflatten_smul, ← unflatten_smul, ← unflatten_add] at hconc
  exact hconc

theorem toArrow_hss :
    ∀ (i : I) (x x' : Fin T × G -> ℝ), E.toArrow.U i x < E.toArrow.U i x' ->
      ∀ t : ℝ, 0 < t -> t < 1 ->
        E.toArrow.U i x < E.toArrow.U i ((1 - t) • x + t • x') :=
  fun i => ArrowDebreu.semistrict_of_concave _ (E.toArrow_U_concave i)

theorem toArrow_hns :
    ∀ (i : I) (x : Fin T × G -> ℝ), (∀ s, 0 ≤ x s) ->
      ∃ x' : Fin T × G -> ℝ, (∀ s, 0 ≤ x' s) ∧ E.toArrow.U i x < E.toArrow.U i x' := by
  intro i x hx
  refine ⟨x + fun _ => 1, fun s => by simp only [Pi.add_apply]; linarith [hx s], ?_⟩
  apply E.U_mono i
  · intro t g
    simp [unflatten]
  · exact ⟨⟨0, NeZero.pos T⟩, Classical.arbitrary G, by simp [unflatten]⟩

/-- **General productive-ownership equilibrium exists, finite horizon.**
Dated prices, spot prices in the simplex over `G` at every date with
date weights, consumption, net output, claim prices, dividends and
stock paths, with no primitive loan contract. -/
theorem general_ownership_equilibrium_exists :
    ∃ (p : Fin T -> G -> ℝ) (lam : Fin T -> ℝ) (spot : Fin T -> G -> ℝ)
      (x : I -> Fin T -> G -> ℝ) (y : K -> Fin T -> G -> ℝ)
      (q : K -> ℝ) (d : I -> K -> ℝ) (s : K -> Fin (T + 1) -> G -> ℝ)
      (inv out : K -> Fin T -> G -> ℝ),
      (∀ t g, 0 ≤ p t g) ∧ (∑ t, ∑ g, p t g) = 1 ∧
      (∀ t, 0 ≤ lam t) ∧ (∑ t, lam t) = 1 ∧
      (∀ t g, 0 ≤ spot t g) ∧ (∀ t, ∑ g, spot t g = 1) ∧
      (∀ t g, p t g = lam t * spot t g) ∧
      (∀ k, y k ∈ E.Y k ∧ ∀ y' ∈ E.Y k, value p y' ≤ value p (y k)) ∧
      (∀ k, 0 ≤ q k ∧ q k = value p (y k)) ∧
      (∀ i k, d i k = E.θ i k * q k ∧ 0 ≤ d i k) ∧
      (∀ k, ∑ i, d i k = q k) ∧
      (∀ i t g, 0 ≤ x i t g) ∧
      (∀ i, value p (x i) = value p (E.ω i) + ∑ k, d i k) ∧
      (∀ i (x' : Fin T -> G -> ℝ), (∀ t g, 0 ≤ x' t g) ->
        value p x' ≤ value p (E.ω i) + ∑ k, d i k -> E.U i x' ≤ E.U i (x i)) ∧
      (∀ t g, ∑ i, x i t g ≤ ∑ i, E.ω i t g + ∑ k, y k t g) ∧
      (∀ t g, p t g * (∑ i, E.ω i t g + ∑ k, y k t g - ∑ i, x i t g) = 0) ∧
      (∀ k, s k 0 = E.stock0 k ∧ (∀ n g, 0 ≤ s k n g) ∧
        (∀ t g, 0 ≤ inv k t g) ∧ (∀ t g, 0 ≤ out k t g) ∧
        y k = out k - inv k ∧
        ∀ t g, s k t.succ g ≤ E.Δ k (s k t.castSucc) g + inv k t g) := by
  obtain ⟨pD, hp, xD, yD, hy, hx, hclear, hcs⟩ :=
    E.toArrow.competitive_equilibrium E.toArrow_hss E.toArrow_hns
  -- Paths from dated commodities.
  set p : Fin T -> G -> ℝ := unflatten pD with hp_def
  set x : I -> Fin T -> G -> ℝ := fun i => unflatten (xD i) with hx_def
  set y : K -> Fin T -> G -> ℝ := fun k => unflatten (yD k) with hy_def
  have hp_nonneg : ∀ t g, 0 ≤ p t g := fun t g => hp.1 (t, g)
  have hp_sum : (∑ t, ∑ g, p t g) = 1 := by
    have h := hp.2
    rw [Fintype.sum_prod_type] at h
    exact h
  have hy_mem : ∀ k, y k ∈ E.Y k := by
    intro k
    obtain ⟨y0, hy0, hflat⟩ := (hy k).1
    have : y k = y0 := by
      funext t g
      show yD k (t, g) = y0 t g
      rw [← hflat]
      rfl
    rw [this]
    exact hy0
  have hy_max : ∀ k, ∀ y' ∈ E.Y k, value p y' ≤ value p (y k) := by
    intro k y' hy'
    have h := (hy k).2 (flatten y') ⟨y', hy', rfl⟩
    rw [val_flatten_right, val_unflatten] at h
    exact h
  -- Claim prices and dividends.
  set q : K -> ℝ := fun k => value p (y k) with hq_def
  have hq_nonneg : ∀ k, 0 ≤ q k := by
    intro k
    have h := hy_max k 0 (E.Y_zero k)
    rwa [value_zero] at h
  set d : I -> K -> ℝ := fun i k => E.θ i k * q k with hd_def
  have hd_sum : ∀ k, ∑ i, d i k = q k := by
    intro k
    show (∑ i, E.θ i k * q k) = q k
    rw [← Finset.sum_mul, E.θ_sum k, one_mul]
  -- Household budgets and optimality.
  have hx_nonneg : ∀ i t g, 0 ≤ x i t g := fun i t g => (hx i).1.1 (t, g)
  have hbudget_le : ∀ i, value p (x i) ≤ value p (E.ω i) + ∑ k, d i k := by
    intro i
    have h := (hx i).1.2
    have e1 : MaximumTheorem.val pD (xD i) = value p (x i) := val_unflatten pD (xD i)
    have e2 : MaximumTheorem.val pD (flatten (E.ω i)) = value p (E.ω i) :=
      val_flatten_right pD (E.ω i)
    have e3 : ∀ k, MaximumTheorem.val pD (yD k) = q k :=
      fun k => val_unflatten pD (yD k)
    have h' : MaximumTheorem.val pD (xD i)
        ≤ MaximumTheorem.val pD (flatten (E.ω i)) +
          ∑ k, E.θ i k * MaximumTheorem.val pD (yD k) := h
    rw [e1, e2] at h'
    refine h'.trans_eq ?_
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [e3 k]
  have hopt : ∀ i (x' : Fin T -> G -> ℝ), (∀ t g, 0 ≤ x' t g) ->
      value p x' ≤ value p (E.ω i) + ∑ k, d i k -> E.U i x' ≤ E.U i (x i) := by
    intro i x' hx'0 hx'budget
    have hmem : flatten x' ∈ ArrowDebreu.budgetU pD
        (MaximumTheorem.val pD (flatten (E.ω i)) +
          ∑ k, E.θ i k * MaximumTheorem.val pD (yD k)) := by
      refine ⟨fun s => hx'0 s.1 s.2, ?_⟩
      have e1 : MaximumTheorem.val pD (flatten x') = value p x' :=
        val_flatten_right pD x'
      have e2 : MaximumTheorem.val pD (flatten (E.ω i)) = value p (E.ω i) :=
        val_flatten_right pD (E.ω i)
      have e3 : ∀ k, MaximumTheorem.val pD (yD k) = q k :=
        fun k => val_unflatten pD (yD k)
      rw [e1, e2]
      refine hx'budget.trans_eq ?_
      congr 1
      exact Finset.sum_congr rfl fun k _ => by rw [e3 k]
    have h := (hx i).2 (flatten x') hmem
    show E.U i x' ≤ E.U i (unflatten (xD i))
    have e : E.toArrow.U i (flatten x') = E.U i x' := by
      show E.U i (unflatten (flatten x')) = E.U i x'
      rw [unflatten_flatten]
    rwa [e] at h
  have hbudget_eq : ∀ i, value p (x i) = value p (E.ω i) + ∑ k, d i k := by
    intro i
    refine le_antisymm (hbudget_le i) ?_
    by_contra hlt
    push Not at hlt
    set ε := (value p (E.ω i) + ∑ k, d i k - value p (x i)) / 2 with hε
    have hεpos : 0 < ε := by linarith
    set x' : Fin T -> G -> ℝ := fun t g => x i t g + ε with hx'
    have hval' : value p x' = value p (x i) + ε := by
      have step : ∀ t, (∑ g, p t g * x' t g)
          = (∑ g, p t g * x i t g) + ε * ∑ g, p t g := by
        intro t
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun g _ => by simp [hx']; ring
      unfold value
      rw [Finset.sum_congr rfl (fun t _ => step t), Finset.sum_add_distrib,
        ← Finset.mul_sum, hp_sum, mul_one]
    have hle : E.U i x' ≤ E.U i (x i) :=
      hopt i x' (fun t g => add_nonneg (hx_nonneg i t g) hεpos.le) (by
        rw [hval']
        linarith)
    have hgt : E.U i (x i) < E.U i x' :=
      E.U_mono i (x i) x' (fun t g => by simp [hx', hεpos.le])
        ⟨⟨0, NeZero.pos T⟩, Classical.arbitrary G, by simp [hx', hεpos]⟩
    linarith
  -- Stock, investment and output paths at the equilibrium net output.
  choose s inv out hs0 hs_nonneg hinv hout hy_eq hs_rec using
    fun k => E.Y_decomp k (y k) (hy_mem k)
  -- Spot prices and date weights.
  set lam : Fin T -> ℝ := fun t => ∑ g, p t g with hlam_def
  set spot : Fin T -> G -> ℝ := fun t g =>
    if lam t = 0 then 1 / (Fintype.card G : ℝ) else p t g / lam t with hspot_def
  have hcard : (0:ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have hlam_nonneg : ∀ t, 0 ≤ lam t :=
    fun t => Finset.sum_nonneg fun g _ => hp_nonneg t g
  refine ⟨p, lam, spot, x, y, q, d, s, inv, out, hp_nonneg, hp_sum, hlam_nonneg, hp_sum,
    ?_, ?_, ?_, fun k => ⟨hy_mem k, hy_max k⟩,
    fun k => ⟨hq_nonneg k, rfl⟩,
    fun i k => ⟨rfl, mul_nonneg (E.θ_nonneg i k) (hq_nonneg k)⟩,
    hd_sum, hx_nonneg, hbudget_eq, hopt,
    fun t g => hclear (t, g), fun t g => hcs (t, g),
    fun k => ⟨hs0 k, hs_nonneg k, hinv k, hout k, hy_eq k, hs_rec k⟩⟩
  · intro t g
    by_cases h : lam t = 0
    · simp [hspot_def, h, hcard.le]
    · simp [hspot_def, h, div_nonneg (hp_nonneg t g) (hlam_nonneg t)]
  · intro t
    by_cases h : lam t = 0
    · simp [hspot_def, h, Finset.sum_const, Finset.card_univ, hcard.ne']
    · have : (∑ g, spot t g) = (∑ g, p t g) / lam t := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun g _ => by simp [hspot_def, h]
      rw [this]
      exact div_self h
  · intro t g
    by_cases h : lam t = 0
    · have hpg : p t g = 0 := by
        have hle : p t g ≤ lam t :=
          Finset.single_le_sum (fun g' _ => hp_nonneg t g') (Finset.mem_univ g)
        linarith [hp_nonneg t g]
      simp [hspot_def, h, hpg]
    · simp [hspot_def, h, mul_div_cancel₀ _ h]

end Economy

/-! ### Production-map economy: deriving the net-output set -/

/-- Graph of a production map over nonnegative stock and investment. -/
def productionGraph (Φ : (G -> ℝ) -> (G -> ℝ) -> Set (G -> ℝ)) :
    Set ((G -> ℝ) × (G -> ℝ) × (G -> ℝ)) :=
  {w | (∀ g, 0 ≤ w.1 g) ∧ (∀ g, 0 ≤ w.2.1 g) ∧ w.2.2 ∈ Φ w.1 w.2.1}

/-- A productive-ownership economy given by production primitives.
`Φ k s inv` is the set of outputs feasible from stock `s` and
investment `inv`. Its graph is convex and closed, outputs are
nonnegative and uniformly bounded by `bound k`, inaction output is
feasible at zero investment from any nonnegative stock, and
investment paths are capped by `cap k` in `pathTupleSet`. -/
structure ProdEconomy (G I K : Type*) [Fintype G] [Fintype I] [Fintype K]
    (T : ℕ) where
  U : I -> (Fin T -> G -> ℝ) -> ℝ
  U_cont : ∀ i, Continuous (U i)
  U_concave : ∀ i, ConcaveOn ℝ Set.univ (U i)
  U_mono : ∀ i (x y : Fin T -> G -> ℝ),
    (∀ t g, x t g ≤ y t g) -> (∃ t g, x t g < y t g) -> U i x < U i y
  ω : I -> Fin T -> G -> ℝ
  ω_pos : ∀ i t g, 0 < ω i t g
  θ : I -> K -> ℝ
  θ_nonneg : ∀ i k, 0 ≤ θ i k
  θ_sum : ∀ k, ∑ i, θ i k = 1
  Δ : K -> (G -> ℝ) -> G -> ℝ
  Δ_cont : ∀ k, Continuous (Δ k)
  Δ_mono : ∀ k (s s' : G -> ℝ), (∀ g, s g ≤ s' g) -> ∀ g, Δ k s g ≤ Δ k s' g
  Δ_nonneg : ∀ k (s : G -> ℝ), (∀ g, 0 ≤ s g) -> ∀ g, 0 ≤ Δ k s g
  Δ_le : ∀ k (s : G -> ℝ), (∀ g, 0 ≤ s g) -> ∀ g, Δ k s g ≤ s g
  Δ_concave : ∀ k (s s' : G -> ℝ) (a b : ℝ), 0 ≤ a -> 0 ≤ b ->
    a + b = 1 -> ∀ g, a * Δ k s g + b * Δ k s' g ≤ Δ k (a • s + b • s') g
  stock0 : K -> G -> ℝ
  stock0_nonneg : ∀ k g, 0 ≤ stock0 k g
  Φ : K -> (G -> ℝ) -> (G -> ℝ) -> Set (G -> ℝ)
  Φ_nonneg : ∀ k (s inv out : G -> ℝ), out ∈ Φ k s inv -> ∀ g, 0 ≤ out g
  Φ_zero : ∀ k (s : G -> ℝ), (∀ g, 0 ≤ s g) -> (0 : G -> ℝ) ∈ Φ k s 0
  Φ_graph_convex : ∀ k, Convex ℝ (productionGraph (Φ k))
  Φ_graph_closed : ∀ k, IsClosed (productionGraph (Φ k))
  bound : K -> G -> ℝ
  Φ_bound : ∀ k (s inv out : G -> ℝ), out ∈ Φ k s inv ->
    ∀ g, out g ≤ bound k g
  cap : K -> G -> ℝ
  cap_nonneg : ∀ k g, 0 ≤ cap k g

namespace ProdEconomy

variable (P : ProdEconomy G I K T)

/-- Feasible stock, investment and output paths for sector `k`. -/
def pathTupleSet (k : K) :
    Set ((Fin (T + 1) -> G -> ℝ) × (Fin T -> G -> ℝ) × (Fin T -> G -> ℝ)) :=
  {z | z.1 0 = P.stock0 k} ∩
  ((⋂ n, ⋂ g, {z | 0 ≤ z.1 n g}) ∩
  ((⋂ t, ⋂ g, {z | 0 ≤ z.2.1 t g}) ∩
  ((⋂ t, ⋂ g, {z | z.2.1 t g ≤ P.cap k g}) ∩
  ((⋂ t, {z | (z.1 t.castSucc, z.2.1 t, z.2.2 t) ∈ productionGraph (P.Φ k)}) ∩
  (⋂ t, ⋂ g, {z | z.1 t.succ g ≤ P.Δ k (z.1 t.castSucc) g + z.2.1 t g})))))

theorem mem_pathTupleSet {k : K}
    {z : (Fin (T + 1) -> G -> ℝ) × (Fin T -> G -> ℝ) × (Fin T -> G -> ℝ)} :
    z ∈ P.pathTupleSet k ↔
      z.1 0 = P.stock0 k ∧ (∀ n g, 0 ≤ z.1 n g) ∧
      (∀ t g, 0 ≤ z.2.1 t g) ∧ (∀ t g, z.2.1 t g ≤ P.cap k g) ∧
      (∀ t, z.2.2 t ∈ P.Φ k (z.1 t.castSucc) (z.2.1 t)) ∧
      ∀ t g, z.1 t.succ g ≤ P.Δ k (z.1 t.castSucc) g + z.2.1 t g := by
  constructor
  · intro hz
    obtain ⟨h0, hs, hinv, hcap, hgraph, hrec⟩ := hz
    refine ⟨h0, fun n g => Set.mem_iInter.mp (Set.mem_iInter.mp hs n) g,
      fun t g => Set.mem_iInter.mp (Set.mem_iInter.mp hinv t) g,
      fun t g => Set.mem_iInter.mp (Set.mem_iInter.mp hcap t) g,
      fun t => (Set.mem_iInter.mp hgraph t).2.2,
      fun t g => Set.mem_iInter.mp (Set.mem_iInter.mp hrec t) g⟩
  · rintro ⟨h0, hs, hinv, hcap, hout, hrec⟩
    refine ⟨h0,
      Set.mem_iInter.mpr fun n => Set.mem_iInter.mpr fun g => hs n g,
      Set.mem_iInter.mpr fun t => Set.mem_iInter.mpr fun g => hinv t g,
      Set.mem_iInter.mpr fun t => Set.mem_iInter.mpr fun g => hcap t g,
      Set.mem_iInter.mpr fun t => ⟨fun g => hs t.castSucc g,
        fun g => hinv t g, hout t⟩,
      Set.mem_iInter.mpr fun t => Set.mem_iInter.mpr fun g => hrec t g⟩

/-- `pathTupleSet` is convex: graph convexity mixes outputs, and
`Δ_concave` makes the stock recursion survive mixing. -/
theorem pathTupleSet_convex (k : K) : Convex ℝ (P.pathTupleSet k) := by
  intro z hz z' hz' a b ha hb hab
  rw [P.mem_pathTupleSet] at hz hz' ⊢
  obtain ⟨hz0, hzs, hzinv, hzcap, hzout, hzrec⟩ := hz
  obtain ⟨hz'0, hz's, hz'inv, hz'cap, hz'out, hz'rec⟩ := hz'
  have hcombo : ∀ (f f' : Fin (T + 1) -> G -> ℝ) (n : Fin (T + 1)) (g : G),
      (a • f + b • f') n g = a * f n g + b * f' n g := by
    intro f f' n g
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hcombo' : ∀ (f f' : Fin T -> G -> ℝ) (t : Fin T) (g : G),
      (a • f + b • f') t g = a * f t g + b * f' t g := by
    intro f f' t g
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext g
    show (a • z.1 + b • z'.1) 0 g = P.stock0 k g
    rw [hcombo, hz0, hz'0, ← add_mul, hab, one_mul]
  · intro n g
    show 0 ≤ (a • z.1 + b • z'.1) n g
    rw [hcombo]
    exact add_nonneg (mul_nonneg ha (hzs n g)) (mul_nonneg hb (hz's n g))
  · intro t g
    show 0 ≤ (a • z.2.1 + b • z'.2.1) t g
    rw [hcombo']
    exact add_nonneg (mul_nonneg ha (hzinv t g)) (mul_nonneg hb (hz'inv t g))
  · intro t g
    show (a • z.2.1 + b • z'.2.1) t g ≤ P.cap k g
    rw [hcombo']
    have h1 : a * z.2.1 t g ≤ a * P.cap k g :=
      mul_le_mul_of_nonneg_left (hzcap t g) ha
    have h2 : b * z'.2.1 t g ≤ b * P.cap k g :=
      mul_le_mul_of_nonneg_left (hz'cap t g) hb
    have h3 : a * P.cap k g + b * P.cap k g = P.cap k g := by
      rw [← add_mul, hab, one_mul]
    linarith
  · intro t
    have hgraph := P.Φ_graph_convex k
      (x := (z.1 t.castSucc, z.2.1 t, z.2.2 t))
      (y := (z'.1 t.castSucc, z'.2.1 t, z'.2.2 t))
      ⟨fun g => hzs t.castSucc g, fun g => hzinv t g, hzout t⟩
      ⟨fun g => hz's t.castSucc g, fun g => hz'inv t g, hz'out t⟩ ha hb hab
    have hmem : (a • z.2.2 + b • z'.2.2) t
        ∈ P.Φ k ((a • z.1 + b • z'.1) t.castSucc)
          ((a • z.2.1 + b • z'.2.1) t) := hgraph.2.2
    exact hmem
  · intro t g
    show (a • z.1 + b • z'.1) t.succ g
      ≤ P.Δ k ((a • z.1 + b • z'.1) t.castSucc) g
        + (a • z.2.1 + b • z'.2.1) t g
    rw [hcombo, hcombo']
    have hstock : (a • z.1 + b • z'.1) t.castSucc
        = a • z.1 t.castSucc + b • z'.1 t.castSucc := by
      funext g'
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hstock]
    have hconc := P.Δ_concave k (z.1 t.castSucc) (z'.1 t.castSucc) a b ha hb hab g
    have h1 : a * z.1 t.succ g
        ≤ a * (P.Δ k (z.1 t.castSucc) g + z.2.1 t g) :=
      mul_le_mul_of_nonneg_left (hzrec t g) ha
    have h2 : b * z'.1 t.succ g
        ≤ b * (P.Δ k (z'.1 t.castSucc) g + z'.2.1 t g) :=
      mul_le_mul_of_nonneg_left (hz'rec t g) hb
    linarith

/-- `pathTupleSet` is closed: every constraint is closed, using the
closed production graph. -/
theorem pathTupleSet_closed (k : K) : IsClosed (P.pathTupleSet k) := by
  unfold pathTupleSet
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_
    (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))))
  · exact isClosed_eq
      ((continuous_apply 0).comp continuous_fst) continuous_const
  · exact isClosed_iInter fun n => isClosed_iInter fun g =>
      isClosed_le continuous_const
        ((continuous_apply g).comp
          ((continuous_apply n).comp continuous_fst))
  · exact isClosed_iInter fun t => isClosed_iInter fun g =>
      isClosed_le continuous_const
        ((continuous_apply g).comp
          ((continuous_apply t).comp (continuous_fst.comp continuous_snd)))
  · exact isClosed_iInter fun t => isClosed_iInter fun g =>
      isClosed_le
        ((continuous_apply g).comp
          ((continuous_apply t).comp (continuous_fst.comp continuous_snd)))
        continuous_const
  · exact isClosed_iInter fun t =>
      (P.Φ_graph_closed k).preimage
        (((continuous_apply t.castSucc).comp continuous_fst).prodMk
          (((continuous_apply t).comp (continuous_fst.comp continuous_snd)).prodMk
            ((continuous_apply t).comp (continuous_snd.comp continuous_snd))))
  · exact isClosed_iInter fun t => isClosed_iInter fun g =>
      isClosed_le
        ((continuous_apply g).comp
          ((continuous_apply t.succ).comp continuous_fst))
        ((((continuous_apply g).comp
            ((P.Δ_cont k).comp
              ((continuous_apply t.castSucc).comp continuous_fst))).add
          ((continuous_apply g).comp
            ((continuous_apply t).comp
              (continuous_fst.comp continuous_snd)))))

/-- `pathTupleSet` is compact: closed and inside the box given by
the investment cap, the output bound and the stock bound
`stock0 k g + T * cap k g` from `Δ_le`. -/
theorem pathTupleSet_compact (k : K) : IsCompact (P.pathTupleSet k) := by
  have hbox : IsCompact
      ((Set.univ.pi fun _ : Fin (T + 1) => Set.univ.pi fun g =>
          Set.Icc 0 (P.stock0 k g + T * P.cap k g)) ×ˢ
        (Set.univ.pi fun _ : Fin T => Set.univ.pi fun g =>
          Set.Icc 0 (P.cap k g)) ×ˢ
        (Set.univ.pi fun _ : Fin T => Set.univ.pi fun g =>
          Set.Icc 0 (P.bound k g))) :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
        isCompact_Icc).prod
      ((isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
          isCompact_Icc).prod
        (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc))
  refine hbox.of_isClosed_subset (P.pathTupleSet_closed k) ?_
  intro z hz
  rw [P.mem_pathTupleSet] at hz
  obtain ⟨hz0, hzs, hzinv, hzcap, hzout, hzrec⟩ := hz
  have hstock : ∀ n g, z.1 n g ≤ P.stock0 k g + n.val * P.cap k g := by
    intro n
    induction n using Fin.induction with
    | zero =>
      intro g
      rw [hz0]
      simp
    | succ t ih =>
      intro g
      have hΔ : P.Δ k (z.1 t.castSucc) g ≤ z.1 t.castSucc g :=
        P.Δ_le k _ (fun g' => hzs t.castSucc g') g
      have hval : (t.succ).val = t.val + 1 := rfl
      have hcast : t.castSucc.val = t.val := rfl
      rw [hval]
      have hih := ih g
      rw [hcast] at hih
      have hcapg := hzcap t g
      have hrec := hzrec t g
      push_cast
      linarith
  refine ⟨?_, ?_, ?_⟩
  · intro n _ g _
    refine ⟨hzs n g, ?_⟩
    refine (hstock n g).trans ?_
    have hn : (n.val : ℝ) ≤ T := by
      exact_mod_cast Nat.le_of_lt_succ n.isLt
    have hcapnn := P.cap_nonneg k g
    have hmul := mul_le_mul_of_nonneg_right hn hcapnn
    linarith
  · intro t _ g _
    exact ⟨hzinv t g, hzcap t g⟩
  · intro t _ g _
    exact ⟨P.Φ_nonneg k _ _ _ (hzout t) g,
      P.Φ_bound k _ _ _ (hzout t) g⟩

/-- Zero net output is feasible: hold the initial stock one date,
then dispose of it, with zero investment and zero output. -/
theorem zero_mem_pathTupleSet (k : K) :
    ((fun n g => if n = 0 then P.stock0 k g else 0), 0, 0)
      ∈ P.pathTupleSet k := by
  rw [P.mem_pathTupleSet]
  refine ⟨?_, ?_, fun t g => le_rfl, fun t g => P.cap_nonneg k g, ?_, ?_⟩
  · funext g
    simp
  · intro n g
    by_cases hn : n = 0 <;> simp [hn, P.stock0_nonneg k g]
  · intro t
    show (0 : Fin T -> G -> ℝ) t ∈ P.Φ k _ ((0 : Fin T -> G -> ℝ) t)
    simp only [Pi.zero_apply]
    apply P.Φ_zero
    intro g
    by_cases hn : t.castSucc = 0 <;> simp [hn, P.stock0_nonneg k g]
  · intro t g
    have hsucc : t.succ ≠ 0 := Fin.succ_ne_zero t
    show (if t.succ = 0 then P.stock0 k g else 0)
      ≤ P.Δ k (fun g' => if t.castSucc = 0 then P.stock0 k g' else 0) g
        + (0 : Fin T -> G -> ℝ) t g
    simp only [hsucc, ite_false]
    simp only [Pi.zero_apply, add_zero]
    apply P.Δ_nonneg
    intro g'
    by_cases hn : t.castSucc = 0 <;> simp [hn, P.stock0_nonneg k g']

/-- Net-output path set derived from the production map. -/
def pathSet (k : K) : Set (Fin T -> G -> ℝ) :=
  (fun z => z.2.2 - z.2.1) '' P.pathTupleSet k

theorem pathSet_convex (k : K) : Convex ℝ (P.pathSet k) := by
  intro y hy y' hy' a b ha hb hab
  obtain ⟨z, hz, rfl⟩ := hy
  obtain ⟨z', hz', rfl⟩ := hy'
  refine ⟨a • z + b • z', P.pathTupleSet_convex k hz hz' ha hb hab, ?_⟩
  funext t g
  show ((a • z.2.2 + b • z'.2.2) - (a • z.2.1 + b • z'.2.1)) t g
    = (a • (z.2.2 - z.2.1) + b • (z'.2.2 - z'.2.1)) t g
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

theorem pathSet_compact (k : K) : IsCompact (P.pathSet k) :=
  (P.pathTupleSet_compact k).image
    ((continuous_snd.comp continuous_snd).sub
      (continuous_fst.comp continuous_snd))

theorem zero_mem_pathSet (k : K) : (0 : Fin T -> G -> ℝ) ∈ P.pathSet k :=
  ⟨_, P.zero_mem_pathTupleSet k, by simp⟩

/-- The `Economy` whose net-output set is derived from production. -/
def toEconomy : Economy G I K T where
  U := P.U
  U_cont := P.U_cont
  U_concave := P.U_concave
  U_mono := P.U_mono
  ω := P.ω
  ω_pos := P.ω_pos
  θ := P.θ
  θ_nonneg := P.θ_nonneg
  θ_sum := P.θ_sum
  Y := P.pathSet
  Y_compact := P.pathSet_compact
  Y_convex := P.pathSet_convex
  Y_zero := P.zero_mem_pathSet
  Δ := P.Δ
  Δ_cont := P.Δ_cont
  Δ_mono := P.Δ_mono
  Δ_nonneg := P.Δ_nonneg
  Δ_le := P.Δ_le
  Δ_concave := P.Δ_concave
  stock0 := P.stock0
  stock0_nonneg := P.stock0_nonneg
  Y_decomp := by
    intro k y hy
    obtain ⟨z, hz, hzy⟩ := hy
    rw [P.mem_pathTupleSet] at hz
    obtain ⟨hz0, hzs, hzinv, hzcap, hzout, hzrec⟩ := hz
    exact ⟨z.1, z.2.1, z.2.2, hz0, hzs, hzinv,
      fun t g => P.Φ_nonneg k _ _ _ (hzout t) g, hzy.symm, hzrec⟩

/-- **Production-ownership equilibrium exists, finite horizon.**
Composes `general_ownership_equilibrium_exists` by name on
`P.toEconomy`, and adds production feasibility
`out k t` in `Φ k (s k t) (inv k t)` and the investment cap at the
equilibrium tuple. -/
theorem production_ownership_equilibrium_exists :
    ∃ (p : Fin T -> G -> ℝ) (lam : Fin T -> ℝ) (spot : Fin T -> G -> ℝ)
      (x : I -> Fin T -> G -> ℝ) (y : K -> Fin T -> G -> ℝ)
      (q : K -> ℝ) (d : I -> K -> ℝ) (s : K -> Fin (T + 1) -> G -> ℝ)
      (inv out : K -> Fin T -> G -> ℝ),
      (∀ t g, 0 ≤ p t g) ∧ (∑ t, ∑ g, p t g) = 1 ∧
      (∀ t, 0 ≤ lam t) ∧ (∑ t, lam t) = 1 ∧
      (∀ t g, 0 ≤ spot t g) ∧ (∀ t, ∑ g, spot t g = 1) ∧
      (∀ t g, p t g = lam t * spot t g) ∧
      (∀ k, y k ∈ P.pathSet k ∧ ∀ y' ∈ P.pathSet k, value p y' ≤ value p (y k)) ∧
      (∀ k, 0 ≤ q k ∧ q k = value p (y k)) ∧
      (∀ i k, d i k = P.θ i k * q k ∧ 0 ≤ d i k) ∧
      (∀ k, ∑ i, d i k = q k) ∧
      (∀ i t g, 0 ≤ x i t g) ∧
      (∀ i, value p (x i) = value p (P.ω i) + ∑ k, d i k) ∧
      (∀ i (x' : Fin T -> G -> ℝ), (∀ t g, 0 ≤ x' t g) ->
        value p x' ≤ value p (P.ω i) + ∑ k, d i k -> P.U i x' ≤ P.U i (x i)) ∧
      (∀ t g, ∑ i, x i t g ≤ ∑ i, P.ω i t g + ∑ k, y k t g) ∧
      (∀ t g, p t g * (∑ i, P.ω i t g + ∑ k, y k t g - ∑ i, x i t g) = 0) ∧
      (∀ k, s k 0 = P.stock0 k ∧ (∀ n g, 0 ≤ s k n g) ∧
        (∀ t g, 0 ≤ inv k t g) ∧ (∀ t g, 0 ≤ out k t g) ∧
        y k = out k - inv k ∧
        ∀ t g, s k t.succ g ≤ P.Δ k (s k t.castSucc) g + inv k t g) ∧
      (∀ k t, out k t ∈ P.Φ k (s k t.castSucc) (inv k t)) ∧
      ∀ k t g, inv k t g ≤ P.cap k g := by
  obtain ⟨p, lam, spot, x, y, q, d, _s, _inv, _out, hp_nonneg, hp_sum,
    hlam_nonneg, hlam_sum, hspot_nonneg, hspot_sum, hp_split, hy, hq, hd,
    hd_sum, hx_nonneg, hbudget, hopt, hclear, hcs, _hdecomp⟩ :=
    P.toEconomy.general_ownership_equilibrium_exists
  have htuple : ∀ k, ∃ (s : Fin (T + 1) -> G -> ℝ)
      (inv out : Fin T -> G -> ℝ),
      (s, inv, out) ∈ P.pathTupleSet k ∧ y k = out - inv := by
    intro k
    obtain ⟨z, hz, hzy⟩ := (hy k).1
    exact ⟨z.1, z.2.1, z.2.2, hz, hzy.symm⟩
  choose s inv out hmem hy_eq using htuple
  have hdecomp : ∀ k, s k 0 = P.stock0 k ∧ (∀ n g, 0 ≤ s k n g) ∧
      (∀ t g, 0 ≤ inv k t g) ∧ (∀ t g, 0 ≤ out k t g) ∧
      y k = out k - inv k ∧
      ∀ t g, s k t.succ g ≤ P.Δ k (s k t.castSucc) g + inv k t g := by
    intro k
    have h := hmem k
    rw [P.mem_pathTupleSet] at h
    obtain ⟨h0, hs, hinv, _hcap, hout, hrec⟩ := h
    exact ⟨h0, hs, hinv, fun t g => P.Φ_nonneg k _ _ _ (hout t) g,
      hy_eq k, hrec⟩
  have hout_mem : ∀ k t, out k t ∈ P.Φ k (s k t.castSucc) (inv k t) := by
    intro k t
    have h := hmem k
    rw [P.mem_pathTupleSet] at h
    exact h.2.2.2.2.1 t
  have hinv_cap : ∀ k t g, inv k t g ≤ P.cap k g := by
    intro k t g
    have h := hmem k
    rw [P.mem_pathTupleSet] at h
    exact h.2.2.2.1 t g
  exact ⟨p, lam, spot, x, y, q, d, s, inv, out, hp_nonneg, hp_sum,
    hlam_nonneg, hlam_sum, hspot_nonneg, hspot_sum, hp_split, hy, hq, hd,
    hd_sum, hx_nonneg, hbudget, hopt, hclear, hcs, hdecomp, hout_mem,
    hinv_cap⟩

end ProdEconomy


/-! ### Kinked utility, the non-CRRA witness family -/

/-- Kinked utility: capped linear term plus a small linear term, summed
over dated commodities. Concave, continuous, strictly monotone when
weights are positive. Not CRRA: it has a kink at one in every dated
commodity and is piecewise linear. -/
def kinkU (w : Fin T -> G -> ℝ) (x : Fin T -> G -> ℝ) : ℝ :=
  ∑ t, ∑ g, (min (x t g) 1 + w t g * x t g)

theorem kinkU_continuous (w : Fin T -> G -> ℝ) : Continuous (kinkU w) := by
  unfold kinkU
  continuity

theorem kinkU_concave (w : Fin T -> G -> ℝ) :
    ConcaveOn ℝ Set.univ (kinkU w) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  show a • kinkU w x + b • kinkU w y ≤ kinkU w (a • x + b • y)
  unfold kinkU
  rw [smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro t _
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro g _
  have hmin : a * min (x t g) 1 + b * min (y t g) 1
      ≤ min (a * x t g + b * y t g) 1 := by
    apply le_min
    · have h1 : a * min (x t g) 1 ≤ a * x t g :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) ha
      have h2 : b * min (y t g) 1 ≤ b * y t g :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) hb
      linarith
    · have h1 : a * min (x t g) 1 ≤ a :=
        by nlinarith [min_le_right (x t g) 1, ha]
      have h2 : b * min (y t g) 1 ≤ b :=
        by nlinarith [min_le_right (y t g) 1, hb]
      linarith
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith

theorem kinkU_mono {w : Fin T -> G -> ℝ} (hw : ∀ t g, 0 < w t g)
    (x y : Fin T -> G -> ℝ) (hle : ∀ t g, x t g ≤ y t g)
    (hlt : ∃ t g, x t g < y t g) : kinkU w x < kinkU w y := by
  obtain ⟨t0, g0, hg0⟩ := hlt
  unfold kinkU
  apply Finset.sum_lt_sum
  · intro t _
    apply Finset.sum_le_sum
    intro g _
    have h1 : min (x t g) 1 ≤ min (y t g) 1 := min_le_min (hle t g) le_rfl
    have h2 : w t g * x t g ≤ w t g * y t g :=
      mul_le_mul_of_nonneg_left (hle t g) (hw t g).le
    linarith
  · refine ⟨t0, Finset.mem_univ t0, ?_⟩
    apply Finset.sum_lt_sum
    · intro g _
      have h1 : min (x t0 g) 1 ≤ min (y t0 g) 1 := min_le_min (hle t0 g) le_rfl
      have h2 : w t0 g * x t0 g ≤ w t0 g * y t0 g :=
        mul_le_mul_of_nonneg_left (hle t0 g) (hw t0 g).le
      linarith
    · refine ⟨g0, Finset.mem_univ g0, ?_⟩
      have h1 : min (x t0 g0) 1 ≤ min (y t0 g0) 1 := min_le_min (hle t0 g0) le_rfl
      have h2 : w t0 g0 * x t0 g0 < w t0 g0 * y t0 g0 :=
        mul_lt_mul_of_pos_left hg0 (hw t0 g0)
      linarith

/-! ### Concrete witness: non-CRRA, non-Cobb-Douglas, two depreciation rates -/

/-- Leontief-proportions net output: one unit of good zero and half a
unit of good one at every date. -/
def witnessOutput : Fin 2 -> Fin 2 -> ℝ := fun _ g => if g = 0 then 1 else 1 / 2

/-- Depreciation rates by good: three quarters survive for good zero,
one half for good one. -/
def witnessRate : Fin 2 -> ℝ := fun g => if g = 0 then 3 / 4 else 1 / 2

theorem witnessRate_pos (g : Fin 2) : 0 < witnessRate g := by
  fin_cases g <;> norm_num [witnessRate]

theorem witnessRate_le_one (g : Fin 2) : witnessRate g ≤ 1 := by
  fin_cases g <;> norm_num [witnessRate]

/-- The witness economy: two households with kinked utilities, two
goods, one sector with segment technology, two dates. -/
noncomputable def witnessEconomy : Economy (Fin 2) (Fin 2) (Fin 1) 2 where
  U := fun i => kinkU (fun _ _ => ((i.val : ℝ) + 1) / 10)
  U_cont := fun i => kinkU_continuous _
  U_concave := fun i => kinkU_concave _
  U_mono := fun i x y hle hlt =>
    kinkU_mono (fun _ _ => by positivity) x y hle hlt
  ω := fun i t g => (i.val : ℝ) + (t.val : ℝ) + (g.val : ℝ) + 1
  ω_pos := by
    intro i t g
    have h1 : (0:ℝ) ≤ i.val := Nat.cast_nonneg _
    have h2 : (0:ℝ) ≤ t.val := Nat.cast_nonneg _
    have h3 : (0:ℝ) ≤ g.val := Nat.cast_nonneg _
    linarith
  θ := fun _ _ => 1 / 2
  θ_nonneg := fun _ _ => by norm_num
  θ_sum := fun _ => by norm_num [Fin.sum_univ_two]
  Y := fun _ => convexHull ℝ ({0, witnessOutput} : Set (Fin 2 -> Fin 2 -> ℝ))
  Y_compact := fun _ => (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)
  Y_convex := fun _ => convex_convexHull ℝ _
  Y_zero := fun _ => subset_convexHull ℝ _ (by simp)
  Δ := fun _ s g => witnessRate g * s g
  Δ_cont := fun _ => continuous_pi fun g =>
    continuous_const.mul (continuous_apply g)
  Δ_mono := fun _ s s' h g =>
    mul_le_mul_of_nonneg_left (h g) (witnessRate_pos g).le
  Δ_nonneg := fun _ s hs g => mul_nonneg (witnessRate_pos g).le (hs g)
  Δ_le := by
    intro _ s hs g
    nlinarith [witnessRate_le_one g, witnessRate_pos g, hs g]
  Δ_concave := by
    intro _ s s' a b _ _ _ g
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  stock0 := fun _ _ => 4
  stock0_nonneg := fun _ _ => by norm_num
  Y_decomp := by
    intro k y hy
    have hy_nonneg : ∀ t g, 0 ≤ y t g := by
      have hsub : convexHull ℝ ({0, witnessOutput} : Set (Fin 2 -> Fin 2 -> ℝ))
          ⊆ {z : Fin 2 -> Fin 2 -> ℝ | ∀ t g, 0 ≤ z t g} := by
        apply convexHull_min
        · intro z hz
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl
          · intro t g; simp
          · intro t g
            unfold witnessOutput
            split <;> norm_num
        · intro z hz z' hz' a b ha hb hab t g
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          exact add_nonneg (mul_nonneg ha (hz t g)) (mul_nonneg hb (hz' t g))
      exact hsub hy
    refine ⟨fun n g => witnessRate g ^ n.val * 4, 0, y, ?_, ?_,
      fun t g => le_rfl, hy_nonneg, by simp, ?_⟩
    · funext g
      simp
    · intro n g
      exact mul_nonneg (pow_nonneg (witnessRate_pos g).le _) (by norm_num)
    · intro t g
      show witnessRate g ^ t.succ.val * 4
        ≤ witnessRate g * (witnessRate g ^ t.castSucc.val * 4) + (0 : Fin 2 -> Fin 2 -> ℝ) t g
      simp only [Pi.zero_apply, add_zero]
      have hsucc : t.succ.val = t.val + 1 := rfl
      have hcast : t.castSucc.val = t.val := rfl
      rw [hsucc, hcast, pow_succ]
      linarith

/-- Non-vacuity witness: the headline applied by name to
`witnessEconomy`, with equilibrium claim price positive and net
output nonzero, so the ownership layer is not hollow. -/
theorem witness_general_ownership :
    ∃ (p : Fin 2 -> Fin 2 -> ℝ) (x : Fin 2 -> Fin 2 -> Fin 2 -> ℝ)
      (y : Fin 1 -> Fin 2 -> Fin 2 -> ℝ) (q : Fin 1 -> ℝ)
      (d : Fin 2 -> Fin 1 -> ℝ),
      0 < q 0 ∧ y 0 ≠ 0 ∧
      (∀ t g, 0 ≤ p t g) ∧ (∑ t, ∑ g, p t g) = 1 ∧
      (∀ k, y k ∈ witnessEconomy.Y k ∧
        ∀ y' ∈ witnessEconomy.Y k, value p y' ≤ value p (y k)) ∧
      (∀ k, ∑ i, d i k = q k) ∧
      (∀ t g, ∑ i, x i t g ≤ ∑ i, witnessEconomy.ω i t g + ∑ k, y k t g) := by
  obtain ⟨p, _lam, _spot, x, y, q, d, _s, _inv, _out, hp_nonneg, hp_sum, -, -, -, -, -,
    hy, hq, -, hd_sum, -, -, -, hclear, -, -⟩ :=
    witnessEconomy.general_ownership_equilibrium_exists
  have hystar_mem : witnessOutput ∈ witnessEconomy.Y 0 :=
    subset_convexHull ℝ _ (by simp)
  have hval_star_pos : 0 < value p witnessOutput := by
    unfold value witnessOutput
    have hterm : ∀ t g, 0 ≤ p t g * (if g = 0 then (1:ℝ) else 1 / 2) := by
      intro t g
      apply mul_nonneg (hp_nonneg t g)
      split <;> norm_num
    have hex : ∃ t g, 0 < p t g := by
      by_contra h
      push Not at h
      have hsum_le : (∑ t, ∑ g, p t g) ≤ 0 :=
        Finset.sum_nonpos fun t _ => Finset.sum_nonpos fun g _ => h t g
      linarith
    obtain ⟨t0, g0, hg0⟩ := hex
    apply Finset.sum_pos'
    · intro t _
      exact Finset.sum_nonneg fun g _ => hterm t g
    · refine ⟨t0, Finset.mem_univ t0, ?_⟩
      apply Finset.sum_pos'
      · intro g _
        exact hterm t0 g
      · refine ⟨g0, Finset.mem_univ g0, ?_⟩
        apply mul_pos hg0
        split <;> norm_num
  have hq_pos : 0 < q 0 := by
    have h := (hy 0).2 witnessOutput hystar_mem
    rw [← (hq 0).2] at h
    linarith
  have hy_ne : y 0 ≠ 0 := by
    intro hzero
    have h : q 0 = 0 := by rw [(hq 0).2, hzero, value_zero]
    linarith
  exact ⟨p, x, y, q, d, hq_pos, hy_ne, hp_nonneg, hp_sum, hy, hd_sum, hclear⟩

/-! ### Concrete production witness: stock binds, then investment -/

/-- Production witness: one household, one good, one sector, two
dates. Output at a date is at most the stock at that date and at
most one. Initial stock is one, half the stock survives a date,
investment is capped at one. -/
noncomputable def witnessProdEconomy : ProdEconomy (Fin 1) (Fin 1) (Fin 1) 2 where
  U := fun _ => kinkU (fun _ _ => 1 / 10)
  U_cont := fun _ => kinkU_continuous _
  U_concave := fun _ => kinkU_concave _
  U_mono := fun _ x y hle hlt =>
    kinkU_mono (fun _ _ => by norm_num) x y hle hlt
  ω := fun _ _ _ => 1
  ω_pos := fun _ _ _ => by norm_num
  θ := fun _ _ => 1
  θ_nonneg := fun _ _ => by norm_num
  θ_sum := fun _ => by simp
  Δ := fun _ s g => (1 / 2) * s g
  Δ_cont := fun _ => continuous_pi fun g =>
    continuous_const.mul (continuous_apply g)
  Δ_mono := fun _ s s' h g =>
    mul_le_mul_of_nonneg_left (h g) (by norm_num)
  Δ_nonneg := fun _ s hs g => mul_nonneg (by norm_num) (hs g)
  Δ_le := by
    intro _ s hs g
    linarith [hs g]
  Δ_concave := by
    intro _ s s' a b _ _ _ g
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  stock0 := fun _ _ => 1
  stock0_nonneg := fun _ _ => by norm_num
  Φ := fun _ s _inv =>
    {out | (∀ g, 0 ≤ out g) ∧ (∀ g, out g ≤ s g) ∧ ∀ g, out g ≤ 1}
  Φ_nonneg := fun _ _ _ _ hout g => hout.1 g
  Φ_zero := fun _ s hs =>
    ⟨fun g => le_rfl, fun g => hs g, fun g => by norm_num⟩
  Φ_graph_convex := by
    intro k w hw w' hw' a b ha hb hab
    obtain ⟨hws, hwinv, hwout⟩ := hw
    obtain ⟨hw's, hw'inv, hw'out⟩ := hw'
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro g
    · show 0 ≤ a * w.1 g + b * w'.1 g
      exact add_nonneg (mul_nonneg ha (hws g)) (mul_nonneg hb (hw's g))
    · show 0 ≤ a * w.2.1 g + b * w'.2.1 g
      exact add_nonneg (mul_nonneg ha (hwinv g)) (mul_nonneg hb (hw'inv g))
    · show 0 ≤ a * w.2.2 g + b * w'.2.2 g
      exact add_nonneg (mul_nonneg ha (hwout.1 g))
        (mul_nonneg hb (hw'out.1 g))
    · show a * w.2.2 g + b * w'.2.2 g ≤ a * w.1 g + b * w'.1 g
      have h1 : a * w.2.2 g ≤ a * w.1 g :=
        mul_le_mul_of_nonneg_left (hwout.2.1 g) ha
      have h2 : b * w'.2.2 g ≤ b * w'.1 g :=
        mul_le_mul_of_nonneg_left (hw'out.2.1 g) hb
      linarith
    · show a * w.2.2 g + b * w'.2.2 g ≤ 1
      have h1 : a * w.2.2 g ≤ a :=
        by nlinarith [hwout.2.2 g, ha]
      have h2 : b * w'.2.2 g ≤ b :=
        by nlinarith [hw'out.2.2 g, hb]
      linarith
  Φ_graph_closed := by
    intro k
    have heq : productionGraph
        (fun s _inv =>
          {out | (∀ g, 0 ≤ out g) ∧ (∀ g, out g ≤ s g) ∧
            ∀ g, out g ≤ 1})
        = (⋂ g, {w : (Fin 1 -> ℝ) × (Fin 1 -> ℝ) × (Fin 1 -> ℝ) |
              0 ≤ w.1 g}) ∩
          ((⋂ g, {w : (Fin 1 -> ℝ) × (Fin 1 -> ℝ) × (Fin 1 -> ℝ) |
              0 ≤ w.2.1 g}) ∩
          ((⋂ g, {w : (Fin 1 -> ℝ) × (Fin 1 -> ℝ) × (Fin 1 -> ℝ) |
              0 ≤ w.2.2 g}) ∩
          ((⋂ g, {w : (Fin 1 -> ℝ) × (Fin 1 -> ℝ) × (Fin 1 -> ℝ) |
              w.2.2 g ≤ w.1 g}) ∩
          (⋂ g, {w : (Fin 1 -> ℝ) × (Fin 1 -> ℝ) × (Fin 1 -> ℝ) |
              w.2.2 g ≤ 1})))) := by
      ext w
      simp [productionGraph, Set.mem_iInter]
    rw [heq]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_
      (IsClosed.inter ?_ ?_))) <;> apply isClosed_iInter <;> intro g
    · exact isClosed_le continuous_const
        ((continuous_apply g).comp continuous_fst)
    · exact isClosed_le continuous_const
        ((continuous_apply g).comp (continuous_fst.comp continuous_snd))
    · exact isClosed_le continuous_const
        ((continuous_apply g).comp (continuous_snd.comp continuous_snd))
    · exact isClosed_le
        ((continuous_apply g).comp (continuous_snd.comp continuous_snd))
        ((continuous_apply g).comp continuous_fst)
    · exact isClosed_le
        ((continuous_apply g).comp (continuous_snd.comp continuous_snd))
        continuous_const
  bound := fun _ _ => 1
  Φ_bound := fun _ _ _ _ hout g => hout.2.2 g
  cap := fun _ _ => 1
  cap_nonneg := fun _ _ => by norm_num

/-- Comparator stock path: one, then three quarters, then zero. -/
def witnessProdStock : Fin 3 -> Fin 1 -> ℝ :=
  fun n _ => if n = 0 then 1 else if n = 1 then 3 / 4 else 0

/-- Comparator investment: one quarter at date zero, then zero. -/
def witnessProdInv : Fin 2 -> Fin 1 -> ℝ :=
  fun t _ => if t = 0 then 1 / 4 else 0

/-- Comparator output: one at date zero, three quarters at date one. -/
def witnessProdOut : Fin 2 -> Fin 1 -> ℝ :=
  fun t _ => if t = 0 then 1 else 3 / 4

/-- Stock binds at date zero: every feasible output there is at
most the initial stock one. -/
theorem witnessProd_stock_binds
    (z : (Fin 3 -> Fin 1 -> ℝ) × (Fin 2 -> Fin 1 -> ℝ) ×
      (Fin 2 -> Fin 1 -> ℝ))
    (hz : z ∈ witnessProdEconomy.pathTupleSet 0) : z.2.2 0 0 ≤ 1 := by
  rw [witnessProdEconomy.mem_pathTupleSet] at hz
  obtain ⟨hz0, _hzs, _hzinv, _hzcap, hzout, _hzrec⟩ := hz
  have hle : z.2.2 0 0 ≤ z.1 0 0 := (hzout 0).2.1 0
  have hs0 : z.1 0 0 = 1 := by
    have h := congrFun hz0 0
    exact h
  linarith

/-- Comparator path: output one at date zero exhausts the stock
bound, investment of one quarter at date zero plus half the
initial stock gives stock three quarters at date one, and output
three quarters there exhausts that stock. Net output is three
quarters at both dates. -/
theorem witnessProd_comparator :
    (witnessProdStock, witnessProdInv, witnessProdOut)
        ∈ witnessProdEconomy.pathTupleSet 0 ∧
      witnessProdOut - witnessProdInv = (fun _ _ => 3 / 4) ∧
      witnessProdOut 0 0 = 1 ∧ witnessProdOut 1 0 = 3 / 4 := by
  refine ⟨?_, ?_, by norm_num [witnessProdOut], by norm_num [witnessProdOut]⟩
  · rw [witnessProdEconomy.mem_pathTupleSet]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · funext g
      show witnessProdStock 0 g = 1
      simp [witnessProdStock]
    · intro n g
      fin_cases n <;> norm_num [witnessProdStock]
    · intro t g
      fin_cases t <;> simp [witnessProdInv]
    · intro t g
      show witnessProdInv t g ≤ 1
      fin_cases t <;> norm_num [witnessProdInv]
    · intro t
      show witnessProdOut t ∈
        {out | (∀ g, 0 ≤ out g) ∧
          (∀ g, out g ≤ witnessProdStock t.castSucc g) ∧
          ∀ g, out g ≤ 1}
      fin_cases t <;> refine ⟨?_, ?_, ?_⟩ <;> intro g <;>
        simp [witnessProdOut, witnessProdStock] <;> norm_num
    · intro t g
      show witnessProdStock t.succ g
        ≤ (1 / 2) * witnessProdStock t.castSucc g + witnessProdInv t g
      fin_cases t <;> simp [witnessProdStock, witnessProdInv] <;> norm_num
  · funext t g
    fin_cases t <;> norm_num [witnessProdOut, witnessProdInv, Pi.sub_apply]

/-- Zero stock produces no output in the witness, at any
investment: output is at most the stock. -/
theorem witnessProd_zero_stock_no_output (inv out : Fin 1 -> ℝ)
    (hout : out ∈ witnessProdEconomy.Φ 0 0 inv) : out = 0 := by
  funext g
  have h1 : 0 ≤ out g := hout.1 g
  have h2 : out g ≤ 0 := hout.2.1 g
  simp only [Pi.zero_apply]
  linarith

/-- Non-vacuity witness for the production headline, applied by
name to `witnessProdEconomy`: equilibrium claim price at least
three quarters by the comparator net output, net output nonzero,
output production-feasible and investment at or below the cap. -/
theorem witness_production_ownership :
    ∃ (_p : Fin 2 -> Fin 1 -> ℝ) (x : Fin 1 -> Fin 2 -> Fin 1 -> ℝ)
      (y : Fin 1 -> Fin 2 -> Fin 1 -> ℝ) (q : Fin 1 -> ℝ)
      (_d : Fin 1 -> Fin 1 -> ℝ) (s : Fin 1 -> Fin 3 -> Fin 1 -> ℝ)
      (inv out : Fin 1 -> Fin 2 -> Fin 1 -> ℝ),
      3 / 4 ≤ q 0 ∧ y 0 ≠ 0 ∧
      (∀ t, out 0 t ∈ witnessProdEconomy.Φ 0 (s 0 t.castSucc) (inv 0 t)) ∧
      (∀ t g, inv 0 t g ≤ witnessProdEconomy.cap 0 g) ∧
      (∀ t g, ∑ i, x i t g
        ≤ ∑ i, witnessProdEconomy.ω i t g + ∑ k, y k t g) := by
  obtain ⟨p, _lam, _spot, x, y, q, d, s, inv, out, _hp_nonneg, hp_sum,
    -, -, -, -, -, hy, hq, -, -, -, -, -, hclear, -, -, hout_mem,
    hinv_cap⟩ :=
    witnessProdEconomy.production_ownership_equilibrium_exists
  obtain ⟨hcomp_mem, hcomp_net, -, -⟩ := witnessProd_comparator
  have hcomp_path : (fun _ _ => (3 / 4 : ℝ))
      ∈ witnessProdEconomy.pathSet 0 :=
    ⟨(witnessProdStock, witnessProdInv, witnessProdOut), hcomp_mem,
      hcomp_net⟩
  have hpsum : p 0 0 + p 1 0 = 1 := by
    simpa [Fin.sum_univ_two] using hp_sum
  have hval_comp : value p (fun _ _ => (3 / 4 : ℝ)) = 3 / 4 := by
    simp [value, Fin.sum_univ_two]
    linarith
  have hq_ge : 3 / 4 ≤ q 0 := by
    have h := (hy 0).2 _ hcomp_path
    rw [hval_comp, ← (hq 0).2] at h
    exact h
  have hy_ne : y 0 ≠ 0 := by
    intro hzero
    have h : q 0 = 0 := by rw [(hq 0).2, hzero, value_zero]
    linarith
  exact ⟨p, x, y, q, d, s, inv, out, hq_ge, hy_ne,
    fun t => hout_mem 0 t, fun t g => hinv_cap 0 t g, hclear⟩


/-! ### NEGATIVE suite -/

/-- Value at one date and two goods, unfolded. -/
theorem value_fin_one_two (p z : Fin 1 -> Fin 2 -> ℝ) :
    value p z = p 0 0 * z 0 0 + p 0 1 * z 0 1 := by
  simp [value, Fin.sum_univ_two]

/-- **NEGATIVE, nonconvex technology.** One household, two goods, one
date, kinked utility `min (x 0) (x 1) + (x 0 + x 1) / 10`,
endowment `(2, 1)`, full ownership, and technology
`{0, (-2, 1)}`, which is not convex: its midpoint is absent. Every
other condition of the headline holds, and no equilibrium exists:
at any simplex price the firm either runs, leaving no good zero for
a household that strictly wants some, or shuts, leaving a clearing
bundle the household strictly improves on by balancing consumption. -/
theorem nonconvex_technology_NEGATIVE :
    (fun _ : Fin 1 => fun g : Fin 2 => if g = 0 then (-1 : ℝ) else 1 / 2)
        ∉ ({0, fun _ : Fin 1 => fun g : Fin 2 =>
            if g = 0 then (-2 : ℝ) else 1} :
          Set (Fin 1 -> Fin 2 -> ℝ)) ∧
    ¬ ∃ (p x y : Fin 1 -> Fin 2 -> ℝ),
      (∀ t g, 0 ≤ p t g) ∧ (∑ t, ∑ g, p t g) = 1 ∧
      (y = 0 ∨ y = fun _ g => if g = 0 then (-2 : ℝ) else 1) ∧
      (∀ y', (y' = 0 ∨ y' = fun _ g => if g = 0 then (-2 : ℝ) else 1) ->
        value p y' ≤ value p y) ∧
      (∀ t g, 0 ≤ x t g) ∧
      value p x ≤ value p (fun _ g => if g = 0 then (2 : ℝ) else 1) + value p y ∧
      (∀ x', (∀ t g, 0 ≤ x' t g) ->
        value p x' ≤ value p (fun _ g => if g = 0 then (2 : ℝ) else 1) +
          value p y ->
        min (x' 0 0) (x' 0 1) + (x' 0 0 + x' 0 1) / 10
          ≤ min (x 0 0) (x 0 1) + (x 0 0 + x 0 1) / 10) ∧
      (∀ t g, x t g ≤ (if g = 0 then (2 : ℝ) else 1) + y t g) := by
  constructor
  · intro hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h
    · have := congrFun (congrFun h 0) 1
      norm_num at this
    · have := congrFun (congrFun h 0) 0
      norm_num at this
  · rintro ⟨p, x, y, hp_nonneg, hp_sum, hy_cases, hy_max, hx_nonneg,
      _hbudget, hopt, hclear⟩
    set a := p 0 0 with ha_def
    set b := p 0 1 with hb_def
    have ha : 0 ≤ a := hp_nonneg 0 0
    have hb : 0 ≤ b := hp_nonneg 0 1
    have hab : a + b = 1 := by
      have h := hp_sum
      simp [Fin.sum_univ_two] at h
      linarith
    have hval_ω : value p (fun _ g => if g = 0 then (2 : ℝ) else 1)
        = 2 * a + b := by
      rw [value_fin_one_two]
      norm_num [ha_def, hb_def]
      ring
    rcases hy_cases with rfl | rfl
    · -- Firm shuts: profit maximisation forces `b ≤ 2a`, so `a ≥ 1/3`.
      have hprofit := hy_max (fun _ g => if g = 0 then (-2 : ℝ) else 1)
        (Or.inr rfl)
      rw [value_fin_one_two, value_zero] at hprofit
      norm_num at hprofit
      have ha13 : 1 / 3 ≤ a := by linarith [ha_def, hb_def]
      have hx0_le : x 0 0 ≤ 2 := by
        have h := hclear 0 0
        simpa using h
      have hx1_le : x 0 1 ≤ 1 := by
        have h := hclear 0 1
        simpa using h
      -- Balanced bundle `(1 + a, 1 + a)` is affordable and strictly better.
      set x' : Fin 1 -> Fin 2 -> ℝ := fun _ _ => 1 + a with hx'_def
      have hx'_budget : value p x'
          ≤ value p (fun _ g => if g = 0 then (2 : ℝ) else 1) + value p 0 := by
        rw [value_fin_one_two, hval_ω, value_zero]
        simp [hx'_def]
        nlinarith [hab]
      have hle := hopt x' (fun t g => by simp [hx'_def]; linarith) hx'_budget
      simp [hx'_def] at hle
      have hmin_le : min (x 0 0) (x 0 1) ≤ 1 := le_trans (min_le_right _ _) hx1_le
      nlinarith [hx_nonneg 0 0, hx_nonneg 0 1, ha13]
    · -- Firm runs: profit maximisation forces `2a ≤ b`, so `b ≥ 2/3`,
      -- and clearing leaves no good zero.
      have hprofit := hy_max 0 (Or.inl rfl)
      rw [value_zero, value_fin_one_two] at hprofit
      norm_num at hprofit
      have hb23 : 2 / 3 ≤ b := by linarith [ha_def, hb_def]
      have hx0_eq : x 0 0 = 0 := by
        have h := hclear 0 0
        simp at h
        linarith [hx_nonneg 0 0]
      have hx1_le : x 0 1 ≤ 2 := by
        have h := hclear 0 1
        simp at h
        linarith
      -- Balanced bundle `(b, b)` is affordable and strictly better.
      set x' : Fin 1 -> Fin 2 -> ℝ := fun _ _ => b with hx'_def
      have hx'_budget : value p x'
          ≤ value p (fun _ g => if g = 0 then (2 : ℝ) else 1) +
            value p (fun _ g => if g = 0 then (-2 : ℝ) else 1) := by
        rw [hval_ω, value_fin_one_two, value_fin_one_two]
        simp [hx'_def, ha_def, hb_def]
        nlinarith [hab, hb]
      have hle := hopt x' (fun t g => by simp [hx'_def, hb]) hx'_budget
      simp [hx'_def, hx0_eq] at hle
      have hmin : min (0 : ℝ) (x 0 1) ≤ 0 := min_le_left _ _
      nlinarith [hx_nonneg 0 1, hb23, hmin]

/-- **NEGATIVE, zero survival endowment.** Dropping positive endowment
and inaction-only production, clearing forces consumption to zero:
no equilibrium with positive consumption exists. Existence itself
survives at zero consumption, so the sharp conclusion killed is
survival, not existence. -/
theorem zero_survival_endowment_NEGATIVE :
    ¬ ∃ (p x y : Fin 1 -> Fin 2 -> ℝ),
      (∀ t g, 0 ≤ p t g) ∧ (∑ t, ∑ g, p t g) = 1 ∧
      y = 0 ∧ (∀ t g, 0 ≤ x t g) ∧
      (∀ t g, x t g ≤ 0 + y t g) ∧ 0 < x 0 0 := by
  rintro ⟨_p, x, y, -, -, rfl, hx_nonneg, hclear, hpos⟩
  have h := hclear 0 0
  simp at h
  linarith

/-- **NEGATIVE, flat desirability.** Dropping strict monotonicity to a
constant utility, zero consumption is optimal and the budget does
not bind, although endowment value is positive. Budget exhaustion
and positive consumption are therefore not conclusions available
without desirability. -/
theorem flat_boundary_desirability_NEGATIVE :
    ∃ (p x y : Fin 1 -> Fin 2 -> ℝ),
      (∀ t g, 0 ≤ p t g) ∧ (∑ t, ∑ g, p t g) = 1 ∧
      y = 0 ∧ x = 0 ∧ (∀ t g, 0 ≤ x t g) ∧
      (∀ t g, x t g ≤ 1 + y t g) ∧
      (∀ x' : Fin 1 -> Fin 2 -> ℝ, (∀ t g, 0 ≤ x' t g) ->
        value p x' ≤ value p (fun _ _ => 1) + value p y ->
        (fun _ : Fin 1 -> Fin 2 -> ℝ => (0 : ℝ)) x'
          ≤ (fun _ : Fin 1 -> Fin 2 -> ℝ => (0 : ℝ)) x) ∧
      value p x < value p (fun _ _ => 1) ∧
      ¬ value p x = value p (fun _ _ => 1) + value p y := by
  refine ⟨fun _ _ => 1 / 2, 0, 0, fun _ _ => by norm_num, by
    norm_num [Fin.sum_univ_two], rfl, rfl, fun _ _ => le_rfl,
    fun _ _ => by simp, fun _ _ _ => le_rfl, ?_, ?_⟩
  · rw [value_zero, value_fin_one_two]

    norm_num
  · rw [value_zero, value_fin_one_two]
    norm_num


/-- **NEGATIVE, unbounded investment, compactness only.** Without
an investment cap, zero output and investment `a` give net output
`-a` for every `a ≥ 0`, and that ray is not compact. This kills
compactness of the net-output set without a cap. It does not claim
that equilibrium fails without a cap. -/
theorem unbounded_investment_NEGATIVE :
    ¬ IsCompact {y : Fin 1 -> Fin 1 -> ℝ |
      ∃ a, 0 ≤ a ∧ y = fun _ _ => -a} := by
  intro hcompact
  obtain ⟨R, hR⟩ := hcompact.isBounded.subset_closedBall 0
  set a := |R| + 1 with ha_def
  have ha : 0 ≤ a := by
    rw [ha_def]
    linarith [abs_nonneg R]
  have hmem : (fun _ _ => -a : Fin 1 -> Fin 1 -> ℝ)
      ∈ {y : Fin 1 -> Fin 1 -> ℝ | ∃ a, 0 ≤ a ∧ y = fun _ _ => -a} :=
    ⟨a, ha, rfl⟩
  have hdist := hR hmem
  rw [Metric.mem_closedBall] at hdist
  have hnorm : ‖(fun _ _ => -a : Fin 1 -> Fin 1 -> ℝ)‖ ≤ R := by
    simpa using hdist
  have hcoord : ‖(-a : ℝ)‖
      ≤ ‖(fun _ _ => -a : Fin 1 -> Fin 1 -> ℝ)‖ :=
    le_trans (norm_le_pi_norm (fun _ : Fin 1 => -a) 0)
      (norm_le_pi_norm (fun _ _ : Fin 1 => -a) 0)
  rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg ha] at hcoord
  rw [ha_def] at hcoord
  linarith [le_abs_self R]

/-- Nonconvex production map: output zero or one, nothing between,
whatever the stock and investment. -/
def nonconvexProdΦ : (Fin 1 -> ℝ) -> (Fin 1 -> ℝ) -> Set (Fin 1 -> ℝ) :=
  fun _ _ => {0, fun _ => 1}

/-- **NEGATIVE, nonconvex production.** The midpoint output one
half is outside `nonconvexProdΦ`, so its production graph is not
convex. The no-equilibrium conclusion for nonconvex technology is
the existing `nonconvex_technology_NEGATIVE`, cited as the third
component; it is a separate example and is not claimed for
`nonconvexProdΦ` itself. -/
theorem nonconvex_production_NEGATIVE :
    (fun _ : Fin 1 => (1 / 2 : ℝ)) ∉ nonconvexProdΦ 0 0 ∧
    ¬ Convex ℝ (productionGraph nonconvexProdΦ) ∧
    ¬ ∃ (p x y : Fin 1 -> Fin 2 -> ℝ),
      (∀ t g, 0 ≤ p t g) ∧ (∑ t, ∑ g, p t g) = 1 ∧
      (y = 0 ∨ y = fun _ g => if g = 0 then (-2 : ℝ) else 1) ∧
      (∀ y', (y' = 0 ∨ y' = fun _ g => if g = 0 then (-2 : ℝ) else 1) ->
        value p y' ≤ value p y) ∧
      (∀ t g, 0 ≤ x t g) ∧
      value p x ≤ value p (fun _ g => if g = 0 then (2 : ℝ) else 1) + value p y ∧
      (∀ x', (∀ t g, 0 ≤ x' t g) ->
        value p x' ≤ value p (fun _ g => if g = 0 then (2 : ℝ) else 1) +
          value p y ->
        min (x' 0 0) (x' 0 1) + (x' 0 0 + x' 0 1) / 10
          ≤ min (x 0 0) (x 0 1) + (x 0 0 + x 0 1) / 10) ∧
      (∀ t g, x t g ≤ (if g = 0 then (2 : ℝ) else 1) + y t g) := by
  have hmid : (fun _ : Fin 1 => (1 / 2 : ℝ)) ∉ nonconvexProdΦ 0 0 := by
    intro hmem
    simp only [nonconvexProdΦ, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hmem
    rcases hmem with h | h
    · have h0 := congrFun h 0
      norm_num at h0
    · have h0 := congrFun h 0
      norm_num at h0
  refine ⟨hmid, ?_, nonconvex_technology_NEGATIVE.2⟩
  intro hconvex
  have hmem : (1 / 2 : ℝ) • ((0 : Fin 1 -> ℝ), (0 : Fin 1 -> ℝ),
        (0 : Fin 1 -> ℝ))
      + (1 / 2 : ℝ) • ((0 : Fin 1 -> ℝ), (0 : Fin 1 -> ℝ),
        (fun _ => (1 : ℝ)))
      ∈ productionGraph nonconvexProdΦ :=
    hconvex
      ⟨fun g => le_rfl, fun g => le_rfl, by simp [nonconvexProdΦ]⟩
      ⟨fun g => le_rfl, fun g => le_rfl, by simp [nonconvexProdΦ]⟩
      (by norm_num) (by norm_num) (by norm_num)
  have hout := hmem.2.2
  simp only [nonconvexProdΦ, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hout
  rcases hout with h | h
  · have h0 := congrFun h 0
    simp at h0
  · have h0 := congrFun h 0
    simp at h0

end GeneralOwnership

end

#print axioms GeneralOwnership.Economy.general_ownership_equilibrium_exists
#print axioms GeneralOwnership.witness_general_ownership
#print axioms GeneralOwnership.nonconvex_technology_NEGATIVE
#print axioms GeneralOwnership.zero_survival_endowment_NEGATIVE
#print axioms GeneralOwnership.flat_boundary_desirability_NEGATIVE
#print axioms GeneralOwnership.ProdEconomy.production_ownership_equilibrium_exists
#print axioms GeneralOwnership.ProdEconomy.pathTupleSet_convex
#print axioms GeneralOwnership.ProdEconomy.pathTupleSet_compact
#print axioms GeneralOwnership.ProdEconomy.pathSet_convex
#print axioms GeneralOwnership.ProdEconomy.pathSet_compact
#print axioms GeneralOwnership.witnessProd_stock_binds
#print axioms GeneralOwnership.witnessProd_comparator
#print axioms GeneralOwnership.witnessProd_zero_stock_no_output
#print axioms GeneralOwnership.witness_production_ownership
#print axioms GeneralOwnership.unbounded_investment_NEGATIVE
#print axioms GeneralOwnership.nonconvex_production_NEGATIVE
