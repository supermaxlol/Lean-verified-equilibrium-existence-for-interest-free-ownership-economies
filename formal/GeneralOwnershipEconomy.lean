/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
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
  monotone, nonnegative on nonnegative stocks and never above the
  stock it depreciates, with initial stocks `stock0 k`;
* technology consistency `Y_stock`: every feasible net-output path
  carries a stock path starting at `stock0 k` whose recursion is
  depreciated stock plus investment, where investment at a date is
  the negative part of net output. This field is supplied, not
  derived from a production function;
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

Status: PROVED as stated, PARTIAL as Module 1 of the roadmap.
Finite horizon only: the infinite-horizon diagonal limit for general
utilities and technologies is OPEN. Ownership shares are supplied:
claim-market clearing of shares is OPEN. Free disposal beyond the
compact convex net-output set is not assumed. Physical slack in
clearing has no named receiver; complementary slackness makes its
value zero. Unspent budget is excluded by budget exhaustion, which
is derived from strict monotonicity.

Witness: two households, two goods, one sector, two dates, kinked
non-CRRA utilities, a Leontief-proportions segment technology (not
Cobb-Douglas), and two depreciation rates. The equilibrium sector
value and net output are proved positive and nonzero there.

NEGATIVE suite: nonconvex technology (genuine no-equilibrium example,
dropping convexity alone), zero survival endowment (consumption
forced to zero), flat desirability (budget need not bind, zero
consumption optimal). Each drops one named condition and kills the
stated conclusion, not only the proof.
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
  stock0 : K -> G -> ℝ
  stock0_nonneg : ∀ k g, 0 ≤ stock0 k g
  Y_stock : ∀ k (y : Fin T -> G -> ℝ), y ∈ Y k ->
    ∃ s : Fin (T + 1) -> G -> ℝ, s 0 = stock0 k ∧
      (∀ (t : Fin T) g, 0 ≤ s t.castSucc g) ∧
      ∀ (t : Fin T) g,
        s t.succ g = Δ k (s t.castSucc) g + max (-(y t g)) 0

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
      (q : K -> ℝ) (d : I -> K -> ℝ) (s : K -> Fin (T + 1) -> G -> ℝ),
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
      (∀ k, s k 0 = E.stock0 k ∧
        (∀ (t : Fin T) g, 0 ≤ s k t.castSucc g) ∧
        ∀ (t : Fin T) g,
          s k t.succ g = E.Δ k (s k t.castSucc) g + max (-(y k t g)) 0) := by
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
  -- Stock paths at the equilibrium net output.
  choose s hs0 hs_nonneg hs_rec using fun k => E.Y_stock k (y k) (hy_mem k)
  -- Spot prices and date weights.
  set lam : Fin T -> ℝ := fun t => ∑ g, p t g with hlam_def
  set spot : Fin T -> G -> ℝ := fun t g =>
    if lam t = 0 then 1 / (Fintype.card G : ℝ) else p t g / lam t with hspot_def
  have hcard : (0:ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have hlam_nonneg : ∀ t, 0 ≤ lam t :=
    fun t => Finset.sum_nonneg fun g _ => hp_nonneg t g
  refine ⟨p, lam, spot, x, y, q, d, s, hp_nonneg, hp_sum, hlam_nonneg, hp_sum,
    ?_, ?_, ?_, fun k => ⟨hy_mem k, hy_max k⟩,
    fun k => ⟨hq_nonneg k, rfl⟩,
    fun i k => ⟨rfl, mul_nonneg (E.θ_nonneg i k) (hq_nonneg k)⟩,
    hd_sum, hx_nonneg, hbudget_eq, hopt,
    fun t g => hclear (t, g), fun t g => hcs (t, g),
    fun k => ⟨hs0 k, hs_nonneg k, hs_rec k⟩⟩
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
  stock0 := fun _ _ => 4
  stock0_nonneg := fun _ _ => by norm_num
  Y_stock := by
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
    refine ⟨fun n g => witnessRate g ^ n.val * 4, ?_, ?_, ?_⟩
    · funext g
      simp
    · intro t g
      exact mul_nonneg (pow_nonneg (witnessRate_pos g).le _) (by norm_num)
    · intro t g
      have hmax : max (-(y t g)) 0 = 0 :=
        max_eq_right (by linarith [hy_nonneg t g])
      show witnessRate g ^ t.succ.val * 4
        = witnessRate g * (witnessRate g ^ t.castSucc.val * 4) + max (-(y t g)) 0
      rw [hmax, add_zero]
      have hsucc : t.succ.val = t.val + 1 := rfl
      have hcast : t.castSucc.val = t.val := rfl
      rw [hsucc, hcast, pow_succ]
      ring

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
  obtain ⟨p, _lam, _spot, x, y, q, d, _s, hp_nonneg, hp_sum, -, -, -, -, -,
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
      (∀ _x' : Fin 1 -> Fin 2 -> ℝ, (0 : ℝ) ≤ 0) ∧
      value p x < value p (fun _ _ => 1) := by
  refine ⟨fun _ _ => 1 / 2, 0, 0, fun _ _ => by norm_num, by
    norm_num [Fin.sum_univ_two], rfl, rfl, fun _ _ => le_rfl,
    fun _ _ => by simp, fun _ => le_rfl, ?_⟩
  rw [value_zero, value_fin_one_two]
  norm_num

end GeneralOwnership

end

#print axioms GeneralOwnership.Economy.general_ownership_equilibrium_exists
#print axioms GeneralOwnership.witness_general_ownership
#print axioms GeneralOwnership.nonconvex_technology_NEGATIVE
#print axioms GeneralOwnership.zero_survival_endowment_NEGATIVE
#print axioms GeneralOwnership.flat_boundary_desirability_NEGATIVE
