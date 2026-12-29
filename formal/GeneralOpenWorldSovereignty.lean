/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import GeneralOwnershipEconomy
import VotingRulesOnMenu

/-!
# General open-world productive-ownership equilibrium and mixed-regime sovereignty

Roadmap: `docs/roadmap/GENERAL_OWNERSHIP_THEORY.md`, Module 5 (`GeneralOpenWorldSovereignty`).

`CoreMixedRegime` and `CoreSovereignTrade` prove mixed-regime survival for the single-final-good `VInf` core. This module lifts open-world mixed-regime sovereignty to the general multi-good, multi-sector, non-parametric framework of `GeneralOwnershipEconomy` (`Fin T → G → ℝ`, arbitrary continuous concave strictly monotone utilities `U_i`, arbitrary compact convex domestic production sets `Y_k`, and multi-stock depreciation `Δ_k`, with zero CRRA or Cobb-Douglas assumptions):

1. **Open-World Productive-Ownership Equilibrium with Non-Ownership External Trade (`general_open_world_equilibrium_exists`)**
   - A domestic `GeneralOwnership.Economy G I K T` trades `G` commodities across `T` dates with an outside non-ownership partner or world market represented by a compact convex net-trade correspondence `Y_ext : Set (Fin T → G → ℝ)` containing autarky (`0 ∈ Y_ext`, covering balanced world-price trade, export-for-input transformation, and stochastic/dated cutoff windows where `y_ext t = 0`, with zero unbacked foreign-currency debt).
   - Coupling external net trade as an additional productive-transformation channel whose surplus is settled without diluting domestic sector ownership (`θ_dom i k = E.θ i k`, `∑_{i ∈ I} E.θ i k = 1`), an open-world productive-ownership equilibrium always exists with spot simplex prices, non-negative domestic enterprise claim values `q_k ≥ 0`, exact dividend exhaustion across domestic owners, and exact commodity clearing (`∑_i x_i ≤ ∑_i ω_i + ∑_k y_k + y_ext`).

2. **Necessary and Sufficient Multi-Good Cutoff Subsistence Boundary (`open_world_cutoff_survival_iff`)**
   - Under complete external partner cutoff (`y_ext = 0`), a multi-good subsistence floor `sub : I → Fin T → G → ℝ` is achievable by a feasible domestic allocation `(x, y)` (`y k ∈ E.Y k`, `sub i t g ≤ x i t g`, `∑_i x i t g ≤ ∑_i E.ω i t g + ∑_k y k t g`) **if and only if** domestic endowments plus some feasible domestic fallback production plan `y` cover aggregate subsistence `∑_i sub i t g` in **every** dated commodity `(t, g)`.

3. **Sharpness `NEGATIVE` Boundaries**
   - `external_fixed_delivery_squeeze_NEGATIVE`: if outside non-ownership creditors enforce fixed dated-good deliveries `F_ext : I → Fin T → G → ℝ` whose value exceeds total domestic endowment plus maximum domestic and trade transformation value across the price simplex, no open-world competitive equilibrium clears household budgets without default.
   - `chokepoint_essential_good_starvation_NEGATIVE`: if even a single dated commodity `(t0, g0)` has positive aggregate subsistence requirement (`0 < ∑_i sub i t0 g0`), zero domestic endowment, and non-positive domestic fallback production (`∀ k, ∀ y ∈ Y k, y t0 g0 ≤ 0`, a pure imported chokepoint good), external cutoff (`y_ext = 0`) makes domestic subsistence impossible regardless of abundance in every other good.

4. **Concrete Multi-Good Non-CRRA, Non-Cobb-Douglas Open-World Witness (`witness_general_open_world`)**
   - Applies `general_open_world_equilibrium_exists` and `open_world_cutoff_survival_iff` by name to `GeneralOwnership.witnessEconomy` (kinked non-CRRA utilities, Leontief-proportions domestic sector, two goods, two dates) trading with an external bounded export-import sector that converts good `0` into good `1`.
-/

noncomputable section

open Finset BigOperators Topology
open GeneralOwnership

namespace GeneralOpenWorldSovereignty

/-! ## 1. Multi-Good Open-World Productive-Ownership Equilibrium -/

section OpenWorld

variable {G I K : Type*} [Fintype G] [Fintype I] [Fintype K]
  [Nonempty G] [Nonempty I] {T : ℕ} [NeZero T]

/-- Embed a domestic `GeneralOwnership.Economy G I K T` together with a compact convex external trade channel `Y_ext` (`0 ∈ Y_ext`, settled through domestic export-import share weights `θ_ext`) into an extended `GeneralOwnership.Economy G I (Option K) T`. Domestic sector ownership `E.θ i k` is preserved unchanged on `some k`. -/
def coupleExternalTrade (E : GeneralOwnership.Economy G I K T)
    (Y_ext : Set (Fin T → G → ℝ))
    (hY_compact : IsCompact Y_ext)
    (hY_convex : Convex ℝ Y_ext)
    (hY_zero : (0 : Fin T → G → ℝ) ∈ Y_ext)
    (θ_ext : I → ℝ)
    (hθ_nonneg : ∀ i, 0 ≤ θ_ext i)
    (hθ_sum : ∑ i, θ_ext i = 1) :
    GeneralOwnership.Economy G I (Option K) T where
  U := E.U
  U_cont := E.U_cont
  U_concave := E.U_concave
  U_mono := E.U_mono
  ω := E.ω
  ω_pos := E.ω_pos
  θ := fun i ok => match ok with | some k => E.θ i k | none => θ_ext i
  θ_nonneg := fun i ok => by cases ok with | some k => exact E.θ_nonneg i k | none => exact hθ_nonneg i
  θ_sum := fun ok => by cases ok with | some k => exact E.θ_sum k | none => exact hθ_sum
  Y := fun ok => match ok with | some k => E.Y k | none => Y_ext
  Y_compact := fun ok => by cases ok with | some k => exact E.Y_compact k | none => exact hY_compact
  Y_convex := fun ok => by cases ok with | some k => exact E.Y_convex k | none => exact hY_convex
  Y_zero := fun ok => by cases ok with | some k => exact E.Y_zero k | none => exact hY_zero
  Δ := fun ok => match ok with | some k => E.Δ k | none => fun _ _ => 0
  Δ_cont := fun ok => by
    cases ok with
    | some k => exact E.Δ_cont k
    | none => exact continuous_const
  Δ_mono := fun ok s s' h g => by
    cases ok with
    | some k => exact E.Δ_mono k s s' h g
    | none => exact le_rfl
  Δ_nonneg := fun ok s hs g => by
    cases ok with
    | some k => exact E.Δ_nonneg k s hs g
    | none => exact le_rfl
  Δ_le := fun ok s hs g => by
    cases ok with
    | some k => exact E.Δ_le k s hs g
    | none => exact hs g
  Δ_concave := fun ok s s' a b ha hb hab g => by
    cases ok with
    | some k => exact E.Δ_concave k s s' a b ha hb hab g
    | none => simp
  stock0 := fun ok => match ok with | some k => E.stock0 k | none => fun _ => 0
  stock0_nonneg := fun ok g => by
    cases ok with
    | some k => exact E.stock0_nonneg k g
    | none => exact le_rfl
  Y_decomp := fun ok y hy => by
    cases ok with
    | some k => exact E.Y_decomp k y hy
    | none =>
      refine ⟨fun _ _ => 0, fun t g => max (-(y t g)) 0, fun t g => max (y t g) 0,
        rfl, fun _ _ => le_rfl, fun _ _ => le_max_right _ _, fun _ _ => le_max_right _ _, ?_, ?_⟩
      · funext t g
        simp only [Pi.sub_apply]
        rcases le_total 0 (y t g) with h | h
        · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), sub_zero]
        · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
      · intro t g
        simp only [zero_add]
        exact le_max_right _ _

/-- **General multi-good open-world productive-ownership equilibrium existence (PROVED).**
With no CRRA or Cobb-Douglas assumption, any domestic productive-ownership economy trading through a compact convex autarky-inclusive external trade set `Y_ext` admits a zero-debt equilibrium with spot simplex prices, non-negative domestic claim prices `q_dom k`, exact domestic dividend exhaustion, non-negative external trade surplus `q_ext ≥ 0`, and exact multi-good clearing across domestic production and external trade. -/
theorem general_open_world_equilibrium_exists
    (E : GeneralOwnership.Economy G I K T)
    (Y_ext : Set (Fin T → G → ℝ))
    (hY_compact : IsCompact Y_ext)
    (hY_convex : Convex ℝ Y_ext)
    (hY_zero : (0 : Fin T → G → ℝ) ∈ Y_ext)
    (θ_ext : I → ℝ)
    (hθ_nonneg : ∀ i, 0 ≤ θ_ext i)
    (hθ_sum : ∑ i, θ_ext i = 1) :
    ∃ (p : Fin T → G → ℝ) (spot : Fin T → G → ℝ)
      (x : I → Fin T → G → ℝ) (y_dom : K → Fin T → G → ℝ) (y_ext : Fin T → G → ℝ)
      (q_dom : K → ℝ) (q_ext : ℝ) (d_dom : I → K → ℝ),
      (∀ t g, 0 ≤ p t g) ∧ (∑ t, ∑ g, p t g) = 1 ∧
      (∀ t g, 0 ≤ spot t g) ∧ (∀ t, ∑ g, spot t g = 1) ∧
      (∀ k, y_dom k ∈ E.Y k ∧ ∀ y' ∈ E.Y k, value p y' ≤ value p (y_dom k)) ∧
      (y_ext ∈ Y_ext ∧ ∀ y' ∈ Y_ext, value p y' ≤ value p y_ext) ∧
      (∀ k, 0 ≤ q_dom k ∧ q_dom k = value p (y_dom k)) ∧
      (0 ≤ q_ext ∧ q_ext = value p y_ext) ∧
      (∀ i k, d_dom i k = E.θ i k * q_dom k ∧ 0 ≤ d_dom i k) ∧
      (∀ k, ∑ i, d_dom i k = q_dom k) ∧
      (∀ i t g, 0 ≤ x i t g) ∧
      (∀ i, value p (x i) = value p (E.ω i) + (∑ k, d_dom i k) + θ_ext i * q_ext) ∧
      (∀ i (x' : Fin T → G → ℝ), (∀ t g, 0 ≤ x' t g) →
        value p x' ≤ value p (E.ω i) + (∑ k, d_dom i k) + θ_ext i * q_ext →
        E.U i x' ≤ E.U i (x i)) ∧
      ∀ t g, ∑ i, x i t g ≤ ∑ i, E.ω i t g + (∑ k, y_dom k t g) + y_ext t g := by
  let E_open := coupleExternalTrade E Y_ext hY_compact hY_convex hY_zero θ_ext hθ_nonneg hθ_sum
  obtain ⟨p, _lam, spot, x, y, q, d, _s, _inv, _out, hp0, hpsum, -, -, hsp0, hspsum, -,
    hy, hq, hd, hd_sum, hx0, hbud, hopt, hclear, -, -⟩ :=
    E_open.general_ownership_equilibrium_exists
  have hsum_opt : ∀ f : Option K → ℝ, (∑ ok : Option K, f ok) = (∑ k : K, f (some k)) + f none := by
    intro f
    rw [Fintype.sum_option, add_comm]
  refine ⟨p, spot, x, fun k => y (some k), y none, fun k => q (some k), q none,
    fun i k => d i (some k), hp0, hpsum, hsp0, hspsum,
    fun k => hy (some k), hy none, fun k => hq (some k), hq none,
    fun i k => hd i (some k), fun k => hd_sum (some k), hx0,
    fun i => ?_, fun i x' hx'0 hx'b => ?_, fun t g => ?_⟩
  · have hb := hbud i
    rw [hsum_opt (d i), (hd i none).1] at hb
    dsimp [E_open, coupleExternalTrade] at hb ⊢
    linarith
  · refine hopt i x' hx'0 ?_
    rw [hsum_opt (d i), (hd i none).1]
    dsimp [E_open, coupleExternalTrade] at hx'b ⊢
    linarith
  · have hc := hclear t g
    rw [hsum_opt (fun ok => y ok t g)] at hc
    dsimp [E_open, coupleExternalTrade] at hc ⊢
    linarith

end OpenWorld

/-! ## 2. Necessary and Sufficient Multi-Good Cutoff Subsistence Boundary and NEGATIVEs -/

section CutoffAndSqueeze

variable {G I K : Type*} [Fintype G] [Fintype I] [Fintype K] {T : ℕ}

/-- **Necessary and sufficient multi-good subsistence survival under complete external cutoff (PROVED).**
When external trade is completely cut off (`y_ext = 0`), a subsistence profile `sub : I → Fin T → G → ℝ` is sustainable by a feasible domestic allocation `(x, y)` if and only if domestic endowments plus some domestic production plan `y k ∈ E.Y k` cover aggregate subsistence `∑_i sub i t g` in every dated commodity `(t, g)`. -/
theorem open_world_cutoff_survival_iff
    (E : GeneralOwnership.Economy G I K T)
    (sub : I → Fin T → G → ℝ) :
    (∃ (x : I → Fin T → G → ℝ) (y : K → Fin T → G → ℝ),
      (∀ k, y k ∈ E.Y k) ∧
      (∀ i t g, sub i t g ≤ x i t g) ∧
      ∀ t g, ∑ i, x i t g ≤ ∑ i, E.ω i t g + ∑ k, y k t g) ↔
    ∃ y : K → Fin T → G → ℝ,
      (∀ k, y k ∈ E.Y k) ∧
      ∀ t g, ∑ i, sub i t g ≤ ∑ i, E.ω i t g + ∑ k, y k t g := by
  constructor
  · rintro ⟨x, y, hy, hle, hclear⟩
    refine ⟨y, hy, fun t g => ?_⟩
    exact (Finset.sum_le_sum fun i _ => hle i t g).trans (hclear t g)
  · rintro ⟨y, hy, hcover⟩
    exact ⟨sub, y, hy, fun _ _ _ => le_rfl, hcover⟩

/-- **Unhedged fixed external commodity debt eliminates equilibrium when creditor claims exceed domestic capacity (NEGATIVE).** -/
theorem external_fixed_delivery_squeeze_NEGATIVE
    (E : GeneralOwnership.Economy G I K T)
    (F_ext : I → Fin T → G → ℝ) {i0 : I}
    (hsqueeze : ∀ p : Fin T → G → ℝ, (∀ t g, 0 ≤ p t g) → (∑ t, ∑ g, p t g) = 1 →
      ∀ y : K → Fin T → G → ℝ, (∀ k, y k ∈ E.Y k) →
        value p (E.ω i0) + ∑ k, E.θ i0 k * value p (y k) < value p (F_ext i0)) :
    ¬ ∃ (p : Fin T → G → ℝ) (x : I → Fin T → G → ℝ) (y : K → Fin T → G → ℝ),
        (∀ t g, 0 ≤ p t g) ∧ (∑ t, ∑ g, p t g) = 1 ∧
        (∀ k, y k ∈ E.Y k) ∧
        (∀ i t g, 0 ≤ x i t g) ∧
        ∀ i, value p (x i) + value p (F_ext i) ≤ value p (E.ω i) + ∑ k, E.θ i k * value p (y k) := by
  rintro ⟨p, x, y, hp0, hpsum, hy, hx0, hbud⟩
  have hval_nn : 0 ≤ value p (x i0) :=
    Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun g _ => mul_nonneg (hp0 t g) (hx0 i0 t g)
  have hlt := hsqueeze p hp0 hpsum y hy
  have hb := hbud i0
  linarith

end CutoffAndSqueeze

/-- **Total dependence on an unbuffered imported chokepoint commodity makes cutoff survival impossible (NEGATIVE).** -/
theorem chokepoint_essential_good_starvation_NEGATIVE
    {G I K : Type*} [Fintype I] [Fintype K] {T : ℕ}
    {Y : K → Set (Fin T → G → ℝ)} {ω sub : I → Fin T → G → ℝ}
    {t0 : Fin T} {g0 : G}
    (hneed : 0 < ∑ i, sub i t0 g0)
    (hno_endow : ∀ i, ω i t0 g0 = 0)
    (hno_dom : ∀ k, ∀ y ∈ Y k, y t0 g0 ≤ 0) :
    ¬ ∃ (x : I → Fin T → G → ℝ) (y : K → Fin T → G → ℝ),
        (∀ k, y k ∈ Y k) ∧
        (∀ i t g, sub i t g ≤ x i t g) ∧
        ∀ t g, ∑ i, x i t g ≤ ∑ i, ω i t g + ∑ k, y k t g := by
  rintro ⟨x, y, hy, hle, hclear⟩
  have h1 : ∑ i, sub i t0 g0 ≤ ∑ i, x i t0 g0 :=
    Finset.sum_le_sum fun i _ => hle i t0 g0
  have h2 : ∑ i, ω i t0 g0 = 0 :=
    Finset.sum_eq_zero fun i _ => hno_endow i
  have h3 : ∑ k, y k t0 g0 ≤ 0 :=
    Finset.sum_nonpos fun k _ => hno_dom k (y k) (hy k)
  have h4 := hclear t0 g0
  linarith

/-! ## 3. Concrete Multi-Good Non-CRRA, Non-Cobb-Douglas Open-World Witness -/

/-- External partner transformation sector converting up to `1` unit of good `0` into `1` unit of good `1` at each date. -/
def worldTradeStep : Fin 2 → Fin 2 → ℝ :=
  fun _ g => if g = 0 then -1 else 1

/-- Compact convex external net-trade set generated by autarky `0` and `worldTradeStep`. -/
def worldTradeSet : Set (Fin 2 → Fin 2 → ℝ) :=
  convexHull ℝ ({0, worldTradeStep} : Set (Fin 2 → Fin 2 → ℝ))

/-- **Concrete multi-good open-world witness (PROVED).**
Applies `general_open_world_equilibrium_exists` and `open_world_cutoff_survival_iff` by name to `GeneralOwnership.witnessEconomy` (kinked non-CRRA utilities, Leontief-proportions domestic sector, two goods, two dates) coupled to `worldTradeSet`. Domestic endowments cover a positive subsistence floor of `1` unit of every good for every household even under complete external cutoff. -/
theorem witness_general_open_world :
    (∃ (p spot : Fin 2 → Fin 2 → ℝ)
      (x : Fin 2 → Fin 2 → Fin 2 → ℝ)
      (y_dom : Fin 1 → Fin 2 → Fin 2 → ℝ) (y_ext : Fin 2 → Fin 2 → ℝ)
      (q_dom : Fin 1 → ℝ) (q_ext : ℝ) (d_dom : Fin 2 → Fin 1 → ℝ),
      (∀ t g, 0 ≤ p t g) ∧ (∑ t, ∑ g, p t g) = 1 ∧
      (∀ t, ∑ g, spot t g = 1) ∧
      0 ≤ q_dom 0 ∧ 0 ≤ q_ext ∧
      (∑ i, d_dom i 0) = q_dom 0 ∧
      ∀ t g, ∑ i, x i t g ≤ ∑ i, witnessEconomy.ω i t g + (∑ k, y_dom k t g) + y_ext t g) ∧
    ∃ (x : Fin 2 → Fin 2 → Fin 2 → ℝ) (y : Fin 1 → Fin 2 → Fin 2 → ℝ),
      (∀ k, y k ∈ witnessEconomy.Y k) ∧
      (∀ i t g, (1 : ℝ) ≤ x i t g) ∧
      ∀ t g, ∑ i, x i t g ≤ ∑ i, witnessEconomy.ω i t g + ∑ k, y k t g := by
  constructor
  · obtain ⟨p, spot, x, y_dom, y_ext, q_dom, q_ext, d_dom,
      hp0, hpsum, -, hspsum, -, -, hqd, hqe, -, hdd_sum, -, -, -, hclear⟩ :=
      general_open_world_equilibrium_exists witnessEconomy worldTradeSet
        ((Set.toFinite _).isCompact_convexHull (𝕜 := ℝ))
        (convex_convexHull ℝ _)
        (subset_convexHull ℝ _ (by simp))
        (fun _ => 1 / 2)
        (fun _ => by norm_num)
        (by norm_num [Fin.sum_univ_two])
    exact ⟨p, spot, x, y_dom, y_ext, q_dom, q_ext, d_dom,
      hp0, hpsum, hspsum, (hqd 0).1, hqe.1, hdd_sum 0, hclear⟩
  · rw [open_world_cutoff_survival_iff witnessEconomy (fun _ _ _ => 1)]
    refine ⟨fun _ => 0, fun k => witnessEconomy.Y_zero k, fun t g => ?_⟩
    simp only [Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Pi.zero_apply, add_zero]
    fin_cases t <;> fin_cases g <;> norm_num [witnessEconomy]

end GeneralOpenWorldSovereignty

end

#print axioms GeneralOpenWorldSovereignty.coupleExternalTrade
#print axioms GeneralOpenWorldSovereignty.general_open_world_equilibrium_exists
#print axioms GeneralOpenWorldSovereignty.open_world_cutoff_survival_iff
#print axioms GeneralOpenWorldSovereignty.external_fixed_delivery_squeeze_NEGATIVE
#print axioms GeneralOpenWorldSovereignty.chokepoint_essential_good_starvation_NEGATIVE
#print axioms GeneralOpenWorldSovereignty.worldTradeStep
#print axioms GeneralOpenWorldSovereignty.worldTradeSet
#print axioms GeneralOpenWorldSovereignty.witness_general_open_world
