import RecurrentFloor
import ForwardFormation

/-! Stage 799: later-date claims, part 1. The path, boundedness and assembly layer.

**Status: PARTIAL.**

797 derived the date-1 claim. A unit also carries every later date's payout from the fund, and pricing that stream
by 795 (iii) needs each date's per-unit payout to be continuous in formation holdings and uniformly bounded. Here the
problem is reduced to ONE remaining input, the continuity of 788's date map in the state (G1–G2 below).

(i)   `gpath_cont`: if the certificate does not depend on the state (it reads only the date's evidence and shock),
      and the date map is continuous on an invariant set `U`, then every date's state is continuous in the initial
      state on `U`. With a state-dependent certificate this can fail: the gate switches discontinuously.
(ii)  `fund_upper`: the next fund (before the tranche dividend) is at most `(1 − (1 − τ) ρ) B + τ Σ Inc`, because
      claims are paid out of the fund and only the share `τ` of what is paid out comes back.
(iii) `div_le`: the tranche dividend is at most `|J| g̅ R̅ K̅` (holdings are capped by capacity).
(iv)  `fund_path_upper`: with bounded incomes, tranche shares, payoffs and capacity, the fund along every gated path
      stays at most `max(B₀, B̅)`, `B̅ = (τ |H| I̅ + |J| g̅ R̅ K̅) / ((1 − τ) ρ)`. Uniform in the date.
(v)   `later_forward`: assume the date map of 788 is continuous on admissible states (G2) and the certificate does
      not depend on the state. Let the formation map send holdings `a` and the formation state `s` continuously to
      an admissible date-1 state (as 791/797 do), with funds at most `B̅₀`. Per unit, date `t` pays
      `d_t(a, s) = ρ B_t / supply`, the pro-rata per-unit share of the fund's payout at any formation outcome (where
      holdings sum to supply). Then a forward-looking formation equilibrium pricing the WHOLE discounted stream
      exists (795 (iii)), provided 795's admissibility condition holds at the explicit bound
      `ρ max(B̅₀, B̅) / (supply (1 − β))`.

Still OPEN (the core, G1–G2): continuity of 788's date map on admissible states. It needs
  G1: continuity in (reserve income, savings) of the REDUCED date equilibrium (weights, state wealths, issue
      volumes), the part 753 (`multi_unique`) proves unique. Route: 651 (`cont_of_unique`) on the open set of
      positive weights and prices, with a closed graph there and a locally compact range bounded away from zero.
  G2: primitives `P X ξ m` and the rules `Inc`, `adm`, `Lam`, `g` continuous in the state, and the menu `Av X`
      locally constant in installed capacity.
Not claimed: anything about state-dependent certificates. -/
noncomputable section
open scoped BigOperators
open Set Finset
open scoped Classical

namespace LaterClaims
open GatedPath

/-! ### (i) Continuity of the gated path in the initial state -/
section Generic
variable {St Ξ Sx : Type*} [TopologicalSpace St] {Step : St → Ξ → Sx → St → Prop}

theorem gpath_cont {c : Ξ → Sx → Prop} {ξ : ℕ → Ξ} {σ : ℕ → Sx} {U : Set St}
    (hU : ∀ p ∈ U, ∀ a b, gnext Step p a b ∈ U)
    (hT : ∀ a b, ContinuousOn (fun p => gnext Step p a b) U) (n : ℕ) :
    ContinuousOn (fun p0 => gpath Step (fun _ a b => c a b) p0 ξ σ n) U ∧
      ∀ p0 ∈ U, gpath Step (fun _ a b => c a b) p0 ξ σ n ∈ U := by
  induction n with
  | zero => exact ⟨continuousOn_id, fun p0 h => h⟩
  | succ n ih =>
    obtain ⟨hc, hm⟩ := ih
    by_cases h : c (ξ n) (σ n)
    · have e : (fun p0 => gpath Step (fun _ a b => c a b) p0 ξ σ (n + 1)) =
          fun p0 => gnext Step (gpath Step (fun _ a b => c a b) p0 ξ σ n) (ξ n) (σ n) := by
        funext p0; rw [gpath_succ]; exact ite_eq_left h
      refine ⟨?_, fun p0 hp => ?_⟩
      · rw [e]; exact (hT (ξ n) (σ n)).comp hc (fun p0 hp => hm p0 hp)
      · have h' := congrFun e p0
        simp only at h'
        rw [h']; exact hU _ (hm p0 hp) _ _
    · have e : (fun p0 => gpath Step (fun _ a b => c a b) p0 ξ σ (n + 1)) =
          fun p0 => gpath Step (fun _ a b => c a b) p0 ξ σ n := by
        funext p0; rw [gpath_succ]; exact ite_eq_right h
      refine ⟨?_, fun p0 hp => ?_⟩
      · rw [e]; exact hc
      · have h' := congrFun e p0
        simp only at h'
        rw [h']; exact hm p0 hp

end Generic

open OverlapUniqueness OverlapHeteroExistence IncomeMultiplier ReserveLoop ReserveMaster ReserveNetMaster
  FundedCycle FundedReturn DividendFloor

variable {Sx J Hh Ξ : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]
variable {r : Rules Sx J Hh Ξ} {Av : (J → ℝ) → Finset J} {g : FSt Hh J → Ξ → J → ℝ}

omit [Fintype Sx] [Fintype J] in
/-- (ii) Upper bound on the next fund before the tranche dividend. -/
theorem fund_upper (hr : Ok r) {p : FSt Hh J} (hB : 0 < p.2) (ξ : Ξ) (s : Sx) (Wv : Hh → ℝ) (V : J → ℝ) :
    nB r p ξ s Wv V ≤ (1 - (1 - r.τ) * r.ρ) * p.2 + r.τ * ∑ h, r.Inc p ξ s Wv V h := by
  have e := fund_change (p := p) (ξ := ξ) (s := s) (Wv := Wv) (V := V) hr
  have hc : 0 ≤ ∑ h, cl r p ξ s Wv V h := sum_nonneg fun h _ => cl_nonneg hr hB h
  have h1 : 0 ≤ 1 - r.τ := by linarith [hr.hτ1]
  nlinarith [mul_nonneg h1 hc]

omit [Fintype Sx] in
/-- (iii) The tranche dividend is bounded by capacity. -/
theorem div_le {A : Finset J} {gv : J → ℝ} {R : Sx → A → ℝ} {u : Hh → A → ℝ} {K : A → ℝ} {gb Rb Kb : ℝ}
    (hgb : 0 ≤ gb) (hRb : 0 ≤ Rb) (hKb : 0 ≤ Kb) (_hg0 : ∀ j, 0 ≤ gv j) (hg : ∀ j, gv j ≤ gb)
    (hR0 : ∀ s i, 0 ≤ R s i) (hR : ∀ s i, R s i ≤ Rb) (hu : Feas K u) (hK : ∀ i, K i ≤ Kb) (s : Sx) :
    FundedReturn.div gv R s u ≤ Fintype.card J * (gb * Rb * Kb) := by
  have hc : 0 ≤ gb * Rb * Kb := mul_nonneg (mul_nonneg hgb hRb) hKb
  unfold FundedReturn.div
  calc ∑ i : A, gv (i : J) * R s i * ∑ h, u h i ≤ ∑ _i : A, gb * Rb * Kb := by
        refine sum_le_sum fun i _ => ?_
        have h1 : gv (i : J) * R s i ≤ gb * Rb := mul_le_mul (hg i) (hR s i) (hR0 s i) hgb
        have hs : ∑ h, u h i ≤ Kb := (hu.2 i).trans (hK i)
        exact mul_le_mul h1 hs (sum_nonneg fun h _ => hu.1 h i) (mul_nonneg hgb hRb)
    _ = (A.card : ℝ) * (gb * Rb * Kb) := by rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
    _ ≤ Fintype.card J * (gb * Rb * Kb) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ A) hc

/-- One executed date raises the fund by at most the explicit bound. -/
theorem rstep_fund_le (P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh) (hr : Ok r)
    {Ib gb Rb Kb : ℝ} (hgb : 0 ≤ gb) (hRb : 0 ≤ Rb) (hKb : 0 ≤ Kb)
    (hg0 : ∀ p ξ j, 0 ≤ g p ξ j) (hgu : ∀ p ξ j, g p ξ j ≤ gb)
    (hInc : ∀ p ξ s Wv V h, r.Inc p ξ s Wv V h ≤ Ib)
    (hRu : ∀ X ξ mv s j, (P X ξ mv).R s j ≤ Rb) (hKu : ∀ X ξ mv j, (P X ξ mv).K j ≤ Kb)
    {p p' : FSt Hh J} {ξ : Ξ} {s : Sx} (hp : FOk p) (hs : RStep Av P r g p ξ s p') :
    p'.2 ≤ (1 - (1 - r.τ) * r.ρ) * p.2 + r.τ * (Fintype.card Hh * Ib)
      + Fintype.card J * (gb * Rb * Kb) := by
  obtain ⟨x, hx, rfl⟩ := hs
  dsimp only
  have h1 := fund_upper hr hp.2 ξ s (fun k => W (P p.1.2.1 ξ p.1.2.2).R (x.2.2 k) s) (vol x.2.2)
  have h2 : ∑ h, r.Inc p ξ s (fun k => W (P p.1.2.1 ξ p.1.2.2).R (x.2.2 k) s) (vol x.2.2) h
      ≤ Fintype.card Hh * Ib := by
    calc _ ≤ ∑ _h : Hh, Ib := sum_le_sum fun h _ => hInc _ _ _ _ _ h
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  have h3 := div_le hgb hRb hKb (hg0 p ξ) (hgu p ξ) (P p.1.2.1 ξ p.1.2.2).hR
    (hRu p.1.2.1 ξ p.1.2.2) hx.2.1 (hKu p.1.2.1 ξ p.1.2.2) s
  have h5 := mul_le_mul_of_nonneg_left h2 hr.hτ0
  linarith

/-- The uniform fund bound. -/
def Bbar (r : Rules Sx J Hh Ξ) (Ib gb Rb Kb : ℝ) : ℝ :=
  (r.τ * (Fintype.card Hh * Ib) + Fintype.card J * (gb * Rb * Kb)) / ((1 - r.τ) * r.ρ)

/-- (iv) The fund stays bounded along every gated path. -/
theorem fund_path_upper [Nonempty Hh] (hAv : ∀ X, (Av X).Nonempty)
    (P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh) (hr : Ok r)
    {Ib gb Rb Kb : ℝ} (hgb : 0 ≤ gb) (hRb : 0 ≤ Rb) (hKb : 0 ≤ Kb)
    (hg0 : ∀ p ξ j, 0 ≤ g p ξ j) (hgu : ∀ p ξ j, g p ξ j ≤ gb)
    (hInc : ∀ p ξ s Wv V h, r.Inc p ξ s Wv V h ≤ Ib)
    (hRu : ∀ X ξ mv s j, (P X ξ mv).R s j ≤ Rb) (hKu : ∀ X ξ mv j, (P X ξ mv).K j ≤ Kb)
    (cert : FSt Hh J → Ξ → Sx → Prop) {p0 : FSt Hh J} (hp0 : FOk p0) (ξ : ℕ → Ξ) (σ : ℕ → Sx) (n : ℕ) :
    (GatedPath.gpath (RStep Av P r g) cert p0 ξ σ n).2 ≤ max p0.2 (Bbar r Ib gb Rb Kb) := by
  obtain ⟨hok, hst, -⟩ := GatedPath.gated_path (Step := RStep Av P r g) (cert := cert) (ξ := ξ) (σ := σ) FOk
    (fun p hp a b => rstep_exists hAv P hr hp a b) (fun p a b p' hp hs => rstep_pos hr hg0 hp hs)
    (fun p a b p1 p2 hp h1 h2 => rstep_unique hr hp h1 h2) hp0
  have hq : 0 < (1 - r.τ) * r.ρ := mul_pos (by linarith [hr.hτ1]) hr.hρ0
  have hBM : Bbar r Ib gb Rb Kb ≤ max p0.2 (Bbar r Ib gb Rb Kb) := le_max_right _ _
  have hT : r.τ * (Fintype.card Hh * Ib) + Fintype.card J * (gb * Rb * Kb)
      ≤ (1 - r.τ) * r.ρ * max p0.2 (Bbar r Ib gb Rb Kb) := by
    unfold Bbar at hBM ⊢
    rw [div_le_iff₀ hq] at hBM
    linarith
  have hc : 0 ≤ 1 - (1 - r.τ) * r.ρ := by
    nlinarith [hr.hτ0, hr.hτ1, hr.hρ0, hr.hρ1]
  induction n with
  | zero => exact le_max_left _ _
  | succ n ih =>
    rcases hst n with ⟨-, hs⟩ | ⟨-, he⟩
    · have h1 := rstep_fund_le P hr hgb hRb hKb hg0 hgu hInc hRu hKu (hok n) hs
      have h4 := mul_le_mul_of_nonneg_left ih hc
      nlinarith
    · rw [he]; exact ih

open PrimaryCRRA VoluntaryPrimaryMarket PrimaryCRRAFormation in
/-- (v) Later-date claims priced forward, given continuity of the date map (G1–G2). -/
theorem later_forward [Nonempty Hh] {I S : Type*} [Fintype I] [Fintype S]
    {Pl : Plan} {E : Economy I S} (hAv : ∀ X, (Av X).Nonempty)
    (P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh) (hr : Ok r)
    {Ib gb Rb Kb B0 β : ℝ} (hgb : 0 ≤ gb) (hRb : 0 ≤ Rb) (hKb : 0 ≤ Kb) (hB0 : 0 ≤ B0)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hg0 : ∀ p ξ j, 0 ≤ g p ξ j) (hgu : ∀ p ξ j, g p ξ j ≤ gb)
    (hInc : ∀ p ξ s Wv V h, r.Inc p ξ s Wv V h ≤ Ib)
    (hRu : ∀ X ξ mv s j, (P X ξ mv).R s j ≤ Rb) (hKu : ∀ X ξ mv j, (P X ξ mv).K j ≤ Kb)
    (c : Ξ → Sx → Prop)
    (hT : ∀ a b, ContinuousOn (fun p => GatedPath.gnext (RStep Av P r g) p a b) {p | FOk p})
    (φ : (I → ℝ) → S → FSt Hh J) (hφ : ∀ s, Continuous fun a => φ a s) (hφok : ∀ a s, FOk (φ a s))
    (hφB : ∀ a s, (φ a s).2 ≤ B0) (ξ : S → ℕ → Ξ) (σ : S → ℕ → Sx)
    (hA : ForwardFormation.FormationAdmits Pl E
      (r.ρ * max B0 (Bbar r Ib gb Rb Kb) / supply Pl / (1 - β))) :
    ∃ V q a, ForwardFormation.Forward Pl E
      (r.ρ * max B0 (Bbar r Ib gb Rb Kb) / supply Pl / (1 - β))
      (ForwardFormation.pv β (fun t a s =>
        r.ρ * (GatedPath.gpath (RStep Av P r g) (fun _ a b => c a b) (φ a s) (ξ s) (σ s) t).2
          / supply Pl)) V q a := by
  have hS := FormedCycle.supply_pos Pl
  have hU : ∀ p ∈ {p : FSt Hh J | FOk p}, ∀ a b, GatedPath.gnext (RStep Av P r g) p a b ∈ {p | FOk p} :=
    fun p hp a b => rstep_pos hr hg0 hp (GatedPath.gnext_spec (rstep_exists hAv P hr hp a b))
  refine ForwardFormation.forward_exists_stream hβ0 hβ1
    (div_nonneg (mul_nonneg hr.hρ0.le (le_max_of_le_left hB0)) hS.le) hA (fun t a s => ⟨?_, ?_⟩) (fun t s => ?_)
  · obtain ⟨hok, -, -⟩ := GatedPath.gated_path (Step := RStep Av P r g) (cert := fun _ a b => c a b)
      (ξ := ξ s) (σ := σ s) FOk
      (fun p hp a b => rstep_exists hAv P hr hp a b) (fun p a b p' hp hs => rstep_pos hr hg0 hp hs)
      (fun p a b p1 p2 hp h1 h2 => rstep_unique hr hp h1 h2) (hφok a s)
    exact div_nonneg (mul_nonneg hr.hρ0.le (hok t).2.le) hS.le
  · have h1 := fund_path_upper hAv P hr hgb hRb hKb hg0 hgu hInc hRu hKu (fun _ a b => c a b) (hφok a s)
      (ξ s) (σ s) t
    have h2 : max (φ a s).2 (Bbar r Ib gb Rb Kb) ≤ max B0 (Bbar r Ib gb Rb Kb) :=
      max_le_max (hφB a s) le_rfl
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h1.trans h2) hr.hρ0.le) hS.le
  · have hc := (gpath_cont (ξ := ξ s) (σ := σ s) (c := c) hU hT t).1
    have : Continuous fun a => GatedPath.gpath (RStep Av P r g) (fun _ a b => c a b) (φ a s) (ξ s) (σ s) t :=
      hc.comp_continuous (hφ s) (fun a => hφok a s)
    exact ((continuous_const.mul (continuous_snd.comp this)).div_const _)

/-! ### Concrete witness and NEGATIVE (backfill) -/

/-- Witness: headline component `gpath_cont` (i) applied by name. The state is
`ℝ`, evidence and shock are `Unit`, the date step adds one
(`p' = p + 1`), the certificate is state-independent and always true, and the
invariant set is `Set.univ`; the gated state at date `2` is continuous in the
initial state and stays in `Set.univ`. The assembly headline `later_forward`
(v) is applied in `witness_799_headline`. -/
theorem witness_799 :
    ContinuousOn
        (fun p0 : ℝ => GatedPath.gpath
          (fun (p : ℝ) (_ : Unit) (_ : Unit) (p' : ℝ) => p' = p + 1)
          (fun (_ : ℝ) (_ : Unit) (_ : Unit) => True) p0
          (fun _ : ℕ => ()) (fun _ : ℕ => ()) 2) Set.univ ∧
      ∀ p0 : ℝ, p0 ∈ Set.univ →
        GatedPath.gpath
          (fun (p : ℝ) (_ : Unit) (_ : Unit) (p' : ℝ) => p' = p + 1)
          (fun (_ : ℝ) (_ : Unit) (_ : Unit) => True) p0
          (fun _ : ℕ => ()) (fun _ : ℕ => ()) 2 ∈ Set.univ := by
  have hnext : ∀ (p : ℝ) (a b : Unit),
      GatedPath.gnext (fun (q : ℝ) (_ : Unit) (_ : Unit) (q' : ℝ) => q' = q + 1) p a b
        = p + 1 :=
    fun (p : ℝ) (a b : Unit) =>
      GatedPath.gnext_spec
        (Step := fun (q : ℝ) (_ : Unit) (_ : Unit) (q' : ℝ) => q' = q + 1)
        (p := p) (a := a) (b := b) ⟨p + 1, rfl⟩
  refine gpath_cont (St := ℝ) (Ξ := Unit) (Sx := Unit)
    (Step := fun (p : ℝ) (_ : Unit) (_ : Unit) (p' : ℝ) => p' = p + 1)
    (c := fun (_ : Unit) (_ : Unit) => True)
    (ξ := fun _ : ℕ => ()) (σ := fun _ : ℕ => ()) (U := Set.univ)
    (fun (p : ℝ) (_ : p ∈ Set.univ) (a b : Unit) => Set.mem_univ _) (fun (a b : Unit) => ?_) 2
  have e : (fun p : ℝ =>
        GatedPath.gnext (fun (q : ℝ) (_ : Unit) (_ : Unit) (q' : ℝ) => q' = q + 1) p a b)
      = fun p : ℝ => p + 1 := funext fun (p : ℝ) => hnext p a b
  rw [e]
  exact (continuous_id.add continuous_const).continuousOn

/-- NEGATIVE: same state, evidence, shock, always-true state-independent
certificate and invariant set, but the date step is now
`p' = if 0 ≤ p then p + 1 else p`, dropping `gpath_cont`'s named hypothesis
`hT` (continuity of the date map on the invariant set). The gated state at
date `1` jumps at `0`, so it is not continuous on `Set.univ`. -/
theorem negative_799_drop_hT :
    ¬ ContinuousOn
        (fun p0 : ℝ => GatedPath.gpath
          (fun (p : ℝ) (_ : Unit) (_ : Unit) (p' : ℝ) =>
            p' = if 0 ≤ p then p + 1 else p)
          (fun (_ : ℝ) (_ : Unit) (_ : Unit) => True) p0
          (fun _ : ℕ => ()) (fun _ : ℕ => ()) 1) Set.univ := by
  have hf : ∀ p0 : ℝ,
      GatedPath.gpath
          (fun (p : ℝ) (_ : Unit) (_ : Unit) (p' : ℝ) =>
            p' = if 0 ≤ p then p + 1 else p)
          (fun (_ : ℝ) (_ : Unit) (_ : Unit) => True) p0
          (fun _ : ℕ => ()) (fun _ : ℕ => ()) 1
        = if 0 ≤ p0 then p0 + 1 else p0 := by
    intro p0
    rw [GatedPath.gpath_succ, ite_eq_left trivial]
    show GatedPath.gnext
        (fun (p : ℝ) (_ : Unit) (_ : Unit) (p' : ℝ) =>
          p' = if 0 ≤ p then p + 1 else p) p0 () ()
      = if 0 ≤ p0 then p0 + 1 else p0
    exact GatedPath.gnext_spec
      (Step := fun (p : ℝ) (_ : Unit) (_ : Unit) (p' : ℝ) =>
        p' = if 0 ≤ p then p + 1 else p)
      (p := p0) (a := ()) (b := ())
      ⟨if 0 ≤ p0 then p0 + 1 else p0, rfl⟩
  intro hc
  have hcont : Continuous
      (fun p0 : ℝ => GatedPath.gpath
        (fun (p : ℝ) (_ : Unit) (_ : Unit) (p' : ℝ) =>
          p' = if 0 ≤ p then p + 1 else p)
        (fun (_ : ℝ) (_ : Unit) (_ : Unit) => True) p0
        (fun _ : ℕ => ()) (fun _ : ℕ => ()) 1) :=
    continuousOn_univ.mp hc
  have h0 : (fun p0 : ℝ => GatedPath.gpath
        (fun (p : ℝ) (_ : Unit) (_ : Unit) (p' : ℝ) =>
          p' = if 0 ≤ p then p + 1 else p)
        (fun (_ : ℝ) (_ : Unit) (_ : Unit) => True) p0
        (fun _ : ℕ => ()) (fun _ : ℕ => ()) 1) 0 = 1 := by
    show GatedPath.gpath
        (fun (p : ℝ) (_ : Unit) (_ : Unit) (p' : ℝ) =>
          p' = if 0 ≤ p then p + 1 else p)
        (fun (_ : ℝ) (_ : Unit) (_ : Unit) => True) (0 : ℝ)
        (fun _ : ℕ => ()) (fun _ : ℕ => ()) 1 = 1
    rw [hf 0]
    norm_num
  have h1 : Filter.Tendsto
      (fun p0 : ℝ => GatedPath.gpath
        (fun (p : ℝ) (_ : Unit) (_ : Unit) (p' : ℝ) =>
          p' = if 0 ≤ p then p + 1 else p)
        (fun (_ : ℝ) (_ : Unit) (_ : Unit) => True) p0
        (fun _ : ℕ => ()) (fun _ : ℕ => ()) 1)
      (nhdsWithin (0 : ℝ) (Set.Iio 0))
      (nhds ((fun p0 : ℝ => GatedPath.gpath
        (fun (p : ℝ) (_ : Unit) (_ : Unit) (p' : ℝ) =>
          p' = if 0 ≤ p then p + 1 else p)
        (fun (_ : ℝ) (_ : Unit) (_ : Unit) => True) p0
        (fun _ : ℕ => ()) (fun _ : ℕ => ()) 1) 0)) :=
    (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Filter.Tendsto
      (fun p0 : ℝ => GatedPath.gpath
        (fun (p : ℝ) (_ : Unit) (_ : Unit) (p' : ℝ) =>
          p' = if 0 ≤ p then p + 1 else p)
        (fun (_ : ℝ) (_ : Unit) (_ : Unit) => True) p0
        (fun _ : ℕ => ()) (fun _ : ℕ => ()) 1)
      (nhdsWithin (0 : ℝ) (Set.Iio 0)) (nhds (0 : ℝ)) := by
    refine (tendsto_nhdsWithin_of_tendsto_nhds
      (continuous_id.tendsto (0 : ℝ))).congr'
      (eventually_nhdsWithin_of_forall fun (p : ℝ) (hp : p ∈ Set.Iio 0) => ?_)
    have hp' : ¬ (0 : ℝ) ≤ p := not_le.mpr hp
    show p = GatedPath.gpath
        (fun (q : ℝ) (_ : Unit) (_ : Unit) (q' : ℝ) =>
          q' = if 0 ≤ q then q + 1 else q)
        (fun (_ : ℝ) (_ : Unit) (_ : Unit) => True) p
        (fun _ : ℕ => ()) (fun _ : ℕ => ()) 1
    rw [hf p, ite_eq_right hp']
  have hlim := tendsto_nhds_unique h1 h2
  rw [h0] at hlim
  norm_num at hlim

/-- Rules for the 799 headline witness: those of `witnessRules792` with full depreciation,
so carried capacity is `0` whatever the date equilibrium is. -/
def witnessRules799 : Rules (Fin 1) (Fin 1) (Fin 1) (Fin 1) :=
  { witnessRules792 with dS := fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ) }

theorem witnessRules799_ok : Ok witnessRules799 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intros <;> norm_num [witnessRules799, witnessRules792, witnessRules]

/-- The next state, in closed form. -/
def next799 (p : FSt (Fin 1) (Fin 1)) : FSt (Fin 1) (Fin 1) :=
  ((fun _ => 1 + p.2 / 2, fun _ => 0, p.1.2.2), p.2 / 2)

/-- With the zero dividend rule and full depreciation the date map has a closed form,
whatever the date equilibrium is. -/
theorem gnext_799 (p : FSt (Fin 1) (Fin 1)) (hp : FOk p) (a b : Fin 1) :
    GatedPath.gnext (FundedReturn.RStep (fun _ => (Finset.univ : Finset (Fin 1)))
        (fun _ _ _ => rsetup792) witnessRules799 (fun _ _ _ => (0 : ℝ))) p a b = next799 p := by
  have hs := GatedPath.gnext_spec (rstep_exists (g := fun _ _ _ => (0 : ℝ))
    (fun _ => ⟨0, Finset.mem_univ _⟩) (fun _ _ _ => rsetup792) witnessRules799_ok hp a b)
  obtain ⟨x, -, heq⟩ := hs
  rw [heq]
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_
  · funext h
    unfold FundedCycle.nS FundedCycle.res FundedCycle.cl FundedCycle.pay FundedCycle.yF
    simp [next799, witnessRules799, witnessRules792, witnessRules]
    ring
  · funext j
    unfold ReserveMaster.carry FailureLoop.Dd
    simp [next799, witnessRules799, witnessRules792, witnessRules]
  · funext j
    unfold EffortLearning.upd
    simp [next799, witnessRules799, witnessRules792, witnessRules]
  · unfold FundedCycle.nB FundedCycle.cl FundedCycle.pay FundedReturn.div
    simp [next799, witnessRules799, witnessRules792, witnessRules]
    ring


/-- Plan for the 799 witness: capacity `1`, each cost `1 / 10` (floor price `3 / 10`). -/
def plan799 : VoluntaryPrimaryMarket.Plan :=
  ⟨(1 : ℕ), (1 / 10 : ℝ), (1 / 10 : ℝ), (1 / 10 : ℝ), by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

/-- One buyer with cash `10`, unit CRRA curvatures, income, weight and output `1`. -/
def economy799 : PrimaryCRRAFormation.Economy (Fin 1) (Fin 1) where
  buyers := fun _ : Fin 1 =>
    ⟨(10 : ℝ), (1 : ℝ), fun _ : Fin 1 => (1 : ℝ), fun _ : Fin 1 => (1 : ℝ),
      fun _ : Fin 1 => (1 : ℝ), fun _ : Fin 1 => (1 : ℝ), by norm_num, by norm_num,
      fun _ : Fin 1 => by norm_num, fun _ : Fin 1 => by norm_num,
      fun _ : Fin 1 => by norm_num, fun _ : Fin 1 => by norm_num⟩
  output := fun _ : Fin 1 => (1 : ℝ)
  output_nonneg := fun _ : Fin 1 => by norm_num
  commonOutput := fun (_ : Fin 1) (_ : Fin 1) => rfl

open PrimaryCRRA VoluntaryPrimaryMarket PrimaryCRRAFormation ForwardFormation in
/-- Formation admits every continuation value: at the floor price the buyer's
first-order score at one unit is positive whatever non-negative continuation is added to
output, so demand exceeds the one unit supplied. -/
theorem admits_799 (M : ℝ) : FormationAdmits plan799 economy799 M := by
  intro V _
  have hq : (0 : ℝ) < floorPrice plan799 := by norm_num [floorPrice, supply, plan799]
  have hv := vclip_nonneg M V 0
  have h := positive_score_below ((lift economy799 M V).buyers 0) (x := 1) hq ?_ ?_
  · simp only [PrimaryCRRAFormation.aggregate, Finset.univ_unique, Finset.sum_singleton]
    norm_num [supply, plan799]
    exact h.le
  · refine ⟨by norm_num, ?_⟩
    norm_num [current, lift, liftU, economy799, floorPrice, supply, plan799]
  · simp only [score, marginal, current, future, lift, liftU, economy799, floorPrice, supply,
      plan799, Finset.univ_unique, Finset.sum_singleton, Real.rpow_neg_one]
    set o := vclip M V 0
    have h1 : (1 : ℝ) / 2 ≤ 1 * (1 + o) * (1 + 1 * (1 + o))⁻¹ := by
      simp only [one_mul]
      rw [← div_eq_mul_inv, le_div_iff₀ (by linarith)]
      linarith
    norm_num at h1 ⊢
    linarith

theorem next799_cont : Continuous next799 := by
  unfold next799
  fun_prop

open ForwardFormation VoluntaryPrimaryMarket in
/-- Witness for the headline `later_forward`, applied by name: the funded path of
`witnessRules799` with the constant unit setup, zero dividend rule and every date
certified, started at `witnessState` in every state and for every holding, with
discount `0`, on `plan799` and `economy799`. Every hypothesis is discharged, including the
continuity of the date map (`gnext_799`) and formation admissibility (`admits_799`), and
a forward equilibrium exists. -/
theorem witness_799_headline :
    ∃ V q a, ForwardFormation.Forward plan799 economy799
      (witnessRules799.ρ * max 2 (Bbar witnessRules799 1 0 1 1) / supply plan799 / (1 - 0))
      (ForwardFormation.pv 0 (fun t (a : Fin 1 → ℝ) (s : Fin 1) =>
        witnessRules799.ρ * (GatedPath.gpath (FundedReturn.RStep
          (fun _ => (Finset.univ : Finset (Fin 1))) (fun _ _ _ => rsetup792) witnessRules799
          (fun _ _ _ => (0 : ℝ))) (fun _ a b => (fun (_ : Fin 1) (_ : Fin 1) => True) a b)
          ((fun (_ : Fin 1 → ℝ) (_ : Fin 1) => witnessState) a s)
          ((fun (_ : Fin 1) (_ : ℕ) => (0 : Fin 1)) s)
          ((fun (_ : Fin 1) (_ : ℕ) => (0 : Fin 1)) s) t).2 / supply plan799)) V q a :=
  later_forward (r := witnessRules799) (Av := fun _ => (Finset.univ : Finset (Fin 1)))
    (g := fun _ _ _ => (0 : ℝ)) (Pl := plan799) (E := economy799)
    (Ib := 1) (gb := 0) (Rb := 1) (Kb := 1) (B0 := 2) (β := 0)
    (fun _ => ⟨0, Finset.mem_univ _⟩) (fun _ _ _ => rsetup792) witnessRules799_ok
    le_rfl zero_le_one zero_le_one (by norm_num) le_rfl zero_lt_one
    (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
    (fun _ _ _ _ _ _ => by norm_num [witnessRules799, witnessRules792])
    (fun _ _ _ _ _ => by norm_num [rsetup792]) (fun _ _ _ _ => by norm_num [rsetup792])
    (fun _ _ => True)
    (fun a b => next799_cont.continuousOn.congr (fun p hp => gnext_799 p hp a b))
    (fun _ _ => witnessState) (fun _ => continuous_const) (fun _ _ => witnessState_fok)
    (fun _ _ => by norm_num [witnessState]) (fun _ _ => 0) (fun _ _ => 0) (admits_799 _)

#print axioms LaterClaims.witness_799
#print axioms LaterClaims.witnessRules799_ok
#print axioms LaterClaims.gnext_799
#print axioms LaterClaims.admits_799
#print axioms LaterClaims.next799_cont
#print axioms LaterClaims.witness_799_headline
#print axioms LaterClaims.negative_799_drop_hT
#print axioms LaterClaims.gpath_cont
#print axioms LaterClaims.fund_upper
#print axioms LaterClaims.div_le
#print axioms LaterClaims.fund_path_upper
#print axioms LaterClaims.later_forward

end LaterClaims

end
