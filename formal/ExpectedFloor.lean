import RecurrentFloor

/-! Stage 798: the expected reserve floor under random shocks, including i.i.d. shocks with joint failure.

**Status: PARTIAL.**

796 needs a productive executed date in every window of `k` dates. Under i.i.d. shocks with positive joint-failure
probability that fails almost surely (long failure runs occur). Here the floor is taken in expectation instead.

(i)   `exp_floor`: on any probability space, if every date keeps the share `c ∈ [0, 1)` of the balance and adds `d`
      on an event `G_t` of probability at least `p`, then `E[B_t] ≥ min(E[B₀], p d / (1 − c))` for every `t`.
      Only linearity of expectation is used: no independence, no stationarity.
(ii)  `path_step`: along every gated path of the funded cycle (788 with 792's primitives), each date's fund is at
      least `c B` plus `d = g₀ r̄ min(k₀, m/Q̄)` if the date is productive (`r₀(σ_t) ≥ r̄`) and certified, and at
      least `c B` otherwise (joint failure, or held).
(iii) `expected_floor`: with shock paths drawn from any probability law under which date `t` is productive and
      certified with probability at least `p`, the expected fund never falls below
      `min(E[B₀], p d / (1 − (1 − ρ)(1 − κ)))`. With `p > 0` this floor is positive and does not decay. This covers
      i.i.d. shocks, where `p` can be taken as the probability of a productive state when certification always
      succeeds.

Not claimed: a floor that holds path by path or with probability one (false under i.i.d. joint failure, see 796);
measurability and integrability of the fund along random paths are assumed, not derived from the gating rule. -/
noncomputable section
open scoped BigOperators
open Set Finset MeasureTheory
open scoped Classical

namespace ExpectedFloor
open OverlapUniqueness OverlapHeteroExistence IncomeMultiplier ReserveLoop ReserveMaster ReserveNetMaster
  FundedCycle FundedReturn DividendFloor RecurrentFloor

/-- (i) The expected floor for a randomly replenished balance. -/
theorem exp_floor {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {B : ℕ → Ω → ℝ} {G : ℕ → Set Ω} {c d p : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hd : 0 ≤ d)
    (hint : ∀ t, Integrable (B t) μ) (hG : ∀ t, MeasurableSet (G t))
    (hstep : ∀ t ω, c * B t ω + (G t).indicator (fun _ => d) ω ≤ B (t + 1) ω)
    (hp : ∀ t, p ≤ μ.real (G t)) (t : ℕ) :
    min (∫ ω, B 0 ω ∂μ) (p * d / (1 - c)) ≤ ∫ ω, B t ω ∂μ := by
  have hrec : ∀ n, c * ∫ ω, B n ω ∂μ + p * d ≤ ∫ ω, B (n + 1) ω ∂μ := by
    intro n
    have hi1 : Integrable (fun ω => c * B n ω) μ := (hint n).const_mul c
    have hi2 : Integrable (fun ω => (G n).indicator (fun _ => d) ω) μ := (integrable_const d).indicator (hG n)
    have hm : ∫ ω, (c * B n ω + (G n).indicator (fun _ => d) ω) ∂μ ≤ ∫ ω, B (n + 1) ω ∂μ :=
      integral_mono (hi1.add hi2) (hint (n + 1)) (fun ω => hstep n ω)
    rw [integral_add hi1 hi2, integral_const_mul, integral_indicator_const d (hG n), smul_eq_mul] at hm
    have := mul_le_mul_of_nonneg_right (hp n) hd
    linarith
  set L := min (∫ ω, B 0 ω ∂μ) (p * d / (1 - c))
  have hL : (1 - c) * L ≤ p * d := by
    have := min_le_right (∫ ω, B 0 ω ∂μ) (p * d / (1 - c))
    calc (1 - c) * L ≤ (1 - c) * (p * d / (1 - c)) := mul_le_mul_of_nonneg_left this (by linarith)
      _ = p * d := by field_simp
  induction t with
  | zero => exact min_le_left _ _
  | succ n ih =>
      have h1 := hrec n
      have h2 := mul_le_mul_of_nonneg_left ih hc0
      linarith

variable {Sx J Hh Ξ : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]
variable {r : Rules Sx J Hh Ξ} {Av : (J → ℝ) → Finset J} {g : FSt Hh J → Ξ → J → ℝ}

omit [Fintype J] in
/-- (ii) One date of a gated path: keep the share `c`, add `d` on productive certified dates. -/
theorem path_step [Nonempty Hh] (hAv : ∀ X, (Av X).Nonempty)
    (P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh) (hr : Ok r)
    {k0 Qb g0 rbar ι lam0 m : ℝ} {r0 : Sx → ℝ} (hk00 : 0 ≤ k0) (hQ : 0 < Qb) (hg0 : 0 ≤ g0)
    (hr0 : ∀ s, 0 ≤ r0 s) (hι : 0 ≤ ι) (hlam : 0 ≤ lam0)
    (hk : ∀ X ξ mv j, k0 ≤ (P X ξ mv).K j)
    (hQb : ∀ X ξ mv j, (P X ξ mv).c j + (P X ξ mv).K j / (P X ξ mv).θ j ≤ Qb)
    (hRf : ∀ X ξ mv s j, r0 s ≤ (P X ξ mv).R s j) (hgf : ∀ p ξ j, g0 ≤ g p ξ j)
    (hInc : ∀ p ξ s Wv V h, ι ≤ r.Inc p ξ s Wv V h) (hLam : ∀ p ξ s, lam0 ≤ r.Lam p ξ s)
    (hm0 : 0 ≤ m) (hm : m ≤ lam0 * ((1 - r.τ) * ι))
    (cert : FSt Hh J → Ξ → Sx → Prop) {p0 : FSt Hh J} (hp0 : FOk p0) (hS0 : ∀ h, m ≤ p0.1.1 h)
    (ξ : ℕ → Ξ) (σ : ℕ → Sx) (n : ℕ) :
    (1 - r.ρ) * (1 - r.κ) * (GatedPath.gpath (RStep Av P r g) cert p0 ξ σ n).2
      + (if rbar ≤ r0 (σ n) ∧ cert (GatedPath.gpath (RStep Av P r g) cert p0 ξ σ n) (ξ n) (σ n)
          then g0 * rbar * min k0 (m / Qb) else 0)
      ≤ (GatedPath.gpath (RStep Av P r g) cert p0 ξ σ (n + 1)).2 := by
  have hg : ∀ p ξ j, 0 ≤ g p ξ j := fun p ξ j => hg0.trans (hgf p ξ j)
  obtain ⟨hok, hst, -⟩ := GatedPath.gated_path (Step := RStep Av P r g) (cert := cert) (ξ := ξ) (σ := σ) FOk
    (fun p hp a b => rstep_exists hAv P hr hp a b) (fun p a b p' hp hs => rstep_pos hr hg hp hs)
    (fun p a b p1 p2 hp h1 h2 => rstep_unique hr hp h1 h2) hp0
  obtain ⟨hc0, hc1⟩ := c_bounds hr
  rcases hst n with ⟨-, hs⟩ | ⟨hnc, he⟩
  · obtain ⟨x, hx, hD0, hB⟩ := return_lower hr hg (hok n) hs
    split_ifs with hgood
    · set p := GatedPath.gpath (RStep Av P r g) cert p0 ξ σ n
      have hD := dividend_primitive (A := Av p.1.2.1) hx (P p.1.2.1 (ξ n) p.1.2.2).hθ hQ
        (hk p.1.2.1 (ξ n) p.1.2.2) (hQb p.1.2.1 (ξ n) p.1.2.2) hg0 (hr0 (σ n))
        (hgf p (ξ n)) (s := σ n) (fun j => hRf p.1.2.1 (ξ n) p.1.2.2 (σ n) j)
      have hS : ∀ h, m ≤ p.1.1 h := fun h =>
        savings_lower hAv P hr hg hι hlam hInc hLam hm cert hp0 hS0 ξ σ n h
      obtain ⟨h0⟩ := ‹Nonempty Hh›
      have hsum : m ≤ ∑ h, p.1.1 h :=
        (hS h0).trans (single_le_sum (fun h _ => hm0.trans (hS h)) (mem_univ h0))
      have hmin : min k0 (m / Qb) ≤ min k0 ((∑ h, p.1.1 h) / Qb) :=
        min_le_min_left _ (div_le_div_of_nonneg_right hsum hQ.le)
      have h3 : g0 * rbar * min k0 (m / Qb) ≤ g0 * r0 (σ n) * min k0 ((∑ h, p.1.1 h) / Qb) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hgood.1 hg0) hmin
          (le_min hk00 (div_nonneg hm0 hQ.le)) (mul_nonneg hg0 (hr0 (σ n)))
      linarith
    · linarith
  · rw [ite_eq_right (fun h => hnc h.2), he, add_zero]
    exact mul_le_of_le_one_left (hok n).2.le hc1

omit [Fintype J] in
/-- (iii) The expected fund floor under any shock law. -/
theorem expected_floor [Nonempty Hh] (hAv : ∀ X, (Av X).Nonempty)
    (P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) Hh) (hr : Ok r)
    {k0 Qb g0 rbar ι lam0 m p : ℝ} {r0 : Sx → ℝ} (hk00 : 0 ≤ k0) (hQ : 0 < Qb) (hg0 : 0 ≤ g0)
    (hrbar : 0 ≤ rbar) (hr0 : ∀ s, 0 ≤ r0 s) (hι : 0 ≤ ι) (hlam : 0 ≤ lam0)
    (hk : ∀ X ξ mv j, k0 ≤ (P X ξ mv).K j)
    (hQb : ∀ X ξ mv j, (P X ξ mv).c j + (P X ξ mv).K j / (P X ξ mv).θ j ≤ Qb)
    (hRf : ∀ X ξ mv s j, r0 s ≤ (P X ξ mv).R s j) (hgf : ∀ p ξ j, g0 ≤ g p ξ j)
    (hInc : ∀ p ξ s Wv V h, ι ≤ r.Inc p ξ s Wv V h) (hLam : ∀ p ξ s, lam0 ≤ r.Lam p ξ s)
    (hm0 : 0 ≤ m) (hm : m ≤ lam0 * ((1 - r.τ) * ι))
    (cert : FSt Hh J → Ξ → Sx → Prop) {p0 : FSt Hh J} (hp0 : FOk p0) (hS0 : ∀ h, m ≤ p0.1.1 h)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : Ω → ℕ → Ξ) (σ : Ω → ℕ → Sx)
    (hint : ∀ t, Integrable (fun ω => (GatedPath.gpath (RStep Av P r g) cert p0 (ξ ω) (σ ω) t).2) μ)
    (hG : ∀ t, MeasurableSet {ω | rbar ≤ r0 (σ ω t) ∧
      cert (GatedPath.gpath (RStep Av P r g) cert p0 (ξ ω) (σ ω) t) (ξ ω t) (σ ω t)})
    (hp : ∀ t, p ≤ μ.real {ω | rbar ≤ r0 (σ ω t) ∧
      cert (GatedPath.gpath (RStep Av P r g) cert p0 (ξ ω) (σ ω) t) (ξ ω t) (σ ω t)}) (t : ℕ) :
    min (∫ ω, (GatedPath.gpath (RStep Av P r g) cert p0 (ξ ω) (σ ω) 0).2 ∂μ)
        (p * (g0 * rbar * min k0 (m / Qb)) / (1 - (1 - r.ρ) * (1 - r.κ)))
      ≤ ∫ ω, (GatedPath.gpath (RStep Av P r g) cert p0 (ξ ω) (σ ω) t).2 ∂μ := by
  obtain ⟨hc0, hc1⟩ := c_bounds hr
  have hc1' : (1 - r.ρ) * (1 - r.κ) < 1 := by
    have h4 : 0 < 1 - r.κ := by linarith [hr.hκ1]
    have h2 : 1 - r.κ ≤ 1 := by linarith [hr.hκ0]
    nlinarith [hr.hρ0]
  have hd : 0 ≤ g0 * rbar * min k0 (m / Qb) :=
    mul_nonneg (mul_nonneg hg0 hrbar) (le_min hk00 (div_nonneg hm0 hQ.le))
  refine exp_floor μ hc0.le hc1' hd hint hG (fun n ω => ?_) hp t
  have := path_step (rbar := rbar) hAv P hr hk00 hQ hg0 hr0 hι hlam hk hQb hRf hgf hInc hLam hm0 hm cert hp0
    hS0 (ξ ω) (σ ω) n
  rw [Set.indicator_apply]
  simpa only [Set.mem_ofPred_eq] using this

/-! ### Concrete witness and NEGATIVE (backfill) -/

/-- Witness: headline component `exp_floor` (i) applied by name on the one-point
probability space `Unit` with Dirac measure. The balance is
`B t = 4 + 4 * (1 / 2) ^ t` (so `B 0 = 8`, `B 3 = 9 / 2`), each date keeps the
share `c = 1 / 2` and adds `d = 2` on the certain event `G t = univ`, whose
probability is `p = 1`; the expected floor is `min 8 4 = 4`. The gated-path
headline `expected_floor` (iii) is applied in `witness_798_headline`. -/
theorem witness_798 :
    min (∫ ω : Unit, (fun (t : ℕ) (_ : Unit) => (4 : ℝ) + 4 * (1 / 2 : ℝ) ^ t) 0 ω
        ∂(Measure.dirac ()))
        ((1 : ℝ) * 2 / (1 - 1 / 2))
      ≤ ∫ ω : Unit, (fun (t : ℕ) (_ : Unit) => (4 : ℝ) + 4 * (1 / 2 : ℝ) ^ t) 3 ω
          ∂(Measure.dirac ()) := by
  refine exp_floor (Ω := Unit)
    (B := fun (t : ℕ) (_ : Unit) => (4 : ℝ) + 4 * (1 / 2 : ℝ) ^ t)
    (G := fun _ : ℕ => Set.univ) (c := 1 / 2) (d := 2) (p := 1)
    (Measure.dirac ()) (by norm_num) (by norm_num) (by norm_num)
    (fun _ : ℕ => integrable_const _) (fun _ : ℕ => MeasurableSet.univ)
    (fun (t : ℕ) (ω : Unit) => ?_) (fun _ : ℕ => ?_) 3
  · have hstep_eq : (4 : ℝ) + 4 * (1 / 2 : ℝ) ^ (t + 1)
        = 1 / 2 * (4 + 4 * (1 / 2 : ℝ) ^ t) + 2 := by
      rw [pow_succ]
      ring
    show (1 / 2 : ℝ) * (4 + 4 * (1 / 2 : ℝ) ^ t)
        + Set.univ.indicator (fun _ : Unit => (2 : ℝ)) ω
      ≤ 4 + 4 * (1 / 2 : ℝ) ^ (t + 1)
    rw [Set.indicator_of_mem (Set.mem_univ ω)]
    show (1 / 2 : ℝ) * (4 + 4 * (1 / 2 : ℝ) ^ t) + 2 ≤ 4 + 4 * (1 / 2 : ℝ) ^ (t + 1)
    linarith [hstep_eq]
  · show (1 : ℝ) ≤ (Measure.dirac ()).real Set.univ
    have hreal : (Measure.dirac ()).real Set.univ = 1 := by
      rw [measureReal_def, measure_univ, ENNReal.toReal_one]
    exact le_of_eq hreal.symm

/-- NEGATIVE: same one-point probability space, share `c = 1 / 2`, addition
`d = 2`, certain event and `p = 1`, and the same initial balance `8`, but the
balance now decays as `B t = 8 * (1 / 2) ^ t`, dropping `exp_floor`'s named
hypothesis `hstep` (the replenishment step) and keeping the others. At `t = 3`
the expected balance is `1`, below the floor `min 8 4 = 4`. Stated over every
probability space, balance and event sequence. -/
theorem negative_798_drop_hstep :
    ¬ ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (B : ℕ → Ω → ℝ) (G : ℕ → Set Ω) (c d p : ℝ), 0 ≤ c → c < 1 → 0 ≤ d →
      (∀ t, Integrable (B t) μ) → (∀ t, MeasurableSet (G t)) →
      (∀ t, p ≤ μ.real (G t)) → ∀ t : ℕ,
      min (∫ ω, B 0 ω ∂μ) (p * d / (1 - c)) ≤ ∫ ω, B t ω ∂μ := by
  intro h
  have h1 := h Unit (Measure.dirac ()) (fun (t : ℕ) (_ : Unit) => (8 : ℝ) * (1 / 2 : ℝ) ^ t)
    (fun _ : ℕ => Set.univ) (1 / 2) 2 1 (by norm_num) (by norm_num) (by norm_num)
    (fun _ => integrable_const _) (fun _ => MeasurableSet.univ)
    (fun _ => by simp [measureReal_def]) 3
  have e0 : (∫ ω : Unit, (fun (t : ℕ) (_ : Unit) => (8 : ℝ) * (1 / 2 : ℝ) ^ t) 0 ω
      ∂(Measure.dirac ())) = 8 := by simp
  have e3 : (∫ ω : Unit, (fun (t : ℕ) (_ : Unit) => (8 : ℝ) * (1 / 2 : ℝ) ^ t) 3 ω
      ∂(Measure.dirac ())) = 1 := by
    show (∫ _ω : Unit, (8 : ℝ) * (1 / 2 : ℝ) ^ 3 ∂(Measure.dirac ())) = 1
    norm_num [integral_const]
  rw [e0, e3] at h1
  norm_num at h1

/-- Witness for the headline `expected_floor` (iii), applied by name on a concrete gated
path: one household, one issue, one state; rules with payout and claims shares `1 / 2`,
no contributions, full retention and unit net income; a constant setup with unit
capacity, unit return and zero cost; unit dividend rule; every date certified; the
one-point probability space. Every hypothesis is discharged, and the floor is
`min (fund at date 0) (4 / 3)` at date `3`. -/
theorem witness_798_headline :
    min (∫ _ω : Unit, (GatedPath.gpath
          (FundedReturn.RStep (fun _ => (Finset.univ : Finset (Fin 1))) (fun _ _ _ => rsetup792)
            witnessRules792 (fun _ _ _ => (1 : ℝ)))
          (fun _ _ _ => True) witnessState (fun _ : ℕ => (0 : Fin 1)) (fun _ : ℕ => (0 : Fin 1)) 0).2
          ∂(Measure.dirac ()))
        (1 * (1 * 1 * min 1 (1 / 1)) / (1 - (1 - witnessRules792.ρ) * (1 - witnessRules792.κ)))
      ≤ ∫ _ω : Unit, (GatedPath.gpath
          (FundedReturn.RStep (fun _ => (Finset.univ : Finset (Fin 1))) (fun _ _ _ => rsetup792)
            witnessRules792 (fun _ _ _ => (1 : ℝ)))
          (fun _ _ _ => True) witnessState (fun _ : ℕ => (0 : Fin 1)) (fun _ : ℕ => (0 : Fin 1)) 3).2
          ∂(Measure.dirac ()) := by
  have hp0 : FOk witnessState := witnessState_fok
  exact expected_floor (r := witnessRules792) (Av := fun _ => (Finset.univ : Finset (Fin 1)))
    (g := fun _ _ _ => (1 : ℝ)) (k0 := 1) (Qb := 1) (g0 := 1) (rbar := 1) (ι := 1) (lam0 := 1)
    (m := 1) (p := 1) (r0 := fun _ => 1)
    (fun _ => ⟨0, Finset.mem_univ _⟩) (fun _ _ _ => rsetup792) witnessRules792_ok
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ => by norm_num)
    (by norm_num) (by norm_num)
    (fun _ _ _ _ => by norm_num [rsetup792]) (fun _ _ _ _ => by norm_num [rsetup792])
    (fun _ _ _ _ _ => by norm_num [rsetup792]) (fun _ _ _ => le_rfl)
    (fun _ _ _ _ _ _ => by norm_num [witnessRules792])
    (fun _ _ _ => by norm_num [witnessRules792, witnessRules])
    (by norm_num) (by norm_num [witnessRules792, witnessRules])
    (fun _ _ _ => True) hp0 (fun _ => by norm_num [witnessState])
    (Measure.dirac ()) (fun _ _ => (0 : Fin 1)) (fun _ _ => (0 : Fin 1))
    (fun _ => Integrable.of_finite) (fun _ => (Set.toFinite _).measurableSet)
    (fun _ => by simp [measureReal_def]) 3

#print axioms ExpectedFloor.witness_798
#print axioms ExpectedFloor.witness_798_headline
#print axioms ExpectedFloor.negative_798_drop_hstep
#print axioms ExpectedFloor.exp_floor
#print axioms ExpectedFloor.path_step
#print axioms ExpectedFloor.expected_floor

end ExpectedFloor

end
