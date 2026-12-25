import MarkovCoeff
import SaverOptimalityAll

/-! Stage 741: the persistent-Markov value coefficient for `ρ ≠ 0` (733's open item), as far as it goes.

**Status: PARTIAL.**

733 proved two-sided geometric bounds on `B_n(e)` and the exact closed form when the certainty equivalent scales
constants by a state-free factor. For persistent Markov reaction no closed form is claimed. What 741 adds, reusing
264/265's `BellmanContraction.blackwell_fixed_point` (Blackwell's sufficient conditions, finite state space):
(i)   `Bm_iterate`: `B_n = Tⁿ 1` for the operator `T B e = 1 + M_e(B)`.
(ii)  `coeff_limit`: if `M` is monotone and satisfies Blackwell discounting `M_e(B + c) ≤ M_e(B) + ahi·c` (`c ≥ 0`)
      with `ahi < 1` (true for a power-mean certainty equivalent with exponent `≥ 1` scaled by `a(e) ≤ ahi`, by
      Minkowski; on paper), then there is a UNIQUE coefficient `B*` with `B*(e) = 1 + M_e(B*)` in every state,
      `B_n → B*`, and value iteration from any start converges to it.
(iii) `coeff_limit_bounds`: with 733's constant bounds, `1/(1 − alo) ≤ B*(e) ≤ 1/(1 − ahi)`.
So the infinite-horizon coefficient is the unique solution of a finite system of equations (one per environment
state), computable by iteration, squeezed between the two deterministic closed forms.
Still OPEN: a closed form for persistent reaction; the case where Blackwell discounting fails (power-mean exponent
below 1; a Thompson-metric contraction would be the route).
Status: compiled in the library build (see the stage note for the label). 
Update 2026-12-02: closed by later stages: Blackwell-failure case (743).
-/
noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace MarkovLimit
open MarkovCoeff

variable {E : Type*} [Fintype E]

def T (M : E → (E → ℝ) → ℝ) (B : E → ℝ) : E → ℝ := fun e => 1 + M e B

omit [Fintype E] in
/-- (i) The root coefficients are value iterates from the constant 1. -/
lemma Bm_iterate (M : E → (E → ℝ) → ℝ) (n : ℕ) : Bm M n = (T M)^[n] (fun _ => 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]; rfl

/-- (ii) Unique limit coefficient. -/
theorem coeff_limit {M : E → (E → ℝ) → ℝ} (hM : ∀ e (f g : E → ℝ), f ≤ g → M e f ≤ M e g)
    {ahi : ℝ} (h0 : 0 ≤ ahi) (h1 : ahi < 1)
    (hdisc : ∀ e (f : E → ℝ) (c : ℝ), 0 ≤ c → M e (fun y => f y + c) ≤ M e f + ahi * c) :
    ∃ Bs : E → ℝ, (∀ e, Bs e = 1 + M e Bs) ∧ (∀ W : E → ℝ, (∀ e, W e = 1 + M e W) → W = Bs) ∧
      Tendsto (fun n => Bm M n) atTop (𝓝 Bs) := by
  obtain ⟨V, hV, hU, hT⟩ := BellmanContraction.blackwell_fixed_point (X := E) (T M) ahi h0 h1
    (fun v w h x => by unfold T; linarith [hM x v w h])
    (fun v c hc x => by unfold T; linarith [hdisc x v c hc])
  refine ⟨V, fun e => (congrFun hV e).symm, fun W hW => hU W (funext fun e => (hW e).symm), ?_⟩
  simp only [Bm_iterate]
  exact hT _

omit [Fintype E] in
/-- (iii) The limit lies between the two deterministic closed forms. -/
theorem coeff_limit_bounds {M : E → (E → ℝ) → ℝ} (hM : ∀ e (f g : E → ℝ), f ≤ g → M e f ≤ M e g)
    {alo ahi : ℝ} (h0 : 0 ≤ alo) (hle : alo ≤ ahi) (h1 : ahi < 1)
    (hlo : ∀ e c, 0 ≤ c → alo * c ≤ M e (fun _ => c)) (hhi : ∀ e c, 0 ≤ c → M e (fun _ => c) ≤ ahi * c)
    {Bs : E → ℝ} (hlim : Tendsto (fun n => Bm M n) atTop (𝓝 Bs)) (e : E) :
    (1 - alo)⁻¹ ≤ Bs e ∧ Bs e ≤ (1 - ahi)⁻¹ := by
  have he : Tendsto (fun n => Bm M n e) atTop (𝓝 (Bs e)) := tendsto_pi_nhds.1 hlim e
  have gl : Tendsto (fun n => ∑ k ∈ range (n + 1), alo ^ k) atTop (𝓝 (1 - alo)⁻¹) :=
    (hasSum_geometric_of_lt_one h0 (hle.trans_lt h1)).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have gh : Tendsto (fun n => ∑ k ∈ range (n + 1), ahi ^ k) atTop (𝓝 (1 - ahi)⁻¹) :=
    (hasSum_geometric_of_lt_one (h0.trans hle) h1).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hb := fun n => Bm_bounds hM h0 hle hlo hhi n e
  exact ⟨le_of_tendsto_of_tendsto' gl he fun n => (hb n).1, le_of_tendsto_of_tendsto' he gh fun n => (hb n).2⟩

/-- Witness: two states (`Fin 2`) with certainty equivalent
`M e f = (1 / 2) * ((f 0 + f 1) / 2)`, monotone and satisfying Blackwell
discounting with `ahi = 1 / 2` (with equality). `coeff_limit` applied by
name gives a unique coefficient `Bs` solving `Bs e = 1 + M e Bs` in every
state, with `Bm M n → Bs`; the two equations have the same right-hand
side, so `Bs 0 = Bs 1` and `Bs 0 = 2`. -/
theorem coeff_limit_witness :
    ∃ Bs : Fin 2 → ℝ,
      (∀ e : Fin 2, Bs e = 1 + (1 / 2 : ℝ) * ((Bs 0 + Bs 1) / 2)) ∧
      (∀ W : Fin 2 → ℝ,
        (∀ e : Fin 2, W e = 1 + (1 / 2 : ℝ) * ((W 0 + W 1) / 2)) → W = Bs) ∧
      Tendsto (fun n : ℕ =>
        Bm (fun (_ : Fin 2) (f : Fin 2 → ℝ) => (1 / 2 : ℝ) * ((f 0 + f 1) / 2)) n)
        atTop (𝓝 Bs) ∧
      Bs 0 = 2 := by
  have hM : ∀ (e : Fin 2) (f g : Fin 2 → ℝ), f ≤ g →
      (1 / 2 : ℝ) * ((f 0 + f 1) / 2) ≤ (1 / 2 : ℝ) * ((g 0 + g 1) / 2) := by
    intro _e f g hfg
    have h0 : f 0 ≤ g 0 := hfg 0
    have h1 : f 1 ≤ g 1 := hfg 1
    linarith
  obtain ⟨Bs, hfix, huniq, hlim⟩ := coeff_limit (E := Fin 2)
    (M := fun (_ : Fin 2) (f : Fin 2 → ℝ) => (1 / 2 : ℝ) * ((f 0 + f 1) / 2))
    hM (ahi := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (fun (_e : Fin 2) (f : Fin 2 → ℝ) (c : ℝ) (_hc : 0 ≤ c) => by
      show (1 / 2 : ℝ) * (((f 0 + c) + (f 1 + c)) / 2) ≤
        (1 / 2 : ℝ) * ((f 0 + f 1) / 2) + (1 / 2 : ℝ) * c
      linarith)
  refine ⟨Bs, hfix, huniq, hlim, ?_⟩
  have h0 := hfix 0
  have h1 := hfix 1
  linarith

/-- NEGATIVE: dropping the named hypothesis `h1 : ahi < 1` in
`coeff_limit` (here `ahi = 1`), in the same two-state model with the
undiscounted certainty equivalent `M e f = (f 0 + f 1) / 2`, which is
still monotone and still satisfies Blackwell discounting with
`ahi = 1` (with equality), and `0 ≤ ahi` is retained. No coefficient
solves `Bs e = 1 + M e Bs` in every state: the two equations give
`Bs 0 = Bs 1`, hence `Bs 0 = 1 + Bs 0`. -/
theorem coeff_limit_without_discount_NEGATIVE :
    (∀ (_e : Fin 2) (f g : Fin 2 → ℝ), f ≤ g → (f 0 + f 1) / 2 ≤ (g 0 + g 1) / 2) ∧
    (∀ (_e : Fin 2) (f : Fin 2 → ℝ) (c : ℝ), 0 ≤ c →
      ((f 0 + c) + (f 1 + c)) / 2 ≤ (f 0 + f 1) / 2 + (1 : ℝ) * c) ∧
    ¬ ∃ Bs : Fin 2 → ℝ, ∀ e : Fin 2, Bs e = 1 + (Bs 0 + Bs 1) / 2 := by
  refine ⟨fun (_e : Fin 2) (f g : Fin 2 → ℝ) (hfg : f ≤ g) => by
      have h0 : f 0 ≤ g 0 := hfg 0
      have h1 : f 1 ≤ g 1 := hfg 1
      linarith,
    fun (_e : Fin 2) (f : Fin 2 → ℝ) (c : ℝ) (_hc : 0 ≤ c) => by linarith,
    ?_⟩
  rintro ⟨Bs, hfix⟩
  have h0 := hfix 0
  have h1 := hfix 1
  linarith

end MarkovLimit

end

#print axioms MarkovLimit.coeff_limit
#print axioms MarkovLimit.coeff_limit_bounds
#print axioms MarkovLimit.coeff_limit_witness
#print axioms MarkovLimit.coeff_limit_without_discount_NEGATIVE
