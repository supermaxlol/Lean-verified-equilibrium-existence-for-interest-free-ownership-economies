import KellyClosed
import EqFloors
import EquilibriumContinuity

/-! Stage 729: continuity of unique period equilibria from primitives (B3 wiring: 722 + 724 + 651).

Parameters `τ ∈ T` move beliefs, payoffs and savings continuously. Under 724's uniform bounds (positive floors on
savings, beliefs and the covering payoff `r0`; ceilings on payoffs, total savings and costs; floors on slopes and
capacities), if every `τ` has exactly one period equilibrium `f τ`, then `f` is continuous.
Proof: 724 puts every equilibrium above the floor `ε` and inside a compact box; 722 makes the floored equilibrium
graph closed; 651 `cont_of_unique` does the rest. No continuity or compactness hypothesis on equilibria is left.
Status: PARTIAL. Integrated and compiled in the library. -/
noncomputable section
open scoped BigOperators
open Set

namespace EqContinuity
open OverlapUniqueness OverlapHeteroExistence KellyClosed EqFloors EquilibriumContinuity

variable {Sx J Hh T : Type*} [Fintype Sx] [Fintype J] [Fintype Hh] [Nonempty J] [Nonempty Hh]
  [TopologicalSpace T]

theorem eq_continuous {θ K c : J → ℝ} {πf : T → Hh → Sx → ℝ} {Rf : T → Sx → J → ℝ} {Sf : T → Hh → ℝ}
    (hπc : Continuous πf) (hRc : Continuous Rf) (hSc : Continuous Sf)
    {Rb Smin πmin r0 Sb cm θ0 K0 : ℝ} (hRb : 0 < Rb) (hR0 : ∀ τ s j, 0 ≤ Rf τ s j)
    (hR : ∀ τ s j, Rf τ s j ≤ Rb) (hSm : 0 < Smin) (hS : ∀ τ h, Smin ≤ Sf τ h)
    (hSb : ∀ τ, ∑ h, Sf τ h ≤ Sb) (hπm : 0 < πmin) (hπ : ∀ τ h s, πmin ≤ πf τ h s) (hr0 : 0 < r0)
    (hpay : ∀ τ j, ∃ s, r0 ≤ Rf τ s j) (hcov : ∀ τ s, ∃ j, r0 ≤ Rf τ s j)
    (hθ0 : 0 < θ0) (hθ : ∀ j, θ0 ≤ θ j) (hK0 : 0 < K0) (hK : ∀ j, K0 ≤ K j) (hc : ∀ j, c j ≤ cm)
    {f : T → (J → ℝ) × (Hh → J → ℝ)}
    (hU : ∀ τ x, SelEq θ K c (πf τ) (Rf τ) (Sf τ) x.1 x.2 ↔ x = f τ) : Continuous f := by
  set Qm := max (max (2 * cm) 1) (max (2 * Sb / θ0) (Sb / K0)) with hQm
  have hQ : 0 < Qm := lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_left _ _))
  have hKs : 0 < ∑ k, K k :=
    Finset.sum_pos (fun k _ => hK0.trans_le (hK k)) Finset.univ_nonempty
  set ε := min (Smin * (πmin * r0 / (Rb * ∑ k, K k))) (Smin * πmin * r0 / Qm) with hε
  have hεp : 0 < ε := lt_min (by positivity) (by positivity)
  have hfl : ∀ τ (x : (J → ℝ) × (Hh → J → ℝ)), SelEq θ K c (πf τ) (Rf τ) (Sf τ) x.1 x.2 →
      (∀ j, ε ≤ x.1 j) ∧ ∀ h s, ε ≤ W (Rf τ) (x.2 h) s := fun τ x e =>
    ⟨fun j => (min_le_left _ _).trans (price_floor e hRb.le (hR0 τ) (hR τ) hSm.le (hS τ) hπm.le
        (hπ τ) hr0.le (hpay τ) (Classical.arbitrary Hh) j),
      fun h s => (min_le_right _ _).trans (wealth_floor e hQ
        (fun j => price_ceiling e (hSb τ) hθ0 hθ hK0 hK hc j) (hR0 τ) hSm.le (hS τ) hπm.le (hπ τ)
        hr0.le (hcov τ) h s)⟩
  let Eq : T → (J → ℝ) × (Hh → J → ℝ) → Prop := fun τ x =>
    SelEq θ K c (πf τ) (Rf τ) (Sf τ) x.1 x.2 ∧ (∀ j, ε ≤ x.1 j) ∧ ∀ h s, ε ≤ W (Rf τ) (x.2 h) s
  have hE : IsClosed {p : T × (J → ℝ) × (Hh → J → ℝ) | Eq p.1 p.2} :=
    seleq_closed hεp hπc hRc hSc
  have hU' : ∀ τ x, Eq τ x ↔ x = f τ := fun τ x =>
    ⟨fun h => (hU τ x).1 h.1, fun h => ⟨(hU τ x).2 h, hfl τ x ((hU τ x).2 h)⟩⟩
  let box : Set ((J → ℝ) × (Hh → J → ℝ)) :=
    (univ.pi fun _ => Icc 0 Qm) ×ˢ (univ.pi fun _ => univ.pi fun j => Icc 0 (K j))
  have hbox : IsCompact box :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc)
  have hfK : ∀ τ, f τ ∈ box := fun τ => by
    have e := (hU τ (f τ)).2 rfl
    refine ⟨fun j _ => ⟨(e.price_pos j).le, price_ceiling e (hSb τ) hθ0 hθ hK0 hK hc j⟩,
      fun h _ j _ => ⟨(e.kelly h).nonneg j, holding_le e h j⟩⟩
  exact cont_of_unique hE hU' hbox hfK

/-- Witness: one state, one project and one household (`Fin 1`), parameter
`τ : ℝ`, all primitives constant in `τ` and equal to `1` except costs
`c = 0` (slopes, capacities, beliefs, payoffs, savings all `1`; bounds
`Rb = Smin = πmin = r0 = Sb = θ0 = K0 = 1`, `cm = 0`). The all-ones pair
is the unique period equilibrium: budget `q * u = 1` and clearing
`u = min q 1` force `q = u = 1`. Hence hypothesis `hU` of `eq_continuous`
holds for the constant selection, and `eq_continuous` applied by name
gives its continuity. -/
theorem eq_continuous_witness :
    Continuous (fun _ : ℝ => ((fun _ : Fin 1 => (1 : ℝ)),
      (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)))) := by
  have e : SelEq (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))
      (fun _ : Fin 1 => (0 : ℝ))
      (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ))
      (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ))
      (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))
      (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)) :=
    ⟨fun _ => one_pos,
      fun _ => ⟨fun _ => zero_le_one, by simp,
        fun _ => by
          unfold W
          simp only [Fin.sum_univ_one]
          dsimp only
          norm_num,
        fun _ => by
          unfold resv W
          simp only [Fin.sum_univ_one]
          dsimp only
          norm_num,
        fun _ _ => by
          unfold resv W
          simp only [Fin.sum_univ_one]
          dsimp only
          norm_num⟩,
      fun _ => by
        simp only [Fin.sum_univ_one, supplyC]
        dsimp only
        norm_num⟩
  have hU : ∀ (τ : ℝ) (x : (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ)),
      SelEq (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))
          (fun _ : Fin 1 => (0 : ℝ))
          (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ))
          (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ))
          (fun _ : Fin 1 => (1 : ℝ)) x.1 x.2 ↔
        x = ((fun _ : Fin 1 => (1 : ℝ)),
          (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ))) := by
    intro τ x
    constructor
    · intro h
      have hq : 0 < x.1 0 := h.price_pos 0
      have hbudget : x.1 0 * x.2 0 0 = 1 := by
        have hb := (h.kelly 0).budget
        simpa only [Fin.sum_univ_one] using hb
      have hclear : x.2 0 0 = min (x.1 0) 1 := by
        have hc := h.clears 0
        simp only [Fin.sum_univ_one, supplyC] at hc
        rw [hc, sub_zero, max_eq_left hq.le, one_mul]
      have huq : x.2 0 0 = 1 ∧ x.1 0 = 1 := by
        by_cases hq1 : x.1 0 ≤ 1
        · rw [min_eq_left hq1] at hclear
          rw [hclear] at hbudget
          have hfactor : (1 - x.1 0) * (1 + x.1 0) = 0 := by
            linear_combination -hbudget
          rcases mul_eq_zero.1 hfactor with h1 | h1
          · have hqeq : x.1 0 = 1 := by linarith
            exact ⟨by rw [hclear, hqeq], hqeq⟩
          · linarith
        · push_neg at hq1
          rw [min_eq_right hq1.le] at hclear
          rw [hclear, mul_one] at hbudget
          linarith
      obtain ⟨hu, hqeq⟩ := huq
      apply Prod.ext
      · funext j
        obtain rfl : j = 0 := Subsingleton.elim j 0
        exact hqeq
      · funext h j
        obtain rfl : h = 0 := Subsingleton.elim h 0
        obtain rfl : j = 0 := Subsingleton.elim j 0
        exact hu
    · intro hx
      rw [hx]
      exact e
  exact eq_continuous (Sx := Fin 1) (J := Fin 1) (Hh := Fin 1) (T := ℝ)
    (θ := fun _ : Fin 1 => (1 : ℝ)) (K := fun _ : Fin 1 => (1 : ℝ))
    (c := fun _ : Fin 1 => (0 : ℝ))
    (πf := fun (_ : ℝ) (_ : Fin 1) (_ : Fin 1) => (1 : ℝ))
    (Rf := fun (_ : ℝ) (_ : Fin 1) (_ : Fin 1) => (1 : ℝ))
    (Sf := fun (_ : ℝ) (_ : Fin 1) => (1 : ℝ))
    continuous_const continuous_const continuous_const
    (Rb := (1 : ℝ)) (Smin := (1 : ℝ)) (πmin := (1 : ℝ)) (r0 := (1 : ℝ))
    (Sb := (1 : ℝ)) (cm := (0 : ℝ)) (θ0 := (1 : ℝ)) (K0 := (1 : ℝ))
    one_pos (fun _ _ _ => zero_le_one) (fun _ _ _ => le_rfl) one_pos
    (fun _ _ => le_rfl) (fun _ => by simp) one_pos (fun _ _ _ => le_rfl)
    one_pos (fun _ _ => ⟨0, le_rfl⟩) (fun _ _ => ⟨0, le_rfl⟩) one_pos
    (fun _ => le_rfl) one_pos (fun _ => le_rfl) (fun _ => le_rfl)
    (f := fun _ : ℝ => ((fun _ : Fin 1 => (1 : ℝ)),
      (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)))) hU

/-- NEGATIVE: dropping the named hypothesis `hU` (the selection is the
unique period equilibrium at every parameter) in `eq_continuous`, in the
same all-ones constant-primitive model, but with the selection jumping
from the equilibrium price `1` for `τ < 0` to price `2` for `τ ≥ 0`.
All continuity and bound hypotheses on primitives are retained; `hU`
fails at `τ = 0` (the all-ones equilibrium is not the selected pair) and
the selected pair is discontinuous at `0`, so the conclusion of
`eq_continuous` fails without `hU`. -/
theorem eq_continuous_without_unique_NEGATIVE :
    (¬ ∀ (τ : ℝ) (x : (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ)),
      SelEq (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))
          (fun _ : Fin 1 => (0 : ℝ))
          (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ))
          (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ))
          (fun _ : Fin 1 => (1 : ℝ)) x.1 x.2 ↔
        x = (if τ < 0 then ((fun _ : Fin 1 => (1 : ℝ)),
            (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)))
          else ((fun _ : Fin 1 => (2 : ℝ)),
            (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ))))) ∧
      ¬ Continuous (fun τ : ℝ => if τ < 0
        then ((fun _ : Fin 1 => (1 : ℝ)),
          (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)))
        else ((fun _ : Fin 1 => (2 : ℝ)),
          (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)))) := by
  have e : SelEq (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))
      (fun _ : Fin 1 => (0 : ℝ))
      (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ))
      (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ))
      (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))
      (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)) :=
    ⟨fun _ => one_pos,
      fun _ => ⟨fun _ => zero_le_one, by simp,
        fun _ => by
          unfold W
          simp only [Fin.sum_univ_one]
          dsimp only
          norm_num,
        fun _ => by
          unfold resv W
          simp only [Fin.sum_univ_one]
          dsimp only
          norm_num,
        fun _ _ => by
          unfold resv W
          simp only [Fin.sum_univ_one]
          dsimp only
          norm_num⟩,
      fun _ => by
        simp only [Fin.sum_univ_one, supplyC]
        dsimp only
        norm_num⟩
  refine ⟨?_, ?_⟩
  · intro hU
    have h := (hU 0 ((fun _ : Fin 1 => (1 : ℝ)),
      (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)))).1 e
    rw [if_neg (by norm_num : ¬ (0 : ℝ) < 0)] at h
    have h1 := congrFun (congrArg Prod.fst h) 0
    dsimp only at h1
    norm_num at h1
  · intro hcont
    have hc : Continuous (fun τ : ℝ =>
        ((if τ < 0 then ((fun _ : Fin 1 => (1 : ℝ)),
            (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)))
          else ((fun _ : Fin 1 => (2 : ℝ)),
            (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ))))).1 0) :=
      (continuous_apply 0).comp (continuous_fst.comp hcont)
    have hca := hc.continuousAt (x := (0 : ℝ))
    rw [Metric.continuousAt_iff] at hca
    obtain ⟨δ, hδ, hδ'⟩ := hca (1 / 2) (by norm_num)
    have hlt : dist (-δ / 2) (0 : ℝ) < δ := by
      rw [dist_zero_right, Real.norm_eq_abs, abs_neg,
        abs_of_pos (by linarith : (0 : ℝ) < δ / 2)]
      linarith
    have hdist := hδ' hlt
    rw [if_pos (by linarith : -δ / 2 < 0),
      if_neg (by norm_num : ¬ (0 : ℝ) < 0)] at hdist
    dsimp only at hdist
    simp only [Real.dist_eq] at hdist
    norm_num at hdist

end EqContinuity

end

#print axioms EqContinuity.eq_continuous
#print axioms EqContinuity.eq_continuous_witness
#print axioms EqContinuity.eq_continuous_without_unique_NEGATIVE
