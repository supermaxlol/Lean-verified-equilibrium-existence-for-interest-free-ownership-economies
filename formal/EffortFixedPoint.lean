import FixedPointTheorems.brouwer
import EquilibriumContinuity

/-! Stage 704: the within-period effort fixed point (681's open item).

In 681 contract values `m_j` are a state variable updated from realised payoffs: managers learn across dates. The
open question was a within-period CONSISTENT value: contract values `m` set effort, effort and the date's
equilibrium set what a unit is worth, `V(m, x(m))`, and consistency asks `m = V(m, x(m))`, where `x(m)` is the
date's equilibrium outcome (prices, holdings, state wealth) when contracts are written at `m`.

(i)   `effort_fixed`: if a continuous valuation `Φ` maps a box `[lo, hi]` of contract values into itself, a
      consistent `m` exists (Brouwer, via the accepted `FixedPointTheorems.brouwer`).
(ii)  `effort_equilibrium`: the continuity input follows from the equilibrium itself. If the date's equilibrium
      outcome is unique for each `m` (`hU`), the equilibrium set is closed (`hE`), and outcomes lie in a compact set
      (`hK`), then `m ↦ x(m)` is continuous (651's `cont_of_unique`); with a continuous valuation rule `V`, a
      consistent `m` exists in the box.
(iii) `effort_unique`: if the valuation reacts to contract values by less than one for one
      (`‖Φ m − Φ m'‖ ≤ L ‖m − m'‖`, `L < 1`), the consistent `m` is unique, and the master loop (703) can be run with
      the within-period value instead of the learned one, with no selection.

The box: `lo > 0` keeps effort positive; `hi` is any bound on unit payoffs at the effort `hi` induces. On paper for
507 setups: valuation = expected unit payoff at the induced effort, bounded by the technology's payoff range, and
unique outcomes come from 490/522 uniqueness (`sel_unique` with `hinj`); closedness from the finitely many
continuous equalities and weak inequalities of `SelEq` where state wealth is positive (as in 651).
Not claimed: the instance check for every 507 setup in Lean (done on paper, as for 651); uniqueness without the
contraction condition (multiple self-fulfilling effort levels are possible, as with 697's vote profiles).
Status: PARTIAL. Integrated and compiled in the library. -/
noncomputable section
open Set

namespace EffortFixedPoint
open EquilibriumContinuity

variable {J : Type*} [Fintype J]

/-- (i) A consistent contract value exists. -/
theorem effort_fixed {lo hi : J → ℝ} (hlh : lo ≤ hi) {Φ : (J → ℝ) → (J → ℝ)}
    (hc : ContinuousOn Φ (Icc lo hi)) (hmap : ∀ m ∈ Icc lo hi, Φ m ∈ Icc lo hi) :
    ∃ m ∈ Icc lo hi, Φ m = m := by
  let f : C(Icc lo hi, Icc lo hi) :=
    ⟨fun x => ⟨Φ x.1, hmap x.1 x.2⟩,
      (hc.comp_continuous continuous_subtype_val (fun x => x.2)).subtype_mk _⟩
  obtain ⟨x, hx⟩ := brouwer_fixed_point (Icc lo hi) (convex_Icc lo hi) isCompact_Icc
    ⟨lo, left_mem_Icc.2 hlh⟩ f
  exact ⟨x.1, x.2, congrArg Subtype.val hx⟩

/-- (ii) Unique equilibria with closed graph and compact range give the continuity, hence a consistent value. -/
theorem effort_equilibrium {X : Type*} [TopologicalSpace X] {Eq : (J → ℝ) → X → Prop}
    (hE : IsClosed {p : (J → ℝ) × X | Eq p.1 p.2}) {x : (J → ℝ) → X} (hU : ∀ m y, Eq m y ↔ y = x m)
    {K : Set X} (hK : IsCompact K) (hxK : ∀ m, x m ∈ K) {V : (J → ℝ) × X → (J → ℝ)} (hV : Continuous V)
    {lo hi : J → ℝ} (hlh : lo ≤ hi) (hmap : ∀ m ∈ Icc lo hi, V (m, x m) ∈ Icc lo hi) :
    ∃ m ∈ Icc lo hi, V (m, x m) = m := by
  have hx : Continuous x := cont_of_unique hE hU hK hxK
  exact effort_fixed hlh (hV.comp (continuous_id.prodMk hx)).continuousOn hmap

/-- (iii) Under a contraction the consistent value is unique. -/
theorem effort_unique {Φ : (J → ℝ) → (J → ℝ)} {L : ℝ} (_hL0 : 0 ≤ L) (hL : L < 1)
    (hlip : ∀ m m', ‖Φ m - Φ m'‖ ≤ L * ‖m - m'‖) {m m' : J → ℝ} (hm : Φ m = m) (hm' : Φ m' = m') :
    m = m' := by
  have h := hlip m m'
  rw [hm, hm'] at h
  have h0 : ‖m - m'‖ = 0 := by
    have := norm_nonneg (m - m')
    nlinarith
  exact sub_eq_zero.1 (norm_eq_zero.1 h0)

/-! ## Concrete witness and NEGATIVE for `effort_fixed`

One project (`Fin 1`), box `lo = 0`, `hi = 1`, valuation of the
form `Φ m j = m j / 2 + a`. The witness takes `a = 1 / 2`, which
maps the box into itself (`hlh`, `hc` and `hmap` all hold), and
applies `effort_fixed` by name. The NEGATIVE keeps the same box
and form with `a = 2`, retains `hlh` and `hc`, but drops the
named hypothesis `hmap : ∀ m ∈ Icc lo hi, Φ m ∈ Icc lo hi`; a
fixed point would satisfy `m 0 / 2 + 2 = m 0`, i.e. `m 0 = 4`,
outside the box, so no consistent value in the box exists. -/

/-- Non-vacuity witness: `effort_fixed` applied by name to
`Φ m j = m j / 2 + 1 / 2` on the unit box. -/
theorem effort_fixed_witness :
    (fun _ : Fin 1 => (0 : ℝ)) ≤ (fun _ : Fin 1 => (1 : ℝ)) ∧
    ContinuousOn (fun (m : Fin 1 → ℝ) (j : Fin 1) => m j / 2 + 1 / 2)
      (Icc (fun _ : Fin 1 => (0 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))) ∧
    (∀ m ∈ Icc (fun _ : Fin 1 => (0 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)),
      (fun (m : Fin 1 → ℝ) (j : Fin 1) => m j / 2 + 1 / 2) m ∈
        Icc (fun _ : Fin 1 => (0 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))) ∧
    ∃ m ∈ Icc (fun _ : Fin 1 => (0 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)),
      (fun (m : Fin 1 → ℝ) (j : Fin 1) => m j / 2 + 1 / 2) m = m := by
  have hlh : (fun _ : Fin 1 => (0 : ℝ)) ≤ (fun _ : Fin 1 => (1 : ℝ)) :=
    Pi.le_def.2 fun _ => zero_le_one
  have hc : ContinuousOn (fun (m : Fin 1 → ℝ) (j : Fin 1) => m j / 2 + 1 / 2)
      (Icc (fun _ : Fin 1 => (0 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))) :=
    (continuous_pi fun j =>
      ((continuous_apply j).div_const 2).add continuous_const).continuousOn
  have hmap : ∀ m ∈ Icc (fun _ : Fin 1 => (0 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)),
      (fun (m : Fin 1 → ℝ) (j : Fin 1) => m j / 2 + 1 / 2) m ∈
        Icc (fun _ : Fin 1 => (0 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) := by
    intro m hm
    refine ⟨Pi.le_def.2 fun j => ?_, Pi.le_def.2 fun j => ?_⟩
    · have h0 : (0 : ℝ) ≤ m j := Pi.le_def.1 hm.1 j
      show (0 : ℝ) ≤ m j / 2 + 1 / 2
      linarith
    · have h1 : m j ≤ (1 : ℝ) := Pi.le_def.1 hm.2 j
      show m j / 2 + 1 / 2 ≤ (1 : ℝ)
      linarith
  exact ⟨hlh, hc, hmap,
    effort_fixed (lo := fun _ : Fin 1 => (0 : ℝ))
      (hi := fun _ : Fin 1 => (1 : ℝ))
      (Φ := fun (m : Fin 1 → ℝ) (j : Fin 1) => m j / 2 + 1 / 2) hlh hc hmap⟩

/-- NEGATIVE: the same box and valuation form with `a = 2`.
`hlh` and `hc` are retained, the named hypothesis `hmap` is
dropped, and the conclusion fails: a fixed point in the box
would need `m 0 = 4`. -/
theorem effort_fixed_hmap_drop_NEGATIVE :
    (fun _ : Fin 1 => (0 : ℝ)) ≤ (fun _ : Fin 1 => (1 : ℝ)) ∧
    ContinuousOn (fun (m : Fin 1 → ℝ) (j : Fin 1) => m j / 2 + 2)
      (Icc (fun _ : Fin 1 => (0 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))) ∧
    ¬ (∀ m ∈ Icc (fun _ : Fin 1 => (0 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)),
      (fun (m : Fin 1 → ℝ) (j : Fin 1) => m j / 2 + 2) m ∈
        Icc (fun _ : Fin 1 => (0 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))) ∧
    ¬ ∃ m ∈ Icc (fun _ : Fin 1 => (0 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)),
      (fun (m : Fin 1 → ℝ) (j : Fin 1) => m j / 2 + 2) m = m := by
  refine ⟨Pi.le_def.2 fun _ => zero_le_one,
    (continuous_pi fun j =>
      ((continuous_apply j).div_const 2).add continuous_const).continuousOn,
    fun hmap => ?_, fun hfix => ?_⟩
  · have hm0 : (fun _ : Fin 1 => (0 : ℝ)) ∈
        Icc (fun _ : Fin 1 => (0 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) :=
      ⟨Pi.le_def.2 fun _ => le_rfl, Pi.le_def.2 fun _ => zero_le_one⟩
    have h2 : (0 : ℝ) / 2 + 2 ≤ (1 : ℝ) := Pi.le_def.1 (hmap _ hm0).2 0
    norm_num at h2
  · obtain ⟨m, hm, hfm⟩ := hfix
    have h0 : m 0 / 2 + 2 = m 0 := congrFun hfm 0
    have h1 : m 0 ≤ (1 : ℝ) := Pi.le_def.1 hm.2 0
    linarith

end EffortFixedPoint

end

#print axioms EffortFixedPoint.effort_fixed
#print axioms EffortFixedPoint.effort_equilibrium
#print axioms EffortFixedPoint.effort_unique
#print axioms EffortFixedPoint.effort_fixed_witness
#print axioms EffortFixedPoint.effort_fixed_hmap_drop_NEGATIVE
