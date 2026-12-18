/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ViabilityKernelTVC1796
import ViabilityTVCStrong1806

/-!
# Duplicate identification: viability / kernel

Status: PARTIAL (identification/separation bridge only; no
stage, no label upgrade, residual counts unchanged 0 / 2 / 10).

Registry Entry 4 (five viability notions, `VIA-1`..`VIA-5`).
Two same-name `Kernel` definitions exist in the dated economy:
`ViabilityKernelTVC1796.Kernel` (Stage 1796: forward orbit of
`stepPair` stays in the *strict* set `K > 0`, `x i > 0`,
`∑ x = 1`, on `ℝ × (I → ℝ)`) and
`ViabilityTVCStrong1806.Kernel` (Stage 1806: constructive path
stays *weakly* viable, `K ≥ 0`, `Kc ≥ 0`, `x i ≥ 0`, `∑ x = 1`,
on the duplicated `State I`). Verdict: **different objects,
same name** — different state type, different dynamics
(`stepPair` vs date-dependent `successor`), strict vs weak
viability, and 1806 has a compute-capital coordinate 1796
lacks. They must not be identified; the honest bridge is
(i) 1806's kernel *is* an orbit kernel of the same shape as
1796's once primitives are time-homogeneous (proved below,
composing 1806's `path_eq_iterate`), and (ii) strict viability
implies weak viability under the natural projection, while the
converse fails at the boundary (NEGATIVE). `VIA-1` (OWRV
kernel), `VIA-3` (Full Formula `V∞`), the WholeDomain
greatest-fixed-point kernel (36 direct / 48 transitive
importers) and the `KernelViableForever` and `ViableForever` definitions are
inventoried in `DUPLICATE_INVENTORY_AND_DEPRECATION.md`; none
is identified with these two here, and no such identification
is claimed.

Four tests: (1) witness applies strict⇒weak at stated numbers;
(2) NEGATIVE: weak viability at `K = 0` does not give strict
viability — dropping strictness is exactly the difference
between the two definitions; (3) composition:
`kernel1806_eq_orbit` reuses `ViabilityTVCStrong1806.path_eq_iterate`,
`kernel_subset` reuses both modules' `kernel_subset_viable`;
(4) hollow test: the orbit characterisation equates 1806's
path-kernel with an iterate-kernel (1796's shape) — neither
side is a supplied field.

Not claimed: identification of `stepPair` dynamics with the
1806 successor (that is the same-path identification problem,
OPEN), TVC/boundedness equivalence (1806 NEGATIVE pair stands),
or any OWRV/Full-Formula kernel identification.
-/

namespace ConnectDuplicates.Viability

variable {I J κ : Type*} [Fintype I] [Fintype J] [Fintype κ]
  [Nonempty I]

omit [Fintype J] [Fintype κ] [Nonempty I] in
/-- **Identification of shape (1806 kernel = orbit kernel).**
Under time-homogeneous primitives, Stage 1806's path-kernel is
exactly the orbit kernel of the date-0 successor over weak
viability — the same construction as Stage 1796's `Kernel`,
applied to different dynamics and a different viable set.
Composes `ViabilityTVCStrong1806.path_eq_iterate`. -/
theorem kernel1806_eq_orbit
    {par : ViabilityTVCStrong1806.Prim I J}
    (hh : ViabilityTVCStrong1806.TimeHomogeneous par)
    (z0 : ViabilityTVCStrong1806.State I) :
    z0 ∈ ViabilityTVCStrong1806.Kernel par ↔
      ∀ t, ViabilityTVCStrong1806.Viable
        ((ViabilityTVCStrong1806.successor par 0)^[t] z0) := by
  constructor
  · intro hz t
    rw [← ViabilityTVCStrong1806.path_eq_iterate hh z0 t]
    exact hz t
  · intro hz t
    rw [ViabilityTVCStrong1806.path_eq_iterate hh z0 t]
    exact hz t

omit [Fintype J] [Fintype κ] [Nonempty I] in
/-- **Strict ⇒ weak.** A Stage 1796 strictly viable pair, with
any nonnegative compute capital adjoined, is Stage 1806 weakly
viable. This is the only direction of identification between
the two viability predicates. -/
theorem strict_imp_weak {K Kc : ℝ} {x : I → ℝ}
    (h : (K, x) ∈ ViabilityKernelTVC1796.ViableSet)
    (hKc : 0 ≤ Kc) :
    ViabilityTVCStrong1806.Viable
      (⟨K, Kc, x⟩ : ViabilityTVCStrong1806.State I) :=
  ⟨h.1.le, hKc, fun i => (h.2.1 i).le, h.2.2⟩

/-- **NEGATIVE (weak ⇏ strict; different same-name objects).**
The boundary state `K = 0`, `x = 1` is weakly viable in 1806
but its projection is not in 1796's strict viable set. Hence
`Viable` (1806) and `ViableSet` (1796) are not the same
predicate and neither kernel can be substituted for the other
without the strictness gap being closed by a named hypothesis
(e.g. a positive floor on `K` and shares along the path). -/
theorem weak_not_strict_NEGATIVE :
    ViabilityTVCStrong1806.Viable
        (⟨0, 1, fun _ : Fin 1 => (1 : ℝ)⟩ :
          ViabilityTVCStrong1806.State (Fin 1)) ∧
    ((0 : ℝ), fun _ : Fin 1 => (1 : ℝ)) ∉
      ViabilityKernelTVC1796.ViableSet := by
  refine ⟨⟨le_rfl, by norm_num, fun _ => by norm_num, by simp⟩, ?_⟩
  intro h
  exact lt_irrefl 0 h.1

omit [Fintype J] [Fintype κ] [Nonempty I] in
/-- Composition: both kernels sit inside their viable sets,
reusing each module's own `kernel_subset_viable`. The shared
*shape* is proved; the objects remain distinct per the
NEGATIVE above. -/
theorem kernel_subset_both
    (par1796 : DatedJointExistence.Primitives I κ J)
    (par1806 : ViabilityTVCStrong1806.Prim I J) :
    ViabilityKernelTVC1796.Kernel par1796 ⊆
        ViabilityKernelTVC1796.ViableSet ∧
    ViabilityTVCStrong1806.Kernel par1806 ⊆
        {z | ViabilityTVCStrong1806.Viable z} :=
  ⟨ViabilityKernelTVC1796.kernel_subset_viable par1796,
   ViabilityTVCStrong1806.kernel_subset_viable par1806⟩

/-- Witness: strict⇒weak applied at `K = 1`, `Kc = 1`,
`x = 1` on `Fin 1`, which is Stage 1806's `witnessState`
coordinates. -/
theorem witness_concrete :
    ((1 : ℝ), fun _ : Fin 1 => (1 : ℝ)) ∈
        ViabilityKernelTVC1796.ViableSet ∧
    ViabilityTVCStrong1806.Viable
      ViabilityTVCStrong1806.witnessState := by
  have hstrict : ((1 : ℝ), fun _ : Fin 1 => (1 : ℝ)) ∈
      ViabilityKernelTVC1796.ViableSet :=
    ⟨by norm_num, fun _ => by norm_num, by simp⟩
  refine ⟨hstrict, ?_⟩
  have h := strict_imp_weak (K := (1 : ℝ)) (Kc := (1 : ℝ))
    (x := fun _ : Fin 1 => (1 : ℝ)) hstrict (by norm_num)
  exact h

#print axioms ConnectDuplicates.Viability.kernel1806_eq_orbit
#print axioms ConnectDuplicates.Viability.strict_imp_weak
#print axioms ConnectDuplicates.Viability.weak_not_strict_NEGATIVE
#print axioms ConnectDuplicates.Viability.kernel_subset_both
#print axioms ConnectDuplicates.Viability.witness_concrete

end ConnectDuplicates.Viability
