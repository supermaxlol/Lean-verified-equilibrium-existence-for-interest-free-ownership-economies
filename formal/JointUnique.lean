/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import LabourCapitalCRS

/-!

**Status: PROVED.**
# The stationary state with chosen labour is unique (Stage 977)

Stage 966 built one joint stationary state: capital per unit of labour `k* = K*_δ`, and total
labour `L*` from Stage 965 at the wage and capital income that `k*` implies.

* `unique`: suppose `k > 0` satisfies the patient holder's Euler condition `β R(k) = 1`, and `L`
  satisfies the labour fixed point `L = L_w + ℓ*(w(k), ρ(k) L, φ)` with `ρ(k) = (R(k) - 1) k`.
  Then `k = k*` and `L = L*`.

So given the parameters, the stationary capital intensity, the wage, the return, total labour and
the holder's hours are all pinned down. There is no second stationary state with chosen labour.

**Not claimed here.** That the economy reaches this state from any start (the transition with
chosen labour is open).
-/

noncomputable section

namespace JointUnique
open ModifiedGoldenRule WageGrant DepreciationGolden LabourChoice HolderFixedPoint
  LabourCapitalCRS

theorem unique (α A β δ φ Lw k L : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hβ : 0 < β)
    (hβ1 : β < 1) (hδ0 : 0 ≤ δ) (hφ : 0 < φ) (hk : 0 < k)
    (hR : β * rgross α A δ k = 1)
    (hL : L = Lw + lstar (wage α A k) ((rgross α A δ k - 1) * k * L) φ) :
    k = kstar_d α A β δ ∧
      L = Lstar (wage α A (kstar_d α A β δ))
        ((rgross α A δ (kstar_d α A β δ) - 1) * kstar_d α A β δ) φ Lw := by
  have hk' := golden_unique_d α A β δ k hα hα1 hA hβ hβ1 hδ0 hk hR
  refine ⟨hk', ?_⟩
  subst hk'
  obtain ⟨hw, hρ, -⟩ := stationary α A β δ hα hα1 hA hβ hβ1 hδ0
  exact HolderFixedPoint.unique hw hρ.le hφ L hL

/-- Concrete witness. At `α = 1 / 2`, `A = 2`, `β = 1 / 2`, `δ = 0`,
leisure weight `φ = 1` and worker labour `Lw = 1`, the pair `k = 1`,
`L = 1` satisfies the Euler condition and the labour fixed point, so
it is the stationary pair, by `unique`. -/
theorem unique_witness :
    (1 : ℝ) = kstar_d (1 / 2) 2 (1 / 2) 0 ∧
      (1 : ℝ) = Lstar (wage (1 / 2) 2 (kstar_d (1 / 2) 2 (1 / 2) 0))
        ((rgross (1 / 2) 2 0 (kstar_d (1 / 2) 2 (1 / 2) 0) - 1) *
          kstar_d (1 / 2) 2 (1 / 2) 0) 1 1 :=
  unique (1 / 2) 2 (1 / 2) 0 1 1 1 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
    (by norm_num [DepreciationGolden.rgross, ModifiedGoldenRule.mpk])
    (by norm_num [WageGrant.wage, DepreciationGolden.rgross,
      ModifiedGoldenRule.mpk, LabourChoice.lstar])

/-- NEGATIVE. Drop the named hypothesis `hR`
(`β * rgross α A δ k = 1`) in `unique`. At the same parameters as the
witness, `k = 2` with total labour at its labour fixed point (the
premise below, which holds by `HolderFixedPoint.fixed`) is not the
stationary pair, since `kstar_d (1 / 2) 2 (1 / 2) 0 = 1 ≠ 2`; the
Euler condition is the dropped hypothesis. -/
theorem unique_NEGATIVE :
    ¬ (Lstar (wage (1 / 2) 2 2) ((rgross (1 / 2) 2 0 2 - 1) * 2) 1 1 =
        1 + lstar (wage (1 / 2) 2 2)
          ((rgross (1 / 2) 2 0 2 - 1) * 2 *
            Lstar (wage (1 / 2) 2 2) ((rgross (1 / 2) 2 0 2 - 1) * 2) 1 1)
          1 →
      (2 : ℝ) = kstar_d (1 / 2) 2 (1 / 2) 0 ∧
        Lstar (wage (1 / 2) 2 2) ((rgross (1 / 2) 2 0 2 - 1) * 2) 1 1 =
          Lstar (wage (1 / 2) 2 (kstar_d (1 / 2) 2 (1 / 2) 0))
            ((rgross (1 / 2) 2 0 (kstar_d (1 / 2) 2 (1 / 2) 0) - 1) *
              kstar_d (1 / 2) 2 (1 / 2) 0) 1 1) := by
  intro h
  have hL : Lstar (wage (1 / 2) 2 2) ((rgross (1 / 2) 2 0 2 - 1) * 2) 1 1 =
      1 + lstar (wage (1 / 2) 2 2)
        ((rgross (1 / 2) 2 0 2 - 1) * 2 *
          Lstar (wage (1 / 2) 2 2) ((rgross (1 / 2) 2 0 2 - 1) * 2) 1 1) 1 :=
    HolderFixedPoint.fixed (wage_pos (1 / 2) 2 2 (by norm_num) (by norm_num)
      (by norm_num))
      (by
        have h1 : (0 : ℝ) ≤ ModifiedGoldenRule.mpk (1 / 2) 2 2 := by
          unfold ModifiedGoldenRule.mpk
          positivity
        unfold DepreciationGolden.rgross
        linarith)
      (by norm_num)
  have hk : kstar_d (1 / 2) 2 (1 / 2) 0 = 1 := by
    norm_num [DepreciationGolden.kstar_d]
  have h1 := (h hL).1
  rw [hk] at h1
  norm_num at h1

end JointUnique

#print axioms JointUnique.unique
#print axioms JointUnique.unique_witness
#print axioms JointUnique.unique_NEGATIVE
