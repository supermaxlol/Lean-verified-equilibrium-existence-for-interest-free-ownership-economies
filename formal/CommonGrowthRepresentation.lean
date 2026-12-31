import Mathlib

/-!
# Common growth representation

A dated economic quantity is represented by a positive growth scale and a
detrended coordinate. The representation is invertible and does not identify
the growth rates of different economic quantities.
-/

noncomputable section

namespace CommonGrowthRepresentation

variable {Date : Type*}

/-- A positive dated scale used to express a quantity in level units. -/
structure GrowthScale (Date : Type*) where
  factor : Date → ℝ
  factor_pos : ∀ t, 0 < factor t

/-- Detrended coordinate associated with a level quantity. -/
def detrend (g : GrowthScale Date) (X : Date → ℝ) (t : Date) : ℝ :=
  X t / g.factor t

/-- Recover the level quantity from its detrended coordinate. -/
def restore (g : GrowthScale Date) (Xhat : Date → ℝ) (t : Date) : ℝ :=
  g.factor t * Xhat t

/-- Detrending followed by restoration recovers the original level. -/
theorem restore_detrend
    (g : GrowthScale Date) (X : Date → ℝ) (t : Date) :
    restore g (detrend g X) t = X t := by
  simp [restore, detrend]
  field_simp [(g.factor_pos t).ne']

/-- Restoration followed by detrending recovers the original detrended
coordinate. -/
theorem detrend_restore
    (g : GrowthScale Date) (Xhat : Date → ℝ) (t : Date) :
    detrend g (restore g Xhat) t = Xhat t := by
  simp [restore, detrend]
  field_simp [(g.factor_pos t).ne']

/-- Level and detrended equations are equivalent under the same positive
scale. -/
theorem level_eq_iff_detrended_eq
    (g : GrowthScale Date) (X Y : Date → ℝ) (t : Date) :
    X t = Y t ↔ detrend g X t = detrend g Y t := by
  constructor
  · intro h
    simp [detrend, h]
  · intro h
    have h' := congrArg (fun x => g.factor t * x) h
    field_simp [(g.factor_pos t).ne'] at h'

/-- Multiplication by a positive growth scale preserves non-negativity. -/
theorem restore_nonneg
    (g : GrowthScale Date) (Xhat : Date → ℝ) (t : Date)
    (hX : 0 ≤ Xhat t) :
    0 ≤ restore g Xhat t :=
  mul_nonneg (le_of_lt (g.factor_pos t)) hX

/-- Ratios of two quantities are invariant when both use the same growth
scale and the denominator coordinate is nonzero. -/
theorem ratio_invariant
    (g : GrowthScale Date) (Xhat Yhat : Date → ℝ) (t : Date)
    (hY : Yhat t ≠ 0) :
    restore g Xhat t / restore g Yhat t = Xhat t / Yhat t := by
  simp [restore]
  field_simp [(g.factor_pos t).ne', hY]

/-- A constant per-period growth factor generates the familiar geometric
level scale. -/
def geometricScale (G : ℝ) (hG : 0 < G) : GrowthScale ℕ where
  factor := fun n => G ^ n
  factor_pos := fun n => pow_pos hG n

/-- The geometric-scale representation is exactly Xₙ = Gⁿ Xhatₙ. -/
theorem geometric_level_identity
    (G : ℝ) (hG : 0 < G) (Xhat : ℕ → ℝ) (n : ℕ) :
    restore (geometricScale G hG) Xhat n = G ^ n * Xhat n := rfl

end CommonGrowthRepresentation
