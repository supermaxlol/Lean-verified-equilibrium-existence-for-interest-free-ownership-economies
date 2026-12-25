/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ClimateStockCoupling

/-!
# Carbon emissions derived from production (item 59 remainder)

`ClimateStockCoupling` (Stage 1767) proves exact carbon-stock
accumulation at supplied constant emissions
(`carbon_path_closed_form`), damage coupled to the stock, and the
breach negatives. Its header names the residual: emissions derived
from joint production are not discharged there.

This file adds that leg only: emissions are intensity times output,
`emissions = ι * Y`, and the landed closed form is composed at that
derived flow. Nothing landed is reproved.

**Reuse audit.** Imported and applied in-proof:
`ClimateStockCoupling.carbon_path_closed_form` (Stage 1767), composed
in `carbon_path_from_production`. Overlap: accumulation, damage and
breach persistence are landed; the new remainder is only the
intensity-times-output identification and its budget arithmetic.

**Headline.** `carbon_path_from_production`: the stock after `n`
periods is `stock + n * (ι * Y - sequestration)`.
`stays_in_budget_iff`: at `0 < n` the path is inside budget `B` at
period `n` exactly when `ι * Y ≤ sequestration + (B - stock) / n` —
the intensity ceiling production must meet, derived, not supplied.

**NEGATIVE.** `positive_intensity_breaches_NEGATIVE`: with positive
intensity, positive output and zero sequestration, the path exceeds
any stated budget at an explicit period. Derived emissions do not
self-correct.

**Non-vacuity.** `witness_concrete`: stock 500, intensity `1 / 2`,
output 160 (emissions 80), sequestration 50: path value 590 after 3
periods, inside budget 600, matching the Stage 1767 witness numbers
with emissions now derived.

**Supplied vs derived.** Intensity `ι`, output `Y`, sequestration,
stock and budget are supplied; identifying `Y` with joint-tuple
production and deriving `ι` from technology choice remain open.

**Status: PARTIAL.** Derived-flow leg exact as stated; joint-tuple
identification and temperature/damage derivation are not claimed.
-/

namespace CarbonFromProduction

/-- Emissions derived from production: intensity times output. -/
def derivedEmissions (ι Y : ℝ) : ℝ := ι * Y

/-- Stock path with emissions derived from production, composing the
landed closed form `ClimateStockCoupling.carbon_path_closed_form`. -/
theorem carbon_path_from_production (stock ι Y sequestration : ℝ)
    (n : ℕ) :
    ClimateStockCoupling.carbonPath stock (derivedEmissions ι Y)
        sequestration n
      = stock + n * (ι * Y - sequestration) :=
  ClimateStockCoupling.carbon_path_closed_form stock (ι * Y)
    sequestration n

/-- Budget condition as an intensity ceiling: inside budget at period
`n > 0` exactly when derived emissions do not exceed sequestration
plus the per-period budget headroom. -/
theorem stays_in_budget_iff (stock ι Y sequestration B : ℝ)
    (n : ℕ) (hn : 0 < n) :
    ClimateStockCoupling.carbonPath stock (derivedEmissions ι Y)
        sequestration n ≤ B
      ↔ ι * Y ≤ sequestration + (B - stock) / n := by
  rw [carbon_path_from_production]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · intro h
    have : (n : ℝ) * (ι * Y - sequestration) ≤ B - stock := by linarith
    have h2 := (le_div_iff₀ hn').mpr (by linarith [this] :
      (ι * Y - sequestration) * n ≤ B - stock)
    linarith
  · intro h
    have h2 : ι * Y - sequestration ≤ (B - stock) / n := by linarith
    have h3 := (le_div_iff₀ hn').mp h2
    nlinarith [h3]

/-- NEGATIVE: positive intensity and output with zero sequestration
breach any stated budget at an explicit period. -/
theorem positive_intensity_breaches_NEGATIVE (stock ι Y B : ℝ)
    (hι : 0 < ι) (hY : 0 < Y) :
    ∃ n : ℕ, B < ClimateStockCoupling.carbonPath stock
      (derivedEmissions ι Y) 0 n := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((B - stock) / (ι * Y))
  refine ⟨n, ?_⟩
  rw [carbon_path_from_production]
  have hpos : 0 < ι * Y := mul_pos hι hY
  have h2 := (div_lt_iff₀ hpos).mp hn
  simp only [sub_zero]
  nlinarith [h2]

/-- Non-vacuity witness at the Stage 1767 numbers, emissions derived:
intensity `1 / 2`, output 160, sequestration 50, stock 500 gives 590
after 3 periods. -/
theorem witness_concrete :
    ClimateStockCoupling.carbonPath 500 (derivedEmissions (1 / 2) 160)
        50 3 = 590 := by
  rw [carbon_path_from_production]
  norm_num

end CarbonFromProduction
