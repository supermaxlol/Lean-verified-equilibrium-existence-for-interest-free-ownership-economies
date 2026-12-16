/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import InstalledCapital

/-!
# Investment-goods conversion (Stage 1533)

TEER roadmap 1517--1616, Stage 1533: `InvestmentGoodsConversion`. Integrated stage, not
integrated into the formal library. Overlap class and exact reuse are in
`OVERLAP_AUDIT_1517_1616.md`. This file proves only the stated scalar
layer; it does not redefine the canonical state, the viability kernel,
ESC settlement, organs, or Gamma.

**Results.**

* `ConversionLedger` and `conversionTotal` / `conversionSlack`
* `total_eq`, `slack_pos_iff`, `slack_nonneg_of_due_le_total`
* `hm_drop_NEGATIVE` (NEGATIVE)
* `headline` (proof uses `InstalledCapital.capacity_law`)
* `witness_concrete` (concrete headline instance)

**Supplied:** conversion pipeline totals.
**Derived:** conversion total, slack over retired capacity, NEGATIVE.


**Built on.** `InstalledCapital.capacity_law`, used directly in the `headline` proof; the scalar quantity is linked to the existing quantity by hypothesis, not conjoined as a separate leg.

**Status: PARTIAL.** Scalar layer complete as stated; joining to the full
TEER state dynamics, measured quantities, and neighbouring stages
(prose-cited only, not imported) is not done.

**Not claimed.** no claim conversion lag is one period in reality. Witness numbers are stated numbers, not measurements.
-/

namespace InvestmentGoodsConversion

noncomputable section

structure ConversionLedger where
  /-- investment goods produced. -/
  investmentGoods : ℝ
  /-- goods installed. -/
  goodsInstalled : ℝ
  /-- goods in transit. -/
  goodsInTransit : ℝ
  /-- installation labour. -/
  installationLabour : ℝ
  /-- capacity added. -/
  capacityAdded : ℝ
  /-- capacity retired. -/
  capacityRetired : ℝ

/-- Aggregate of the first five supplied quantities. -/
def conversionTotal (a : ConversionLedger) : ℝ :=
  a.investmentGoods + a.goodsInstalled + a.goodsInTransit + a.installationLabour + a.capacityAdded

/-- Aggregate minus the final due quantity. -/
def conversionSlack (a : ConversionLedger) : ℝ :=
  conversionTotal a - a.capacityRetired

theorem total_eq (a : ConversionLedger) :
    conversionTotal a = a.investmentGoods + a.goodsInstalled + a.goodsInTransit + a.installationLabour + a.capacityAdded := rfl

theorem slack_pos_iff (a : ConversionLedger) :
    0 < conversionSlack a ↔ a.capacityRetired < conversionTotal a := by
  unfold conversionSlack
  constructor <;> intro h <;> linarith

theorem slack_nonneg_of_due_le_total (a : ConversionLedger)
    (h : a.capacityRetired ≤ conversionTotal a) : 0 ≤ conversionSlack a := by
  unfold conversionSlack; linarith

/-- NEGATIVE: same ledger and same link, with `hm` dropped. The
installed stock jumps to `50` from opening stock `0` plus additions
`10` at zero depreciation, and the capacity law identity fails. -/
theorem hm_drop_NEGATIVE :
    ¬ (∀ h j,
        ((fun _ => (0 : ℝ), fun _ _ => (50 : ℝ)) :
          (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ)).2 h j =
          (1 - (fun _ => (0 : ℝ)) j) *
            (((fun _ => (0 : ℝ), fun _ _ => (0 : ℝ)) :
              (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ)).2 h j +
              (fun _ _ => (10 : ℝ)) h j)) ∧
      conversionTotal ⟨10, 10, 10, 10, 10, 40⟩ =
        InstalledCapital.Xc (fun _ _ => (50 : ℝ) : Fin 1 → Fin 1 → ℝ) 0 ∧
      ¬ conversionSlack ⟨10, 10, 10, 10, 10, 40⟩ =
        (1 - (fun _ => (0 : ℝ)) 0) *
          (InstalledCapital.Xc (fun _ _ => (0 : ℝ) : Fin 1 → Fin 1 → ℝ) 0 +
            ∑ h : Fin 1, (fun _ _ => (10 : ℝ)) h 0) -
          (⟨10, 10, 10, 10, 10, 40⟩ : ConversionLedger).capacityRetired := by
  refine ⟨?_, by norm_num [conversionTotal, InstalledCapital.Xc,
    Fin.sum_univ_one], ?_⟩
  · intro hm
    have h := hm 0 0
    norm_num at h
  · norm_num [conversionSlack, conversionTotal, InstalledCapital.Xc,
      Fin.sum_univ_one]

theorem headline {J Hh : Type*} [Fintype Hh] {d : J → ℝ}
    {p p' : (Hh → ℝ) × (Hh → J → ℝ)} {u : Hh → J → ℝ}
    (a : ConversionLedger)
    (hm : ∀ h j, p'.2 h j = (1 - d j) * (p.2 h j + u h j)) (j : J)
    (hlink : conversionTotal a = InstalledCapital.Xc p'.2 j) :
    conversionSlack a =
      (1 - d j) * (InstalledCapital.Xc p.2 j + ∑ h, u h j) - a.capacityRetired := by
  have h := InstalledCapital.capacity_law hm j
  unfold conversionSlack
  linarith

theorem witness_concrete :
    (∀ h j,
        ((fun _ => (0 : ℝ), fun _ _ => (50 : ℝ)) :
          (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ)).2 h j =
          (1 - (fun _ => (0 : ℝ)) j) *
            (((fun _ => (0 : ℝ), fun _ _ => (40 : ℝ)) :
              (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ)).2 h j +
              (fun _ _ => (10 : ℝ)) h j)) ∧
      conversionTotal ⟨10, 10, 10, 10, 10, 40⟩ =
        InstalledCapital.Xc (fun _ _ => (50 : ℝ) : Fin 1 → Fin 1 → ℝ) 0 ∧
      conversionSlack ⟨10, 10, 10, 10, 10, 40⟩ =
        (1 - (fun _ => (0 : ℝ)) 0) *
          (InstalledCapital.Xc (fun _ _ => (40 : ℝ) : Fin 1 → Fin 1 → ℝ) 0 +
            ∑ h : Fin 1, (fun _ _ => (10 : ℝ)) h 0) -
          (⟨10, 10, 10, 10, 10, 40⟩ : ConversionLedger).capacityRetired := by
  have hm : ∀ h j,
      ((fun _ => (0 : ℝ), fun _ _ => (50 : ℝ)) :
        (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ)).2 h j =
        (1 - (fun _ => (0 : ℝ)) j) *
          (((fun _ => (0 : ℝ), fun _ _ => (40 : ℝ)) :
            (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ)).2 h j +
            (fun _ _ => (10 : ℝ)) h j) := fun h j => by norm_num
  have hlink : conversionTotal ⟨10, 10, 10, 10, 10, 40⟩ =
      InstalledCapital.Xc (fun _ _ => (50 : ℝ) : Fin 1 → Fin 1 → ℝ) 0 := by
    norm_num [conversionTotal, InstalledCapital.Xc, Fin.sum_univ_one]
  exact ⟨hm, hlink,
    headline (d := fun _ : Fin 1 => (0 : ℝ))
      (p := ((fun _ => (0 : ℝ), fun _ _ => (40 : ℝ)) :
        (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ)))
      (p' := ((fun _ => (0 : ℝ), fun _ _ => (50 : ℝ)) :
        (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ)))
      (u := fun _ _ => (10 : ℝ)) _ hm 0 hlink⟩

end

end InvestmentGoodsConversion

#print axioms InvestmentGoodsConversion.ConversionLedger
#print axioms InvestmentGoodsConversion.conversionTotal
#print axioms InvestmentGoodsConversion.conversionSlack
#print axioms InvestmentGoodsConversion.total_eq
#print axioms InvestmentGoodsConversion.slack_pos_iff
#print axioms InvestmentGoodsConversion.slack_nonneg_of_due_le_total
#print axioms InvestmentGoodsConversion.hm_drop_NEGATIVE
#print axioms InvestmentGoodsConversion.headline
#print axioms InvestmentGoodsConversion.witness_concrete
