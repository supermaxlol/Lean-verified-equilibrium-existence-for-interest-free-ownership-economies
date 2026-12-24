/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import CashLimitedIssue

/-!
# Bidders who differ in cash (Stage 896)

**Status: PARTIAL.**

Stage 894 treated the bidders as one pool of cash `C`. Here bidder `j` holds cash `c j ≥ 0`, with
`C = ∑ c j > 0`. Below `p*` every bidder spends all their cash, so bidder `j` gets `c j / p` units.

* `total_bidderGain`: the bidders' gains add up to `(C / p)(v(p) - p)`.
* `total_short`: when cash is short, that total is the Stage 894 buyer gain.
* `bidder_share`: when cash is short, bidder `j` receives the fraction `c j / C` of the buyer gain.
* `bidder_gain_pos`: every bidder with cash gains strictly.

So the transfer from holders is split among bidders in proportion to cash.

**Not claimed.** Bidders who differ in value estimates; strategic bidding (bidders here take the
price as given).
-/

noncomputable section

open scoped BigOperators
open Finset

namespace CashShareBidders

open NoArbitrageIssue CashLimitedIssue

variable {J : Type*} [Fintype J]

/-- Gain of a bidder who spends cash `c` at price `p`. -/
def bidderGain (V0 γ lam p c : ℝ) : ℝ := c / p * (unitValue V0 γ lam p - p)

theorem total_bidderGain (V0 γ lam p : ℝ) (c : J → ℝ) :
    ∑ j, bidderGain V0 γ lam p (c j) = (∑ j, c j) / p * (unitValue V0 γ lam p - p) := by
  unfold bidderGain
  rw [← sum_mul, ← sum_div]

theorem total_short (V0 γ lam : ℝ) (c : J → ℝ) (hγ : 0 < γ) (hl : 0 < lam)
    (hC0 : 0 < ∑ j, c j) (hC : ∑ j, c j < lam * γ * pstar V0 γ lam) :
    ∑ j, bidderGain V0 γ lam (cashPrice V0 γ lam (∑ j, c j)) (c j)
      = buyerGain V0 γ lam (cashPrice V0 γ lam (∑ j, c j)) := by
  obtain ⟨hc, -⟩ := cash_short_price V0 γ lam _ hγ hl hC
  rw [total_bidderGain, hc]
  unfold buyerGain
  have hlg : lam * γ ≠ 0 := (mul_pos hl hγ).ne'
  congr 1
  field_simp

theorem bidder_share (V0 γ lam : ℝ) (c : J → ℝ) (hγ : 0 < γ) (hl : 0 < lam)
    (hC0 : 0 < ∑ j, c j) (hC : ∑ j, c j < lam * γ * pstar V0 γ lam) (j : J) :
    bidderGain V0 γ lam (cashPrice V0 γ lam (∑ j, c j)) (c j)
      = c j / (∑ j, c j) * buyerGain V0 γ lam (cashPrice V0 γ lam (∑ j, c j)) := by
  obtain ⟨hc, -⟩ := cash_short_price V0 γ lam _ hγ hl hC
  rw [hc]
  unfold bidderGain buyerGain
  have hlg : lam * γ ≠ 0 := (mul_pos hl hγ).ne'
  field_simp

theorem bidder_gain_pos (V0 γ lam : ℝ) (c : J → ℝ) (hγ : 0 < γ) (hl : 0 < lam)
    (hl1 : lam ≤ 1) (hC0 : 0 < ∑ j, c j) (hC : ∑ j, c j < lam * γ * pstar V0 γ lam) (j : J)
    (hj : 0 < c j) :
    0 < bidderGain V0 γ lam (cashPrice V0 γ lam (∑ j, c j)) (c j) := by
  rw [bidder_share V0 γ lam c hγ hl hC0 hC j]
  exact mul_pos (div_pos hj hC0) (cash_short_buyers_gain V0 γ lam _ hγ hl hl1 hC)


/-- Batch H witness and composition: two bidders with cash `1 / 4`
and `1 / 2`, firm value `3`, issue size `1` and sold fraction
`1 / 2`. Total cash is short, so `total_short`, `bidder_share` and
`bidder_gain_pos` are applied to the first bidder. -/
theorem bidder_witness_composition :
    (∑ j : Bool, bidderGain 3 1 (1 / 2)
        (cashPrice 3 1 (1 / 2)
          (∑ j : Bool, (fun b : Bool => if b then (1 / 2 : ℝ) else 1 / 4) j))
        ((fun b : Bool => if b then (1 / 2 : ℝ) else 1 / 4) j)) =
      buyerGain 3 1 (1 / 2)
        (cashPrice 3 1 (1 / 2)
          (∑ j : Bool, (fun b : Bool => if b then (1 / 2 : ℝ) else 1 / 4) j)) ∧
    bidderGain 3 1 (1 / 2)
        (cashPrice 3 1 (1 / 2)
          (∑ j : Bool, (fun b : Bool => if b then (1 / 2 : ℝ) else 1 / 4) j))
        ((fun b : Bool => if b then (1 / 2 : ℝ) else 1 / 4) false) =
      (1 / 4) / (∑ j : Bool, (fun b : Bool => if b then (1 / 2 : ℝ) else 1 / 4) j) *
        buyerGain 3 1 (1 / 2)
          (cashPrice 3 1 (1 / 2)
            (∑ j : Bool, (fun b : Bool => if b then (1 / 2 : ℝ) else 1 / 4) j)) ∧
    (0 : ℝ) < bidderGain 3 1 (1 / 2)
        (cashPrice 3 1 (1 / 2)
          (∑ j : Bool, (fun b : Bool => if b then (1 / 2 : ℝ) else 1 / 4) j))
        ((fun b : Bool => if b then (1 / 2 : ℝ) else 1 / 4) false) := by
  have hsum : (∑ j : Bool, (fun b : Bool => if b then (1 / 2 : ℝ) else 1 / 4) j) = 3 / 4 := by
    norm_num [Fintype.sum_bool]
  have hpstar : pstar 3 1 (1 / 2) = 2 := by
    unfold pstar
    norm_num
  have hC0 : (0 : ℝ) < ∑ j : Bool,
      (fun b : Bool => if b then (1 / 2 : ℝ) else 1 / 4) j := by
    rw [hsum]
    norm_num
  have hC : (∑ j : Bool, (fun b : Bool => if b then (1 / 2 : ℝ) else 1 / 4) j) <
      1 / 2 * 1 * pstar 3 1 (1 / 2) := by
    rw [hsum, hpstar]
    norm_num
  refine ⟨total_short 3 1 (1 / 2) _ one_pos (by norm_num) hC0 hC, ?_,
    bidder_gain_pos 3 1 (1 / 2) _ one_pos (by norm_num) (by norm_num)
      hC0 hC false (by norm_num)⟩
  have hshare := bidder_share 3 1 (1 / 2)
    (fun b : Bool => if b then (1 / 2 : ℝ) else 1 / 4) one_pos
    (by norm_num) hC0 hC false
  simpa using hshare

/-- Batch H NEGATIVE: dropping positive cash for a bidder in the
same bidder model, a bidder with zero cash gains exactly zero. -/
theorem zero_cash_bidder_gain_NEGATIVE :
    bidderGain 3 1 (1 / 2) 1 0 = 0 := by
  unfold bidderGain
  norm_num

#print axioms CashShareBidders.bidder_witness_composition
#print axioms CashShareBidders.zero_cash_bidder_gain_NEGATIVE

end CashShareBidders

end

#print axioms CashShareBidders.total_bidderGain
#print axioms CashShareBidders.total_short
#print axioms CashShareBidders.bidder_share
#print axioms CashShareBidders.bidder_gain_pos
