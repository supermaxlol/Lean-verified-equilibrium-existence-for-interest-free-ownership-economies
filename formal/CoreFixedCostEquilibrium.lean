/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreFirms

/-!
# Fixed costs: no working price-taking equilibrium at free scale, one at a cap

Item 60. Reuse, exact: `CoreFirms.no_profit` (constant returns, the core's own
inputs break even, no plan profits at core prices), `CoreFirmLives.fixed_cost_NEGATIVE`
(every active firm loses at the core's prices, however small the fixed cost;
that file is not imported here, the statement is not re-proved),
`EndogenousEntryScale.fixed_cost_nonexistence` (no price-taking equilibrium in
one concrete indivisible economy) and `EndogenousEntryScale.selective_entry_witness`
(convex decreasing returns do enter). The stated limit was: fixed costs and a
least size break the core's allocation, and an equilibrium with them is not given.

The remainder attempted here is the general price question behind that limit,
for the core's own constant-returns technique at any output price `p`, with a
fixed cost `φ > 0` per active firm and free choice of scale `t > 0`.

## Results

- `fixed_cost_dichotomy` (**PROVED**, applying `CoreFirms.no_profit` by name):
  at every price, either every active firm loses (`p ≤ 1`, profit below `-φ`
  at every scale) or profit is without bound (`p > 1`). So there is no price
  at which a firm with a fixed cost, constant returns and free scale breaks
  even as a best plan. A working equilibrium with such firms needs something
  else: a size cap, decreasing returns, or power over prices.
- `capped_break_even` (**PROVED**): with a size cap `T`, the price
  `1 + φ / (T * Y)` breaks even exactly at the cap and no smaller scale
  profits. The cap is the missing piece, priced exactly.
- `capped_accounts_balance` (**PROVED**, applying `capped_break_even`): the
  accounts at the cap, with nobody left out. The buyer pays for the whole
  capped output; the inputs are paid exactly their core amount `T * Y`; the
  recipient of `φ` receives exactly `φ`; the buyer payment is the inputs
  paid plus `φ`, no more and no less; and the goods made and bought are
  `T * Y`. So `φ` is a payment to a named recipient inside the accounts,
  not a leak, and the goods balance at the cap.
- `fixed_cost_witness` (**PROVED**): numbers, applying both.
- `accounts_witness` (**PROVED**): the same numbers with the accounts named,
  reusing `fixed_cost_witness`.

## NEGATIVE

- `free_scale_NEGATIVE` is the `p > 1` half of the dichotomy: dropping the cap
  (free scale) at any price that could cover the fixed cost makes profit
  unbounded, so no best plan exists.
- `no_fixed_cost_NEGATIVE` (**PROVED**): dropping `φ > 0` restores break-even
  at `p = 1` at every scale, which is `CoreFirms.no_profit`. The fixed cost is
  exactly what breaks it.
- `no_recipient_income_NEGATIVE` (**PROVED**): if the buyer's income is only
  the inputs paid, which is the unchanged core income, the buyer cannot buy
  the whole capped output at the break-even price. The shortfall is exactly
  `φ`. So a fixed cost cannot join the unchanged core: either the recipient
  of `φ` is inside the buyer's income, which changes who receives what, or
  the goods do not balance.

## Limits

- **PARTIAL / OPEN**: an equilibrium of the complete loop with capped or
  decreasing-returns fixed-cost firms inside it is not built here. What is
  proved is that free scale cannot work at any price, the exact price at
  which a cap does, and that the accounts at that price balance only with
  the recipient of `φ` inside them. Joining capped firms to
  `CoreFirmLives.firm_loop`, who sets the cap, who owns the claim on `φ`,
  how many capped firms enter, and whether households still choose the
  core plan when the inputs' share of the buyer payment has fallen stay
  open. Here `φ` is a payment to its recipient; a fixed cost paid in goods
  used up in setting up, which would lower the goods left to buy, is not
  the case proved here.
- One technique, one output price, inputs at core prices. Heterogeneous
  techniques are `CoreFirmLives.better_firm_NEGATIVE` territory, not redone.
-/

namespace CoreFixedCostEquilibrium

open CoreFirms

variable {A α ω γ K L C : ℝ}

/-- Profit of an active firm at scale `t`, output price `p`, fixed cost `φ`,
inputs at the core prices of `CoreFirms.costs`. -/
noncomputable def profit (A α ω γ K L C p φ t : ℝ) : ℝ :=
  p * make A α ω γ (t * K) (t * L) (t * C)
    - costs (make A α ω γ K L C) α ω γ K L C (t * K) (t * L) (t * C) - φ

/-- Constant returns, stated for scaling: output scales with `t`. -/
theorem make_scale (hα : 0 < α) (hω : 0 < ω) (hγ : 0 < γ) (h1 : α + ω + γ = 1)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hC : 0 ≤ C) {t : ℝ} (ht : 0 < t) :
    make A α ω γ (t * K) (t * L) (t * C) = t * make A α ω γ K L C := by
  have hpow : t ^ α * t ^ ω * t ^ γ = t := by
    rw [← Real.rpow_add ht, ← Real.rpow_add ht, h1, Real.rpow_one]
  unfold make
  rw [Real.mul_rpow ht.le hK, Real.mul_rpow ht.le hL, Real.mul_rpow ht.le hC]
  calc A * (t ^ α * K ^ α * (t ^ ω * L ^ ω) * (t ^ γ * C ^ γ))
      = (t ^ α * t ^ ω * t ^ γ) * (A * (K ^ α * L ^ ω * C ^ γ)) := by ring
    _ = t * (A * (K ^ α * L ^ ω * C ^ γ)) := by rw [hpow]

/-- Profit in closed form, from `CoreFirms.no_profit`: the core's own inputs
break even, so variable cost at scale `t` is `t` times core output. -/
theorem profit_eq (hA : 0 < A) (hα : 0 < α) (hω : 0 < ω) (hγ : 0 < γ)
    (h1 : α + ω + γ = 1) (hK : 0 < K) (hL : 0 < L) (hC : 0 < C)
    (p φ : ℝ) {t : ℝ} (ht : 0 < t) :
    profit A α ω γ K L C p φ t = t * (p - 1) * make A α ω γ K L C - φ := by
  have hnp := (no_profit hA hα.le hω.le hγ.le h1 hK hL hC).2
  unfold profit costs at *
  rw [make_scale hα hω hγ h1 hK.le hL.le hC.le ht]
  have e : α * make A α ω γ K L C / K * (t * K)
      + ω * make A α ω γ K L C / L * (t * L)
      + γ * make A α ω γ K L C / C * (t * C)
      = t * (α * make A α ω γ K L C / K * K
        + ω * make A α ω γ K L C / L * L
        + γ * make A α ω γ K L C / C * C) := by ring
  rw [e, ← hnp]
  ring

theorem make_pos (hA : 0 < A) (hK : 0 < K) (hL : 0 < L) (hC : 0 < C) :
    0 < make A α ω γ K L C :=
  mul_pos hA (mul_pos (mul_pos (Real.rpow_pos_of_pos hK α)
    (Real.rpow_pos_of_pos hL ω)) (Real.rpow_pos_of_pos hC γ))

/-- **The dichotomy (PROVED).** With a fixed cost and free scale there is no
working price: at `p ≤ 1` every active firm loses, at `p > 1` profit is
without bound. -/
theorem fixed_cost_dichotomy (hA : 0 < A) (hα : 0 < α) (hω : 0 < ω) (hγ : 0 < γ)
    (h1 : α + ω + γ = 1) (hK : 0 < K) (hL : 0 < L) (hC : 0 < C)
    {φ : ℝ} (hφ : 0 < φ) (p : ℝ) :
    (p ≤ 1 → ∀ t : ℝ, 0 < t → profit A α ω γ K L C p φ t < 0) ∧
    (1 < p → ∀ B : ℝ, ∃ t : ℝ, 0 < t ∧ B < profit A α ω γ K L C p φ t) := by
  have hY := make_pos (α := α) (ω := ω) (γ := γ) hA hK hL hC
  constructor
  · intro hp t ht
    rw [profit_eq hA hα hω hγ h1 hK hL hC p φ ht]
    have : t * (p - 1) * make A α ω γ K L C ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos ht.le (by linarith)) hY.le
    linarith
  · intro hp B
    obtain ⟨t, ht⟩ := exists_nat_gt ((B + φ) / ((p - 1) * make A α ω γ K L C))
    refine ⟨max t 1, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
    rw [profit_eq hA hα hω hγ h1 hK hL hC p φ
      (lt_of_lt_of_le one_pos (le_max_right _ _))]
    have hpos : (0:ℝ) < (p - 1) * make A α ω γ K L C := mul_pos (by linarith) hY
    rw [div_lt_iff₀ hpos] at ht
    have ht' : (t : ℝ) ≤ ((max t 1 : ℕ) : ℝ) := by
      exact_mod_cast le_max_left t 1
    have hle := mul_le_mul_of_nonneg_right ht' hpos.le
    have heq : ((max t 1 : ℕ) : ℝ) * (p - 1) * make A α ω γ K L C
        = ((max t 1 : ℕ) : ℝ) * ((p - 1) * make A α ω γ K L C) := by ring
    rw [heq]
    linarith

/-- **NEGATIVE: free scale.** At any price above unit cost, dropping the cap
makes profit without bound, so no best plan exists. -/
theorem free_scale_NEGATIVE (hA : 0 < A) (hα : 0 < α) (hω : 0 < ω) (hγ : 0 < γ)
    (h1 : α + ω + γ = 1) (hK : 0 < K) (hL : 0 < L) (hC : 0 < C)
    {φ p : ℝ} (hφ : 0 < φ) (hp : 1 < p) (B : ℝ) :
    ∃ t : ℝ, 0 < t ∧ B < profit A α ω γ K L C p φ t :=
  (fixed_cost_dichotomy hA hα hω hγ h1 hK hL hC hφ p).2 hp B

/-- **NEGATIVE: no fixed cost.** Dropping `φ > 0` restores break-even at
`p = 1` at every scale. -/
theorem no_fixed_cost_NEGATIVE (hA : 0 < A) (hα : 0 < α) (hω : 0 < ω) (hγ : 0 < γ)
    (h1 : α + ω + γ = 1) (hK : 0 < K) (hL : 0 < L) (hC : 0 < C)
    {t : ℝ} (ht : 0 < t) :
    profit A α ω γ K L C 1 0 t = 0 := by
  rw [profit_eq hA hα hω hγ h1 hK hL hC 1 0 ht]; ring

/-- **A cap works, at an exact price (PROVED).** With scale capped at `T`,
the price `1 + φ / (T * Y)` breaks even at the cap and no smaller scale
profits. -/
theorem capped_break_even (hA : 0 < A) (hα : 0 < α) (hω : 0 < ω) (hγ : 0 < γ)
    (h1 : α + ω + γ = 1) (hK : 0 < K) (hL : 0 < L) (hC : 0 < C)
    {φ T : ℝ} (hφ : 0 < φ) (hT : 0 < T) :
    profit A α ω γ K L C (1 + φ / (T * make A α ω γ K L C)) φ T = 0 ∧
    ∀ t : ℝ, 0 < t → t ≤ T →
      profit A α ω γ K L C (1 + φ / (T * make A α ω γ K L C)) φ t ≤ 0 := by
  have hY := make_pos (α := α) (ω := ω) (γ := γ) hA hK hL hC
  have hTY : T * make A α ω γ K L C ≠ 0 := mul_ne_zero hT.ne' hY.ne'
  constructor
  · rw [profit_eq hA hα hω hγ h1 hK hL hC _ φ hT]
    field_simp
    ring
  · intro t ht htT
    rw [profit_eq hA hα hω hγ h1 hK hL hC _ φ ht]
    have e : t * (1 + φ / (T * make A α ω γ K L C) - 1) * make A α ω γ K L C
        = (t / T) * φ := by field_simp; ring
    rw [e]
    have : t / T ≤ 1 := (div_le_one hT).2 htT
    nlinarith [mul_le_mul_of_nonneg_right this hφ.le]

/-- **Witness (PROVED).** Unit inputs, shares of a third, fixed cost `1`,
cap `2`: the break-even price is `3 / 2`, profit at the cap is `0`, and at
price `1` the firm loses the whole fixed cost at every scale. -/
theorem fixed_cost_witness :
    profit 1 (1/3) (1/3) (1/3) 1 1 1 (3/2) 1 2 = 0 ∧
    (∀ t : ℝ, 0 < t → profit 1 (1/3) (1/3) (1/3) 1 1 1 1 1 t < 0) ∧
    (∀ B : ℝ, ∃ t : ℝ, 0 < t ∧ B < profit 1 (1/3) (1/3) (1/3) 1 1 1 (3/2) 1 t) := by
  have h1 : (1:ℝ)/3 + 1/3 + 1/3 = 1 := by norm_num
  have hd := fixed_cost_dichotomy (A := 1) (α := 1/3) (ω := 1/3) (γ := 1/3)
    (K := 1) (L := 1) (C := 1) one_pos (by norm_num) (by norm_num) (by norm_num)
    h1 one_pos one_pos one_pos (φ := 1) one_pos
  refine ⟨?_, (hd 1).1 le_rfl, (hd (3/2)).2 (by norm_num)⟩
  have hY : make 1 (1/3) (1/3) (1/3) 1 1 1 = 1 := by simp [make]
  rw [profit_eq one_pos (by norm_num) (by norm_num) (by norm_num) h1
    one_pos one_pos one_pos (3/2) 1 (by norm_num : (0:ℝ) < 2), hY]
  norm_num

#print axioms fixed_cost_dichotomy
#print axioms capped_break_even
#print axioms fixed_cost_witness

/-! ## The accounts at the cap: buyer, inputs, recipient of `φ`, goods -/

/-- What the buyer pays for the whole output at scale `t` and price `p`. -/
noncomputable def buyerPays (A α ω γ K L C p t : ℝ) : ℝ :=
  p * make A α ω γ (t * K) (t * L) (t * C)

/-- What the inputs are paid at scale `t`, at the core prices. -/
noncomputable def inputsPaid (A α ω γ K L C t : ℝ) : ℝ :=
  costs (make A α ω γ K L C) α ω γ K L C (t * K) (t * L) (t * C)

/-- The goods made at scale `t`, which is what the buyer buys. -/
noncomputable def goodsMade (A α ω γ K L C t : ℝ) : ℝ :=
  make A α ω γ (t * K) (t * L) (t * C)

/-- **The accounts balance at the cap (PROVED).** At the break-even price
`1 + φ / (T * Y)` the buyer pays for the whole capped output, the inputs are
paid exactly `T * Y`, the recipient of `φ` receives exactly `φ`, the buyer
payment is the inputs paid plus `φ`, the goods made are `T * Y`, and the
firm's profit is `0`. Nothing is left over and nobody is missing: `φ` is paid
by the buyer, through the price, to its recipient. -/
theorem capped_accounts_balance (hA : 0 < A) (hα : 0 < α) (hω : 0 < ω) (hγ : 0 < γ)
    (h1 : α + ω + γ = 1) (hK : 0 < K) (hL : 0 < L) (hC : 0 < C)
    {φ T : ℝ} (hφ : 0 < φ) (hT : 0 < T) :
    buyerPays A α ω γ K L C (1 + φ / (T * make A α ω γ K L C)) T
        = inputsPaid A α ω γ K L C T + φ ∧
      inputsPaid A α ω γ K L C T = T * make A α ω γ K L C ∧
      goodsMade A α ω γ K L C T = T * make A α ω γ K L C ∧
      profit A α ω γ K L C (1 + φ / (T * make A α ω γ K L C)) φ T = 0 := by
  have h0 := (capped_break_even hA hα hω hγ h1 hK hL hC hφ hT).1
  have hinputs : inputsPaid A α ω γ K L C T = T * make A α ω γ K L C := by
    have hK0 : K ≠ 0 := hK.ne'
    have hL0 : L ≠ 0 := hL.ne'
    have hC0 : C ≠ 0 := hC.ne'
    have e1 : α * make A α ω γ K L C / K * (T * K) = T * (α * make A α ω γ K L C) := by
      field_simp
    have e2 : ω * make A α ω γ K L C / L * (T * L) = T * (ω * make A α ω γ K L C) := by
      field_simp
    have e3 : γ * make A α ω γ K L C / C * (T * C) = T * (γ * make A α ω γ K L C) := by
      field_simp
    unfold inputsPaid costs
    rw [e1, e2, e3]
    have e : T * (α * make A α ω γ K L C) + T * (ω * make A α ω γ K L C)
        + T * (γ * make A α ω γ K L C)
        = T * ((α + ω + γ) * make A α ω γ K L C) := by ring
    rw [e, h1]
    ring
  refine ⟨?_, hinputs, make_scale hα hω hγ h1 hK.le hL.le hC.le hT, h0⟩
  unfold buyerPays inputsPaid
  unfold profit at h0
  linarith

/-- **NEGATIVE: no recipient income in the buyer's budget (PROVED).** If the
buyer's income is only the inputs paid, which is the unchanged core income,
the buyer cannot buy the whole capped output at the break-even price, and the
shortfall is exactly `φ`. So the fixed cost cannot join the unchanged core:
the recipient of `φ` must be inside the buyer's income, changing who receives
what, or the goods do not balance. -/
theorem no_recipient_income_NEGATIVE (hA : 0 < A) (hα : 0 < α) (hω : 0 < ω) (hγ : 0 < γ)
    (h1 : α + ω + γ = 1) (hK : 0 < K) (hL : 0 < L) (hC : 0 < C)
    {φ T income : ℝ} (hφ : 0 < φ) (hT : 0 < T)
    (hincome : income = inputsPaid A α ω γ K L C T) :
    income < buyerPays A α ω γ K L C (1 + φ / (T * make A α ω γ K L C)) T ∧
      buyerPays A α ω γ K L C (1 + φ / (T * make A α ω γ K L C)) T - income = φ := by
  have hbal := (capped_accounts_balance hA hα hω hγ h1 hK hL hC hφ hT).1
  rw [hincome, hbal]
  constructor <;> linarith

/-- **Witness with the accounts named (PROVED).** Unit inputs, shares of a
third, fixed cost `1`, cap `2`: the goods made are `2`, the inputs are paid
`2`, the buyer pays `3` at the break-even price `3 / 2`, the recipient of the
fixed cost receives the extra `1`, and a buyer with only the core income `2`
is short exactly `1`. Reuses `fixed_cost_witness` for the firm's profit. -/
theorem accounts_witness :
    buyerPays 1 (1/3) (1/3) (1/3) 1 1 1 (3/2) 2 = 3 ∧
    inputsPaid 1 (1/3) (1/3) (1/3) 1 1 1 2 = 2 ∧
    goodsMade 1 (1/3) (1/3) (1/3) 1 1 1 2 = 2 ∧
    (2 : ℝ) < buyerPays 1 (1/3) (1/3) (1/3) 1 1 1 (3/2) 2 ∧
    buyerPays 1 (1/3) (1/3) (1/3) 1 1 1 (3/2) 2 - 2 = 1 ∧
    profit 1 (1/3) (1/3) (1/3) 1 1 1 (3/2) 1 2 = 0 := by
  have h1 : (1 : ℝ) / 3 + 1 / 3 + 1 / 3 = 1 := by norm_num
  have hb := capped_accounts_balance (A := 1) (α := 1/3) (ω := 1/3) (γ := 1/3)
    (K := 1) (L := 1) (C := 1) one_pos (by norm_num) (by norm_num) (by norm_num)
    h1 one_pos one_pos one_pos (φ := 1) (T := 2) one_pos (by norm_num)
  have hY : make 1 (1/3) (1/3) (1/3) 1 1 1 = 1 := by simp [make]
  rw [hY] at hb
  obtain ⟨hbal, hinputs, hgoods, -⟩ := hb
  norm_num at hbal hinputs hgoods
  exact ⟨by linarith, hinputs, hgoods, by linarith, by linarith, fixed_cost_witness.1⟩

#print axioms capped_accounts_balance
#print axioms no_recipient_income_NEGATIVE
#print axioms accounts_witness

end CoreFixedCostEquilibrium
