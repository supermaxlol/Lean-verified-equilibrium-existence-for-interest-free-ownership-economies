/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreFirmLives

/-!
# Firms with a better technique, power over prices, and debt they cannot pay

`CoreFirmLives.firm_loop` (**PROVED**, on main) lets firms enter, leave and
fail inside the core, on two conditions: constant returns, and every firm
using the sector's one best technique, taking prices as given, with no debt.
Its stated limits name what is missing: no firm keeps a better technique to
itself, no firm has power over prices, and failing is not bankruptcy because
there is no debt. Older files cover parts of this away from the core:
`HeterogeneousFirmTechnology` (selection by productivity, fixed cost and
capacity) and `EndogenousEntryScale` (selective entry, and no price-taking
equilibrium under a fixed setup cost). Neither is joined to the core loop.

This file states the three missing pieces at the level of one firm, exactly,
with the boundary of each.

## Results

- `capped_better_firm` (**PROVED**): a firm with a technique `q > 1` times as
  good, kept to a size cap, has a best plan: run at the cap. Its profit is
  bounded. The cap is what the core lacks.
- `price_power` (**PROVED**): a firm that sets its price against demand
  `a - p` at unit cost `c < a` does best at `p = (a + c) / 2`, above unit
  cost, selling less than at `p = c`. Power over prices breaks the core's
  price, which is pinned to unit cost.
- `bankruptcy_books` (**PROVED**): a firm with assets `V`, debt `D` and a loss
  `L` leaves its owners `max (V - L - D) 0` and a shortfall
  `max (D - (V - L)) 0` to its lenders. Owners never lose more than they
  put in; the shortfall is named, not hidden. This is the accounting a
  bankruptcy rule would have to carry into the core, where today the shared
  levy of `CoreHits` pays instead (`CoreFirmLives.alone_NEGATIVE` shows
  holders alone paying breaks equal returns).
- `power_witness` (**PROVED**): numbers for all three.

## NEGATIVE

- `uncapped_better_NEGATIVE` (**PROVED**, resting on
  `CoreFirmLives.better_firm_NEGATIVE` by name): without a cap, at any prices
  where the common technique breaks even, the better firm has profit without
  bound. So no equilibrium at the core's prices contains such a firm at a
  chosen size; either its technique spreads, its size is capped, or prices
  move.
- `price_taking_NEGATIVE` (**PROVED**): at the unit-cost price a firm with
  power over prices gains strictly by raising its price. The core's
  allocation is not one such a firm would carry out.

## Limits

- **PARTIAL / OPEN**: an equilibrium of the complete loop with such firms is
  not built here. What is proved is each piece's exact one-firm boundary and
  why the core's prices cannot simply be kept. Joining a capped better
  technique, price-setting firms, or firm debt with default to
  `CoreFirmLives.firm_loop` stays open, as does who bears a shortfall inside
  the loop (owners, lenders, or the levy).
- Demand `a - p` and one debt are the simplest forms. Nothing here decides
  how many such firms there are.
-/

namespace CoreFirmPower

open CoreSectors

/-- Profit of a firm whose technique is `q` times the common one, run at size
`t`, when the common technique at size one makes value `m` and breaks even. -/
def cappedProfit (q m t : ℝ) : ℝ := (q - 1) * m * t

/-- Profit of a firm setting price `p` against demand `a - p` at unit cost
`c`. -/
def priceProfit (a c p : ℝ) : ℝ := (p - c) * (a - p)

/-- What the owners of a firm with assets `V`, debt `D` and loss `L` are left
with. Never negative: they cannot lose more than they put in. -/
def equity (V D L : ℝ) : ℝ := max (V - L - D) 0

/-- What the lenders of that firm do not get back. -/
def shortfall (V D L : ℝ) : ℝ := max (D - (V - L)) 0

/-- **A capped better firm has a best plan (PROVED).** With technique
`q > 1`, value `m > 0` at size one for the common technique, and a size cap
`T`, profit rises with size and is best, and bounded, at the cap. -/
theorem capped_better_firm {q m T : ℝ} (hq : 1 < q) (hm : 0 < m) :
    ∀ t : ℝ, 0 ≤ t → t ≤ T → cappedProfit q m t ≤ cappedProfit q m T := by
  intro t _ ht
  unfold cappedProfit
  have h : (0 : ℝ) ≤ (q - 1) * m := by positivity
  exact mul_le_mul_of_nonneg_left ht h

/-- **NEGATIVE: an uncapped better firm (PROVED).** At any prices at which a
firm with the common technique breaks even, one firm with a better technique
kept to itself has profit without bound. This is
`CoreFirmLives.better_firm_NEGATIVE`, applied by name. -/
theorem uncapped_better_NEGATIVE {G : Type*} [Fintype G] [DecidableEq G]
    {N : Net G} (r : NetReg N) {g : G} {p pk pl pc : ℝ} {py : G → ℝ}
    {k l c : ℝ} {y : G → ℝ} (hk : 0 ≤ k) (hl : 0 ≤ l) (hc : 0 ≤ c)
    (hy : ∀ h, 0 ≤ y h)
    (heven : p * mk N g k l c y = pk * k + pl * l + pc * c + ∑ h, py h * y h)
    (hpos : 0 < p * mk N g k l c y) {q : ℝ} (hq : 1 < q) (B : ℝ) :
    ∃ (k' l' c' : ℝ) (y' : G → ℝ), 0 ≤ k' ∧ 0 ≤ l' ∧ 0 ≤ c' ∧
      (∀ h, 0 ≤ y' h) ∧
      B < p * (q * mk N g k' l' c' y')
        - (pk * k' + pl * l' + pc * c' + ∑ h, py h * y' h) :=
  CoreFirmLives.better_firm_NEGATIVE r hk hl hc hy heven hpos hq B

/-- **Power over prices (PROVED).** Against demand `a - p` at unit cost
`c < a`, the best price is `(a + c) / 2`: above unit cost, with positive
profit, selling less than the amount sold at the unit-cost price. -/
theorem price_power {a c : ℝ} (h : c < a) :
    (∀ p : ℝ, priceProfit a c p ≤ priceProfit a c ((a + c) / 2)) ∧
      c < (a + c) / 2 ∧ 0 < priceProfit a c ((a + c) / 2) ∧
      a - (a + c) / 2 < a - c := by
  refine ⟨fun p => ?_, by linarith, ?_, by linarith⟩
  · unfold priceProfit
    nlinarith [sq_nonneg (p - (a + c) / 2)]
  · unfold priceProfit
    nlinarith [sq_pos_of_pos (sub_pos.mpr h)]

/-- **NEGATIVE: price-taking is not best for a firm with power (PROVED).** At
the unit-cost price its profit is zero, and raising the price gains strictly.
So the core's allocation, where price is pinned to unit cost, is not one such
a firm would carry out. -/
theorem price_taking_NEGATIVE {a c : ℝ} (h : c < a) :
    priceProfit a c c = 0 ∧ priceProfit a c c < priceProfit a c ((a + c) / 2) := by
  refine ⟨by unfold priceProfit; ring, ?_⟩
  have h1 : priceProfit a c c = 0 := by unfold priceProfit; ring
  rw [h1]
  exact (price_power h).2.2.1

/-- **Bankruptcy books (PROVED).** Owners are left `equity V D L`, lenders
lose `shortfall V D L`, and the two never both bite: if the firm can pay,
the shortfall is zero; if it cannot, the owners are left nothing and the
shortfall is exactly the unpaid debt. Owners never lose more than they put
in. -/
theorem bankruptcy_books (V D L : ℝ) :
    0 ≤ equity V D L ∧ 0 ≤ shortfall V D L ∧
      (D ≤ V - L → shortfall V D L = 0 ∧ equity V D L = V - L - D) ∧
      (V - L < D → equity V D L = 0 ∧ shortfall V D L = D - (V - L)) := by
  unfold equity shortfall
  refine ⟨le_max_right _ _, le_max_right _ _, fun h => ?_, fun h => ?_⟩
  · exact ⟨max_eq_right (by linarith), max_eq_left (by linarith)⟩
  · exact ⟨max_eq_right (by linarith), max_eq_left (by linarith)⟩

/-- **Witness (PROVED).** Numbers: a firm twice as good, capped at size five
where size one makes value three, earns at most fifteen and earns it at the
cap. A price-setting firm with `a = 10`, `c = 2` does best at price six,
profit sixteen, selling four instead of eight. A firm with assets a hundred,
debt eighty and a loss of fifty leaves its owners nothing and its lenders
thirty short; with a loss of ten it pays in full and leaves ten. -/
theorem power_witness :
    (∀ t : ℝ, 0 ≤ t → t ≤ 5 → cappedProfit 2 3 t ≤ 15) ∧
      cappedProfit 2 3 5 = 15 ∧
      priceProfit 10 2 6 = 16 ∧
      (∀ p : ℝ, priceProfit 10 2 p ≤ 16) ∧
      equity 100 80 50 = 0 ∧ shortfall 100 80 50 = 30 ∧
      equity 100 80 10 = 10 ∧ shortfall 100 80 10 = 0 := by
  refine ⟨fun t ht0 ht => ?_, by unfold cappedProfit; norm_num,
    by unfold priceProfit; norm_num, fun p => ?_,
    by unfold equity; norm_num, by unfold shortfall; norm_num,
    by unfold equity; norm_num, by unfold shortfall; norm_num⟩
  · have h := capped_better_firm (q := 2) (m := 3) (T := 5) (by norm_num)
      (by norm_num) t ht0 ht
    unfold cappedProfit at h ⊢
    norm_num at h ⊢
    linarith
  · have h := (price_power (a := 10) (c := 2) (by norm_num)).1 p
    unfold priceProfit at h ⊢
    norm_num at h ⊢
    linarith

end CoreFirmPower

#print axioms CoreFirmPower.capped_better_firm
#print axioms CoreFirmPower.uncapped_better_NEGATIVE
#print axioms CoreFirmPower.price_power
#print axioms CoreFirmPower.price_taking_NEGATIVE
#print axioms CoreFirmPower.bankruptcy_books
#print axioms CoreFirmPower.power_witness
