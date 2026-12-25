/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreSectors

/-!
# Capital that starts in the wrong sectors

`CoreSectors.sector_loop` (**PROVED**, on main) gives the complete loop with a
named stock in each sector. Its stated limit is that the first stocks are
already in the best proportions: each stock is `CoreSectors.pK N g` times the
first capital. An economy that starts with its capital in the wrong sectors is
not covered there, and `CoreSectors.split_best` says no other split of the
inputs makes more final output.

This file follows the stocks themselves from a wrong start. New capital is put
where the best proportions say (`pK N g` of each date's new capital goes to
sector `g`, as in `CoreSectors.newCap`), and old stock wears at rate `δ`.

## Results

- `deviation` (**PROVED**): the gap between a sector's stock and its best
  share of all capital is multiplied by `1 - δ` each date, whatever the
  investment path is. After `t` dates it is `(1 - δ)^t` times the first gap.
- `deviation_tendsto` (**PROVED**): with any wear `0 < δ ≤ 1` the gap goes to
  zero. A wrong start is mended by wear plus new capital placed in the best
  proportions, at a known rate.
- `stocks_add_up` (**PROVED**): the stocks add up to all capital at every
  date, resting on `CoreSectors.parts` (`∑ g, pK N g = 1`) by name.
- `wrong_witness` (**PROVED**): yearly numbers on `CoreSectors.twoN`, whose
  best stocks are two thirds and one third of capital
  (`CoreSectors.twoN_parts`). Starting with one unit in each sector and
  capital held at two, the first sector's gap is `-(1/3) * (9/10)^t`.

## NEGATIVE

- `no_wear_NEGATIVE` (**PROVED**): with no wear and no new capital the gap
  never moves. A wrong start is not mended by time alone.
- `proportional_NEGATIVE` (**PROVED**): if each sector instead keeps its
  current share of capital, every share stays exactly where it started,
  wrong shares included. Placing new capital by current shares never mends
  the start; placing it by `pK` does.

## Limits

- **PARTIAL / OPEN**: this is the path of the stocks, not yet the complete
  loop from a wrong start. Prices, claims and votes while the stocks are out
  of proportion are not built here; in `CoreSectors` a claim on a stock pays
  one fixed part of output, which a wrong start breaks. Joining the
  transition to `CoreSectors.sector_loop`, to many goods (`CoreGoods`, where
  unlike parts and unlike baskets together are already OPEN) and to firms
  that enter and leave (`CoreFirmLives`) stays open.
- All stocks wear at one rate, as in `CoreSectors`. Unlike wear is its own
  NEGATIVE there (`CoreSectors.unlike_wear_NEGATIVE`).
-/

namespace CoreWrongSectors

open Finset Filter Topology
open CoreSectors

variable {G : Type*} [Fintype G] [DecidableEq G] {N : Net G}
variable {x : ℕ → G → ℝ} {K I : ℕ → ℝ} {δ : ℝ}

/-- **The gap from the best proportions (PROVED).** Stocks `x t g` wear at
rate `δ` and take `pK N g` of each date's new capital `I t`; all capital
`K t` wears and takes all of `I t`. Then each sector's gap from its best
share of capital shrinks by the factor `1 - δ` each date, for any investment
path. -/
theorem deviation
    (hx : ∀ t g, x (t + 1) g = (1 - δ) * x t g + pK N g * I t)
    (hK : ∀ t, K (t + 1) = (1 - δ) * K t + I t) (t : ℕ) (g : G) :
    x t g - pK N g * K t = (1 - δ) ^ t * (x 0 g - pK N g * K 0) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [hx t g, hK t, pow_succ]
    have : (1 - δ) * x t g + pK N g * I t - pK N g * ((1 - δ) * K t + I t)
        = (1 - δ) * (x t g - pK N g * K t) := by ring
    rw [this, ih]
    ring

/-- **A wrong start is mended (PROVED).** With wear `0 < δ ≤ 1` every
sector's gap from its best share of capital goes to zero. -/
theorem deviation_tendsto
    (hx : ∀ t g, x (t + 1) g = (1 - δ) * x t g + pK N g * I t)
    (hK : ∀ t, K (t + 1) = (1 - δ) * K t + I t)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (g : G) :
    Tendsto (fun t => x t g - pK N g * K t) atTop (nhds 0) := by
  have habs : |1 - δ| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  have h := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs).mul_const
    (x 0 g - pK N g * K 0)
  simp only [zero_mul] at h
  exact h.congr fun t => (deviation hx hK t g).symm

/-- **The stocks add up to capital (PROVED).** If they do at the first date
they do at every date, because the best proportions add up to one
(`CoreSectors.parts`). -/
theorem stocks_add_up [Nonempty G] (r : NetReg N) (hl : ∀ g, 0 < lam N g)
    (hx : ∀ t g, x (t + 1) g = (1 - δ) * x t g + pK N g * I t)
    (hK : ∀ t, K (t + 1) = (1 - δ) * K t + I t)
    (h0 : ∑ g, x 0 g = K 0) (t : ℕ) :
    ∑ g, x t g = K t := by
  have hp : ∑ g, pK N g = 1 := (parts r hl).2.2.2.1
  induction t with
  | zero => exact h0
  | succ t ih =>
    rw [hK t, ← ih]
    rw [sum_congr rfl fun g _ => hx t g, sum_add_distrib, ← mul_sum, ← sum_mul, hp]
    ring

/-- **NEGATIVE: no wear, no new capital, no mending (PROVED).** The gap from
the best proportions stays exactly where it started, for ever. -/
theorem no_wear_NEGATIVE
    (hx : ∀ t g, x (t + 1) g = (1 - 0) * x t g + pK N g * I t)
    (hK : ∀ t, K (t + 1) = (1 - 0) * K t + I t)
    (_hI : ∀ t, I t = 0) (t : ℕ) (g : G) :
    x t g - pK N g * K t = x 0 g - pK N g * K 0 := by
  rw [deviation hx hK t g]
  simp

omit [Fintype G] [DecidableEq G] in
/-- **NEGATIVE: new capital by current shares never mends (PROVED).** If each
sector's stock grows in the same proportion as all capital, its share of
capital is the same at every date, however wrong it started. -/
theorem proportional_NEGATIVE
    (hx : ∀ t g, x (t + 1) g = (K (t + 1) / K t) * x t g)
    (hK : ∀ t, K t ≠ 0) (t : ℕ) (g : G) :
    x t g / K t = x 0 g / K 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have he : (K (t + 1) / K t * x t g) / K (t + 1) = x t g / K t := by
      field_simp [hK t, hK (t + 1)]
    rw [hx t g, he]
    exact ih

/-- **Witness (PROVED).** On `CoreSectors.twoN` the best stocks are two
thirds and one third of capital (`CoreSectors.twoN_parts`). Start instead
with one unit in each sector, capital held at two, wear a tenth a year and
new capital a fifth a year placed by the best proportions. The first
sector's gap is `-(1/3) * (9/10)^t`: wrong at the start, mended at a known
rate, and the stocks add up to capital at every date. -/
theorem wrong_witness :
    ∃ (x : ℕ → Fin 2 → ℝ) (K I : ℕ → ℝ),
      (∀ t g, x (t + 1) g = (1 - 1 / 10) * x t g + pK twoN g * I t) ∧
      (∀ t, K (t + 1) = (1 - 1 / 10) * K t + I t) ∧
      (∀ t, x t 0 - pK twoN 0 * K t = -(1 / 3) * (9 / 10 : ℝ) ^ t) ∧
      (∀ t, ∑ g, x t g = K t) ∧
      x 0 0 - pK twoN 0 * K 0 ≠ 0 := by
  refine ⟨fun t g => (9 / 10 : ℝ) ^ t * ![1, 1] g
      + (1 - (9 / 10 : ℝ) ^ t) * (pK twoN g * 2),
    fun _ => 2, fun _ => 1 / 5, ?_, ?_, ?_, ?_, ?_⟩
  · intro t g
    show (9 / 10 : ℝ) ^ (t + 1) * ![1, 1] g
        + (1 - (9 / 10 : ℝ) ^ (t + 1)) * (pK twoN g * 2)
      = (1 - 1 / 10) * ((9 / 10 : ℝ) ^ t * ![1, 1] g
        + (1 - (9 / 10 : ℝ) ^ t) * (pK twoN g * 2)) + pK twoN g * (1 / 5)
    rw [pow_succ]
    ring
  · intro t
    norm_num
  · intro t
    have hp : pK twoN 0 = 2 / 3 := twoN_parts.2.2.2.1
    show (9 / 10 : ℝ) ^ t * ![1, 1] 0
        + (1 - (9 / 10 : ℝ) ^ t) * (pK twoN 0 * 2) - pK twoN 0 * 2
      = -(1 / 3) * (9 / 10 : ℝ) ^ t
    rw [hp]
    norm_num [Matrix.cons_val_zero]
    ring
  · intro t
    have hp : ∑ g, pK twoN g = 1 := (parts twoN_reg twoN_pos).2.2.2.1
    show ∑ g, ((9 / 10 : ℝ) ^ t * ![1, 1] g
        + (1 - (9 / 10 : ℝ) ^ t) * (pK twoN g * 2)) = 2
    have h1 : ∑ i, ![1, 1] i = 2 := by norm_num [Fin.sum_univ_two]
    have h2 : ∑ i, pK twoN i * 2 = 2 := by rw [← sum_mul, hp]; norm_num
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    simp only [h1, h2]
    ring
  · have hp : pK twoN 0 = 2 / 3 := twoN_parts.2.2.2.1
    show (9 / 10 : ℝ) ^ 0 * ![1, 1] 0
        + (1 - (9 / 10 : ℝ) ^ 0) * (pK twoN 0 * 2) - pK twoN 0 * 2 ≠ 0
    rw [hp]
    norm_num

end CoreWrongSectors

#print axioms CoreWrongSectors.deviation
#print axioms CoreWrongSectors.deviation_tendsto
#print axioms CoreWrongSectors.stocks_add_up
#print axioms CoreWrongSectors.no_wear_NEGATIVE
#print axioms CoreWrongSectors.proportional_NEGATIVE
#print axioms CoreWrongSectors.wrong_witness
