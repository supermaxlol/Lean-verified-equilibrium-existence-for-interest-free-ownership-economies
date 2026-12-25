/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreFirms
import HawkinsSimon
import CompleteLoopVoteTreeWitness
import CoreReads

/-!
# Named stocks of capital in sectors that use each other's goods

**Status: PROVED.**

Each sector has its own stock of capital, its own labour and compute, and uses goods of
other sectors. Each household owns a part of each stock. The core says only that all
claims add up to all capital. This file says which stock each claim is on, and what
happens to it.

## PROVED

- `gross_made`, `gross_used`, `final_gross`: what every sector makes and uses, and what
  comes out as the final good. All together it is the core's technology.
- `split_best`: no other split of capital, labour, compute and goods makes more.
- `no_sector_profit`: no firm of any size in any sector makes a profit.
- `sector_node`: at a node of the core each stock is owned in full by named households. It
  rolls on as the old stock less its wear and the new capital put there. New claims on a
  stock equal its new capital. Wear falls on the owners of that stock, by share. After a
  failed repair nobody takes up new claims on any stock.
- `separate_claims`: a household that may hold any claims on the stocks it likes can do no
  better than hold them in the stocks' own proportions.
- `sector_loop`: the complete loop with no last date and all of this at every node.
- `sector_witness`: yearly numbers, two unlike sectors, real cuts and a closure.
- `price_moves`: prices of the sectors' goods move with capital.

## Why stocks can stay where they were put

A sector spends fixed parts of its sales on capital, labour, compute and goods. So the
best stocks are the same parts of capital at every date (`pK`). The stock a sector needs
at the next date is known today, whatever the shock, and no stock has to move.

## NEGATIVE

- `unlike_wear_NEGATIVE`: let one stock wear faster, with everything else as it is. Then
  no plan that holds both stocks is best, and the pool's split is not what owners would
  choose.

## Limits

- All stocks wear at one rate. Stocks with unlike wear need another split, which moves with
  capital, and a claim on capital that no longer pays one fixed part of output. OPEN.
- The first stocks are already in the best proportions (a stock is `pK` times the first
  capital). An economy that starts with its capital in the wrong sectors is not covered.
- No shock hits one stock alone. Losses in this file are wear, and the levy.
- When people eat capital, all stocks shrink by the same part. A stock that is not wanted
  turns back into the final good at par.
- All sectors' goods go into one final good. Unlike baskets are in `CoreGoods`.
- There is no price between claims on two stocks: they return the same, so it is one.
- Sectors spend fixed parts of sales on inputs, and hours are fixed.
- No sector enters or leaves.
-/

namespace CoreSectors

open Finset CoreFirms
open HawkinsSimon (Productive)

/-! ## A firm with any number of inputs -/

/-- **No profit with any inputs (PROVED).** Each input is paid its part `w i` of the
value made. Then no firm of any size makes more than its costs. -/
theorem cd_costs {ι : Type*} [Fintype ι] {w X x : ι → ℝ} {B : ℝ} (hB : 0 < B) (hw : ∀ i, 0 ≤ w i)
    (h1 : ∑ i, w i = 1) (hX : ∀ i, 0 < X i) (hx : ∀ i, 0 ≤ x i) :
    B * ∏ i, x i ^ w i ≤ ∑ i, w i * (B * ∏ i, X i ^ w i) / X i * x i := by
  have h := Real.geom_mean_le_arith_mean_weighted univ w (fun i => x i / X i) (fun i _ => hw i) h1
    fun i _ => div_nonneg (hx i) (hX i).le
  have hP : 0 < ∏ i, X i ^ w i := prod_pos fun i _ => Real.rpow_pos_of_pos (hX i) _
  have e : ∏ i, (x i / X i) ^ w i = (∏ i, x i ^ w i) / ∏ i, X i ^ w i := by
    rw [← prod_div_distrib]
    exact prod_congr rfl fun i _ => Real.div_rpow (hx i) (hX i).le _
  rw [e, div_le_iff₀ hP] at h
  refine (mul_le_mul_of_nonneg_left h hB.le).trans (le_of_eq ?_)
  rw [sum_mul, mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-! ## The network -/

variable {G : Type*} [Fintype G] [DecidableEq G]

/-- **Sectors that use each other's goods.** Sector `h` makes its good from
capital, labour, compute and goods of other sectors. `M g h` is the part of its
value that it spends on good `g`. The final good is put together from the
sectors' goods with parts `θ`. -/
structure Net (G : Type*) where
  A : G → ℝ
  α : G → ℝ
  ω : G → ℝ
  γ : G → ℝ
  M : Matrix G G ℝ
  θ : G → ℝ

/-- What the parts have to meet. They differ between sectors. -/
structure NetReg (N : Net G) : Prop where
  A_pos : ∀ h, 0 < N.A h
  α_pos : ∀ h, 0 < N.α h
  ω_pos : ∀ h, 0 < N.ω h
  γ_pos : ∀ h, 0 < N.γ h
  M_nonneg : ∀ g h, 0 ≤ N.M g h
  one : ∀ h, N.α h + N.ω h + N.γ h + ∑ g, N.M g h = 1
  θ_nonneg : ∀ g, 0 ≤ N.θ g
  θ_sum : ∑ g, N.θ g = 1

/-- What a sector makes. -/
noncomputable def mk (N : Net G) (h : G) (k l c : ℝ) (z : G → ℝ) : ℝ :=
  N.A h * (k ^ N.α h * l ^ N.ω h * c ^ N.γ h * ∏ g, z g ^ N.M g h)

/-- What each sector sells, as a part of output: to the final good and to the
sectors that use its good. -/
noncomputable def lam (N : Net G) : G → ℝ := (1 - N.M)⁻¹.mulVec N.θ

/-- Capital's, labour's and compute's part of output. -/
noncomputable def sα (N : Net G) : ℝ := ∑ h, lam N h * N.α h
noncomputable def sω (N : Net G) : ℝ := ∑ h, lam N h * N.ω h
noncomputable def sγ (N : Net G) : ℝ := ∑ h, lam N h * N.γ h

/-- The part of each factor that a sector holds. -/
noncomputable def pK (N : Net G) (h : G) : ℝ := lam N h * N.α h / sα N
noncomputable def pL (N : Net G) (h : G) : ℝ := lam N h * N.ω h / sω N
noncomputable def pC (N : Net G) (h : G) : ℝ := lam N h * N.γ h / sγ N

/-- The part of good `g` that sector `h` uses up. -/
noncomputable def pM (N : Net G) (g h : G) : ℝ := N.M g h * lam N h / lam N g

/-- The logarithm of what does not depend on goods from other sectors. -/
noncomputable def uu (N : Net G) (K L C : ℝ) (h : G) : ℝ :=
  Real.log (N.A h) + N.α h * Real.log (pK N h * K) + N.ω h * Real.log (pL N h * L)
    + N.γ h * Real.log (pC N h * C) + ∑ g, N.M g h * Real.log (pM N g h)

/-- What each sector makes when the economy has `K`, `L` and `C`. -/
noncomputable def gross (N : Net G) (K L C : ℝ) (h : G) : ℝ :=
  Real.exp ((1 - N.M.transpose)⁻¹.mulVec (uu N K L C) h)

/-- What each sector's good gives to the final good. -/
noncomputable def toFinal (N : Net G) (K L C : ℝ) (g : G) : ℝ := N.θ g / lam N g * gross N K L C g

/-- What sector `h` uses of good `g`. -/
noncomputable def inter (N : Net G) (K L C : ℝ) (g h : G) : ℝ := pM N g h * gross N K L C g

/-- The level of the whole network's production function. -/
noncomputable def lvl (N : Net G) : ℝ :=
  Real.exp (∑ g, N.θ g * Real.log (N.θ g / lam N g) + ∑ h, lam N h * uu N 1 1 1 h)

section Facts

variable {N : Net G} (r : NetReg N)
include r

omit [DecidableEq G] in
theorem prodT : Productive N.M.transpose := by
  refine ⟨fun i j => r.M_nonneg j i, fun _ => 1, fun _ => one_pos, fun h => ?_⟩
  have := r.one h
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_one]
  linarith [r.α_pos h, r.ω_pos h, r.γ_pos h]

theorem prodM : Productive N.M := by
  simpa using HawkinsSimon.productive_transpose (prodT r)

theorem lam_nonneg (g : G) : 0 ≤ lam N g :=
  HawkinsSimon.inv_mulVec_nonneg (prodM r) r.θ_nonneg g

/-- **Each good is sold to the final good and to other sectors (PROVED).** -/
theorem lam_eq (g : G) : lam N g = ∑ h, N.M g h * lam N h + N.θ g := by
  have h := congrFun (HawkinsSimon.one_sub_mulVec_inv (prodM r) N.θ) g
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h
  have h' : lam N g - ∑ h, N.M g h * lam N h = N.θ g := h
  linarith

/-- The weights are the only ones that add up. -/
theorem lam_unique {l : G → ℝ} (h : ∀ g, l g = ∑ h, N.M g h * l h + N.θ g) : lam N = l := by
  have e : (1 - N.M).mulVec l = N.θ := by
    funext g
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    show l g - ∑ h, N.M g h * l h = N.θ g
    linarith [h g]
  apply Matrix.mulVec_injective_iff_isUnit.mpr (HawkinsSimon.isUnit_one_sub (prodM r))
  show (1 - N.M).mulVec ((1 - N.M)⁻¹.mulVec N.θ) = (1 - N.M).mulVec l
  rw [HawkinsSimon.one_sub_mulVec_inv (prodM r), e]

/-- **The factors' parts add up to one (PROVED).** -/
theorem shares_one : sα N + sω N + sγ N = 1 := by
  have h1 : ∑ h, lam N h = ∑ h, lam N h * ∑ g, N.M g h + 1 := by
    rw [← r.θ_sum]
    calc ∑ g, lam N g = ∑ g, (∑ h, N.M g h * lam N h + N.θ g) :=
          sum_congr rfl fun g _ => lam_eq r g
      _ = _ := by
          rw [sum_add_distrib, sum_comm]
          congr 1
          exact sum_congr rfl fun h _ => by rw [mul_sum]; exact sum_congr rfl fun g _ => by ring
  have h2 : ∑ h, lam N h = ∑ h, (lam N h * N.α h + lam N h * N.ω h + lam N h * N.γ h
      + lam N h * ∑ g, N.M g h) := sum_congr rfl fun h _ => by
    rw [← mul_add, ← mul_add, ← mul_add, r.one h, mul_one]
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib] at h2
  unfold sα sω sγ
  linarith

/-- Prices of what is made, seen from the goods and from the sectors. -/
theorem duality (u : G → ℝ) :
    ∑ g, N.θ g * (1 - N.M.transpose)⁻¹.mulVec u g = ∑ h, lam N h * u h := by
  set ξ := (1 - N.M.transpose)⁻¹.mulVec u with hξ
  have h : ∀ h, ξ h = ∑ g, N.M g h * ξ g + u h := fun h => by
    have := congrFun (HawkinsSimon.one_sub_mulVec_inv (prodT r) u) h
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at this
    have h' : ξ h - ∑ g, N.M g h * ξ g = u h := this
    linarith
  have h1 : ∑ h, lam N h * ξ h = ∑ h, lam N h * (∑ g, N.M g h * ξ g) + ∑ h, lam N h * u h := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun k _ => by rw [← mul_add, ← h k]
  have h2 : ∑ g, lam N g * ξ g = ∑ g, (∑ h, N.M g h * lam N h) * ξ g + ∑ g, N.θ g * ξ g := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun g _ => by rw [← add_mul, ← lam_eq r g]
  have h3 : ∑ h, lam N h * (∑ g, N.M g h * ξ g) = ∑ g, (∑ h, N.M g h * lam N h) * ξ g := by
    simp only [mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun g _ => sum_congr rfl fun h _ => by ring
  linarith

variable (hl : ∀ g, 0 < lam N g)
include hl

theorem sα_pos [Nonempty G] : 0 < sα N :=
  sum_pos (fun h _ => mul_pos (hl h) (r.α_pos h)) univ_nonempty
theorem sω_pos [Nonempty G] : 0 < sω N :=
  sum_pos (fun h _ => mul_pos (hl h) (r.ω_pos h)) univ_nonempty
theorem sγ_pos [Nonempty G] : 0 < sγ N :=
  sum_pos (fun h _ => mul_pos (hl h) (r.γ_pos h)) univ_nonempty

theorem parts [Nonempty G] : (∀ h, 0 < pK N h) ∧ (∀ h, 0 < pL N h) ∧ (∀ h, 0 < pC N h) ∧
    ∑ h, pK N h = 1 ∧ ∑ h, pL N h = 1 ∧ ∑ h, pC N h = 1 := by
  have a := sα_pos r hl
  have b := sω_pos r hl
  have c := sγ_pos r hl
  refine ⟨fun h => div_pos (mul_pos (hl h) (r.α_pos h)) a,
    fun h => div_pos (mul_pos (hl h) (r.ω_pos h)) b,
    fun h => div_pos (mul_pos (hl h) (r.γ_pos h)) c, ?_, ?_, ?_⟩
  · unfold pK; rw [← sum_div]; exact div_self a.ne'
  · unfold pL; rw [← sum_div]; exact div_self b.ne'
  · unfold pC; rw [← sum_div]; exact div_self c.ne'

omit r hl in
theorem gross_pos (N : Net G) (K L C : ℝ) (h : G) : 0 < gross N K L C h := Real.exp_pos _

/-- **Each good is used up by the sectors that need it and by the final good
(PROVED).** -/
theorem gross_used (K L C : ℝ) (g : G) :
    gross N K L C g = ∑ h, inter N K L C g h + toFinal N K L C g := by
  unfold inter toFinal pM
  rw [← sum_mul, ← add_mul, ← sum_div, ← add_div, ← lam_eq r g, div_self (hl g).ne', one_mul]

theorem inter_nonneg (K L C : ℝ) (g h : G) : 0 ≤ inter N K L C g h :=
  mul_nonneg (div_nonneg (mul_nonneg (r.M_nonneg g h) (hl h).le) (hl g).le) (gross_pos N _ _ _ g).le

omit r hl [Fintype G] [DecidableEq G] in
theorem log_part {w z : ℝ} (h : 0 < z ∨ w = 0) : Real.log (z ^ w) = w * Real.log z := by
  rcases h with h | h
  · exact Real.log_rpow h w
  · rw [h]; simp

theorem inter_pos (K L C : ℝ) (g h : G) : 0 < inter N K L C g h ∨ N.M g h = 0 := by
  rcases (r.M_nonneg g h).eq_or_lt with e | e
  · exact .inr e.symm
  · exact .inl (mul_pos (div_pos (mul_pos e (hl h)) (hl g)) (gross_pos N _ _ _ g))

/-- **What each sector makes is what its inputs give (PROVED).** -/
theorem gross_made [Nonempty G] {K L C : ℝ} (hK : 0 < K) (hL : 0 < L) (hC : 0 < C) (h : G) :
    gross N K L C h = mk N h (pK N h * K) (pL N h * L) (pC N h * C) fun g => inter N K L C g h := by
  obtain ⟨a, b, c, -⟩ := parts r hl
  have k0 := mul_pos (a h) hK
  have l0 := mul_pos (b h) hL
  have c0 := mul_pos (c h) hC
  have hz : ∀ g, 0 < inter N K L C g h ^ N.M g h := fun g => by
    rcases inter_pos r hl K L C g h with e | e
    · exact Real.rpow_pos_of_pos e _
    · rw [e, Real.rpow_zero]; exact one_pos
  have hP : 0 < ∏ g, inter N K L C g h ^ N.M g h := prod_pos fun g _ => hz g
  have k1 := Real.rpow_pos_of_pos k0 (N.α h)
  have l1 := Real.rpow_pos_of_pos l0 (N.ω h)
  have c1 := Real.rpow_pos_of_pos c0 (N.γ h)
  have hR : 0 < mk N h (pK N h * K) (pL N h * L) (pC N h * C) fun g => inter N K L C g h :=
    mul_pos (r.A_pos h) (mul_pos (mul_pos (mul_pos k1 l1) c1) hP)
  refine Real.log_injOn_pos (gross_pos N K L C h) hR ?_
  unfold mk
  rw [Real.log_mul (r.A_pos h).ne' (mul_pos (mul_pos (mul_pos k1 l1) c1) hP).ne',
    Real.log_mul (mul_pos (mul_pos k1 l1) c1).ne' hP.ne', Real.log_mul (mul_pos k1 l1).ne' c1.ne',
    Real.log_mul k1.ne' l1.ne', Real.log_rpow k0, Real.log_rpow l0, Real.log_rpow c0,
    Real.log_prod fun g _ => (hz g).ne']
  have e1 : ∀ g, Real.log (inter N K L C g h ^ N.M g h)
      = N.M g h * Real.log (pM N g h) + N.M g h * Real.log (gross N K L C g) := fun g => by
    rw [log_part (inter_pos r hl K L C g h)]
    rcases (r.M_nonneg g h).eq_or_lt with e | e
    · rw [← e]; ring
    · unfold inter
      rw [Real.log_mul (show 0 < pM N g h from div_pos (mul_pos e (hl h)) (hl g)).ne'
        (gross_pos N _ _ _ g).ne', mul_add]
  simp only [e1]
  rw [sum_add_distrib]
  have h2 := congrFun (HawkinsSimon.one_sub_mulVec_inv (prodT r) (uu N K L C)) h
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h2
  have h3 : Real.log (gross N K L C h) - ∑ g, N.M g h * Real.log (gross N K L C g) = uu N K L C h := by
    unfold gross; simp only [Real.log_exp]; exact h2
  unfold uu at h3
  linarith

/-- **The network makes what one production function makes (PROVED).** Its parts
are those of `sα`, `sω` and `sγ`, and its level does not depend on the inputs. -/
theorem final_gross [Nonempty G] {K L C : ℝ} (hK : 0 < K) (hL : 0 < L) (hC : 0 < C) :
    final N.θ (toFinal N K L C) = make (lvl N) (sα N) (sω N) (sγ N) K L C := by
  obtain ⟨a, b, c, -⟩ := parts r hl
  have hz : ∀ g, 0 < toFinal N K L C g ∨ N.θ g = 0 := fun g => by
    rcases (r.θ_nonneg g).eq_or_lt with e | e
    · exact .inr e.symm
    · exact .inl (mul_pos (div_pos e (hl g)) (gross_pos N _ _ _ g))
  have hz' : ∀ g, 0 < toFinal N K L C g ^ N.θ g := fun g => by
    rcases hz g with e | e
    · exact Real.rpow_pos_of_pos e _
    · rw [e, Real.rpow_zero]; exact one_pos
  have k1 := Real.rpow_pos_of_pos hK (sα N)
  have l1 := Real.rpow_pos_of_pos hL (sω N)
  have c1 := Real.rpow_pos_of_pos hC (sγ N)
  have hv : 0 < lvl N := Real.exp_pos _
  refine Real.log_injOn_pos (prod_pos fun g _ => hz' g)
    (mul_pos hv (mul_pos (mul_pos k1 l1) c1)) ?_
  unfold make
  rw [Real.log_prod fun g _ => (hz' g).ne', Real.log_mul hv.ne' (mul_pos (mul_pos k1 l1) c1).ne',
    Real.log_mul (mul_pos k1 l1).ne' c1.ne', Real.log_mul k1.ne' l1.ne', Real.log_rpow hK,
    Real.log_rpow hL, Real.log_rpow hC]
  have e1 : ∀ g, Real.log (toFinal N K L C g ^ N.θ g)
      = N.θ g * Real.log (N.θ g / lam N g)
        + N.θ g * (1 - N.M.transpose)⁻¹.mulVec (uu N K L C) g := fun g => by
    rw [log_part (hz g)]
    rcases (r.θ_nonneg g).eq_or_lt with e | e
    · rw [← e]; ring
    · unfold toFinal gross
      rw [Real.log_mul (div_pos e (hl g)).ne' (Real.exp_pos _).ne', Real.log_exp, mul_add]
  simp only [e1]
  rw [sum_add_distrib, duality r]
  have e2 : ∀ h, lam N h * uu N K L C h = lam N h * uu N 1 1 1 h
      + (lam N h * N.α h * Real.log K + lam N h * N.ω h * Real.log L
        + lam N h * N.γ h * Real.log C) := fun h => by
    unfold uu
    rw [Real.log_mul (a h).ne' hK.ne', Real.log_mul (b h).ne' hL.ne', Real.log_mul (c h).ne' hC.ne']
    simp only [mul_one]; ring
  simp only [e2]
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_mul]
  unfold lvl; rw [Real.log_exp]
  unfold sα sω sγ
  ring

/-! ## Prices, firms and the best split -/

omit r hl in
/-- The price of good `g`, in units of the final good, when output is `Y`. -/
noncomputable def price (N : Net G) (Y K L C : ℝ) (g : G) : ℝ := lam N g * Y / gross N K L C g

/-- **No firm of any size makes a profit in any sector (PROVED).** Capital, labour
and compute are paid their parts of output `Y`, and goods their price. The sectors'
own inputs break even. -/
theorem no_sector_profit [Nonempty G] {Y K L C : ℝ} (hY : 0 < Y) (hK : 0 < K) (hL : 0 < L)
    (hC : 0 < C) (h : G) :
    (∀ (k l c : ℝ) (z : G → ℝ), 0 ≤ k → 0 ≤ l → 0 ≤ c → (∀ g, 0 ≤ z g) →
      price N Y K L C h * mk N h k l c z
        ≤ sα N * Y / K * k + sω N * Y / L * l + sγ N * Y / C * c + ∑ g, price N Y K L C g * z g) ∧
    price N Y K L C h * gross N K L C h
      = sα N * Y / K * (pK N h * K) + sω N * Y / L * (pL N h * L) + sγ N * Y / C * (pC N h * C)
        + ∑ g, price N Y K L C g * inter N K L C g h := by
  obtain ⟨a, b, c0, -⟩ := parts r hl
  have pa := sα_pos r hl
  have pb := sω_pos r hl
  have pc := sγ_pos r hl
  have hx := gross_pos N K L C h
  have hp : ∀ g, 0 < price N Y K L C g := fun g => div_pos (mul_pos (hl g) hY) (gross_pos N _ _ _ g)
  have epx : price N Y K L C h * gross N K L C h = lam N h * Y := div_mul_cancel₀ _ hx.ne'
  -- an input that is not needed is given a unit in the comparison
  set Z : G → ℝ := fun g => if N.M g h = 0 then 1 else inter N K L C g h with hZ
  have hZ0 : ∀ g, 0 < Z g := fun g => by
    rw [hZ]; dsimp only
    split_ifs with e
    · exact one_pos
    · exact (inter_pos r hl K L C g h).resolve_right e
  have hZp : ∏ g, Z g ^ N.M g h = ∏ g, inter N K L C g h ^ N.M g h :=
    prod_congr rfl fun g _ => by
      rw [hZ]; dsimp only
      split_ifs with e
      · rw [e, Real.rpow_zero, Real.rpow_zero]
      · rfl
  constructor
  · intro k l c z hk hl' hc hz
    let w : Option (Option (Option G)) → ℝ := fun i => match i with
      | none => N.α h
      | some none => N.ω h
      | some (some none) => N.γ h
      | some (some (some g)) => N.M g h
    let X : Option (Option (Option G)) → ℝ := fun i => match i with
      | none => pK N h * K
      | some none => pL N h * L
      | some (some none) => pC N h * C
      | some (some (some g)) => Z g
    let x : Option (Option (Option G)) → ℝ := fun i => match i with
      | none => k
      | some none => l
      | some (some none) => c
      | some (some (some g)) => z g
    have h1 := cd_costs (w := w) (X := X) (x := x) (B := price N Y K L C h * N.A h)
      (mul_pos (hp h) (r.A_pos h))
      (fun i => by
        rcases i with _ | _ | _ | g
        exacts [(r.α_pos h).le, (r.ω_pos h).le, (r.γ_pos h).le, r.M_nonneg g h])
      (by
        simp only [Fintype.sum_option, w]
        linarith [r.one h])
      (fun i => by
        rcases i with _ | _ | _ | g
        exacts [mul_pos (a h) hK, mul_pos (b h) hL, mul_pos (c0 h) hC, hZ0 g])
      (fun i => by
        rcases i with _ | _ | _ | g
        exacts [hk, hl', hc, hz g])
    have hB : price N Y K L C h * N.A h * ∏ i, X i ^ w i = lam N h * Y := by
      rw [← epx, gross_made r hl hK hL hC h]
      simp only [Fintype.prod_option, X, w, hZp]
      unfold mk; ring
    rw [hB] at h1
    simp only [Fintype.sum_option, Fintype.prod_option, X, w, x] at h1
    have e0 : price N Y K L C h * mk N h k l c z
        = price N Y K L C h * N.A h * (k ^ N.α h * (l ^ N.ω h * (c ^ N.γ h * ∏ g, z g ^ N.M g h))) := by
      unfold mk; ring
    rw [e0]
    refine h1.trans ?_
    have e1 : N.α h * (lam N h * Y) / (pK N h * K) = sα N * Y / K := by
      unfold pK; have := hl h; have := r.α_pos h; field_simp
    have e2 : N.ω h * (lam N h * Y) / (pL N h * L) = sω N * Y / L := by
      unfold pL; have := hl h; have := r.ω_pos h; field_simp
    have e3 : N.γ h * (lam N h * Y) / (pC N h * C) = sγ N * Y / C := by
      unfold pC; have := hl h; have := r.γ_pos h; field_simp
    have e4 : ∀ g, N.M g h * (lam N h * Y) / Z g * z g ≤ price N Y K L C g * z g := fun g => by
      refine mul_le_mul_of_nonneg_right ?_ (hz g)
      rw [hZ]; dsimp only
      split_ifs with e
      · rw [e]; simpa using (hp g).le
      · refine le_of_eq ?_
        have h2 := hl h
        have h3 := hl g
        have h4 := gross_pos N K L C g
        unfold inter pM price; field_simp
    rw [e1, e2, e3]
    linarith [sum_le_sum fun g (_ : g ∈ univ) => e4 g]
  · rw [epx]
    have e1 : sα N * Y / K * (pK N h * K) = lam N h * N.α h * Y := by unfold pK; field_simp
    have e2 : sω N * Y / L * (pL N h * L) = lam N h * N.ω h * Y := by unfold pL; field_simp
    have e3 : sγ N * Y / C * (pC N h * C) = lam N h * N.γ h * Y := by unfold pC; field_simp
    have e4 : ∀ g, price N Y K L C g * inter N K L C g h = N.M g h * (lam N h * Y) := fun g => by
      have h3 := hl g
      have h4 := gross_pos N K L C g
      unfold inter pM price; field_simp
    simp only [e4]
    rw [e1, e2, e3, ← sum_mul]
    linear_combination (-(lam N h * Y)) * r.one h

/-- **The maker of the final good breaks even, and no other bundle is worth more
than it costs (PROVED).** -/
theorem final_costs (K L C : ℝ) :
    (∀ y : G → ℝ, (∀ g, 0 ≤ y g) →
      final N.θ y ≤ ∑ g, price N (final N.θ (toFinal N K L C)) K L C g * y g) ∧
    ∑ g, price N (final N.θ (toFinal N K L C)) K L C g * toFinal N K L C g
      = final N.θ (toFinal N K L C) := by
  set Y := final N.θ (toFinal N K L C) with hYd
  have hz : ∀ g, 0 < toFinal N K L C g ∨ N.θ g = 0 := fun g => by
    rcases (r.θ_nonneg g).eq_or_lt with e | e
    · exact .inr e.symm
    · exact .inl (mul_pos (div_pos e (hl g)) (gross_pos N _ _ _ g))
  have hY : 0 < Y := prod_pos fun g _ => by
    rcases hz g with e | e
    · exact Real.rpow_pos_of_pos e _
    · rw [e, Real.rpow_zero]; exact one_pos
  set Z : G → ℝ := fun g => if N.θ g = 0 then 1 else toFinal N K L C g with hZ
  have hZp : ∏ g, Z g ^ N.θ g = Y := prod_congr rfl fun g _ => by
    rw [hZ]; dsimp only
    split_ifs with e
    · rw [e, Real.rpow_zero, Real.rpow_zero]
    · rfl
  constructor
  · intro y hy
    have h1 := cd_costs (w := N.θ) (X := Z) (x := y) one_pos r.θ_nonneg r.θ_sum (fun g => by
      rw [hZ]; dsimp only
      split_ifs with e
      · exact one_pos
      · exact (hz g).resolve_right e) hy
    rw [one_mul, one_mul, hZp] at h1
    refine h1.trans (sum_le_sum fun g _ => mul_le_mul_of_nonneg_right ?_ (hy g))
    have h3 := hl g
    have h4 := gross_pos N K L C g
    rw [hZ]; dsimp only
    split_ifs with e
    · rw [e]; simp only [zero_mul, zero_div]
      exact (div_pos (mul_pos h3 hY) h4).le
    · refine le_of_eq ?_
      unfold toFinal price; field_simp
  · have e : ∀ g, price N Y K L C g * toFinal N K L C g = N.θ g * Y := fun g => by
      have h3 := hl g
      have h4 := gross_pos N K L C g
      unfold toFinal price; field_simp
    simp only [e]
    rw [← sum_mul, r.θ_sum, one_mul]

/-- **No other split of the same totals makes more (PROVED).** Take any stocks,
labour, compute and goods in the sectors, with totals within `K`, `L` and `C`, and
goods used up within what is made. The final good is at most the network's. -/
theorem split_best [Nonempty G] {K L C : ℝ} (hK : 0 < K) (hL : 0 < L) (hC : 0 < C)
    {k l c y : G → ℝ} {z : G → G → ℝ} (hk : ∀ h, 0 ≤ k h) (hl' : ∀ h, 0 ≤ l h)
    (hc : ∀ h, 0 ≤ c h) (hz : ∀ g h, 0 ≤ z g h) (hy : ∀ g, 0 ≤ y g) (sk : ∑ h, k h ≤ K)
    (sl : ∑ h, l h ≤ L) (sc : ∑ h, c h ≤ C)
    (hg : ∀ g, ∑ h, z g h + y g ≤ mk N g (k g) (l g) (c g) fun i => z i g) :
    final N.θ y ≤ final N.θ (toFinal N K L C) := by
  obtain ⟨hf, he⟩ := final_costs r hl K L C
  set Y := final N.θ (toFinal N K L C) with hYd
  have hY : 0 < Y := by
    rw [hYd, final_gross r hl hK hL hC]
    exact mul_pos (Real.exp_pos _) (mul_pos (mul_pos (Real.rpow_pos_of_pos hK _)
      (Real.rpow_pos_of_pos hL _)) (Real.rpow_pos_of_pos hC _))
  set p := price N Y K L C with hpd
  have hp : ∀ g, 0 ≤ p g := fun g => (div_pos (mul_pos (hl g) hY) (gross_pos N _ _ _ g)).le
  have h1 : ∑ g, p g * y g ≤ ∑ g, (p g * (mk N g (k g) (l g) (c g) fun i => z i g)
      - p g * ∑ h, z g h) := sum_le_sum fun g _ => by
    have := mul_le_mul_of_nonneg_left (hg g) (hp g)
    linarith
  have h2 : ∑ h, p h * (mk N h (k h) (l h) (c h) fun i => z i h)
      ≤ ∑ h, (sα N * Y / K * k h + sω N * Y / L * l h + sγ N * Y / C * c h + ∑ g, p g * z g h) :=
    sum_le_sum fun h _ => (no_sector_profit r hl hY hK hL hC h).1 _ _ _ _ (hk h) (hl' h) (hc h)
      fun g => hz g h
  rw [sum_sub_distrib] at h1
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at h2
  have h3 : ∑ h, ∑ g, p g * z g h = ∑ g, p g * ∑ h, z g h := by
    rw [sum_comm]; exact sum_congr rfl fun g _ => (mul_sum _ _ _).symm
  have q1 := mul_le_mul_of_nonneg_left sk (div_pos (mul_pos (sα_pos r hl) hY) hK).le
  have q2 := mul_le_mul_of_nonneg_left sl (div_pos (mul_pos (sω_pos r hl) hY) hL).le
  have q3 := mul_le_mul_of_nonneg_left sc (div_pos (mul_pos (sγ_pos r hl) hY) hC).le
  rw [div_mul_cancel₀ _ hK.ne'] at q1
  rw [div_mul_cancel₀ _ hL.ne'] at q2
  rw [div_mul_cancel₀ _ hC.ne'] at q3
  have h4 : sα N * Y + sω N * Y + sγ N * Y = Y := by rw [← add_mul, ← add_mul, shares_one r, one_mul]
  linarith [hf y hy]

end Facts

/-! ## At a node of the core -/

section Core

open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopRationed
  CompleteLoopVoteEconomy CompleteLoopVoteMarket CompleteLoopVoteTree CompleteLoopVoteNode
  CompleteLoopVoteTreeRange CompleteLoopVoteTreeChain CoreJointTuple CompleteLoopTree
  CompleteLoopVoteTreeHouse CrraGeneralSigma

variable {Nd I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J]

/-- Primitives whose production is the network's. -/
noncomputable def netP (N : Net G) (P : CanonicalPrimitives I κ J) : CanonicalPrimitives I κ J :=
  { P with A := lvl N, α := sα N, γ := sγ N }

/-- **The core with the network in place of its one production function.** Hours are
fixed. -/
noncomputable def netD (N : Net G) (D : VData I κ J) : VData I κ J :=
  { D with P := netP N D.P, prod := fixedL (netP N D.P), work := fun _ _ _ => 0 }

/-- **Any network meets the core's conditions (PROVED)**, if the largest levies on
claims and on wages are below capital's and labour's parts of output. -/
theorem net_base [Nonempty G] {N : Net G} (r : NetReg N) (hl : ∀ g, 0 < lam N g) {D : VData I κ J}
    {lbar : ℝ} (b : VoteBase D lbar) (hc : D.thi * lbar < sα N)
    (hw : (1 - D.tlo) * lbar < sω N) : VoteBase (netD N D) lbar := by
  have a1 := sα_pos r hl
  have a2 := sω_pos r hl
  have a3 := sγ_pos r hl
  have a4 := shares_one r
  have hag : (netP N D.P).α + (netP N D.P).γ < 1 := by
    show sα N + sγ N < 1; linarith
  have hr : Regular (netP N D.P) :=
    { b.reg with
      A_pos := Real.exp_pos _
      α_pos := a1
      α_lt_one := by show sα N < 1; linarith
      γ_pos := a3
      γ_lt_one := by show sγ N < 1; linarith }
  exact
    { reg := hr
      mreg := fixedL_reg hr hag
      top := fixedL_top hr hag
      β_lt_one := b.β_lt_one
      σ_gt_one := b.σ_gt_one
      ℓ_nonneg := b.ℓ_nonneg
      ℓ_sum := b.ℓ_sum
      δ_pos := b.δ_pos
      δ_lt_one := b.δ_lt_one
      lbar_nonneg := b.lbar_nonneg
      tlo_nonneg := b.tlo_nonneg
      tlo_le := b.tlo_le
      thi_le_one := b.thi_le_one
      cap_ok := hc
      wage_ok := by
        show (1 - D.tlo) * lbar < 1 - sα N - sγ N
        linarith
      x0_nonneg := b.x0_nonneg
      able := b.able
      x0_sum := b.x0_sum
      work_nonneg := fun _ _ _ _ _ => le_rfl
      work_sum := fun C K _ _ => by
        show ∑ _j : I, (0 : ℝ) = (1 - sα N - sγ N - (1 - sα N - sγ N)) * _
        simp
      dc_nonneg := b.dc_nonneg
      dc_lt_one := b.dc_lt_one
      bc_pos := b.bc_pos
      quota := b.quota
      weights_cont := b.weights_cont }

section Node

variable (N : Net G) (V : VTree Nd I κ J) (z : Plan Nd) (a : I → Nd → ℝ)

/-- **The stock of capital in sector `g` at a node.** It was fixed a date before. -/
noncomputable def stock (n : Nd) (g : G) : ℝ := pK N g * kN V plain z n

/-- Claims of household `j` on the stock of sector `g`. -/
noncomputable def claim (n : Nd) (g : G) (j : I) : ℝ :=
  pK N g * ain (frame V fun j => crraUtility (V.σ j)) j (a j) n

/-- New capital put into sector `g` at a node. -/
noncomputable def newCap (n : Nd) (g : G) : ℝ := pK N g * z n 0 - (1 - V.P.δ) * stock N V z n g

/-- New claims on sector `g` that household `j` takes up at a node, above the claims
that wear has left to it. Below zero, it takes claims out. -/
noncomputable def newClaim (n : Nd) (g : G) (j : I) : ℝ :=
  pK N g * a j n - (1 - V.P.δ) * claim N V a n g j

/-- What each sector makes at a node. -/
noncomputable def made (n : Nd) : G → ℝ :=
  gross N (kN V plain z n) V.P.Lbar (used V z n)

/-- The price of a sector's good at a node, in units of the final good. -/
noncomputable def pr' (n : Nd) : G → ℝ :=
  price N (yN V plain z n) (kN V plain z n) V.P.Lbar (used V z n)

/-- **What a claim on the stock of sector `g` returns**: the stock's part of the
sector's sales less its part of the levy, its part of the compute rent that is not
invested, and what wear leaves. -/
noncomputable def retS (n : Nd) (g : G) : ℝ :=
  (N.α g * (pr' N V z n g * made N V z n g) - pK N g * (z n 2 * V.lam n * yN V plain z n)
    + pK N g * (rnN V plain z n - iN V plain z n)) / stock N V z n g + (1 - V.P.δ)

/-- **A node with named stocks of capital.** -/
structure SectorNode (n : Nd) : Prop where
  /-- stocks are positive and add up to capital -/
  stocks : (∀ g, 0 < stock N V z n g) ∧ ∑ g, stock N V z n g = kN V plain z n
  /-- in every stock the households' claims add up to the stock -/
  owned : ∀ g, ∑ j, claim N V a n g j = stock N V z n g
  /-- each stock at the next date is the old one less its wear, and the new capital
  put there -/
  roll : ∀ k, V.tr.par k = some n → ∀ g,
    stock N V z k g = stock N V z n g - V.P.δ * stock N V z n g + newCap N V z n g
  /-- the same for each holder: wear falls on the owners of that stock, by share -/
  roll_claim : ∀ k, V.tr.par k = some n → ∀ g j,
    claim N V a k g j = claim N V a n g j - V.P.δ * claim N V a n g j + newClaim N V a n g j
  /-- new claims on a stock are its new capital -/
  issued : ∀ g, ∑ j, newClaim N V a n g j = newCap N V z n g
  /-- after a failed repair nobody takes up new claims on any stock -/
  closed : V.kap n = 0 → ∀ g j, newClaim N V a n g j ≤ 0
  /-- what each sector makes is what its stock, labour, compute and goods give -/
  makes : ∀ g, made N V z n g = mk N g (stock N V z n g) (pL N g * V.P.Lbar)
    (pC N g * used V z n) fun h => inter N (kN V plain z n) V.P.Lbar (used V z n) h g
  /-- labour and compute in the sectors add up -/
  factors : ∑ g, pL N g * V.P.Lbar = V.P.Lbar ∧ ∑ g, pC N g * used V z n = used V z n
  /-- each sector's good is used up in making goods and in the final good -/
  goods : ∀ g, made N V z n g = ∑ h, inter N (kN V plain z n) V.P.Lbar (used V z n) g h
    + toFinal N (kN V plain z n) V.P.Lbar (used V z n) g
  /-- the final good put together from them is the core's output -/
  output : final N.θ (toFinal N (kN V plain z n) V.P.Lbar (used V z n)) = yN V plain z n
  /-- and it is used up by the core's named uses -/
  uses : ∑ j, eats V z a j n + (∑ g, newCap N V z n g) + iN V plain z n
      + V.lam n * yN V plain z n + V.prod.uc * used V z n = yN V plain z n
  /-- no firm of any size makes a profit in any sector -/
  firms : ∀ g (k l c : ℝ) (y : G → ℝ), 0 ≤ k → 0 ≤ l → 0 ≤ c → (∀ h, 0 ≤ y h) →
    pr' N V z n g * mk N g k l c y ≤ V.P.α * yN V plain z n / kN V plain z n * k
      + (1 - V.P.α - V.P.γ) * yN V plain z n / V.P.Lbar * l + priceC V z n * c
      + ∑ h, pr' N V z n h * y h
  /-- a claim returns the same on every stock, and that is the core's return -/
  returns : ∀ g, retS N V z n g = (nums V plain z).1 n
  /-- no other split of this capital, labour and compute makes more here -/
  best : ∀ (k l c y : G → ℝ) (x : G → G → ℝ), (∀ g, 0 ≤ k g) → (∀ g, 0 ≤ l g) →
    (∀ g, 0 ≤ c g) → (∀ g h, 0 ≤ x g h) → (∀ g, 0 ≤ y g) → ∑ g, k g ≤ kN V plain z n →
    ∑ g, l g ≤ V.P.Lbar → ∑ g, c g ≤ used V z n →
    (∀ g, ∑ h, x g h + y g ≤ mk N g (k g) (l g) (c g) fun i => x i g) →
    final N.θ y ≤ yN V plain z n

variable {N V z a}

omit [DecidableEq J] in
/-- **Named stocks at every node of the core (PROVED).** -/
theorem sector_node [Nonempty G] {lbar : ℝ} (r : NetReg N) (hl : ∀ g, 0 < lam N g)
    (b : VoteBase V.toVData lbar) (hprod : V.prod = fixedL V.P) (hA : V.P.A = lvl N)
    (hα : V.P.α = sα N) (hγ : V.P.γ = sγ N) {n : Nd} (h : NodeLinks V z a n)
    (hlim : ∀ j, Limits (frame V fun j => crraUtility (V.σ j)) j (a j)) :
    SectorNode N V z a n := by
  obtain ⟨a1, a2, a3, s1, s2, s3⟩ := parts r hl
  have hK := h.owned.1
  have hL := b.reg.Lbar_pos
  have hu : 0 < used V z n := lt_min (b.mreg.D_pos hK) h.room
  have hso := shares_one r
  have hω : 1 - V.P.α - V.P.γ = sω N := by rw [hα, hγ]; linarith
  have hY := b.mreg.Y_pos h.room hK
  have hY : 0 < yN V plain z n := hY
  have hfin : final N.θ (toFinal N (kN V plain z n) V.P.Lbar (used V z n)) = yN V plain z n := by
    rw [final_gross r hl hK hL hu, ← (core_no_profit b hprod h).2, hA, hω, hα, hγ]
  have hpc : priceC V z n = sγ N * yN V plain z n / used V z n := by
    rw [eq_div_iff hu.ne']
    have e4 : rnN V plain z n = V.prod.γ * yN V plain z n - V.prod.uc * used V z n :=
      b.mreg.rn_eq h.room hK
    unfold priceC
    rw [add_mul, div_mul_cancel₀ _ hu.ne', e4, hprod]
    simp only [fixedL]; rw [hγ]; ring
  have hstep : ∀ k, V.tr.par k = some n → kN V plain z k = z n 0 := fun k hk => by
    unfold kN; rw [hk]; rfl
  have hstepa : ∀ k, V.tr.par k = some n → ∀ j,
      ain (frame V fun j => crraUtility (V.σ j)) j (a j) k = a j n := fun k hk j => by
    show (match V.tr.par k with | none => _ | some m => a j m) = _
    rw [hk]
  refine
    { stocks := ⟨fun g => mul_pos (a1 g) hK, ?_⟩
      owned := fun g => ?_
      roll := fun k hk g => ?_
      roll_claim := fun k hk g j => ?_
      issued := fun g => ?_
      closed := fun hc g j => ?_
      makes := fun g => gross_made r hl hK hL hu g
      factors := ⟨?_, ?_⟩
      goods := fun g => gross_used r hl _ _ _ g
      output := hfin
      uses := ?_
      firms := fun g k l c y hk hl' hc hy => ?_
      returns := fun g => ?_
      best := fun k l c y x hk hl' hc hx hy sk sl sc hg => ?_ }
  · unfold stock; rw [← sum_mul, s1, one_mul]
  · unfold claim stock; rw [← mul_sum, h.owned.2]
  · unfold newCap stock; rw [hstep k hk]; ring
  · unfold newClaim claim; rw [hstepa k hk j]; ring
  · unfold newClaim newCap claim stock
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, h.owned.2, h.carried]
  · have h1 := mul_le_mul_of_nonneg_left ((hlim j n).2 hc) (a1 g).le
    have h2 : (frame V fun j => crraUtility (V.σ j)).dep = V.P.δ := rfl
    rw [h2] at h1
    unfold newClaim claim
    linarith
  · rw [← sum_mul, s2, one_mul]
  · rw [← sum_mul, s3, one_mul]
  · have h1 := h.goods
    have h2 : ∑ g, newCap N V z n g = z n 0 - (1 - V.P.δ) * kN V plain z n := by
      unfold newCap stock
      rw [sum_sub_distrib, ← sum_mul, s1, ← mul_sum, ← sum_mul, s1]; ring
    rw [h2]
    unfold used
    linarith
  · rw [hω, hα, hpc]
    exact (no_sector_profit r hl hY hK hL hu g).1 k l c y hk hl' hc hy
  · have h1 : pr' N V z n g * made N V z n g = lam N g * yN V plain z n :=
      div_mul_cancel₀ _ (gross_pos N _ _ _ g).ne'
    have h2 := sα_pos r hl
    have h3 : N.α g * (lam N g * yN V plain z n) = pK N g * (V.P.α * yN V plain z n) := by
      rw [hα]; unfold pK; field_simp
    have h4 : V.prod.α = V.P.α := by rw [hprod]; rfl
    unfold retS
    rw [h1, h3]
    show _ = capI V plain z n / kN V plain z n
    unfold capI stock
    rw [h4]
    have := a1 g
    field_simp
  · rw [← hfin]
    exact split_best r hl hK hL hu hk hl' hc hx hy sk sl sc hg

end Node

end Core

/-! ## No last date -/

section Loop

open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk
  CompleteLoopRepairTree CompleteLoopRepairLedger CompleteLoopRepairInfinite CompleteLoopNodeRange
  CompleteLoopVoteTreeHouse CompleteLoopVoteTree CompleteLoopVoteTreeRange CompleteLoopVoteTight
  CompleteLoopVoteTreeChain CompleteLoopVoteTreeCut CompleteLoopVoteTreeJoin CrraGeneralSigma
  CoreJointTuple Filter
open CompleteLoopTreeRangeInfinite (ich ipar_ich crraE crraE_eq)

universe u

variable {S : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  [DecidableEq J]

/-- Claims on the stock of sector `g` that come into a node under a plan of separate
claims. At the start they are the household's part of each stock. -/
noncomputable def binS (N : Net G) (F0 : ℝ) (b : IHist S → G → ℝ) (n : IHist S) (g : G) : ℝ :=
  match ipar n with
  | none => pK N g * F0
  | some m => b m g

/-- What is left to consume under a plan of separate claims, at returns `R`. -/
noncomputable def consS (N : Net G) (F0 : ℝ) (R : IHist S → G → ℝ) (y : IHist S → ℝ)
    (b : IHist S → G → ℝ) (n : IHist S) : ℝ :=
  ∑ g, R n g * binS N F0 b n g + y n - ∑ g, b n g

/-- **The limits on separate claims**: none below zero, so nobody borrows and nobody
sells what they do not have. After a failed repair no claim on any stock grows. -/
def LimS (N : Net G) (F0 δ : ℝ) (kap : IHist S → ℝ) (b : IHist S → G → ℝ) : Prop :=
  ∀ n g, 0 ≤ b n g ∧ (kap n = 0 → b n g ≤ (1 - δ) * binS N F0 b n g)

variable [Fintype S]

omit [DecidableEq J] in
/-- **Separate claims on each stock change nothing when all stocks return the same
(PROVED).** Take a best plan of the core with no last date. Split it over the stocks
as they stand. It keeps the limits on separate claims and gives the same
consumption, and it catches up with every plan of separate claims. -/
theorem separate_claims [Nonempty G] {N : Net G} (r : NetReg N) (hl : ∀ g, 0 < lam N g)
    {W : VInf S I κ J} {c : ℝ} {z : Plan (IHist S)} {a : I → IHist S → ℝ} (h : W.Alloc c z a)
    {R : IHist S → G → ℝ} (hR : ∀ n g, R n g = W.r c z n) (j : I) :
    LimS N (W.x0 j * W.P.K0) W.P.δ W.kap (fun n g => pK N g * a j n) ∧
    (∀ n, consS N (W.x0 j * W.P.K0) R (W.y c z j) (fun n g => pK N g * a j n) n
      = cN (W.house c) (W.r c z) (W.y c z) j (a j) n) ∧
    ∀ b, LimS N (W.x0 j * W.P.K0) W.P.δ W.kap b →
      (∀ n, 0 < consS N (W.x0 j * W.P.K0) R (W.y c z j) b n) → ∀ ε > 0, ∀ᶠ T in atTop,
      dsum T (fun n => W.P.β j ^ n.1 * W.pr n
          * crraUtility (W.σ j) (consS N (W.x0 j * W.P.K0) R (W.y c z j) b n))
        ≤ dsum T (fun n => W.P.β j ^ n.1 * W.pr n
          * crraUtility (W.σ j) (consS N (W.x0 j * W.P.K0) R (W.y c z j)
            (fun n g => pK N g * a j n) n)) + ε := by
  obtain ⟨a1, -, -, s1, -, -⟩ := parts r hl
  set F0 := W.x0 j * W.P.K0 with hF0
  have hin : ∀ (b : IHist S → G → ℝ) n, ∑ g, binS N F0 b n g
      = ain (W.house c) j (fun n => ∑ g, b n g) n := fun b n => by
    unfold binS
    rcases h0 : ipar n with _ | m
    · rw [CoreReads.ain_root h0]
      show ∑ g, pK N g * F0 = F0
      rw [← sum_mul, s1, one_mul]
    · rw [CoreReads.ain_next h0]
  have hcons : ∀ (b : IHist S → G → ℝ) n, consS N F0 R (W.y c z j) b n
      = cN (W.house c) (W.r c z) (W.y c z) j (fun n => ∑ g, b n g) n := fun b n => by
    unfold consS cN
    simp only [hR]
    rw [← mul_sum, hin]
  have hown : (fun n => ∑ g, pK N g * a j n) = a j := by
    funext n; rw [← sum_mul, s1, one_mul]
  have hbin : ∀ n g, binS N F0 (fun n g => pK N g * a j n) n g
      = pK N g * ain (W.house c) j (a j) n := fun n g => by
    unfold binS
    rcases h0 : ipar n with _ | m
    · rw [CoreReads.ain_root h0]
    · rw [CoreReads.ain_next h0]
  have hc : ∀ n, consS N F0 R (W.y c z j) (fun n g => pK N g * a j n) n
      = cN (W.house c) (W.r c z) (W.y c z) j (a j) n := fun n => by
    rw [hcons]; simp only [hown]
  refine ⟨fun n g => ⟨mul_nonneg (a1 g).le (h.limits j n).1, fun hk => ?_⟩, hc,
    fun b hb hpos ε hε => ?_⟩
  · rw [hbin]
    have h1 := mul_le_mul_of_nonneg_left ((h.limits j n).2 hk) (a1 g).le
    have h2 : (W.house c).dep = W.P.δ := rfl
    rw [h2] at h1
    linarith
  · have hB : Limits (W.house c) j fun n => ∑ g, b n g := fun n =>
      ⟨sum_nonneg fun g _ => (hb n g).1, fun hk => by
        rw [← hin, mul_sum]
        exact sum_le_sum fun g _ => (hb n g).2 hk⟩
    have hP : ∀ n, 0 < cN (W.house c) (W.r c z) (W.y c z) j (fun n => ∑ g, b n g) n := fun n => by
      rw [← hcons]; exact hpos n
    have e : ∀ (p : IHist S → ℝ), (∀ n, 0 < cN (W.house c) (W.r c z) (W.y c z) j p n) → ∀ T,
        valN (W.at c z (W.y c z)) 0 j p T = dsum T fun n => W.P.β j ^ n.1 * W.pr n
          * crraUtility (W.σ j) (cN (W.house c) (W.r c z) (W.y c z) j p n) := fun p hp T =>
      dsum_congr fun n _ => by
        show W.P.β j ^ n.1 * W.pr n * crraE (W.σ j) (cN (W.house c) (W.r c z) (W.y c z) j p n) = _
        rw [crraE_eq (hp n)]
    filter_upwards [h.best j _ hB hP ε hε] with T hT
    rw [e _ hP, e _ (h.pos j)] at hT
    simp only [hc]
    simp only [hcons]
    exact hT

/-- **Everything the loop says, with a named stock of capital in each sector.** -/
structure SectorLoop (N : Net G) (e : S → Disturbance) (x0 : InstitutionalState) (f : LevyRule S)
    (P : List S → S → ℝ) (D : VData I κ J) (u c : ℝ) (z : Plan (IHist S))
    (a : I → IHist S → ℝ) : Prop where
  /-- votes, the chain with the institution, and settlement with each use of output named -/
  loop : Complete e x0 f P (netD N D) u c z a
  /-- the sectors, their stocks, goods, prices and owners at every node -/
  sectors : ∀ n, SectorNode N (voteOn (itree S) ihl e x0 f P (netD N D) u fun _ => c) z a n
  /-- no plan of separate claims on the stocks does better -/
  separate : ∀ j b, LimS N (D.x0 j * D.P.K0) D.P.δ (fun n => switchAt e x0 f (ihl n)) b →
    (∀ n, 0 < consS N (D.x0 j * D.P.K0)
      (retS N (voteOn (itree S) ihl e x0 f P (netD N D) u fun _ => c) z)
      ((onTree e x0 f P (netD N D) u).y c z j) b n) → ∀ ε > 0, ∀ᶠ T in atTop,
    dsum T (fun n => D.P.β j ^ n.1 * histProb P (ihl n)
        * crraUtility (D.σ j) (consS N (D.x0 j * D.P.K0)
          (retS N (voteOn (itree S) ihl e x0 f P (netD N D) u fun _ => c) z)
          ((onTree e x0 f P (netD N D) u).y c z j) b n))
      ≤ dsum T (fun n => D.P.β j ^ n.1 * histProb P (ihl n)
        * crraUtility (D.σ j) (consS N (D.x0 j * D.P.K0)
          (retS N (voteOn (itree S) ihl e x0 f P (netD N D) u fun _ => c) z)
          ((onTree e x0 f P (netD N D) u).y c z j) (fun n g => pK N g * a j n) n)) + ε

omit [DecidableEq J] in
/-- **From the loop to the loop with sectors (PROVED).** Any complete loop whose
production is the network's has named stocks at every node, and separate claims on
them change nothing. -/
theorem sectors_of_loop [Nonempty G] {N : Net G} (r : NetReg N) (hl : ∀ g, 0 < lam N g)
    {D : VData I κ J} {e : S → Disturbance} {x0 : InstitutionalState} {f : LevyRule S}
    {P : List S → S → ℝ} {u lbar c : ℝ} (b : VoteBase (netD N D) lbar) {z : Plan (IHist S)}
    {a : I → IHist S → ℝ} (h : Complete e x0 f P (netD N D) u c z a) :
    SectorLoop N e x0 f P D u c z a := by
  have hs : ∀ n, SectorNode N (voteOn (itree S) ihl e x0 f P (netD N D) u fun _ => c) z a n :=
    fun n => sector_node r hl b rfl rfl rfl rfl (h.chain n).1 fun j => h.votes.limits j
  exact ⟨h, hs, fun j => (separate_claims r hl h.votes.toAlloc
    (R := retS N (voteOn (itree S) ihl e x0 f P (netD N D) u fun _ => c) z)
    (fun n g => (hs n).returns g) j).2.2⟩

/-- **The complete loop with a named stock of capital in each sector, and no last date
(PROVED).** Take the core's conditions and any network of sectors that use each
other's goods. Then there is an equilibrium with no last date with all of
`SectorLoop`, and capital and capacity stay in bands. -/
theorem sector_loop [Nonempty G] [DecidableEq S] [Nonempty S] [Nonempty I] {N : Net G}
    (r : NetReg N) (hl : ∀ g, 0 < lam N g) {D : VData I κ J} {e : S → Disturbance}
    {x0 : InstitutionalState} {f : LevyRule S} {P : List S → S → ℝ} {u lbar : ℝ} {k : ℕ}
    (b : VoteBase D lbar) (hc : D.thi * lbar < sα N) (hw : (1 - D.tlo) * lbar < sω N)
    (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1) (hu : 0 ≤ u)
    (hx0 : InstitutionalViability x0) (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hlev : ∀ n : IHist S, (levyAt e x0 f (ihl n) : ℝ) * u ≤ lbar)
    (hrow : ∀ n, row (itree S) (fun n => switchAt e x0 f (ihl n)) n ≤ k) :
    ∃ (m0 M cT ch : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ), 0 < m0 ∧ 0 < cT ∧
      SectorLoop N e x0 f P D u cT z a ∧ (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
      ∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch := by
  have hb := net_base r hl b hc hw
  obtain ⟨m0, M, cT, ch, z, a, h1, h2, h3, h4, h5⟩ :=
    complete_no_last_date (D := netD N D) hb hj hu hx0 hP hP1 hlev hrow
  exact ⟨m0, M, cT, ch, z, a, h1, h2, sectors_of_loop r hl hb h3, h4, h5⟩

end Loop

/-! ## Witness -/

section Witness

open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopTreeInf
  CompleteLoopRepairRisk CompleteLoopRepairTree CompleteLoopRepairLedger CompleteLoopRepairInfinite
  CompleteLoopVoteTree CompleteLoopVoteTreeRange CompleteLoopVoteTight CompleteLoopVoteTreeJoin
  CompleteLoopVoteTreeWitness
open CompleteLoopTreeRangeWitness (shock cutP)

/-- Two sectors. The second one makes a good that the first uses up, a quarter of the
first sector's value. Capital's part is a quarter in the first and a half in the
second. Only the first sector's good goes into the final good. -/
noncomputable def twoN : Net (Fin 2) where
  A := fun _ => 16
  α := ![1 / 4, 1 / 2]
  ω := fun _ => 7 / 16
  γ := fun _ => 1 / 16
  M := !![0, 0; 1 / 4, 0]
  θ := ![1, 0]

theorem twoN_reg : NetReg twoN where
  A_pos := fun _ => by norm_num [twoN]
  α_pos := fun h => by fin_cases h <;> norm_num [twoN]
  ω_pos := fun _ => by norm_num [twoN]
  γ_pos := fun _ => by norm_num [twoN]
  M_nonneg := fun g h => by fin_cases g <;> fin_cases h <;> norm_num [twoN]
  one := fun h => by fin_cases h <;> norm_num [twoN, Fin.sum_univ_two]
  θ_nonneg := fun g => by fin_cases g <;> norm_num [twoN]
  θ_sum := by norm_num [twoN, Fin.sum_univ_two]

theorem twoN_lam : lam twoN = ![1, 1 / 4] := lam_unique twoN_reg fun g => by
  fin_cases g <;> norm_num [twoN, Fin.sum_univ_two]

theorem twoN_pos (g : Fin 2) : 0 < lam twoN g := by
  rw [twoN_lam]; fin_cases g <;> norm_num

/-- The parts of output, and the stocks: two thirds and one third of capital. -/
theorem twoN_parts : sα twoN = 3 / 8 ∧ sω twoN = 35 / 64 ∧ sγ twoN = 5 / 64 ∧
    pK twoN 0 = 2 / 3 ∧ pK twoN 1 = 1 / 3 := by
  have h1 : sα twoN = 3 / 8 := by
    unfold sα; rw [twoN_lam]; norm_num [twoN, Fin.sum_univ_two]
  refine ⟨h1, ?_, ?_, ?_, ?_⟩
  · unfold sω; rw [twoN_lam]; norm_num [twoN, Fin.sum_univ_two]
  · unfold sγ; rw [twoN_lam]; norm_num [twoN, Fin.sum_univ_two]
  · unfold pK; rw [h1, twoN_lam]; norm_num [twoN]
  · unfold pK; rw [h1, twoN_lam]; norm_num [twoN]

/-- The yearly economy, with claims at the start of three quarters and one quarter. -/
noncomputable def ownD : VData (Fin 2) (Fin 1) (Fin 1) := { yearD with x0 := ![3 / 4, 1 / 4] }

theorem ownD_base : VoteBase ownD (1 / 50) :=
  { yearD_base with
    x0_nonneg := fun j => by fin_cases j <;> norm_num [ownD]
    x0_sum := by norm_num [ownD, Fin.sum_univ_two]
    able := fun _ => Or.inl (by norm_num [ownD, yearD]) }

/-- **Witness (PROVED).** Yearly numbers: capital loses 8% a year, patience is `0.96`
and `0.94`, two households own three quarters and a quarter of the claims, and two
sectors use unlike parts of capital. A cut comes with chance `1/4` after every
history, and the first one closes financing. The loop holds with named stocks at
every node. Nobody takes up new claims on either stock after that first cut. -/
theorem sector_witness : ∃ (m0 M cT ch : ℝ) (z : Plan (IHist Bool)) (a : Fin 2 → IHist Bool → ℝ),
    0 < m0 ∧ 0 < cT ∧
    SectorLoop twoN shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP
      ownD (1 / 10000) cT z a ∧
    (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧
    ¬ FinancingOpen (stateAt shock canonicalInstitutionalState
      (tightRule canonicalInstitutionalState) [true]) := by
  obtain ⟨h1, h2, -⟩ := twoN_parts
  have hb := net_base twoN_reg twoN_pos ownD_base (by rw [h1]; norm_num [ownD, yearD])
    (by rw [h2]; norm_num [ownD, yearD])
  obtain ⟨m0, M, cT, ch, z, a, e1, e2, e3, e4, e5, -⟩ := tight_no_last_date (St := Bool) (e := shock)
    (x0 := canonicalInstitutionalState) (P := cutP) (u := 1 / 10000) hb
    (fun j => Or.inl (by show (0 : ℝ) < 1 / 2; norm_num)) (by norm_num)
    canonical_institutional_viability canonical_tight.1 (fun s => by cases s <;> decide)
    (fun _ s => by cases s <;> norm_num [cutP]) (fun _ => by norm_num [cutP])
    (by rw [canonical_tight.2]; norm_num)
  exact ⟨m0, M, cT, ch, z, a, e1, e2, sectors_of_loop twoN_reg twoN_pos hb e3, e4, e5, first_cut_inf⟩

end Witness

/-! ## Prices move with capital -/

/-- **The price of the good that needs more capital falls as capital grows (PROVED).**
In the two sectors above it is a number times `K ^ (-1/8)`. -/
theorem price_moves {K K' L C : ℝ} (hK : 0 < K) (hKK : K < K') (hL : 0 < L) (hC : 0 < C) :
    price twoN (final twoN.θ (toFinal twoN K' L C)) K' L C 1
      < price twoN (final twoN.θ (toFinal twoN K L C)) K L C 1 := by
  have hp1 : 0 < pK twoN 0 := (parts twoN_reg twoN_pos).1 0
  have hp2 : 0 < pK twoN 1 := (parts twoN_reg twoN_pos).1 1
  have hl0 : 0 < pL twoN 0 := (parts twoN_reg twoN_pos).2.1 0
  have hl1 : 0 < pL twoN 1 := (parts twoN_reg twoN_pos).2.1 1
  have hc0 : 0 < pC twoN 0 := (parts twoN_reg twoN_pos).2.2.1 0
  have hc1 : 0 < pC twoN 1 := (parts twoN_reg twoN_pos).2.2.1 1
  -- the logarithm of each sector's product
  have key : ∀ k, 0 < k → Real.log (price twoN (final twoN.θ (toFinal twoN k L C)) k L C 1)
      = (Real.log (1 / 4) + Real.log 16 + 1 / 4 * Real.log (pK twoN 0)
        + 7 / 16 * Real.log (pL twoN 0 * L) + 1 / 16 * Real.log (pC twoN 0 * C)
        - 3 / 4 * (Real.log 16 + 1 / 2 * Real.log (pK twoN 1)
          + 7 / 16 * Real.log (pL twoN 1 * L) + 1 / 16 * Real.log (pC twoN 1 * C)))
        - 1 / 8 * Real.log k := fun k hk => by
    have x0 := gross_pos twoN k L C 0
    have x1 := gross_pos twoN k L C 1
    have m0 := gross_made twoN_reg twoN_pos hk hL hC 0
    have m1 := gross_made twoN_reg twoN_pos hk hL hC 1
    have ef : final twoN.θ (toFinal twoN k L C) = gross twoN k L C 0 := by
      unfold final toFinal
      rw [Fin.prod_univ_two, twoN_lam]
      simp [twoN]
    have ei : inter twoN k L C 1 0 = gross twoN k L C 1 := by
      unfold inter pM; rw [twoN_lam]; norm_num [twoN]
    have a0 := Real.rpow_pos_of_pos (mul_pos hp1 hk) (1 / 4)
    have a1 := Real.rpow_pos_of_pos (mul_pos hp2 hk) (1 / 2)
    have b0 := Real.rpow_pos_of_pos (mul_pos hl0 hL) (7 / 16)
    have b1 := Real.rpow_pos_of_pos (mul_pos hl1 hL) (7 / 16)
    have c0 := Real.rpow_pos_of_pos (mul_pos hc0 hC) (1 / 16)
    have c1 := Real.rpow_pos_of_pos (mul_pos hc1 hC) (1 / 16)
    have g0 := Real.rpow_pos_of_pos x1 (1 / 4)
    have m0' : gross twoN k L C 0 = 16 * ((pK twoN 0 * k) ^ (1 / 4 : ℝ) * (pL twoN 0 * L) ^ (7 / 16 : ℝ)
        * (pC twoN 0 * C) ^ (1 / 16 : ℝ) * gross twoN k L C 1 ^ (1 / 4 : ℝ)) := by
      rw [m0]; unfold mk
      rw [Fin.prod_univ_two]
      beta_reduce
      simp only [ei]
      simp [twoN]
    have m1' : gross twoN k L C 1 = 16 * ((pK twoN 1 * k) ^ (1 / 2 : ℝ) * (pL twoN 1 * L) ^ (7 / 16 : ℝ)
        * (pC twoN 1 * C) ^ (1 / 16 : ℝ)) := by
      conv_lhs => rw [m1]
      unfold mk
      rw [Fin.prod_univ_two]
      simp [twoN]
    have l0 := congrArg Real.log m0'
    have l1 := congrArg Real.log m1'
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) g0.ne',
      Real.log_mul (by positivity) c0.ne', Real.log_mul a0.ne' b0.ne',
      Real.log_rpow (mul_pos hp1 hk), Real.log_rpow (mul_pos hl0 hL), Real.log_rpow (mul_pos hc0 hC),
      Real.log_rpow x1, Real.log_mul hp1.ne' hk.ne'] at l0
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) c1.ne',
      Real.log_mul a1.ne' b1.ne', Real.log_rpow (mul_pos hp2 hk), Real.log_rpow (mul_pos hl1 hL),
      Real.log_rpow (mul_pos hc1 hC), Real.log_mul hp2.ne' hk.ne'] at l1
    unfold price
    rw [ef, Real.log_div (mul_pos (twoN_pos 1) x0).ne' x1.ne', Real.log_mul (twoN_pos 1).ne' x0.ne',
      twoN_lam, show (![1, 1 / 4] : Fin 2 → ℝ) 1 = 1 / 4 from rfl]
    linarith
  have hpos : ∀ k, 0 < k → 0 < price twoN (final twoN.θ (toFinal twoN k L C)) k L C 1 :=
    fun k hk => div_pos (mul_pos (twoN_pos 1) (by
      rw [final_gross twoN_reg twoN_pos hk hL hC]
      exact mul_pos (Real.exp_pos _) (mul_pos (mul_pos (Real.rpow_pos_of_pos hk _)
        (Real.rpow_pos_of_pos hL _)) (Real.rpow_pos_of_pos hC _)))) (gross_pos _ _ _ _ _)
  have hK' := hK.trans hKK
  refine (Real.log_lt_log_iff (hpos K' hK') (hpos K hK)).1 ?_
  rw [key K hK, key K' hK']
  have := Real.log_lt_log hK hKK
  linarith

/-! ## NEGATIVE: stocks that wear out at unlike rates -/

section Wear

open CompleteLoopTreeInf CompleteLoopRepairInfinite Filter
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par)

variable {S : Type*}

/-- **NEGATIVE: like wear can't be dropped (PROVED).** Let stock `g` wear out at rate
`d g`, with everything else as it is, so that a claim on it returns `q n - d g`.
Take any plan of separate claims that at a node with financing open carries out a
claim on the stock that wears faster. Moving that claim to the other stock keeps
the limits, never lowers consumption, and raises it after every next shock. So no
plan that holds both stocks is best, and the pool's fixed split is not what
owners of separate claims would choose. -/
theorem unlike_wear_NEGATIVE {N : Net G} {F0 δ : ℝ} {kap q y : IHist S → ℝ} {d : G → ℝ}
    {g0 g1 : G} (hd : d g0 < d g1)
    {b : IHist S → G → ℝ} (hb : LimS N F0 δ kap b) {n0 : IHist S} (hop : kap n0 ≠ 0)
    (hlast : ∀ s, kap (ich n0 s) ≠ 0) (hh : 0 < b n0 g1) :
    ∃ b', LimS N F0 δ kap b' ∧
      (∀ n, consS N F0 (fun n g => q n - d g) y b n ≤ consS N F0 (fun n g => q n - d g) y b' n) ∧
      ∀ s, consS N F0 (fun n g => q n - d g) y b (ich n0 s)
        < consS N F0 (fun n g => q n - d g) y b' (ich n0 s) := by
  classical
  have hne : g0 ≠ g1 := fun e => by rw [e] at hd; exact lt_irrefl _ hd
  set t := b n0 g1 with ht
  set b' : IHist S → G → ℝ := fun n g =>
    b n g + if n = n0 then (if g = g0 then t else 0) - (if g = g1 then t else 0) else 0 with hb'
  have hsum : ∀ n, ∑ g, b' n g = ∑ g, b n g := fun n => by
    simp only [hb', sum_add_distrib]
    by_cases h : n = n0
    · simp [h, sum_sub_distrib]
    · simp [h]
  have hbin : ∀ n g, binS N F0 b' n g = binS N F0 b n g
      + if ipar n = some n0 then (if g = g0 then t else 0) - (if g = g1 then t else 0) else 0 :=
    fun n g => by
      unfold binS
      rcases hp : ipar n with _ | m
      · simp
      · simp only [hb', Option.some.injEq]
  have hcons : ∀ n, consS N F0 (fun n g => q n - d g) y b' n
      = consS N F0 (fun n g => q n - d g) y b n + if ipar n = some n0 then t * (d g1 - d g0) else 0 :=
    fun n => by
      unfold consS
      rw [hsum]
      simp only [hbin, mul_add, sum_add_distrib]
      by_cases h : ipar n = some n0
      · simp only [h, ite_true, mul_sub, sum_sub_distrib, mul_ite, mul_zero, sum_ite_eq', mem_univ]
        ring
      · simp [h]
  have hgain : 0 < t * (d g1 - d g0) := mul_pos hh (by linarith)
  refine ⟨b', fun n g => ⟨?_, fun hk => ?_⟩, fun n => ?_, fun s => ?_⟩
  · simp only [hb']
    have h0 := (hb n g).1
    by_cases h : n = n0
    · subst h
      by_cases h1 : g = g1
      · subst h1; simp [hne.symm, ht]
      · by_cases h2 : g = g0
        · simp only [h2, hne, ite_true, ite_false]; rw [h2] at h0; linarith
        · simp [h1, h2, h0]
    · simp [h, h0]
  · have hn : n ≠ n0 := fun e => hop (e ▸ hk)
    have hp : ipar n ≠ some n0 := fun e => by
      obtain ⟨s, rfl⟩ := ich_of_par e
      exact hlast s hk
    have := (hb n g).2 hk
    rw [hbin]
    simp only [hb', hn, hp, ite_false, add_zero]
    exact this
  · rw [hcons]; split_ifs <;> linarith
  · rw [hcons, ite_eq_left (ipar_ich n0 s)]; linarith

end Wear

end CoreSectors

#print axioms CoreSectors.cd_costs
#print axioms CoreSectors.lam_eq
#print axioms CoreSectors.shares_one
#print axioms CoreSectors.gross_made
#print axioms CoreSectors.final_gross
#print axioms CoreSectors.no_sector_profit
#print axioms CoreSectors.split_best
#print axioms CoreSectors.net_base
#print axioms CoreSectors.sector_node
#print axioms CoreSectors.separate_claims
#print axioms CoreSectors.sectors_of_loop
#print axioms CoreSectors.sector_loop
#print axioms CoreSectors.sector_witness
#print axioms CoreSectors.price_moves
#print axioms CoreSectors.unlike_wear_NEGATIVE
