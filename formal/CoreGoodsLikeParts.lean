/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreGoods
import CoreSectors

/-!
# Like parts: when capital, labour and compute are in the same mix in every sector

`CoreGoods` has one list of prices at every node, and its limits say why: capital,
labour and compute have the same parts in every sector's value added, while
`CoreSectors.price_moves` shows prices moving when the sectors' parts are unlike.
This file states the exact condition between those two, and what it does and does
not give.

## The exact condition

- `LikeParts N`: there is one profile `(a, w, c)` of positive parts adding to one,
  and a positive scale `t h` for each sector, with capital's part
  `N.α h = t h * a`, labour's part `N.ω h = t h * w` and compute's part
  `N.γ h = t h * c`. The sectors may add unlike amounts of value (`t h` may
  differ, so goods inputs may differ); what is like is the mix of capital, labour
  and compute inside the value each sector adds.
- `likeParts_canonical`: under `CoreSectors.NetReg`, the profile is forced to be the economy's own parts
  `(CoreSectors.sα N, CoreSectors.sω N, CoreSectors.sγ N)` and the scale is forced
  to be `t h = N.α h + N.ω h + N.γ h`, the part of sector `h`'s value that is
  value added at all. So `N.α h = (N.α h + N.ω h + N.γ h) * sα N`, and likewise
  for labour and compute.
- `likeParts_iff_sameMix`: `LikeParts N` holds if and only if every sector holds
  the same part of capital, of labour and of compute:
  `CoreSectors.pK N h = CoreSectors.pL N h` and
  `CoreSectors.pK N h = CoreSectors.pC N h` for every `h`. This is the same-mix
  condition in allocation form, with no profile named.

## PROVED

- `gross_scale_of_likeParts`: under `LikeParts`, every sector's gross output
  scales by the same factor `K ^ sα N * L ^ sω N * C ^ sγ N` from capital,
  labour and compute `(1, 1, 1)` to `(K, L, C)`. The factor does not depend on
  the sector, which is exactly what unlike parts break.
- `price_fixed_of_likeParts`: so the sector price list
  `CoreSectors.price N (final output) K L C` is the same list at every positive
  `(K, L, C)`. One fixed list of prices, as in `CoreGoods`, is consistent with
  the sectors exactly along this condition (sufficiency; necessity in general is
  OPEN below).
- `likeBaskets_iff_eq`: in `CoreGoods`, the baskets for new capital, new compute,
  running compute and administration (`cap`, `chip`, `run`, `adm`) are each worth
  one at `CoreGoods.price` under `CoreGoods.GoodsReg`. So if `chip`, `run` and
  `adm` are proportional to `cap`, the scalars are forced to be one and the four
  baskets are equal, good by good. There are no distinct merely-proportional
  worth-one baskets.
- `likeBaskets_mix_price_basket`: with equal baskets, `CoreGoods.Mix s Q` for the
  basket of capital is the same lean bound for the compute, running-compute and
  administration baskets, and the existing `CoreGoods.price_eq`,
  `CoreGoods.basket_ok` and `CoreGoods.basket_best` stand as they are. Nothing
  is reproved; those three are applied by name.
- `likeN_witness`: two sectors with unlike value-added scales (`1 / 2` and `1`)
  and unlike capital parts (`1 / 8` and `1 / 4`) but one mix
  `(1 / 4, 1 / 2, 1 / 4)`. Each holds half of capital, half of labour and half
  of compute, and the price list at `(K, L, C) = (2, 3, 5)` is the price list
  at `(1, 1, 1)`, by `price_fixed_of_likeParts`.
- `likeG_witness`: a goods system whose four baskets are all `![1 / 2, 1 / 2]`,
  meeting `GoodsReg` and `Mix (1 / 2)`, with the headline goods statement
  applied to it.

## NEGATIVE

- `twoN_not_likeParts` and `twoN_price_moves_NEGATIVE`: drop the condition.
  `CoreSectors.twoN` has capital parts `1 / 4` and `1 / 2` against one labour
  part `7 / 16`, so it is not `LikeParts` (sector `0` holds `2 / 3` of capital
  but `4 / 5` of labour), and `CoreSectors.price_moves` gives a strictly lower
  price for good `1` at capital `2` than at capital `1`. The fixed price list
  of `price_fixed_of_likeParts` fails there.
- `twoG_not_likeBaskets_NEGATIVE`: like baskets are not needed on the goods side.
  `CoreGoods.twoG (1 / 2) ![1, 1 / 2]` meets `GoodsReg` and `Mix (1 / 2)`
  (`CoreGoods.twoG_reg`) while its capital basket `![1, 0]` and compute basket
  `![0, 1]` are not proportional at all. Unlike baskets stand in `CoreGoods`;
  unlike parts are what move sector prices.

## Limits (PARTIAL / OPEN)

- `LikeParts` is exact for the same allocation mix (`likeParts_iff_sameMix`) and
  sufficient for one fixed sector price list. That it is also necessary for a
  fixed price list for every positive `(K, L, C)`, every final-good mix and
  every good is **OPEN** here: `twoN` shows one unlike network whose price
  moves, not that every unlike network's every price must move. A price can
  stand still at two chosen levels, or for one chosen good, without like parts.
- No equilibrium join is claimed. Nothing here identifies `CoreGoods.price Q`
  for a named goods system `Q` with the fixed sector price list, puts named
  sector stocks and unlike household baskets in one loop, or removes the
  `CoreGoods` limit that unlike parts and unlike baskets together are OPEN.
  Under `LikeParts` the sector price list no longer moves, which removes the
  price obstruction named in `CoreGoodsMovingPrices` / `CoreGoodsLeontiefCD`;
  the stock, claim and basket identification is still to do.
- Labour has no basket field in `CoreGoods.Goods`: labour's part here is
  `N.ω h` and its allocation `CoreSectors.pL N h`. The basket statement is
  about `cap`, `chip`, `run` and `adm`, and it says proportional worth-one
  baskets collapse to one basket, so it cannot carry distinct capital and
  compute baskets in the same mix at different scales.
- Tastes are Cobb-Douglas, goods inputs in `CoreGoods` are fixed amounts,
  sector inputs in `CoreSectors` are Cobb-Douglas, and hours are fixed, as in
  the files reused.

## Reuse audit (names verified as text in the goods drafts and worktree copies)

- `CoreSectors`: `Net`, `NetReg`, `lam`, `sα`, `sω`, `sγ`, `pK`, `pL`, `pC`,
  `uu`, `gross`, `toFinal`, `price`, `shares_one`, `sα_pos`, `sω_pos`, `sγ_pos`,
  `parts`, `prodT`, `lam_unique`, `gross_pos`, `final_gross`, `twoN`,
  `twoN_reg`, `twoN_pos`, `twoN_parts`, `price_moves`.
- `CoreGoods`: `Goods`, `GoodsReg`, `Mix`, `price`, `price_eq`, `comp`, `worth`,
  `basket`, `basket_ok`, `basket_best`, `twoG`, `twoG_reg`.
- `CoreFirms.final`, `CoreFirms.make` (in `CoreSectors.final_gross` and the
  moving-prices / Leontief drafts), `HawkinsSimon.one_sub_mulVec_inv`,
  `HawkinsSimon.isUnit_one_sub`.
-/

namespace CoreGoodsLikeParts

open Finset

variable {G I : Type*} [Fintype G] [DecidableEq G]

/-! ## The condition -/

/-- **Like parts.** Capital, labour and compute are in the same mix in every
sector: one profile `(a, w, c)` of positive parts adding to one, scaled sector
by sector by a positive `t h`. The scale is how much of sector `h`'s value is
value added; the profile is the mix inside it. -/
def LikeParts (N : CoreSectors.Net G) : Prop :=
  ∃ (a w c : ℝ) (t : G → ℝ), 0 < a ∧ 0 < w ∧ 0 < c ∧ a + w + c = 1 ∧
    (∀ h, 0 < t h) ∧ ∀ h, N.α h = t h * a ∧ N.ω h = t h * w ∧ N.γ h = t h * c

/-- **The same mix, in allocation form.** Every sector holds the same part of
capital, of labour and of compute. -/
def SameMix (N : CoreSectors.Net G) : Prop :=
  ∀ h, CoreSectors.pK N h = CoreSectors.pL N h ∧
    CoreSectors.pK N h = CoreSectors.pC N h

section Sectors

variable {N : CoreSectors.Net G} (r : CoreSectors.NetReg N)
  (hl : ∀ g, 0 < CoreSectors.lam N g)

/-- **The profile and the scale are forced (PROVED).** Under `NetReg`, like parts can only be presented with the economy's own
parts `(sα N, sω N, sγ N)` as profile and each sector's value-added part
`α h + ω h + γ h` as scale. -/
include r in
theorem likeParts_canonical (h : LikeParts N) :
    ∀ h, N.α h = (N.α h + N.ω h + N.γ h) * CoreSectors.sα N ∧
      N.ω h = (N.α h + N.ω h + N.γ h) * CoreSectors.sω N ∧
      N.γ h = (N.α h + N.ω h + N.γ h) * CoreSectors.sγ N := by
  obtain ⟨a, w, c, t, -, -, -, habc, -, hparts⟩ := h
  have hα : ∀ h, N.α h = t h * a := fun h => (hparts h).1
  have hω : ∀ h, N.ω h = t h * w := fun h => (hparts h).2.1
  have hγ : ∀ h, N.γ h = t h * c := fun h => (hparts h).2.2
  have hsα : CoreSectors.sα N = a * ∑ h, CoreSectors.lam N h * t h := by
    unfold CoreSectors.sα
    rw [mul_sum]
    exact sum_congr rfl fun h _ => by rw [hα h]; ring
  have hsω : CoreSectors.sω N = w * ∑ h, CoreSectors.lam N h * t h := by
    unfold CoreSectors.sω
    rw [mul_sum]
    exact sum_congr rfl fun h _ => by rw [hω h]; ring
  have hsγ : CoreSectors.sγ N = c * ∑ h, CoreSectors.lam N h * t h := by
    unfold CoreSectors.sγ
    rw [mul_sum]
    exact sum_congr rfl fun h _ => by rw [hγ h]; ring
  have hsumt : ∑ h, CoreSectors.lam N h * t h = 1 := by
    have hshares := CoreSectors.shares_one r
    rw [hsα, hsω, hsγ, ← add_mul, ← add_mul, habc, one_mul] at hshares
    exact hshares
  have ha : a = CoreSectors.sα N := by rw [hsα, hsumt, mul_one]
  have hw : w = CoreSectors.sω N := by rw [hsω, hsumt, mul_one]
  have hc : c = CoreSectors.sγ N := by rw [hsγ, hsumt, mul_one]
  intro h
  have ht : t h = N.α h + N.ω h + N.γ h := by
    rw [hα h, hω h, hγ h]
    linear_combination -(t h) * habc
  exact ⟨by rw [hα h, ht, ha], by rw [hω h, ht, hw], by rw [hγ h, ht, hc]⟩

/-- **Like parts are exactly the same allocation mix (PROVED).** `LikeParts N`
holds if and only if every sector holds the same part of capital, labour and
compute (`pK = pL = pC` sector by sector). -/
include r hl in
theorem likeParts_iff_sameMix [Nonempty G] : LikeParts N ↔ SameMix N := by
  constructor
  · intro hlike h
    obtain ⟨hα, hω, hγ⟩ := likeParts_canonical r hlike h
    have eK : CoreSectors.pK N h
        = CoreSectors.lam N h * (N.α h + N.ω h + N.γ h) := by
      unfold CoreSectors.pK
      rw [hα, div_eq_iff (CoreSectors.sα_pos r hl).ne']
      ring
    have eL : CoreSectors.pL N h
        = CoreSectors.lam N h * (N.α h + N.ω h + N.γ h) := by
      unfold CoreSectors.pL
      rw [hω, div_eq_iff (CoreSectors.sω_pos r hl).ne']
      ring
    have eC : CoreSectors.pC N h
        = CoreSectors.lam N h * (N.α h + N.ω h + N.γ h) := by
      unfold CoreSectors.pC
      rw [hγ, div_eq_iff (CoreSectors.sγ_pos r hl).ne']
      ring
    exact ⟨eK.trans eL.symm, eK.trans eC.symm⟩
  · intro hmix
    have hsα := CoreSectors.sα_pos r hl
    have hsω := CoreSectors.sω_pos r hl
    have hsγ := CoreSectors.sγ_pos r hl
    have hcanon : ∀ h, N.α h = (N.α h + N.ω h + N.γ h) * CoreSectors.sα N ∧
        N.ω h = (N.α h + N.ω h + N.γ h) * CoreSectors.sω N ∧
        N.γ h = (N.α h + N.ω h + N.γ h) * CoreSectors.sγ N := by
      intro h
      obtain ⟨hmixL, hmixC⟩ := hmix h
      unfold CoreSectors.pK CoreSectors.pL at hmixL
      unfold CoreSectors.pK CoreSectors.pC at hmixC
      have hcrossL : N.α h * CoreSectors.sω N = N.ω h * CoreSectors.sα N := by
        have hdiv := (div_eq_div_iff hsα.ne' hsω.ne').mp hmixL
        refine mul_left_cancel₀ (hl h).ne' ?_
        linear_combination hdiv
      have hcrossC : N.α h * CoreSectors.sγ N = N.γ h * CoreSectors.sα N := by
        have hdiv := (div_eq_div_iff hsα.ne' hsγ.ne').mp hmixC
        refine mul_left_cancel₀ (hl h).ne' ?_
        linear_combination hdiv
      have hαsum : N.α h * (CoreSectors.sα N + CoreSectors.sω N
          + CoreSectors.sγ N) = N.α h := by
        rw [CoreSectors.shares_one r, mul_one]
      have hα : N.α h = (N.α h + N.ω h + N.γ h) * CoreSectors.sα N := by
        linear_combination -hαsum + hcrossL + hcrossC
      have hω : N.ω h = (N.α h + N.ω h + N.γ h) * CoreSectors.sω N := by
        refine mul_right_cancel₀ hsα.ne' ?_
        linear_combination -hcrossL + CoreSectors.sω N * hα
      have hγ : N.γ h = (N.α h + N.ω h + N.γ h) * CoreSectors.sγ N := by
        refine mul_right_cancel₀ hsα.ne' ?_
        linear_combination -hcrossC + CoreSectors.sγ N * hα
      exact ⟨hα, hω, hγ⟩
    exact ⟨CoreSectors.sα N, CoreSectors.sω N, CoreSectors.sγ N,
      fun h => N.α h + N.ω h + N.γ h, hsα, hsω, hsγ,
      CoreSectors.shares_one r,
      fun h => add_pos (add_pos (r.α_pos h) (r.ω_pos h)) (r.γ_pos h),
      hcanon⟩

/-- **Every sector's gross output scales by one factor (PROVED).** Under like
parts, from `(K, L, C) = (1, 1, 1)` to any positive `(K, L, C)`, each sector's
gross output is multiplied by `K ^ sα N * L ^ sω N * C ^ sγ N`, the same factor
for every sector. -/
include r hl in
theorem gross_scale_of_likeParts [Nonempty G] (hlike : LikeParts N)
    {K L C : ℝ} (hK : 0 < K) (hL : 0 < L) (hC : 0 < C) (g : G) :
    CoreSectors.gross N K L C g
      = CoreSectors.gross N 1 1 1 g
        * (K ^ CoreSectors.sα N * L ^ CoreSectors.sω N
          * C ^ CoreSectors.sγ N) := by
  set D : ℝ := CoreSectors.sα N * Real.log K + CoreSectors.sω N * Real.log L
    + CoreSectors.sγ N * Real.log C with hD
  have hξ : ∀ (K' L' C' : ℝ) (h : G),
      Real.log (CoreSectors.gross N K' L' C' h)
        - ∑ i, N.M i h * Real.log (CoreSectors.gross N K' L' C' i)
        = CoreSectors.uu N K' L' C' h := by
    intro K' L' C' h
    have h2 := congrFun (HawkinsSimon.one_sub_mulVec_inv (CoreSectors.prodT r)
      (CoreSectors.uu N K' L' C')) h
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h2
    unfold CoreSectors.gross
    simp only [Real.log_exp]
    exact h2
  obtain ⟨hpK, hpL, hpC, -⟩ := CoreSectors.parts r hl
  have huu : ∀ h, CoreSectors.uu N K L C h - CoreSectors.uu N 1 1 1 h
      = (N.α h + N.ω h + N.γ h) * D := by
    intro h
    obtain ⟨hα, hω, hγ⟩ := likeParts_canonical r hlike h
    unfold CoreSectors.uu
    rw [Real.log_mul (hpK h).ne' hK.ne', Real.log_mul (hpL h).ne' hL.ne',
      Real.log_mul (hpC h).ne' hC.ne']
    simp only [mul_one]
    linear_combination Real.log K * hα + Real.log L * hω + Real.log C * hγ
      - (N.α h + N.ω h + N.γ h) * hD
  set δ : G → ℝ := fun h => Real.log (CoreSectors.gross N K L C h)
    - Real.log (CoreSectors.gross N 1 1 1 h) with hδdef
  have hδeq : ∀ h, δ h - ∑ i, N.M i h * δ i
      = (N.α h + N.ω h + N.γ h) * D := by
    intro h
    have hsum : ∑ i, N.M i h * δ i
        = ∑ i, N.M i h * Real.log (CoreSectors.gross N K L C i)
          - ∑ i, N.M i h * Real.log (CoreSectors.gross N 1 1 1 i) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by
        show N.M i h * (Real.log (CoreSectors.gross N K L C i)
            - Real.log (CoreSectors.gross N 1 1 1 i)) = _
        ring
    show (Real.log (CoreSectors.gross N K L C h)
        - Real.log (CoreSectors.gross N 1 1 1 h)) - ∑ i, N.M i h * δ i = _
    rw [hsum]
    linear_combination hξ K L C h - hξ 1 1 1 h + huu h
  have hconsteq : ∀ h, D - ∑ i, N.M i h * D
      = (N.α h + N.ω h + N.γ h) * D := by
    intro h
    rw [← sum_mul]
    have hM : ∑ i, N.M i h = 1 - (N.α h + N.ω h + N.γ h) := by
      have hone := r.one h
      linarith
    rw [hM]
    ring
  have hδconst : δ = fun _ => D := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr
      (HawkinsSimon.isUnit_one_sub (CoreSectors.prodT r))
    funext h
    have e1 : ((1 - N.M.transpose).mulVec δ) h = δ h - ∑ i, N.M i h * δ i := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      congr 1
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    have e2 : ((1 - N.M.transpose).mulVec (fun _ => D)) h
        = D - ∑ i, N.M i h * D := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      congr 1
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [e1, e2, hδeq h, hconsteq h]
  have hlog : Real.log (CoreSectors.gross N K L C g)
      = Real.log (CoreSectors.gross N 1 1 1 g) + D := by
    have hg := congrFun hδconst g
    change Real.log (CoreSectors.gross N K L C g)
        - Real.log (CoreSectors.gross N 1 1 1 g) = D at hg
    linarith
  have hexpK : Real.exp (CoreSectors.sα N * Real.log K)
      = K ^ CoreSectors.sα N := by
    rw [Real.rpow_def_of_pos hK, mul_comm]
  have hexpL : Real.exp (CoreSectors.sω N * Real.log L)
      = L ^ CoreSectors.sω N := by
    rw [Real.rpow_def_of_pos hL, mul_comm]
  have hexpC : Real.exp (CoreSectors.sγ N * Real.log C)
      = C ^ CoreSectors.sγ N := by
    rw [Real.rpow_def_of_pos hC, mul_comm]
  calc CoreSectors.gross N K L C g
      = Real.exp (Real.log (CoreSectors.gross N 1 1 1 g) + D) := by
        rw [← hlog, Real.exp_log (CoreSectors.gross_pos N K L C g)]
    _ = CoreSectors.gross N 1 1 1 g
        * (K ^ CoreSectors.sα N * L ^ CoreSectors.sω N
          * C ^ CoreSectors.sγ N) := by
        rw [hD, Real.exp_add, Real.exp_log (CoreSectors.gross_pos N 1 1 1 g),
          Real.exp_add, Real.exp_add, hexpK, hexpL, hexpC]

/-- **One fixed price list under like parts (PROVED).** The sector prices at
final output are the same list at every positive capital, labour and compute:
final output and every sector's gross output scale by the same factor
(`CoreSectors.final_gross` and `gross_scale_of_likeParts`), so the factor
cancels in every price. -/
include r hl in
theorem price_fixed_of_likeParts [Nonempty G] (hlike : LikeParts N)
    {K L C : ℝ} (hK : 0 < K) (hL : 0 < L) (hC : 0 < C) (g : G) :
    CoreSectors.price N
        (CoreFirms.final N.θ (CoreSectors.toFinal N K L C)) K L C g
      = CoreSectors.price N
        (CoreFirms.final N.θ (CoreSectors.toFinal N 1 1 1)) 1 1 1 g := by
  have hY := CoreSectors.final_gross r hl hK hL hC
  have hY1 := CoreSectors.final_gross r hl one_pos one_pos one_pos
  unfold CoreFirms.make at hY hY1
  simp only [Real.one_rpow, mul_one] at hY1
  have hF : (0:ℝ) < K ^ CoreSectors.sα N * L ^ CoreSectors.sω N
      * C ^ CoreSectors.sγ N :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos hK _) (Real.rpow_pos_of_pos hL _))
      (Real.rpow_pos_of_pos hC _)
  unfold CoreSectors.price
  rw [hY, hY1, gross_scale_of_likeParts r hl hlike hK hL hC g]
  rw [show CoreSectors.lam N g
        * (CoreSectors.lvl N * (K ^ CoreSectors.sα N * L ^ CoreSectors.sω N
          * C ^ CoreSectors.sγ N))
      = (CoreSectors.lam N g * CoreSectors.lvl N)
        * (K ^ CoreSectors.sα N * L ^ CoreSectors.sω N
          * C ^ CoreSectors.sγ N) by ring,
    mul_div_mul_right _ _ hF.ne']

end Sectors

/-! ## The baskets in `CoreGoods`: proportional worth-one baskets are one basket -/

/-- **Like baskets.** The compute, running-compute and administration baskets
are proportional to the basket of capital, good by good. -/
def LikeBaskets (Q : CoreGoods.Goods G I) : Prop :=
  ∃ c d e : ℝ, (∀ g, Q.chip g = c * Q.cap g) ∧ (∀ g, Q.run g = d * Q.cap g)
    ∧ ∀ g, Q.adm g = e * Q.cap g

section Goods

variable {Q : CoreGoods.Goods G I} (rq : CoreGoods.GoodsReg Q)

/-- **Proportional worth-one baskets are equal (PROVED).** Each basket is worth
one at `CoreGoods.price` under `GoodsReg`, so a basket proportional to the
basket of capital has scalar one and is that basket. -/
include rq in
theorem likeBaskets_iff_eq :
    LikeBaskets Q ↔ Q.chip = Q.cap ∧ Q.run = Q.cap ∧ Q.adm = Q.cap := by
  constructor
  · rintro ⟨c, d, e, hchip, hrun, hadm⟩
    have scalar : ∀ (x : G → ℝ) (k : ℝ), (∀ g, x g = k * Q.cap g) →
        ∑ g, CoreGoods.price Q g * x g = 1 → k = 1 := by
      intro x k hx hxone
      have hsum : ∑ g, CoreGoods.price Q g * x g
          = k * ∑ g, CoreGoods.price Q g * Q.cap g := by
        rw [mul_sum]
        exact sum_congr rfl fun g _ => by rw [hx g]; ring
      rw [hxone, rq.cap_one, mul_one] at hsum
      exact hsum.symm
    have hc : c = 1 := scalar Q.chip c hchip rq.chip_one
    have hd : d = 1 := scalar Q.run d hrun rq.run_one
    have he : e = 1 := scalar Q.adm e hadm rq.adm_one
    exact ⟨funext fun g => by rw [hchip g, hc, one_mul],
      funext fun g => by rw [hrun g, hd, one_mul],
      funext fun g => by rw [hadm g, he, one_mul]⟩
  · rintro ⟨hchip, hrun, hadm⟩
    exact ⟨1, 1, 1, fun g => by rw [hchip]; simp,
      fun g => by rw [hrun]; simp, fun g => by rw [hadm]; simp⟩

/-- **Mix, prices and best baskets with like baskets (PROVED).** `Mix s Q` for
the basket of capital is then the same lean bound for the compute,
running-compute and administration baskets, and `CoreGoods.price_eq`,
`CoreGoods.basket_ok` and `CoreGoods.basket_best` are applied by name. -/
include rq in
theorem likeBaskets_mix_price_basket {s : ℝ} (hm : CoreGoods.Mix s Q)
    (hlike : LikeBaskets Q) :
    (∀ j g, s * (CoreGoods.price Q g * Q.chip g) ≤ Q.θ j g
      ∧ s * (CoreGoods.price Q g * Q.run g) ≤ Q.θ j g
      ∧ s * (CoreGoods.price Q g * Q.adm g) ≤ Q.θ j g)
    ∧ (∀ h, CoreGoods.price Q h
        = ∑ g, CoreGoods.price Q g * Q.A g h + Q.b h)
    ∧ ∀ (j : I) (e : ℝ), 0 ≤ e → (∀ g, 0 ≤ CoreGoods.basket Q j e g)
        ∧ ∑ g, CoreGoods.price Q g * CoreGoods.basket Q j e g = e
        ∧ ∀ x : G → ℝ, (∀ g, 0 ≤ x g) →
            ∑ g, CoreGoods.price Q g * x g ≤ e →
            CoreGoods.comp (Q.θ j) x ≤ CoreGoods.worth Q j * e := by
  obtain ⟨hchip, hrun, hadm⟩ := (likeBaskets_iff_eq rq).mp hlike
  refine ⟨fun j g => ?_, fun h => CoreGoods.price_eq rq h,
    fun j e he => ⟨(CoreGoods.basket_ok rq j he).1,
      (CoreGoods.basket_ok rq j he).2.1,
      fun x hx hcost => CoreGoods.basket_best rq j hx hcost⟩⟩
  rw [hchip, hrun, hadm]
  exact ⟨hm j g, hm j g, hm j g⟩

end Goods

/-! ## Witness: unlike scales, one mix -/

/-- Two sectors, one mix `(1 / 4, 1 / 2, 1 / 4)` of capital, labour and compute,
at unlike scales `1 / 2` and `1`: capital parts `1 / 8` and `1 / 4`, and the
first sector uses half a unit of the second good per unit of value. Only the
first sector's good goes into the final good. -/
noncomputable def likeN : CoreSectors.Net (Fin 2) where
  A := fun _ => 16
  α := ![1 / 8, 1 / 4]
  ω := ![1 / 4, 1 / 2]
  γ := ![1 / 8, 1 / 4]
  M := !![0, 0; 1 / 2, 0]
  θ := ![1, 0]

theorem likeN_reg : CoreSectors.NetReg likeN where
  A_pos := fun _ => by norm_num [likeN]
  α_pos := fun h => by fin_cases h <;> norm_num [likeN]
  ω_pos := fun h => by fin_cases h <;> norm_num [likeN]
  γ_pos := fun h => by fin_cases h <;> norm_num [likeN]
  M_nonneg := fun g h => by fin_cases g <;> fin_cases h <;> norm_num [likeN]
  one := fun h => by fin_cases h <;> norm_num [likeN, Fin.sum_univ_two]
  θ_nonneg := fun g => by fin_cases g <;> norm_num [likeN]
  θ_sum := by norm_num [likeN, Fin.sum_univ_two]

theorem likeN_lam : CoreSectors.lam likeN = ![1, 1 / 2] :=
  CoreSectors.lam_unique likeN_reg fun g => by
    fin_cases g <;> norm_num [likeN, Fin.sum_univ_two]

theorem likeN_pos (g : Fin 2) : 0 < CoreSectors.lam likeN g := by
  rw [likeN_lam]
  fin_cases g <;> norm_num

theorem likeN_shares : CoreSectors.sα likeN = 1 / 4
    ∧ CoreSectors.sω likeN = 1 / 2 ∧ CoreSectors.sγ likeN = 1 / 4 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold CoreSectors.sα
    rw [likeN_lam]
    norm_num [likeN, Fin.sum_univ_two]
  · unfold CoreSectors.sω
    rw [likeN_lam]
    norm_num [likeN, Fin.sum_univ_two]
  · unfold CoreSectors.sγ
    rw [likeN_lam]
    norm_num [likeN, Fin.sum_univ_two]

theorem likeN_likeParts : LikeParts likeN :=
  ⟨1 / 4, 1 / 2, 1 / 4, ![1 / 2, 1], by norm_num, by norm_num, by norm_num,
    by norm_num, fun h => by fin_cases h <;> norm_num,
    fun h => by
      fin_cases h <;> refine ⟨?_, ?_, ?_⟩ <;> norm_num [likeN]⟩

/-- **Witness (PROVED).** The two sectors of `likeN` have unlike capital parts
and unlike value-added scales, but like parts: each holds half of capital, half
of labour and half of compute, and the price list at `(K, L, C) = (2, 3, 5)` is
the price list at `(1, 1, 1)`. -/
theorem likeN_witness :
    CoreSectors.NetReg likeN ∧ LikeParts likeN ∧ SameMix likeN
      ∧ (∀ h, CoreSectors.pK likeN h = 1 / 2)
      ∧ likeN.α 0 ≠ likeN.α 1
      ∧ ∀ g, CoreSectors.price likeN
            (CoreFirms.final likeN.θ (CoreSectors.toFinal likeN 2 3 5)) 2 3 5 g
          = CoreSectors.price likeN
            (CoreFirms.final likeN.θ (CoreSectors.toFinal likeN 1 1 1)) 1 1 1 g := by
  refine ⟨likeN_reg, likeN_likeParts,
    (likeParts_iff_sameMix likeN_reg likeN_pos).mp likeN_likeParts,
    fun h => ?_, by norm_num [likeN], fun g => ?_⟩
  · unfold CoreSectors.pK
    rw [likeN_lam, likeN_shares.1]
    fin_cases h <;> norm_num [likeN]
  · exact price_fixed_of_likeParts likeN_reg likeN_pos likeN_likeParts
      (by norm_num) (by norm_num) (by norm_num) g

/-! ## Witness: one basket for capital, compute and administration -/

/-- Goods with no goods inputs, each good worth one, equal tastes, and one
basket `![1 / 2, 1 / 2]` for capital, compute, running compute and
administration alike. -/
noncomputable def likeG : CoreGoods.Goods (Fin 2) (Fin 2) where
  A := 0
  b := ![1, 1]
  θ := fun _ => ![1 / 2, 1 / 2]
  cap := ![1 / 2, 1 / 2]
  chip := ![1 / 2, 1 / 2]
  run := ![1 / 2, 1 / 2]
  adm := ![1 / 2, 1 / 2]

theorem likeG_price : CoreGoods.price likeG = ![1, 1] := by
  simp [CoreGoods.price, likeG]

theorem likeG_reg : CoreGoods.GoodsReg likeG where
  prod := ⟨fun i j => by simp [likeG], fun _ => 1, fun _ => one_pos,
    fun i => by simp [likeG, Matrix.mulVec, dotProduct]⟩
  b_pos := fun g => by fin_cases g <;> norm_num [likeG]
  θ_nonneg := fun _ g => by fin_cases g <;> norm_num [likeG]
  θ_sum := fun _ => by norm_num [likeG, Fin.sum_univ_two]
  cap_nonneg := fun g => by fin_cases g <;> norm_num [likeG]
  cap_one := by rw [likeG_price]; norm_num [likeG, Fin.sum_univ_two]
  chip_nonneg := fun g => by fin_cases g <;> norm_num [likeG]
  chip_one := by rw [likeG_price]; norm_num [likeG, Fin.sum_univ_two]
  run_nonneg := fun g => by fin_cases g <;> norm_num [likeG]
  run_one := by rw [likeG_price]; norm_num [likeG, Fin.sum_univ_two]
  adm_nonneg := fun g => by fin_cases g <;> norm_num [likeG]
  adm_one := by rw [likeG_price]; norm_num [likeG, Fin.sum_univ_two]

theorem likeG_mix : CoreGoods.Mix (1 / 2) likeG := by
  intro j g
  rw [likeG_price]
  fin_cases g <;> norm_num [likeG]

theorem likeG_likeBaskets : LikeBaskets likeG :=
  ⟨1, 1, 1, fun g => by simp [likeG], fun g => by simp [likeG],
    fun g => by simp [likeG]⟩

/-- **Witness (PROVED).** `likeG` meets `GoodsReg`, `Mix (1 / 2)` and
`LikeBaskets`, and the headline goods statement applies to it: the lean bound
holds for every basket, prices cover inputs and value added, and spending `2`
buys a best basket costing `2`. -/
theorem likeG_witness :
    CoreGoods.GoodsReg likeG ∧ CoreGoods.Mix (1 / 2) likeG
      ∧ LikeBaskets likeG
      ∧ (∀ j g, (1 / 2 : ℝ) * (CoreGoods.price likeG g * likeG.chip g)
          ≤ likeG.θ j g)
      ∧ (∀ h, CoreGoods.price likeG h
          = ∑ g, CoreGoods.price likeG g * likeG.A g h + likeG.b h)
      ∧ ∑ g, CoreGoods.price likeG g * CoreGoods.basket likeG 0 2 g = 2 := by
  obtain ⟨hmix, hprice, hbasket⟩ :=
    likeBaskets_mix_price_basket likeG_reg likeG_mix likeG_likeBaskets
  exact ⟨likeG_reg, likeG_mix, likeG_likeBaskets,
    fun j g => (hmix j g).1, hprice, (hbasket 0 2 (by norm_num)).2.1⟩

/-! ## NEGATIVE: dropping the condition -/

/-- Sector `0` of `twoN` holds `4 / 5` of labour, against `2 / 3` of capital
(`CoreSectors.twoN_parts`). -/
theorem pL_twoN_zero : CoreSectors.pL CoreSectors.twoN 0 = 4 / 5 := by
  unfold CoreSectors.pL
  rw [CoreSectors.twoN_lam, CoreSectors.twoN_parts.2.1]
  norm_num [CoreSectors.twoN]

/-- **NEGATIVE: `twoN` does not have like parts (PROVED).** Its capital parts
are unlike against one labour part, so sector `0` holds unlike parts of capital
and labour, against `likeParts_iff_sameMix`. -/
theorem twoN_not_likeParts : ¬ LikeParts CoreSectors.twoN := by
  intro hlike
  have hmix := ((likeParts_iff_sameMix CoreSectors.twoN_reg
    CoreSectors.twoN_pos).mp hlike 0).1
  rw [CoreSectors.twoN_parts.2.2.2.1, pL_twoN_zero] at hmix
  norm_num at hmix

/-- **NEGATIVE: without like parts the price moves (PROVED).** This is
`CoreSectors.price_moves` at capital `1` against capital `2`, labour and
compute `1`: the fixed price list of `price_fixed_of_likeParts` fails for
`twoN`. -/
theorem twoN_price_moves_NEGATIVE :
    CoreSectors.price CoreSectors.twoN
        (CoreFirms.final CoreSectors.twoN.θ
          (CoreSectors.toFinal CoreSectors.twoN 2 1 1)) 2 1 1 1
      < CoreSectors.price CoreSectors.twoN
        (CoreFirms.final CoreSectors.twoN.θ
          (CoreSectors.toFinal CoreSectors.twoN 1 1 1)) 1 1 1 1 :=
  CoreSectors.price_moves one_pos (by norm_num) one_pos one_pos

/-- **NEGATIVE: unlike baskets stand without like baskets (PROVED).**
`twoG (1 / 2) ![1, 1 / 2]` meets `GoodsReg` and `Mix (1 / 2)`, while its
capital basket `![1, 0]` and compute basket `![0, 1]` are not proportional.
Like baskets are not what `Mix` or the goods balance needs; like parts are
what the fixed sector price list needs. -/
theorem twoG_not_likeBaskets_NEGATIVE :
    CoreGoods.GoodsReg (CoreGoods.twoG (1 / 2) ![1, 1 / 2])
      ∧ CoreGoods.Mix (1 / 2) (CoreGoods.twoG (1 / 2) ![1, 1 / 2])
      ∧ ¬ LikeBaskets (CoreGoods.twoG (1 / 2) ![1, 1 / 2]) := by
  obtain ⟨r, hm⟩ := CoreGoods.twoG_reg (s := 1 / 2) (by norm_num) (by norm_num)
    (t := ![1, 1 / 2]) (fun j => by fin_cases j <;> norm_num)
  refine ⟨r, hm, ?_⟩
  rintro ⟨c, -, -, hchip, -, -⟩
  have h1 := hchip 1
  norm_num [CoreGoods.twoG] at h1

end CoreGoodsLikeParts

#print axioms CoreGoodsLikeParts.likeParts_canonical
#print axioms CoreGoodsLikeParts.likeParts_iff_sameMix
#print axioms CoreGoodsLikeParts.gross_scale_of_likeParts
#print axioms CoreGoodsLikeParts.price_fixed_of_likeParts
#print axioms CoreGoodsLikeParts.likeBaskets_iff_eq
#print axioms CoreGoodsLikeParts.likeBaskets_mix_price_basket
#print axioms CoreGoodsLikeParts.likeN_witness
#print axioms CoreGoodsLikeParts.likeG_witness
#print axioms CoreGoodsLikeParts.twoN_not_likeParts
#print axioms CoreGoodsLikeParts.twoN_price_moves_NEGATIVE
#print axioms CoreGoodsLikeParts.twoG_not_likeBaskets_NEGATIVE
