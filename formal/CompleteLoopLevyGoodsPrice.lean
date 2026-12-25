/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopRepairInfinite

/-!
# The levy's cost at a real price

In the loop with no last date a unit of funding costs a share of output
(`shareCost`): `CompleteLoopRepairInfinite.infinite_react` and
`infinite_bounded` are proved at that price. A unit that costs a fixed
amount of goods (`goodsCost`), a real price that does not move with output,
is proved on finite trees (`CompleteLoopRepairEquilibrium.institution_goods`)
and its flat levy is impossible with no last date
(`fixed_cost_infinite_NEGATIVE`). This file names the exact point where the
infinite proof stops, and the band on which the real price is safe.

## PROVED

- `goods_tx_le_band`: on capital at or above a floor `m`, a levy whose
  goods cost fits in the share `lbar` of output at `m` fits at every higher
  capital. Output does not fall, so the real price does not rise against it.
- `goods_covers_band`: wages cover a goods-price levy at every capital at
  or above a floor where they cover it (`covers_up`).
- `share_covers_everywhere`: by contrast a share-price levy is covered at
  some capital exactly when at every capital (`share_covers_iff`).

## NEGATIVE

- `goods_ilevy_NEGATIVE`: no levy of one unit or more at a positive goods
  price meets `ILevy`, the condition the infinite-tree existence proof
  asks for, because that condition must hold at every positive capital and
  output is arbitrarily small near zero capital. This is why
  `few_closures` cannot be fed a goods price as it stands: its `tx_le`
  has no floor. The finite proof checks the levy only above its floor.
- `goods_covers_fails_small`: at small enough capital wages do not cover
  one unit at any positive goods price.

## Limits

- Existence with no last date at a goods price, for a levy that reacts, is
  still OPEN. What is proved here is the obstruction in the present
  machinery and safety on a band. A band-restricted `ILevy`, with the floor
  carried through `few_closures`, is the missing step.
- Chosen hours at a goods price are not here either:
  `CompleteLoopRepairHours` is at a share price.
- A flat goods-price levy with no last date is not open; it is impossible
  (`fixed_cost_infinite_NEGATIVE`).
-/

namespace CompleteLoopLevyGoodsPrice

open Finset Filter Topology
open CompleteLoopOneChain CompleteLoopCapitalRange CompleteLoopRepairTree
  CompleteLoopTreeRangeInfinite CompleteLoopRepairInfinite
  CompleteLoopTreeInf

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  {E : Econ I κ J} {lbar : ℝ}

/-- **Output is arbitrarily small near zero capital (PROVED).** For any
bound and any positive amount, at some positive capital the bound times
output is below that amount. -/
theorem small_output (H : Tech E) (B : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ K > 0, B * E.Y K < c := by
  have hα : 0 < E.P.α := H.reg.α_pos
  have htend : Tendsto (fun K : ℝ => K ^ E.P.α) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 E.P.α (Or.inr hα.le)).tendsto
    rw [Real.zero_rpow hα.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun K : ℝ => (|B| * |capScale E.P|) * K ^ E.P.α)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using htend.const_mul (|B| * |capScale E.P|)
  have hev := hlim.eventually (gt_mem_nhds hc)
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨K, hK, hlt⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨K, hK, ?_⟩
  have hY := Y_le H K
  have hYK : 0 < E.Y K := Y_pos H hK
  have h1 : B * E.Y K ≤ |B| * E.Y K :=
    mul_le_mul_of_nonneg_right (le_abs_self B) hYK.le
  have h2 : |B| * E.Y K ≤ (|B| * |capScale E.P|) * K ^ E.P.α := by
    have hKα : 0 ≤ K ^ E.P.α := Real.rpow_nonneg hK.le _
    calc |B| * E.Y K ≤ |B| * (capScale E.P * K ^ E.P.α) :=
          mul_le_mul_of_nonneg_left hY (abs_nonneg B)
      _ ≤ |B| * (|capScale E.P| * K ^ E.P.α) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (le_abs_self _) hKα) (abs_nonneg B)
      _ = (|B| * |capScale E.P|) * K ^ E.P.α := by ring
  exact (h1.trans h2).trans_lt hlt

/-- **NEGATIVE: a goods price does not meet the infinite-tree condition.**
A levy of at least one unit at some node, at a positive price in goods,
fails `ILevy` at small enough capital, whatever the share `lbar`. -/
theorem goods_ilevy_NEGATIVE {S : Type*} {lev : IHist S → ℕ}
    {kap : IHist S → ℝ} {c : ℝ} (H : Tech E) (hc : 0 < c)
    {n : IHist S} (hn : 1 ≤ lev n) :
    ¬ ILevy E lbar (fun m _ => (lev m : ℝ) * c) kap := by
  intro hL
  obtain ⟨K, hK, hlt⟩ := small_output H lbar hc
  have hle := hL.tx_le n K hK
  have hlev : (1 : ℝ) * c ≤ (lev n : ℝ) * c :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hc.le
  simp at hlev
  linarith

/-- **NEGATIVE: wages do not cover a goods price at small capital.** One
unit at any positive goods price is more than labour's share of output at
small enough capital. -/
theorem goods_covers_fails_small {c : ℝ} (H : Tech E) (hc : 0 < c) :
    ∃ K > 0, ¬ Covers E (goodsCost c) 1 K := by
  obtain ⟨K, hK, hlt⟩ := small_output H (1 - E.P.α - E.P.γ) hc
  refine ⟨K, hK, ?_⟩
  unfold Covers goodsCost
  simp
  linarith

/-- **On a band, the real price is safe (PROVED).** If a levy's goods cost
fits in the share `lbar` of output at the floor `m`, it fits at every
capital at or above `m`. -/
theorem goods_tx_le_band (p : Prim E lbar) {m c : ℝ} (hm : 0 < m)
    {lev : ℕ} (hlev : (lev : ℝ) * c ≤ lbar * E.Y m)
    {K : ℝ} (hK : m ≤ K) : (lev : ℝ) * c ≤ lbar * E.Y K :=
  hlev.trans (mul_le_mul_of_nonneg_left (p.Y_mono hm hK) p.lbar_nonneg)

/-- **Wages cover a goods-price levy above the floor (PROVED).** Cover at
the floor is enough, at every higher capital. -/
theorem goods_covers_band {c : ℝ} (H : Tech E) (hc : 0 ≤ c)
    {lev : ℕ} {m K : ℝ} (hm : 0 < m) (hmK : m ≤ K)
    (h : Covers E (goodsCost c) lev m) : Covers E (goodsCost c) lev K :=
  covers_up H (goodsCost_ok H hc) hm hmK h

/-- **The share price has no such floor (PROVED).** A levy at a share of
output is covered at one positive capital exactly when at every positive
capital, which is why the infinite proof works at that price. -/
theorem share_covers_everywhere {u : ℝ} (H : Tech E) {lev : ℕ}
    {K K' : ℝ} (hK : 0 < K) (hK' : 0 < K') :
    Covers E (shareCost E u) lev K ↔ Covers E (shareCost E u) lev K' := by
  rw [share_covers_iff H hK, share_covers_iff H hK']

end CompleteLoopLevyGoodsPrice

#print axioms CompleteLoopLevyGoodsPrice.small_output
#print axioms CompleteLoopLevyGoodsPrice.goods_ilevy_NEGATIVE
#print axioms CompleteLoopLevyGoodsPrice.goods_covers_fails_small
#print axioms CompleteLoopLevyGoodsPrice.goods_tx_le_band
#print axioms CompleteLoopLevyGoodsPrice.goods_covers_band
#print axioms CompleteLoopLevyGoodsPrice.share_covers_everywhere
