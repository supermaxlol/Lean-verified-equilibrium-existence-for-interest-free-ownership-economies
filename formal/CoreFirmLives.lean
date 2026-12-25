/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreHits

/-!
# Firms that enter, leave and fail

**Status: PROVED.**

In the core one producer makes everything, and in `CoreSectors` one in each sector. Here each
sector has many firms, and firms come and go. **This changes nothing for households, for two
reasons: returns to scale are constant, and all firms that are there use the sector's one best
technique.** Then a firm with a tenth of the inputs makes a tenth of the output, and it
does not matter who holds which part. Where one of the two reasons fails, so does the result, and
the NEGATIVEs below show how.

A history of firms (`Lives`) gives each firm a size, a skill and a damage at every node, and
all three may follow what has happened. A firm enters when its size goes from zero to
positive, and leaves the other way. A firm **fails** when a shock damages its stock, or when it
loses its skill. Failing is not bankruptcy: there is no debt here, so no promise is broken.
What a shock destroys is paid through the shared levy of `CoreHits`, by named people.

## Results

- `firm_loop` (**PROVED**): for each pattern of damage to the sectors there is one equilibrium
  with no last date, and it serves every history of firms with that damage. At every node
  (`FirmNode`) the firms' stocks, labour, compute, goods and output add up to the sector's. Each
  firm makes its output itself and breaks even. No firm on the list, there or not, has a
  plan of any size with a profit. Households own each firm, and claims on all firms return the
  same. A firm never loses more than it has, and named people pay for each loss. Between
  nodes (`FirmStep`) each holder's claims are accounted for. Who holds a firm that leaves
  moves what is left of it into the sector's other firms.
- `FirmNode.leaves` (**PROVED**): a firm that has lost its skill loses on every plan that makes
  anything. So leaving is its own best choice.
- `separate_firms` (**PROVED**): no plan of separate claims on firms does better than the pool.
- `lives_witness` (**PROVED**): yearly numbers. A cut hits a firm, which loses less than it has. At
  the next date it has lost its skill and has left, and another firm has entered and holds the
  sector's stock.

## NEGATIVE

- `better_firm_NEGATIVE`: at any prices at which a firm with the common technique breaks even, one
  firm with a better technique kept to itself has profit without bound.
- `fixed_cost_NEGATIVE`: with a cost for each firm and date that does not grow with size, every
  firm that is there loses at the core's prices, however small the cost.
- `least_size_NEGATIVE`: with a least stock for each firm, a sector has room for only so many
  firms, and for none if its stock is below that.
- `alone_NEGATIVE`: if the holders of a failed firm paid for its loss alone, claims on firms would
  not return the same.

The second and third show that the core's allocation is not one that such firms would carry
out. They do not show that no other equilibrium exists.

## Limits

- Size, skill and damage are data. People know their chances. The theory does not decide how
  many firms there are or which of them grow, since with constant returns nobody gains or
  loses by it.
- Capital moves between firms of one sector at the start of a date, at no cost and at its
  full worth. So a firm that leaves hands on all that is left of it.
- The damage is a bounded part of output, at most a part `b` for a firm of size one, and it is
  mended the same date, as in `CoreHits`.
- A firm that is hit still produces in full at that date, as in `CoreHits`. The loss comes out of what
  is made. So it is the loss of skill that makes a firm leave, not the damage.
- No debt and no default. No firm has power over prices. No firm keeps a better
  technique to itself, so there is no reward for finding one.
- The list of firms is finite.
-/

namespace CoreFirmLives

open Finset hiding mk
open CoreSectors CoreByPlace CoreHits
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk
  CompleteLoopRepairTree CompleteLoopRepairLedger CompleteLoopRepairInfinite CompleteLoopNodeRange
  CompleteLoopVoteTreeHouse CompleteLoopVoteTree CompleteLoopVoteTreeRange CompleteLoopVoteTight
  CompleteLoopVoteNode CompleteLoopVoteTreeChain CompleteLoopVoteTreeCut CompleteLoopVoteTreeJoin
  CompleteLoopVoteMarket CrraGeneralSigma CoreJointTuple
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par)
open VotingRulesOnMenu (VotingRule)

variable {G F : Type*} [Fintype G] [DecidableEq G] [Fintype F]

/-! ## A firm of any size makes its part -/

omit [DecidableEq G] in
/-- **Constant returns (PROVED).** With the part `t` of every input a firm makes the part `t`. -/
theorem mk_scale {N : Net G} (r : NetReg N) (g : G) {t k l c : ℝ} (ht : 0 ≤ t) (hk : 0 ≤ k)
    (hl : 0 ≤ l) (hc : 0 ≤ c) {y : G → ℝ} (hy : ∀ h, 0 ≤ y h) :
    mk N g (t * k) (t * l) (t * c) (fun h => t * y h) = t * mk N g k l c y := by
  rcases ht.eq_or_lt with rfl | ht'
  · unfold mk
    rw [zero_mul, Real.zero_rpow (r.α_pos g).ne']; ring
  · unfold mk
    rw [Real.mul_rpow ht hk, Real.mul_rpow ht hl, Real.mul_rpow ht hc]
    have h1 : ∏ h, (t * y h) ^ N.M h g = t ^ (∑ h, N.M h g) * ∏ h, y h ^ N.M h g := by
      rw [Real.rpow_sum_of_pos ht' (fun h => N.M h g), ← prod_mul_distrib]
      exact prod_congr rfl fun h _ => Real.mul_rpow ht (hy h)
    have h2 : t ^ N.α g * t ^ N.ω g * t ^ N.γ g * t ^ (∑ h, N.M h g) = t := by
      rw [← Real.rpow_add ht', ← Real.rpow_add ht', ← Real.rpow_add ht', r.one g, Real.rpow_one]
    rw [h1]
    linear_combination (N.A g * (k ^ N.α g * l ^ N.ω g * c ^ N.γ g * ∏ h, y h ^ N.M h g)) * h2

/-- What the firms of sector `g` have of something, added up. -/
def inSec (sec : F → G) (v : F → ℝ) (g : G) : ℝ := ∑ f, if sec f = g then v f else 0

omit [Fintype G] in
theorem inSec_mul (sec : F → G) (v : F → ℝ) (w : G → ℝ) (g : G) :
    inSec sec (fun f => v f * w (sec f)) g = inSec sec v g * w g := by
  unfold inSec
  rw [sum_mul]
  refine sum_congr rfl fun f _ => ?_
  beta_reduce
  split_ifs with h
  · rw [h]
  · rw [zero_mul]

section Node

variable {Nd I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
variable (N : Net G) (V : VTree Nd I κ J) (z : Plan Nd) (a : I → Nd → ℝ) (sec : F → G)

/-- What a plan costs at the prices in force: capital, labour, compute and goods. -/
noncomputable def cost (n : Nd) (k l c : ℝ) (y : G → ℝ) : ℝ :=
  V.P.α * yN V plain z n / kN V plain z n * k + (1 - V.P.α - V.P.γ) * yN V plain z n / V.P.Lbar * l
    + priceC V z n * c + ∑ h, pr' N V z n h * y h

/-- What firm `f` of size `s f` holds, hires and uses, and what it makes. -/
noncomputable def fK (s : F → ℝ) (n : Nd) (f : F) : ℝ := s f * stock N V z n (sec f)
noncomputable def fL (s : F → ℝ) (f : F) : ℝ := s f * (pL N (sec f) * V.P.Lbar)
noncomputable def fC (s : F → ℝ) (n : Nd) (f : F) : ℝ := s f * (pC N (sec f) * used V z n)
noncomputable def fG (s : F → ℝ) (n : Nd) (f : F) (h : G) : ℝ :=
  s f * inter N (kN V plain z n) V.P.Lbar (used V z n) h (sec f)
noncomputable def fMade (s : F → ℝ) (n : Nd) (f : F) : ℝ := s f * made N V z n (sec f)

/-- Household `j`'s claims on firm `f`. -/
noncomputable def fClaim (s : F → ℝ) (n : Nd) (f : F) (j : I) : ℝ := s f * claim N V a n (sec f) j

/-- What a shock destroys of firm `f`'s stock, and what household `j` pays of it. -/
noncomputable def fLoss (d : F → ℝ) (n : Nd) (f : F) : ℝ := d f * yN V plain z n
noncomputable def fPays (d : F → ℝ) (n : Nd) (f : F) (j : I) : ℝ :=
  (xN V plain z a n j * z n 2 + V.lab j n * (1 - z n 2)) * fLoss V z d n f

/-- What a claim on firm `f` returns: the stock's part of the firm's sales, less its part of
what is levied, its part of the compute rent that is not invested, and what wear leaves. -/
noncomputable def fRet (s : F → ℝ) (n : Nd) (f : F) : ℝ :=
  (N.α (sec f) * (pr' N V z n (sec f) * fMade N V z sec s n f)
      - s f * pK N (sec f) * (z n 2 * V.lam n * yN V plain z n)
      + s f * pK N (sec f) * (rnN V plain z n - iN V plain z n)) / fK N V z sec s n f + (1 - V.P.δ)

/-- What household `j` moves into firm `f` out of the sector's other firms, on the way to the
next node: sizes go from `s` to `s'`. -/
noncomputable def moved (s s' : F → ℝ) (k : Nd) (f : F) (j : I) : ℝ :=
  (s' f - s f) * claim N V a k (sec f) j

/-- **The firms at a node.** `s` is their size, `d` the damage to them, `q` their skill. -/
structure FirmNode (s d q : F → ℝ) (n : Nd) : Prop where
  /-- firms' stocks, labour, compute, goods and output add up to those of their sector -/
  add_up : ∀ g, inSec sec (fK N V z sec s n) g = stock N V z n g ∧
    inSec sec (fL N V sec s) g = pL N g * V.P.Lbar ∧
    inSec sec (fC N V z sec s n) g = pC N g * used V z n ∧
    (∀ h, inSec sec (fun f => fG N V z sec s n f h) g
      = inter N (kN V plain z n) V.P.Lbar (used V z n) h g) ∧
    inSec sec (fMade N V z sec s n) g = made N V z n g
  /-- each firm makes its good itself, from what it holds, hires and buys -/
  makes : ∀ f, fMade N V z sec s n f = mk N (sec f) (fK N V z sec s n f) (fL N V sec s f)
    (fC N V z sec s n f) (fG N V z sec s n f)
  /-- a firm that is there breaks even on its plan, with its own skill -/
  even : ∀ f, 0 < s f → pr' N V z n (sec f) * (q f * mk N (sec f) (fK N V z sec s n f)
      (fL N V sec s f) (fC N V z sec s n f) (fG N V z sec s n f))
    = cost N V z n (fK N V z sec s n f) (fL N V sec s f) (fC N V z sec s n f) (fG N V z sec s n f)
  /-- and no firm on the list, there or not, has a plan of any size with a profit -/
  best : ∀ f (k l c : ℝ) (y : G → ℝ), 0 ≤ k → 0 ≤ l → 0 ≤ c → (∀ h, 0 ≤ y h) →
    pr' N V z n (sec f) * (q f * mk N (sec f) k l c y) ≤ cost N V z n k l c y
  /-- a firm that has lost its skill loses on every plan that makes anything -/
  leaves : ∀ f, q f < 1 → ∀ (k l c : ℝ) (y : G → ℝ), 0 ≤ k → 0 ≤ l → 0 ≤ c → (∀ h, 0 ≤ y h) →
    0 < mk N (sec f) k l c y → pr' N V z n (sec f) * (q f * mk N (sec f) k l c y)
      < cost N V z n k l c y
  /-- households own each firm -/
  owned : ∀ f, (∀ j, 0 ≤ fClaim N V a sec s n f j) ∧
    ∑ j, fClaim N V a sec s n f j = fK N V z sec s n f
  /-- a claim on any firm that is there returns the same -/
  returns : ∀ f, 0 < s f → fRet N V z sec s n f = (nums V plain z).1 n
  /-- a firm never loses more than it has, and the losses add up to the sector's -/
  losses : (∀ f, 0 ≤ fLoss V z d n f ∧ fLoss V z d n f ≤ fK N V z sec s n f) ∧
    ∀ g, inSec sec (fLoss V z d n) g = loss V z (inSec sec d) n g
  /-- each firm's loss is paid in full, by named people -/
  paid : ∀ f, (∀ j, 0 ≤ fPays V z a d n f j) ∧ ∑ j, fPays V z a d n f j = fLoss V z d n f
  /-- a firm of size zero holds, hires, uses, makes and loses nothing, and nobody has a claim
  on it -/
  absent : ∀ f, s f = 0 → fK N V z sec s n f = 0 ∧ fL N V sec s f = 0 ∧ fC N V z sec s n f = 0 ∧
    (∀ h, fG N V z sec s n f h = 0) ∧ fMade N V z sec s n f = 0 ∧ fLoss V z d n f = 0 ∧
    ∀ j, fClaim N V a sec s n f j = 0

/-- **Firms between a node and the next.** -/
structure FirmStep (s s' d : F → ℝ) (n k : Nd) : Prop where
  /-- each holder's claims on a firm at the next node are those it had, less wear and damage,
  with the mending, its new claims, and what it moves in from the sector's other firms -/
  roll : ∀ f j, fClaim N V a sec s' k f j
    = fClaim N V a sec s n f j - V.P.δ * fClaim N V a sec s n f j
      - fLoss V z d n f * (claim N V a n (sec f) j / stock N V z n (sec f))
      + (fLoss V z d n f * (claim N V a n (sec f) j / stock N V z n (sec f))
        + s f * newClaim N V a n (sec f) j) + moved N V a sec s s' k f j
  /-- what a household moves into some firms of a sector it takes out of others -/
  swap : ∀ g j, inSec sec (fun f => moved N V a sec s s' k f j) g = 0
  /-- whoever holds a firm that leaves takes out all that is left of it, and whoever holds a
  firm that enters has put in all of it -/
  ends : ∀ f j, (s' f = 0 → moved N V a sec s s' k f j = -(s f * claim N V a k (sec f) j)) ∧
    (s f = 0 → moved N V a sec s s' k f j = fClaim N V a sec s' k f j)

variable {N V z a sec}

theorem firm_node [Nonempty G] [DecidableEq J] {lbar b : ℝ} (r : NetReg N) (hl : ∀ g, 0 < lam N g)
    (hb : VoteBase V.toVData lbar) (hprod : V.prod = fixedL V.P) (hα : V.P.α = sα N)
    (hγ : V.P.γ = sγ N) {n : Nd} (h : NodeLinks V z a n) {L : ℝ} {s d q : F → ℝ}
    (hn : HitNode N V z a (inSec sec d) L n)
    (hlim : ∀ j, Limits (frame V fun j => crraUtility (V.σ j)) j (a j))
    (hz : z n 2 ∈ Set.Icc (V.lo n) (V.hi n))
    (hbs : ∀ g, b * yN V plain z n ≤ stock N V z n g) (s0 : ∀ f, 0 ≤ s f)
    (s1 : ∀ g, inSec sec s g = 1) (q0 : ∀ f, 0 ≤ q f ∧ q f ≤ 1) (qs : ∀ f, 0 < s f → q f = 1)
    (hd : ∀ f, 0 ≤ d f ∧ d f ≤ b * s f) : FirmNode N V z a sec s d q n := by
  have hs := hn.sectors
  have hK := h.owned.1
  have hY : 0 < yN V plain z n := hb.mreg.Y_pos h.room hK
  have hLb := hb.reg.Lbar_pos
  have hu : 0 < used V z n := lt_min (hb.mreg.D_pos hK) h.room
  obtain ⟨a1, a2, a3, -⟩ := parts r hl
  have hso := shares_one r
  have hω : 1 - V.P.α - V.P.γ = sω N := by rw [hα, hγ]; linarith
  have hpc : priceC V z n = sγ N * yN V plain z n / used V z n := by
    rw [eq_div_iff hu.ne']
    have e4 : rnN V plain z n = V.prod.γ * yN V plain z n - V.prod.uc * used V z n :=
      hb.mreg.rn_eq h.room hK
    unfold priceC
    rw [add_mul, div_mul_cancel₀ _ hu.ne', e4, hprod]
    simp only [fixedL]; rw [hγ]; ring
  have hcost : ∀ k l c (y : G → ℝ), cost N V z n k l c y
      = sα N * yN V plain z n / kN V plain z n * k + sω N * yN V plain z n / V.P.Lbar * l
        + sγ N * yN V plain z n / used V z n * c
        + ∑ g, price N (yN V plain z n) (kN V plain z n) V.P.Lbar (used V z n) g * y g :=
    fun k l c y => by unfold cost; rw [hω, hα, hpc]; rfl
  have hnp := fun g => no_sector_profit r hl hY hK hLb hu g
  have hpp : ∀ g, 0 < pr' N V z n g := fun g => div_pos (mul_pos (hl g) hY) (gross_pos N _ _ _ g)
  have hS : ∀ g, 0 < stock N V z n g := hs.stocks.1
  have hin0 : ∀ g i, 0 ≤ inter N (kN V plain z n) V.P.Lbar (used V z n) g i := inter_nonneg r hl _ _ _
  have hmk0 : ∀ g (k l c : ℝ) (y : G → ℝ), 0 ≤ k → 0 ≤ l → 0 ≤ c → (∀ h, 0 ≤ y h) →
      0 ≤ mk N g k l c y := fun g k l c y hk hl' hc hy =>
    mul_nonneg (r.A_pos g).le (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hk _)
      (Real.rpow_nonneg hl' _)) (Real.rpow_nonneg hc _))
      (prod_nonneg fun h _ => Real.rpow_nonneg (hy h) _))
  have hmk : ∀ f, fMade N V z sec s n f = mk N (sec f) (fK N V z sec s n f) (fL N V sec s f)
      (fC N V z sec s n f) (fG N V z sec s n f) := fun f => by
    have := mk_scale r (sec f) (s0 f) (hS (sec f)).le (mul_pos (a2 (sec f)) hLb).le
      (mul_pos (a3 (sec f)) hu).le (fun h => hin0 h (sec f))
    exact (congrArg (s f * ·) (hs.makes (sec f))).trans this.symm
  have hle : ∀ g (k l c : ℝ) (y : G → ℝ), 0 ≤ k → 0 ≤ l → 0 ≤ c → (∀ h, 0 ≤ y h) →
      pr' N V z n g * mk N g k l c y ≤ cost N V z n k l c y := fun g k l c y hk hl' hc hy => by
    rw [hcost]; exact (hnp g).1 k l c y hk hl' hc hy
  have hτ := V.wide hz
  have hx0 : ∀ j, 0 ≤ ain (frame V fun j => crraUtility (V.σ j)) j (a j) n := fun j => by
    unfold ain
    rcases (frame V fun j => crraUtility (V.σ j)).tr.par n with _ | m
    · exact mul_nonneg (hb.x0_nonneg j) hb.reg.K0_pos.le
    · exact (hlim j m).1
  have hx1 : ∑ j, xN V plain z a n j = 1 := by
    unfold xN; rw [← sum_div, h.owned.2, div_self hK.ne']
  have hlab : ∀ j, 0 ≤ V.lab j n := fun j =>
    (mul_nonneg V.keep.lq_pos.le (hb.ℓ_nonneg j)).trans (V.keep.lab_low j n)
  have hl0 : ∀ f, 0 ≤ fLoss V z d n f := fun f => mul_nonneg (hd f).1 hY.le
  refine
    { add_up := fun g => ⟨?_, ?_, ?_, fun h' => ?_, ?_⟩
      makes := hmk
      even := fun f hf => ?_
      best := fun f k l c y hk hl' hc hy => ?_
      leaves := fun f hq k l c y hk hl' hc hy hm => ?_
      owned := fun f => ⟨fun j => mul_nonneg (s0 f) (mul_nonneg (a1 _).le (hx0 j)), ?_⟩
      returns := fun f hf => ?_
      losses := ⟨fun f => ⟨hl0 f, ?_⟩, fun g => ?_⟩
      paid := fun f => ⟨fun j => ?_, ?_⟩
      absent := fun f hf => ?_ }
  · unfold fK; rw [inSec_mul sec s (fun g => stock N V z n g), s1, one_mul]
  · unfold fL; rw [inSec_mul sec s (fun g => pL N g * V.P.Lbar), s1, one_mul]
  · unfold fC; rw [inSec_mul sec s (fun g => pC N g * used V z n), s1, one_mul]
  · unfold fG
    rw [inSec_mul sec s (fun g => inter N (kN V plain z n) V.P.Lbar (used V z n) h' g), s1, one_mul]
  · unfold fMade; rw [inSec_mul sec s (fun g => made N V z n g), s1, one_mul]
  · rw [qs f hf, one_mul, ← hmk f, hcost]
    have h1 := (hnp (sec f)).2
    unfold fMade fK fL fC fG
    calc pr' N V z n (sec f) * (s f * made N V z n (sec f))
        = s f * (price N (yN V plain z n) (kN V plain z n) V.P.Lbar (used V z n) (sec f)
          * gross N (kN V plain z n) V.P.Lbar (used V z n) (sec f)) := by
          unfold pr' made; ring
      _ = _ := by
          rw [h1, mul_add, mul_sum]
          congr 1
          · unfold stock; ring
          · exact sum_congr rfl fun g _ => by ring
  · refine le_trans ?_ (hle (sec f) k l c y hk hl' hc hy)
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hmk0 _ k l c y hk hl' hc hy) (q0 f).2)
      (hpp _).le
  · refine lt_of_lt_of_le ?_ (hle (sec f) k l c y hk hl' hc hy)
    exact mul_lt_mul_of_pos_left (mul_lt_of_lt_one_left hm hq) (hpp _)
  · unfold fClaim fK; rw [← mul_sum, hs.owned]
  · rw [← hs.returns (sec f)]
    unfold fRet retS fK fMade
    have h1 := (hS (sec f)).ne'
    have h2 := hf.ne'
    congr 1
    field_simp
  · unfold fLoss fK
    have h1 := mul_le_mul_of_nonneg_right (hd f).2 hY.le
    have h2 := mul_le_mul_of_nonneg_left (hbs (sec f)) (s0 f)
    linarith
  · unfold fLoss loss
    exact inSec_mul sec d (fun _ => yN V plain z n) g
  · exact mul_nonneg (add_nonneg (mul_nonneg (div_nonneg (hx0 j) hK.le) (hb.tlo_nonneg.trans hτ.1))
      (mul_nonneg (hlab j) (sub_nonneg.2 (hτ.2.trans hb.thi_le_one)))) (hl0 f)
  · unfold fPays
    rw [← sum_mul, sum_add_distrib, ← sum_mul, ← sum_mul, hx1, V.keep.lab_sum hb.ℓ_sum n]; ring
  · have h1 : d f = 0 := le_antisymm ((hd f).2.trans (by rw [hf, mul_zero])) (hd f).1
    simp only [fK, fL, fC, fG, fMade, fLoss, fClaim, hf, h1, zero_mul, true_and, implies_true]

/-- **From a node to the next (PROVED).** -/
theorem firm_step {L : ℝ} {x : G → ℝ} {s s' d : F → ℝ} {n k : Nd} (hn : HitNode N V z a x L n)
    (hk : V.tr.par k = some n) (s1 : ∀ g, inSec sec s g = 1) (s1' : ∀ g, inSec sec s' g = 1) :
    FirmStep N V z a sec s s' d n k := by
  refine ⟨fun f j => ?_, fun g j => ?_, fun f j => ⟨fun h => ?_, fun h => ?_⟩⟩
  · unfold fClaim moved
    rw [hn.sectors.roll_claim k hk (sec f) j]; ring
  · unfold moved
    rw [inSec_mul sec (fun f => s' f - s f) (fun g => claim N V a k g j)]
    have : inSec sec (fun f => s' f - s f) g = inSec sec s' g - inSec sec s g := by
      unfold inSec
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun f _ => by split_ifs <;> simp
    rw [this, s1, s1', sub_self, zero_mul]
  · unfold moved; rw [h]; ring
  · unfold moved fClaim; rw [h, sub_zero]

/-! ## NEGATIVEs -/

omit [DecidableEq G] [Fintype F] in
/-- **NEGATIVE: a better technique kept to itself (PROVED).** Take any prices at which a firm
with the sector's technique breaks even on a plan that makes something. A firm with
more skill than that has profit without bound at the same prices. So at such prices it has no
best plan. -/
theorem better_firm_NEGATIVE {N : Net G} (r : NetReg N) {g : G} {p pk pl pc : ℝ} {py : G → ℝ}
    {k l c : ℝ} {y : G → ℝ} (hk : 0 ≤ k) (hl : 0 ≤ l) (hc : 0 ≤ c) (hy : ∀ h, 0 ≤ y h)
    (heven : p * mk N g k l c y = pk * k + pl * l + pc * c + ∑ h, py h * y h)
    (hpos : 0 < p * mk N g k l c y) {q : ℝ} (hq : 1 < q) (B : ℝ) :
    ∃ (k' l' c' : ℝ) (y' : G → ℝ), 0 ≤ k' ∧ 0 ≤ l' ∧ 0 ≤ c' ∧ (∀ h, 0 ≤ y' h) ∧
      B < p * (q * mk N g k' l' c' y') - (pk * k' + pl * l' + pc * c' + ∑ h, py h * y' h) := by
  set m := p * mk N g k l c y with hm
  have hq' : 0 < (q - 1) * m := mul_pos (sub_pos.2 hq) hpos
  set t := (|B| + 1) / ((q - 1) * m) with ht
  have ht0 : 0 ≤ t := (div_pos (by positivity) hq').le
  refine ⟨t * k, t * l, t * c, fun h => t * y h, mul_nonneg ht0 hk, mul_nonneg ht0 hl,
    mul_nonneg ht0 hc, fun h => mul_nonneg ht0 (hy h), ?_⟩
  have h1 : ∑ h, py h * (t * y h) = t * ∑ h, py h * y h := by
    rw [mul_sum]; exact sum_congr rfl fun h _ => by ring
  have h2 : t * ((q - 1) * m) = |B| + 1 := div_mul_cancel₀ _ hq'.ne'
  rw [mk_scale r g ht0 hk hl hc hy, h1]
  have h3 : p * (q * (t * mk N g k l c y)) - (pk * (t * k) + pl * (t * l) + pc * (t * c)
      + t * ∑ h, py h * y h) = t * ((q - 1) * m) := by
    have : pk * (t * k) + pl * (t * l) + pc * (t * c) + t * ∑ h, py h * y h
        = t * (pk * k + pl * l + pc * c + ∑ h, py h * y h) := by ring
    rw [this, ← heven, hm]; ring
  rw [h3, h2]
  linarith [le_abs_self B]

/-- **NEGATIVE: a fixed cost (PROVED).** Let each firm also pay `φ` at each date, whatever its
size. At the core's prices no plan of any firm covers it, however small `φ` is, and every
firm that is there loses exactly `φ`. So the core's allocation is not one that such
firms would choose. This does not say that some other equilibrium is impossible. -/
theorem fixed_cost_NEGATIVE {s d q : F → ℝ} {n : Nd} (h : FirmNode N V z a sec s d q n) {φ : ℝ}
    (hφ : 0 < φ) :
    (∀ f (k l c : ℝ) (y : G → ℝ), 0 ≤ k → 0 ≤ l → 0 ≤ c → (∀ h, 0 ≤ y h) →
      pr' N V z n (sec f) * (q f * mk N (sec f) k l c y) - cost N V z n k l c y - φ < 0) ∧
    ∀ f, 0 < s f → pr' N V z n (sec f) * (q f * mk N (sec f) (fK N V z sec s n f)
        (fL N V sec s f) (fC N V z sec s n f) (fG N V z sec s n f))
      - cost N V z n (fK N V z sec s n f) (fL N V sec s f) (fC N V z sec s n f)
        (fG N V z sec s n f) - φ = -φ :=
  ⟨fun f k l c y hk hl hc hy => by linarith [h.best f k l c y hk hl hc hy],
    fun f hf => by rw [h.even f hf]; ring⟩

/-- **NEGATIVE: a least size (PROVED).** Let each firm that is there need a stock of at least
`κ₀`. Then a sector has room for at most its stock over `κ₀` firms. If its stock is below `κ₀`
there is room for none, though the core has output there. So the core's allocation can't
be carried out by such firms. This does not say that some other equilibrium is
impossible. -/
theorem least_size_NEGATIVE {s d q : F → ℝ} {n : Nd} (h : FirmNode N V z a sec s d q n)
    (s0 : ∀ f, 0 ≤ s f) (hS : ∀ g, 0 < stock N V z n g) {κ₀ : ℝ} {g : G} {live : Finset F}
    (hlive : ∀ f, f ∈ live ↔ sec f = g ∧ 0 < s f)
    (hmin : ∀ f ∈ live, κ₀ ≤ fK N V z sec s n f) :
    (live.card : ℝ) * κ₀ ≤ stock N V z n g ∧ κ₀ ≤ stock N V z n g := by
  classical
  have h0 : ∀ f, 0 ≤ fK N V z sec s n f := fun f => mul_nonneg (s0 f) (hS _).le
  have h1 : ∑ f ∈ live, fK N V z sec s n f ≤ stock N V z n g := by
    rw [← (h.add_up g).1]
    unfold inSec
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg
      (fun f hf => mem_filter.2 ⟨mem_univ _, ((hlive f).1 hf).1⟩) fun f _ _ => h0 f
  refine ⟨le_trans ?_ h1, ?_⟩
  · rw [← nsmul_eq_mul]; exact card_nsmul_le_sum _ _ _ hmin
  · obtain ⟨f, hf⟩ : live.Nonempty := by
      by_contra hne
      have h2 : ∀ f, sec f = g → fK N V z sec s n f = 0 := fun f hf => by
        have h3 : ¬ 0 < s f := fun h4 => hne ⟨f, (hlive f).2 ⟨hf, h4⟩⟩
        unfold fK; rw [le_antisymm (not_lt.1 h3) (s0 f), zero_mul]
      have h4 := (h.add_up g).1
      unfold inSec at h4
      rw [sum_eq_zero fun f _ => by split_ifs with e; exacts [h2 f e, rfl]] at h4
      exact (hS g).ne h4
    exact (hmin f hf).trans ((single_le_sum (fun f _ => h0 f) hf).trans h1)

/-- What a claim on firm `f` would return if its holders alone paid for its loss. -/
noncomputable def fAlone (N : Net G) (V : VTree Nd I κ J) (z : Plan Nd) (sec : F → G)
    (s d : F → ℝ) (n : Nd) (f : F) : ℝ :=
  fRet N V z sec s n f + (z n 2 * ∑ g, loss V z (inSec sec d) n g) / kN V plain z n
    - fLoss V z d n f / fK N V z sec s n f

/-- **NEGATIVE: holders of the failed firm alone (PROVED).** Two firms are there and one loses
more than the other, for its stock. If each firm's holders paid for its loss alone, claims on
the two would not return the same. -/
theorem alone_NEGATIVE {s d q : F → ℝ} {n : Nd} (h : FirmNode N V z a sec s d q n) {f f' : F}
    (hf : 0 < s f) (hf' : 0 < s f')
    (hne : fLoss V z d n f / fK N V z sec s n f ≠ fLoss V z d n f' / fK N V z sec s n f') :
    fAlone N V z sec s d n f ≠ fAlone N V z sec s d n f' := by
  unfold fAlone
  rw [h.returns f hf, h.returns f' hf']
  intro e
  exact hne (by linarith)

end Node

/-! ## No last date -/

section Loop

universe u v

variable {S : Type u} {F : Type v} [Fintype F] {I κ J : Type*} [Fintype I] [DecidableEq I]
  [Fintype κ] [Fintype J] [DecidableEq J] [Fintype S]

/-- **A history of firms**: at each node each firm's size, the damage to it, and its skill. In
each sector sizes add up to one. Only a firm with the sector's best technique has a size, and
damage is at most the part `b` of its size. -/
structure Lives (sec : F → G) (b : ℝ) (s d q : IHist S → F → ℝ) : Prop where
  size : ∀ n f, 0 ≤ s n f
  whole : ∀ n g, inSec sec (s n) g = 1
  skill : ∀ n f, 0 ≤ q n f ∧ q n f ≤ 1
  skilled : ∀ n f, 0 < s n f → q n f = 1
  damage : ∀ n f, 0 ≤ d n f ∧ d n f ≤ b * s n f

/-- **The firms at every node and between nodes.** -/
structure FirmLoop (N : Net G) (V : VTree (IHist S) I κ J) (z : Plan (IHist S))
    (a : I → IHist S → ℝ) (sec : F → G) (s d q : IHist S → F → ℝ) : Prop where
  node : ∀ n, FirmNode N V z a sec (s n) (d n) (q n) n
  step : ∀ n k, ipar k = some n → FirmStep N V z a sec (s n) (s k) (d n) n k

variable {e : S → Disturbance} {x0 : InstitutionalState} {f : LevyRule S}
  {P : List S → S → ℝ} {D : VData I κ J} {u lbar : ℝ} {k : ℕ} {lq : ℝ} {lab : I → IHist S → ℝ}
  {lo hi : IHist S → ℝ} {rl : IHist S → VotingRule I}

/-- **Firms enter, leave and fail, and the economy stays as it is (PROVED).** Take the
conditions of `CoreHits.hit_loop`. For each pattern of damage to the sectors there is one
equilibrium with no last date. It serves every history of firms with that damage: at every
node the firms' accounts are those of `FirmNode`, and between nodes those of `FirmStep`. So who
enters, who leaves and which firm is hit changes nothing for households, as long as the
sector's damage is the same. -/
theorem firm_loop [Nonempty G] [DecidableEq S] [Nonempty S] [Nonempty I] {N : Net G}
    (r : NetReg N) (hl : ∀ g, 0 < lam N g) (b : VoteBase D lbar) (hc : D.thi * lbar < sα N)
    (hw : (1 - D.tlo) * lbar < sω N)
    (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1) (hu : 0 ≤ u)
    (hx0 : InstitutionalViability x0) (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hrow : ∀ n, row (itree S) (fun n => switchAt e x0 f (ihl n)) n ≤ k)
    (hN : NodeData (netD N D).ℓ (netD N D).tlo (netD N D).thi (netD N D).rule (itree S)
      (fun n => switchAt e x0 f (ihl n)) lq lab lo hi rl) :
    ∃ m0 M cT ch B : ℝ, 0 < m0 ∧ 0 < cT ∧ 0 < B ∧
      ∀ x : IHist S → G → ℝ, (∀ n g, 0 ≤ x n g) →
      (∀ n : IHist S, (levyAt e x0 f (ihl n) : ℝ) * u + ∑ g, x n g ≤ lbar) →
      ∃ (z : Plan (IHist S)) (a : I → IHist S → ℝ),
        HitLoop N e x0 f P u x (hitOn e x0 f P (netD N D) u x hN) cT z a ∧
        (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧
        ∀ (F : Type v) [Fintype F] (sec : F → G) (s d q : IHist S → F → ℝ), Lives sec B s d q →
          (∀ n g, inSec sec (d n) g = x n g) →
          FirmLoop N ((hitOn e x0 f P (netD N D) u x hN).full cT) z a sec s d q := by
  have hb := net_base r hl b hc hw
  obtain ⟨m0, M, cT, ch, B, h1, h2, hB, H⟩ := hit_loop (e := e) (x0 := x0) (f := f) r hl b hc hw hj
    hu hx0 hP hP1 hrow hN
  refine ⟨m0, M, cT, ch, B, h1, h2, hB, fun x hx hlev => ?_⟩
  obtain ⟨z, a, hL, hz, hcap, hs⟩ := H x hx hlev
  refine ⟨z, a, hL, hz, hcap, fun F _ sec s d q hF hd => ?_⟩
  have hdx : ∀ n, inSec sec (d n) = x n := fun n => funext (hd n)
  exact
    { node := fun n => firm_node r hl hb rfl rfl rfl (hL.chain n).1
        (by rw [hdx]; exact hL.hits n) (fun j => hL.votes.limits j) (hL.votes.split_mem n) (hs n)
        (hF.size n) (hF.whole n) (hF.skill n) (hF.skilled n) (hF.damage n)
      step := fun n k hk => firm_step (hL.hits n) hk (hF.whole n) (hF.whole k) }

open CompleteLoopTreeRangeInfinite (crraE crraE_eq) in
omit [DecidableEq J] in
/-- **Separate claims on firms do no better than the pool (PROVED).** Let a household hold any
claims `p n i` on each firm, none below zero, with what it has at the start put into firms in any
way. Every firm's claim pays the core's return. After a failed repair the household takes up no
new claims in all. Its plan in force does at least as well as every such plan. -/
theorem separate_firms {W : VInf S I κ J} {c : ℝ} {z : Plan (IHist S)} {a : I → IHist S → ℝ}
    (h : W.Alloc c z a) (j : I) {p0 : F → ℝ} (hp0 : ∑ i, p0 i = W.x0 j * W.P.K0)
    {p : IHist S → F → ℝ} (hp : ∀ n i, 0 ≤ p n i) {R : IHist S → F → ℝ}
    (hR : ∀ n i, R n i = W.r c z n) (into : IHist S → F → ℝ)
    (hinto : ∀ n i, into n i = match ipar n with | none => p0 i | some m => p m i)
    (hshut : ∀ n, W.kap n = 0 → ∑ i, p n i ≤ (1 - W.P.δ) * ∑ i, into n i)
    (hpos : ∀ n, 0 < ∑ i, R n i * into n i + W.y c z j n - ∑ i, p n i) :
    ∀ ε > 0, ∀ᶠ T in Filter.atTop,
      dsum T (fun n => W.P.β j ^ n.1 * W.pr n * crraUtility (W.σ j)
          (∑ i, R n i * into n i + W.y c z j n - ∑ i, p n i))
        ≤ dsum T (fun n => W.P.β j ^ n.1 * W.pr n * crraUtility (W.σ j)
          (cN (W.house c) (W.r c z) (W.y c z) j (a j) n)) + ε := by
  have hin : ∀ n, ∑ i, into n i = ain (W.house c) j (fun n => ∑ i, p n i) n := fun n => by
    simp only [hinto]
    rcases h0 : ipar n with _ | m
    · rw [CoreReads.ain_root h0]; exact hp0
    · rw [CoreReads.ain_next h0]
  have hc : ∀ n, ∑ i, R n i * into n i + W.y c z j n - ∑ i, p n i
      = cN (W.house c) (W.r c z) (W.y c z) j (fun n => ∑ i, p n i) n := fun n => by
    simp only [hR]
    rw [← mul_sum, hin]; rfl
  have hB : Limits (W.house c) j fun n => ∑ i, p n i := fun n =>
    ⟨sum_nonneg fun i _ => hp n i, fun hk => by rw [← hin]; exact hshut n hk⟩
  have hP : ∀ n, 0 < cN (W.house c) (W.r c z) (W.y c z) j (fun n => ∑ i, p n i) n := fun n => by
    rw [← hc]; exact hpos n
  have e : ∀ (b : IHist S → ℝ), (∀ n, 0 < cN (W.house c) (W.r c z) (W.y c z) j b n) → ∀ T,
      CompleteLoopTreeInf.valN (W.at c z (W.y c z)) 0 j b T = dsum T fun n => W.P.β j ^ n.1 * W.pr n
        * crraUtility (W.σ j) (cN (W.house c) (W.r c z) (W.y c z) j b n) := fun b hb T =>
    dsum_congr fun n _ => by
      show W.P.β j ^ n.1 * W.pr n * crraE (W.σ j) (cN (W.house c) (W.r c z) (W.y c z) j b n) = _
      rw [crraE_eq (hb n)]
  intro ε hε
  filter_upwards [h.best j _ hB hP ε hε] with T hT
  rw [e _ hP, e _ (h.pos j)] at hT
  simp only [hc]
  exact hT

end Loop

/-! ## Witness -/

section Witness

open CompleteLoopTreeRangeWitness CompleteLoopVoteTreeWitness CompleteLoopCapitalRange

/-- There was a cut at an earlier date than the last one. -/
def old (n : IHist Bool) : Prop := true ∈ (ihl n).tail

instance : DecidablePred old := fun n => by unfold old; infer_instance

/-- Three firms: one in the first sector and two in the second. -/
def secW : Fin 3 → Fin 2 := ![0, 1, 1]

/-- Sizes. Firm `1` has the second sector until the date after a cut. Then firm `2` has it. -/
noncomputable def sizeW (n : IHist Bool) : Fin 3 → ℝ :=
  if old n then ![1, 0, 1] else ![1, 1, 0]

/-- Damage. A first cut hits firm `1`, and nobody else is ever hit. -/
noncomputable def harmW (B : ℝ) (n : IHist Bool) : Fin 3 → ℝ :=
  if ¬ old n ∧ (ihl n).head? = some true then ![0, B, 0] else ![0, 0, 0]

/-- Skill. Firm `1` loses its skill at the date after the cut that hit it. -/
noncomputable def skillW (n : IHist Bool) : Fin 3 → ℝ := if old n then ![1, 0, 1] else ![1, 1, 1]

theorem livesW {B b : ℝ} (hB : 0 ≤ B) (hb : B ≤ b) : Lives secW b sizeW (harmW B) skillW where
  size := fun n i => by unfold sizeW; split_ifs <;> fin_cases i <;> norm_num
  whole := fun n g => by
    unfold sizeW inSec
    split_ifs <;> fin_cases g <;> simp [secW, Fin.sum_univ_three]
  skill := fun n i => by unfold skillW; split_ifs <;> fin_cases i <;> norm_num
  skilled := fun n i => by unfold sizeW skillW; split_ifs <;> fin_cases i <;> norm_num
  damage := fun n i => by
    unfold harmW sizeW
    by_cases h1 : old n
    · simp only [h1, not_true_eq_false, false_and, ite_false, ite_true]
      fin_cases i <;> simp [hB.trans hb]
    · simp only [h1, not_false_eq_true, true_and, ite_false]
      split_ifs <;> fin_cases i <;> simp [hB, hb, hB.trans hb]

/-- **Witness (PROVED).** The yearly economy with two sectors and a cut with chance `1/4` after
every history. Three firms are on the list. The first cut hits firm `1`: it loses something, and
less than it has, and named people pay for it. At the next date, whatever happens then, firm `1`
has lost its skill and has left, firm `2` has entered and holds the whole stock of the second
sector, and each household's claims on firm `2` are what it held in that sector. -/
theorem lives_witness : ∃ (B cT : ℝ) (z : Plan (IHist Bool)) (a : Fin 2 → IHist Bool → ℝ),
    let W := hitOn shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP
      (netD twoN ownD) (1 / 20000) (fun n => inSec secW (harmW B n)) data_hit
    let n1 := ich (⟨0, Fin.elim0⟩ : IHist Bool) true
    HitLoop twoN shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP
      (1 / 20000) (fun n => inSec secW (harmW B n)) W cT z a ∧
    FirmLoop twoN (W.full cT) z a secW sizeW (harmW B) skillW ∧
    0 < fLoss (W.full cT) z (harmW B n1) n1 1 ∧
    fLoss (W.full cT) z (harmW B n1) n1 1 ≤ fK twoN (W.full cT) z secW (sizeW n1) n1 1 ∧
    ∀ s, let n2 := ich n1 s
      skillW n2 1 < 1 ∧ fK twoN (W.full cT) z secW (sizeW n2) n2 1 = 0 ∧
      fK twoN (W.full cT) z secW (sizeW n1) n1 2 = 0 ∧
      fK twoN (W.full cT) z secW (sizeW n2) n2 2 = stock twoN (W.full cT) z n2 1 ∧
      ∀ j, moved twoN (W.full cT) a secW (sizeW n1) (sizeW n2) n2 2 j
        = claim twoN (W.full cT) a n2 1 j := by
  obtain ⟨h1, h2, -⟩ := twoN_parts
  have hv := canonical_institutional_viability
  have hP : ∀ (h : List Bool) (s : Bool), 0 < cutP h s := fun _ s => by cases s <;> norm_num [cutP]
  have hc : ownD.thi * (1 / 50) < sα twoN := by rw [h1]; norm_num [ownD, yearD]
  have hw : (1 - ownD.tlo) * (1 / 50) < sω twoN := by rw [h2]; norm_num [ownD, yearD]
  obtain ⟨m0, M, cT, ch, b, -, -, hb0, H⟩ := firm_loop.{0, 0} (S := Bool) (e := shock)
    (x0 := canonicalInstitutionalState) (P := cutP) (u := 1 / 20000)
    (f := tightRule canonicalInstitutionalState) (k := 1) twoN_reg twoN_pos ownD_base hc hw
    (fun j => Or.inl (by show (0 : ℝ) < 1 / 2; norm_num)) (by norm_num) hv hP
    (fun _ => by norm_num [cutP])
    (raise_row_inf hP hv fun h s _ hc => ((tight_stock hv canonical_tight.1
      (fun s => by cases s <;> decide) h).2.2.2 s).2 hc) data_hit
  set B := min b (1 / 100) with hBd
  have hB : 0 < B := lt_min hb0 (by norm_num)
  have hLv := livesW hB.le (min_le_left b (1 / 100))
  have hd0 : ∀ n i, 0 ≤ harmW B n i := fun n i => (hLv.damage n i).1
  obtain ⟨z, a, hL, -, -, hF⟩ := H (fun n => inSec secW (harmW B n))
    (fun n g => sum_nonneg fun i _ => by split_ifs; exacts [hd0 n i, le_rfl])
    (fun n => by
      have h1 : levyAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState)
          (ihl n) ≤ 200 := by
        show (if _ then 2 * 100 else 100) ≤ 200
        split_ifs <;> norm_num
      have h2 : (levyAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState)
          (ihl n) : ℝ) ≤ 200 := by exact_mod_cast h1
      have h3 : ∑ g, inSec secW (harmW B n) g ≤ 1 / 100 := by
        have h5 : B ≤ 1 / 100 := min_le_right _ _
        unfold inSec harmW
        split_ifs <;> simp [secW, Fin.sum_univ_two, Fin.sum_univ_three]; linarith
      linarith)
  have hFl := hF (Fin 3) secW sizeW (harmW B) skillW hLv fun _ _ => rfl
  have hb := net_base twoN_reg twoN_pos ownD_base hc hw
  refine ⟨B, cT, z, a, hL, hFl, ?_, ((hFl.node _).losses.1 1).2, fun s => ?_⟩
  · have o1 : ¬ old (ich (⟨0, Fin.elim0⟩ : IHist Bool) true) := by
      unfold old; rw [ihl_ich]; simp [ihl]
    have o2 : (ihl (ich (⟨0, Fin.elim0⟩ : IHist Bool) true)).head? = some true := by
      rw [ihl_ich]; rfl
    have e1 : harmW B (ich ⟨0, Fin.elim0⟩ true) 1 = B := by
      unfold harmW; rw [ite_eq_left ⟨o1, o2⟩]; rfl
    unfold fLoss; rw [e1]
    exact mul_pos hB (hb.mreg.Y_pos (hL.chain _).1.room (hL.chain _).1.owned.1)
  · have o1 : ¬ old (ich (⟨0, Fin.elim0⟩ : IHist Bool) true) := by
      unfold old; rw [ihl_ich]; simp [ihl]
    have o2 : old (ich (ich (⟨0, Fin.elim0⟩ : IHist Bool) true) s) := by
      unfold old; rw [ihl_ich, ihl_ich]; simp
    have s1 : sizeW (ich ⟨0, Fin.elim0⟩ true) = ![1, 1, 0] := ite_eq_right o1
    have s2 : sizeW (ich (ich ⟨0, Fin.elim0⟩ true) s) = ![1, 0, 1] := ite_eq_left o2
    have q2 : skillW (ich (ich ⟨0, Fin.elim0⟩ true) s) = ![1, 0, 1] := ite_eq_left o2
    refine ⟨?_, ?_, ?_, ?_, fun j => ?_⟩
    · rw [q2]; norm_num
    · unfold fK; rw [s2]; exact zero_mul _
    · unfold fK; rw [s1]; exact zero_mul _
    · unfold fK; rw [s2]; exact one_mul _
    · unfold moved; rw [s1, s2]
      show ((1 : ℝ) - 0) * _ = _
      rw [sub_zero, one_mul]; rfl

end Witness

end CoreFirmLives

#print axioms CoreFirmLives.mk_scale
#print axioms CoreFirmLives.firm_node
#print axioms CoreFirmLives.firm_step
#print axioms CoreFirmLives.better_firm_NEGATIVE
#print axioms CoreFirmLives.fixed_cost_NEGATIVE
#print axioms CoreFirmLives.least_size_NEGATIVE
#print axioms CoreFirmLives.alone_NEGATIVE
#print axioms CoreFirmLives.firm_loop
#print axioms CoreFirmLives.separate_firms
#print axioms CoreFirmLives.livesW
#print axioms CoreFirmLives.lives_witness
