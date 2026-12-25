/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreSectors

/-!
# Stocks that wear at unlike rates, because they are used unlike

In `CoreSectors` every stock of capital wears at one rate. Here the wear of a stock has
two parts. One comes with age and is the same for all. The other comes with use: a
sector that makes one unit of its good uses up the part `ν g` of it to mend its own
stock. So each stock has its own rate of wear, which moves with how hard it is worked.

## Results

- `mk_worn`, `worn_reg` (**PROVED**): a network with wear by use is again a network, with
  less left of what each sector makes.
- `rate_eq` (**PROVED**): the rate of wear of each stock. It is the common rate, and
  `ν / (1 - ν)` times output over capital, over the stock's weight.
- `wear_node` (**PROVED**): at every node of the core each stock rolls on as the old stock,
  less its own wear, and what is put into it. Each holder of a stock bears that stock's
  wear by share. What each sector makes covers the mending first. After its own wear
  every stock returns the same, and no firm of any size makes a profit once it pays for
  the wear that its use brings.
- `wear_loop` (**PROVED**): the complete loop with no last date and all of this at every node.
- `wear_witness` (**PROVED**): yearly numbers, two sectors. One stock wears faster than the
  other at every node, whatever the shocks.

## NEGATIVE

- `one_rate_NEGATIVE`: when two sectors' use wears their stocks unlike, no single rate of
  wear is right for both, at any node.

## Limits

- The part of wear that comes with age is one rate for all stocks. Unlike rates of that
  part move the best split of capital with the amount of capital, and they stop the core
  (`CoreSectors.unlike_wear_NEGATIVE`). OPEN.
- The theorem asks only that each use-wear rate `ν g` is below one. It does not ask
  that `ν g` is zero or more, so a negative rate is not ruled out by the statement.
- A stock is mended with its own sector's good, by a fixed part of what the sector makes.
- Wear is known when use is. No shock wears one stock alone.
- The rest is as in `CoreSectors`.
-/

namespace CoreWear

open Finset CoreSectors CoreFirms
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk
  CompleteLoopRepairTree CompleteLoopRepairLedger CompleteLoopRepairInfinite CompleteLoopNodeRange
  CompleteLoopVoteTreeHouse CompleteLoopVoteTree CompleteLoopVoteTreeRange CompleteLoopVoteTight
  CompleteLoopVoteNode CompleteLoopVoteTreeChain CompleteLoopVoteTreeCut CompleteLoopVoteTreeJoin
  CompleteLoopVoteMarket CrraGeneralSigma CoreJointTuple

variable {G : Type*} [Fintype G] [DecidableEq G]

/-- **The network after wear by use.** Sector `g` mends its own stock with the part `ν g`
of what it makes. The rest leaves the sector. -/
noncomputable def worn (N : Net G) (ν : G → ℝ) : Net G :=
  { N with A := fun g => (1 - ν g) * N.A g }

omit [DecidableEq G] in
/-- What leaves a sector is what it makes less the part that mends its stock. -/
theorem mk_worn (N : Net G) (ν : G → ℝ) (g : G) (k l c : ℝ) (y : G → ℝ) :
    mk (worn N ν) g k l c y = (1 - ν g) * mk N g k l c y := by
  show (1 - ν g) * N.A g * _ = (1 - ν g) * (N.A g * _)
  rw [mul_assoc]; rfl

omit [DecidableEq G] in
theorem worn_reg {N : Net G} (r : NetReg N) {ν : G → ℝ} (hν : ∀ g, ν g < 1) : NetReg (worn N ν) :=
  { r with A_pos := fun g => mul_pos (sub_pos.2 (hν g)) (r.A_pos g) }

section Node

variable {Nd I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
variable (N : Net G) (ν : G → ℝ) (V : VTree Nd I κ J) (z : Plan Nd) (a : I → Nd → ℝ)

/-- What sector `g` spends of its own good to mend its stock, in units of the final good. -/
noncomputable def mend (n : Nd) (g : G) : ℝ :=
  pr' (worn N ν) V z n g * (ν g / (1 - ν g) * made (worn N ν) V z n g)

/-- **The rate at which the stock of sector `g` wears at a node**: with age, and with use. -/
noncomputable def rate (n : Nd) (g : G) : ℝ :=
  V.P.δ + mend N ν V z n g / stock (worn N ν) V z n g

/-- **A node where each stock wears at its own rate.** -/
structure WearNode (n : Nd) : Prop where
  /-- the sectors, their stocks, goods, prices and owners -/
  sectors : SectorNode (worn N ν) V z a n
  /-- a sector makes its good from its stock, labour, compute and goods. A part mends the
  stock, and the rest goes to other sectors and the final good. -/
  makes : ∀ g, mk N g (stock (worn N ν) V z n g) (pL N g * V.P.Lbar) (pC N g * used V z n)
      (fun h => inter (worn N ν) (kN V plain z n) V.P.Lbar (used V z n) h g)
    = ν g / (1 - ν g) * made (worn N ν) V z n g
      + ∑ h, inter (worn N ν) (kN V plain z n) V.P.Lbar (used V z n) g h
      + toFinal (worn N ν) (kN V plain z n) V.P.Lbar (used V z n) g
  /-- each stock at the next date is the old one, less its own wear, and what is put into it:
  the mending and the new capital -/
  roll : ∀ k, V.tr.par k = some n → ∀ g, stock (worn N ν) V z k g
    = stock (worn N ν) V z n g - rate N ν V z n g * stock (worn N ν) V z n g
      + (mend N ν V z n g + newCap (worn N ν) V z n g)
  /-- the same for each holder: a stock's own wear falls on its owners by share, and so does
  its mending -/
  roll_claim : ∀ k, V.tr.par k = some n → ∀ g j, claim (worn N ν) V a k g j
    = claim (worn N ν) V a n g j - rate N ν V z n g * claim (worn N ν) V a n g j
      + (mend N ν V z n g * (claim (worn N ν) V a n g j / stock (worn N ν) V z n g)
        + newClaim (worn N ν) V a n g j)
  /-- a stock earns its part of sales and the charge for its use, pays its part of the levy,
  and loses its own wear. Then every stock returns the same, the core's return. -/
  returns : ∀ g, (N.α g * (pr' (worn N ν) V z n g * made (worn N ν) V z n g) + mend N ν V z n g
      - pK N g * (z n 2 * V.lam n * yN V plain z n)
      + pK N g * (rnN V plain z n - iN V plain z n)) / stock (worn N ν) V z n g
      + (1 - rate N ν V z n g) = (nums V plain z).1 n
  /-- no firm of any size makes a profit, when it pays for the wear that its use brings -/
  firms : ∀ g (k l c : ℝ) (y : G → ℝ), 0 ≤ k → 0 ≤ l → 0 ≤ c → (∀ h, 0 ≤ y h) →
    pr' (worn N ν) V z n g * mk N g k l c y
      ≤ pr' (worn N ν) V z n g * (ν g * mk N g k l c y)
        + V.P.α * yN V plain z n / kN V plain z n * k
        + (1 - V.P.α - V.P.γ) * yN V plain z n / V.P.Lbar * l + priceC V z n * c
        + ∑ h, pr' (worn N ν) V z n h * y h

variable {N ν V z a}

/-- **Each stock's rate of wear (PROVED).** -/
theorem rate_eq [Nonempty G] (r : NetReg N) (hν : ∀ g, ν g < 1) (hl : ∀ g, 0 < lam N g) {n : Nd}
    (hK : 0 < kN V plain z n) (g : G) :
    rate N ν V z n g = V.P.δ + ν g / (1 - ν g) * (sα N / N.α g)
      * (yN V plain z n / kN V plain z n) := by
  have h1 : pr' (worn N ν) V z n g * made (worn N ν) V z n g = lam N g * yN V plain z n :=
    div_mul_cancel₀ _ (gross_pos (worn N ν) _ _ _ g).ne'
  have h2 := sα_pos r hl
  have h3 := r.α_pos g
  have h4 := hl g
  have h5 : 1 - ν g ≠ 0 := (sub_pos.2 (hν g)).ne'
  unfold rate mend
  rw [mul_left_comm, h1]
  show _ + _ / (lam N g * N.α g / sα N * kN V plain z n) = _
  field_simp

/-- **Stocks with their own wear at every node of the core (PROVED).** -/
theorem wear_node [Nonempty G] [DecidableEq J] {lbar : ℝ} (r : NetReg N) (hν : ∀ g, ν g < 1)
    (hl : ∀ g, 0 < lam N g) (b : VoteBase V.toVData lbar) (hprod : V.prod = fixedL V.P)
    (hA : V.P.A = lvl (worn N ν)) (hα : V.P.α = sα N) (hγ : V.P.γ = sγ N) {n : Nd}
    (h : NodeLinks V z a n)
    (hlim : ∀ j, Limits (frame V fun j => crraUtility (V.σ j)) j (a j)) :
    WearNode N ν V z a n := by
  have hs : SectorNode (worn N ν) V z a n :=
    sector_node (worn_reg r hν) hl b hprod hA hα hγ h hlim
  have hS : ∀ g, stock (worn N ν) V z n g ≠ 0 := fun g => (hs.stocks.1 g).ne'
  refine ⟨hs, fun g => ?_, fun k hk g => ?_, fun k hk g j => ?_, fun g => ?_,
    fun g k l c y hk hl' hc hy => ?_⟩
  · have h5 : 1 - ν g ≠ 0 := (sub_pos.2 (hν g)).ne'
    have h1 := hs.makes g
    rw [mk_worn] at h1
    rw [add_assoc, ← hs.goods g, h1]
    show mk N g _ (pL N g * V.P.Lbar) (pC N g * used V z n) _
      = _ * ((1 - ν g) * mk N g _ (pL N g * V.P.Lbar) (pC N g * used V z n) _)
        + (1 - ν g) * mk N g _ (pL N g * V.P.Lbar) (pC N g * used V z n) _
    field_simp
    ring
  · rw [hs.roll k hk g]
    unfold rate
    rw [add_mul, div_mul_cancel₀ _ (hS g)]; ring
  · rw [hs.roll_claim k hk g j]
    unfold rate; ring
  · rw [← hs.returns g]
    unfold retS rate
    have : (worn N ν).α = N.α := rfl
    rw [this]
    have h1 : pK (worn N ν) g = pK N g := rfl
    rw [h1]
    ring
  · have h1 := hs.firms g k l c y hk hl' hc hy
    rw [mk_worn] at h1
    linarith

/-- **NEGATIVE: one rate does not fit two stocks (PROVED).** Two sectors whose use wears
their stocks unlike. No single rate of wear is right for both. -/
theorem one_rate_NEGATIVE [Nonempty G] {lbar : ℝ} (r : NetReg N) (hν : ∀ g, ν g < 1)
    (hl : ∀ g, 0 < lam N g) (b : VoteBase V.toVData lbar) {n : Nd} (h : NodeLinks V z a n)
    {g h' : G} (hne : ν g / (1 - ν g) / N.α g ≠ ν h' / (1 - ν h') / N.α h') :
    ¬ ∃ d, ∀ i, rate N ν V z n i = d := by
  rintro ⟨d, hd⟩
  have hK := h.owned.1
  have hY : 0 < yN V plain z n := b.mreg.Y_pos h.room hK
  have h1 := (hd g).trans (hd h').symm
  rw [rate_eq r hν hl hK, rate_eq r hν hl hK] at h1
  have h2 := mul_right_cancel₀ (div_pos hY hK).ne' (add_left_cancel h1)
  refine hne (mul_right_cancel₀ (sα_pos r hl).ne' ?_)
  linear_combination h2

end Node

/-! ## No last date -/

section Loop

universe u

variable {S : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  [DecidableEq J] [Fintype S]

/-- **The complete loop with stocks that wear at their own rates, and no last date
(PROVED).** Take the core's conditions, any network of sectors that use each other's
goods, and for each sector any part `ν g` below one of what it makes that goes to mend
its stock. There is an equilibrium with no last date. The core's loop holds with a named
stock in each sector, no plan of separate claims does better, and at every node each
stock wears at its own rate, borne by its own holders. -/
theorem wear_loop [Nonempty G] [DecidableEq S] [Nonempty S] [Nonempty I] {N : Net G}
    (r : NetReg N) (hl : ∀ g, 0 < lam N g) {ν : G → ℝ} (hν : ∀ g, ν g < 1) {D : VData I κ J}
    {e : S → Disturbance} {x0 : InstitutionalState} {f : LevyRule S} {P : List S → S → ℝ}
    {u lbar : ℝ} {k : ℕ} (b : VoteBase D lbar) (hc : D.thi * lbar < sα N)
    (hw : (1 - D.tlo) * lbar < sω N)
    (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1) (hu : 0 ≤ u)
    (hx0 : InstitutionalViability x0) (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hlev : ∀ n : IHist S, (levyAt e x0 f (ihl n) : ℝ) * u ≤ lbar)
    (hrow : ∀ n, row (itree S) (fun n => switchAt e x0 f (ihl n)) n ≤ k) :
    ∃ (m0 M cT ch : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ), 0 < m0 ∧ 0 < cT ∧
      SectorLoop (worn N ν) e x0 f P D u cT z a ∧
      (∀ n, WearNode N ν (voteOn (itree S) ihl e x0 f P (netD (worn N ν) D) u fun _ => cT) z a n) ∧
      (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ ∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch := by
  obtain ⟨m0, M, cT, ch, z, a, h1, h2, h3, h4, h5⟩ :=
    sector_loop (worn_reg r hν) hl b hc hw hj hu hx0 hP hP1 hlev hrow
  exact ⟨m0, M, cT, ch, z, a, h1, h2, h3, fun n => wear_node r hν hl
    (net_base (worn_reg r hν) hl b hc hw) rfl rfl rfl rfl (h3.loop.chain n).1
    fun j => h3.loop.votes.limits j, h4, h5⟩

end Loop

/-! ## Witness -/

section Witness

open CompleteLoopTreeRangeWitness CompleteLoopVoteTreeWitness CompleteLoopCapitalRange

/-- Only the second sector's use wears its stock: a fifth of what it makes mends it. -/
noncomputable def useW : Fin 2 → ℝ := ![0, 1 / 5]

theorem useW_lt (g : Fin 2) : useW g < 1 := by fin_cases g <;> norm_num [useW]

/-- **Witness (PROVED).** The yearly economy with two sectors and real cuts. Age wears
both stocks at 8% a year, and use wears the second one too. The loop holds at every node,
and at every node the second stock wears faster than the first. -/
theorem wear_witness : ∃ (cT : ℝ) (z : Plan (IHist Bool)) (a : Fin 2 → IHist Bool → ℝ),
    SectorLoop (worn twoN useW) shock canonicalInstitutionalState
      (tightRule canonicalInstitutionalState) cutP ownD (1 / 10000) cT z a ∧
    ∀ n, let V := voteOn (itree Bool) ihl shock canonicalInstitutionalState
          (tightRule canonicalInstitutionalState) cutP (netD (worn twoN useW) ownD) (1 / 10000)
          fun _ => cT
      WearNode twoN useW V z a n ∧ rate twoN useW V z n 0 = 2 / 25 ∧
        2 / 25 < rate twoN useW V z n 1 := by
  obtain ⟨h1, h2, -⟩ := twoN_parts
  have hv := canonical_institutional_viability
  have hP : ∀ (h : List Bool) (s : Bool), 0 < cutP h s := fun _ s => by cases s <;> norm_num [cutP]
  obtain ⟨m0, M, cT, ch, z, a, -, -, h3, h4, -, -⟩ := wear_loop (S := Bool) (e := shock)
    (x0 := canonicalInstitutionalState) (P := cutP) (u := 1 / 10000)
    (f := tightRule canonicalInstitutionalState) (k := 1) twoN_reg twoN_pos useW_lt ownD_base
    (by rw [h1]; norm_num [ownD, yearD]) (by rw [h2]; norm_num [ownD, yearD])
    (fun j => Or.inl (by show (0 : ℝ) < 1 / 2; norm_num)) (by norm_num) hv hP
    (fun _ => by norm_num [cutP])
    (fun n => by
      have h1 : levyAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState)
          (ihl n) ≤ 200 := by
        show (if _ then 2 * 100 else 100) ≤ 200
        split_ifs <;> norm_num
      have h2 : (levyAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState)
          (ihl n) : ℝ) ≤ 200 := by exact_mod_cast h1
      linarith)
    (raise_row_inf hP hv fun h s _ hc => ((tight_stock hv canonical_tight.1
      (fun s => by cases s <;> decide) h).2.2.2 s).2 hc)
  have hb := net_base (worn_reg twoN_reg useW_lt) twoN_pos ownD_base
    (by show _ < sα twoN; rw [h1]; norm_num [ownD, yearD])
    (by show _ < sω twoN; rw [h2]; norm_num [ownD, yearD])
  refine ⟨cT, z, a, h3, fun n => ?_⟩
  have hK := (h3.loop.chain n).1.owned.1
  have hY := hb.mreg.Y_pos (h3.loop.chain n).1.room hK
  have hδ : ownD.P.δ = 2 / 25 := by norm_num [ownD, yearD, scarceP, ordP]
  refine ⟨h4 n, ?_, ?_⟩
  · rw [rate_eq twoN_reg useW_lt twoN_pos hK]
    show ownD.P.δ + (0 : ℝ) / (1 - 0) * _ * _ = _
    rw [hδ]; ring
  · rw [rate_eq twoN_reg useW_lt twoN_pos hK, h1]
    show _ < ownD.P.δ + (1 / 5 : ℝ) / (1 - 1 / 5) * (3 / 8 / (1 / 2)) * _
    rw [hδ]
    exact lt_add_of_pos_right _ (mul_pos (by norm_num) (div_pos hY hK))

end Witness

end CoreWear

#print axioms CoreWear.mk_worn
#print axioms CoreWear.worn_reg
#print axioms CoreWear.rate_eq
#print axioms CoreWear.wear_node
#print axioms CoreWear.one_rate_NEGATIVE
#print axioms CoreWear.wear_loop
#print axioms CoreWear.wear_witness
