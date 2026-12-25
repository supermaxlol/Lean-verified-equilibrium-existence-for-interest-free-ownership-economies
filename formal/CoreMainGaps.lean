/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreOneEconomy

/-!
# Gaps in the main theorem only

The main theorem is `CoreOneEconomy.one_economy`. This file does not
restate it on one page and does not touch the older-gaps list. It takes
only the gaps inside that theorem's own statement and witness.

## PROVED

- `main_witness_bands`: the yearly witness with the bands kept.
  `one_economy_witness` drops the capital and capacity bands; here the
  same concrete economy, by the same application of `one_economy`, keeps
  `m0`, `M`, `cT`, `ch` and both bands at every node, beside
  `OneEconomy` for the yearly people and capital passing every bound.
- `band_no_growth_NEGATIVE`: growth is given, not derived. If the growth
  factor `Γ * H` is at most one, the band's upper edge does not grow, so
  capital inside the band does not pass every bound. The passing-every-
  bound part of the witness rests on the given `51 / 50`, and dropping
  growth above one breaks it.
- `heir_gap_NEGATIVE`: the family condition cannot be dropped, by
  `CoreOneEconomy.stock_without_heir_NEGATIVE` applied, not reproved:
  a family that dies out leaving claims leaves every stock part unowned.

## Limits: OPEN, named, not hidden

- One theorem joining unlike baskets (`CoreGoods`), unlike wear
  (`CoreWear`), a shock to one stock (`CoreHits`), newcomers with no
  family (`CoreNewcomers`), chosen hours, lasting jumps and chosen rules
  inside this economy is OPEN. Each is proved beside it, not in it.
- First stocks in the best proportions, one rate of wear, steady given
  growth, fixed hours, and every family always having a living member
  stay as limits of `one_economy`. Uniqueness of the equilibrium is not
  stated and is OPEN.
- PARTIAL for that reason: the witness gap is closed and two boundaries
  are proved; the joins above are not.
-/

namespace CoreMainGaps

open Finset Filter
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure
  CompleteLoopProduction CompleteLoopRationed CompleteLoopTree CompleteLoopTreeInf
  CompleteLoopRepairRisk CompleteLoopRepairTree CompleteLoopRepairLedger
  CompleteLoopRepairInfinite CompleteLoopNodeRange CompleteLoopVoteTreeHouse
  CompleteLoopVoteMarket CompleteLoopVoteEconomy CompleteLoopVoteTree
  CompleteLoopVoteTreeRange CompleteLoopVoteTight CompleteLoopVoteNode
  CompleteLoopVoteTreeChain CompleteLoopVoteTreeCut CompleteLoopVoteTreeJoin
  CrraGeneralSigma CoreFirms CoreGrowth CoreOneEconomy
open CompleteLoopTreeRangeWitness CoreSectors CompleteLoopVoteTreeWitness
open CoreSectors (Net NetReg lam sα sω netD twoN ownD)
open CoreFamilies (People PeopleOK FamilyLoop)

/-- **The yearly witness with the bands kept (PROVED).** Two unlike
sectors, skill growing 2% a year, one birth in each family each year,
lives of 80 years, a cut with chance `1 / 4` after every history and the
first closing financing. Capital and capacity stay in their growing
bands at every node, every stock is owned in full by the living, and
capital passes every bound. -/
theorem main_witness_bands :
    ∃ (m0 M cT ch : ℝ) (z : Plan (IHist Bool)) (a : Fin 2 → IHist Bool → ℝ),
      0 < m0 ∧ 0 < cT ∧
      Complete shock canonicalInstitutionalState (tightRule canonicalInstitutionalState)
        cutP (grown twoN ownD (51 / 50) 1 fun _ => 1).det (1 / 10000) cT z a ∧
      (∀ n, m0 * (51 / 50 : ℝ) ^ n.1
          ≤ levZ (grown twoN ownD (51 / 50) 1 fun _ => 1) z n 0 ∧
        levZ (grown twoN ownD (51 / 50) 1 fun _ => 1) z n 0
          ≤ M * (51 / 50 : ℝ) ^ n.1) ∧
      (∀ n, cT * (51 / 50 : ℝ) ^ n.1
          ≤ levZ (grown twoN ownD (51 / 50) 1 fun _ => 1) z n 1 ∧
        levZ (grown twoN ownD (51 / 50) 1 fun _ => 1) z n 1
          ≤ ch * (51 / 50 : ℝ) ^ n.1) ∧
      OneEconomy twoN (CoreFamilies.yearly Bool (Fin 2) 80)
        (grown twoN ownD (51 / 50) 1 fun _ => 1)
        (fun n => levyAt shock canonicalInstitutionalState
          (tightRule canonicalInstitutionalState) (ihl n) * (1 / 10000))
        (fun n => switchAt shock canonicalInstitutionalState
          (tightRule canonicalInstitutionalState) (ihl n))
        (fun n => histProb cutP (ihl n)) cT
        (levZ (grown twoN ownD (51 / 50) 1 fun _ => 1) z)
        (levA (grown twoN ownD (51 / 50) 1 fun _ => 1) a) ∧
      (∀ X : ℝ, ∃ T, ∀ n : IHist Bool, T ≤ n.1 →
        X < levZ (grown twoN ownD (51 / 50) 1 fun _ => 1) z n 0) ∧
      ¬ FinancingOpen (stateAt shock canonicalInstitutionalState
        (tightRule canonicalInstitutionalState) [true]) := by
  have hv := canonical_institutional_viability
  have hP : ∀ (h : List Bool) (s : Bool), 0 < cutP h s :=
    fun _ s => by cases s <;> norm_num [cutP]
  obtain ⟨p1, p2, -⟩ := twoN_parts
  obtain ⟨m0, M, cT, ch, z, a, h1, h2, h3, h4, h5, h6, h7⟩ :=
    one_economy (S := Bool) (e := shock) (x0 := canonicalInstitutionalState)
      (P := cutP) (u := 1 / 10000) (f := tightRule canonicalInstitutionalState)
      (k := 1) twoN_reg twoN_pos ownD_base
      (by rw [p1]; norm_num [ownD, yearD]) (by rw [p2]; norm_num [ownD, yearD])
      grown_ok (fun _ _ => rfl)
      (fun j => Or.inl (by show (0 : ℝ) < 1 / 2; norm_num)) (by norm_num) hv hP
      (fun _ => by norm_num [cutP])
      (fun n => by
        have h1 : levyAt shock canonicalInstitutionalState
            (tightRule canonicalInstitutionalState) (ihl n) ≤ 200 := by
          show (if _ then 2 * 100 else 100) ≤ 200
          split_ifs <;> norm_num
        have h2 : (levyAt shock canonicalInstitutionalState
            (tightRule canonicalInstitutionalState) (ihl n) : ℝ) ≤ 200 := by
          exact_mod_cast h1
        linarith)
      (raise_row_inf hP hv fun h s _ hc => ((tight_stock hv canonical_tight.1
        (fun s => by cases s <;> decide) h).2.2.2 s).2 hc)
  refine ⟨m0, M, cT, ch, z, a, h1, h2, h3, ?_, ?_,
    (h7 _ _ (CoreFamilies.yearly_ok (by norm_num))).1,
    capital_passes (E := grown twoN ownD (51 / 50) 1 fun _ => 1)
      (by norm_num [Grow.G, grown]) h1 fun n => (h5 n).1, first_cut_inf⟩
  · intro n
    simpa using h5 n
  · intro n
    simpa using h6 n

/-- **NEGATIVE: growth at most one does not pass every bound (PROVED).**
Inside a band whose upper edge is `M * G ^ t` with `0 ≤ G ≤ 1` and
`0 ≤ M`, capital never exceeds `M`. The main theorem's growth is a given
number; it is not derived, and without it above one the witness's
passing-every-bound conclusion fails. -/
theorem band_no_growth_NEGATIVE {M G : ℝ} {x : ℕ → ℝ} (hM : 0 ≤ M)
    (hG0 : 0 ≤ G) (hG1 : G ≤ 1) (hband : ∀ t, x t ≤ M * G ^ t) (t : ℕ) :
    x t ≤ M := by
  refine (hband t).trans ?_
  have hpow : G ^ t ≤ 1 := pow_le_one₀ hG0 hG1
  nlinarith [mul_le_mul_of_nonneg_left hpow hM]

/-- **NEGATIVE: the living-member condition cannot be dropped
(PROVED)**, by `stock_without_heir_NEGATIVE` itself. -/
theorem heir_gap_NEGATIVE {S : Type*} [Fintype S] {I κ J G L : Type*}
    [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] [Fintype G]
    [DecidableEq G] [Nonempty G] {N : Net G} (r : NetReg N)
    (hl : ∀ g, 0 < lam N g) {Q : People S I L} {E : Grow I κ J}
    {lam' kap pr : IHist S → ℝ} {c : ℝ} {Z : Plan (IHist S)}
    {A : I → IHist S → ℝ} (h : GrowEq E lam' kap pr c Z A)
    {n m : IHist S} (hm : ipar n = some m) {j : I}
    (h1 : ∀ i, i ≠ j → ∑ h ∈ Q.kin i n, Q.part h n = 1) (h0 : Q.kin j n = ∅)
    (ha : 0 < A j m) (g : G) :
    ∑ h ∈ Q.alive n, ownsP N Q E A n g h < stockL N E Z n g :=
  stock_without_heir_NEGATIVE r hl h hm h1 h0 ha g

end CoreMainGaps

#print axioms CoreMainGaps.main_witness_bands
#print axioms CoreMainGaps.band_no_growth_NEGATIVE
#print axioms CoreMainGaps.heir_gap_NEGATIVE
