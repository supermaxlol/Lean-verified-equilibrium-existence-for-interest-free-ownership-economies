/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreSectors
import CoreGrowth
import CoreFamilies
import CompleteLoopLongShare

/-!
# One economy: named stocks, steady growth, and people born and dying in families

**Status: PROVED.**

`CoreSectors`, `CoreGrowth` and `CoreFamilies` each read something from an equilibrium of
the core. This file reads all of it from one equilibrium of one economy, in levels.

The economy has sectors that use each other's goods, and each sector has its own stock
of capital. Skill grows, and families grow. People are born and die, and every person
who lives owns a named part of every named stock. There is an institution with a
levy, financing that closes after a failed repair, and votes by claims on the levy's split
and on investment. There is no last date.

## PROVED

- `out_make`: output with compute rationed is the plain product of capital, labour and the
  compute in use.
- `stocks_at`: at every node of a growing equilibrium with a network of sectors, each stock
  is owned in full by living people. It rolls on as the old stock less its wear and the new
  capital put there. New claims equal new capital, stock by stock. After a failed
  repair nobody takes up new claims on any stock. Claims of those who die pass inside the
  family, stock by stock. Every good and all output are used up by named uses. No firm of any
  size in any sector makes a profit.
- `people_plan`, `people_moves`: each family's plan, person by person and in levels, catches up
  with every other plan it can pay for, and no decisive group of living people gains
  from another split or another investment.
- `one_economy`: one equilibrium with no last date has all of this, for any network that
  meets the conditions and for any people. Capital stays between `m0 * G ^ t` and
  `M * G ^ t`, and with growth it passes every bound.
- `one_economy_witness`: yearly numbers, two unlike sectors, 2% growth in skill, one birth in
  each family each year, lives of 80 years, and real cuts of which the first closes
  financing.

## NEGATIVE

- `stock_without_heir_NEGATIVE`: if a family dies out and leaves claims, the claims of the
  living on EVERY stock fall short of it.
- The parts keep their own: `CoreSectors.unlike_wear_NEGATIVE`,
  `CoreGrowth.too_fast_NEGATIVE`, `CoreFamilies.no_heir_NEGATIVE`,
  `CoreShortLives.short_lives_NEGATIVE`.

## Limits

- The limits of the three files stay. All stocks wear at one rate, and the first stocks are
  in the best proportions. No shock hits one stock alone. Growth is given and steady.
  Hours are fixed. Everybody is born into a family, and each family always has a living
  member.
- `H` is how fast a family's labour grows with its size. The list of people is not tied to
  it: `families` may name more or fewer people than `H` says. A family counts a member
  with the weight `part ^ σ`, and dates with `β w H ^ (σ - 1)`.
- That a person whose part stays fixed does as well alone is stated for the economy in units
  that take growth out (`FamilyLoop.alone`).
- Sectors' goods all go into one final good. Unlike baskets of goods are in `CoreGoods`, and are
  not joined here.
-/

namespace CoreOneEconomy

open Finset Filter
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk
  CompleteLoopRepairTree CompleteLoopRepairLedger CompleteLoopRepairInfinite CompleteLoopNodeRange
  CompleteLoopVoteTreeHouse CompleteLoopVoteMarket CompleteLoopVoteEconomy CompleteLoopVoteTree
  CompleteLoopVoteTreeRange CompleteLoopVoteTight CompleteLoopVoteNode CompleteLoopVoteTreeChain
  CompleteLoopVoteTreeCut CompleteLoopVoteTreeJoin CrraGeneralSigma CoreFirms CoreGrowth
open CoreSectors (Net NetReg mk lam sα sω sγ pK pL pC gross toFinal inter price lvl netD)
open CoreFamilies (People PeopleOK FamilyLoop)
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par)

universe u

variable {S : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

omit [DecidableEq I] in
/-- **Output with compute rationed is a plain product (PROVED).** -/
theorem out_make {P : CanonicalPrimitives I κ J} (hP : Regular P) {c k : ℝ} (hc : 0 < c)
    (hk : 0 < k) : outC P c k
      = make P.A P.α (1 - P.α - P.γ) P.γ k P.Lbar (min (computeAt P k) c) := by
  have hD : 0 < computeAt P k := computeAt_pos hP hk
  have hb : 0 ≤ bse P k := mul_nonneg (mul_nonneg hP.A_pos.le (Real.rpow_nonneg hk.le _))
    (Real.rpow_nonneg hP.Lbar_pos.le _)
  show min (bse P k * computeAt P k ^ P.γ) (bse P k * c ^ P.γ) = _
  have h1 : min (computeAt P k ^ P.γ) (c ^ P.γ) = min (computeAt P k) c ^ P.γ := by
    rcases le_total (computeAt P k) c with h | h
    · rw [min_eq_left h, min_eq_left (Real.rpow_le_rpow hD.le h hP.γ_pos.le)]
    · rw [min_eq_right h, min_eq_right (Real.rpow_le_rpow hc.le h hP.γ_pos.le)]
  rw [← mul_min_of_nonneg _ _ hb, h1]
  show P.A * k ^ P.α * P.Lbar ^ (1 - P.α - P.γ) * _ = _
  unfold make; ring

/-! ## A growing node with named stocks and named people -/

section Node

variable {G L : Type*} [Fintype G] [DecidableEq G] (N : Net G) (Q : People S I L) (E : Grow I κ J)
  (lam' kap : IHist S → ℝ) (c : ℝ) (Z : Plan (IHist S)) (A : I → IHist S → ℝ)

/-- Labour at date `t`, in units of skill. -/
noncomputable def labL (n : IHist S) : ℝ := E.G ^ n.1 * E.D.P.Lbar
/-- **The stock of capital in sector `g`.** -/
noncomputable def stockL (n : IHist S) (g : G) : ℝ := pK N g * KL E Z n
/-- New capital put into sector `g`. -/
noncomputable def newCapL (n : IHist S) (g : G) : ℝ :=
  pK N g * Z n 0 - (1 - E.D.P.δ) * stockL N E Z n g
/-- **What person `h` owns of the stock of sector `g`** when it comes into a node. -/
noncomputable def ownsP (n : IHist S) (g : G) (h : L) : ℝ :=
  pK N g * (Q.part h n * AL E A (Q.fam h) n)
/-- What person `h` carries out of a node as claims on the stock of sector `g`. -/
noncomputable def carriesP (n : IHist S) (g : G) (h : L) : ℝ :=
  pK N g * (Q.part h n * A (Q.fam h) n)
/-- New claims on sector `g` that person `h` takes up, above what wear leaves. -/
noncomputable def takesP (n : IHist S) (g : G) (h : L) : ℝ :=
  carriesP N Q A n g h - (1 - E.D.P.δ) * ownsP N Q E A n g h
/-- What person `h` eats. -/
noncomputable def eatsP (n : IHist S) (h : L) : ℝ :=
  Q.part h n * eatL E (rL E lam' c Z) (yL E lam' Z) (Q.fam h) (A (Q.fam h)) n
/-- What each sector makes, and the price of its good. -/
noncomputable def madeL (n : IHist S) : G → ℝ := gross N (KL E Z n) (labL E n) (UL E Z n)
noncomputable def priceL (n : IHist S) : G → ℝ :=
  price N (YL E Z n) (KL E Z n) (labL E n) (UL E Z n)
/-- The price of compute: unit cost and the rent on a unit in use. -/
noncomputable def chipL (n : IHist S) : ℝ := uc E.D.P + RL E Z n / UL E Z n
/-- What a unit of claims on the stock of sector `g` returns. -/
noncomputable def retL (n : IHist S) (g : G) : ℝ :=
  (N.α g * (priceL N E Z n g * madeL N E Z n g) - pK N g * (Z n 2 * lam' n * YL E Z n)
    + pK N g * (RL E Z n - spL E c Z n (Z n 3))) / stockL N E Z n g + (1 - E.D.P.δ)

/-- **One node of the one economy, in levels.** -/
structure StocksAt (n : IHist S) : Prop where
  /-- stocks are positive and add up to capital -/
  stocks : (∀ g, 0 < stockL N E Z n g) ∧ ∑ g, stockL N E Z n g = KL E Z n
  /-- every stock is owned in full by the people who live -/
  owned : ∀ g, ∑ h ∈ Q.alive n, ownsP N Q E A n g h = stockL N E Z n g
  /-- the next stock is the old one less its wear, and the new capital put there -/
  roll : ∀ k, ipar k = some n → ∀ g, stockL N E Z k g
    = stockL N E Z n g - E.D.P.δ * stockL N E Z n g + newCapL N E Z n g
  /-- new claims on a stock are its new capital -/
  issued : ∀ g, ∑ h ∈ Q.alive n, takesP N Q E A n g h = newCapL N E Z n g
  /-- after a failed repair nobody takes up new claims on any stock -/
  shut : kap n = 0 → ∀ g, ∀ h ∈ Q.alive n, takesP N Q E A n g h ≤ 0
  /-- between two dates claims move only inside a family, stock by stock -/
  gifts : ∀ m, ipar n = some m → ∀ j g, ∑ h ∈ Q.kin j n, ownsP N Q E A n g h
    = ∑ h ∈ Q.kin j m, carriesP N Q A m g h
  /-- a person's budget: the return on its claims on all stocks, and its net wages -/
  budget : ∀ h, eatsP Q E lam' c Z A n h + ∑ g, carriesP N Q A n g h
    = ∑ g, retL N E lam' c Z n g * ownsP N Q E A n g h
      + E.D.ℓ (Q.fam h) * Q.part h n * wgL E lam' Z n
  /-- everybody who lives eats, and nobody owes -/
  eats : ∀ h ∈ Q.alive n, 0 < eatsP Q E lam' c Z A n h ∧ ∀ g, 0 ≤ carriesP N Q A n g h
  /-- the living do all the work -/
  labor : ∑ h ∈ Q.alive n, E.D.ℓ (Q.fam h) * Q.part h n = 1
  /-- what each sector makes is what its stock, labour, compute and goods give -/
  makes : ∀ g, madeL N E Z n g = mk N g (stockL N E Z n g) (pL N g * labL E n)
    (pC N g * UL E Z n) fun h => inter N (KL E Z n) (labL E n) (UL E Z n) h g
  /-- labour and compute in the sectors add up -/
  factors : ∑ g, pL N g * labL E n = labL E n ∧ ∑ g, pC N g * UL E Z n = UL E Z n
  /-- each sector's good is used up in making goods and in the final good -/
  goods : ∀ g, madeL N E Z n g = ∑ h, inter N (KL E Z n) (labL E n) (UL E Z n) g h
    + toFinal N (KL E Z n) (labL E n) (UL E Z n) g
  /-- the final good put together from them is output -/
  output : final N.θ (toFinal N (KL E Z n) (labL E n) (UL E Z n)) = YL E Z n
  /-- output is used up: eaten by the living, put into named stocks, into compute, into the
  levy, and into running compute -/
  uses : ∑ h ∈ Q.alive n, eatsP Q E lam' c Z A n h + ∑ g, newCapL N E Z n g
    + spL E c Z n (Z n 3) + lam' n * YL E Z n + uc E.D.P * UL E Z n = YL E Z n
  /-- no firm of any size in any sector makes a profit -/
  firms : ∀ g (k l x : ℝ) (y : G → ℝ), 0 ≤ k → 0 ≤ l → 0 ≤ x → (∀ h, 0 ≤ y h) →
    priceL N E Z n g * mk N g k l x y ≤ E.D.P.α * YL E Z n / KL E Z n * k
      + (1 - E.D.P.α - E.D.P.γ) * YL E Z n / labL E n * l + chipL E Z n * x
      + ∑ h, priceL N E Z n h * y h
  /-- a claim returns the same on every stock -/
  returns : ∀ g, retL N E lam' c Z n g = rL E lam' c Z n

variable {N Q E lam' kap c Z A}

/-- **Named stocks with named living owners in a growing economy (PROVED).** -/
theorem stocks_at [Fintype S] [Nonempty G] {pr : IHist S → ℝ} (r : NetReg N) (hl : ∀ g, 0 < lam N g)
    (hQ : PeopleOK Q) (hok : GrowOK E) (hreg : Regular E.D.P) (hℓ : ∑ j, E.D.ℓ j = 1)
    (hx : ∑ j, E.D.x0 j = 1)
    (hA : E.D.P.A = lvl N) (hα : E.D.P.α = sα N) (hγ : E.D.P.γ = sγ N)
    (h : GrowEq E lam' kap pr c Z A) (hK : ∀ n, 0 < KL E Z n) (hC : ∀ n, 0 < CL E Z n)
    (n : IHist S) : StocksAt N Q E lam' kap c Z A n := by
  obtain ⟨a1, a2, a3, s1, s2, s3⟩ := CoreSectors.parts r hl
  have hGt : 0 < E.G ^ n.1 := pow_G_pos hok n.1
  have hPt := atL_reg hreg hGt
  have hK0 := hK n
  have hL : 0 < labL E n := hPt.Lbar_pos
  have hu : 0 < UL E Z n := lt_min (computeAt_pos hPt hK0) (hC n)
  have hso := CoreSectors.shares_one r
  have hω : 1 - E.D.P.α - E.D.P.γ = sω N := by rw [hα, hγ]; linarith
  have hYm : YL E Z n = make (lvl N) (sα N) (sω N) (sγ N) (KL E Z n) (labL E n) (UL E Z n) := by
    refine (out_make hPt (hC n) hK0).trans ?_
    show make E.D.P.A E.D.P.α (1 - E.D.P.α - E.D.P.γ) E.D.P.γ _ (labL E n) _ = _
    rw [hω, hA, hα, hγ]; rfl
  have hfin : final N.θ (toFinal N (KL E Z n) (labL E n) (UL E Z n)) = YL E Z n := by
    rw [CoreSectors.final_gross r hl hK0 hL hu, hYm]
  have hY : 0 < YL E Z n := by
    rw [hYm]
    exact mul_pos (Real.exp_pos _) (mul_pos (mul_pos (Real.rpow_pos_of_pos hK0 _)
      (Real.rpow_pos_of_pos hL _)) (Real.rpow_pos_of_pos hu _))
  have hrn : RL E Z n = E.D.P.γ * YL E Z n - uc E.D.P * UL E Z n := rfl
  have hpc : chipL E Z n = sγ N * YL E Z n / UL E Z n := by
    unfold chipL
    rw [hrn, hγ, eq_div_iff hu.ne', add_mul, div_mul_cancel₀ _ hu.ne']; ring
  -- claims that come in add up, for a family and for all
  have hsum : ∀ (n : IHist S), ∑ j, AL E A j n = KL E Z n := fun n => by
    unfold AL KL
    rcases ipar n with _ | m
    · show ∑ j, E.D.x0 j * E.D.P.K0 = E.D.P.K0
      rw [← sum_mul, hx, one_mul]
    · exact (h.clear m).symm
  have hret : ∀ g, retL N E lam' c Z n g = rL E lam' c Z n := fun g => by
    have h1 : priceL N E Z n g * madeL N E Z n g = lam N g * YL E Z n :=
      div_mul_cancel₀ _ (CoreSectors.gross_pos N _ _ _ g).ne'
    have h2 := CoreSectors.sα_pos r hl
    have h3 : N.α g * (lam N g * YL E Z n) = pK N g * (E.D.P.α * YL E Z n) := by
      rw [hα]; unfold pK; field_simp
    unfold retL
    rw [h1, h3]
    unfold rL capIL stockL
    have := a1 g
    field_simp
  have hnew : ∑ g, newCapL N E Z n g = Z n 0 - (1 - E.D.P.δ) * KL E Z n := by
    unfold newCapL stockL
    rw [sum_sub_distrib, ← sum_mul, s1, ← mul_sum, ← sum_mul, s1]; ring
  have heat : ∑ h ∈ Q.alive n, eatsP Q E lam' c Z A n h
      = ∑ j, eatL E (rL E lam' c Z) (yL E lam' Z) j (A j) n :=
    CoreFamilies.parts_sum hQ n fun j => eatL E (rL E lam' c Z) (yL E lam' Z) j (A j) n
  have howned : ∀ g, ∑ h ∈ Q.alive n, ownsP N Q E A n g h = stockL N E Z n g := fun g => by
    unfold ownsP stockL
    rw [← mul_sum, CoreFamilies.parts_sum hQ n fun j => AL E A j n, hsum]
  refine
    { stocks := ⟨fun g => mul_pos (a1 g) hK0, by unfold stockL; rw [← sum_mul, s1, one_mul]⟩
      owned := howned
      roll := fun k hk g => ?_
      issued := fun g => ?_
      shut := fun h0 g p hp => ?_
      gifts := fun m hm j g => ?_
      budget := fun p => ?_
      eats := fun p hp => ⟨mul_pos (hQ.pos n p hp) (h.pos _ n), fun g =>
        mul_nonneg (a1 g).le (mul_nonneg (hQ.pos n p hp).le (h.limits _ n).1)⟩
      labor := ?_
      makes := fun g => CoreSectors.gross_made r hl hK0 hL hu g
      factors := ⟨by rw [← sum_mul, s2, one_mul], by rw [← sum_mul, s3, one_mul]⟩
      goods := fun g => CoreSectors.gross_used r hl _ _ _ g
      output := hfin
      uses := ?_
      firms := fun g k l x y hk hl' hx' hy => ?_
      returns := hret }
  · have e : KL E Z k = Z n 0 := by unfold KL; rw [hk]
    unfold newCapL stockL; rw [e]; ring
  · unfold takesP
    rw [sum_sub_distrib, ← mul_sum, howned]
    unfold carriesP newCapL
    rw [← mul_sum, CoreFamilies.parts_sum hQ n fun j => A j n, ← h.clear n]
  · have h1 := mul_le_mul_of_nonneg_left ((h.limits (Q.fam p) n).2 h0)
      (mul_nonneg (a1 g).le (hQ.pos n p hp).le)
    have e : AL E (fun _ => A (Q.fam p)) (Q.fam p) n = AL E A (Q.fam p) n := by
      unfold AL; rcases ipar n with _ | m <;> rfl
    rw [e] at h1
    unfold takesP carriesP ownsP
    linarith
  · have e1 : ∀ p ∈ Q.kin j n, ownsP N Q E A n g p = Q.part p n * (pK N g * A j m) := fun p hp => by
      unfold ownsP
      have e : AL E A (Q.fam p) n = A j m := by unfold AL; rw [hm, (mem_filter.1 hp).2]
      rw [e]; ring
    have e2 : ∀ p ∈ Q.kin j m, carriesP N Q A m g p = Q.part p m * (pK N g * A j m) := fun p hp => by
      unfold carriesP; rw [(mem_filter.1 hp).2]; ring
    rw [sum_congr rfl e1, sum_congr rfl e2, ← sum_mul, ← sum_mul, hQ.one, hQ.one]
  · simp only [hret]
    rw [← mul_sum]
    unfold carriesP ownsP eatsP eatL yL
    have e : AL E (fun _ => A (Q.fam p)) (Q.fam p) n = AL E A (Q.fam p) n := by
      unfold AL; rcases ipar n with _ | m <;> rfl
    rw [← sum_mul, ← sum_mul, s1, e]; ring
  · have := CoreFamilies.parts_sum hQ n E.D.ℓ
    rw [hℓ] at this
    rw [← this]
    exact sum_congr rfl fun p _ => mul_comm _ _
  · rw [heat, hnew]; exact h.goods n
  · rw [hω, hα, hpc]
    exact (CoreSectors.no_sector_profit r hl hY hK0 hL hu g).1 k l x y hk hl' hx' hy

end Node

/-! ## Plans and votes of people, in levels -/

section People

variable [Fintype S] {L : Type*} (Q : People S I L) (E : Grow I κ J)
  (lam' kap pr : IHist S → ℝ) (c : ℝ) (Z : Plan (IHist S)) (A : I → IHist S → ℝ)

/-- **What a family's plan is worth to depth `T`**, person by person. -/
noncomputable def valQ (j : I) (x : L → IHist S → ℝ) (T : ℕ) : ℝ :=
  dsum T fun n => (E.D.P.β j * E.w j * E.H ^ (E.D.σ j - 1)) ^ n.1 * pr n
    * ∑ h ∈ Q.kin j n, Q.part h n ^ E.D.σ j * crraUtility (E.D.σ j) (x h n)

/-- A plan that a family can pay for at incomes `y'`. -/
structure PaysQ (y' : I → IHist S → ℝ) (j : I) (b : IHist S → ℝ) (x : L → IHist S → ℝ) : Prop where
  limits : LimL E kap j b
  pos : ∀ n, ∀ h ∈ Q.kin j n, 0 < x h n
  pay : ∀ n, ∑ h ∈ Q.kin j n, x h n ≤ eatL E (rL E lam' c Z) y' j b n

/-- A living person gains when incomes become `y'`. -/
def GainsQ (h : L) (n : IHist S) (y' : I → IHist S → ℝ) : Prop :=
  ∃ b x, PaysQ Q E lam' kap c Z y' (Q.fam h) b x ∧
    (∀ k, ¬ Below (itree S) n k → b k = A (Q.fam h) k) ∧
    ∃ η > 0, ∃ᶠ T in atTop, valQ Q E pr (Q.fam h) (fun h n => eatsP Q E lam' c Z A n h) T + η
      ≤ valQ Q E pr (Q.fam h) x T

/-- A group of living people that holds more than the quota of all claims, and in which
everybody gains. -/
def MovesQ (n : IHist S) (y' : I → IHist S → ℝ) : Prop :=
  ∃ F ⊆ Q.alive n, E.D.rule.quota * KL E Z n < ∑ h ∈ F, Q.part h n * AL E A (Q.fam h) n ∧
    ∀ h ∈ F, GainsQ Q E lam' kap pr c Z A h n y'

variable {Q E lam' kap pr c Z A}
variable (hQ : PeopleOK Q) (hok : GrowOK E) (hσ : ∀ j, 1 < E.D.σ j)

/-- The part of a family's worth that no plan changes. -/
noncomputable def fixQ (Q : People S I L) (E : Grow I κ J) (pr : IHist S → ℝ) (j : I) (T : ℕ) : ℝ :=
  dsum T fun n => (E.D.P.β j * E.w j * E.H ^ (E.D.σ j - 1)) ^ n.1 * pr n
    * (crraUtility (E.D.σ j) (E.H ^ n.1)
      + ∑ h ∈ Q.kin j n, (Q.part h n - Q.part h n ^ E.D.σ j) / (1 - E.D.σ j))

include hok hσ in
omit [Fintype S] in
/-- One date's worth in units of the member's own meal. -/
theorem date_worth (j : I) (n : IHist S) {x : ℝ} (hx : 0 < x) :
    (E.D.P.β j * E.w j * E.H ^ (E.D.σ j - 1)) ^ n.1 * pr n * crraUtility (E.D.σ j) x
      = (E.D.P.β j * E.w j) ^ n.1 * pr n * crraUtility (E.D.σ j) (x / E.H ^ n.1)
        + (E.D.P.β j * E.w j * E.H ^ (E.D.σ j - 1)) ^ n.1 * pr n
          * crraUtility (E.D.σ j) (E.H ^ n.1) := by
  have hH := pow_pos hok.heads n.1
  have h1 := CompleteLoopLongShare.crra_scale (hσ j).ne' hH (div_pos hx hH)
  rw [mul_div_cancel₀ _ hH.ne'] at h1
  have h2 : (E.H ^ (E.D.σ j - 1)) ^ n.1 * (E.H ^ n.1) ^ (1 - E.D.σ j) = 1 := by
    rw [← Real.rpow_natCast (E.H ^ (E.D.σ j - 1)), ← Real.rpow_mul hok.heads.le,
      ← Real.rpow_natCast E.H, ← Real.rpow_mul hok.heads.le, ← Real.rpow_add hok.heads]
    rw [show (E.D.σ j - 1) * (n.1 : ℝ) + n.1 * (1 - E.D.σ j) = 0 by ring, Real.rpow_zero]
  rw [h1, mul_pow (E.D.P.β j * E.w j)]
  have h3 : ((E.H ^ n.1) ^ (1 - E.D.σ j) - 1) / (1 - E.D.σ j)
      = crraUtility (E.D.σ j) (E.H ^ n.1) := rfl
  rw [h3, mul_add]
  congr 1
  linear_combination ((E.D.P.β j * E.w j) ^ n.1 * pr n
    * crraUtility (E.D.σ j) (x / E.H ^ n.1)) * h2

include hQ hok hσ

/-- A plan person by person is worth no more than its claims are to the family. -/
theorem valQ_le (hβ : ∀ j, 0 < E.D.P.β j) (hpr : ∀ n, 0 < pr n) {y' : I → IHist S → ℝ} {j : I}
    {b : IHist S → ℝ} {x : L → IHist S → ℝ} (hx : PaysQ Q E lam' kap c Z y' j b x) :
    (∀ n, 0 < eatL E (rL E lam' c Z) y' j b n) ∧
    ∀ T, valQ Q E pr j x T ≤ valL E pr (rL E lam' c Z) y' j b T + fixQ Q E pr j T := by
  have hs : ∀ n, 0 < ∑ h ∈ Q.kin j n, x h n := fun n =>
    sum_pos (hx.pos n) (CoreFamilies.kin_nonempty hQ j n)
  have hc : ∀ n, 0 < eatL E (rL E lam' c Z) y' j b n := fun n => (hs n).trans_le (hx.pay n)
  refine ⟨hc, fun T => ?_⟩
  unfold valQ valL fixQ
  rw [← CompleteLoopTreeGain.dsum_add]
  refine dsum_mono' (fun n => ?_) T
  have h0 : 0 ≤ (E.D.P.β j * E.w j * E.H ^ (E.D.σ j - 1)) ^ n.1 * pr n :=
    (mul_pos (pow_pos (mul_pos (mul_pos (hβ j) (hok.weight j))
      (Real.rpow_pos_of_pos hok.heads _)) _) (hpr n)).le
  have h1 := CoreFamilies.family_utility (hσ j) (CoreFamilies.kin_pos hQ) (hQ.one j n) (hx.pos n)
  have h2 := CoreFamilies.crra_le (hσ j) (hs n) (hx.pay n)
  refine (mul_le_mul_of_nonneg_left (h1.trans (add_le_add_left h2 _)) h0).trans (le_of_eq ?_)
  rw [mul_add, date_worth hok hσ j n (hc n)]; ring

theorem valQ_own (hp : ∀ j n, 0 < eatL E (rL E lam' c Z) (yL E lam' Z) j (A j) n) (j : I) (T : ℕ) :
    valQ Q E pr j (fun h n => eatsP Q E lam' c Z A n h) T
      = valL E pr (rL E lam' c Z) (yL E lam' Z) j (A j) T + fixQ Q E pr j T := by
  unfold valQ valL fixQ
  rw [← CompleteLoopTreeGain.dsum_add]
  refine dsum_congr fun n _ => ?_
  have e : ∀ h ∈ Q.kin j n, Q.part h n ^ E.D.σ j * crraUtility (E.D.σ j) (eatsP Q E lam' c Z A n h)
      = Q.part h n ^ E.D.σ j * crraUtility (E.D.σ j)
        (Q.part h n * eatL E (rL E lam' c Z) (yL E lam' Z) j (A j) n) := fun h hh => by
    unfold eatsP; rw [(mem_filter.1 hh).2]
  rw [sum_congr rfl e, CoreFamilies.family_equal (hσ j) (CoreFamilies.kin_pos hQ) (hQ.one j n)
    (hp j n), mul_add, date_worth hok hσ j n (hp j n)]
  ring

/-- **Each family's plan, person by person and in levels, catches up with every other
(PROVED).** -/
theorem people_plan (hβ : ∀ j, 0 < E.D.P.β j) (hpr : ∀ n, 0 < pr n)
    (h : GrowEq E lam' kap pr c Z A) {j : I} {b : IHist S → ℝ} {x : L → IHist S → ℝ}
    (hx : PaysQ Q E lam' kap c Z (yL E lam' Z) j b x) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ T in atTop,
      valQ Q E pr j x T ≤ valQ Q E pr j (fun h n => eatsP Q E lam' c Z A n h) T + ε := by
  obtain ⟨h1, h2⟩ := valQ_le hQ hok hσ hβ hpr hx
  filter_upwards [h.best j b hx.limits h1 ε hε] with T hT
  rw [valQ_own hQ hok hσ h.pos]
  linarith [h2 T]

/-- **What living people can carry, families can (PROVED).** -/
theorem people_moves (hβ : ∀ j, 0 < E.D.P.β j) (hpr : ∀ n, 0 < pr n)
    (h : GrowEq E lam' kap pr c Z A) (hrule : ∀ x j, E.D.rule.weights x j = x j)
    (hx0 : ∀ j, 0 ≤ E.D.x0 j) (hx : ∑ j, E.D.x0 j = 1) (hK0 : 0 < E.D.P.K0)
    (hK : ∀ n, 0 < KL E Z n) {n : IHist S} {y' : I → IHist S → ℝ}
    (hm : MovesQ Q E lam' kap pr c Z A n y') : MovesL E lam' kap pr c Z A n y' := by
  classical
  obtain ⟨F, hF, h1, h2⟩ := hm
  have ha : ∀ j, 0 ≤ AL E A j n := fun j => by
    unfold AL
    rcases ipar n with _ | m
    · exact mul_nonneg (hx0 j) hK0.le
    · exact (h.limits j m).1
  have hall : ∑ j, AL E A j n = KL E Z n := by
    unfold AL KL
    rcases ipar n with _ | m
    · show ∑ j, E.D.x0 j * E.D.P.K0 = E.D.P.K0
      rw [← sum_mul, hx, one_mul]
    · exact (h.clear m).symm
  refine ⟨F.image Q.fam, ?_, fun j hj => ?_⟩
  · unfold VotingPower.Decisive VotingPower.weight
    simp only [hrule]
    show _ * ∑ j, AL E A j n / KL E Z n < ∑ j ∈ _, AL E A j n / KL E Z n
    rw [← sum_div, ← sum_div, hall, ← mul_div_assoc]
    refine div_lt_div_of_pos_right (h1.trans_le ?_) (hK n)
    have e1 : ∑ h ∈ F, Q.part h n * AL E A (Q.fam h) n
        = ∑ j ∈ F.image Q.fam, ∑ h ∈ F.filter (fun h => Q.fam h = j),
          Q.part h n * AL E A (Q.fam h) n :=
      (sum_fiberwise_of_maps_to (fun h hh => mem_image_of_mem _ hh) _).symm
    rw [e1]
    refine sum_le_sum fun j _ => ?_
    have e2 : ∀ h ∈ F.filter (fun h => Q.fam h = j), Q.part h n * AL E A (Q.fam h) n
        = Q.part h n * AL E A j n := fun h hh => by rw [(mem_filter.1 hh).2]
    rw [sum_congr rfl e2, ← sum_mul]
    refine mul_le_of_le_one_left (ha j) ?_
    rw [← hQ.one j n]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hF)
      fun h hh _ => (CoreFamilies.kin_pos hQ h hh).le
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 hj
    obtain ⟨b, x, h3, h4, η, hη, h5⟩ := h2 p hp
    obtain ⟨h6, h7⟩ := valQ_le hQ hok hσ hβ hpr h3
    refine ⟨b, h3.limits, h4, h6, η, hη, h5.mono fun T hT => ?_⟩
    rw [valQ_own hQ hok hσ h.pos] at hT
    linarith [h7 T]

end People

/-! ## One economy -/

/-- The growing economy whose production is the network `N`. -/
noncomputable def grown {G : Type*} [Fintype G] [DecidableEq G] (N : Net G) (D : VData I κ J)
    (Γ H : ℝ) (w : I → ℝ) : Grow I κ J := ⟨netD N D, Γ, H, w⟩

/-- **All of it, for one equilibrium**: named stocks owned by living people at every node, plans
person by person, and votes by the claims of the living. -/
structure OneEconomy [Fintype S] {G L : Type*} [Fintype G] [DecidableEq G] (N : Net G)
    (Q : People S I L) (E : Grow I κ J) (lam' kap pr : IHist S → ℝ) (c : ℝ) (Z : Plan (IHist S))
    (A : I → IHist S → ℝ) : Prop where
  node : ∀ n, StocksAt N Q E lam' kap c Z A n
  best : ∀ j b x, PaysQ Q E lam' kap c Z (yL E lam' Z) j b x → ∀ ε > 0, ∀ᶠ T in atTop,
    valQ Q E pr j x T ≤ valQ Q E pr j (fun h n => eatsP Q E lam' c Z A n h) T + ε
  split_unbeaten : ∀ n, ∀ τ ∈ Set.Icc E.D.tlo E.D.thi,
    ¬ MovesQ Q E lam' kap pr c Z A n (ySplitL E lam' Z A n τ)
  invest_unbeaten : ∀ n, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
    ¬ MovesQ Q E lam' kap pr c Z A n (yInvL E lam' c Z A n θ)

/-- **One economy with named stocks, growth, and people born and dying in families
(PROVED).** Take the core's conditions, a network of sectors, steady growth of skill and of
families that patience can bear, and votes by claims. There is one equilibrium with no
last date with all of the following.

- It is an equilibrium of the growing economy in levels (`GrowEq`), and the institution's chain
  and settlement hold at every node (`Complete`, in units that take growth out).
- For ANY people born and dying in families, all of `OneEconomy` and `FamilyLoop` hold.
- Capital and capacity grow with `G`, inside bands that no history leaves. -/
theorem one_economy {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G] [Fintype S] [DecidableEq S]
    [Nonempty S] [Nonempty I] [DecidableEq J] {N : Net G} (r : NetReg N) (hl : ∀ g, 0 < lam N g)
    {D : VData I κ J} {lbar u : ℝ} (b : VoteBase D lbar) (hc : D.thi * lbar < sα N)
    (hw : (1 - D.tlo) * lbar < sω N) {Γ H : ℝ} {w : I → ℝ} (hok : GrowOK (grown N D Γ H w))
    (hrule : ∀ x j, D.rule.weights x j = x j)
    (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) * (w j * H ^ (D.σ j - 1)) < 1)
    {e : S → Disturbance} {x0 : InstitutionalState} {f : LevyRule S} {P : List S → S → ℝ} {k : ℕ}
    (hu : 0 ≤ u) (hx0 : InstitutionalViability x0) (hP : ∀ h s, 0 < P h s)
    (hP1 : ∀ h, ∑ s, P h s = 1) (hlev : ∀ n : IHist S, (levyAt e x0 f (ihl n) : ℝ) * u ≤ lbar)
    (hrow : ∀ n, row (itree S) (fun n => switchAt e x0 f (ihl n)) n ≤ k) :
    ∃ (m0 M cT ch : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ), 0 < m0 ∧ 0 < cT ∧
      Complete e x0 f P (grown N D Γ H w).det u cT z a ∧
      GrowEq (grown N D Γ H w) (fun n => levyAt e x0 f (ihl n) * u)
        (fun n => switchAt e x0 f (ihl n)) (fun n => histProb P (ihl n)) cT
        (levZ (grown N D Γ H w) z) (levA (grown N D Γ H w) a) ∧
      (∀ n, m0 * (Γ * H) ^ n.1 ≤ levZ (grown N D Γ H w) z n 0 ∧
        levZ (grown N D Γ H w) z n 0 ≤ M * (Γ * H) ^ n.1) ∧
      (∀ n, cT * (Γ * H) ^ n.1 ≤ levZ (grown N D Γ H w) z n 1 ∧
        levZ (grown N D Γ H w) z n 1 ≤ ch * (Γ * H) ^ n.1) ∧
      ∀ (L : Type) (Q : People S I L), PeopleOK Q →
        OneEconomy N Q (grown N D Γ H w) (fun n => levyAt e x0 f (ihl n) * u)
          (fun n => switchAt e x0 f (ihl n)) (fun n => histProb P (ihl n)) cT
          (levZ (grown N D Γ H w) z) (levA (grown N D Γ H w) a) ∧
        FamilyLoop Q (onTree e x0 f P (grown N D Γ H w).det u) cT z a := by
  have bN : VoteBase (netD N D) lbar := CoreSectors.net_base r hl b hc hw
  obtain ⟨m0, M, cT, ch, z, a, h1, h2, h3, h4, h5, h6⟩ := growing_loop (E := grown N D Γ H w) hok bN hj
    hu hx0 hP hP1 hlev hrow
  refine ⟨m0, M, cT, ch, z, a, h1, h2, h3, h4, h5, h6, fun L Q hQ => ?_⟩
  set E := grown N D Γ H w with hE
  have hGt : ∀ t, 0 < E.G ^ t := pow_G_pos hok
  have hpr : ∀ n : IHist S, 0 < histProb P (ihl n) :=
    (onTree_ok (D := D) (e := e) (x0 := x0) (f := f) hu hP hP1 hlev hrow).pr_pos
  have hK : ∀ n, 0 < KL E (levZ E z) n := fun n => by
    unfold KL
    rcases ipar n with _ | m
    · exact bN.reg.K0_pos
    · exact (mul_pos h1 (hGt _)).trans_le (h5 m).1
  have hC : ∀ n, 0 < CL E (levZ E z) n := fun n => by
    unfold CL
    rcases ipar n with _ | m
    · exact capTot_pos bN.reg
    · exact (mul_pos h2 (hGt _)).trans_le (h6 m).1
  have hmv := fun {n y'} => people_moves hQ hok bN.σ_gt_one bN.reg.β_pos hpr h4 hrule bN.x0_nonneg
    bN.x0_sum bN.reg.K0_pos hK (n := n) (y' := y')
  refine ⟨⟨stocks_at r hl hQ hok bN.reg bN.ℓ_sum bN.x0_sum rfl rfl rfl h4 hK hC,
    fun j b' x hx ε hε => people_plan hQ hok bN.σ_gt_one bN.reg.β_pos hpr h4 hx hε,
    fun n τ hτ hm => h4.split_unbeaten n τ hτ (hmv hm),
    fun n θ hθ hm => h4.invest_unbeaten n θ hθ (hmv hm)⟩, ?_⟩
  refine CoreFamilies.family_loop hQ (W := onTree e x0 f P E.det u) (det_base hok bN)
    hpr (fun _ => hrule) h3.votes fun n => ?_
  have h7 := hK n
  rw [KL_eq (W := onTree e x0 f P E.det u) (c := cT) hok rfl] at h7
  exact (div_pos_iff_of_pos_right (Grow.G_pos hok)).1 (pos_of_mul_pos_right h7 (hGt _).le)

/-! ## NEGATIVE -/

/-- **NEGATIVE: a family that leaves claims and nobody to hold them (PROVED).** Then the claims
of the living fall short on every stock at once: each stock has a part with no owner. -/
theorem stock_without_heir_NEGATIVE [Fintype S] {G L : Type*} [Fintype G] [DecidableEq G]
    [Nonempty G] {N : Net G} (r : NetReg N) (hl : ∀ g, 0 < lam N g) {Q : People S I L}
    {E : Grow I κ J} {lam' kap pr : IHist S → ℝ} {c : ℝ} {Z : Plan (IHist S)}
    {A : I → IHist S → ℝ} (h : GrowEq E lam' kap pr c Z A) {n m : IHist S} (hm : ipar n = some m)
    {j : I} (h1 : ∀ i, i ≠ j → ∑ h ∈ Q.kin i n, Q.part h n = 1) (h0 : Q.kin j n = ∅)
    (ha : 0 < A j m) (g : G) : ∑ h ∈ Q.alive n, ownsP N Q E A n g h < stockL N E Z n g := by
  have hp := (CoreSectors.parts r hl).1 g
  have e : ∀ i, ∀ h ∈ Q.kin i n, Q.part h n * AL E A (Q.fam h) n = Q.part h n * A i m :=
    fun i h hh => by
      have : AL E A (Q.fam h) n = A i m := by unfold AL; rw [hm, (mem_filter.1 hh).2]
      rw [this]
  have hk : KL E Z n = ∑ i, A i m := by unfold KL; rw [hm]; exact h.clear m
  unfold ownsP stockL
  rw [← mul_sum, hk, CoreFamilies.kin_sum]
  refine mul_lt_mul_of_pos_left (sum_lt_sum (fun i _ => ?_) ⟨j, mem_univ j, ?_⟩) hp
  · rw [sum_congr rfl (e i), ← sum_mul]
    by_cases hi : i = j
    · subst hi; rw [h0, sum_empty, zero_mul]; exact ha.le
    · rw [h1 i hi, one_mul]
  · rw [h0, sum_empty]; exact ha

/-! ## Witness -/

section Witness

open CompleteLoopTreeRangeWitness CoreSectors CompleteLoopVoteTreeWitness

theorem grown_ok : GrowOK (grown twoN ownD (51 / 50) 1 fun _ => 1) where
  prod := rfl
  work := fun _ _ _ => rfl
  skill := by norm_num [grown]
  heads := by norm_num [grown]
  weight := fun _ => by norm_num [grown]
  up := by norm_num [grown]
  patient := fun j => by
    have h1 : (51 / 50 : ℝ) ^ (1 - ownD.σ j) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith [ownD_base.σ_gt_one j])
    have h2 : ownD.P.β j < 1 := ownD_base.β_lt_one j
    have h3 := (ownD_base.reg.β_pos j).le
    show ownD.P.β j * 1 * (51 / 50 : ℝ) ^ (1 - ownD.σ j) < 1
    nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ 51 / 50 by norm_num) (1 - ownD.σ j)]

/-- **Witness (PROVED).** Yearly numbers in one economy: two sectors with unlike parts of capital,
capital that loses 8% a year, skill that grows 2% a year, two families that own three quarters
and a quarter of all claims, one birth in each family each year and lives of 80 years. A cut
comes with chance `1/4` after every history, and the first closes financing. Every stock is
owned in full by the people who live, at every node, and capital passes every bound. -/
theorem one_economy_witness : ∃ (m0 cT : ℝ) (z : Plan (IHist Bool)) (a : Fin 2 → IHist Bool → ℝ),
    0 < m0 ∧ 0 < cT ∧
    Complete shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP
      (grown twoN ownD (51 / 50) 1 fun _ => 1).det (1 / 10000) cT z a ∧
    OneEconomy twoN (CoreFamilies.yearly Bool (Fin 2) 80) (grown twoN ownD (51 / 50) 1 fun _ => 1)
      (fun n => levyAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState)
        (ihl n) * (1 / 10000))
      (fun n => switchAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState)
        (ihl n))
      (fun n => histProb cutP (ihl n)) cT (levZ (grown twoN ownD (51 / 50) 1 fun _ => 1) z)
      (levA (grown twoN ownD (51 / 50) 1 fun _ => 1) a) ∧
    (∀ X : ℝ, ∃ T, ∀ n : IHist Bool, T ≤ n.1 →
      X < levZ (grown twoN ownD (51 / 50) 1 fun _ => 1) z n 0) ∧
    ¬ FinancingOpen (stateAt shock canonicalInstitutionalState
      (tightRule canonicalInstitutionalState) [true]) := by
  have hv := canonical_institutional_viability
  have hP : ∀ (h : List Bool) (s : Bool), 0 < cutP h s := fun _ s => by cases s <;> norm_num [cutP]
  obtain ⟨p1, p2, -⟩ := twoN_parts
  obtain ⟨m0, M, cT, ch, z, a, h1, h2, h3, h4, h5, h6, h7⟩ := one_economy (S := Bool) (e := shock)
    (x0 := canonicalInstitutionalState) (P := cutP) (u := 1 / 10000)
    (f := tightRule canonicalInstitutionalState) (k := 1) twoN_reg twoN_pos ownD_base
    (by rw [p1]; norm_num [ownD, yearD]) (by rw [p2]; norm_num [ownD, yearD]) grown_ok
    (fun _ _ => rfl) (fun j => Or.inl (by show (0 : ℝ) < 1 / 2; norm_num)) (by norm_num) hv hP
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
  exact ⟨m0, cT, z, a, h1, h2, h3, (h7 _ _ (CoreFamilies.yearly_ok (by norm_num))).1,
    capital_passes (E := grown twoN ownD (51 / 50) 1 fun _ => 1) (by norm_num [Grow.G, grown]) h1
      fun n => (h5 n).1, first_cut_inf⟩

end Witness

end CoreOneEconomy

#print axioms CoreOneEconomy.out_make
#print axioms CoreOneEconomy.stocks_at
#print axioms CoreOneEconomy.people_plan
#print axioms CoreOneEconomy.people_moves
#print axioms CoreOneEconomy.one_economy
#print axioms CoreOneEconomy.stock_without_heir_NEGATIVE
#print axioms CoreOneEconomy.one_economy_witness
