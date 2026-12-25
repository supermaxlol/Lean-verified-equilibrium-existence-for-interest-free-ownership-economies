/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteTreeJoin

/-!
# Births, deaths and inheritance inside families

The core has a fixed list of households, and each plans for ever. Here each household is
a family. People are born into it and die, at dates and after shocks of any kind.
There is no bound on how many people live, and none on how many are ever born.

A person who lives at a node has a part of the family's claims and the same part of its
labour. When somebody is born or dies the parts change. What moves then is a gift or
an inheritance, and it stays in the family.

## PROVED

- `family_utility`: a family that counts each member with the weight `part ^ σ` can't do better with
  a given amount than to divide it by the parts.
- `family_plan`: the family's plan, person by person, catches up with every other plan
  of claims and of what each person eats.
- `alone_best`: a person whose part never changes again has the best plan for itself
  alone, with its own claims and wages. It needs no care for others.
- `family_accounts`: at every node the claims of the living add up to capital, what
  they eat to what the core's households eat, and their labour to all labour. Each
  person's own budget and limits hold.
- `people_down`: with votes by claims, no group of living people that is decisive gains
  from another split or another investment.
- `births_loop`: the complete loop with no last date and all of this.
- `births_witness`: yearly numbers. One person is born in each family each year, lives
  80 years and dies. Cuts come and the first one closes financing.

## NEGATIVE

- `no_heir_NEGATIVE`: if a family dies out and leaves claims, the claims of the living
  no longer add up to capital.

## Limits

- **Everybody is born into a family.** A person who comes with labour, no claims and no
  family is not covered. The missing step is a labour share that differs by node inside
  the core's proof.
- A family always has a living member, and an heir is always of the same family.
- The family's part of all labour stays fixed. More people in it means less labour each.
  `CoreGrowth` lets families grow at a steady rate.
- The family cares for people not yet born as the core's household cares for its own
  later dates. Lives without such care are in `CoreShortLives`, with a NEGATIVE.
- A person's part of claims and of labour is one number. The family sees to that by
  gifts between dates, and no rule here says who must agree.
- A vote counts a person's gain by the family's plan.
-/

namespace CoreFamilies

open Finset Filter
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk CompleteLoopRepairTree
  CompleteLoopRepairLedger CompleteLoopRepairInfinite CompleteLoopVoteTreeHouse CompleteLoopVoteTree
  CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange CompleteLoopVoteTight CompleteLoopVoteNode
  CompleteLoopVoteTreeCut CompleteLoopVoteTreeJoin CrraGeneralSigma
open CompleteLoopTreeRangeInfinite (ich ipar_ich crraE crraE_eq)

/-! ## What a family is worth -/

section Utility

variable {L : Type*}

/-- **Dividing by the parts is best (PROVED).** -/
theorem family_utility {σ : ℝ} (hσ : 1 < σ) {F : Finset L} {φ x : L → ℝ} (hφ : ∀ h ∈ F, 0 < φ h)
    (h1 : ∑ h ∈ F, φ h = 1) (hx : ∀ h ∈ F, 0 < x h) :
    ∑ h ∈ F, φ h ^ σ * crraUtility σ (x h)
      ≤ crraUtility σ (∑ h ∈ F, x h) + ∑ h ∈ F, (φ h - φ h ^ σ) / (1 - σ) := by
  have hF : F.Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty] at h; simp [h] at h1
  set X := ∑ h ∈ F, x h with hX
  have hX0 : 0 < X := sum_pos hx hF
  have hs : 1 - σ ≠ 0 := by linarith
  have e : ∀ h ∈ F, φ h ^ σ * crraUtility σ (x h)
      = φ h * crraUtility σ (x h / φ h) + (φ h - φ h ^ σ) / (1 - σ) := fun h hh => by
    unfold crraUtility
    have h2 : φ h * (x h / φ h) ^ (1 - σ) = φ h ^ σ * x h ^ (1 - σ) := by
      rw [Real.div_rpow (hx h hh).le (hφ h hh).le, Real.rpow_sub (hφ h hh), Real.rpow_one]
      have h3 := (hφ h hh).ne'
      have h4 := (Real.rpow_pos_of_pos (hφ h hh) σ).ne'
      field_simp
    field_simp
    linarith
  rw [sum_congr rfl e, sum_add_distrib]
  refine add_le_add_left ?_ _
  have h2 : ∀ h ∈ F, φ h * crraUtility σ (x h / φ h)
      ≤ φ h * crraUtility σ X + X ^ (-σ) * (x h - φ h * X) := fun h hh => by
    have := (crra_supergradient_general (by linarith) hσ.ne' hX0).2 _ (div_pos (hx h hh) (hφ h hh))
    have h3 := mul_le_mul_of_nonneg_left this (hφ h hh).le
    refine h3.trans (le_of_eq ?_)
    have := (hφ h hh).ne'
    field_simp
  refine (sum_le_sum h2).trans (le_of_eq ?_)
  rw [sum_add_distrib, ← sum_mul, h1, ← mul_sum, sum_sub_distrib, ← sum_mul, h1]
  ring

/-- Divided by the parts, the family has all of it. -/
theorem family_equal {σ : ℝ} (hσ : 1 < σ) {F : Finset L} {φ : L → ℝ} (hφ : ∀ h ∈ F, 0 < φ h)
    (h1 : ∑ h ∈ F, φ h = 1) {X : ℝ} (hX : 0 < X) :
    ∑ h ∈ F, φ h ^ σ * crraUtility σ (φ h * X)
      = crraUtility σ X + ∑ h ∈ F, (φ h - φ h ^ σ) / (1 - σ) := by
  have hs : 1 - σ ≠ 0 := by linarith
  have e : ∀ h ∈ F, φ h ^ σ * crraUtility σ (φ h * X)
      = φ h * crraUtility σ X + (φ h - φ h ^ σ) / (1 - σ) := fun h hh => by
    unfold crraUtility
    rw [Real.mul_rpow (hφ h hh).le hX.le]
    have h2 : φ h ^ σ * φ h ^ (1 - σ) = φ h := by
      rw [← Real.rpow_add (hφ h hh)]; simp
    field_simp
    linear_combination X ^ (1 - σ) * h2
  rw [sum_congr rfl e, sum_add_distrib, ← sum_mul, h1, one_mul]

end Utility

/-! ## People -/

universe u

variable {S : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- **People in families.** `L` is everybody who is ever born, and may be infinite. `alive n` is
who lives at a node, `fam` a person's family, and `part` its part of the family. -/
structure People (S : Type*) (I L : Type*) where
  fam : L → I
  alive : IHist S → Finset L
  part : L → IHist S → ℝ

/-- The living members of a family. -/
def People.kin {L : Type*} (Q : People S I L) (j : I) (n : IHist S) : Finset L :=
  (Q.alive n).filter fun h => Q.fam h = j

/-- What the parts have to meet: positive while a person lives, zero before birth and
after death, and one in all for each family. So each family has a living member. -/
structure PeopleOK {L : Type*} (Q : People S I L) : Prop where
  pos : ∀ n, ∀ h ∈ Q.alive n, 0 < Q.part h n
  zero : ∀ n, ∀ h, h ∉ Q.alive n → Q.part h n = 0
  one : ∀ j n, ∑ h ∈ Q.kin j n, Q.part h n = 1

variable {L : Type*} {Q : People S I L} (hQ : PeopleOK Q) {W : VInf S I κ J} {c lbar : ℝ}
  {z : Plan (IHist S)} {a : I → IHist S → ℝ}

/-- What a household of the core eats at a node. -/
noncomputable def eatF (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ) (j : I)
    (n : IHist S) : ℝ := cN (W.house c) (W.r c z) (W.y c z) j (a j) n

/-- What a person eats, what claims it brings into a node and what it carries out. -/
noncomputable def eatP (Q : People S I L) (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S))
    (a : I → IHist S → ℝ) (h : L) (n : IHist S) : ℝ := Q.part h n * eatF W c z a (Q.fam h) n
noncomputable def bringsP (Q : People S I L) (W : VInf S I κ J) (c : ℝ)
    (a : I → IHist S → ℝ) (h : L) (n : IHist S) : ℝ :=
  Q.part h n * ain (W.house c) (Q.fam h) (a (Q.fam h)) n
def holdsP (Q : People S I L) (a : I → IHist S → ℝ) (h : L) (n : IHist S) : ℝ :=
  Q.part h n * a (Q.fam h) n
/-- A person's part of all labour. -/
def laborP (Q : People S I L) (W : VInf S I κ J) (h : L) (n : IHist S) : ℝ :=
  W.ℓ (Q.fam h) * Q.part h n

omit [DecidableEq I] in
theorem kin_sum [DecidableEq I] (n : IHist S) (f : L → ℝ) :
    ∑ h ∈ Q.alive n, f h = ∑ j, ∑ h ∈ Q.kin j n, f h :=
  (sum_fiberwise (Q.alive n) Q.fam f).symm

include hQ in
/-- A family's things, divided by the parts, add up over the living. -/
theorem parts_sum (n : IHist S) (f : I → ℝ) :
    ∑ h ∈ Q.alive n, Q.part h n * f (Q.fam h) = ∑ j, f j := by
  rw [kin_sum]
  refine sum_congr rfl fun j _ => ?_
  have e : ∀ h ∈ Q.kin j n, Q.part h n * f (Q.fam h) = Q.part h n * f j := fun h hh => by
    rw [(mem_filter.1 hh).2]
  rw [sum_congr rfl e, ← sum_mul, hQ.one, one_mul]

/-- **The accounts of the living at a node.** -/
structure PeopleAt (Q : People S I L) (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S))
    (a : I → IHist S → ℝ) (n : IHist S) : Prop where
  /-- the claims the living bring in are all of capital, and what they carry out is the next -/
  claims : ∑ h ∈ Q.alive n, bringsP Q W c a h n = kN (W.full c) plain z n ∧
    ∑ h ∈ Q.alive n, holdsP Q a h n = z n 0
  /-- the living do all the work -/
  labor : ∑ h ∈ Q.alive n, laborP Q W h n = 1
  /-- what the living eat is what the core's households eat -/
  eaten : ∑ h ∈ Q.alive n, eatP Q W c z a h n = ∑ j, eatF W c z a j n
  /-- each person's own budget: the return on its claims and its net wages -/
  budget : ∀ h, eatP Q W c z a h n + holdsP Q a h n
    = W.r c z n * bringsP Q W c a h n + laborP Q W h n * wgN (W.full c) plain z n
  /-- everybody who lives eats, nobody owes, and after a failed repair nobody takes up
  new claims -/
  limits : ∀ h ∈ Q.alive n, 0 < eatP Q W c z a h n ∧ 0 ≤ holdsP Q a h n ∧
    (W.kap n = 0 → holdsP Q a h n ≤ (1 - W.P.δ) * bringsP Q W c a h n)
  /-- gifts and inheritances between two dates stay in the family and add up to zero -/
  gifts : ∀ m, ipar n = some m → ∀ j, ∑ h ∈ Q.kin j n, bringsP Q W c a h n = a j m

include hQ in
/-- **The accounts of the living (PROVED).** -/
theorem family_accounts (b : VoteBase W.toVData lbar) (hv : W.Alloc c z a) (n : IHist S) :
    PeopleAt Q W c z a n where
  claims := by
    constructor
    · refine (parts_sum hQ n fun j => ain (W.house c) j (a j) n).trans ?_
      show ∑ j, (match ipar n with | none => W.x0 j * W.P.K0 | some m => a j m)
        = match ipar n with | none => W.P.K0 | some m => z m 0
      rcases ipar n with _ | m
      · show ∑ j, W.x0 j * W.P.K0 = W.P.K0
        rw [← sum_mul, b.x0_sum, one_mul]
      · exact (hv.clear m).symm
    · exact (parts_sum hQ n fun j => a j n).trans (hv.clear n).symm
  labor := by
    have := parts_sum hQ n W.ℓ
    rw [b.ℓ_sum] at this
    rw [← this]
    exact sum_congr rfl fun h _ => mul_comm _ _
  eaten := parts_sum hQ n fun j => eatF W c z a j n
  budget := fun h => by
    unfold eatP holdsP bringsP laborP eatF cN
    show Q.part h n * (_ + W.ℓ (Q.fam h) * wgN (W.full c) plain z n - _) + _ = _
    ring
  limits := fun h hh => by
    have hp := hQ.pos n h hh
    refine ⟨mul_pos hp (hv.pos _ n), mul_nonneg hp.le (hv.limits _ n).1, fun hk => ?_⟩
    have := mul_le_mul_of_nonneg_left ((hv.limits (Q.fam h) n).2 hk) hp.le
    refine this.trans (le_of_eq ?_)
    unfold bringsP
    show _ * ((1 - W.P.δ) * _) = _
    ring
  gifts := fun m hm j => by
    have e : ∀ h ∈ Q.kin j n, bringsP Q W c a h n = Q.part h n * a j m := fun h hh => by
      unfold bringsP
      rw [(mem_filter.1 hh).2]
      congr 1
      show (match ipar n with | none => W.x0 j * W.P.K0 | some m => a j m) = _
      rw [hm]
    rw [sum_congr rfl e, ← sum_mul, hQ.one, one_mul]

/-! ## The family's plan, person by person -/

section Plans

variable [Fintype S]

/-- **What a family's plan is worth to depth `T`** when member `h` eats `x h`. A member
counts with the weight `part ^ σ`. -/
noncomputable def valF (Q : People S I L) (W : VInf S I κ J) (j : I) (x : L → IHist S → ℝ) (T : ℕ) : ℝ :=
  dsum T fun n => W.P.β j ^ n.1 * W.pr n
    * ∑ h ∈ Q.kin j n, Q.part h n ^ W.σ j * crraUtility (W.σ j) (x h n)

/-- A plan a family can pay for at incomes `y'`: claims `b`, and `x h` for each living
member. -/
structure FamPays (Q : People S I L) (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S))
    (y' : I → IHist S → ℝ) (j : I) (b : IHist S → ℝ) (x : L → IHist S → ℝ) : Prop where
  limits : Limits (W.house c) j b
  pos : ∀ n, ∀ h ∈ Q.kin j n, 0 < x h n
  pay : ∀ n, ∑ h ∈ Q.kin j n, x h n ≤ cN (W.house c) (W.r c z) y' j b n

/-- The part of a family's worth that no plan changes. -/
noncomputable def fixF (Q : People S I L) (W : VInf S I κ J) (j : I) (T : ℕ) : ℝ :=
  dsum T fun n => W.P.β j ^ n.1 * W.pr n
    * ∑ h ∈ Q.kin j n, (Q.part h n - Q.part h n ^ W.σ j) / (1 - W.σ j)

theorem crra_le {σ x y : ℝ} (hσ : 1 < σ) (hx : 0 < x) (h : x ≤ y) :
    crraUtility σ x ≤ crraUtility σ y := by
  unfold crraUtility
  exact div_le_div_of_nonpos_of_le (by linarith)
    (sub_le_sub_right (Real.rpow_le_rpow_of_nonpos hx h (by linarith)) 1)

include hQ in
omit [Fintype S] in
theorem kin_nonempty (j : I) (n : IHist S) : (Q.kin j n).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  have := hQ.one j n
  simp [h] at this

include hQ in
omit [Fintype S] in
theorem kin_pos {j : I} {n : IHist S} : ∀ h ∈ Q.kin j n, 0 < Q.part h n := fun h hh =>
  hQ.pos n h (mem_filter.1 hh).1

variable (b0 : VoteBase W.toVData lbar) (hpr : ∀ n, 0 < W.pr n)
include hQ b0

include hpr in
/-- A plan person by person is worth no more than its claims are to the core's household. -/
theorem valF_le {y' : I → IHist S → ℝ} {j : I} {b : IHist S → ℝ} {x : L → IHist S → ℝ}
    (hx : FamPays Q W c z y' j b x) : (∀ n, 0 < cN (W.house c) (W.r c z) y' j b n) ∧
    ∀ T, valF Q W j x T ≤ valN (W.at c z y') 0 j b T + fixF Q W j T := by
  have hs : ∀ n, 0 < ∑ h ∈ Q.kin j n, x h n := fun n => sum_pos (hx.pos n) (kin_nonempty hQ j n)
  have hc : ∀ n, 0 < cN (W.house c) (W.r c z) y' j b n := fun n => (hs n).trans_le (hx.pay n)
  refine ⟨hc, fun T => ?_⟩
  unfold valF valN fixF
  rw [← CompleteLoopTreeGain.dsum_add]
  refine dsum_mono' (fun n => ?_) T
  have h0 : 0 ≤ W.P.β j ^ n.1 * W.pr n := (mul_pos (pow_pos (b0.reg.β_pos j) _) (hpr n)).le
  have h1 := family_utility (b0.σ_gt_one j) (kin_pos hQ) (hQ.one j n) (hx.pos n)
  have h2 := crra_le (b0.σ_gt_one j) (hs n) (hx.pay n)
  refine (mul_le_mul_of_nonneg_left (h1.trans (add_le_add_left h2 _)) h0).trans (le_of_eq ?_)
  show _ = W.P.β j ^ n.1 * W.pr n * crraE (W.σ j) (cN (W.house c) (W.r c z) y' j b n) + _
  rw [crraE_eq (hc n), mul_add]

theorem valF_own (hp : ∀ j n, 0 < cN (W.house c) (W.r c z) (W.y c z) j (a j) n) (j : I) (T : ℕ) :
    valF Q W j (eatP Q W c z a) T
      = valN (W.at c z (W.y c z)) 0 j (a j) T + fixF Q W j T := by
  unfold valF valN fixF
  rw [← CompleteLoopTreeGain.dsum_add]
  refine dsum_congr fun n _ => ?_
  have e : ∀ h ∈ Q.kin j n, Q.part h n ^ W.σ j * crraUtility (W.σ j) (eatP Q W c z a h n)
      = Q.part h n ^ W.σ j * crraUtility (W.σ j) (Q.part h n * eatF W c z a j n) := fun h hh => by
    unfold eatP; rw [(mem_filter.1 hh).2]
  rw [sum_congr rfl e, family_equal (b0.σ_gt_one j) (kin_pos hQ) (hQ.one j n) (hp j n), mul_add]
  show _ = W.P.β j ^ n.1 * W.pr n * crraE (W.σ j) (cN (W.house c) (W.r c z) (W.y c z) j (a j) n) + _
  rw [crraE_eq (hp j n)]; rfl

omit b0 in
theorem own_pays (hv : W.Alloc c z a) (j : I) :
    FamPays Q W c z (W.y c z) j (a j) (eatP Q W c z a) where
  limits := hv.limits j
  pos := fun n h hh => mul_pos (kin_pos hQ h hh) (hv.pos _ n)
  pay := fun n => by
    have e : ∀ h ∈ Q.kin j n, eatP Q W c z a h n = Q.part h n * eatF W c z a j n := fun h hh => by
      unfold eatP; rw [(mem_filter.1 hh).2]
    rw [sum_congr rfl e, ← sum_mul, hQ.one, one_mul]; exact le_rfl

include hpr in
/-- **The family's plan catches up with every other, person by person (PROVED).** -/
theorem family_plan (hv : W.Alloc c z a) (j : I) {b : IHist S → ℝ} {x : L → IHist S → ℝ}
    (hx : FamPays Q W c z (W.y c z) j b x) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ T in atTop,
      valF Q W j x T ≤ valF Q W j (eatP Q W c z a) T + ε := by
  obtain ⟨h1, h2⟩ := valF_le hQ b0 hpr hx
  filter_upwards [hv.best j b hx.limits h1 ε hε] with T hT
  rw [valF_own hQ b0 hv.pos]
  linarith [h2 T]

/-- **A living person gains** when incomes become `y'`: its family has a plan, the same
as before outside what comes after `n`, that is worth more. -/
def GainsP (Q : People S I L) (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ)
    (h : L) (n : IHist S) (y' : I → IHist S → ℝ) : Prop :=
  ∃ b x, FamPays Q W c z y' (Q.fam h) b x ∧ (∀ k, ¬ Below (itree S) n k → b k = a (Q.fam h) k) ∧
    ∃ η > 0, ∃ᶠ T in atTop, valF Q W (Q.fam h) (eatP Q W c z a) T + η ≤ valF Q W (Q.fam h) x T

/-- **A group of living people carries a change**: it holds more than the quota of the
claims at the node, and each member gains. -/
def MovesP (Q : People S I L) (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ)
    (n : IHist S) (y' : I → IHist S → ℝ) : Prop :=
  ∃ F ⊆ Q.alive n, W.rule.quota * ∑ h ∈ Q.alive n, bringsP Q W c a h n
      < ∑ h ∈ F, bringsP Q W c a h n ∧ ∀ h ∈ F, GainsP Q W c z a h n y'

include hpr in
/-- **What people can carry, families can (PROVED).** -/
theorem people_down (hv : W.Alloc c z a) (hrule : ∀ x j, W.rule.weights x j = x j)
    (hK : ∀ n, 0 < kN (W.full c) plain z n) {n : IHist S} {y' : I → IHist S → ℝ}
    (hm : MovesP Q W c z a n y') : W.Moves c z a n y' := by
  classical
  obtain ⟨F, hF, h1, h2⟩ := hm
  have ha : ∀ j, 0 ≤ ain (W.house c) j (a j) n := fun j => by
    show 0 ≤ (match ipar n with | none => W.x0 j * W.P.K0 | some m => a j m)
    rcases ipar n with _ | m
    · exact mul_nonneg (b0.x0_nonneg j) b0.reg.K0_pos.le
    · exact (hv.limits j m).1
  have hacc := (family_accounts hQ b0 hv n).claims.1
  have hall : ∑ j, ain (W.house c) j (a j) n = kN (W.full c) plain z n :=
    (parts_sum hQ n fun j => ain (W.house c) j (a j) n).symm.trans hacc
  refine ⟨F.image Q.fam, ?_, fun j hj => ?_⟩
  · unfold VotingPower.Decisive VotingPower.weight
    simp only [hrule]
    show _ * ∑ j, ain (W.house c) j (a j) n / _ < ∑ j ∈ _, ain (W.house c) j (a j) n / _
    rw [← sum_div, ← sum_div, hall, ← mul_div_assoc]
    refine div_lt_div_of_pos_right ?_ (hK n)
    rw [hacc] at h1
    refine h1.trans_le ?_
    have e1 : ∑ h ∈ F, bringsP Q W c a h n
        = ∑ j ∈ F.image Q.fam, ∑ h ∈ F.filter (fun h => Q.fam h = j), bringsP Q W c a h n :=
      (sum_fiberwise_of_maps_to (fun h hh => mem_image_of_mem _ hh) _).symm
    rw [e1]
    refine sum_le_sum fun j _ => ?_
    have e2 : ∀ h ∈ F.filter (fun h => Q.fam h = j), bringsP Q W c a h n
        = Q.part h n * ain (W.house c) j (a j) n := fun h hh => by
      unfold bringsP; rw [(mem_filter.1 hh).2]
    rw [sum_congr rfl e2, ← sum_mul]
    refine mul_le_of_le_one_left (ha j) ?_
    rw [← hQ.one j n]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hF) fun h hh _ => (kin_pos hQ h hh).le
  · obtain ⟨h, hh, rfl⟩ := mem_image.1 hj
    obtain ⟨b, x, h3, h4, η, hη, h5⟩ := h2 h hh
    obtain ⟨h6, h7⟩ := valF_le hQ b0 hpr h3
    refine ⟨b, h3.limits, h4, h6, η, hη, h5.mono fun T hT => ?_⟩
    rw [valF_own hQ b0 hv.pos] at hT
    linarith [h7 T]

end Plans

/-! ## A person on its own -/

section Alone

variable [Fintype S]

open Classical in
/-- What a person's own plan is worth, from node `n` on, to depth `T`. -/
noncomputable def valA (W : VInf S I κ J) (j : I) (n : IHist S) (x : IHist S → ℝ) (T : ℕ) : ℝ :=
  dsum T fun k => if Below (itree S) n k then W.P.β j ^ k.1 * W.pr k * crraUtility (W.σ j) (x k) else 0

/-- **A person's own plan from node `n` on**: the claims `b` it carries out of each node,
starting from the claims `s` it brings in, and what it eats from its own claims and the
part `φ` of the family's wages. -/
structure OwnPlan (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S)) (j : I) (φ s : ℝ) (n : IHist S)
    (b x : IHist S → ℝ) : Prop where
  nonneg : ∀ k, Below (itree S) n k → 0 ≤ b k
  pos : ∀ k, Below (itree S) n k → 0 < x k
  first : x n + b n = W.r c z n * s + φ * W.y c z j n
  next : ∀ m k, Below (itree S) n m → ipar k = some m →
    x k + b k = W.r c z k * b m + φ * W.y c z j k
  shut_first : W.kap n = 0 → b n ≤ (1 - W.P.δ) * s
  shut : ∀ m k, Below (itree S) n m → ipar k = some m → W.kap k = 0 → b k ≤ (1 - W.P.δ) * b m

omit [Fintype S] in
/-- A node that comes after `n` is `n` itself or follows one that does. -/
theorem below_cases {n k : IHist S} (h : Below (itree S) n k) :
    k = n ∨ ∃ m, ipar k = some m ∧ Below (itree S) n m := by
  cases h with
  | refl => exact .inl rfl
  | step h1 h2 => exact .inr ⟨_, h2, h1⟩

omit [Fintype S] in
theorem below_len {n k : IHist S} (h : Below (itree S) n k) : n.1 ≤ k.1 := by
  induction h with
  | refl => exact le_rfl
  | step _ h2 ih => have := (itree S).rank_par _ _ h2; exact ih.trans (by change _ = _ + 1 at this; change _ ≤ (itree S).rank _; rw [this]; exact Nat.le_succ _)

/-- **Alone it does as well (PROVED).** Take a person whose part `φ` of the family's claims
and labour stays the same from node `n` on. Its plan is the best for itself alone, among
all plans from its own claims and wages, by the same rules. -/
theorem alone_best (b0 : VoteBase W.toVData lbar) (hv : W.Alloc c z a) {j : I} {φ : ℝ} (hφ : 0 < φ)
    {n : IHist S} {b x : IHist S → ℝ}
    (hb : OwnPlan W c z j φ (φ * ain (W.house c) j (a j) n) n b x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, valA W j n x T ≤ valA W j n (fun k => φ * eatF W c z a j k) T + ε := by
  classical
  have hσ := b0.σ_gt_one j
  have hs : 1 - W.σ j ≠ 0 := by linarith
  -- the family's plan with the person's, blown up, after `n`
  set B : IHist S → ℝ := fun k => if Below (itree S) n k then b k / φ else a j k with hB
  have hin : ∀ k, Below (itree S) n k → k ≠ n → ∃ m, ipar k = some m ∧ Below (itree S) n m :=
    fun k hk hne => (below_cases hk).resolve_left hne
  have up : ∀ k, ¬ Below (itree S) n k → ∀ m, ipar k = some m → ¬ Below (itree S) n m :=
    fun k hk m hm h => hk (.step h hm)
  have hrt : ∀ m, ipar n = some m → ¬ Below (itree S) n m := fun m hm h => by
    have h1 := below_len h
    have h2 := (itree S).rank_par _ _ hm
    change n.1 = m.1 + 1 at h2
    omega
  have hain_out : ∀ k, (¬ Below (itree S) n k ∨ k = n) →
      ain (W.house c) j B k = ain (W.house c) j (a j) k := fun k hk => by
    show (match ipar k with | none => W.x0 j * W.P.K0 | some m => B m)
      = match ipar k with | none => W.x0 j * W.P.K0 | some m => a j m
    rcases hm : ipar k with _ | m
    · rfl
    · have h1 : ¬ Below (itree S) n m := by
        rcases hk with hk | rfl
        · exact up k hk m hm
        · exact hrt m hm
      simp only [hB, h1, if_false]
  have hain_in : ∀ k m, ipar k = some m → Below (itree S) n m →
      ain (W.house c) j B k = b m / φ := fun k m hm h => by
    show (match ipar k with | none => W.x0 j * W.P.K0 | some m => B m) = _
    rw [hm]; simp only [hB, h, if_true]
  have hBin : ∀ k, Below (itree S) n k → B k = b k / φ := fun k hk => by simp only [hB, hk, if_true]
  have hBout : ∀ k, ¬ Below (itree S) n k → B k = a j k := fun k hk => by
    simp only [hB, hk, if_false]
  have hcin : ∀ k, Below (itree S) n k → cN (W.house c) (W.r c z) (W.y c z) j B k = x k / φ :=
    fun k hk => by
      unfold cN
      rcases below_cases hk with rfl | ⟨m, hm, hbm⟩
      · rw [hain_out k (.inr rfl), hBin k hk]
        have := hb.first
        field_simp
        linear_combination this
      · rw [hain_in k m hm hbm, hBin k hk]
        have := hb.next m k hbm hm
        field_simp
        linear_combination this
  have hcout : ∀ k, ¬ Below (itree S) n k → cN (W.house c) (W.r c z) (W.y c z) j B k
      = cN (W.house c) (W.r c z) (W.y c z) j (a j) k := fun k hk => by
    unfold cN; rw [hain_out k (.inl hk), hBout k hk]
  have hL : Limits (W.house c) j B := fun k => by
    by_cases hk : Below (itree S) n k
    · rw [hBin k hk]
      refine ⟨div_nonneg (hb.nonneg k hk) hφ.le, fun h0 => ?_⟩
      show _ ≤ (1 - W.P.δ) * _
      rw [div_le_iff₀ hφ]
      rcases below_cases hk with rfl | ⟨m, hm, hbm⟩
      · rw [hain_out k (.inr rfl)]
        have := hb.shut_first h0
        linarith
      · rw [hain_in k m hm hbm]
        have := hb.shut m k hbm hm h0
        refine this.trans (le_of_eq ?_)
        field_simp
    · rw [hBout k hk, hain_out k (.inl hk)]; exact hv.limits j k
  have hpos : ∀ k, 0 < cN (W.house c) (W.r c z) (W.y c z) j B k := fun k => by
    by_cases hk : Below (itree S) n k
    · rw [hcin k hk]; exact div_pos (hb.pos k hk) hφ
    · rw [hcout k hk]; exact hv.pos j k
  have hw : 0 < φ ^ (1 - W.σ j) := Real.rpow_pos_of_pos hφ _
  filter_upwards [hv.best j B hL hpos (ε / φ ^ (1 - W.σ j)) (div_pos hε hw)] with T hT
  -- the difference of the two sums, node by node
  have key : valA W j n x T - valA W j n (fun k => φ * eatF W c z a j k) T
      = φ ^ (1 - W.σ j) * (valN (W.at c z (W.y c z)) 0 j B T
        - valN (W.at c z (W.y c z)) 0 j (a j) T) := by
    unfold valA valN
    rw [← dsum_sub, ← dsum_sub, ← dsum_cmul]
    refine dsum_congr fun k _ => ?_
    show _ = _ * (W.P.β j ^ k.1 * W.pr k * crraE (W.σ j) (cN (W.house c) (W.r c z) (W.y c z) j B k)
      - W.P.β j ^ k.1 * W.pr k * crraE (W.σ j) (cN (W.house c) (W.r c z) (W.y c z) j (a j) k))
    rw [crraE_eq (hpos k), crraE_eq (hv.pos j k)]
    by_cases hk : Below (itree S) n k
    · simp only [hk, if_true]
      rw [hcin k hk]
      have h1 := hb.pos k hk
      have h2 : 0 < eatF W c z a j k := hv.pos j k
      show _ = _ * (_ - _ * crraUtility (W.σ j) (eatF W c z a j k))
      unfold crraUtility
      rw [Real.mul_rpow hφ.le h2.le, Real.div_rpow h1.le hφ.le]
      have := hw.ne'
      field_simp
      ring
    · simp only [hk, if_false]
      rw [hcout k hk]; ring
  have h1 : φ ^ (1 - W.σ j) * (valN (W.at c z (W.y c z)) 0 j B T
      - valN (W.at c z (W.y c z)) 0 j (a j) T) ≤ ε := by
    have := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 hT) hw.le
    rwa [mul_div_cancel₀ _ hw.ne'] at this
  linarith

/-- The person's part of the family's plan is one of its own plans. -/
theorem own_plan (hv : W.Alloc c z a) {j : I} {φ : ℝ} (hφ : 0 < φ) (n : IHist S) :
    OwnPlan W c z j φ (φ * ain (W.house c) j (a j) n) n (fun k => φ * a j k)
      fun k => φ * eatF W c z a j k where
  nonneg := fun k _ => mul_nonneg hφ.le (hv.limits j k).1
  pos := fun k _ => mul_pos hφ (hv.pos j k)
  first := by unfold eatF cN; ring
  next := fun m k _ hm => by
    have e : ain (W.house c) j (a j) k = a j m := by
      show (match ipar k with | none => W.x0 j * W.P.K0 | some m => a j m) = _
      rw [hm]
    unfold eatF cN; rw [e]; ring
  shut_first := fun h0 => by
    have := mul_le_mul_of_nonneg_left ((hv.limits j n).2 h0) hφ.le
    refine this.trans (le_of_eq ?_)
    show _ * ((1 - W.P.δ) * _) = _
    ring
  shut := fun m k _ hm h0 => by
    have e : ain (W.house c) j (a j) k = a j m := by
      show (match ipar k with | none => W.x0 j * W.P.K0 | some m => a j m) = _
      rw [hm]
    have := mul_le_mul_of_nonneg_left ((hv.limits j k).2 h0) hφ.le
    rw [e] at this
    refine this.trans (le_of_eq ?_)
    show _ * ((1 - W.P.δ) * _) = _
    ring

end Alone

/-! ## The loop with births and deaths -/

/-- **People in the complete loop.** At every node the accounts of the living hold, each
family's plan catches up with every other person by person, nobody whose part stays
fixed does better alone, and no decisive group of living people gains from another
split or another investment. -/
structure FamilyLoop [Fintype S] (Q : People S I L) (W : VInf S I κ J) (c : ℝ)
    (z : Plan (IHist S)) (a : I → IHist S → ℝ) : Prop where
  accounts : ∀ n, PeopleAt Q W c z a n
  pays : ∀ j, FamPays Q W c z (W.y c z) j (a j) (eatP Q W c z a)
  best : ∀ j b x, FamPays Q W c z (W.y c z) j b x → ∀ ε > 0, ∀ᶠ T in atTop,
    valF Q W j x T ≤ valF Q W j (eatP Q W c z a) T + ε
  alone : ∀ h n, h ∈ Q.alive n → (∀ k, Below (itree S) n k → Q.part h k = Q.part h n) →
    ∀ b x, OwnPlan W c z (Q.fam h) (Q.part h n) (bringsP Q W c a h n) n b x → ∀ ε > 0,
      ∀ᶠ T in atTop, valA W (Q.fam h) n x T ≤ valA W (Q.fam h) n (eatP Q W c z a h) T + ε
  split_unbeaten : ∀ n, ∀ τ ∈ Set.Icc W.tlo W.thi,
    ¬ MovesP Q W c z a n (ySplit (W.full c) plain z a n τ)
  invest_unbeaten : ∀ n, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
    ¬ MovesP Q W c z a n (yInv (W.full c) plain z a n θ)

include hQ in
/-- **Every vote equilibrium with votes by claims holds with people in families
(PROVED).** -/
theorem family_loop [Fintype S] (b : VoteBase W.toVData lbar) (hpr : ∀ n, 0 < W.pr n)
    (hrule : ∀ x j, W.rule.weights x j = x j) (hv : W.VoteEq c z a)
    (hK : ∀ n, 0 < kN (W.full c) plain z n) : FamilyLoop Q W c z a where
  accounts := family_accounts hQ b hv.toAlloc
  pays := own_pays hQ hv.toAlloc
  best := fun j _ _ hx _ hε => family_plan hQ b hpr hv.toAlloc j hx hε
  alone := fun h n hh hfix b' x hb ε hε => by
    filter_upwards [alone_best b hv.toAlloc (hQ.pos n h hh) hb hε] with T hT
    refine hT.trans (le_of_eq ?_)
    congr 1
    unfold valA
    refine dsum_congr fun k _ => ?_
    split_ifs with hk
    · unfold eatP; rw [hfix k hk]
    · rfl
  split_unbeaten := fun n τ hτ hm =>
    hv.split_unbeaten n τ hτ (people_down hQ b hpr hv.toAlloc hrule hK hm)
  invest_unbeaten := fun n θ hθ hm =>
    hv.invest_unbeaten n θ hθ (people_down hQ b hpr hv.toAlloc hrule hK hm)

/-- **The complete loop with births, deaths and inheritance, and no last date
(PROVED).** Take the core's conditions and votes by claims. There is one equilibrium
with no last date such that for ANY people in families, born and dying at any dates and
after any shocks, all of `FamilyLoop` holds. -/
theorem births_loop {S : Type u} [Fintype S] [DecidableEq S] [Nonempty S] [Nonempty I] [DecidableEq J]
    {D : VData I κ J} {lbar u : ℝ} (b : VoteBase D lbar) (hrule : ∀ x j, D.rule.weights x j = x j)
    (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1)
    {e : S → Disturbance} {x0 : InstitutionalState} {f : LevyRule S} {P : List S → S → ℝ} {k : ℕ}
    (hu : 0 ≤ u) (hx0 : InstitutionalViability x0) (hP : ∀ h s, 0 < P h s)
    (hP1 : ∀ h, ∑ s, P h s = 1) (hlev : ∀ n : IHist S, (levyAt e x0 f (ihl n) : ℝ) * u ≤ lbar)
    (hrow : ∀ n, row (itree S) (fun n => switchAt e x0 f (ihl n)) n ≤ k) :
    ∃ (m0 M cT ch : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ), 0 < m0 ∧ 0 < cT ∧
      Complete e x0 f P D u cT z a ∧ (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
      (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧
      ∀ (L : Type) (Q : People S I L), PeopleOK Q →
        FamilyLoop Q (onTree e x0 f P D u) cT z a := by
  obtain ⟨m0, M, cT, ch, z, a, h1, h2, hc, h3, h4⟩ := complete_no_last_date (k := k) b hj hu hx0 hP
    hP1 hlev hrow
  have hok := onTree_ok (D := D) hu hP hP1 hlev hrow
  refine ⟨m0, M, cT, ch, z, a, h1, h2, hc, h3, h4, fun L Q hQ =>
    family_loop hQ (W := onTree e x0 f P D u) b hok.pr_pos hrule hc.votes fun n => ?_⟩
  unfold kN
  rcases ((onTree e x0 f P D u).full cT).tr.par n with _ | p
  · exact b.reg.K0_pos
  · exact h1.trans_le (h3 p).1

/-! ## Witness -/

section Witness

open CompleteLoopTreeRangeWitness CompleteLoopVoteTreeWitness

/-- One birth in each family at every date. Everybody lives `m` dates. Person `(j, t)` is
born into family `j` at date `t`. The living members have like parts. -/
noncomputable def yearly (S I : Type*) [Fintype I] [DecidableEq I] (m : ℕ) : People S I (I × ℕ) where
  fam := fun h => h.1
  alive := fun n => univ ×ˢ (range (n.1 + 1)).filter fun t => n.1 < t + m
  part := fun h n => if h.2 ≤ n.1 ∧ n.1 < h.2 + m then
    1 / (((range (n.1 + 1)).filter fun t => n.1 < t + m).card : ℝ) else 0

theorem yearly_ok {S I : Type*} [Fintype I] [DecidableEq I] {m : ℕ} (hm : 0 < m) :
    PeopleOK (yearly S I m) := by
  have hne : ∀ n : IHist S, 0 < ((range (n.1 + 1)).filter fun t => n.1 < t + m).card := fun n =>
    card_pos.2 ⟨n.1, mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_self _), by omega⟩⟩
  have hin : ∀ (n : IHist S) (h : I × ℕ), h ∈ (yearly S I m).alive n ↔ h.2 ≤ n.1 ∧ n.1 < h.2 + m :=
    fun n h => by
      show h ∈ univ ×ˢ _ ↔ _
      rw [mem_product, mem_filter, mem_range]
      simp only [mem_univ, true_and]; omega
  refine ⟨fun n h hh => ?_, fun n h hh => ?_, fun j n => ?_⟩
  · show 0 < ite _ _ _
    rw [if_pos ((hin n h).1 hh)]
    exact one_div_pos.2 (by exact_mod_cast hne n)
  · show ite _ _ _ = _
    exact if_neg fun h1 => hh ((hin n h).2 h1)
  · have e : (yearly S I m).kin j n
        = ({j} : Finset I) ×ˢ (range (n.1 + 1)).filter fun t => n.1 < t + m := by
      ext h
      show h ∈ (univ ×ˢ _).filter _ ↔ _
      rw [mem_filter, mem_product, mem_product, mem_singleton]
      simp only [mem_univ, true_and]
      exact and_comm
    rw [e]
    have e2 : ∀ h ∈ ({j} : Finset I) ×ˢ (range (n.1 + 1)).filter (fun t => n.1 < t + m),
        (yearly S I m).part h n = 1 / (((range (n.1 + 1)).filter fun t => n.1 < t + m).card : ℝ) :=
      fun h hh => by
        rw [mem_product, mem_filter, mem_range] at hh
        exact if_pos ⟨by omega, hh.2.2⟩
    rw [sum_congr rfl e2, sum_const, card_product, card_singleton, one_mul, nsmul_eq_mul]
    have : (((range (n.1 + 1)).filter fun t => n.1 < t + m).card : ℝ) ≠ 0 := by
      exact_mod_cast (hne n).ne'
    field_simp

/-- **Witness (PROVED).** Yearly numbers. In each of two families one person is born every
year and lives 80 years. So nobody who lives at the start is alive after 80 years, and
people are born for ever. A cut comes with chance `1/4` after every history, and the first one
closes financing. -/
theorem births_witness : ∃ (m0 M cT ch : ℝ) (z : Plan (IHist Bool)) (a : Fin 2 → IHist Bool → ℝ),
    0 < m0 ∧ 0 < cT ∧
    Complete shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP
      yearD (1 / 10000) cT z a ∧
    (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧
    FamilyLoop (yearly Bool (Fin 2) 80) (onTree shock canonicalInstitutionalState
      (tightRule canonicalInstitutionalState) cutP yearD (1 / 10000)) cT z a ∧
    (∀ n k : IHist Bool, n.1 + 80 ≤ k.1 →
      Disjoint ((yearly Bool (Fin 2) 80).alive n) ((yearly Bool (Fin 2) 80).alive k)) ∧
    ¬ FinancingOpen (stateAt shock canonicalInstitutionalState
      (tightRule canonicalInstitutionalState) [true]) := by
  have hv := canonical_institutional_viability
  have hP : ∀ (h : List Bool) (s : Bool), 0 < cutP h s := fun _ s => by cases s <;> norm_num [cutP]
  obtain ⟨m0, M, cT, ch, z, a, h1, h2, h3, h4, h5, h⟩ := births_loop (S := Bool) (e := shock)
    (x0 := canonicalInstitutionalState) (P := cutP) (u := 1 / 10000)
    (f := tightRule canonicalInstitutionalState) (k := 1) yearD_base (fun _ _ => rfl)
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
  refine ⟨m0, M, cT, ch, z, a, h1, h2, h3, h4, h5, h _ _ (yearly_ok (by norm_num)),
    fun n k hnk => disjoint_left.2 fun p hp hk => ?_, first_cut_inf⟩
  have e1 := (mem_filter.1 (mem_product.1 hp).2).1
  have e2 := (mem_filter.1 (mem_product.1 hk).2).2
  rw [mem_range] at e1
  omega

end Witness

/-! ## NEGATIVE -/

/-- **NEGATIVE: a family that leaves claims and nobody to hold them (PROVED).** Let the
parts add up to one in every family but `j`, and let nobody of family `j` live at node
`n`, after a node where the family carried claims out. Then the claims of the living are
less than capital: a part of capital has no owner. So a living heir is needed. -/
theorem no_heir_NEGATIVE (hv : W.Alloc c z a) {n m : IHist S} (hm : ipar n = some m) {j : I}
    (h1 : ∀ i, i ≠ j → ∑ h ∈ Q.kin i n, Q.part h n = 1) (h0 : Q.kin j n = ∅) (ha : 0 < a j m) :
    ∑ h ∈ Q.alive n, bringsP Q W c a h n < kN (W.full c) plain z n := by
  have e : ∀ i, ∀ h ∈ Q.kin i n, bringsP Q W c a h n = Q.part h n * a i m := fun i h hh => by
    unfold bringsP
    rw [(mem_filter.1 hh).2]
    congr 1
    show (match ipar n with | none => W.x0 i * W.P.K0 | some m => a i m) = _
    rw [hm]
  have hk : kN (W.full c) plain z n = ∑ i, a i m := by
    show (match ipar n with | none => W.P.K0 | some m => z m 0) = _
    rw [hm]; exact hv.clear m
  rw [hk, kin_sum]
  refine sum_lt_sum (fun i _ => ?_) ⟨j, mem_univ j, ?_⟩
  · rw [sum_congr rfl (e i), ← sum_mul]
    by_cases hi : i = j
    · subst hi; rw [h0, sum_empty, zero_mul]; exact ha.le
    · rw [h1 i hi, one_mul]
  · rw [h0, sum_empty]; exact ha

end CoreFamilies

#print axioms CoreFamilies.family_utility
#print axioms CoreFamilies.family_accounts
#print axioms CoreFamilies.family_plan
#print axioms CoreFamilies.alone_best
#print axioms CoreFamilies.own_plan
#print axioms CoreFamilies.people_down
#print axioms CoreFamilies.family_loop
#print axioms CoreFamilies.births_loop
#print axioms CoreFamilies.yearly_ok
#print axioms CoreFamilies.births_witness
#print axioms CoreFamilies.no_heir_NEGATIVE
