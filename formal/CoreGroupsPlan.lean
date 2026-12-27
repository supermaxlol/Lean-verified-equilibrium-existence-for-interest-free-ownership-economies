/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreForgetsStart
import CompleteLoopLongShareWorkers

/-!
# Groups that plan together

In the core every household plans alone. A ballot asks each member of a coalition about its own plan (`VInf.Gains`), and a group can
leave with its claims (`CompleteLoopGroupExit.group_exit`). Can people do better if they plan together, and pass goods and claims among
themselves after every shock?

People are alike in proportion here (any sizes, one patience, one curvature), with real risk, no last date, and financing that may shut
at most `k` times in a row, unless a line below says otherwise.

## PROVED

- `group_no_gain`, `group_not_all_ahead`: take any group, at the market's returns, wages and price of old claims. It pools what its members
  have and shares what it eats as it likes. Loans, gifts and insurance inside the group are all allowed: a member may owe the others, and
  only the group as a whole may not fall below zero claims. No such plan puts every member ahead for good. In numbers: the members' values,
  a member of size `ℓ` weighed by `ℓ ^ σ`, add up to no more than in the core, up to any `ε` from some date on. `own_plan`: the
  core's own plans are among these plans.
- `all_no_gain`, `all_not_ahead`: now everybody together. They count what their saving does to output, to the levy and to pay. Compute is
  plentiful. If the levy's split is **`α / (α + ω)`**, capital's share over the shares of capital and labour, no joint plan puts everybody
  ahead. At that split claims and wages bear the same part of their income. It covers every way to share, whatever split goes with it, since a split only
  moves goods between people.
- `split_ballot_flat`: the ballot does not find that split. People alike in proportion have the same income under any split put to them.
- `groups_witness` (non-vacuity): yearly numbers. The tight levy with real cuts, where a cut shuts financing, and the split `33/95`.

## NEGATIVE

- `all_gain_NEGATIVE`: at any other split everybody together does gain. If claims bear less than their part at the next nodes, all save too
  much, and everybody is ahead if all save a little less at one node. If claims bear more, all save too little. The witness has it for every split
  from zero to one but `33/95`, and from every node. So the rule on the split is what matters here, and voting does not supply it.
- `less_compute_NEGATIVE`: that is about saving only. The levy is taken from output before compute is paid, so firms use a little more compute than
  leaves most to eat, at any split. A plan that also told firms how much compute to use would do better.
- `unlike_gain_NEGATIVE`: people alike in proportion are needed for the first result. A certain future, and two people of one curvature and unlike patience.
  After every date there is a later one at which the less patient one holds no claims, and both are ahead for good if the other passes goods to it there
  and gets more back at the next date. Together they eat what they eat in the core.
  That is a loan between the two. So where people differ in patience, something is lost when nobody may owe. Small
  loans in claims exist in every economy of the core (`CompleteLoopBorrowForever.small_limit_loop`). How much of the loss they take up: **OPEN**.

## Limits

- The levy's size is given and what it pays for is used up. Nothing here says whether a levy is worth its cost.
- In `all_no_gain` the joint plan keeps compute plentiful, firms choose compute for their own profit, and people work as they do in the core.
- `Tangent` and `Adds` are shown for the technology with fixed labour (`tangent_fixedL`, `adds_fixedL`). With chosen hours they are not shown here.
- `all_gain_NEGATIVE` is about a node where financing is open, and open at the next nodes. With closures around it: **OPEN**.
- A group that also plans its votes over many dates against the others, or that holds goods back to move prices against them: **OPEN**.
- What people who differ can gain together under real risk, and a rule that gives it to them: **OPEN**.
-/

namespace CoreGroupsPlan

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopRationed
  CompleteLoopTree CompleteLoopTreeInf CompleteLoopNodeRange CompleteLoopVoteTreeHouse
  CompleteLoopVoteTree CompleteLoopVoteTreeRange CompleteLoopVoteNode CompleteLoopVoteTreeCut
  CompleteLoopVoteMarket CompleteLoopOneOutcome CompleteLoopOutcomes CrraGeneralSigma CorePriceWhenShut
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par dat dat_succ dat_mono dat_add dsum_eq)
open CorePartPrices (eatN worthP)
open CompleteLoopLongShare (at' at_eq euler_line euler_ge chance_one)
open CoreForgetsStart (kN_ich ret_eq eat_eq eat_pos euler_all)

universe u

/-! ## Two tools -/

/-- A change in what two people of unlike size eat, in one proportion, is worth the same to both up to a factor. -/
theorem crra_scale {σ ℓ x y : ℝ} (hℓ : 0 < ℓ) (hx : 0 < x) (hy : 0 < y) :
    crraUtility σ (ℓ * x) - crraUtility σ (ℓ * y) = ℓ ^ (1 - σ) * (crraUtility σ x - crraUtility σ y) := by
  unfold crraUtility
  rw [Real.mul_rpow hℓ.le hx.le, Real.mul_rpow hℓ.le hy.le]
  ring

/-- The weight that makes a unit of the good worth the same in everybody's hands. -/
theorem weight_scale {σ ℓ : ℝ} (hℓ : 0 < ℓ) : ℓ ^ σ * ℓ ^ (1 - σ) = ℓ := by
  rw [← Real.rpow_add hℓ, add_sub_cancel, Real.rpow_one]

section Tools

variable {S : Type u} [Fintype S]

omit [Fintype S] in
theorem ich_inj {n : IHist S} {s s' : S} (h : ich n s = ich n s') : s = s' := by
  have h1 := eq_of_heq (Sigma.mk.inj h).2
  have h2 := congrFun h1 (Fin.last n.1)
  simpa only [Fin.snoc_last] using h2

omit [Fintype S] in
theorem ich_ne (n : IHist S) (s : S) : ich n s ≠ n := fun h => by
  have := congrArg Sigma.fst h
  exact absurd this (Nat.succ_ne_self n.1)

/-- A sum over the tree of something that lives at one node and its next nodes. -/
theorem dsum_spot {n0 : IHist S} {f : IHist S → ℝ} (hf : ∀ n, n ≠ n0 → (∀ s, n ≠ ich n0 s) → f n = 0) {T : ℕ}
    (hT : n0.1 + 1 < T) : dsum T f = f n0 + ∑ s, f (ich n0 s) := by
  classical
  have e : f = fun n => (if n = n0 then f n0 else 0) + ∑ s, if n = ich n0 s then f (ich n0 s) else 0 := by
    funext n
    by_cases h1 : n = n0
    · subst h1
      rw [ite_eq_left rfl, sum_eq_zero fun s _ => ite_eq_right (ich_ne n s).symm, add_zero]
    · rw [ite_eq_right h1, zero_add]
      by_cases h2 : ∃ s, n = ich n0 s
      · obtain ⟨s, rfl⟩ := h2
        rw [sum_eq_single s (fun s' _ hs => ite_eq_right fun h => hs (ich_inj h).symm)
          (fun h => absurd (mem_univ s) h), ite_eq_left rfl]
      · push Not at h2
        rw [hf n h1 h2, sum_eq_zero fun s _ => ite_eq_right (h2 s)]
  have h0 := dsum_at (N := T) (n := n0) (by omega) (fun n => if n = n0 then f n0 else 0) fun k hk => ite_eq_right hk
  have hs := fun s => dsum_at (N := T) (n := ich n0 s) hT (fun n => if n = ich n0 s then f (ich n0 s) else 0)
    fun k hk => ite_eq_right hk
  simp only [ite_true] at h0 hs
  have e2 : dsum T f = dsum T (fun n => if n = n0 then f n0 else 0)
      + ∑ s, dsum T fun n => if n = ich n0 s then f (ich n0 s) else 0 := by
    conv_lhs => rw [e]
    unfold dsum
    simp only [sum_add_distrib]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_comm]
  rw [e2, h0]
  congr 1
  exact sum_congr rfl fun s _ => hs s

end Tools

section Groups

variable {S : Type u} [Fintype S] {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
variable {W : VInf S I κ J} {lbar c m0 M cT : ℝ} {k : ℕ} {z : Plan (IHist S)} {a : I → IHist S → ℝ}

/-! ## A group at the market's numbers -/

/-- What a group's plan is worth to depth `T`: its members' values, a member of size `ℓ` weighed by `ℓ ^ σ`. At the core's
plan a unit of the good then counts the same in every member's hands. -/
noncomputable def worthG (W : VInf S I κ J) (G : Finset I) (e : I → IHist S → ℝ) (T : ℕ) : ℝ :=
  ∑ j ∈ G, W.ℓ j ^ W.σ j * worthP W j (e j) T

/-- **A plan of a group at the market's numbers.** Member `j` has an account with claims `p j` and turns `o j` of them into goods. It
eats `e j`. An account may go below zero, so a member may owe the others. Only the group as a whole may not: together its claims are never
below zero, where financing is shut it turns no goods into claims, and it eats no more than its accounts bring in. `q` is the
price at which it may trade old claims with others. -/
structure GroupPlan (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S)) (q : IHist S → ℝ) (G : Finset I)
    (p o e : I → IHist S → ℝ) : Prop where
  held : ∀ n, 0 ≤ ∑ j ∈ G, p j n
  shut : ∀ n, W.kap n = 0 → 0 ≤ ∑ j ∈ G, o j n
  eats : ∀ j ∈ G, ∀ n, 0 < e j n
  pays : ∀ n, ∑ j ∈ G, e j n ≤ ∑ j ∈ G, eatO W c z q j (p j) (o j) n

/-- Nothing in the core is lost: each member's own plan is a plan of the group. -/
theorem own_plan (h : W.VoteEq c z a) (q : IHist S → ℝ) (G : Finset I) :
    GroupPlan W c z q G a (fun j n => (1 - W.P.δ) * ain (W.house c) j (a j) n - a j n) (eatN W c z a) where
  held n := sum_nonneg fun j _ => (h.limits j n).1
  shut n hn := sum_nonneg fun j _ => sub_nonneg.2 ((h.limits j n).2 hn)
  eats j _ n := h.pos j n
  pays n := le_of_eq (sum_congr rfl fun j _ => (own_eats q j n).symm)

variable [W.Plain]

omit [Fintype S] in
/-- The accounts of a group in proportion are one account, scaled. -/
theorem one_account (hA : InProportion W.toVData) {G : Finset I} {i : I} (hL : 0 < ∑ j ∈ G, W.ℓ j)
    (q : IHist S → ℝ) (p o : I → IHist S → ℝ) (n : IHist S) :
    eatO W c z q i (fun m => W.ℓ i / (∑ j ∈ G, W.ℓ j) * ∑ j ∈ G, p j m)
        (fun m => W.ℓ i / (∑ j ∈ G, W.ℓ j) * ∑ j ∈ G, o j m) n
      = W.ℓ i / (∑ j ∈ G, W.ℓ j) * ∑ j ∈ G, eatO W c z q j (p j) (o j) n := by
  set L := ∑ j ∈ G, W.ℓ j with hLd
  have e1 : ain (W.house c) i (fun m => W.ℓ i / L * ∑ j ∈ G, p j m) n
      = W.ℓ i / L * ∑ j ∈ G, ain (W.house c) j (p j) n := by
    rcases h0 : ipar n with _ | m
    · rw [CoreReads.ain_root h0, sum_congr rfl fun j _ => CoreReads.ain_root (W := W) (c := c) h0 j (p j)]
      simp only [hA.own]
      rw [← sum_mul, ← hLd]; field_simp
    · rw [CoreReads.ain_next h0, sum_congr rfl fun j _ => CoreReads.ain_next (W := W) (c := c) h0 j (p j)]
  have e2 : W.y c z i n = W.ℓ i / L * ∑ j ∈ G, W.y c z j n := by
    simp only [VInf.Plain.y]
    rw [← sum_mul, ← hLd]; field_simp
  unfold eatO
  rw [e1, e2]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  ring

variable [Nonempty S]

/-- **No group gains at the market's numbers (PROVED).** People alike in proportion, real risk, at most `k` closures in a row. Take any
group and any plan of it: goods and claims passed among the members after every shock, debts inside the group, trade in
old claims with others at their price. From some date on, what the plan is worth to the group is at most what the core's plan
is worth to it, up to any `ε`. -/
theorem group_no_gain (h : Setting W lbar k c z a m0 M cT) {G : Finset I} (hG : G.Nonempty) (i0 : I)
    {p o e : I → IHist S → ℝ} (hp : GroupPlan W c z (claimPrice W c z a k i0) G p o e) :
    ∀ ε > 0, ∀ᶠ T in atTop, worthG W G e T ≤ worthG W G (eatN W c z a) T + ε := by
  obtain ⟨i, hi⟩ := hG
  have : Nonempty I := ⟨i⟩
  set q := claimPrice W c z a k i0 with hq
  have hℓ := h.ℓ_pos
  set L := ∑ j ∈ G, W.ℓ j with hLd
  have hL : 0 < L := sum_pos (fun j _ => hℓ j) ⟨i, hi⟩
  set X : IHist S → ℝ := fun n => (∑ j ∈ G, eatO W c z q j (p j) (o j) n) / L with hX
  have hX0 : ∀ n, 0 < X n := fun n =>
    div_pos ((sum_pos (fun j hj => hp.eats j hj n) ⟨i, hi⟩).trans_le (hp.pays n)) hL
  have hE := eat_pos h
  have eX : eatO W c z q i (fun m => W.ℓ i / L * ∑ j ∈ G, p j m) (fun m => W.ℓ i / L * ∑ j ∈ G, o j m)
      = fun n => W.ℓ i * X n := funext fun n => by
    rw [one_account h.alike hL q p o n]; simp only [hX]; ring
  have hk := market h i0 i (p := fun m => W.ℓ i / L * ∑ j ∈ G, p j m) (o := fun m => W.ℓ i / L * ∑ j ∈ G, o j m)
    (fun n => mul_nonneg (div_pos (hℓ i) hL).le (hp.held n))
    (fun n hn => mul_nonneg (div_pos (hℓ i) hL).le (hp.shut n hn))
    (fun n => by rw [← hq, eX]; exact mul_pos (hℓ i) (hX0 n))
  rw [← hq, eX, show eatN W c z a i = fun n => W.ℓ i * allEat W c z n from funext (h.eats i)] at hk
  set σ := W.σ i with hσd
  have hσ := h.base.σ_gt_one i
  have hℓs := Real.rpow_pos_of_pos (hℓ i) (1 - σ)
  -- the value of a scaled change
  have hdif : ∀ (j : I) (x y : IHist S → ℝ), (∀ n, 0 < x n) → (∀ n, 0 < y n) → ∀ T,
      worthP W j (fun n => W.ℓ j * x n) T - worthP W j (fun n => W.ℓ j * y n) T
        = W.ℓ j ^ (1 - W.σ j) * (worthP W j x T - worthP W j y T) := fun j x y hx hy T => by
    unfold worthP dsum
    rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    have := crra_scale (σ := W.σ j) (hℓ j) (hx ⟨t, v⟩) (hy ⟨t, v⟩)
    linear_combination (W.P.β j ^ t * W.pr ⟨t, v⟩) * this
  have hsame : ∀ (j : I) (x : IHist S → ℝ), worthP W j x = worthP W i x := fun j x => by
    unfold worthP; rw [h.alike.β j i, h.alike.σ j i]
  -- sharing in proportion is best for a given total
  have hshare : ∀ T, worthG W G e T ≤ worthG W G (fun j n => W.ℓ j * X n) T := fun T => by
    have hflat : ∀ e : I → IHist S → ℝ, worthG W G e T = dsum T fun n => W.P.β i ^ n.1 * W.pr n *
        ∑ j ∈ G, W.ℓ j ^ σ * crraUtility σ (e j n) := fun e => by
      unfold worthG dsum
      have e1 : ∀ j ∈ G, W.ℓ j ^ W.σ j * worthP W j (e j) T = ∑ t ∈ range T, ∑ v : Fin t → S,
          W.P.β i ^ t * W.pr ⟨t, v⟩ * (W.ℓ j ^ σ * crraUtility σ (e j ⟨t, v⟩)) := fun j _ => by
        rw [hsame j, h.alike.σ j i]
        unfold worthP dsum
        rw [mul_sum]
        refine sum_congr rfl fun t _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun v _ => by ring
      rw [sum_congr rfl e1, sum_comm]
      refine sum_congr rfl fun t _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun v _ => (mul_sum _ _ _).symm
    rw [hflat, hflat]
    unfold dsum
    refine sum_le_sum fun t _ => sum_le_sum fun v _ => ?_
    set n : IHist S := ⟨t, v⟩
    refine mul_le_mul_of_nonneg_left ?_ (mul_pos (pow_pos (h.base.reg.β_pos i) _) (h.ok.pr_pos n)).le
    have h1 : ∀ j ∈ G, W.ℓ j ^ σ * crraUtility σ (e j n) ≤ W.ℓ j ^ σ * crraUtility σ (W.ℓ j * X n)
        + X n ^ (-σ) * (e j n - W.ℓ j * X n) := fun j hj => by
      have h2 := (crra_supergradient_general (one_pos.trans hσ) hσ.ne' (mul_pos (hℓ j) (hX0 n))).2 _ (hp.eats j hj n)
      have h3 := mul_le_mul_of_nonneg_left h2 (Real.rpow_pos_of_pos (hℓ j) σ).le
      have h4 : W.ℓ j ^ σ * (W.ℓ j * X n) ^ (-σ) = X n ^ (-σ) := by
        rw [Real.mul_rpow (hℓ j).le (hX0 n).le, ← mul_assoc, ← Real.rpow_add (hℓ j), add_neg_cancel,
          Real.rpow_zero, one_mul]
      rw [mul_add, ← mul_assoc, h4] at h3
      exact h3
    refine (sum_le_sum h1).trans ?_
    rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, ← sum_mul, ← hLd]
    have h5 : L * X n = ∑ j ∈ G, eatO W c z q j (p j) (o j) n := by simp only [hX]; field_simp
    rw [h5]
    have := mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos (hX0 n) (-σ)).le (sub_nonpos.2 (hp.pays n))
    linarith
  have hsum : ∀ T, worthG W G (fun j n => W.ℓ j * X n) T - worthG W G (eatN W c z a) T
      = L * (worthP W i X T - worthP W i (allEat W c z) T) := fun T => by
    unfold worthG
    rw [← sum_sub_distrib, hLd, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [show eatN W c z a j = fun n => W.ℓ j * allEat W c z n from funext (h.eats j), ← mul_sub,
      hdif j X _ hX0 hE, ← mul_assoc, weight_scale (hℓ j), hsame j, hsame j]
  intro ε hε
  filter_upwards [hk (W.ℓ i ^ (1 - σ) * (ε / L)) (mul_pos hℓs (div_pos hε hL))] with T hT
  have h1 := hdif i X _ hX0 hE T
  have h2 : W.ℓ i ^ (1 - σ) * (worthP W i X T - worthP W i (allEat W c z) T) ≤ W.ℓ i ^ (1 - σ) * (ε / L) := by
    rw [← h1]; linarith
  have h3 := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left h2 hℓs) hL.le
  rw [mul_div_cancel₀ _ hL.ne', ← hsum T] at h3
  linarith [hshare T]

omit [W.Plain] [Nonempty S] in
/-- A plan that is worth no more to the group leaves some member not ahead. -/
theorem not_all_ahead {G : Finset I} (hG : G.Nonempty) (hℓ : ∀ j, 0 < W.ℓ j) {e e0 : I → IHist S → ℝ}
    (h : ∀ ε > 0, ∀ᶠ T in atTop, worthG W G e T ≤ worthG W G e0 T + ε) :
    ¬ ∀ j ∈ G, ∃ η > 0, ∀ᶠ T in atTop, worthP W j (e0 j) T + η ≤ worthP W j (e j) T := by
  intro hall
  choose! η hη0 hη using hall
  have hs : 0 < ∑ j ∈ G, W.ℓ j ^ W.σ j * η j :=
    sum_pos (fun j hj => mul_pos (Real.rpow_pos_of_pos (hℓ j) _) (hη0 j hj)) hG
  obtain ⟨T, h1, h2⟩ := ((h _ (half_pos hs)).and ((Filter.eventually_all_finset G).2 hη)).exists
  have h3 : worthG W G e0 T + ∑ j ∈ G, W.ℓ j ^ W.σ j * η j ≤ worthG W G e T := by
    unfold worthG
    rw [← sum_add_distrib]
    refine sum_le_sum fun j hj => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (h2 j hj) (Real.rpow_pos_of_pos (hℓ j) _).le
  linarith

/-- **So no plan of a group puts every member ahead for good (PROVED).** -/
theorem group_not_all_ahead (h : Setting W lbar k c z a m0 M cT) {G : Finset I} (hG : G.Nonempty) (i0 : I)
    {p o e : I → IHist S → ℝ} (hp : GroupPlan W c z (claimPrice W c z a k i0) G p o e) :
    ¬ ∀ j ∈ G, ∃ η > 0, ∀ᶠ T in atTop, worthP W j (eatN W c z a j) T + η ≤ worthP W j (e j) T :=
  not_all_ahead hG h.ℓ_pos (group_no_gain h hG i0 hp)

/-! ## Everybody together -/

omit [Fintype S] [W.Plain] [Nonempty S] in
/-- Capital at a node when `P` is what everybody together carries out of each node. -/
noncomputable def capIn (W : VInf S I κ J) (P : IHist S → ℝ) (n : IHist S) : ℝ :=
  match ipar n with
  | none => W.P.K0
  | some m => P m

/-- What is left to eat at a node with capital `K`, when `K'` is carried out: output less the levy and the cost of compute, and what
wear leaves of capital. Compute is `cap`, as in the core, and people work as they do at the going wage. -/
noncomputable def leaves (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S)) (n : IHist S) (K K' : ℝ) : ℝ :=
  (W.prod.α + W.prod.ω - W.lam n) * W.prod.Y (cap (W.full c) z n) K + (1 - W.P.δ) * K - K'

/-- The one split of the levy under which claims and wages bear the same part of their income. -/
noncomputable def evenSplit (W : VInf S I κ J) : ℝ := W.prod.α / (W.prod.α + W.prod.ω)

/-- **A plan of everybody together.** They choose capital after every shock, and who eats what. They count what capital makes, and not
given prices. Compute stays plentiful, and where financing is shut they carry on no more than wear leaves. -/
structure JointPlan (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S)) (P : IHist S → ℝ) (e : I → IHist S → ℝ) : Prop where
  pos : ∀ n, 0 < P n
  plenty : ∀ n, W.prod.D (capIn W P n) ≤ cap (W.full c) z n
  shut : ∀ n, W.kap n = 0 → P n ≤ (1 - W.P.δ) * capIn W P n
  eats : ∀ j n, 0 < e j n
  pays : ∀ n, ∑ j, e j n ≤ leaves W c z n (capIn W P n) (P n)

omit [Fintype S] [W.Plain] [Nonempty S] in
theorem capIn_own (n : IHist S) : capIn W (fun m => z m 0) n = kN (W.full c) plain z n := by
  unfold capIn kN
  rcases h0 : ipar n with _ | m
  · rw [show (W.full c).tr.par n = none from h0]; rfl
  · rw [show (W.full c).tr.par n = some m from h0]; rfl

omit [Fintype S] [W.Plain] [Nonempty S] in
theorem capIn_ich (P : IHist S → ℝ) (n : IHist S) (s : S) : capIn W P (ich n s) = P n := by
  unfold capIn; rw [ipar_ich]

omit [W.Plain] [Nonempty S] in
/-- With plenty of compute there is no rent, and none is invested. -/
theorem no_rent (h : Setting W lbar k c z a m0 M cT) (hp : Plenty W c z) (n : IHist S) :
    rnN (W.full c) plain z n - iN (W.full c) plain z n = 0 := by
  have hl := h.links n
  have h1 : rnN (W.full c) plain z n = 0 :=
    le_antisymm (not_lt.1 fun h' => absurd (hl.compute.2.1 h') (not_lt.2 (hp n))) hl.compute.1
  have h2 := hl.capacity.1
  have h3 := hl.capacity.2.1
  rw [topUpN_zero _ _ _ h.rent_only, add_zero] at h3
  linarith

omit [W.Plain] [Nonempty S] in
/-- What is eaten in the core is what its capital leaves. -/
theorem eat_leaves (h : Setting W lbar k c z a m0 M cT) (hp : Plenty W c z) (n : IHist S) :
    allEat W c z n = leaves W c z n (kN (W.full c) plain z n) (z n 0) := by
  rw [eat_eq h n, no_rent h hp n, add_zero]; rfl

/-- **Everybody together gains nothing either, at the even split (PROVED).** Compute is plentiful, and wherever there is a levy its split
is `α / (α + ω)`: claims and wages bear the same part of their income. Then no plan of everybody together is worth more to them than
the core's, up to any `ε` from some date on. They count what their saving does to output, the levy and pay. The levy itself is
given, and it is used up: nothing here says that it is worth its cost. -/
theorem all_no_gain (h : Setting W lbar k c z a m0 M cT) [Nonempty I] (hT : Tangent W.prod) (hp : Plenty W c z)
    (hτ : ∀ n, W.lam n = 0 ∨ z n 2 = evenSplit W) {P : IHist S → ℝ} {e : I → IHist S → ℝ} (hP : JointPlan W c z P e) :
    ∀ ε > 0, ∀ᶠ T in atTop, worthG W univ e T ≤ worthG W univ (eatN W c z a) T + ε := by
  obtain ⟨i0⟩ := id ‹Nonempty I›
  have hsum : ∑ j, W.ℓ j = 1 := h.base.ℓ_sum
  have hs : 0 < W.prod.α + W.prod.ω := by linarith [h.base.mreg.α_pos, h.base.mreg.ω_pos]
  have hcp : ∀ n, 0 < capIn W P n := fun n => by
    unfold capIn; rcases ipar n with _ | m
    · exact h.base.reg.K0_pos
    · exact hP.pos m
  have hain : ∀ j n, ain (W.house c) j (fun m => W.ℓ j * P m) n = W.ℓ j * capIn W P n := fun j n => by
    unfold capIn
    rcases h0 : ipar n with _ | m
    · rw [CoreReads.ain_root h0, h.alike.own j]
    · rw [CoreReads.ain_next h0]
  refine group_no_gain h univ_nonempty i0 (p := fun j m => W.ℓ j * P m)
    (o := fun j n => (1 - W.P.δ) * (W.ℓ j * capIn W P n) - W.ℓ j * P n) ⟨fun n => ?_, fun n hn => ?_, fun j _ => hP.eats j,
      fun n => (hP.pays n).trans ?_⟩
  · rw [← sum_mul, hsum, one_mul]; exact (hP.pos n).le
  · rw [sum_sub_distrib, ← mul_sum, ← sum_mul, ← sum_mul, hsum, one_mul, one_mul]
    exact sub_nonneg.2 (hP.shut n hn)
  · have e1 : ∀ j, eatO W c z (claimPrice W c z a k i0) j (fun m => W.ℓ j * P m)
        (fun n => (1 - W.P.δ) * (W.ℓ j * capIn W P n) - W.ℓ j * P n) n
        = W.ℓ j * (W.r c z n * capIn W P n + wgN (W.full c) plain z n - P n) := fun j => by
      unfold eatO; rw [hain, VInf.Plain.y]; ring
    rw [sum_congr rfl fun j _ => e1 j, ← sum_mul, hsum, one_mul]
    have hK := (h.links n).owned.1
    have hY : 0 < yN (W.full c) plain z n := h.base.mreg.Y_pos (h.links n).room hK
    have ht := hT (cap (W.full c) z n) _ _ hK (hcp n) (hp n) (hP.plenty n)
    have eY : W.prod.Y (cap (W.full c) z n) (kN (W.full c) plain z n) = yN (W.full c) plain z n := rfl
    rw [eY] at ht
    have hr := ret_eq h n
    rw [no_rent h hp n, add_zero] at hr
    have e3 : wgN (W.full c) plain z n = (W.prod.ω - (1 - z n 2) * W.lam n) * yN (W.full c) plain z n := rfl
    have hlev : 0 ≤ (W.prod.α + W.prod.ω - W.lam n) / (W.prod.α + W.prod.ω) :=
      div_nonneg (pos_of_mul_pos_left (h.eat_range n).2.2.2 hY.le).le hs.le
    have h1 := mul_le_mul_of_nonneg_left ht hlev
    have e4 : z n 2 * W.lam n = W.prod.α / (W.prod.α + W.prod.ω) * W.lam n := by
      rcases hτ n with h0 | h0
      · rw [h0, mul_zero, mul_zero]
      · rw [h0]; rfl
    unfold leaves
    rw [hr, e3, show (1 - z n 2) * W.lam n = W.lam n - z n 2 * W.lam n by ring, e4]
    have e5 : (W.prod.α + W.prod.ω - W.lam n) / (W.prod.α + W.prod.ω)
        * ((W.prod.α + W.prod.ω) * W.prod.Y (cap (W.full c) z n) (capIn W P n))
        = (W.prod.α + W.prod.ω - W.lam n) * W.prod.Y (cap (W.full c) z n) (capIn W P n) := by field_simp
    have e6 : (W.prod.α + W.prod.ω - W.lam n) / (W.prod.α + W.prod.ω)
        * (W.prod.α * yN (W.full c) plain z n / kN (W.full c) plain z n * capIn W P n
          + W.prod.ω * yN (W.full c) plain z n)
        = (W.prod.α - W.prod.α / (W.prod.α + W.prod.ω) * W.lam n) * yN (W.full c) plain z n
            / kN (W.full c) plain z n * capIn W P n
          + (W.prod.ω - (W.lam n - W.prod.α / (W.prod.α + W.prod.ω) * W.lam n)) * yN (W.full c) plain z n := by
      field_simp; ring
    rw [e5, e6] at h1
    linarith

/-- **So no joint plan puts everybody ahead for good, at the even split (PROVED).** -/
theorem all_not_ahead (h : Setting W lbar k c z a m0 M cT) [Nonempty I] (hT : Tangent W.prod) (hp : Plenty W c z)
    (hτ : ∀ n, W.lam n = 0 ∨ z n 2 = evenSplit W) {P : IHist S → ℝ} {e : I → IHist S → ℝ} (hP : JointPlan W c z P e) :
    ¬ ∀ j, ∃ η > 0, ∀ᶠ T in atTop, worthP W j (eatN W c z a j) T + η ≤ worthP W j (e j) T := fun h' =>
  not_all_ahead univ_nonempty h.ℓ_pos (all_no_gain h hT hp hτ hP) fun j _ => h' j

omit [Nonempty S] in
/-- **The ballot does not find the even split (PROVED).** People alike in proportion hold the same part of claims as of labour. So
whatever split `τ` is put to them at a node, nobody's income changes, and nobody has a reason to vote for or against it. -/
theorem split_ballot_flat (h : Setting W lbar k c z a m0 M cT) (n : IHist S) (τ : ℝ) (j : I) (m : IHist S) :
    ySplit (W.full c) plain z a n τ j m = W.y c z j m := by
  have hK := (h.links n).owned.1
  have h1 : xN (W.full c) plain z a n j = W.ℓ j := by
    have e : ain (W.house c) j (a j) n = _ := alike_share h.base h.ok h.alike h.votes n j
    show ain (W.house c) j (a j) n / _ = _
    rw [e, mul_div_cancel_right₀ _ hK.ne']
  have h2 : (W.full c).lab j n = W.ℓ j := by show W.lab j n = _; rw [VInf.Plain.lab]
  unfold ySplit
  rw [h1, h2, sub_self, mul_zero, ite_self, add_zero]
  rfl

end Groups

/-! ## NEGATIVE: at any other split everybody together gains -/

section Gain

variable {S : Type u} [Fintype S] {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
variable {W : VInf S I κ J} {lbar c m0 M cT : ℝ} {k : ℕ} {z : Plan (IHist S)} {a : I → IHist S → ℝ}

/-- **What one more unit of capital makes**, while compute is plentiful: its share of what is left after compute is paid, for each
unit of output per unit of capital. -/
def Adds (W : VInf S I κ J) : Prop := ∀ C K : ℝ, 0 < K → W.prod.D K < C →
  HasDerivAt (W.prod.Y C) (evenSplit W * (W.prod.Y C K / K)) K

/-- A function that climbs or falls at a point is higher somewhere near it, on the side its slope points to, also under
finitely many open conditions. -/
theorem higher_near {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0) (hne : f' ≠ 0) {p : ℝ → Prop}
    (hp : ∀ᶠ x in 𝓝 0, p x) : ∃ x, p x ∧ 0 < x * f' ∧ f 0 < f x := by
  have e : HasDerivAt (fun t : ℝ => t * f') f' 0 := by simpa using (hasDerivAt_id (0 : ℝ)).mul_const f'
  have h1 : HasDerivAt (fun t : ℝ => f (t * f')) (f' * f') 0 := by
    have hf' : HasDerivAt f f' (0 * f') := by rwa [zero_mul]
    exact hf'.comp (0 : ℝ) e
  have h2 := (hasDerivAt_iff_tendsto_slope.1 h1).mono_left (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0)
    fun x hx => (Set.mem_Ioi.1 hx).ne')
  have hp' : ∀ᶠ t : ℝ in 𝓝[>] 0, p (t * f') := by
    have hc : Continuous fun t : ℝ => t * f' := by fun_prop
    have ht := hc.tendsto 0
    rw [zero_mul] at ht
    exact nhdsWithin_le_nhds (ht.eventually hp)
  have hpos := mul_self_pos.2 hne
  obtain ⟨t, h3, h4, h5⟩ := ((h2.eventually_const_lt hpos).and (hp'.and self_mem_nhdsWithin)).exists
  have h5 : 0 < t := h5
  refine ⟨t * f', h4, by rw [mul_assoc]; exact mul_pos h5 hpos, ?_⟩
  rw [slope_def_field, sub_zero] at h3
  have := (div_pos_iff_of_pos_right h5).1 h3
  rw [zero_mul] at this
  linarith

variable [W.Plain] [Nonempty S]

open Classical in
/-- **NEGATIVE: at any other split everybody together gains (PROVED).** Take a node where financing is open, and open at the next
nodes too, with compute to spare there. Let there be a levy after some shock. If claims bear less than their part at the
next nodes, or if they bear more, there is a joint plan that puts **everybody** ahead for good. It changes what is saved at that one node:
a little less in the first case, a little more in the second. -/
theorem all_gain_NEGATIVE (h : Setting W lbar k c z a m0 M cT) [Nonempty I] (hY : Adds W) (hp : Plenty W c z)
    {n0 : IHist S} (hk0 : W.kap n0 ≠ 0) (hk : ∀ s, W.kap (ich n0 s) ≠ 0)
    (hroom : ∀ s, W.prod.D (z n0 0) < cap (W.full c) z (ich n0 s)) (hlev : ∃ s, 0 < W.lam (ich n0 s))
    (hside : (∀ s, z (ich n0 s) 2 < evenSplit W) ∨ ∀ s, evenSplit W < z (ich n0 s) 2) :
    ∃ P e, JointPlan W c z P e ∧ (∀ m, m ≠ n0 → P m = z m 0) ∧
      ((∀ s, z (ich n0 s) 2 < evenSplit W) → P n0 < z n0 0) ∧ ((∀ s, evenSplit W < z (ich n0 s) 2) → z n0 0 < P n0) ∧
      ∀ j, ∃ η > 0, ∀ᶠ T in atTop, worthP W j (eatN W c z a j) T + η ≤ worthP W j (e j) T := by
  obtain ⟨i⟩ := id ‹Nonempty I›
  set σ := W.σ i with hσd
  have hσ : 1 < σ := h.base.σ_gt_one i
  have hE := eat_pos h
  have hz0 : 0 < z n0 0 := h.m0_pos.trans_le (h.band n0).1
  have hKs : ∀ s, kN (W.full c) plain z (ich n0 s) = z n0 0 := fun s => kN_ich W c z n0 s
  set w : IHist S → ℝ := fun n => W.P.β i ^ n.1 * W.pr n with hw
  have hw0 : ∀ n, 0 < w n := fun n => mul_pos (pow_pos (h.base.reg.β_pos i) _) (h.ok.pr_pos n)
  -- what is left at the next nodes when `x` more is carried there
  set N : S → ℝ → ℝ := fun s x => leaves W c z (ich n0 s) (z n0 0 + x) (z (ich n0 s) 0) with hN
  have hN0 : ∀ s, N s 0 = allEat W c z (ich n0 s) := fun s => by
    rw [eat_leaves h hp, hKs]; simp only [hN, add_zero]
  set ρ : S → ℝ := fun s => (W.prod.α + W.prod.ω - W.lam (ich n0 s)) * (evenSplit W
    * (yN (W.full c) plain z (ich n0 s) / z n0 0)) + (1 - W.P.δ) with hρ
  have hNd : ∀ s, HasDerivAt (N s) (ρ s) 0 := fun s => by
    have h1 := hY (cap (W.full c) z (ich n0 s)) (z n0 0) hz0 (hroom s)
    have h2 : HasDerivAt (fun x : ℝ => z n0 0 + x) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add _
    have h3 : HasDerivAt (W.prod.Y (cap (W.full c) z (ich n0 s))) (evenSplit W
        * (W.prod.Y (cap (W.full c) z (ich n0 s)) (z n0 0) / z n0 0)) (z n0 0 + 0) := by rwa [add_zero]
    have h4 := ((h3.comp (0 : ℝ) h2).const_mul (W.prod.α + W.prod.ω - W.lam (ich n0 s))).add
      (h2.const_mul (1 - W.P.δ)) |>.sub_const (z (ich n0 s) 0)
    refine h4.congr_deriv ?_
    have e : yN (W.full c) plain z (ich n0 s) = W.prod.Y (cap (W.full c) z (ich n0 s)) (z n0 0) := by
      rw [← hKs s]; rfl
    simp only [hρ]; rw [e]; ring
  set V : ℝ → ℝ := fun x => w n0 * crraUtility σ (allEat W c z n0 - x)
    + ∑ s, w (ich n0 s) * crraUtility σ (N s x) with hV
  have hVd : HasDerivAt V (w n0 * (allEat W c z n0 ^ (-σ) * -1)
      + ∑ s, w (ich n0 s) * (allEat W c z (ich n0 s) ^ (-σ) * ρ s)) 0 := by
    refine HasDerivAt.add ?_ (HasDerivAt.fun_sum fun s _ => ?_)
    · have h1 := CompleteLoopTreeRange.crra_deriv hσ.ne' (x := allEat W c z n0 - 0) (by rw [sub_zero]; exact hE n0)
      have h2 : HasDerivAt (fun x : ℝ => allEat W c z n0 - x) (-1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_sub (allEat W c z n0)
      have h3 := (h1.comp (0 : ℝ) h2).const_mul (w n0)
      rwa [sub_zero] at h3
    · have h1 := CompleteLoopTreeRange.crra_deriv hσ.ne' (x := N s 0) (by rw [hN0]; exact hE _)
      have h3 := (h1.comp (0 : ℝ) (hNd s)).const_mul (w (ich n0 s))
      rwa [hN0] at h3
  -- the rule of saving in the core
  have hone : ∀ n, W.kap n ≠ 0 → claimPrice W c z a k i n = 1 := fun n hn =>
    (claim_fix h.ok i n).2 fun hF => hn hF.1
  have heul := euler_all h i n0
  rw [hone n0 hk0, mul_one] at heul
  have hgap : ∀ s, ρ s - W.r c z (ich n0 s)
      = W.lam (ich n0 s) * (z (ich n0 s) 2 - evenSplit W) * (yN (W.full c) plain z (ich n0 s) / z n0 0) := fun s => by
    have hr := ret_eq h (ich n0 s)
    rw [no_rent h hp, add_zero, hKs] at hr
    have hs : W.prod.α + W.prod.ω ≠ 0 := by linarith [h.base.mreg.α_pos, h.base.mreg.ω_pos]
    rw [hr]; simp only [hρ]; unfold evenSplit; field_simp; ring
  have hder : w n0 * (allEat W c z n0 ^ (-σ) * -1) + ∑ s, w (ich n0 s) * (allEat W c z (ich n0 s) ^ (-σ) * ρ s)
      = ∑ s, w (ich n0 s) * allEat W c z (ich n0 s) ^ (-σ) * (ρ s - W.r c z (ich n0 s)) := by
    have e : w n0 * allEat W c z n0 ^ (-σ) = ∑ s, w (ich n0 s) * allEat W c z (ich n0 s) ^ (-σ)
        * W.r c z (ich n0 s) := by
      have e1 : w n0 * allEat W c z n0 ^ (-σ) = W.P.β i ^ n0.1 * (W.pr n0 * allEat W c z n0 ^ (-σ)) := by
        simp only [hw]; ring
      rw [e1, heul, mul_sum, mul_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [hone _ (hk s)]
      simp only [hw]
      rw [show (ich n0 s).1 = n0.1 + 1 from rfl, pow_succ]; ring
    rw [show w n0 * (allEat W c z n0 ^ (-σ) * -1) = -(w n0 * allEat W c z n0 ^ (-σ)) by ring, e, ← sum_neg_distrib,
      ← sum_add_distrib]
    exact sum_congr rfl fun s _ => by ring
  have hpos : ∀ s, 0 < w (ich n0 s) * allEat W c z (ich n0 s) ^ (-σ) * (yN (W.full c) plain z (ich n0 s) / z n0 0) :=
    fun s => mul_pos (mul_pos (hw0 _) (Real.rpow_pos_of_pos (hE _) _))
      (div_pos (h.base.mreg.Y_pos (h.links _).room (h.links _).owned.1) hz0)
  set g := ∑ s, w (ich n0 s) * allEat W c z (ich n0 s) ^ (-σ) * (ρ s - W.r c z (ich n0 s)) with hg
  have eg : g = ∑ s, (w (ich n0 s) * allEat W c z (ich n0 s) ^ (-σ) * (yN (W.full c) plain z (ich n0 s) / z n0 0))
      * (W.lam (ich n0 s) * (z (ich n0 s) 2 - evenSplit W)) := by
    rw [hg]; exact sum_congr rfl fun s _ => by rw [hgap]; ring
  obtain ⟨s0, hs0⟩ := hlev
  have hless : (∀ s, z (ich n0 s) 2 < evenSplit W) → g < 0 := fun hs => by
    rw [eg]
    refine sum_neg' (fun s _ => mul_nonpos_of_nonneg_of_nonpos (hpos s).le
      (mul_nonpos_of_nonneg_of_nonpos (h.ok.lam_nonneg _) (sub_nonpos.2 (hs s).le))) ⟨s0, mem_univ _, ?_⟩
    exact mul_neg_of_pos_of_neg (hpos s0) (mul_neg_of_pos_of_neg hs0 (sub_neg.2 (hs s0)))
  have hmore : (∀ s, evenSplit W < z (ich n0 s) 2) → 0 < g := fun hs => by
    rw [eg]
    refine sum_pos' (fun s _ => mul_nonneg (hpos s).le
      (mul_nonneg (h.ok.lam_nonneg _) (sub_nonneg.2 (hs s).le))) ⟨s0, mem_univ _, ?_⟩
    exact mul_pos (hpos s0) (mul_pos hs0 (sub_pos.2 (hs s0)))
  have hne : g ≠ 0 := hside.elim (fun hs => (hless hs).ne) fun hs => (hmore hs).ne'
  -- small changes keep everything in order
  have c1 : ∀ᶠ x : ℝ in 𝓝 0, 0 < allEat W c z n0 - x := by
    have : Continuous fun x : ℝ => allEat W c z n0 - x := by fun_prop
    exact (this.tendsto 0).eventually_const_lt (by rw [sub_zero]; exact hE n0)
  have c2 : ∀ᶠ x : ℝ in 𝓝 0, 0 < z n0 0 + x := by
    have : Continuous fun x : ℝ => z n0 0 + x := by fun_prop
    exact (this.tendsto 0).eventually_const_lt (by rw [add_zero]; exact hz0)
  have c3 : ∀ᶠ x : ℝ in 𝓝 0, ∀ s, 0 < N s x := eventually_all.2 fun s =>
    (hNd s).continuousAt.eventually_const_lt (by rw [hN0]; exact hE _)
  have c4 : ∀ᶠ x : ℝ in 𝓝 0, ∀ s, W.prod.D (z n0 0 + x) < cap (W.full c) z (ich n0 s) := eventually_all.2 fun s => by
    have h1 : ContinuousAt W.prod.D (z n0 0 + 0) := by
      rw [add_zero]; exact h.base.mreg.D_cont.continuousAt (Ioi_mem_nhds hz0)
    have h2 : ContinuousAt (fun x : ℝ => W.prod.D (z n0 0 + x)) 0 :=
      ContinuousAt.comp (f := fun x : ℝ => z n0 0 + x) h1 (by fun_prop)
    exact h2.eventually_lt_const (by simpa using hroom s)
  rw [hder] at hVd
  obtain ⟨x, ⟨x1, x2, x3, x4⟩, hxg, hx⟩ := higher_near hVd hne (c1.and (c2.and (c3.and c4)))
  -- the joint plan
  set P : IHist S → ℝ := fun n => z n 0 + if n = n0 then x else 0 with hPd
  have hP0 : P n0 = z n0 0 + x := by simp only [hPd, ite_true]
  have hPn : ∀ n, n ≠ n0 → P n = z n 0 := fun n hn => by simp only [hPd]; rw [ite_eq_right hn, add_zero]
  have hcs : ∀ s, capIn W P (ich n0 s) = z n0 0 + x := fun s => by rw [capIn_ich, hP0]
  have hcn : ∀ n, (∀ s, n ≠ ich n0 s) → capIn W P n = kN (W.full c) plain z n := fun n hn => by
    rw [← capIn_own (c := c)]
    unfold capIn
    rcases h0 : ipar n with _ | m
    · rfl
    · refine hPn m fun e => ?_
      subst e
      obtain ⟨s, hs⟩ := ich_of_par h0
      exact hn s hs
  have hself : ∀ s, n0 ≠ ich n0 s := fun s => (ich_ne n0 s).symm
  set X : IHist S → ℝ := fun n => leaves W c z n (capIn W P n) (P n) with hX
  have X0 : X n0 = allEat W c z n0 - x := by
    rw [eat_leaves h hp]; simp only [hX]; rw [hcn n0 hself, hP0]; unfold leaves; ring
  have Xs : ∀ s, X (ich n0 s) = N s x := fun s => by
    simp only [hX, hN]; rw [hcs, hPn _ (ich_ne n0 s)]
  have Xn : ∀ n, n ≠ n0 → (∀ s, n ≠ ich n0 s) → X n = allEat W c z n := fun n h1 h2 => by
    rw [eat_leaves h hp]; simp only [hX]; rw [hcn n h2, hPn n h1]
  have cases3 : ∀ n : IHist S, n = n0 ∨ (∃ s, n = ich n0 s) ∨ (n ≠ n0 ∧ ∀ s, n ≠ ich n0 s) := fun n => by
    by_cases h1 : n = n0
    · exact Or.inl h1
    · by_cases h2 : ∃ s, n = ich n0 s
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨h1, not_exists.1 h2⟩)
  have hXpos : ∀ n, 0 < X n := fun n => by
    rcases cases3 n with rfl | ⟨s, rfl⟩ | ⟨h1, h2⟩
    · rw [X0]; exact x1
    · rw [Xs]; exact x3 s
    · rw [Xn n h1 h2]; exact hE n
  have hℓ := h.ℓ_pos
  refine ⟨P, fun j n => W.ℓ j * X n, ⟨fun n => ?_, fun n => ?_, fun n hn => ?_, fun j n => mul_pos (hℓ j) (hXpos n),
    fun n => ?_⟩, hPn, fun hs => ?_, fun hs => ?_, fun j => ?_⟩
  · by_cases h1 : n = n0
    · rw [h1, hP0]; exact x2
    · rw [hPn n h1]; exact h.m0_pos.trans_le (h.band n).1
  · rcases cases3 n with rfl | ⟨s, rfl⟩ | ⟨h1, h2⟩
    · rw [hcn _ hself]; exact hp _
    · rw [hcs]; exact (x4 s).le
    · rw [hcn n h2]; exact hp n
  · rcases cases3 n with rfl | ⟨s, rfl⟩ | ⟨h1, h2⟩
    · exact absurd hn hk0
    · exact absurd hn (hk s)
    · rw [hcn n h2, hPn n h1]; exact CoreForgetsStart.keeps h hn
  · rw [← sum_mul, h.base.ℓ_sum, one_mul]
  · rw [hP0]; linarith [neg_of_mul_pos_left hxg (hless hs).le]
  · rw [hP0]; linarith [pos_of_mul_pos_left hxg (hmore hs).le]
  · have hu : 0 < W.ℓ j ^ (1 - σ) := Real.rpow_pos_of_pos (hℓ j) _
    refine ⟨W.ℓ j ^ (1 - σ) * (V x - V 0), mul_pos hu (sub_pos.2 hx), eventually_atTop.2 ⟨n0.1 + 2, fun T hT => ?_⟩⟩
    have e1 : worthP W j (fun n => W.ℓ j * X n) T - worthP W j (eatN W c z a j) T
        = dsum T fun n => W.ℓ j ^ (1 - σ) * (w n * (crraUtility σ (X n) - crraUtility σ (allEat W c z n))) := by
      unfold worthP dsum
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun t _ => ?_
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun v _ => ?_
      have := crra_scale (σ := σ) (hℓ j) (hXpos ⟨t, v⟩) (hE ⟨t, v⟩)
      show W.P.β j ^ t * W.pr ⟨t, v⟩ * crraUtility (W.σ j) (W.ℓ j * X ⟨t, v⟩)
        - W.P.β j ^ t * W.pr ⟨t, v⟩ * crraUtility (W.σ j) (eatN W c z a j ⟨t, v⟩)
        = W.ℓ j ^ (1 - σ) * (W.P.β i ^ t * W.pr ⟨t, v⟩ * (crraUtility σ (X ⟨t, v⟩) - crraUtility σ (allEat W c z ⟨t, v⟩)))
      rw [h.eats j, h.alike.σ j i, h.alike.β j i]
      linear_combination (W.P.β i ^ t * W.pr ⟨t, v⟩) * this
    have e2 := dsum_spot (n0 := n0) (T := T) (f := fun n => W.ℓ j ^ (1 - σ) * (w n * (crraUtility σ (X n)
      - crraUtility σ (allEat W c z n)))) (fun n h1 h2 => by
        show _ * (_ * (crraUtility σ (X n) - _)) = 0
        rw [Xn n h1 h2, sub_self, mul_zero, mul_zero]) (by omega)
    have e3 : V x - V 0 = w n0 * (crraUtility σ (X n0) - crraUtility σ (allEat W c z n0))
        + ∑ s, w (ich n0 s) * (crraUtility σ (X (ich n0 s)) - crraUtility σ (allEat W c z (ich n0 s))) := by
      simp only [hV, X0, Xs, hN0, sub_zero, mul_sub, sum_sub_distrib]; ring
    rw [e3, mul_add, mul_sum, ← e2, ← e1]
    exact le_of_eq (by ring)

omit [Fintype S] [W.Plain] [Nonempty S] in
/-- **NEGATIVE: the use of compute is another matter (PROVED).** The levy is taken from output before compute is paid. So a firm that
uses compute for its own profit uses more than leaves most to eat: with a little less there is more left at that node, for any split. The
theorems above keep the firms' own use. -/
theorem less_compute_NEGATIVE {m : Mkt} (H : MktReg m) {K l : ℝ} (hK : 0 < K) (hl : (1 - l) * m.g < m.γ) :
    ∃ q, 0 < q ∧ q < m.D K ∧ (1 - l) * m.Y (m.D K) K - m.uc * m.D K < (1 - l) * m.Y q K - m.uc * q := by
  have hD := H.D_pos hK
  have hrn : m.rn (m.D K) K = 0 :=
    le_antisymm (not_lt.1 fun h => absurd ((H.rn_pos_iff hD hK).1 h) (lt_irrefl _)) (H.rn_nonneg hD hK)
  have h1 := H.rn_eq hD hK
  rw [hrn, min_self, H.Y_binding hD hK le_rfl] at h1
  set f : ℝ → ℝ := fun q => (1 - l) * (m.bs K * q ^ m.g) - m.uc * q with hf
  have hd : HasDerivAt f ((1 - l) * (m.bs K * (m.g * m.D K ^ (m.g - 1))) - m.uc * 1) (m.D K) :=
    (((Real.hasDerivAt_rpow_const (p := m.g) (Or.inl hD.ne')).const_mul (m.bs K)).const_mul (1 - l)).sub
      ((hasDerivAt_id (m.D K)).const_mul m.uc)
  have hneg : (1 - l) * (m.bs K * (m.g * m.D K ^ (m.g - 1))) - m.uc * 1 < 0 := by
    have e : m.D K ^ m.g = m.D K ^ (m.g - 1) * m.D K := by
      rw [← Real.rpow_add_one hD.ne']; congr 1; ring
    have hx := mul_pos (H.bs_pos hK) (Real.rpow_pos_of_pos hD (m.g - 1))
    have h2 : m.uc = m.γ * (m.bs K * m.D K ^ (m.g - 1)) := by
      refine mul_right_cancel₀ hD.ne' ?_
      rw [e] at h1; linarith
    have h3 := mul_lt_mul_of_pos_right hl hx
    rw [h2]; linarith
  have h2 := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsWithin_mono (m.D K) (s := Set.Iio (m.D K))
    fun x hx => (Set.mem_Iio.1 hx).ne)
  obtain ⟨q, h3, h4, h5⟩ := ((h2.eventually_lt_const hneg).and
    ((eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hD)).and self_mem_nhdsWithin)).exists
  have h5 : q < m.D K := h5
  refine ⟨q, h4, h5, ?_⟩
  rw [H.Y_binding hD hK le_rfl, H.Y_binding h4 hK h5.le]
  rw [slope_def_field] at h3
  have := (div_neg_iff.1 h3).resolve_right fun h => absurd h.2 (by linarith)
  have h6 : f (m.D K) < f q := by linarith [this.1]
  exact h6

end Gain

/-! ## NEGATIVE: people who differ -/

section Unlike

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
variable {W : VInf Unit I κ J} {lbar c : ℝ} {k : ℕ} {z : Plan (IHist Unit)} {a : I → IHist Unit → ℝ}

/-- While a less patient household saves as it would like, it loses ground to a more patient one. -/
theorem ratio_falls {σ βi βj r x x' y y' : ℝ} (hσ : 0 < σ) (hi : 0 < βi) (hj : 0 < βj) (hx : 0 < x) (hx' : 0 < x')
    (hy : 0 < y) (hy' : 0 < y') (h1 : x ^ (-σ) ≤ βi * r * x' ^ (-σ)) (h2 : βj * r * y' ^ (-σ) ≤ y ^ (-σ)) :
    x' / y' ≤ (βi / βj) ^ (1 / σ) * (x / y) := by
  have hq : 0 < βi / βj := div_pos hi hj
  have hθ0 := Real.rpow_pos_of_pos hq (1 / σ)
  have p1 := div_pos hx' hy'
  have p0 := div_pos hx hy
  have x1 := Real.rpow_pos_of_pos hx' (-σ)
  have x2 := Real.rpow_pos_of_pos hy' (-σ)
  have x3 := Real.rpow_pos_of_pos hy (-σ)
  have x4 := Real.rpow_pos_of_pos hx (-σ)
  rw [← Real.rpow_le_rpow_iff_of_neg (mul_pos hθ0 p0) p1 (by linarith : -σ < 0),
    Real.mul_rpow hθ0.le p0.le, ← Real.rpow_mul hq.le,
    show 1 / σ * -σ = -1 by field_simp, Real.rpow_neg_one, inv_div,
    Real.div_rpow hx.le hy.le, Real.div_rpow hx'.le hy'.le, div_mul_div_comm, div_le_div_iff₀ (mul_pos hi x3) x2]
  calc βj * x ^ (-σ) * y' ^ (-σ) ≤ βj * (βi * r * x' ^ (-σ)) * y' ^ (-σ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hj.le) x2.le
    _ = βi * x' ^ (-σ) * (βj * r * y' ^ (-σ)) := by ring
    _ ≤ βi * x' ^ (-σ) * y ^ (-σ) := mul_le_mul_of_nonneg_left h2 (mul_pos hi x1).le
    _ = x' ^ (-σ) * (βi * y ^ (-σ)) := by ring

/-- **NEGATIVE: two people of unlike patience gain by planning together, again and again (PROVED).** A certain future with financing always
open. `i` works and is less patient than `j`, with the same curvature. After every date there is a later one at which `i` holds
no claims and wants goods sooner. `j` passes some to `i` there and gets more back at the next date. Both are ahead for good, and
together they eat what they eat in the core at every date. Nothing in the core lets them do that. -/
theorem unlike_gain_NEGATIVE [W.Plain] (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (hk : ∀ n, W.kap n = 1)
    (h : W.VoteEq c z a) {i j : I} (hσ : W.σ i = W.σ j) (hβ : W.P.β i < W.P.β j) (hr : ∀ n, 0 ≤ W.r c z n)
    {w M : ℝ} (hw0 : 0 < w) (hw : ∀ n, w ≤ W.y c z i n) (hM : ∀ n, eatN W c z a j n ≤ M)
    (hj : ∀ n, a i n = 0 → 0 < a j n) (T0 : ℕ) :
    ∃ t, T0 ≤ t ∧ a i (at' t) = 0 ∧ ∃ ei ej : IHist Unit → ℝ, (∀ n, 0 < ei n ∧ 0 < ej n) ∧
      (∀ n, ei n + ej n = eatN W c z a i n + eatN W c z a j n) ∧ ∃ η > 0, ∀ᶠ T in atTop,
        worthP W i (eatN W c z a i) T + η ≤ worthP W i ei T ∧ worthP W j (eatN W c z a j) T + η ≤ worthP W j ej T := by
  classical
  have hσi := b.σ_gt_one i
  have hσj := b.σ_gt_one j
  have hβi := b.reg.β_pos i
  have hβj := b.reg.β_pos j
  have hci : ∀ n, 0 < eatN W c z a i n := h.pos i
  have hcj : ∀ n, 0 < eatN W c z a j n := h.pos j
  set fl := w * (1 - W.P.β i) ^ (1 / (W.σ i - 1)) with hfld
  have hfl0 : 0 < fl := mul_pos hw0 (Real.rpow_pos_of_pos (by linarith [b.β_lt_one i]) _)
  have hfl : ∀ n, fl ≤ eatN W c z a i n := fun n => even_floor b ho h hr hw0 hw n
  -- at some later date `i` wants goods sooner than its saving rule allows
  obtain ⟨t, ht, hstr⟩ : ∃ t, T0 ≤ t ∧ W.P.β i * W.r c z (at' (t + 1)) * eatN W c z a i (at' (t + 1)) ^ (-W.σ i)
      < eatN W c z a i (at' t) ^ (-W.σ i) := by
    by_contra hno
    push Not at hno
    set θ := (W.P.β i / W.P.β j) ^ (1 / W.σ j) with hθ
    have hq : 0 < W.P.β i / W.P.β j := div_pos hβi hβj
    have hθ0 : 0 < θ := Real.rpow_pos_of_pos hq _
    have hθ1 : θ < 1 := Real.rpow_lt_one hq.le ((div_lt_one hβj).2 hβ) (by positivity)
    set q0 := eatN W c z a i (at' T0) / eatN W c z a j (at' T0) with hq0
    have hrat : ∀ s, eatN W c z a i (at' (T0 + s)) / eatN W c z a j (at' (T0 + s)) ≤ q0 * θ ^ s := fun s => by
      induction s with
      | zero => rw [pow_zero, mul_one]; exact le_rfl
      | succ s ih =>
        have h1 := hno (T0 + s) (by omega)
        rw [hσ] at h1
        refine (ratio_falls (one_pos.trans hσj) hβi hβj (hci _) (hci _) (hcj _) (hcj _) h1
          (euler_ge b ho hk h j (T0 + s))).trans ?_
        rw [pow_succ]
        have := mul_le_mul_of_nonneg_left ih hθ0.le
        linarith
    have h1 : Tendsto (fun s : ℕ => q0 * θ ^ s) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0.le hθ1).const_mul q0
    have hMp : 0 < M := (hcj (at' 0)).trans_le (hM _)
    obtain ⟨s, hs⟩ := (h1.eventually_lt_const (div_pos hfl0 hMp)).exists
    have h2 : fl / M ≤ eatN W c z a i (at' (T0 + s)) / eatN W c z a j (at' (T0 + s)) :=
      div_le_div₀ (hci _).le (hfl _) (hcj _) (hM _)
    linarith [hrat s]
  have hai : a i (at' t) = 0 := by
    by_contra hne
    exact absurd (euler_line b ho hk h (lt_of_le_of_ne (h.limits i _).1 (Ne.symm hne))) hstr.ne'
  have hej : eatN W c z a j (at' t) ^ (-W.σ j)
      = W.P.β j * W.r c z (at' (t + 1)) * eatN W c z a j (at' (t + 1)) ^ (-W.σ j) := euler_line b ho hk h (hj _ hai)
  -- a rate of exchange between the two
  have x1 := mul_pos hβi (Real.rpow_pos_of_pos (hci (at' (t + 1))) (-W.σ i))
  have x2 := mul_pos hβj (Real.rpow_pos_of_pos (hcj (at' (t + 1))) (-W.σ j))
  obtain ⟨R, hR1, hR2⟩ := exists_between (show W.r c z (at' (t + 1))
      < eatN W c z a i (at' t) ^ (-W.σ i) / (W.P.β i * eatN W c z a i (at' (t + 1)) ^ (-W.σ i)) by
    rw [lt_div_iff₀ x1]; linarith)
  rw [lt_div_iff₀ x1] at hR2
  have hside : ∀ (l : I) (u v : ℝ), (∀ n, 0 < eatN W c z a l n) →
      0 < eatN W c z a l (at' t) ^ (-W.σ l) * u + W.P.β l * (eatN W c z a l (at' (t + 1)) ^ (-W.σ l) * v) →
      ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < eatN W c z a l (at' t) + x * u ∧ 0 < eatN W c z a l (at' (t + 1)) + x * v ∧
        crraUtility (W.σ l) (eatN W c z a l (at' t)) + W.P.β l * crraUtility (W.σ l) (eatN W c z a l (at' (t + 1)))
        < crraUtility (W.σ l) (eatN W c z a l (at' t) + x * u)
          + W.P.β l * crraUtility (W.σ l) (eatN W c z a l (at' (t + 1)) + x * v) := fun l u v hl hd => by
    have hne : W.σ l ≠ 1 := (b.σ_gt_one l).ne'
    have hlin : ∀ (y u : ℝ), 0 < y → HasDerivAt (fun x : ℝ => crraUtility (W.σ l) (y + x * u)) (y ^ (-W.σ l) * u) 0 :=
      fun y u hy => by
        have e2 : HasDerivAt (fun x : ℝ => y + x * u) u 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const u).const_add y
        have f2 := CompleteLoopTreeRange.crra_deriv hne (x := y + 0 * u) (by rw [zero_mul, add_zero]; exact hy)
        have f3 := f2.comp (0 : ℝ) e2
        rwa [zero_mul, add_zero] at f3
    have h1 := (hlin _ u (hl (at' t))).add ((hlin _ v (hl (at' (t + 1)))).const_mul (W.P.β l))
    have h2 := (hasDerivAt_iff_tendsto_slope.1 h1).mono_left (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0)
      fun x hx => (Set.mem_Ioi.1 hx).ne')
    have hp : ∀ (y u : ℝ), 0 < y → ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < y + x * u := fun y u hy => by
      have e : Continuous fun x : ℝ => y + x * u := by fun_prop
      exact nhdsWithin_le_nhds ((e.tendsto 0).eventually_const_lt (by rw [zero_mul, add_zero]; exact hy))
    filter_upwards [h2.eventually_const_lt hd, self_mem_nhdsWithin, hp _ u (hl (at' t)), hp _ v (hl (at' (t + 1)))]
      with x h3 h4 h5 h6
    refine ⟨h5, h6, ?_⟩
    have h4 : 0 < x := h4
    rw [slope_def_field, sub_zero] at h3
    have h7 := (div_pos_iff_of_pos_right h4).1 h3
    simp only [Pi.add_apply, zero_mul, add_zero] at h7
    linarith
  obtain ⟨x, ⟨a1, a2, a3⟩, b1, b2, b3⟩ := ((hside i 1 (-R) hci (by linarith)).and
    (hside j (-1) R hcj (by
      rw [hej]
      have := mul_lt_mul_of_pos_left hR1 x2
      linarith))).exists
  -- the two plans
  have hnt : at' t ≠ at' (t + 1) := fun e => absurd (congrArg Sigma.fst e) (Nat.lt_succ_self t).ne
  set tr : ℝ → ℝ → IHist Unit → ℝ := fun u v n => if n = at' t then x * u else if n = at' (t + 1) then x * v else 0
    with htr
  have tr1 : ∀ u v, tr u v (at' t) = x * u := fun u v => ite_eq_left rfl
  have tr2 : ∀ u v, tr u v (at' (t + 1)) = x * v := fun u v => by
    simp only [htr]; rw [ite_eq_right hnt.symm]; simp
  have tr3 : ∀ u v n, n ≠ at' t → n ≠ at' (t + 1) → tr u v n = 0 := fun u v n h1 h2 => by
    simp only [htr]; rw [ite_eq_right h1, ite_eq_right h2]
  have hposl : ∀ (l : I) u v, (∀ n, 0 < eatN W c z a l n) → 0 < eatN W c z a l (at' t) + x * u →
      0 < eatN W c z a l (at' (t + 1)) + x * v → ∀ n, 0 < eatN W c z a l n + tr u v n := fun l u v h0 h1 h2 n => by
    by_cases e1 : n = at' t
    · rw [e1, tr1]; exact h1
    · by_cases e2 : n = at' (t + 1)
      · rw [e2, tr2]; exact h2
      · rw [tr3 u v n e1 e2, add_zero]; exact h0 n
  have hich : ∀ s : Unit, ich (at' t) s = at' (t + 1) := fun s => at_eq _
  have hgain : ∀ (l : I) u v T, t + 1 < T → worthP W l (fun n => eatN W c z a l n + tr u v n) T
      - worthP W l (eatN W c z a l) T = W.P.β l ^ t * (crraUtility (W.σ l) (eatN W c z a l (at' t) + x * u)
        + W.P.β l * crraUtility (W.σ l) (eatN W c z a l (at' (t + 1)) + x * v)
        - (crraUtility (W.σ l) (eatN W c z a l (at' t))
          + W.P.β l * crraUtility (W.σ l) (eatN W c z a l (at' (t + 1))))) := fun l u v T hT => by
    have e1 : worthP W l (fun n => eatN W c z a l n + tr u v n) T - worthP W l (eatN W c z a l) T
        = dsum T fun n => W.P.β l ^ n.1 * W.pr n * (crraUtility (W.σ l) (eatN W c z a l n + tr u v n)
          - crraUtility (W.σ l) (eatN W c z a l n)) := by
      unfold worthP dsum
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun t _ => ?_
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun v _ => (mul_sub _ _ _).symm
    rw [e1, dsum_spot (n0 := at' t) (fun n h1 h2 => ?_) hT, Fintype.sum_unique, hich]
    · rw [tr1, tr2, chance_one ho, chance_one ho]
      show W.P.β l ^ t * 1 * _ + W.P.β l ^ (t + 1) * 1 * _ = _
      rw [pow_succ]; ring
    · rw [tr3 u v n h1 (by have := h2 (); rwa [hich] at this), add_zero, sub_self, mul_zero]
  have g1 := mul_pos (pow_pos hβi t) (sub_pos.2 a3)
  have g2 := mul_pos (pow_pos hβj t) (sub_pos.2 b3)
  refine ⟨t, ht, hai, fun n => eatN W c z a i n + tr 1 (-R) n, fun n => eatN W c z a j n + tr (-1) R n,
    fun n => ⟨hposl i _ _ hci a1 a2 n, hposl j _ _ hcj b1 b2 n⟩, fun n => ?_, _, lt_min g1 g2,
    eventually_atTop.2 ⟨t + 2, fun T hT => ⟨?_, ?_⟩⟩⟩
  · have : tr 1 (-R) n + tr (-1) R n = 0 := by
      simp only [htr]; split_ifs <;> ring
    linarith
  · have := hgain i 1 (-R) T (by omega)
    linarith [min_le_left (W.P.β i ^ t * (crraUtility (W.σ i) (eatN W c z a i (at' t) + x * 1)
        + W.P.β i * crraUtility (W.σ i) (eatN W c z a i (at' (t + 1)) + x * -R)
        - (crraUtility (W.σ i) (eatN W c z a i (at' t))
          + W.P.β i * crraUtility (W.σ i) (eatN W c z a i (at' (t + 1))))))
      (W.P.β j ^ t * (crraUtility (W.σ j) (eatN W c z a j (at' t) + x * -1)
        + W.P.β j * crraUtility (W.σ j) (eatN W c z a j (at' (t + 1)) + x * R)
        - (crraUtility (W.σ j) (eatN W c z a j (at' t))
          + W.P.β j * crraUtility (W.σ j) (eatN W c z a j (at' (t + 1))))))]
  · have := hgain j (-1) R T (by omega)
    linarith [min_le_right (W.P.β i ^ t * (crraUtility (W.σ i) (eatN W c z a i (at' t) + x * 1)
        + W.P.β i * crraUtility (W.σ i) (eatN W c z a i (at' (t + 1)) + x * -R)
        - (crraUtility (W.σ i) (eatN W c z a i (at' t))
          + W.P.β i * crraUtility (W.σ i) (eatN W c z a i (at' (t + 1))))))
      (W.P.β j ^ t * (crraUtility (W.σ j) (eatN W c z a j (at' t) + x * -1)
        + W.P.β j * crraUtility (W.σ j) (eatN W c z a j (at' (t + 1)) + x * R)
        - (crraUtility (W.σ j) (eatN W c z a j (at' t))
          + W.P.β j * crraUtility (W.σ j) (eatN W c z a j (at' (t + 1))))))]

/-- The same in the band that the existence theorem gives, for two people who are all there is. -/
theorem unlike_pair {W : VInf Unit (Fin 2) κ J} [W.Plain] {lbar c m0 M cT : ℝ} {k : ℕ} {z : Plan (IHist Unit)}
    {a : Fin 2 → IHist Unit → ℝ} (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (hk : ∀ n, W.kap n = 1)
    (h : W.VoteEq c z a) (h1 : 0 < m0) (h2 : 0 < cT) (h3 : ∀ n, m0 ≤ z n 0) (h4 : ∀ n, cT ≤ z n 1)
    (hl : ∀ n, NodeLinks (W.full c) z a n) (hK : ∀ n, kN (W.full c) plain z n ≤ M) (hℓ : 0 < W.ℓ 1)
    (hσ : W.σ 1 = W.σ 0) (hβ : W.P.β 1 < W.P.β 0) (T0 : ℕ) :
    ∃ t, T0 ≤ t ∧ a 1 (at' t) = 0 ∧ ∃ e1 e0 : IHist Unit → ℝ, (∀ n, 0 < e1 n ∧ 0 < e0 n) ∧
      (∀ n, e1 n + e0 n = eatN W c z a 1 n + eatN W c z a 0 n) ∧ ∃ η > 0, ∀ᶠ T in atTop,
        worthP W 1 (eatN W c z a 1) T + η ≤ worthP W 1 e1 T ∧ worthP W 0 (eatN W c z a 0) T + η ≤ worthP W 0 e0 T := by
  obtain ⟨yl, hyl, hyl'⟩ := CompleteLoopAmendForever.income_floor b ho h1 h2 h.split_mem h3 h4 1 hℓ (c := c)
  refine unlike_gain_NEGATIVE b ho hk h hσ hβ (fun n => (by linarith [b.δ_lt_one] : (0 : ℝ) ≤ 1 - W.P.δ).trans
    (CompleteLoopGroupExit.return_left b (hl n))) hyl hyl' (M := W.prod.top M + M) (fun n => ?_) (fun n hn => ?_) T0
  · have := CompleteLoopLongShareWorkers.eat_le b ho (fun n => h1.le.trans (h3 n)) hl hK 0 n.1
    rw [at_eq n]; exact this
  · have h5 := (hl n).carried
    rw [Fin.sum_univ_two, hn, add_zero] at h5
    rw [← h5]; exact h1.trans_le (h3 n)

end Unlike

/-! ## The technology of the core -/

section Tech

variable {S : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- What one more unit of capital makes in the core's technology, with fixed labour. -/
theorem adds_fixedL {W : VInf S I κ J} (hP : Regular W.P) (hag : W.P.α + W.P.γ < 1) (hm : W.prod = fixedL W.P) :
    Adds W := by
  classical
  intro C K hK hD
  have e1 : evenSplit W = CompleteLoopJoins.theta W.P := by
    unfold evenSplit CompleteLoopJoins.theta
    rw [hm]
    show W.P.α / (W.P.α + (1 - W.P.α - W.P.γ)) = _
    congr 1; ring
  rw [e1, hm]
  rw [hm] at hD
  have slack : ∀ {K}, 0 < K → (fixedL W.P).D K < C → (fixedL W.P).Y C K
      = CompleteLoopJoins.Atil W.P * K ^ CompleteLoopJoins.theta W.P := fun {K} hK hD => by
    rw [← CompleteLoopJoins.outY_power hP hK]
    show min (outY W.P K) (bse W.P K * C ^ W.P.γ) = _
    refine min_eq_left ?_
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (computeAt_pos hP hK).le hD.le hP.γ_pos.le) ?_
    exact (FirmOptimalComputeDemand.base_pos _ _ _ _ _ hP.A_pos hK hP.Lbar_pos).le
  have hnear : (fixedL W.P).Y C =ᶠ[𝓝 K] fun K => CompleteLoopJoins.Atil W.P * K ^ CompleteLoopJoins.theta W.P := by
    have hc : ContinuousAt (fixedL W.P).D K := (fixedL_reg hP hag).D_cont.continuousAt (Ioi_mem_nhds hK)
    filter_upwards [hc.eventually_lt_const hD, Ioi_mem_nhds hK] with x h1 h2 using slack h2 h1
  have h1 := (Real.hasDerivAt_rpow_const (p := CompleteLoopJoins.theta W.P) (Or.inl hK.ne')).const_mul
    (CompleteLoopJoins.Atil W.P)
  refine (h1.congr_of_eventuallyEq hnear).congr_deriv ?_
  rw [slack hK hD, Real.rpow_sub_one hK.ne']; ring

end Tech

/-! ## Witnesses -/

section Witness

open CompleteLoopTreeRangeWitness CompleteLoopCapitalRange CompleteLoopRepairInfinite CompleteLoopRepairTree
open CoreForgetsStart (coinW band_split)
open CompleteLoopLongShareWorkers (pairW pairW_base line_ok)

/-- In the economy with the tight levy and real cuts, financing is shut after a cut at the second date. -/
theorem cut_shuts (q : ℝ) : (twinRisk q).kap (ich ⟨0, Fin.elim0⟩ true) = 0 := by
  have h1 := CompleteLoopVoteTight.first_cut (T := 1) le_rfl
  rw [CompleteLoopVoteTight.state_lastFree (T := 1) [true] le_rfl] at h1
  exact ite_eq_right h1

/-- **Witness (PROVED, non-vacuity).** Yearly numbers, two households, and one amount of compute that is never short.

1. The tight levy rule with real cuts, where a cut shuts financing, and the levy is split evenly: `33/95` on claims. No plan of any group at the
   market's numbers puts all its members ahead, and no joint plan puts both ahead.
2. A levy by the toss of a coin, financing open. For **every other split** from zero to one there is an equilibrium with that split at every node, and from every node there
   is a joint plan that puts both ahead.
3. A certain levy, and two workers of patience `0.96` and `0.94`: after every date there is a later one from which both gain by passing
   goods between them. -/
theorem groups_witness : ∃ q : ℝ, 0 < q ∧
    (∃ m0 M c z a, Setting (twinRisk q) (1 / 50) 1 c z a m0 M c ∧ (∃ n, (twinRisk q).kap n = 0) ∧
      (∀ n, z n 2 = 33 / 95 ∧ evenSplit (twinRisk q) = 33 / 95) ∧
      (∀ (G : Finset (Fin 2)) (i0 : Fin 2) (p o e : Fin 2 → IHist Bool → ℝ), G.Nonempty →
        GroupPlan (twinRisk q) c z (claimPrice (twinRisk q) c z a 1 i0) G p o e →
        ¬ ∀ j ∈ G, ∃ η > 0, ∀ᶠ T in atTop, worthP (twinRisk q) j (eatN (twinRisk q) c z a j) T + η
          ≤ worthP (twinRisk q) j (e j) T) ∧
      ∀ P e, JointPlan (twinRisk q) c z P e → ¬ ∀ j, ∃ η > 0, ∀ᶠ T in atTop,
        worthP (twinRisk q) j (eatN (twinRisk q) c z a j) T + η ≤ worthP (twinRisk q) j (e j) T) ∧
    (∀ τ ∈ Set.Icc (0 : ℝ) 1, τ ≠ 33 / 95 → ∃ m0 M c z a, Setting (coinW q) (1 / 50) 0 c z a m0 M c ∧ (∀ n, z n 2 = τ) ∧
      ∀ n0 : IHist Bool, ∃ P e, JointPlan (coinW q) c z P e ∧ (∀ m, m ≠ n0 → P m = z m 0) ∧
        (τ < 33 / 95 → P n0 < z n0 0) ∧ (33 / 95 < τ → z n0 0 < P n0) ∧ ∀ j, ∃ η > 0, ∀ᶠ T in atTop,
        worthP (coinW q) j (eatN (coinW q) c z a j) T + η ≤ worthP (coinW q) j (e j) T) ∧
    ∃ c z a, pairW.VoteEq c z a ∧ ∀ T0, ∃ t, T0 ≤ t ∧ a 1 (at' t) = 0 ∧ ∃ e1 e0 : IHist Unit → ℝ,
      (∀ n, 0 < e1 n ∧ 0 < e0 n) ∧ (∀ n, e1 n + e0 n = eatN pairW c z a 1 n + eatN pairW c z a 0 n) ∧
      ∃ η > 0, ∀ᶠ T in atTop, worthP pairW 1 (eatN pairW c z a 1) T + η ≤ worthP pairW 1 e1 T ∧
        worthP pairW 0 (eatN pairW c z a 0) T + η ≤ worthP pairW 0 e0 T := by
  obtain ⟨Kb, hKb, hKb0, hKbp⟩ := twin_level
  set q := computeAt (twinP 1) Kb + 1 with hq
  have hq0 : 0 < q := by linarith [computeAt_pos (twinP_regular one_pos) hKbp]
  have hcq : capTot (twinP q) = q := by show ∑ _j : Fin 1, q = q; simp
  have hDq : (fixedL (twinP q)).D Kb + 1 = q := rfl
  have hD : (fixedL (twinP q)).D Kb ≤ capTot (twinP q) := by rw [hcq]; linarith
  have hY0 : ∀ C, (fixedL (twinP q)).Y C 0 = 0 := fun C => CompleteLoopGroupExit.nothing_without_capital (twinP_regular hq0) C
  have hℓ : ∀ j : Fin 2, (0 : ℝ) < (fun _ => 1 / 2 : Fin 2 → ℝ) j := fun _ => by norm_num
  have eα : (twinP q).α = 33 / 100 := by norm_num [twinP, scarceP, ordP]
  have eγ : (twinP q).γ = 1 / 20 := by norm_num [twinP, scarceP, ordP]
  have hag : (twinP q).α + (twinP q).γ < 1 := by rw [eα, eγ]; norm_num
  have heven : (twinP q).α / ((twinP q).α + (1 - (twinP q).α - (twinP q).γ)) = 33 / 95 := by rw [eα, eγ]; norm_num
  refine ⟨q, hq0, ?_, fun τ hτ hne => ?_, ?_⟩
  · obtain ⟨b, ho⟩ := twinRisk_ok hq0
    obtain ⟨m0, z, a, h1, -, h3, h4, h5, h6⟩ := band_split (W := twinRisk q) (Kb := Kb) (k := 1) b ho
      (fun j => Or.inl (hℓ j)) ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩ rfl rfl hY0 hKb0 hKb hD
      (τ := 33 / 95) ⟨le_rfl, le_rfl⟩
    exact ⟨m0, Kb, _, z, a, h3, ⟨_, cut_shuts q⟩, fun n => ⟨h5 n, heven⟩,
      fun G i0 p o e hG hp => group_not_all_ahead h3 hG i0 hp,
      fun P e hP => all_not_ahead h3 (tangent_fixedL (twinP_regular hq0) hag) h4.plenty
        (fun n => Or.inr ((h5 n).trans heven.symm)) hP⟩
  · have b : VoteBase (coinW q).toVData (1 / 50) := twinD_base hq0 le_rfl zero_le_one le_rfl le_rfl one_pos
    have hlam : ∀ n, 1 / 100 ≤ (coinW q).lam n ∧ (coinW q).lam n ≤ 1 / 50 := fun n => by
      show (1 / 100 : ℝ) ≤ (if (ihl n).head? = some true then 1 / 50 else 1 / 100) ∧
        (if (ihl n).head? = some true then (1 / 50 : ℝ) else 1 / 100) ≤ 1 / 50
      split_ifs <;> norm_num
    have ho : InfOK (coinW q) (1 / 50) 0 :=
      { lam_nonneg := fun n => by linarith [(hlam n).1]
        lam_le := fun n => (hlam n).2
        open_or := fun _ => Or.inr rfl
        rows := fun n => by rw [row_eq]; simp [coinW]
        pr_pos := fun _ => pow_pos (by norm_num) _
        pr_root := fun _ => pow_zero _
        pr_sum := fun n => by
          show ∑ _s : Bool, (1 / 2 : ℝ) ^ (n.1 + 1) = (1 / 2) ^ n.1
          rw [Fintype.sum_bool, pow_succ]; ring }
    obtain ⟨m0, z, a, h1, -, h3, h4, h5, h6⟩ := band_split (W := coinW q) (Kb := Kb) (k := 0) b ho
      (fun j => Or.inl (hℓ j)) ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩ rfl rfl hY0 hKb0 hKb hD hτ
    have eev : evenSplit (coinW q) = 33 / 95 := heven
    refine ⟨m0, Kb, _, z, a, h3, h5, fun n0 => ?_⟩
    have hroom : ∀ s, (coinW q).prod.D (z n0 0) < cap ((coinW q).full (capTot (coinW q).P)) z (ich n0 s) := fun s => by
      have e : cap ((coinW q).full (capTot (coinW q).P)) z (ich n0 s) = z n0 1 := by
        unfold cap; rw [show ((coinW q).full (capTot (coinW q).P)).tr.par (ich n0 s) = some n0 from ipar_ich n0 s]
      rw [e, h6]
      have h7 : (fixedL (twinP q)).D (z n0 0) ≤ (fixedL (twinP q)).D Kb :=
        b.mreg.D_mono (h1.trans_le (h3.band n0).1) (h3.band n0).2
      show (fixedL (twinP q)).D (z n0 0) < capTot (twinP q)
      rw [hcq]; linarith
    have hside : (∀ s, z (ich n0 s) 2 < evenSplit (coinW q)) ∨ ∀ s, evenSplit (coinW q) < z (ich n0 s) 2 := by
      rw [eev]
      rcases lt_or_gt_of_ne hne with h7 | h7
      · exact Or.inl fun s => by rw [h5]; exact h7
      · exact Or.inr fun s => by rw [h5]; exact h7
    obtain ⟨P, e, g1, g2, g3, g4, g5⟩ := all_gain_NEGATIVE h3 (adds_fixedL (twinP_regular hq0) hag rfl) h4.plenty
      (n0 := n0) (fun h => one_ne_zero h) (fun _ h => one_ne_zero h) hroom
      ⟨true, by linarith [(hlam (ich n0 true)).1]⟩ hside
    exact ⟨P, e, g1, g2, fun h7 => g3 fun s => by rw [h5, eev]; exact h7,
      fun h7 => g4 fun s => by rw [h5, eev]; exact h7, g5⟩
  · have b := pairW_base
    have ho : InfOK pairW (1 / 50) 0 := line_ok rfl rfl rfl
    have hℓ' : ∀ j, 0 < pairW.ℓ j := fun _ => by show (0 : ℝ) < 1 / 2; norm_num
    obtain ⟨m0, M, c, ch, z, a, h1, h2, hv, h3, h4, hfull, hzB⟩ :=
      vote_equilibrium_no_last_date (W := pairW) b ho fun j => Or.inl (hℓ' j)
    have hl := fun n => CompleteLoopWitness.links_of_vote b ho.lam_nonneg ho.lam_le hv h1 h2 h3 (fun n => (h4 n).1) hfull hzB n
    exact ⟨c, z, a, hv, fun T0 => unlike_pair b ho (fun _ => rfl) hv h1 h2 (fun n => (h3 n).1) (fun n => (h4 n).1)
      (fun n => (hl n).1) (fun n => (hl n).2) (hℓ' 1) rfl
      (by show CompleteLoopLongShareWorkers.pairP.β 1 < CompleteLoopLongShareWorkers.pairP.β 0
          norm_num [CompleteLoopLongShareWorkers.pairP]) T0⟩

end Witness

end CoreGroupsPlan

#print axioms CoreGroupsPlan.group_no_gain
#print axioms CoreGroupsPlan.group_not_all_ahead
#print axioms CoreGroupsPlan.own_plan
#print axioms CoreGroupsPlan.all_no_gain
#print axioms CoreGroupsPlan.all_not_ahead
#print axioms CoreGroupsPlan.split_ballot_flat
#print axioms CoreGroupsPlan.all_gain_NEGATIVE
#print axioms CoreGroupsPlan.less_compute_NEGATIVE
#print axioms CoreGroupsPlan.unlike_gain_NEGATIVE
#print axioms CoreGroupsPlan.unlike_pair
#print axioms CoreGroupsPlan.adds_fixedL
#print axioms CoreGroupsPlan.cut_shuts
#print axioms CoreGroupsPlan.groups_witness
