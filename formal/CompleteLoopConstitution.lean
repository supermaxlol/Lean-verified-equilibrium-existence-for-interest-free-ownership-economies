/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopAmendForever
import CompleteLoopOutcomes
import CompleteLoopVoteTreeJoin

/-!
# The rules chosen before the first date

In `CompleteLoopVoteTreeJoin.complete_no_last_date` the voting rule, the range of the
split on the ballot and the levy rule are given. Here people choose them, once, before
the first date. What they choose between are whole economies with no last date.

A **charter** is a voting rule (weights and quota), a range for the split of the levy, and
a levy rule. People, technology and shocks are the same under every charter. A charter is
allowed when it keeps the fixed limits (`Within`): `VoteBase`, levies of at most `lbar` of
output, closures at most `k` in a row. Then it has a vote equilibrium with no last date.

## What is known and what is new

That a quota of at least `1 - 1 / m` rules out cycles over `m` options, and that less does not,
is a known result about votes (Greenberg 1979, "Consistent majority rules over compact sets of
alternatives", Econometrica 47; Nakamura 1979, "The vetoers in a simple game with ordinal
preferences", International Journal of Game Theory 8). `in_every_group`, `some_stands` and
`small_quota_NEGATIVE` prove the finite case here.
`AmendmentCycles.supermajority_stable_choice` has another condition: nobody can be left out.

New is what the core adds: every allowed charter has an equilibrium with no last date, its
worth to each household is a finite number, and a charter stands whatever outcome
people expect under each charter.

## PROVED

- `worth_of_best`, `outcome_worth`: the discounted expected utility of every household over
  the endless future is a finite number in every outcome, also for an owner who never
  works. So whole economies can be ranked by a number, and no overtaking is needed.
- `charter_stands`: let there be `m` allowed charters, and let the first constitution, with
  its own weights and quota, decide between them at the first shares. If its quota is at
  least `1 - 1 / m`, some charter is beaten by no other. This holds for **every** way to pick
  one outcome for each charter, so it holds whatever people expect each charter to
  bring. With two charters a simple majority is enough, and with three it takes two
  thirds.
- `charter_keeps_itself`: no constitution from outside is needed when the charters give the
  same weights to votes and each has a quota of at least `1 - 1 / m`. Each charter decides
  on its own replacement by its own rule, and some charter keeps itself.
- `in_proportion_agree`: when every household holds the same part of the claims as of the
  labour, and patience and curvature are the same, everybody ranks the charters the same
  way. The best one stands under any constitution.
- `charter_witness`: yearly numbers and real shocks, two households, three charters: votes by
  claims, votes by work, and votes by claims with a larger levy. The first two lead to
  different economies: at the first date the whole levy falls on wages under the first
  and on claims under the second. One household, one vote, and two thirds to carry.

## NEGATIVE

- `small_quota_NEGATIVE`: for every number `m ≥ 2` of options and every quota from zero to
  below `1 - 1 / m`, there are `m` voters with one vote each and finite worths under which
  each option is beaten by another. So `1 - 1 / m` can't be lowered in the theorem that
  reads worths only. The worths here are given numbers. Whether the core itself can
  bring such worths is OPEN.

## Limits

- The choice is made once, before the first date. Changing the voting rule later is not here.
- The first constitution is given in `charter_stands`. `charter_keeps_itself` does without one,
  for charters with the same weights.
- Where a charter has several outcomes, one is picked for each, and which charter stands
  may depend on the pick.
- To stand is not to win: that a charter beats all others is not claimed.
- Voters who are indifferent do not vote for a change.
- The other limits are those of `complete_no_last_date`.
-/

namespace CompleteLoopConstitution

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk CompleteLoopRepairTree
  CompleteLoopRepairInfinite CompleteLoopVoteTreeHouse CompleteLoopVoteTree
  CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange CompleteLoopVoteNode CompleteLoopVoteTreeCut
  CompleteLoopNodeRange CompleteLoopVoteTreeJoin CompleteLoopOneOutcome CrraGeneralSigma
open VotingRulesOnMenu (VotingRule)
open CompleteLoopTreeRangeInfinite (ich ipar_ich crraE crraE_eq)

universe u

/-! ## Options, worths and a rule that decides -/

section Menu

variable {I M : Type*} [Fintype I] [DecidableEq I]

/-- Option `m'` beats option `m` under the rule `R` at shares `x`: some group that is
decisive under `R` is better off under `m'`, member by member. This is
`VotingRulesOnMenu.Beats` for options of any kind. -/
def BeatsBy (R : VotingRule I) (x : I → ℝ) (v : M → I → ℝ) (m' m : M) : Prop :=
  ∃ G : Finset I, VotingPower.Decisive (R.weights x) R.quota G ∧ ∀ i ∈ G, v m i < v m' i

/-- On the menu of constitutions of the base it is the base's `Beats`. -/
theorem beatsBy_beats (R : VotingRule I)
    (v : ComputeConstitutionalAmendments.Constitution → I → ℝ) (x : I → ℝ)
    (c' c : ComputeConstitutionalAmendments.Constitution) :
    BeatsBy R x v c' c ↔ VotingRulesOnMenu.Beats R v x c' c := Iff.rfl

/-- **Somebody is in every group (PROVED).** Take `m` groups, one for each option, each decisive
at the same weights with a quota of at least `1 - 1 / m`. Then one person is in all of
them. Each group leaves out less than one part in `m` of the votes. -/
theorem in_every_group [Fintype M] [Nonempty M] {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) {q : M → ℝ}
    (hq : ∀ m, 1 - 1 / (Fintype.card M : ℝ) ≤ q m) {G : M → Finset I}
    (hG : ∀ m, VotingPower.Decisive w (q m) (G m)) : ∃ i, ∀ m, i ∈ G m := by
  classical
  by_contra hno
  push Not at hno
  choose out hout using hno
  set n : ℝ := (Fintype.card M : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  set T := VotingPower.weight w univ with hT
  have hT0 : 0 ≤ T := sum_nonneg fun i _ => hw i
  -- what each group has, summed over the groups
  have h1 : n * ((1 - 1 / n) * T) < ∑ m, VotingPower.weight w (G m) := by
    have h2 : ∑ _m : M, (1 - 1 / n) * T = n * ((1 - 1 / n) * T) := by
      rw [sum_const, card_univ, nsmul_eq_mul]
    rw [← h2]
    exact sum_lt_sum_of_nonempty univ_nonempty fun m _ =>
      (mul_le_mul_of_nonneg_right (hq m) hT0).trans_lt (hG m)
  -- each person is missing from one group at least
  have h3 : ∑ m, VotingPower.weight w (G m) ≤ (n - 1) * T := by
    have h4 : ∀ m, VotingPower.weight w (G m) = ∑ i, if i ∈ G m then w i else 0 := fun m => by
      unfold VotingPower.weight; rw [sum_ite_mem, univ_inter]
    rw [sum_congr rfl fun m _ => h4 m, sum_comm, hT]
    unfold VotingPower.weight
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have h5 : ∑ m, (if i ∈ G m then w i else 0) ≤ ∑ m, (w i - if m = out i then w i else 0) :=
      sum_le_sum fun m _ => by
        by_cases hm : m = out i
        · rw [ite_eq_right (by rw [hm]; exact hout i), ite_eq_left hm, sub_self]
        · rw [ite_eq_right hm, sub_zero]; split_ifs
          · exact le_rfl
          · exact hw i
    refine h5.trans (le_of_eq ?_)
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_eq' univ (out i),
      ite_eq_left (mem_univ _)]
    ring
  have h6 : n * ((1 - 1 / n) * T) = (n - 1) * T := by field_simp
  linarith

/-- **Some option stands when each decides on its own replacement (PROVED).** All rules use the
same weights, and each quota is at least `1 - 1 / m` for `m` options. -/
theorem some_stands [Fintype M] [Nonempty M] {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) {R : M → VotingRule I}
    (hR : ∀ m m', (R m).weights x = (R m').weights x)
    (hq : ∀ m, 1 - 1 / (Fintype.card M : ℝ) ≤ (R m).quota) (v : M → I → ℝ) :
    ∃ m, ∀ m', ¬ BeatsBy (R m) x v m' m := by
  by_contra hno
  push Not at hno
  choose g G hG hg using hno
  obtain ⟨m0⟩ := ‹Nonempty M›
  have : Nonempty M := ⟨m0⟩
  obtain ⟨i, hi⟩ := in_every_group (w := (R m0).weights x) ((R m0).weights_nonneg x hx) hq
    (G := G) fun m => by rw [hR m0 m]; exact hG m
  obtain ⟨m, -, hm⟩ := exists_max_image univ (fun m => v m i) univ_nonempty
  exact absurd (hg m i (hi m)) (not_lt.2 (hm (g m) (mem_univ _)))

/-- **NEGATIVE: a smaller quota is not enough.** For every number `n + 2` of options and every
quota from zero to below `1 - 1 / (n + 2)`: `n + 2` voters with equal shares, and worths
under which each option is beaten by the next one. Voter `j` ranks the options in a
circle that starts at `j`. -/
theorem small_quota_NEGATIVE (n : ℕ) {q : ℝ} (hq : q < 1 - 1 / ((n : ℝ) + 2)) :
    ∃ v : Fin (n + 2) → Fin (n + 2) → ℝ, ∀ k, BeatsBy (VotingRulesOnMenu.supermajorityRule q)
      (fun _ => 1 / ((n : ℝ) + 2)) v (k + 1) k := by
  classical
  refine ⟨fun k j => ((k - j : Fin (n + 2)) : ℕ), fun k => ⟨univ.erase (k + 1), ?_, fun j hj => ?_⟩⟩
  · show q * ∑ _i : Fin (n + 2), 1 / ((n : ℝ) + 2) < ∑ _i ∈ univ.erase (k + 1), 1 / ((n : ℝ) + 2)
    have h0 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    rw [sum_const, sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
      nsmul_eq_mul, nsmul_eq_mul]
    have h1 : ((n + 2 : ℕ) : ℝ) * (1 / ((n : ℝ) + 2)) = 1 := by push_cast; field_simp
    have h2 : ((n + 2 - 1 : ℕ) : ℝ) * (1 / ((n : ℝ) + 2)) = 1 - 1 / ((n : ℝ) + 2) := by
      rw [show n + 2 - 1 = n + 1 from rfl]; push_cast; field_simp; ring
    rw [h1, h2, mul_one]; exact hq
  · have hne : k - j ≠ Fin.last (n + 1) := fun h => by
      refine (mem_erase.1 hj).1 ?_
      have h1 : k - j + 1 = 0 := by rw [h]; exact Fin.last_add_one _
      have h2 : k + 1 - j = 0 := by rw [add_sub_right_comm]; exact h1
      exact (sub_eq_zero.1 h2).symm
    have h3 : k + 1 - j = k - j + 1 := add_sub_right_comm k 1 j
    show (((k - j : Fin (n + 2)) : ℕ) : ℝ) < ((k + 1 - j : Fin (n + 2)) : ℕ)
    rw [h3, Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 hne)]
    push_cast; linarith

end Menu

/-! ## The worth of an endless future is a number -/

section Worth

variable {S : Type u} [Fintype S] {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] {W : VInf S I κ J} {lbar c : ℝ} {k : ℕ}

/-- The value to depth `N` is a bounded sum less a loss that only grows. -/
theorem value_loss {r : IHist S → ℝ} {y : I → IHist S → ℝ} {j : I} {p : IHist S → ℝ}
    (hσ : 1 < W.σ j) (hpos : ∀ n, 0 < cN (W.house c) r y j p n) (N : ℕ) :
    valN (atNum (W.house c) r y) 0 j p N = (dsum N ((W.house c).π j)
      - dsum N fun n => (W.house c).π j n * cN (W.house c) r y j p n ^ (1 - W.σ j))
        / (W.σ j - 1) := by
  have h1 : W.σ j - 1 ≠ 0 := by linarith
  unfold valN dsum
  rw [← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun h _ => ?_
  show (W.house c).π j _ * crraE (W.σ j) (cN (W.house c) r y j p _) = _
  rw [crraE_eq (hpos _)]
  unfold crraUtility
  rw [← neg_div_neg_eq, neg_sub, neg_sub]
  ring

/-- **The worth of a best plan is a finite number (PROVED).** At returns of at least `1 - δ` and
incomes of at least `yl`, with `yl > 0` for a household that works, let a plan catch up with
every plan that keeps the limits. Then its value to depth `N` tends to a number.
Curvature is above one, so utility has a top, and `safe_plan` gives a floor. -/
theorem worth_of_best (b : VoteBase W.toVData lbar) (h : InfOK W lbar k) {r : IHist S → ℝ}
    {y : I → IHist S → ℝ} {j : I} {p : IHist S → ℝ} {yl : ℝ} (hyl : 0 < W.ℓ j → 0 < yl)
    (hyl0 : 0 ≤ yl) (hj : 0 < W.ℓ j ∨ W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1)
    (hr : ∀ n, 1 - W.P.δ ≤ r n) (hy : ∀ n, yl ≤ y j n)
    (hpos : ∀ n, 0 < cN (W.house c) r y j p n)
    (hbest : ∀ b', Limits (W.house c) j b' → (∀ n, 0 < cN (W.house c) r y j b' n) → ∀ ε > 0,
      ∀ᶠ N in atTop, valN (atNum (W.house c) r y) 0 j b' N
        ≤ valN (atNum (W.house c) r y) 0 j p N + ε) :
    ∃ v, Tendsto (valN (atNum (W.house c) r y) 0 j p) atTop (𝓝 v) := by
  have hσ := b.σ_gt_one j
  have hs : 0 < W.σ j - 1 := by linarith
  have hπ : ∀ n, 0 < (W.house c).π j n := fun n => mul_pos (pow_pos (b.reg.β_pos j) _) (h.pr_pos n)
  obtain ⟨pl, low, Q, hp1, hp2, hp3, hp4⟩ := safe_plan b h c hyl hyl0 hj
  have hcl : ∀ n, low n ≤ cN (W.house c) r y j pl n := fun n => hp3 n _ _ (hr n) (hy n)
  have hpp : ∀ n, 0 < cN (W.house c) r y j pl n := fun n => (hp2 n).trans_le (hcl n)
  obtain ⟨Q1, hQ1⟩ := disc_sum (chance_of h) (b.reg.β_pos j) (b.β_lt_one j)
  set loss := fun (p' : IHist S → ℝ) (N : ℕ) =>
    dsum N fun n => (W.house c).π j n * cN (W.house c) r y j p' n ^ (1 - W.σ j) with hloss
  have hnn : ∀ n, 0 ≤ (W.house c).π j n * low n ^ (1 - W.σ j) := fun n =>
    mul_nonneg (hπ n).le (Real.rpow_nonneg (hp2 n).le _)
  have hup : ∀ N, loss pl N ≤ Q := fun N => by
    refine (dsum_mono' (fun n => ?_) N).trans (dsum_le_lim hnn hp4 N)
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (hp2 n) (hcl n) (by linarith)) (hπ n).le
  have hmono : Monotone (loss p) := dsum_mono fun n =>
    mul_nonneg (hπ n).le (Real.rpow_nonneg (hpos n).le _)
  have hbd : ∀ N, loss p N ≤ Q + (W.σ j - 1) := fun N => by
    obtain ⟨N1, h1, h2⟩ := ((hbest pl hp1 hpp 1 one_pos).and (eventually_ge_atTop N)).exists
    rw [value_loss hσ hpp, value_loss hσ hpos] at h1
    have h3 : (dsum N1 ((W.house c).π j) - loss pl N1) / (W.σ j - 1)
        ≤ (dsum N1 ((W.house c).π j) - loss p N1) / (W.σ j - 1) + 1 := h1
    rw [div_add_one hs.ne', div_le_div_iff_of_pos_right hs] at h3
    linarith [hmono h2, hup N1]
  obtain ⟨L, hL⟩ : ∃ L, Tendsto (loss p) atTop (𝓝 L) :=
    ⟨_, tendsto_atTop_ciSup hmono ⟨_, by rintro _ ⟨N, rfl⟩; exact hbd N⟩⟩
  refine ⟨(Q1 - L) / (W.σ j - 1), ?_⟩
  have h5 : (valN (atNum (W.house c) r y) 0 j p) = fun N =>
      (dsum N ((W.house c).π j) - loss p N) / (W.σ j - 1) := funext fun N => value_loss hσ hpos N
  rw [h5]
  exact (hQ1.sub hL).div_const _

end Worth

/-! ## Charters -/

section Charters

variable {St : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- **A charter**: who has how many votes and how many carry, the range of the split of the
levy on the ballot, and the rule that sets the levy after each history. -/
structure Charter (St : Type u) (I : Type*) [Fintype I] [DecidableEq I] where
  rule : VotingRule I
  tlo : ℝ
  thi : ℝ
  levy : LevyRule St

/-- The economy `D` under a charter. People and technology stay as they are. -/
def Charter.on (g : Charter St I) (D : VData I κ J) : VData I κ J :=
  { D with rule := g.rule, tlo := g.tlo, thi := g.thi }

variable [Fintype St] (e : St → Disturbance) (x0 : InstitutionalState) (P : List St → St → ℝ)
  (D : VData I κ J) (u lbar : ℝ) (k : ℕ)

/-- **The fixed limits that every charter keeps.** They are not voted on. -/
structure Within (g : Charter St I) : Prop where
  base : VoteBase (g.on D) lbar
  levies : ∀ n : IHist St, (levyAt e x0 g.levy (ihl n) : ℝ) * u ≤ lbar
  rows : ∀ n, row (itree St) (fun n => switchAt e x0 g.levy (ihl n)) n ≤ k

/-- **An outcome of a charter**: a complete vote equilibrium with no last date, with capital
and capacity in bands. -/
structure Outcome (g : Charter St I) (c : ℝ) (z : Plan (IHist St)) (a : I → IHist St → ℝ) :
    Prop where
  loop : Complete e x0 g.levy P (g.on D) u c z a
  floor : 0 < c
  capital : ∃ m0 M, 0 < m0 ∧ ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M
  compute : ∃ ch, ∀ n, c ≤ z n 1 ∧ z n 1 ≤ ch

/-- What household `j` gets from its plan to depth `N`, under a charter. -/
noncomputable def valueTo (g : Charter St I) (c : ℝ) (z : Plan (IHist St)) (a : I → IHist St → ℝ)
    (j : I) (N : ℕ) : ℝ :=
  valN ((onTree e x0 g.levy P (g.on D) u).at c z ((onTree e x0 g.levy P (g.on D) u).y c z)) 0 j
    (a j) N

/-- The worth of an outcome for each household: its discounted expected utility over the
endless future. -/
def IsWorth (g : Charter St I) (c : ℝ) (z : Plan (IHist St)) (a : I → IHist St → ℝ) (v : I → ℝ) :
    Prop := ∀ j, Tendsto (valueTo e x0 P D u g c z a j) atTop (𝓝 (v j))

variable {e x0 P D u lbar k} {g : Charter St I} {c : ℝ} {z : Plan (IHist St)}
  {a : I → IHist St → ℝ}

/-- **Every allowed charter has an outcome (PROVED).** -/
theorem has_outcome [DecidableEq St] [Nonempty St] [Nonempty I] (hg : Within e x0 D u lbar k g)
    (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1) (hu : 0 ≤ u)
    (hx0 : InstitutionalViability x0) (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1) :
    ∃ c z a, Outcome e x0 P D u g c z a := by
  obtain ⟨m0, M, cT, ch, z, a, h1, h2, h3, h4, h5⟩ :=
    complete_no_last_date (D := g.on D) hg.base hj hu hx0 hP hP1 hg.levies hg.rows
  exact ⟨cT, z, a, h3, h2, ⟨m0, M, h1, h4⟩, ⟨ch, h5⟩⟩

/-- Claims return at least what does not wear out. -/
theorem outcome_return (hg : Within e x0 D u lbar k g) (h : Outcome e x0 P D u g c z a)
    (n : IHist St) : 1 - D.P.δ ≤ (onTree e x0 g.levy P (g.on D) u).r c z n := by
  have hl : NodeLinks ((onTree e x0 g.levy P (g.on D) u).full c) z a n := (h.loop.chain n).1
  have hK := hl.owned.1
  have hY : 0 < yN ((onTree e x0 g.levy P (g.on D) u).full c) plain z n :=
    hg.base.mreg.Y_pos hl.room hK
  show _ ≤ capI _ plain z n / kN _ plain z n
  rw [le_div_iff₀ hK]
  have h1 := mul_pos hl.covers.1 hY
  have h2 := hl.capacity.2.1
  show (1 - D.P.δ) * kN ((onTree e x0 g.levy P (g.on D) u).full c) plain z n
    ≤ (_ - z n 2 * _) * yN _ plain z n + (rnN _ plain z n - iN _ plain z n)
      + (1 - D.P.δ) * kN _ plain z n
  linarith

/-- **In every outcome of an allowed charter, each household has a worth that is a finite
number (PROVED).** -/
theorem outcome_worth (hg : Within e x0 D u lbar k g)
    (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1) (hu : 0 ≤ u)
    (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1) (h : Outcome e x0 P D u g c z a) :
    ∃ v, IsWorth e x0 P D u g c z a v := by
  have hok : InfOK (onTree e x0 g.levy P (g.on D) u) lbar k :=
    onTree_ok hu hP hP1 hg.levies hg.rows
  have hv := h.loop.votes
  obtain ⟨m0, M, hm, hB⟩ := h.capital
  obtain ⟨ch, hC⟩ := h.compute
  have key : ∀ j, ∃ v, Tendsto (valueTo e x0 P D u g c z a j) atTop (𝓝 v) := fun j => by
    have hw : ∀ n, 0 < wgN ((onTree e x0 g.levy P (g.on D) u).full c) plain z n := fun n =>
      ((h.loop.chain n).1 : NodeLinks ((onTree e x0 g.levy P (g.on D) u).full c) z a n).covers.2
    obtain ⟨yl, h1, h2, h3⟩ : ∃ yl : ℝ, (0 < D.ℓ j → 0 < yl) ∧ 0 ≤ yl ∧
        ∀ n, yl ≤ (onTree e x0 g.levy P (g.on D) u).y c z j n := by
      rcases (hg.base.ℓ_nonneg j).lt_or_eq with hl | hl
      · obtain ⟨yl, h1, h2⟩ := CompleteLoopAmendForever.income_floor hg.base hok hm h.floor
          hv.split_mem (fun n => (hB n).1) (fun n => (hC n).1) j hl
        exact ⟨yl, fun _ => h1, h1.le, h2⟩
      · exact ⟨0, fun h' => absurd hl.symm (ne_of_gt h'), le_rfl, fun n =>
          mul_nonneg (hg.base.ℓ_nonneg j) (hw n).le⟩
    exact worth_of_best hg.base hok h1 h2 (hj j)
      (fun n => outcome_return (D := D) hg h n) h3 (hv.pos j) (hv.best j)
  choose v hv using key
  exact ⟨v, hv⟩

/-- **Some charter stands (PROVED).** A finite menu of `m` charters, all within the fixed
limits. Each has an outcome with no last date. Pick any outcome for each. Every
household's worth there is a finite number. The first constitution `R`, with a quota of
at least `1 - 1 / m`, compares them at the first shares. Then some charter is beaten by no
other. -/
theorem charter_stands {M : Type*} [Fintype M] [Nonempty M] [DecidableEq St] [Nonempty St]
    [Nonempty I] {g : M → Charter St I} (hg : ∀ m, Within e x0 D u lbar k (g m))
    (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1) (hu : 0 ≤ u)
    (hx0 : InstitutionalViability x0) (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    {R : VotingRule I} (hR : 1 - 1 / (Fintype.card M : ℝ) ≤ R.quota) :
    (∀ m, ∃ c z a, Outcome e x0 P D u (g m) c z a) ∧
    ∀ (c : M → ℝ) (z : M → Plan (IHist St)) (a : M → I → IHist St → ℝ),
      (∀ m, Outcome e x0 P D u (g m) (c m) (z m) (a m)) →
      ∃ v : M → I → ℝ, (∀ m, IsWorth e x0 P D u (g m) (c m) (z m) (a m) (v m)) ∧
        ∃ m, ∀ m', ¬ BeatsBy R D.x0 v m' m := by
  refine ⟨fun m => has_outcome (hg m) hj hu hx0 hP hP1, fun c z a ho => ?_⟩
  choose v hv using fun m => outcome_worth (hg m) hj hu hP hP1 (ho m)
  obtain ⟨m0⟩ := ‹Nonempty M›
  have : Nonempty M := ⟨m0⟩
  exact ⟨v, hv, some_stands (hg m0).base.x0_nonneg (R := fun _ => R) (fun _ _ => rfl)
    (fun _ => hR) v⟩

/-- **Some charter keeps itself (PROVED).** No constitution comes from outside. The `m` charters
give votes the same weights, and each has a quota of at least `1 - 1 / m`. Each decides by
its own rule whether another takes its place. Whatever outcome is picked for each,
some charter is not replaced. -/
theorem charter_keeps_itself {M : Type*} [Fintype M] [Nonempty M] {g : M → Charter St I}
    (hg : ∀ m, Within e x0 D u lbar k (g m))
    (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1) (hu : 0 ≤ u)
    (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hw : ∀ m m', (g m).rule.weights D.x0 = (g m').rule.weights D.x0)
    (hq : ∀ m, 1 - 1 / (Fintype.card M : ℝ) ≤ (g m).rule.quota)
    {c : M → ℝ} {z : M → Plan (IHist St)} {a : M → I → IHist St → ℝ}
    (ho : ∀ m, Outcome e x0 P D u (g m) (c m) (z m) (a m)) :
    ∃ v : M → I → ℝ, (∀ m, IsWorth e x0 P D u (g m) (c m) (z m) (a m) (v m)) ∧
      ∃ m, ∀ m', ¬ BeatsBy (g m).rule D.x0 v m' m := by
  choose v hv using fun m => outcome_worth (hg m) hj hu hP hP1 (ho m)
  obtain ⟨m0⟩ := ‹Nonempty M›
  have : Nonempty M := ⟨m0⟩
  exact ⟨v, hv, some_stands (hg m0).base.x0_nonneg (R := fun m => (g m).rule) hw hq v⟩

/-! ## People in proportion agree -/

/-- Claims, dues and consumption are in proportion to labour, when people start so. -/
theorem in_proportion_consumption (hg : Within e x0 D u lbar k g) (hA : InProportion D) (hu : 0 ≤ u)
    (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1) [Nonempty St]
    (h : Outcome e x0 P D u g c z a) :
    ∃ C : IHist St → ℝ, ∀ j n, cN ((onTree e x0 g.levy P (g.on D) u).house c)
      ((onTree e x0 g.levy P (g.on D) u).r c z) ((onTree e x0 g.levy P (g.on D) u).y c z) j (a j) n
        = D.ℓ j * C n := by
  set W := onTree e x0 g.levy P (g.on D) u with hW
  have hok : InfOK W lbar k := onTree_ok hu hP hP1 hg.levies hg.rows
  have hA' : InProportion W.toVData := ⟨hA.β, hA.σ, hA.own⟩
  have h1 := alike_share (W := W) hg.base hok hA' h.loop.votes
  refine ⟨fun n => W.r c z n * kN (W.full c) plain z n + wgN (W.full c) plain z n - z n 0,
    fun j n => ?_⟩
  obtain ⟨s⟩ := ‹Nonempty St›
  have h2 : a j n = D.ℓ j * z n 0 := by
    have h3 := h1 (ich n s) j
    have h4 : ain (W.house c) j (a j) (ich n s) = a j n := by
      unfold ain; rw [show (W.house c).tr.par (ich n s) = some n from ipar_ich n s]
    have h5 : kN (W.full c) plain z (ich n s) = z n 0 := by
      unfold kN; rw [show (W.full c).tr.par (ich n s) = some n from ipar_ich n s]; rfl
    rwa [h4, h5] at h3
  show W.r c z n * ain (W.house c) j (a j) n + D.ℓ j * wgN (W.full c) plain z n - a j n = _
  rw [h1, h2]
  show W.r c z n * (D.ℓ j * _) + _ - _ = _
  ring

/-- **People in proportion agree on the charter (PROVED).** Everybody has the same patience and
curvature and starts with the same part of the claims as of the labour. Then one charter
is best for every household, whatever outcome is picked for each, and it stands under any
constitution with a quota from zero up. -/
theorem in_proportion_agree {M : Type*} [Fintype M] [Nonempty M] [Nonempty St] [Nonempty I]
    {g : M → Charter St I} (hg : ∀ m, Within e x0 D u lbar k (g m)) (hA : InProportion D)
    (hu : 0 ≤ u) (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    {c : M → ℝ} {z : M → Plan (IHist St)} {a : M → I → IHist St → ℝ}
    (ho : ∀ m, Outcome e x0 P D u (g m) (c m) (z m) (a m)) :
    ∃ v : M → I → ℝ, (∀ m, IsWorth e x0 P D u (g m) (c m) (z m) (a m) (v m)) ∧
      ∃ m, (∀ m' j, v m' j ≤ v m j) ∧
        ∀ R : VotingRule I, 0 ≤ R.quota → ∀ m', ¬ BeatsBy R D.x0 v m' m := by
  obtain ⟨m0⟩ := ‹Nonempty M›
  have : Nonempty M := ⟨m0⟩
  have hℓ : ∀ j, 0 < D.ℓ j := fun j =>
    ((hg m0).base.able j).elim id fun h => lt_of_lt_of_eq h (hA.own j)
  choose v hv using fun m => outcome_worth (hg m) (fun j => Or.inl (hℓ j)) hu hP hP1 (ho m)
  choose C hC using fun m => in_proportion_consumption (hg m) hA hu hP hP1 (ho m)
  obtain ⟨i⟩ := ‹Nonempty I›
  have hσ := (hg m0).base.σ_gt_one
  -- the loss of `j` is that of `i`, scaled by a factor that no charter moves
  have hval : ∀ m j N, valueTo e x0 P D u (g m) (c m) (z m) (a m) j N
      = (dsum N ((onTree e x0 (g m).levy P ((g m).on D) u).house (c m) |>.π j)
        - D.ℓ j ^ (1 - D.σ j) * dsum N fun n =>
          ((onTree e x0 (g m).levy P ((g m).on D) u).house (c m)).π j n * C m n ^ (1 - D.σ j))
          / (D.σ j - 1) := fun m j N => by
    have hpos := (ho m).loop.votes.pos j
    refine (value_loss (W := onTree e x0 (g m).levy P ((g m).on D) u) (hσ j) hpos N).trans ?_
    congr 2
    rw [← dsum_cmul]
    refine dsum_congr fun n _ => ?_
    have h1 : 0 < C m n := by
      have := hpos n; rw [hC m j n] at this
      exact (mul_pos_iff_of_pos_left (hℓ j)).1 this
    rw [hC m j n]
    show _ * (D.ℓ j * C m n) ^ (1 - D.σ j) = _
    rw [Real.mul_rpow (hℓ j).le h1.le]; ring
  have hsame : ∀ m m' j, v m' i ≤ v m i → v m' j ≤ v m j := fun m m' j hle => by
    have hs : ∀ j, 0 < D.σ j - 1 := fun j =>
      sub_pos.2 (hσ j)
    have hdiff : ∀ j', Tendsto (fun N => (D.σ j' - 1) / D.ℓ j' ^ (1 - D.σ j')
        * (valueTo e x0 P D u (g m) (c m) (z m) (a m) j' N
          - valueTo e x0 P D u (g m') (c m') (z m') (a m') j' N)) atTop
        (𝓝 ((D.σ j' - 1) / D.ℓ j' ^ (1 - D.σ j') * (v m j' - v m' j'))) := fun j' =>
      ((hv m j').sub (hv m' j')).const_mul _
    have heq : ∀ j' N, (D.σ j' - 1) / D.ℓ j' ^ (1 - D.σ j')
        * (valueTo e x0 P D u (g m) (c m) (z m) (a m) j' N
          - valueTo e x0 P D u (g m') (c m') (z m') (a m') j' N)
        = dsum N (fun n => D.P.β j' ^ n.1 * histProb P (ihl n) * C m' n ^ (1 - D.σ j'))
          - dsum N fun n => D.P.β j' ^ n.1 * histProb P (ihl n) * C m n ^ (1 - D.σ j') :=
      fun j' N => by
        have h1 := (Real.rpow_pos_of_pos (hℓ j') (1 - D.σ j')).ne'
        have h2 := (hs j').ne'
        rw [hval, hval]
        change (D.σ j' - 1) / D.ℓ j' ^ (1 - D.σ j')
          * ((dsum N (fun n => D.P.β j' ^ n.1 * histProb P (ihl n))
              - D.ℓ j' ^ (1 - D.σ j') * dsum N fun n =>
                D.P.β j' ^ n.1 * histProb P (ihl n) * C m n ^ (1 - D.σ j')) / (D.σ j' - 1)
            - (dsum N (fun n => D.P.β j' ^ n.1 * histProb P (ihl n))
              - D.ℓ j' ^ (1 - D.σ j') * dsum N fun n =>
                D.P.β j' ^ n.1 * histProb P (ihl n) * C m' n ^ (1 - D.σ j')) / (D.σ j' - 1)) = _
        field_simp
        ring
    have hlim := tendsto_nhds_unique ((hdiff j).congr fun N => heq j N)
      ((hdiff i).congr fun N => by rw [heq i N, hA.β i j, hA.σ i j])
    have h3 : 0 < (D.σ j - 1) / D.ℓ j ^ (1 - D.σ j) :=
      div_pos (hs j) (Real.rpow_pos_of_pos (hℓ j) _)
    have h4 : 0 < (D.σ i - 1) / D.ℓ i ^ (1 - D.σ i) :=
      div_pos (hs i) (Real.rpow_pos_of_pos (hℓ i) _)
    have h5 := mul_nonneg h4.le (sub_nonneg.2 hle)
    rw [← hlim] at h5
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h5 h3)
  obtain ⟨m, -, hm⟩ := exists_max_image univ (fun m => v m i) univ_nonempty
  have hall : ∀ m' j, v m' j ≤ v m j := fun m' j => hsame m m' j (hm m' (mem_univ _))
  refine ⟨v, hv, m, hall, fun R hR m' ⟨G, hG, hg'⟩ => ?_⟩
  rcases G.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
  · have h1 : 0 ≤ R.quota * ∑ i, R.weights D.x0 i := mul_nonneg hR
      (sum_nonneg fun i _ => R.weights_nonneg _ (hg m0).base.x0_nonneg i)
    have h2 : R.quota * ∑ i, R.weights D.x0 i < 0 := by
      simpa [VotingPower.Decisive, VotingPower.weight] using hG
    linarith
  · exact absurd (hg' j hj) (not_lt.2 (hall m' j))

/-! ## What the voting rule decides at the first date -/

omit [Fintype St] in
/-- The first node of the tree of all histories. -/
def root : IHist St := ⟨0, Fin.elim0⟩

/-- **The voting rule moves the split at the first date (PROVED).** One household can carry a
vote alone at the first shares, there is a levy, and it holds more of the claims than of the
labour. Then the split is the lowest on the ballot: the levy falls on wages as far as the
ballot allows. If it holds less of the claims than of the labour, it is the highest. -/
theorem first_split [Nonempty St] (hg : Within e x0 D u lbar k g) (hu : 0 ≤ u)
    (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1) (h : Outcome e x0 P D u g c z a) {i : I}
    (hi : VotingPower.Decisive (g.rule.weights D.x0) g.rule.quota {i})
    (hl : 0 < (levyAt e x0 g.levy (ihl (root (St := St))) : ℝ) * u) :
    (D.ℓ i < D.x0 i → z root 2 = g.tlo) ∧ (D.x0 i < D.ℓ i → z root 2 = g.thi) := by
  set W := onTree e x0 g.levy P (g.on D) u with hW
  have hok : InfOK W lbar k := onTree_ok hu hP hP1 hg.levies hg.rows
  have hn : NodeLinks (W.full c) z a root := (h.loop.chain root).1
  have hx : xN (W.full c) plain z a root = D.x0 := by
    funext j
    show D.x0 j * D.P.K0 / D.P.K0 = _
    exact mul_div_cancel_right₀ _ hg.base.reg.K0_pos.ne'
  have hm := h.loop.votes.split_mem root
  have hG : VotingPower.Decisive (W.rule.weights (xN (W.full c) plain z a root)) W.rule.quota {i} := by
    rw [hx]; exact hi
  have key : ∀ τ ∈ Set.Icc g.tlo g.thi, ¬ 0 < (τ - z root 2) * (D.ℓ i - D.x0 i) := fun τ hτ hc =>
    CompleteLoopOutcomes.split_moves_NEGATIVE (W := W) hg.base hok hn.owned.1 hn.room hl hτ hG
      (fun j hj => by rw [mem_singleton.1 hj, hx]; exact hc) h.loop.votes
  refine ⟨fun hlt => ?_, fun hlt => ?_⟩
  · by_contra hne
    have h1 : g.tlo < z root 2 := lt_of_le_of_ne hm.1 (Ne.symm hne)
    exact key g.tlo ⟨le_rfl, hg.base.tlo_le⟩ (mul_pos_of_neg_of_neg (by linarith) (by linarith))
  · by_contra hne
    have h1 : z root 2 < g.thi := lt_of_le_of_ne hm.2 hne
    exact key g.thi ⟨hg.base.tlo_le, le_rfl⟩ (mul_pos (by linarith) (by linarith))

end Charters

/-! ## Witness at yearly numbers -/

section Witness

open CompleteLoopTreeRangeWitness (shock cutP)
open CompleteLoopVoteTreeWitness (yearD yearD_base)
open CompleteLoopAmend (Keeps)
open CompleteLoopRepairLedger (tightRule canonical_tight)
open CompleteLoopRepairTree (raiseRule)

/-- Two households. The first has three quarters of the claims and a quarter of the labour,
and the second the other way round. Yearly numbers. -/
noncomputable def mixD : VData (Fin 2) (Fin 1) (Fin 1) :=
  { yearD with x0 := ![3 / 4, 1 / 4], ℓ := ![1 / 4, 3 / 4] }

theorem mixD_base (r : VotingRule (Fin 2)) (hq : 1 / 2 ≤ r.quota)
    (hc : ∀ j, Continuous fun x => r.weights x j) :
    VoteBase { mixD with rule := r, tlo := 0, thi := 1 } (1 / 50) :=
  { yearD_base with
    ℓ_nonneg := fun j => by fin_cases j <;> norm_num [mixD]
    ℓ_sum := by simp [mixD, Fin.sum_univ_two]; norm_num
    x0_nonneg := fun j => by fin_cases j <;> norm_num [mixD]
    x0_sum := by simp [mixD, Fin.sum_univ_two]; norm_num
    able := fun j => Or.inl (by fin_cases j <;> norm_num [mixD])
    quota := hq
    weights_cont := hc }

/-- Votes by work: a household has as many votes as it has labour, and more than half carry. -/
noncomputable def workRule : VotingRule (Fin 2) where
  weights := fun _ => ![1 / 4, 3 / 4]
  quota := 1 / 2
  weights_nonneg := fun _ _ i => by fin_cases i <;> norm_num

/-- One household, one vote, and more than two thirds carry. -/
noncomputable def headRule : VotingRule (Fin 2) where
  weights := fun _ _ => 1
  quota := 2 / 3
  weights_nonneg := fun _ _ _ => zero_le_one

/-- Three charters: votes by claims, votes by work, and votes by claims with a larger levy
while financing is open. The whole split of the levy is on the ballot. -/
noncomputable def threeCharters : Fin 3 → Charter Bool (Fin 2) :=
  ![⟨VotingRulesOnMenu.majorityRule, 0, 1, tightRule canonicalInstitutionalState⟩,
    ⟨workRule, 0, 1, tightRule canonicalInstitutionalState⟩,
    ⟨VotingRulesOnMenu.majorityRule, 0, 1, raiseRule 150 200⟩]

theorem three_within (m : Fin 3) : Within shock canonicalInstitutionalState mixD (1 / 10000)
    (1 / 50) 1 (threeCharters m) := by
  have hP : ∀ (h : List Bool) s, 0 < cutP h s := fun _ s => by cases s <;> norm_num [cutP]
  have hA := canonical_tight.2
  have key : ∀ lo ≤ 200, (raiseRule lo 200 : LevyRule Bool) ∈
      Keeps (adminCost canonicalInstitutionalState) 200 := fun lo hl h x => by
    rw [hA]
    unfold raiseRule
    split_ifs with hx
    · exact ⟨le_rfl, fun _ => le_rfl⟩
    · exact ⟨hl, fun h => absurd h hx⟩
  have hk : (threeCharters m).levy ∈ Keeps (adminCost canonicalInstitutionalState) 200 := by
    fin_cases m
    exacts [key 100 (by norm_num), key 100 (by norm_num), key 150 (by norm_num)]
  refine ⟨?_, fun n => ?_, CompleteLoopAmendForever.keeps_row canonical_institutional_viability
    (fun s => by cases s <;> decide) hP hk⟩
  · fin_cases m
    · exact mixD_base _ le_rfl fun j => continuous_apply j
    · exact mixD_base _ le_rfl fun _ => continuous_const
    · exact mixD_base _ le_rfl fun j => continuous_apply j
  · have h1 : (levyAt shock canonicalInstitutionalState (threeCharters m).levy (ihl n) : ℝ) ≤ 200 := by
      exact_mod_cast (hk _ _).1
    linarith

/-- **Witness (PROVED).** Yearly numbers, a cut with chance `1/4` after every history, two
households and three charters. Each charter has an outcome with no last date. In every
outcome of the first, the whole levy falls on wages at the first date, and in every
outcome of the second it falls on claims. Whatever outcome is picked for each, every
household has a finite worth under each charter, and under one household, one vote and
two thirds to carry, some charter is beaten by no other. -/
theorem charter_witness :
    (∀ m, ∃ c z a, Outcome shock canonicalInstitutionalState cutP mixD (1 / 10000)
      (threeCharters m) c z a) ∧
    ∀ (c : Fin 3 → ℝ) (z : Fin 3 → Plan (IHist Bool)) (a : Fin 3 → Fin 2 → IHist Bool → ℝ),
      (∀ m, Outcome shock canonicalInstitutionalState cutP mixD (1 / 10000)
        (threeCharters m) (c m) (z m) (a m)) →
      z 0 root 2 = 0 ∧ z 1 root 2 = 1 ∧
      ∃ v : Fin 3 → Fin 2 → ℝ, (∀ m, IsWorth shock canonicalInstitutionalState cutP mixD
          (1 / 10000) (threeCharters m) (c m) (z m) (a m) (v m)) ∧
        ∃ m, ∀ m', ¬ BeatsBy headRule mixD.x0 v m' m := by
  have hP : ∀ (h : List Bool) s, 0 < cutP h s := fun _ s => by cases s <;> norm_num [cutP]
  have hP1 : ∀ h : List Bool, ∑ s, cutP h s = 1 := fun _ => by norm_num [cutP]
  obtain ⟨h1, h2⟩ := charter_stands (M := Fin 3) three_within
    (fun j => Or.inl (by fin_cases j <;> norm_num [mixD])) (by norm_num)
    canonical_institutional_viability hP hP1 (R := headRule) (by norm_num [headRule])
  refine ⟨h1, fun c z a ho => ⟨?_, ?_, h2 c z a ho⟩⟩
  · have hl : 0 < (levyAt shock canonicalInstitutionalState (threeCharters 0).levy
        (ihl (root (St := Bool))) : ℝ) * (1 / 10000) := by
      have : 0 < levyAt shock canonicalInstitutionalState (threeCharters 0).levy
          (ihl (root (St := Bool))) := by
        rw [show (threeCharters 0).levy = tightRule canonicalInstitutionalState from rfl]
        unfold levyAt tightRule raiseRule
        rw [canonical_tight.2]; split_ifs <;> norm_num
      exact mul_pos (by exact_mod_cast this) (by norm_num)
    refine (first_split (three_within 0) (by norm_num) hP hP1 (ho 0) (i := 0) ?_ hl).1
      (by norm_num [mixD])
    norm_num [VotingPower.Decisive, VotingPower.weight, threeCharters,
      VotingRulesOnMenu.majorityRule, mixD, Fin.sum_univ_two]
  · have hl : 0 < (levyAt shock canonicalInstitutionalState (threeCharters 1).levy
        (ihl (root (St := Bool))) : ℝ) * (1 / 10000) := by
      have : 0 < levyAt shock canonicalInstitutionalState (threeCharters 1).levy
          (ihl (root (St := Bool))) := by
        rw [show (threeCharters 1).levy = tightRule canonicalInstitutionalState from rfl]
        unfold levyAt tightRule raiseRule
        rw [canonical_tight.2]; split_ifs <;> norm_num
      exact mul_pos (by exact_mod_cast this) (by norm_num)
    refine (first_split (three_within 1) (by norm_num) hP hP1 (ho 1) (i := 1) ?_ hl).2
      (by norm_num [mixD])
    norm_num [VotingPower.Decisive, VotingPower.weight, threeCharters, workRule, Fin.sum_univ_two]

end Witness

end CompleteLoopConstitution

#print axioms CompleteLoopConstitution.beatsBy_beats
#print axioms CompleteLoopConstitution.in_every_group
#print axioms CompleteLoopConstitution.some_stands
#print axioms CompleteLoopConstitution.small_quota_NEGATIVE
#print axioms CompleteLoopConstitution.value_loss
#print axioms CompleteLoopConstitution.worth_of_best
#print axioms CompleteLoopConstitution.has_outcome
#print axioms CompleteLoopConstitution.outcome_return
#print axioms CompleteLoopConstitution.outcome_worth
#print axioms CompleteLoopConstitution.charter_stands
#print axioms CompleteLoopConstitution.charter_keeps_itself
#print axioms CompleteLoopConstitution.in_proportion_consumption
#print axioms CompleteLoopConstitution.in_proportion_agree
#print axioms CompleteLoopConstitution.first_split
#print axioms CompleteLoopConstitution.mixD_base
#print axioms CompleteLoopConstitution.three_within
#print axioms CompleteLoopConstitution.charter_witness
