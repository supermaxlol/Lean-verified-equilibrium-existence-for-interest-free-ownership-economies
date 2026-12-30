/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreForesight
import CompleteLoopRulePath

/-!
# Two vote dates on the voting rule: why "change now and undo later" fails

`CoreForesight` holds one vote on the voting rule at the first date, while voters foresee every later vote on the levy. That left open what happens when people also foresee a **second vote on the voting rule itself** at a later date `T`. A majority today might accept an immediate loss if it could undo the charter change at date `T`, or might postpone a change to date `T`.

Here the rule is voted at date `0` and voted again at any later date `T`.

## PROVED

For arbitrary shock trees, bounded closures and any node-varying schedule of voting rules:

- `above_stays_withRules`: `CoreAboveStays.above_stays` holds even when the voting rule changes arbitrarily from node to node and history to history. At every node of every outcome keeping `NodeLinks`, the upper class `G` holds strictly more claims than its share of work, and everyone outside `G` holds strictly less.
- `twoRules_exists`: for every date `T` and every valid pair of charters `(r0, r1)` (`r0` before `T`, `r1` from `T` on), an infinite-horizon vote equilibrium exists with shocks and closures.
- `no_undo_claims_at_T`: if votes by claims (`majorityRule`) are adopted at date `0`, then in **every** equilibrium of `twoRules W T majorityRule r1` (for any continuation rule `r1`), `G` puts the levy on work at every date before `T` and still holds strictly more than half of all claims at every node of date `T`. No coalition outside `G` (including the head-majority `univ \ G`) is decisive under `majorityRule` at date `T` to vote the rule back.
- `no_undo_heads_at_T`: symmetrically, if votes by heads (`headsRule I`) are adopted at date `0`, then in **every** equilibrium of `twoRules W T (headsRule I) r1`, `univ \ G` puts the levy on claims before `T`, and no subset of `G` is decisive under `headsRule I` at date `T` to vote the rule back.

At yearly numbers, for every second vote date `T` and any levy up to 0.2% of output (`0 < lam ≤ 1 / 500`):

- `two_votes_keep_heads_rule`: in the town that starts with votes by heads:
  1. Keeping votes by heads at date `0` reaches date `T` at the settled rest `(K, x0)`, where a date-`T` motion to switch to votes by claims fails under full continuation foresight (`LifeLossFrom T` for both small owners `{1, 2}`).
  2. Switching to votes by claims at date `0` leaves household `0` with strictly more than half of all claims at date `T` in every outcome (`no_undo_claims_at_T`), so `{1, 2}` cannot undo the switch at date `T`; and keeping votes by claims from `T` on inflicts `LifeLoss` from date `0` on both `{1, 2}`, so those who gain are not decisive at date `0`.
- `two_votes_keep_claims_rule`: the mirror theorem in the town that starts with votes by claims. Keeping votes by claims at date `0` defeats switching to heads at date `T` (`LifeLossFrom T` for household `0`), while switching to heads at date `0` leaves `{1, 2}` decisive by heads at date `T` (`no_undo_heads_at_T`, so household `0` cannot undo it alone) and keeping heads from `T` on inflicts `LifeLoss` on household `0` from date `0`.

## NEGATIVE

- `promise_overturned_at_T_NEGATIVE`: why repeated voting differs from binding later voters. At a 1% levy (`CoreLockCost`), **all three** households eat strictly more at rest when the levy is on work (`τ = 0`) than when it is on claims (`τ = 1`). Yet in **every** outcome keeping `NodeLinks` of `twoRules (townW r0 K' q') T r0 (headsRule (Fin 3))`, as soon as `headsRule` governs from date `T` onward, every levy vote at date `t ≥ T` puts the levy back on claims (`z n 2 = 1`), overturning `τ = 0`.

## Prior literature

Self-stable voting constitutions in abstract social choice go back to Barbera and Jackson (2004). Long-run incidence of capital taxation goes back to Judd (1985) and Chamley (1986). What is added here is two-date constitutional persistence inside a dynamic productive-ownership equilibrium where endogenous claim accumulation determines who holds decisive voting weight at the second constitutional vote.

## Limits

- At date `T` along an off-equilibrium switch (`r0 ≠ start`), `no_undo_claims_at_T` and `no_undo_heads_at_T` prove that the old majority loses decisive power to undo the switch on its own, and that keeping `r0` forever inflicts `LifeLoss` at date `0`. A non-stationary continuation comparison at date `T` from an arbitrary off-rest capital `K_T ≠ K` is not needed for loss of decisiveness and is **OPEN**.
- A self-expiring charter trial written into law at date `0` (where date-`T` voters are forbidden to keep `r0`) is a commitment device rather than a free date-`T` re-vote, and stays **OPEN**.
- As in `CoreForesight`, the foresight bounds cover `0 < lam ≤ 1 / 500` in a certain future with open financing, one patience and one curvature; `above_stays_withRules` and `no_undo_*_at_T` hold with real shocks and closures for any levy up to `lbar`.
-/

namespace CoreLaterVotes

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopRationed CompleteLoopTree CompleteLoopTreeInf
  CompleteLoopNodeRange CompleteLoopVoteTreeHouse CompleteLoopVoteTree CompleteLoopVoteTreeRange CompleteLoopVoteNode CompleteLoopVoteTreeCut
  CrraGeneralSigma CorePriceWhenShut CoreRuleKeepsItself CoreFirstCharter CoreAboveStays CoreBothKeep CoreLockCost CoreForesight
open CompleteLoopLongShareWorkers (still)
open CompleteLoopLongShare (at' at_eq)
open CorePartPrices (eatN)
open VotingRulesOnMenu (VotingRule majorityRule)

universe u

/-! ## Changing voting rules do not break class order -/

/-- A voting rule with quota `2`, under which no coalition is decisive on a nonempty electorate. Used only to read `VInf.Alloc` through `CoreAboveStays`. -/
def quietRule (I : Type*) [Fintype I] [DecidableEq I] : VotingRule I where
  weights := fun _ _ => 1
  quota := 2
  weights_nonneg := fun _ _ _ => zero_le_one

theorem quietRule_not_decisive {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] (x : I → ℝ) (G : Finset I) :
    ¬ VotingPower.Decisive ((quietRule I).weights x) (quietRule I).quota G := by
  unfold VotingPower.Decisive VotingPower.weight quietRule
  dsimp only
  rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one, card_univ]
  have h1 : (G.card : ℝ) ≤ Fintype.card I := by exact_mod_cast card_le_univ G
  have h2 : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  linarith

section AnyRules

variable {S : Type u} [Fintype S] {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- The economy `W` with plain labour and ballot limits, and a node-by-node schedule `rl` of voting rules. -/
def withRules (W : VInf S I κ J) (rl : IHist S → VotingRule I)
    (hq : ∀ n, 1 / 2 ≤ (rl n).quota) (hc : ∀ n j, Continuous fun x => (rl n).weights x j) : VInf S I κ J :=
  { W.toVData with
    lam := W.lam
    kap := W.kap
    pr := W.pr
    rl := rl
    keep :=
      { nodeData_same W.ℓ W.tlo W.thi W.rule (itree S) W.kap with
        quota := fun _ n => hq n
        cont := fun _ n j => hc n j } }

theorem withRules_ok {W : VInf S I κ J} {lbar : ℝ} {k : ℕ} (ho : InfOK W lbar k)
    (rl : IHist S → VotingRule I) (hq : ∀ n, 1 / 2 ≤ (rl n).quota) (hc : ∀ n j, Continuous fun x => (rl n).weights x j) :
    InfOK (withRules W rl hq hc) lbar k :=
  ⟨ho.lam_nonneg, ho.lam_le, ho.open_or, ho.rows, ho.pr_pos, ho.pr_root, ho.pr_sum⟩

/-- Every equilibrium of `withRules` is an equilibrium under `quietRule`, because household budgets, capital and compute do not read `rl`. -/
theorem alloc_to_quiet [Nonempty I] {W : VInf S I κ J} {rl : IHist S → VotingRule I}
    {hq : ∀ n, 1 / 2 ≤ (rl n).quota} {hc : ∀ n j, Continuous fun x => (rl n).weights x j}
    {c : ℝ} {z : Plan (IHist S)} {a : I → IHist S → ℝ}
    (hv : (withRules W rl hq hc).VoteEq c z a) :
    (charter W (quietRule I)).VoteEq c z a where
  limits := hv.limits
  pos := hv.pos
  best := hv.best
  clear := hv.clear
  build := hv.build
  split_mem := hv.split_mem
  share_mem := hv.share_mem
  split_unbeaten := fun _ _ _ ⟨G, hG, _⟩ => quietRule_not_decisive _ G hG
  invest_unbeaten := fun _ _ _ ⟨G, hG, _⟩ => quietRule_not_decisive _ G hG

/-- `NodeLinks` reads technology, preferences, labour, ballot limits and chances, not the voting rules `rule` or `rl`. -/
omit [Fintype S] in
theorem nodeLinks_withRules {W : VInf S I κ J} {rl : IHist S → VotingRule I}
    {hq : ∀ n, 1 / 2 ≤ (rl n).quota} {hc : ∀ n j, Continuous fun x => (rl n).weights x j}
    {r : VotingRule I} {c : ℝ} {z : Plan (IHist S)} {a : I → IHist S → ℝ} {n : IHist S} :
    NodeLinks ((withRules W rl hq hc).full c) z a n ↔ NodeLinks ((charter W r).full c) z a n :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩⟩

/-- **Who is above stays above under any schedule of voting rules (PROVED).** Real shocks, closures and no debt. -/
theorem above_stays_withRules [Nonempty S] {W : VInf S I κ J} {lbar c : ℝ} {k : ℕ} {G : Finset I}
    {rl : IHist S → VotingRule I} {hq : ∀ n, 1 / 2 ≤ (rl n).quota} {hc : ∀ n j, Continuous fun x => (rl n).weights x j}
    {z : Plan (IHist S)} {a : I → IHist S → ℝ}
    (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hv : (withRules W rl hq hc).VoteEq c z a)
    (hl : ∀ n, NodeLinks ((withRules W rl hq hc).full c) z a n)
    (hC : Classes W.toVData G) (n : IHist S) :
    (∀ i ∈ G, W.ℓ i < xN ((withRules W rl hq hc).full c) plain z a n i) ∧
      ∀ j ∉ G, xN ((withRules W rl hq hc).full c) plain z a n j < W.ℓ j := by
  have : Nonempty I := ⟨hC.some_in.choose⟩
  obtain ⟨bQ, hoQ⟩ := CoreAboveStays.under b ho (r := quietRule I) (by norm_num : (1 / 2 : ℝ) ≤ 2) (fun _ => continuous_const)
  have hC' : Classes (charter W (quietRule I)).toVData G :=
    ⟨hC.works, hC.β, hC.σ, hC.inside, hC.apart, hC.some_in, hC.some_out⟩
  exact CoreAboveStays.above_stays bQ hoQ (alloc_to_quiet hv) (fun m => nodeLinks_withRules.1 (hl m)) hC' n

/-- At any node governed by claims (`majorityRule`), `G` holds more than half of all claims, puts the levy on work, and blocks every coalition disjoint from `G`. -/
theorem claims_at_node [Nonempty S] {W : VInf S I κ J} {lbar c : ℝ} {k : ℕ} {G : Finset I}
    {rl : IHist S → VotingRule I} {hq : ∀ n, 1 / 2 ≤ (rl n).quota} {hc : ∀ n j, Continuous fun x => (rl n).weights x j}
    {z : Plan (IHist S)} {a : I → IHist S → ℝ}
    (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hv : (withRules W rl hq hc).VoteEq c z a)
    (hl : ∀ n, NodeLinks ((withRules W rl hq hc).full c) z a n)
    (hC : Classes W.toVData G) (hw : 1 / 2 ≤ ∑ i ∈ G, W.ℓ i)
    {n : IHist S} (hr : rl n = majorityRule) :
    1 / 2 < ∑ i ∈ G, xN ((withRules W rl hq hc).full c) plain z a n i ∧
      (0 < W.lam n → z n 2 = W.tlo) ∧
      ∀ H : Finset I, Disjoint H G →
        ¬ VotingPower.Decisive ((rl n).weights (xN ((withRules W rl hq hc).full c) plain z a n)) (rl n).quota H := by
  set W' := withRules W rl hq hc
  obtain ⟨h1, -⟩ := above_stays_withRules b ho hv hl hC n
  have hmaj : 1 / 2 < ∑ i ∈ G, xN (W'.full c) plain z a n i := hw.trans_lt (sum_lt_sum_of_nonempty hC.some_in h1)
  have hsum : ∑ j, xN (W'.full c) plain z a n j = 1 := by
    unfold xN; rw [← sum_div, (hl n).owned.2, div_self (hl n).owned.1.ne']
  have hnn : ∀ j, 0 ≤ xN (W'.full c) plain z a n j := fun j =>
    div_nonneg (CoreReads.ain_nonneg (W := W') (c := c) b (fun m => (hv.limits j m).1) n) (hl n).owned.1.le
  have hdecG : VotingPower.Decisive ((rl n).weights (xN (W'.full c) plain z a n)) (rl n).quota G := by
    rw [hr]
    show 1 / 2 * ∑ j, xN (W'.full c) plain z a n j < ∑ j ∈ G, xN (W'.full c) plain z a n j
    rw [hsum]; linarith
  refine ⟨hmaj, fun hlam => ?_, fun H hdisj hdecH => ?_⟩
  · by_contra hne
    have h3 : z n 2 ∈ Set.Icc W.tlo W.thi := hv.split_mem n
    have h4 : W.tlo < z n 2 := lt_of_le_of_ne h3.1 (Ne.symm hne)
    refine hv.split_unbeaten n W.tlo ⟨le_rfl, h3.1.trans h3.2⟩ ⟨G, hdecG, fun i hi =>
      CoreBrokenPromise.gain_split (W := W') b (withRules_ok ho rl hq hc) hv (hl n).owned.1 (hl n).room hlam ?_⟩
    show 0 < (W.tlo - z n 2) * (W.ℓ i - xN (W'.full c) plain z a n i)
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith [h1 i hi])
  · exact VotingPower.quota_proper (fun i => (rl n).weights_nonneg _ hnn i) (hq n) hdisj ⟨hdecH, hdecG⟩

/-- At any node governed by heads (`headsRule I`), `univ \ G` puts the levy on claims and blocks every subset of `G`. -/
theorem heads_at_node [Nonempty S] {W : VInf S I κ J} {lbar c : ℝ} {k : ℕ} {G : Finset I}
    {rl : IHist S → VotingRule I} {hq : ∀ n, 1 / 2 ≤ (rl n).quota} {hc : ∀ n j, Continuous fun x => (rl n).weights x j}
    {z : Plan (IHist S)} {a : I → IHist S → ℝ}
    (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hv : (withRules W rl hq hc).VoteEq c z a)
    (hl : ∀ n, NodeLinks ((withRules W rl hq hc).full c) z a n)
    (hC : Classes W.toVData G) (hm : 2 * G.card < Fintype.card I)
    {n : IHist S} (hr : rl n = headsRule I) :
    (0 < W.lam n → z n 2 = W.thi) ∧
      ∀ H : Finset I, H ⊆ G →
        ¬ VotingPower.Decisive ((rl n).weights (xN ((withRules W rl hq hc).full c) plain z a n)) (rl n).quota H := by
  classical
  set W' := withRules W rl hq hc
  obtain ⟨-, h2⟩ := above_stays_withRules b ho hv hl hC n
  have hdecOut : VotingPower.Decisive ((rl n).weights (xN (W'.full c) plain z a n)) (rl n).quota (univ \ G) := by
    rw [hr]
    show 1 / 2 * ∑ _j : I, (1 : ℝ) < ∑ _j ∈ univ \ G, (1 : ℝ)
    rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one, card_univ,
      card_sdiff_of_subset (subset_univ G), card_univ, Nat.cast_sub (card_le_univ G)]
    have : 2 * (G.card : ℝ) < Fintype.card I := by exact_mod_cast hm
    linarith
  refine ⟨fun hlam => ?_, fun H hsub hdecH => ?_⟩
  · by_contra hne
    have h3 : z n 2 ∈ Set.Icc W.tlo W.thi := hv.split_mem n
    have h4 : z n 2 < W.thi := lt_of_le_of_ne h3.2 hne
    refine hv.split_unbeaten n W.thi ⟨h3.1.trans h3.2, le_rfl⟩ ⟨univ \ G, hdecOut, fun j hj =>
      CoreBrokenPromise.gain_split (W := W') b (withRules_ok ho rl hq hc) hv (hl n).owned.1 (hl n).room hlam ?_⟩
    show 0 < (W.thi - z n 2) * (W.ℓ j - xN (W'.full c) plain z a n j)
    exact mul_pos (by linarith) (by linarith [h2 j (mem_sdiff.1 hj).2])
  · have hdisj : Disjoint H (univ \ G) := disjoint_sdiff_self_right.mono_left hsub
    have hnn : ∀ i, 0 ≤ (rl n).weights (xN (W'.full c) plain z a n) i := by
      rw [hr]; exact fun _ => zero_le_one
    exact VotingPower.quota_proper hnn (hq n) hdisj ⟨hdecH, hdecOut⟩

/-! ## Dated two-vote charter economies -/

/-- Charter `r0` before date `T`, and charter `r1` from date `T` onward. -/
def twoRules (W : VInf S I κ J) (T : ℕ) (r0 r1 : VotingRule I)
    (hq0 : 1 / 2 ≤ r0.quota) (hc0 : ∀ j, Continuous fun x => r0.weights x j)
    (hq1 : 1 / 2 ≤ r1.quota) (hc1 : ∀ j, Continuous fun x => r1.weights x j) : VInf S I κ J :=
  withRules W (CompleteLoopRulePath.dated T r0 r1)
    (fun n => by unfold CompleteLoopRulePath.dated; split_ifs <;> assumption)
    (fun n j => by unfold CompleteLoopRulePath.dated; split_ifs <;> [exact hc0 j; exact hc1 j])

/-- **Every dated pair of charters has an infinite-horizon outcome (PROVED).** -/
theorem twoRules_exists [Nonempty S] [DecidableEq S] {W : VInf S I κ J} {lbar : ℝ} {k : ℕ} {G : Finset I}
    (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (hC : Classes W.toVData G)
    (T : ℕ) (r0 r1 : VotingRule I)
    (hq0 : 1 / 2 ≤ r0.quota) (hc0 : ∀ j, Continuous fun x => r0.weights x j)
    (hq1 : 1 / 2 ≤ r1.quota) (hc1 : ∀ j, Continuous fun x => r1.weights x j) :
    ∃ c z a, (twoRules W T r0 r1 hq0 hc0 hq1 hc1).VoteEq c z a ∧
      ∀ n, NodeLinks ((twoRules W T r0 r1 hq0 hc0 hq1 hc1).full c) z a n := by
  have : Nonempty I := ⟨hC.some_in.choose⟩
  set W' := twoRules W T r0 r1 hq0 hc0 hq1 hc1
  have ho' : InfOK W' lbar k := withRules_ok ho _ _ _
  obtain ⟨m0, M, c, ch, z, a, h1, h2, hv, h3, h4, hfull, hzB⟩ :=
    vote_equilibrium_no_last_date (W := W') b ho' fun j => Or.inl (hC.works j)
  exact ⟨c, z, a, hv, fun n => (CompleteLoopWitness.links_of_vote (W := W') b ho'.lam_nonneg ho'.lam_le hv h1 h2 h3 (fun n => (h4 n).1) hfull hzB n).1⟩

/-- **Why switching to votes by claims at date `0` cannot be undone by the head-majority at date `T` (PROVED).**
In every equilibrium of `twoRules W T majorityRule r1`, `G` puts the levy on work before `T` and still holds strictly more than half of all claims at every node of date `T`, so no coalition disjoint from `G` is decisive under `majorityRule` at date `T`. -/
theorem no_undo_claims_at_T [Nonempty S] {W : VInf S I κ J} {lbar c : ℝ} {k : ℕ} {G : Finset I}
    {r1 : VotingRule I} {hq1 : 1 / 2 ≤ r1.quota} {hc1 : ∀ j, Continuous fun x => r1.weights x j}
    {T : ℕ} {z : Plan (IHist S)} {a : I → IHist S → ℝ}
    (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hv : (twoRules W T majorityRule r1 le_rfl (fun j => continuous_apply j) hq1 hc1).VoteEq c z a)
    (hl : ∀ n, NodeLinks ((twoRules W T majorityRule r1 le_rfl (fun j => continuous_apply j) hq1 hc1).full c) z a n)
    (hC : Classes W.toVData G) (hw : 1 / 2 ≤ ∑ i ∈ G, W.ℓ i) :
    (∀ n : IHist S, n.1 < T → 0 < W.lam n → z n 2 = W.tlo) ∧
      ∀ n : IHist S, n.1 = T →
        1 / 2 < ∑ i ∈ G, xN ((twoRules W T majorityRule r1 le_rfl (fun j => continuous_apply j) hq1 hc1).full c) plain z a n i ∧
        ∀ H : Finset I, Disjoint H G →
          ¬ VotingPower.Decisive ((majorityRule (I := I)).weights (xN ((twoRules W T majorityRule r1 le_rfl (fun j => continuous_apply j) hq1 hc1).full c) plain z a n)) (majorityRule (I := I)).quota H := by
  refine ⟨fun n hn hlam => ?_, fun n hn => ?_⟩
  · exact (claims_at_node b ho hv hl hC hw (show CompleteLoopRulePath.dated T majorityRule r1 n = majorityRule from ite_eq_left hn)).2.1 hlam
  · obtain ⟨h1, -⟩ := above_stays_withRules b ho hv hl hC n
    set W' := twoRules W T majorityRule r1 le_rfl (fun j => continuous_apply j) hq1 hc1
    have hmaj : 1 / 2 < ∑ i ∈ G, xN (W'.full c) plain z a n i := hw.trans_lt (sum_lt_sum_of_nonempty hC.some_in h1)
    have hsum : ∑ j, xN (W'.full c) plain z a n j = 1 := by
      unfold xN; rw [← sum_div, (hl n).owned.2, div_self (hl n).owned.1.ne']
    have hnn : ∀ j, 0 ≤ xN (W'.full c) plain z a n j := fun j =>
      div_nonneg (CoreReads.ain_nonneg (W := W') (c := c) b (fun m => (hv.limits j m).1) n) (hl n).owned.1.le
    have hdecG : VotingPower.Decisive ((majorityRule (I := I)).weights (xN (W'.full c) plain z a n)) (majorityRule (I := I)).quota G := by
      show 1 / 2 * ∑ j, xN (W'.full c) plain z a n j < ∑ j ∈ G, xN (W'.full c) plain z a n j
      rw [hsum]; linarith
    exact ⟨hmaj, fun H hdisj hdecH =>
      VotingPower.quota_proper (fun i => (majorityRule (I := I)).weights_nonneg _ hnn i) (le_rfl : (1 / 2 : ℝ) ≤ (majorityRule (I := I)).quota) hdisj ⟨hdecH, hdecG⟩⟩

/-- **Why switching to votes by heads at date `0` cannot be undone by the rich class `G` at date `T` (PROVED).** -/
theorem no_undo_heads_at_T [Nonempty S] {W : VInf S I κ J} {lbar c : ℝ} {k : ℕ} {G : Finset I}
    {r1 : VotingRule I} {hq1 : 1 / 2 ≤ r1.quota} {hc1 : ∀ j, Continuous fun x => r1.weights x j}
    {T : ℕ} {z : Plan (IHist S)} {a : I → IHist S → ℝ}
    (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hv : (twoRules W T (headsRule I) r1 le_rfl (fun _ => continuous_const) hq1 hc1).VoteEq c z a)
    (hl : ∀ n, NodeLinks ((twoRules W T (headsRule I) r1 le_rfl (fun _ => continuous_const) hq1 hc1).full c) z a n)
    (hC : Classes W.toVData G) (hm : 2 * G.card < Fintype.card I) :
    (∀ n : IHist S, n.1 < T → 0 < W.lam n → z n 2 = W.thi) ∧
      ∀ H : Finset I, H ⊆ G →
        ¬ VotingPower.Decisive ((headsRule I).weights (fun _ => 0)) (headsRule I).quota H := by
  classical
  refine ⟨fun n hn hlam => (heads_at_node b ho hv hl hC hm (show CompleteLoopRulePath.dated T (headsRule I) r1 n = headsRule I from ite_eq_left hn)).1 hlam,
    fun H hsub hdecH => ?_⟩
  have hdecOut : VotingPower.Decisive ((headsRule I).weights (fun _ => 0)) (headsRule I).quota (univ \ G) := by
    show 1 / 2 * ∑ _j : I, (1 : ℝ) < ∑ _j ∈ univ \ G, (1 : ℝ)
    rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one, card_univ,
      card_sdiff_of_subset (subset_univ G), card_univ, Nat.cast_sub (card_le_univ G)]
    have : 2 * (G.card : ℝ) < Fintype.card I := by exact_mod_cast hm
    linarith
  exact VotingPower.quota_proper (fun _ => zero_le_one) (le_rfl : (1 / 2 : ℝ) ≤ (headsRule I).quota)
    (disjoint_sdiff_self_right.mono_left hsub) ⟨hdecH, hdecOut⟩

end AnyRules

/-! ## Continuation foresight from date `T` and two-date constitutional persistence -/

section TwoVotes

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- Discounted lifetime loss evaluated at date `T` over continuation horizons `N`, discounted back to date `0` by `β ^ T`. -/
def LifeLossFrom (W : VInf Unit I κ J) (c : ℝ) (z : Plan (IHist Unit)) (a : I → IHist Unit → ℝ)
    (W' : VInf Unit I κ J) (c' : ℝ) (z' : Plan (IHist Unit)) (a' : I → IHist Unit → ℝ) (T : ℕ) (j : I) : Prop :=
  ∃ η > 0, ∀ᶠ N in atTop,
    W.P.β j ^ T * valN (W'.at c' z' (W'.y c' z')) 0 j (a' j) N + η
      ≤ W.P.β j ^ T * valN (W.at c z (W.y c z)) 0 j (a j) N

/-- Discounted lifetime gain evaluated at date `T` over continuation horizons `N`, discounted back to date `0` by `β ^ T`. -/
def LifeGainFrom (W : VInf Unit I κ J) (c : ℝ) (z : Plan (IHist Unit)) (a : I → IHist Unit → ℝ)
    (W' : VInf Unit I κ J) (c' : ℝ) (z' : Plan (IHist Unit)) (a' : I → IHist Unit → ℝ) (T : ℕ) (j : I) : Prop :=
  ∃ η > 0, ∃ᶠ N in atTop,
    W.P.β j ^ T * valN (W.at c z (W.y c z)) 0 j (a j) N + η
      ≤ W.P.β j ^ T * valN (W'.at c' z' (W'.y c' z')) 0 j (a' j) N

theorem LifeLossFrom.no_gain {W W' : VInf Unit I κ J} {c c' : ℝ} {z z' : Plan (IHist Unit)} {a a' : I → IHist Unit → ℝ} {T : ℕ} {j : I}
    (h : LifeLossFrom W c z a W' c' z' a' T j) : ¬ LifeGainFrom W c z a W' c' z' a' T j := by
  rintro ⟨η, h1, h2⟩
  obtain ⟨η', h3, h4⟩ := h
  obtain ⟨N, h5, h6⟩ := (h2.and_eventually h4).exists
  linarith

theorem lifeLossFrom_iff {W W' : VInf Unit I κ J} {c c' : ℝ} {z z' : Plan (IHist Unit)} {a a' : I → IHist Unit → ℝ}
    {T : ℕ} {j : I} (hβ : 0 < W.P.β j) :
    LifeLossFrom W c z a W' c' z' a' T j ↔ LifeLoss W c z a W' c' z' a' j := by
  have hp : 0 < W.P.β j ^ T := pow_pos hβ T
  constructor
  · rintro ⟨η, hη, hev⟩
    refine ⟨η / W.P.β j ^ T, div_pos hη hp, hev.mono fun N hN => ?_⟩
    rw [le_iff_lt_or_eq] at hN ⊢
    have : (valN (W'.at c' z' (W'.y c' z')) 0 j (a' j) N + η / W.P.β j ^ T) * W.P.β j ^ T
        ≤ valN (W.at c z (W.y c z)) 0 j (a j) N * W.P.β j ^ T := by
      rw [add_mul, div_mul_cancel₀ _ hp.ne']; linarith [(le_iff_lt_or_eq.2 hN)]
    exact le_iff_lt_or_eq.1 (le_of_mul_le_mul_right this hp)
  · rintro ⟨η, hη, hev⟩
    refine ⟨W.P.β j ^ T * η, mul_pos hp hη, hev.mono fun N hN => ?_⟩
    have := mul_le_mul_of_nonneg_left hN hp.le
    linarith

theorem lifeGainFrom_iff {W W' : VInf Unit I κ J} {c c' : ℝ} {z z' : Plan (IHist Unit)} {a a' : I → IHist Unit → ℝ}
    {T : ℕ} {j : I} (hβ : 0 < W.P.β j) :
    LifeGainFrom W c z a W' c' z' a' T j ↔ LifeGain W c z a W' c' z' a' j := by
  have hp : 0 < W.P.β j ^ T := pow_pos hβ T
  constructor
  · rintro ⟨η, hη, hfr⟩
    refine ⟨η / W.P.β j ^ T, div_pos hη hp, hfr.mono fun N hN => ?_⟩
    have : (valN (W.at c z (W.y c z)) 0 j (a j) N + η / W.P.β j ^ T) * W.P.β j ^ T
        ≤ valN (W'.at c' z' (W'.y c' z')) 0 j (a' j) N * W.P.β j ^ T := by
      rw [add_mul, div_mul_cancel₀ _ hp.ne']; linarith
    exact le_of_mul_le_mul_right this hp
  · rintro ⟨η, hη, hfr⟩
    refine ⟨W.P.β j ^ T * η, mul_pos hp hη, hfr.mono fun N hN => ?_⟩
    have := mul_le_mul_of_nonneg_left hN hp.le
    linarith

/-- In a `Steady` setting, every outcome of `twoRules` with `c ≤ capTot W.P` satisfies `NodeLinks` at every node. -/
theorem twoRules_steady_links {W : VInf Unit I κ J} {lbar lam Kb e c : ℝ} {k T : ℕ}
    {r0 r1 : VotingRule I} {hq0 : 1 / 2 ≤ r0.quota} {hc0 : ∀ j, Continuous fun x => r0.weights x j}
    {hq1 : 1 / 2 ≤ r1.quota} {hc1 : ∀ j, Continuous fun x => r1.weights x j}
    {z : Plan (IHist Unit)} {a : I → IHist Unit → ℝ}
    (S : Steady W lbar k lam Kb e) (hc : c ≤ capTot W.P)
    (hv : (twoRules W T r0 r1 hq0 hc0 hq1 hc1).VoteEq c z a) (n : IHist Unit) :
    NodeLinks ((twoRules W T r0 r1 hq0 hc0 hq1 hc1).full c) z a n := by
  have : Nonempty I := by
    by_contra hn
    have := not_nonempty_iff.1 hn
    have := S.base.ℓ_sum
    simp at this
  have SQ := S.charter (r := quietRule I) (by norm_num : (1 / 2 : ℝ) ≤ 2) (fun _ => continuous_const)
  exact nodeLinks_withRules.2 (SQ.links hc (alloc_to_quiet hv) n)

/-- **Two foreseen vote dates keep votes by heads in place (PROVED).**
For every second vote date `T` and any levy `0 < lam ≤ 1 / 500`:
1. Keeping `headsRule` at date `0` rests at `(K, x0)` up to date `T`, and at date `T` a motion to switch to `majorityRule` fails under continuation foresight (`LifeLossFrom T` for both small owners `{1, 2}`).
2. Switching to `majorityRule` at date `0` (`twoRules W T majorityRule r1`) leaves household `0` with strictly more than half of all claims at date `T` in every outcome (`c' ≤ q`), so `{1, 2}` are not decisive under `majorityRule` at date `T` to undo the switch; and keeping `majorityRule` forever inflicts `LifeLoss` from date `0` on both `{1, 2}`, so gainers are not decisive at date `0`. -/
theorem two_votes_keep_heads_rule {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1 / 500) (T : ℕ) :
    ∃ K q : ℝ, 0 < K ∧ 0 < q ∧
      let W := smallW (headsRule (Fin 3)) K q lam
      let z := still K q 1
      let a : Fin 3 → IHist Unit → ℝ := fun j _ => W.x0 j * K
      VoteBase W.toVData (1 / 50) ∧ W.VoteEq q z a ∧
      (∃ c' z' a', c' ≤ q ∧ (charter W majorityRule).VoteEq c' z' a') ∧
      (∀ c' ≤ q, ∀ z' a', (charter W majorityRule).VoteEq c' z' a' →
        (∀ n, z' n 2 = 0) ∧
        (∀ j, j ≠ 0 → LifeLoss W q z a (charter W majorityRule) c' z' a' j ∧
          LifeLossFrom W q z a (charter W majorityRule) c' z' a' T j) ∧
        ¬ VotingPower.Decisive (W.rule.weights W.x0) W.rule.quota
            (@Finset.filter _ (fun j => LifeGain W q z a (charter W majorityRule) c' z' a' j) (Classical.decPred _) univ) ∧
        ¬ VotingPower.Decisive (W.rule.weights W.x0) W.rule.quota
            (@Finset.filter _ (fun j => LifeGainFrom W q z a (charter W majorityRule) c' z' a' T j) (Classical.decPred _) univ)) ∧
      ∀ (r1 : VotingRule (Fin 3)) (hq1 : 1 / 2 ≤ r1.quota) (hc1 : ∀ j, Continuous fun x => r1.weights x j)
        (c' : ℝ), c' ≤ q → ∀ z' a',
        (twoRules W T majorityRule r1 le_rfl (fun j => continuous_apply j) hq1 hc1).VoteEq c' z' a' →
          1 / 2 < xN ((twoRules W T majorityRule r1 le_rfl (fun j => continuous_apply j) hq1 hc1).full c') plain z' a' (at' T) 0 ∧
          ¬ VotingPower.Decisive ((majorityRule (I := Fin 3)).weights (xN ((twoRules W T majorityRule r1 le_rfl (fun j => continuous_apply j) hq1 hc1).full c') plain z' a' (at' T)))
              (majorityRule (I := Fin 3)).quota ({1, 2} : Finset (Fin 3)) := by
  classical
  obtain ⟨K, q, Kb, hK, hq, S, hcq, hv, hall⟩ := heads_path h0 h1
  set W := smallW (headsRule (Fin 3)) K q lam
  have S' := S.charter (r := majorityRule) le_rfl (fun j => continuous_apply j)
  obtain ⟨c1, z1, a1, vc1, vv1⟩ := path_exists S'
  have hC : Classes W.toVData ({0} : Finset (Fin 3)) := small_classes (headsRule (Fin 3)) K q lam
  refine ⟨K, q, hK, hq, S.base, hv, ⟨c1, z1, a1, vc1.trans hcq.le, vv1⟩, fun c' hc' z' a' h' => ?_,
    fun r1 hq1 hc1 c' hc' z' a' h2 => ?_⟩
  · have hl := S'.links (hc'.trans hcq.ge) h'
    have hC' : Classes (charter W majorityRule).toVData ({0} : Finset (Fin 3)) :=
      ⟨hC.works, hC.β, hC.σ, hC.inside, hC.apart, hC.some_in, hC.some_out⟩
    have hs : ∀ n, z' n 2 = 0 := fun n =>
      (CoreAboveStays.claims_vote S'.base S'.ok h' hl hC' rfl (by rw [sum_singleton]; exact le_rfl) n).2 h0
    obtain ⟨hlose, _, hndec⟩ := hall _ _ _ S' c' hc' z' a' h' hs
    refine ⟨hs, fun j hj => ⟨hlose j hj, (lifeLossFrom_iff (S.base.reg.β_pos j)).2 (hlose j hj)⟩, hndec, ?_⟩
    intro hdecT
    refine hndec (VotingPower.decisive_mono (fun _ => zero_le_one) (fun j hj => ?_) hdecT)
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    exact (lifeGainFrom_iff (S.base.reg.β_pos j)).1 hj
  · have hl2 := twoRules_steady_links S (hc'.trans hcq.ge) h2
    have hw : (1 / 2 : ℝ) ≤ ∑ i ∈ ({0} : Finset (Fin 3)), W.ℓ i := by rw [sum_singleton]; exact le_rfl
    obtain ⟨-, hT⟩ := no_undo_claims_at_T S.base S.ok h2 hl2 hC hw
    obtain ⟨hmaj, hnd⟩ := hT (at' T) rfl
    rw [sum_singleton] at hmaj
    exact ⟨hmaj, hnd ({1, 2} : Finset (Fin 3)) (by decide)⟩

/-- **Two foreseen vote dates keep votes by claims in place (PROVED).** -/
theorem two_votes_keep_claims_rule {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1 / 500) (T : ℕ) :
    ∃ K q : ℝ, 0 < K ∧ 0 < q ∧
      let W := smallW majorityRule K q lam
      let z := still K q 0
      let a : Fin 3 → IHist Unit → ℝ := fun j _ => W.x0 j * K
      VoteBase W.toVData (1 / 50) ∧ W.VoteEq q z a ∧
      (∃ c' z' a', c' ≤ q ∧ (charter W (headsRule (Fin 3))).VoteEq c' z' a') ∧
      (∀ c' ≤ q, ∀ z' a', (charter W (headsRule (Fin 3))).VoteEq c' z' a' →
        (∀ n, z' n 2 = 1) ∧
        LifeLoss W q z a (charter W (headsRule (Fin 3))) c' z' a' 0 ∧
        LifeLossFrom W q z a (charter W (headsRule (Fin 3))) c' z' a' T 0 ∧
        ¬ VotingPower.Decisive (W.rule.weights W.x0) W.rule.quota
            (@Finset.filter _ (fun j => LifeGain W q z a (charter W (headsRule (Fin 3))) c' z' a' j) (Classical.decPred _) univ) ∧
        ¬ VotingPower.Decisive (W.rule.weights W.x0) W.rule.quota
            (@Finset.filter _ (fun j => LifeGainFrom W q z a (charter W (headsRule (Fin 3))) c' z' a' T j) (Classical.decPred _) univ)) ∧
      ∀ (r1 : VotingRule (Fin 3)) (hq1 : 1 / 2 ≤ r1.quota) (hc1 : ∀ j, Continuous fun x => r1.weights x j)
        (c' : ℝ), c' ≤ q → ∀ z' a',
        (twoRules W T (headsRule (Fin 3)) r1 le_rfl (fun _ => continuous_const) hq1 hc1).VoteEq c' z' a' →
          ¬ VotingPower.Decisive ((headsRule (Fin 3)).weights (xN ((twoRules W T (headsRule (Fin 3)) r1 le_rfl (fun _ => continuous_const) hq1 hc1).full c') plain z' a' (at' T)))
              (headsRule (Fin 3)).quota ({0} : Finset (Fin 3)) := by
  classical
  obtain ⟨K, q, Kb, hK, hq, S, hcq, hv, hall⟩ := claims_path h0 h1
  set W := smallW majorityRule K q lam
  have S' := S.charter (r := headsRule (Fin 3)) le_rfl (fun _ => continuous_const)
  obtain ⟨c1, z1, a1, vc1, vv1⟩ := path_exists S'
  have hC : Classes W.toVData ({0} : Finset (Fin 3)) := small_classes majorityRule K q lam
  refine ⟨K, q, hK, hq, S.base, hv, ⟨c1, z1, a1, vc1.trans hcq.le, vv1⟩, fun c' hc' z' a' h' => ?_,
    fun r1 hq1 hc1 c' hc' z' a' h2 => ?_⟩
  · have hl := S'.links (hc'.trans hcq.ge) h'
    have hC' : Classes (charter W (headsRule (Fin 3))).toVData ({0} : Finset (Fin 3)) :=
      ⟨hC.works, hC.β, hC.σ, hC.inside, hC.apart, hC.some_in, hC.some_out⟩
    have hs : ∀ n, z' n 2 = 1 := fun n =>
      CoreAboveStays.heads_vote S'.base S'.ok h' hl hC' rfl (by simp) n h0
    obtain ⟨hlose, hndec⟩ := hall _ _ _ S' c' hc' z' a' h' hs
    refine ⟨hs, hlose, (lifeLossFrom_iff (S.base.reg.β_pos 0)).2 hlose, hndec, ?_⟩
    intro hdecT
    refine hndec (VotingPower.decisive_mono (fun i => W.rule.weights_nonneg W.x0 S.base.x0_nonneg i) (fun j hj => ?_) hdecT)
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    exact (lifeGainFrom_iff (S.base.reg.β_pos j)).1 hj
  · have hl2 := twoRules_steady_links S (hc'.trans hcq.ge) h2
    obtain ⟨-, hnd⟩ := no_undo_heads_at_T S.base S.ok h2 hl2 hC (by simp)
    exact hnd ({0} : Finset (Fin 3)) (Subset.refl _)

/-- **Revocable promises vs. binding later voters (NEGATIVE).**
At the 1% yearly levy of `CoreLockCost`, all three households eat strictly more at rest when the levy is on work (`τ = 0`) than when it is on claims (`τ = 1`). Yet for any date `T` and any initial rule `r0`, if `headsRule` governs from date `T` onward, **every** outcome keeping `NodeLinks` puts the levy back on claims (`z n 2 = 1`) at date `T` and at every date after `T`. -/
theorem promise_overturned_at_T_NEGATIVE (T : ℕ) (r0 : VotingRule (Fin 3))
    (hq0 : 1 / 2 ≤ r0.quota) (hc0 : ∀ j, Continuous fun x => r0.weights x j) :
    ∃ K q K' q' : ℝ, 0 < K ∧ 0 < q ∧ 0 < K' ∧ 0 < q' ∧
      (∃ z a z' a', (townW majorityRule K q).VoteEq q z a ∧ (townW (headsRule (Fin 3)) K' q').VoteEq q' z' a' ∧
        ∀ n j, eatN (townW (headsRule (Fin 3)) K' q') q' z' a' j n < eatN (townW majorityRule K q) q z a j n) ∧
      (∃ c z a, (twoRules (townW (headsRule (Fin 3)) K' q') T r0 (headsRule (Fin 3)) hq0 hc0 le_rfl (fun _ => continuous_const)).VoteEq c z a ∧
        ∀ n, NodeLinks ((twoRules (townW (headsRule (Fin 3)) K' q') T r0 (headsRule (Fin 3)) hq0 hc0 le_rfl (fun _ => continuous_const)).full c) z a n) ∧
      ∀ c z a,
        (twoRules (townW (headsRule (Fin 3)) K' q') T r0 (headsRule (Fin 3)) hq0 hc0 le_rfl (fun _ => continuous_const)).VoteEq c z a →
        (∀ n, NodeLinks ((twoRules (townW (headsRule (Fin 3)) K' q') T r0 (headsRule (Fin 3)) hq0 hc0 le_rfl (fun _ => continuous_const)).full c) z a n) →
        ∀ n : IHist Unit, T ≤ n.1 → z n 2 = 1 := by
  obtain ⟨K, q, K', q', hK, hq, hK', hq', z, a, z', a', hv, hv', -, -, heat⟩ := heads_keep_costs_NEGATIVE
  have hb' : VoteBase (townW (headsRule (Fin 3)) K' q').toVData (1 / 50) := townW_base hK' hq' le_rfl (fun _ => continuous_const)
  have ho' : InfOK (townW (headsRule (Fin 3)) K' q') (1 / 50) 0 := townW_ok (headsRule (Fin 3)) K' q'
  have hC' : Classes (townW (headsRule (Fin 3)) K' q').toVData ({0} : Finset (Fin 3)) := small_classes (headsRule (Fin 3)) K' q' (1 / 100)
  refine ⟨K, q, K', q', hK, hq, hK', hq', ⟨z, a, z', a', hv, hv', fun n j => ?_⟩,
    twoRules_exists hb' ho' hC' T r0 (headsRule (Fin 3)) hq0 hc0 le_rfl (fun _ => continuous_const),
    fun c1 z1 a1 hv1 hl1 n hn => ?_⟩
  · obtain ⟨h0, hj⟩ := heat n
    by_cases h : j = 0
    · subst h
      have hpos : 0 < eatN (townW majorityRule K q) q z a 0 n := hv.pos 0 n
      linarith [h0.2]
    · have hpos : 0 < eatN (townW majorityRule K q) q z a j n := hv.pos j n
      linarith [(hj j h).2]
  · have hr : CompleteLoopRulePath.dated T r0 (headsRule (Fin 3)) n = headsRule (Fin 3) :=
      ite_eq_right (not_lt.2 hn)
    have hlam : (0 : ℝ) < (townW (headsRule (Fin 3)) K' q').lam n := by show (0 : ℝ) < 1 / 100; norm_num
    exact (heads_at_node hb' ho' hv1 hl1 hC' (by simp) hr).1 hlam

end TwoVotes

end CoreLaterVotes

#print axioms CoreLaterVotes.quietRule
#print axioms CoreLaterVotes.quietRule_not_decisive
#print axioms CoreLaterVotes.withRules
#print axioms CoreLaterVotes.withRules_ok
#print axioms CoreLaterVotes.alloc_to_quiet
#print axioms CoreLaterVotes.nodeLinks_withRules
#print axioms CoreLaterVotes.above_stays_withRules
#print axioms CoreLaterVotes.claims_at_node
#print axioms CoreLaterVotes.heads_at_node
#print axioms CoreLaterVotes.twoRules
#print axioms CoreLaterVotes.twoRules_exists
#print axioms CoreLaterVotes.no_undo_claims_at_T
#print axioms CoreLaterVotes.no_undo_heads_at_T
#print axioms CoreLaterVotes.LifeLossFrom
#print axioms CoreLaterVotes.LifeGainFrom
#print axioms CoreLaterVotes.LifeLossFrom.no_gain
#print axioms CoreLaterVotes.lifeLossFrom_iff
#print axioms CoreLaterVotes.lifeGainFrom_iff
#print axioms CoreLaterVotes.twoRules_steady_links
#print axioms CoreLaterVotes.two_votes_keep_heads_rule
#print axioms CoreLaterVotes.two_votes_keep_claims_rule
#print axioms CoreLaterVotes.promise_overturned_at_T_NEGATIVE
