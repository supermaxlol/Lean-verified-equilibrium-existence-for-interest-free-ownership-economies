/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopRulePath

/-!
# Households share the risk of their wages

**Status: PROVED.**

In `CoreByPlace` each household's part of all wages may differ by shock: one is lucky, another is not. Here households share that
risk in a pool. At every date each puts in the part `θ` of what it earns, and gets back `θ` times its normal part of all wages. Nothing
is lent and there is no interest. The pool holds no reserve: what goes in at a date goes out at that date.

## PROVED

- `pool_loop`: the complete loop with no last date runs with the pool, and everybody foresees it. At every node each household's income is
  what it earns, less what it puts in, and what it gets. The payments of the pool add up to zero.
- `full_pool`: when everything is pooled each household has a fixed part of all wages, whatever happens.
- `fair`: if a household's part is the normal one on average, then so is what it gets from the pool.
- `pool_helps`: at one date, with one wage bill, such a household that eats its wages is no worse off on average, under every
  concave utility. That is about one date and a given wage bill, not about the worth of the endless future.
- `pool_stands`: people vote on `θ` once, before the first date, from a finite list of `p` parts. With a quota of at least `1 - 1 / p`, some part is
  beaten by no other when each household counts its whole endless future under each part, with the prices that part brings. For no pool against
  one pool, one half is enough.
- `pool_witness`: yearly numbers and real shocks. The first shock decides which of two households earns more from then on, and half of that is pooled.

## NEGATIVE

- `shared_shock_NEGATIVE`: a shock that hits everybody can't be pooled away. If all wages together are lower at one node than at another, then under
  every way to share them somebody earns less there.
- `never_unlucky_NEGATIVE`: a household whose part is above the normal one at some node pays more than it gets there. If that is so at every
  node, it only pays. It has no reason to join.

## Limits

- Once the vote is taken everybody is in. Whether each household would join by its own choice, and stay in when it is lucky, is OPEN.
- Luck here moves parts of one wage bill, so one household's good luck is another's bad luck. A person who loses a job while nobody else gains is not here.
- A household's part can't rise straight after a date with financing shut, so luck in the witness is drawn once, at the first shock.
- Hours are fixed, so nobody works less because of the pool.
- What each household earns has to be known. Who reads it, and whether the reading can be bought, is not here.
- Owners need no pool of this kind for damage: every claim is on all of the capital, so a loss falls on all claims in proportion (`CoreHits.owners_bear`).
- The limits of `CoreByPlace` on data by node hold.
- Earlier files study pools beside the core: `PoolVote.pool_vote` (Stage 494) votes on the rate when incomes are given, `HonestPool` bounds the rate when
  income can be hidden, and `VoluntaryComputeRiskPool.idiosyncratic_vs_aggregate` is the case of given incomes for `shared_shock_NEGATIVE`. What
  is new here is the pool inside the loop, where wages, prices and saving answer to it.
-/

namespace CompleteLoopPool

open Finset
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk CompleteLoopRepairTree
  CompleteLoopRepairInfinite CompleteLoopVoteTree CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange CompleteLoopVoteNode
  CompleteLoopVoteTreeCut CompleteLoopVoteTreeJoin CompleteLoopNodeRange CoreByPlace
open CompleteLoopTreeRangeInfinite (ich ich_of_par)
open VotingRulesOnMenu (VotingRule)
open CompleteLoopConstitution (BeatsBy)
open CompleteLoopRulePath (Outcome IsWorth options_stand placed_ok)

universe u

variable {St : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  {e : St → Disturbance} {x0 : InstitutionalState} {f : LevyRule St} {P : List St → St → ℝ}
  {D : VData I κ J} {u lbar : ℝ} {k : ℕ} {lq : ℝ} {lab : I → IHist St → ℝ} {lo hi : IHist St → ℝ}
  {rl : IHist St → VotingRule I} {θ : ℝ}

/-- What the pool pays `j` at a node, net of what `j` puts in, as a part of all wages. -/
def net (ℓ : I → ℝ) (lab : I → IHist St → ℝ) (θ : ℝ) (j : I) (n : IHist St) : ℝ := θ * ℓ j - θ * lab j n

/-- Parts of all wages with the pool. -/
def pooled (ℓ : I → ℝ) (lab : I → IHist St → ℝ) (θ : ℝ) (j : I) (n : IHist St) : ℝ := lab j n + net ℓ lab θ j n

omit [DecidableEq I] in
/-- The payments of the pool add up to zero. -/
theorem net_sum {ℓ : I → ℝ} (h1 : ∑ j, ℓ j = 1) {n : IHist St} (h2 : ∑ j, lab j n = 1) : ∑ j, net ℓ lab θ j n = 0 := by
  unfold net; rw [sum_sub_distrib, ← mul_sum, ← mul_sum, h1, h2, sub_self]

/-- **The pool is data by node (PROVED).** -/
theorem pool_data {tr : CompleteLoopTree.Tree (IHist St)} {kap : IHist St → ℝ} (hℓ : ∀ j, 0 ≤ D.ℓ j)
    (hN : NodeData D.ℓ D.tlo D.thi D.rule tr kap lq lab lo hi rl) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    NodeData D.ℓ D.tlo D.thi D.rule tr kap lq (pooled D.ℓ lab θ) lo hi rl where
  lq_pos := hN.lq_pos
  lq_le := hN.lq_le
  lab_low := fun j n => by
    have h2 := mul_le_mul_of_nonneg_left (hN.lab_low j n) (by linarith : 0 ≤ 1 - θ)
    have h3 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hℓ j) hN.lq_le) h0
    unfold pooled net; linarith
  lab_sum := fun h n => by
    unfold pooled; rw [sum_add_distrib, net_sum h (hN.lab_sum h n), hN.lab_sum h n, add_zero]
  lab_shut := fun j n m hk hp => by
    have := mul_le_mul_of_nonneg_left (hN.lab_shut j n m hk hp) (by linarith : 0 ≤ 1 - θ)
    unfold pooled net; linarith
  lo_ge := hN.lo_ge
  lo_le := hN.lo_le
  hi_le := hN.hi_le
  quota := hN.quota
  cont := hN.cont

omit [Fintype I] [DecidableEq I] in
/-- **Everything pooled (PROVED).** Each household has its normal part of all wages at every node. -/
theorem full_pool (ℓ : I → ℝ) (lab : I → IHist St → ℝ) (j : I) (n : IHist St) : pooled ℓ lab 1 j n = ℓ j := by
  unfold pooled net; ring

/-- **The loop with the pool (PROVED).** Take the conditions of `CoreByPlace.by_place`, and any part `θ` from zero to one. There is a vote
equilibrium with no last date in which everybody foresees the pool. At every node a household's income from work is what it earns plus what
the pool pays it, net, and the payments of the pool add up to zero. Every link of the core's chain holds, the goods and the settlement included. -/
theorem pool_loop [Fintype St] [DecidableEq St] [Nonempty St] [Nonempty I]
    (b : VoteBase D lbar) (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1)
    (hu : 0 ≤ u) (hx0 : InstitutionalViability x0) (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hlev : ∀ n : IHist St, (levyAt e x0 f (ihl n) : ℝ) * u ≤ lbar)
    (hrow : ∀ n, row (itree St) (fun n => switchAt e x0 f (ihl n)) n ≤ k)
    (hN : NodeData D.ℓ D.tlo D.thi D.rule (itree St) (fun n => switchAt e x0 f (ihl n)) lq lab lo hi rl)
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    ∃ (cT : ℝ) (z : Plan (IHist St)) (a : I → IHist St → ℝ) (w : IHist St → ℝ),
      Loop e x0 f P u (placed e x0 f P D u (pool_data b.ℓ_nonneg hN h0 h1)) cT z a ∧
      (∀ n, 0 < w n) ∧
      (∀ j n, (placed e x0 f P D u (pool_data b.ℓ_nonneg hN h0 h1)).y cT z j n
        = lab j n * w n + net D.ℓ lab θ j n * w n) ∧
      ∀ n, ∑ j, net D.ℓ lab θ j n * w n = 0 := by
  obtain ⟨m0, M, cT, ch, z, a, -, -, hL, hy, -, -, -⟩ :=
    by_place b hj hu hx0 hP hP1 hlev hrow (pool_data b.ℓ_nonneg hN h0 h1)
  refine ⟨cT, z, a, wgN ((placed e x0 f P D u (pool_data b.ℓ_nonneg hN h0 h1)).full cT) plain z, hL,
    fun n => (hL.chain n).1.covers.2, fun j n => ?_, fun n => ?_⟩
  · rw [hy]; unfold pooled; ring
  · rw [← sum_mul, net_sum b.ℓ_sum (hN.lab_sum b.ℓ_sum n), zero_mul]

omit [Fintype I] [DecidableEq I] in
/-- **The pool is fair on average (PROVED).** If the expected part of `j` after a node is its normal part, then the pool pays it zero on
average, in parts of all wages. -/
theorem fair [Fintype St] {ℓ : I → ℝ} {j : I} {n : IHist St} {p : St → ℝ} (hp : ∑ s, p s = 1)
    (hf : ∑ s, p s * lab j (ich n s) = ℓ j) : ∑ s, p s * net ℓ lab θ j (ich n s) = 0 := by
  have h : ∀ s, p s * net ℓ lab θ j (ich n s) = θ * ℓ j * p s - θ * (p s * lab j (ich n s)) := fun s => by
    unfold net; ring
  rw [sum_congr rfl fun s _ => h s, sum_sub_distrib, ← mul_sum, ← mul_sum, hp, hf]; ring

omit [Fintype I] [DecidableEq I] in
/-- **The pool helps at one date (PROVED).** All wages are `w` after every shock at the next date, and the expected part of `j` is its normal
part. If `j` eats what it earns, then with everything pooled it is no worse off on average, for every concave `U`. -/
theorem pool_helps [Fintype St] {ℓ : I → ℝ} {j : I} {n : IHist St} {p : St → ℝ} (h0 : ∀ s, 0 ≤ p s) (hp : ∑ s, p s = 1)
    (hf : ∑ s, p s * lab j (ich n s) = ℓ j) {w : ℝ} {U : ℝ → ℝ} {A : Set ℝ} (hU : ConcaveOn ℝ A U)
    (hA : ∀ s, lab j (ich n s) * w ∈ A) :
    ∑ s, p s * U (lab j (ich n s) * w) ≤ ∑ s, p s * U (pooled ℓ lab 1 j (ich n s) * w) := by
  have h1 := hU.le_map_sum (t := univ) (w := p) (p := fun s => lab j (ich n s) * w) (fun s _ => h0 s) hp fun s _ => hA s
  simp only [smul_eq_mul] at h1
  refine h1.trans (le_of_eq ?_)
  simp only [full_pool]
  rw [← sum_mul, hp, one_mul]
  congr 1
  rw [← hf, sum_mul]
  exact sum_congr rfl fun s _ => by ring

/-- **People choose the size of the pool (PROVED).** `θ` lists `p` parts from zero to one. The vote is held once, before the first date, with a quota of at
least `1 - 1 / p`: one half for two parts, close to unanimity for many. Every part has an outcome with no last date. Pick any outcome
for each. Then each household's worth is a finite number, and some part is beaten by no other. -/
theorem pool_stands [Fintype St] [DecidableEq St] [Nonempty St] [Nonempty I] {Q : Type*} [Fintype Q] [Nonempty Q]
    (b : VoteBase D lbar) (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1)
    (hu : 0 ≤ u) (hx0 : InstitutionalViability x0) (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hlev : ∀ n : IHist St, (levyAt e x0 f (ihl n) : ℝ) * u ≤ lbar)
    (hrow : ∀ n, row (itree St) (fun n => switchAt e x0 f (ihl n)) n ≤ k)
    (hN : NodeData D.ℓ D.tlo D.thi D.rule (itree St) (fun n => switchAt e x0 f (ihl n)) lq lab lo hi rl)
    {θ : Q → ℝ} (h0 : ∀ q, 0 ≤ θ q) (h1 : ∀ q, θ q ≤ 1) {R : VotingRule I} (hR : 1 - 1 / (Fintype.card Q : ℝ) ≤ R.quota) :
    let W := fun q => placed e x0 f P D u (pool_data b.ℓ_nonneg hN (h0 q) (h1 q))
    (∀ q, ∃ c z a, Outcome e x0 f P u (W q) c z a) ∧
    ∀ (c : Q → ℝ) (z : Q → Plan (IHist St)) (a : Q → I → IHist St → ℝ), (∀ q, Outcome e x0 f P u (W q) (c q) (z q) (a q)) →
      ∃ v : Q → I → ℝ, (∀ q, IsWorth (W q) (c q) (z q) (a q) (v q)) ∧ ∃ q, ∀ q', ¬ BeatsBy R D.x0 v q' q := by
  intro W
  refine ⟨fun q => ?_, fun c z a ho => ?_⟩
  · obtain ⟨m0, M, cT, ch, z, a, h2, h3, hL, -, -, hK, hC⟩ :=
      by_place b hj hu hx0 hP hP1 hlev hrow (pool_data b.ℓ_nonneg hN (h0 q) (h1 q))
    exact ⟨cT, z, a, hL, h3, ⟨m0, h2, fun n => (hK n).1⟩, fun n => (hC n).1⟩
  · exact options_stand (fun _ => b) (fun q => placed_ok hu hP hP1 hlev hrow (pool_data b.ℓ_nonneg hN (h0 q) (h1 q)))
      (fun _ => hj) hR b.x0_nonneg ho

/-! ## NEGATIVE -/

omit [DecidableEq I] in
/-- **NEGATIVE: a shock that hits everybody (PROVED).** All wages are `w n` at one node and less at another. Whatever parts `c` people take of
them, somebody earns less at the second node. -/
theorem shared_shock_NEGATIVE {c : I → IHist St → ℝ} (hc : ∀ n, ∑ j, c j n = 1) {w : IHist St → ℝ} {n m : IHist St}
    (h : w m < w n) : ∃ j, c j m * w m < c j n * w n := by
  by_contra hno
  push Not at hno
  have h1 := sum_le_sum fun j (_ : j ∈ univ) => hno j
  rw [← sum_mul, ← sum_mul, hc, hc, one_mul, one_mul] at h1
  exact absurd h (not_lt.2 h1)

omit [Fintype I] [DecidableEq I] in
/-- **NEGATIVE: who only pays (PROVED).** A household whose part is above the normal one at a node pays more than it gets there. -/
theorem never_unlucky_NEGATIVE {ℓ : I → ℝ} {j : I} {n : IHist St} (hθ : 0 < θ) (h : ℓ j < lab j n) :
    net ℓ lab θ j n < 0 ∧ pooled ℓ lab θ j n < lab j n := by
  have := mul_lt_mul_of_pos_left h hθ
  unfold pooled net; constructor <;> linarith

/-! ## Witness -/

section Witness

open CompleteLoopTreeRangeWitness CompleteLoopVoteTreeWitness CoreSectors CompleteLoopOutcomes CompleteLoopRepairLedger

/-- Half of all wages each at the first date. The first shock is a cut with chance `1/4`, and decides who earns more from then on: without a cut
household `0` has `3/5` and with one it has `1/5`. On average each has one half. -/
noncomputable def luck (j : Fin 2) (n : IHist Bool) : ℝ :=
  if ihl n = [] then 1 / 2 else if (ihl n).getLast? = some false then ![3 / 5, 2 / 5] j else ![1 / 5, 4 / 5] j

theorem luck_data : NodeData ownD.ℓ ownD.tlo ownD.thi ownD.rule (itree Bool)
    (fun n => switchAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) (ihl n)) (2 / 5) luck
    (fun _ => ownD.tlo) (fun _ => ownD.thi) fun _ => ownD.rule where
  lq_pos := by norm_num
  lq_le := by norm_num
  lab_low := fun j n => by
    show 2 / 5 * (1 / 2 : ℝ) ≤ _
    unfold luck; split_ifs <;> fin_cases j <;> norm_num
  lab_sum := fun _ n => by unfold luck; split_ifs <;> norm_num [Fin.sum_univ_two]
  lab_shut := fun j n m h0 hk => by
    obtain ⟨s, rfl⟩ := ich_of_par hk
    have hne : ihl n ≠ [] := fun h => by
      simp only [h] at h0
      have : switchAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) [] = 1 :=
        ite_eq_left ((viable_iff_open canonical_institutional_viability []).1 canonical_institutional_viability)
      rw [this] at h0
      exact one_ne_zero h0
    unfold luck
    rw [ihl_ich, List.getLast?_cons_of_ne_nil hne, ite_eq_right (List.cons_ne_nil _ _), ite_eq_right hne]
  lo_ge := fun _ => le_rfl
  lo_le := fun h _ => h
  hi_le := fun _ => le_rfl
  quota := fun h _ => h
  cont := fun h _ j => h j

/-- **Witness (PROVED).** Yearly numbers, a cut with chance `1/4` after every history, and half of the luck pooled. The loop runs. The pool is fair to both at the
first shock. After a cut household `0` earns `1/5` of all wages, gets `3/20` more from household `1`, and has `7/20`. -/
theorem pool_witness : ∃ (cT : ℝ) (z : Plan (IHist Bool)) (a : Fin 2 → IHist Bool → ℝ) (w : IHist Bool → ℝ),
    (let W := placed shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP ownD (1 / 10000)
        (pool_data (θ := 1 / 2) ownD_base.ℓ_nonneg luck_data (by norm_num) (by norm_num))
     let r0 : IHist Bool := ⟨0, Fin.elim0⟩
     Loop shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP (1 / 10000) W cT z a ∧
     (∀ n, 0 < w n) ∧ (∀ j, ∑ s, cutP [] s * net ownD.ℓ luck (1 / 2) j (ich r0 s) = 0) ∧
     W.y cT z 0 (ich r0 true) = 7 / 20 * w (ich r0 true) ∧ W.y cT z 1 (ich r0 true) = 13 / 20 * w (ich r0 true)) := by
  have hv := canonical_institutional_viability
  have hP : ∀ (h : List Bool) (s : Bool), 0 < cutP h s := fun _ s => by cases s <;> norm_num [cutP]
  obtain ⟨cT, z, a, w, hL, hw, hy, -⟩ := pool_loop (St := Bool) (e := shock) (x0 := canonicalInstitutionalState) (P := cutP)
    (u := 1 / 10000) (f := tightRule canonicalInstitutionalState) (k := 1) (θ := 1 / 2) ownD_base
    (fun j => Or.inl (by show (0 : ℝ) < 1 / 2; norm_num)) (by norm_num) hv hP (fun _ => by norm_num [cutP])
    (fun n => by
      have h1 : levyAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) (ihl n) ≤ 200 := by
        show (if _ then 2 * 100 else 100) ≤ 200
        split_ifs <;> norm_num
      have h2 : (levyAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) (ihl n) : ℝ) ≤ 200 := by
        exact_mod_cast h1
      linarith)
    (raise_row_inf hP hv fun h s _ hc => ((tight_stock hv canonical_tight.1
      (fun s => by cases s <;> decide) h).2.2.2 s).2 hc) luck_data (by norm_num) (by norm_num)
  have e1 : ∀ s j, luck j (ich ⟨0, Fin.elim0⟩ s) = if s = false then ![3 / 5, 2 / 5] j else ![1 / 5, 4 / 5] j := fun s j => by
    unfold luck; rw [ihl_ich]; cases s <;> simp [ihl]
  have eℓ : ∀ j, ownD.ℓ j = 1 / 2 := fun _ => rfl
  refine ⟨cT, z, a, w, hL, hw, fun j => fair (by norm_num [cutP]) ?_, ?_, ?_⟩
  · rw [eℓ]; fin_cases j <;> norm_num [e1, cutP]
  · rw [hy]; unfold net; rw [e1, eℓ]; norm_num; ring
  · rw [hy]; unfold net; rw [e1, eℓ]; norm_num; ring

end Witness

end CompleteLoopPool

#print axioms CompleteLoopPool.net_sum
#print axioms CompleteLoopPool.pool_data
#print axioms CompleteLoopPool.full_pool
#print axioms CompleteLoopPool.pool_loop
#print axioms CompleteLoopPool.fair
#print axioms CompleteLoopPool.pool_helps
#print axioms CompleteLoopPool.pool_stands
#print axioms CompleteLoopPool.shared_shock_NEGATIVE
#print axioms CompleteLoopPool.never_unlucky_NEGATIVE
#print axioms CompleteLoopPool.luck_data
#print axioms CompleteLoopPool.pool_witness
