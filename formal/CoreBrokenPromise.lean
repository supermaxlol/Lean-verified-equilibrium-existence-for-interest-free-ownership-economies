/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopRulePath
import CoreSeparateRights

/-!
# A plan for the rules that later voters open again

`CompleteLoopRulePath.plan_stands` lets people vote once, before the first date, on a plan for the rules. The plan is then kept, and
nobody can reopen it. Here the question is whether they would want to. Later voters see the equilibrium of the plan itself, with
its prices, savings and shares, and vote on one thing: the split of the levy at their own date.

The plans on the table are promises. Until date `t` the ballot on who bears the levy is open. From date `t` on it holds one split only, and
each plan names a different one.

## PROVED

- `gain_split`: at a node with a levy, a household gains from another split when the change lowers its part of the levy. This holds
  for data that differ by node.
- `idle_owns`: somebody who never works holds claims at every node, since nothing else feeds that household.
- `open_kept`: a plan that leaves the split to the vote at a date is not overturned there. That is what a vote equilibrium says.

## NEGATIVE

- `promise_broken_NEGATIVE`: the vote is carried by households that never work. Some promise wins the first vote, in the sense that no
  other plan beats it. **Whichever it is, and whatever equilibrium follows, it is overturned at every node from date `t` on where there is a levy**: those
  who carry the vote there all gain from putting the least on claims, and the rest on work. A promise of just that split is not
  covered.
- `promise_witness`: yearly numbers, two promises, from date 1 on.

So a vote held once is not enough to bind. The promise needs something that keeps later voters from opening it.

## Limits

- A later vote changes one node's split and takes the later returns as given, as every vote in the core does. Whether voters who
  compare whole new equilibria from that date on would overturn the plan is **OPEN**.
- The households that carry the vote never work and have the votes by the voting rule, whatever claims they hold. With votes by claims this needs that they
  hold more than the quota at the later date, which is not shown.
- The later vote is on the split of the levy, not on the voting rule. `date_by_date_NEGATIVE` in `CompleteLoopRulePath` has a circle in votes on the
  rule for given worths. Whether the core brings such worths stays **OPEN**.
- People here believe the promise when they save. What they do when they foresee that it will be overturned is not asked.

**Built on.** `CompleteLoopRulePath.plan_stands` and `mix_allowed`, and the argument of `CompleteLoopOutcomes.split_moves_NEGATIVE`.
-/

namespace CoreBrokenPromise

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk
  CompleteLoopRepairInfinite CompleteLoopRepairTree CompleteLoopVoteTreeHouse CompleteLoopVoteTree
  CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange CompleteLoopVoteNode CompleteLoopVoteTreeCut
  CompleteLoopVoteTreeJoin CompleteLoopVoteTreeBounds CompleteLoopNodeRange CrraGeneralSigma
  CompleteLoopRulePath CoreByPlace
open CompleteLoopTreeRangeInfinite (ich ipar_ich crraE crraE_eq dsum_eq)
open CompleteLoopConstitution (BeatsBy)
open VotingRulesOnMenu (VotingRule)

universe u

variable {S : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] [Fintype S]

section Gain

variable {W : VInf S I κ J} {lbar : ℝ} {k : ℕ} {c : ℝ} {z : Plan (IHist S)} {a : I → IHist S → ℝ}

/-- **Who gains from another split (PROVED).** At a node with a levy, the split goes from the one in force to `τ`. A household for
which that lowers the part of the levy it owes gains. -/
theorem gain_split (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (hv : W.VoteEq c z a) {n : IHist S}
    (hK : 0 < kN (W.full c) plain z n) (hC : 0 < cap (W.full c) z n) (hlam : 0 < W.lam n) {τ : ℝ} {i : I}
    (hg : 0 < (τ - z n 2) * (W.lab i n - xN (W.full c) plain z a n i)) :
    W.Gains c z a i n (ySplit (W.full c) plain z a n τ) := by
  classical
  set d := (τ - z n 2) * (W.lam n * yN (W.full c) plain z n) * (W.lab i n - xN (W.full c) plain z a n i) with hd
  have hY : 0 < yN (W.full c) plain z n := b.mreg.Y_pos hC hK
  have hd0 : 0 < d := by
    have := mul_pos hg (mul_pos hlam hY)
    rw [hd]; linarith
  have hyn : ∀ m, m ≠ n → ySplit (W.full c) plain z a n τ i m = W.y c z i m := fun m hm => by
    unfold ySplit; rw [ite_eq_right hm, add_zero]; rfl
  have hyy : ySplit (W.full c) plain z a n τ i n = W.y c z i n + d := by
    unfold ySplit; rw [ite_eq_left rfl]; rfl
  have hcn : ∀ m, m ≠ n → cN (W.house c) (W.r c z) (ySplit (W.full c) plain z a n τ) i (a i) m
      = cN (W.house c) (W.r c z) (W.y c z) i (a i) m := fun m hm => by unfold cN; rw [hyn m hm]
  have hcc : cN (W.house c) (W.r c z) (ySplit (W.full c) plain z a n τ) i (a i) n
      = cN (W.house c) (W.r c z) (W.y c z) i (a i) n + d := by unfold cN; rw [hyy]; ring
  have hpos : ∀ m, 0 < cN (W.house c) (W.r c z) (ySplit (W.full c) plain z a n τ) i (a i) m := fun m => by
    by_cases hm : m = n
    · rw [hm, hcc]; linarith [hv.pos i n]
    · rw [hcn m hm]; exact hv.pos i m
  have hσ := b.σ_gt_one i
  set c0 := cN (W.house c) (W.r c z) (W.y c z) i (a i) n with hc0
  have hstrict : crraUtility (W.σ i) c0 < crraUtility (W.σ i) (c0 + d) := by
    obtain ⟨h6, h7⟩ := crra_supergradient_general (by linarith : 0 < W.σ i) (by linarith)
      (show 0 < c0 + d by linarith [hv.pos i n])
    have h8 := h7 _ (hv.pos i n)
    have h9 := mul_pos h6 hd0
    linarith
  have hπ : 0 < (W.house c).π i n := mul_pos (pow_pos (b.reg.β_pos i) _) (ho.pr_pos n)
  refine ⟨a i, hv.limits i, fun _ _ => rfl, hpos, (W.house c).π i n * (crraUtility (W.σ i) (c0 + d)
    - crraUtility (W.σ i) c0), mul_pos hπ (sub_pos.2 hstrict), Eventually.frequently ?_⟩
  filter_upwards [eventually_gt_atTop n.1] with N hN
  have e : valN (W.at c z (ySplit (W.full c) plain z a n τ)) 0 i (a i) N
      = valN (W.at c z (W.y c z)) 0 i (a i) N
        + dsum N fun m => if m = n then (W.house c).π i n * (crraUtility (W.σ i) (c0 + d)
          - crraUtility (W.σ i) c0) else 0 := by
    unfold valN dsum
    rw [← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    set m : IHist S := ⟨t, v⟩
    show (W.house c).π i m * crraE (W.σ i) (cN (W.house c) (W.r c z) (ySplit (W.full c) plain z a n τ) i (a i) m)
      = (W.house c).π i m * crraE (W.σ i) (cN (W.house c) (W.r c z) (W.y c z) i (a i) m) + _
    rw [crraE_eq (hpos m), crraE_eq (hv.pos i m)]
    beta_reduce
    by_cases hm : m = n
    · rw [ite_eq_left hm, hm, hcc]; ring
    · rw [ite_eq_right hm, hcn m hm, add_zero]
  rw [e, dsum_eq, sum_eq_single n.1]
  · rw [dat_one rfl _ fun k _ hne => ite_eq_right hne, ite_eq_left rfl]
  · intro t _ ht
    exact sum_eq_zero fun v _ => ite_eq_right fun e => ht (congrArg Sigma.fst e)
  · intro ht; exact absurd (mem_range.2 hN) ht

/-- **Who never works owns something at every node (PROVED).** -/
theorem idle_owns (hv : W.VoteEq c z a) (hx0 : ∀ j, 0 ≤ W.x0 j * W.P.K0) {i : I} (hi : ∀ n, W.lab i n = 0)
    {n : IHist S} (hK : 0 < kN (W.full c) plain z n) : 0 < xN (W.full c) plain z a n i := by
  refine div_pos (lt_of_le_of_ne ?_ fun h0 => ?_) hK
  · unfold ain
    split
    · exact hx0 i
    · exact (hv.limits i _).1
  · have h1 := hv.pos i n
    have h2 : ain (W.house c) i (a i) n = 0 := h0.symm
    have h3 : W.y c z i n = 0 := by show W.lab i n * _ = 0; rw [hi, zero_mul]
    unfold cN at h1
    rw [h2, h3] at h1
    linarith [(hv.limits i n).1]

/-- **A split left to the vote is not overturned (PROVED).** -/
theorem open_kept (hv : W.VoteEq c z a) {n : IHist S} {τ : ℝ} (hτ : τ ∈ Set.Icc (W.lo n) (W.hi n)) :
    ¬ W.Moves c z a n (ySplit (W.full c) plain z a n τ) := hv.split_unbeaten n τ hτ

end Gain

/-! ## Promises -/

section Promise

variable [DecidableEq S] {e : S → Disturbance} {x0 : InstitutionalState} {f : LevyRule S} {P : List S → S → ℝ} {D : VData I κ J}
  {u lbar : ℝ} {k : ℕ} {Q : Type} {p : Q → ℝ}

/-- **The terms of a promise.** `none` leaves the split open, and `some q` has the split `p q` alone on the ballot. Votes are counted as in `D`. -/
def promised (D : VData I κ J) (p : Q → ℝ) : Option Q → Terms I
  | none => ⟨D.rule, D.tlo, D.thi⟩
  | some q => ⟨D.rule, p q, p q⟩

theorem promised_fits (b : VoteBase D lbar) (hp : ∀ q, p q ∈ Set.Icc D.tlo D.thi) (m : Option Q) :
    (promised D p m).Fits D := by
  cases m with
  | none => exact ⟨le_rfl, b.tlo_le, le_rfl, b.quota, b.weights_cont⟩
  | some q => exact ⟨(hp q).1, le_rfl, (hp q).2, b.quota, b.weights_cont⟩

/-- The economy under the promise `q` from date `t` on. -/
noncomputable def promiseW (e : S → Disturbance) (x0 : InstitutionalState) (f : LevyRule S) (P : List S → S → ℝ) (u : ℝ)
    (b : VoteBase D lbar) (hp : ∀ q, p q ∈ Set.Icc D.tlo D.thi) (t : ℕ) (q : Q) : VInf S I κ J :=
  under e x0 f P D u (promised_fits b hp) (nodeData_same D.ℓ D.tlo D.thi D.rule (itree S)
    fun n => switchAt e x0 f (ihl n)) (dated t none (some q))

/-- **NEGATIVE: every promise is overturned (PROVED).** The households of `G` never work, and they carry every vote. On the table are finitely many
promises about who bears the levy from date `t` on, each with more on claims than the least allowed. Each has an equilibrium with no last date.
Pick any equilibrium for each. Then some promise is beaten by no other in the first vote, and that one, like all the others, is
overturned at every node from date `t` on where there is a levy: with the ballot open again, the households of `G` all gain from putting the least on
claims, and they carry it. -/
theorem promise_broken_NEGATIVE [Nonempty S] [Nonempty I] [Fintype Q] [Nonempty Q] (b : VoteBase D lbar)
    (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1)
    (hu : 0 ≤ u) (hx0 : InstitutionalViability x0) (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hlev : ∀ n : IHist S, (levyAt e x0 f (ihl n) : ℝ) * u ≤ lbar)
    (hrow : ∀ n, row (itree S) (fun n => switchAt e x0 f (ihl n)) n ≤ k)
    (hp : ∀ q, p q ∈ Set.Icc D.tlo D.thi) (hlo : ∀ q, D.tlo < p q) (t : ℕ) {G : Finset I} (hG : ∀ i ∈ G, D.ℓ i = 0)
    (hvote : ∀ x : I → ℝ, (∀ j, 0 ≤ x j) → VotingPower.Decisive (D.rule.weights x) D.rule.quota G)
    {R : VotingRule I} (hR : 1 - 1 / (Fintype.card Q : ℝ) ≤ R.quota) :
    (∀ q, ∃ c z a, Outcome e x0 f P u (promiseW e x0 f P u b hp t q) c z a) ∧
    ∀ (c : Q → ℝ) (z : Q → Plan (IHist S)) (a : Q → I → IHist S → ℝ),
      (∀ q, Outcome e x0 f P u (promiseW e x0 f P u b hp t q) (c q) (z q) (a q)) →
      (∃ v : Q → I → ℝ, (∀ q, IsWorth (promiseW e x0 f P u b hp t q) (c q) (z q) (a q) (v q)) ∧
        ∃ q, ∀ q', ¬ BeatsBy R D.x0 v q' q) ∧
      ∀ q (n : IHist S), t ≤ n.1 → 0 < (levyAt e x0 f (ihl n) : ℝ) * u →
        z q n 2 = p q ∧ (promiseW e x0 f P u b hp t q).Moves (c q) (z q) (a q) n
          (ySplit ((promiseW e x0 f P u b hp t q).full (c q)) plain (z q) (a q) n D.tlo) := by
  obtain ⟨h1, h2⟩ := plan_stands (Q := Q) b hj hu hx0 hP hP1 hlev hrow (promised_fits b hp)
    (nodeData_same D.ℓ D.tlo D.thi D.rule (itree S) fun n => switchAt e x0 f (ihl n)) (fun q => dated t none (some q)) hR
  refine ⟨h1, fun c z a ho => ⟨h2 c z a ho, fun q n hn hl => ?_⟩⟩
  set W := promiseW e x0 f P u b hp t q with hW
  have hok : InfOK W lbar k := placed_ok hu hP hP1 hlev hrow _
  have hv : W.VoteEq (c q) (z q) (a q) := (ho q).loop.votes
  have hlk := ((ho q).loop.chain n).1
  have hd : dated t (none : Option Q) (some q) n = some q := by
    unfold dated; exact ite_eq_right (not_lt.2 hn)
  have hlo' : W.lo n = p q := by
    show (promised D p (dated t none (some q) n)).lo = _
    rw [hd]; rfl
  have hhi' : W.hi n = p q := by
    show (promised D p (dated t none (some q) n)).hi = _
    rw [hd]; rfl
  have hrl : W.rl n = D.rule := by
    show (promised D p (dated t none (some q) n)).rule = _
    rw [hd]; rfl
  have hz := hv.split_mem n
  rw [hlo', hhi'] at hz
  have hz2 : z q n 2 = p q := le_antisymm hz.2 hz.1
  have hx : ∀ j, 0 ≤ D.x0 j * D.P.K0 := fun j => mul_nonneg (b.x0_nonneg j) b.reg.K0_pos.le
  refine ⟨hz2, G, ?_, fun i hi => gain_split b hok hv hlk.owned.1 hlk.room hl ?_⟩
  · rw [hrl]
    refine hvote _ fun j => div_nonneg ?_ hlk.owned.1.le
    unfold ain
    split
    · exact hx j
    · exact (hv.limits j _).1
  · have h3 := idle_owns hv hx (i := i) (fun m => hG i hi) hlk.owned.1
    have h4 : W.lab i n = 0 := hG i hi
    rw [hz2, h4]
    nlinarith [hlo q]

end Promise

/-! ## Witness at yearly numbers -/

section Witness

open CompleteLoopTreeRangeWitness CompleteLoopVoteTreeWitness CompleteLoopRepairLedger CompleteLoopVoteTight
open CompleteLoopVoteMarket (fixedL)
open CompleteLoopCapitalRange (ordP)
open CoreSeparateRights (oneVoice)

/-- Two households with half of the claims each. The first does all the work. The second never works and has all the votes. -/
noncomputable def idleV : VData (Fin 2) (Fin 1) (Fin 1) :=
  { yearD with x0 := ![1 / 2, 1 / 2], ℓ := ![1, 0], σ := fun _ => 3 / 2, rule := oneVoice 1 }

theorem idleV_base : VoteBase idleV (1 / 50) :=
  { yearD_base with
    σ_gt_one := fun _ => by norm_num [idleV]
    ℓ_nonneg := fun j => by fin_cases j <;> norm_num [idleV]
    ℓ_sum := by simp [idleV, Fin.sum_univ_two]
    x0_nonneg := fun j => by fin_cases j <;> norm_num [idleV]
    x0_sum := by simp [idleV, Fin.sum_univ_two]; norm_num
    able := fun j => Or.inr (by fin_cases j <;> norm_num [idleV])
    quota := le_rfl
    weights_cont := fun _ => continuous_const }

/-- Two promises: half of the levy on claims, or all of it. -/
noncomputable def twoSplits : Fin 2 → ℝ := ![1 / 2, 1]

theorem twoSplits_mem (q : Fin 2) : twoSplits q ∈ Set.Icc idleV.tlo idleV.thi := by
  fin_cases q <;> constructor <;> norm_num [twoSplits, idleV, yearD]

/-- **Witness (PROVED).** Yearly numbers and a cut with chance `1/4` after every history. From date 1 on half of the levy is to fall on claims, or all
of it. Both promises have an outcome with no last date. One of them is not beaten by the other when the first vote needs at least one half. At
every node from date 1 on both are overturned. -/
theorem promise_witness :
    let W := promiseW shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP (1 / 10000) idleV_base
      twoSplits_mem 1
    (∀ q, ∃ c z a, Outcome shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP (1 / 10000) (W q) c z a) ∧
    ∀ (c : Fin 2 → ℝ) (z : Fin 2 → Plan (IHist Bool)) (a : Fin 2 → Fin 2 → IHist Bool → ℝ),
      (∀ q, Outcome shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP (1 / 10000) (W q)
        (c q) (z q) (a q)) →
      (∃ v : Fin 2 → Fin 2 → ℝ, (∀ q, IsWorth (W q) (c q) (z q) (a q) (v q)) ∧
        ∃ q, ∀ q', ¬ BeatsBy (CompleteLoopOutcomes.headRule (Fin 2)) idleV.x0 v q' q) ∧
      ∀ q (n : IHist Bool), 1 ≤ n.1 → (W q).Moves (c q) (z q) (a q) n
        (ySplit ((W q).full (c q)) plain (z q) (a q) n 0) := by
  intro W
  have hv := canonical_institutional_viability
  have hP : ∀ (h : List Bool) (s : Bool), 0 < cutP h s := fun _ s => by cases s <;> norm_num [cutP]
  have hr : ∀ h : List Bool, (100 : ℝ) ≤ levyAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) h ∧
      (levyAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) h : ℝ) ≤ 200 := fun h => by
    have h1 : 100 ≤ levyAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) h ∧
        levyAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) h ≤ 200 := by
      show 100 ≤ (if _ then 2 * 100 else 100) ∧ (if _ then 2 * 100 else 100) ≤ 200
      split_ifs <;> norm_num
    exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
  obtain ⟨h1, h2⟩ := promise_broken_NEGATIVE (S := Bool) (e := shock) (x0 := canonicalInstitutionalState) (P := cutP)
    (u := 1 / 10000) (f := tightRule canonicalInstitutionalState) (k := 1) (p := twoSplits) idleV_base
    (fun j => by
      fin_cases j
      · exact Or.inl one_pos
      refine Or.inr ?_
      have h4 : (47 / 50 : ℝ) < (23 / 25 : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
      have h5 : idleV.P.β 1 = 47 / 50 := by norm_num [idleV, yearD, scarceP, ordP]
      have h6 : (1 - idleV.P.δ) ^ (1 - idleV.σ 1) = ((23 / 25 : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
        rw [← Real.rpow_neg (by norm_num)]
        congr 1 <;> norm_num [idleV, yearD, scarceP, ordP]
      show idleV.P.β 1 * (1 - idleV.P.δ) ^ (1 - idleV.σ 1) < 1
      rw [h5, h6]
      exact (mul_inv_lt_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)).2 (by linarith))
    (by norm_num) hv hP (fun _ => by norm_num [cutP]) (fun n => by linarith [(hr (ihl n)).2])
    (raise_row_inf hP hv fun h s _ hc => ((tight_stock hv canonical_tight.1
      (fun s => by cases s <;> decide) h).2.2.2 s).2 hc) twoSplits_mem
    (fun q => by fin_cases q <;> norm_num [twoSplits, idleV, yearD]) 1 (G := {1})
    (fun i hi => by rw [mem_singleton.1 hi]; rfl)
    (fun x _ => by norm_num [VotingPower.Decisive, VotingPower.weight, idleV, oneVoice, CoreSeparateRights.tableRule])
    (R := CompleteLoopOutcomes.headRule (Fin 2)) (by rw [Fintype.card_fin]; norm_num [CompleteLoopOutcomes.headRule])
  exact ⟨h1, fun c z a ho => ⟨(h2 c z a ho).1, fun q n hn => ((h2 c z a ho).2 q n hn (by linarith [(hr (ihl n)).1])).2⟩⟩

end Witness

end CoreBrokenPromise

#print axioms CoreBrokenPromise.gain_split
#print axioms CoreBrokenPromise.idle_owns
#print axioms CoreBrokenPromise.open_kept
#print axioms CoreBrokenPromise.promised_fits
#print axioms CoreBrokenPromise.promise_broken_NEGATIVE
#print axioms CoreBrokenPromise.idleV_base
#print axioms CoreBrokenPromise.twoSplits_mem
#print axioms CoreBrokenPromise.promise_witness
