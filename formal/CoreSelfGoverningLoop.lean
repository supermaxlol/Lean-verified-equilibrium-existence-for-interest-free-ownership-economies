/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopAmendSize
import CoreLaterVotes

/-!
# Unified self-governing productive-ownership loop

Roadmap: `docs/roadmap/GENERAL_OWNERSHIP_THEORY.md`, Core Closure 1b (`CoreSelfGoverningLoop`).

Earlier core modules established endogenous levy-size voting (`CompleteLoopAmendSize`), dynamic class-share persistence (`CoreAboveStays`), and two-date foreseen constitutional stability (`CoreLaterVotes`) in separate theorems. This module joins all four collective-choice margins (institutional budget size, tax incidence split, productive compute investment, and multi-date constitutional persistence) at **one single infinite-horizon equilibrium tuple**:

1. **General All-Payer Levy-Size Ballot (`general_size_ballot_of_bears`)**
   - Extends `CompleteLoopAmendSize.size_ballot` beyond `majorityRule` to **any** weighted quota rule `r` with `1 / 2 ≤ r.quota < 1` (including `headsRule`) whenever every household bears a positive fraction of the levy at node `n` (for example under `headsRule` when `τ = 1` and every household holds positive claims).

2. **Stochastic Infinite-Horizon Self-Governing Loop (`stochastic_self_governing_loop`)**
   - On any stochastic shock tree `onTree e x0 (tightRule x0) P D u` with real budget-cut shocks that close primary financing, two-class working/saving ownership (`Classes D G`, `1 / 2 ≤ ∑_{i ∈ G} D.ℓ i`), and `D.rule = majorityRule`, there exists **one single infinite-horizon equilibrium tuple `(cT, z, a)`** satisfying simultaneously:
     - `Complete e x0 (tightRule x0) P D u cT z a` (household infinite-horizon optimality, exact goods accounting, institutional repair chain, and node-to-node settlement),
     - Endogenous **levy-size ballot** at every shock-history node `n` (`¬ Moves ... (ySize ... (g * u)) ↔ repairCost (stateAt e x0 (tightRule x0) (ihl n)) Disturbance.none ≤ g`),
     - Endogenous **levy-split ballot** (`0 < lam n → z n 2 = D.tlo`) and **compute-investment ballot** at every node `n`, and
     - Dynamic **constitutional irreversibility** across every shock history and every future date (`1 / 2 < ∑_{i ∈ G} xN ... n i`, so no coalition disjoint from `G` is ever decisive to overturn `majorityRule`).

3. **Two-Date Foreseen Self-Governing Charters (`foreseen_self_governing_charters`)**
   - For any levy `0 < lam ≤ 1 / 500` and any second constitutional convention date `T : ℕ`, both the claims-weighted town (`majorityRule`) and the headcount town (`headsRule (Fin 3)`) admit **one equilibrium tuple** each at which households optimize forever, all node accounts hold (`NodeLinks`), `lam` stands unbeaten on the institutional budget menu `{l | lam ≤ l}` (`¬ Moves ... (ySize ... l) ↔ lam ≤ l`), voters endogenously set opposite tax splits (`0` vs `1`) and compute investment, and both charters survive two-date foreseen constitutional re-voting at date `0` and date `T`.

4. **Sharpness (`unprotected_zero_levy_defunds_NEGATIVE`) and Calibrated Yearly Stochastic Witness (`self_governing_yearly_witness`)**
   - Dropping the institutional viability floor from a node-myopic budget menu (`0 ∈ menu`) lets `0` beat any positive administrative levy (`zero_on_menu_NEGATIVE`).
   - Concrete three-household yearly economy (`(townW majorityRule 1 1).toVData`) with `1 / 4` annual budget-cut shocks that close primary financing at `[true]`, unified at one tuple.
-/

namespace CoreSelfGoverningLoop

open Finset Filter Topology
open VotingRulesOnMenu (VotingRule majorityRule)
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk
  CompleteLoopRepairTree CompleteLoopRepairLedger CompleteLoopRepairInfinite
  CompleteLoopNodeRange CompleteLoopVoteTreeHouse CompleteLoopVoteMarket CompleteLoopVoteTree
  CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange CompleteLoopVoteTreeCut
  CompleteLoopVoteTreeJoin CompleteLoopAmendMotion CompleteLoopAmendForever CompleteLoopAmendSize
  CompleteLoopLongShare CompleteLoopLongShareWorkers CoreFirstCharter CoreAboveStays CoreBothKeep
  CoreLockCost CoreForesight CoreLaterVotes
open CompleteLoopAmend CompleteLoopVoteNode CorePriceWhenShut CoreRuleKeepsItself CompleteLoopRepairLedger CompleteLoopVoteTight CompleteLoopTreeRangeWitness CompleteLoopVoteTreeWitness
open CompleteLoopVoteTreeJoin (first_cut_inf)

universe u

/-! ## 1. Levy-Size Ballot Under Arbitrary Weighted Quota Rules -/

section SizeBallotGeneral

variable {S : Type u} [Fintype S] {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- **General all-payer levy-size ballot characterization (PROVED).**
Under any voting rule at node `n` with `1 / 2 ≤ quota < 1` and positive total weight (covering both `majorityRule` and `headsRule`), whenever every household bears a positive share of the levy at `n`, a candidate levy rate `l` fails to beat `W.lam n` if and only if `W.lam n ≤ l`. -/
theorem general_size_ballot_of_bears
    {W : VInf S I κ J} {lbar c : ℝ} {k : ℕ} {z : Plan (IHist S)} {a : I → IHist S → ℝ}
    (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hA : W.Alloc c z a) {n : IHist S}
    (hY : 0 < yN (W.full c) plain z n)
    (hx : ∀ j, 0 ≤ xN (W.full c) plain z a n j)
    (hq_lt : ((W.full c).rl n).quota < 1)
    (hW_pos : 0 < ∑ j, ((W.full c).rl n).weights (xN (W.full c) plain z a n) j)
    (hB : ∀ j, 0 < bears (W.full c) z a n j)
    (l : ℝ) :
    ¬ W.Moves c z a n (ySize (W.full c) z a n l) ↔ W.lam n ≤ l := by
  constructor
  · intro hn
    by_contra hlt
    have hl : l < W.lam n := lt_of_not_ge hlt
    refine hn ⟨univ, ?_, fun i _ => smaller_gain b ho hA hl hY (hB i)⟩
    have hq : (W.rl n).quota < 1 := hq_lt
    have hWp : 0 < ∑ j, (W.rl n).weights (xN (W.full c) plain z a n) j := hW_pos
    have h := mul_lt_mul_of_pos_right hq hWp
    unfold VotingPower.Decisive VotingPower.weight
    simpa [one_mul] using h
  · rintro hl ⟨G, hG, hg⟩
    obtain ⟨i, hi⟩ := decisive_nonempty (W.keep.quota b.quota n) hx hG
    exact larger_no_gain b ho hA hl hY.le (hB i).le (hg i hi)

end SizeBallotGeneral

/-! ## 2. Stochastic Infinite-Horizon Self-Governing Loop at One Tuple -/

section StochasticJoin

variable {St : Type u} [Fintype St] {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- **Stochastic infinite-horizon self-governing loop at one equilibrium tuple (PROVED).**
Unites `Complete` (`complete_no_last_date`), endogenous levy-size voting (`size_ballot`, `tight_least`), endogenous levy-split and compute-investment voting (`claims_vote`), and dynamic shock-tree constitutional persistence (`above_stays`, non-decisiveness of every coalition disjoint from `G`) at a single tuple `(cT, z, a)`. -/
theorem stochastic_self_governing_loop [DecidableEq St] [Nonempty St]
    {D : VData I κ J} {lbar u : ℝ} {G : Finset I}
    {e : St → Disturbance} {x0 : InstitutionalState} {P : List St → St → ℝ}
    (b : VoteBase D lbar) (hC : Classes D G)
    (hw : 1 / 2 ≤ ∑ i ∈ G, D.ℓ i)
    (hr : D.rule = majorityRule)
    (hx0 : InstitutionalViability x0) (hbud : x0.budget ≤ adminCost x0)
    (hs : ∀ s, e s ≠ Disturbance.costSurge)
    (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hu : 0 < u) (hl : ((2 * adminCost x0 : ℕ) : ℝ) * u ≤ lbar) :
    let W := onTree e x0 (tightRule x0) P D u
    ∃ (m0 M cT ch : ℝ) (z : Plan (IHist St)) (a : I → IHist St → ℝ),
      0 < m0 ∧ 0 < cT ∧
      Complete e x0 (tightRule x0) P D u cT z a ∧
      (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
      (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧
      (∀ (n : IHist St) (g : ℕ),
        ¬ W.Moves cT z a n (ySize (W.full cT) z a n (g * u)) ↔
          repairCost (stateAt e x0 (tightRule x0) (ihl n)) Disturbance.none ≤ g) ∧
      ∀ n : IHist St,
        (0 < W.lam n → z n 2 = D.tlo) ∧
        1 / 2 < ∑ i ∈ G, xN (W.full cT) plain z a n i ∧
        (∀ i ∈ G, D.ℓ i < xN (W.full cT) plain z a n i) ∧
        (∀ j ∉ G, xN (W.full cT) plain z a n j < D.ℓ j) ∧
        ∀ H : Finset I, Disjoint H G →
          ¬ VotingPower.Decisive ((majorityRule (I := I)).weights (xN (W.full cT) plain z a n))
              (majorityRule (I := I)).quota H := by
  have : Nonempty I := ⟨hC.some_in.choose⟩
  have hf : tightRule x0 ∈ Keeps (St := St) (adminCost x0) (2 * adminCost x0) := fun _ x => by
    unfold tightRule raiseRule
    split_ifs with hx
    · exact ⟨le_rfl, fun _ => le_rfl⟩
    · exact ⟨by omega, fun h' => absurd h' hx⟩
  have hok_inst : InfOK (instV D e x0 (tightRule x0) P u) lbar 1 :=
    inst_ok (D := D) hx0 hs hP hP1 hu.le hl hf
  have hsame : instV D e x0 (tightRule x0) P u = onTree e x0 (tightRule x0) P D u := rfl
  have hok : InfOK (onTree e x0 (tightRule x0) P D u) lbar 1 := hsame ▸ hok_inst
  obtain ⟨m0, M, cT, ch, z, a, hm0, hcT, hcomp, hband, hcap⟩ :=
    complete_no_last_date (k := 1) b (fun j => Or.inl (hC.works j))
      hu.le hx0 hP hP1 hok.lam_le hok.rows
  set W := onTree e x0 (tightRule x0) P D u
  have hlinks : ∀ n, NodeLinks (W.full cT) z a n := fun n => (hcomp.chain n).1
  have hz_pos : ∀ n, 0 < z n 0 := fun n => hm0.trans_le (hband n).1
  refine ⟨m0, M, cT, ch, z, a, hm0, hcT, hcomp, hband, hcap, fun n g => ?_, fun n => ?_⟩
  · have hsb := size_ballot (W := W) b hC.works hok hr hcomp.votes.toAlloc hz_pos n {(g : ℝ) * u}
    simp only [Set.mem_singleton_iff, forall_eq] at hsb
    rw [hsb, ← tight_least hx0 hbud hs]
    show (levyAt e x0 (tightRule x0) (ihl n) : ℝ) * u ≤ g * u ↔ _
    rw [mul_le_mul_iff_left₀ hu, Nat.cast_le]
  · obtain ⟨hmaj, htau⟩ := CoreAboveStays.claims_vote (W := W) b hok hcomp.votes hlinks hC hr hw n
    obtain ⟨hin, hout⟩ := CoreAboveStays.above_stays (W := W) b hok hcomp.votes hlinks hC n
    refine ⟨htau, hmaj, hin, hout, fun H hdisj hdecH => ?_⟩
    have hx_nn : ∀ j, 0 ≤ xN (W.full cT) plain z a n j :=
      share_nonneg_inf b hcomp.votes.toAlloc hz_pos n
    have hx_sum : ∑ j, xN (W.full cT) plain z a n j = 1 := by
      have hK := (hlinks n).owned.1
      show ∑ j, ain (W.house cT) j (a j) n / kN (W.full cT) plain z n = 1
      rw [← sum_div, CoreReads.ain_sum b hcomp.votes.clear n, div_self hK.ne']
    have hdecG : VotingPower.Decisive
        ((majorityRule (I := I)).weights (xN (W.full cT) plain z a n))
        (majorityRule (I := I)).quota G := by
      show 1 / 2 * ∑ j, xN (W.full cT) plain z a n j < ∑ i ∈ G, xN (W.full cT) plain z a n i
      rw [hx_sum]; linarith
    exact VotingPower.quota_proper
      (fun i => (majorityRule (I := I)).weights_nonneg _ hx_nn i)
      (le_rfl : (1 / 2 : ℝ) ≤ (majorityRule (I := I)).quota)
      hdisj ⟨hdecH, hdecG⟩

/-- **Dropping the institutional viability floor lets zero defund the institution at every node (NEGATIVE).** -/
theorem unprotected_zero_levy_defunds_NEGATIVE [Nonempty St]
    {D : VData I κ J} {lbar u c : ℝ} {k : ℕ}
    {e : St → Disturbance} {x0 : InstitutionalState} {P : List St → St → ℝ}
    {z : Plan (IHist St)} {a : I → IHist St → ℝ}
    (b : VoteBase D lbar) (hℓ : ∀ j, 0 < D.ℓ j)
    (hr : D.rule = majorityRule) (ha : 0 < adminCost x0) (hu : 0 < u)
    (hok : InfOK (onTree e x0 (tightRule x0) P D u) lbar k)
    (hA : (onTree e x0 (tightRule x0) P D u).Alloc c z a)
    (hz : ∀ n, 0 < z n 0) (n : IHist St) :
    (onTree e x0 (tightRule x0) P D u).Moves c z a n
      (ySize ((onTree e x0 (tightRule x0) P D u).full c) z a n 0) :=
  zero_on_menu_NEGATIVE b hℓ hr ha hu hok hA hz n

end StochasticJoin

/-! ## 3. Foreseen Two-Date Constitutional Stability Joined with Levy-Size and Split Voting -/

section ForeseenJoin

/-- **Both self-governing charters jointly determine budget size, incidence split, compute investment, and foreseen two-date constitutional persistence at one equilibrium tuple each (PROVED).** -/
theorem foreseen_self_governing_charters {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1 / 500) (T : ℕ) :
    (∃ K q : ℝ, 0 < K ∧ 0 < q ∧
      let W := smallW majorityRule K q lam
      let z := still K q 0
      let a : Fin 3 → IHist Unit → ℝ := fun j _ => W.x0 j * K
      W.VoteEq q z a ∧
      (∀ n, NodeLinks (W.full q) z a n) ∧
      (∀ n, z n 2 = 0) ∧
      (∀ (n : IHist Unit) (l : ℝ), ¬ W.Moves q z a n (ySize (W.full q) z a n l) ↔ lam ≤ l) ∧
      (∀ c' ≤ q, ∀ z' a', (charter W (headsRule (Fin 3))).VoteEq c' z' a' →
        ¬ VotingPower.Decisive (W.rule.weights W.x0) W.rule.quota
            (@Finset.filter _ (fun j => LifeGain W q z a (charter W (headsRule (Fin 3))) c' z' a' j) (Classical.decPred _) univ) ∧
        ¬ VotingPower.Decisive (W.rule.weights W.x0) W.rule.quota
            (@Finset.filter _ (fun j => LifeGainFrom W q z a (charter W (headsRule (Fin 3))) c' z' a' T j) (Classical.decPred _) univ)) ∧
      ∀ (r1 : VotingRule (Fin 3)) (hq1 : 1 / 2 ≤ r1.quota) (hc1 : ∀ j, Continuous fun x => r1.weights x j)
        (c' : ℝ), c' ≤ q → ∀ z' a',
        (twoRules W T (headsRule (Fin 3)) r1 le_rfl (fun _ => continuous_const) hq1 hc1).VoteEq c' z' a' →
          ¬ VotingPower.Decisive ((headsRule (Fin 3)).weights
              (xN ((twoRules W T (headsRule (Fin 3)) r1 le_rfl (fun _ => continuous_const) hq1 hc1).full c') plain z' a' (at' T)))
              (headsRule (Fin 3)).quota ({0} : Finset (Fin 3))) ∧
    (∃ K q : ℝ, 0 < K ∧ 0 < q ∧
      let W := smallW (headsRule (Fin 3)) K q lam
      let z := still K q 1
      let a : Fin 3 → IHist Unit → ℝ := fun j _ => W.x0 j * K
      W.VoteEq q z a ∧
      (∀ n, NodeLinks (W.full q) z a n) ∧
      (∀ n, z n 2 = 1) ∧
      (∀ (n : IHist Unit) (l : ℝ), ¬ W.Moves q z a n (ySize (W.full q) z a n l) ↔ lam ≤ l) ∧
      (∀ c' ≤ q, ∀ z' a', (charter W majorityRule).VoteEq c' z' a' →
        ¬ VotingPower.Decisive (W.rule.weights W.x0) W.rule.quota
            (@Finset.filter _ (fun j => LifeGain W q z a (charter W majorityRule) c' z' a' j) (Classical.decPred _) univ) ∧
        ¬ VotingPower.Decisive (W.rule.weights W.x0) W.rule.quota
            (@Finset.filter _ (fun j => LifeGainFrom W q z a (charter W majorityRule) c' z' a' T j) (Classical.decPred _) univ)) ∧
      ∀ (r1 : VotingRule (Fin 3)) (hq1 : 1 / 2 ≤ r1.quota) (hc1 : ∀ j, Continuous fun x => r1.weights x j)
        (c' : ℝ), c' ≤ q → ∀ z' a',
        (twoRules W T majorityRule r1 le_rfl (fun j => continuous_apply j) hq1 hc1).VoteEq c' z' a' →
          1 / 2 < xN ((twoRules W T majorityRule r1 le_rfl (fun j => continuous_apply j) hq1 hc1).full c') plain z' a' (at' T) 0 ∧
          ¬ VotingPower.Decisive ((majorityRule (I := Fin 3)).weights
              (xN ((twoRules W T majorityRule r1 le_rfl (fun j => continuous_apply j) hq1 hc1).full c') plain z' a' (at' T)))
              (majorityRule (I := Fin 3)).quota ({1, 2} : Finset (Fin 3))) := by
  classical
  constructor
  · obtain ⟨K, q, _Kb, hK, hq, S, hcq, hv, hall⟩ := claims_path h0 h1
    set W := smallW majorityRule K q lam
    set z : Plan (IHist Unit) := still K q 0
    set a : Fin 3 → IHist Unit → ℝ := fun j _ => W.x0 j * K
    have hl : ∀ n, NodeLinks (W.full q) z a n := S.links hcq.ge hv
    have S' := S.charter (r := headsRule (Fin 3)) le_rfl (fun _ => continuous_const)
    have hC : Classes W.toVData ({0} : Finset (Fin 3)) := small_classes majorityRule K q lam
    refine ⟨K, q, hK, hq, hv, hl, fun _ => rfl, fun n l => ?_, fun c' hc' z' a' h' => ?_,
      fun r1 hq1 hc1 c' hc' z' a' h2 => ?_⟩
    · have hsb := size_ballot (W := W) S.base S.works S.ok rfl hv.toAlloc (fun _ => hK) n {l}
      simpa only [Set.mem_singleton_iff, forall_eq, W, z, a, smallW] using hsb
    · have hl' := S'.links (hc'.trans hcq.ge) h'
      have hC' : Classes (charter W (headsRule (Fin 3))).toVData ({0} : Finset (Fin 3)) :=
        ⟨hC.works, hC.β, hC.σ, hC.inside, hC.apart, hC.some_in, hC.some_out⟩
      have hs : ∀ n, z' n 2 = 1 := fun n =>
        CoreAboveStays.heads_vote S'.base S'.ok h' hl' hC' rfl (by simp) n h0
      obtain ⟨_, hndec⟩ := hall _ _ _ S' c' hc' z' a' h' hs
      refine ⟨hndec, fun hdecT => hndec ?_⟩
      refine VotingPower.decisive_mono (fun i => W.rule.weights_nonneg W.x0 S.base.x0_nonneg i) (fun j hj => ?_) hdecT
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      exact (lifeGainFrom_iff (S.base.reg.β_pos j)).1 hj
    · have hl2 := twoRules_steady_links S (hc'.trans hcq.ge) h2
      obtain ⟨-, hnd⟩ := no_undo_heads_at_T S.base S.ok h2 hl2 hC (by simp)
      exact hnd ({0} : Finset (Fin 3)) (Subset.refl _)
  · obtain ⟨K, q, _Kb, hK, hq, S, hcq, hv, hall⟩ := heads_path h0 h1
    set W := smallW (headsRule (Fin 3)) K q lam
    set z : Plan (IHist Unit) := still K q 1
    set a : Fin 3 → IHist Unit → ℝ := fun j _ => W.x0 j * K
    have hl : ∀ n, NodeLinks (W.full q) z a n := S.links hcq.ge hv
    have S' := S.charter (r := majorityRule) le_rfl (fun j => continuous_apply j)
    have hC : Classes W.toVData ({0} : Finset (Fin 3)) := small_classes (headsRule (Fin 3)) K q lam
    refine ⟨K, q, hK, hq, hv, hl, fun _ => rfl, fun n l => ?_, fun c' hc' z' a' h' => ?_,
      fun r1 hq1 hc1 c' hc' z' a' h2 => ?_⟩
    · have hKn : 0 < kN (W.full q) plain z n := kN_pos_inf (c := q) S.base (fun _ => hK) n
      have hY : 0 < yN (W.full q) plain z n :=
        S.base.mreg.Y_pos (cap_pos_inf (c := q) S.base (fun _ => hK) hv.build hv.share_mem n).1 hKn
      have hx : ∀ j, 0 ≤ xN (W.full q) plain z a n j :=
        share_nonneg_inf S.base hv.toAlloc (fun _ => hK) n
      have hB : ∀ j : Fin 3, 0 < bears (W.full q) z a n j := by
        intro j
        have hz2 : z n 2 = 1 := rfl
        have hK0 : W.P.K0 = K := rfl
        have hain : ain (frame (W.full q) fun j => CrraGeneralSigma.crraUtility ((W.full q).σ j))
            j (a j) n = W.x0 j * K := by
          rcases hpar : (W.full q).tr.par n with _ | m
          · have hpar' : (itree Unit).par n = none := by
              simpa [VInf.full] using hpar
            simp [ain, frame, hpar', VInf.full, hK0]
          · simp [ain, frame, hpar, a]
        have hkN_eq : kN (W.full q) plain z n = K := by
          unfold kN
          rcases ((W.full q).tr).par n with _ | _
          · exact hK0
          · rfl
        have hxN : xN (W.full q) plain z a n j = W.x0 j := by
          unfold xN
          rw [hain, hkN_eq, mul_div_cancel_right₀ _ hK.ne']
        have hx0_pos : 0 < W.x0 j := by
          show 0 < (![7 / 10, 3 / 20, 3 / 20] : Fin 3 → ℝ) j
          fin_cases j <;> norm_num
        unfold bears
        rw [hz2, hxN]
        linarith
      exact general_size_ballot_of_bears S.base S.ok hv.toAlloc hY hx
        (by show (1 / 2 : ℝ) < 1; norm_num)
        (by show (0 : ℝ) < ∑ _j : Fin 3, (1 : ℝ); norm_num)
        hB l
    · have hl' := S'.links (hc'.trans hcq.ge) h'
      have hC' : Classes (charter W majorityRule).toVData ({0} : Finset (Fin 3)) :=
        ⟨hC.works, hC.β, hC.σ, hC.inside, hC.apart, hC.some_in, hC.some_out⟩
      have hs : ∀ n, z' n 2 = 0 := fun n =>
        (CoreAboveStays.claims_vote S'.base S'.ok h' hl' hC' rfl (by rw [sum_singleton]; exact le_rfl) n).2 h0
      obtain ⟨_, _, hndec⟩ := hall _ _ _ S' c' hc' z' a' h' hs
      refine ⟨hndec, fun hdecT => hndec ?_⟩
      refine VotingPower.decisive_mono (fun _ => zero_le_one) (fun j hj => ?_) hdecT
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      exact (lifeGainFrom_iff (S.base.reg.β_pos j)).1 hj
    · have hl2 := twoRules_steady_links S (hc'.trans hcq.ge) h2
      have hw : (1 / 2 : ℝ) ≤ ∑ i ∈ ({0} : Finset (Fin 3)), W.ℓ i := by rw [sum_singleton]; exact le_rfl
      obtain ⟨-, hT⟩ := no_undo_claims_at_T S.base S.ok h2 hl2 hC hw
      obtain ⟨hmaj, hnd⟩ := hT (at' T) rfl
      rw [sum_singleton] at hmaj
      exact ⟨hmaj, hnd ({1, 2} : Finset (Fin 3)) (by decide)⟩

end ForeseenJoin

/-! ## 4. Calibrated Yearly Stochastic Self-Governing Witness -/

/-- **Calibrated yearly three-household stochastic self-governing witness (PROVED).**
Applies `stochastic_self_governing_loop` by name to `(townW majorityRule 1 1).toVData` under annual `1 / 4` budget-cut shocks (`shock`, `cutP`) that close primary financing at `[true]`. At one equilibrium tuple `(cT, z, a)`, `Complete` holds, `100` administrative units (`1%` of output) stand unbeaten at the root (`g < 100` iff `g` beats `100`), every positive-levy node puts the levy on work (`z n 2 = 0`), and household `0` keeps more than half of all claims across every shock history so `{1, 2}` are never decisive to overturn `majorityRule`. -/
theorem self_governing_yearly_witness :
    let D := (townW majorityRule 1 1).toVData
    let W := onTree shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP D (1 / 10000)
    ∃ (m0 cT : ℝ) (z : Plan (IHist Bool)) (a : Fin 3 → IHist Bool → ℝ),
      0 < m0 ∧ 0 < cT ∧
      Complete shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP D (1 / 10000) cT z a ∧
      ¬ FinancingOpen (stateAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) [true]) ∧
      (∀ g : ℕ, W.Moves cT z a ⟨0, Fin.elim0⟩ (ySize (W.full cT) z a ⟨0, Fin.elim0⟩ (g * (1 / 10000))) ↔ g < 100) ∧
      ∀ n : IHist Bool,
        (0 < W.lam n → z n 2 = 0) ∧
        1 / 2 < xN (W.full cT) plain z a n 0 ∧
        ¬ VotingPower.Decisive ((majorityRule (I := Fin 3)).weights (xN (W.full cT) plain z a n))
            (majorityRule (I := Fin 3)).quota ({1, 2} : Finset (Fin 3)) := by
  set D := (townW majorityRule 1 1).toVData
  have hb : VoteBase D (1 / 50) := townW_base one_pos one_pos le_rfl (fun j => continuous_apply j)
  have hC : Classes D ({0} : Finset (Fin 3)) := small_classes majorityRule 1 1 (1 / 100)
  have hw : (1 / 2 : ℝ) ≤ ∑ i ∈ ({0} : Finset (Fin 3)), D.ℓ i := by
    rw [sum_singleton]
    show (1 / 2 : ℝ) ≤ (1 / 2 : ℝ)
    exact le_rfl
  obtain ⟨m0, _M, cT, _ch, z, a, hm0, hcT, hcomp, _, _, hsize, hcharter⟩ :=
    stochastic_self_governing_loop (St := Bool) (e := shock)
      (x0 := canonicalInstitutionalState) (P := cutP) (u := 1 / 10000)
      hb hC hw rfl canonical_institutional_viability canonical_tight.1
      (fun s => by cases s <;> decide)
      (fun _ s => by cases s <;> norm_num [cutP]) cutP_law.2
      (by norm_num)
      (by rw [canonical_tight.2]; norm_num)
  refine ⟨m0, cT, z, a, hm0, hcT, hcomp, first_cut_inf, fun g => ?_, fun n => ?_⟩
  · rw [← not_iff_not, hsize ⟨0, Fin.elim0⟩ g]
    have h100 : repairCost (stateAt shock canonicalInstitutionalState
        (tightRule canonicalInstitutionalState) (ihl (⟨0, Fin.elim0⟩ : IHist Bool))) Disturbance.none = 100 := by
      show repairCost canonicalInstitutionalState Disturbance.none = 100
      decide
    rw [h100, not_lt]
  · obtain ⟨htau, hmaj, _, _, hnd⟩ := hcharter n
    rw [sum_singleton] at hmaj
    exact ⟨htau, hmaj, hnd ({1, 2} : Finset (Fin 3)) (by decide)⟩

end CoreSelfGoverningLoop

#print axioms CoreSelfGoverningLoop.general_size_ballot_of_bears
#print axioms CoreSelfGoverningLoop.stochastic_self_governing_loop
#print axioms CoreSelfGoverningLoop.unprotected_zero_levy_defunds_NEGATIVE
#print axioms CoreSelfGoverningLoop.foreseen_self_governing_charters
#print axioms CoreSelfGoverningLoop.self_governing_yearly_witness
