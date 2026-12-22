/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteWitness

/-!
# The milestone chain with votes that matter

- `vote_chain_closes` (**PROVED**): every link of the milestone chain on
  one path on which votes set who pays the upkeep levy and how much
  compute rent is invested. Governance now feeds back: the voted split
  enters household income, and the voted investment enters next date's
  capacity.
- `vote_chain_witness`: an equilibrium of the witness economy with votes
  by claims, and the whole chain on it at every date.
- `split_vote_is_utility_vote` (**PROVED**): on the menu of splits, a
  household prefers the split that gives its best plan more utility.
- `invest_vote_is_utility_vote` (**PROVED**): against the share in force, a
  household prefers another investment share exactly when that share
  leaves it positive wealth and gives its best plan more utility.
- `levy_moves_witness`: an economy with an equilibrium, on all of whose
  equilibria the levy falls on wages at date 0 and on capital income
  from some date on, with votes by claims throughout.
- `slack_NEGATIVE`: with capacity above demand there is no rent, so
  whatever the vote nothing is invested and capacity wears out.
- `unpayable_split_NEGATIVE`: drop `share_hi` and keep every other
  condition (upkeep `3/10` of output, wage share `1/4`). The owner holds
  the majority of claims and strictly prefers the whole levy on wages to
  any other split, but wages cannot pay it. Its last part, that an idle
  institution leaves its viable set, is a separate fact from Stage 1862.
  Nothing here links it to the unpaid levy on the path.
-/

namespace CompleteLoopVoteChain

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure EndogenousLoopGaps
  CompleteLoopCore CompleteLoopSavingWorkers CompleteLoopVoteShares
  CompleteLoopProduction CompleteLoopRationed CompleteLoopJoins CompleteLoopWorkers
  CompleteLoopVoteEconomy CompleteLoopVoteBallot CompleteLoopVoteEffects CompleteLoopVoteExistence
  CompleteLoopVoteWitness

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J]

/-- **What household `j` owes for upkeep** under the voted split: its claim
share of capital income's part and its labour share of the wage part. -/
noncomputable def owes (E : VoteEcon I κ J) (z : Path) (j : I) (t : ℕ) : ℝ :=
  xV E z t j * (z t 1 * E.lam t * YV E z t) + E.ℓ j * ((1 - z t 1) * E.lam t * YV E z t)

/-- The milestone chain with votes, at date `t`. -/
def VoteChain (E : VoteEcon I κ J) (u : ℝ) (x0 : InstitutionalState) (d : ℕ → Disturbance)
    (z : Path) (t : ℕ) : Prop :=
  -- Events, Evidence, Recognition
  instPath x0 d (t + 1) = successorState (instPath x0 d t)
    (maintenanceAction (instPath x0 d t)) (d t) ∧
  KEvidence (instPath x0 d t) ∧
  ((instPath x0 d t).spec = x0.spec ∧
    InteroperableUnder (instPath x0 d t).standard (instPath x0 d t).spec
      (instPath x0 d t).financingSpec) ∧
  -- Contracts: what each household owes under the voted split, and the total
  ((∀ j, 0 ≤ owes E z j t) ∧ ∑ j, owes E z j t = E.lam t * YV E z t) ∧
  -- Financing: the two voted parts add to the upkeep the institution needs
  (z t 1 * E.lam t * YV E z t + (1 - z t 1) * E.lam t * YV E z t
    = u * YV E z t * ((4 * adminCost (instPath x0 d t) : ℕ) : ℝ)) ∧
  -- Production: compute clears on the date's capacity and is paid its share
  (ClearsAt (atCap E.P (CV E z t)) (KV E z t) (clearPC (atCap E.P (CV E z t)) (KV E z t)).1
      (clearPC (atCap E.P (CV E z t)) (KV E z t)).2 ∧
    YV E z t = outR (atCap E.P (CV E z t)) (KV E z t) ∧
    rnV E z t = rent (atCap E.P (CV E z t)) (KV E z t) ∧
    (0 < rnV E z t ↔ CV E z t < computeAt E.P (KV E z t))) ∧
  -- Household income: both sides are left with something after their part
  (0 < capV E z t ∧ 0 < wV E z t) ∧
  -- Saving: every budget holds, before the levy and with the levy owed taken
  -- out, and every plan is optimal
  (∀ j, cV E z j t + FV E z j (t + 1) = RV E z t * FV E z j t + E.ℓ j * wV E z t ∧
    cV E z j t + FV E z j (t + 1)
      = xV E z t j * (E.P.α * YV E z t + (rnV E z t - IV E z t))
        + E.ℓ j * ((1 - E.P.α - E.P.γ) * YV E z t) - owes E z j t) ∧
  (∀ j T (c F : ℕ → ℝ), F 0 = E.P.x0 j * E.P.K0 → (∀ s, 0 ≤ F s) → (∀ s, s < T → 0 < c s) →
    (∀ s, s < T → c s + F (s + 1) = RV E z s * F s + E.ℓ j * wV E z s) →
    util (E.P.β j) c T ≤ util (E.P.β j) (cV E z j) T + E.P.β j ^ T / (1 - E.P.β j)) ∧
  -- Ownership: claims clear and are never negative
  (∑ j, FV E z j t = KV E z t ∧ ∀ j, 0 ≤ FV E z j t) ∧
  -- Governance: no split and no investment share beats the one in force
  ((∀ τ ∈ Set.Icc E.tlo E.thi, ¬ Carries E.rule (xV E z t) (payT E z t) τ (z t 1)) ∧
    ∀ θ ∈ Set.Icc (0 : ℝ) 1, ¬ Carries E.rule (xV E z t) (payI E z t) θ (z t 2)) ∧
  -- Governance reaches production: voted investment is next date's capacity
  (CV E z (t + 1) = (1 - E.dc) * CV E z t + z t 2 * useful E z t / E.bc ∧
    z t 2 * useful E z t ≤ rnV E z t) ∧
  -- the institution
  (InstitutionalViability (instPath x0 d t) ∧
    instPath x0 d t ∈ OWRV.RecursiveViability.Kern institutionalSys) ∧
  -- Settlement: goods balance
  ((∑ j, cV E z j t) + KV E z (t + 1) + IV E z t + E.lam t * YV E z t
    + uc E.P * min (computeAt E.P (KV E z t)) (CV E z t) = YV E z t)

/-- **The milestone chain with votes that matter (PROVED).** Voters take
coming returns, wages and votes as given, and look one date ahead on
investment. -/
theorem vote_chain_closes [Nonempty I] {E : VoteEcon I κ J} {alo ahi blo bhi : ℝ}
    (h : VHyp E alo ahi blo bhi) {u : ℝ} {x0 : InstitutionalState} {d : ℕ → Disturbance}
    (hlam : E.lam = lamI u x0 d) (hx0 : InstitutionalViability x0) {z : Path}
    (hz : IsVoteEq E alo ahi z) (t : ℕ) : VoteChain E u x0 d z t := by
  have hc := hz.toConsistent
  have hK := KV_pos h hc t
  have hC := CV_pos h hc t
  have hviab := instPath_viable x0 hx0 d t
  have hinv := hc.invest t
  refine ⟨rfl, hviab.1, ⟨CompleteLoopChain.spec_instPath x0 d t, hviab.2.1.2.2.2.2.1⟩, ?_, ?_,
    ⟨(clearing_at (atCap_regular h.reg hC) hK).1, outC_eq h.reg _ _, rentC_eq h.reg h.αγ hC hK,
      rentC_pos_iff h.reg h.αγ hC hK⟩, ⟨capV_pos h hc t, wV_pos h hc t⟩,
    fun j => ⟨budget h hc j t, ?_⟩, fun j T c F h0 h1 h2 h3 => household_optimal h hc j T h0 h1 h2 h3,
    ⟨claims_clear h hc t, fun j => mul_nonneg (shares_nonneg h hc j t) hK.le⟩,
    ⟨hz.split_unbeaten t, hz.invest_unbeaten t⟩, ⟨?_, ?_⟩,
    ⟨hviab, viable_subset_kernel hviab⟩, goods h hc t⟩
  · have hτ := (hc.box t).2.1
    have h0 := mul_nonneg (h.lam_nonneg t) (YV_pos h hc t).le
    have hτ0 : 0 ≤ z t 1 := le_trans h.tlo_nonneg hτ.1
    have hτ1 : 0 ≤ 1 - z t 1 := by linarith [hτ.2, h.thi_le_one]
    refine ⟨fun j => add_nonneg (mul_nonneg (shares_nonneg h hc j t) ?_)
      (mul_nonneg (h.ℓ_nonneg j) ?_), ?_⟩
    · rw [mul_assoc]; exact mul_nonneg hτ0 h0
    · rw [mul_assoc]; exact mul_nonneg hτ1 h0
    · unfold owes
      have hx : ∑ j, xV E z t j = 1 := claimShare_sum (ahyp h hc.box) t
      rw [sum_add_distrib, ← sum_mul, ← sum_mul, hx, h.ℓ_sum]
      ring
  · have e : E.lam t = u * ((4 * adminCost (instPath x0 d t) : ℕ) : ℝ) := by rw [hlam]; rfl
    rw [e]; ring
  · have e : RV E z t * FV E z j t = xV E z t j * capV E z t := by
      rw [← RK h hc]; unfold FV xV; ring
    rw [budget h hc, e]
    unfold owes capV wV
    ring
  · rw [capacity_law, hinv]
  · rw [← hinv]; exact (IV_bounds h hc t).2

/-- **Witness of the whole chain**, with votes by claims. -/
theorem vote_chain_witness : ∃ z, IsVoteEq shareE (3 / 5) (6 / 7) z ∧
    ∀ t, VoteChain shareE (1 / 6400) canonicalInstitutionalState surge0 z t := by
  obtain ⟨z, hz⟩ := votes_change_economy.1
  exact ⟨z, hz, fun t => vote_chain_closes share_hyp rfl canonical_institutional_viability hz t⟩

/-! ## Votes are utility votes -/

/-- **A household votes for the split that gives its best plan more
utility (PROVED).** -/
theorem split_vote_is_utility_vote [Nonempty I] {E : VoteEcon I κ J} {alo ahi blo bhi : ℝ}
    (h : VHyp E alo ahi blo bhi) {z : Path} (hz : Consistent E alo ahi z) (t : ℕ) (j : I)
    {τ τ' : ℝ} (hτ : τ ∈ Set.Icc E.tlo E.thi) (hτ' : τ' ∈ Set.Icc E.tlo E.thi) {T : ℕ}
    (hT : 0 < T) :
    planU (E.P.β j) (fun s => RV E z (t + s + 1)) (payT E z t τ j) T
        < planU (E.P.β j) (fun s => RV E z (t + s + 1)) (payT E z t τ' j) T
      ↔ payT E z t τ j < payT E z t τ' j := by
  have hpos : ∀ σ ∈ Set.Icc E.tlo E.thi, 0 < payT E z t σ j := by
    intro σ hσ
    have hY := YV_pos h hz t
    have h1 := mul_pos (cap_net_pos h t hσ) hY
    have h2 := mul_pos (wage_net_pos h t hσ) hY
    have h3 := (IV_bounds h hz t).2
    have h4 : 0 ≤ HV E z t - wV E z t := by
      have h5 := HV_succ h hz t
      have h6 := HV_nonneg h hz (t + 1)
      rw [h5] at h6
      exact nonneg_of_mul_nonneg_right h6 (RV_pos h hz (t + 1))
    have hx : 0 ≤ xV E z t j := shares_nonneg h hz j t
    have hg1 : 0 < (E.P.α - σ * E.lam t) * YV E z t + (rnV E z t - IV E z t) := by linarith
    have hg2 : 0 < (1 - E.P.α - E.P.γ - (1 - σ) * E.lam t) * YV E z t + (HV E z t - wV E z t) := by
      linarith
    unfold payT
    rcases (h.ℓ_nonneg j).eq_or_lt with h0 | h0
    · have hx0 : 0 < xV E z t j := by
        unfold xV claimShare
        rw [← h0]
        simp only [zero_mul, sub_zero]
        exact div_pos (sh_pos (ahyp h hz.box) j t) (yT_pos (ahyp h hz.box) t)
      rw [← h0, zero_mul, add_zero]
      exact mul_pos hx0 hg1
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hx hg1.le) (mul_pos h0 hg2)
  exact planU_lt_iff (h.reg.β_pos j) (lt_of_le_of_lt (h.β_hi j) h.bhi_lt_one)
    (fun s => RV_pos h hz _) (hpos τ hτ) (hpos τ' hτ') hT

/-- **A household votes for another investment share exactly when that
share leaves it positive wealth and gives its best plan more utility
(PROVED).** -/
theorem invest_vote_is_utility_vote [Nonempty I] {E : VoteEcon I κ J} {alo ahi blo bhi : ℝ}
    (h : VHyp E alo ahi blo bhi) {z : Path} (hz : Consistent E alo ahi z) (t : ℕ) (j : I)
    (θ : ℝ) {T : ℕ} (hT : 0 < T) :
    payI E z t (z t 2) j < payI E z t θ j ↔
      0 < payI E z t θ j ∧
      planU (E.P.β j) (fun s => RV E z (t + s + 1)) (payI E z t (z t 2) j) T
        < planU (E.P.β j) (fun s => RV E z (t + s + 1)) (payI E z t θ j) T := by
  have h0 : 0 < payI E z t (z t 2) j := by
    rw [payI_path hz.invest]; exact wealth_pos h hz j t
  have key : 0 < payI E z t θ j → (_ ↔ _) := fun hp =>
    planU_lt_iff (h.reg.β_pos j) (lt_of_le_of_lt (h.β_hi j) h.bhi_lt_one)
      (R := fun s => RV E z (t + s + 1)) (fun s => RV_pos h hz _) h0 hp hT
  exact ⟨fun hlt => ⟨lt_trans h0 hlt, (key (lt_trans h0 hlt)).mpr hlt⟩,
    fun hp => (key hp.1).mp hp.2⟩

/-! ## The vote changes along the path -/

/-- Two households: an owner of patience `1/8` with three fifths of the
claims, and a worker of patience `1/2` with the rest. -/
noncomputable def fP : CanonicalPrimitives (Fin 2) (Fin 1) (Fin 1) where
  β := ![1 / 8, 1 / 2]
  A := 16
  α := 1 / 2
  γ := 1 / 4
  δ := 1
  lam := 1
  Lbar := 1
  K0 := 1
  x0 := ![3 / 5, 2 / 5]
  q := fun _ => 4
  a := fun _ => 1
  cap := fun _ => (15 / 16) ^ 4
  retainedRate := 0
  floorRate := 0

/-- Votes by claims, with a constant upkeep share `1/16`. -/
noncomputable def fE : VoteEcon (Fin 2) (Fin 1) (Fin 1) where
  P := fP
  ℓ := ![0, 1]
  lam := fun _ => 1 / 16
  dc := 1 / 20
  bc := 1 / 100
  tlo := 0
  thi := 1
  rule := VotingRulesOnMenu.majorityRule

theorem fP_regular : Regular fP where
  β_pos := fun i => by fin_cases i <;> norm_num [fP]
  A_pos := by norm_num [fP]
  α_pos := by norm_num [fP]
  α_lt_one := by norm_num [fP]
  δ_le_one := by norm_num [fP]
  K0_pos := by norm_num [fP]
  x0_pos := fun i => by fin_cases i <;> norm_num [fP]
  x0_sum := by simp [fP, Fin.sum_univ_two]; norm_num
  Lbar_pos := by norm_num [fP]
  γ_pos := by norm_num [fP]
  γ_lt_one := by norm_num [fP]
  unitCost_pos := by norm_num [fP, JointComputeFactorChoice.unitCost]
  cap_nonneg := fun _ => by norm_num [fP]
  cap_pos := by norm_num [fP]

theorem fE_hyp : VHyp fE (7 / 11) (4 / 5) (1 / 8) (1 / 2) where
  reg := fP_regular
  δ_one := rfl
  ℓ_nonneg := fun j => by fin_cases j <;> norm_num [fE]
  ℓ_sum := by simp [fE, Fin.sum_univ_two]
  lam_nonneg := fun _ => by norm_num [fE]
  dc_nonneg := by norm_num [fE]
  dc_lt_one := by norm_num [fE]
  bc_pos := by norm_num [fE]
  tlo_nonneg := le_rfl
  tlo_le := by norm_num [fE]
  thi_le_one := le_rfl
  alo_pos := by norm_num
  alo_le := by norm_num
  ahi_lt_one := by norm_num
  share_lo := fun _ => by norm_num [fE, fP]
  share_hi := fun _ => by norm_num [fE, fP]
  blo_nonneg := by norm_num
  β_lo := fun j => by fin_cases j <;> norm_num [fE, fP]
  β_hi := fun j => by fin_cases j <;> norm_num [fE, fP]
  bhi_lt_one := by norm_num
  patient_labour := by
    intro j hj k
    fin_cases j
    · simp [fE] at hj
    · fin_cases k <;> norm_num [fE, fP]
  start_claims := fun j => by
    unfold yLo
    fin_cases j <;> norm_num [fE, fP]
  quota := by norm_num [fE, VotingRulesOnMenu.majorityRule]

/-- **Witness: the vote changes along the path.** An equilibrium exists,
and in every equilibrium the levy falls on wages at date 0 and on
capital income at every date from some date on. -/
theorem levy_moves_witness : (∃ z, IsVoteEq fE (7 / 11) (4 / 5) z) ∧
    ∀ z, IsVoteEq fE (7 / 11) (4 / 5) z → z 0 1 = 0 ∧ ∃ T, ∀ t ≥ T, z t 1 = 1 := by
  refine ⟨vote_equilibrium_exists fE_hyp fun j => continuous_apply j, fun z hz => ⟨?_, ?_⟩⟩
  · have ha := ahyp fE_hyp hz.box
    have hx0 : xV fE z 0 0 = 3 / 5 := claimShare_zero ha 0
    have h1 : ∑ k, xV fE z 0 k = 1 := claimShare_sum ha 0
    refine split_bottom fE_hyp hz 0 (by norm_num [fE]) (S := {0}) ?_ fun j hj => ?_
    · unfold VotingPower.Decisive VotingPower.weight
      show 1 / 2 * ∑ k, xV fE z 0 k < ∑ k ∈ {0}, xV fE z 0 k
      rw [h1, sum_singleton, hx0]; norm_num
    · rw [mem_singleton.mp hj, hx0]; norm_num [fE]
  · exact levy_moves_to_capital fE_hyp hz rfl (w := 1) rfl
      (fun k hk => by fin_cases k <;> [norm_num [fE, fP]; exact absurd rfl hk])
      ⟨0, by decide⟩ fun _ => by norm_num [fE]

/-! ## NEGATIVEs -/

/-- The witness economy with capacity 64. -/
noncomputable def slackE : VoteEcon (Fin 3) (Fin 1) (Fin 1) :=
  { shareE with P := { wP with cap := fun _ => 64 } }

theorem slack_hyp : VHyp slackE (3 / 5) (6 / 7) (1 / 8) (1 / 8) :=
  { share_hyp with
    reg := { wP_regular with
      cap_nonneg := fun _ => by norm_num [slackE]
      cap_pos := by norm_num [slackE] } }

/-- **NEGATIVE (no scarcity).** Capacity 64 against a demand of 1: the
economy has an equilibrium, and in every equilibrium the rent at date 0
is zero, every household is indifferent between all investment shares,
nothing is invested whatever was voted, and capacity falls by its loss
rate. -/
theorem slack_NEGATIVE : (∃ z, IsVoteEq slackE (3 / 5) (6 / 7) z) ∧
    ∀ z, IsVoteEq slackE (3 / 5) (6 / 7) z →
      rnV slackE z 0 = 0 ∧ (∀ θ j, payI slackE z 0 θ j = payI slackE z 0 (z 0 2) j) ∧
      IV slackE z 0 = 0 ∧ CV slackE z 1 = 304 / 5 := by
  refine ⟨vote_equilibrium_exists slack_hyp fun j => continuous_apply j, fun z hz => ?_⟩
  have hc := hz.toConsistent
  have hC : CV slackE z 0 = 64 := by
    show ∑ _j : Fin 1, (64 : ℝ) = 64
    simp
  have hD : computeAt slackE.P (KV slackE z 0) ≤ CV slackE z 0 := by
    rw [hC]
    show computeAt wP 1 ≤ 64
    rw [wP_compute one_pos, Real.one_rpow]; norm_num
  obtain ⟨h1, h2⟩ := slack_no_investment slack_hyp hc 0 hD
  have hr : rnV slackE z 0 = 0 :=
    rentC_slack slack_hyp.reg slack_hyp.αγ (CV_pos slack_hyp hc 0) (KV_pos slack_hyp hc 0) hD
  have hu : useful slackE z 0 = 0 :=
    le_antisymm (hr ▸ min_le_left _ _) (useful_nonneg slack_hyp hc 0)
  refine ⟨hr, fun θ j => payI_flat 0 hu θ j, h1, ?_⟩
  rw [h2, hC]
  show (1 - 1 / 20 : ℝ) * 64 = 304 / 5
  norm_num

/-- The witness economy with upkeep `3/10` of output. -/
noncomputable def heavyE : VoteEcon (Fin 3) (Fin 1) (Fin 1) :=
  { shareE with lam := fun _ => 3 / 10 }

/-- **NEGATIVE (drops `share_hi`, keeps every other condition).** Upkeep is
`3/10` of output and wages are `1/4`. No `ahi < 1` meets `share_hi`. The owner holds two thirds of the claims, so its vote decides,
and it strictly prefers the whole levy on wages to every other split. At
that split net wages are negative: the upkeep cannot be paid. The last
part is a separate fact from Stage 1862, not linked to the path: an idle
institution leaves its viable set. -/
theorem unpayable_split_NEGATIVE :
    VBase heavyE (4 / 9) (4 / 9) (1 / 8) (1 / 8) ∧
    (∀ ahi < 1, ¬ heavyE.P.α - heavyE.tlo * heavyE.lam 0 + heavyE.P.γ ≤ ahi * (1 - heavyE.lam 0)) ∧
    (∀ z : Path, (∀ t, z t 0 ∈ Set.Icc (1 / 10 : ℝ) (9 / 10)) →
      (∀ τ ∈ Set.Ioc (0 : ℝ) 1, Carries heavyE.rule (xV heavyE z 0) (payT heavyE z 0) 0 τ) ∧
      (z 0 1 = 0 → wV heavyE z 0 < 0)) ∧
    ¬ InstitutionalViability
      (successorState canonicalInstitutionalState idleAction Disturbance.budgetCut) := by
  refine ⟨{ share_hyp.toVBase with
      lam_nonneg := fun _ => by norm_num [heavyE]
      alo_pos := by norm_num
      alo_le := le_rfl
      ahi_lt_one := by norm_num
      share_lo := fun _ => by norm_num [heavyE, wE, wP]
      start_claims := fun j => by
        rw [sub_self, mul_zero]
        exact mul_nonneg (wP_regular.x0_pos j).le (by norm_num [yLo]) },
    fun ahi ha hc => by norm_num [heavyE, wE, wP] at hc; linarith, fun z hz => ⟨fun τ hτ => ?_, fun h0 => ?_⟩,
    idle_action_breaks_viability_NEGATIVE.1⟩
  · have ha : AHyp heavyE.P heavyE.ℓ (1 / 10) (9 / 10) (aP z) :=
      ⟨wP_regular, rfl, fun _ => by norm_num [heavyE, wE, wP], share_hyp.ℓ_nonneg, share_hyp.ℓ_sum,
        by norm_num, by norm_num, hz⟩
    have hx0 : xV heavyE z 0 0 = 2 / 3 := claimShare_zero ha 0
    have h1 : ∑ k, xV heavyE z 0 k = 1 := claimShare_sum ha 0
    refine ⟨{0}, ?_, fun j hj => ?_⟩
    · unfold VotingPower.Decisive VotingPower.weight
      show 1 / 2 * ∑ k, xV heavyE z 0 k < ∑ k ∈ {0}, xV heavyE z 0 k
      rw [h1, sum_singleton, hx0]; norm_num
    · rw [mem_singleton.mp hj]
      have h2 := payT_sub (E := heavyE) (z := z) 0 τ 0 0
      have hY : YV heavyE z 0 = 15 := Y_zero (r := VotingRulesOnMenu.majorityRule) (z := z)
      have h3 : dT heavyE z 0 0 = -(2 / 3) := by
        unfold dT; rw [hx0]; norm_num [heavyE, wE]
      rw [hY, h3] at h2
      have h4 : heavyE.lam 0 = 3 / 10 := rfl
      rw [h4] at h2
      nlinarith [hτ.1]
  · have hY : YV heavyE z 0 = 15 := Y_zero (r := VotingRulesOnMenu.majorityRule) (z := z)
    show (1 - 1 / 2 - 1 / 4 - (1 - z 0 1) * (3 / 10)) * YV heavyE z 0 < 0
    rw [h0, hY]; norm_num

end CompleteLoopVoteChain

#print axioms CompleteLoopVoteChain.vote_chain_closes
#print axioms CompleteLoopVoteChain.vote_chain_witness
#print axioms CompleteLoopVoteChain.split_vote_is_utility_vote
#print axioms CompleteLoopVoteChain.invest_vote_is_utility_vote
#print axioms CompleteLoopVoteChain.fP_regular
#print axioms CompleteLoopVoteChain.fE_hyp
#print axioms CompleteLoopVoteChain.levy_moves_witness
#print axioms CompleteLoopVoteChain.slack_hyp
#print axioms CompleteLoopVoteChain.slack_NEGATIVE
#print axioms CompleteLoopVoteChain.unpayable_split_NEGATIVE
