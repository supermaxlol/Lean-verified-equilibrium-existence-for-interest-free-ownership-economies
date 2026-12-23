/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteTreeBounds
import CompleteLoopVoteTreeHours

/-!
# Owners who do not work

The theorems on votes and chosen hours ask only that each household has some
labour or starts with some claims (`able`). This file is the use for a
household that owns and never works.

- `owners_witness` (**PROVED**): the yearly economy with two households. One owns
  all claims at the start and has no efficiency at work. The other works and
  starts with nothing. On trees of every length there is a vote equilibrium
  with the chain at every node. The owner works zero hours and always consumes,
  and capital stays above one floor.
- `owners_floor` (**PROVED**): a floor of the owner's consumption that does not
  use the length of the tree. It needs `β (1 - δ) ^ (1 - σ) < 1`, so that
  consuming a fixed part of the claims at each date is worth a finite amount.
  `owners_floor_witness` applies it to the same yearly economy.
- `no_means_NEGATIVE` (**NEGATIVE**): drop `able`. A household with neither
  labour nor claims cannot consume, so there is no vote equilibrium.

## How the owner is covered

- **Capital** (`CompleteLoopNodeRange.node_step`): the floor at a closed node uses
  what a household gets back on its claims, and no household's labour.
- **Existence** (`CompleteLoopVoteTree.held_equilibrium_exists`): equilibria with a
  small equal part of labour, as that part goes to zero.

## Limits

- `owners_floor` uses the worst return, `1 - δ` at every date. Returns in the band
  are higher, so its condition is stronger than it has to be. At patience
  `0.96` or `0.94`, depreciation `0.08` and curvature two it fails. Without a
  condition of this kind a floor that ignores the length is **OPEN** here. The
  floor in `CompleteLoopVoteTree.mix_floor` needs no condition and uses the tree.
- The tree is finite.
-/

namespace CompleteLoopVoteTreeOwners

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopTree CompleteLoopRepairRisk CompleteLoopRepairTree
  CompleteLoopRepairEquilibrium CompleteLoopHours CompleteLoopHoursMarket CompleteLoopVoteHours
  CompleteLoopTreeRangeWitness CompleteLoopVoteEconomy CompleteLoopVoteMarket
  CompleteLoopVoteTreeHouse CompleteLoopVoteTree CompleteLoopVoteTreeChain
  CompleteLoopVoteTreeRange CompleteLoopVoteTreeWitness CompleteLoopVoteTreeHours
  CompleteLoopVoteTreeBounds CrraGeneralSigma

/-! ## A floor of consumption without labour -/

/-- The floor of consumption at date `t` and chance `p`, when the household
could always carry out the part `q` of its claims and consume the part `s`. -/
noncomputable def oLow (σ β q s x : ℝ) (t : ℕ) (p : ℝ) : ℝ :=
  (β ^ t * p / ((s * x) ^ (1 - σ) * (1 / (1 - β * q ^ (1 - σ))))) ^ (1 / (σ - 1))

/-- **An owner's floor of consumption (PROVED).** Income from work may be
zero. Returns are at least what is left after depreciation. -/
theorem best_owner_floor {Nd I : Type*} [Fintype Nd] [DecidableEq Nd] {T : TreeEcon Nd I}
    {σ β q s : ℝ} {r : Nd → ℝ} {y : I → Nd → ℝ} {j : I} {a : Nd → ℝ} {pr : Nd → ℝ}
    (hσ : 1 < σ) (hβ : 0 < β) (hπ : ∀ n, T.π j n = β ^ T.tr.rank n * pr n)
    (hp : ∀ n, 0 < pr n)
    (hsum : ∀ n, (∃ c, T.tr.par c = some n) →
      ∑ c ∈ univ.filter (fun c => T.tr.par c = some n), pr c = pr n)
    (hroot : ∑ n ∈ univ.filter (fun n => T.tr.par n = none), pr n ≤ 1)
    (hF : 0 < T.F0 j) (hq : 0 < q) (hs : 0 < s) (hqs : q + s ≤ 1 - T.dep)
    (hb1 : β * q ^ (1 - σ) < 1) (hr : ∀ n, 1 - T.dep ≤ r n) (hy : ∀ n, 0 ≤ y j n)
    (h : BestN T σ r y j a) (n : Nd) :
    oLow σ β q s (T.F0 j) (T.tr.rank n) (pr n) ≤ cN T r y j a n := by
  have hx : ∀ n, 0 < q ^ T.tr.rank n * T.F0 j := fun n => mul_pos (pow_pos hq _) hF
  have hain : ∀ n, ain T j (fun n => q * (q ^ T.tr.rank n * T.F0 j)) n
      = q ^ T.tr.rank n * T.F0 j := fun n => by
    unfold ain
    rcases hp : T.tr.par n with _ | m
    · simp [T.tr.rank_root n hp]
    · rw [T.tr.rank_par n m hp, pow_succ]; ring
  have h1 := best_low (b := fun n => q * (q ^ T.tr.rank n * T.F0 j))
    (low := fun n => s * (q ^ T.tr.rank n * T.F0 j))
    (B := (s * T.F0 j) ^ (1 - σ) * (1 / (1 - β * q ^ (1 - σ)))) hσ
    (fun n => by rw [hπ]; exact mul_pos (pow_pos hβ _) (hp n)) h
    (fun n => ⟨(mul_pos hq (hx n)).le, fun _ => by
      rw [hain]; exact mul_le_mul_of_nonneg_right (by linarith) (hx n).le⟩)
    (fun n => mul_pos hs (hx n)) (fun n => by
      unfold cN
      rw [hain]
      have := mul_le_mul_of_nonneg_right (hqs.trans (hr n)) (hx n).le
      linarith [hy n]) (by
      have h2 := weights_le (tr := T.tr) (mul_pos hβ (Real.rpow_pos_of_pos hq (1 - σ))) hb1 hp
        hsum hroot
      refine le_trans (le_of_eq ?_)
        (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (mul_pos hs hF).le (1 - σ)))
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      have e1 : (q ^ T.tr.rank k) ^ (1 - σ) = (q ^ (1 - σ)) ^ T.tr.rank k := by
        rw [← Real.rpow_natCast q, ← Real.rpow_natCast (q ^ (1 - σ)), ← Real.rpow_mul hq.le,
          ← Real.rpow_mul hq.le, mul_comm]
      rw [hπ, show s * (q ^ T.tr.rank k * T.F0 j) = (s * T.F0 j) * q ^ T.tr.rank k by ring,
        Real.mul_rpow (mul_pos hs hF).le (pow_pos hq _).le, e1, mul_pow]
      ring) n
  rwa [hπ] at h1

universe w

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- **Owners never consume less than a floor that ignores the length of the
tree (PROVED).** For a household that starts with some claims, with or without
labour. The floor depends on the date and the chance of the node only. -/
theorem owners_floor {D : VData I κ J} {lbar : ℝ} (b : VoteBase D lbar) {j : I}
    (hj : 0 < D.x0 j) (hβ : D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1) :
    ∃ f : ℕ → ℝ → ℝ, (∀ t p, 0 < p → 0 < f t p) ∧
      ∀ (Nd : Type w) [Fintype Nd] [DecidableEq Nd] (V : VTree Nd I κ J) (M ch : ℝ) (ψ : Nd → ℝ),
        V.toVData = D → VHypT V lbar M ch ψ →
        (∀ n, (∃ c, V.tr.par c = some n) →
          ∑ c ∈ univ.filter (fun c => V.tr.par c = some n), V.pr c = V.pr n) →
        ∑ n ∈ univ.filter (fun n => V.tr.par n = none), V.pr n ≤ 1 →
        ∀ z a, VoteEq V plain z a →
          (∀ n, CompleteLoopVoteTree.Inner V n → ψ n ≤ z n 0 ∧ z n 0 ≤ M) →
          ∀ n, f (V.tr.rank n) (V.pr n) ≤ CompleteLoopVoteTreeChain.cons V z a j n := by
  have hd : 0 < 1 - D.P.δ := by linarith [b.δ_lt_one]
  -- a part a little below what is left after depreciation
  obtain ⟨q, ⟨hq0, hq1⟩, hqb⟩ : ∃ q, (0 < q ∧ q < 1 - D.P.δ) ∧
      D.P.β j * q ^ (1 - D.σ j) < 1 := by
    have h1 : Tendsto (fun q : ℝ => D.P.β j * q ^ (1 - D.σ j)) (𝓝[<] (1 - D.P.δ))
        (𝓝 (D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j))) :=
      ((Real.continuousAt_rpow_const _ _ (Or.inl hd.ne')).tendsto.mono_left
        nhdsWithin_le_nhds).const_mul _
    have h2 : ∀ᶠ q : ℝ in 𝓝[<] (1 - D.P.δ), q < 1 - D.P.δ := self_mem_nhdsWithin
    exact ((((eventually_gt_nhds hd).filter_mono nhdsWithin_le_nhds).and h2).and
      (h1.eventually_lt_const hβ)).exists
  set s := 1 - D.P.δ - q with hs
  have hs0 : 0 < s := by rw [hs]; linarith
  have hx : 0 < D.x0 j * D.P.K0 := mul_pos hj b.reg.K0_pos
  have hβ0 := b.reg.β_pos j
  refine ⟨oLow (D.σ j) (D.P.β j) q s (D.x0 j * D.P.K0), fun t p hp => ?_,
    fun Nd _ _ V M ch ψ hV h hsum hroot z a hv hr n => ?_⟩
  · have h1 : 0 < 1 - D.P.β j * q ^ (1 - D.σ j) := by linarith
    exact Real.rpow_pos_of_pos (div_pos (mul_pos (pow_pos hβ0 t) hp)
      (mul_pos (Real.rpow_pos_of_pos (mul_pos hs0 hx) _) (one_div_pos.mpr h1))) _
  · subst hV
    obtain ⟨MM, hz⟩ := in_box h ((voteEq_hold_iff hr).1.mpr hv)
    have hn := nums_plain (V := V) hr
    refine best_owner_floor (T := frame V fun j => crraUtility (V.σ j)) (b.σ_gt_one j) hβ0
      (fun _ => rfl) h.pr_pos hsum hroot hx hq0 hs0 (by show q + s ≤ 1 - V.P.δ; rw [hs]; linarith)
      hqb (fun k => ?_) (fun k => ?_) (hv.best j) n
    · rw [← hn]
      have hK := kN_pos h z k
      show _ ≤ capI V (hold ψ M) z k / kN V (hold ψ M) z k
      rw [le_div_iff₀ hK]
      have h2 := mul_pos (split_pos h hz k).2.2.1 (yN_pos h hz k)
      have h3 := (spN_bounds h hz k (hz k).2.2.2).2.1
      show (1 - V.P.δ) * _ ≤ _
      unfold CompleteLoopVoteTree.capI iN
      linarith
    · rw [← hn]
      exact mul_nonneg (h.ℓ_nonneg j) (mul_pos (split_pos h hz k).2.2.2 (yN_pos h hz k)).le

/-! ## Witness -/

/-- The yearly economy with chosen hours in which only the first household can
work, with curvature `3/2`. The owner is the less patient one, at `0.94`. -/
noncomputable def ownG : HEcon (Fin 2) (Fin 1) (Fin 1) :=
  { yearG with σ := fun _ => 3 / 2, e := ![1, 0] }

theorem ownG_base :
    HoursBase ownG ![0, 1] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule (1 / 50) :=
  { yearG_base with
    hreg :=
      { yearG_base.hreg with
        e_nonneg := fun j => by fin_cases j <;> norm_num [ownG]
        works := ⟨0, by norm_num [ownG]⟩ }
    σ_gt_one := fun _ => by norm_num [ownG]
    x0_nonneg := fun j => by fin_cases j <;> norm_num
    x0_sum := by simp
    able := fun j => by
      fin_cases j
      · left; norm_num [ownG]
      · right; norm_num }

/-- **Witness (PROVED).** One household owns all claims at the start and cannot
work. The other works and starts with nothing. Votes go by claims, and budget
cuts come with chance `1/4` a year. One floor and one top of capital serve
trees of every length. On each there is a vote equilibrium with the chain at
every node, and no plan of consumption, hours and claims does better. The
owner works zero hours and consumes at every node. -/
theorem owners_witness :
    ∃ m0 M, 0 < m0 ∧ ∀ (T : ℕ) [Fintype (RHist (cutLaw (1 / 4)) T)]
      [DecidableEq (RHist (cutLaw (1 / 4)) T)],
      ∃ (V : VTree (RHist (cutLaw (1 / 4)) T) (Fin 2) (Fin 1) (Fin 1)) (z : Plan _)
        (a : Fin 2 → RHist (cutLaw (1 / 4)) T → ℝ),
        V.toVData = hoursD ownG ![0, 1] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule ∧
        VoteEq V plain z a ∧
        (∀ n, (∃ c, (reachTree (cutLaw (1 / 4)) T).par c = some n) → m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
        (∀ n, FullChainAt (reachTree (cutLaw (1 / 4)) T) (fun n => nodeList n.1) id
          canonicalInstitutionalState (raiseRule 150 200) (cutLaw (1 / 4)) V z a n) ∧
        HoursBest ownG V z a ∧
        ∀ n, 0 < hoursN ownG V z 0 n ∧ hoursN ownG V z 1 n = 0 ∧
          0 < CompleteLoopVoteTreeChain.cons V z a 1 n := by
  obtain ⟨m0, M, c, h1, -, -, -, h⟩ := hours_votes_chain ownG_base (u := 1 / 10000) (by norm_num) 1
  refine ⟨m0, M, h1, fun T _ _ => ?_⟩
  have hv := canonical_institutional_viability
  obtain ⟨z, a, e1, e2, e3, e4, e5⟩ := h Disturbance id canonicalInstitutionalState
    (raiseRule 150 200) (cutLaw (1 / 4)) T hv (cutLaw_nonneg quarter0 quarter1) (cutLaw_sum _)
    (fun n => by
      have hl : (levyAt id canonicalInstitutionalState (raiseRule 150 200) (nodeList n.1) : ℝ)
          ≤ 200 := by
        exact_mod_cast raise_le _ _
      linarith) (raise_row hv fun h s hr _ => wit_le _ hr)
  refine ⟨_, z, a, rfl, e1, e2, e3, e5, fun n => ?_⟩
  have hw := (e4 n).market.2.2.2.1.1
  refine ⟨?_, ?_, ((e3 n).1.saving 1).2⟩
  · show 0 < (_ * (1 : ℝ) / 1) ^ (1 : ℝ)
    rw [Real.rpow_one, mul_one, div_one]; exact hw
  · show (_ * (0 : ℝ) / 1) ^ (1 : ℝ) = 0
    rw [Real.rpow_one, mul_zero, zero_div]

/-- **Witness (PROVED).** The owner of the same yearly economy never consumes
less than one floor of the date and the chance, on trees of every length. -/
theorem owners_floor_witness :
    ∃ (f : ℕ → ℝ → ℝ) (cT : ℝ), (∀ t p, 0 < p → 0 < f t p) ∧ ∀ (T : ℕ)
      [Fintype (RHist (cutLaw (1 / 4)) T)] [DecidableEq (RHist (cutLaw (1 / 4)) T)],
      ∃ z a, VoteEq (voteOn (reachTree (cutLaw (1 / 4)) T) (fun n => nodeList n.1) id
          canonicalInstitutionalState (raiseRule 150 200) (cutLaw (1 / 4))
          (hoursD ownG ![0, 1] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule) (1 / 10000)
          fun _ => cT) plain z a ∧
        ∀ n, f ((reachTree (cutLaw (1 / 4)) T).rank n) (histProb (cutLaw (1 / 4)) (nodeList n.1))
          ≤ CompleteLoopVoteTreeChain.cons (voteOn (reachTree (cutLaw (1 / 4)) T)
            (fun n => nodeList n.1) id canonicalInstitutionalState (raiseRule 150 200)
            (cutLaw (1 / 4)) (hoursD ownG ![0, 1] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule)
            (1 / 10000) fun _ => cT) z a 1 n := by
  have b := hours_base ownG_base
  have hδ : scarceP.δ = 2 / 25 := year_num.1
  have hc : (47 / 50 : ℝ) * (1 - scarceP.δ) ^ (1 - 3 / 2 : ℝ) < 1 := by
    rw [hδ, show (1 - 3 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg (by norm_num),
      ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  obtain ⟨f, hf0, hf⟩ := owners_floor b (j := 1) (by show (0 : ℝ) < 1; norm_num) (by
    have hβ : scarceP.β 1 = 47 / 50 := by
      norm_num [scarceP, CompleteLoopCapitalRange.ordP]
    show scarceP.β 1 * (1 - scarceP.δ) ^ (1 - 3 / 2 : ℝ) < 1
    rw [hβ]; exact hc)
  obtain ⟨m0, M, c, cT, ch, -, -, -, -, -, -, h⟩ := votes_consumption_floor b 1
  refine ⟨f, cT, hf0, fun T _ _ => ?_⟩
  obtain ⟨hyp, ⟨z, a, e1, -, e3⟩, -⟩ := h _ (voteOn (reachTree (cutLaw (1 / 4)) T)
    (fun n => nodeList n.1) id canonicalInstitutionalState (raiseRule 150 200) (cutLaw (1 / 4))
    (hoursD ownG ![0, 1] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule) (1 / 10000)
    fun _ => cT) rfl rfl (year_ok T) reach_root
  exact ⟨z, a, e1, hf _ _ M ch _ rfl hyp (year_ok T).pr_sum reach_root z a e1 e3⟩

/-! ## NEGATIVE: neither labour nor claims -/

/-- **NEGATIVE: drop `able`.** If a household has no labour and starts with no
claims, then no vote equilibrium exists on any tree with a first node, under
any reading, rule and numbers. That household has nothing to consume there. -/
theorem no_means_NEGATIVE {Nd : Type*} [Fintype Nd] {V : VTree Nd I κ J} {j : I}
    (hℓ : V.ℓ j = 0) (hx : V.x0 j = 0) {n : Nd} (hn : V.tr.par n = none) (ρ : Nd → ℝ → ℝ) :
    ¬ ∃ z a, VoteEq V ρ z a := by
  rintro ⟨z, a, hv⟩
  have h1 := (hv.best j).2.1 n
  have h2 := ((hv.best j).1 n).1
  have h3 : ain (frame V fun j => crraUtility (V.σ j)) j (a j) n = 0 := by
    show (match V.tr.par n with
      | none => V.x0 j * V.P.K0
      | some m => a j m) = 0
    rw [hn, hx, zero_mul]
  unfold cN at h1
  rw [h3] at h1
  have h4 : (nums V ρ z).2 j n = 0 := by
    show V.ℓ j * _ = 0
    rw [hℓ, zero_mul]
  linarith

end CompleteLoopVoteTreeOwners

#print axioms CompleteLoopVoteTreeOwners.best_owner_floor
#print axioms CompleteLoopVoteTreeOwners.owners_floor
#print axioms CompleteLoopVoteTreeOwners.ownG_base
#print axioms CompleteLoopVoteTreeOwners.owners_witness
#print axioms CompleteLoopVoteTreeOwners.owners_floor_witness
#print axioms CompleteLoopVoteTreeOwners.no_means_NEGATIVE
