/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopOneOutcome

/-!
# Patient owners who never work

`CompleteLoopVoteTreeCut.vote_equilibrium_no_last_date` has one condition on a
household that never works: `β (1 - δ) ^ (1 - σ) < 1`. Can it be dropped? No. Here
is an economy that meets every other condition and has no vote equilibrium with no
last date.

## PROVED

- `finite_value`: with financing open, the best plan of a household that never works
  has a finite value. If its value fell without end, carrying a little more out of
  every node would beat it.
- `save_more`: with financing open, no household gains by carrying more out of a node.
- `patient_finite`: in the economy below, every finite tree has a vote equilibrium. So
  it is only the step to no last date that fails.

## NEGATIVE

- `patient_owner_NEGATIVE`: one worker and one owner who never works, with patience
  `0.9`, curvature two and half of capital worn out at each date. At each date the
  levy takes nearly all of the wage with chance `1/4`, and nothing otherwise. All
  conditions of the existence theorem hold but one: `β (1 - δ) ^ (1 - σ) = 1.8`.
  There is no vote equilibrium with no last date, at any floor on capacity up to the
  first capacity.

## Why it fails

The worker fears the levy and saves at every date where it does not come. So capital
stays high and its return stays below `0.59` (`path_floor`, `path_return`). Along the
dates with no levy the owner's claims lose more than two fifths at each date. The
chance of such a history falls by a quarter only. A patient owner counts these poor
histories so heavily that every plan is infinitely bad, and none is best.

## Limits

- The condition is enough, and it can't be dropped. It is not shown to be necessary in
  every economy: when returns stay high a patient owner may do well.
- The economy is made for the proof. Capital's share is one hundredth and half of
  capital wears out at each date. The numbers are not fitted.
-/

namespace CompleteLoopPatientOwner

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk CompleteLoopRepairTree
  CompleteLoopRepairInfinite CompleteLoopVoteTreeHouse CompleteLoopVoteMarket CompleteLoopVoteTree
  CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange CompleteLoopVoteNode CompleteLoopVoteTreeCut
  CompleteLoopVoteTreeJoin CompleteLoopVoteTreeBounds CompleteLoopNodeRange CompleteLoopRationed
  CompleteLoopTreeRangeWitness CompleteLoopGroupExit CompleteLoopOneOutcome CrraGeneralSigma
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par crraE crraE_eq)

universe u

variable {S : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] [Fintype S]

section General

variable {W : VInf S I κ J} {c : ℝ} {z : Plan (IHist S)} {a : I → IHist S → ℝ}

omit [Fintype S] in
theorem ain_root (j : I) (p : IHist S → ℝ) {n : IHist S} (hn : (itree S).par n = none) :
    ain (W.house c) j p n = W.x0 j * W.P.K0 := by
  have h : (W.house c).tr.par n = none := hn
  unfold ain; rw [h]; rfl

omit [Fintype S] in
theorem ain_next (j : I) (p : IHist S → ℝ) {n m : IHist S} (hn : (itree S).par n = some m) :
    ain (W.house c) j p n = p m := by
  have h : (W.house c).tr.par n = some m := hn
  unfold ain; rw [h]

/-- The value of a plan that consumes a positive amount everywhere. -/
theorem val_eq (j : I) {p : IHist S → ℝ}
    (hp : ∀ n, 0 < cN (W.house c) (W.r c z) (W.y c z) j p n) (N : ℕ) :
    valN (W.at c z (W.y c z)) 0 j p N = dsum N fun n =>
      (W.house c).π j n * crraUtility (W.σ j) (cN (W.house c) (W.r c z) (W.y c z) j p n) :=
  dsum_congr fun n _ => by
    show (W.house c).π j n * crraE (W.σ j) (cN (W.house c) (W.r c z) (W.y c z) j p n) = _
    rw [crraE_eq (hp n)]

/-- **Carrying more out of one node never gains (PROVED).** Financing is open. A household
that carries `x` more out of node `n` loses at least as much there as it gains at the
next nodes. -/
theorem save_more (h : W.VoteEq c z a) (hk : ∀ n, W.kap n = 1) (hr : ∀ n, 0 ≤ W.r c z n) (j : I)
    (n : IHist S) {x : ℝ} (hx : 0 ≤ x) (hxc : x < cN (W.house c) (W.r c z) (W.y c z) j (a j) n) :
    ∑ s, (W.house c).π j (ich n s)
        * (crraUtility (W.σ j) (cN (W.house c) (W.r c z) (W.y c z) j (a j) (ich n s) + W.r c z (ich n s) * x)
          - crraUtility (W.σ j) (cN (W.house c) (W.r c z) (W.y c z) j (a j) (ich n s)))
      ≤ (W.house c).π j n * (crraUtility (W.σ j) (cN (W.house c) (W.r c z) (W.y c z) j (a j) n)
          - crraUtility (W.σ j) (cN (W.house c) (W.r c z) (W.y c z) j (a j) n - x)) := by
  classical
  set C := cN (W.house c) (W.r c z) (W.y c z) j (a j) with hC
  set p : IHist S → ℝ := Function.update (a j) n (a j n + x) with hp
  have hpn : p n = a j n + x := Function.update_self _ _ _
  have hpk : ∀ k, k ≠ n → p k = a j k := fun k hk => Function.update_of_ne hk _ _
  have hne : ∀ k, ipar k = some n → k ≠ n := fun k hk e => by
    have := (itree S).rank_par k n hk
    rw [e] at this; omega
  have c1 : cN (W.house c) (W.r c z) (W.y c z) j p n = C n - x := by
    have e : ain (W.house c) j p n = ain (W.house c) j (a j) n := by
      rcases hq : (itree S).par n with _ | m
      · rw [ain_root j _ hq, ain_root j _ hq]
      · rw [ain_next j _ hq, ain_next j _ hq, hpk m]
        intro e; have := (itree S).rank_par n m hq; rw [e] at this; omega
    rw [hC]; unfold cN; rw [e, hpn]; ring
  have c2 : ∀ k, ipar k = some n → cN (W.house c) (W.r c z) (W.y c z) j p k = C k + W.r c z k * x :=
    fun k hk => by
      rw [hC]; unfold cN
      rw [ain_next j _ hk, ain_next j _ hk, hpn, hpk k (hne k hk)]; ring
  have c3 : ∀ k, k ≠ n → ipar k ≠ some n → cN (W.house c) (W.r c z) (W.y c z) j p k = C k :=
    fun k hk hk2 => by
      have e : ain (W.house c) j p k = ain (W.house c) j (a j) k := by
        rcases hq : (itree S).par k with _ | m
        · rw [ain_root j _ hq, ain_root j _ hq]
        · rw [ain_next j _ hq, ain_next j _ hq, hpk m]
          rintro rfl; exact hk2 hq
      rw [hC]; unfold cN; rw [e, hpk k hk]
  have hpos : ∀ k, 0 < cN (W.house c) (W.r c z) (W.y c z) j p k := fun k => by
    by_cases h1 : k = n
    · rw [h1, c1]; linarith
    · by_cases h2 : ipar k = some n
      · rw [c2 k h2]; exact add_pos_of_pos_of_nonneg (h.pos j k) (mul_nonneg (hr k) hx)
      · rw [c3 k h1 h2]; exact h.pos j k
  have hlim : Limits (W.house c) j p := fun k => by
    refine ⟨?_, fun h0 => absurd ((hk k).symm.trans h0) one_ne_zero⟩
    by_cases h1 : k = n
    · rw [h1, hpn]; linarith [(h.limits j n).1]
    · rw [hpk k h1]; exact (h.limits j k).1
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨N, h1, h2⟩ := ((h.best j p hlim hpos ε hε).and (eventually_gt_atTop (n.1 + 1))).exists
  rw [val_eq j hpos, val_eq j (h.pos j)] at h1
  have h3 := dsum_two h2 (fun k => (W.house c).π j k
      * crraUtility (W.σ j) (cN (W.house c) (W.r c z) (W.y c z) j p k)
      + -1 * ((W.house c).π j k * crraUtility (W.σ j) (C k))) fun k h4 h5 => by
    show _ * crraUtility (W.σ j) (cN (W.house c) (W.r c z) (W.y c z) j p k) + _ = 0
    rw [c3 k h4 h5]; ring
  rw [CompleteLoopTreeGain.dsum_add, dsum_cmul] at h3
  have h4 : ∑ s, ((W.house c).π j (ich n s)
        * crraUtility (W.σ j) (cN (W.house c) (W.r c z) (W.y c z) j p (ich n s))
        + -1 * ((W.house c).π j (ich n s) * crraUtility (W.σ j) (C (ich n s))))
      = ∑ s, (W.house c).π j (ich n s) * (crraUtility (W.σ j) (C (ich n s) + W.r c z (ich n s) * x)
          - crraUtility (W.σ j) (C (ich n s))) := sum_congr rfl fun s _ => by
    rw [c2 _ (ipar_ich n s)]; ring
  rw [h4, c1] at h3
  linarith

/-- **The best plan of a household that never works has a finite value (PROVED).** Financing
is open and curvature is above one. Otherwise carrying the same part more out of
every node would cost a finite amount at the first node and gain without end. -/
theorem finite_value [W.Plain] [Nonempty S] (h : W.VoteEq c z a) (hk : ∀ n, W.kap n = 1) {j : I}
    (hℓ : W.ℓ j = 0) (hσ : 1 < W.σ j) :
    ∃ B, ∀ᶠ N in atTop, dsum N (fun n => (W.house c).π j n
      * cN (W.house c) (W.r c z) (W.y c z) j (a j) n ^ (1 - W.σ j)) ≤ B := by
  set C := cN (W.house c) (W.r c z) (W.y c z) j (a j) with hC
  set σ := W.σ j with hσd
  have hs : 0 < σ - 1 := by linarith
  let r0 : IHist S := ⟨0, Fin.elim0⟩
  have hr0 : (itree S).par r0 = none := rfl
  have ha0 := owner_carries_on h hℓ r0
  have hc0 : 0 < C r0 := h.pos j r0
  have hy : ∀ n, W.y c z j n = 0 := fun n => by
    rw [VInf.Plain.y, hℓ, zero_mul]
  set η := C r0 / (2 * a j r0) with hη
  have hη0 : 0 < η := by rw [hη]; positivity
  set p : IHist S → ℝ := fun n => (1 + η) * a j n with hp
  have hroot : ∀ n : IHist S, (itree S).par n = none → n = r0 := fun n hn => by
    obtain ⟨t, v⟩ := n
    have : t = 0 := (itree S).rank_root _ hn
    subst this
    exact congrArg _ (funext fun i => i.elim0)
  have c1 : cN (W.house c) (W.r c z) (W.y c z) j p r0 = C r0 / 2 := by
    rw [hC]; unfold cN
    rw [ain_root j _ hr0, ain_root j _ hr0]
    have e : η * a j r0 = C r0 / 2 := by rw [hη]; field_simp
    have e2 : C r0 = W.r c z r0 * (W.x0 j * W.P.K0) + W.y c z j r0 - a j r0 := by
      rw [hC]; unfold cN; rw [ain_root j _ hr0]
    show _ + _ - (1 + η) * a j r0 = _
    rw [← e2]; linarith
  have c2 : ∀ n, n ≠ r0 → cN (W.house c) (W.r c z) (W.y c z) j p n = (1 + η) * C n := fun n hn => by
    rcases hq : (itree S).par n with _ | m
    · exact absurd (hroot n hq) hn
    · rw [hC]; unfold cN
      rw [ain_next j _ hq, ain_next j _ hq, hy]
      show _ * ((1 + η) * a j m) + 0 - (1 + η) * a j n = _
      ring
  have hpos : ∀ n, 0 < cN (W.house c) (W.r c z) (W.y c z) j p n := fun n => by
    by_cases hn : n = r0
    · rw [hn, c1]; linarith
    · rw [c2 n hn]; exact mul_pos (by linarith) (h.pos j n)
  have hlim : Limits (W.house c) j p := fun n =>
    ⟨mul_nonneg (by linarith) (h.limits j n).1, fun h0 => absurd ((hk n).symm.trans h0) one_ne_zero⟩
  have hcr : ∀ x, crraUtility σ x = 1 / (σ - 1) - x ^ (1 - σ) / (σ - 1) := fun x => by
    unfold crraUtility
    rw [← neg_div_neg_eq, neg_sub, neg_sub, ← sub_div]
  set θ := (1 + η) ^ (1 - σ) with hθ
  have hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
  set D := fun n => (W.house c).π j n * C n ^ (1 - σ) with hD
  set R := (W.house c).π j r0 * ((C r0 / 2) ^ (1 - σ) - θ * C r0 ^ (1 - σ)) with hR
  refine ⟨(R + (σ - 1)) / (1 - θ), ?_⟩
  filter_upwards [h.best j p hlim hpos 1 one_pos, eventually_gt_atTop 0] with N h1 hN
  rw [val_eq j hpos, val_eq j (h.pos j)] at h1
  rw [le_div_iff₀ (by linarith)]
  have hd := dsum_one (n := r0) hN (fun n => (W.house c).π j n
      * cN (W.house c) (W.r c z) (W.y c z) j p n ^ (1 - σ) + -θ * D n) fun n hn => by
    show _ * cN (W.house c) (W.r c z) (W.y c z) j p n ^ (1 - σ) + _ = 0
    rw [c2 n hn, Real.mul_rpow (by linarith) (h.pos j n).le, hD]; ring
  rw [CompleteLoopTreeGain.dsum_add, dsum_cmul] at hd
  have e1 : ∀ q : IHist S → ℝ, dsum N (fun n => (W.house c).π j n * crraUtility σ (q n))
      = 1 / (σ - 1) * dsum N (fun n => (W.house c).π j n)
        + -(1 / (σ - 1)) * dsum N fun n => (W.house c).π j n * q n ^ (1 - σ) := fun q => by
    rw [← dsum_cmul, ← dsum_cmul, ← CompleteLoopTreeGain.dsum_add]
    exact dsum_congr fun n _ => by rw [hcr]; ring
  rw [e1, e1] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hs.le
  have e2 : (σ - 1) * (1 / (σ - 1)) = 1 := by field_simp
  set X := dsum N fun n => (W.house c).π j n * cN (W.house c) (W.r c z) (W.y c z) j p n ^ (1 - σ)
  set Q := dsum N fun n => (W.house c).π j n
  have e3 : dsum N D ≤ X + (σ - 1) := by
    have e4 : (σ - 1) * (1 / (σ - 1) * Q + -(1 / (σ - 1)) * X) = Q - X := by
      linear_combination (Q - X) * e2
    have e5 : (σ - 1) * (1 / (σ - 1) * Q + -(1 / (σ - 1)) * dsum N D + 1) = Q - dsum N D + (σ - 1) := by
      linear_combination (Q - dsum N D) * e2
    have h3 : (σ - 1) * (1 / (σ - 1) * Q + -(1 / (σ - 1)) * X)
      ≤ (σ - 1) * (1 / (σ - 1) * Q + -(1 / (σ - 1)) * dsum N D + 1) := h2
    rw [e4, e5] at h3; linarith
  have e6 : X + -θ * dsum N D = R := by
    rw [hd, c1, hR, hD]; ring
  show dsum N D * (1 - θ) ≤ _
  linarith

end General

/-! ## The economy -/

/-- The technology: capital's share and compute's share are one hundredth, half of
capital wears out at each date, and a unit of capital makes about eight units. -/
noncomputable def patP : CanonicalPrimitives (Fin 2) (Fin 1) (Fin 1) where
  β := fun _ => 9 / 10
  A := 8
  α := 1 / 100
  γ := 1 / 100
  δ := 1 / 2
  lam := 1
  Lbar := 1
  K0 := 1
  x0 := fun _ => 1 / 2
  q := fun _ => 1 / 100
  a := fun _ => 1
  cap := fun _ => 81
  retainedRate := 0
  floorRate := 0

theorem patP_regular : Regular patP where
  β_pos := fun i => by norm_num [patP]
  A_pos := by norm_num [patP]
  α_pos := by norm_num [patP]
  α_lt_one := by norm_num [patP]
  δ_le_one := by norm_num [patP]
  K0_pos := by norm_num [patP]
  x0_pos := fun i => by norm_num [patP]
  x0_sum := by norm_num [patP, Fin.sum_univ_two]
  Lbar_pos := by norm_num [patP]
  γ_pos := by norm_num [patP]
  γ_lt_one := by norm_num [patP]
  unitCost_pos := by norm_num [patP, JointComputeFactorChoice.unitCost]
  cap_nonneg := fun _ => by norm_num [patP]
  cap_pos := by norm_num [patP]

/-- Output at one unit of capital. -/
noncomputable def T1 : ℝ := outY patP 1

theorem T1_eq : T1 = (8 : ℝ) ^ (100 / 99 : ℝ) := by
  have huc : uc patP = 1 / 100 := by simp [uc, patP, JointComputeFactorChoice.unitCost]
  unfold T1
  rw [CompleteLoopJoins.outY_power patP_regular one_pos, Real.one_rpow, mul_one]
  unfold CompleteLoopJoins.Atil
  rw [huc]
  norm_num [patP]

theorem T1_range : 8 ≤ T1 ∧ T1 ≤ 9 := by
  rw [T1_eq]
  constructor
  · calc (8 : ℝ) = 8 ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  · rw [← Real.rpow_le_rpow_iff (z := 99) (by positivity) (by norm_num) (by norm_num),
      ← Real.rpow_mul (by norm_num)]
    norm_num

/-- One worker, and one owner who never works. The levy falls on wages only. -/
noncomputable def patD : VData (Fin 2) (Fin 1) (Fin 1) where
  P := patP
  x0 := fun _ => 1 / 2
  σ := fun _ => 2
  ℓ := ![1, 0]
  prod := fixedL patP
  work := fun _ _ _ => 0
  dc := 0
  bc := 100
  tlo := 0
  thi := 0
  rule := VotingRulesOnMenu.majorityRule

theorem patD_base : VoteBase patD (97 / 100) where
  reg := patP_regular
  mreg := fixedL_reg patP_regular (by norm_num [patP])
  top := fixedL_top patP_regular (by norm_num [patP])
  β_lt_one := fun _ => by norm_num [patD, patP]
  σ_gt_one := fun _ => by norm_num [patD]
  ℓ_nonneg := fun j => by fin_cases j <;> norm_num [patD]
  ℓ_sum := by simp [patD, Fin.sum_univ_two]
  δ_pos := by norm_num [patD, patP]
  δ_lt_one := by norm_num [patD, patP]
  lbar_nonneg := by norm_num
  tlo_nonneg := le_rfl
  tlo_le := le_rfl
  thi_le_one := zero_le_one
  cap_ok := by show 0 * (97 / 100 : ℝ) < patP.α; norm_num [patP]
  wage_ok := by show (1 - 0) * (97 / 100 : ℝ) < 1 - patP.α - patP.γ; norm_num [patP]
  x0_nonneg := fun _ => by norm_num [patD]
  x0_sum := by simp [patD]
  able := fun _ => Or.inr (by norm_num [patD])
  work_nonneg := fun _ _ _ _ _ => le_rfl
  work_sum := fun C K _ _ => by
    show ∑ _j : Fin 2, (0 : ℝ) = (1 - patP.α - patP.γ - (1 - patP.α - patP.γ)) * _
    simp
  dc_nonneg := le_rfl
  dc_lt_one := zero_lt_one
  bc_pos := by norm_num [patD]
  quota := le_rfl
  weights_cont := fun j => continuous_apply j

/-- The levy after a history: nearly all of the wage when the last shock is bad. -/
noncomputable def fear : List Bool → ℝ
  | true :: _ => 97 / 100
  | _ => 0

theorem fear_range (h : List Bool) : 0 ≤ fear h ∧ fear h ≤ 97 / 100 := by
  unfold fear; split <;> norm_num

/-- **The economy of the counterexample.** Financing is always open. The bad shock has
chance `1/4` after every history. -/
noncomputable def patW : VInf Bool (Fin 2) (Fin 1) (Fin 1) :=
  { patD with
    lam := fun n => fear (ihl n)
    kap := fun _ => 1
    pr := fun n => histProb cutP (ihl n) }

instance : patW.Plain := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem patW_ok : InfOK patW (97 / 100) 0 where
  lam_nonneg := fun _ => (fear_range _).1
  lam_le := fun _ => (fear_range _).2
  open_or := fun _ => Or.inr rfl
  rows := fun n => by rw [row_eq]; simp [patW]
  pr_pos := fun n => (histProb_pos_iff (fun h s => by cases s <;> norm_num [cutP]) _).2
    (reach_all (fun h s => by cases s <;> norm_num [cutP]) _)
  pr_root := fun h => by simp [patW, ihl, histProb]
  pr_sum := fun n => by
    show ∑ s, histProb cutP (ihl (ich n s)) = histProb cutP (ihl n)
    simp only [ihl_ich]; exact histProb_sum (fun _ => by norm_num [cutP]) _

/-- The one condition that fails, for the owner. -/
theorem pat_fails : ¬ (0 < patW.ℓ 1 ∨ patW.P.β 1 * (1 - patW.P.δ) ^ (1 - patW.σ 1) < 1) := by
  have e1 : patW.ℓ 1 = 0 := rfl
  have e2 : patW.P.β 1 = 9 / 10 := rfl
  have e3 : patW.P.δ = 1 / 2 := rfl
  have e4 : patW.σ 1 = 2 := rfl
  rw [e1, e2, e3, e4, show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
  norm_num

/-- **Every finite tree has a vote equilibrium (PROVED).** One band and one floor on
capacity serve all lengths. -/
theorem patient_finite : ∃ m0 M c cT ch, Bands.{0} patD (97 / 100) 0 m0 M c cT ch :=
  votes_consumption_floor.{0} patD_base 0

section Path

variable {c : ℝ} {z : Plan (IHist Bool)} {a : Fin 2 → IHist Bool → ℝ}

theorem pat_good (hc : c ≤ capTot patW.P) (h : patW.VoteEq c z a) : Good patW c z a := by
  have b : VoteBase patW.toVData (97 / 100) := patD_base
  have hcap : capTot patW.P = 81 := by show ∑ _j : Fin 1, (81 : ℝ) = 81; simp
  have ht : outY patP 18 ≤ 1 / 2 * 18 := by
    have h1 : outY patP 18 / 18 ≤ outY patP 1 / 1 :=
      (fixedL_reg patP_regular (by norm_num [patP])).top_div_anti one_pos (by norm_num)
    have h2 : outY patP 18 = T1 * (18 : ℝ) ^ (1 / 99 : ℝ) := by
      unfold T1
      rw [CompleteLoopJoins.outY_power patP_regular one_pos,
        CompleteLoopJoins.outY_power patP_regular (by norm_num), Real.one_rpow, mul_one]
      congr 2
      unfold CompleteLoopJoins.theta; norm_num [patP]
    rw [h2, T1_eq, ← Real.rpow_le_rpow_iff (z := 99) (by positivity) (by norm_num) (by norm_num),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num)]
    norm_num
  refine good_of_vote (Kb := 18) b patW_ok rfl rfl (fun C => nothing_without_capital patP_regular C)
    (by show (1 : ℝ) ≤ 18; norm_num) ht ?_ hc h
  rw [hcap]
  show computeAt patP 18 ≤ 81
  have h1 := CompleteLoopComputeRent.share_demand patP_regular (show (0 : ℝ) < 18 by norm_num)
  have huc : uc patP = 1 / 100 := by simp [uc, patP, JointComputeFactorChoice.unitCost]
  rw [huc, show patP.γ = 1 / 100 from rfl] at h1
  linarith

/-- The return and the wage at a node. -/
theorem pat_numbers (h : Good patW c z a) (n : IHist Bool) :
    patW.r c z n = 1 / 100 * (outY patP (kN (patW.full c) plain z n) / kN (patW.full c) plain z n) + 1 / 2 ∧
    patW.y c z 0 n = (98 / 100 - fear (ihl n)) * outY patP (kN (patW.full c) plain z n) ∧
    patW.y c z 1 n = 0 := by
  have b : VoteBase patW.toVData (97 / 100) := patD_base
  have hK := h.K_pos n
  have hY : yN (patW.full c) plain z n = outY patP (kN (patW.full c) plain z n) :=
    le_antisymm (b.mreg.Y_le_top (h.C_pos n) hK)
      (((b.top.full hK)).trans (b.mreg.Y_mono (b.mreg.D_pos hK) (h.plenty n) hK le_rfl))
  obtain ⟨h1, h2⟩ := plenty_flat b h.plenty h.K_pos h.C_pos h.floor h.rent_only n
  have hτ : z n 2 = 0 := le_antisymm (h.votes.split_mem n).2 (h.votes.split_mem n).1
  refine ⟨?_, ?_, ?_⟩
  · show ((patP.α - z n 2 * _) * yN (patW.full c) plain z n + (rnN (patW.full c) plain z n
      - iN (patW.full c) plain z n) + (1 - patP.δ) * kN (patW.full c) plain z n) / kN (patW.full c) plain z n = _
    rw [h1, h2, hτ, hY]
    have e1 : patP.α = 1 / 100 := rfl
    have e2 : patP.δ = 1 / 2 := rfl
    rw [e1, e2]; field_simp; ring
  · show (1 : ℝ) * ((1 - patP.α - patP.γ - (1 - z n 2) * fear (ihl n)) * yN (patW.full c) plain z n) = _
    rw [hτ, hY]
    have e1 : patP.α = 1 / 100 := rfl
    have e2 : patP.γ = 1 / 100 := rfl
    rw [e1, e2]; ring
  · show (0 : ℝ) * _ = 0; rw [zero_mul]

theorem crra_two (x : ℝ) : crraUtility 2 x = 1 - x⁻¹ := by
  unfold crraUtility
  rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]; ring

/-- **The worker keeps an eighth (PROVED).** After a bad shock it consumes at least an
eighth of what it consumed before. -/
theorem worker_fears (h : Good patW c z a) (n : IHist Bool) :
    cN (patW.house c) (patW.r c z) (patW.y c z) 0 (a 0) n / 8
      ≤ cN (patW.house c) (patW.r c z) (patW.y c z) 0 (a 0) (ich n true) := by
  have hr : ∀ n, 1 / 2 ≤ patW.r c z n := fun n => by
    rw [(pat_numbers h n).1]
    have := div_pos (outY_pos patP_regular (h.K_pos n)) (h.K_pos n)
    linarith
  set x := cN (patW.house c) (patW.r c z) (patW.y c z) 0 (a 0) n with hx
  have hx0 : 0 < x := h.votes.pos 0 n
  have h1 := save_more h.votes (fun _ => rfl) (fun n => by linarith [hr n]) 0 n (x := x / 2)
    (by linarith) (by rw [← hx]; linarith)
  rw [← hx, show patW.σ 0 = 2 from rfl] at h1
  simp only [crra_two, Fintype.sum_bool] at h1
  set y := cN (patW.house c) (patW.r c z) (patW.y c z) 0 (a 0) (ich n true) with hy
  set w := cN (patW.house c) (patW.r c z) (patW.y c z) 0 (a 0) (ich n false) with hw
  have hy0 : 0 < y := h.votes.pos 0 _
  have hw0 : 0 < w := h.votes.pos 0 _
  have hπ : ∀ s, (patW.house c).π 0 (ich n s) = (patW.house c).π 0 n * (9 / 10 * cutP (ihl n) s) :=
    fun s => by
      show (9 / 10 : ℝ) ^ (itree Bool).rank (ich n s) * histProb cutP (ihl (ich n s))
        = (9 / 10 : ℝ) ^ (itree Bool).rank n * histProb cutP (ihl n) * _
      rw [(itree Bool).rank_par (ich n s) n (show (itree Bool).par (ich n s) = some n from ipar_ich n s), ihl_ich, pow_succ]
      show _ * (cutP (ihl n) s * histProb cutP (ihl n)) = _
      ring
  have hπ0 : 0 < (patW.house c).π 0 n := mul_pos (pow_pos (show (0 : ℝ) < 9 / 10 by norm_num) _) (patW_ok.pr_pos n)
  rw [hπ, hπ, show cutP (ihl n) true = 1 / 4 from rfl, show cutP (ihl n) false = 3 / 4 from by
    norm_num [cutP]] at h1
  have g1 : 0 ≤ 1 - (w + patW.r c z (ich n false) * (x / 2))⁻¹ - (1 - w⁻¹) := by
    have : (w + patW.r c z (ich n false) * (x / 2))⁻¹ ≤ w⁻¹ :=
      inv_anti₀ hw0 (by nlinarith [hr (ich n false)])
    linarith
  have g2 : y⁻¹ - (y + x / 4)⁻¹ ≤ 1 - (y + patW.r c z (ich n true) * (x / 2))⁻¹ - (1 - y⁻¹) := by
    have : (y + patW.r c z (ich n true) * (x / 2))⁻¹ ≤ (y + x / 4)⁻¹ :=
      inv_anti₀ (by linarith) (by nlinarith [hr (ich n true)])
    linarith
  have g3 : 9 / 40 * (y⁻¹ - (y + x / 4)⁻¹) ≤ x⁻¹ := by
    have e : 1 - x⁻¹ - (1 - (x - x / 2)⁻¹) = x⁻¹ := by
      field_simp; ring
    rw [e] at h1
    have h2 : (patW.house c).π 0 n * (9 / 40 * (y⁻¹ - (y + x / 4)⁻¹)) ≤ (patW.house c).π 0 n * x⁻¹ := by
      refine le_trans ?_ h1
      have := mul_le_mul_of_nonneg_left g2 (mul_nonneg hπ0.le (by norm_num : (0 : ℝ) ≤ 9 / 40))
      have := mul_nonneg (mul_nonneg hπ0.le (by norm_num : (0 : ℝ) ≤ 27 / 40)) g1
      linarith
    exact le_of_mul_le_mul_left h2 hπ0
  by_contra hlt
  push Not at hlt
  have e : y⁻¹ - (y + x / 4)⁻¹ = (x / 4) / (y * (y + x / 4)) := by
    field_simp; ring
  rw [e, ← one_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hx0] at g3
  nlinarith [mul_pos hy0 hx0, mul_pos hx0 hx0]

/-- **Capital stays high while no levy comes (PROVED).** -/
theorem path_floor (h : Good patW c z a) : ∀ t, 1 ≤ kN (patW.full c) plain z (again false t)
  | 0 => le_rfl
  | t + 1 => by
    have ih := path_floor h t
    set n := again false t with hn
    have hpar : ∀ s, (patW.full c).tr.par (ich n s) = some n := fun s => ipar_ich n s
    have hK' : ∀ s, kN (patW.full c) plain z (ich n s) = z n 0 := fun s => by
      unfold kN; rw [hpar s]; rfl
    show 1 ≤ kN (patW.full c) plain z (ich n false)
    rw [hK']
    by_contra hlt
    push Not at hlt
    have hz0 : 0 < z n 0 := by rw [← hK' false]; exact h.K_pos _
    have ha : a 0 n ≤ z n 0 := by
      rw [h.votes.clear, Fin.sum_univ_two]; linarith [(h.votes.limits 1 n).1]
    have ha0 := (h.votes.limits 0 n).1
    have hT := T1_range
    have hY : T1 ≤ outY patP (kN (patW.full c) plain z n) := outY_mono patP_regular one_pos ih
    have hY' : outY patP (z n 0) ≤ T1 := outY_mono patP_regular hz0 hlt.le
    have hYp := outY_pos patP_regular hz0
    have h1 := worker_fears h n
    -- what it consumes now
    have h2 : 98 / 100 * T1 - z n 0 ≤ cN (patW.house c) (patW.r c z) (patW.y c z) 0 (a 0) n := by
      unfold cN
      rw [(pat_numbers h n).2.1]
      have e : fear (ihl n) = 0 := by
        rw [hn, ihl_again]; cases t <;> rfl
      rw [e]
      have h3 : 0 ≤ patW.r c z n * ain (patW.house c) 0 (a 0) n := by
        refine mul_nonneg ?_ ?_
        · rw [(pat_numbers h n).1]
          have := div_pos (outY_pos patP_regular (h.K_pos n)) (h.K_pos n)
          linarith
        · rcases hq : (itree Bool).par n with _ | m
          · rw [ain_root 0 _ hq]; show (0 : ℝ) ≤ 1 / 2 * 1; norm_num
          · rw [ain_next 0 _ hq]; exact (h.votes.limits 0 m).1
      linarith
    -- what it can consume after a bad shock
    have h4 : cN (patW.house c) (patW.r c z) (patW.y c z) 0 (a 0) (ich n true)
        ≤ 2 / 100 * T1 + z n 0 / 2 := by
      unfold cN
      rw [(pat_numbers h _).1, (pat_numbers h _).2.1, hK', ain_next 0 _ (show (itree Bool).par (ich n true) = some n from ipar_ich n true), ihl_ich]
      have e : fear (true :: ihl n) = 97 / 100 := rfl
      rw [e]
      have h5 := (h.votes.limits 0 (ich n true)).1
      have h6 : outY patP (z n 0) / z n 0 * a 0 n ≤ outY patP (z n 0) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hz0]
        exact mul_le_mul_of_nonneg_left ha hYp.le
      nlinarith
    linarith

/-- **The return stays low while no levy comes (PROVED).** -/
theorem path_return (h : Good patW c z a) (t : ℕ) : patW.r c z (again false t) ≤ 59 / 100 := by
  rw [(pat_numbers h _).1]
  have h1 : outY patP (kN (patW.full c) plain z (again false t)) / kN (patW.full c) plain z (again false t)
      ≤ outY patP 1 / 1 :=
    (fixedL_reg patP_regular (by norm_num [patP])).top_div_anti one_pos (path_floor h t)
  have h2 : outY patP 1 ≤ 9 := T1_range.2
  linarith

/-- The owner's consumption along the dates with no levy. -/
theorem path_owner (h : Good patW c z a) (t : ℕ) :
    cN (patW.house c) (patW.r c z) (patW.y c z) 1 (a 1) (again false t) ≤ (59 / 100) ^ t := by
  have hr0 : ∀ n, 0 ≤ patW.r c z n := fun n => by
    rw [(pat_numbers h n).1]
    have := div_pos (outY_pos patP_regular (h.K_pos n)) (h.K_pos n)
    linarith
  have key : ∀ t, ain (patW.house c) 1 (a 1) (again false t) ≤ (59 / 100) ^ t := fun t => by
    induction t with
    | zero =>
      rw [ain_root 1 _ (show (itree Bool).par (again false 0) = none from rfl)]
      show (1 / 2 : ℝ) * 1 ≤ _; norm_num
    | succ t ih =>
      rw [ain_next 1 _ (show (itree Bool).par (again false (t + 1)) = some (again false t) from
        ipar_ich _ _)]
      have h1 := h.votes.pos 1 (again false t)
      unfold cN at h1
      rw [(pat_numbers h _).2.2] at h1
      have h2 := mul_le_mul (path_return h t) ih
        (by
          rcases hq : (itree Bool).par (again false t) with _ | m
          · rw [ain_root 1 _ hq]; show (0 : ℝ) ≤ 1 / 2 * 1; norm_num
          · rw [ain_next 1 _ hq]; exact (h.votes.limits 1 m).1) (by norm_num : (0 : ℝ) ≤ 59 / 100)
      rw [pow_succ]; linarith
  have h2 := mul_le_mul (path_return h t) (key t)
    (by
      rcases hq : (itree Bool).par (again false t) with _ | m
      · rw [ain_root 1 _ hq]; show (0 : ℝ) ≤ 1 / 2 * 1; norm_num
      · rw [ain_next 1 _ hq]; exact (h.votes.limits 1 m).1) (by norm_num : (0 : ℝ) ≤ 59 / 100)
  have h3 := (h.votes.limits 1 (again false t)).1
  have h4 : (0 : ℝ) < (59 / 100) ^ t := by positivity
  unfold cN
  rw [(pat_numbers h _).2.2]
  linarith

end Path

/-- **NEGATIVE: a patient owner who never works (PROVED).** The economy meets every
condition of `vote_equilibrium_no_last_date` but the one on its owner's patience. It
has no vote equilibrium with no last date, at any floor on capacity up to the first
capacity. So the condition can't be dropped. -/
theorem patient_owner_NEGATIVE :
    VoteBase patW.toVData (97 / 100) ∧ InfOK patW (97 / 100) 0 ∧ 0 < patW.ℓ 0 ∧ patW.ℓ 1 = 0 ∧
    patW.P.β 1 * (1 - patW.P.δ) ^ (1 - patW.σ 1) = 9 / 5 ∧
    ∀ c ≤ capTot patW.P, ¬ ∃ z a, patW.VoteEq c z a := by
  refine ⟨patD_base, patW_ok, by show (0 : ℝ) < 1; norm_num, rfl, ?_, ?_⟩
  · show (9 / 10 : ℝ) * (1 - 1 / 2) ^ (1 - 2 : ℝ) = 9 / 5
    rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]; norm_num
  rintro c hc ⟨z, a, hv⟩
  have h := pat_good hc hv
  have hπ : ∀ n, 0 < (patW.house c).π 1 n := fun n =>
    mul_pos (pow_pos (show (0 : ℝ) < 9 / 10 by norm_num) _) (patW_ok.pr_pos n)
  obtain ⟨B, hB⟩ := finite_value hv (fun _ => rfl) (j := 1) rfl
    (by show (1 : ℝ) < 2; norm_num)
  have hstep : ∀ N : ℕ, (N : ℝ) ≤ dsum N fun n => (patW.house c).π 1 n
      * cN (patW.house c) (patW.r c z) (patW.y c z) 1 (a 1) n ^ (1 - patW.σ 1) := fun N => by
    have hnn : ∀ n, 0 ≤ (patW.house c).π 1 n
        * cN (patW.house c) (patW.r c z) (patW.y c z) 1 (a 1) n ^ (1 - patW.σ 1) := fun n =>
      mul_nonneg (hπ n).le (Real.rpow_nonneg (hv.pos 1 n).le _)
    have hrank : ∀ t, (again false t : IHist Bool).1 = t := fun t => by
      induction t with
      | zero => rfl
      | succ t ih => show (again false t : IHist Bool).1 + 1 = _; rw [ih]
    rw [CompleteLoopTreeRangeInfinite.dsum_eq]
    calc (N : ℝ) = ∑ _t ∈ range N, (1 : ℝ) := by simp
      _ ≤ _ := sum_le_sum fun t _ => ?_
    have h1 : (patW.house c).π 1 (again false t) = (27 / 40) ^ t := by
      show (9 / 10 : ℝ) ^ (again false t : IHist Bool).1 * histProb cutP (ihl (again false t)) = _
      rw [hrank, ihl_again]
      have : ∀ t, histProb cutP (List.replicate t false) = (3 / 4 : ℝ) ^ t := fun t => by
        induction t with
        | zero => rfl
        | succ t ih =>
          rw [List.replicate_succ, pow_succ]
          unfold histProb
          rw [ih]; norm_num [cutP]; ring
      rw [this, ← mul_pow]; norm_num
    have h2 : (1 : ℝ) ≤ (patW.house c).π 1 (again false t)
        * cN (patW.house c) (patW.r c z) (patW.y c z) 1 (a 1) (again false t) ^ (1 - patW.σ 1) := by
      rw [h1, show 1 - patW.σ 1 = -1 by show (1 : ℝ) - 2 = -1; norm_num, Real.rpow_neg_one]
      have h3 := path_owner h t
      have h4 := hv.pos 1 (again false t)
      rw [← div_eq_mul_inv, le_div_iff₀ h4, one_mul]
      exact h3.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) t)
    refine h2.trans ?_
    unfold CompleteLoopTreeRangeInfinite.dat
    have h5 : ∀ (m : IHist Bool) (t : ℕ), m.1 = t → (patW.house c).π 1 m
        * cN (patW.house c) (patW.r c z) (patW.y c z) 1 (a 1) m ^ (1 - patW.σ 1)
        ≤ ∑ g : Fin t → Bool, (patW.house c).π 1 ⟨t, g⟩
          * cN (patW.house c) (patW.r c z) (patW.y c z) 1 (a 1) ⟨t, g⟩ ^ (1 - patW.σ 1) := by
      rintro ⟨s, g⟩ t rfl
      exact single_le_sum (f := fun g => (patW.house c).π 1 ⟨s, g⟩
        * cN (patW.house c) (patW.r c z) (patW.y c z) 1 (a 1) ⟨s, g⟩ ^ (1 - patW.σ 1))
        (fun g _ => hnn _) (mem_univ g)
    exact h5 _ t (hrank t)
  obtain ⟨N, h1, h2⟩ := (hB.and (eventually_gt_atTop ⌈B⌉₊)).exists
  have h3 := hstep N
  have h4 : B < N := (Nat.le_ceil B).trans_lt (by exact_mod_cast h2)
  linarith

end CompleteLoopPatientOwner

#print axioms CompleteLoopPatientOwner.ain_root
#print axioms CompleteLoopPatientOwner.ain_next
#print axioms CompleteLoopPatientOwner.val_eq
#print axioms CompleteLoopPatientOwner.save_more
#print axioms CompleteLoopPatientOwner.finite_value
#print axioms CompleteLoopPatientOwner.patP_regular
#print axioms CompleteLoopPatientOwner.T1_eq
#print axioms CompleteLoopPatientOwner.T1_range
#print axioms CompleteLoopPatientOwner.patD_base
#print axioms CompleteLoopPatientOwner.fear_range
#print axioms CompleteLoopPatientOwner.patW_ok
#print axioms CompleteLoopPatientOwner.pat_fails
#print axioms CompleteLoopPatientOwner.patient_finite
#print axioms CompleteLoopPatientOwner.pat_good
#print axioms CompleteLoopPatientOwner.pat_numbers
#print axioms CompleteLoopPatientOwner.crra_two
#print axioms CompleteLoopPatientOwner.worker_fears
#print axioms CompleteLoopPatientOwner.path_floor
#print axioms CompleteLoopPatientOwner.path_return
#print axioms CompleteLoopPatientOwner.path_owner
#print axioms CompleteLoopPatientOwner.patient_owner_NEGATIVE
