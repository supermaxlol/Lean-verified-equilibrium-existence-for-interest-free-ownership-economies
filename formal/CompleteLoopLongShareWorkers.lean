/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopOneOutcome

/-!
# The share of a household that works, in the long run

`CompleteLoopLongShare` settles the long-run share of owners who never work. Here are
the households that work. The answer has two parts, for a certain future.

## PROVED

- `loses_ground`: while a less patient household carries claims, its consumption falls
  at every date as a part of a more patient one's, by `(β i / β j) ^ (1 / σ)` or more.
- `runs_out`, `less_patient_worker`: so a less patient household that works holds none of
  all claims at dates that never stop coming. It can always live on its pay, so it
  does not vanish as an owner who never works does. But its share has no floor above
  zero, however much it works.
- `any_division_lasts`: when all have the same patience, and it is worth the return on the
  first capital, the first division of claims lasts for ever in a vote equilibrium.
  Labour and curvature may differ. The ballot on the levy is a real one: those who
  hold less of the claims than of the labour would move the levy to claims, and they
  are not decisive.
- `CompleteLoopLongShare.scaled_ratio`: with real risk, closures and votes too, a household
  with `t` times the labour and `t` times the first claims of another of the same kind
  holds `t` times its claims at every node.
- `runs_out_witness`: two workers with the same labour and patience `0.96` and `0.94`, at
  yearly numbers.

## NEGATIVE

- `share_not_settled_NEGATIVE`: labour, patience, curvature and technology do not settle the
  long-run share of a household that works. In one yearly economy with two workers of
  one kind, every part from a half to all is the first one's part at every date, for
  some first claims.

## What this says

In a certain future a gap in patience takes the less patient household's claims away
again and again. With equal patience nothing in the economy pulls shares together:
at rest they stay where they started. Working does not change that.

## Limits

- `runs_out` and `less_patient_worker` need a certain future, open financing and the same
  curvature as the more patient household. Whether the share stays at zero from some
  date on is not claimed. For real risk and unlike curvature see `CompleteLoopRiskRunsOut`: it still comes
  back to holding none. How much it holds in between is **OPEN**.
- `less_patient_worker` is about vote equilibria whose capital and capacity stay in a band
  above zero. The existence theorem gives one.
- `any_division_lasts` is at the capital where the return is worth exactly the patience. It
  needs compute that is plentiful and does not wear out. Where shares go from another
  first capital is not computed.
- It gives one equilibrium. That there is no other is not claimed.
-/

namespace CompleteLoopLongShareWorkers

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopTree CompleteLoopTreeInf CompleteLoopVoteTreeHouse CompleteLoopVoteMarket
  CompleteLoopVoteTree CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange CompleteLoopVoteNode
  CompleteLoopVoteTreeCut CompleteLoopNodeRange CompleteLoopLongShare CompleteLoopRationed
  CompleteLoopWitness CompleteLoopOneOutcome CrraGeneralSigma
open CompleteLoopTreeRangeInfinite (crraE crraE_eq)

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

section Line

variable {W : VInf Unit I κ J} {lbar c : ℝ} {k : ℕ} {z : Plan (IHist Unit)}
  {a : I → IHist Unit → ℝ}

/-- The value of a plan to date `N` on the line of dates. -/
theorem val_line (ho : InfOK W lbar k) {j : I} {q : IHist Unit → ℝ}
    (hq : ∀ n, 0 < cN (W.house c) (W.r c z) (W.y c z) j q n) (N : ℕ) :
    valN (W.at c z (W.y c z)) 0 j q N = ∑ s ∈ range N, W.P.β j ^ s
      * crraUtility (W.σ j) (cN (W.house c) (W.r c z) (W.y c z) j q (at' s)) := by
  unfold valN
  rw [dsum_line]
  refine sum_congr rfl fun s _ => ?_
  show W.P.β j ^ s * W.pr (at' s) * crraE (W.σ j) (cN (W.house c) (W.r c z) (W.y c z) j q (at' s)) = _
  rw [chance_one ho, mul_one, crraE_eq (hq _)]

/-! ## A less patient household -/

/-- **While it carries claims, a less patient household loses ground at every date
(PROVED).** Its consumption, as a part of the other's, falls by `θ` or more. -/
theorem loses_ground [W.Plain] (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (hk : ∀ n, W.kap n = 1)
    (h : W.VoteEq c z a) {i j : I} (hσ : W.σ i = W.σ j) {t : ℕ} (hi : 0 < a i (at' t)) :
    eat W c z a i (t + 1) / eat W c z a j (t + 1)
      ≤ (W.P.β i / W.P.β j) ^ (1 / W.σ j) * (eat W c z a i t / eat W c z a j t) := by
  have hβi := b.reg.β_pos i
  have hβj := b.reg.β_pos j
  have hs0 : 0 < W.σ j := by linarith [b.σ_gt_one j]
  have hei : ∀ t, 0 < eat W c z a i t := fun t => h.pos i _
  have hej : ∀ t, 0 < eat W c z a j t := fun t => h.pos j _
  have hq : 0 < W.P.β i / W.P.β j := div_pos hβi hβj
  have hθ0 := Real.rpow_pos_of_pos hq (1 / W.σ j)
  have p1 := div_pos (hei (t + 1)) (hej (t + 1))
  have p0 := div_pos (hei t) (hej t)
  have e1 := euler_line b ho hk h hi
  have e2 := euler_ge b ho hk h j t
  rw [hσ] at e1
  rw [← Real.rpow_le_rpow_iff_of_neg (mul_pos hθ0 p0) p1 (by linarith : -W.σ j < 0),
    Real.mul_rpow hθ0.le p0.le, ← Real.rpow_mul hq.le,
    show 1 / W.σ j * -W.σ j = -1 by field_simp, Real.rpow_neg_one, inv_div,
    Real.div_rpow (hei t).le (hej t).le, Real.div_rpow (hei _).le (hej _).le]
  have x1 := Real.rpow_pos_of_pos (hei (t + 1)) (-W.σ j)
  have x2 := Real.rpow_pos_of_pos (hej (t + 1)) (-W.σ j)
  have x3 := Real.rpow_pos_of_pos (hej t) (-W.σ j)
  have x4 := Real.rpow_pos_of_pos (hei t) (-W.σ j)
  have hr : 0 < W.r c z (at' (t + 1)) := by
    rw [e1] at x4
    exact pos_of_mul_pos_right (pos_of_mul_pos_left x4 x1.le) hβi.le
  rw [e1, div_mul_div_comm, div_le_div_iff₀ (mul_pos hβi x3) x2]
  have := mul_le_mul_of_nonneg_left e2 (mul_pos (mul_pos hβi hr) x1).le
  nlinarith

/-- **A less patient household that works runs out of claims, again and again (PROVED).** A
certain future with financing always open. Two households have the same curvature
and `i` is less patient than `j`. Its income from work never falls below `w > 0`,
and what `j` consumes never passes `M`. Then after every date there is a later one
at which `i` carries no claims. -/
theorem runs_out [W.Plain] (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (hk : ∀ n, W.kap n = 1)
    (h : W.VoteEq c z a) {i j : I} (hσ : W.σ i = W.σ j) (hβ : W.P.β i < W.P.β j)
    (hr : ∀ n, 0 ≤ W.r c z n) {w M : ℝ} (hw0 : 0 < w) (hw : ∀ n, w ≤ W.y c z i n)
    (hM : ∀ t, eat W c z a j t ≤ M) (T : ℕ) : ∃ t, T ≤ t ∧ a i (at' t) = 0 := by
  by_contra hno
  push Not at hno
  have ha : ∀ t, T ≤ t → 0 < a i (at' t) := fun t ht =>
    lt_of_le_of_ne (h.limits i _).1 (hno t ht).symm
  have hσ1 := b.σ_gt_one i
  have hne : W.σ i ≠ 1 := by linarith
  have hei : ∀ t, 0 < eat W c z a i t := fun t => h.pos i _
  have hej : ∀ t, 0 < eat W c z a j t := fun t => h.pos j _
  have hq : 0 < W.P.β i / W.P.β j := div_pos (b.reg.β_pos i) (b.reg.β_pos j)
  set θ := (W.P.β i / W.P.β j) ^ (1 / W.σ j) with hθ
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos hq _
  have hθ1 : θ < 1 := Real.rpow_lt_one hq.le ((div_lt_one (b.reg.β_pos j)).2 hβ)
    (by have := b.σ_gt_one j; positivity)
  set q0 := eat W c z a i T / eat W c z a j T with hq0
  have hq0p : 0 < q0 := div_pos (hei T) (hej T)
  have hMp : 0 < M := (hej 0).trans_le (hM 0)
  -- consumption falls to nothing
  have hrat : ∀ s, eat W c z a i (T + s) / eat W c z a j (T + s) ≤ q0 * θ ^ s := fun s => by
    induction s with
    | zero => rw [pow_zero, mul_one]; exact le_rfl
    | succ s ih =>
      refine (loses_ground b ho hk h hσ (ha (T + s) (by omega))).trans ?_
      rw [pow_succ]
      have := mul_le_mul_of_nonneg_left ih hθ0.le
      linarith
  have hfall : ∀ s, eat W c z a i (T + s) ≤ M * q0 * θ ^ s := fun s => by
    have h1 := (div_le_iff₀ (hej (T + s))).1 (hrat s)
    have h2 := mul_le_mul_of_nonneg_left (hM (T + s)) (mul_pos hq0p (pow_pos hθ0 s)).le
    linarith
  obtain ⟨s0, hs0⟩ : ∃ s0 : ℕ, M * q0 * θ ^ s0 < w := by
    have h1 : Tendsto (fun s : ℕ => M * q0 * θ ^ s) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0.le hθ1).const_mul (M * q0)
    exact (h1.eventually_lt_const hw0).exists
  set T1 := T + s0 with hT1
  have hlow : ∀ t, T1 ≤ t → eat W c z a i t < w := fun t ht => by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (show T ≤ t by omega)
    refine (hfall s).trans_lt (lt_of_le_of_lt ?_ hs0)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hθ0.le hθ1.le (by omega))
      (mul_pos hMp hq0p).le
  -- so eating all income from then on is better
  set p : IHist Unit → ℝ := fun n => if n.1 < T1 then a i n else 0 with hp
  have hp0 : ∀ n, 0 ≤ p n := fun n => by
    rw [hp]; dsimp only; split_ifs
    · exact (h.limits i n).1
    · exact le_rfl
  have hain0 : ∀ n, 0 ≤ ain (W.house c) i p n := fun n => by
    unfold ain
    rcases (W.house c).tr.par n with _ | m
    · exact mul_nonneg (b.x0_nonneg i) b.reg.K0_pos.le
    · exact hp0 m
  have hbefore : ∀ t, t < T1 → cN (W.house c) (W.r c z) (W.y c z) i p (at' t) = eat W c z a i t :=
    fun t ht => by
      unfold eat cN
      have e1 : p (at' t) = a i (at' t) := ite_eq_left ht
      rcases t with _ | t
      · rw [ain_zero, ain_zero, e1]
      · have e2 : p (at' t) = a i (at' t) := ite_eq_left (show t < T1 by omega)
        rw [ain_succ, ain_succ, e1, e2]
  have hafter : ∀ t, T1 ≤ t → w ≤ cN (W.house c) (W.r c z) (W.y c z) i p (at' t) := fun t ht => by
    unfold cN
    have e1 : p (at' t) = 0 := ite_eq_right (not_lt.2 ht)
    rw [e1, sub_zero]
    have := mul_nonneg (hr (at' t)) (hain0 (at' t))
    linarith [hw (at' t)]
  have hpos : ∀ n, 0 < cN (W.house c) (W.r c z) (W.y c z) i p n := fun n => by
    rw [at_eq n]
    by_cases ht : n.1 < T1
    · rw [hbefore _ ht]; exact hei _
    · exact hw0.trans_le (hafter _ (not_lt.1 ht))
  have hlim : Limits (W.house c) i p := fun n =>
    ⟨hp0 n, fun h0 => absurd ((hk n).symm.trans h0) one_ne_zero⟩
  have hmono : ∀ t, crraUtility (W.σ i) (eat W c z a i t)
      ≤ crraUtility (W.σ i) (cN (W.house c) (W.r c z) (W.y c z) i p (at' t)) := fun t => by
    by_cases ht : t < T1
    · rw [hbefore _ ht]
    · exact CompleteLoopTreeRange.crra_mono (by linarith) hne (hei t)
        ((hlow t (not_lt.1 ht)).le.trans (hafter t (not_lt.1 ht)))
  have hstrict : crraUtility (W.σ i) (eat W c z a i T1)
      < crraUtility (W.σ i) (cN (W.house c) (W.r c z) (W.y c z) i p (at' T1)) := by
    have h5 : eat W c z a i T1 < cN (W.house c) (W.r c z) (W.y c z) i p (at' T1) :=
      (hlow T1 le_rfl).trans_le (hafter T1 le_rfl)
    obtain ⟨h6, h7⟩ := crra_supergradient_general (by linarith : 0 < W.σ i) hne (hpos (at' T1))
    have h8 := h7 _ (hei T1)
    have h9 := mul_pos h6 (sub_pos.2 h5)
    linarith
  set η := W.P.β i ^ T1 * (crraUtility (W.σ i) (cN (W.house c) (W.r c z) (W.y c z) i p (at' T1))
    - crraUtility (W.σ i) (eat W c z a i T1)) with hη
  have hη0 : 0 < η := mul_pos (pow_pos (b.reg.β_pos i) _) (sub_pos.2 hstrict)
  obtain ⟨N, hN, hNT⟩ := ((h.best i p hlim hpos (η / 2) (by linarith)).and
    (eventually_gt_atTop T1)).exists
  rw [val_line ho hpos, val_line ho (h.pos i)] at hN
  have hsum : η ≤ ∑ s ∈ range N, (W.P.β i ^ s
        * crraUtility (W.σ i) (cN (W.house c) (W.r c z) (W.y c z) i p (at' s))
      - W.P.β i ^ s * crraUtility (W.σ i) (cN (W.house c) (W.r c z) (W.y c z) i (a i) (at' s))) := by
    refine le_trans (le_of_eq ?_) (single_le_sum (fun s _ => ?_) (mem_range.2 hNT))
    · rw [hη, mul_sub]; rfl
    · rw [← mul_sub]
      exact mul_nonneg (pow_pos (b.reg.β_pos i) _).le (sub_nonneg.2 (hmono s))
  rw [sum_sub_distrib] at hsum
  linarith

/-- What one household uses is at most the top of output and the most capital there is. -/
theorem eat_le (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) {M : ℝ} (h0 : ∀ n, 0 ≤ z n 0)
    (hl : ∀ n, NodeLinks (W.full c) z a n) (hK : ∀ n, kN (W.full c) plain z n ≤ M) (j : I) (t : ℕ) :
    eat W c z a j t ≤ W.prod.top M + M := by
  have hKp := fun n => (hl n).owned.1
  set n := at' t
  have g1 := (hl n).goods
  have hMp : 0 < M := (hKp n).trans_le (hK n)
  have g2 : eat W c z a j t ≤ ∑ j, eats (W.full c) z a j n := by
    refine le_trans ?_ (single_le_sum (f := fun j => eats (W.full c) z a j n) (fun j _ =>
      add_nonneg ((hl n).saving j).2.le (b.work_nonneg j _ _ (hl n).room (hKp n))) (mem_univ j))
    exact le_add_of_nonneg_right (b.work_nonneg j _ _ (hl n).room (hKp n))
  have g3 : 0 ≤ (W.full c).lam n * yN (W.full c) plain z n :=
    mul_nonneg (ho.lam_nonneg n) (b.mreg.Y_pos (hl n).room (hKp n)).le
  have g4 : 0 ≤ (W.full c).prod.uc * min ((W.full c).prod.D (kN (W.full c) plain z n))
      (cap (W.full c) z n) :=
    mul_nonneg b.mreg.uc_pos.le (le_min (b.mreg.D_pos (hKp n)).le (hl n).room.le)
  have g5 : yN (W.full c) plain z n ≤ W.prod.top M :=
    (b.mreg.Y_le_top (hl n).room (hKp n)).trans (b.mreg.top_mono (hKp n) (hK n))
  have g6 := (hl n).capacity.1
  have g7 := h0 n
  have hd : (W.full c).P.δ = W.P.δ := rfl
  rw [hd] at g1
  have g8 : (1 - W.P.δ) * kN (W.full c) plain z n ≤ M := by
    have := mul_nonneg b.δ_pos.le (hKp n).le
    linarith [hK n]
  linarith

/-- **So its share of all claims has no floor (PROVED).** In the band that the existence
theorem gives, with some labour of its own, a less patient household holds none of
the claims at dates that never stop coming. -/
theorem less_patient_worker [W.Plain] (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hk : ∀ n, W.kap n = 1) {m0 M : ℝ} (h : W.VoteEq c z a) (h1 : 0 < m0) (h2 : 0 < c)
    (h3 : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) (h4 : ∀ n, c ≤ z n 1)
    (hl : ∀ n, NodeLinks (W.full c) z a n) (hK : ∀ n, kN (W.full c) plain z n ≤ M)
    {i j : I} (hℓ : 0 < W.ℓ i) (hσ : W.σ i = W.σ j) (hβ : W.P.β i < W.P.β j) :
    ∃ᶠ t in atTop, a i (at' t) / z (at' t) 0 = 0 := by
  obtain ⟨D, lam, kap, pr, rfl⟩ := VInf.Plain.out W
  set W : VInf Unit I κ J := { D with lam := lam, kap := kap, pr := pr }
  have hKp := fun n => (hl n).owned.1
  -- capital and capacity at a node are at least the least of the start and the band
  set m1 := min m0 W.P.K0 with hm1
  set c1 := min c (capTot W.P) with hc1
  have hm1p : 0 < m1 := lt_min h1 b.reg.K0_pos
  have hc1p : 0 < c1 := lt_min h2 (capTot_pos b.reg)
  have hKlo : ∀ n, m1 ≤ kN (W.full c) plain z n := fun n => by
    unfold kN
    rcases (W.full c).tr.par n with _ | p
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h3 p).1
  have hClo : ∀ n, c1 ≤ cap (W.full c) z n := fun n => by
    unfold cap
    rcases (W.full c).tr.par n with _ | p
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h4 p)
  have hY1 : 0 < W.prod.Y c1 m1 := b.mreg.Y_pos hc1p hm1p
  have hω : 0 < W.prod.ω - (1 - W.tlo) * lbar := by linarith [b.wage_ok]
  have hYlo : ∀ n, W.prod.Y c1 m1 ≤ yN (W.full c) plain z n := fun n =>
    b.mreg.Y_mono hc1p (hClo n) hm1p (hKlo n)
  have hw : ∀ n, W.ℓ i * ((W.prod.ω - (1 - W.tlo) * lbar) * W.prod.Y c1 m1) ≤ W.y c z i n := fun n => by
    show _ ≤ W.ℓ i * ((W.prod.ω - (1 - z n 2) * W.lam n) * yN (W.full c) plain z n)
    refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ (hYlo n) hY1.le ?_) hℓ.le
    · have e1 : (1 - z n 2) * W.lam n ≤ (1 - W.tlo) * lbar :=
        mul_le_mul (by linarith [(h.split_mem n).1]) (ho.lam_le n) (ho.lam_nonneg n)
          (by linarith [b.tlo_le, b.thi_le_one])
      linarith
    · have e1 : (1 - z n 2) * W.lam n ≤ (1 - W.tlo) * lbar :=
        mul_le_mul (by linarith [(h.split_mem n).1]) (ho.lam_le n) (ho.lam_nonneg n)
          (by linarith [b.tlo_le, b.thi_le_one])
      linarith
  have hr : ∀ n, 0 ≤ W.r c z n := fun n =>
    (by linarith [b.δ_lt_one] : (0 : ℝ) ≤ 1 - W.P.δ).trans (CompleteLoopGroupExit.return_left b (hl n))
  have hM := fun t => eat_le b ho (fun n => h1.le.trans (h3 n).1) hl hK j t
  rw [frequently_atTop]
  intro T
  obtain ⟨t, h5, h6⟩ := runs_out b ho hk h hσ hβ hr (mul_pos hℓ (mul_pos hω hY1)) hw hM T
  exact ⟨t, h5, by rw [h6, zero_div]⟩

/-! ## Equal patience: any division of claims can last for ever -/

/-- The plan of a stationary economy: the same capital, capacity and split at every
date. -/
def still (K C τ : ℝ) : Plan (IHist Unit) := fun _ => ![K, C, τ, 0]

/-- **Any division lasts at a split that nobody can carry a change from (PROVED).** A certain future with financing open, a steady levy, and compute that is plentiful and does not
wear out. Everybody has the same patience, worth exactly the return on the first capital at the split `τ`. Another split `τ'` helps those for whom `(τ' - τ) (ℓ - x)` is above zero. If they are not
decisive for any `τ'` on the ballot, the first division of claims and the split `τ` last for ever in a vote equilibrium. -/
theorem division_lasts_at [W.Plain] (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hk : ∀ n, W.kap n = 1) {l : ℝ} (hlam : ∀ n, W.lam n = l) (hdc : W.dc = 0)
    (hD : W.prod.D W.P.K0 ≤ capTot W.P) (hc : c ≤ capTot W.P) {τ : ℝ} (hτ0 : τ ∈ Set.Icc W.tlo W.thi)
    (hvote : ∀ τ' ∈ Set.Icc W.tlo W.thi, ¬ VotingPower.Decisive (W.rule.weights W.x0) W.rule.quota
      (univ.filter fun j => 0 < (τ' - τ) * (W.ℓ j - W.x0 j)))
    (hβ : ∀ j, W.P.β j * ((W.prod.α - τ * l) * W.prod.Y (capTot W.P) W.P.K0 / W.P.K0
      + (1 - W.P.δ)) = 1) :
    W.VoteEq c (still W.P.K0 (capTot W.P) τ) (fun j _ => W.x0 j * W.P.K0) ∧
      ∀ n j, xN (W.full c) plain (still W.P.K0 (capTot W.P) τ)
        (fun j _ => W.x0 j * W.P.K0) n j = W.x0 j := by
  obtain ⟨D, lam, kap, pr, rfl⟩ := VInf.Plain.out W
  set W : VInf Unit I κ J := { D with lam := lam, kap := kap, pr := pr }
  set K := W.P.K0 with hKd
  set C := capTot W.P with hCd
  set z := still K C τ with hz
  set a : I → IHist Unit → ℝ := fun j _ => W.x0 j * K with ha
  have hK : 0 < K := b.reg.K0_pos
  have hC : 0 < C := capTot_pos b.reg
  have eK : ∀ n, kN (W.full c) plain z n = K := fun n => by
    unfold kN; rcases (W.full c).tr.par n with _ | m <;> rfl
  have eC : ∀ n, cap (W.full c) z n = C := fun n => by
    unfold cap; rcases (W.full c).tr.par n with _ | m <;> rfl
  have ern : ∀ n, rnN (W.full c) plain z n = 0 := fun n => by
    unfold rnN; rw [eK, eC]
    refine le_antisymm (not_lt.1 fun h => ?_) (b.mreg.rn_nonneg hC hK)
    exact absurd ((b.mreg.rn_pos_iff hC hK).1 h) (not_lt.2 hD)
  have ebase : ∀ n, baseN (W.full c) z n = 0 := fun n => by
    unfold baseN
    rw [eC, show (W.full c).dc = 0 from hdc, show (W.full c).cl n = c from rfl,
      max_eq_left (by linarith), mul_zero]
  have etop : ∀ n, topN (W.full c) plain z n = 0 := fun n => by
    unfold topN
    rw [ern, show (W.full c).dc = 0 from hdc, sub_zero, one_mul, eC, max_eq_left (by
      show W.prod.D K - C ≤ 0; linarith [hD]), mul_zero]
    exact min_eq_right (add_nonneg le_rfl (mul_nonneg W.topUp_ok.1 (mul_nonneg (le_max_left _ _)
      (by unfold yN; rw [eC, eK]; exact (b.mreg.Y_pos hC hK).le))))
  have esp : ∀ n θ, spN (W.full c) plain z n θ = 0 := fun n θ => by
    unfold spN; rw [ebase, etop]; split_ifs <;> ring
  have ei : ∀ n, iN (W.full c) plain z n = 0 := fun n => esp n _
  set R := (W.prod.α - τ * l) * W.prod.Y C K / K + (1 - W.P.δ) with hR
  have er : ∀ n, W.r c z n = R := fun n => by
    show capI (W.full c) plain z n / kN (W.full c) plain z n = R
    unfold capI yN
    rw [ern, ei, eK, eC, show (W.full c).lam n = l from hlam n]
    show ((W.prod.α - τ * l) * W.prod.Y C K + (0 - 0) + (1 - W.P.δ) * K) / K = _
    rw [hR]; field_simp; ring
  set w := (W.prod.ω - (1 - τ) * l) * W.prod.Y C K with hw
  have ey : ∀ j n, W.y c z j n = W.ℓ j * w := fun j n => by
    show W.ℓ j * wgN (W.full c) plain z n = _
    unfold wgN yN
    rw [eK, eC, show (W.full c).lam n = l from hlam n]; rfl
  have hl0 : 0 ≤ l := hlam (at' 0) ▸ ho.lam_nonneg _
  have hl1 : l ≤ lbar := hlam (at' 0) ▸ ho.lam_le _
  have hw0 : 0 < w := by
    refine mul_pos ?_ (b.mreg.Y_pos hC hK)
    have e1 : (1 - τ) * l ≤ (1 - W.tlo) * lbar :=
      mul_le_mul (by linarith [hτ0.1]) hl1 hl0 (by linarith [b.tlo_le, b.thi_le_one])
    linarith [b.wage_ok]
  have hain : ∀ j n, ain (W.house c) j (a j) n = W.x0 j * K := fun j n => by
    unfold ain; rcases (W.house c).tr.par n with _ | m <;> rfl
  have hR1 : ∀ j : I, 1 < R := fun j => by
    have h1 := hβ j
    have h2 := b.β_lt_one j
    have h3 := b.reg.β_pos j
    by_contra h4
    have := mul_le_mul_of_nonneg_left (not_lt.1 h4) h3.le
    linarith
  have hcc : ∀ j n, cN (W.house c) (W.r c z) (W.y c z) j (a j) n = (R - 1) * (W.x0 j * K) + W.ℓ j * w :=
    fun j n => by unfold cN; rw [hain, er, ey]; ring
  have hpos : ∀ j n, 0 < cN (W.house c) (W.r c z) (W.y c z) j (a j) n := fun j n => by
    rw [hcc]
    have h1 := hR1 j
    have h2 := mul_nonneg (sub_pos.2 h1).le (mul_nonneg (b.x0_nonneg j) hK.le)
    have h3 := mul_nonneg (b.ℓ_nonneg j) hw0.le
    rcases b.able j with h4 | h4
    · linarith [mul_pos h4 hw0]
    · linarith [mul_pos (sub_pos.2 h1) (mul_pos h4 hK)]
  have hlim : ∀ j, Limits (W.house c) j (a j) := fun j n =>
    ⟨mul_nonneg (b.x0_nonneg j) hK.le, fun h0 => absurd ((hk n).symm.trans h0) one_ne_zero⟩
  -- no rival plan gains more than what it leaves unpaid at the end
  have hbest : ∀ j p, Limits (W.house c) j p →
      (∀ n, 0 < cN (W.house c) (W.r c z) (W.y c z) j p n) → ∀ ε > 0, ∀ᶠ N in atTop,
        valN (W.at c z (W.y c z)) 0 j p N ≤ valN (W.at c z (W.y c z)) 0 j (a j) N + ε := by
    intro j p hp hpc ε hε
    set e := (R - 1) * (W.x0 j * K) + W.ℓ j * w with he
    have he0 : 0 < e := by have := hpos j (at' 0); rwa [hcc] at this
    set u' := e ^ (-W.σ j) with hu'
    have hu0 : 0 < u' := Real.rpow_pos_of_pos he0 _
    have hσ1 := b.σ_gt_one j
    set β := W.P.β j with hβd
    have hβ0 : 0 < β := b.reg.β_pos j
    have hβ1 : β < 1 := b.β_lt_one j
    -- the sum of the changes folds up
    have hfold : ∀ N, ∑ s ∈ range (N + 1), β ^ s
        * (cN (W.house c) (W.r c z) (W.y c z) j p (at' s) - e)
        = β ^ N * (W.x0 j * K - p (at' N)) := fun N => by
      induction N with
      | zero =>
        rw [sum_range_one]
        unfold cN
        rw [ain_zero, er, ey, he]
        ring
      | succ N ih =>
        rw [sum_range_succ, ih]
        unfold cN
        rw [ain_succ, er, ey, he, pow_succ]
        have h1 : β * R = 1 := hβ j
        linear_combination (β ^ N * (p (at' N) - W.x0 j * K)) * h1
    have hgain : ∀ N, valN (W.at c z (W.y c z)) 0 j p (N + 1)
        ≤ valN (W.at c z (W.y c z)) 0 j (a j) (N + 1) + u' * (W.x0 j * K) * β ^ N := fun N => by
      rw [val_line ho hpc, val_line ho (hpos j)]
      have h1 : ∀ s ∈ range (N + 1), β ^ s
          * crraUtility (W.σ j) (cN (W.house c) (W.r c z) (W.y c z) j p (at' s))
          ≤ β ^ s * crraUtility (W.σ j) (cN (W.house c) (W.r c z) (W.y c z) j (a j) (at' s))
            + u' * (β ^ s * (cN (W.house c) (W.r c z) (W.y c z) j p (at' s) - e)) := fun s _ => by
        rw [hcc]
        have h2 := (crra_supergradient_general (by linarith : 0 < W.σ j) (by linarith) he0).2 _ (hpc (at' s))
        have h3 := mul_le_mul_of_nonneg_left h2 (pow_pos hβ0 s).le
        linarith
      refine (sum_le_sum h1).trans ?_
      rw [sum_add_distrib, ← mul_sum, hfold]
      have h4 := mul_nonneg (mul_nonneg hu0.le (pow_pos hβ0 N).le) (hp (at' N)).1
      linarith
    have ht : Tendsto (fun N : ℕ => u' * (W.x0 j * K) * β ^ N) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).const_mul (u' * (W.x0 j * K))
    obtain ⟨N0, hN0⟩ := eventually_atTop.1 (ht.eventually_lt_const hε)
    filter_upwards [eventually_ge_atTop (N0 + 1)] with N hN
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    linarith [hgain N', hN0 N' (by omega)]
  have hxn : ∀ n j, xN (W.full c) plain z a n j = W.x0 j := fun n j => by
    have e : ain (W.house c) j (a j) n = W.x0 j * K := hain j n
    show ain (W.house c) j (a j) n / _ = _
    rw [e, eK, mul_div_cancel_right₀ _ hK.ne']
  have hstay : ∀ n y', (∀ i, y' i = W.y c z i) → ¬ W.Moves c z a n y' := fun n y' hy =>
    same_incomes b ho (by rw [eK]; exact hK) (fun j => by
      rw [hain]; exact mul_nonneg (b.x0_nonneg j) hK.le) hbest hy
  refine ⟨⟨⟨hlim, hpos, hbest, fun n => ?_, fun n => ?_, fun n => hτ0,
    fun n => ⟨le_rfl, zero_le_one⟩⟩, fun n τ' hτ => ?_, fun n θ _ => ?_⟩, hxn⟩
  · show K = ∑ j, W.x0 j * K
    rw [← sum_mul, b.x0_sum, one_mul]
  · unfold capOut
    rw [ite_eq_left (inner_full n), ei, eC, show (W.full c).dc = 0 from hdc]
    show C = _
    ring
  · refine lower_incomes b ho (by rw [eK]; exact hK) (fun j => by
      rw [hain]; exact mul_nonneg (b.x0_nonneg j) hK.le) hbest
      (L := univ.filter fun j => 0 < (τ' - τ) * (W.ℓ j - W.x0 j)) (by rw [funext (hxn n)]; exact hvote τ' hτ) fun i hi m => ?_
    have h1 : (τ' - τ) * (W.ℓ i - W.x0 i) ≤ 0 := not_lt.1 fun h => hi (mem_filter.2 ⟨mem_univ _, h⟩)
    unfold ySplit
    refine (add_le_add_right (?_ : _ ≤ (0 : ℝ)) _).trans_eq (add_zero _)
    split_ifs
    · rw [hxn, show (W.full c).lam n = l from hlam n]
      have hY : 0 ≤ l * yN (W.full c) plain z n := mul_nonneg hl0 (by unfold yN; rw [eK, eC]; exact (b.mreg.Y_pos hC hK).le)
      have h2 := mul_le_mul_of_nonneg_right h1 hY
      refine le_trans (le_of_eq ?_) (h2.trans_eq (zero_mul _))
      show (τ' - τ) * _ * (W.ℓ i - W.x0 i) = _
      ring
    · exact le_rfl
  · refine hstay n _ fun i => funext fun m => ?_
    unfold yInv
    have e1 : capTh (W.full c) plain z n θ = capTh (W.full c) plain z n (z n 3) := by
      unfold capTh; rw [esp, esp]
    rw [ei, esp, e1, sub_self, sub_self, mul_zero, ite_self, ite_self, add_zero, add_zero]; rfl

/-- **Any division of claims lasts for ever in some economy (PROVED).** A certain future
with financing open, a steady levy, and compute that is plentiful and does not
wear out. Everybody has the same patience, and it is worth exactly the return on
the first capital. Those who hold a smaller part of all claims than of all labour,
and so gain when the levy moves to claims, are not decisive. Then the first
division of claims is the division at every date of a vote equilibrium. In it the
levy stays on wages as far as the ballot allows. Labour and curvature may differ in
any way. -/
theorem any_division_lasts [W.Plain] (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hk : ∀ n, W.kap n = 1) {l : ℝ} (hlam : ∀ n, W.lam n = l) (hdc : W.dc = 0)
    (hD : W.prod.D W.P.K0 ≤ capTot W.P) (hc : c ≤ capTot W.P)
    (hvote : ¬ VotingPower.Decisive (W.rule.weights W.x0) W.rule.quota
      (univ.filter fun j => W.x0 j < W.ℓ j))
    (hβ : ∀ j, W.P.β j * ((W.prod.α - W.tlo * l) * W.prod.Y (capTot W.P) W.P.K0 / W.P.K0
      + (1 - W.P.δ)) = 1) :
    W.VoteEq c (still W.P.K0 (capTot W.P) W.tlo) (fun j _ => W.x0 j * W.P.K0) ∧
      ∀ n j, xN (W.full c) plain (still W.P.K0 (capTot W.P) W.tlo)
        (fun j _ => W.x0 j * W.P.K0) n j = W.x0 j := by
  refine division_lasts_at b ho hk hlam hdc hD hc ⟨le_rfl, b.tlo_le⟩ (fun τ' hτ' h => hvote ?_) hβ
  refine VotingPower.decisive_mono (W.rule.weights_nonneg _ b.x0_nonneg) (fun j hj => ?_) h
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  by_contra h1
  exact absurd (mem_filter.1 hj).2 (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hτ'.1) (sub_nonpos.2 (not_lt.1 h1))))

end Line

/-! ## Witnesses at yearly numbers -/

section Example

open CompleteLoopTreeRangeWitness CompleteLoopCapitalRange

/-- The yearly technology with two workers, one of patience `0.96` and one of patience
`0.94`. -/
noncomputable def pairP : CanonicalPrimitives (Fin 2) (Fin 1) (Fin 1) :=
  { twinP 1 with β := ![24 / 25, 47 / 50] }

theorem pairP_regular : Regular pairP :=
  { twinP_regular one_pos with
    β_pos := fun i => by fin_cases i <;> norm_num [pairP] }

/-- Two workers with the same labour and the same first claims. The second is less
patient. The levy may be split in any way, and compute loses a fifth a year. -/
noncomputable def pairW : VInf Unit (Fin 2) (Fin 1) (Fin 1) :=
  { twinLine 1 with P := pairP, prod := fixedL pairP, dc := 1 / 5 }

instance : pairW.Plain := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem pairW_base : VoteBase pairW.toVData (1 / 50) :=
  { twinD_base (q := 1) (lo := 0) (hi := 1) (d := 1 / 5) one_pos le_rfl zero_le_one le_rfl
      (by norm_num) (by norm_num) with
    reg := pairP_regular
    mreg := fixedL_reg pairP_regular (by norm_num [pairP, twinP, scarceP, ordP])
    top := fixedL_top pairP_regular (by norm_num [pairP, twinP, scarceP, ordP])
    β_lt_one := fun j => by
      show pairP.β j < 1
      fin_cases j <;> norm_num [pairP] }

/-- The line of dates with a steady levy of 1% and open financing. -/
theorem line_ok {W : VInf Unit (Fin 2) (Fin 1) (Fin 1)} (h1 : W.lam = fun _ => 1 / 100)
    (h2 : W.kap = fun _ => 1) (h3 : W.pr = fun _ => 1) : InfOK W (1 / 50) 0 where
  lam_nonneg := fun _ => by rw [h1]; norm_num
  lam_le := fun _ => by rw [h1]; norm_num
  open_or := fun _ => Or.inr (by rw [h2])
  rows := fun n => by rw [h2, row_eq]; simp
  pr_pos := fun _ => by rw [h3]; exact one_pos
  pr_root := fun _ => by rw [h3]
  pr_sum := fun _ => by rw [h3]; simp

/-- **Witness (PROVED).** Two workers with the same labour, the second less patient. The
yearly economy has a vote equilibrium with no last date, and in it the second
worker holds none of all claims at dates that never stop coming. -/
theorem runs_out_witness : ∃ (c : ℝ) (z : Plan (IHist Unit)) (a : Fin 2 → IHist Unit → ℝ),
    pairW.VoteEq c z a ∧ 0 < pairW.ℓ 1 ∧ (∀ n, 0 < z n 0) ∧
      ∃ᶠ t in atTop, a 1 (at' t) / z (at' t) 0 = 0 := by
  have b := pairW_base
  have ho : InfOK pairW (1 / 50) 0 := line_ok rfl rfl rfl
  have hℓ : ∀ j, 0 < pairW.ℓ j := fun _ => by show (0 : ℝ) < 1 / 2; norm_num
  obtain ⟨m0, M, c, ch, z, a, h1, h2, hv, h3, h4, hfull, hzB⟩ :=
    vote_equilibrium_no_last_date (W := pairW) b ho fun j => Or.inl (hℓ j)
  have hl := fun n => links_of_vote b ho.lam_nonneg ho.lam_le hv h1 h2 h3 (fun n => (h4 n).1) hfull hzB n
  refine ⟨c, z, a, hv, hℓ 1, fun n => h1.trans_le (h3 n).1, ?_⟩
  exact less_patient_worker b ho (fun _ => rfl) hv h1 h2 h3 (fun n => (h4 n).1) (fun n => (hl n).1)
    (fun n => (hl n).2) (i := 1) (j := 0) (hℓ 1) rfl (by show pairP.β 1 < pairP.β 0; norm_num [pairP])

/-- The yearly technology with capital `K` and compute `q` at the start. -/
noncomputable def restP (K q : ℝ) : CanonicalPrimitives (Fin 2) (Fin 1) (Fin 1) :=
  { twinP q with K0 := K }

theorem restP_regular {K q : ℝ} (hK : 0 < K) (hq : 0 < q) : Regular (restP K q) :=
  { twinP_regular hq with K0_pos := hK }

/-- Two workers with the same labour and patience. The first holds the part `s` of all
claims at the start. The levy is 1% of output and may be split in any way, by
majority of claims. Compute does not wear out. -/
noncomputable def restW (K q s : ℝ) : VInf Unit (Fin 2) (Fin 1) (Fin 1) :=
  { twinLine q with P := restP K q, prod := fixedL (restP K q), x0 := ![s, 1 - s] }

instance (K q s : ℝ) : (restW K q s).Plain := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem restW_base {K q s : ℝ} (hK : 0 < K) (hq : 0 < q) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    VoteBase (restW K q s).toVData (1 / 50) :=
  { twinD_base (q := q) (lo := 0) (hi := 1) (d := 0) hq le_rfl zero_le_one le_rfl le_rfl one_pos with
    reg := restP_regular hK hq
    mreg := fixedL_reg (restP_regular hK hq) (by norm_num [restP, twinP, scarceP, ordP])
    top := fixedL_top (restP_regular hK hq) (by norm_num [restP, twinP, scarceP, ordP])
    able := fun _ => Or.inl (by show (0 : ℝ) < 1 / 2; norm_num)
    x0_nonneg := fun j => by
      show 0 ≤ (![s, 1 - s] : Fin 2 → ℝ) j
      fin_cases j
      · exact hs.1
      · show 0 ≤ 1 - s; linarith [hs.2]
    x0_sum := by show ∑ j, (![s, 1 - s] : Fin 2 → ℝ) j = 1; rw [Fin.sum_univ_two]; simp }

/-- There is a level of capital at which the return is what patience asks. -/
theorem rest_level : ∃ K q : ℝ, 0 < K ∧ 0 < q ∧ (fixedL (restP K q)).D K = q ∧
    24 / 25 * (33 / 100 * (fixedL (restP K q)).Y q K / K + 23 / 25) = 1 := by
  have h0 := restP_regular one_pos one_pos
  set A := CompleteLoopJoins.Atil (restP 1 1) with hA
  set θ := CompleteLoopJoins.theta (restP 1 1) with hθ
  have hA0 : 0 < A := CompleteLoopJoins.Atil_pos h0
  have hθ1 : θ ≠ 1 := by
    rw [hθ]; unfold CompleteLoopJoins.theta; norm_num [restP, twinP, scarceP, ordP]
  set x := 73 / 600 / (33 / 100 * A) with hx
  have hx0 : 0 < x := by positivity
  set K := x ^ (θ - 1)⁻¹ with hK
  have hK0 : 0 < K := Real.rpow_pos_of_pos hx0 _
  have hq0 : 0 < computeAt (restP 1 1) K := computeAt_pos h0 hK0
  refine ⟨K, computeAt (restP 1 1) K, hK0, hq0, rfl, ?_⟩
  have e1 : (fixedL (restP K (computeAt (restP 1 1) K))).Y (computeAt (restP 1 1) K) K = A * K ^ θ := by
    rw [hA, hθ, ← CompleteLoopJoins.outY_power h0 hK0]
    show min (outY (restP 1 1) K) (bse (restP 1 1) K * computeAt (restP 1 1) K ^ (restP 1 1).γ) = _
    exact min_eq_left le_rfl
  have e2 : K ^ θ / K = x := by
    rw [← Real.rpow_sub_one hK0.ne', hK, ← Real.rpow_mul hx0.le, inv_mul_cancel₀ (sub_ne_zero.2 hθ1),
      Real.rpow_one]
  rw [e1, show 33 / 100 * (A * K ^ θ) / K = 33 / 100 * A * (K ^ θ / K) by ring, e2, hx]
  field_simp
  norm_num

/-- **NEGATIVE: the long-run share of a household that works is not settled by its labour,
its patience or its curvature (PROVED).** One yearly technology, one start of capital
and compute, and two workers with the same labour, patience and curvature. For
every part `s` of all claims from a half to one there is a vote equilibrium with
no last date in which the first worker holds `s` of all claims at every date, and
the second holds the rest. Only the first claims differ between these economies. -/
theorem share_not_settled_NEGATIVE : ∃ K q : ℝ, 0 < K ∧ 0 < q ∧
    ∀ s ∈ Set.Icc (1 / 2 : ℝ) 1, ∃ (z : Plan (IHist Unit)) (a : Fin 2 → IHist Unit → ℝ),
      VoteBase (restW K q s).toVData (1 / 50) ∧ InfOK (restW K q s) (1 / 50) 0 ∧
      (restW K q s).VoteEq q z a ∧ ∀ n,
        xN ((restW K q s).full q) plain z a n 0 = s ∧
        xN ((restW K q s).full q) plain z a n 1 = 1 - s := by
  obtain ⟨K, q, hK, hq, hD, hR⟩ := rest_level
  refine ⟨K, q, hK, hq, fun s hs => ?_⟩
  have b := restW_base (s := s) hK hq ⟨by linarith [hs.1], hs.2⟩
  have ho : InfOK (restW K q s) (1 / 50) 0 := line_ok rfl rfl rfl
  have hcq : capTot (restW K q s).P = q := by show ∑ _j : Fin 1, q = q; simp
  have h := any_division_lasts (W := restW K q s) (c := q) b ho (fun _ => rfl) (l := 1 / 100)
    (fun _ => rfl) rfl (by rw [hcq]; exact hD.le) hcq.ge (fun hd => ?_) (fun j => ?_)
  · exact ⟨_, _, b, ho, h.1, fun n => ⟨h.2 n 0, h.2 n 1⟩⟩
  · -- the first worker holds at least half, so those who gain from a levy on claims lose
    have h1 : (univ.filter fun j => (restW K q s).x0 j < (restW K q s).ℓ j) ⊆ {1} := fun j hj => by
      have h2 := (mem_filter.1 hj).2
      fin_cases j
      · exact absurd h2 (not_lt.2 hs.1)
      · simp
    have h2 := VotingPower.decisive_mono (fun i => (b.x0_nonneg i)) h1 hd
    unfold VotingPower.Decisive VotingPower.weight at h2
    rw [sum_singleton] at h2
    have h3 : 1 / 2 * ∑ j, (![s, 1 - s] : Fin 2 → ℝ) j < (1 - s) := h2
    rw [Fin.sum_univ_two] at h3
    simp at h3
    linarith [hs.1]
  · rw [hcq]
    have eα : (restW K q s).prod.α = 33 / 100 := by
      show (twinP q).α = _; norm_num [twinP, scarceP, ordP]
    have eδ : (restW K q s).P.δ = 2 / 25 := by
      show (twinP q).δ = _; norm_num [twinP, scarceP, ordP]
    rw [eα, eδ]
    show 24 / 25 * ((33 / 100 - 0 * (1 / 100)) * (fixedL (restP K q)).Y q K / K + (1 - 2 / 25)) = 1
    linear_combination hR

end Example

end CompleteLoopLongShareWorkers

#print axioms CompleteLoopLongShareWorkers.val_line
#print axioms CompleteLoopLongShareWorkers.loses_ground
#print axioms CompleteLoopLongShareWorkers.runs_out
#print axioms CompleteLoopLongShareWorkers.eat_le
#print axioms CompleteLoopLongShareWorkers.less_patient_worker
#print axioms CompleteLoopLongShareWorkers.division_lasts_at
#print axioms CompleteLoopLongShareWorkers.any_division_lasts
#print axioms CompleteLoopLongShareWorkers.pairP_regular
#print axioms CompleteLoopLongShareWorkers.pairW_base
#print axioms CompleteLoopLongShareWorkers.line_ok
#print axioms CompleteLoopLongShareWorkers.runs_out_witness
#print axioms CompleteLoopLongShareWorkers.restP_regular
#print axioms CompleteLoopLongShareWorkers.restW_base
#print axioms CompleteLoopLongShareWorkers.rest_level
#print axioms CompleteLoopLongShareWorkers.share_not_settled_NEGATIVE
