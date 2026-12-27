/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopAmendMotion
import CompleteLoopVoteTreeWitness

/-!
# When the smallest owner's share grows

Does the share of a small owner who works grow? This file gives the exact test
at every node, and one economy in which who votes decides the answer.

## PROVED

- `next_share`: what a household's share adds, times the capital carried out, is
  what it earns from work beyond its share of claims, less what it consumes
  beyond that share. It follows from the accounts alone.
- `share_grows_iff`: so the share grows exactly when the first is more than the
  second. This holds at every node where the chain holds.
- `shares_toward_labour`, `small_owner_falls`: with two dates and equal patience,
  shares move toward labour when wages today outrun wages tomorrow, and a small
  owner who works falls behind when it is the other way round. The comparison
  is made at the growth of consumption.
- `slow_sign`: in every equilibrium of the economy `slowV` with the chain at both
  dates, a levy on work lowers the small owner's share and a levy on claims
  raises it.
- `vote_decides_share`: the small owner has a quarter of the claims and three
  quarters of the labour. When votes go by claims, the levy falls on work and
  the share falls below a quarter. When votes go by work, the levy falls on
  claims and the share rises above a quarter. Everything else is the same.

## NEGATIVE

- `wages_alone_NEGATIVE`: earning more from work than one's share of claims is
  not enough. In the vote by claims that holds, and the share falls.

## Limits

- **Nothing is claimed about the long run.** The test is from one date to the
  next, and the example has two dates.
- The example has equal patience for all, curvature two, a large levy of a
  quarter of output at the first date and none at the last, and capital that is
  sixteen times output or more. The numbers are chosen to be clear and are not
  fitted to data.
- The levy in the example is a number at a node. It is not tied to the
  institution there.
- Which voting rule is in force is given. Nobody votes on it here.
-/

namespace CompleteLoopAmendShare

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopJoins CompleteLoopCapitalRange CompleteLoopTree
  CompleteLoopNodeRange CompleteLoopVoteTreeHouse CompleteLoopVoteEconomy CompleteLoopVoteMarket
  CompleteLoopVoteTree CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange CompleteLoopVoteTight
  CompleteLoopTreeRangeWitness CompleteLoopVoteTreeWitness CompleteLoopAmendMotion CrraGeneralSigma

/-! ## The exact test at a node -/

section Test

variable {Nd I κ J : Type*} [Fintype Nd] [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  {V : VTree Nd I κ J} {z : Plan Nd} {a : I → Nd → ℝ} {n : Nd}

/-- **How a share of ownership moves (PROVED).** At any node, let `W` be all net
wages, `C` all consumption, `x` the share of claims a household brings in and
`l` its share of labour. What its next share adds, times the capital carried
out, is what it earns from work beyond its share, less what it consumes
beyond its share. -/
theorem next_share (hℓ : ∑ j, V.lab j n = 1) (h : VoteAt V z a n) (hz : z n 0 ≠ 0) (j : I) :
    (a j n / z n 0 - xN V plain z a n j) * z n 0
      = wgN V plain z n * (V.lab j n - xN V plain z a n j)
        - (cons V z a j n - (∑ i, cons V z a i n) * xN V plain z a n j) := by
  have hK := h.owned.1
  set F := frame V fun j => crraUtility (V.σ j) with hF
  have hr : (nums V plain z).1 n * kN V plain z n = capI V plain z n :=
    div_mul_cancel₀ _ hK.ne'
  have hx : ∀ i, ain F i (a i) n = xN V plain z a n i * kN V plain z n := fun i =>
    (div_mul_cancel₀ _ hK.ne').symm
  have hc : ∀ i, cons V z a i n
      = xN V plain z a n i * capI V plain z n + V.lab i n * wgN V plain z n - a i n := fun i => by
    show (nums V plain z).1 n * ain F i (a i) n + V.lab i n * wgN V plain z n - a i n = _
    rw [hx, ← hr]; ring
  have hx1 : ∑ i, xN V plain z a n i = 1 := by
    unfold xN; rw [← sum_div]; exact (congrArg (· / _) h.owned.2).trans (div_self hK.ne')
  have hC : ∑ i, cons V z a i n = capI V plain z n + wgN V plain z n - z n 0 := by
    rw [sum_congr rfl fun i _ => hc i, sum_sub_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, hx1,
      hℓ, h.carried]
    ring
  rw [hC, hc, sub_mul, div_mul_cancel₀ _ hz]
  ring

/-- **The exact test (PROVED).** A household's share grows from this date to the
next exactly when what it earns from work beyond its share is more than what
it consumes beyond its share. -/
theorem share_grows_iff (hℓ : ∑ j, V.lab j n = 1) (h : VoteAt V z a n) (hz : 0 < z n 0) {k : Nd}
    (hk : V.tr.par k = some n) (j : I) :
    xN V plain z a n j < xN V plain z a k j ↔
      cons V z a j n - (∑ i, cons V z a i n) * xN V plain z a n j
        < wgN V plain z n * (V.lab j n - xN V plain z a n j) := by
  have h1 := next_share hℓ h hz.ne' j
  have h2 : xN V plain z a k j = a j n / z n 0 := by
    have h3 : kN V plain z k = z n 0 := by unfold kN; rw [hk]; rfl
    unfold xN; rw [ain_next hk, h3]
  rw [h2, ← sub_pos, ← mul_pos_iff_of_pos_right hz, h1, sub_pos]

end Test

/-! ## Two dates: the sign in numbers -/

section TwoDates

variable {I : Type*} [Fintype I]

/-- **When wages today outrun wages tomorrow, shares move toward labour
(PROVED).** Two dates, and every household wants consumption to grow by the
factor `g`. It holds claims `a`, has the share `x` of the owners' income `Q`
and the share `l` of net wages `W0` today and `W1` tomorrow. If `W1 < g W0`
each share moves toward the household's share of labour. -/
theorem shares_toward_labour {x l a : I → ℝ} {Q W0 W1 R g K : ℝ} (hx : ∀ j, 0 ≤ x j)
    (hl : ∀ j, 0 < l j) (hx1 : ∑ j, x j = 1) (hl1 : ∑ j, l j = 1) (ha : ∀ j, 0 ≤ a j)
    (hK : ∑ j, a j = K) (hQ : 0 ≤ Q) (hg : 0 < g)
    (h1 : ∀ j, g * (x j * Q + l j * W0 - a j) ≤ R * a j + l j * W1)
    (h2 : ∀ j, 0 < a j → R * a j + l j * W1 = g * (x j * Q + l j * W0 - a j))
    (hD : W1 < g * W0) (j : I) :
    (a j - x j * K) * (R + g) = (g * W0 - W1) * (l j - x j) := by
  have hpos : ∀ j, 0 < a j := fun j => by
    refine (ha j).lt_of_ne fun h0 => ?_
    have h3 := h1 j
    rw [← h0] at h3
    have h4 := mul_nonneg hg.le (mul_nonneg (hx j) hQ)
    have h5 := mul_pos (hl j) (sub_pos.2 hD)
    linarith
  have h3 : ∀ j, a j * (R + g) = g * Q * x j + (g * W0 - W1) * l j := fun j => by
    linarith [h2 j (hpos j)]
  have h4 : K * (R + g) = g * Q + (g * W0 - W1) := by
    rw [← hK, sum_mul, sum_congr rfl fun j _ => h3 j, sum_add_distrib, ← mul_sum, ← mul_sum, hx1, hl1]
    ring
  calc _ = a j * (R + g) - x j * (K * (R + g)) := by ring
    _ = _ := by rw [h3, h4]; ring

/-- **When wages tomorrow outrun wages today, a small owner who works falls
behind (PROVED).** If `g W0 < W1`, every household that has some claims, and
a larger share of labour than of claims, carries out less than its share. -/
theorem small_owner_falls {x l a : I → ℝ} {Q W0 W1 R g K : ℝ} (hx1 : ∑ j, x j = 1)
    (hl1 : ∑ j, l j = 1) (ha : ∀ j, 0 ≤ a j) (hK : ∑ j, a j = K) (hK0 : 0 < K) (hg : 0 < g)
    (hR : 0 ≤ R) (h1 : ∀ j, g * (x j * Q + l j * W0 - a j) ≤ R * a j + l j * W1)
    (h2 : ∀ j, 0 < a j → R * a j + l j * W1 = g * (x j * Q + l j * W0 - a j))
    (hD : g * W0 < W1) {j : I} (hxj : 0 < x j) (hj : x j < l j) : a j < x j * K := by
  rcases (ha j).eq_or_lt with h0 | h0
  · rw [← h0]; exact mul_pos hxj hK0
  have h3 : ∀ j, g * Q * x j + (g * W0 - W1) * l j ≤ a j * (R + g) := fun j => by linarith [h1 j]
  have h4 : g * Q + (g * W0 - W1) ≤ K * (R + g) := by
    have := sum_le_sum fun j (_ : j ∈ univ) => h3 j
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hx1, hl1, ← sum_mul, hK] at this
    linarith
  have h5 : a j * (R + g) = g * Q * x j + (g * W0 - W1) * l j := by linarith [h2 j h0]
  have hRg : 0 < R + g := by linarith
  refine lt_of_mul_lt_mul_right ?_ hRg.le
  calc a j * (R + g) = g * Q * x j + (g * W0 - W1) * l j := h5
    _ < g * Q * x j + (g * W0 - W1) * x j := by
        have := mul_lt_mul_of_neg_left hj (sub_neg.2 hD); linarith
    _ = x j * (g * Q + (g * W0 - W1)) := by ring
    _ ≤ x j * (K * (R + g)) := mul_le_mul_of_nonneg_left h4 hxj.le
    _ = _ := by ring

/-- The two cases for one household with a larger share of labour than of
claims. -/
theorem share_sign {x l a : I → ℝ} {Q W0 W1 R g K : ℝ} (hx : ∀ j, 0 ≤ x j)
    (hl : ∀ j, 0 < l j) (hx1 : ∑ j, x j = 1) (hl1 : ∑ j, l j = 1) (ha : ∀ j, 0 ≤ a j)
    (hK : ∑ j, a j = K) (hK0 : 0 < K) (hQ : 0 ≤ Q) (hg : 0 < g) (hR : 0 ≤ R)
    (h1 : ∀ j, g * (x j * Q + l j * W0 - a j) ≤ R * a j + l j * W1)
    (h2 : ∀ j, 0 < a j → R * a j + l j * W1 = g * (x j * Q + l j * W0 - a j)) {j : I}
    (hxj : 0 < x j) (hj : x j < l j) :
    (g * W0 < W1 → a j < x j * K) ∧ (W1 < g * W0 → x j * K < a j) := by
  refine ⟨fun hD => small_owner_falls hx1 hl1 ha hK hK0 hg hR h1 h2 hD hxj hj, fun hD => ?_⟩
  have h3 := shares_toward_labour hx hl hx1 hl1 ha hK hQ hg h1 h2 hD j
  have h4 : 0 < (g * W0 - W1) * (l j - x j) := mul_pos (sub_pos.2 hD) (sub_pos.2 hj)
  rw [← h3] at h4
  linarith [(mul_pos_iff_of_pos_right (by linarith : 0 < R + g)).1 h4]

end TwoDates

/-! ## One economy, two ways to vote -/

section Economy

/-- The technology: capital share `0.33`, compute share `0.05`, wear `0.08`,
patience `0.96`, and capital that is large against output. -/
noncomputable def slowP : CanonicalPrimitives (Fin 2) (Fin 1) (Fin 1) :=
  { scarceP with A := 1, β := fun _ => 24 / 25 }

theorem slowP_regular : Regular slowP :=
  { scarceP_regular with
    β_pos := fun _ => by norm_num [slowP]
    A_pos := by norm_num [slowP] }

/-- **The economy.** The first household has three quarters of the claims and a
quarter of the labour. The second, the small owner, has a quarter of the
claims and three quarters of the labour. Curvature is two. Only the voting
rule `r` is left open. -/
noncomputable def slowD (r : VotingRulesOnMenu.VotingRule (Fin 2)) :
    VData (Fin 2) (Fin 1) (Fin 1) where
  P := slowP
  x0 := ![3 / 4, 1 / 4]
  σ := fun _ => 2
  ℓ := ![1 / 4, 3 / 4]
  prod := fixedL slowP
  work := fun _ _ _ => 0
  dc := 1 / 5
  bc := 100
  tlo := 0
  thi := 1
  rule := r

/-- Votes go by work: each household's weight is its share of labour. -/
noncomputable def workRule : VotingRulesOnMenu.VotingRule (Fin 2) where
  weights := fun _ => ![1 / 4, 3 / 4]
  quota := 1 / 2
  weights_nonneg := fun _ _ i => by fin_cases i <;> norm_num

theorem slowD_base {r : VotingRulesOnMenu.VotingRule (Fin 2)} (hq : 1 / 2 ≤ r.quota)
    (hc : ∀ j, Continuous fun x => r.weights x j) : VoteBase (slowD r) (1 / 4) where
  reg := slowP_regular
  mreg := fixedL_reg slowP_regular (by norm_num [slowP, scarceP, ordP])
  top := fixedL_top slowP_regular (by norm_num [slowP, scarceP, ordP])
  β_lt_one := fun _ => by norm_num [slowD, slowP]
  σ_gt_one := fun _ => by norm_num [slowD]
  ℓ_nonneg := fun j => by fin_cases j <;> norm_num [slowD]
  able := fun j => Or.inl (by fin_cases j <;> norm_num [slowD])
  ℓ_sum := by rw [Fin.sum_univ_two]; norm_num [slowD]
  δ_pos := by norm_num [slowD, slowP, scarceP, ordP]
  δ_lt_one := by norm_num [slowD, slowP, scarceP, ordP]
  lbar_nonneg := by norm_num
  tlo_nonneg := le_rfl
  tlo_le := by norm_num [slowD]
  thi_le_one := le_rfl
  cap_ok := by norm_num [slowD, fixedL, slowP, scarceP, ordP]
  wage_ok := by norm_num [slowD, fixedL, slowP, scarceP, ordP]
  x0_nonneg := fun j => by fin_cases j <;> norm_num [slowD]
  x0_sum := by rw [Fin.sum_univ_two]; norm_num [slowD]
  work_nonneg := fun _ _ _ _ _ => le_rfl
  work_sum := fun C K _ _ => by
    show ∑ _j : Fin 2, (0 : ℝ) = (1 - slowP.α - slowP.γ - (1 - slowP.α - slowP.γ)) * _
    simp
  dc_nonneg := by norm_num [slowD]
  dc_lt_one := by norm_num [slowD]
  bc_pos := by norm_num [slowD]
  quota := hq
  weights_cont := hc

/-- **Two dates.** The levy at the first date is a quarter of output, and there
is none at the last. Financing is open. -/
noncomputable def slowV (r : VotingRulesOnMenu.VotingRule (Fin 2)) (c : ℝ) :
    VTree (Fin 2) (Fin 2) (Fin 1) (Fin 1) :=
  { slowD r with
    tr := twoTree
    lam := ![1 / 4, 0]
    kap := fun _ => 1
    pr := fun _ => 1
    cl := fun _ => c }

theorem slow_ok (r : VotingRulesOnMenu.VotingRule (Fin 2)) (c : ℝ) :
    TreeOK (slowV r c).tr (slowV r c).lam (slowV r c).kap (slowV r c).pr (1 / 4) 0 where
  lam_nonneg := fun n => by fin_cases n <;> norm_num [slowV]
  lam_le := fun n => by fin_cases n <;> norm_num [slowV]
  open_or := fun _ => .inr rfl
  rows := fun n => by rw [row_eq]; simp [slowV]
  pr_pos := fun _ => one_pos
  pr_sum := fun n hn => by
    obtain ⟨k, hk⟩ := hn
    have h0 : n = 0 := by
      fin_cases k
      · exact absurd hk (by simp [slowV, twoTree])
      · exact (Option.some.inj hk).symm
    subst h0
    show ∑ _i ∈ univ.filter (fun i : Fin 2 => twoTree.par i = some 0), (1 : ℝ) = 1
    rw [show univ.filter (fun i : Fin 2 => twoTree.par i = some 0) = {1} by decide]
    simp

/-! ### Output at the two dates -/

theorem pow_scale {t e lo : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (he : e ≤ lo) : t ^ lo ≤ t ^ e :=
  Real.rpow_le_rpow_of_exponent_ge ht ht1 he

theorem half_quarter : ((1 : ℝ) / 2) ^ (1 / 4 : ℝ) ≤ 17 / 20 := by
  have h : ((1 : ℝ) / 2) ≤ (17 / 20) ^ (4 : ℕ) := by norm_num
  calc ((1 : ℝ) / 2) ^ (1 / 4 : ℝ) ≤ ((17 / 20 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) h (by norm_num)
    _ = 17 / 20 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

theorem two_fifths_half : 63 / 100 ≤ ((2 : ℝ) / 5) ^ (1 / 2 : ℝ) := by
  have h : (63 / 100 : ℝ) ^ (2 : ℕ) ≤ 2 / 5 := by norm_num
  calc (63 / 100 : ℝ) = ((63 / 100 : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    _ ≤ _ := Real.rpow_le_rpow (by norm_num) h (by norm_num)

theorem slow_theta : theta slowP = 33 / 95 := by unfold theta; norm_num [slowP, scarceP, ordP]

theorem slow_bse {K : ℝ} : bse slowP K = K ^ (33 / 100 : ℝ) := by
  unfold bse FirmOptimalComputeDemand.base
  simp [slowP, scarceP, ordP, witY]

theorem slow_Y {C K : ℝ} (hK : 0 < K) : outC slowP C K
    = min (Atil slowP * K ^ (33 / 95 : ℝ)) (K ^ (33 / 100 : ℝ) * C ^ (1 / 20 : ℝ)) := by
  unfold outC
  rw [outY_power slowP_regular hK, slow_theta, slow_bse]; rfl

/-- Output at the first date is at most four. -/
theorem slow_Y0 : outC slowP (1 / 4) 64 ≤ 4 := by
  rw [slow_Y (by norm_num)]
  refine (min_le_right _ _).trans ?_
  have h3 : (64 : ℝ) ^ (33 / 100 : ℝ) ≤ 4 := by
    calc (64 : ℝ) ^ (33 / 100 : ℝ) ≤ (64 : ℝ) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := by
          rw [show (64 : ℝ) = 4 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  have h4 : (1 / 4 : ℝ) ^ (1 / 20 : ℝ) ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
  exact (mul_le_mul h3 h4 (Real.rpow_nonneg (by norm_num) _) (by norm_num)).trans (by norm_num)

/-- With half the capital and no more capacity output is at most `0.85` of what
it was. -/
theorem slow_Y_high {C K : ℝ} (hC : 0 < C) (hC1 : C ≤ 1 / 4) (hK : 0 < K) (hK1 : K ≤ 32) :
    outC slowP C K ≤ 17 / 20 * outC slowP (1 / 4) 64 := by
  have hs : ∀ e : ℝ, 1 / 4 ≤ e → K ^ e ≤ 17 / 20 * 64 ^ e := fun e he => by
    calc K ^ e ≤ (1 / 2 * 64) ^ e :=
          Real.rpow_le_rpow hK.le (by linarith) (by linarith)
      _ = (1 / 2) ^ e * 64 ^ e := Real.mul_rpow (by norm_num) (by norm_num)
      _ ≤ 17 / 20 * 64 ^ e := mul_le_mul_of_nonneg_right
          ((pow_scale (by norm_num) (by norm_num) he).trans half_quarter)
          (Real.rpow_nonneg (by norm_num) _)
  rw [slow_Y hK, slow_Y (by norm_num), mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 17 / 20)]
  refine min_le_min ?_ ?_
  · have := mul_le_mul_of_nonneg_left (hs (33 / 95) (by norm_num)) (Atil_pos slowP_regular).le
    linarith
  · have h1 := mul_le_mul (hs (33 / 100) (by norm_num))
      (Real.rpow_le_rpow hC.le hC1 (by norm_num : (0 : ℝ) ≤ 1 / 20)) (Real.rpow_nonneg hC.le _)
      (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _))
    linarith

/-- With two fifths of the capital and four fifths of the capacity output is
still at least `0.63` of what it was. -/
theorem slow_Y_low {C K : ℝ} (hC : 1 / 5 ≤ C) (hK : 128 / 5 ≤ K) :
    63 / 100 * outC slowP (1 / 4) 64 ≤ outC slowP C K := by
  have hK0 : 0 < K := by linarith
  have hs : ∀ e : ℝ, 0 ≤ e → (2 / 5) ^ e * 64 ^ e ≤ K ^ e := fun e he => by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    exact Real.rpow_le_rpow (by norm_num) (by linarith) he
  have h64 : ∀ e : ℝ, 0 ≤ (64 : ℝ) ^ e := fun e => Real.rpow_nonneg (by norm_num) _
  rw [slow_Y hK0, slow_Y (by norm_num), mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 63 / 100)]
  refine min_le_min ?_ ?_
  · have h1 : 63 / 100 ≤ ((2 : ℝ) / 5) ^ (33 / 95 : ℝ) :=
      two_fifths_half.trans (pow_scale (by norm_num) (by norm_num) (by norm_num))
    have h2 := (mul_le_mul_of_nonneg_right h1 (h64 (33 / 95))).trans (hs _ (by norm_num))
    have := mul_le_mul_of_nonneg_left h2 (Atil_pos slowP_regular).le
    linarith
  · have h1 : 63 / 100 ≤ ((2 : ℝ) / 5) ^ (33 / 100 : ℝ) * (2 / 5) ^ (1 / 20 : ℝ) := by
      rw [← Real.rpow_add (by norm_num)]
      exact two_fifths_half.trans (pow_scale (by norm_num) (by norm_num) (by norm_num))
    have h2 : ((2 : ℝ) / 5) ^ (1 / 20 : ℝ) * (1 / 4) ^ (1 / 20 : ℝ) ≤ C ^ (1 / 20 : ℝ) := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]
      exact Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
    have h3 := mul_le_mul (hs (33 / 100) (by norm_num)) h2 (mul_nonneg
      (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by norm_num) _))
      (Real.rpow_nonneg hK0.le _)
    refine le_trans ?_ h3
    have h4 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (h64 (33 / 100))
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (1 / 20 : ℝ)))
    linarith

/-! ### Any equilibrium of the two dates -/

section Facts

variable {r : VotingRulesOnMenu.VotingRule (Fin 2)} {c : ℝ} {z : Plan (Fin 2)} {a : Fin 2 → Fin 2 → ℝ}

theorem sq_inv {x : ℝ} (hx : 0 < x) : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
  rw [Real.rpow_neg hx.le]; norm_cast

/-- **The first-order condition between the two dates.** Consumption grows by the
factor `(β R) ^ (1 / 2)` at least, and by exactly that when claims are
carried. -/
theorem slow_euler (hv : VoteEq (slowV r c) plain z a) (j : Fin 2) : a j 1 = 0 ∧
    24 / 25 * (nums (slowV r c) plain z).1 1 * cons (slowV r c) z a j 0 ^ 2
      ≤ cons (slowV r c) z a j 1 ^ 2 ∧
    (0 < a j 0 → cons (slowV r c) z a j 1 ^ 2
      = 24 / 25 * (nums (slowV r c) plain z).1 1 * cons (slowV r c) z a j 0 ^ 2) := by
  set V := slowV r c with hV
  set F := frame V fun j => crraUtility (V.σ j) with hF
  have hb : BestN F 2 (nums V plain z).1 (nums V plain z).2 j (a j) := hv.best j
  have hπ0 : F.π j 0 = 1 := by show (24 / 25 : ℝ) ^ (0 : ℕ) * 1 = 1; norm_num
  have hπ1 : F.π j 1 = 24 / 25 := by show (24 / 25 : ℝ) ^ (1 : ℕ) * 1 = 24 / 25; norm_num
  have hπ : ∀ n, 0 < F.π j n := fun n => by
    fin_cases n
    · exact hπ0 ▸ one_pos
    · show 0 < F.π j 1; rw [hπ1]; norm_num
  have ha1 : a j 1 = 0 := last_carries_none (by norm_num) (by norm_num) hπ hb fun n => by
    fin_cases n
    · exact fun h => by cases h
    · exact fun h => absurd (Option.some.inj h) (by decide)
  have hc0 : 0 < cons V z a j 0 := hb.2.1 0
  have hc1 : 0 < cons V z a j 1 := hb.2.1 1
  have key : ∀ b0, 0 ≤ b0 → 24 / 25 * (nums V plain z).1 1 * (b0 - a j 0) / cons V z a j 1 ^ 2
      ≤ (b0 - a j 0) / cons V z a j 0 ^ 2 := fun b0 hb0 => by
    have h1 := first_order (b := ![b0, 0]) (by norm_num) (by norm_num) hπ hb fun n => by
      refine ⟨by fin_cases n <;> simp [hb0], fun h => absurd h one_ne_zero⟩
    rw [Fin.sum_univ_two, hπ0, hπ1] at h1
    have d0 : dir F (nums V plain z).1 j (a j) ![b0, 0] 0 = -(b0 - a j 0) := by
      show (nums V plain z).1 0 * (V.x0 j * V.P.K0 - V.x0 j * V.P.K0) - (b0 - a j 0) = _; ring
    have d1 : dir F (nums V plain z).1 j (a j) ![b0, 0] 1 = (nums V plain z).1 1 * (b0 - a j 0) := by
      show (nums V plain z).1 1 * (b0 - a j 0) - (0 - a j 1) = _; rw [ha1]; ring
    rw [d0, d1] at h1
    have e0 : cN F (nums V plain z).1 (nums V plain z).2 j (a j) 0 ^ (-2 : ℝ)
        = (cons V z a j 0 ^ 2)⁻¹ := sq_inv hc0
    have e1 : cN F (nums V plain z).1 (nums V plain z).2 j (a j) 1 ^ (-2 : ℝ)
        = (cons V z a j 1 ^ 2)⁻¹ := sq_inv hc1
    rw [e0, e1] at h1
    rw [div_eq_mul_inv, div_eq_mul_inv, ← sub_nonpos]
    refine le_trans (le_of_eq ?_) h1
    ring
  have h0 := (hb.1 0).1
  have p0 := pow_pos hc0 2
  have p1 := pow_pos hc1 2
  have hle : 24 / 25 * (nums V plain z).1 1 * cons V z a j 0 ^ 2 ≤ cons V z a j 1 ^ 2 := by
    have := key (a j 0 + 1) (by linarith)
    rw [add_sub_cancel_left, mul_one, div_le_div_iff₀ p1 p0] at this
    linarith
  refine ⟨ha1, hle, fun hpos => le_antisymm ?_ hle⟩
  have := key 0 le_rfl
  rw [zero_sub, div_le_div_iff₀ p1 p0] at this
  nlinarith

/-- The numbers behind `slow_sign`: capital at the second date is between two
fifths and a half of the first, consumption hardly grows, and so the levy
decides whether wages today outrun wages tomorrow. -/
theorem slow_numbers {Y0 Y1 r0 i0 r1 K g R QW : ℝ} (hY0p : 0 < Y0) (hY4 : Y0 ≤ 4) (hY1p : 0 < Y1)
    (i1 : 0 ≤ i0) (i2 : i0 ≤ r0) (r0le : r0 ≤ 1 / 20 * Y0) (r1le : r1 ≤ 1 / 20 * Y1)
    (hKpos : 0 < K) (hg : 0 < g) (hg2 : g ^ 2 = 24 / 25 * R) (hR1 : 23 / 25 ≤ R)
    (hRK : R * K = 33 / 100 * Y1 + r1 + 23 / 25 * K)
    (hQW : QW = 7 / 10 * Y0 + (r0 - i0) + 23 / 25 * 64) (hup : K * (R + g) ≤ g * QW)
    (hlow : g * QW - 31 / 50 * Y1 ≤ K * (R + g)) (hhigh : K ≤ 32 → Y1 ≤ 17 / 20 * Y0)
    (hlow' : 128 / 5 ≤ K → 63 / 100 * Y0 ≤ Y1) :
    g * (37 / 100 * Y0) < 31 / 50 * Y1 ∧ 31 / 50 * Y1 < g * (31 / 50 * Y0) := by
  have g1 : 47 / 50 - 1 / 500 ≤ g := by nlinarith
  have hKhalf : K ≤ 32 := by
    have h2 : QW ≤ 1572 / 25 := by rw [hQW]; linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hg.le
    have h4 : R = 25 / 24 * g ^ 2 := by rw [hg2]; ring
    rw [h4] at hup
    have h5 : K * (25 / 24 * g + 1) ≤ 1572 / 25 := by
      refine le_of_mul_le_mul_left ?_ hg
      nlinarith
    nlinarith
  have hYhigh : Y1 ≤ 17 / 20 * Y0 := hhigh hKhalf
  have hKlow : 128 / 5 ≤ K := by
    have h2 : 1472 / 25 ≤ QW := by rw [hQW]; linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hg.le
    have h4 : K * (23 / 25 + g) ≥ 1472 / 25 * g - 7 / 2 := by
      have : K * (R + g) = 33 / 100 * Y1 + r1 + 23 / 25 * K + K * g := by rw [mul_add, mul_comm K R, hRK]
      linarith
    by_contra hlt
    push Not at hlt
    nlinarith
  have hYlow : 63 / 100 * Y0 ≤ Y1 := hlow' hKlow
  have g2 : g ≤ 1 := by
    have h2 : R ≤ 1 := by
      refine le_of_mul_le_mul_right ?_ hKpos
      rw [hRK]; linarith
    nlinarith
  constructor
  · have := mul_le_mul_of_nonneg_right g2 hY0p.le
    linarith
  · have := mul_le_mul_of_nonneg_right g1 hY0p.le
    linarith

/-- **Who votes decides which way the small owner goes (PROVED).** Take any
equilibrium of the two dates with the chain at both nodes. If the levy falls
on work, the small owner carries out less than a quarter of capital. If it
falls on claims, more than a quarter. -/
theorem slow_sign (hq : 1 / 2 ≤ r.quota) (hcont : ∀ j, Continuous fun x => r.weights x j)
    (hv : VoteEq (slowV r c) plain z a) (hn : ∀ n, VoteAt (slowV r c) z a n) :
    (z 0 2 = 0 → a 1 0 < 1 / 4 * z 0 0) ∧ (z 0 2 = 1 → 1 / 4 * z 0 0 < a 1 0) := by
  have b := slowD_base hq hcont
  set V := slowV r c with hV
  have hroot : V.tr.par 0 = none := rfl
  have hnext : V.tr.par 1 = some 0 := rfl
  have hα : V.prod.α = 33 / 100 := by show slowP.α = _; norm_num [slowP, scarceP, ordP]
  have hγ : V.prod.γ = 1 / 20 := by show slowP.γ = _; norm_num [slowP, scarceP, ordP]
  have hω : V.prod.ω = 31 / 50 := by
    show 1 - slowP.α - slowP.γ = _; norm_num [slowP, scarceP, ordP]
  have hδ : V.P.δ = 2 / 25 := by show slowP.δ = _; norm_num [slowP, scarceP, ordP]
  have hK0 : V.P.K0 = 64 := by show slowP.K0 = _; norm_num [slowP, scarceP, ordP, witY]
  have hk0 : kN V plain z 0 = 64 := hK0
  have hc0 : cap V z 0 = 1 / 4 := by
    show capTot slowP = _; simp [capTot, slowP, scarceP]
  -- the two nodes in numbers
  have h0 := hn 0
  have h1 := hn 1
  set K := z 0 0 with hK
  set C := z 0 1 with hC
  have hk1 : kN V plain z 1 = K := rfl
  have hc1 : cap V z 1 = C := rfl
  have hKpos : 0 < K := h1.owned.1
  have hCpos : 0 < C := h1.room
  set Y0 := outC slowP (1 / 4) 64 with hY0
  set Y1 := outC slowP C K with hY1
  have y0 : yN V plain z 0 = Y0 := by unfold yN; rw [hc0, hk0]; rfl
  have y1 : yN V plain z 1 = Y1 := rfl
  have hY0p : 0 < Y0 := y0 ▸ b.mreg.Y_pos h0.room h0.owned.1
  have hY1p : 0 < Y1 := b.mreg.Y_pos h1.room h1.owned.1
  have hY4 : Y0 ≤ 4 := slow_Y0
  set i0 := iN V plain z 0 with hi0
  set r0 := rnN V plain z 0 with hr0
  set r1 := rnN V plain z 1 with hr1
  obtain ⟨i1, i2, i3⟩ := h0.capacity
  rw [topUpN_zero _ _ _ rfl, add_zero] at i2
  have r0le : r0 ≤ 1 / 20 * Y0 := by
    have := rn_le b.mreg h0.room h0.owned.1
    rw [← y0, ← hγ]; exact this
  have r1le : r1 ≤ 1 / 20 * Y1 := by
    have := rn_le b.mreg h1.room h1.owned.1
    rw [← y1, ← hγ]; exact this
  have r1p : 0 ≤ r1 := h1.compute.1
  have hCeq : C = 1 / 5 + i0 / 100 := by
    have := i3 1 hnext
    rw [hc1, hc0] at this
    rw [this]
    show (1 - (1 / 5 : ℝ)) * (1 / 4) + i0 / 100 = _; norm_num
  have hC1 : 1 / 5 ≤ C := by rw [hCeq]; linarith [i1]
  have hC2 : C ≤ 1 / 4 := by rw [hCeq]; linarith [i2]
  set τ := z 0 2 with hτ
  have hτm : 0 ≤ τ ∧ τ ≤ 1 := hv.split_mem 0
  set Q := capI V plain z 0 with hQ
  have q0 : Q = (33 / 100 - τ * (1 / 4)) * Y0 + (r0 - i0) + 23 / 25 * 64 := by
    rw [hQ]; unfold capI; rw [y0, hk0, hα, hδ]
    show (33 / 100 - τ * (1 / 4)) * Y0 + (r0 - i0) + (1 - 2 / 25) * 64 = _; ring
  set W0 := wgN V plain z 0 with hW0
  have w0 : W0 = (31 / 50 - (1 - τ) * (1 / 4)) * Y0 := by
    rw [hW0]; unfold wgN; rw [y0, hω]; rfl
  set W1 := wgN V plain z 1 with hW1
  have w1 : W1 = 31 / 50 * Y1 := by
    rw [hW1]; unfold wgN; rw [y1, hω]
    show (31 / 50 - (1 - z 1 2) * 0) * Y1 = _; ring
  have hin1 : iN V plain z 1 = 0 := ite_eq_right fun ⟨k, hk⟩ => by
    fin_cases k
    · cases hk
    · exact absurd (Option.some.inj hk) (by decide)
  set R := (nums V plain z).1 1 with hR
  have hRK : R * K = 33 / 100 * Y1 + r1 + 23 / 25 * K := by
    have h2 : R * kN V plain z 1 = capI V plain z 1 := div_mul_cancel₀ _ h1.owned.1.ne'
    rw [hk1] at h2
    rw [h2]; unfold capI; rw [hin1, y1, hα, hδ, hk1]
    show (33 / 100 - z 1 2 * 0) * Y1 + (r1 - 0) + (1 - 2 / 25) * K = _; ring
  have hR1 : 23 / 25 ≤ R := by
    refine le_of_mul_le_mul_right ?_ hKpos
    rw [hRK]; linarith
  -- the common growth factor of consumption
  obtain ⟨g, hg, hg2⟩ : ∃ g, 0 < g ∧ g ^ 2 = 24 / 25 * R :=
    ⟨Real.sqrt (24 / 25 * R), Real.sqrt_pos.2 (by linarith), Real.sq_sqrt (by linarith)⟩
  have cons0 : ∀ j, cons V z a j 0 = V.x0 j * Q + V.ℓ j * W0 - a j 0 := fun j => by
    have h2 : (nums V plain z).1 0 * kN V plain z 0 = Q := div_mul_cancel₀ _ h0.owned.1.ne'
    rw [hk0] at h2
    show (nums V plain z).1 0 * (V.x0 j * V.P.K0) + V.ℓ j * W0 - a j 0 = _
    rw [hK0, ← h2]; ring
  have cons1 : ∀ j, cons V z a j 1 = R * a j 0 + V.ℓ j * W1 := fun j => by
    show R * a j 0 + V.ℓ j * W1 - a j 1 = _
    rw [(slow_euler hv j).1, sub_zero]
  have hp0 : ∀ j, 0 < cons V z a j 0 := fun j => (h0.saving j).2
  have hp1 : ∀ j, 0 < cons V z a j 1 := fun j => (h1.saving j).2
  have e1 : ∀ j, g * (V.x0 j * Q + V.ℓ j * W0 - a j 0) ≤ R * a j 0 + V.ℓ j * W1 := fun j => by
    have h2 := (slow_euler hv j).2.1
    rw [← cons0, ← cons1]
    refine le_of_sq_le_sq ?_ (hp1 j).le
    rw [mul_pow, hg2]; exact h2
  have e2 : ∀ j, 0 < a j 0 → R * a j 0 + V.ℓ j * W1 = g * (V.x0 j * Q + V.ℓ j * W0 - a j 0) :=
    fun j hj => by
      have h2 := (slow_euler hv j).2.2 hj
      refine le_antisymm ?_ (e1 j)
      rw [← cons0, ← cons1]
      refine le_of_sq_le_sq ?_ (mul_pos hg (hp0 j)).le
      rw [mul_pow, hg2]; exact h2.le
  have ha : ∀ j, 0 ≤ a j 0 := fun j => (h0.saving j).1
  have hsum : ∑ j, a j 0 = K := h0.carried.symm
  have hQp : 0 ≤ Q := by rw [q0]; nlinarith [hτm.2]
  have hW0p : 0 ≤ W0 := by rw [w0]; nlinarith [hτm.1]
  have hW1p : 0 ≤ W1 := by rw [w1]; linarith
  have hx1 : ∑ j, V.x0 j = 1 := b.x0_sum
  have hl1 : ∑ j, V.ℓ j = 1 := b.ℓ_sum
  have hQW : Q + W0 = 7 / 10 * Y0 + (r0 - i0) + 23 / 25 * 64 := by rw [q0, w0]; ring
  -- capital at the second date is between two fifths and a half of the first
  have hup : K * (R + g) ≤ g * (Q + W0) := by
    have h2 : ∀ j, a j 0 * (R + g) ≤ g * (V.x0 j * Q + V.ℓ j * W0) := fun j => by
      have h3 := mul_nonneg (b.ℓ_nonneg j) hW1p
      have h3' : 0 ≤ V.ℓ j * W1 := h3
      rcases (ha j).eq_or_lt with h4 | h4
      · rw [← h4, zero_mul]
        exact mul_nonneg hg.le (add_nonneg (mul_nonneg (b.x0_nonneg j) hQp)
          (mul_nonneg (b.ℓ_nonneg j) hW0p))
      · linarith [e2 j h4]
    have h3 := sum_le_sum fun j (_ : j ∈ univ) => h2 j
    rw [← sum_mul, hsum, ← mul_sum, sum_add_distrib, ← sum_mul, ← sum_mul, hx1, hl1] at h3
    linarith
  have hlow : g * (Q + W0) - W1 ≤ K * (R + g) := by
    have h3 := sum_le_sum fun j (_ : j ∈ univ) => e1 j
    rw [← mul_sum, sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul,
      ← mul_sum, ← sum_mul, hsum, hx1, hl1] at h3
    linarith
  have hsign := slow_numbers hY0p hY4 hY1p i1 i2 r0le r1le hKpos hg hg2 hR1 hRK hQW hup
    (by rw [← w1]; exact hlow) (slow_Y_high hCpos hC2 hKpos) (slow_Y_low hC1)
  have hs := share_sign (fun j => b.x0_nonneg j) (fun j => by fin_cases j <;> norm_num [hV, slowV, slowD]) hx1 hl1 ha hsum hKpos hQp
    hg (le_trans (by norm_num) hR1) e1 e2 (j := 1) (show (0 : ℝ) < 1 / 4 by norm_num)
    (show (1 : ℝ) / 4 < 3 / 4 by norm_num)
  refine ⟨fun h2 => hs.1 ?_, fun h2 => hs.2 ?_⟩
  · rw [w0, w1, h2]; linarith [hsign.1]
  · rw [w0, w1, h2]; linarith [hsign.2]

end Facts

/-! ### The two votes -/

section Votes

variable {r : VotingRulesOnMenu.VotingRule (Fin 2)} {c : ℝ} {z : Plan (Fin 2)} {a : Fin 2 → Fin 2 → ℝ}

/-- Shares at the first date. -/
theorem slow_first (j : Fin 2) : xN (slowV r c) plain z a 0 j = ![3 / 4, 1 / 4] j := by
  have hK0 : slowP.K0 = 64 := by norm_num [slowP, scarceP, ordP, witY]
  show ![3 / 4, 1 / 4] j * slowP.K0 / slowP.K0 = _
  rw [hK0]; ring

/-- Shares at the second date. -/
theorem slow_second (j : Fin 2) : xN (slowV r c) plain z a 1 j = a j 0 / z 0 0 := rfl

/-- **The equilibrium of the two dates, with its chain and its slopes.** -/
theorem slow_exists (hq : 1 / 2 ≤ r.quota) (hc : ∀ j, Continuous fun x => r.weights x j) :
    ∃ c z a, VoteEq (slowV r c) plain z a ∧ Slopes (slowV r c) plain z a ∧
      ∀ n, VoteAt (slowV r c) z a n := by
  obtain ⟨m0, M, c, ch, -, -, -, -, h⟩ := votes_on_every_tree (slowD_base hq hc) 0
  obtain ⟨hV, z, a, hv, hs, hr⟩ := h (Fin 2) (slowV r c) rfl rfl (slow_ok r c)
  exact ⟨c, z, a, hv, hs, vote_at hV hv hr⟩

theorem mu_pos (h : VoteAt (slowV r c) z a 0) (j : Fin 2) : 0 < mu (slowV r c) plain z a j 0 := by
  refine mul_pos ?_ (Real.rpow_pos_of_pos (h.saving j).2 _)
  show 0 < (24 / 25 : ℝ) ^ (0 : ℕ) * 1
  norm_num

/-- **The same economy, and who votes decides whether the small owner catches up
(PROVED).** The second household has a quarter of the claims and three quarters
of the labour, and the levy is a quarter of output at the first date.
When votes go by claims, the levy falls on work and the small owner's share
falls below a quarter. When votes go by work, the levy falls on claims and
the share rises above a quarter. Both are vote equilibria. -/
theorem vote_decides_share :
    (∃ c z a, VoteEq (slowV VotingRulesOnMenu.majorityRule c) plain z a ∧ z 0 2 = 0 ∧
      xN (slowV VotingRulesOnMenu.majorityRule c) plain z a 0 1 = 1 / 4 ∧
      xN (slowV VotingRulesOnMenu.majorityRule c) plain z a 1 1 < 1 / 4) ∧
    ∃ c z a, VoteEq (slowV workRule c) plain z a ∧ z 0 2 = 1 ∧
      xN (slowV workRule c) plain z a 0 1 = 1 / 4 ∧
      1 / 4 < xN (slowV workRule c) plain z a 1 1 := by
  have hc1 : ∀ j, Continuous fun x => (VotingRulesOnMenu.majorityRule (I := Fin 2)).weights x j :=
    fun j => continuous_apply j
  have hc2 : ∀ j, Continuous fun x => workRule.weights x j := fun _ => continuous_const
  constructor
  · obtain ⟨c, z, a, hv, hs, hn⟩ := slow_exists (r := VotingRulesOnMenu.majorityRule) le_rfl hc1
    have h1 : z 0 2 = 0 := hs.split_down 0 {0} (by
      unfold VotingPower.Decisive VotingPower.weight
      show 1 / 2 * ∑ i, xN (slowV VotingRulesOnMenu.majorityRule c) plain z a 0 i
        < ∑ i ∈ {0}, xN (slowV VotingRulesOnMenu.majorityRule c) plain z a 0 i
      simp only [slow_first, sum_singleton, Fin.sum_univ_two]; norm_num) fun i hi => by
      rw [mem_singleton.1 hi]
      refine mul_neg_of_pos_of_neg (mu_pos (hn 0) 0) ?_
      rw [slow_first]
      show (1 / 4 : ℝ) - 3 / 4 < 0; norm_num
    refine ⟨c, z, a, hv, h1, slow_first 1, ?_⟩
    rw [slow_second, div_lt_iff₀ (show 0 < z 0 0 from (hn 1).owned.1)]
    exact (slow_sign le_rfl hc1 hv hn).1 h1
  · obtain ⟨c, z, a, hv, hs, hn⟩ := slow_exists (r := workRule) le_rfl hc2
    have h1 : z 0 2 = 1 := hs.split_up 0 {1} (by
      unfold VotingPower.Decisive VotingPower.weight
      show 1 / 2 * ∑ i, ![1 / 4, 3 / 4] i < ∑ i ∈ {1}, (![1 / 4, 3 / 4] : Fin 2 → ℝ) i
      simp only [sum_singleton, Fin.sum_univ_two]; norm_num) fun i hi => by
      rw [mem_singleton.1 hi]
      refine mul_pos (mu_pos (hn 0) 1) ?_
      rw [slow_first]
      show (0 : ℝ) < 3 / 4 - 1 / 4; norm_num
    refine ⟨c, z, a, hv, h1, slow_first 1, ?_⟩
    rw [slow_second, lt_div_iff₀ (show 0 < z 0 0 from (hn 1).owned.1)]
    exact (slow_sign le_rfl hc2 hv hn).2 h1

/-- **NEGATIVE: earning more from work than one's share of claims is not enough.**
In the vote by claims the small owner's part of net wages is above its share
of claims, and its share falls all the same. What it consumes beyond its
share has to be counted, as in `share_grows_iff`. -/
theorem wages_alone_NEGATIVE :
    ∃ c z a, VoteEq (slowV VotingRulesOnMenu.majorityRule c) plain z a ∧
      0 < wgN (slowV VotingRulesOnMenu.majorityRule c) plain z 0
        * ((slowV VotingRulesOnMenu.majorityRule c).ℓ 1
          - xN (slowV VotingRulesOnMenu.majorityRule c) plain z a 0 1) ∧
      xN (slowV VotingRulesOnMenu.majorityRule c) plain z a 1 1
        < xN (slowV VotingRulesOnMenu.majorityRule c) plain z a 0 1 := by
  have hc1 : ∀ j, Continuous fun x => (VotingRulesOnMenu.majorityRule (I := Fin 2)).weights x j :=
    fun j => continuous_apply j
  obtain ⟨c, z, a, hv, hs, hn⟩ := slow_exists (r := VotingRulesOnMenu.majorityRule) le_rfl hc1
  have h1 : z 0 2 = 0 := hs.split_down 0 {0} (by
    unfold VotingPower.Decisive VotingPower.weight
    show 1 / 2 * ∑ i, xN (slowV VotingRulesOnMenu.majorityRule c) plain z a 0 i
      < ∑ i ∈ {0}, xN (slowV VotingRulesOnMenu.majorityRule c) plain z a 0 i
    simp only [slow_first, sum_singleton, Fin.sum_univ_two]; norm_num) fun i hi => by
    rw [mem_singleton.1 hi]
    refine mul_neg_of_pos_of_neg (mu_pos (hn 0) 0) ?_
    rw [slow_first]
    show (1 / 4 : ℝ) - 3 / 4 < 0; norm_num
  refine ⟨c, z, a, hv, mul_pos (hn 0).covers.2 ?_, ?_⟩
  · rw [slow_first]
    show (0 : ℝ) < 3 / 4 - 1 / 4; norm_num
  · rw [slow_first, slow_second, div_lt_iff₀ (show 0 < z 0 0 from (hn 1).owned.1)]
    exact (slow_sign le_rfl hc1 hv hn).1 h1

end Votes

end Economy

end CompleteLoopAmendShare

#print axioms CompleteLoopAmendShare.next_share
#print axioms CompleteLoopAmendShare.share_grows_iff
#print axioms CompleteLoopAmendShare.shares_toward_labour
#print axioms CompleteLoopAmendShare.small_owner_falls
#print axioms CompleteLoopAmendShare.share_sign
#print axioms CompleteLoopAmendShare.slowP_regular
#print axioms CompleteLoopAmendShare.slowD_base
#print axioms CompleteLoopAmendShare.slow_ok
#print axioms CompleteLoopAmendShare.pow_scale
#print axioms CompleteLoopAmendShare.half_quarter
#print axioms CompleteLoopAmendShare.two_fifths_half
#print axioms CompleteLoopAmendShare.slow_theta
#print axioms CompleteLoopAmendShare.slow_bse
#print axioms CompleteLoopAmendShare.slow_Y
#print axioms CompleteLoopAmendShare.slow_Y0
#print axioms CompleteLoopAmendShare.slow_Y_high
#print axioms CompleteLoopAmendShare.slow_Y_low
#print axioms CompleteLoopAmendShare.sq_inv
#print axioms CompleteLoopAmendShare.slow_euler
#print axioms CompleteLoopAmendShare.slow_numbers
#print axioms CompleteLoopAmendShare.slow_sign
#print axioms CompleteLoopAmendShare.slow_first
#print axioms CompleteLoopAmendShare.slow_second
#print axioms CompleteLoopAmendShare.slow_exists
#print axioms CompleteLoopAmendShare.mu_pos
#print axioms CompleteLoopAmendShare.vote_decides_share
#print axioms CompleteLoopAmendShare.wages_alone_NEGATIVE
