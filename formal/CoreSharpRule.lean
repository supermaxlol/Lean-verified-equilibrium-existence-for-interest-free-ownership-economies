/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteTreeWitness
import CompleteLoopVoteTreeChain

/-!
# A rule that reads output can leave no equilibrium

Three dates and one household that takes prices as given. It works, owns all claims, and starts with little capital.
Financing at the second date is open exactly when output there is at least a standard. The household knows the
rule.

## NEGATIVE, an exact example

- `sharp_rule_NEGATIVE`: at the standard `10.4` there is no equilibrium. With financing held open there is one, and in every one
  output at the second date is below `10.4`, so the rule would shut it. With financing held shut there is one,
  and in every one output is at least `10.4`, so the rule would open it. Output exactly at the standard counts
  as open, and is covered.

Why: whoever expects to be shut out tomorrow saves more today.

- `open_low`, `shut_high`: less than, and at least, `0.4225` of capital is carried into the second date. Both hold for every
  equilibrium, from the first-order inequalities of the best plan (`foc`). No plan is computed.

The numbers: wear `0.08` a year, patience `0.96`, curvature three, capital's share `3/8`, compute's `1/4`. Output less the running cost
of compute is `12 √K`. There is no levy and compute is never short.

## Limits

- The start is far below a steady state (capital `0.09`), so capital grows fast. How near to a steady state such an
  example can be is not studied.
- Three dates. The same with no last date is **OPEN**.
- The gate is open or shut. A gate that opens in part, or by chance, may have an equilibrium. **OPEN** (`CoreBackingRule`).
- With a low standard the problem goes away: `CoreBackingRule.low_standard`.

**Built on.** `CompleteLoopVoteTreeRange.votes_on_every_tree`, `CompleteLoopVoteTreeHouse.first_order`,
`CompleteLoopVoteMarket.fixedL`.
-/

namespace CoreSharpRule

open Finset
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopTree
  CompleteLoopVoteTreeHouse CompleteLoopVoteMarket CompleteLoopVoteEconomy CompleteLoopVoteTree
  CompleteLoopVoteTreeRange CompleteLoopNodeRange CompleteLoopVoteTreeChain CompleteLoopJoins
  CompleteLoopRationed CrraGeneralSigma

/-- Technology: output less the running cost of compute is `12 √K`, wear is `0.08` a year, patience `0.96`. -/
noncomputable def P : CanonicalPrimitives (Fin 1) (Fin 1) (Fin 1) where
  β := fun _ => 24 / 25
  A := 8
  α := 3 / 8
  γ := 1 / 4
  δ := 2 / 25
  lam := 1
  Lbar := 1
  K0 := 9 / 100
  x0 := fun _ => 1
  q := fun _ => 1 / 4
  a := fun _ => 1
  cap := fun _ => 200
  retainedRate := 0
  floorRate := 0

theorem P_regular : Regular P where
  β_pos := fun i => by norm_num [P]
  A_pos := by norm_num [P]
  α_pos := by norm_num [P]
  α_lt_one := by norm_num [P]
  δ_le_one := by norm_num [P]
  K0_pos := by norm_num [P]
  x0_pos := fun i => by norm_num [P]
  x0_sum := by norm_num [P]
  Lbar_pos := by norm_num [P]
  γ_pos := by norm_num [P]
  γ_lt_one := by norm_num [P]
  unitCost_pos := by norm_num [P, JointComputeFactorChoice.unitCost]
  cap_nonneg := fun _ => by norm_num [P]
  cap_pos := by norm_num [P]

/-- One household that owns everything and works, curvature three. -/
noncomputable def D : VData (Fin 1) (Fin 1) (Fin 1) where
  P := P
  x0 := fun _ => 1
  σ := fun _ => 3
  ℓ := fun _ => 1
  prod := fixedL P
  work := fun _ _ _ => 0
  dc := 1 / 5
  bc := 1
  tlo := 0
  thi := 1
  rule := VotingRulesOnMenu.majorityRule

theorem D_base : VoteBase D 0 where
  reg := P_regular
  mreg := fixedL_reg P_regular (by norm_num [P])
  top := fixedL_top P_regular (by norm_num [P])
  β_lt_one := fun _ => by norm_num [D, P]
  σ_gt_one := fun _ => by norm_num [D]
  ℓ_nonneg := fun _ => by norm_num [D]
  ℓ_sum := by simp [D]
  δ_pos := by norm_num [D, P]
  δ_lt_one := by norm_num [D, P]
  lbar_nonneg := le_rfl
  tlo_nonneg := le_rfl
  tlo_le := by norm_num [D]
  thi_le_one := le_rfl
  cap_ok := by norm_num [D, fixedL, P]
  wage_ok := by norm_num [D, fixedL, P]
  x0_nonneg := fun _ => by norm_num [D]
  able := fun _ => .inl (by norm_num [D])
  x0_sum := by simp [D]
  work_nonneg := fun _ _ _ _ _ => le_rfl
  work_sum := fun C K _ _ => by
    show ∑ _j : Fin 1, (0 : ℝ) = (1 - P.α - P.γ - (1 - P.α - P.γ)) * _
    simp
  dc_nonneg := by norm_num [D]
  dc_lt_one := by norm_num [D]
  bc_pos := by norm_num [D]
  quota := CompleteLoopVoteTreeWitness.yearD_base.quota
  weights_cont := fun j => by
    show Continuous fun x : Fin 1 → ℝ => VotingRulesOnMenu.majorityRule.weights x j
    exact continuous_apply j

/-! ## Output in numbers -/

theorem uc_P : uc P = 1 / 4 := by simp [uc, P, JointComputeFactorChoice.unitCost]

theorem compute_eq {K : ℝ} (hK : 0 < K) : computeAt P K = outY P K := by
  have h := CompleteLoopComputeRent.share_demand P_regular hK
  rw [uc_P] at h
  have : P.γ = 1 / 4 := rfl
  rw [this] at h
  linarith

theorem out_eq {K : ℝ} (hK : 0 < K) : outY P K = 16 * √K := by
  have h1 : (0 : ℝ) < 8 * K ^ (3 / 8 : ℝ) := by positivity
  -- with `γ` equal to the unit cost, output is the power `4 / 3` of the base
  have h2 : outY P K = (8 * K ^ (3 / 8 : ℝ)) ^ (4 / 3 : ℝ) := by
    have hb : FirmOptimalComputeDemand.base P.A P.α P.γ K P.Lbar = 8 * K ^ (3 / 8 : ℝ) := by
      unfold FirmOptimalComputeDemand.base; simp [P]
    have h3 : outY P K = 8 * K ^ (3 / 8 : ℝ) * outY P K ^ (1 / 4 : ℝ) := by
      have h4 : outY P K = FirmOptimalComputeDemand.base P.A P.α P.γ K P.Lbar * computeAt P K ^ P.γ := rfl
      rw [hb, compute_eq hK] at h4
      exact h4
    have hY : 0 < outY P K := by rw [← compute_eq hK]; exact computeAt_pos P_regular hK
    have h5 : outY P K ^ (3 / 4 : ℝ) = 8 * K ^ (3 / 8 : ℝ) := by
      have h6 : outY P K ^ (3 / 4 : ℝ) * outY P K ^ (1 / 4 : ℝ) = outY P K := by
        rw [← Real.rpow_add hY]; norm_num
      have h7 : 0 < outY P K ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hY _
      exact mul_right_cancel₀ h7.ne' (h6.trans h3)
    rw [← h5, ← Real.rpow_mul hY.le]; norm_num
  rw [h2, Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hK.le, Real.sqrt_eq_rpow]
  have h8 : (8 : ℝ) ^ (4 / 3 : ℝ) = 16 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [h8]; norm_num

/-! ## Three dates -/

/-- Three dates in a row. -/
def line : CompleteLoopTree.Tree (Fin 3) where
  par := ![none, some 0, some 1]
  rank := fun n => n
  rank_par := by decide
  rank_root := by decide

/-- **The economy when financing at the second date is open (`g = 1`) or shut (`g = 0`).** -/
noncomputable def V (g c : ℝ) : VTree (Fin 3) (Fin 1) (Fin 1) (Fin 1) :=
  { D with
    tr := line
    lam := fun _ => 0
    kap := ![1, g, 1]
    pr := fun _ => 1
    cl := fun _ => c }

/-- What there is to share out at capital `K`: output less the running cost of compute, and what is
left of capital. -/
noncomputable def res (K : ℝ) : ℝ := 12 * √K + 23 / 25 * K

theorem res_mono {K K' : ℝ} (h : K ≤ K') : res K ≤ res K' := by
  unfold res; linarith [Real.sqrt_le_sqrt h]

/-- The return on a claim at capital `K`. -/
noncomputable def ret (K : ℝ) : ℝ := 6 / √K + 23 / 25

section Eq

variable {g c : ℝ} {z : Plan (Fin 3)} {a : Fin 1 → Fin 3 → ℝ}

/-- Numbers at a node with capital above zero and more compute than anybody needs. -/
theorem node_nums {n : Fin 3} (hc : c ≤ 128) (hK : 0 < kN (V g c) plain z n)
    (hC : 16 * √(kN (V g c) plain z n) ≤ cap (V g c) z n) (h1 : 0 < cap (V g c) z n)
    (hC' : Inner (V g c) n → 160 ≤ cap (V g c) z n) :
    iN (V g c) plain z n = 0 ∧ yN (V g c) plain z n = 16 * √(kN (V g c) plain z n) ∧
    (nums (V g c) plain z).1 n = ret (kN (V g c) plain z n) ∧
    (nums (V g c) plain z).2 0 n = 6 * √(kN (V g c) plain z n) := by
  set K := kN (V g c) plain z n with hKd
  set C := cap (V g c) z n with hCd
  have hCpos : 0 < C := h1
  have hD : computeAt P K ≤ C := by rw [compute_eq hK, out_eq hK]; exact hC
  have hr : rnN (V g c) plain z n = 0 := rentC_slack P_regular (by norm_num [P]) hCpos hK hD
  have hy : yN (V g c) plain z n = 16 * √K := by
    show outC P C K = _
    rw [← out_eq hK]
    exact min_eq_left (by
      have h3 : outY P K = bse P K * computeAt P K ^ P.γ := rfl
      rw [h3]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (computeAt_pos P_regular hK).le hD
        (by norm_num [P])) (bse_pos P_regular hK).le)
  have hb : Inner (V g c) n → baseN (V g c) z n = 0 := fun hi => by
    show (1 : ℝ) * max 0 (c - (1 - 1 / 5) * C) = 0
    rw [max_eq_left (by linarith [hC' hi]), mul_zero]
  have ht : topN (V g c) plain z n = 0 := by
    unfold topN
    rw [topUpN_zero _ _ _ rfl, add_zero, hr]
    exact min_eq_left (mul_nonneg (by norm_num [V, D]) (le_max_left _ _))
  have hi : iN (V g c) plain z n = 0 := by
    unfold iN spN
    split_ifs with h
    · rw [hb h, ht]; ring
    · rfl
  have hs : 0 < √K := Real.sqrt_pos.2 hK
  refine ⟨hi, hy, ?_, ?_⟩
  · show capI (V g c) plain z n / K = _
    unfold capI
    rw [hr, hi, hy, ← hKd]
    show ((3 / 8 - z n 2 * 0) * (16 * √K) + (0 - 0) + (1 - 2 / 25) * K) / K = _
    unfold ret
    have h3 : K = √K * √K := (Real.mul_self_sqrt hK.le).symm
    rw [div_eq_iff hK.ne', add_mul, div_mul_eq_mul_div, eq_comm]
    have : 6 * K / √K = 6 * √K := by
      rw [div_eq_iff hs.ne']; nlinarith
    rw [this]; ring
  · show (1 : ℝ) * wgN (V g c) plain z n = _
    unfold wgN
    rw [hy]
    show 1 * ((1 - 3 / 8 - 1 / 4 - (1 - z n 2) * 0) * (16 * √K)) = _
    ring

/-- What the household eats at a node. -/
noncomputable def ce (g c : ℝ) (z : Plan (Fin 3)) (a : Fin 1 → Fin 3 → ℝ) (n : Fin 3) : ℝ :=
  cN (frame (V g c) fun j => crraUtility ((V g c).σ j)) (nums (V g c) plain z).1
    (nums (V g c) plain z).2 0 (a 0) n

theorem ret_mul {K : ℝ} (hK : 0 < K) : ret K * K = 6 * √K + 23 / 25 * K := by
  have hs : 0 < √K := Real.sqrt_pos.2 hK
  have h3 : √K * √K = K := Real.mul_self_sqrt hK.le
  have : 6 / √K * K = 6 * √K := by rw [div_mul_eq_mul_div, div_eq_iff hs.ne']; nlinarith
  unfold ret; rw [add_mul, this]

/-- At a node with enough compute the household shares out `res K` between eating and carrying on. -/
theorem eat_eq {n : Fin 3} (hc : c ≤ 128) (hK : 0 < kN (V g c) plain z n)
    (hC : 16 * √(kN (V g c) plain z n) ≤ cap (V g c) z n) (h1 : 0 < cap (V g c) z n)
    (hC' : Inner (V g c) n → 160 ≤ cap (V g c) z n)
    (ho : ain (frame (V g c) fun j => crraUtility ((V g c).σ j)) 0 (a 0) n = kN (V g c) plain z n) :
    ce g c z a n = res (kN (V g c) plain z n) - a 0 n := by
  obtain ⟨-, -, h2, h3⟩ := node_nums hc hK hC h1 hC'
  unfold ce cN
  rw [h2, h3, ho, ret_mul hK]
  unfold res; ring

/-- Without capital there is nothing to eat. -/
theorem eat_none {n : Fin 3} (hK : kN (V g c) plain z n = 0) (ha : 0 ≤ a 0 n)
    (ho : ain (frame (V g c) fun j => crraUtility ((V g c).σ j)) 0 (a 0) n = kN (V g c) plain z n) :
    ce g c z a n ≤ 0 := by
  have h1 : outY P 0 = 0 := by
    unfold outY FirmOptimalComputeDemand.base
    simp [P]
  have h2 : yN (V g c) plain z n ≤ 0 := by
    unfold yN; rw [hK]
    exact (min_le_left _ _).trans h1.le
  have h3 : (nums (V g c) plain z).2 0 n = 3 / 8 * yN (V g c) plain z n := by
    show (1 : ℝ) * wgN (V g c) plain z n = _
    unfold wgN
    show 1 * ((1 - 3 / 8 - 1 / 4 - (1 - z n 2) * 0) * _) = _
    ring
  unfold ce cN
  rw [ho, hK, h3]
  linarith

/-- **The path in numbers.** `x` is carried out of the first date, `y` out of the second, and nothing
out of the last. -/
theorem path_eq (hc : c ≤ 128) (hv : VoteEq (V g c) plain z a) :
    0 < a 0 0 ∧ 0 < a 0 1 ∧ a 0 2 = 0 ∧ kN (V g c) plain z 1 = a 0 0 ∧ kN (V g c) plain z 2 = a 0 1 ∧
    ce g c z a 0 = res (9 / 100) - a 0 0 ∧ ce g c z a 1 = res (a 0 0) - a 0 1 ∧
    ce g c z a 2 = res (a 0 1) ∧ (nums (V g c) plain z).1 1 = ret (a 0 0) ∧
    (nums (V g c) plain z).1 2 = ret (a 0 1) ∧ yN (V g c) plain z 1 = 16 * √(a 0 0) ∧
    ∀ n, 0 < ce g c z a n := by
  have hpos : ∀ n, 0 < ce g c z a n := (hv.best 0).2.1
  have hge : ∀ n, 0 ≤ a 0 n := fun n => ((hv.best 0).1 n).1
  have k0 : kN (V g c) plain z 0 = 9 / 100 := rfl
  have k1 : kN (V g c) plain z 1 = a 0 0 := by
    show z 0 0 = _
    rw [hv.clear 0, Fin.sum_univ_one]
  have k2 : kN (V g c) plain z 2 = a 0 1 := by
    show z 1 0 = _
    rw [hv.clear 1, Fin.sum_univ_one]
  have i0 : Inner (V g c) 0 := ⟨1, rfl⟩
  have i1 : Inner (V g c) 1 := ⟨2, rfl⟩
  have c0 : cap (V g c) z 0 = 200 := by
    show ∑ _j : Fin 1, (200 : ℝ) = 200
    simp
  have s0 : √(9 / 100 : ℝ) = 3 / 10 := by
    rw [show (9 / 100 : ℝ) = (3 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq : ∀ {x b : ℝ}, 0 ≤ b → x ≤ b ^ 2 → √x ≤ b := fun hb h => (Real.sqrt_le_left hb).2 h
  have e0 := eat_eq (g := g) (z := z) (a := a) (n := 0) hc (by rw [k0]; norm_num)
    (by rw [k0, c0, s0]; norm_num) (by rw [c0]; norm_num) (fun _ => by rw [c0]; norm_num)
    (show (1 : ℝ) * (9 / 100) = _ by rw [k0, one_mul])
  rw [k0] at e0
  have n0 := node_nums (g := g) (z := z) (n := 0) hc (by rw [k0]; norm_num)
    (by rw [k0, c0, s0]; norm_num) (by rw [c0]; norm_num) (fun _ => by rw [c0]; norm_num)
  have hb0 : (iN (V g c) plain z 0) = 0 := n0.1
  have c1 : cap (V g c) z 1 = 160 := by
    show z 0 1 = _
    rw [hv.build 0]
    unfold capOut
    rw [ite_eq_left i0, hb0, c0]
    show (1 - 1 / 5) * 200 + 0 / 1 = (160 : ℝ)
    norm_num
  have hx4 : a 0 0 ≤ 4 := by
    have := hpos 0
    rw [e0] at this
    unfold res at this
    rw [s0] at this
    linarith
  have hx : 0 < a 0 0 := by
    refine (hge 0).lt_of_ne fun h => ?_
    exact absurd (eat_none (g := g) (c := c) (z := z) (a := a) (n := 1) (by rw [k1, ← h]) (hge 1)
      (show a 0 0 = _ from k1.symm)) (not_le.2 (hpos 1))
  have q1 : 16 * √(kN (V g c) plain z 1) ≤ cap (V g c) z 1 := by
    rw [k1, c1]; linarith [hsq (b := 2) (by norm_num) (by linarith : a 0 0 ≤ 2 ^ 2)]
  have e1 := eat_eq (g := g) (z := z) (a := a) (n := 1) hc (by rw [k1]; exact hx) q1
    (by rw [c1]; norm_num) (fun _ => c1.ge) (show a 0 0 = _ from k1.symm)
  have n1 := node_nums (g := g) (z := z) (n := 1) hc (by rw [k1]; exact hx) q1
    (by rw [c1]; norm_num) (fun _ => c1.ge)
  rw [k1] at e1 n1
  have c2 : cap (V g c) z 2 = 128 := by
    show z 1 1 = _
    rw [hv.build 1]
    unfold capOut
    rw [ite_eq_left i1, n1.1, c1]
    show (1 - 1 / 5) * 160 + 0 / 1 = (128 : ℝ)
    norm_num
  have hy28 : a 0 1 ≤ 36 := by
    have h1 := hpos 1
    rw [e1] at h1
    have h2 := res_mono hx4
    have h3 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    unfold res at h1 h2
    rw [h3] at h2
    linarith
  have hy : 0 < a 0 1 := by
    refine (hge 1).lt_of_ne fun h => ?_
    exact absurd (eat_none (g := g) (c := c) (z := z) (a := a) (n := 2) (by rw [k2, ← h]) (hge 2)
      (show a 0 1 = _ from k2.symm)) (not_le.2 (hpos 2))
  have q2 : 16 * √(kN (V g c) plain z 2) ≤ cap (V g c) z 2 := by
    rw [k2, c2]; linarith [hsq (b := 6) (by norm_num) (by linarith : a 0 1 ≤ 6 ^ 2)]
  have i2 : ¬ Inner (V g c) 2 := by
    rintro ⟨k, hk⟩
    have h : ∀ k, line.par k ≠ some 2 := by decide
    exact h k hk
  have e2 := eat_eq (g := g) (z := z) (a := a) (n := 2) hc (by rw [k2]; exact hy) q2
    (by rw [c2]; norm_num) (fun h => absurd h i2) (show a 0 1 = _ from k2.symm)
  have n2 := node_nums (g := g) (z := z) (n := 2) hc (by rw [k2]; exact hy) q2
    (by rw [c2]; norm_num) (fun h => absurd h i2)
  rw [k2] at e2 n2
  -- nothing is carried out of the last date
  have hlast : a 0 2 = 0 := by
    have hb : Limits (frame (V g c) fun j => crraUtility ((V g c).σ j)) 0
        (Function.update (a 0) 2 0) := by
      intro n
      have h := (hv.best 0).1 n
      fin_cases n
      · exact h
      · exact h
      · exact ⟨le_rfl, fun _ => mul_nonneg (by norm_num [frame, V, D, P]) (hge 1)⟩
    have h := first_order (σ := (V g c).σ 0) (by norm_num [V, D]) (by norm_num [V, D])
      (fun n => by
        show 0 < (24 / 25 : ℝ) ^ _ * 1
        positivity) (hv.best 0) hb
    rw [Fin.sum_univ_three] at h
    have d0 : dir (frame (V g c) fun j => crraUtility ((V g c).σ j)) (nums (V g c) plain z).1 0 (a 0)
        (Function.update (a 0) 2 0) 0 = 0 := by
      show _ * ((1 : ℝ) * (9 / 100) - 1 * (9 / 100)) - (a 0 0 - a 0 0) = 0
      ring
    have d1 : dir (frame (V g c) fun j => crraUtility ((V g c).σ j)) (nums (V g c) plain z).1 0 (a 0)
        (Function.update (a 0) 2 0) 1 = 0 := by
      show _ * (a 0 0 - a 0 0) - (a 0 1 - a 0 1) = 0
      ring
    have d2 : dir (frame (V g c) fun j => crraUtility ((V g c).σ j)) (nums (V g c) plain z).1 0 (a 0)
        (Function.update (a 0) 2 0) 2 = a 0 2 := by
      show _ * (a 0 1 - a 0 1) - (0 - a 0 2) = a 0 2
      ring
    rw [d0, d1, d2, mul_zero, mul_zero, mul_zero, mul_zero, zero_add, zero_add] at h
    have h1 : 0 < (frame (V g c) fun j => crraUtility ((V g c).σ j)).π 0 2
        * ce g c z a 2 ^ (-(V g c).σ 0) :=
      mul_pos (by show 0 < (24 / 25 : ℝ) ^ _ * 1; positivity) (Real.rpow_pos_of_pos (hpos 2) _)
    rw [← mul_assoc] at h
    exact le_antisymm (nonpos_of_mul_nonpos_right h h1) (hge 2)
  rw [hlast, sub_zero] at e2
  exact ⟨hx, hy, hlast, k1, k2, e0, e1, e2, n1.2.2.1, n2.2.2.1, n1.2.1, hpos⟩

/-- The first-order inequality in numbers, for a rival plan `b` that keeps the limits. -/
theorem foc (hc : c ≤ 128) (hv : VoteEq (V g c) plain z a) {b0 b1 : ℝ}
    (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1) (hg : g = 0 → b1 ≤ 23 / 25 * b0) :
    -(b0 - a 0 0) / ce g c z a 0 ^ 3
      + 24 / 25 * ((ret (a 0 0) * (b0 - a 0 0) - (b1 - a 0 1)) / ce g c z a 1 ^ 3)
      + 576 / 625 * (ret (a 0 1) * (b1 - a 0 1) / ce g c z a 2 ^ 3) ≤ 0 := by
  obtain ⟨-, -, h2, -, -, -, -, -, r1, r2, -, hpos⟩ := path_eq hc hv
  have hb : Limits (frame (V g c) fun j => crraUtility ((V g c).σ j)) 0 ![b0, b1, 0] := by
    intro n
    fin_cases n
    · exact ⟨hb0, fun h => absurd (show (1 : ℝ) = 0 from h) one_ne_zero⟩
    · refine ⟨hb1, fun h => ?_⟩
      show b1 ≤ (1 - 2 / 25) * b0
      linarith [hg h]
    · exact ⟨le_rfl, fun h => absurd (show (1 : ℝ) = 0 from h) one_ne_zero⟩
  have h := first_order (σ := (V g c).σ 0) (by norm_num [V, D]) (by norm_num [V, D])
    (fun n => by
      show 0 < (24 / 25 : ℝ) ^ _ * 1
      positivity) (hv.best 0) hb
  rw [Fin.sum_univ_three] at h
  have d0 : dir (frame (V g c) fun j => crraUtility ((V g c).σ j)) (nums (V g c) plain z).1 0 (a 0)
      ![b0, b1, 0] 0 = -(b0 - a 0 0) := by
    show _ * ((1 : ℝ) * (9 / 100) - 1 * (9 / 100)) - (b0 - a 0 0) = _
    ring
  have d1 : dir (frame (V g c) fun j => crraUtility ((V g c).σ j)) (nums (V g c) plain z).1 0 (a 0)
      ![b0, b1, 0] 1 = ret (a 0 0) * (b0 - a 0 0) - (b1 - a 0 1) := by
    rw [← r1]; rfl
  have d2 : dir (frame (V g c) fun j => crraUtility ((V g c).σ j)) (nums (V g c) plain z).1 0 (a 0)
      ![b0, b1, 0] 2 = ret (a 0 1) * (b1 - a 0 1) := by
    show (nums (V g c) plain z).1 2 * (b1 - a 0 1) - (0 - a 0 2) = _
    rw [r2, h2]; ring
  have p : ∀ n, ce g c z a n ^ (-(V g c).σ 0) = (ce g c z a n ^ 3)⁻¹ := fun n => by
    show ce g c z a n ^ (-(3 : ℝ)) = _
    rw [Real.rpow_neg (hpos n).le]; norm_cast
  rw [d0, d1, d2] at h
  change ((24 / 25 : ℝ) ^ 0 * 1) * (ce g c z a 0 ^ (-(V g c).σ 0) * _)
    + ((24 / 25 : ℝ) ^ 1 * 1) * (ce g c z a 1 ^ (-(V g c).σ 0) * _)
    + ((24 / 25 : ℝ) ^ 2 * 1) * (ce g c z a 2 ^ (-(V g c).σ 0) * _) ≤ 0 at h
  rw [p, p, p] at h
  refine le_trans (le_of_eq ?_) h
  simp only [div_eq_mul_inv]; ring

theorem sqrt_ge {x b : ℝ} (_hb : 0 ≤ b) (h : b ^ 2 ≤ x) : b ≤ √x := Real.le_sqrt_of_sq_le h

theorem ret_le {x b : ℝ} (hb : 0 < b) (h : b ^ 2 ≤ x) : ret x ≤ 6 / b + 23 / 25 := by
  unfold ret
  have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 6) hb (sqrt_ge hb.le h)
  linarith

theorem ret_ge {x b : ℝ} (hx : 0 < x) (hb : 0 ≤ b) (h : x ≤ b ^ 2) : 6 / b + 23 / 25 ≤ ret x := by
  unfold ret
  have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 6) (Real.sqrt_pos.2 hx)
    ((Real.sqrt_le_left hb).2 h)
  linarith

/-- **Financing open at the second date: less than `169 / 400` is carried there (PROVED).** -/
theorem open_low (hc : c ≤ 128) (hv : VoteEq (V 1 c) plain z a) : a 0 0 < 169 / 400 := by
  by_contra hno
  push Not at hno
  obtain ⟨hx, hy, -, -, -, e0, e1, e2, -, -, -, hpos⟩ := path_eq hc hv
  have p0 := hpos 0
  have p1 := hpos 1
  have p2 := hpos 2
  have s0 : √(9 / 100 : ℝ) = 3 / 10 := by
    rw [show (9 / 100 : ℝ) = (3 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have f0 : ce 1 c z a 0 ≤ 3261 / 1000 := by
    rw [e0]; unfold res; rw [s0]; linarith
  -- carrying a little less out of the first date
  have h1 := foc (b0 := a 0 0 / 2) (b1 := a 0 1) hc hv (by linarith) hy.le (by norm_num)
  have h2 := foc (b0 := a 0 0) (b1 := a 0 1 / 2) hc hv hx.le (by linarith) (by norm_num)
  have g1 : ce 1 c z a 1 ^ 3 ≤ 24 / 25 * ret (a 0 0) * ce 1 c z a 0 ^ 3 := by
    have h3 : 1 / ce 1 c z a 0 ^ 3 ≤ 24 / 25 * ret (a 0 0) / ce 1 c z a 1 ^ 3 := by
      have : a 0 0 / 2 * (1 / ce 1 c z a 0 ^ 3 - 24 / 25 * ret (a 0 0) / ce 1 c z a 1 ^ 3) ≤ 0 := by
        refine le_trans (le_of_eq ?_) h1
        simp only [div_eq_mul_inv]; ring
      have := nonpos_of_mul_nonpos_right this (by linarith)
      linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at h3
    linarith
  have g2 : ce 1 c z a 2 ^ 3 ≤ 24 / 25 * ret (a 0 1) * ce 1 c z a 1 ^ 3 := by
    have h3 : 1 / ce 1 c z a 1 ^ 3 ≤ 24 / 25 * ret (a 0 1) / ce 1 c z a 2 ^ 3 := by
      have : 24 / 25 * (a 0 1 / 2)
          * (1 / ce 1 c z a 1 ^ 3 - 24 / 25 * ret (a 0 1) / ce 1 c z a 2 ^ 3) ≤ 0 := by
        refine le_trans (le_of_eq ?_) h2
        simp only [div_eq_mul_inv]; ring
      have := nonpos_of_mul_nonpos_right this (by linarith)
      linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at h3
    linarith
  have r1 := ret_le (x := a 0 0) (b := 13 / 20) (by norm_num) (by norm_num; linarith)
  have q0 : ce 1 c z a 0 ^ 3 ≤ (3261 / 1000) ^ 3 := pow_le_pow_left₀ p0.le f0 3
  have b1 : ce 1 c z a 1 ^ 3 ≤ (697 / 100) ^ 3 := by
    refine g1.trans ((mul_le_mul (mul_le_mul_of_nonneg_left r1 (by norm_num)) q0 (by positivity)
      (by norm_num)).trans (by norm_num))
  have f1 : ce 1 c z a 1 ≤ 697 / 100 := le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) b1
  have s1 := sqrt_ge (x := a 0 0) (b := 13 / 20) (by norm_num) (by norm_num; linarith)
  have y1 : (11 / 10 : ℝ) ^ 2 ≤ a 0 1 := by
    rw [e1] at f1; unfold res at f1; norm_num; linarith
  have r2 := ret_le (x := a 0 1) (b := 11 / 10) (by norm_num) y1
  have b2 : ce 1 c z a 2 ^ 3 ≤ (1277 / 100) ^ 3 := by
    refine g2.trans ((mul_le_mul (mul_le_mul_of_nonneg_left r2 (by norm_num)) b1 (by positivity)
      (by norm_num)).trans (by norm_num))
  have f2 : ce 1 c z a 2 ≤ 1277 / 100 := le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) b2
  have s2 := sqrt_ge (x := a 0 1) (b := 11 / 10) (by norm_num) y1
  rw [e2] at f2; unfold res at f2
  norm_num at y1
  linarith

/-- **Financing shut at the second date: at least `169 / 400` is carried there (PROVED).** -/
theorem shut_high (hc : c ≤ 128) (hv : VoteEq (V 0 c) plain z a) : 169 / 400 ≤ a 0 0 := by
  by_contra hno
  push Not at hno
  obtain ⟨hx, hy, -, -, -, e0, e1, e2, -, -, -, hpos⟩ := path_eq hc hv
  have p0 := hpos 0
  have p1 := hpos 1
  have p2 := hpos 2
  have s0 : √(9 / 100 : ℝ) = 3 / 10 := by
    rw [show (9 / 100 : ℝ) = (3 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have f0 : 326 / 100 ≤ ce 0 c z a 0 := by
    rw [e0]; unfold res; rw [s0]; linarith
  have hlim : a 0 1 ≤ 23 / 25 * a 0 0 := by
    have h : a 0 1 ≤ (1 - 2 / 25) * a 0 0 := ((hv.best 0).1 1).2 rfl
    linarith
  have h1 := foc (b0 := a 0 0 + 1) (b1 := a 0 1 + 23 / 25) hc hv (by linarith) (by linarith)
    (fun _ => by linarith)
  have s1 : √(a 0 0) ≤ 13 / 20 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num; linarith)
  have y2 : a 0 1 ≤ (312 / 500 : ℝ) ^ 2 := by norm_num; linarith
  have s2 : √(a 0 1) ≤ 312 / 500 := (Real.sqrt_le_left (by norm_num)).2 y2
  have r1 := ret_ge (x := a 0 0) (b := 13 / 20) hx (by norm_num) (by norm_num; linarith)
  have r2 := ret_ge (x := a 0 1) (b := 312 / 500) hy (by norm_num) y2
  have f1 : ce 0 c z a 1 ≤ 819 / 100 := by rw [e1]; unfold res; linarith
  have f2 : ce 0 c z a 2 ≤ 785 / 100 := by rw [e2]; unfold res; linarith
  have q0 : 1 / ce 0 c z a 0 ^ 3 ≤ 1 / (326 / 100) ^ 3 :=
    one_div_le_one_div_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) f0 3)
  have q1 : 1 / (819 / 100) ^ 3 ≤ 1 / ce 0 c z a 1 ^ 3 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ p1.le f1 3)
  have q2 : 1 / (785 / 100) ^ 3 ≤ 1 / ce 0 c z a 2 ^ 3 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ p2.le f2 3)
  have m1 : 6 / (13 / 20) * (1 / (819 / 100) ^ 3) ≤ (ret (a 0 0) - 23 / 25) * (1 / ce 0 c z a 1 ^ 3) :=
    mul_le_mul (by linarith) q1 (by positivity) (by norm_num at r1 ⊢; linarith)
  have m2 : (6 / (312 / 500) + 23 / 25) * (1 / (785 / 100) ^ 3)
      ≤ ret (a 0 1) * (1 / ce 0 c z a 2 ^ 3) :=
    mul_le_mul r2 q2 (by positivity) (by norm_num at r2 ⊢; linarith)
  have h3 : -(1 / ce 0 c z a 0 ^ 3) + 24 / 25 * ((ret (a 0 0) - 23 / 25) * (1 / ce 0 c z a 1 ^ 3))
      + 576 / 625 * (23 / 25) * (ret (a 0 1) * (1 / ce 0 c z a 2 ^ 3)) ≤ 0 := by
    refine le_trans (le_of_eq ?_) h1
    simp only [div_eq_mul_inv]; ring
  simp only [one_div] at h3 m1 m2 q0
  norm_num at m1 m2 q0
  linarith

end Eq

/-! ## The rule -/

/-- **The rule reads output**: financing at the second date is open exactly when output there is at least
`s`. -/
def ReadsOutput (s g c : ℝ) (z : Plan (Fin 3)) : Prop := g = 1 ↔ s ≤ yN (V g c) plain z 1

/-- **NEGATIVE: a rule that reads output can leave no equilibrium (PROVED).** Three dates, one household that
takes prices as given. There is a floor `c > 0` on capacity with which:
* with financing at the second date open there is an equilibrium, and in every one output there is below `10.4`;
* with it shut there is an equilibrium, and in every one output there is at least `10.4`;
* so with the rule "open exactly when output there is at least `10.4`" there is none. -/
theorem sharp_rule_NEGATIVE : ∃ c > 0,
    (∃ z a, VoteEq (V 1 c) plain z a) ∧ (∃ z a, VoteEq (V 0 c) plain z a) ∧
    (∀ z a, VoteEq (V 1 c) plain z a → yN (V 1 c) plain z 1 < 52 / 5) ∧
    (∀ z a, VoteEq (V 0 c) plain z a → 52 / 5 ≤ yN (V 0 c) plain z 1) ∧
    ¬ ∃ g z a, (g = 0 ∨ g = 1) ∧ VoteEq (V g c) plain z a ∧ ReadsOutput (52 / 5) g c z := by
  classical
  obtain ⟨m0, M, c, ch, h1, h2, h3, h4, h⟩ := votes_on_every_tree.{0} D_base 1
  have hok : ∀ g : ℝ, g = 0 ∨ g = 1 → TreeOK (V g c).tr (V g c).lam (V g c).kap (V g c).pr 0 1 :=
    fun g hg =>
    have h0 : ∀ n, (V g c).kap n = 1 → row (V g c).tr (V g c).kap n = 0 := fun n hn => by
      rw [row_eq, ite_eq_left hn]
    { lam_nonneg := fun _ => le_rfl
      lam_le := fun _ => le_rfl
      open_or := fun n => by
        fin_cases n
        · exact .inr rfl
        · exact hg
        · exact .inr rfl
      rows := fun n => by
        fin_cases n
        · exact (h0 0 rfl).le.trans zero_le_one
        · show row (V g c).tr (V g c).kap 1 ≤ 1
          rw [row_eq]
          split_ifs
          · exact zero_le_one
          · show row (V g c).tr (V g c).kap 0 + 1 ≤ 1
            rw [h0 0 rfl]
        · exact (h0 2 rfl).le.trans zero_le_one
      pr_pos := fun _ => one_pos
      pr_sum := fun n hn => by
        show ∑ _c ∈ univ.filter (fun k => line.par k = some n), (1 : ℝ) = 1
        have : (univ.filter fun k => line.par k = some n).card = 1 := by
          have h1 : ∀ n, (∃ k, line.par k = some n) →
              (univ.filter fun k => line.par k = some n).card = 1 := by decide
          exact h1 n hn
        rw [sum_const, this]; simp }
  have hgo := fun g hg => h (Fin 3) (V g c) rfl rfl (hok g hg)
  -- the floor on capacity is small
  have hc : c ≤ 128 := by
    have hH := (hgo 1 (.inr rfl)).1
    have hC : cFl (V 1 c) 1 = c := rfl
    have hm : m0 ≤ 9 / 100 := h2
    have h5 : c ≤ 200 := by
      have := hH.floor_rent 0 200 (9 / 100) (by
        show ∑ _j : Fin 1, (200 : ℝ) ≤ 200
        simp) (le_trans (by show (200 : ℝ) ≤ ∑ _j : Fin 1, (200 : ℝ); simp) hH.le_ch) (le_refl _) h3
      have hr : D.prod.rn 200 (9 / 100) = 0 := rentC_slack P_regular (by norm_num [P]) (by norm_num)
        (by norm_num) (by
          rw [compute_eq (by norm_num), out_eq (by norm_num),
            show (9 / 100 : ℝ) = (3 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          norm_num)
      change (1 : ℝ) * (c - (1 - 1 / 5) * 200) ≤ D.prod.rn 200 (9 / 100) at this
      rw [hr] at this; linarith
    by_contra hno
    push Not at hno
    have h6 : (max c 160) ≤ 200 := max_le h5 (by norm_num)
    have := hH.floor_rent 0 200 (9 / 100) (by
        show ∑ _j : Fin 1, (200 : ℝ) ≤ 200
        simp) (le_trans (by show (200 : ℝ) ≤ ∑ _j : Fin 1, (200 : ℝ); simp) hH.le_ch) (le_refl _) h3
    have hr : D.prod.rn 200 (9 / 100) = 0 := rentC_slack P_regular (by norm_num [P]) (by norm_num)
        (by norm_num) (by
          rw [compute_eq (by norm_num), out_eq (by norm_num),
            show (9 / 100 : ℝ) = (3 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          norm_num)
    change (1 : ℝ) * (c - (1 - 1 / 5) * 200) ≤ D.prod.rn 200 (9 / 100) at this
    rw [hr] at this
    have h7 := hH.floor_rent 1 160 (9 / 100) (by show c ≤ 160; linarith)
      (le_trans (by show (160 : ℝ) ≤ ∑ _j : Fin 1, (200 : ℝ); simp; norm_num) hH.le_ch) hm h3
    have hr : D.prod.rn 160 (9 / 100) = 0 := rentC_slack P_regular (by norm_num [P]) (by norm_num)
        (by norm_num) (by
          rw [compute_eq (by norm_num), out_eq (by norm_num),
            show (9 / 100 : ℝ) = (3 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          norm_num)
    change (1 : ℝ) * (c - (1 - 1 / 5) * 160) ≤ D.prod.rn 160 (9 / 100) at h7
    rw [hr] at h7; linarith
  have ho : ∀ z a, VoteEq (V 1 c) plain z a → yN (V 1 c) plain z 1 < 52 / 5 := fun z a hv => by
    obtain ⟨hx, -, -, -, -, -, -, -, -, -, hy, -⟩ := path_eq hc hv
    have := Real.sqrt_lt_sqrt hx.le (open_low hc hv)
    rw [show (169 / 400 : ℝ) = (13 / 20) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
    rw [hy]; linarith
  have hs : ∀ z a, VoteEq (V 0 c) plain z a → 52 / 5 ≤ yN (V 0 c) plain z 1 := fun z a hv => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hy, -⟩ := path_eq hc hv
    have := sqrt_ge (x := a 0 0) (b := 13 / 20) (by norm_num)
      (by have := shut_high hc hv; norm_num; linarith)
    rw [hy]; linarith
  refine ⟨c, h4, (hgo 1 (.inr rfl)).2.imp fun z => .imp fun a => And.left,
    (hgo 0 (.inl rfl)).2.imp fun z => .imp fun a => And.left, ho, hs, ?_⟩
  rintro ⟨g, z, a, rfl | rfl, hv, hr⟩
  · exact zero_ne_one (hr.2 (hs z a hv))
  · exact absurd (hr.1 rfl) (not_le.2 (ho z a hv))

end CoreSharpRule

#print axioms CoreSharpRule.P_regular
#print axioms CoreSharpRule.D_base
#print axioms CoreSharpRule.uc_P
#print axioms CoreSharpRule.compute_eq
#print axioms CoreSharpRule.out_eq
#print axioms CoreSharpRule.res_mono
#print axioms CoreSharpRule.node_nums
#print axioms CoreSharpRule.ret_mul
#print axioms CoreSharpRule.eat_eq
#print axioms CoreSharpRule.eat_none
#print axioms CoreSharpRule.path_eq
#print axioms CoreSharpRule.foc
#print axioms CoreSharpRule.sqrt_ge
#print axioms CoreSharpRule.ret_le
#print axioms CoreSharpRule.ret_ge
#print axioms CoreSharpRule.open_low
#print axioms CoreSharpRule.shut_high
#print axioms CoreSharpRule.sharp_rule_NEGATIVE
