/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteTreeRange

/-!
# The vote on new compute can end in two ways

## NEGATIVE

- `two_answers_NEGATIVE`: one economy of the core, cut to two dates, has two vote equilibria. In one nothing is invested in new compute. In the other the
  whole rent of compute is. Everybody eats strictly more, at both dates, in the one where nothing is invested.

## The economy

One owner who does not work, and two alike workers, with one vote each. So the two workers decide. They hold 0.2% of all claims each at the start, and the
owner holds the rest. No levy, no risk, financing open. Compute is short at both dates. The rent of compute is paid to claims, and new compute is paid from the rent.

## Why

The workers vote and the owner pays for nearly all of it. When more is invested, the owner has less and carries less capital on. Then pay at the second
date is lower, and a worker who eats less values an addition to it more. So the workers vote for more. Each choice makes the other one right.

## Proved on the way

- `best_two`: when a plan on two dates is best.
- `is_answer`: an outcome of this economy, from six conditions on numbers.
- `D2_base`: the economy meets the core's conditions (`VoteBase`).
- `base0`, `top0`: the floor on compute asks for nothing (it is one half, and one unit is left), and the whole rent can be spent on compute. So a share of one means the whole rent.

## Limits

- **Two dates.** `CoreTwoAnswersForever` has two outcomes with no last date, for other economies: compute is dear there, and what people eat is not compared.
- The numbers are not yearly. The workers' patience is `0.035` and the owner's is `0.5`. Compute loses most of itself between the dates.
- Voters take capital and returns as given, as everywhere in the core (`yInv`). A worker does not count what its vote does to the owner's saving.
- The comparison is between two outcomes. It is not a proposal that anybody can vote on: at each outcome, no group that can carry a change gains from one.
- Not every case has two. When one path of compute is given, `CoreForgetsStart.one_outcome_with_closures` and `CoreOneWhenUnlike` have one outcome under their conditions.
-/

namespace CoreTwoAnswers

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopRationed
  CompleteLoopTree CompleteLoopVoteTreeHouse CompleteLoopVoteMarket CompleteLoopVoteEconomy
  CompleteLoopVoteTree CompleteLoopVoteTreeRange CrraGeneralSigma

/-! ## Two tools -/

/-- Compute is no more than what is asked for when its last unit still earns its running cost. -/
theorem below_demand {m : Mkt} (H : MktReg m) {C K : ℝ} (hC : 0 < C) (hK : 0 < K) (h : m.uc * C ≤ m.γ * (m.bs K * C ^ m.g)) :
    C ≤ m.D K := by
  by_contra hlt
  push Not at hlt
  have h1 := Real.rpow_lt_rpow_of_neg (H.D_pos hK) hlt (show m.g - 1 < 0 by linarith [H.g_lt_one])
  have h2 := H.at_demand hK
  have h3 : m.γ * (m.bs K * C ^ (m.g - 1)) < m.uc := by
    rw [← h2]; exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h1 (H.bs_pos hK)) H.γ_pos
  have h4 : C ^ m.g = C ^ (m.g - 1) * C := by
    rw [← Real.rpow_add_one hC.ne', sub_add_cancel]
  rw [h4] at h
  have h5 := mul_lt_mul_of_pos_right h3 hC
  linarith

/-- **When a plan on two dates is best.** Nothing is carried out of the last date, and one more unit saved is worth nothing at the margin, or less
than nothing to someone who saves nothing. -/
theorem best_two {E : TreeEcon (Fin 2) (Fin 3)} (htr : E.tr = twoTree) (hκ : ∀ n, E.κ n = 1) {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≠ 1) {r : Fin 2 → ℝ}
    {y : Fin 3 → Fin 2 → ℝ} {j : Fin 3} (hπ : ∀ n, 0 < E.π j n) {a : Fin 2 → ℝ} (h0 : 0 ≤ a 0) (h1 : a 1 = 0) (hc : ∀ n, 0 < cN E r y j a n)
    (hm : ∀ b, 0 ≤ b → (b - a 0) * (E.π j 1 * r 1 * cN E r y j a 1 ^ (-σ) - E.π j 0 * cN E r y j a 0 ^ (-σ)) ≤ 0) :
    BestN E σ r y j a := by
  refine ⟨fun n => ⟨?_, fun h => absurd (h.symm.trans (hκ n)) zero_ne_one⟩, hc, fun b hb hbc => ?_⟩
  · fin_cases n
    · exact h0
    · exact h1.ge
  have hs := fun n => mul_le_mul_of_nonneg_left ((crra_supergradient_general hσ hσ1 (hc n)).2 _ (hbc n)) (hπ n).le
  have e0 : cN E r y j b 0 - cN E r y j a 0 = -(b 0 - a 0) := by
    unfold cN ain; rw [htr]; show (r 0 * E.F0 j + y j 0 - b 0) - (r 0 * E.F0 j + y j 0 - a 0) = _; ring
  have e1 : cN E r y j b 1 - cN E r y j a 1 = r 1 * (b 0 - a 0) - b 1 := by
    unfold cN ain; rw [htr]; show (r 1 * b 0 + y j 1 - b 1) - (r 1 * a 0 + y j 1 - a 1) = _; rw [h1]; ring
  have g0 := hs 0
  have g1 := hs 1
  rw [e0] at g0
  rw [e1] at g1
  have g2 := hm (b 0) (hb 0).1
  have g3 := mul_nonneg (mul_nonneg (hπ 1).le (Real.rpow_nonneg (hc 1).le (-σ))) (hb 1).1
  unfold uN
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  linarith

/-! ## The economy -/

/-- Productivity. -/
noncomputable def gA : ℝ := 3727017036 / 367368949
/-- What a unit of compute costs to run. -/
noncomputable def gu : ℝ := 9783936 / 367368949
/-- The part of capital that is left after a date. -/
noncomputable def gk : ℝ := 259656480 / 367368949
/-- Each worker's part of the first claims. -/
noncomputable def gx : ℝ := 205230799 / 92252698848
/-- What a unit of new compute costs. -/
noncomputable def gb : ℝ := 357202449939456 / 21537004635125
/-- The rent of compute at the first date. -/
noncomputable def gr : ℝ := 206714380752 / 45921118625

/-- Technology, patience and the start. -/
noncomputable def P2 : CanonicalPrimitives (Fin 3) (Fin 1) (Fin 1) where
  β := ![1 / 2, 7 / 200, 7 / 200]
  A := gA
  α := 1 / 3
  γ := 1 / 3
  δ := 1 - gk
  lam := 0
  Lbar := 1
  K0 := 27 / 125
  x0 := fun _ => 1 / 3
  q := fun _ => gu
  a := fun _ => 1
  cap := fun _ => 1728 / 125
  retainedRate := 0
  floorRate := 0

theorem P2_regular : Regular P2 where
  β_pos := fun i => by fin_cases i <;> norm_num [P2]
  A_pos := by norm_num [P2, gA]
  α_pos := by norm_num [P2]
  α_lt_one := by norm_num [P2]
  δ_le_one := by norm_num [P2, gk]
  K0_pos := by norm_num [P2]
  x0_pos := fun _ => by norm_num [P2]
  x0_sum := by simp [P2]
  Lbar_pos := by norm_num [P2]
  γ_pos := by norm_num [P2]
  γ_lt_one := by norm_num [P2]
  unitCost_pos := by simp [P2, JointComputeFactorChoice.unitCost]; norm_num [gu]
  cap_nonneg := fun _ => by norm_num [P2]
  cap_pos := by simp [P2]

/-- One vote for each person, and more than half to carry a change. -/
noncomputable def oneVote : VotingRulesOnMenu.VotingRule (Fin 3) where
  weights := fun _ _ => 1
  quota := 1 / 2
  weights_nonneg := fun _ _ _ => zero_le_one

/-- One owner who does not work, and two alike workers. -/
noncomputable def D2 : VData (Fin 3) (Fin 1) (Fin 1) where
  P := P2
  x0 := ![1 - 2 * gx, gx, gx]
  σ := ![2, 3, 3]
  ℓ := ![0, 1 / 2, 1 / 2]
  prod := fixedL P2
  work := fun _ _ _ => 0
  dc := 1603 / 1728
  bc := gb
  tlo := 0
  thi := 1
  rule := oneVote

theorem P2_lt : P2.α + P2.γ < 1 := by norm_num [P2]

theorem P2_mkt : MktReg (fixedL P2) := fixedL_reg P2_regular P2_lt

/-- The economy meets the core's conditions. -/
theorem D2_base : VoteBase D2 0 where
  reg := P2_regular
  mreg := P2_mkt
  top := fixedL_top P2_regular P2_lt
  β_lt_one := fun i => by fin_cases i <;> norm_num [D2, P2]
  σ_gt_one := fun i => by fin_cases i <;> norm_num [D2]
  ℓ_nonneg := fun i => by fin_cases i <;> norm_num [D2]
  ℓ_sum := by simp [D2, Fin.sum_univ_three]; norm_num
  δ_pos := by norm_num [D2, P2, gk]
  δ_lt_one := by norm_num [D2, P2, gk]
  lbar_nonneg := le_rfl
  tlo_nonneg := le_rfl
  tlo_le := zero_le_one
  thi_le_one := le_rfl
  cap_ok := by show (1 : ℝ) * 0 < 1 / 3; norm_num
  wage_ok := by show ((1 : ℝ) - 0) * 0 < 1 - 1 / 3 - 1 / 3; norm_num
  x0_nonneg := fun i => by fin_cases i <;> norm_num [D2, gx]
  able := fun i => by fin_cases i <;> norm_num [D2, gx]
  x0_sum := by simp [D2, Fin.sum_univ_three]; ring
  work_nonneg := fun _ _ _ _ _ => le_rfl
  work_sum := fun C K _ _ => by
    show ∑ _j : Fin 3, (0 : ℝ) = (1 - 1 / 3 - 1 / 3 - (1 - 1 / 3 - 1 / 3)) * _
    simp
  dc_nonneg := by norm_num [D2]
  dc_lt_one := by norm_num [D2]
  bc_pos := by norm_num [D2, gb]
  quota := le_rfl
  weights_cont := fun _ => continuous_const

/-- Two dates, no levy, no risk, financing open. The floor on compute is one half, and one unit is left of the first compute, so the floor asks for
nothing. -/
noncomputable def V2 : VTree (Fin 2) (Fin 3) (Fin 1) (Fin 1) :=
  { D2 with
    tr := twoTree
    lam := fun _ => 0
    kap := fun _ => 1
    pr := fun _ => 1
    cl := fun _ => 1 / 2 }

/-- What is decided: capital `k ^ 3`, compute `c ^ 3` and the part `θ` of the rent that is invested. -/
noncomputable def z2 (k c θ : ℝ) : Plan (Fin 2) := ![![k ^ 3, c ^ 3, 0, θ], ![0, 1 / 2, 0, 0]]

/-- The owner saves and the workers do not. -/
noncomputable def a2 (k : ℝ) : Fin 3 → Fin 2 → ℝ := ![![k ^ 3, 0], ![0, 0], ![0, 0]]

/-! ## The numbers -/

theorem cube_root {x : ℝ} (hx : 0 ≤ x) : (x ^ 3) ^ (1 / 3 : ℝ) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

theorem bs_cube {k : ℝ} (hk : 0 < k) : (fixedL P2).bs (k ^ 3) = gA * k := by
  show gA * (k ^ 3) ^ (1 / 3 : ℝ) * (1 : ℝ) ^ (1 - 1 / 3 - 1 / 3 : ℝ) = _
  rw [cube_root hk.le, Real.one_rpow, mul_one]

theorem uc_two : (fixedL P2).uc = gu := by
  show ∑ _k : Fin 1, gu * 1 = gu
  simp

/-- What is asked for is at least `c ^ 3` when the last unit earns its running cost. -/
theorem asked {k c : ℝ} (hk : 0 < k) (hc : 0 < c) (h : 3 * gu * c ^ 2 ≤ gA * k) : c ^ 3 ≤ (fixedL P2).D (k ^ 3) := by
  refine below_demand P2_mkt (pow_pos hc 3) (pow_pos hk 3) ?_
  rw [uc_two, bs_cube hk]
  show gu * c ^ 3 ≤ 1 / 3 * (gA * k * (c ^ 3) ^ (1 / 3 : ℝ))
  rw [cube_root hc.le]
  have := mul_le_mul_of_nonneg_right h hc.le
  linarith

theorem out_at {k C : ℝ} (hk : 0 < k) (hC : 0 < C) (h : C ≤ (fixedL P2).D (k ^ 3)) :
    (fixedL P2).Y C (k ^ 3) = gA * k * C ^ (1 / 3 : ℝ) := by
  rw [P2_mkt.Y_binding hC (pow_pos hk 3) h, bs_cube hk]; rfl

theorem rent_at {k C : ℝ} (hk : 0 < k) (hC : 0 < C) (h : C ≤ (fixedL P2).D (k ^ 3)) :
    (fixedL P2).rn C (k ^ 3) = 1 / 3 * (gA * k * C ^ (1 / 3 : ℝ)) - gu * C := by
  rw [P2_mkt.rn_eq hC (pow_pos hk 3), out_at hk hC h, uc_two, min_eq_right h]; rfl

section Outcome

variable {k c θ : ℝ}

theorem in0 : Inner V2 0 := ⟨1, rfl⟩
theorem in1 : ¬ Inner V2 1 := by
  rintro ⟨n, hn⟩
  have : twoTree.par n = some 1 := hn
  revert this; fin_cases n <;> decide

/-- The two dates' capital and compute. -/
theorem at0 : kN V2 plain (z2 k c θ) 0 = (3 / 5 : ℝ) ^ 3 ∧ cap V2 (z2 k c θ) 0 = (12 / 5 : ℝ) ^ 3 := by
  constructor
  · show (27 / 125 : ℝ) = _; norm_num
  · show ∑ _j : Fin 1, (1728 / 125 : ℝ) = _; norm_num

theorem at1 : kN V2 plain (z2 k c θ) 1 = k ^ 3 ∧ cap V2 (z2 k c θ) 1 = c ^ 3 := ⟨rfl, rfl⟩

theorem ask0 : (12 / 5 : ℝ) ^ 3 ≤ (fixedL P2).D ((3 / 5) ^ 3) := asked (by norm_num) (by norm_num) (by norm_num [gu, gA])

theorem y0 : yN V2 plain (z2 k c θ) 0 = gA * (3 / 5) * (12 / 5) := by
  unfold yN; rw [at0.1, at0.2]
  show (fixedL P2).Y _ _ = _
  rw [out_at (by norm_num) (by norm_num) ask0, cube_root (by norm_num)]

theorem rn0 : rnN V2 plain (z2 k c θ) 0 = gr := by
  unfold rnN; rw [at0.1, at0.2]
  show (fixedL P2).rn _ _ = _
  rw [rent_at (by norm_num) (by norm_num) ask0, cube_root (by norm_num)]
  norm_num [gA, gu, gr]

/-- The floor asks for nothing. -/
theorem base0 : baseN V2 (z2 k c θ) 0 = 0 := by
  unfold baseN; rw [at0.2]
  show gb * max 0 (1 / 2 - (1 - 1603 / 1728) * (12 / 5 : ℝ) ^ 3) = 0
  rw [max_eq_left (by norm_num), mul_zero]

/-- **The whole rent can be spent on compute**, when the next date asks for that much. So a share of one means the whole rent. -/
theorem top0 (hk : 0 < k) (h : 3 * gu * (13 / 12) ^ 2 ≤ gA * k) : topN V2 plain (z2 k c θ) 0 = gr := by
  unfold topN; rw [topUpN_zero _ _ _ rfl, add_zero, rn0, at0.2]
  refine min_eq_left ?_
  have h1 := asked (c := 13 / 12) hk (by norm_num) h
  show gr ≤ gb * max 0 ((fixedL P2).D (k ^ 3) - (1 - 1603 / 1728) * (12 / 5 : ℝ) ^ 3)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num [gb]))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_right h1 _) (by norm_num [gb]))
  norm_num [gr, gb]

theorem sp0 (hk : 0 < k) (h : 3 * gu * (13 / 12) ^ 2 ≤ gA * k) (t : ℝ) : spN V2 plain (z2 k c θ) 0 t = t * gr := by
  unfold spN; rw [ite_eq_left in0, base0, top0 hk h]; ring

theorem sp1 (t : ℝ) : spN V2 plain (z2 k c θ) 1 t = 0 := by unfold spN; rw [ite_eq_right in1]

/-- Compute at the next date when the part `t` of the rent is invested. -/
theorem next_cap (hk : 0 < k) (h : 3 * gu * (13 / 12) ^ 2 ≤ gA * k) (t : ℝ) : capTh V2 plain (z2 k c θ) 0 t = 1 + t * (gr / gb) := by
  unfold capTh; rw [sp0 hk h, at0.2]
  show (1 - 1603 / 1728) * (12 / 5 : ℝ) ^ 3 + t * gr / gb = _
  rw [mul_div_assoc]; norm_num

theorem grb : gr / gb = (13 / 12) ^ 3 - 1 := by norm_num [gr, gb]

/-- What claims bring at the first date, when the part `θ` of the rent is invested. -/
noncomputable def B (θ : ℝ) : ℝ := gA * (36 / 25) / 3 + (gr - θ * gr) + gk * (27 / 125)

/-- What a claim returns at the second date. -/
noncomputable def R (k c : ℝ) : ℝ := (2 / 3 * (gA * k * c) - gu * c ^ 3 + gk * k ^ 3) / k ^ 3

theorem y1 (hk : 0 < k) (hc : 0 < c) (h : c ^ 3 ≤ (fixedL P2).D (k ^ 3)) : yN V2 plain (z2 k c θ) 1 = gA * k * c := by
  unfold yN; rw [at1.1, at1.2]
  show (fixedL P2).Y _ _ = _
  rw [out_at hk (pow_pos hc 3) h, cube_root hc.le]

theorem rn1 (hk : 0 < k) (hc : 0 < c) (h : c ^ 3 ≤ (fixedL P2).D (k ^ 3)) :
    rnN V2 plain (z2 k c θ) 1 = 1 / 3 * (gA * k * c) - gu * c ^ 3 := by
  unfold rnN; rw [at1.1, at1.2]
  show (fixedL P2).rn _ _ = _
  rw [rent_at hk (pow_pos hc 3) h, cube_root hc.le]

theorem ret0 (hk : 0 < k) (h : 3 * gu * (13 / 12) ^ 2 ≤ gA * k) :
    (nums V2 plain (z2 k c θ)).1 0 = B θ / (27 / 125) := by
  show capI V2 plain (z2 k c θ) 0 / kN V2 plain (z2 k c θ) 0 = _
  unfold capI iN
  rw [y0, rn0, sp0 hk h, at0.1]
  show ((1 / 3 - 0 * 0) * (gA * (3 / 5) * (12 / 5)) + (gr - θ * gr) + (1 - (1 - gk)) * (3 / 5) ^ 3) / (3 / 5) ^ 3 = _
  unfold B; norm_num; ring

theorem ret1 (hk : 0 < k) (hc : 0 < c) (h : c ^ 3 ≤ (fixedL P2).D (k ^ 3)) : (nums V2 plain (z2 k c θ)).1 1 = R k c := by
  show capI V2 plain (z2 k c θ) 1 / kN V2 plain (z2 k c θ) 1 = _
  unfold capI iN
  rw [y1 hk hc h, rn1 hk hc h, sp1, at1.1]
  show ((1 / 3 - 0 * 0) * (gA * k * c) + (1 / 3 * (gA * k * c) - gu * c ^ 3 - 0) + (1 - (1 - gk)) * k ^ 3) / k ^ 3 = _
  unfold R; ring

theorem pay0 (j : Fin 3) : (nums V2 plain (z2 k c θ)).2 j 0 = D2.ℓ j * (gA * (36 / 25) / 3) := by
  show D2.ℓ j * ((1 - 1 / 3 - 1 / 3 - (1 - 0) * 0) * yN V2 plain (z2 k c θ) 0) = _
  rw [y0]; ring

theorem pay1 (hk : 0 < k) (hc : 0 < c) (h : c ^ 3 ≤ (fixedL P2).D (k ^ 3)) (j : Fin 3) :
    (nums V2 plain (z2 k c θ)).2 j 1 = D2.ℓ j * (gA * k * c / 3) := by
  show D2.ℓ j * ((1 - 1 / 3 - 1 / 3 - (1 - 0) * 0) * yN V2 plain (z2 k c θ) 1) = _
  rw [y1 hk hc h]; ring

/-- What the owner and a worker eat, at the first and at the second date. -/
noncomputable def meal (k c θ : ℝ) : Fin 3 → Fin 2 → ℝ :=
  ![![(1 - 2 * gx) * B θ - k ^ 3, R k c * k ^ 3], ![gx * B θ + gA * (6 / 25), gA * k * c / 6], ![gx * B θ + gA * (6 / 25), gA * k * c / 6]]

/-- The households' side of the economy. -/
noncomputable abbrev E2 : TreeEcon (Fin 2) (Fin 3) := frame V2 fun j => crraUtility (V2.σ j)

theorem eats (hk : 0 < k) (hc : 0 < c) (hd : 3 * gu * (13 / 12) ^ 2 ≤ gA * k) (h : c ^ 3 ≤ (fixedL P2).D (k ^ 3)) (j : Fin 3) (n : Fin 2) :
    cN E2 (nums V2 plain (z2 k c θ)).1 (nums V2 plain (z2 k c θ)).2 j (a2 k j) n = meal k c θ j n := by
  unfold cN
  fin_cases n
  · show (nums V2 plain (z2 k c θ)).1 0 * (D2.x0 j * (27 / 125)) + (nums V2 plain (z2 k c θ)).2 j 0 - a2 k j 0 = meal k c θ j 0
    rw [ret0 hk hd, pay0]
    fin_cases j <;> simp [D2, a2, meal] <;> ring
  · show (nums V2 plain (z2 k c θ)).1 1 * a2 k j 0 + (nums V2 plain (z2 k c θ)).2 j 1 - a2 k j 1 = meal k c θ j 1
    rw [ret1 hk hc h, pay1 hk hc h]
    fin_cases j <;> simp [D2, a2, meal] <;> ring

theorem neg_pow {x : ℝ} (hx : 0 ≤ x) (m : ℕ) : x ^ (-(m : ℝ)) = (x ^ m)⁻¹ := by
  rw [Real.rpow_neg hx, Real.rpow_natCast]

/-- A cube root lies under its tangent. -/
theorem root_under {C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) : C ^ (1 / 3 : ℝ) ≤ c + (C - c ^ 3) / (3 * c ^ 2) := by
  set x := C ^ (1 / 3 : ℝ) with hx
  have h1 : x ^ 3 = C := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hC]; norm_num
  have h2 : 0 ≤ x := Real.rpow_nonneg hC _
  rw [← h1, ← sub_nonneg]
  have e : c + (x ^ 3 - c ^ 3) / (3 * c ^ 2) - x = (x - c) ^ 2 * (x + 2 * c) / (3 * c ^ 2) := by
    field_simp; ring
  rw [e]; positivity

theorem spread {X Y : ℝ} (hX : X ≠ 0) (hY : Y ≠ 0) (M g s : ℝ) :
    (X * Y)⁻¹ * (s * (7 / 200 * M * X - g * Y)) = 7 / 200 * (Y⁻¹ * (M * s)) + X⁻¹ * -(g * s) := by
  field_simp; ring

/-- **An outcome, from six conditions on numbers (PROVED).** `ho` is the owner's saving, `hw` says that a worker does not want to save, and `hv` that a
worker loses at the margin from any other investment. -/
theorem is_answer (hk : 0 < k) (hc : 0 < c) (hc1 : c ≤ 13 / 12) (hd : 3 * gu * (13 / 12) ^ 2 ≤ gA * k) (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hcap : c ^ 3 = 1 + θ * ((13 / 12) ^ 3 - 1)) (hpos : ∀ j n, 0 < meal k c θ j n)
    (ho : 1 / 2 * R k c * meal k c θ 0 0 ^ 2 = meal k c θ 0 1 ^ 2)
    (hw : 7 / 200 * R k c * meal k c θ 1 0 ^ 3 ≤ meal k c θ 1 1 ^ 3)
    (hv : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t - θ) * (7 / 200 * (gA * k / 6 * (((13 / 12) ^ 3 - 1) / (3 * c ^ 2))) * meal k c θ 1 0 ^ 3
      - gx * gr * meal k c θ 1 1 ^ 3) ≤ 0) :
    VoteEq V2 plain (z2 k c θ) (a2 k) := by
  have hgu : 0 < gu := by norm_num [gu]
  have hgA : 0 < gA := by norm_num [gA]
  have hD : ∀ {x : ℝ}, 0 < x → x ≤ 13 / 12 → x ^ 3 ≤ (fixedL P2).D (k ^ 3) := fun {x} hx hx1 => asked hk hx
    (le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hx1 2) (by positivity)) hd)
  have h := hD hc hc1
  have he := eats (θ := θ) hk hc hd h
  have hπ : ∀ j n, 0 < E2.π j n := fun j n => by
    show 0 < P2.β j ^ twoTree.rank n * 1
    exact mul_pos (pow_pos (P2_regular.β_pos j) _) one_pos
  have hσ := D2_base.σ_gt_one
  have sg : ∀ j, j ≠ 0 → D2.σ j = 3 ∧ P2.β j = 7 / 200 ∧ D2.ℓ j = 1 / 2 ∧ D2.x0 j = gx ∧ meal k c θ j = meal k c θ 1 ∧ a2 k j = ![0, 0] :=
    fun j hj => by
      fin_cases j
      · exact absurd rfl hj
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have p0 := hpos 0
  have p1 := hpos 1
  have hbest : ∀ j, BestN E2 (V2.σ j) (nums V2 plain (z2 k c θ)).1 (nums V2 plain (z2 k c θ)).2 j (a2 k j) := fun j => by
    refine best_two rfl (fun _ => rfl) (by have := hσ j; show 0 < D2.σ j; linarith) (by have := hσ j; show D2.σ j ≠ 1; linarith) (hπ j) ?_ ?_
      (fun n => by rw [he]; exact hpos j n) fun b hb => ?_
    · fin_cases j
      · exact (pow_pos hk 3).le
      · exact le_rfl
      · exact le_rfl
    · fin_cases j <;> rfl
    · rw [he, he, ret1 hk hc h]
      show (b - a2 k j 0) * (P2.β j ^ 1 * 1 * R k c * meal k c θ j 1 ^ (-D2.σ j) - P2.β j ^ 0 * 1 * meal k c θ j 0 ^ (-D2.σ j)) ≤ 0
      by_cases hj : j = 0
      · subst hj
        rw [show D2.σ 0 = ((2 : ℕ) : ℝ) by show (2 : ℝ) = _; norm_num, neg_pow (p0 1).le, neg_pow (p0 0).le]
        have e : P2.β 0 ^ 1 * 1 * R k c * (meal k c θ 0 1 ^ 2)⁻¹ - P2.β 0 ^ 0 * 1 * (meal k c θ 0 0 ^ 2)⁻¹ = 0 := by
          show (1 / 2 : ℝ) ^ 1 * 1 * R k c * _ - (1 / 2 : ℝ) ^ 0 * 1 * _ = 0
          rw [← ho]
          have := (p0 0).ne'
          have hR : R k c ≠ 0 := fun h0 => by
            rw [h0, mul_zero, zero_mul] at ho
            exact (pow_pos (p0 1) 2).ne ho
          field_simp; ring
        rw [e, mul_zero]
      · obtain ⟨s1, s2, -, -, s5, s6⟩ := sg j hj
        rw [s1, s2, s5, s6, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, neg_pow (p1 1).le, neg_pow (p1 0).le]
        refine mul_nonpos_of_nonneg_of_nonpos (by simpa using hb) (sub_nonpos.2 ?_)
        rw [pow_one, pow_zero, mul_one, one_mul, one_mul, ← div_eq_mul_inv, div_le_iff₀ (pow_pos (p1 1) 3), inv_mul_eq_div,
          le_div_iff₀ (pow_pos (p1 0) 3)]
        exact hw
  -- a decisive group has a worker in it
  have dec : ∀ {n : Fin 2} {y' : Fin 3 → Fin 2 → ℝ}, Moves V2 plain (z2 k c θ) (a2 k) n y' →
      ∃ j, j ≠ 0 ∧ Gains V2 (a2 k) j n (nums V2 plain (z2 k c θ)).1 (nums V2 plain (z2 k c θ)).2 y' := fun {n y'} hm => by
    obtain ⟨G, hG, hg⟩ := hm
    by_contra hno
    push Not at hno
    have hs : G ⊆ {0} := fun j hj => by
      by_contra h0
      exact hno j (by simpa using h0) (hg j hj)
    have h1 : (1 / 2 : ℝ) * ∑ _j : Fin 3, (1 : ℝ) < ∑ _j ∈ G, (1 : ℝ) := hG
    have h2 : (∑ _j ∈ G, (1 : ℝ)) ≤ ∑ _j ∈ ({0} : Finset (Fin 3)), (1 : ℝ) := sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => zero_le_one
    rw [sum_singleton] at h2
    rw [Fin.sum_univ_three] at h1
    linarith
  -- nobody gains when incomes stay, and a worker loses at the margin otherwise
  have stay : ∀ {n : Fin 2} {y' : Fin 3 → Fin 2 → ℝ},
      (∀ j, j ≠ 0 → ∑ m, E2.π j m * (meal k c θ j m ^ (-D2.σ j) * (y' j m - (nums V2 plain (z2 k c θ)).2 j m)) ≤ 0) →
      ¬ Moves V2 plain (z2 k c θ) (a2 k) n y' := fun {n y'} hy hm => by
    obtain ⟨j, hj, b, hb, -, hbc, hlt⟩ := dec hm
    have g := gain_le (by have := hσ j; show 0 < D2.σ j; linarith) (by have := hσ j; show D2.σ j ≠ 1; linarith) (hπ j) (hbest j) hb hbc
    simp only [he] at g
    have g2 := hy j hj
    have : (∑ m, E2.π j m * (meal k c θ j m ^ (-V2.σ j) * (y' j m - (nums V2 plain (z2 k c θ)).2 j m))) ≤ 0 := g2
    linarith
  refine ⟨hbest, fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_, fun n τ _ => stay fun j hj => ?_, fun n t ht => stay fun j hj => ?_⟩
  · rw [Fin.sum_univ_three]; fin_cases n <;> simp [z2, a2]
  · fin_cases n
    · show c ^ 3 = capOut V2 plain (z2 k c θ) 0
      unfold capOut iN
      rw [ite_eq_left in0, sp0 hk hd, at0.2, hcap, ← grb]
      show _ = (1 - 1603 / 1728) * (12 / 5 : ℝ) ^ 3 + θ * gr / gb
      rw [mul_div_assoc]; norm_num
    · show (1 / 2 : ℝ) = capOut V2 plain (z2 k c θ) 1
      unfold capOut; rw [ite_eq_right in1]; rfl
  · fin_cases n <;> exact ⟨le_rfl, zero_le_one⟩
  · fin_cases n
    · exact hθ
    · exact ⟨le_rfl, zero_le_one⟩
  · refine (sum_eq_zero fun m _ => ?_).le
    unfold ySplit
    rw [show V2.lam n = 0 from rfl]; simp
  · fin_cases n
    · obtain ⟨s1, s2, s3, s4, s5, s6⟩ := sg j hj
      have hx0 : xN V2 plain (z2 k c θ) (a2 k) 0 j = gx := by
        show D2.x0 j * (27 / 125) / (27 / 125) = gx
        rw [s4]; norm_num
      have hx1 : xN V2 plain (z2 k c θ) (a2 k) 1 j = 0 := by
        show a2 k j 0 / _ = 0
        rw [s6]; simp
      -- compute under another share
      set C := 1 + t * ((13 / 12 : ℝ) ^ 3 - 1) with hC
      have hC1 : 1 ≤ C := by rw [hC]; have := ht.1; nlinarith
      have hC2 : C ≤ (13 / 12) ^ 3 := by rw [hC]; have := ht.2; nlinarith
      have hCD : C ≤ (fixedL P2).D (k ^ 3) := hC2.trans (hD (by norm_num) le_rfl)
      have i1 : incN V2 plain (z2 k c θ) (a2 k) j 1 C ≤ gA * k / 6 * (c + (C - c ^ 3) / (3 * c ^ 2)) := by
        unfold incN
        rw [hx1, zero_mul, zero_add, at1.1]
        show D2.ℓ j * ((1 - 1 / 3 - 1 / 3 - (1 - 0) * 0) * (fixedL P2).Y C (k ^ 3)) ≤ _
        rw [out_at hk (by linarith) hCD, s3]
        have := mul_le_mul_of_nonneg_left (root_under (c := c) hc (by linarith : (0 : ℝ) ≤ C)) (by positivity : 0 ≤ gA * k / 6)
        linarith
      have i2 : incN V2 plain (z2 k c θ) (a2 k) j 1 (c ^ 3) = gA * k / 6 * c := by
        unfold incN
        rw [hx1, zero_mul, zero_add, at1.1]
        show D2.ℓ j * ((1 - 1 / 3 - 1 / 3 - (1 - 0) * 0) * (fixedL P2).Y (c ^ 3) (k ^ 3)) = _
        rw [out_at hk (pow_pos hc 3) h, s3, cube_root hc.le]; ring
      have d0 : yInv V2 plain (z2 k c θ) (a2 k) 0 t j 0 - (nums V2 plain (z2 k c θ)).2 j 0 = -(gx * gr * (t - θ)) := by
        unfold yInv iN
        rw [ite_eq_left rfl, ite_eq_right (show ¬ V2.tr.par 0 = some 0 by show ¬ twoTree.par 0 = some 0; decide), hx0, sp0 hk hd, sp0 hk hd]
        show _ + (gx * (θ * gr - t * gr) + 0) - _ = _
        ring
      have d1 : yInv V2 plain (z2 k c θ) (a2 k) 0 t j 1 - (nums V2 plain (z2 k c θ)).2 j 1
          ≤ gA * k / 6 * (((13 / 12) ^ 3 - 1) / (3 * c ^ 2)) * (t - θ) := by
        unfold yInv
        rw [ite_eq_right (show ¬ (1 : Fin 2) = 0 by decide), ite_eq_left (show V2.tr.par 1 = some 0 from rfl), next_cap hk hd, next_cap hk hd, grb]
        show _ + (0 + (_ - incN V2 plain (z2 k c θ) (a2 k) j 1 (1 + θ * ((13 / 12) ^ 3 - 1)))) - _ ≤ _
        rw [← hcap, i2, ← hC]
        have e : C - c ^ 3 = ((13 / 12) ^ 3 - 1) * (t - θ) := by rw [hcap, hC]; ring
        rw [e] at i1
        have e2 : gA * k / 6 * (c + ((13 / 12) ^ 3 - 1) * (t - θ) / (3 * c ^ 2))
            = gA * k / 6 * c + gA * k / 6 * (((13 / 12) ^ 3 - 1) / (3 * c ^ 2)) * (t - θ) := by ring
        linarith
      rw [Fin.sum_univ_two, show (⟨0, by omega⟩ : Fin 2) = 0 from rfl, d0]
      show P2.β j ^ 0 * 1 * (meal k c θ j 0 ^ (-D2.σ j) * _) + P2.β j ^ 1 * 1 * (meal k c θ j 1 ^ (-D2.σ j) * _) ≤ 0
      rw [s1, s2, s5, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, neg_pow (p1 1).le, neg_pow (p1 0).le]
      have q0 := pow_pos (p1 0) 3
      have q1 := pow_pos (p1 1) 3
      have f1 := mul_le_mul_of_nonneg_left d1 (inv_pos.2 q1).le
      have f2 := mul_le_mul_of_nonneg_left (hv t ht) (inv_pos.2 (mul_pos q0 q1)).le
      have e3 : (meal k c θ 1 0 ^ 3 * meal k c θ 1 1 ^ 3)⁻¹ * ((t - θ) * (7 / 200 * (gA * k / 6 * (((13 / 12) ^ 3 - 1) / (3 * c ^ 2)))
          * meal k c θ 1 0 ^ 3 - gx * gr * meal k c θ 1 1 ^ 3))
          = 7 / 200 * ((meal k c θ 1 1 ^ 3)⁻¹ * (gA * k / 6 * (((13 / 12) ^ 3 - 1) / (3 * c ^ 2)) * (t - θ)))
            + (meal k c θ 1 0 ^ 3)⁻¹ * -(gx * gr * (t - θ)) := by
        exact spread q0.ne' q1.ne' _ _ _
      rw [mul_zero, e3] at f2
      norm_num at f1 f2 ⊢
      linarith
    · refine (sum_eq_zero fun m _ => ?_).le
      have e : yInv V2 plain (z2 k c θ) (a2 k) 1 t j m = (nums V2 plain (z2 k c θ)).2 j m := by
        unfold yInv iN
        rw [ite_eq_right (show ¬ V2.tr.par m = some 1 by show ¬ twoTree.par m = some 1; fin_cases m <;> decide), sp1, sp1]
        simp
      show E2.π j m * (_ * (yInv V2 plain (z2 k c θ) (a2 k) 1 t j m - _)) = 0
      rw [e, sub_self, mul_zero, mul_zero]

end Outcome

/-! ## The two outcomes -/

theorem nothing_invested : VoteEq V2 plain (z2 (4 / 3) 1 0) (a2 (4 / 3)) := by
  refine is_answer (by norm_num) one_pos (by norm_num) (by norm_num [gu, gA]) ⟨le_rfl, zero_le_one⟩ (by norm_num) (fun j n => ?_) ?_ ?_ fun t ht => ?_
  · fin_cases j <;> fin_cases n <;> norm_num [meal, B, R, gA, gu, gk, gx, gr]
  · norm_num [meal, B, R, gA, gu, gk, gx, gr]
  · norm_num [meal, B, R, gA, gu, gk, gx, gr]
  · refine mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.1]) ?_
    norm_num [meal, B, R, gA, gu, gk, gx, gr]

theorem all_invested : VoteEq V2 plain (z2 1 (13 / 12) 1) (a2 1) := by
  refine is_answer one_pos (by norm_num) le_rfl (by norm_num [gu, gA]) ⟨zero_le_one, le_rfl⟩ (by norm_num) (fun j n => ?_) ?_ ?_ fun t ht => ?_
  · fin_cases j <;> fin_cases n <;> norm_num [meal, B, R, gA, gu, gk, gx, gr]
  · norm_num [meal, B, R, gA, gu, gk, gx, gr]
  · norm_num [meal, B, R, gA, gu, gk, gx, gr]
  · refine mul_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) ?_
    norm_num [meal, B, R, gA, gu, gk, gx, gr]

/-- **NEGATIVE: the vote on new compute can end in two ways (PROVED).** One economy that meets the core's conditions, on two dates, has two vote
equilibria.

1. In the first nothing is invested. In the second the whole rent of compute is, and compute at the second date is higher and capital lower.
2. **Everybody eats strictly more, at both dates, in the first.**

This compares two outcomes. It is not a proposal that anybody can vote on. Voters take capital and returns as given, and at each outcome no group that can
carry a change gains from one. The floor on compute is one half, below what is left of the first compute, so it asks for nothing. -/
theorem two_answers_NEGATIVE : ∃ (V : VTree (Fin 2) (Fin 3) (Fin 1) (Fin 1)) (z z' : Plan (Fin 2)) (a a' : Fin 3 → Fin 2 → ℝ),
    VoteBase V.toVData 0 ∧ V.tr = twoTree ∧ VoteEq V plain z a ∧ VoteEq V plain z' a' ∧
      iN V plain z 0 = 0 ∧ 0 < rnN V plain z' 0 ∧ iN V plain z' 0 = rnN V plain z' 0 ∧
      z 0 1 < z' 0 1 ∧ z' 0 0 < z 0 0 ∧
      ∀ j n, cN (frame V fun j => crraUtility (V.σ j)) (nums V plain z').1 (nums V plain z').2 j (a' j) n
        < cN (frame V fun j => crraUtility (V.σ j)) (nums V plain z).1 (nums V plain z).2 j (a j) n := by
  have d1 : 3 * gu * (13 / 12) ^ 2 ≤ gA * (4 / 3) := by norm_num [gu, gA]
  have d2 : 3 * gu * (13 / 12) ^ 2 ≤ gA * 1 := by norm_num [gu, gA]
  have i1 : iN V2 plain (z2 (4 / 3) 1 0) 0 = 0 := (sp0 (by norm_num) d1 _).trans (zero_mul _)
  have i2 : iN V2 plain (z2 1 (13 / 12) 1) 0 = gr := (sp0 one_pos d2 _).trans (one_mul _)
  refine ⟨V2, _, _, _, _, D2_base, rfl, nothing_invested, all_invested, i1, by rw [rn0]; norm_num [gr], i2.trans rn0.symm, ?_, ?_, fun j n => ?_⟩
  · show (1 : ℝ) ^ 3 < (13 / 12) ^ 3; norm_num
  · show (1 : ℝ) ^ 3 < (4 / 3) ^ 3; norm_num
  · have e1 := eats (θ := 1) one_pos (by norm_num) d2 (asked (c := 13 / 12) one_pos (by norm_num) d2) j n
    have e2 := eats (θ := 0) (by norm_num) one_pos d1 (asked (c := 1) (k := 4 / 3) (by norm_num) one_pos (by norm_num [gu, gA])) j n
    refine lt_of_eq_of_lt e1 (lt_of_lt_of_eq ?_ e2.symm)
    fin_cases j <;> fin_cases n <;> norm_num [meal, B, R, gA, gu, gk, gx, gr]

end CoreTwoAnswers

#print axioms CoreTwoAnswers.below_demand
#print axioms CoreTwoAnswers.best_two
#print axioms CoreTwoAnswers.P2_regular
#print axioms CoreTwoAnswers.P2_lt
#print axioms CoreTwoAnswers.P2_mkt
#print axioms CoreTwoAnswers.D2_base
#print axioms CoreTwoAnswers.cube_root
#print axioms CoreTwoAnswers.bs_cube
#print axioms CoreTwoAnswers.uc_two
#print axioms CoreTwoAnswers.asked
#print axioms CoreTwoAnswers.out_at
#print axioms CoreTwoAnswers.rent_at
#print axioms CoreTwoAnswers.in0
#print axioms CoreTwoAnswers.in1
#print axioms CoreTwoAnswers.at0
#print axioms CoreTwoAnswers.at1
#print axioms CoreTwoAnswers.ask0
#print axioms CoreTwoAnswers.y0
#print axioms CoreTwoAnswers.rn0
#print axioms CoreTwoAnswers.base0
#print axioms CoreTwoAnswers.top0
#print axioms CoreTwoAnswers.sp0
#print axioms CoreTwoAnswers.sp1
#print axioms CoreTwoAnswers.next_cap
#print axioms CoreTwoAnswers.grb
#print axioms CoreTwoAnswers.y1
#print axioms CoreTwoAnswers.rn1
#print axioms CoreTwoAnswers.ret0
#print axioms CoreTwoAnswers.ret1
#print axioms CoreTwoAnswers.pay0
#print axioms CoreTwoAnswers.pay1
#print axioms CoreTwoAnswers.eats
#print axioms CoreTwoAnswers.neg_pow
#print axioms CoreTwoAnswers.root_under
#print axioms CoreTwoAnswers.spread
#print axioms CoreTwoAnswers.is_answer
#print axioms CoreTwoAnswers.nothing_invested
#print axioms CoreTwoAnswers.all_invested
#print axioms CoreTwoAnswers.two_answers_NEGATIVE
