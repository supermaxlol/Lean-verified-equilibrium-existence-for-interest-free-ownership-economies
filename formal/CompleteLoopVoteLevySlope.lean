/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteLevyAssembly

/-!
# The corrected split slope does not keep one sign in general

**Status: PARTIAL.** This file settles the sign question behind
`DiagGap` in `CompleteLoopVoteLevyAssembly`, in the negative in
general, and proves the monotonicity that does hold on one side.

## The counterexample (exact)

In the two-worker economy `witM` at capital `1`, capacity `16` and
total levy `1/5`, a pure owner (claim share `1`, labour share `0`)
has node resources

- `1416 / 625 + 1 / 2` at split `7 / 100`,
- `1967 / 864 + 1 / 2` at split `193 / 1728`, which is larger,
- `21 / 10 + 1 / 2` at split `3 / 8`, which is smaller.

So the secant slope from split `7 / 100` to `193 / 1728` is positive
and the secant slope from `7 / 100` to `3 / 8` is negative
(`wit_secants_opposite`). No single diagonal slope at `7 / 100` can
agree in sign with both, so `DiagGap` cannot hold at such a node for
any choice of diagonal slope `d`. The node is realised by
`slopeTree`, which satisfies the standing conditions `SHypS` at
`lbar = 1 / 5` (`slopeTree_hyp`), and `diagGap_slopeTree_NEGATIVE`
proves `DiagGap slopeTree d` is false for every `d`.

The economics is the output correction. Raising capital's share of
the levy first raises output enough to pay the owner more, even
though the owner's share of output falls; past the peak the falling
share wins. Node resources are therefore not monotone in the split
for a household whose claim share exceeds its labour share divided
by `1 + ψ`, and no sign condition on the corrected slope over the
whole ballot interval holds without an extra hypothesis.

## What does hold

- `nodeRes_mono_of_ell_ge` (**PROVED**): if
  `x ≤ ell / (1 + ψ)` and the output-correction coefficient at the
  split in force is nonnegative, node resources never fall as the
  split rises. All three terms of `nodeRes_sub` are then
  nonnegative: the old slope term, the output correction, and the
  claim share of the rent change (rent never falls as the split
  rises).
- `coeff_nonneg_of_bounds` (**PROVED**): the coefficient is
  nonnegative when `s * lam ≤ α` and `(1 - s) * lam ≤ 1 - α - γ`,
  which are the bounds `SHypS` gives at a node (`cap_ok` and
  `wage_ok`).
- `diagGap_of_sec_nonneg` (**PROVED**): if every secant slope is
  nonnegative, `DiagGap` holds with constant diagonal slope `1`.

## Limit

Finite-tree existence stays **OPEN**. The assembly cannot close
`DiagGap` from `SHypS` alone. It needs an extra condition that
excludes the counterexample, for example every household satisfying
`x ≤ ell / (1 + ψ)` at every node, a ballot interval narrow enough
that the corrected slope keeps one sign on it, or the slope sign
itself carried as a named hypothesis. A pure owner with a large
claim share is exactly the case the extra condition must rule out
or handle separately.
-/

namespace CompleteLoopVoteLevySlope

open Finset
open CompleteLoopHours CompleteLoopHoursMarket CompleteLoopVoteHours
  CompleteLoopVoteLevyHours CompleteLoopVoteLevyTree CompleteLoopVoteTree
  CompleteLoopTree CompleteLoopVoteTreeHouse CrraGeneralSigma
  CompleteLoopVoteLevyAssembly

variable {I κ J Nd : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] [Fintype Nd]

section Monotone

variable {G : HEcon I κ J}

/-- The output-correction coefficient in `nodeRes_sub`, split into the
capital part and the labour part. -/
theorem coeff_eq (H : HReg G) {lam s x ell : ℝ} :
    x * G.P.α + ell * (1 - G.P.α - G.P.γ) / (1 + G.ψ)
        - lam * (x * s + ell * (1 - s) / (1 + G.ψ))
      = x * (G.P.α - s * lam)
        + ell * ((1 - G.P.α - G.P.γ) - (1 - s) * lam) / (1 + G.ψ) := by
  have hψ : (1 + G.ψ) ≠ 0 := (one_add_psi H).ne'
  field_simp
  ring

/-- **The output-correction coefficient is nonnegative (PROVED)** when
capital's levy share fits inside capital's output share and labour's
levy rate fits inside labour's output share. These are the two bounds
`SHypS` supplies at a node. -/
theorem coeff_nonneg_of_bounds (H : HReg G) {lam s x ell : ℝ}
    (hx : 0 ≤ x) (hell : 0 ≤ ell)
    (hα : s * lam ≤ G.P.α)
    (hA : (1 - s) * lam ≤ 1 - G.P.α - G.P.γ) :
    0 ≤ x * G.P.α + ell * (1 - G.P.α - G.P.γ) / (1 + G.ψ)
      - lam * (x * s + ell * (1 - s) / (1 + G.ψ)) := by
  rw [coeff_eq H]
  apply add_nonneg
  · exact mul_nonneg hx (sub_nonneg.mpr hα)
  · exact div_nonneg (mul_nonneg hell (sub_nonneg.mpr hA))
      (one_add_psi H).le

/-- **Node resources never fall as the split rises (PROVED)** for a
household whose claim share does not exceed its labour share divided
by `1 + ψ`, when the output-correction coefficient at the split in
force is nonnegative. -/
theorem nodeRes_mono_of_ell_ge [DecidableEq J] (H : HReg G)
    {K C lam s s' x ell invest : ℝ} (hK : 0 < K) (hC : 0 < C)
    (hlam : 0 < lam) (hs : s < s') (hs' : s' ≤ 1)
    (hroom : tau lam s < 1 - G.P.α - G.P.γ)
    (hx : 0 ≤ x) (hxe : x ≤ ell / (1 + G.ψ))
    (hcoeff : 0 ≤ x * G.P.α + ell * (1 - G.P.α - G.P.γ) / (1 + G.ψ)
      - lam * (x * s + ell * (1 - s) / (1 + G.ψ))) :
    nodeRes G K C lam s x ell invest
      ≤ nodeRes G K C lam s' x ell invest := by
  have htau' : 0 ≤ tau lam s' := mul_nonneg (by linarith) hlam.le
  have htau : tau lam s' < tau lam s := by
    unfold tau
    exact mul_lt_mul_of_pos_right (by linarith) hlam
  have hroom' : tau lam s' < 1 - G.P.α - G.P.γ := htau.trans hroom
  have htau0 : 0 ≤ tau lam s := htau'.trans htau.le
  obtain ⟨-, hY, -, hr⟩ := split_market_moves H hK hC hlam hs hs' hroom
  have hY' : 0 ≤ out G K C lam s' := (YM_pos H hK hC htau' hroom').le
  have hdiff := nodeRes_sub (x := x) (ell := ell) (invest := invest)
      H hK hC htau0 hroom htau' hroom'
  have t1 : 0 ≤ (s' - s) * lam * (ell / (1 + G.ψ) - x)
      * out G K C lam s' :=
    mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hs.le) hlam.le)
      (sub_nonneg.mpr hxe)) hY'
  have t2 : 0 ≤ (x * G.P.α + ell * (1 - G.P.α - G.P.γ) / (1 + G.ψ)
        - lam * (x * s + ell * (1 - s) / (1 + G.ψ)))
      * (out G K C lam s' - out G K C lam s) :=
    mul_nonneg hcoeff (sub_nonneg.mpr hY.le)
  have t3 : 0 ≤ x * (rentAt G K C lam s' - rentAt G K C lam s) :=
    mul_nonneg hx (sub_nonneg.mpr hr)
  linarith

/-- **Nonnegative secants give `DiagGap` (PROVED)**, with constant
diagonal slope `1`. This is the route the monotonicity above feeds:
households with `x ≤ ell / (1 + ψ)` at every node have nonnegative
secant slopes. -/
theorem diagGap_of_sec_nonneg {V : STree Nd I κ J}
    (hsec : ∀ (z : Plan Nd) (a : I → Nd → ℝ) (n : Nd) (j : I) (s' : ℝ),
      s' ∈ Set.Icc V.tlo V.thi → s' ≠ z n 2 →
      0 ≤ secSlope V z a n j s') :
    DiagGap V (fun _ _ _ _ => 1) := by
  intro z a n j s' hs' hne
  refine ⟨fun _ => one_pos, fun hlt => absurd hlt
    (not_lt.mpr (hsec z a n j s' hs' hne))⟩

end Monotone

section Counterexample

/-- Output and rent in `witM` at capacity `16` and total levy `1 / 5`,
at a split whose clearing labour `b` and output `y` are given. -/
theorem wit_node {s b y : ℝ} (hb : 0 < b)
    (hy : min (12 * b ^ (1 / 2 : ℝ))
        (12 * (16 : ℝ) ^ (1 / 2 : ℝ) * b ^ (1 / 4 : ℝ)) = y)
    (hc : b ^ 2 = 2 / 3 * (1 / 4 - (1 - s) / 5) * y)
    (hτ0 : 0 ≤ (1 - s) / 5) (hτ : (1 - s) / 5 < 1 / 4)
    (hsqrt : b ^ (1 / 2 : ℝ) ≤ 16) :
    out witM 1 16 (1 / 5) s = y
      ∧ rentAt witM 1 16 (1 / 5) s = y / 2 - 6 * b ^ (1 / 2 : ℝ) := by
  have hroom : (1 - s) / 5 < 1 - witM.P.α - witM.P.γ := by
    have h : 1 - witM.P.α - witM.P.γ = 1 / 4 := by
      show 1 - witP.α - witP.γ = 1 / 4
      norm_num [witP]
    rw [h]; exact hτ
  obtain ⟨hn, hy'⟩ := witM_point (C := 16) (τ := (1 - s) / 5) (b := b)
    (y := y) (by norm_num) hb hτ0 hτ hy hc
  have hu : CompleteLoopProduction.uc witP = 6 := by
    norm_num [CompleteLoopProduction.uc,
      JointComputeFactorChoice.unitCost, witP]
  have hrent : rentM witM 1 16 ((1 - s) / 5)
      = 1 / 2 * YM witM 1 16 ((1 - s) / 5)
        - 6 * min (CompleteLoopProduction.computeAt
            (atL witP (NM witM 1 16 ((1 - s) / 5))) 1)
          16 := by
    rw [YM_eq_outC witM_reg one_pos (by norm_num) hτ0 hroom, ← hu]
    rfl
  constructor
  · show YM witM 1 16 (tau (1 / 5) s) = y
    have : tau (1 / 5) s = (1 - s) / 5 := by unfold tau; ring
    rw [this]; exact hy'
  · show rentM witM 1 16 (tau (1 / 5) s) = _
    have : tau (1 / 5) s = (1 - s) / 5 := by unfold tau; ring
    rw [this, hrent, hn, hy', witM_compute hb, min_eq_left hsqrt]; ring

/-- A square root of a rational square, in `rpow` form. -/
theorem rpow_half_sq {a : ℝ} (ha : 0 ≤ a) : (a ^ 2) ^ (1 / 2 : ℝ) = a := by
  rw [show (a ^ 2 : ℝ) = a ^ (2 : ℝ) by norm_num, ← Real.rpow_mul ha]
  norm_num

/-- A fourth root bound from a fourth power bound. -/
theorem le_rpow_quarter {a b : ℝ} (ha : 0 ≤ a) (h : a ^ 4 ≤ b) :
    a ≤ b ^ (1 / 4 : ℝ) := by
  have h1 : (a ^ 4) ^ (1 / 4 : ℝ) = a := by
    rw [show (a ^ 4 : ℝ) = a ^ (4 : ℝ) by norm_num, ← Real.rpow_mul ha]
    norm_num
  rw [← h1]
  exact Real.rpow_le_rpow (by positivity) h (by norm_num)

/-- **First exact point (PROVED).** Split `7 / 100`, output `48 / 5`,
rent `0`. -/
theorem wit_point_lo :
    out witM 1 16 (1 / 5) (7 / 100) = 48 / 5
      ∧ rentAt witM 1 16 (1 / 5) (7 / 100) = 0 := by
  have h16 : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
    have := rpow_half_sq (a := (4 : ℝ)) (by norm_num)
    norm_num at this ⊢
  have hsqrt : ((16 / 25 : ℝ)) ^ (1 / 2 : ℝ) = 4 / 5 := by
    have := rpow_half_sq (a := (4 / 5 : ℝ)) (by norm_num)
    norm_num at this ⊢
  have hquarter : (1 / 5 : ℝ) ≤ ((16 / 25 : ℝ)) ^ (1 / 4 : ℝ) :=
    le_rpow_quarter (by norm_num) (by norm_num)
  obtain ⟨hout, hrent⟩ := wit_node (s := 7 / 100) (b := 16 / 25)
    (y := 48 / 5) (by norm_num)
    (by rw [hsqrt, h16, min_eq_left (by linarith)]; norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by rw [hsqrt]; norm_num)
  exact ⟨hout, by rw [hrent, hsqrt]; norm_num⟩

/-- **Second exact point (PROVED).** Split `193 / 1728`, output `10`,
rent `0`. -/
theorem wit_point_mid :
    out witM 1 16 (1 / 5) (193 / 1728) = 10
      ∧ rentAt witM 1 16 (1 / 5) (193 / 1728) = 0 := by
  have h16 : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
    have := rpow_half_sq (a := (4 : ℝ)) (by norm_num)
    norm_num at this ⊢
  have hsqrt : ((25 / 36 : ℝ)) ^ (1 / 2 : ℝ) = 5 / 6 := by
    have := rpow_half_sq (a := (5 / 6 : ℝ)) (by norm_num)
    norm_num at this ⊢
  have hquarter : (5 / 24 : ℝ) ≤ ((25 / 36 : ℝ)) ^ (1 / 4 : ℝ) :=
    le_rpow_quarter (by norm_num) (by norm_num)
  obtain ⟨hout, hrent⟩ := wit_node (s := 193 / 1728) (b := 25 / 36)
    (y := 10) (by norm_num)
    (by rw [hsqrt, h16, min_eq_left (by linarith)]; norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by rw [hsqrt]; norm_num)
  exact ⟨hout, by rw [hrent, hsqrt]; norm_num⟩

/-- **Third exact point (PROVED).** Split `3 / 8` is wage levy rate
`1 / 8`, the first point of `market_witness`: output `12`, rent `0`. -/
theorem wit_point_hi :
    out witM 1 16 (1 / 5) (3 / 8) = 12
      ∧ rentAt witM 1 16 (1 / 5) (3 / 8) = 0 := by
  obtain ⟨⟨-, -, hy, hr⟩, -, -, -⟩ := market_witness
  constructor
  · show YM witM 1 16 (tau (1 / 5) (3 / 8)) = 12
    have : tau (1 / 5) (3 / 8) = 1 / 8 := by unfold tau; norm_num
    rw [this]; exact hy
  · show rentM witM 1 16 (tau (1 / 5) (3 / 8)) = 0
    have : tau (1 / 5) (3 / 8) = 1 / 8 := by unfold tau; norm_num
    rw [this]; exact hr

/-- Node resources of the pure owner at a point with known output and
zero rent. -/
theorem wit_nodeRes {s y : ℝ}
    (hout : out witM 1 16 (1 / 5) s = y)
    (hrent : rentAt witM 1 16 (1 / 5) s = 0) :
    nodeRes witM 1 16 (1 / 5) s 1 0 0
      = (1 / 4 - s * (1 / 5)) * y + 1 / 2 := by
  unfold nodeRes
  rw [hout, hrent]
  show (1 : ℝ) * ((1 / 4 - s * (1 / 5)) * y + 0 - 0 + (1 - 1 / 2) * 1)
      + 0 * _ = _
  ring

/-- **The pure owner's node resources at the three splits (PROVED).**
They rise from split `7 / 100` to `193 / 1728` and fall below the
starting value by split `3 / 8`. -/
theorem wit_nodeRes_values :
    nodeRes witM 1 16 (1 / 5) (7 / 100) 1 0 0 = 1416 / 625 + 1 / 2
      ∧ nodeRes witM 1 16 (1 / 5) (193 / 1728) 1 0 0
        = 1967 / 864 + 1 / 2
      ∧ nodeRes witM 1 16 (1 / 5) (3 / 8) 1 0 0 = 21 / 10 + 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [wit_nodeRes wit_point_lo.1 wit_point_lo.2]; norm_num
  · rw [wit_nodeRes wit_point_mid.1 wit_point_mid.2]; norm_num
  · rw [wit_nodeRes wit_point_hi.1 wit_point_hi.2]; norm_num

/-- **NEGATIVE: the corrected slope changes sign on the ballot
interval.** The secant slope from split `7 / 100` is positive to
`193 / 1728` and negative to `3 / 8`. Node resources are not
monotone in the split for this household, on either side of the
split in force taken as a whole interval. -/
theorem wit_secants_opposite :
    0 < (nodeRes witM 1 16 (1 / 5) (193 / 1728) 1 0 0
        - nodeRes witM 1 16 (1 / 5) (7 / 100) 1 0 0)
      / (193 / 1728 - 7 / 100)
    ∧ (nodeRes witM 1 16 (1 / 5) (3 / 8) 1 0 0
        - nodeRes witM 1 16 (1 / 5) (7 / 100) 1 0 0)
      / (3 / 8 - 7 / 100) < 0 := by
  obtain ⟨h1, h2, h3⟩ := wit_nodeRes_values
  rw [h1, h2, h3]
  norm_num

end Counterexample

section TreeCounterexample

/-- **The one-node tree realising the counterexample.** The pure owner
holds all claims at the root, the total levy is `1 / 5`, and the
ballot interval is the whole `[0, 1]`. -/
noncomputable def slopeTree : STree (Fin 1) (Fin 3) (Fin 1) (Fin 1) where
  G := witM
  x0 := ![1, 0, 0]
  dc := 0
  bc := 1
  tlo := 0
  thi := 1
  rule :=
    { weights := fun _ _ => 1
      quota := 1 / 2
      weights_nonneg := fun _ _ _ => zero_le_one }
  tr :=
    { par := fun _ => none
      rank := fun _ => 0
      rank_par := by simp
      rank_root := by simp }
  lam := fun _ => 1 / 5
  kap := fun _ => 0
  pr := fun _ => 1
  cl := fun _ => 0

/-- The plan with split `7 / 100` in force at the root. -/
noncomputable def slopePlan : Plan (Fin 1) := fun _ => ![0, 16, 7 / 100, 0]

/-- **The counterexample tree meets the standing conditions
(PROVED).** `SHypS` at `lbar = 1 / 5`: capital's levy share fits in
`α = 1 / 4` and labour's levy rate fits in `1 - α - γ = 1 / 4`. -/
theorem slopeTree_hyp : SHypS slopeTree (1 / 5) where
  hreg := witM_reg
  σ_gt_one := fun _ => by norm_num [slopeTree, witM, witH]
  lam_nonneg := fun _ => by norm_num [slopeTree]
  lam_le := fun _ => by norm_num [slopeTree]
  tlo_nonneg := by norm_num [slopeTree]
  tlo_le := by norm_num [slopeTree]
  thi_le_one := by norm_num [slopeTree]
  cap_ok := by
    show (1 : ℝ) * (1 / 5) < witP.α
    norm_num [witP]
  wage_ok := by
    show (1 - (0 : ℝ)) * (1 / 5) < 1 - witP.α - witP.γ
    norm_num [witP]
  quota := by norm_num [slopeTree]
  weights_cont := fun _ => continuous_const

theorem slopeTree_kS : kS slopeTree slopePlan 0 = 1 := rfl

theorem slopeTree_capS : capS slopeTree slopePlan 0 = 16 := by
  show CompleteLoopRationed.capTot witP = 16
  unfold CompleteLoopRationed.capTot
  norm_num [witP, Fin.sum_univ_one]

theorem slopeTree_xS (a : Fin 3 → Fin 1 → ℝ) :
    xS slopeTree slopePlan a 0 0 = 1 := by
  unfold xS
  rw [slopeTree_kS]
  norm_num [slopeTree, witM, witH, witP]

theorem slopeTree_ell : ell witM 0 = 0 := by
  have h := congrFun (witH_ell 0
    (fun _ => InstitutionalAccessControl.Disturbance.none)) 0
  simpa [witM] using h

/-- The secant slope at the root of `slopeTree` is the pure owner's
node secant. -/
theorem slopeTree_secSlope (a : Fin 3 → Fin 1 → ℝ) (s' : ℝ) :
    secSlope slopeTree slopePlan a 0 0 s'
      = (nodeRes witM 1 16 (1 / 5) s' 1 0 0
          - nodeRes witM 1 16 (1 / 5) (7 / 100) 1 0 0)
        / (s' - 7 / 100) := by
  unfold secSlope
  have hell : ell slopeTree.G 0 = 0 := slopeTree_ell
  have hinner : ¬ CompleteLoopVoteLevyTree.InnerS slopeTree 0 := by
    rintro ⟨k, hk⟩
    have hpar : slopeTree.tr.par k = none := rfl
    rw [hpar] at hk
    exact Option.noConfusion hk
  have hinv : investS slopeTree slopePlan 0 = 0 := by
    unfold investS spS
    rw [if_neg hinner]
  rw [slopeTree_kS, slopeTree_capS, slopeTree_xS, hell, hinv]
  norm_num [slopeTree, slopePlan]

/-- **NEGATIVE: `DiagGap` is false under the standing conditions.**
For `slopeTree`, which satisfies `SHypS`, no diagonal slope `d`
agrees in sign with every finite secant slope. The assembly therefore
needs an extra condition beyond `SHypS` before `DiagGap` can be
used. -/
theorem diagGap_slopeTree_NEGATIVE
    (d : Plan (Fin 1) → (Fin 3 → Fin 1 → ℝ) → Fin 1 → Fin 3 → ℝ) :
    ¬ DiagGap slopeTree d := by
  intro hgap
  obtain ⟨hpos, hneg⟩ := wit_secants_opposite
  have h1 := (hgap slopePlan (fun _ _ => 0) 0 0 (193 / 1728)
    (by norm_num [slopeTree]) (by norm_num [slopePlan])).1
  have h2 := (hgap slopePlan (fun _ _ => 0) 0 0 (3 / 8)
    (by norm_num [slopeTree]) (by norm_num [slopePlan])).2
  rw [slopeTree_secSlope] at h1 h2
  have hd1 : 0 < d slopePlan (fun _ _ => 0) 0 0 := h1 hpos
  have hd2 : d slopePlan (fun _ _ => 0) 0 0 < 0 := h2 hneg
  linarith

end TreeCounterexample

end CompleteLoopVoteLevySlope

#print axioms CompleteLoopVoteLevySlope.coeff_nonneg_of_bounds
#print axioms CompleteLoopVoteLevySlope.nodeRes_mono_of_ell_ge
#print axioms CompleteLoopVoteLevySlope.diagGap_of_sec_nonneg
#print axioms CompleteLoopVoteLevySlope.wit_secants_opposite
#print axioms CompleteLoopVoteLevySlope.slopeTree_hyp
#print axioms CompleteLoopVoteLevySlope.diagGap_slopeTree_NEGATIVE
