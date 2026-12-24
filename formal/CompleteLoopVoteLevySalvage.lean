/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteLevyTree

/-!
# Levy and hours: the split ballot under decisive workers

**Status: PARTIAL.** This file salvages the split ballot on a finite tree
under one exact extra condition. It does not prove `VoteEqS` existence:
best plans, clearing, the capacity build, the investment ballot,
equilibrium capital and capacity floors, and the infinite horizon remain
**OPEN**, exactly as in `CompleteLoopVoteLevyTree`.

## The exact condition

At a node, a decisive set of households each satisfy

`0 ≤ x ≤ ell / (1 + ψ)`,

where `x` is the claim share brought into the node and `ell` is the
household's labour share. Call such households decisive workers. The
standing conditions `SHypS` are also in force, in particular quota at
least one half, `thi * lbar < α`, and positive net wages at the worst
split, `(1 - tlo) * lbar < 1 - α - γ`. Best plans at the profile in
force, positive capital and capacity at the node, positive node chances,
and nonnegative claim shares at the node are named hypotheses, not
derived here.

## Results

- `nodeRes_mono_of_x_le` (**PROVED**): node resources do not fall when
  the split rises, for every household with `0 ≤ x ≤ ell / (1 + ψ)`,
  provided `s * lam ≤ α` and the wage levy at the lower split leaves
  positive net wages. The output and rent corrections in `nodeRes_sub`
  help such a household: the correction coefficient is
  `x * (α - s * lam) + (ell / (1 + ψ)) * (1 - α - γ - tau lam s)`,
  a sum of two nonnegative terms under the stated conditions.
- `thi_unbeaten_of_decisive_workers` (**PROVED**): if the split in force
  at a node is `thi` and decisive workers exist there, no split in the
  ballot is carried by a decisive coalition whose members all gain, with
  the counterfactual recomputed. Any gaining coalition meets the
  decisive workers, because quota is at least one half, and a decisive
  worker cannot gain from a lower split.
- `exists_thi_split_unbeaten` (**PROVED**, conditional): on a finite
  tree, the constant split profile `thi` is unbeaten at every node,
  given best plans, positive capital and capacity, and decisive workers
  at that profile. This is existence for the split ballot only.
- `salvage_witness` (**PROVED**): in the two-worker witness economy the
  worker with labour share `4 / 5` and claim share `1 / 5` satisfies
  `1 / 5 ≤ (4 / 5) / (1 + 1)`, and its node resources do not fall when
  the split rises from `1 / 16` to `1 / 2` at levy `1 / 4`.
- `owner_NEGATIVE` (**PROVED**): dropping the condition breaks the
  result in the same economy. At levy `1 / 5`, a pure owner with
  `x = 1` and `ell = 0` has strictly lower node resources at split
  `3 / 8` than at split `7 / 100`. So the condition
  `x ≤ ell / (1 + ψ)` cannot simply be removed.

## Limits

- Households with `x > ell / (1 + ψ)` may strictly prefer a lower
  split, as `owner_NEGATIVE` shows. Without decisive workers, a
  majority cycle over splits is not excluded here.
- The investment ballot, clearing, the capacity build, best-plan
  existence, equilibrium floors uniform in the split and in tree
  length, and the infinite horizon are not proved here.
-/

namespace CompleteLoopVoteLevySalvage

open Finset
open CompleteLoopHours CompleteLoopHoursMarket CompleteLoopVoteLevyHours
  CompleteLoopVoteLevyTree CompleteLoopVoteTree CompleteLoopVoteTreeHouse
  CrraGeneralSigma

variable {I κ J Nd : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

section NodeMono

variable {G : HEcon I κ J} (H : HReg G) {K C lam s s' x ell invest : ℝ}
include H

/-- With no levy, node resources do not depend on the split. -/
theorem nodeRes_lam_zero (hK : 0 < K) (hC : 0 < C) :
    nodeRes G K C 0 s x ell invest = nodeRes G K C 0 s' x ell invest := by
  have hroom : tau 0 s < 1 - G.P.α - G.P.γ := by
    unfold tau
    simpa using one_sub_ag_pos H
  have hroom' : tau 0 s' < 1 - G.P.α - G.P.γ := by
    unfold tau
    simpa using one_sub_ag_pos H
  rw [nodeRes_eq H hK hC (by unfold tau; simp) hroom,
    nodeRes_eq H hK hC (by unfold tau; simp) hroom']
  simp [out, rentAt, tau]

/-- **Node resources rise with the split for a decisive worker
(PROVED).** If `0 ≤ x ≤ ell / (1 + ψ)`, the capital part of the levy at
the lower split fits inside capital's share, `s * lam ≤ α`, and the wage
levy there leaves positive net wages, then moving the split toward
capital does not lower the household's node resources. Output, rent and
hours are recomputed at each split through `nodeRes_sub`. -/
theorem nodeRes_mono_of_x_le [DecidableEq J] (hK : 0 < K) (hC : 0 < C)
    (hlam : 0 ≤ lam) (hs0 : 0 ≤ s) (hs : s ≤ s') (hs' : s' ≤ 1)
    (hroom : tau lam s < 1 - G.P.α - G.P.γ)
    (hcap : s * lam ≤ G.P.α)
    (hx : 0 ≤ x) (hell0 : 0 ≤ ell) (hxle : x ≤ ell / (1 + G.ψ)) :
    nodeRes G K C lam s x ell invest ≤ nodeRes G K C lam s' x ell invest := by
  rcases hlam.eq_or_lt with hlam0 | hlampos
  · rw [← hlam0]
    exact le_of_eq (nodeRes_lam_zero H hK hC)
  rcases hs.eq_or_lt with hss | hss
  · rw [← hss]
  have h0 : 0 ≤ tau lam s := mul_nonneg (by linarith) hlam
  have h0' : 0 ≤ tau lam s' := mul_nonneg (by linarith) hlam
  have hroom' : tau lam s' < 1 - G.P.α - G.P.γ := by
    refine lt_of_le_of_lt ?_ hroom
    unfold tau
    exact mul_le_mul_of_nonneg_right (by linarith) hlam
  obtain ⟨-, hY, -, hr⟩ := split_market_moves H hK hC hlampos hss hs' hroom
  have hout : 0 ≤ out G K C lam s' :=
    (YM_pos H hK hC h0' hroom').le
  have hcoef : 0 ≤ x * G.P.α + ell * (1 - G.P.α - G.P.γ) / (1 + G.ψ)
      - lam * (x * s + ell * (1 - s) / (1 + G.ψ)) := by
    have heq : x * G.P.α + ell * (1 - G.P.α - G.P.γ) / (1 + G.ψ)
        - lam * (x * s + ell * (1 - s) / (1 + G.ψ))
        = x * (G.P.α - s * lam)
          + (ell / (1 + G.ψ)) * (1 - G.P.α - G.P.γ - tau lam s) := by
      unfold tau
      ring
    rw [heq]
    exact add_nonneg (mul_nonneg hx (sub_nonneg.mpr hcap))
      (mul_nonneg (div_nonneg hell0 (one_add_psi H).le)
        (sub_nonneg.mpr hroom.le))
  have h1 : 0 ≤ (s' - s) * lam * (ell / (1 + G.ψ) - x) * out G K C lam s' :=
    mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hs) hlam)
      (sub_nonneg.mpr hxle)) hout
  have h2 : 0 ≤ (x * G.P.α + ell * (1 - G.P.α - G.P.γ) / (1 + G.ψ)
        - lam * (x * s + ell * (1 - s) / (1 + G.ψ)))
      * (out G K C lam s' - out G K C lam s) :=
    mul_nonneg hcoef (sub_nonneg.mpr hY.le)
  have h3 : 0 ≤ x * (rentAt G K C lam s' - rentAt G K C lam s) :=
    mul_nonneg hx (sub_nonneg.mpr hr)
  have hsub := nodeRes_sub (x := x) (ell := ell) (invest := invest) H hK hC h0 hroom h0' hroom'
  linarith

end NodeMono

section DecisiveInter

/-- Two decisive sets meet when the quota is at least one half and
weights are nonnegative. -/
theorem decisive_inter {w : I → ℝ} {q : ℝ} (hq : 1 / 2 ≤ q)
    (hw : ∀ i, 0 ≤ w i) {G Hc : Finset I}
    (hG : VotingPower.Decisive w q G) (hH : VotingPower.Decisive w q Hc) :
    (G ∩ Hc).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have hdisj : Disjoint G Hc := Finset.disjoint_iff_inter_eq_empty.mpr hne
  exact VotingPower.quota_proper hw hq hdisj ⟨hG, hH⟩

end DecisiveInter

section Ballot

variable [Fintype Nd] {V : STree Nd I κ J} {z : Plan Nd} {a : I → Nd → ℝ}
  {lbar : ℝ}

/-- What one more unit of income at a node is worth to a household,
under the split-dependent returns and incomes. -/
noncomputable def muS (j : I) (n : Nd) : ℝ :=
  V.G.P.β j ^ V.tr.rank n * V.pr n
    * cN (frameS V fun j => crraUtility (V.G.σ j)) (numsS V z).1
        (numsS V z).2 j (a j) n ^ (-V.G.σ j)

/-- A household that gains has a positive income gain at its own
marginal utility, under the split-dependent numbers. -/
theorem gainsS_pos (h : SHypS V lbar) (hpr : ∀ n, 0 < V.pr n)
    (hbest : ∀ j, BestN (frameS V fun j => crraUtility (V.G.σ j)) (V.G.σ j)
      (numsS V z).1 (numsS V z).2 j (a j))
    {j : I} {n : Nd} {y' : I → Nd → ℝ}
    (hg : GainsS V z a j n y') :
    0 < ∑ k, muS (V := V) (z := z) (a := a) j k * (y' j k - (numsS V z).2 j k) := by
  obtain ⟨b, hbl, -, hbc, hlt⟩ := hg
  have hσ0 : 0 < V.G.σ j := one_pos.trans (h.σ_gt_one j)
  have h1 := gain_le hσ0 (h.σ_gt_one j).ne'
    (fun k => mul_pos (pow_pos (h.hreg.reg.β_pos j) _) (hpr k))
    (hbest j) hbl hbc
  refine lt_of_lt_of_le (sub_pos.mpr hlt)
    (h1.trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)))
  have hπ : (frameS V fun j => crraUtility (V.G.σ j)).π j k
      = V.G.P.β j ^ V.tr.rank k * V.pr k := rfl
  rw [hπ]
  unfold muS
  ring

theorem muS_pos (h : SHypS V lbar) (hpr : ∀ n, 0 < V.pr n)
    (hbest : ∀ j, BestN (frameS V fun j => crraUtility (V.G.σ j)) (V.G.σ j)
      (numsS V z).1 (numsS V z).2 j (a j)) (j : I) (n : Nd) :
    0 < muS (V := V) (z := z) (a := a) j n :=
  mul_pos (mul_pos (pow_pos (h.hreg.reg.β_pos j) _) (hpr n))
    (Real.rpow_pos_of_pos ((hbest j).2.1 n) _)

/-- **The top split is unbeaten under decisive workers (PROVED).**
Exact conditions: `SHypS V lbar`; positive node chances; best plans at
the profile in force; positive capital and capacity at the node; the
split in force at the node is `thi`; a decisive set of households at
the node each with `0 ≤ x ≤ ell / (1 + ψ)`; and nonnegative claim
shares at the node. Then no split in `[tlo, thi]` is carried by a
decisive coalition whose members all gain from the recomputed
counterfactual. -/
theorem thi_unbeaten_of_decisive_workers [DecidableEq J]
    (h : SHypS V lbar) (hpr : ∀ n, 0 < V.pr n)
    (hbest : ∀ j, BestN (frameS V fun j => crraUtility (V.G.σ j)) (V.G.σ j)
      (numsS V z).1 (numsS V z).2 j (a j))
    {n : Nd} (hK : 0 < kS V z n) (hC : 0 < capS V z n) (hz2 : z n 2 = V.thi)
    (hdec : ∃ G : Finset I,
      VotingPower.Decisive (V.rule.weights (xS V z a n)) V.rule.quota G ∧
        ∀ i ∈ G, 0 ≤ xS V z a n i
          ∧ xS V z a n i ≤ ell V.G i / (1 + V.G.ψ))
    (hxw : ∀ i, 0 ≤ xS V z a n i) :
    ∀ s ∈ Set.Icc V.tlo V.thi,
      ¬ MovesGainS V z a n (ySplitS V z a n s) := by
  intro s hs hmove
  obtain ⟨G, hGdec, hGwork⟩ := hdec
  obtain ⟨Hc, hHdec, hHgain⟩ := hmove
  obtain ⟨i, hi⟩ := decisive_inter h.quota
    (fun i => V.rule.weights_nonneg _ hxw i) hGdec hHdec
  rw [Finset.mem_inter] at hi
  obtain ⟨hxi, hxle⟩ := hGwork i hi.1
  have hg := gainsS_pos h hpr hbest (hHgain i hi.2)
  have hsum : ∑ k, muS (V := V) (z := z) (a := a) i k
        * (ySplitS V z a n s i k - (numsS V z).2 i k)
      = muS (V := V) (z := z) (a := a) i n
        * (nodeRes V.G (kS V z n) (capS V z n) (V.lam n) s (xS V z a n i)
              (ell V.G i) (investS V z n)
            - nodeRes V.G (kS V z n) (capS V z n) (V.lam n) V.thi
              (xS V z a n i) (ell V.G i) (investS V z n)) := by
    rw [Finset.sum_eq_single n]
    · unfold ySplitS
      rw [if_pos rfl, hz2]
      ring
    · intro k _ hk
      unfold ySplitS
      rw [if_neg hk]
      ring
    · intro hn
      exact absurd (Finset.mem_univ n) hn
  rw [hsum] at hg
  have hs0 : 0 ≤ s := h.tlo_nonneg.trans hs.1
  have hthi0 : 0 ≤ V.thi := h.tlo_nonneg.trans h.tlo_le
  have hroom : tau (V.lam n) s < 1 - V.G.P.α - V.G.P.γ := by
    refine lt_of_le_of_lt ?_ h.wage_ok
    unfold tau
    exact mul_le_mul (by linarith [hs.1]) (h.lam_le n) (h.lam_nonneg n)
      (by linarith [h.tlo_le, h.thi_le_one])
  have hcap : s * V.lam n ≤ V.G.P.α :=
    (mul_le_mul hs.2 (h.lam_le n) (h.lam_nonneg n) hthi0).trans h.cap_ok.le
  have hmono : nodeRes V.G (kS V z n) (capS V z n) (V.lam n) s
        (xS V z a n i) (ell V.G i) (investS V z n)
      ≤ nodeRes V.G (kS V z n) (capS V z n) (V.lam n) V.thi
        (xS V z a n i) (ell V.G i) (investS V z n) :=
    nodeRes_mono_of_x_le h.hreg hK hC (h.lam_nonneg n) hs0 hs.2
      h.thi_le_one hroom hcap hxi (ell_nonneg h.hreg i) hxle
  have hmu := muS_pos h hpr hbest i n
  have hnonpos : muS (V := V) (z := z) (a := a) i n
      * (nodeRes V.G (kS V z n) (capS V z n) (V.lam n) s (xS V z a n i)
            (ell V.G i) (investS V z n)
          - nodeRes V.G (kS V z n) (capS V z n) (V.lam n) V.thi
            (xS V z a n i) (ell V.G i) (investS V z n)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hmu.le (sub_nonpos.mpr hmono)
  linarith

/-- **Finite-tree split-ballot existence under decisive workers
(PROVED, conditional).** Given best plans, positive capital and
capacity at every node, positive node chances, nonnegative claim
shares, and decisive workers at every node, all at a profile whose
split is `thi` everywhere, the constant split profile `thi` exists and
is unbeaten at every node. Best-plan existence, clearing, the capacity
build, the investment ballot and floors are not proved here. -/
theorem exists_thi_split_unbeaten [DecidableEq J]
    (h : SHypS V lbar) (hpr : ∀ n, 0 < V.pr n)
    (hbest : ∀ j, BestN (frameS V fun j => crraUtility (V.G.σ j)) (V.G.σ j)
      (numsS V z).1 (numsS V z).2 j (a j))
    (hK : ∀ n, 0 < kS V z n) (hC : ∀ n, 0 < capS V z n)
    (hz2 : ∀ n, z n 2 = V.thi)
    (hdec : ∀ n, ∃ G : Finset I,
      VotingPower.Decisive (V.rule.weights (xS V z a n)) V.rule.quota G ∧
        ∀ i ∈ G, 0 ≤ xS V z a n i
          ∧ xS V z a n i ≤ ell V.G i / (1 + V.G.ψ))
    (hxw : ∀ n i, 0 ≤ xS V z a n i) :
    ∃ sprofile : Nd → ℝ, (∀ n, sprofile n = V.thi) ∧
      ∀ n, ∀ s ∈ Set.Icc V.tlo V.thi,
        ¬ MovesGainS V z a n (ySplitS V z a n s) :=
  ⟨fun _ => V.thi, fun _ => rfl, fun n =>
    thi_unbeaten_of_decisive_workers h hpr hbest (hK n) (hC n) (hz2 n)
      (hdec n) (hxw n)⟩

end Ballot

section Witness

/-- **Witness (PROVED).** The worker with labour share `4 / 5` and claim
share `1 / 5` in the witness economy satisfies the decisive-worker
condition, and its node resources do not fall when the split rises from
`1 / 16` to `1 / 2` at levy `1 / 4`, capital `1` and capacity `16`. -/
theorem salvage_witness :
    (1 / 5 : ℝ) ≤ ell witM 2 / (1 + witM.ψ) ∧
      nodeRes witM 1 16 (1 / 4) (1 / 16) (1 / 5) (ell witM 2) 0
        ≤ nodeRes witM 1 16 (1 / 4) (1 / 2) (1 / 5) (ell witM 2) 0 := by
  have hell : ell witM 2 = 4 / 5 := by
    unfold witM
    rw [witH_ell]
    rfl
  have hψ : witM.ψ = 1 := rfl
  have hα : witM.P.α = 1 / 4 := rfl
  have hγ : witM.P.γ = 1 / 2 := rfl
  have hxle : (1 / 5 : ℝ) ≤ ell witM 2 / (1 + witM.ψ) := by
    rw [hell, hψ]
    norm_num
  refine ⟨hxle, ?_⟩
  refine nodeRes_mono_of_x_le witM_reg one_pos (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
    (ell_nonneg witM_reg 2) hxle
  · unfold tau
    rw [hα, hγ]
    norm_num
  · rw [hα]
    norm_num

/-- **NEGATIVE (PROVED).** Drop `x ≤ ell / (1 + ψ)`: a pure owner with
`x = 1` and `ell = 0` in the same witness economy, at levy `1 / 5`,
has strictly lower node resources at split `3 / 8` than at split
`7 / 100`. The condition cannot simply be removed. -/
theorem owner_NEGATIVE :
    ¬ nodeRes witM 1 16 (1 / 5) (7 / 100) 1 0 0
      ≤ nodeRes witM 1 16 (1 / 5) (3 / 8) 1 0 0 := by
  have hα : witM.P.α = 1 / 4 := rfl
  have hγ : witM.P.γ = 1 / 2 := rfl
  have hδ : witM.P.δ = 1 / 2 := rfl
  have hroom : ∀ s : ℝ, s = 7 / 100 ∨ s = 3 / 8 →
      tau (1 / 5) s < 1 - witM.P.α - witM.P.γ := by
    intro s hs
    unfold tau
    rw [hα, hγ]
    rcases hs with rfl | rfl <;> norm_num
  have e1 := nodeRes_eq witM_reg (K := 1) (C := 16) (lam := 1 / 5)
    (s := 7 / 100) (x := 1) (ell := 0) (invest := 0)
    one_pos (by norm_num) (by unfold tau; norm_num)
    (hroom _ (Or.inl rfl))
  have e2 := nodeRes_eq witM_reg (K := 1) (C := 16) (lam := 1 / 5)
    (s := 3 / 8) (x := 1) (ell := 0) (invest := 0)
    one_pos (by norm_num) (by unfold tau; norm_num)
    (hroom _ (Or.inr rfl))
  have h16 : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
    rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hsqrt : ((16 / 25 : ℝ)) ^ (1 / 2 : ℝ) = 4 / 5 := by
    rw [show (16 / 25 : ℝ) = (4 / 5 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hquarter : (1 / 5 : ℝ) ≤ ((16 / 25 : ℝ)) ^ (1 / 4 : ℝ) := by
    have h1 : ((1 / 5 : ℝ) ^ 4) ^ (1 / 4 : ℝ) = 1 / 5 := by
      rw [show ((1 / 5 : ℝ) ^ 4) = (1 / 5 : ℝ) ^ (4 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← h1]
    exact Real.rpow_le_rpow (by positivity) (by norm_num) (by norm_num)
  obtain ⟨hn1, hy1⟩ := witM_point (C := 16) (τ := 93 / 500)
    (b := 16 / 25) (y := 48 / 5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by rw [hsqrt, h16, min_eq_left (by linarith)]; norm_num)
    (by norm_num)
  have hout1 : out witM 1 16 (1 / 5) (7 / 100) = 48 / 5 := by
    show YM witM 1 16 (tau (1 / 5) (7 / 100)) = 48 / 5
    have htau : tau (1 / 5 : ℝ) (7 / 100) = 93 / 500 := by
      unfold tau; norm_num
    rw [htau]; exact hy1
  have hout2 : out witM 1 16 (1 / 5) (3 / 8) = 12 := by
    show YM witM 1 16 (tau (1 / 5) (3 / 8)) = 12
    have htau : tau (1 / 5 : ℝ) (3 / 8) = 1 / 8 := by
      unfold tau; norm_num
    rw [htau]; exact market_witness.1.2.2.1
  have hrent2 : rentAt witM 1 16 (1 / 5) (3 / 8) = 0 := by
    show rentM witM 1 16 (tau (1 / 5) (3 / 8)) = 0
    have htau : tau (1 / 5 : ℝ) (3 / 8) = 1 / 8 := by
      unfold tau; norm_num
    rw [htau]; exact market_witness.1.2.2.2
  have hrent1 : rentAt witM 1 16 (1 / 5) (7 / 100) = 0 := by
    have hroom' : (93 / 500 : ℝ) < 1 - witM.P.α - witM.P.γ := by
      rw [hα, hγ]; norm_num
    have hu : CompleteLoopProduction.uc witP = 6 := by
      norm_num [CompleteLoopProduction.uc,
        JointComputeFactorChoice.unitCost, witP]
    have hrent : rentM witM 1 16 (93 / 500)
        = 1 / 2 * YM witM 1 16 (93 / 500)
          - 6 * min (CompleteLoopProduction.computeAt
              (atL witP (NM witM 1 16 (93 / 500))) 1) 16 := by
      rw [YM_eq_outC witM_reg one_pos (by norm_num) (by norm_num) hroom',
        ← hu]
      rfl
    show rentM witM 1 16 (tau (1 / 5) (7 / 100)) = 0
    have htau : tau (1 / 5 : ℝ) (7 / 100) = 93 / 500 := by
      unfold tau; norm_num
    rw [htau, hrent, hn1, hy1, witM_compute (by norm_num), hsqrt]
    norm_num
  rw [hout1, hrent1] at e1
  rw [hout2, hrent2] at e2
  rw [hα, hδ] at e1 e2
  intro hle
  rw [e1, e2] at hle
  norm_num at hle

end Witness

end CompleteLoopVoteLevySalvage

#print axioms CompleteLoopVoteLevySalvage.nodeRes_mono_of_x_le
#print axioms CompleteLoopVoteLevySalvage.decisive_inter
#print axioms CompleteLoopVoteLevySalvage.thi_unbeaten_of_decisive_workers
#print axioms CompleteLoopVoteLevySalvage.exists_thi_split_unbeaten
#print axioms CompleteLoopVoteLevySalvage.salvage_witness
#print axioms CompleteLoopVoteLevySalvage.owner_NEGATIVE
