/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopHoursVoteJoin
import CompleteLoopLongShare

/-!
# The vote that changes hours, with idle compute and no rule on its use

`CompleteLoopHoursVoteCut.idle_votes` gives an equilibrium with no last date when a
rule caps the use of compute at what firms want under the heaviest levy on wages. It
was open whether the rule is needed when compute can stand idle. It is. This file
gives one economy that meets the other conditions of `idle_votes`. Without the rule it
has no equilibrium in which investment is paid from the rent and compute keeps its
floor, which is how the loop pays for compute (`Paid`). When there is no floor it has none
at all. With the rule it has one that is paid that way.

**The theorem to cite is `no_rule_NEGATIVE`.**

## The economy

One owner who never works holds all claims at the start. One worker holds none. Both
have curvature two. The levy is 35% of output at the second date and zero at every
other, and claims can be asked to pay at most a quarter of it. Votes go by claims and
need more than half. There are no shocks and financing is always open. All the numbers are
in `noP`, `noE` and `noW`. The first claims are those of `noE_core`, `![1, 0]`. The field `x0`
of `noP` is not used.

## Why nothing fits

This is a reading of the proof. The exact steps are the lemmas named in it. That there is
a point where the owner is as well off either way, and that the rule removes the jump
there, are not stated as theorems.

The owner carries more than half of all claims into the second date, so it decides
who pays the levy there. When all the levy is on wages, people work less and some
compute stands idle. When claims pay a seventh of it, people work more and all
compute is in use. The owner likes one of these two best, and nothing between them
(`owner_picks`). With less capital than a certain amount it picks the first, and with
more it picks the second. At the switch it is as well off either way. The worker is
not. The first leaves it less pay.

Now go back to the first date. If the first split is coming, the worker saves more,
and capital ends above the switch, where the owner picks the second
(`idle_too_much`). If the second is coming, the worker saves less, and capital ends
below the switch, where the owner picks the first (`full_too_little`). Each forecast
undoes itself. Under the rule more compute is never put to use when people work more,
which is why one expects no such leap there. What is proved is that an equilibrium
exists (`rule_restores`).

## Results

- `saves_little` (**PROVED**): with patience above zero, curvature above one, `InfOK`,
  financing open and no income below zero, a household whose plan nothing beats carries
  at most the part `θ` of what it has from a date, when `θ` is between zero and one
  and `(β r)^(1/σ) ≤ θ r` at the later returns on what it carries.
- `gain_here` (**PROVED**): with patience above zero, curvature above one, `InfOK` and
  best plans, more income at one date only is a gain in the sense of the vote.
- `owner_picks` (**PROVED**): which split earns claims the most, at given capital.
- `second_vote` (**PROVED**): a step of the contradiction. If there were a `Paid`
  equilibrium, the owner led in claims at the first date, and capital there were a
  fourth power, the split at the second date would be one of two.
- `rule_restores` (**PROVED**): with the rule the same economy has, for some floor above zero,
  an equilibrium whose investment is paid from the rent and whose compute keeps that
  floor. It comes from `CompleteLoopHoursVoteCut.hours_limit`.

## NEGATIVE

- `no_rule_NEGATIVE`: at the economy's own labour market (`market`) there is no vote
  equilibrium with no last date in which investment is paid from the rent and compute
  keeps its floor, whatever the floor is. The economy meets the conditions of `idle_votes`:
  `SplitCore` (`noE_core`), `InfOK` with no closures (`noW_ok`), and the condition on
  households that never work, which is checked inside `rule_restores`.
  An equilibrium with a floor above zero in which more is invested than compute earns is
  not ruled out.
- `no_rule_no_floor_NEGATIVE`: with no floor on compute there is no vote equilibrium at
  all.

## Where output goes

Nothing new is added to the economy, and this file proves no accounts. The uses of output
are those named and balanced in `CompleteLoopHoursVoteJoin`: consumption, the cost of work,
capital, compute built, compute used and the levy. No claim pays interest.

## Limits

- This is one economy. It says that the conditions of `idle_votes` without the rule are
  not enough. It does not say that an equilibrium fails in most economies. Under
  `SplitBase`, where compute is scarce at the start and wears out fast enough next to
  capital, there is one without the rule (`CompleteLoopHoursVoteCut.split_votes`). This
  economy does not meet that.
- The numbers are chosen so that every step is exact. They are not yearly numbers. A
  date is long: patience is `1/1600`, three quarters of capital and nineteen twentieths
  of compute wear out by the next date, and hours respond strongly to pay. Whether it
  can happen at yearly numbers is **OPEN**.
- At each node one split is in force, and no decisive group gains from another. An outcome
  in which the split is drawn by lot is not in the model.
- The levy's dates and size are given.

## Label

**NEGATIVE**: exact, with these limits.
-/


namespace CompleteLoopHoursNoRule

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopTree CompleteLoopTreeInf
  CompleteLoopVoteTree CompleteLoopVoteTreeHouse CompleteLoopRationed CrraGeneralSigma
  CompleteLoopNodeRange CompleteLoopVoteTreeCut CompleteLoopHoursVoteTree CompleteLoopVoteBallot
  CompleteLoopVoteEconomy CompleteLoopJoins
open CompleteLoopTreeRangeInfinite (ich ipar_ich crraE crraE_eq)
open CompleteLoopHours CompleteLoopHoursMarket CompleteLoopHoursScarce
open CompleteLoopLongShare CompleteLoopHoursVoteCut

/-! ## Arithmetic -/

section Numbers

/-- What claims earn from output and rent when some compute is idle, at the part `t` of output
left to labour. -/
noncomputable def idleF (h t : ℝ) : ℝ := (2 / 5 - t) * (256 * h ^ 2 * t ^ 2)

/-- What claims earn from output and rent when all compute is in use. -/
noncomputable def fullF (h t : ℝ) : ℝ := (13 / 20 - t) * (376 / 5 * h * t) - 2209 / 400

/-- **Which split earns claims the most.** Let `f` be `idleF` where compute is idle and `fullF`
where it is all in use. If `t` is best, it is one of two values, and each needs capital
on its own side, up to a small overlap. -/
theorem owner_picks {h t : ℝ} (hh : 0 < h) (ht : t ∈ Set.Icc (11 / 40 : ℝ) (29 / 80)) {f : ℝ → ℝ}
    (hs : ∀ s ∈ Set.Icc (11 / 40 : ℝ) (29 / 80), 160 * h * s ≤ 47 → f s = idleF h s)
    (hc : ∀ s ∈ Set.Icc (11 / 40 : ℝ) (29 / 80), 47 < 160 * h * s → f s = fullF h s)
    (hb : ∀ s ∈ Set.Icc (11 / 40 : ℝ) (29 / 80), f s ≤ f t) :
    (t = 11 / 40 ∧ 160 * h * t ≤ 47 ∧ h ≤ 10002 / 10000) ∨
      (t = 13 / 40 ∧ 47 < 160 * h * t ∧ 9994 / 10000 ≤ h) := by
  have ma : (11 / 40 : ℝ) ∈ Set.Icc (11 / 40 : ℝ) (29 / 80) := by constructor <;> norm_num
  have mb : (13 / 40 : ℝ) ∈ Set.Icc (11 / 40 : ℝ) (29 / 80) := by constructor <;> norm_num
  have ba := hb _ ma
  have bb := hb _ mb
  obtain ⟨t1, t2⟩ := ht
  rcases le_or_gt (160 * h * t) 47 with r | r
  · left
    have ra : 160 * h * (11 / 40) ≤ 47 :=
      (mul_le_mul_of_nonneg_left t1 (by positivity)).trans r
    rw [hs _ ma ra, hs t ⟨t1, t2⟩ r] at ba
    unfold idleF at ba
    have e : t = 11 / 40 := by
      by_contra hne
      have h1 : 0 < t - 11 / 40 := sub_pos.2 (lt_of_le_of_ne t1 (Ne.symm hne))
      have h2 : 0 < t ^ 2 + (11 / 40 - 2 / 5) * (t + 11 / 40) := by nlinarith
      have h3 := mul_pos (mul_pos (by positivity : 0 < 256 * h ^ 2) h1) h2
      nlinarith
    subst e
    refine ⟨rfl, r, ?_⟩
    rcases le_or_gt (160 * h * (13 / 40)) 47 with r' | r'
    · linarith
    · rw [hc _ mb r', hs _ ma r] at bb
      unfold fullF idleF at bb
      by_contra hlt
      push Not at hlt
      nlinarith
  · right
    rw [hc t ⟨t1, t2⟩ r] at ba bb
    rcases le_or_gt (160 * h * (13 / 40)) 47 with r' | r'
    · exfalso
      have ra : 160 * h * (11 / 40) ≤ 47 := by linarith
      rw [hs _ ma ra] at ba
      unfold idleF fullF at ba
      have h5 : t * (13 / 20 - t) ≤ 169 / 1600 := by nlinarith [sq_nonneg (t - 13 / 40)]
      have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 376 / 5 * h)
      nlinarith
    · rw [hc _ mb r'] at bb
      unfold fullF at bb
      have e : t = 13 / 40 := by
        have h7 : h * (t - 13 / 40) ^ 2 ≤ 0 := by nlinarith
        have h8 := nonpos_of_mul_nonpos_right h7 hh
        have h9 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h8 (sq_nonneg _))
        linarith
      subst e
      refine ⟨rfl, r, ?_⟩
      rcases le_or_gt (160 * h * (11 / 40)) 47 with r2 | r2
      · rw [hs _ ma r2] at ba
        unfold idleF fullF at ba
        by_contra hlt
        push Not at hlt
        nlinarith
      · linarith

/-- Claims at the owner and the worker. -/
theorem owner_leads {ρ ao aw W : ℝ} (hρ : 0 < ρ) (hao : 0 ≤ ao) (hW : 0 ≤ W)
    (h1 : ρ / 40 * (3225 / 64 - ao) ≤ ρ ^ 2 * ao)
    (h2 : 0 < aw → 19 / 20 * (ρ ^ 2 * aw + W) ≤ ρ / 40 * (375 / 8 - aw)) : aw < ao := by
  by_contra hlt
  push Not at hlt
  have h3 : (3225 / 64 - ao) / 40 ≤ ρ * ao := by
    by_contra hh; push Not at hh
    nlinarith [mul_lt_mul_of_pos_left hh hρ]
  have h0 : 0 < aw := by
    rcases hao.eq_or_lt with e | e
    · rw [← e] at h3; norm_num at h3
    · linarith
  have h4 : 19 / 20 * (ρ * aw) ≤ (375 / 8 - aw) / 40 := by
    by_contra hh; push Not at hh
    nlinarith [mul_lt_mul_of_pos_left hh hρ, h2 h0]
  nlinarith [mul_le_mul_of_nonneg_left hlt hρ.le]

/-- With the split that goes with idle compute, households carry more than there is. -/
theorem idle_too_much {h ρ K : ℝ} (hh : 0 < h) (hρ : 0 < ρ) (hK : K = h ^ 4) (h1 : h ≤ 10002 / 10000)
    (hr : ρ ^ 2 * K = 256 * h ^ 2 * (121 / 12800) + 1 / 4 * K)
    (hs : ρ / 40 * (6225 / 64 - K) ≤ ρ ^ 2 * K + 1 / 5 * (11 / 40 * (256 * h ^ 2 * (121 / 1600)))) :
    False := by
  have h2 : h ^ 2 ≤ 10005 / 10000 := by nlinarith
  have h4 : h ^ 4 ≤ 1001 / 1000 := by nlinarith [sq_nonneg h]
  have p2 : 0 < h ^ 2 := by positivity
  have h5 : ρ ^ 2 * h ^ 2 = 242 / 100 + 1 / 4 * h ^ 2 := by
    have : h ^ 2 * (ρ ^ 2 * h ^ 2) = h ^ 2 * (242 / 100 + 1 / 4 * h ^ 2) := by
      rw [hK] at hr; linear_combination hr
    exact mul_left_cancel₀ p2.ne' this
  have h6 : 163 / 100 ≤ ρ := by
    by_contra hh'; push Not at hh'
    have : ρ ^ 2 < 2657 / 1000 := by nlinarith
    nlinarith [mul_lt_mul_of_pos_right this p2]
  rw [hr, hK] at hs
  have h7 : 163 / 100 / 40 * (6225 / 64 - h ^ 4) ≤ ρ / 40 * (6225 / 64 - h ^ 4) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  linarith

/-- With the split that goes with full use, households carry less than there is. -/
theorem full_too_little {h ρ K i ao aw : ℝ} (hh : 0 < h) (hρ : 0 < ρ) (hK : K = h ^ 4)
    (h1 : 9994 / 10000 ≤ h) (hi : 0 ≤ i) (hi1 : i ≤ 2 / 1000) (hKa : K = ao + aw) (haw : 0 ≤ aw)
    (hMo : ao < 3225 / 64)
    (hr : ρ ^ 2 * K = 169 / 1600 * (376 / 5 * h) - 2209 / 400 - i + 1 / 4 * K)
    (ho : 19 / 20 * (ρ ^ 2 * ao) ≤ ρ / 40 * (3225 / 64 - ao))
    (hw : 0 < aw → 19 / 20 * (ρ ^ 2 * aw + 1 / 5 * (13 / 40 * (376 / 5 * h * (13 / 40))))
      ≤ ρ / 40 * (375 / 8 - aw)) : False := by
  have h2 : 9988 / 10000 ≤ h ^ 2 := by nlinarith
  have h4 : 9976 / 10000 ≤ h ^ 4 := by nlinarith
  have h5 : 4 * h - 3 ≤ h ^ 4 := by nlinarith [sq_nonneg (h - 1), sq_nonneg (h ^ 2 - 1)]
  have p4 : 0 < h ^ 4 := by positivity
  have h6 : ρ ^ 2 ≤ 268 / 100 := by
    by_contra hh'; push Not at hh'
    rw [hK] at hr
    nlinarith [mul_lt_mul_of_pos_right hh' p4]
  have h7 : ρ ≤ 1638 / 1000 := by nlinarith
  rcases haw.eq_or_lt with e | e
  · rw [← e, add_zero] at hKa
    rw [← hKa] at ho hMo
    have h8 : ρ / 40 * (3225 / 64 - K) ≤ 1638 / 1000 / 40 * (3225 / 64 - K) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    rw [hr, hK] at ho
    rw [hK] at h8
    linarith
  · have h9 := hw e
    have h10 : aw < 375 / 8 := by
      by_contra hh'; push Not at hh'
      have : 0 < ρ ^ 2 * aw := by positivity
      nlinarith [mul_nonneg (by positivity : 0 ≤ ρ / 40) (sub_nonneg.2 hh')]
    have h8 : ρ / 40 * (6225 / 64 - K) ≤ 1638 / 1000 / 40 * (6225 / 64 - K) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h11 : ρ / 40 * (3225 / 64 - ao) + ρ / 40 * (375 / 8 - aw) = ρ / 40 * (6225 / 64 - K) := by
      rw [hKa]; ring
    have h12 : ρ ^ 2 * ao + ρ ^ 2 * aw = ρ ^ 2 * K := by rw [hKa]; ring
    rw [hr] at h12
    rw [hK] at h8 h11 h12
    linarith

end Numbers

/-! ## The economy and its market -/


/-- The primitives of the economy. The first claims used are those of `noE_core`, not the field
`x0` here. -/
noncomputable def noP : CanonicalPrimitives (Fin 2) (Fin 1) (Fin 1) where
  β := fun _ => 1 / 1600
  A := 4
  α := 1 / 8
  γ := 1 / 4
  δ := 3 / 4
  lam := 1
  Lbar := 1
  K0 := 225 / 16
  x0 := fun _ => 1 / 2
  q := fun _ => 1 / 4
  a := fun _ => 1
  cap := fun _ => 2209 / 5
  retainedRate := 0
  floorRate := 0

theorem noP_regular : Regular noP where
  β_pos := fun _ => by norm_num [noP]
  A_pos := by norm_num [noP]
  α_pos := by norm_num [noP]
  α_lt_one := by norm_num [noP]
  δ_le_one := by norm_num [noP]
  K0_pos := by norm_num [noP]
  x0_pos := fun _ => by norm_num [noP]
  x0_sum := by norm_num [noP]
  Lbar_pos := by norm_num [noP]
  γ_pos := by norm_num [noP]
  γ_lt_one := by norm_num [noP]
  unitCost_pos := by norm_num [noP, JointComputeFactorChoice.unitCost]
  cap_nonneg := fun _ => by norm_num [noP]
  cap_pos := by norm_num [noP]

noncomputable def noE : HEcon (Fin 2) (Fin 1) (Fin 1) where
  P := noP
  σ := fun _ => 2
  e := ![0, 1]
  χ := fun _ => 1
  ψ := 4
  τ := 0
  lam := fun _ => 0
  shi := 0

theorem noE_reg : HReg noE where
  reg := noP_regular
  δ_nonneg := by norm_num [noE, noP]
  ψ_pos := by norm_num [noE]
  e_nonneg := fun j => by fin_cases j <;> norm_num [noE]
  works := ⟨1, by norm_num [noE]⟩
  χ_pos := fun _ => by norm_num [noE]
  τ_nonneg := by norm_num [noE]
  wage_room := by norm_num [noE, noP]

theorem noE_core : SplitCore noE ![1, 0] (19 / 20) (1 / 1000000) 0 (1 / 4)
    VotingRulesOnMenu.majorityRule (7 / 20) where
  hreg := noE_reg
  β_lt_one := fun _ => by norm_num [noE, noP]
  σ_gt_one := fun _ => by norm_num [noE]
  δ_pos := by norm_num [noE, noP]
  δ_lt_one := by norm_num [noE, noP]
  lbar_nonneg := by norm_num
  tlo_nonneg := le_rfl
  tlo_le := by norm_num
  thi_le_one := by norm_num
  cap_ok := by norm_num [noE, noP]
  wage_ok := by norm_num [noE, noP]
  x0_nonneg := fun j => by fin_cases j <;> norm_num
  x0_sum := by simp
  able := fun j => by
    fin_cases j
    · right; norm_num
    · left; norm_num [noE]
  dc_nonneg := by norm_num
  dc_lt_one := by norm_num
  bc_pos := by norm_num
  quota := le_rfl
  weights_cont := fun j => continuous_apply j

theorem noE_uc : uc noE.P = 1 / 4 := by norm_num [uc, noE, noP, JointComputeFactorChoice.unitCost]
theorem noE_Th : Th noE = 1 := by
  simp [Th, eff, noE, Fin.sum_univ_two]
theorem noE_ell : ell noE 0 = 0 ∧ ell noE 1 = 1 := by
  unfold ell; rw [noE_Th]; simp [eff, noE]
theorem noE_om : omE noE = 1 / 5 := by norm_num [omE, noE]
theorem noE_ex : noE.P.α = 1 / 8 ∧ noE.P.γ = 1 / 4 ∧ noE.P.A = 4 ∧ theta noE.P = 1 / 6 ∧
    r1 noE.P = 5 / 6 ∧ r2 noE.P = 5 / 8 ∧ qx noE = 5 / 4 := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;> norm_num [theta, r1, r2, qx, noE, noP]

theorem noE_D1 : D1 noE.P = 4 ^ (4 / 3 : ℝ) := by
  unfold D1; rw [noE_uc]
  show (4 : ℝ) ^ (1 / (1 - 1 / 4 : ℝ)) * ((1 / 4 : ℝ) / (1 / 4)) ^ ((1 / 4 : ℝ) / (1 - 1 / 4)) = _
  norm_num

/-- What the economy would make with no limit on compute, at capital `h ^ 4` and wage levy
`τ`. `market_idle` has it as output when compute is enough. -/
theorem idle_out {h τ : ℝ} (hh : 0 < h) (h1 : τ < 5 / 8) :
    D1 noE.P * (h ^ 4) ^ theta noE.P * N1 { noE with τ := τ } (h ^ 4) ^ r1 noE.P
      = 256 * h ^ 2 * (5 / 8 - τ) ^ 2 := by
  obtain ⟨-, -, -, e1, e2, -, e3⟩ := noE_ex
  have ht : 0 < 5 / 8 - τ := by linarith
  have g : gK { noE with τ := τ } = 5 / 8 - τ := by
    show Th noE ^ _ * (1 - (1 / 8 : ℝ) - 1 / 4 - τ) = _
    rw [noE_Th, Real.one_rpow]; ring
  have d : 0 < D1 noE.P := by rw [noE_D1]; positivity
  have e0 : N1 { noE with τ := τ } (h ^ 4)
      = ((5 / 8 - τ) * D1 noE.P * (h ^ 4) ^ theta noE.P) ^ (1 / (qx noE - r1 noE.P)) := by
    unfold N1; rw [g]; rfl
  rw [e0, e1, e2, e3, ← Real.rpow_mul (by positivity)]
  norm_num
  set u := (h ^ 4) ^ (1 / 6 : ℝ) with hu
  have hu3 : u ^ 3 = h ^ 2 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast h 4,
      ← Real.rpow_mul hh.le, ← Real.rpow_natCast h 2]
    norm_num
  have hd3 : D1 noE.P ^ 3 = 256 := by
    rw [noE_D1, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  calc D1 noE.P * u * ((5 / 8 - τ) * D1 noE.P * u) ^ 2
      = D1 noE.P ^ 3 * u ^ 3 * (5 / 8 - τ) ^ 2 := by ring
    _ = _ := by rw [hd3, hu3]

theorem dem {h τ : ℝ} (hh : 0 < h) (h0 : 0 ≤ τ) (h1 : τ < 5 / 8) :
    demS noE (h ^ 4) τ = 256 * h ^ 2 * (5 / 8 - τ) ^ 2 := by
  have hx : τ < 1 - noE.P.α - noE.P.γ := by show τ < 1 - 1 / 8 - 1 / 4; linarith
  rw [demS_eq noE_reg (by positivity) h0 hx, idle_out hh h1, noE_uc]
  show (1 / 4 : ℝ) / (1 / 4) * _ = _
  ring

theorem market_idle {h τ C : ℝ} (hh : 0 < h) (hC : 0 < C) (h0 : 0 ≤ τ) (h1 : τ < 5 / 8)
    (hd : 256 * h ^ 2 * (5 / 8 - τ) ^ 2 ≤ C) :
    YM noE (h ^ 4) C τ = 256 * h ^ 2 * (5 / 8 - τ) ^ 2 ∧ rentM noE (h ^ 4) C τ = 0 := by
  have hx : τ < 1 - noE.P.α - noE.P.γ := by show τ < 1 - 1 / 8 - 1 / 4; linarith
  have hK : 0 < h ^ 4 := by positivity
  obtain ⟨e, hs⟩ := slack_of_ge noE_reg hK hC h0 hx ((dem hh h0 h1).trans_le hd)
  have hN := NM_pos noE_reg hK hC h0 hx
  refine ⟨?_, rentC_slack (atL_regular noE_reg.reg hN) (αγ_lt noE_reg) hC hK hs⟩
  rw [YM_eq_outC noE_reg hK hC h0 hx, slack_out noE_reg hK hN hs, e, idle_out hh h1]

theorem market_full {h τ κ : ℝ} (hh : 0 < h) (hκ : 0 < κ) (h0 : 0 ≤ τ) (h1 : τ < 5 / 8)
    (hd : κ ^ 2 ≤ 256 * h ^ 2 * (5 / 8 - τ) ^ 2) :
    YM noE (h ^ 4) (κ ^ 2) τ = 16 * κ * h * (5 / 8 - τ) ∧
      rentM noE (h ^ 4) (κ ^ 2) τ = 1 / 4 * (16 * κ * h * (5 / 8 - τ)) - 1 / 4 * κ ^ 2 := by
  have hx : τ < 1 - noE.P.α - noE.P.γ := by show τ < 1 - 1 / 8 - 1 / 4; linarith
  have hK : 0 < h ^ 4 := by positivity
  have hC : 0 < κ ^ 2 := by positivity
  have hs := binds_of_le noE_reg hK hC h0 hx (hd.trans_eq (dem hh h0 h1).symm)
  obtain ⟨e1, e2, e3, -, -, e5, e6⟩ := noE_ex
  have ht : 0 < 5 / 8 - τ := by linarith
  have g : gK (mkt noE (κ ^ 2) τ) = 5 / 8 - τ := by
    show Th noE ^ _ * (1 - (1 / 8 : ℝ) - 1 / 4 - τ) = _
    rw [noE_Th, Real.one_rpow]; ring
  have hD : D2 (atCap noE.P (κ ^ 2)) = 4 * (κ ^ 2) ^ (1 / 4 : ℝ) := by
    unfold D2; rw [capTot_atCap (capTot_pos noE_reg.reg)]; rfl
  have y : YM noE (h ^ 4) (κ ^ 2) τ = 16 * κ * h * (5 / 8 - τ) := by
    rw [YM_binding noE_reg hK hC h0 hx hs, g, hD, e1, e5, e6]
    have x1 : ((κ ^ 2) ^ (1 / 4 : ℝ)) ^ 2 = κ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hC.le, ← Real.rpow_natCast κ 2, ← Real.rpow_mul hκ.le]
      norm_num
    have x2 : (h ^ 4) ^ (1 / 4 : ℝ) = h := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le]; norm_num
    norm_num
    rw [x2, mul_pow, mul_pow, x1]
    field_simp
    norm_num
  refine ⟨y, ?_⟩
  have hN := NM_pos noE_reg hK hC h0 hx
  have : rentM noE (h ^ 4) (κ ^ 2) τ = noE.P.γ * outC (atL noE.P (NM noE (h ^ 4) (κ ^ 2) τ)) (κ ^ 2) (h ^ 4)
      - uc noE.P * min (computeAt (atL noE.P (NM noE (h ^ 4) (κ ^ 2) τ)) (h ^ 4)) (κ ^ 2) := rfl
  rw [this, ← YM_eq_outC noE_reg hK hC h0 hx, y, min_eq_right hs, noE_uc, e2]

/-! ## Households with no last date -/


section Households

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
variable {W : VInf Unit I κ J} {lbar c : ℝ} {k : ℕ}

theorem crra_lt {σ x x' : ℝ} (hσ : 1 < σ) (hx : 0 < x) (h : x < x') :
    crraUtility σ x < crraUtility σ x' := by
  unfold crraUtility
  exact (div_lt_div_right_of_neg (by linarith)).2
    (sub_lt_sub_right (Real.rpow_lt_rpow_of_neg hx h (by linarith)) 1)

section Plan
variable {r : IHist Unit → ℝ} {y : I → IHist Unit → ℝ} {j : I} {p : IHist Unit → ℝ}

theorem val_line (ho : InfOK W lbar k) {r : IHist Unit → ℝ} {y : I → IHist Unit → ℝ} {j : I}
    {q : IHist Unit → ℝ} (hq : ∀ n, 0 < cN (W.house c) r y j q n) (N : ℕ) :
    valN (atNum (W.house c) r y) 0 j q N
      = ∑ s ∈ range N, W.P.β j ^ s * crraUtility (W.σ j) (cN (W.house c) r y j q (at' s)) := by
  unfold valN
  rw [dsum_line]
  refine sum_congr rfl fun s _ => ?_
  show W.P.β j ^ s * W.pr (at' s) * crraE (W.σ j) (cN (W.house c) r y j q (at' s)) = _
  rw [chance_one ho, mul_one, crraE_eq (hq _)]

/-- One date's consumption goes up and no other changes: the value to every later
depth goes up by one fixed amount. -/
theorem val_up (hβ : 0 < W.P.β j) (hσ : 1 < W.σ j) (ho : InfOK W lbar k)
    {y' : I → IHist Unit → ℝ} {q : IHist Unit → ℝ} {t : ℕ} {η : ℝ} (hη : 0 < η)
    (hp : ∀ n, 0 < cN (W.house c) r y j p n)
    (hc : ∀ s, cN (W.house c) r y' j q (at' s)
      = cN (W.house c) r y j p (at' s) + if s = t then η else 0) :
    (∀ n, 0 < cN (W.house c) r y' j q n) ∧ ∃ d > 0, ∀ N, t < N →
      valN (atNum (W.house c) r y') 0 j q N = valN (atNum (W.house c) r y) 0 j p N + d := by
  have hq : ∀ n, 0 < cN (W.house c) r y' j q n := fun n => by
    rw [at_eq n, hc]; have := hp (at' n.1); split_ifs <;> linarith
  refine ⟨hq, W.P.β j ^ t * (crraUtility (W.σ j) (cN (W.house c) r y j p (at' t) + η)
    - crraUtility (W.σ j) (cN (W.house c) r y j p (at' t))),
    mul_pos (pow_pos hβ t) (sub_pos.2 (crra_lt hσ (hp _) (by linarith))), fun N hN => ?_⟩
  rw [val_line ho hq, val_line ho hp, ← sub_eq_iff_eq_add', ← sum_sub_distrib,
    sum_eq_single_of_mem t (mem_range.2 hN) fun s _ hs => by
      rw [hc, ite_eq_right hs, add_zero, sub_self], hc, ite_eq_left rfl]
  ring

/-- **A household saves only a small part (PROVED).** With financing open and no
income below zero, let the part `θ < 1` be such that `(β r)^(1/σ) ≤ θ r` at the return
on whatever it carries. Then it carries at most the part `θ` of what it has. -/
theorem saves_little (hβ : 0 < W.P.β j) (hσ : 1 < W.σ j) (ho : InfOK W lbar k)
    (hk : ∀ n, W.kap n = 1) (h : BestP W c r y j p) (hy : ∀ n, 0 ≤ y j n) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (T : ℕ) (hθ : ∀ t, T ≤ t → 0 < p (at' t) →
      (W.P.β j * r (at' (t + 1))) ^ (1 / W.σ j) ≤ θ * r (at' (t + 1))) :
    p (at' T) ≤ θ * (eatP W c r y j p T + p (at' T)) := by
  by_contra hlt
  push Not at hlt
  have hw : 0 < 1 - θ := sub_pos.2 hθ1
  set g := θ / (1 - θ) with hg
  have hgw : g * (1 - θ) = θ := div_mul_cancel₀ _ hw.ne'
  have hg0 : 0 < g := div_pos hθ0 hw
  have hc : ∀ t, 0 < eatP W c r y j p t := fun t => h.pos _
  set η := p (at' T) - g * eatP W c r y j p T with hηd
  have hη : 0 < η := by
    have : 0 < (1 - θ) * η := by
      have e : (1 - θ) * η = (1 - θ) * p (at' T) - g * (1 - θ) * eatP W c r y j p T := by
        rw [hηd]; ring
      rw [e, hgw]; linarith
    exact pos_of_mul_pos_right this hw.le
  set G : ℕ → ℝ := fun s => ∏ i ∈ range s, r (at' (T + i + 1)) with hG
  have hGs : ∀ s, G (s + 1) = G s * r (at' (T + s + 1)) := fun s => prod_range_succ _ _
  have key : ∀ s, 0 < G s ∧ G s * η + g * eatP W c r y j p (T + s) ≤ p (at' (T + s)) := fun s => by
    induction s with
    | zero => refine ⟨by simp [hG], ?_⟩; simp only [hG, range_zero, prod_empty, add_zero, hηd]; linarith
    | succ s ih =>
      obtain ⟨i1, i2⟩ := ih
      have hp : 0 < p (at' (T + s)) :=
        lt_of_lt_of_le (add_pos (mul_pos i1 hη) (mul_pos hg0 (hc _))) i2
      have he := plan_euler hβ hσ ho hk h hp
      have c0 := hc (T + s)
      have c1 := hc (T + s + 1)
      set R := r (at' (T + s + 1)) with hR
      have hRp : 0 < R := by
        have x0 := Real.rpow_pos_of_pos c0 (-W.σ j)
        have x1 := Real.rpow_pos_of_pos c1 (-W.σ j)
        rw [he] at x0
        exact pos_of_mul_pos_right (pos_of_mul_pos_left x0 x1.le) hβ.le
      have hb : 0 < W.P.β j * R := mul_pos hβ hRp
      have hs0 : 0 < W.σ j := by linarith
      have hc1 : eatP W c r y j p (T + s + 1) ≤ θ * R * eatP W c r y j p (T + s) := by
        have e : eatP W c r y j p (T + s + 1)
            = (W.P.β j * R) ^ (1 / W.σ j) * eatP W c r y j p (T + s) := by
          have e2 : eatP W c r y j p (T + s + 1) ^ W.σ j
              = W.P.β j * R * eatP W c r y j p (T + s) ^ W.σ j := by
            rw [Real.rpow_neg c0.le, Real.rpow_neg c1.le] at he
            have x0 := (Real.rpow_pos_of_pos c0 (W.σ j)).ne'
            have x1 := (Real.rpow_pos_of_pos c1 (W.σ j)).ne'
            field_simp at he
            linarith
          rw [← Real.rpow_left_inj c1.le (by positivity) hs0.ne', e2,
            Real.mul_rpow (by positivity) c0.le, ← Real.rpow_mul hb.le,
            one_div_mul_cancel hs0.ne', Real.rpow_one]
        rw [e]
        exact mul_le_mul_of_nonneg_right (hθ _ (by omega) hp) c0.le
      refine ⟨by rw [hGs]; exact mul_pos i1 hRp, ?_⟩
      have hb2 : eatP W c r y j p (T + s + 1)
          = R * p (at' (T + s)) + y j (at' (T + s + 1)) - p (at' (T + s + 1)) := by
        unfold eatP cN; rw [ain_succ]
      have hy1 := hy (at' (T + s + 1))
      show G (s + 1) * η + g * eatP W c r y j p (T + s + 1) ≤ p (at' (T + s + 1))
      rw [hGs]
      have h3 := mul_le_mul_of_nonneg_left i2 hRp.le
      have h4 : (1 + g) * eatP W c r y j p (T + s + 1) ≤ g * (R * eatP W c r y j p (T + s)) := by
        have h5 : (1 + g) * θ = g := by linear_combination -hgw
        calc _ ≤ (1 + g) * (θ * R * eatP W c r y j p (T + s)) :=
              mul_le_mul_of_nonneg_left hc1 (by linarith)
          _ = (1 + g) * θ * (R * eatP W c r y j p (T + s)) := by ring
          _ = _ := by rw [h5]
      linarith
  set q : IHist Unit → ℝ := fun n => p n - if T ≤ n.1 then G (n.1 - T) * η else 0 with hq
  have hqa : ∀ s, q (at' s) = p (at' s) - if T ≤ s then G (s - T) * η else 0 := fun s => rfl
  have hcq : ∀ s, cN (W.house c) r y j q (at' s)
      = cN (W.house c) r y j p (at' s) + if s = T then η else 0 := fun s => by
    unfold cN
    rcases s with _ | s
    · rw [ain_zero, ain_zero, hqa]
      by_cases h0 : T = 0
      · rw [ite_eq_left (by omega), ite_eq_left h0.symm, h0]; simp [hG]; ring
      · rw [ite_eq_right (by omega), ite_eq_right (Ne.symm h0)]; ring
    · rw [ain_succ, ain_succ, hqa, hqa]
      by_cases h0 : s + 1 = T
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left h0, ← h0]; simp [hG]; ring
      · rw [ite_eq_right h0]
        by_cases h1 : T ≤ s
        · rw [ite_eq_left h1, ite_eq_left (by omega), show s + 1 - T = (s - T) + 1 by omega, hGs,
            show T + (s - T) + 1 = s + 1 by omega]; ring
        · rw [ite_eq_right h1, ite_eq_right (by omega)]; ring
  obtain ⟨hqp, d, hd, hv⟩ := val_up hβ hσ ho hη h.pos hcq
  have hlim : Limits (W.house c) j q := fun n => by
    refine ⟨?_, fun h0 => absurd ((hk _).symm.trans h0) one_ne_zero⟩
    rw [at_eq n, hqa]
    split_ifs with h0
    · have := (key (n.1 - T)).2
      rw [show T + (n.1 - T) = n.1 by omega] at this
      have := mul_pos hg0 (hc n.1)
      linarith
    · rw [sub_zero]; exact (h.limits _).1
  obtain ⟨N, h1, h2⟩ := ((h.best q hlim hqp (d / 2) (by linarith)).and (eventually_gt_atTop T)).exists
  rw [hv N h2] at h1
  linarith

end Plan

variable {F : Tech} {om : ℝ} {z : Plan (IHist Unit)} {a : I → IHist Unit → ℝ}

theorem bestP_of_alloc {j : I} (h : AllocI F om W c z a) :
    BestP W c (rI F om W c z) (yI F om W c z) j (a j) := ⟨h.limits j, h.pos j, h.best j⟩

/-- **More income at one date is a gain (PROVED)**, when plans are best and no other income of
the household changes. -/
theorem gain_here {j : I} (hβ : 0 < W.P.β j) (hσ : 1 < W.σ j) (ho : InfOK W lbar k)
    (h : AllocI F om W c z a) {y' : I → IHist Unit → ℝ} {t : ℕ} {η : ℝ} (hη : 0 < η)
    (hy : ∀ s, y' j (at' s) = yI F om W c z j (at' s) + if s = t then η else 0) :
    GainsI F om W c z a j (at' t) y' := by
  have hc : ∀ s, cN (W.house c) (rI F om W c z) y' j (a j) (at' s)
      = cN (W.house c) (rI F om W c z) (yI F om W c z) j (a j) (at' s) + if s = t then η else 0 :=
    fun s => by unfold cN; rw [hy]; ring
  obtain ⟨hqp, d, hd, hv⟩ := val_up hβ hσ ho hη (h.pos j) hc
  exact ⟨a j, h.limits j, fun _ _ => rfl, hqp, d, hd,
    ((eventually_gt_atTop t).mono fun N hN => (hv N hN).ge).frequently⟩

end Households

/-! ## The economy on the line of dates -/

/-- The levy is 35% of output at the second date and zero at every other. Financing is
always open. -/
noncomputable def noW : VInf Unit (Fin 2) (Fin 1) (Fin 1) :=
  { splitD noE ![1, 0] (19 / 20) (1 / 1000000) 0 (1 / 4) VotingRulesOnMenu.majorityRule (7 / 20) with
    lam := fun n => if n.1 = 1 then 7 / 20 else 0, kap := fun _ => 1, pr := fun _ => 1 }

instance : noW.Plain := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem noW_ok : InfOK noW (7 / 20) 0 where
  lam_nonneg := fun n => by
    show (0 : ℝ) ≤ if n.1 = 1 then 7 / 20 else 0
    split_ifs <;> norm_num
  lam_le := fun n => by
    show (if n.1 = 1 then (7 / 20 : ℝ) else 0) ≤ 7 / 20
    split_ifs <;> norm_num
  open_or := fun _ => Or.inr rfl
  rows := fun n => by rw [row_eq]; simp [noW]
  pr_pos := fun _ => one_pos
  pr_root := fun _ => rfl
  pr_sum := fun _ => by simp [noW]

variable {c : ℝ} {z : Plan (IHist Unit)} {a : Fin 2 → IHist Unit → ℝ}

theorem kN_zero : kN (noW.full c) plain z (at' 0) = 225 / 16 := by
  unfold kN
  show (match (itree Unit).par (at' 0) with | none => noP.K0 | some m => plain m (z m 0)) = _
  rw [par_zero]; rfl

theorem kN_succ (t : ℕ) : kN (noW.full c) plain z (at' (t + 1)) = z (at' t) 0 := by
  unfold kN
  show (match (itree Unit).par (at' (t + 1)) with | none => noP.K0 | some m => plain m (z m 0)) = _
  rw [par_succ]; rfl

theorem cap_zero : cap (noW.full c) z (at' 0) = 2209 / 5 := by
  unfold cap
  show (match (itree Unit).par (at' 0) with | none => capTot noP | some m => z m 1) = _
  rw [par_zero]; simp [capTot, noP]

theorem cap_succ (t : ℕ) : cap (noW.full c) z (at' (t + 1)) = z (at' t) 1 := by
  unfold cap
  show (match (itree Unit).par (at' (t + 1)) with | none => capTot noP | some m => z m 1) = _
  rw [par_succ]

theorem inner (t : ℕ) : Inner (noW.full c) (at' t) := ⟨at' (t + 1), par_succ t⟩

/-- **How the loop pays for compute.** At every node no more is invested than compute earns
there, and compute carried out is at least the floor `c`. -/
structure Paid (F : Tech) (W : VInf Unit (Fin 2) (Fin 1) (Fin 1)) (c : ℝ) (z : Plan (IHist Unit)) :
    Prop where
  rent : ∀ n, iT F (W.full c) plain z n ≤ rT F (W.full c) plain z n
  floor : ∀ n, c ≤ z n 1

section Facts

variable (h : AllocI (market noE) (omE noE) noW c z a)
include h

theorem split01 (n : IHist Unit) : 0 ≤ z n 2 ∧ z n 2 ≤ 1 / 4 := h.split_mem n

theorem tau_ok (n : IHist Unit) : 0 ≤ tauN (noW.full c) z n ∧ tauN (noW.full c) z n ≤ 7 / 20 := by
  have h1 := split01 h n
  have h2 := noW_ok.lam_nonneg n
  have h3 := noW_ok.lam_le n
  show 0 ≤ (1 - z n 2) * noW.lam n ∧ (1 - z n 2) * noW.lam n ≤ 7 / 20
  constructor <;> nlinarith

/-- In an allocation the owner has no pay, so it always carries claims. -/
theorem owner_holds (t : ℕ) : 0 < a 0 (at' t) := by
  have h1 := h.pos 0 (at' (t + 1))
  have h2 := (h.limits 0 (at' (t + 1))).1
  have h3 := (h.limits 0 (at' t)).1
  unfold cN at h1
  rw [ain_succ] at h1
  have h4 : yI (market noE) (omE noE) noW c z 0 (at' (t + 1)) = 0 := by
    show ell noE 0 * _ = 0
    rw [noE_ell.1, zero_mul]
  rw [h4] at h1
  refine h3.lt_of_ne fun e => ?_
  rw [← e, mul_zero] at h1
  linarith

theorem K_pos (t : ℕ) : 0 < kN (noW.full c) plain z (at' t) := by
  rcases t with _ | t
  · rw [kN_zero]; norm_num
  · rw [kN_succ, h.clear, Fin.sum_univ_two]
    exact add_pos_of_pos_of_nonneg (owner_holds h t) (h.limits 1 _).1

/-- In an allocation compute is there at every date, and neither rent nor investment is
negative. -/
theorem C_rn_i (t : ℕ) : 0 < cap (noW.full c) z (at' t) ∧
    0 ≤ rT (market noE) (noW.full c) plain z (at' t) ∧ 0 ≤ iT (market noE) (noW.full c) plain z (at' t) := by
  have key : ∀ t, 0 < cap (noW.full c) z (at' t) →
      0 ≤ rT (market noE) (noW.full c) plain z (at' t) ∧
        0 ≤ iT (market noE) (noW.full c) plain z (at' t) := fun t hC => by
    have ht := tau_ok h (at' t)
    have hr : 0 ≤ rT (market noE) (noW.full c) plain z (at' t) :=
      (rentM_corners noE_reg (K_pos h t) hC ht.1 (by show _ < 1 - (1 / 8 : ℝ) - 1 / 4; linarith)
        ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩).1
    refine ⟨hr, ?_⟩
    have h1 : 0 ≤ baseN (noW.full c) z (at' t) :=
      mul_nonneg (by show (0 : ℝ) ≤ 1 / 1000000; norm_num) (le_max_left _ _)
    have h2 : 0 ≤ topT (market noE) (noW.full c) plain z (at' t) :=
      le_min hr (mul_nonneg (by show (0 : ℝ) ≤ 1 / 1000000; norm_num) (le_max_left _ _))
    have h3 := h.share_mem (at' t)
    show 0 ≤ spT (market noE) (noW.full c) plain z (at' t) (z (at' t) 3)
    unfold spT
    rw [ite_eq_left (inner t)]
    nlinarith [mul_nonneg h3.1 h2, mul_nonneg (sub_nonneg.mpr h3.2) h1]
  induction t with
  | zero => have : 0 < cap (noW.full c) z (at' 0) := by rw [cap_zero]; norm_num
            exact ⟨this, key 0 this⟩
  | succ t ih =>
    have : 0 < cap (noW.full c) z (at' (t + 1)) := by
      rw [cap_succ, h.build]
      unfold capOutT
      rw [ite_eq_left (inner t)]
      exact add_pos_of_pos_of_nonneg
        (mul_pos (by show (0 : ℝ) < 1 - 19 / 20; norm_num) ih.1)
        (div_nonneg ih.2.2 (by show (0 : ℝ) ≤ 1 / 1000000; norm_num))
    exact ⟨this, key _ this⟩

theorem cap_next (t : ℕ) : cap (noW.full c) z (at' (t + 1)) = 1 / 20 * cap (noW.full c) z (at' t)
    + iT (market noE) (noW.full c) plain z (at' t) * 1000000 := by
  rw [cap_succ, h.build]
  unfold capOutT
  rw [ite_eq_left (inner t)]
  show (1 - 19 / 20 : ℝ) * _ + _ / (1 / 1000000) = _
  ring

theorem Y_nonneg (t : ℕ) : 0 ≤ yT (market noE) (noW.full c) plain z (at' t) := by
  have ht := tau_ok h (at' t)
  exact (YM_pos noE_reg (K_pos h t) (C_rn_i h t).1 ht.1
    (by show _ < 1 - (1 / 8 : ℝ) - 1 / 4; linarith)).le

omit h in
theorem pay_eq (j : Fin 2) (n : IHist Unit) : yI (market noE) (omE noE) noW c z j n
    = ell noE j * (1 / 5 * ((5 / 8 - tauN (noW.full c) z n) * yT (market noE) (noW.full c) plain z n)) := by
  show ell noE j * (omE noE * ((1 - (1 / 8 : ℝ) - 1 / 4 - _) * _)) = _
  rw [noE_om]; ring

omit h in
theorem ret_eq (n : IHist Unit) : rI (market noE) (omE noE) noW c z n
    = ((1 / 8 - z n 2 * noW.lam n) * yT (market noE) (noW.full c) plain z n
      + (rT (market noE) (noW.full c) plain z n - iT (market noE) (noW.full c) plain z n)
      + 1 / 4 * kN (noW.full c) plain z n) / kN (noW.full c) plain z n := by
  show ((1 / 8 - z n 2 * noW.lam n) * _ + (_ - _) + (1 - (3 / 4 : ℝ)) * _) / _ = _
  norm_num

/-- When investment is paid from the rent, claims return at least a quarter. -/
theorem ret_ge (hp : Paid (market noE) noW c z) (t : ℕ) :
    1 / 4 ≤ rI (market noE) (omE noE) noW c z (at' t) := by
  have hK := K_pos h t
  rw [ret_eq, le_div_iff₀ hK]
  have h1 := split01 h (at' t)
  have h2 := noW_ok.lam_nonneg (at' t)
  have h3 := noW_ok.lam_le (at' t)
  have h4 : 0 ≤ 1 / 8 - z (at' t) 2 * noW.lam (at' t) := by nlinarith
  have h5 := mul_nonneg h4 (Y_nonneg h t)
  linarith [hp.rent (at' t)]

theorem pay_nonneg (j : Fin 2) (n : IHist Unit) : 0 ≤ yI (market noE) (omE noE) noW c z j n := by
  rw [pay_eq]
  have h1 := tau_ok h n
  have h2 : 0 ≤ yT (market noE) (noW.full c) plain z n := by rw [at_eq n]; exact Y_nonneg h _
  exact mul_nonneg (ell_nonneg noE_reg j) (mul_nonneg (by norm_num) (mul_nonneg (by linarith) h2))

end Facts

/-! ## The first date -/

section Dates

variable (h : AllocI (market noE) (omE noE) noW c z a) (hp : Paid (market noE) noW c z)
include h

omit h in
theorem first_out : yT (market noE) (noW.full c) plain z (at' 0) = 375 ∧
    rT (market noE) (noW.full c) plain z (at' 0) = 0 := by
  have hh : 0 < √15 / 2 := by positivity
  have e2 : (√15 / 2) ^ 2 = 15 / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have e4 : (√15 / 2) ^ 4 = 225 / 16 := by
    rw [show (√15 / 2) ^ 4 = ((√15 / 2) ^ 2) ^ 2 by ring, e2]; norm_num
  have h0 : tauN (noW.full c) z (at' 0) = 0 := by
    show (1 - z (at' 0) 2) * (if (0 : ℕ) = 1 then (7 / 20 : ℝ) else 0) = 0
    simp
  have := market_idle (h := √15 / 2) (τ := 0) (C := 2209 / 5) hh (by norm_num) le_rfl (by norm_num)
    (by rw [e2]; norm_num)
  rw [e4, e2] at this
  refine ⟨?_, ?_⟩
  · show YM noE (kN (noW.full c) plain z (at' 0)) (cap (noW.full c) z (at' 0)) (tauN (noW.full c) z (at' 0)) = 375
    rw [kN_zero, cap_zero, h0, this.1]; norm_num
  · show rentM noE (kN (noW.full c) plain z (at' 0)) (cap (noW.full c) z (at' 0)) (tauN (noW.full c) z (at' 0)) = 0
    rw [kN_zero, cap_zero, h0, this.2]

include hp

theorem first_inv : iT (market noE) (noW.full c) plain z (at' 0) = 0 :=
  le_antisymm ((hp.rent _).trans_eq first_out.2) (C_rn_i h 0).2.2

/-- Compute at the second date. -/
theorem second_C : cap (noW.full c) z (at' 1) = (47 / 10) ^ 2 := by
  rw [cap_next h, first_inv h hp, cap_zero]; norm_num

/-- What the two households eat at the first date. -/
theorem first_eat : eatP noW c (rI (market noE) (omE noE) noW c z) (yI (market noE) (omE noE) noW c z) 0 (a 0) 0
      = 3225 / 64 - a 0 (at' 0) ∧
    eatP noW c (rI (market noE) (omE noE) noW c z) (yI (market noE) (omE noE) noW c z) 1 (a 1) 0
      = 375 / 8 - a 1 (at' 0) := by
  have e0 : noW.lam (at' 0) = 0 := by show (if (0 : ℕ) = 1 then (7 / 20 : ℝ) else 0) = 0; simp
  have er : rI (market noE) (omE noE) noW c z (at' 0) = (3225 / 64) / (225 / 16) := by
    rw [ret_eq, e0, first_out.1, first_out.2, first_inv h hp, kN_zero]; norm_num
  have h0 : tauN (noW.full c) z (at' 0) = 0 := by
    show (1 - z (at' 0) 2) * noW.lam (at' 0) = 0
    rw [e0, mul_zero]
  have ek : noW.P.K0 = 225 / 16 := rfl
  constructor
  · unfold eatP cN
    rw [ain_zero, er, pay_eq, noE_ell.1, ek]
    show _ * ((1 : ℝ) * _) + _ - _ = _
    norm_num
  · unfold eatP cN
    rw [ain_zero, er, pay_eq, noE_ell.2, h0, first_out.1, ek]
    show _ * ((0 : ℝ) * _) + _ - _ = _
    norm_num

end Dates

/-! ## The vote at the second date -/

/-- **A step of the contradiction.** Suppose there were an equilibrium paid from the rent and the
owner led. Then the vote at the second date would leave labour the part `t` of output,
with `t` one of two values. By `no_rule_NEGATIVE` there is no such equilibrium. -/
theorem second_vote (h : VoteEqI (market noE) (omE noE) noW c z a) (hp : Paid (market noE) noW c z)
    (hlead : a 1 (at' 0) < a 0 (at' 0)) {q : ℝ} (hq : 0 < q) (hK : z (at' 0) 0 = q ^ 4) :
    ∃ t Y rn, t = 11 / 40 + 7 / 20 * z (at' 1) 2 ∧ Y = yT (market noE) (noW.full c) plain z (at' 1) ∧
      rn = rT (market noE) (noW.full c) plain z (at' 1) ∧
      ((t = 11 / 40 ∧ q ≤ 10002 / 10000 ∧ Y = 256 * q ^ 2 * (121 / 1600) ∧ rn = 0) ∨
        (t = 13 / 40 ∧ 9994 / 10000 ≤ q ∧ Y = 376 / 5 * q * (13 / 40) ∧
          rn = 1 / 4 * (376 / 5 * q * (13 / 40)) - 2209 / 400)) := by
  have hA := h.toAllocI
  have e1 : noW.lam (at' 1) = 7 / 20 := by
    show (if (1 : ℕ) = 1 then (7 / 20 : ℝ) else 0) = 7 / 20
    simp
  have eK : kN (noW.full c) plain z (at' 1) = q ^ 4 := (kN_succ 0).trans hK
  have eC := second_C hA hp
  -- output and rent at each split
  have mI : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 4), 160 * q * (11 / 40 + 7 / 20 * s) ≤ 47 →
      YM noE (q ^ 4) ((47 / 10) ^ 2) ((1 - s) * (7 / 20)) = 256 * q ^ 2 * (11 / 40 + 7 / 20 * s) ^ 2 ∧
        rentM noE (q ^ 4) ((47 / 10) ^ 2) ((1 - s) * (7 / 20)) = 0 := fun s hs hr => by
    have e : 5 / 8 - (1 - s) * (7 / 20) = 11 / 40 + 7 / 20 * s := by ring
    have := market_idle (h := q) (τ := (1 - s) * (7 / 20)) (C := (47 / 10) ^ 2) hq (by norm_num)
      (by linarith [hs.2]) (by linarith [hs.1]) (by
        rw [e, show 256 * q ^ 2 * (11 / 40 + 7 / 20 * s) ^ 2 = (16 * q * (11 / 40 + 7 / 20 * s)) ^ 2 by ring]
        exact pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith [hs.1])) (by linarith) 2)
    rwa [e] at this
  have mF : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 4), 47 < 160 * q * (11 / 40 + 7 / 20 * s) →
      YM noE (q ^ 4) ((47 / 10) ^ 2) ((1 - s) * (7 / 20)) = 376 / 5 * q * (11 / 40 + 7 / 20 * s) ∧
        rentM noE (q ^ 4) ((47 / 10) ^ 2) ((1 - s) * (7 / 20))
          = 1 / 4 * (376 / 5 * q * (11 / 40 + 7 / 20 * s)) - 2209 / 400 := fun s hs hr => by
    have e : 5 / 8 - (1 - s) * (7 / 20) = 11 / 40 + 7 / 20 * s := by ring
    have := market_full (h := q) (τ := (1 - s) * (7 / 20)) (κ := 47 / 10) hq (by norm_num)
      (by linarith [hs.2]) (by linarith [hs.1]) (by
        rw [e, show 256 * q ^ 2 * (11 / 40 + 7 / 20 * s) ^ 2 = (16 * q * (11 / 40 + 7 / 20 * s)) ^ 2 by ring]
        exact pow_le_pow_left₀ (by norm_num) (by linarith) 2)
    rw [e] at this
    exact ⟨this.1.trans (by ring), this.2.trans (by ring)⟩
  -- the owner's income at each split
  set f : ℝ → ℝ := fun t => (1 / 8 - (t - 11 / 40) / (7 / 20) * (7 / 20))
      * YM noE (q ^ 4) ((47 / 10) ^ 2) ((1 - (t - 11 / 40) / (7 / 20)) * (7 / 20))
    + rentM noE (q ^ 4) ((47 / 10) ^ 2) ((1 - (t - 11 / 40) / (7 / 20)) * (7 / 20)) with hf
  have ms : ∀ t ∈ Set.Icc (11 / 40 : ℝ) (29 / 80),
      (t - 11 / 40) / (7 / 20) ∈ Set.Icc (0 : ℝ) (1 / 4) ∧ 11 / 40 + 7 / 20 * ((t - 11 / 40) / (7 / 20)) = t :=
    fun t ht => ⟨⟨by have := ht.1; exact div_nonneg (by linarith) (by norm_num),
      by rw [div_le_iff₀ (by norm_num)]; linarith [ht.2]⟩, by field_simp; ring⟩
  have hs01 := h.split_mem (at' 1)
  have hs0 : 0 ≤ z (at' 1) 2 := hs01.1
  have hs1 : z (at' 1) 2 ≤ 1 / 4 := hs01.2
  set t := 11 / 40 + 7 / 20 * z (at' 1) 2 with ht
  have htm : t ∈ Set.Icc (11 / 40 : ℝ) (29 / 80) := ⟨by linarith, by linarith⟩
  have ets : (t - 11 / 40) / (7 / 20) = z (at' 1) 2 := by rw [ht]; field_simp; ring
  set x := xN (noW.full c) plain z a (at' 1) 0 with hx
  have hxv : ∀ j, xN (noW.full c) plain z a (at' 1) j = a j (at' 0) / z (at' 0) 0 := fun j => by
    unfold xN
    rw [kN_succ 0]
    congr 1
  have hK0 : 0 < z (at' 0) 0 := by rw [hK]; positivity
  have hx0 : 0 < x := by rw [hx, hxv]; exact div_pos (owner_holds hA 0) hK0
  have inc : ∀ s, incT (market noE) (omE noE) (noW.full c) plain z a 0 (at' 1) s (cap (noW.full c) z (at' 1))
      = x * ((1 / 8 - s * (7 / 20)) * YM noE (q ^ 4) ((47 / 10) ^ 2) ((1 - s) * (7 / 20))
        + rentM noE (q ^ 4) ((47 / 10) ^ 2) ((1 - s) * (7 / 20))) := fun s => by
    have e0 : (noW.full c).lab 0 (at' 1) = 0 := noE_ell.1
    have e2 : (noW.full c).lam (at' 1) = 7 / 20 := e1
    unfold incT
    rw [e0, e2, zero_mul, add_zero, eK, eC]
    rfl
  have best : ∀ u ∈ Set.Icc (11 / 40 : ℝ) (29 / 80), f u ≤ f t := fun u hu => by
    by_contra hlt
    push Not at hlt
    refine h.split_unbeaten (at' 1) _ (ms u hu).1 ⟨{0}, ?_, ?_⟩
    · show 1 / 2 * ∑ i, xN (noW.full c) plain z a (at' 1) i < ∑ i ∈ {0}, xN (noW.full c) plain z a (at' 1) i
      rw [sum_singleton, Fin.sum_univ_two, hxv, hxv, ← add_div, ← mul_div_assoc]
      exact div_lt_div_of_pos_right (by linarith) hK0
    · intro i hi
      obtain rfl := mem_singleton.1 hi
      refine gain_here (t := 1) (η := x * (f u - f t)) (by show (0 : ℝ) < 1 / 1600; norm_num)
        (by show (1 : ℝ) < 2; norm_num) noW_ok hA (mul_pos hx0 (sub_pos.2 hlt)) fun s => ?_
      show (numsT (market noE) (omE noE) (noW.full c) plain z).2 0 (at' s) + _ = _ + _
      congr 1
      by_cases hs : s = 1
      · subst hs
        rw [ite_eq_left rfl, ite_eq_left rfl, inc, inc, hf]
        simp only [ets]
        ring
      · rw [ite_eq_right hs, ite_eq_right fun e => hs (congrArg Sigma.fst e)]
  have eY : yT (market noE) (noW.full c) plain z (at' 1)
      = YM noE (q ^ 4) ((47 / 10) ^ 2) ((1 - z (at' 1) 2) * (7 / 20)) := by
    show YM noE (kN (noW.full c) plain z (at' 1)) (cap (noW.full c) z (at' 1))
      ((1 - z (at' 1) 2) * noW.lam (at' 1)) = _
    rw [eK, eC, e1]
  have eR : rT (market noE) (noW.full c) plain z (at' 1)
      = rentM noE (q ^ 4) ((47 / 10) ^ 2) ((1 - z (at' 1) 2) * (7 / 20)) := by
    show rentM noE (kN (noW.full c) plain z (at' 1)) (cap (noW.full c) z (at' 1))
      ((1 - z (at' 1) 2) * noW.lam (at' 1)) = _
    rw [eK, eC, e1]
  refine ⟨t, _, _, rfl, rfl, rfl, ?_⟩
  rcases owner_picks hq htm (f := f)
    (fun s hs hr => by
      obtain ⟨m1, m2⟩ := ms s hs
      obtain ⟨y1, y2⟩ := mI _ m1 (by rw [m2]; exact hr)
      rw [hf]; simp only [y1, y2, m2]; unfold idleF; ring)
    (fun s hs hr => by
      obtain ⟨m1, m2⟩ := ms s hs
      obtain ⟨y1, y2⟩ := mF _ m1 (by rw [m2]; exact hr)
      rw [hf]; simp only [y1, y2, m2]; unfold fullF; ring) best with ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩
  · left
    obtain ⟨y1, y2⟩ := mI _ ⟨hs0, hs1⟩ g2
    refine ⟨g1, g3, ?_, ?_⟩
    · rw [eY, y1, ← ht, g1]; norm_num
    · rw [eR, y2]
  · right
    obtain ⟨y1, y2⟩ := mF _ ⟨hs0, hs1⟩ g2
    refine ⟨g1, g3, ?_, ?_⟩
    · rw [eY, y1, ← ht, g1]
    · rw [eR, y2, ← ht, g1]

/-! ## The counterexample -/

/-- The Euler inequality at patience `1/1600` and curvature two. -/
theorem euler_two {r x y : ℝ} (hr : 0 ≤ r) (hx : 0 < x) (hy : 0 < y)
    (h : 1 / 1600 * r * y ^ (-2 : ℝ) ≤ x ^ (-2 : ℝ)) : √r / 40 * x ≤ y := by
  rw [Real.rpow_neg hx.le, Real.rpow_neg hy.le, Real.rpow_two, Real.rpow_two] at h
  have h2 : (√r / 40 * x) ^ 2 ≤ y ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt hr]
    have h3 := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ x ^ 2 * y ^ 2)
    have e1 : 1 / 1600 * r * (y ^ 2)⁻¹ * (x ^ 2 * y ^ 2) = 1 / 1600 * r * x ^ 2 := by field_simp
    have e2 : (x ^ 2)⁻¹ * (x ^ 2 * y ^ 2) = y ^ 2 := by field_simp
    rw [e1, e2] at h3
    linarith
  exact le_of_sq_le_sq h2 hy.le

theorem mix_le {b t s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (hb : b ≤ 1 / 1000) (ht : t ≤ 1 / 1000) :
    b + s * (t - b) ≤ 2 / 1000 := by
  nlinarith [mul_nonneg h0 (sub_nonneg.2 ht), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hb)]

theorem euler_two' {r x y : ℝ} (hr : 0 ≤ r) (hx : 0 < x) (hy : 0 < y)
    (h : x ^ (-2 : ℝ) = 1 / 1600 * r * y ^ (-2 : ℝ)) : y = √r / 40 * x := by
  rw [Real.rpow_neg hx.le, Real.rpow_neg hy.le, Real.rpow_two, Real.rpow_two] at h
  have h2 : y ^ 2 = (√r / 40 * x) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt hr]
    field_simp at h
    linarith
  exact (pow_left_inj₀ hy.le (by positivity) two_ne_zero).1 h2

set_option maxHeartbeats 800000 in
/-- **NEGATIVE: without the rule on the use of compute there may be no equilibrium that pays for
its compute.** In this economy there is none with no last date in which investment is
paid from the rent and compute keeps its floor `c`, whatever `c` is. -/
theorem no_rule_NEGATIVE (c : ℝ) :
    ¬ ∃ z a, VoteEqI (market noE) (omE noE) noW c z a ∧ Paid (market noE) noW c z := by
  rintro ⟨z, a, h, hp⟩
  have hA := h.toAllocI
  have hβ : ∀ j, 0 < noW.P.β j := fun _ => by show (0 : ℝ) < 1 / 1600; norm_num
  have hσ : ∀ j, 1 < noW.σ j := fun _ => by show (1 : ℝ) < 2; norm_num
  have hB := fun j => bestP_of_alloc hA (j := j)
  set r := rI (market noE) (omE noE) noW c z with hr
  set y := yI (market noE) (omE noE) noW c z with hy
  have hret := ret_ge hA hp
  have hCc : c ≤ (47 / 10) ^ 2 := by
    rw [← second_C hA hp, cap_succ]; exact hp.floor _
  -- saving at the second date
  have small : ∀ j, a j (at' 1) ≤ 1 / 20 * (eatP noW c r y j (a j) 1 + a j (at' 1)) := fun j =>
    saves_little (hβ j) (hσ j) noW_ok (fun _ => rfl) (hB j) (pay_nonneg hA j) (by norm_num)
      (by norm_num) 1 fun t _ _ => by
        have h1 := hret (t + 1)
        show (1 / 1600 * r (at' (t + 1))) ^ (1 / 2 : ℝ) ≤ 1 / 20 * r (at' (t + 1))
        rw [← Real.sqrt_eq_rpow]
        refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
        nlinarith
  have e1 : ∀ j, eatP noW c r y j (a j) 1 = r (at' 1) * a j (at' 0) + y j (at' 1) - a j (at' 1) := fun j => by
    unfold eatP cN; rw [ain_succ]
  have hR := hret 1
  set R := r (at' 1) with hRd
  set ρ := √R with hρ
  have hρ2 : ρ ^ 2 = R := Real.sq_sqrt (by linarith)
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 (by linarith)
  obtain ⟨f0, f1⟩ := first_eat hA hp
  have p0 : 0 < eatP noW c r y 0 (a 0) 0 := (hB 0).pos _
  have p1 : 0 < eatP noW c r y 1 (a 1) 0 := (hB 1).pos _
  have g0 := euler_two (by linarith) p0 ((hB 0).pos (at' 1))
    (plan_euler_ge (hβ 0) (hσ 0) noW_ok (fun _ => rfl) (hB 0) 0)
  have g1 := euler_two (by linarith) p1 ((hB 1).pos (at' 1))
    (plan_euler_ge (hβ 1) (hσ 1) noW_ok (fun _ => rfl) (hB 1) 0)
  have g0' := euler_two' (by linarith) p0 ((hB 0).pos (at' 1))
    (plan_euler (hβ 0) (hσ 0) noW_ok (fun _ => rfl) (hB 0) (owner_holds hA 0))
  have g1' := fun q => euler_two' (by linarith) p1 ((hB 1).pos (at' 1))
    (plan_euler (hβ 1) (hσ 1) noW_ok (fun _ => rfl) (hB 1) (t := 0) q)
  change ρ / 40 * eatP noW c r y 0 (a 0) 0 ≤ eatP noW c r y 0 (a 0) 1 at g0
  change ρ / 40 * eatP noW c r y 1 (a 1) 0 ≤ eatP noW c r y 1 (a 1) 1 at g1
  change eatP noW c r y 0 (a 0) 1 = ρ / 40 * eatP noW c r y 0 (a 0) 0 at g0'
  change 0 < a 1 (at' 0) → eatP noW c r y 1 (a 1) 1 = ρ / 40 * eatP noW c r y 1 (a 1) 0 at g1'
  have y0 : y 0 (at' 1) = 0 := by rw [hy, pay_eq, noE_ell.1, zero_mul]
  have s0 := small 0
  have s1 := small 1
  rw [e1] at g0 g0' s0
  rw [e1] at g1 s1
  rw [f0] at p0 g0 g0'
  rw [f1] at p1 g1
  rw [y0] at g0 g0' s0
  have a0 := owner_holds hA 0
  have a1 : 0 ≤ a 1 (at' 0) := (h.limits 1 _).1
  have b0 : 0 < a 0 (at' 1) := owner_holds hA 1
  have b1 : 0 ≤ a 1 (at' 1) := (h.limits 1 _).1
  have w1 := pay_nonneg hA 1 (at' 1)
  change 0 ≤ y 1 (at' 1) at w1
  have hK : z (at' 0) 0 = a 0 (at' 0) + a 1 (at' 0) := by rw [h.clear, Fin.sum_univ_two]
  have hK2 : z (at' 1) 0 = a 0 (at' 1) + a 1 (at' 1) := by rw [h.clear, Fin.sum_univ_two]
  have o1 : 19 / 20 * (ρ ^ 2 * a 0 (at' 0)) ≤ ρ / 40 * (3225 / 64 - a 0 (at' 0)) := by
    rw [hρ2]; linarith
  have o2 : 0 < a 1 (at' 0) → 19 / 20 * (ρ ^ 2 * a 1 (at' 0) + y 1 (at' 1))
      ≤ ρ / 40 * (375 / 8 - a 1 (at' 0)) := fun q => by
    have := g1' q
    rw [e1, f1] at this
    rw [hρ2]; linarith
  have lead := owner_leads hρ0 a0.le w1 (by rw [hρ2]; linarith) o2
  set K := z (at' 0) 0 with hKd
  have hKp : 0 < K := by linarith
  set q := K ^ (1 / 4 : ℝ) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hKp _
  have hqK : K = q ^ 4 := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hKp.le]; norm_num
  obtain ⟨t, Y, rn, ht, hY, hrn, hcase⟩ := second_vote h hp lead hq0 hqK
  have l1 : noW.lam (at' 1) = 7 / 20 := by
    show (if (1 : ℕ) = 1 then (7 / 20 : ℝ) else 0) = 7 / 20
    simp
  obtain ⟨hCp, hrn0, hi0⟩ := C_rn_i hA 1
  have hi1 := hp.rent (at' 1)
  set i := iT (market noE) (noW.full c) plain z (at' 1) with hi
  rw [← hrn] at hrn0 hi1
  have er : ρ ^ 2 * K = (2 / 5 - t) * Y + (rn - i) + 1 / 4 * K := by
    rw [hρ2, hRd, hr, ret_eq, kN_succ 0, ← hKd, div_mul_cancel₀ _ hKp.ne', l1, hY, hrn, ht]; ring
  have ew : y 1 (at' 1) = 1 / 5 * (t * Y) := by
    have : tauN (noW.full c) z (at' 1) = (1 - z (at' 1) 2) * (7 / 20) := by
      show (1 - z (at' 1) 2) * noW.lam (at' 1) = _
      rw [l1]
    rw [hy, pay_eq, noE_ell.2, this, ← hY, ht]; ring
  rcases hcase with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩
  · have i0 : i = 0 := le_antisymm (hi1.trans_eq c4) hi0
    refine idle_too_much hq0 hρ0 hqK c2 ?_ ?_
    · rw [er, c1, c3, c4, i0]; ring
    · have := ew
      rw [c1, c3] at this
      rw [← this, hρ2, hK]
      linarith
  · have hKM : K ≤ 98 := by linarith
    have hq4 : q ≤ 16 / 5 := by
      by_contra hlt
      push Not at hlt
      have := pow_lt_pow_left₀ hlt (by norm_num) (four_ne_zero)
      rw [← hqK] at this
      norm_num at this
      linarith
    have hinv : i ≤ 2 / 1000 := by
      have k0 : 0 < z (at' 1) 0 := by linarith
      have k1 : z (at' 1) 0 ≤ 2 ^ 4 := by
        have e2 : R * K = R * a 0 (at' 0) + R * a 1 (at' 0) := by rw [hK]; ring
        rw [hρ2] at er
        rw [c1, c3, c4] at er
        rw [c1, c3] at ew
        rw [hK2]
        linarith
      have d1 : (noW.full c).prod.D (z (at' 1) 0) ≤ 80 := by
        show (CompleteLoopHoursLasts.low noE ((1 - 0) * (7 / 20))).D (z (at' 1) 0) ≤ 80
        rw [CompleteLoopHoursLasts.low_D noE_reg (by norm_num)
          (by show _ < 1 - (1 / 8 : ℝ) - 1 / 4; norm_num) k0]
        refine (demS_mono noE_reg k0 k1 (by norm_num) le_rfl
          (by show _ < 1 - (1 / 8 : ℝ) - 1 / 4; norm_num)).trans ?_
        rw [dem (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      have b1' : baseN (noW.full c) z (at' 1) ≤ 1 / 1000 := by
        show 1 / 1000000 * max 0 (c - (1 - 19 / 20) * cap (noW.full c) z (at' 1)) ≤ 1 / 1000
        have : max 0 (c - (1 - 19 / 20) * cap (noW.full c) z (at' 1)) ≤ 1000 :=
          max_le (by norm_num) (by linarith)
        linarith
      have t1 : topT (market noE) (noW.full c) plain z (at' 1) ≤ 1 / 1000 := by
        refine (min_le_right _ _).trans ?_
        show 1 / 1000000 * max 0 ((noW.full c).prod.D (z (at' 1) 0)
          - (1 - 19 / 20) * cap (noW.full c) z (at' 1)) ≤ 1 / 1000
        have : max 0 ((noW.full c).prod.D (z (at' 1) 0)
          - (1 - 19 / 20) * cap (noW.full c) z (at' 1)) ≤ 1000 :=
          max_le (by norm_num) (by linarith)
        linarith
      have s3 := h.share_mem (at' 1)
      have e3 : i = baseN (noW.full c) z (at' 1) + z (at' 1) 3
          * (topT (market noE) (noW.full c) plain z (at' 1) - baseN (noW.full c) z (at' 1)) := by
        rw [hi]; unfold iT spT; exact ite_eq_left (inner 1)
      rw [e3]; exact mix_le s3.1 s3.2 b1' t1
    refine full_too_little hq0 hρ0 hqK c2 hi0 hinv hK a1 (by linarith) ?_ o1 fun q' => ?_
    · rw [er, c1, c3, c4]; ring
    · have := o2 q'
      rwa [ew, c1, c3] at this

/-- **NEGATIVE, with no floor on compute.** When `c` is not above zero there is no vote
equilibrium at all. Nothing has to be asked of investment. -/
theorem no_rule_no_floor_NEGATIVE {c : ℝ} (hc : c ≤ 0) :
    ¬ ∃ z a, VoteEqI (market noE) (omE noE) noW c z a := by
  rintro ⟨z, a, h⟩
  refine no_rule_NEGATIVE c ⟨z, a, h, fun n => ?_, fun n => ?_⟩
  · rw [at_eq n]
    obtain ⟨h1, h2, -⟩ := C_rn_i h.toAllocI n.1
    have hb : baseN (noW.full c) z (at' n.1) = 0 := by
      show 1 / 1000000 * max 0 (c - (1 - 19 / 20) * cap (noW.full c) z (at' n.1)) = 0
      rw [max_eq_left (by linarith), mul_zero]
    have h3 := h.share_mem (at' n.1)
    have h4 : topT (market noE) (noW.full c) plain z (at' n.1)
        ≤ rT (market noE) (noW.full c) plain z (at' n.1) := min_le_left _ _
    unfold iT spT
    rw [ite_eq_left (inner n.1), hb]
    nlinarith [mul_nonneg h3.1 (sub_nonneg.2 h4), mul_nonneg (sub_nonneg.2 h3.2) h2]
  · rw [at_eq n, ← cap_succ (c := c) (z := z) n.1]
    exact hc.trans (C_rn_i h.toAllocI (n.1 + 1)).1.le

/-- **With the rule the same economy has an equilibrium (PROVED).** The levy, the voters, the
technology and the start are those of `no_rule_NEGATIVE`. Only the use of compute differs. The
floor on compute is above zero and comes with the equilibrium. -/
theorem rule_restores : ∃ (c : ℝ) (z : Plan (IHist Unit)) (a : Fin 2 → IHist Unit → ℝ), 0 < c ∧
    VoteEqI (idleMarket noE ((1 - 0) * (7 / 20))) (omE noE) noW c z a ∧
      Paid (idleMarket noE ((1 - 0) * (7 / 20))) noW c z := by
  obtain ⟨m0, M, c, ch, -, -, -, h4, hall⟩ := hours_limit.{0} noE_core (fun j => by
    fin_cases j
    · right
      show (1 / 1600 : ℝ) * (1 - 3 / 4) ^ (1 - 2 : ℝ) < 1
      rw [show (1 - 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]; norm_num
    · left; norm_num [noE]) 0
  obtain ⟨z, a, hv, hB, hf, g, hz, -⟩ := hall Unit noW rfl noW_ok
  obtain ⟨h5, h6⟩ := idle_of_sim noE_core rfl noW_ok hv hB hf g hz
  exact ⟨c, z, a, h4, h5, h6, fun n => (hB.compute n).1⟩

end CompleteLoopHoursNoRule

#print axioms CompleteLoopHoursNoRule.owner_picks
#print axioms CompleteLoopHoursNoRule.owner_leads
#print axioms CompleteLoopHoursNoRule.idle_too_much
#print axioms CompleteLoopHoursNoRule.full_too_little
#print axioms CompleteLoopHoursNoRule.noP_regular
#print axioms CompleteLoopHoursNoRule.noE_reg
#print axioms CompleteLoopHoursNoRule.noE_core
#print axioms CompleteLoopHoursNoRule.noE_uc
#print axioms CompleteLoopHoursNoRule.noE_Th
#print axioms CompleteLoopHoursNoRule.noE_ell
#print axioms CompleteLoopHoursNoRule.noE_om
#print axioms CompleteLoopHoursNoRule.noE_ex
#print axioms CompleteLoopHoursNoRule.noE_D1
#print axioms CompleteLoopHoursNoRule.idle_out
#print axioms CompleteLoopHoursNoRule.dem
#print axioms CompleteLoopHoursNoRule.market_idle
#print axioms CompleteLoopHoursNoRule.market_full
#print axioms CompleteLoopHoursNoRule.crra_lt
#print axioms CompleteLoopHoursNoRule.val_line
#print axioms CompleteLoopHoursNoRule.val_up
#print axioms CompleteLoopHoursNoRule.saves_little
#print axioms CompleteLoopHoursNoRule.bestP_of_alloc
#print axioms CompleteLoopHoursNoRule.gain_here
#print axioms CompleteLoopHoursNoRule.noW_ok
#print axioms CompleteLoopHoursNoRule.kN_zero
#print axioms CompleteLoopHoursNoRule.kN_succ
#print axioms CompleteLoopHoursNoRule.cap_zero
#print axioms CompleteLoopHoursNoRule.cap_succ
#print axioms CompleteLoopHoursNoRule.inner
#print axioms CompleteLoopHoursNoRule.split01
#print axioms CompleteLoopHoursNoRule.tau_ok
#print axioms CompleteLoopHoursNoRule.owner_holds
#print axioms CompleteLoopHoursNoRule.K_pos
#print axioms CompleteLoopHoursNoRule.C_rn_i
#print axioms CompleteLoopHoursNoRule.cap_next
#print axioms CompleteLoopHoursNoRule.Y_nonneg
#print axioms CompleteLoopHoursNoRule.pay_eq
#print axioms CompleteLoopHoursNoRule.ret_eq
#print axioms CompleteLoopHoursNoRule.ret_ge
#print axioms CompleteLoopHoursNoRule.pay_nonneg
#print axioms CompleteLoopHoursNoRule.first_out
#print axioms CompleteLoopHoursNoRule.first_inv
#print axioms CompleteLoopHoursNoRule.second_C
#print axioms CompleteLoopHoursNoRule.first_eat
#print axioms CompleteLoopHoursNoRule.second_vote
#print axioms CompleteLoopHoursNoRule.euler_two
#print axioms CompleteLoopHoursNoRule.mix_le
#print axioms CompleteLoopHoursNoRule.euler_two'
#print axioms CompleteLoopHoursNoRule.no_rule_NEGATIVE
#print axioms CompleteLoopHoursNoRule.no_rule_no_floor_NEGATIVE
#print axioms CompleteLoopHoursNoRule.rule_restores
