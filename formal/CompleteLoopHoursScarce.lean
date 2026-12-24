/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopHoursVote
import CompleteLoopTree
import CompleteLoopComputeRent

/-!
# One best split when compute is scarce

**Status: PROVED.**

`CompleteLoopHoursVote` shows that a vote on the split of the levy has an
unbeaten outcome at given capital, capacity and prices, although payoffs can
have two peaks. For a whole path the votes branch uses the limit of smoothed
votes (`CompleteLoopVoteBallot.ballot_limit`), which asks that each household
has a slope, continuous along the way, that points to every option it gains
from. This file gives that slope when compute is scarce at every split.

## The argument

When capacity binds, output is a constant times `ν^p`, where `ν` is what wages
keep of output after the levy on them. The constant holds capital and
capacity. So the part of a payoff that the split moves is

  `ν^p (A - B ν)`, `A = x (1 - lam) - l η`, `B = x - l/(1+ψ)`,

times the same positive constant for every household, where `x` is the claim
share and `l` the labour share. Coming pay enters as a constant. The bracket is
the household's share of output, which is positive. A function of this form has one
hump (`hump`), and its slope has the sign of `p A - (1+p) B ν` (`slopeS`).

## Results

- `core_lt`, `core_sign`, `best_split`, `gain_sign` (**PROVED**): for every mix
  of claims and labour there is one best split (`bestS`, in closed form), and
  a household gains from a change only if its slope points that way.
- **The best split holds neither capital, capacity nor coming prices.** It
  moves with the claim share, the labour share and the levy alone, and
  continuously with both shares (`bestS_cont`, **PROVED**).
- `ballot_limit_scarce` (**PROVED**): the ballot limit with chosen hours, for
  any slopes that tend to a positive multiple of `slopeS`. Weights, claims
  and the median household may change along the way.
- `smoothed_votes_settle` (**PROVED**): the sequences it asks for exist at any
  data, and lead to an unbeaten split.
- `decider_split` (**PROVED**): when one household is decisive alone, its best
  split is the one unbeaten split. For an owner without labour it does not
  depend on its claims (`bestS_owner`), so it is one number on every path.
- `binds_of_le`, `slack_of_ge` (**PROVED**): compute is scarce up to demand at
  slack capacity (`demS`) and slack from there on.
- `scarce_box` (**PROVED**): compute is scarce at every split on a whole box of
  capital and capacity once the most capacity is at most `demS` at the least
  capital, with the whole levy on wages.
- `demS_scale`, `scarce_lasts` (**PROVED**): demand is a power of capital. If
  capital keeps at least the part `t` of itself and `1 - dc ≤ t^e`, and nobody
  builds beyond next date's demand, scarcity lasts from date to date.
- `scarce_witness` (**PROVED**, non-vacuity): three households with three
  different best splits.

## NEGATIVE

- `owner_jumps`, `owner_jumps_NEGATIVE`: drop only scarcity at every split. As
  capacity passes from scarce to slack the owner's best split jumps from one
  peak to the other, and no continuous choice exists.
- `claim_votes_jump_NEGATIVE`: with votes by claims the voted split can jump
  even under scarcity, where the majority of claims changes hands. So the
  voted split itself is not a continuous function. The limit of smoothed
  votes does not need it to be.

## Limits

- **OPEN: whole paths.** The fixed point on the tree and the capital range by
  node are the work of the votes and capital range branches. This file gives
  the ballot's part.
- **OPEN: scarcity on primitives.** `scarce_box` and `scarce_lasts` ask for a
  range of capital or a bound on its fall. The range on the tree depends on
  the least capacity, so the two have to be settled together.
- **OPEN: no equilibrium path at all.** The jump of the owner's best split
  shows that the argument here fails without scarcity. An economy with no
  path of voted splits is not given.
- `Room`: the levy is below labour's share and below capital's and compute's
  together, and the levy by labour share is small enough. Claims are not
  negative.
- Levy, claims and prices are given at the vote. Wealth does not change hours.
-/

namespace CompleteLoopHoursScarce

open Finset Filter Topology
open Set (Icc)
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopRationed
open CompleteLoopVoteEconomy CompleteLoopHours CompleteLoopHoursMarket
open CompleteLoopVoteBallot CompleteLoopHoursVote
open CompleteLoopJoins (theta)

/-! ## One hump -/

/-- **One hump (PROVED).** Where `A - B a` is positive, moving from `a`
against the sign of `p A - (1+p) B a` lowers `x^p (A - B x)`. -/
theorem hump {p A B a b : ℝ} (hp : 0 < p) (ha : 0 < a) (hb : 0 < b) (hne : b ≠ a)
    (hpos : 0 < A - B * a) (h : (b - a) * (p * A - (1 + p) * B * a) ≤ 0) :
    b ^ p * (A - B * b) < a ^ p * (A - B * a) := by
  have hz : 0 < b / a := div_pos hb ha
  have hz1 : b / a ≠ 1 := fun h => hne ((div_eq_one_iff_eq ha.ne').mp h)
  have hlog := Real.log_lt_sub_one_of_pos hz hz1
  have hexp : 1 - p * Real.log (b / a) ≤ (b / a) ^ (-p) := by
    rw [Real.rpow_def_of_pos hz]
    have := Real.add_one_le_exp (Real.log (b / a) * -p)
    linarith
  have hzp := Real.rpow_pos_of_pos hz p
  have hb' : b = a * (b / a) := by field_simp
  have h1 : 1 - p * (b / a - 1) < (b / a) ^ (-p) := by nlinarith
  have h2 : A - B * b ≤ (A - B * a) * (1 - p * (b / a - 1)) := by
    have e : (A - B * a) * (1 - p * (b / a - 1)) - (A - B * b)
        = -((b - a) * (p * A - (1 + p) * B * a)) / a := by field_simp; ring
    have := div_nonneg (neg_nonneg.mpr h) ha.le
    linarith
  have h3 : A - B * b < (A - B * a) * (b / a) ^ (-p) :=
    h2.trans_lt (mul_lt_mul_of_pos_left h1 hpos)
  have e1 : b ^ p = a ^ p * (b / a) ^ p := by
    rw [← Real.mul_rpow ha.le hz.le, mul_div_cancel₀ _ ha.ne']
  have hap := Real.rpow_pos_of_pos ha p
  calc b ^ p * (A - B * b) < b ^ p * ((A - B * a) * (b / a) ^ (-p)) :=
        mul_lt_mul_of_pos_left h3 (Real.rpow_pos_of_pos hb p)
    _ = a ^ p * (A - B * a) * ((b / a) ^ p * (b / a) ^ (-p)) := by rw [e1]; ring
    _ = _ := by rw [← Real.rpow_add hz]; simp

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]

/-! ## Payoffs when compute is scarce -/

section Defs

variable (E : HEcon I κ J) (lam η : ℝ)

/-- What wages keep of output after the levy on them. -/
def nuS (s : ℝ) : ℝ := 1 - E.P.α - E.P.γ - (1 - s) * lam

/-- The power of `nuS` in output when capacity binds. -/
noncomputable def pw : ℝ := r2 E.P / (qx E - r2 E.P)

/-- The first number of a household's payoff, at claim share `x` and labour share `l`. -/
def AS (x l : ℝ) : ℝ := x * (1 - lam) - l * η

/-- The second number. -/
noncomputable def BS (x l : ℝ) : ℝ := x - l / (1 + E.ψ)

/-- **The marginal gain from moving the levy to capital income**, up to a
positive factor. It holds claims, labour, the levy and the split, and
neither capital nor capacity nor coming prices. -/
noncomputable def slopeS (x l s : ℝ) : ℝ :=
  pw E * AS lam η x l - (1 + pw E) * BS E x l * nuS E lam s

/-- The part of the payoff that the split moves. -/
noncomputable def core (x l s : ℝ) : ℝ :=
  nuS E lam s ^ pw E * (AS lam η x l - BS E x l * nuS E lam s)

open Classical in
/-- **A household's best split when compute is scarce.** -/
noncomputable def bestS (x l : ℝ) : ℝ :=
  if BS E x l ≤ 0 then 1
  else max 0 (min 1 ((pw E * AS lam η x l / ((1 + pw E) * BS E x l)
    - (1 - E.P.α - E.P.γ - lam)) / lam))

/-- Demand for compute at chosen hours when capacity is slack. -/
noncomputable def demS (K τ : ℝ) : ℝ :=
  computeAt (atL E.P (N1 { E with τ := τ } K)) K

end Defs

/-- **The room of the vote**: the levy is less than labour's share and than
capital's and compute's together, and the levy by labour share leaves
something of net pay when the whole levy is on wages. -/
structure Room (E : HEcon I κ J) (lam η : ℝ) : Prop where
  pos : 0 < lam
  wage : lam < 1 - E.P.α - E.P.γ
  cap : lam < E.P.α + E.P.γ
  head : η * (1 + E.ψ) < 1 - E.P.α - E.P.γ - lam

section Scarce

variable {E : HEcon I κ J} (H : HReg E) {lam η : ℝ} (R : Room E lam η)
include H

theorem pw_pos : 0 < pw E := div_pos (one_sub_ag_pos H) (sub_pos.mpr (r2_lt H))

include R

omit H in
theorem nuS_pos {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < nuS E lam s := by
  have := mul_nonneg hs.1 R.pos.le
  have := R.wage
  unfold nuS; linarith

/-- The share of output a household gets is positive at every split. -/
theorem share_pos {x l s : ℝ} (hx : 0 ≤ x) (hl : 0 ≤ l) (hxl : 0 < x + l)
    (hs : s ∈ Icc (0 : ℝ) 1) : 0 < AS lam η x l - BS E x l * nuS E lam s := by
  have h1 := one_add_psi H
  have hsl := mul_nonneg hs.1 R.pos.le
  have hsl' : s * lam ≤ lam := by nlinarith [hs.2, R.pos]
  have e : AS lam η x l - BS E x l * nuS E lam s
      = x * (E.P.α + E.P.γ - s * lam) + l * ((nuS E lam s - η * (1 + E.ψ)) / (1 + E.ψ)) := by
    unfold AS BS nuS; field_simp; ring
  have h2 : 0 < E.P.α + E.P.γ - s * lam := by linarith [R.cap]
  have h3 : 0 < (nuS E lam s - η * (1 + E.ψ)) / (1 + E.ψ) := by
    refine div_pos ?_ h1
    have := R.head
    unfold nuS; linarith
  rw [e]
  rcases hx.eq_or_lt with h | h
  · rw [← h] at hxl ⊢
    have : 0 < l := by linarith
    have := mul_pos this h3
    linarith
  · have := mul_pos h h2
    have := mul_nonneg hl h3.le
    linarith

/-- **One peak for every household (PROVED).** Against the sign of its slope
a household only loses, whatever its claims and labour. -/
theorem core_lt {x l s s' : ℝ} (hx : 0 ≤ x) (hl : 0 ≤ l) (hxl : 0 < x + l) (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (hne : s' ≠ s) (h : (s' - s) * slopeS E lam η x l s ≤ 0) :
    core E lam η x l s' < core E lam η x l s := by
  have e : nuS E lam s' - nuS E lam s = lam * (s' - s) := by unfold nuS; ring
  refine hump (pw_pos H) (nuS_pos R hs) (nuS_pos R hs') (fun h => hne ?_)
    (share_pos H R hx hl hxl hs) ?_
  · have h0 : lam * (s' - s) = 0 := by rw [← e, h, sub_self]
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact absurd h1 R.pos.ne'
    · linarith
  · rw [e, mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos R.pos.le h

/-- **The slope inequality in the form a ballot needs (PROVED).** -/
theorem core_sign {x l s s' : ℝ} (hx : 0 ≤ x) (hl : 0 ≤ l) (hxl : 0 < x + l)
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (h : core E lam η x l s < core E lam η x l s') : 0 < (s' - s) * slopeS E lam η x l s := by
  by_contra hc
  rcases eq_or_ne s' s with he | hne
  · rw [he] at h; exact lt_irrefl _ h
  · exact lt_asymm h (core_lt H R hx hl hxl hs hs' hne (not_lt.mp hc))

omit H R in
theorem bestS_mem (x l : ℝ) : bestS E lam η x l ∈ Icc (0 : ℝ) 1 := by
  unfold bestS
  split_ifs
  · norm_num
  · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- **One best split for every mix of claims and labour (PROVED).** -/
theorem bestS_best {x l s : ℝ} (hx : 0 ≤ x) (hl : 0 ≤ l) (hxl : 0 < x + l)
    (hs : s ∈ Icc (0 : ℝ) 1) (hne : s ≠ bestS E lam η x l) :
    core E lam η x l s < core E lam η x l (bestS E lam η x l) := by
  have hp := pw_pos H
  have h1 := one_add_psi H
  refine core_lt H R hx hl hxl (bestS_mem x l) hs hne ?_
  unfold bestS
  split_ifs with hB
  · -- labour counts for more: all the levy on capital income
    refine mul_nonpos_of_nonpos_of_nonneg (by linarith [hs.2]) ?_
    have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    have h2 := share_pos H R hx hl hxl h01
    have h3 := nuS_pos R h01
    unfold slopeS
    nlinarith [mul_pos hp h2, mul_nonneg (neg_nonneg.mpr hB) h3.le]
  · push Not at hB
    set r := (pw E * AS lam η x l / ((1 + pw E) * BS E x l) - (1 - E.P.α - E.P.γ - lam)) / lam
      with hr
    have hpB : 0 < (1 + pw E) * BS E x l := mul_pos (by linarith) hB
    have hsl : ∀ t, slopeS E lam η x l t = (1 + pw E) * BS E x l * lam * (r - t) := by
      intro t
      have hl0 := R.pos.ne'
      have hB0 := hB.ne'
      have hp0 : 1 + pw E ≠ 0 := by linarith
      rw [hr]; unfold slopeS nuS
      field_simp
      ring
    rw [hsl]
    have hc := mul_pos hpB R.pos
    rcases le_total r 0 with h0 | h0
    · rw [max_eq_left ((min_le_right _ _).trans h0)]
      nlinarith [mul_nonneg hs.1 (mul_nonneg hc.le (neg_nonneg.mpr h0))]
    · rcases le_total 1 r with h2 | h2
      · rw [min_eq_left h2, max_eq_right zero_le_one]
        nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (mul_nonneg hc.le (sub_nonneg.mpr h2))]
      · rw [min_eq_right h2, max_eq_right h0]; simp

omit R in
/-- What the split moves, as a function of the split and of both shares. -/
theorem core_cont : Continuous fun q : (ℝ × ℝ) × ℝ => core E lam η q.1.1 q.1.2 q.2 := by
  have h1 : Continuous fun q : (ℝ × ℝ) × ℝ => nuS E lam q.2 := by unfold nuS; fun_prop
  unfold core AS BS
  exact (h1.rpow_const fun _ => Or.inr (pw_pos H).le).mul
    ((by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => q.1.1 * (1 - lam) - q.1.2 * η).sub
      ((by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => q.1.1 - q.1.2 / (1 + E.ψ)).mul h1))

/-- The mixes of claims and labour with something of one of them. -/
abbrev Mix : Set (ℝ × ℝ) := {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ 0 < q.1 + q.2}

/-- **The best split moves continuously with claims and labour (PROVED).** -/
theorem bestS_cont : Continuous fun q : Mix => bestS E lam η q.1.1 q.1.2 := by
  refine continuous_iff_continuousAt.mpr fun q0 => ?_
  refine CompleteLoopTree.argmax_value_continuousAt (Icc (0 : ℝ) 1) isCompact_Icc
    (fun q : Mix × ℝ => core E lam η q.1.1.1 q.1.1.2 q.2)
    ((core_cont H).comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    (fun q => q.2) continuous_snd (fun q : Mix => bestS E lam η q.1.1 q.1.2)
    (fun q => bestS_mem _ _) (fun q s hs => ?_) (fun q s hs hall => ?_) q0
  · rcases eq_or_ne s (bestS E lam η q.1.1 q.1.2) with h | h
    · rw [h]
    · exact (bestS_best H R q.2.1 q.2.2.1 q.2.2.2 hs h).le
  · by_contra h
    exact absurd (bestS_best H R q.2.1 q.2.2.1 q.2.2.2 hs h)
      (not_lt.mpr (hall _ (bestS_mem _ _)))

end Scarce

/-! ## When compute is scarce -/

section Demand

variable {E : HEcon I κ J} (H : HReg E)
include H

theorem withTau_reg {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ < 1 - E.P.α - E.P.γ) :
    HReg { E with τ := τ } :=
  { H with τ_nonneg := h0, wage_room := h1 }

/-- Output without rationing, in capital and labour. -/
theorem outY_atL {K N : ℝ} (hK : 0 < K) (hN : 0 < N) :
    outY (atL E.P N) K = D1 E.P * K ^ theta E.P * N ^ r1 E.P := by
  have hP := H.reg
  rw [CompleteLoopJoins.outY_power (atL_regular hP hN) hK]
  have hA := hP.A_pos
  have : CompleteLoopJoins.Atil (atL E.P N) = D1 E.P * N ^ r1 E.P := by
    show (E.P.A * N ^ (1 - E.P.α - E.P.γ)) ^ (1 / (1 - E.P.γ))
      * (E.P.γ / uc E.P) ^ (E.P.γ / (1 - E.P.γ)) = _
    rw [Real.mul_rpow hA.le (Real.rpow_nonneg hN.le _), ← Real.rpow_mul hN.le]
    unfold D1 r1
    rw [mul_one_div]
    ring
  rw [this]
  show D1 E.P * N ^ r1 E.P * K ^ theta E.P = _
  ring

section Point

variable {K C τ : ℝ} (hK : 0 < K) (hC : 0 < C) (h0 : 0 ≤ τ) (h1 : τ < 1 - E.P.α - E.P.γ)
include hK hC h0 h1

omit hC h0 h1 in
/-- Where demand is below capacity, output is unrationed. -/
theorem slack_out {N : ℝ} (hN : 0 < N) (h : computeAt (atL E.P N) K ≤ C) :
    outC (atL E.P N) C K = D1 E.P * K ^ theta E.P * N ^ r1 E.P := by
  rw [← outY_atL H hK hN]
  exact min_eq_left (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (computeAt_pos (atL_regular H.reg hN) hK).le h H.reg.γ_pos.le)
    (bse_pos (atL_regular H.reg hN) hK).le)

/-- **Below demand at slack capacity, compute is scarce (PROVED).** -/
theorem binds_of_le (h : C ≤ demS E K τ) : C ≤ computeAt (atL E.P (NM E K C τ)) K := by
  have hN := NM_pos H hK hC h0 h1
  by_contra hc
  push Not at hc
  have hcl : NM E K C τ ^ qx E = gK (mkt E C τ) * YM E K C τ := LN_pow (mkt_reg H hC h0 h1) hK
  rw [YM_eq_outC H hK hC h0 h1, slack_out H hK hN hc.le] at hcl
  have hN1 : NM E K C τ = N1 { E with τ := τ } K := by
    refine (branch_eq (r1_lt H) (c1_pos (withTau_reg H h0 h1) hK) hN).mp ?_
    rw [hcl]
    have : gK (mkt E C τ) = gK { E with τ := τ } := rfl
    rw [this]; ring
  rw [hN1] at hc
  exact absurd h (not_le.mpr hc)

/-- **Above demand at slack capacity, compute is not scarce (PROVED).** -/
theorem slack_of_ge (h : demS E K τ ≤ C) : NM E K C τ = N1 { E with τ := τ } K ∧
    computeAt (atL E.P (NM E K C τ)) K ≤ C := by
  have hN1 := N1_pos (withTau_reg H h0 h1) hK
  have e : N1 { E with τ := τ } K = NM E K C τ := by
    refine (clear_iff (mkt_reg H hC h0 h1) hK hN1).mp ?_
    have h2 : outR (atL (mkt E C τ).P (N1 { E with τ := τ } K)) K
        = D1 E.P * K ^ theta E.P * N1 { E with τ := τ } K ^ r1 E.P := by
      rw [← slack_out H hK hN1 h]
      exact (outC_eq (atL_regular H.reg hN1) C K).symm
    rw [h2]
    have h3 := (branch_eq (r1_lt H) (c1_pos (withTau_reg H h0 h1) hK) hN1).mpr rfl
    refine Eq.trans h3 ?_
    have : gK (mkt E C τ) = gK { E with τ := τ } := rfl
    rw [this]; ring
  exact ⟨e.symm, by rw [← e]; exact h⟩

end Point

/-- Demand at slack capacity in closed form. -/
theorem demS_eq {K τ : ℝ} (hK : 0 < K) (h0 : 0 ≤ τ) (h1 : τ < 1 - E.P.α - E.P.γ) :
    demS E K τ = E.P.γ / uc E.P * (D1 E.P * K ^ theta E.P * N1 { E with τ := τ } K ^ r1 E.P) := by
  have hN := N1_pos (withTau_reg H h0 h1) hK
  have hu : 0 < uc E.P := H.reg.unitCost_pos
  have h := CompleteLoopComputeRent.share_demand (atL_regular H.reg hN) hK
  rw [outY_atL H hK hN] at h
  have h' : E.P.γ * (D1 E.P * K ^ theta E.P * N1 { E with τ := τ } K ^ r1 E.P)
      = uc E.P * demS E K τ := h
  rw [div_mul_eq_mul_div, h']
  field_simp

theorem demS_pos {K τ : ℝ} (hK : 0 < K) (h0 : 0 ≤ τ) (h1 : τ < 1 - E.P.α - E.P.γ) :
    0 < demS E K τ :=
  computeAt_pos (atL_regular H.reg (N1_pos (withTau_reg H h0 h1) hK)) hK

/-- Demand rises with capital and falls with the levy on wages. -/
theorem demS_mono {K K' τ τ' : ℝ} (hK : 0 < K) (hKK : K ≤ K') (h0 : 0 ≤ τ') (hττ : τ' ≤ τ)
    (h1 : τ < 1 - E.P.α - E.P.γ) : demS E K τ ≤ demS E K' τ' := by
  have hK' := hK.trans_le hKK
  have h0' := h0.trans hττ
  have h1' := hττ.trans_lt h1
  have hu : 0 < uc E.P := H.reg.unitCost_pos
  have hT := Real.rpow_pos_of_pos (Th_pos H) (1 / E.ψ)
  have hD := D1_pos H.reg
  have hθ := (theta_mem H).1.le
  have hr : 0 ≤ r1 E.P := div_nonneg (one_sub_ag_pos H).le (by linarith [H.reg.γ_lt_one])
  have hN : N1 { E with τ := τ } K ≤ N1 { E with τ := τ' } K' := by
    refine le_trans ?_ (N1_mono (withTau_reg H h0 h1') hK hKK)
    refine Real.rpow_le_rpow (c1_pos (withTau_reg H h0' h1) hK).le ?_
      (one_div_pos.mpr (sub_pos.mpr (r1_lt H))).le
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hD.le)
      (Real.rpow_nonneg hK.le _)
    show Th E ^ (1 / E.ψ) * (1 - E.P.α - E.P.γ - τ) ≤ Th E ^ (1 / E.ψ) * (1 - E.P.α - E.P.γ - τ')
    exact mul_le_mul_of_nonneg_left (by linarith) hT.le
  rw [demS_eq H hK h0' h1, demS_eq H hK' h0 h1']
  have hN0 := (N1_pos (withTau_reg H h0' h1) hK).le
  refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hK.le hKK hθ) hD.le) (Real.rpow_le_rpow hN0 hN hr)
    (Real.rpow_nonneg hN0 _) (mul_nonneg hD.le (Real.rpow_nonneg hK'.le _)))
    (div_pos H.reg.γ_pos hu).le

/-- Demand is a power of capital, with the exponent of unrationed output. -/
theorem demS_scale {K t τ : ℝ} (hK : 0 < K) (ht : 0 < t) (h0 : 0 ≤ τ)
    (h1 : τ < 1 - E.P.α - E.P.γ) :
    demS E (t * K) τ = t ^ (theta E.P * qx E / (qx E - r1 E.P)) * demS E K τ := by
  have hd : qx E - r1 E.P ≠ 0 := (sub_pos.mpr (r1_lt H)).ne'
  have hc := c1_pos (withTau_reg H h0 h1) hK
  have hθt := (Real.rpow_pos_of_pos ht (theta E.P)).le
  rw [demS_eq H (mul_pos ht hK) h0 h1, demS_eq H hK h0 h1]
  have e : N1 { E with τ := τ } (t * K)
      = t ^ (theta E.P * (1 / (qx E - r1 E.P))) * N1 { E with τ := τ } K := by
    show (gK { E with τ := τ } * D1 E.P * (t * K) ^ theta E.P) ^ (1 / (qx E - r1 E.P)) = _
    rw [Real.mul_rpow ht.le hK.le, show gK { E with τ := τ } * D1 E.P
        * (t ^ theta E.P * K ^ theta E.P)
      = t ^ theta E.P * (gK { E with τ := τ } * D1 E.P * K ^ theta E.P) by ring,
      Real.mul_rpow hθt hc.le, ← Real.rpow_mul ht.le]
    rfl
  rw [e, Real.mul_rpow (Real.rpow_nonneg ht.le _) (N1_pos (withTau_reg H h0 h1) hK).le,
    Real.mul_rpow ht.le hK.le, ← Real.rpow_mul ht.le,
    show theta E.P * qx E / (qx E - r1 E.P)
      = theta E.P + theta E.P * (1 / (qx E - r1 E.P)) * r1 E.P by field_simp; ring,
    Real.rpow_add ht]
  ring

/-- **Compute is scarce on a whole box (PROVED)** of capital, capacity and
splits, once the most capacity is at most demand at the least capital with
the whole levy on wages. -/
theorem scarce_box {m K C cbar lam s : ℝ} (hm : 0 < m) (hK : m ≤ K) (hC : 0 < C) (hCc : C ≤ cbar)
    (hl : 0 ≤ lam) (hl1 : lam < 1 - E.P.α - E.P.γ) (hs : s ∈ Icc (0 : ℝ) 1)
    (h : cbar ≤ demS E m lam) : C ≤ computeAt (atL E.P (NM E K C ((1 - s) * lam))) K := by
  obtain ⟨h0, h1⟩ := split_dom hl hl1 hs
  exact binds_of_le H (hm.trans_le hK) hC h0 h1 (hCc.trans (h.trans
    (demS_mono H hm hK h0 (by nlinarith [hs.1]) hl1)))

/-- **Scarcity lasts (PROVED).** Compute is scarce now, capital keeps at least
the part `t` of itself, and capacity wears out at the rate `dc` with
`1 - dc ≤ t^e`, where `e` is the exponent of demand. If nobody builds beyond
next date's demand, compute is scarce at the next date too. -/
theorem scarce_lasts {K K' C C' t dc lam : ℝ} (hK : 0 < K) (ht : 0 < t) (hKK : t * K ≤ K')
    (hl : 0 ≤ lam) (hl1 : lam < 1 - E.P.α - E.P.γ) (hdc : dc ≤ 1)
    (hwear : 1 - dc ≤ t ^ (theta E.P * qx E / (qx E - r1 E.P)))
    (hnow : C ≤ demS E K lam) (hnext : C' ≤ max (demS E K' lam) ((1 - dc) * C)) :
    C' ≤ demS E K' lam := by
  refine hnext.trans (max_le le_rfl ?_)
  have hd := (demS_pos H hK hl hl1).le
  calc (1 - dc) * C ≤ (1 - dc) * demS E K lam := mul_le_mul_of_nonneg_left hnow (by linarith)
    _ ≤ t ^ (theta E.P * qx E / (qx E - r1 E.P)) * demS E K lam :=
        mul_le_mul_of_nonneg_right hwear hd
    _ = demS E (t * K) lam := (demS_scale H hK ht hl hl1).symm
    _ ≤ demS E K' lam := demS_mono H (mul_pos ht hK) hKK hl le_rfl hl1

end Demand

/-! ## The vote when compute is scarce -/

section Vote

variable [DecidableEq I] [DecidableEq J] {E : HEcon I κ J} (H : HReg E) {K C lam η inv Hu : ℝ}
  (R : Room E lam η) (hK : 0 < K) (hC : 0 < C)
  (hb : C ≤ computeAt (atL E.P (NM E K C lam)) K)
include H R hK hC hb

omit [DecidableEq I] in
/-- When compute is scarce the split moves every payoff through `core` alone. -/
theorem payS_core : ∃ c, 0 < c ∧ ∀ (x : I → ℝ) (j : I), ∃ d, ∀ s ∈ Icc (0 : ℝ) 1,
    payS E K C lam η inv Hu x s j = c * core E lam η (x j) (ell E j) s + d := by
  obtain ⟨c, hc, hY⟩ := YM_power H hK hC R.pos R.wage hb
  have h1 := one_add_psi H
  refine ⟨c, hc, fun x j => ⟨x j * (-(uc E.P * C) - inv + (1 - E.P.δ) * K) + ell E j * Hu,
    fun s hs => ?_⟩⟩
  obtain ⟨h0, h2⟩ := split_dom R.pos.le R.wage hs
  have hrent : rentM E K C ((1 - s) * lam) = E.P.γ * YM E K C ((1 - s) * lam) - uc E.P * C := by
    rw [YM_eq_outC H hK hC h0 h2]
    show E.P.γ * _ - uc E.P * min (computeAt (atL E.P (NM E K C ((1 - s) * lam))) K) C = _
    rw [min_eq_right (binds_all H hK hC R.pos R.wage hb hs)]
  unfold payS capS netS
  rw [hrent, hY s hs]
  unfold core AS BS nuS pw
  field_simp
  ring

omit [DecidableEq I] in
/-- **Each household has one best split, and it does not depend on capital,
capacity or coming prices (PROVED).** -/
theorem best_split {x : I → ℝ} {j : I} (hx : 0 ≤ x j) (hown : 0 < x j + ell E j) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hne : s ≠ bestS E lam η (x j) (ell E j)) :
    payS E K C lam η inv Hu x s j
      < payS E K C lam η inv Hu x (bestS E lam η (x j) (ell E j)) j := by
  obtain ⟨c, hc, h⟩ := payS_core (inv := inv) (Hu := Hu) H R hK hC hb
  obtain ⟨d, hd⟩ := h x j
  rw [hd s hs, hd _ (bestS_mem _ _)]
  linarith [mul_lt_mul_of_pos_left (bestS_best H R hx (ell_nonneg H j) hown hs hne) hc]

omit [DecidableEq I] in
/-- **A household that gains from a change has a slope that points to it (PROVED).** -/
theorem gain_sign {x : I → ℝ} {j : I} (hx : 0 ≤ x j) (hown : 0 < x j + ell E j) {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (h : payS E K C lam η inv Hu x s j < payS E K C lam η inv Hu x s' j) :
    0 < (s' - s) * slopeS E lam η (x j) (ell E j) s := by
  obtain ⟨c, hc, hh⟩ := payS_core (inv := inv) (Hu := Hu) H R hK hC hb
  obtain ⟨d, hd⟩ := hh x j
  rw [hd s hs, hd s' hs'] at h
  exact core_sign H R hx (ell_nonneg H j) hown hs hs' (lt_of_mul_lt_mul_left (by linarith) hc.le)

/-- **The ballot limit at chosen hours (PROVED).** Let splits `o n` be fixed
points of the smoothed vote of `CompleteLoopVoteBallot`, where household `j`
votes by any slope that tends to a positive multiple of `slopeS`. Then the
limit split is unbeaten. Weights and claims may move along the way, and the
median household may change. -/
theorem ballot_limit_scarce {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (rule : VotingRulesOnMenu.VotingRule I) (hq : 1 / 2 ≤ rule.quota) {o : ℕ → ℝ} {o0 : ℝ}
    (ho : Tendsto o atTop (𝓝 o0)) (ho0 : o0 ∈ Icc (0 : ℝ) 1) {x : ℕ → I → ℝ} {x0 : I → ℝ}
    (hxn : ∀ n j, 0 ≤ x n j) (hx0 : ∀ j, 0 ≤ x0 j) (hown : ∀ j, 0 < x0 j + ell E j)
    (hw : ∀ j, Tendsto (fun n => rule.weights (x n) j) atTop (𝓝 (rule.weights x0 j)))
    {d : ℕ → I → ℝ} {d0 μ : I → ℝ} (hd : ∀ j, Tendsto (fun n => d n j) atTop (𝓝 (d0 j)))
    (hμ : ∀ j, 0 < μ j) (hd0 : ∀ j, d0 j = μ j * slopeS E lam η (x0 j) (ell E j) o0)
    (hfix : ∀ᶠ n in atTop, o n = clamp 0 1 (o n + ∑ j, rule.weights (x n) j * sg (N n) (d n j)))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ¬ Carries rule x0 (payS E K C lam η inv Hu x0) s o0 := by
  rintro ⟨S, hdec, hpref⟩
  refine ballot_limit hN rule hq ho hxn hx0 hw hd hfix (pay := fun s j => (s - o0) * d0 j)
    (c := 1) zero_le_one hs (fun j => by simp) ⟨S, hdec, fun i hi => ?_⟩
  have h := gain_sign H R hK hC hb (hx0 i) (hown i) ho0 hs (hpref i hi)
  show (o0 - o0) * d0 i < (s - o0) * d0 i
  rw [sub_self, zero_mul, hd0]
  have := mul_pos (hμ i) h
  linarith

/-- **When one household decides alone, its best split is the one unbeaten
split (PROVED).** -/
theorem decider_split (rule : VotingRulesOnMenu.VotingRule I) (hq : 1 / 2 ≤ rule.quota)
    {x : I → ℝ} (hx : ∀ j, 0 ≤ x j) {j : I} (hown : 0 < x j + ell E j)
    (hj : VotingPower.Decisive (rule.weights x) rule.quota {j}) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    (∀ s' ∈ Icc (0 : ℝ) 1, ¬ Carries rule x (payS E K C lam η inv Hu x) s' s)
      ↔ s = bestS E lam η (x j) (ell E j) := by
  constructor
  · intro h
    by_contra hne
    refine h _ (bestS_mem (E := E) (lam := lam) (η := η) (x j) (ell E j)) ⟨{j}, hj, fun i hi => ?_⟩
    rw [mem_singleton.mp hi]
    exact best_split H R hK hC hb (hx j) hown hs hne
  · rintro rfl s' hs' ⟨S, hdec, hpref⟩
    have hjS : j ∈ S := by
      by_contra h
      exact VotingPower.quota_proper (rule.weights_nonneg x hx) hq
        (disjoint_singleton_right.mpr h) ⟨hdec, hj⟩
    have h1 := hpref j hjS
    rcases eq_or_ne s' (bestS E lam η (x j) (ell E j)) with h | h
    · rw [h] at h1; exact lt_irrefl _ h1
    · exact lt_asymm h1 (best_split H R hK hC hb (hx j) hown hs' h)

end Vote

/-- The best split of a household that lives on claims alone does not depend on how many it holds. -/
theorem bestS_owner {E : HEcon I κ J} {lam η x : ℝ} (hx : 0 < x) :
    bestS E lam η x 0 = bestS E lam η 1 0 := by
  have e : ∀ y : ℝ, BS E y 0 = y := fun y => by unfold BS; simp
  have e2 : ∀ y : ℝ, AS lam η y 0 = y * (1 - lam) := fun y => by unfold AS; simp
  unfold bestS
  rw [e, e, e2, e2, ite_eq_right (not_le.mpr hx), ite_eq_right (not_le.mpr one_pos)]
  congr 3
  by_cases hp : 1 + pw E = 0
  · rw [hp]; simp
  · field_simp

/-- A household whose claims are at most its labour share over `1 + ψ` wants
the whole levy on capital income. -/
theorem bestS_worker {E : HEcon I κ J} {lam η x l : ℝ} (h : x ≤ l / (1 + E.ψ)) :
    bestS E lam η x l = 1 :=
  ite_eq_left (by unfold BS; linarith)

/-! ## The smoothed votes reach an unbeaten split -/

/-- **The ballot limit applies at every node of data (PROVED).** The smoothed
votes have fixed points, a subsequence of them converges, and its limit is an
unbeaten split. -/
theorem smoothed_votes_settle [DecidableEq I] [DecidableEq J] {E : HEcon I κ J} (H : HReg E)
    {K C lam η inv Hu : ℝ} (R : Room E lam η) (hK : 0 < K) (hC : 0 < C)
    (hb : C ≤ computeAt (atL E.P (NM E K C lam)) K) (rule : VotingRulesOnMenu.VotingRule I)
    (hq : 1 / 2 ≤ rule.quota) {x : I → ℝ} (hx : ∀ j, 0 ≤ x j) (hown : ∀ j, 0 < x j + ell E j) :
    ∃ (N : ℕ → ℕ) (o : ℕ → ℝ) (o0 : ℝ), Tendsto N atTop atTop ∧ Tendsto o atTop (𝓝 o0) ∧
      o0 ∈ Icc (0 : ℝ) 1 ∧
      (∀ n, o n = clamp 0 1 (o n + ∑ j, rule.weights x j
        * sg (N n) (slopeS E lam η (x j) (ell E j) (o n)))) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ¬ Carries rule x (payS E K C lam η inv Hu x) s o0 := by
  have hsl : ∀ j, Continuous (slopeS E lam η (x j) (ell E j)) := fun j => by
    unfold slopeS nuS; fun_prop
  have hfix : ∀ n : ℕ, ∃ t ∈ Icc (0 : ℝ) 1, t = clamp 0 1 (t + ∑ j, rule.weights x j
      * sg n (slopeS E lam η (x j) (ell E j) t)) := fun n => by
    have hc : Continuous fun t : ℝ => clamp 0 1 (t + ∑ j, rule.weights x j
        * sg n (slopeS E lam η (x j) (ell E j) t)) := by
      unfold clamp
      exact continuous_const.max (continuous_const.min (continuous_id.add
        (continuous_finsetSum _ fun j _ => continuous_const.mul ((sg_cont n).comp (hsl j)))))
    obtain ⟨t, ht, hf⟩ := exists_mem_Icc_isFixedPt_of_mapsTo hc.continuousOn zero_le_one
      fun t _ => clamp_mem zero_le_one _
    exact ⟨t, ht, hf.symm⟩
  choose o ho hof using hfix
  obtain ⟨o0, ho0, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq ho
  refine ⟨φ, o ∘ φ, o0, hφ.tendsto_atTop, hlim, ho0, fun n => hof (φ n), fun s hs => ?_⟩
  exact ballot_limit_scarce H R hK hC hb hφ.tendsto_atTop rule hq hlim ho0 (x := fun _ => x)
    (d := fun n j => slopeS E lam η (x j) (ell E j) (o (φ n)))
    (d0 := fun j => slopeS E lam η (x j) (ell E j) o0) (μ := fun _ => 1)
    (fun _ => hx) hx hown (fun _ => tendsto_const_nhds)
    (fun j => ((hsl j).tendsto o0).comp hlim) (fun _ => one_pos) (fun j => (one_mul _).symm)
    (Eventually.of_forall fun n => hof (φ n)) hs

/-! ## Without scarcity the owner's best split jumps -/

section Jump

variable {E : HEcon I κ J} (H : HReg E) {K C lam inv : ℝ} (hK : 0 < K) (hC : 0 < C)
  (hl : 0 < lam) (hl1 : lam < 1 - E.P.α - E.P.γ)
include H hK hC hl hl1

/-- Capital income where compute is scarce at the split. -/
theorem capS_scarce [DecidableEq J] : ∃ c, 0 < c ∧ ∀ s ∈ Icc (0 : ℝ) 1, C ≤ demS E K ((1 - s) * lam) →
    capS E K C lam inv s = c * (nuS E lam s ^ pw E * (1 - lam - 1 * nuS E lam s))
      - uc E.P * C - inv + (1 - E.P.δ) * K := by
  have hT := Real.rpow_pos_of_pos (Th_pos H) (1 / E.ψ)
  have hD := D2_pos (atCap_regular H.reg hC)
  have hd : 0 < qx E - r2 E.P := sub_pos.mpr (r2_lt H)
  set T := Th E ^ (1 / E.ψ) with hTd
  refine ⟨(T * D2 (atCap E.P C)) ^ (1 / (qx E - r2 E.P) * qx E) / T
    * K ^ (E.P.α * qx E / (qx E - r2 E.P)), mul_pos (div_pos (Real.rpow_pos_of_pos
      (mul_pos hT hD) _) hT) (Real.rpow_pos_of_pos hK _), fun s hs hsc => ?_⟩
  obtain ⟨h0, h1⟩ := split_dom hl.le hl1 hs
  have hb := binds_of_le H hK hC h0 h1 hsc
  have hν : 0 < nuS E lam s := by unfold nuS; linarith
  have hY : YM E K C ((1 - s) * lam) = (T * D2 (atCap E.P C)) ^ (1 / (qx E - r2 E.P) * qx E) / T
      * K ^ (E.P.α * qx E / (qx E - r2 E.P)) * nuS E lam s ^ pw E := by
    rw [YM_binding H hK hC h0 h1 hb]
    have hg : gK (mkt E C ((1 - s) * lam)) = T * nuS E lam s := rfl
    rw [hg, show T * nuS E lam s * D2 (atCap E.P C) = (T * D2 (atCap E.P C)) * nuS E lam s by ring,
      Real.mul_rpow (mul_pos hT hD).le hν.le,
      show 1 / (qx E - r2 E.P) * qx E = pw E + 1 by unfold pw; field_simp; ring,
      Real.rpow_add_one hν.ne']
    field_simp
  have hrent : rentM E K C ((1 - s) * lam) = E.P.γ * YM E K C ((1 - s) * lam) - uc E.P * C := by
    rw [YM_eq_outC H hK hC h0 h1]
    show E.P.γ * _ - uc E.P * min (computeAt (atL E.P (NM E K C ((1 - s) * lam))) K) C = _
    rw [min_eq_right hb]
  unfold capS
  rw [hrent, hY]
  unfold nuS
  ring

/-- The power of `nuS` in output when capacity is slack. -/
noncomputable def pw1 (E : HEcon I κ J) : ℝ := r1 E.P / (qx E - r1 E.P)

/-- Capital income where compute is not scarce at the split. -/
theorem capS_slack [DecidableEq J] : ∃ c, 0 < c ∧ ∀ s ∈ Icc (0 : ℝ) 1, demS E K ((1 - s) * lam) ≤ C →
    capS E K C lam inv s = c * (nuS E lam s ^ pw1 E * (1 - E.P.γ - lam - 1 * nuS E lam s))
      - inv + (1 - E.P.δ) * K := by
  have hT := Real.rpow_pos_of_pos (Th_pos H) (1 / E.ψ)
  have hD := mul_pos (D1_pos H.reg) (Real.rpow_pos_of_pos hK (theta E.P))
  have hd : 0 < qx E - r1 E.P := sub_pos.mpr (r1_lt H)
  set T := Th E ^ (1 / E.ψ) with hTd
  set Q := D1 E.P * K ^ theta E.P with hQ
  refine ⟨Q * (T * Q) ^ pw1 E, mul_pos hD (Real.rpow_pos_of_pos (mul_pos hT hD) _),
    fun s hs hsl => ?_⟩
  obtain ⟨h0, h1⟩ := split_dom hl.le hl1 hs
  obtain ⟨hN, hD1⟩ := slack_of_ge H hK hC h0 h1 hsl
  have hNp := NM_pos H hK hC h0 h1
  have hν : 0 < nuS E lam s := by unfold nuS; linarith
  have hY : YM E K C ((1 - s) * lam) = Q * (T * Q) ^ pw1 E * nuS E lam s ^ pw1 E := by
    rw [YM_eq_outC H hK hC h0 h1, slack_out H hK hNp hD1, hN]
    have hN1 : N1 { E with τ := (1 - s) * lam } K
        = (T * Q * nuS E lam s) ^ (1 / (qx E - r1 E.P)) := by
      show (T * nuS E lam s * D1 E.P * K ^ theta E.P) ^ (1 / (qx E - r1 E.P)) = _
      congr 1
      rw [hQ]; ring
    rw [hN1, ← Real.rpow_mul (mul_pos (mul_pos hT hD) hν).le,
      show 1 / (qx E - r1 E.P) * r1 E.P = pw1 E by unfold pw1; ring,
      Real.mul_rpow (mul_pos hT hD).le hν.le]
    ring
  have hrent : rentM E K C ((1 - s) * lam) = 0 :=
    rentC_slack (atL_regular H.reg hNp) (αγ_lt H) hC hK hD1
  unfold capS
  rw [hrent, hY]
  unfold nuS
  ring

omit H hK hC hl1 in
theorem nuS_lt {t t' : ℝ} (h : t < t') : nuS E lam t < nuS E lam t' := by
  unfold nuS; nlinarith

/-- Among splits where compute is scarce the owner has one best, `s2`. -/
theorem owner_scarce [DecidableEq J] {s2 s : ℝ} (h2 : s2 ∈ Icc (0 : ℝ) 1)
    (he2 : nuS E lam s2 = pw E * (1 - lam) / (1 + pw E)) (hs : s ∈ Icc (0 : ℝ) 1) (hne : s ≠ s2)
    (hC2 : C ≤ demS E K ((1 - s2) * lam)) (hCs : C ≤ demS E K ((1 - s) * lam)) :
    capS E K C lam inv s < capS E K C lam inv s2 := by
  have hν : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → 0 < nuS E lam t := fun {t} ht => by
    have := (split_dom hl.le hl1 ht).2; unfold nuS; linarith
  obtain ⟨c, hc, h⟩ := capS_scarce (inv := inv) H hK hC hl hl1
  have hp := pw_pos H
  have hA : 0 < 1 - lam := by linarith [H.reg.α_pos, H.reg.γ_pos]
  have hh := hump (p := pw E) (A := 1 - lam) (B := 1) hp (hν h2) (hν hs)
    (fun h => hne ((lt_trichotomy s s2).elim (fun h' => absurd h (nuS_lt hl h').ne)
      fun h' => h'.elim id fun h' => absurd h (nuS_lt hl h').ne'))
    (by rw [he2]
        have : 1 - lam - 1 * (pw E * (1 - lam) / (1 + pw E)) = (1 - lam) / (1 + pw E) := by
          field_simp; ring
        rw [this]; exact div_pos hA (by linarith))
    (by rw [he2]
        have : pw E * (1 - lam) - (1 + pw E) * 1 * (pw E * (1 - lam) / (1 + pw E)) = 0 := by
          field_simp; ring
        rw [this, mul_zero])
  rw [h s hs hCs, h s2 h2 hC2]
  linarith [mul_lt_mul_of_pos_left hh hc]

/-- Among splits where capacity is slack the owner has one best, `s1`. -/
theorem owner_slack [DecidableEq J] {s1 s : ℝ} (h1 : s1 ∈ Icc (0 : ℝ) 1)
    (he1 : nuS E lam s1 = pw1 E * (1 - E.P.γ - lam) / (1 + pw1 E)) (hs : s ∈ Icc (0 : ℝ) 1)
    (hne : s ≠ s1) (hC1 : demS E K ((1 - s1) * lam) ≤ C) (hCs : demS E K ((1 - s) * lam) ≤ C) :
    capS E K C lam inv s < capS E K C lam inv s1 := by
  have hν : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → 0 < nuS E lam t := fun {t} ht => by
    have := (split_dom hl.le hl1 ht).2; unfold nuS; linarith
  obtain ⟨c, hc, h⟩ := capS_slack (inv := inv) H hK hC hl hl1
  have hp : 0 < pw1 E := div_pos (div_pos (one_sub_ag_pos H) (by linarith [H.reg.γ_lt_one]))
    (sub_pos.mpr (r1_lt H))
  have hA : 0 < 1 - E.P.γ - lam := by linarith [H.reg.α_pos]
  have hh := hump (p := pw1 E) (A := 1 - E.P.γ - lam) (B := 1) hp (hν h1) (hν hs)
    (fun h => hne ((lt_trichotomy s s1).elim (fun h' => absurd h (nuS_lt hl h').ne)
      fun h' => h'.elim id fun h' => absurd h (nuS_lt hl h').ne'))
    (by rw [he1]
        have : 1 - E.P.γ - lam - 1 * (pw1 E * (1 - E.P.γ - lam) / (1 + pw1 E))
            = (1 - E.P.γ - lam) / (1 + pw1 E) := by field_simp; ring
        rw [this]; exact div_pos hA (by linarith))
    (by rw [he1]
        have : pw1 E * (1 - E.P.γ - lam)
            - (1 + pw1 E) * 1 * (pw1 E * (1 - E.P.γ - lam) / (1 + pw1 E)) = 0 := by
          field_simp; ring
        rw [this, mul_zero])
  rw [h s hs hCs, h s1 h1 hC1]
  linarith [mul_lt_mul_of_pos_left hh hc]

/-- **The owner never picks a split strictly between its two peaks (PROVED)**,
at any capacity. `s1` is its best split with slack capacity and `s2` its best
split with scarce compute. -/
theorem owner_skips [DecidableEq J] {s1 s2 s : ℝ} (h1 : s1 ∈ Icc (0 : ℝ) 1)
    (h2 : s2 ∈ Icc (0 : ℝ) 1)
    (he1 : nuS E lam s1 = pw1 E * (1 - E.P.γ - lam) / (1 + pw1 E))
    (he2 : nuS E lam s2 = pw E * (1 - lam) / (1 + pw E)) (hs1 : s1 < s) (hs2 : s < s2) :
    capS E K C lam inv s < capS E K C lam inv s1 ∨ capS E K C lam inv s < capS E K C lam inv s2 := by
  have hs : s ∈ Icc (0 : ℝ) 1 := ⟨h1.1.trans hs1.le, hs2.le.trans h2.2⟩
  rcases le_total C (demS E K ((1 - s) * lam)) with hC' | hC'
  · exact Or.inr (owner_scarce H hK hC hl hl1 h2 he2 hs hs2.ne (hC'.trans (demS_mono H hK le_rfl
      (split_dom hl.le hl1 h2).1 (by nlinarith) (split_dom hl.le hl1 hs).2)) hC')
  · exact Or.inl (owner_slack H hK hC hl hl1 h1 he1 hs hs1.ne' ((demS_mono H hK le_rfl
      (split_dom hl.le hl1 hs).1 (by nlinarith) (split_dom hl.le hl1 h1).2).trans hC') hC')

omit hC in
/-- **NEGATIVE: without scarcity over the whole range the owner's best split
jumps.** Capital is given. As capacity moves from scarce to slack, no
continuous choice of the split is best for a household that lives on claims
alone. This drops from `bestS_cont` and `best_split` only that compute is
scarce at every split. -/
theorem owner_jumps [DecidableEq J] {s1 s2 : ℝ} (h1 : s1 ∈ Icc (0 : ℝ) 1)
    (h2 : s2 ∈ Icc (0 : ℝ) 1) (h12 : s1 < s2)
    (he1 : nuS E lam s1 = pw1 E * (1 - E.P.γ - lam) / (1 + pw1 E))
    (he2 : nuS E lam s2 = pw E * (1 - lam) / (1 + pw E)) :
    ¬ ∃ b : ℝ → ℝ, ContinuousOn b (Icc (demS E K lam) (demS E K 0)) ∧
      ∀ C ∈ Icc (demS E K lam) (demS E K 0), b C ∈ Icc (0 : ℝ) 1 ∧
        ∀ s ∈ Icc (0 : ℝ) 1, capS E K C lam inv s ≤ capS E K C lam inv (b C) := by
  rintro ⟨b, hbc, hb⟩
  have hdl := demS_pos H hK hl.le hl1
  have hle : demS E K lam ≤ demS E K 0 := demS_mono H hK le_rfl le_rfl hl.le hl1
  have hd0 := hdl.trans_le hle
  have lo : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → demS E K lam ≤ demS E K ((1 - s) * lam) := fun hs =>
    demS_mono H hK le_rfl (split_dom hl.le hl1 hs).1 (by nlinarith [hs.1]) hl1
  have hi : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → demS E K ((1 - s) * lam) ≤ demS E K 0 := fun hs =>
    demS_mono H hK le_rfl le_rfl (split_dom hl.le hl1 hs).1 (split_dom hl.le hl1 hs).2
  have b2 : b (demS E K lam) = s2 := by
    obtain ⟨hm, hmax⟩ := hb _ (Set.left_mem_Icc.mpr hle)
    by_contra hne
    exact absurd (owner_scarce H hK hdl hl hl1 h2 he2 hm hne (lo h2) (lo hm))
      (not_lt.mpr (hmax s2 h2))
  have b1 : b (demS E K 0) = s1 := by
    obtain ⟨hm, hmax⟩ := hb _ (Set.right_mem_Icc.mpr hle)
    by_contra hne
    exact absurd (owner_slack H hK hd0 hl hl1 h1 he1 hm hne (hi h1) (hi hm))
      (not_lt.mpr (hmax s1 h1))
  obtain ⟨C, hC, hbC⟩ := intermediate_value_Icc' hle hbc
    (show (s1 + s2) / 2 ∈ Icc (b (demS E K 0)) (b (demS E K lam)) by
      rw [b1, b2]; constructor <;> linarith)
  obtain ⟨-, hmax⟩ := hb C hC
  rw [hbC] at hmax
  rcases owner_skips (inv := inv) H hK (hdl.trans_le hC.1) hl hl1 h1 h2 he1 he2
    (show s1 < (s1 + s2) / 2 by linarith) (by linarith) with h | h
  · exact absurd h (not_lt.mpr (hmax s1 h1))
  · exact absurd h (not_lt.mpr (hmax s2 h2))

end Jump

/-! ## Witness and NEGATIVEs at capital one -/

section Numbers

theorem witV_room : Room witV (1 / 5) 0 where
  pos := by norm_num
  wage := wroom (by norm_num)
  cap := by show (1 / 5 : ℝ) < 1 / 4 + 1 / 2; norm_num
  head := by show (0 : ℝ) * _ < 1 - 1 / 4 - 1 / 2 - 1 / 5; norm_num

theorem witV_pw : pw witV = 1 / 7 := by
  show r2 witP / (qx witM - r2 witP) = _
  norm_num [r2, qx, witP, witM, witH]

/-- The best split at any claims and labour, in the witness economy. -/
theorem witV_best {x l : ℝ} (h : 0 < x - l / 2) : bestS witV (1 / 5) 0 x l
    = max 0 (min 1 ((1 / 10 * (x / (x - l / 2)) - 1 / 20) / (1 / 5))) := by
  have hB : BS witV x l = x - l / 2 := by
    show x - l / (1 + 1) = _; norm_num
  unfold bestS
  rw [hB, ite_eq_right (not_le.mpr h), witV_pw]
  congr 3
  show (1 / 7 * (x * (1 - 1 / 5) - l * 0) / ((1 + 1 / 7) * (x - l / 2))
    - (1 - 1 / 4 - 1 / 2 - 1 / 5)) = _
  field_simp
  ring

/-- **Witness (PROVED, non-vacuity).** The economy of
`CompleteLoopHoursVote.vote_witness`. Compute is scarce at every split. The
owner's one best split is a quarter. The first worker's is three quarters, and
the second wants the whole levy on capital income. The best splits are the same at every capacity at which
compute is scarce and at all coming prices. -/
theorem scarce_witness :
    HReg witV ∧ Room witV (1 / 5) 0 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, wC ≤ computeAt (atL witV.P (NM witV 1 wC ((1 - s) * (1 / 5)))) 1) ∧
      bestS witV (1 / 5) 0 (wx 0) (ell witV 0) = 1 / 4 ∧
      bestS witV (1 / 5) 0 (wx 1) (ell witV 1) = 3 / 4 ∧
      bestS witV (1 / 5) 0 (wx 2) (ell witV 2) = 1 ∧
      ∀ (Hu inv : ℝ) (j : Fin 3), ∀ s ∈ Icc (0 : ℝ) 1, s ≠ bestS witV (1 / 5) 0 (wx j) (ell witV j) →
        payS witV 1 wC (1 / 5) 0 inv Hu wx s j
          < payS witV 1 wC (1 / 5) 0 inv Hu wx (bestS witV (1 / 5) 0 (wx j) (ell witV j)) j := by
  have hell : ell witV = ![0, 1 / 5, 4 / 5] := ell_wit
  have hx : ∀ j, 0 < wx j := fun j => by fin_cases j <;> norm_num [wx]
  have R := witV_room
  have hb : wC ≤ computeAt (atL witV.P (NM witV 1 wC (1 / 5))) 1 := wbind
  refine ⟨witV_reg, R, fun s hs => binds_all witV_reg one_pos wC_pos R.pos R.wage hb hs,
    ?_, ?_, ?_, fun Hu inv j s hs hne => best_split witV_reg R one_pos wC_pos hb (hx j).le
      (add_pos_of_pos_of_nonneg (hx j) (ell_nonneg witV_reg j)) hs hne⟩
  · rw [hell]
    show bestS witV (1 / 5) 0 (3 / 5) 0 = _
    rw [witV_best (by norm_num)]; norm_num
  · rw [hell]
    show bestS witV (1 / 5) 0 (1 / 5) (1 / 5) = _
    rw [witV_best (by norm_num)]; norm_num
  · rw [hell]
    exact bestS_worker (by show (1 / 5 : ℝ) ≤ 4 / 5 / (1 + 1); norm_num)

/-- **NEGATIVE: the owner's best split jumps, in numbers.** At capital one and
a levy of a fifth of output, the owner's best split is a quarter while compute
is scarce and an eighth once capacity is slack, and no continuous choice joins
the two. -/
theorem owner_jumps_NEGATIVE :
    HReg witM ∧ Room witM (1 / 5) 0 ∧
      ¬ ∃ b : ℝ → ℝ, ContinuousOn b (Icc (demS witM 1 (1 / 5)) (demS witM 1 0)) ∧
        ∀ C ∈ Icc (demS witM 1 (1 / 5)) (demS witM 1 0), b C ∈ Icc (0 : ℝ) 1 ∧
          ∀ s ∈ Icc (0 : ℝ) 1, capS witM 1 C (1 / 5) 0 s ≤ capS witM 1 C (1 / 5) 0 (b C) := by
  have hp : pw witM = 1 / 7 := witV_pw
  have hp1 : pw1 witM = 1 / 3 := by
    show r1 witP / (qx witM - r1 witP) = _
    norm_num [r1, qx, witP, witM, witH]
  refine ⟨witM_reg, ⟨witV_room.pos, witV_room.wage, witV_room.cap, witV_room.head⟩,
    owner_jumps witM_reg one_pos (by norm_num) (wroom (by norm_num)) (s1 := 1 / 8) (s2 := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_⟩
  · rw [hp1]
    show (1 - 1 / 4 - 1 / 2 - (1 - 1 / 8) * (1 / 5) : ℝ)
      = 1 / 3 * (1 - 1 / 2 - 1 / 5) / (1 + 1 / 3)
    norm_num
  · rw [hp]
    show (1 - 1 / 4 - 1 / 2 - (1 - 1 / 4) * (1 / 5) : ℝ) = 1 / 7 * (1 - 1 / 5) / (1 + 1 / 7)
    norm_num

/-- Claims `a` with the owner and the rest with the second worker. -/
noncomputable def xa (a : ℝ) : Fin 3 → ℝ := ![a, 0, 1 - a]

theorem xa_dec {a : ℝ} {j : Fin 3} (h : 1 / 2 < xa a j) :
    VotingPower.Decisive ((claimRule (1 / 2)).weights (xa a)) (claimRule (1 / 2)).quota {j} := by
  have e : ∑ i, xa a i = 1 := by simp [xa, Fin.sum_univ_three]
  show 1 / 2 * ∑ i, xa a i < ∑ i ∈ {j}, xa a i
  rw [e, sum_singleton]; linarith

/-- **NEGATIVE: under votes by claims the outcome can jump although every best
split moves continuously.** Compute is scarce at every split. As claims pass
from the second worker to the owner, the one unbeaten split falls from one to
a quarter at the point where each holds one half. So the voted split is not a
continuous function of claims, and existence has to go through the limit of
smoothed votes (`ballot_limit_scarce`). -/
theorem claim_votes_jump_NEGATIVE (Hu : ℝ) :
    ¬ ∃ v : ℝ → ℝ, ContinuousOn v (Icc (2 / 5) (3 / 5)) ∧
      ∀ a ∈ Icc (2 / 5 : ℝ) (3 / 5), v a ∈ Icc (0 : ℝ) 1 ∧ ∀ s' ∈ Icc (0 : ℝ) 1,
        ¬ Carries (claimRule (1 / 2)) (xa a) (payS witV 1 wC (1 / 5) 0 0 Hu (xa a)) s' (v a) := by
  rintro ⟨v, hvc, hv⟩
  have hell : ell witV = ![0, 1 / 5, 4 / 5] := ell_wit
  have hb : wC ≤ computeAt (atL witV.P (NM witV 1 wC (1 / 5))) 1 := wbind
  have hx : ∀ {a : ℝ}, a ∈ Icc (2 / 5 : ℝ) (3 / 5) → ∀ j, 0 ≤ xa a j := fun {a} ha j => by
    fin_cases j
    · show 0 ≤ a; linarith [ha.1]
    · exact le_rfl
    · show 0 ≤ 1 - a; linarith [ha.2]
  have v1 : ∀ a ∈ Icc (2 / 5 : ℝ) (3 / 5), 1 / 2 < a → v a = 1 / 4 := fun a ha h => by
    obtain ⟨hm, hu⟩ := hv a ha
    have h0 : xa a 0 = a := rfl
    rw [(decider_split witV_reg witV_room one_pos wC_pos hb (claimRule (1 / 2)) le_rfl (hx ha)
      (j := 0) (by rw [h0, hell]; show 0 < a + 0; linarith) (xa_dec (by rw [h0]; exact h)) hm).mp hu,
      h0, hell]
    show bestS witV (1 / 5) 0 a 0 = _
    rw [witV_best (by linarith), show a / (a - 0 / 2) = 1 by
      rw [zero_div, sub_zero]; exact div_self (by linarith)]
    norm_num
  have v2 : ∀ a ∈ Icc (2 / 5 : ℝ) (3 / 5), a < 1 / 2 → v a = 1 := fun a ha h => by
    obtain ⟨hm, hu⟩ := hv a ha
    have h0 : xa a 2 = 1 - a := rfl
    rw [(decider_split witV_reg witV_room one_pos wC_pos hb (claimRule (1 / 2)) le_rfl (hx ha)
      (j := 2) (by rw [h0, hell]; show 0 < 1 - a + 4 / 5; linarith)
      (xa_dec (by rw [h0]; linarith)) hm).mp hu, h0, hell]
    show bestS witV (1 / 5) 0 (1 - a) (4 / 5) = _
    have hp : 0 < 1 - a - 4 / 5 / 2 := by linarith
    have h3 : (5 / 2 : ℝ) ≤ (1 - a) / (1 - a - 4 / 5 / 2) := by
      rw [le_div_iff₀ hp]; linarith [ha.1]
    rw [witV_best hp, min_eq_left, max_eq_right zero_le_one]
    rw [le_div_iff₀ (by norm_num)]; linarith
  have hends : ∀ y ∈ Icc (1 / 4 : ℝ) 1, ∃ a ∈ Icc (2 / 5 : ℝ) (3 / 5), v a = y := fun y hy =>
    intermediate_value_Icc' (by norm_num) hvc (by
      rw [v1 (3 / 5) (by norm_num) (by norm_num), v2 (2 / 5) (by norm_num) (by norm_num)]
      exact hy)
  have half : ∀ {a y : ℝ}, a ∈ Icc (2 / 5 : ℝ) (3 / 5) → v a = y → y ≠ 1 / 4 → y ≠ 1 → a = 1 / 2 :=
    fun {a y} ha h h1 h2 => by
      rcases lt_trichotomy a (1 / 2) with hlt | he | hgt
      · exact absurd ((h.symm.trans (v2 a ha hlt))) h2
      · exact he
      · exact absurd ((h.symm.trans (v1 a ha hgt))) h1
  obtain ⟨a, ha, hva⟩ := hends (1 / 2) (by norm_num)
  obtain ⟨a', ha', hva'⟩ := hends (3 / 4) (by norm_num)
  rw [half ha hva (by norm_num) (by norm_num)] at hva
  rw [half ha' hva' (by norm_num) (by norm_num)] at hva'
  rw [hva] at hva'
  norm_num at hva'

end Numbers

end CompleteLoopHoursScarce

#print axioms CompleteLoopHoursScarce.hump
#print axioms CompleteLoopHoursScarce.pw_pos
#print axioms CompleteLoopHoursScarce.nuS_pos
#print axioms CompleteLoopHoursScarce.share_pos
#print axioms CompleteLoopHoursScarce.core_lt
#print axioms CompleteLoopHoursScarce.core_sign
#print axioms CompleteLoopHoursScarce.bestS_mem
#print axioms CompleteLoopHoursScarce.bestS_best
#print axioms CompleteLoopHoursScarce.core_cont
#print axioms CompleteLoopHoursScarce.bestS_cont
#print axioms CompleteLoopHoursScarce.withTau_reg
#print axioms CompleteLoopHoursScarce.outY_atL
#print axioms CompleteLoopHoursScarce.slack_out
#print axioms CompleteLoopHoursScarce.binds_of_le
#print axioms CompleteLoopHoursScarce.slack_of_ge
#print axioms CompleteLoopHoursScarce.demS_eq
#print axioms CompleteLoopHoursScarce.demS_pos
#print axioms CompleteLoopHoursScarce.demS_mono
#print axioms CompleteLoopHoursScarce.demS_scale
#print axioms CompleteLoopHoursScarce.scarce_box
#print axioms CompleteLoopHoursScarce.scarce_lasts
#print axioms CompleteLoopHoursScarce.payS_core
#print axioms CompleteLoopHoursScarce.best_split
#print axioms CompleteLoopHoursScarce.gain_sign
#print axioms CompleteLoopHoursScarce.ballot_limit_scarce
#print axioms CompleteLoopHoursScarce.decider_split
#print axioms CompleteLoopHoursScarce.bestS_owner
#print axioms CompleteLoopHoursScarce.bestS_worker
#print axioms CompleteLoopHoursScarce.smoothed_votes_settle
#print axioms CompleteLoopHoursScarce.capS_scarce
#print axioms CompleteLoopHoursScarce.capS_slack
#print axioms CompleteLoopHoursScarce.nuS_lt
#print axioms CompleteLoopHoursScarce.owner_scarce
#print axioms CompleteLoopHoursScarce.owner_slack
#print axioms CompleteLoopHoursScarce.owner_skips
#print axioms CompleteLoopHoursScarce.owner_jumps
#print axioms CompleteLoopHoursScarce.witV_room
#print axioms CompleteLoopHoursScarce.witV_pw
#print axioms CompleteLoopHoursScarce.witV_best
#print axioms CompleteLoopHoursScarce.scarce_witness
#print axioms CompleteLoopHoursScarce.owner_jumps_NEGATIVE
#print axioms CompleteLoopHoursScarce.xa_dec
#print axioms CompleteLoopHoursScarce.claim_votes_jump_NEGATIVE
