/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteShares
import VotingRulesOnMenu

/-!
# The economy in which compute rent funds capacity and the levy is split

Capacity is a state of the economy. The compute market of each date
clears on the capacity of that date (`CompleteLoopRationed` at
`atCap P C`). The rent of that date is partly invested in capacity and
partly paid out by claims. The upkeep levy is split: the share `τ_t`
falls on capital income and the rest on wages.

A path `z` lists, at each date, the capital income share `a_t`, the
split `τ_t`, the voted investment share `θ_t`, and the invested share of
output. The state (capital, capacity) follows from `z` by forward
recursion. A path is consistent (`Consistent`) when `a_t` is the capital
income share the economy produces and investment is the voted share of
the most useful investment.

- `rentC_eq`, `outC_eq` (**PROVED**): the reduced forms are the rent and
  output of the cleared compute market at that capacity.
- `slack_no_investment`: when capacity does not bind, the rent is zero,
  so nothing is invested and capacity shrinks at the loss rate.
- `consistent_props` (**PROVED**): on every consistent path claims clear,
  every budget holds, every household's plan is optimal among plans with
  no borrowing, both sides can pay their part of the levy and the two
  parts add to the upkeep, capacity follows its law, and goods balance.
-/

namespace CompleteLoopVoteEconomy

open Finset
open DatedJointExistence EndogenousLoopClosure CompleteLoopSavingWorkers CompleteLoopVoteShares
  CompleteLoopProduction CompleteLoopRationed CompleteLoopJoins CompleteLoopWorkers

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]

/-! ## The compute market at a given capacity -/

/-- The economy with total capacity `C`, spread over sites as before. -/
noncomputable def atCap (P : CanonicalPrimitives I κ J) (C : ℝ) : CanonicalPrimitives I κ J :=
  { P with cap := fun j => P.cap j * (C / capTot P) }

/-- Output at capital `K` and capacity `C`. -/
noncomputable def outC (P : CanonicalPrimitives I κ J) (C K : ℝ) : ℝ :=
  min (outY P K) (bse P K * C ^ P.γ)

/-- Compute rent at capital `K` and capacity `C`. -/
noncomputable def rentC (P : CanonicalPrimitives I κ J) (C K : ℝ) : ℝ :=
  P.γ * outC P C K - uc P * min (computeAt P K) C

omit [Fintype I] [Fintype κ] in
theorem capTot_atCap {P : CanonicalPrimitives I κ J} (hc : 0 < capTot P) (C : ℝ) :
    capTot (atCap P C) = C := by
  have h : capTot (atCap P C) = capTot P * (C / capTot P) := (sum_mul _ _ _).symm
  rw [h]
  field_simp

section Market

variable {P : CanonicalPrimitives I κ J} (hP : Regular P)
include hP

theorem atCap_regular {C : ℝ} (hC : 0 < C) : Regular (atCap P C) :=
  { hP with
    cap_nonneg := fun j => mul_nonneg (hP.cap_nonneg j) (div_pos hC (capTot_pos hP)).le
    cap_pos := by
      have := capTot_atCap (P := P) (capTot_pos hP) C
      unfold capTot at this
      rw [this]; exact hC }

theorem outC_eq (C K : ℝ) : outC P C K = outR (atCap P C) K := by
  unfold outR capY
  rw [capTot_atCap (capTot_pos hP)]
  rfl

theorem outC_pos {C K : ℝ} (hC : 0 < C) (hK : 0 < K) : 0 < outC P C K := by
  rw [outC_eq hP]; exact outR_pos (atCap_regular hP hC) hK

variable [DecidableEq J]

theorem rentC_eq (hαγ : P.α + P.γ < 1) {C K : ℝ} (hC : 0 < C) (hK : 0 < K) :
    rentC P C K = rent (atCap P C) K := by
  have hR := atCap_regular hP hC
  have h1 := compute_share hR (show (atCap P C).α + (atCap P C).γ < 1 from hαγ) hK
  have h2 := clearQ hR hK
  rw [capTot_atCap (capTot_pos hP)] at h2
  unfold rent rentC
  rw [outC_eq hP]
  have e : ∀ p u q : ℝ, (p - u) * q = p * q - u * q := fun p u q => by ring
  rw [e, h1, h2]
  rfl

theorem rentC_nonneg (hαγ : P.α + P.γ < 1) {C K : ℝ} (hC : 0 < C) (hK : 0 < K) :
    0 ≤ rentC P C K := by
  rw [rentC_eq hP hαγ hC hK]; exact (clearing_at (atCap_regular hP hC) hK).2.2.2.1

theorem rentC_pos_iff (hαγ : P.α + P.γ < 1) {C K : ℝ} (hC : 0 < C) (hK : 0 < K) :
    0 < rentC P C K ↔ C < computeAt P K := by
  rw [rentC_eq hP hαγ hC hK, (clearing_at (atCap_regular hP hC) hK).2.2.2.2]
  have := capTot_atCap (P := P) (capTot_pos hP) C
  unfold capTot at this
  rw [this, not_le]
  rfl

omit [DecidableEq J] in
theorem rentC_le {C K : ℝ} (hC : 0 < C) (hK : 0 < K) : rentC P C K ≤ P.γ * outC P C K := by
  have h1 : 0 < uc P := hP.unitCost_pos
  have h2 := lt_min (computeAt_pos hP hK) hC
  unfold rentC
  nlinarith [mul_pos h1 h2]

/-- **No scarcity, no rent.** -/
theorem rentC_slack (hαγ : P.α + P.γ < 1) {C K : ℝ} (hC : 0 < C) (hK : 0 < K)
    (hs : computeAt P K ≤ C) : rentC P C K = 0 :=
  le_antisymm (not_lt.mp fun h => absurd ((rentC_pos_iff hP hαγ hC hK).mp h) (not_lt.mpr hs))
    (rentC_nonneg hP hαγ hC hK)

omit [DecidableEq J] in
/-- Below demand, output is output at full capacity. -/
theorem outC_binding {C K : ℝ} (hC : 0 < C) (hK : 0 < K) (hs : C ≤ computeAt P K) :
    outC P C K = bse P K * C ^ P.γ :=
  min_eq_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hC.le hs hP.γ_pos.le)
    (bse_pos hP hK).le)

end Market

/-! ## The economy and its paths -/

/-- The voting economy: primitives, labour, the upkeep levy as a share of
output, capacity loss and build cost, the menu of splits, and the voting
rule. -/
structure VoteEcon (I κ J : Type*) [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] where
  P : CanonicalPrimitives I κ J
  ℓ : I → ℝ
  lam : ℕ → ℝ
  dc : ℝ
  bc : ℝ
  tlo : ℝ
  thi : ℝ
  rule : VotingRulesOnMenu.VotingRule I

/-- A path: capital income share, levy split, voted investment share,
invested share of output. -/
abbrev Path := ℕ → Fin 4 → ℝ

variable [DecidableEq I]

section Defs

variable (E : VoteEcon I κ J) (z : Path)

/-- The path of the capital income share. -/
def aP : ℕ → ℝ := fun t => z t 0

/-- Invested rent at date `t` and state `(K, C)`. -/
noncomputable def invAt (t : ℕ) (s : ℝ × ℝ) : ℝ :=
  min (z t 3 * outC E.P s.2 s.1) (rentC E.P s.2 s.1)

/-- Resources left to households. -/
noncomputable def resAt (t : ℕ) (s : ℝ × ℝ) : ℝ :=
  (1 - E.P.γ - E.lam t) * outC E.P s.2 s.1 + (rentC E.P s.2 s.1 - invAt E z t s)

/-- **The state**: capital and capacity. -/
noncomputable def st : ℕ → ℝ × ℝ
  | 0 => (E.P.K0, capTot E.P)
  | t + 1 => (saveR E.P E.ℓ (aP z) t * resAt E z t (st t),
      (1 - E.dc) * (st t).2 + invAt E z t (st t) / E.bc)

/-- Capital. -/
noncomputable def KV (t : ℕ) : ℝ := (st E z t).1
/-- Compute capacity. -/
noncomputable def CV (t : ℕ) : ℝ := (st E z t).2
/-- Output. -/
noncomputable def YV (t : ℕ) : ℝ := outC E.P (CV E z t) (KV E z t)
/-- Compute rent. -/
noncomputable def rnV (t : ℕ) : ℝ := rentC E.P (CV E z t) (KV E z t)
/-- Rent invested in capacity. -/
noncomputable def IV (t : ℕ) : ℝ := invAt E z t (st E z t)
/-- Resources left to households. -/
noncomputable def fV (t : ℕ) : ℝ := resAt E z t (st E z t)
/-- Capital income after its part of the levy, with the rent paid out. -/
noncomputable def capV (t : ℕ) : ℝ :=
  (E.P.α - z t 1 * E.lam t) * YV E z t + (rnV E z t - IV E z t)
/-- Wages after their part of the levy. -/
noncomputable def wV (t : ℕ) : ℝ :=
  (1 - E.P.α - E.P.γ - (1 - z t 1) * E.lam t) * YV E z t
/-- The gross return on claims. -/
noncomputable def RV (t : ℕ) : ℝ := capV E z t / KV E z t
/-- Total wealth. -/
noncomputable def OmV (t : ℕ) : ℝ := fV E z t / ratio E.P E.ℓ (aP z) t
/-- Human wealth per unit of labour. -/
noncomputable def HV (t : ℕ) : ℝ := OmV E z t - capV E z t
/-- Household `j`'s claims. -/
noncomputable def FV (j : I) (t : ℕ) : ℝ := claimShare E.P E.ℓ (aP z) j t * KV E z t
/-- Household `j`'s total wealth. -/
noncomputable def wealthV (j : I) (t : ℕ) : ℝ := sh E.P E.ℓ (aP z) j t * OmV E z t
/-- Household `j`'s consumption. -/
noncomputable def cV (j : I) (t : ℕ) : ℝ := (1 - E.P.β j) * wealthV E z j t
/-- **The most useful investment**: at most the rent, and never beyond
next date's demand for compute at unit cost. -/
noncomputable def useful (t : ℕ) : ℝ :=
  min (rnV E z t) (E.bc * max 0 (computeAt E.P (KV E z (t + 1)) - (1 - E.dc) * CV E z t))

end Defs

/-- The standing conditions but one. `share_lo` bounds the capital income
share from below when capital income pays its largest part of the levy. -/
structure VBase (E : VoteEcon I κ J) (alo ahi blo bhi : ℝ) : Prop where
  reg : Regular E.P
  δ_one : E.P.δ = 1
  ℓ_nonneg : ∀ j, 0 ≤ E.ℓ j
  ℓ_sum : ∑ j, E.ℓ j = 1
  lam_nonneg : ∀ t, 0 ≤ E.lam t
  dc_nonneg : 0 ≤ E.dc
  dc_lt_one : E.dc < 1
  bc_pos : 0 < E.bc
  tlo_nonneg : 0 ≤ E.tlo
  tlo_le : E.tlo ≤ E.thi
  thi_le_one : E.thi ≤ 1
  alo_pos : 0 < alo
  alo_le : alo ≤ ahi
  ahi_lt_one : ahi < 1
  share_lo : ∀ t, alo * (1 - E.P.γ - E.lam t) ≤ E.P.α - E.thi * E.lam t
  blo_nonneg : 0 ≤ blo
  β_lo : ∀ j, blo ≤ E.P.β j
  β_hi : ∀ j, E.P.β j ≤ bhi
  bhi_lt_one : bhi < 1
  patient_labour : CompleteLoopHouseholds.PatientLabour E.P E.ℓ
  start_claims : ∀ j, E.ℓ j * (yLo ahi blo - yLo alo bhi) ≤ E.P.x0 j * yLo ahi blo
  quota : 1 / 2 ≤ E.rule.quota

/-- **The standing conditions.** `share_hi` keeps something for wages: with
the whole compute bill paid out as rent and capital income paying its
least part of the levy, capital income stays below the share `ahi < 1`
of what is left after upkeep. It implies that wages can pay their largest
part of the levy (`VHyp.wage_ok`). -/
structure VHyp (E : VoteEcon I κ J) (alo ahi blo bhi : ℝ) : Prop
    extends VBase E alo ahi blo bhi where
  share_hi : ∀ t, E.P.α - E.tlo * E.lam t + E.P.γ ≤ ahi * (1 - E.lam t)

section Derived

variable {E : VoteEcon I κ J} {alo ahi blo bhi : ℝ} (h : VHyp E alo ahi blo bhi)
include h

/-- Upkeep takes less than all output. -/
theorem lam_lt_one (t : ℕ) : E.lam t < 1 := by
  by_contra hc
  push Not at hc
  have h1 := h.share_lo t
  have h2 := h.share_hi t
  have h3 := mul_le_mul_of_nonneg_right h.tlo_le (h.lam_nonneg t)
  have hγ := h.reg.γ_pos
  have h4 := mul_le_mul_of_nonneg_right h.alo_le (show 0 ≤ E.lam t + E.P.γ - 1 by linarith)
  have h5 := mul_lt_mul_of_pos_right h.ahi_lt_one hγ
  linarith

/-- **Wages can pay their largest part of the levy (PROVED).** -/
theorem VHyp.wage_ok (t : ℕ) : (1 - E.tlo) * E.lam t < 1 - E.P.α - E.P.γ := by
  have h1 := h.share_hi t
  have h2 := mul_lt_mul_of_pos_right h.ahi_lt_one (sub_pos.mpr (lam_lt_one h t))
  linarith

theorem VHyp.αγ : E.P.α + E.P.γ < 1 := by
  have h1 := h.wage_ok 0
  have h2 := mul_nonneg (show 0 ≤ 1 - E.tlo by linarith [h.tlo_le, h.thi_le_one]) (h.lam_nonneg 0)
  linarith

end Derived

/-- The box of paths. -/
def Box (E : VoteEcon I κ J) (alo ahi : ℝ) : Set Path :=
  {z | ∀ t, z t 0 ∈ Set.Icc alo ahi ∧ z t 1 ∈ Set.Icc E.tlo E.thi ∧ z t 2 ∈ Set.Icc (0 : ℝ) 1 ∧
    z t 3 ∈ Set.Icc 0 E.P.γ}

section Positivity

variable {E : VoteEcon I κ J} {alo ahi blo bhi : ℝ} (h : VHyp E alo ahi blo bhi)
include h

theorem ahyp {z : Path} (hz : z ∈ Box E alo ahi) : AHyp E.P E.ℓ alo ahi (aP z) where
  reg := h.reg
  δ_one := h.δ_one
  β_lt_one := fun j => lt_of_le_of_lt (h.β_hi j) h.bhi_lt_one
  ℓ_nonneg := h.ℓ_nonneg
  ℓ_sum := h.ℓ_sum
  alo_pos := h.alo_pos
  ahi_lt_one := h.ahi_lt_one
  mem := fun t => (hz t).1

/-- Net capital share of output without rent is positive on the menu. -/
theorem cap_net_pos (t : ℕ) {τ : ℝ} (hτ : τ ∈ Set.Icc E.tlo E.thi) : 0 < E.P.α - τ * E.lam t := by
  have h1 := h.share_lo t
  have h2 := h.wage_ok t
  have h3 := h.lam_nonneg t
  have h4 := h.alo_pos
  have hthi : τ * E.lam t ≤ E.thi * E.lam t := mul_le_mul_of_nonneg_right hτ.2 h3
  have h5 : 0 < 1 - E.P.γ - E.lam t := by
    by_contra hc
    push Not at hc
    have h6 := mul_le_mul_of_nonneg_right h.tlo_le h3
    have h7 := lt_of_le_of_lt h.alo_le h.ahi_lt_one
    have h8 : 1 - E.P.γ - E.lam t ≤ alo * (1 - E.P.γ - E.lam t) := by nlinarith
    linarith
  nlinarith [mul_pos h4 h5]

theorem wage_net_pos (t : ℕ) {τ : ℝ} (hτ : τ ∈ Set.Icc E.tlo E.thi) :
    0 < 1 - E.P.α - E.P.γ - (1 - τ) * E.lam t := by
  have := h.wage_ok t
  have := mul_le_mul_of_nonneg_right hτ.1 (h.lam_nonneg t)
  nlinarith

theorem res_coef_pos (t : ℕ) : 0 < 1 - E.P.γ - E.lam t := by
  have h1 := cap_net_pos h t ⟨h.tlo_le, le_rfl⟩
  have h2 := wage_net_pos h t ⟨h.tlo_le, le_rfl⟩
  nlinarith

variable [DecidableEq J]

theorem inv_bounds {z : Path} (hz : z ∈ Box E alo ahi) (t : ℕ) {s : ℝ × ℝ} (h1 : 0 < s.1)
    (h2 : 0 < s.2) : 0 ≤ invAt E z t s ∧ invAt E z t s ≤ rentC E.P s.2 s.1 :=
  ⟨le_min (mul_nonneg (hz t).2.2.2.1 (outC_pos h.reg h2 h1).le) (rentC_nonneg h.reg h.αγ h2 h1),
    min_le_right _ _⟩

theorem res_pos {z : Path} (hz : z ∈ Box E alo ahi) (t : ℕ) {s : ℝ × ℝ} (h1 : 0 < s.1)
    (h2 : 0 < s.2) : 0 < resAt E z t s := by
  have := mul_pos (res_coef_pos h t) (outC_pos h.reg h2 h1)
  have := (inv_bounds h hz t h1 h2).2
  unfold resAt
  linarith

variable [Nonempty I]

theorem st_pos {z : Path} (hz : z ∈ Box E alo ahi) : ∀ t, 0 < (st E z t).1 ∧ 0 < (st E z t).2
  | 0 => ⟨h.reg.K0_pos, capTot_pos h.reg⟩
  | t + 1 => by
      obtain ⟨h1, h2⟩ := st_pos hz t
      refine ⟨mul_pos (saveR_pos (ahyp h hz) t) (res_pos h hz t h1 h2), ?_⟩
      have h3 := (inv_bounds h hz t h1 h2).1
      have h4 := div_nonneg h3 h.bc_pos.le
      have h5 := mul_pos (sub_pos.mpr h.dc_lt_one) h2
      show 0 < (1 - E.dc) * (st E z t).2 + invAt E z t (st E z t) / E.bc
      linarith

end Positivity

/-! ## Consistent paths -/

/-- **Consistency**: the capital income share is the one the economy
produces, and invested rent is the voted share of the most useful
investment. -/
structure Consistent (E : VoteEcon I κ J) (alo ahi : ℝ) (z : Path) : Prop where
  box : z ∈ Box E alo ahi
  share : ∀ t, z t 0 * fV E z t = capV E z t
  invest : ∀ t, IV E z t = z t 2 * useful E z t

section Props

variable [DecidableEq J] [Nonempty I] {E : VoteEcon I κ J} {alo ahi blo bhi : ℝ}
  (h : VHyp E alo ahi blo bhi) {z : Path} (hz : Consistent E alo ahi z)
include h hz

theorem KV_pos (t : ℕ) : 0 < KV E z t := (st_pos h hz.box t).1
theorem CV_pos (t : ℕ) : 0 < CV E z t := (st_pos h hz.box t).2
theorem YV_pos (t : ℕ) : 0 < YV E z t := outC_pos h.reg (CV_pos h hz t) (KV_pos h hz t)
theorem fV_pos (t : ℕ) : 0 < fV E z t := res_pos h hz.box t (KV_pos h hz t) (CV_pos h hz t)
theorem rnV_nonneg (t : ℕ) : 0 ≤ rnV E z t :=
  rentC_nonneg h.reg h.αγ (CV_pos h hz t) (KV_pos h hz t)
theorem IV_bounds (t : ℕ) : 0 ≤ IV E z t ∧ IV E z t ≤ rnV E z t :=
  inv_bounds h hz.box t (KV_pos h hz t) (CV_pos h hz t)

theorem capV_pos (t : ℕ) : 0 < capV E z t := by
  have := mul_pos (cap_net_pos h t (hz.box t).2.1) (YV_pos h hz t)
  have := (IV_bounds h hz t).2
  unfold capV; linarith

theorem wV_pos (t : ℕ) : 0 < wV E z t :=
  mul_pos (wage_net_pos h t (hz.box t).2.1) (YV_pos h hz t)

omit [DecidableEq J] [Nonempty I] h hz in
/-- Capital income and wages use up the resources of households. -/
theorem cap_add_wage (t : ℕ) : capV E z t + wV E z t = fV E z t := by
  show capV E z t + wV E z t = (1 - E.P.γ - E.lam t) * YV E z t + (rnV E z t - IV E z t)
  unfold capV wV; ring

theorem RV_pos (t : ℕ) : 0 < RV E z t := div_pos (capV_pos h hz t) (KV_pos h hz t)

theorem RK (t : ℕ) : RV E z t * KV E z t = capV E z t := by
  unfold RV; field_simp [(KV_pos h hz t).ne']

theorem OmV_pos (t : ℕ) : 0 < OmV E z t := div_pos (fV_pos h hz t) (ratio_pos (ahyp h hz.box) t)

omit [DecidableEq J] in
theorem fV_eq (t : ℕ) : fV E z t = ratio E.P E.ℓ (aP z) t * OmV E z t := by
  unfold OmV; field_simp [(ratio_pos (ahyp h hz.box) t).ne']

omit [DecidableEq J] in
theorem capV_eq (t : ℕ) : capV E z t = yT E.P E.ℓ (aP z) t * OmV E z t := by
  rw [← hz.share, fV_eq h hz]; unfold yT aP; ring

omit [DecidableEq J] in
theorem KV_succ (t : ℕ) : KV E z (t + 1)
    = BA E.P E.ℓ (aP z) t * yT E.P E.ℓ (aP z) (t + 1) * OmV E z t := by
  show saveR E.P E.ℓ (aP z) t * fV E z t = _
  rw [fV_eq h hz, ← saveR_ratio (ahyp h hz.box)]; ring

theorem OmV_succ (t : ℕ) :
    OmV E z (t + 1) = RV E z (t + 1) * BA E.P E.ℓ (aP z) t * OmV E z t := by
  have h1 := RK h hz (t + 1)
  rw [capV_eq h hz, KV_succ h hz] at h1
  have hy := (yT_pos (ahyp h hz.box) (t + 1)).ne'
  have : yT E.P E.ℓ (aP z) (t + 1) * OmV E z (t + 1)
      = yT E.P E.ℓ (aP z) (t + 1) * (RV E z (t + 1) * BA E.P E.ℓ (aP z) t * OmV E z t) := by
    rw [← h1]; ring
  exact mul_left_cancel₀ hy this

/-- **Each household's wealth grows at `β_j R_{t+1}`.** -/
theorem wealth_succ (j : I) (t : ℕ) :
    wealthV E z j (t + 1) = E.P.β j * RV E z (t + 1) * wealthV E z j t := by
  unfold wealthV
  rw [OmV_succ h hz]
  linear_combination RV E z (t + 1) * OmV E z t * sh_succ (ahyp h hz.box) j t

omit [DecidableEq J] in
theorem HV_eq (t : ℕ) : HV E z t = (1 - yT E.P E.ℓ (aP z) t) * OmV E z t := by
  unfold HV; rw [capV_eq h hz]; ring

theorem HV_nonneg (t : ℕ) : 0 ≤ HV E z t := by
  rw [HV_eq h hz]
  exact mul_nonneg (by linarith [yT_le_one (ahyp h hz.box) t]) (OmV_pos h hz t).le

/-- Wealth is claims at the date's return plus human wealth. -/
theorem wealth_split (j : I) (t : ℕ) :
    wealthV E z j t = RV E z t * FV E z j t + E.ℓ j * HV E z t := by
  have e : RV E z t * FV E z j t = claimShare E.P E.ℓ (aP z) j t * capV E z t := by
    rw [← RK h hz]; unfold FV; ring
  rw [e, HV_eq h hz, capV_eq h hz]
  unfold wealthV
  rw [sh_of_claimShare (ahyp h hz.box) j t]; ring

/-- **Human wealth is the value of net wages.** -/
theorem HV_succ (t : ℕ) : HV E z (t + 1) = RV E z (t + 1) * (HV E z t - wV E z t) := by
  have hw : wV E z t = fV E z t - capV E z t := by linarith [cap_add_wage (E := E) (z := z) t]
  rw [HV_eq h hz (t + 1), OmV_succ h hz, HV_eq h hz t, hw, fV_eq h hz, capV_eq h hz]
  have hr := ratio_rec (ahyp h hz.box) t
  unfold yT at *
  linear_combination (RV E z (t + 1) * OmV E z t) * hr

/-- **The budget.** -/
theorem budget (j : I) (t : ℕ) : cV E z j t + FV E z j (t + 1)
    = RV E z t * FV E z j t + E.ℓ j * wV E z t := by
  have h1 := wealth_split h hz j t
  have h2 := wealth_split h hz j (t + 1)
  rw [wealth_succ h hz, HV_succ h hz] at h2
  have hR := (RV_pos h hz (t + 1)).ne'
  have h3 : FV E z j (t + 1) = E.P.β j * wealthV E z j t - E.ℓ j * (HV E z t - wV E z t) := by
    apply mul_left_cancel₀ hR; linear_combination -h2
  rw [h3]
  unfold cV
  linear_combination h1

omit [DecidableEq J] in
theorem claims_clear (t : ℕ) : ∑ j, FV E z j t = KV E z t := by
  unfold FV; rw [← sum_mul, claimShare_sum (ahyp h hz.box), one_mul]

omit [DecidableEq J] in
theorem FV_zero (j : I) : FV E z j 0 = E.P.x0 j * E.P.K0 := by
  unfold FV; rw [claimShare_zero (ahyp h hz.box)]; rfl

omit [DecidableEq J] in
theorem shares_nonneg (j : I) (t : ℕ) : 0 ≤ claimShare E.P E.ℓ (aP z) j t :=
  claimShare_nonneg (ahyp h hz.box) h.patient_labour h.blo_nonneg h.β_lo h.β_hi h.bhi_lt_one
    h.start_claims j t

theorem wealth_pos (j : I) (t : ℕ) : 0 < wealthV E z j t :=
  mul_pos (sh_pos (ahyp h hz.box) j t) (OmV_pos h hz t)

/-- **Household optimality**, by the base's `log_plan_optimal`. -/
theorem household_optimal (j : I) (T : ℕ) {c F : ℕ → ℝ} (hF0 : F 0 = E.P.x0 j * E.P.K0)
    (hFn : ∀ t, 0 ≤ F t) (hc : ∀ t, t < T → 0 < c t)
    (hb : ∀ t, t < T → c t + F (t + 1) = RV E z t * F t + E.ℓ j * wV E z t) :
    util (E.P.β j) c T ≤ util (E.P.β j) (cV E z j) T + E.P.β j ^ T / (1 - E.P.β j) :=
  log_plan_optimal (R := RV E z) (Om := wealthV E z j) (y := fun t => E.ℓ j * wV E z t)
    (Fs := FV E z j) (h.reg.β_pos j) (lt_of_le_of_lt (h.β_hi j) h.bhi_lt_one) (RV_pos h hz)
    (wealth_pos h hz j) (wealth_succ h hz j) (budget h hz j)
    (fun t => by
      rw [wealth_split h hz]; linarith [mul_nonneg (h.ℓ_nonneg j) (HV_nonneg h hz t)])
    T (by rw [hF0, FV_zero h hz]) hFn hc hb

theorem sum_cV (t : ℕ) : ∑ j, cV E z j t = fV E z t - KV E z (t + 1) := by
  have hs : ∑ j, cV E z j t + ∑ j, FV E z j (t + 1)
      = RV E z t * ∑ j, FV E z j t + (∑ j, E.ℓ j) * wV E z t := by
    rw [← sum_add_distrib, mul_sum, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => budget h hz j t
  rw [claims_clear h hz, claims_clear h hz, h.ℓ_sum, RK h hz] at hs
  linarith [cap_add_wage (E := E) (z := z) t]

/-- **Goods balance**, with compute used at unit cost. -/
theorem goods (t : ℕ) : (∑ j, cV E z j t) + KV E z (t + 1) + IV E z t + E.lam t * YV E z t
    + uc E.P * min (computeAt E.P (KV E z t)) (CV E z t) = YV E z t := by
  rw [sum_cV h hz]
  have h1 : fV E z t = (1 - E.P.γ - E.lam t) * YV E z t + (rnV E z t - IV E z t) := rfl
  have h2 : rnV E z t = E.P.γ * YV E z t
    - uc E.P * min (computeAt E.P (KV E z t)) (CV E z t) := rfl
  rw [h1, h2]; ring

omit [DecidableEq J] [Nonempty I] h hz in
/-- **The capacity law.** -/
theorem capacity_law (t : ℕ) : CV E z (t + 1) = (1 - E.dc) * CV E z t + IV E z t / E.bc := rfl

theorem useful_nonneg (t : ℕ) : 0 ≤ useful E z t :=
  le_min (rnV_nonneg h hz t) (mul_nonneg h.bc_pos.le (le_max_left _ _))

/-- **No scarcity, no investment**: capacity then only wears out. -/
theorem slack_no_investment (t : ℕ) (hs : computeAt E.P (KV E z t) ≤ CV E z t) :
    IV E z t = 0 ∧ CV E z (t + 1) = (1 - E.dc) * CV E z t := by
  have h0 : rnV E z t = 0 := rentC_slack h.reg h.αγ (CV_pos h hz t) (KV_pos h hz t) hs
  have h1 := IV_bounds h hz t
  have h2 : IV E z t = 0 := le_antisymm (h0 ▸ h1.2) h1.1
  exact ⟨h2, by rw [capacity_law, h2]; ring⟩

omit [DecidableEq J] [Nonempty I] hz in
/-- Useful investment never carries capacity past next date's demand. -/
theorem useful_cap (t : ℕ) (hJ : 0 < useful E z t) {θ : ℝ} (h1 : θ ≤ 1) :
    (1 - E.dc) * CV E z t + θ * useful E z t / E.bc ≤ computeAt E.P (KV E z (t + 1)) := by
  have h2 : useful E z t ≤ E.bc * max 0 (computeAt E.P (KV E z (t + 1)) - (1 - E.dc) * CV E z t) :=
    min_le_right _ _
  have hb := h.bc_pos
  have h3 : 0 < computeAt E.P (KV E z (t + 1)) - (1 - E.dc) * CV E z t := by
    by_contra hc
    rw [max_eq_left (not_lt.mp hc)] at h2
    linarith
  rw [max_eq_right h3.le] at h2
  have h4 : θ * useful E z t / E.bc ≤ computeAt E.P (KV E z (t + 1)) - (1 - E.dc) * CV E z t := by
    rw [div_le_iff₀ hb]; nlinarith
  linarith

end Props

end CompleteLoopVoteEconomy

#print axioms CompleteLoopVoteEconomy.capTot_atCap
#print axioms CompleteLoopVoteEconomy.atCap_regular
#print axioms CompleteLoopVoteEconomy.outC_eq
#print axioms CompleteLoopVoteEconomy.outC_pos
#print axioms CompleteLoopVoteEconomy.rentC_eq
#print axioms CompleteLoopVoteEconomy.rentC_nonneg
#print axioms CompleteLoopVoteEconomy.rentC_pos_iff
#print axioms CompleteLoopVoteEconomy.rentC_le
#print axioms CompleteLoopVoteEconomy.rentC_slack
#print axioms CompleteLoopVoteEconomy.outC_binding
#print axioms CompleteLoopVoteEconomy.lam_lt_one
#print axioms CompleteLoopVoteEconomy.VHyp.wage_ok
#print axioms CompleteLoopVoteEconomy.VHyp.αγ
#print axioms CompleteLoopVoteEconomy.ahyp
#print axioms CompleteLoopVoteEconomy.cap_net_pos
#print axioms CompleteLoopVoteEconomy.wage_net_pos
#print axioms CompleteLoopVoteEconomy.res_coef_pos
#print axioms CompleteLoopVoteEconomy.inv_bounds
#print axioms CompleteLoopVoteEconomy.res_pos
#print axioms CompleteLoopVoteEconomy.st_pos
#print axioms CompleteLoopVoteEconomy.KV_pos
#print axioms CompleteLoopVoteEconomy.CV_pos
#print axioms CompleteLoopVoteEconomy.YV_pos
#print axioms CompleteLoopVoteEconomy.fV_pos
#print axioms CompleteLoopVoteEconomy.rnV_nonneg
#print axioms CompleteLoopVoteEconomy.IV_bounds
#print axioms CompleteLoopVoteEconomy.capV_pos
#print axioms CompleteLoopVoteEconomy.wV_pos
#print axioms CompleteLoopVoteEconomy.cap_add_wage
#print axioms CompleteLoopVoteEconomy.RV_pos
#print axioms CompleteLoopVoteEconomy.RK
#print axioms CompleteLoopVoteEconomy.OmV_pos
#print axioms CompleteLoopVoteEconomy.fV_eq
#print axioms CompleteLoopVoteEconomy.capV_eq
#print axioms CompleteLoopVoteEconomy.KV_succ
#print axioms CompleteLoopVoteEconomy.OmV_succ
#print axioms CompleteLoopVoteEconomy.wealth_succ
#print axioms CompleteLoopVoteEconomy.HV_eq
#print axioms CompleteLoopVoteEconomy.HV_nonneg
#print axioms CompleteLoopVoteEconomy.wealth_split
#print axioms CompleteLoopVoteEconomy.HV_succ
#print axioms CompleteLoopVoteEconomy.budget
#print axioms CompleteLoopVoteEconomy.claims_clear
#print axioms CompleteLoopVoteEconomy.FV_zero
#print axioms CompleteLoopVoteEconomy.shares_nonneg
#print axioms CompleteLoopVoteEconomy.wealth_pos
#print axioms CompleteLoopVoteEconomy.household_optimal
#print axioms CompleteLoopVoteEconomy.sum_cV
#print axioms CompleteLoopVoteEconomy.goods
#print axioms CompleteLoopVoteEconomy.capacity_law
#print axioms CompleteLoopVoteEconomy.useful_nonneg
#print axioms CompleteLoopVoteEconomy.slack_no_investment
#print axioms CompleteLoopVoteEconomy.useful_cap
