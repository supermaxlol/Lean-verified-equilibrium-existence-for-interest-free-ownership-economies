/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteTreeJoin

/-!
# Growth in the core
-/

namespace CoreGrowth

open Finset Filter
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk
  CompleteLoopRepairTree CompleteLoopRepairLedger CompleteLoopRepairInfinite CompleteLoopNodeRange
  CompleteLoopVoteTreeHouse CompleteLoopVoteMarket CompleteLoopVoteEconomy CompleteLoopVoteTree
  CompleteLoopVoteTreeRange CompleteLoopVoteTight CompleteLoopVoteNode CompleteLoopVoteTreeChain
  CompleteLoopVoteTreeCut CompleteLoopVoteTreeJoin CrraGeneralSigma
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par crraE crraE_eq)

universe u

variable {S : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-! ## Units of production -/

/-- The core's primitives in units that take growth out. -/
noncomputable def detP (P : CanonicalPrimitives I κ J) (G : ℝ) (B : I → ℝ) :
    CanonicalPrimitives I κ J :=
  { P with
    β := B
    A := P.A / G ^ (P.α + P.γ)
    δ := 1 - (1 - P.δ) / G
    K0 := G * P.K0
    q := fun k => P.q k / G
    cap := fun j => G * P.cap j }

/-- The primitives of date `t`: the same technology with `s` times the labour. -/
def atL (P : CanonicalPrimitives I κ J) (s : ℝ) : CanonicalPrimitives I κ J :=
  { P with Lbar := s * P.Lbar }

section Units

variable {P : CanonicalPrimitives I κ J} (hP : Regular P) {G s : ℝ} (hG : 0 < G) (hs : 0 < s)
  {B : I → ℝ}

omit [Fintype I] [DecidableEq I] [Fintype J] in
theorem uc_det : uc (detP P G B) = uc P / G := by
  show ∑ k, P.q k / G * P.a k = (∑ k, P.q k * P.a k) / G
  rw [sum_div]; exact sum_congr rfl fun k _ => by ring

omit [Fintype I] [DecidableEq I] [Fintype κ] in
theorem capTot_det : capTot (detP P G B) = G * capTot P := (mul_sum _ _ _).symm

include hP

omit [DecidableEq I] in
theorem atL_reg (hs : 0 < s) : Regular (atL P s) := { hP with Lbar_pos := mul_pos hs hP.Lbar_pos }

include hG hs

omit [DecidableEq I] in
theorem bse_unit {k : ℝ} (hk : 0 < k) :
    bse (atL P s) (s * (k / G)) = s ^ (1 - P.γ) * G ^ P.γ * bse (detP P G B) k := by
  show P.A * (s * (k / G)) ^ P.α * (s * P.Lbar) ^ (1 - P.α - P.γ)
    = s ^ (1 - P.γ) * G ^ P.γ * (P.A / G ^ (P.α + P.γ) * k ^ P.α * P.Lbar ^ (1 - P.α - P.γ))
  rw [Real.mul_rpow hs.le (div_pos hk hG).le, Real.div_rpow hk.le hG.le,
    Real.mul_rpow hs.le hP.Lbar_pos.le, Real.rpow_add hG,
    show 1 - P.γ = P.α + (1 - P.α - P.γ) by ring, Real.rpow_add hs]
  have h1 := (Real.rpow_pos_of_pos hG P.α).ne'
  have h2 := (Real.rpow_pos_of_pos hG P.γ).ne'
  field_simp

omit [DecidableEq I] in
theorem demand_unit {k : ℝ} (hk : 0 < k) :
    computeAt (atL P s) (s * (k / G)) = s * (computeAt (detP P G B) k / G) := by
  have hu : 0 < uc P := hP.unitCost_pos
  have hg : 1 - P.γ ≠ 0 := by linarith [hP.γ_lt_one]
  have hb : 0 < bse (detP P G B) k := by
    refine mul_pos (mul_pos (div_pos hP.A_pos (Real.rpow_pos_of_pos hG _))
      (Real.rpow_pos_of_pos hk _)) (Real.rpow_pos_of_pos hP.Lbar_pos _)
  show (P.γ * bse (atL P s) (s * (k / G)) / uc P) ^ (1 / (1 - P.γ))
    = s * ((P.γ * bse (detP P G B) k / uc (detP P G B)) ^ (1 / (1 - P.γ)) / G)
  rw [bse_unit hP hG hs hk (B := B), uc_det]
  have e : P.γ * (s ^ (1 - P.γ) * G ^ P.γ * bse (detP P G B) k) / uc P
      = (s / G) ^ (1 - P.γ) * (P.γ * bse (detP P G B) k / (uc P / G)) := by
    rw [Real.div_rpow hs.le hG.le, Real.rpow_sub hG, Real.rpow_one]
    have := (Real.rpow_pos_of_pos hG P.γ).ne'
    field_simp
  have hq : 0 < P.γ * bse (detP P G B) k / (uc P / G) :=
    div_pos (mul_pos hP.γ_pos hb) (div_pos hu hG)
  rw [e, Real.mul_rpow (Real.rpow_nonneg (div_pos hs hG).le _) hq.le,
    ← Real.rpow_mul (div_pos hs hG).le, mul_one_div_cancel hg, Real.rpow_one]
  ring

omit [DecidableEq I] in
theorem used_unit {c x : ℝ} (hc : 0 < c) : (s * (c / G)) ^ x = s ^ x * (c ^ x / G ^ x) := by
  rw [Real.mul_rpow hs.le (div_pos hc hG).le, Real.div_rpow hc.le hG.le]

omit [DecidableEq I] in
/-- **Output of the growing economy is output of the core times `s` (PROVED).** -/
theorem out_unit {c k : ℝ} (hc : 0 < c) (hk : 0 < k) :
    outC (atL P s) (s * (c / G)) (s * (k / G)) = s * outC (detP P G B) c k := by
  have hD : 0 < computeAt (detP P G B) k := by
    have h1 := computeAt_pos (atL_reg hP hs) (mul_pos hs (div_pos hk hG))
    rw [demand_unit hP hG hs hk (B := B)] at h1
    have h2 := pos_of_mul_pos_right h1 hs.le
    have h3 := mul_pos h2 hG
    rwa [div_mul_cancel₀ _ hG.ne'] at h3
  have key : ∀ x, 0 < x → s ^ (1 - P.γ) * G ^ P.γ * bse (detP P G B) k * (s * (x / G)) ^ P.γ
      = s * (bse (detP P G B) k * x ^ P.γ) := fun x hx => by
    rw [used_unit hP hG hs hx, Real.rpow_sub hs, Real.rpow_one]
    have h1 := (Real.rpow_pos_of_pos hG P.γ).ne'
    have h2 := (Real.rpow_pos_of_pos hs P.γ).ne'
    field_simp
  show min (bse (atL P s) (s * (k / G)) * computeAt (atL P s) (s * (k / G)) ^ P.γ)
      (bse (atL P s) (s * (k / G)) * (s * (c / G)) ^ P.γ)
    = s * min (bse (detP P G B) k * computeAt (detP P G B) k ^ P.γ) (bse (detP P G B) k * c ^ P.γ)
  rw [bse_unit hP hG hs hk (B := B), demand_unit hP hG hs hk (B := B), key _ hD, key _ hc,
    mul_min_of_nonneg _ _ hs.le]

omit [DecidableEq I] in
theorem used_min {c k : ℝ} (hk : 0 < k) :
    min (computeAt (atL P s) (s * (k / G))) (s * (c / G))
      = s * (min (computeAt (detP P G B) k) c / G) := by
  rw [demand_unit hP hG hs hk (B := B), ← mul_min_of_nonneg _ _ hs.le, min_div_div_right hG.le]

omit [DecidableEq I] in
theorem rent_unit {c k : ℝ} (hc : 0 < c) (hk : 0 < k) :
    rentC (atL P s) (s * (c / G)) (s * (k / G)) = s * rentC (detP P G B) c k := by
  show P.γ * outC (atL P s) (s * (c / G)) (s * (k / G))
      - uc P * min (computeAt (atL P s) (s * (k / G))) (s * (c / G))
    = s * (P.γ * outC (detP P G B) c k - uc (detP P G B) * min (computeAt (detP P G B) k) c)
  rw [out_unit hP hG hs hc hk (B := B), used_min hP hG hs hk (B := B), uc_det]
  field_simp

end Units

/-! ## The growing economy, in levels -/

/-- **An economy that grows.** `D` holds its own technology, wear, patience and first
stocks. Skill grows by the factor `Γ` a date and every family by the factor `H`.
Members share the family's claims. `w j` is the weight on a date for the number of
members: `H` if each member counts, one if not. -/
structure Grow (I κ J : Type*) [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] where
  D : VData I κ J
  Γ : ℝ
  H : ℝ
  w : I → ℝ

/-- What the growth has to meet. Hours are fixed. -/
structure GrowOK (E : Grow I κ J) : Prop where
  prod : E.D.prod = fixedL E.D.P
  work : ∀ j C K, E.D.work j C K = 0
  skill : 0 < E.Γ
  heads : 0 < E.H
  weight : ∀ j, 0 < E.w j
  /-- the economy does not shrink -/
  up : 1 ≤ E.Γ * E.H
  /-- patience is below one once growth is taken into account -/
  patient : ∀ j, E.D.P.β j * E.w j * E.Γ ^ (1 - E.D.σ j) < 1

/-- The growth factor of output. -/
def Grow.G (E : Grow I κ J) : ℝ := E.Γ * E.H

/-- Patience in units that take growth out. -/
noncomputable def Grow.B (E : Grow I κ J) (j : I) : ℝ := E.D.P.β j * E.w j * E.Γ ^ (1 - E.D.σ j)

/-- **The core in units that take growth out.** -/
noncomputable def Grow.det (E : Grow I κ J) : VData I κ J :=
  { E.D with
    P := detP E.D.P E.G E.B
    prod := fixedL (detP E.D.P E.G E.B)
    dc := 1 - (1 - E.D.dc) / E.G }

/-- Technology of date `t`: the same function, with `G ^ t` times the first date's
labour in units of skill. -/
noncomputable def Grow.tech (E : Grow I κ J) (t : ℕ) : Mkt := fixedL (atL E.D.P (E.G ^ t))

section Level

variable (E : Grow I κ J) (lam kap pr : IHist S → ℝ) (c : ℝ) (Z : Plan (IHist S))
  (A : I → IHist S → ℝ)

/-- Capital at a node. -/
def KL (n : IHist S) : ℝ := match ipar n with
  | none => E.D.P.K0
  | some m => Z m 0
/-- Capacity at a node. -/
noncomputable def CL (n : IHist S) : ℝ := match ipar n with
  | none => capTot E.D.P
  | some m => Z m 1
/-- Claims of a household that come into a node. -/
def AL (j : I) (n : IHist S) : ℝ := match ipar n with
  | none => E.D.x0 j * E.D.P.K0
  | some m => A j m
/-- Output. -/
noncomputable def YL (n : IHist S) : ℝ := (E.tech n.1).Y (CL E Z n) (KL E Z n)
/-- Compute rent. -/
noncomputable def RL (n : IHist S) : ℝ := (E.tech n.1).rn (CL E Z n) (KL E Z n)
/-- Compute in use. -/
noncomputable def UL (n : IHist S) : ℝ := min ((E.tech n.1).D (KL E Z n)) (CL E Z n)
/-- The first call on the rent. The least capacity grows with the economy. -/
noncomputable def baseL (n : IHist S) : ℝ :=
  E.D.bc * max 0 (c * E.G ^ n.1 - (1 - E.D.dc) * CL E Z n)
/-- The most useful investment: at most the rent, and never beyond next date's demand. -/
noncomputable def topL (n : IHist S) : ℝ :=
  min (RL E Z n) (E.D.bc * max 0 ((E.tech (n.1 + 1)).D (Z n 0) - (1 - E.D.dc) * CL E Z n))
/-- Investment in compute at the voted share `θ`. -/
noncomputable def spL (n : IHist S) (θ : ℝ) : ℝ :=
  baseL E c Z n + θ * (topL E Z n - baseL E c Z n)
/-- Capital income. -/
noncomputable def capIL (n : IHist S) : ℝ :=
  (E.D.P.α - Z n 2 * lam n) * YL E Z n + (RL E Z n - spL E c Z n (Z n 3))
    + (1 - E.D.P.δ) * KL E Z n
/-- Net wages. -/
noncomputable def wgL (n : IHist S) : ℝ :=
  (1 - E.D.P.α - E.D.P.γ - (1 - Z n 2) * lam n) * YL E Z n
/-- The return on a claim. -/
noncomputable def rL (n : IHist S) : ℝ := capIL E lam c Z n / KL E Z n
/-- A household's net wages. -/
noncomputable def yL (j : I) (n : IHist S) : ℝ := E.D.ℓ j * wgL E lam Z n
/-- What a plan of claims leaves to consume, at given returns and incomes. -/
def eatL (r : IHist S → ℝ) (y : I → IHist S → ℝ) (j : I) (b : IHist S → ℝ) (n : IHist S) : ℝ :=
  r n * AL E (fun _ => b) j n + y j n - b n
/-- A plan's value to depth `T`: each member of the family eats an equal part. -/
noncomputable def valL [Fintype S] (r : IHist S → ℝ) (y : I → IHist S → ℝ) (j : I)
    (b : IHist S → ℝ) (T : ℕ) : ℝ :=
  dsum T fun n => (E.D.P.β j * E.w j) ^ n.1 * pr n
    * crraUtility (E.D.σ j) (eatL E r y j b n / E.H ^ n.1)
/-- **The limits**: no claims below zero, and none taken up after a failed repair. -/
def LimL (j : I) (b : IHist S → ℝ) : Prop :=
  ∀ n, 0 ≤ b n ∧ (kap n = 0 → b n ≤ (1 - E.D.P.δ) * AL E (fun _ => b) j n)
/-- A household's part of the claims. -/
noncomputable def xL (n : IHist S) (j : I) : ℝ := AL E A j n / KL E Z n

/-- Household `j` gains when its incomes become `y'`. -/
def GainsL [Fintype S] (j : I) (n : IHist S) (y' : I → IHist S → ℝ) : Prop :=
  ∃ b, LimL E kap j b ∧ (∀ k, ¬ Below (itree S) n k → b k = A j k) ∧
    (∀ k, 0 < eatL E (rL E lam c Z) y' j b k) ∧
    ∃ η > 0, ∃ᶠ T in atTop, valL E pr (rL E lam c Z) (yL E lam Z) j (A j) T + η
      ≤ valL E pr (rL E lam c Z) y' j b T

open Classical in
/-- Incomes when the split at node `n` becomes `τ`. -/
noncomputable def ySplitL (n : IHist S) (τ : ℝ) (j : I) (k : IHist S) : ℝ :=
  yL E lam Z j k + if k = n then
    (τ - Z n 2) * (lam n * YL E Z n) * (E.D.ℓ j - xL E Z A n j) else 0

/-- Income from output and rent at node `k`, if capacity there were `C`. -/
noncomputable def incL (j : I) (k : IHist S) (C : ℝ) : ℝ :=
  xL E Z A k j * ((E.D.P.α - Z k 2 * lam k) * (E.tech k.1).Y C (KL E Z k)
      + (E.tech k.1).rn C (KL E Z k))
    + E.D.ℓ j * ((1 - E.D.P.α - E.D.P.γ - (1 - Z k 2) * lam k) * (E.tech k.1).Y C (KL E Z k))

/-- Capacity carried out when the investment share is `θ`. -/
noncomputable def capThL (n : IHist S) (θ : ℝ) : ℝ :=
  (1 - E.D.dc) * CL E Z n + spL E c Z n θ / E.D.bc

open Classical in
/-- Incomes when the investment share at node `n` becomes `θ`. -/
noncomputable def yInvL (n : IHist S) (θ : ℝ) (j : I) (k : IHist S) : ℝ :=
  yL E lam Z j k
    + ((if k = n then xL E Z A n j * (spL E c Z n (Z n 3) - spL E c Z n θ) else 0)
      + if ipar k = some n then
          incL E lam Z A j k (capThL E c Z n θ) - incL E lam Z A j k (capThL E c Z n (Z n 3)) else 0)

/-- A decisive coalition whose members all gain. -/
def MovesL [Fintype S] (n : IHist S) (y' : I → IHist S → ℝ) : Prop :=
  ∃ F : Finset I, VotingPower.Decisive (E.D.rule.weights (xL E Z A n)) E.D.rule.quota F ∧
    ∀ i ∈ F, GainsL E lam kap pr c Z A i n y'

/-- **An equilibrium of the growing economy, in levels**, with no last date. `Z` is
capital and capacity carried out and the two votes, `A` the claims. Patience, wear
and technology are the economy's own. -/
structure GrowEq [Fintype S] : Prop where
  limits : ∀ j, LimL E kap j (A j)
  pos : ∀ j n, 0 < eatL E (rL E lam c Z) (yL E lam Z) j (A j) n
  best : ∀ j b, LimL E kap j b → (∀ n, 0 < eatL E (rL E lam c Z) (yL E lam Z) j b n) →
    ∀ ε > 0, ∀ᶠ T in atTop, valL E pr (rL E lam c Z) (yL E lam Z) j b T
      ≤ valL E pr (rL E lam c Z) (yL E lam Z) j (A j) T + ε
  clear : ∀ n, Z n 0 = ∑ j, A j n
  build : ∀ n, Z n 1 = capThL E c Z n (Z n 3)
  split_mem : ∀ n, Z n 2 ∈ Set.Icc E.D.tlo E.D.thi
  share_mem : ∀ n, Z n 3 ∈ Set.Icc (0 : ℝ) 1
  split_unbeaten : ∀ n, ∀ τ ∈ Set.Icc E.D.tlo E.D.thi,
    ¬ MovesL E lam kap pr c Z A n (ySplitL E lam Z A n τ)
  invest_unbeaten : ∀ n, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
    ¬ MovesL E lam kap pr c Z A n (yInvL E lam c Z A n θ)
  /-- goods at each node: eaten, new capital, new compute, the levy and running compute -/
  goods : ∀ n, ∑ j, eatL E (rL E lam c Z) (yL E lam Z) j (A j) n
      + (Z n 0 - (1 - E.D.P.δ) * KL E Z n) + spL E c Z n (Z n 3) + lam n * YL E Z n
      + uc E.D.P * UL E Z n = YL E Z n

end Level

/-! ## The growing economy is the core in other units -/

section Same

variable {E : Grow I κ J}

theorem Grow.G_pos (h : GrowOK E) : 0 < E.G := one_pos.trans_le h.up

/-- **The core's conditions survive growth (PROVED).** -/
theorem det_base (h : GrowOK E) {lbar : ℝ} (b : VoteBase E.D lbar) [DecidableEq J] :
    VoteBase E.det lbar := by
  have hG := Grow.G_pos h
  have hd : 0 < (1 - E.D.P.δ) / E.G := div_pos (by linarith [b.δ_lt_one]) hG
  have hd1 : (1 - E.D.P.δ) / E.G < 1 := by
    rw [div_lt_one hG]; linarith [b.δ_pos, show 1 ≤ E.G from h.up]
  have hc : 0 < (1 - E.D.dc) / E.G := div_pos (by linarith [b.dc_lt_one]) hG
  have hc1 : (1 - E.D.dc) / E.G ≤ 1 := by
    rw [div_le_one hG]; linarith [b.dc_nonneg, show 1 ≤ E.G from h.up]
  have hB : ∀ j, 0 < E.B j := fun j => mul_pos (mul_pos (b.reg.β_pos j) (h.weight j))
    (Real.rpow_pos_of_pos h.skill _)
  have hsh : E.D.P.α + E.D.P.γ < 1 := by
    have h1 := b.mreg.shares
    have h2 := b.mreg.ω_pos
    rw [h.prod] at h2
    simp only [fixedL] at h2
    linarith
  have hr : Regular (detP E.D.P E.G E.B) :=
    { b.reg with
      β_pos := hB
      A_pos := div_pos b.reg.A_pos (Real.rpow_pos_of_pos hG _)
      δ_le_one := by show 1 - (1 - E.D.P.δ) / E.G ≤ 1; linarith
      K0_pos := mul_pos hG b.reg.K0_pos
      unitCost_pos := by
        show 0 < uc (detP E.D.P E.G E.B)
        rw [uc_det]; exact div_pos b.reg.unitCost_pos hG
      cap_nonneg := fun j => mul_nonneg hG.le (b.reg.cap_nonneg j)
      cap_pos := by
        show 0 < ∑ j, E.G * E.D.P.cap j
        rw [← mul_sum]; exact mul_pos hG b.reg.cap_pos }
  exact
    { reg := hr
      mreg := fixedL_reg hr hsh
      top := fixedL_top hr hsh
      β_lt_one := h.patient
      σ_gt_one := b.σ_gt_one
      ℓ_nonneg := b.ℓ_nonneg
      ℓ_sum := b.ℓ_sum
      δ_pos := by show 0 < 1 - (1 - E.D.P.δ) / E.G; linarith
      δ_lt_one := by show 1 - (1 - E.D.P.δ) / E.G < 1; linarith
      lbar_nonneg := b.lbar_nonneg
      tlo_nonneg := b.tlo_nonneg
      tlo_le := b.tlo_le
      thi_le_one := b.thi_le_one
      cap_ok := by have := b.cap_ok; rw [h.prod] at this; exact this
      wage_ok := by have := b.wage_ok; rw [h.prod] at this; exact this
      x0_nonneg := b.x0_nonneg
      able := b.able
      x0_sum := b.x0_sum
      work_nonneg := b.work_nonneg
      work_sum := fun C K _ _ => by
        show ∑ j, E.D.work j C K = (1 - E.D.P.α - E.D.P.γ - (1 - E.D.P.α - E.D.P.γ)) * _
        simp [h.work]
      dc_nonneg := by show 0 ≤ 1 - (1 - E.D.dc) / E.G; linarith
      dc_lt_one := by show 1 - (1 - E.D.dc) / E.G < 1; linarith
      bc_pos := b.bc_pos
      quota := b.quota
      weights_cont := b.weights_cont }

/-- **The condition on owners who never work (PROVED).** Growth in skill leaves it as it
is. Growth of families, with `w` the weight on their number, makes it harder. -/
theorem idle_owner_cond (h : GrowOK E) (hδ : E.D.P.δ < 1) (j : I) :
    E.B j * (1 - (1 - (1 - E.D.P.δ) / E.G)) ^ (1 - E.D.σ j)
      = E.D.P.β j * (1 - E.D.P.δ) ^ (1 - E.D.σ j) * (E.w j * E.H ^ (E.D.σ j - 1)) := by
  have hG := Grow.G_pos h
  have h1 : 0 < 1 - E.D.P.δ := by linarith
  have e : (1 - (1 - (1 - E.D.P.δ) / E.G)) = (1 - E.D.P.δ) / (E.Γ * E.H) := by
    unfold Grow.G; ring
  rw [e, Real.div_rpow h1.le (mul_pos h.skill h.heads).le, Real.mul_rpow h.skill.le h.heads.le,
    show E.D.σ j - 1 = -(1 - E.D.σ j) by ring, Real.rpow_neg h.heads.le]
  unfold Grow.B
  have h2 := (Real.rpow_pos_of_pos h.skill (1 - E.D.σ j)).ne'
  have h3 := (Real.rpow_pos_of_pos h.heads (1 - E.D.σ j)).ne'
  field_simp

/-- The core's plan in levels. -/
noncomputable def levZ (E : Grow I κ J) (z : Plan (IHist S)) : Plan (IHist S) := fun n =>
  ![E.G ^ n.1 * z n 0, E.G ^ n.1 * z n 1, z n 2, z n 3]
/-- The core's claims in levels. -/
def levA (E : Grow I κ J) (a : I → IHist S → ℝ) : I → IHist S → ℝ := fun j n => E.G ^ n.1 * a j n

variable (h : GrowOK E) (hreg : Regular E.D.P) {W : VInf S I κ J} (hW : W.toVData = E.det)
  {c : ℝ} {z : Plan (IHist S)} {a : I → IHist S → ℝ}

theorem root_date {n : IHist S} (hn : ipar n = none) : n.1 = 0 := (itree S).rank_root n hn
theorem next_date {n m : IHist S} (hn : ipar n = some m) : n.1 = m.1 + 1 := (itree S).rank_par n m hn

include h

theorem pow_G_pos (t : ℕ) : 0 < E.G ^ t := pow_pos (Grow.G_pos h) t

theorem stock_unit {n m : IHist S} (hn : ipar n = some m) (x : ℝ) :
    E.G ^ m.1 * x = E.G ^ n.1 * (x / E.G) := by
  have := (Grow.G_pos h).ne'
  rw [next_date hn, pow_succ]; field_simp

include hW

theorem KL_eq (n : IHist S) :
    KL E (levZ E z) n = E.G ^ n.1 * (kN (W.full c) plain z n / E.G) := by
  obtain ⟨D', lam, kap, pr⟩ := W
  obtain rfl : D' = _ := hW
  have hG := (Grow.G_pos h).ne'
  show (match ipar n with | none => E.D.P.K0 | some m => levZ E z m 0)
    = E.G ^ n.1 * ((match ipar n with | none => E.G * E.D.P.K0 | some m => plain m (z m 0)) / E.G)
  rcases hn : ipar n with _ | m
  · rw [root_date hn]; simp only [pow_zero, one_mul]; field_simp
  · exact stock_unit h hn _

theorem CL_eq (n : IHist S) :
    CL E (levZ E z) n = E.G ^ n.1 * (cap (W.full c) z n / E.G) := by
  obtain ⟨D', lam, kap, pr⟩ := W
  obtain rfl : D' = _ := hW
  have hG := (Grow.G_pos h).ne'
  show (match ipar n with | none => capTot E.D.P | some m => levZ E z m 1)
    = E.G ^ n.1 * ((match ipar n with
      | none => capTot (detP E.D.P E.G E.B) | some m => z m 1) / E.G)
  rcases hn : ipar n with _ | m
  · rw [root_date hn, capTot_det]; simp only [pow_zero, one_mul]; field_simp
  · exact stock_unit h hn _

theorem AL_eq (j : I) (b : IHist S → ℝ) (n : IHist S) :
    AL E (fun _ n => E.G ^ n.1 * b n) j n = E.G ^ n.1 * (ain (W.house c) j b n / E.G) := by
  obtain ⟨D', lam, kap, pr⟩ := W
  obtain rfl : D' = _ := hW
  have hG := (Grow.G_pos h).ne'
  show (match ipar n with | none => E.D.x0 j * E.D.P.K0 | some m => E.G ^ m.1 * b m)
    = E.G ^ n.1 * ((match ipar n with | none => E.D.x0 j * (E.G * E.D.P.K0) | some m => b m) / E.G)
  rcases hn : ipar n with _ | m
  · rw [root_date hn]; simp only [pow_zero, one_mul]; field_simp
  · exact stock_unit h hn _

variable (hK : ∀ n, 0 < kN (W.full c) plain z n) (hC : ∀ n, 0 < cap (W.full c) z n)
include hreg hK

theorem Y_eq {C : ℝ} (hC : 0 < C) (n : IHist S) :
    (E.tech n.1).Y (E.G ^ n.1 * (C / E.G)) (KL E (levZ E z) n)
      = E.G ^ n.1 * W.prod.Y C (kN (W.full c) plain z n) ∧
    (E.tech n.1).rn (E.G ^ n.1 * (C / E.G)) (KL E (levZ E z) n)
      = E.G ^ n.1 * W.prod.rn C (kN (W.full c) plain z n) := by
  rw [KL_eq h hW]
  have e : W.prod = fixedL (detP E.D.P E.G E.B) := by rw [show W.prod = W.toVData.prod from rfl, hW]; rfl
  rw [e]
  exact ⟨out_unit hreg (Grow.G_pos h) (pow_G_pos h _) hC (hK n),
    rent_unit hreg (Grow.G_pos h) (pow_G_pos h _) hC (hK n)⟩

include hC

theorem YL_eq (n : IHist S) : YL E (levZ E z) n = E.G ^ n.1 * yN (W.full c) plain z n := by
  unfold YL; rw [CL_eq h hW]; exact (Y_eq h hreg hW hK (hC n) n).1

theorem RL_eq (n : IHist S) : RL E (levZ E z) n = E.G ^ n.1 * rnN (W.full c) plain z n := by
  unfold RL; rw [CL_eq h hW]; exact (Y_eq h hreg hW hK (hC n) n).2

omit hC in
theorem UL_eq (n : IHist S) : UL E (levZ E z) n
    = E.G ^ n.1 * (min (W.prod.D (kN (W.full c) plain z n)) (cap (W.full c) z n) / E.G) := by
  unfold UL
  rw [CL_eq h hW, KL_eq h hW]
  have e : W.prod = fixedL (detP E.D.P E.G E.B) := by rw [show W.prod = W.toVData.prod from rfl, hW]; rfl
  rw [e]
  exact used_min hreg (Grow.G_pos h) (pow_G_pos h _) (hK n)

omit hreg hK hC in
theorem baseL_eq (n : IHist S) :
    baseL E c (levZ E z) n = E.G ^ n.1 * baseN (W.full c) z n := by
  have hs := pow_G_pos h n.1
  have hG := (Grow.G_pos h).ne'
  unfold baseL
  rw [CL_eq h hW (c := c)]
  have e : baseN (W.full c) z n
      = E.D.bc * max 0 (c - (1 - (1 - (1 - E.D.dc) / E.G)) * cap (W.full c) z n) := by
    show W.bc * max 0 (c - (1 - W.dc) * _) = _
    rw [show W.bc = W.toVData.bc from rfl, show W.dc = W.toVData.dc from rfl, hW]; rfl
  rw [e, show c * E.G ^ n.1 - (1 - E.D.dc) * (E.G ^ n.1 * (cap (W.full c) z n / E.G))
      = E.G ^ n.1 * (c - (1 - (1 - (1 - E.D.dc) / E.G)) * cap (W.full c) z n) by field_simp; ring]
  nth_rw 1 [show (0 : ℝ) = E.G ^ n.1 * 0 by ring]
  rw [← mul_max_of_nonneg _ _ hs.le]; ring

variable (hz : ∀ n, 0 < z n 0)
include hz

theorem topL_eq (n : IHist S) :
    topL E (levZ E z) n = E.G ^ n.1 * topN (W.full c) plain z n := by
  have hs := pow_G_pos h n.1
  have hG := (Grow.G_pos h).ne'
  have eD : (E.tech (n.1 + 1)).D (levZ E z n 0) = E.G ^ n.1 * W.prod.D (z n 0) := by
    have e : W.prod = fixedL (detP E.D.P E.G E.B) := by
      rw [show W.prod = W.toVData.prod from rfl, hW]; rfl
    rw [e]
    show computeAt (atL E.D.P (E.G ^ (n.1 + 1))) (E.G ^ n.1 * z n 0) = _
    rw [show E.G ^ n.1 * z n 0 = E.G ^ (n.1 + 1) * (z n 0 / E.G) by rw [pow_succ]; field_simp,
      demand_unit hreg (Grow.G_pos h) (pow_G_pos h _) (hz n) (B := E.B), pow_succ]
    show _ = E.G ^ n.1 * computeAt (detP E.D.P E.G E.B) (z n 0)
    field_simp
  unfold topL
  rw [RL_eq h hreg hW hK hC, CL_eq h hW (c := c), eD]
  have e : topN (W.full c) plain z n = min (rnN (W.full c) plain z n)
      (E.D.bc * max 0 (W.prod.D (z n 0) - (1 - (1 - (1 - E.D.dc) / E.G)) * cap (W.full c) z n)) := by
    show min _ (W.bc * max 0 (W.prod.D (z n 0) - (1 - W.dc) * _)) = _
    rw [show W.bc = W.toVData.bc from rfl, show W.dc = W.toVData.dc from rfl, hW]; rfl
  rw [e, mul_min_of_nonneg _ _ hs.le,
    show E.G ^ n.1 * W.prod.D (z n 0) - (1 - E.D.dc) * (E.G ^ n.1 * (cap (W.full c) z n / E.G))
      = E.G ^ n.1 * (W.prod.D (z n 0) - (1 - (1 - (1 - E.D.dc) / E.G)) * cap (W.full c) z n) by
        field_simp; ring]
  congr 1
  nth_rw 1 [show (0 : ℝ) = E.G ^ n.1 * 0 by ring]
  rw [← mul_max_of_nonneg _ _ hs.le]; ring

variable [Nonempty S]

theorem spL_eq (n : IHist S) (θ : ℝ) :
    spL E c (levZ E z) n θ = E.G ^ n.1 * spN (W.full c) plain z n θ := by
  have hi : CompleteLoopVoteTree.Inner (W.full c) n := ⟨ich n (Classical.arbitrary S), ipar_ich n _⟩
  unfold spL spN
  rw [ite_eq_left hi, baseL_eq h hW, topL_eq h hreg hW hK hC hz]; ring

theorem capIL_eq (n : IHist S) :
    capIL E W.lam c (levZ E z) n = E.G ^ n.1 * capI (W.full c) plain z n := by
  have hG := (Grow.G_pos h).ne'
  unfold capIL
  rw [spL_eq h hreg hW hK hC hz, YL_eq h hreg hW hK hC, RL_eq h hreg hW hK hC, KL_eq h hW (c := c)]
  have e1 : (W.full c).prod.α = E.D.P.α := by
    show W.toVData.prod.α = _; rw [hW]; rfl
  have e2 : (W.full c).P.δ = 1 - (1 - E.D.P.δ) / E.G := by
    show W.toVData.P.δ = _; rw [hW]; rfl
  unfold capI iN
  rw [e1, e2]
  show (E.D.P.α - z n 2 * W.lam n) * _ + (_ - E.G ^ n.1 * spN (W.full c) plain z n (z n 3)) + _
    = E.G ^ n.1 * ((E.D.P.α - z n 2 * W.lam n) * _ + _ + _)
  field_simp
  ring

omit hz [Nonempty S] in
theorem wgL_eq (n : IHist S) :
    wgL E W.lam (levZ E z) n = E.G ^ n.1 * wgN (W.full c) plain z n := by
  unfold wgL
  rw [YL_eq h hreg hW hK hC]
  have e1 : (W.full c).prod.ω = 1 - E.D.P.α - E.D.P.γ := by
    show W.toVData.prod.ω = _; rw [hW]; rfl
  unfold wgN
  rw [e1]
  show (_ - (1 - z n 2) * W.lam n) * _ = E.G ^ n.1 * ((_ - (1 - z n 2) * W.lam n) * _)
  ring

theorem rL_eq (n : IHist S) : rL E W.lam c (levZ E z) n = E.G * W.r c z n := by
  have hG := (Grow.G_pos h).ne'
  have hs := (pow_G_pos h n.1).ne'
  have := (hK n).ne'
  unfold rL
  rw [capIL_eq h hreg hW hK hC hz, KL_eq h hW (c := c)]
  show _ = E.G * (capI (W.full c) plain z n / kN (W.full c) plain z n)
  field_simp

omit hz [Nonempty S] in
theorem yL_eq (j : I) (n : IHist S) :
    yL E W.lam (levZ E z) j n = E.G ^ n.1 * W.y c z j n := by
  unfold yL
  rw [wgL_eq h hreg hW hK hC]
  show _ = E.G ^ n.1 * (W.toVData.ℓ j * wgN (W.full c) plain z n)
  rw [hW]
  show _ = E.G ^ n.1 * (E.D.ℓ j * wgN (W.full c) plain z n)
  ring

/-- What a plan leaves to eat, in levels. -/
theorem eatL_eq {y' yl : I → IHist S → ℝ} (hy : ∀ j n, yl j n = E.G ^ n.1 * y' j n) (j : I)
    (b : IHist S → ℝ) (n : IHist S) :
    eatL E (rL E W.lam c (levZ E z)) yl j (fun n => E.G ^ n.1 * b n) n
      = E.G ^ n.1 * cN (W.house c) (W.r c z) y' j b n := by
  have hG := (Grow.G_pos h).ne'
  unfold eatL cN
  rw [rL_eq h hreg hW hK hC hz, AL_eq h hW (c := c), hy]
  field_simp

omit hreg hK hC hz [Nonempty S] in
/-- The limits in levels are the core's. -/
theorem limL_iff (j : I) (b : IHist S → ℝ) :
    LimL E W.kap j (fun n => E.G ^ n.1 * b n) ↔ Limits (W.house c) j b := by
  refine forall_congr' fun n => ?_
  have hs := pow_G_pos h n.1
  have e2 : (W.house c).dep = 1 - (1 - E.D.P.δ) / E.G := by
    show W.toVData.P.δ = _; rw [hW]; rfl
  rw [AL_eq h hW (c := c), e2]
  refine and_congr (mul_nonneg_iff_of_pos_left hs) (imp_congr_right fun _ => ?_)
  rw [show (1 - E.D.P.δ) * (E.G ^ n.1 * (ain (W.house c) j b n / E.G))
    = E.G ^ n.1 * ((1 - (1 - (1 - E.D.P.δ) / E.G)) * ain (W.house c) j b n) by ring]
  exact mul_le_mul_iff_right₀ hs

variable [Fintype S]

/-- **Values in levels are the core's values and a number that no plan changes
(PROVED).** -/
theorem valL_eq (hσ : ∀ j, 1 < E.D.σ j) {y' yl : I → IHist S → ℝ}
    (hy : ∀ j n, yl j n = E.G ^ n.1 * y' j n) (j : I) (b : IHist S → ℝ)
    (hb : ∀ n, 0 < cN (W.house c) (W.r c z) y' j b n) (T : ℕ) :
    valL E W.pr (rL E W.lam c (levZ E z)) yl j (fun n => E.G ^ n.1 * b n) T
      = valN (W.at c z y') 0 j b T
        + dsum T (fun n => (E.D.P.β j * E.w j) ^ n.1 * W.pr n * crraUtility (E.D.σ j) (E.Γ ^ n.1)) := by
  unfold valL valN
  rw [← CompleteLoopTreeGain.dsum_add]
  refine dsum_congr fun n _ => ?_
  rw [eatL_eq h hreg hW hK hC hz hy]
  have hΓ := pow_pos h.skill n.1
  have hH := (pow_pos h.heads n.1).ne'
  have hc := hb n
  show _ = (W.toVData.P.β j) ^ n.1 * W.pr n
      * crraE (W.toVData.σ j) (cN (W.house c) (W.r c z) y' j b n) + _
  rw [crraE_eq hc, hW]
  show _ = (E.B j) ^ n.1 * W.pr n * crraUtility (E.D.σ j) (cN (W.house c) (W.r c z) y' j b n) + _
  rw [show E.G ^ n.1 * cN (W.house c) (W.r c z) y' j b n / E.H ^ n.1
      = E.Γ ^ n.1 * cN (W.house c) (W.r c z) y' j b n by
        unfold Grow.G; rw [mul_pow]; field_simp]
  unfold crraUtility Grow.B
  rw [Real.mul_rpow hΓ.le hc.le, mul_pow (E.D.P.β j * E.w j), ← Real.rpow_natCast (E.Γ ^ _) n.1,
    ← Real.rpow_mul h.skill.le, mul_comm (1 - E.D.σ j), Real.rpow_mul h.skill.le, Real.rpow_natCast]
  have : 1 - E.D.σ j ≠ 0 := by linarith [hσ j]
  field_simp
  ring

/-- Who gains in levels gains in the core. -/
theorem gains_down (hσ : ∀ j, 1 < E.D.σ j) (ha : ∀ j n, 0 < cN (W.house c) (W.r c z) (W.y c z) j (a j) n)
    {y' yl : I → IHist S → ℝ} (hy : ∀ j n, yl j n = E.G ^ n.1 * y' j n) {j : I} {n : IHist S}
    (hg : GainsL E W.lam W.kap W.pr c (levZ E z) (levA E a) j n yl) : W.Gains c z a j n y' := by
  obtain ⟨B, h1, h2, h3, η, hη, h4⟩ := hg
  obtain ⟨b, rfl⟩ : ∃ b : IHist S → ℝ, B = fun n => E.G ^ n.1 * b n :=
    ⟨fun n => B n / E.G ^ n.1, funext fun n => (mul_div_cancel₀ _ (pow_G_pos h n.1).ne').symm⟩
  have hb : ∀ k, 0 < cN (W.house c) (W.r c z) y' j b k := fun k => by
    have := h3 k
    rw [eatL_eq h hreg hW hK hC hz hy] at this
    exact pos_of_mul_pos_right this (pow_G_pos h _).le
  refine ⟨b, (limL_iff h hW j b).1 h1, fun k hk => ?_, hb, η, hη, h4.mono fun T hT => ?_⟩
  · exact mul_left_cancel₀ (pow_G_pos h k.1).ne' (h2 k hk)
  · rw [valL_eq h hreg hW hK hC hz hσ hy j b hb] at hT
    have e := valL_eq h hreg hW hK hC hz hσ (yL_eq h hreg hW hK hC) j (a j) (ha j) T
    have e' : levA E a j = fun n => E.G ^ n.1 * a j n := rfl
    rw [e', e] at hT
    linarith

omit hreg hC hz [Nonempty S] [Fintype S] in
theorem xL_eq (n : IHist S) : xL E (levZ E z) (levA E a) n = xN (W.full c) plain z a n := by
  funext j
  have hG := (Grow.G_pos h).ne'
  have hs := (pow_G_pos h n.1).ne'
  have := (hK n).ne'
  unfold xL
  have e : AL E (levA E a) j n = AL E (fun _ n => E.G ^ n.1 * a j n) j n := rfl
  rw [e, AL_eq h hW (c := c), KL_eq h hW (c := c)]
  show _ = ain (W.house c) j (a j) n / kN (W.full c) plain z n
  field_simp

theorem moves_down (hσ : ∀ j, 1 < E.D.σ j) (ha : ∀ j n, 0 < cN (W.house c) (W.r c z) (W.y c z) j (a j) n)
    {y' yl : I → IHist S → ℝ} (hy : ∀ j n, yl j n = E.G ^ n.1 * y' j n) {n : IHist S}
    (hg : MovesL E W.lam W.kap W.pr c (levZ E z) (levA E a) n yl) : W.Moves c z a n y' := by
  obtain ⟨F, h1, h2⟩ := hg
  refine ⟨F, ?_, fun i hi => gains_down h hreg hW hK hC hz hσ ha hy (h2 i hi)⟩
  rw [xL_eq h hW hK] at h1
  have e : W.rule = E.D.rule := by show W.toVData.rule = _; rw [hW]; rfl
  rw [e]; exact h1

omit [Nonempty S] [Fintype S] hz in
theorem ySplitL_eq (n : IHist S) (τ : ℝ) (j : I) (k : IHist S) :
    ySplitL E W.lam (levZ E z) (levA E a) n τ j k
      = E.G ^ k.1 * ySplit (W.full c) plain z a n τ j k := by
  unfold ySplitL ySplit
  rw [yL_eq h hreg hW hK hC, xL_eq h hW hK]
  have e : (W.full c).ℓ j = E.D.ℓ j := by show W.toVData.ℓ j = _; rw [hW]; rfl
  rw [e]
  by_cases hk : k = n
  · subst hk
    simp only [ite_true]
    rw [YL_eq h hreg hW hK hC]
    show _ + (τ - z k 2) * _ * _ = E.G ^ k.1 * (W.y c z j k + (τ - z k 2) * (W.lam k * _) * _)
    ring
  · simp only [hk, ite_false, add_zero]; rfl

omit [Fintype S] in
theorem capThL_eq (n : IHist S) (θ : ℝ) :
    capThL E c (levZ E z) n θ = E.G ^ n.1 * capTh (W.full c) plain z n θ := by
  have hG := (Grow.G_pos h).ne'
  unfold capThL capTh
  rw [CL_eq h hW (c := c), spL_eq h hreg hW hK hC hz]
  have e1 : (W.full c).dc = 1 - (1 - E.D.dc) / E.G := by show W.toVData.dc = _; rw [hW]; rfl
  have e2 : (W.full c).bc = E.D.bc := by show W.toVData.bc = _; rw [hW]; rfl
  rw [e1, e2]; ring

omit [Fintype S] hz [Nonempty S] hC in
theorem incL_eq (j : I) {n k : IHist S} (hk : ipar k = some n) {C : ℝ} (hC0 : 0 < C) :
    incL E W.lam (levZ E z) (levA E a) j k (E.G ^ n.1 * C)
      = E.G ^ k.1 * incN (W.full c) plain z a j k C := by
  have h1 := Y_eq h hreg hW hK hC0 k
  unfold incL incN
  rw [xL_eq h hW hK, stock_unit h hk, h1.1, h1.2]
  have e : (W.full c).ℓ j = E.D.ℓ j := by show W.toVData.ℓ j = _; rw [hW]; rfl
  have e1 : (W.full c).prod.ω = 1 - E.D.P.α - E.D.P.γ := by
    show W.toVData.prod.ω = _; rw [hW]; rfl
  have e2 : (W.full c).prod.α = E.D.P.α := by show W.toVData.prod.α = _; rw [hW]; rfl
  rw [e, e1, e2]
  show _ * ((_ - z k 2 * W.lam k) * _ + _) + _ * ((_ - (1 - z k 2) * W.lam k) * _)
    = E.G ^ k.1 * (_ * ((_ - z k 2 * W.lam k) * W.prod.Y C _ + W.prod.rn C _)
      + _ * ((_ - (1 - z k 2) * W.lam k) * W.prod.Y C _))
  ring

omit [Fintype S] in
theorem yInvL_eq (n : IHist S) {θ : ℝ} (hθ : 0 < capTh (W.full c) plain z n θ)
    (hz3 : 0 < capTh (W.full c) plain z n (z n 3)) (j : I) (k : IHist S) :
    yInvL E W.lam c (levZ E z) (levA E a) n θ j k
      = E.G ^ k.1 * yInv (W.full c) plain z a n θ j k := by
  unfold yInvL yInv
  rw [yL_eq h hreg hW hK hC, xL_eq h hW hK, mul_add, mul_add]
  congr 1
  congr 1
  · by_cases hk : k = n
    · subst hk
      simp only [ite_true]
      rw [spL_eq h hreg hW hK hC hz, spL_eq h hreg hW hK hC hz]
      show _ * (E.G ^ k.1 * spN (W.full c) plain z k (z k 3) - _)
        = E.G ^ k.1 * (_ * (spN (W.full c) plain z k (z k 3) - _))
      ring
    · simp [hk]
  · by_cases hk : ipar k = some n
    · have hk' : (W.full c).tr.par k = some n := hk
      rw [ite_eq_left hk, ite_eq_left hk', capThL_eq h hreg hW hK hC hz, capThL_eq h hreg hW hK hC hz,
        incL_eq h hreg hW hK j hk hθ]
      rw [show levZ E z n 3 = z n 3 from rfl, incL_eq h hreg hW hK j hk hz3]
      ring
    · have hk' : ¬ (W.full c).tr.par k = some n := hk
      rw [ite_eq_right hk, ite_eq_right hk', mul_zero]

/-- **An equilibrium of the core is one of the growing economy (PROVED).** -/
theorem grow_of_core [DecidableEq J] {lbar : ℝ} (b : VoteBase E.D lbar) (hv : W.VoteEq c z a)
    (hgoods : ∀ n, NodeLinks (W.full c) z a n) :
    GrowEq E W.lam W.kap W.pr c (levZ E z) (levA E a) := by
  have hG := Grow.G_pos h
  have hb : VoteBase W.toVData lbar := hW ▸ det_base h b
  have hY := yL_eq h hreg hW hK hC (c := c) (z := z)
  have hcap : ∀ n θ, θ ∈ Set.Icc (0 : ℝ) 1 → 0 < capTh (W.full c) plain z n θ := fun n θ hθ => by
    have h1 : 0 < (1 - W.dc) * cap (W.full c) z n := mul_pos (by linarith [hb.dc_lt_one]) (hC n)
    have h2 : 0 ≤ baseN (W.full c) z n := mul_nonneg hb.bc_pos.le (le_max_left _ _)
    have h3 : 0 ≤ topN (W.full c) plain z n :=
      le_min (hb.mreg.rn_nonneg (hC n) (hK n)) (mul_nonneg hb.bc_pos.le (le_max_left _ _))
    have h4 : 0 ≤ spN (W.full c) plain z n θ := by
      unfold spN
      split_ifs
      · nlinarith [hθ.1, hθ.2, mul_nonneg hθ.1 h3, mul_nonneg (sub_nonneg.2 hθ.2) h2]
      · exact le_rfl
    exact add_pos_of_pos_of_nonneg h1 (div_nonneg h4 hb.bc_pos.le)
  have eat : ∀ j n, eatL E (rL E W.lam c (levZ E z)) (yL E W.lam (levZ E z)) j (levA E a j) n
      = E.G ^ n.1 * cN (W.house c) (W.r c z) (W.y c z) j (a j) n := fun j n =>
    eatL_eq h hreg hW hK hC hz hY j (a j) n
  have et : W.tlo = E.D.tlo ∧ W.thi = E.D.thi := by
    constructor
    · show W.toVData.tlo = _; rw [hW]; rfl
    · show W.toVData.thi = _; rw [hW]; rfl
  refine
    { limits := fun j => (limL_iff h hW j (a j)).2 (hv.limits j)
      pos := fun j n => by rw [eat]; exact mul_pos (pow_G_pos h _) (hv.pos j n)
      best := fun j B h1 h2 ε hε => ?_
      clear := fun n => by
        show E.G ^ n.1 * z n 0 = ∑ j, E.G ^ n.1 * a j n
        rw [hv.clear n, mul_sum]
      build := fun n => ?_
      split_mem := fun n => by
        have := hv.split_mem n
        rw [et.1, et.2] at this; exact this
      share_mem := hv.share_mem
      split_unbeaten := fun n τ hτ hm => hv.split_unbeaten n τ (by rw [et.1, et.2]; exact hτ)
        (moves_down h hreg hW hK hC hz b.σ_gt_one hv.pos (ySplitL_eq h hreg hW hK hC n τ) hm)
      invest_unbeaten := fun n θ hθ hm => hv.invest_unbeaten n θ hθ
        (moves_down h hreg hW hK hC hz b.σ_gt_one hv.pos
          (yInvL_eq h hreg hW hK hC hz n (hcap n θ hθ) (hcap n _ (hv.share_mem n))) hm)
      goods := fun n => ?_ }
  · obtain ⟨B', rfl⟩ : ∃ b : IHist S → ℝ, B = fun n => E.G ^ n.1 * b n :=
      ⟨fun n => B n / E.G ^ n.1, funext fun n => (mul_div_cancel₀ _ (pow_G_pos h n.1).ne').symm⟩
    have hb' : ∀ k, 0 < cN (W.house c) (W.r c z) (W.y c z) j B' k := fun k => by
      have := h2 k
      rw [eatL_eq h hreg hW hK hC hz hY] at this
      exact pos_of_mul_pos_right this (pow_G_pos h _).le
    filter_upwards [hv.best j B' ((limL_iff h hW j B').1 h1) hb' ε hε] with T hT
    rw [valL_eq h hreg hW hK hC hz b.σ_gt_one hY j B' hb',
      show levA E a j = fun n => E.G ^ n.1 * a j n from rfl,
      valL_eq h hreg hW hK hC hz b.σ_gt_one hY j (a j) (hv.pos j)]
    linarith
  · have hi : CompleteLoopVoteTree.Inner (W.full c) n :=
      ⟨ich n (Classical.arbitrary S), ipar_ich n _⟩
    rw [capThL_eq h hreg hW hK hC hz]
    show E.G ^ n.1 * z n 1 = E.G ^ n.1 * capTh (W.full c) plain z n (z n 3)
    rw [hv.build n]
    unfold capOut
    rw [ite_eq_left hi]; rfl
  · have h1 := (hgoods n).goods
    have e1 : (W.full c).prod.uc = uc E.D.P / E.G := by
      show W.toVData.prod.uc = _; rw [hW]; exact uc_det
    have e2 : (W.full c).P.δ = 1 - (1 - E.D.P.δ) / E.G := by
      show W.toVData.P.δ = _; rw [hW]; rfl
    have e3 : ∀ j, eats (W.full c) z a j n = cN (W.house c) (W.r c z) (W.y c z) j (a j) n := fun j => by
      show cN (W.house c) (W.r c z) (W.y c z) j (a j) n + W.toVData.work j _ _ = _
      rw [hW]
      show _ + E.D.work j _ _ = _
      rw [h.work, add_zero]
    simp only [e3] at h1
    rw [e1, e2] at h1
    simp only [eat]
    rw [← mul_sum, KL_eq h hW (c := c), spL_eq h hreg hW hK hC hz, YL_eq h hreg hW hK hC, UL_eq h hreg hW hK]
    show _ + (E.G ^ n.1 * z n 0 - _) + E.G ^ n.1 * iN (W.full c) plain z n + _ + _ = _
    have h2 := congrArg (fun x => E.G ^ n.1 * x) h1
    have h3 : (W.full c).lam n = W.lam n := rfl
    have h4 : (W.full c).prod = W.prod := rfl
    rw [h3, h4] at h2
    have hG' := hG.ne'
    simp only at h2
    linear_combination h2

end Same

end CoreGrowth
