/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopRationed
import CompleteLoopHouseholds

/-!
# Saving workers on the production path

**Status: PROVED.**

`CompleteLoopHouseholds` built saving workers on the AK core with
constant funding. This file puts them on the production path: output is
the rationed output of `CompleteLoopRationed` (the compute market clears
at every capital level, slack or binding), the return on claims changes
date by date, and the levy share follows the institution's funding,
which a cost surge raises.

Every household `j` has log patience `β_j`, starting claims `x0_j K0`
and labour share `ℓ_j`. Its total wealth is its claims at the date's
return plus its human wealth, the value of its future net wages at the
coming returns. Human wealth depends on the capital path and the
capital path on everyone's saving: the joint fixed point.

## The fixed point in closed form

With full depreciation, capital income is `α Y` and the resources left
to households are `f = (1 - γ - λ_t) Y` (output less the compute bill
and the levy), so capital income is the share `a_t = α/(1-γ-λ_t)` of
`f`. Then the economy splits. Wealth shares move by patience alone:
`θ_{j,t+1} = β_j θ_{j,t}/B_t`. The ratio `v_t` of resources to total
wealth solves `v_t = (1 - B_t) + a_{t+1} B_t v_{t+1}`, whose bounded
solution is `v_t = ∑_j θ_{j,t} q_{j,t}` with
`q_{j,t} = (1-β_j) ∑_k β_j^k ∏_{s<k} a_{t+s+1}`. Only the starting
shares depend on the unknown, through human wealth, and `v_0` solves one
linear equation with exactly one root (`humanWealth_fixed_point`).

## Results

- `humanWealth_fixed_point` (**PROVED**, Gate D for this economy).
- `saving_workers_close` (**PROVED**): capital stays positive; claims
  clear and start at `x0_j K0`; every household's budget holds; each
  consumes `(1 - β_j)` of its total wealth and its wealth grows at
  `β_j R_{t+1}`; human wealth is the value of net wages and is
  nonnegative; every household's plan is optimal among all plans with
  no borrowing, up to `β_j^T/(1-β_j)` at every horizon `T`; goods
  balance with the levy and with compute paid at the market price; and,
  under `PatientLabour` (labour sits with the most patient) and a levy
  share that never falls, no household ever borrows.
- `saving_chain_closes` (**PROVED**): the milestone chain on this path,
  under any disturbances that keep the levy below the wage share:
  events, evidence, recognition, escrow by ownership share, levy
  financing, compute clearing with its rent, saving workers, ownership,
  settlement and the institution in K_I.

**Witness.** `saving_witness`: `witY` with levy rate `1/3200` and no cost
surge, all labour with the household of patience `1/2`. Every property
(`SavingProps`) and the whole chain (`SavingChain`) hold at every date,
the fixed point is `v_0 = 15/17`, and the worker's claims rise from 32
at date 0 to `112/3` at date 1: the worker saves.

**NEGATIVE.** `impatient_worker_borrows_NEGATIVE`: drop `PatientLabour`
(the labour sits with patience `1/8`); the household's optimal plan
holds negative claims at date 2, so the closed form is not a
no-borrowing equilibrium.

**Not built.** Depreciation below one (the split above uses `δ = 1`),
and the mixed case where impatient workers sit at the no-borrowing limit
while others save.

**Limit.** Compute rent goes to nobody. When capacity binds, compute's whole share of output is counted as used up, so the rent leaves the economy. CompleteLoopTreeEconomy pays it to the owners of capital.

**Limit.** Part of the levy goes to nobody. The maintenance action raises four times the administration cost, and one times that cost is used. The whole levy is counted as used up. The rest stays in the institution's budget until a budget cut removes it.

The later tree files close both leaks: `CompleteLoopTreeRange` pays the rent to the owners of capital,
and `CompleteLoopVoteTight` and `CompleteLoopVoteTreeJoin` name every use of the levy.
-/

namespace CompleteLoopSavingWorkers

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure EndogenousLoopGaps
  EndogenousLoopKappa CompleteLoopCore CompleteLoopProduction CompleteLoopWorkers
  CompleteLoopRationed CompleteLoopJoins

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]

/-! ## Optimality of the log plan under a changing return -/

/-- **The log plan is optimal (PROVED).** A log saver with total wealth
`Om` growing at `β R_{t+1}`, consuming `(1-β) Om` and holding claims
`Fs` worth at most its total wealth, does at least as well, up to
`β^T/(1-β)`, as any plan with no borrowing from the same claims and
income. -/
theorem log_plan_optimal {β : ℝ} {R Om y Fs c F : ℕ → ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hR : ∀ t, 0 < R t) (hOm : ∀ t, 0 < Om t)
    (hgrow : ∀ t, Om (t + 1) = β * R (t + 1) * Om t)
    (hbs : ∀ t, (1 - β) * Om t + Fs (t + 1) = R t * Fs t + y t)
    (hcap : ∀ t, R t * Fs t ≤ Om t)
    (T : ℕ) (hF0 : F 0 = Fs 0) (hFn : ∀ t, 0 ≤ F t) (hc : ∀ t, t < T → 0 < c t)
    (hb : ∀ t, t < T → c t + F (t + 1) = R t * F t + y t) :
    util β c T ≤ util β (fun t => (1 - β) * Om t) T + β ^ T / (1 - β) := by
  have h1β : 0 < 1 - β := by linarith
  have hcs : ∀ t, 0 < (1 - β) * Om t := fun t => mul_pos h1β (hOm t)
  set lam : ℕ → ℝ := fun t => β ^ t / ((1 - β) * Om t) with hlam
  have hlam_pos : ∀ t, 0 ≤ lam t := fun t => div_nonneg (pow_pos hβ t).le (hcs t).le
  have hlam_succ : ∀ t, R (t + 1) * lam (t + 1) = lam t := by
    intro t
    simp only [hlam]
    rw [hgrow t, pow_succ]
    have := (hR (t + 1)).ne'
    have := (hOm t).ne'
    have := h1β.ne'
    have := hβ.ne'
    field_simp
  set D : ℕ → ℝ := fun t => F t - Fs t with hD
  have htel : ∀ n, n ≤ T →
      (∑ t ∈ Finset.range n, lam t * (c t - (1 - β) * Om t)) = -(R n * lam n * D n) := by
    intro n
    induction n with
    | zero => intro _; simp [hD, hF0]
    | succ n ih =>
      intro hn
      rw [Finset.sum_range_succ, ih (by omega)]
      have hbn := hb n (by omega)
      have hbs' := hbs n
      have e : c n - (1 - β) * Om n = R n * D n - D (n + 1) := by
        simp only [hD]; linarith
      rw [e]
      have e2 : R (n + 1) * lam (n + 1) * D (n + 1) = lam n * D (n + 1) := by
        rw [hlam_succ n]
      rw [e2]
      ring
  have hgap := htel T le_rfl
  have hlog : ∀ t ∈ Finset.range T, β ^ t * Real.log (c t)
      ≤ β ^ t * Real.log ((1 - β) * Om t) + lam t * (c t - (1 - β) * Om t) := by
    intro t ht
    have hct := hc t (Finset.mem_range.mp ht)
    have hl := Real.log_le_sub_one_of_pos (div_pos hct (hcs t))
    rw [Real.log_div hct.ne' (hcs t).ne'] at hl
    have e : lam t * (c t - (1 - β) * Om t) = β ^ t * (c t / ((1 - β) * Om t) - 1) := by
      simp only [hlam]; rw [div_sub_one (hcs t).ne']; ring
    rw [e]
    nlinarith [pow_pos hβ t]
  have hsum := Finset.sum_le_sum hlog
  rw [Finset.sum_add_distrib, hgap] at hsum
  have htail : -(R T * lam T * D T) ≤ β ^ T / (1 - β) := by
    simp only [hD]
    have hFT := hFn T
    have h1 : -(R T * lam T * (F T - Fs T)) ≤ lam T * (R T * Fs T) := by
      have := mul_nonneg (mul_nonneg (hR T).le (hlam_pos T)) hFT
      nlinarith
    have h2 : lam T * (R T * Fs T) ≤ lam T * Om T :=
      mul_le_mul_of_nonneg_left (hcap T) (hlam_pos T)
    have h3 : lam T * Om T = β ^ T / (1 - β) := by
      simp only [hlam]; field_simp [(hOm T).ne']
    linarith
  unfold util
  linarith

/-! ## The economy -/

section Defs

variable (P : CanonicalPrimitives I κ J) (ℓ : I → ℝ) (lam : ℕ → ℝ)

/-- Capital income as a share of the resources left to households. -/
noncomputable def aS (t : ℕ) : ℝ := P.α / (1 - P.γ - lam t)

/-- The `k`-th term of a household's discount factor on resources. -/
noncomputable def term (j : I) (t k : ℕ) : ℝ :=
  P.β j ^ k * ∏ s ∈ Finset.range k, aS P lam (t + s + 1)

/-- `D_{j,t} = ∑_k β_j^k ∏_{s<k} a_{t+s+1}`. -/
noncomputable def Dg (j : I) (t : ℕ) : ℝ := ∑' k, term P lam j t k

/-- `q_{j,t} = (1 - β_j) D_{j,t}`. -/
noncomputable def q (j : I) (t : ℕ) : ℝ := (1 - P.β j) * Dg P lam j t

/-- Starting claims weighted by `q`. -/
noncomputable def Xq : ℝ := ∑ j, P.x0 j * q P lam j 0

/-- Labour weighted by `q`. -/
noncomputable def Lq : ℝ := ∑ j, ℓ j * q P lam j 0

/-- **The fixed point** `v_0`. -/
noncomputable def v0 : ℝ := Lq P ℓ lam / (1 - aS P lam 0 * (Xq P lam - Lq P ℓ lam))

/-- Starting wealth shares. -/
noncomputable def th0 (j : I) : ℝ :=
  aS P lam 0 * v0 P ℓ lam * P.x0 j + ℓ j * (1 - aS P lam 0 * v0 P ℓ lam)

/-- The normaliser of wealth shares. -/
noncomputable def Mt (t : ℕ) : ℝ := ∑ j, th0 P ℓ lam j * P.β j ^ t

/-- Wealth shares. -/
noncomputable def th (j : I) (t : ℕ) : ℝ := th0 P ℓ lam j * P.β j ^ t / Mt P ℓ lam t

/-- Patience weighted by wealth. -/
noncomputable def Bt (t : ℕ) : ℝ := ∑ j, th P ℓ lam j t * P.β j

/-- The ratio of resources to total wealth. -/
noncomputable def vt (t : ℕ) : ℝ := ∑ j, th P ℓ lam j t * q P lam j t

/-- Resources left to households. -/
noncomputable def fN (t : ℕ) (K : ℝ) : ℝ := (1 - P.γ - lam t) * outR P K

/-- **Capital.** -/
noncomputable def Kw : ℕ → ℝ
  | 0 => P.K0
  | t + 1 => fN P lam t (Kw t) * (1 - (1 - Bt P ℓ lam t) / vt P ℓ lam t)

/-- The gross return on claims. -/
noncomputable def Rw (t : ℕ) : ℝ := P.α * outR P (Kw P ℓ lam t) / Kw P ℓ lam t

/-- Total wealth. -/
noncomputable def Om (t : ℕ) : ℝ := fN P lam t (Kw P ℓ lam t) / vt P ℓ lam t

/-- Human wealth per unit of labour. -/
noncomputable def Hw (t : ℕ) : ℝ := Om P ℓ lam t - P.α * outR P (Kw P ℓ lam t)

/-- Net wages per unit of labour. -/
noncomputable def Ww (t : ℕ) : ℝ := (1 - P.α - P.γ - lam t) * outR P (Kw P ℓ lam t)

/-- Household `j`'s claims entering date `t`. -/
noncomputable def Fj (j : I) (t : ℕ) : ℝ :=
  (th P ℓ lam j t * Om P ℓ lam t - ℓ j * Hw P ℓ lam t) / Rw P ℓ lam t

/-- Household `j`'s consumption. -/
noncomputable def cj (j : I) (t : ℕ) : ℝ := (1 - P.β j) * (th P ℓ lam j t * Om P ℓ lam t)

end Defs

/-- The standing conditions. -/
structure SHyp (P : CanonicalPrimitives I κ J) (ℓ : I → ℝ) (lam : ℕ → ℝ) : Prop where
  reg : Regular P
  δ_one : P.δ = 1
  β_lt_one : ∀ j, P.β j < 1
  ℓ_nonneg : ∀ j, 0 ≤ ℓ j
  ℓ_sum : ∑ j, ℓ j = 1
  lam_nonneg : ∀ t, 0 ≤ lam t
  lam_lt : ∀ t, P.α + P.γ + lam t < 1

section Props

variable {P : CanonicalPrimitives I κ J} {ℓ : I → ℝ} {lam : ℕ → ℝ} (h : SHyp P ℓ lam)
include h

theorem den_pos (t : ℕ) : 0 < 1 - P.γ - lam t := by
  linarith [h.lam_lt t, h.reg.α_pos]

theorem aS_pos (t : ℕ) : 0 < aS P lam t := div_pos h.reg.α_pos (den_pos h t)

theorem aS_lt_one (t : ℕ) : aS P lam t < 1 := by
  rw [aS, div_lt_one (den_pos h t)]; linarith [h.lam_lt t]

theorem alpha_eq (t : ℕ) (K : ℝ) : P.α * outR P K = aS P lam t * fN P lam t K := by
  unfold aS fN
  field_simp [(den_pos h t).ne']

theorem term_nonneg (j : I) (t k : ℕ) : 0 ≤ term P lam j t k :=
  mul_nonneg (pow_pos (h.reg.β_pos j) k).le
    (Finset.prod_nonneg fun s _ => (aS_pos h (t + s + 1)).le)

theorem term_le (j : I) (t k : ℕ) : term P lam j t k ≤ P.β j ^ k := by
  unfold term
  have hp : ∏ s ∈ Finset.range k, aS P lam (t + s + 1) ≤ 1 :=
    Finset.prod_le_one₀ (fun s _ => (aS_pos h _).le) (fun s _ => (aS_lt_one h _).le)
  calc P.β j ^ k * ∏ s ∈ Finset.range k, aS P lam (t + s + 1) ≤ P.β j ^ k * 1 :=
        mul_le_mul_of_nonneg_left hp (pow_pos (h.reg.β_pos j) k).le
    _ = P.β j ^ k := mul_one _

theorem summable_term (j : I) (t : ℕ) : Summable (term P lam j t) :=
  Summable.of_nonneg_of_le (term_nonneg h j t) (term_le h j t)
    (summable_geometric_of_lt_one (h.reg.β_pos j).le (h.β_lt_one j))

omit [Fintype I] [Fintype κ] [Fintype J] h in
theorem term_succ (j : I) (t k : ℕ) :
    term P lam j t (k + 1) = P.β j * aS P lam (t + 1) * term P lam j (t + 1) k := by
  unfold term
  rw [pow_succ, Finset.prod_range_succ']
  have e : ∏ s ∈ Finset.range k, aS P lam (t + (s + 1) + 1)
      = ∏ s ∈ Finset.range k, aS P lam (t + 1 + s + 1) :=
    Finset.prod_congr rfl fun s _ => by congr 1; omega
  rw [e]
  simp only [add_zero]
  ring

/-- **The recursion** `D_{j,t} = 1 + β_j a_{t+1} D_{j,t+1}`. -/
theorem Dg_rec (j : I) (t : ℕ) :
    Dg P lam j t = 1 + P.β j * aS P lam (t + 1) * Dg P lam j (t + 1) := by
  unfold Dg
  rw [(summable_term h j t).tsum_eq_zero_add]
  have h0 : term P lam j t 0 = 1 := by simp [term]
  rw [h0]
  simp_rw [term_succ j t]
  rw [tsum_mul_left]

theorem Dg_nonneg (j : I) (t : ℕ) : 0 ≤ Dg P lam j t := tsum_nonneg (term_nonneg h j t)

theorem Dg_gt_one (j : I) (t : ℕ) : 1 < Dg P lam j t := by
  rw [Dg_rec h j t]
  have hD : 1 ≤ Dg P lam j (t + 1) := by
    rw [Dg_rec h j (t + 1)]
    have := mul_nonneg (mul_nonneg (h.reg.β_pos j).le (aS_pos h (t + 1 + 1)).le)
      (Dg_nonneg h j (t + 1 + 1))
    linarith
  have := mul_pos (h.reg.β_pos j) (aS_pos h (t + 1))
  nlinarith

theorem Dg_le (j : I) (t : ℕ) : Dg P lam j t ≤ (1 - P.β j)⁻¹ := by
  rw [← tsum_geometric_of_lt_one (h.reg.β_pos j).le (h.β_lt_one j)]
  exact (summable_term h j t).tsum_le_tsum (term_le h j t)
    (summable_geometric_of_lt_one (h.reg.β_pos j).le (h.β_lt_one j))

theorem one_sub_beta_pos (j : I) : 0 < 1 - P.β j := by linarith [h.β_lt_one j]

theorem q_gt (j : I) (t : ℕ) : 1 - P.β j < q P lam j t := by
  unfold q
  have := Dg_gt_one h j t
  have := one_sub_beta_pos h j
  nlinarith

theorem q_pos (j : I) (t : ℕ) : 0 < q P lam j t := lt_trans (one_sub_beta_pos h j) (q_gt h j t)

theorem q_le_one (j : I) (t : ℕ) : q P lam j t ≤ 1 := by
  unfold q
  have h1 := one_sub_beta_pos h j
  calc (1 - P.β j) * Dg P lam j t ≤ (1 - P.β j) * (1 - P.β j)⁻¹ :=
        mul_le_mul_of_nonneg_left (Dg_le h j t) h1.le
    _ = 1 := mul_inv_cancel₀ h1.ne'

theorem aq_lt_one (j : I) (t : ℕ) : aS P lam t * q P lam j t < 1 := by
  have := aS_lt_one h t
  have := aS_pos h t
  have := q_le_one h j t
  nlinarith

theorem exists_labour : ∃ j, 0 < ℓ j := by
  have hlt : ∑ _j : I, (0 : ℝ) < ∑ j, ℓ j := by rw [h.ℓ_sum]; simp
  obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_sum_lt hlt
  exact ⟨j, hj⟩

theorem Xq_pos [Nonempty I] : 0 < Xq P lam :=
  Finset.sum_pos (fun j _ => mul_pos (h.reg.x0_pos j) (q_pos h j 0)) Finset.univ_nonempty

theorem Xq_le_one : Xq P lam ≤ 1 := by
  calc Xq P lam ≤ ∑ j, P.x0 j * 1 :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (q_le_one h j 0) (h.reg.x0_pos j).le
    _ = 1 := by simp [h.reg.x0_sum]

theorem Lq_pos : 0 < Lq P ℓ lam := by
  obtain ⟨i, hi⟩ := exists_labour h
  exact Finset.sum_pos' (fun j _ => mul_nonneg (h.ℓ_nonneg j) (q_pos h j 0).le)
    ⟨i, Finset.mem_univ _, mul_pos hi (q_pos h i 0)⟩

theorem fp_den_pos : 0 < 1 - aS P lam 0 * (Xq P lam - Lq P ℓ lam) := by
  have ha := aS_pos h 0
  have ha1 := aS_lt_one h 0
  have hX := Xq_le_one h
  have hL := Lq_pos h
  have : aS P lam 0 * Xq P lam < 1 := by
    rcases le_or_gt (Xq P lam) 0 with hx | hx
    · nlinarith
    · nlinarith
  nlinarith [mul_pos ha hL]

theorem v0_pos : 0 < v0 P ℓ lam := div_pos (Lq_pos h) (fp_den_pos h)

theorem av0_lt_one : aS P lam 0 * v0 P ℓ lam < 1 := by
  unfold v0
  have hd := fp_den_pos h
  rw [mul_div_assoc', div_lt_one hd]
  have ha := aS_pos h 0
  have ha1 := aS_lt_one h 0
  have hX := Xq_le_one h
  have : aS P lam 0 * Xq P lam < 1 := by
    rcases le_or_gt (Xq P lam) 0 with hx | hx
    · nlinarith
    · nlinarith
  nlinarith

theorem th0_pos (j : I) : 0 < th0 P ℓ lam j := by
  unfold th0
  have := mul_pos (mul_pos (aS_pos h 0) (v0_pos h)) (h.reg.x0_pos j)
  have := mul_nonneg (h.ℓ_nonneg j) (show 0 ≤ 1 - aS P lam 0 * v0 P ℓ lam by
    linarith [av0_lt_one h])
  linarith

theorem th0_sum : ∑ j, th0 P ℓ lam j = 1 := by
  unfold th0
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, h.reg.x0_sum, h.ℓ_sum]
  ring

/-- `v_0` is a fixed point. -/
theorem th0_q : ∑ j, th0 P ℓ lam j * q P lam j 0 = v0 P ℓ lam := by
  have e : ∑ j, th0 P ℓ lam j * q P lam j 0
      = aS P lam 0 * v0 P ℓ lam * Xq P lam + (1 - aS P lam 0 * v0 P ℓ lam) * Lq P ℓ lam := by
    unfold th0 Xq Lq
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  have hd := fp_den_pos h
  have hv : v0 P ℓ lam * (1 - aS P lam 0 * (Xq P lam - Lq P ℓ lam)) = Lq P ℓ lam := by
    unfold v0; field_simp
  linarith

theorem Mt_pos [Nonempty I] (t : ℕ) : 0 < Mt P ℓ lam t :=
  Finset.sum_pos (fun j _ => mul_pos (th0_pos h j) (pow_pos (h.reg.β_pos j) t))
    Finset.univ_nonempty

theorem Mt_zero : Mt P ℓ lam 0 = 1 := by
  simp [Mt, th0_sum h]

theorem th_zero (j : I) : th P ℓ lam j 0 = th0 P ℓ lam j := by
  simp [th, Mt_zero h]

variable [Nonempty I]

theorem th_pos (j : I) (t : ℕ) : 0 < th P ℓ lam j t :=
  div_pos (mul_pos (th0_pos h j) (pow_pos (h.reg.β_pos j) t)) (Mt_pos h t)

theorem th_sum (t : ℕ) : ∑ j, th P ℓ lam j t = 1 := by
  unfold th
  rw [← Finset.sum_div]
  exact div_self (Mt_pos h t).ne'

omit [Fintype κ] [Fintype J] h [Nonempty I] in
theorem Bt_eq (t : ℕ) : Bt P ℓ lam t = Mt P ℓ lam (t + 1) / Mt P ℓ lam t := by
  unfold Bt th Mt
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by rw [pow_succ]; ring

theorem Bt_pos (t : ℕ) : 0 < Bt P ℓ lam t :=
  Finset.sum_pos (fun j _ => mul_pos (th_pos h j t) (h.reg.β_pos j)) Finset.univ_nonempty

theorem Bt_lt_one (t : ℕ) : Bt P ℓ lam t < 1 := by
  calc Bt P ℓ lam t < ∑ j, th P ℓ lam j t * 1 :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ =>
          mul_lt_mul_of_pos_left (h.β_lt_one j) (th_pos h j t)
    _ = 1 := by simp [th_sum h t]

/-- Shares move by patience: `θ_{j,t+1} B_t = θ_{j,t} β_j`. -/
theorem th_succ (j : I) (t : ℕ) :
    th P ℓ lam j (t + 1) * Bt P ℓ lam t = th P ℓ lam j t * P.β j := by
  rw [Bt_eq]
  unfold th
  have h1 := (Mt_pos h t).ne'
  have h2 := (Mt_pos h (t + 1)).ne'
  field_simp
  ring

omit [Nonempty I] in
theorem vt_zero : vt P ℓ lam 0 = v0 P ℓ lam := by
  unfold vt
  simp_rw [th_zero h]
  exact th0_q h

/-- **The resource ratio recursion.** -/
theorem vt_rec (t : ℕ) :
    vt P ℓ lam t = (1 - Bt P ℓ lam t) + aS P lam (t + 1) * Bt P ℓ lam t * vt P ℓ lam (t + 1) := by
  have e : ∀ j, th P ℓ lam j t * q P lam j t
      = th P ℓ lam j t * (1 - P.β j)
        + aS P lam (t + 1) * (th P ℓ lam j (t + 1) * Bt P ℓ lam t) * q P lam j (t + 1) := by
    intro j
    rw [th_succ h j t]
    unfold q
    rw [Dg_rec h j t]
    ring
  unfold vt
  rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib]
  have h1 : ∑ j, th P ℓ lam j t * (1 - P.β j) = 1 - Bt P ℓ lam t := by
    unfold Bt
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, th_sum h t]
  rw [h1, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

theorem vt_gt (t : ℕ) : 1 - Bt P ℓ lam t < vt P ℓ lam t := by
  have e : 1 - Bt P ℓ lam t = ∑ j, th P ℓ lam j t * (1 - P.β j) := by
    unfold Bt
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, th_sum h t]
  rw [e]
  exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ =>
    mul_lt_mul_of_pos_left (q_gt h j t) (th_pos h j t)

theorem vt_pos (t : ℕ) : 0 < vt P ℓ lam t := by
  linarith [vt_gt h t, Bt_lt_one h t]

theorem avt_le_one (t : ℕ) : aS P lam t * vt P ℓ lam t ≤ 1 := by
  unfold vt
  rw [Finset.mul_sum]
  calc ∑ j, aS P lam t * (th P ℓ lam j t * q P lam j t) ≤ ∑ j, th P ℓ lam j t * 1 :=
        Finset.sum_le_sum fun j _ => by
          have := mul_le_mul_of_nonneg_left (aq_lt_one h j t).le (th_pos h j t).le
          linarith
    _ = 1 := by simp [th_sum h t]

omit [Nonempty I] in
theorem fN_pos (t : ℕ) {K : ℝ} (hK : 0 < K) : 0 < fN P lam t K :=
  mul_pos (den_pos h t) (outR_pos h.reg hK)

theorem saveRate_pos (t : ℕ) : 0 < 1 - (1 - Bt P ℓ lam t) / vt P ℓ lam t := by
  have hv := vt_pos h t
  rw [sub_pos, div_lt_one hv]
  exact vt_gt h t

theorem Kw_pos (t : ℕ) : 0 < Kw P ℓ lam t := by
  induction t with
  | zero => exact h.reg.K0_pos
  | succ t ih => exact mul_pos (fN_pos h t ih) (saveRate_pos h t)

theorem Rw_pos (t : ℕ) : 0 < Rw P ℓ lam t :=
  div_pos (mul_pos h.reg.α_pos (outR_pos h.reg (Kw_pos h t))) (Kw_pos h t)

theorem Om_pos (t : ℕ) : 0 < Om P ℓ lam t := div_pos (fN_pos h t (Kw_pos h t)) (vt_pos h t)

theorem fN_eq (t : ℕ) : fN P lam t (Kw P ℓ lam t) = vt P ℓ lam t * Om P ℓ lam t := by
  unfold Om; field_simp [(vt_pos h t).ne']

omit h [Nonempty I] in
/-- Capital is resources less consumption: `K_{t+1} = f_t - (1 - B_t) Ω_t`. -/
theorem Kw_succ (t : ℕ) :
    Kw P ℓ lam (t + 1) = fN P lam t (Kw P ℓ lam t) - (1 - Bt P ℓ lam t) * Om P ℓ lam t := by
  show fN P lam t (Kw P ℓ lam t) * (1 - (1 - Bt P ℓ lam t) / vt P ℓ lam t) = _
  unfold Om
  ring

theorem RK (t : ℕ) : Rw P ℓ lam t * Kw P ℓ lam t = P.α * outR P (Kw P ℓ lam t) := by
  unfold Rw; field_simp [(Kw_pos h t).ne']

/-- **Total wealth grows at the return times patience.** -/
theorem Om_succ (t : ℕ) :
    Om P ℓ lam (t + 1) = Rw P ℓ lam (t + 1) * Bt P ℓ lam t * Om P ℓ lam t := by
  have hK : Kw P ℓ lam (t + 1)
      = fN P lam t (Kw P ℓ lam t) * (aS P lam (t + 1) * Bt P ℓ lam t * vt P ℓ lam (t + 1))
        / vt P ℓ lam t := by
    show fN P lam t (Kw P ℓ lam t) * (1 - (1 - Bt P ℓ lam t) / vt P ℓ lam t) = _
    have hv := (vt_pos h t).ne'
    rw [one_sub_div hv, show vt P ℓ lam t - (1 - Bt P ℓ lam t)
      = aS P lam (t + 1) * Bt P ℓ lam t * vt P ℓ lam (t + 1) by linarith [vt_rec h t]]
    ring
  have hKp := Kw_pos h (t + 1)
  have hf := fN_pos h t (Kw_pos h t)
  have hf' := fN_pos h (t + 1) (Kw_pos h (t + 1))
  have hv := vt_pos h t
  have hv' := vt_pos h (t + 1)
  have ha := aS_pos h (t + 1)
  have hB := Bt_pos h t
  unfold Om Rw
  rw [alpha_eq h (t + 1), hK]
  field_simp

/-- **Each household's wealth grows at `β_j R_{t+1}`.** -/
theorem Omj_succ (j : I) (t : ℕ) :
    th P ℓ lam j (t + 1) * Om P ℓ lam (t + 1)
      = P.β j * Rw P ℓ lam (t + 1) * (th P ℓ lam j t * Om P ℓ lam t) := by
  rw [Om_succ h]
  calc th P ℓ lam j (t + 1) * (Rw P ℓ lam (t + 1) * Bt P ℓ lam t * Om P ℓ lam t)
      = Rw P ℓ lam (t + 1) * (th P ℓ lam j (t + 1) * Bt P ℓ lam t) * Om P ℓ lam t := by ring
    _ = _ := by rw [th_succ h]; ring

/-- **Human wealth is the value of net wages.** -/
theorem Hw_succ (t : ℕ) :
    Hw P ℓ lam (t + 1) = Rw P ℓ lam (t + 1) * (Hw P ℓ lam t - Ww P ℓ lam t) := by
  unfold Hw
  rw [Om_succ h, ← RK h (t + 1), Kw_succ]
  unfold Ww fN
  ring

theorem Hw_eq (t : ℕ) :
    Hw P ℓ lam t = Om P ℓ lam t * (1 - aS P lam t * vt P ℓ lam t) := by
  unfold Hw
  rw [alpha_eq h t, fN_eq h]
  ring

theorem Hw_nonneg (t : ℕ) : 0 ≤ Hw P ℓ lam t := by
  rw [Hw_eq h]
  exact mul_nonneg (Om_pos h t).le (by linarith [avt_le_one h t])

theorem Fj_eq (j : I) (t : ℕ) :
    Fj P ℓ lam j t
      = Om P ℓ lam t * (th P ℓ lam j t - ℓ j * (1 - aS P lam t * vt P ℓ lam t)) / Rw P ℓ lam t := by
  unfold Fj
  rw [Hw_eq h]
  ring

theorem RFj (j : I) (t : ℕ) :
    Rw P ℓ lam t * Fj P ℓ lam j t = th P ℓ lam j t * Om P ℓ lam t - ℓ j * Hw P ℓ lam t := by
  unfold Fj; field_simp [(Rw_pos h t).ne']

theorem Fj_succ (j : I) (t : ℕ) :
    Fj P ℓ lam j (t + 1)
      = P.β j * (th P ℓ lam j t * Om P ℓ lam t) - ℓ j * (Hw P ℓ lam t - Ww P ℓ lam t) := by
  unfold Fj
  rw [Omj_succ h, Hw_succ h]
  field_simp [(Rw_pos h (t + 1)).ne']

/-- **The budget.** -/
theorem budget (j : I) (t : ℕ) :
    cj P ℓ lam j t + Fj P ℓ lam j (t + 1)
      = Rw P ℓ lam t * Fj P ℓ lam j t + ℓ j * Ww P ℓ lam t := by
  rw [Fj_succ h, RFj h]
  unfold cj
  ring

/-- **Claims clear.** -/
theorem claims_clear (t : ℕ) : ∑ j, Fj P ℓ lam j t = Kw P ℓ lam t := by
  unfold Fj
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, th_sum h,
    h.ℓ_sum]
  unfold Hw
  rw [div_eq_iff (Rw_pos h t).ne', mul_comm (Kw P ℓ lam t), RK h]
  ring

/-- **Claims start at `x0_j K0`.** -/
theorem Fj_zero (j : I) : Fj P ℓ lam j 0 = P.x0 j * P.K0 := by
  rw [Fj_eq h, th_zero h, vt_zero h]
  have e : th0 P ℓ lam j - ℓ j * (1 - aS P lam 0 * v0 P ℓ lam)
      = aS P lam 0 * v0 P ℓ lam * P.x0 j := by unfold th0; ring
  rw [e]
  have hR := RK h 0
  have hf := fN_eq h 0
  rw [vt_zero h] at hf
  have hα := alpha_eq h 0 (Kw P ℓ lam 0)
  have hK : Kw P ℓ lam 0 = P.K0 := rfl
  rw [hK] at hR hf hα
  have hRp := Rw_pos h 0
  rw [div_eq_iff hRp.ne']
  have : Rw P ℓ lam 0 * P.K0 = aS P lam 0 * (v0 P ℓ lam * Om P ℓ lam 0) := by
    rw [hR, hα, hf]
  have h2 : P.x0 j * P.K0 * Rw P ℓ lam 0
      = P.x0 j * (aS P lam 0 * (v0 P ℓ lam * Om P ℓ lam 0)) := by
    rw [← this]; ring
  rw [h2]; ring

theorem cj_pos (j : I) (t : ℕ) : 0 < cj P ℓ lam j t :=
  mul_pos (one_sub_beta_pos h j) (mul_pos (th_pos h j t) (Om_pos h t))

/-- Consumption adds up to `(1 - B_t) Ω_t`. -/
theorem sum_cj (t : ℕ) : ∑ j, cj P ℓ lam j t = (1 - Bt P ℓ lam t) * Om P ℓ lam t := by
  have e : ∀ j, cj P ℓ lam j t
      = th P ℓ lam j t * Om P ℓ lam t - th P ℓ lam j t * P.β j * Om P ℓ lam t := fun j => by
    unfold cj; ring
  rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, th_sum h t]
  unfold Bt
  ring

/-- **Household optimality.** -/
theorem household_optimal (j : I) (T : ℕ) {c F : ℕ → ℝ}
    (hF0 : F 0 = P.x0 j * P.K0) (hFn : ∀ t, 0 ≤ F t) (hc : ∀ t, t < T → 0 < c t)
    (hb : ∀ t, t < T → c t + F (t + 1) = Rw P ℓ lam t * F t + ℓ j * Ww P ℓ lam t) :
    util (P.β j) c T ≤ util (P.β j) (cj P ℓ lam j) T + P.β j ^ T / (1 - P.β j) := by
  have := log_plan_optimal (R := Rw P ℓ lam) (Om := fun t => th P ℓ lam j t * Om P ℓ lam t)
    (y := fun t => ℓ j * Ww P ℓ lam t) (Fs := Fj P ℓ lam j) (h.reg.β_pos j) (h.β_lt_one j)
    (Rw_pos h) (fun t => mul_pos (th_pos h j t) (Om_pos h t)) (fun t => Omj_succ h j t)
    (fun t => budget h j t)
    (fun t => by rw [RFj h]; linarith [mul_nonneg (h.ℓ_nonneg j) (Hw_nonneg h t)])
    T (by rw [hF0, Fj_zero h]) hFn hc hb
  exact this

omit [Nonempty I] in
/-- **Gate D: `v_0` is the unique fixed point.** -/
theorem humanWealth_fixed_point (v : ℝ) :
    v = ∑ j, (aS P lam 0 * v * P.x0 j + ℓ j * (1 - aS P lam 0 * v)) * q P lam j 0
      ↔ v = v0 P ℓ lam := by
  have e : ∑ j, (aS P lam 0 * v * P.x0 j + ℓ j * (1 - aS P lam 0 * v)) * q P lam j 0
      = Lq P ℓ lam + aS P lam 0 * v * (Xq P lam - Lq P ℓ lam) := by
    unfold Xq Lq
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  have hd := fp_den_pos h
  unfold v0
  constructor
  · intro hv
    rw [eq_div_iff hd.ne']
    linarith
  · intro hv
    rw [hv]
    field_simp
    ring

end Props

/-! ## No borrowing -/

section NoBorrow

variable {P : CanonicalPrimitives I κ J} {ℓ : I → ℝ} {lam : ℕ → ℝ} (h : SHyp P ℓ lam)
include h

theorem aS_mono (hm : Monotone lam) {s t : ℕ} (hst : s ≤ t) : aS P lam s ≤ aS P lam t := by
  unfold aS
  exact div_le_div_of_nonneg_left h.reg.α_pos.le (den_pos h t) (by linarith [hm hst])

/-- With a levy share that never falls, `a_t q_{j,t}` never falls. -/
theorem aq_mono (hm : Monotone lam) (j : I) (t : ℕ) :
    aS P lam 0 * q P lam j 0 ≤ aS P lam t * q P lam j t := by
  unfold q Dg
  have h1 := one_sub_beta_pos h j
  have key : aS P lam 0 * ∑' k, term P lam j 0 k ≤ aS P lam t * ∑' k, term P lam j t k := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine ((summable_term h j 0).mul_left _).tsum_le_tsum (fun k => ?_)
      ((summable_term h j t).mul_left _)
    unfold term
    have hp : ∏ s ∈ Finset.range k, aS P lam (0 + s + 1)
        ≤ ∏ s ∈ Finset.range k, aS P lam (t + s + 1) :=
      Finset.prod_le_prod₀ (fun s _ => (aS_pos h _).le)
        (fun s _ => aS_mono h hm (by omega))
    have hb := (pow_pos (h.reg.β_pos j) k).le
    have h0 := aS_mono h hm (Nat.zero_le t)
    have hpn : 0 ≤ ∏ s ∈ Finset.range k, aS P lam (0 + s + 1) :=
      Finset.prod_nonneg fun s _ => (aS_pos h _).le
    have := mul_le_mul h0 (mul_le_mul_of_nonneg_left hp hb) (mul_nonneg hb hpn)
      (aS_pos h t).le
    linarith
  nlinarith

variable [Nonempty I]

/-- **No borrowing when labour sits with the most patient (PROVED).** -/
theorem no_borrowing (hPL : CompleteLoopHouseholds.PatientLabour P ℓ) (hm : Monotone lam)
    (j : I) (t : ℕ) : 0 ≤ Fj P ℓ lam j t := by
  rw [Fj_eq h]
  refine div_nonneg (mul_nonneg (Om_pos h t).le ?_) (Rw_pos h t).le
  rcases (h.ℓ_nonneg j).eq_or_lt with h0 | hpos
  · rw [← h0]; simp only [zero_mul, sub_zero]; exact (th_pos h j t).le
  · -- 1 - a_t v_t = ∑ θ_{k,t} e_{k,t}
    have hMt := Mt_pos h t
    have he : ∀ k, 0 ≤ 1 - aS P lam t * q P lam k t := fun k => by linarith [aq_lt_one h k t]
    have hid : 1 - aS P lam t * vt P ℓ lam t
        = (∑ k, th0 P ℓ lam k * P.β k ^ t * (1 - aS P lam t * q P lam k t)) / Mt P ℓ lam t := by
      unfold vt
      rw [eq_div_iff hMt.ne', Finset.mul_sum, sub_mul, one_mul]
      conv_lhs => rw [show Mt P ℓ lam t = ∑ k, th0 P ℓ lam k * P.β k ^ t from rfl]
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold th
      field_simp
      unfold Mt
      ring
    have hid0 : 1 - aS P lam 0 * v0 P ℓ lam
        = ∑ k, th0 P ℓ lam k * (1 - aS P lam 0 * q P lam k 0) := by
      rw [← th0_q h, Finset.mul_sum]
      conv_lhs => rw [← th0_sum h, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hbound : ∑ k, th0 P ℓ lam k * P.β k ^ t * (1 - aS P lam t * q P lam k t)
        ≤ P.β j ^ t * (1 - aS P lam 0 * v0 P ℓ lam) := by
      rw [hid0, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have hpow : P.β k ^ t ≤ P.β j ^ t :=
        pow_le_pow_left₀ (h.reg.β_pos k).le (hPL j hpos k) t
      have hek : 1 - aS P lam t * q P lam k t ≤ 1 - aS P lam 0 * q P lam k 0 := by
        linarith [aq_mono h hm k t]
      have hth := th0_pos h k
      have hbk := (pow_pos (h.reg.β_pos k) t).le
      have := mul_le_mul hpow hek (he k) (pow_pos (h.reg.β_pos j) t).le
      nlinarith [mul_le_mul_of_nonneg_left this hth.le]
    have hth0 : ℓ j * (1 - aS P lam 0 * v0 P ℓ lam) ≤ th0 P ℓ lam j := by
      unfold th0
      have := mul_pos (mul_pos (aS_pos h 0) (v0_pos h)) (h.reg.x0_pos j)
      linarith
    rw [sub_nonneg, hid, mul_div_assoc', th, div_le_div_iff_of_pos_right hMt]
    have hℓ := h.ℓ_nonneg j
    have hbj := (pow_pos (h.reg.β_pos j) t).le
    nlinarith [mul_le_mul_of_nonneg_left hbound hℓ, mul_le_mul_of_nonneg_right hth0 hbj]

end NoBorrow

/-! ## The headline -/

variable [Nonempty I] [DecidableEq J]

/-- Everything the economy with saving workers delivers. -/
def SavingProps (P : CanonicalPrimitives I κ J) (ℓ : I → ℝ) (lam : ℕ → ℝ) : Prop :=
    Kw P ℓ lam 0 = P.K0 ∧ (∀ j, Fj P ℓ lam j 0 = P.x0 j * P.K0) ∧
    ∀ t,
      0 < Kw P ℓ lam t ∧
      ∑ j, Fj P ℓ lam j t = Kw P ℓ lam t ∧
      (∀ j, cj P ℓ lam j t + Fj P ℓ lam j (t + 1)
        = Rw P ℓ lam t * Fj P ℓ lam j t + ℓ j * Ww P ℓ lam t) ∧
      (∀ j, cj P ℓ lam j t = (1 - P.β j) * (th P ℓ lam j t * Om P ℓ lam t)) ∧
      (∀ j, th P ℓ lam j (t + 1) * Om P ℓ lam (t + 1)
        = P.β j * Rw P ℓ lam (t + 1) * (th P ℓ lam j t * Om P ℓ lam t)) ∧
      (Hw P ℓ lam t = Ww P ℓ lam t + Hw P ℓ lam (t + 1) / Rw P ℓ lam (t + 1) ∧
        0 ≤ Hw P ℓ lam t) ∧
      (∀ j T (c F : ℕ → ℝ), F 0 = P.x0 j * P.K0 → (∀ s, 0 ≤ F s) → (∀ s, s < T → 0 < c s) →
        (∀ s, s < T → c s + F (s + 1) = Rw P ℓ lam s * F s + ℓ j * Ww P ℓ lam s) →
        util (P.β j) c T ≤ util (P.β j) (cj P ℓ lam j) T + P.β j ^ T / (1 - P.β j)) ∧
      ((∑ j, cj P ℓ lam j t) + Kw P ℓ lam (t + 1) + lam t * outR P (Kw P ℓ lam t)
          + (clearPC P (Kw P ℓ lam t)).1 * (clearPC P (Kw P ℓ lam t)).2
        = outR P (Kw P ℓ lam t)) ∧
      (CompleteLoopHouseholds.PatientLabour P ℓ → Monotone lam → ∀ j, 0 ≤ Fj P ℓ lam j t)

/-- **Saving workers and owners close the loop on the production path (PROVED).** -/
theorem saving_workers_close {P : CanonicalPrimitives I κ J} {ℓ : I → ℝ} {lam : ℕ → ℝ}
    (h : SHyp P ℓ lam) : SavingProps P ℓ lam := by
  unfold SavingProps
  have hαγ : P.α + P.γ < 1 := by linarith [h.lam_lt 0, h.lam_nonneg 0]
  refine ⟨rfl, fun j => Fj_zero h j, fun t => ⟨Kw_pos h t, claims_clear h t,
    fun j => budget h j t, fun j => rfl, fun j => Omj_succ h j t, ⟨?_, Hw_nonneg h t⟩,
    fun j T c F hF0 hFn hc hb => household_optimal h j T hF0 hFn hc hb, ?_,
    fun hPL hm j => no_borrowing h hPL hm j t⟩⟩
  · rw [Hw_succ h]
    field_simp [(Rw_pos h (t + 1)).ne']
    ring
  · rw [compute_share h.reg hαγ (Kw_pos h t), sum_cj h, Kw_succ]
    unfold fN
    ring

/-! ## The chain -/

/-- The levy share drawn by the institution's funding. -/
noncomputable def lamI (u : ℝ) (x0 : InstitutionalState) (d : ℕ → Disturbance) (t : ℕ) : ℝ :=
  u * ((maintenanceAction (instPath x0 d t)).funding : ℝ)

omit [Fintype I] [Fintype κ] [Fintype J] [Nonempty I] [DecidableEq J] in
/-- Administrative cost never falls along the institution's path. -/
theorem adminCost_step (x0 : InstitutionalState) (d : ℕ → Disturbance) (t : ℕ) :
    adminCost (instPath x0 d t) ≤ adminCost (instPath x0 d (t + 1)) := by
  show adminCost (instPath x0 d t)
    ≤ adminCost (successorState (instPath x0 d t) (maintenanceAction (instPath x0 d t)) (d t))
  cases d t <;>
    simp only [successorState, applyGovernanceAction, disturbedState, adminCost] <;> omega

omit [Fintype I] [Fintype κ] [Fintype J] [Nonempty I] [DecidableEq J] in
/-- With a nonnegative levy rate, the levy share never falls. -/
theorem lamI_mono {u : ℝ} (hu : 0 ≤ u) (x0 : InstitutionalState) (d : ℕ → Disturbance) :
    Monotone (lamI u x0 d) := by
  refine monotone_nat_of_le_succ fun t => ?_
  unfold lamI
  refine mul_le_mul_of_nonneg_left ?_ hu
  show ((4 * adminCost (instPath x0 d t) : ℕ) : ℝ) ≤ ((4 * adminCost (instPath x0 d (t + 1)) : ℕ) : ℝ)
  exact_mod_cast Nat.mul_le_mul_left 4 (adminCost_step x0 d t)

/-- The milestone chain with saving workers, at date `t`. -/
def SavingChain (P : CanonicalPrimitives I κ J) (ℓ : I → ℝ) (u : ℝ) (x0 : InstitutionalState)
    (d : ℕ → Disturbance) (t : ℕ) : Prop :=
      -- Events, Evidence, Recognition
      instPath x0 d (t + 1) = successorState (instPath x0 d t)
        (maintenanceAction (instPath x0 d t)) (d t) ∧
      KEvidence (instPath x0 d t) ∧
      ((instPath x0 d t).spec = x0.spec ∧
        InteroperableUnder (instPath x0 d t).standard (instPath x0 d t).spec
          (instPath x0 d t).financingSpec) ∧
      -- Contracts: the levy escrowed by ownership share
      (∑ j, Fj P ℓ (lamI u x0 d) j t / Kw P ℓ (lamI u x0 d) t
          * (lamI u x0 d t * outR P (Kw P ℓ (lamI u x0 d) t))
        = lamI u x0 d t * outR P (Kw P ℓ (lamI u x0 d) t)) ∧
      -- Financing: the levy is the share `u` of output times the funding
      (lamI u x0 d t * outR P (Kw P ℓ (lamI u x0 d) t)
        = u * outR P (Kw P ℓ (lamI u x0 d) t)
          * ((4 * adminCost (instPath x0 d t) : ℕ) : ℝ)) ∧
      -- Production: compute clears at the market price and is paid its share;
      -- the rent is positive exactly when capacity binds
      (ClearsAt P (Kw P ℓ (lamI u x0 d) t) (clearPC P (Kw P ℓ (lamI u x0 d) t)).1
          (clearPC P (Kw P ℓ (lamI u x0 d) t)).2 ∧
        (clearPC P (Kw P ℓ (lamI u x0 d) t)).1 * (clearPC P (Kw P ℓ (lamI u x0 d) t)).2
          = P.γ * outR P (Kw P ℓ (lamI u x0 d) t) ∧
        0 ≤ rent P (Kw P ℓ (lamI u x0 d) t) ∧
        (0 < rent P (Kw P ℓ (lamI u x0 d) t) ↔ ¬ computeAt P (Kw P ℓ (lamI u x0 d) t) ≤ capTot P)) ∧
      -- Household income: positive net wages; Saving: every budget and the optimal plan
      0 < Ww P ℓ (lamI u x0 d) t ∧
      (∀ j, cj P ℓ (lamI u x0 d) j t + Fj P ℓ (lamI u x0 d) j (t + 1)
        = Rw P ℓ (lamI u x0 d) t * Fj P ℓ (lamI u x0 d) j t + ℓ j * Ww P ℓ (lamI u x0 d) t) ∧
      (∀ j T (c F : ℕ → ℝ), F 0 = P.x0 j * P.K0 → (∀ s, 0 ≤ F s) → (∀ s, s < T → 0 < c s) →
        (∀ s, s < T → c s + F (s + 1)
          = Rw P ℓ (lamI u x0 d) s * F s + ℓ j * Ww P ℓ (lamI u x0 d) s) →
        util (P.β j) c T ≤ util (P.β j) (cj P ℓ (lamI u x0 d) j) T + P.β j ^ T / (1 - P.β j)) ∧
      -- Ownership and Governance: claims clear, never negative
      (∑ j, Fj P ℓ (lamI u x0 d) j t = Kw P ℓ (lamI u x0 d) t ∧
        ∀ j, 0 ≤ Fj P ℓ (lamI u x0 d) j t) ∧
      -- the institution
      (InstitutionalViability (instPath x0 d t) ∧
        instPath x0 d t ∈ OWRV.RecursiveViability.Kern institutionalSys) ∧
      -- Settlement: goods balance
      ((∑ j, cj P ℓ (lamI u x0 d) j t) + Kw P ℓ (lamI u x0 d) (t + 1)
          + lamI u x0 d t * outR P (Kw P ℓ (lamI u x0 d) t)
          + (clearPC P (Kw P ℓ (lamI u x0 d) t)).1 * (clearPC P (Kw P ℓ (lamI u x0 d) t)).2
        = outR P (Kw P ℓ (lamI u x0 d) t))

/-- **The milestone chain with saving workers (PROVED).** -/
theorem saving_chain_closes {P : CanonicalPrimitives I κ J} {ℓ : I → ℝ} {u : ℝ}
    {x0 : InstitutionalState} {d : ℕ → Disturbance} (h : SHyp P ℓ (lamI u x0 d))
    (hu : 0 ≤ u) (hx0 : InstitutionalViability x0)
    (hPL : CompleteLoopHouseholds.PatientLabour P ℓ) :
    ∀ t, SavingChain P ℓ u x0 d t := by
  intro t
  unfold SavingChain
  have hS := saving_workers_close h
  unfold SavingProps at hS
  obtain ⟨-, -, hall⟩ := hS
  obtain ⟨hK, hclear, hbud, -, -, -, hopt, hgoods, hnb⟩ := hall t
  have hαγ : P.α + P.γ < 1 := by linarith [h.lam_lt 0, h.lam_nonneg 0]
  obtain ⟨hc, -, -, hnn, hrent⟩ := clearing_at h.reg hK
  have hviab := instPath_viable x0 hx0 d t
  refine ⟨rfl, hviab.1, ⟨CompleteLoopChain.spec_instPath x0 d t, hviab.2.1.2.2.2.2.1⟩, ?_, ?_,
    ⟨hc, compute_share h.reg hαγ hK, hnn, hrent⟩, ?_, hbud, hopt, ⟨hclear, hnb hPL (lamI_mono hu x0 d)⟩,
    ⟨hviab, viable_subset_kernel hviab⟩, hgoods⟩
  · rw [← Finset.sum_mul, ← Finset.sum_div, hclear, div_self hK.ne', one_mul]
  · unfold lamI
    show u * ((4 * adminCost (instPath x0 d t) : ℕ) : ℝ) * _ = _
    ring
  · unfold Ww
    exact mul_pos (by linarith [h.lam_lt t]) (outR_pos h.reg hK)

/-! ## Witness and NEGATIVE -/

section Witness

variable {P : CanonicalPrimitives I κ J} {lam : ℕ → ℝ}

omit [Nonempty I] [DecidableEq J] in
/-- With a constant capital share `a`, `D_{j,t} = 1/(1 - β_j a)`. -/
theorem Dg_const {ℓ : I → ℝ} (h : SHyp P ℓ lam) {a : ℝ} (ha : ∀ t, aS P lam t = a) (j : I)
    (t : ℕ) : Dg P lam j t = (1 - P.β j * a)⁻¹ := by
  have ha0 : 0 < a := ha 0 ▸ aS_pos h 0
  have ha1 : a < 1 := ha 0 ▸ aS_lt_one h 0
  have hβ := h.reg.β_pos j
  have hβ1 := h.β_lt_one j
  have e : term P lam j t = fun k => (P.β j * a) ^ k := by
    funext k
    unfold term
    rw [Finset.prod_congr rfl fun s _ => ha (t + s + 1), Finset.prod_const, Finset.card_range,
      mul_pow]
  unfold Dg
  rw [e, tsum_geometric_of_lt_one (mul_pos hβ ha0).le (by nlinarith)]

end Witness

/-- The witness's levy rate. -/
noncomputable def uW : ℝ := 1 / 3200

omit [Nonempty I] [DecidableEq J] in
theorem witY_lamI {d : ℕ → Disturbance} (hd : ∀ t, d t ≠ Disturbance.costSurge) :
    lamI uW canonicalInstitutionalState d = fun _ => 1 / 8 := by
  funext t
  unfold lamI uW
  have hf : ((maintenanceAction (instPath canonicalInstitutionalState d t)).funding : ℝ) = 400 := by
    show ((4 * adminCost (instPath canonicalInstitutionalState d t) : ℕ) : ℝ) = 400
    rw [CompleteLoopChain.adminCost_instPath_of_no_surge _ hd]
    norm_num [adminCost, canonicalInstitutionalState]
  rw [hf]; norm_num

/-- All labour with the patient household. -/
noncomputable def ellP : Fin 2 → ℝ := ![0, 1]

/-- All labour with the impatient household. -/
noncomputable def ellI : Fin 2 → ℝ := ![1, 0]

theorem witY_shyp (ℓ : Fin 2 → ℝ) (hℓ : ∀ j, 0 ≤ ℓ j) (hs : ∑ j, ℓ j = 1) :
    SHyp witY ℓ (fun _ => 1 / 8) where
  reg := witY_regular
  δ_one := by norm_num [witY]
  β_lt_one := witY_beta_lt_one
  ℓ_nonneg := hℓ
  ℓ_sum := hs
  lam_nonneg := fun _ => by norm_num
  lam_lt := fun _ => by norm_num [witY]

theorem ellP_shyp : SHyp witY ellP (fun _ => 1 / 8) :=
  witY_shyp ellP (fun j => by fin_cases j <;> norm_num [ellP]) (by simp [ellP, Fin.sum_univ_two])

theorem ellI_shyp : SHyp witY ellI (fun _ => 1 / 8) :=
  witY_shyp ellI (fun j => by fin_cases j <;> norm_num [ellI]) (by simp [ellI, Fin.sum_univ_two])

theorem witY_aS (t : ℕ) : aS witY (fun _ => 1 / 8) t = 4 / 5 := by
  norm_num [aS, witY]

theorem witY_q {ℓ : Fin 2 → ℝ} (h : SHyp witY ℓ (fun _ => 1 / 8)) (t : ℕ) :
    q witY (fun _ => 1 / 8) 0 t = 35 / 36 ∧ q witY (fun _ => 1 / 8) 1 t = 5 / 6 := by
  unfold q
  rw [Dg_const h witY_aS 0 t, Dg_const h witY_aS 1 t]
  norm_num [witY]

theorem witY_out64 : outR witY 64 = 256 := by
  unfold outR capY
  rw [witY_out (by norm_num), witY_bse (by norm_num), witY_capTot, rpow64,
    show (64 : ℝ) ^ (1 / 2 : ℝ) = 8 by
      rw [show (64 : ℝ) = 8 ^ (2 : ℕ) by norm_num, CompleteLoopProduction.cube_rpow (by norm_num)]
      norm_num]
  norm_num

theorem ellP_v0 : v0 witY ellP (fun _ => 1 / 8) = 15 / 17 := by
  obtain ⟨h0, h1⟩ := witY_q ellP_shyp 0
  unfold v0 Xq Lq
  simp only [Fin.sum_univ_two, h0, h1, witY_aS]
  norm_num [witY, ellP]

theorem ellP_th0 : th0 witY ellP (fun _ => 1 / 8) 1 = 11 / 17 := by
  unfold th0
  rw [ellP_v0, witY_aS]
  norm_num [witY, ellP]

/-- **Witness.** On `witY` with levy rate `1/3200`, any disturbance path
without a cost surge, and all labour with the patient household: the
chain closes, and the worker's claims rise from 32 at date 0 to `112/3`
at date 1. -/
theorem saving_witness {d : ℕ → Disturbance} (hd : ∀ t, d t ≠ Disturbance.costSurge) :
    CompleteLoopHouseholds.PatientLabour witY ellP ∧
    SHyp witY ellP (lamI uW canonicalInstitutionalState d) ∧
    SavingProps witY ellP (lamI uW canonicalInstitutionalState d) ∧
    (∀ t, SavingChain witY ellP uW canonicalInstitutionalState d t) ∧
    (∀ v, v = ∑ j, (aS witY (lamI uW canonicalInstitutionalState d) 0 * v * witY.x0 j
        + ellP j * (1 - aS witY (lamI uW canonicalInstitutionalState d) 0 * v))
        * q witY (lamI uW canonicalInstitutionalState d) j 0 ↔ v = 15 / 17) ∧
    Fj witY ellP (lamI uW canonicalInstitutionalState d) 1 0 = 32 ∧
    Fj witY ellP (lamI uW canonicalInstitutionalState d) 1 1 = 112 / 3 := by
  have hPL : CompleteLoopHouseholds.PatientLabour witY ellP := by
    intro j hj k
    fin_cases j
    · simp [ellP] at hj
    · fin_cases k <;> norm_num [witY]
  have h' : SHyp witY ellP (lamI uW canonicalInstitutionalState d) := by
    rw [witY_lamI hd]; exact ellP_shyp
  have hchain := saving_chain_closes h' (by norm_num [uW]) canonical_institutional_viability hPL
  have hprops := saving_workers_close h'
  rw [witY_lamI hd] at h' hprops ⊢
  have h := ellP_shyp
  refine ⟨hPL, h', hprops, hchain, fun v => by rw [humanWealth_fixed_point h, ellP_v0], ?_, ?_⟩
  · rw [Fj_zero h]; norm_num [witY]
  · rw [Fj_succ h, th_zero h, ellP_th0]
    have hOm : Om witY ellP (fun _ => 1 / 8) 0 = 544 / 3 := by
      unfold Om
      rw [vt_zero h, ellP_v0]
      show (1 - witY.γ - 1 / 8) * outR witY witY.K0 / (15 / 17) = 544 / 3
      rw [show witY.K0 = 64 from rfl, witY_out64]
      norm_num [witY]
    have hHW : Hw witY ellP (fun _ => 1 / 8) 0 - Ww witY ellP (fun _ => 1 / 8) 0 = 64 / 3 := by
      unfold Hw Ww
      rw [hOm]
      show 544 / 3 - witY.α * outR witY witY.K0
        - (1 - witY.α - witY.γ - 1 / 8) * outR witY witY.K0 = 64 / 3
      rw [show witY.K0 = 64 from rfl, witY_out64]
      norm_num [witY]
    rw [hOm, hHW]
    norm_num [witY, ellP]

theorem ellI_v0 : v0 witY ellI (fun _ => 1 / 8) = 35 / 38 := by
  obtain ⟨h0, h1⟩ := witY_q ellI_shyp 0
  unfold v0 Xq Lq
  simp only [Fin.sum_univ_two, h0, h1, witY_aS]
  norm_num [witY, ellI]

/-- **NEGATIVE: labour with the impatient household borrows.** Drop
`PatientLabour`: all labour with patience `1/8`, the owner patient
`1/2`. The household's optimal plan holds negative claims at date 2, so
the closed form is not a no-borrowing equilibrium. -/
theorem impatient_worker_borrows_NEGATIVE :
    ¬ CompleteLoopHouseholds.PatientLabour witY ellI ∧
    Fj witY ellI (fun _ => 1 / 8) 0 2 < 0 := by
  have h := ellI_shyp
  refine ⟨fun hPL => ?_, ?_⟩
  · have := hPL 0 (by norm_num [ellI]) 1
    norm_num [witY] at this
  · obtain ⟨q0, q1⟩ := witY_q h 2
    have hth00 : th0 witY ellI (fun _ => 1 / 8) 0 = 12 / 19 := by
      unfold th0; rw [ellI_v0, witY_aS]; norm_num [witY, ellI]
    have hth01 : th0 witY ellI (fun _ => 1 / 8) 1 = 7 / 19 := by
      unfold th0; rw [ellI_v0, witY_aS]; norm_num [witY, ellI]
    have hM : Mt witY ellI (fun _ => 1 / 8) 2 = 31 / 304 := by
      unfold Mt; simp only [Fin.sum_univ_two, hth00, hth01]; norm_num [witY]
    have ht0 : th witY ellI (fun _ => 1 / 8) 0 2 = 3 / 31 := by
      unfold th; rw [hth00, hM]; norm_num [witY]
    have ht1 : th witY ellI (fun _ => 1 / 8) 1 2 = 28 / 31 := by
      unfold th; rw [hth01, hM]; norm_num [witY]
    have hv : vt witY ellI (fun _ => 1 / 8) 2 = 945 / 1116 := by
      unfold vt; simp only [Fin.sum_univ_two, ht0, ht1, q0, q1]; norm_num
    rw [Fj_eq h, ht0, hv, witY_aS]
    have hO := Om_pos h 2
    have hR := Rw_pos h 2
    apply div_neg_of_neg_of_pos _ hR
    apply mul_neg_of_pos_of_neg hO
    norm_num [ellI]

end CompleteLoopSavingWorkers

#print axioms CompleteLoopSavingWorkers.log_plan_optimal
#print axioms CompleteLoopSavingWorkers.den_pos
#print axioms CompleteLoopSavingWorkers.aS_pos
#print axioms CompleteLoopSavingWorkers.aS_lt_one
#print axioms CompleteLoopSavingWorkers.alpha_eq
#print axioms CompleteLoopSavingWorkers.term_nonneg
#print axioms CompleteLoopSavingWorkers.term_le
#print axioms CompleteLoopSavingWorkers.summable_term
#print axioms CompleteLoopSavingWorkers.term_succ
#print axioms CompleteLoopSavingWorkers.Dg_rec
#print axioms CompleteLoopSavingWorkers.Dg_nonneg
#print axioms CompleteLoopSavingWorkers.Dg_gt_one
#print axioms CompleteLoopSavingWorkers.Dg_le
#print axioms CompleteLoopSavingWorkers.one_sub_beta_pos
#print axioms CompleteLoopSavingWorkers.q_gt
#print axioms CompleteLoopSavingWorkers.q_pos
#print axioms CompleteLoopSavingWorkers.q_le_one
#print axioms CompleteLoopSavingWorkers.aq_lt_one
#print axioms CompleteLoopSavingWorkers.exists_labour
#print axioms CompleteLoopSavingWorkers.Xq_pos
#print axioms CompleteLoopSavingWorkers.Xq_le_one
#print axioms CompleteLoopSavingWorkers.Lq_pos
#print axioms CompleteLoopSavingWorkers.fp_den_pos
#print axioms CompleteLoopSavingWorkers.v0_pos
#print axioms CompleteLoopSavingWorkers.av0_lt_one
#print axioms CompleteLoopSavingWorkers.th0_pos
#print axioms CompleteLoopSavingWorkers.th0_sum
#print axioms CompleteLoopSavingWorkers.th0_q
#print axioms CompleteLoopSavingWorkers.Mt_pos
#print axioms CompleteLoopSavingWorkers.Mt_zero
#print axioms CompleteLoopSavingWorkers.th_zero
#print axioms CompleteLoopSavingWorkers.th_pos
#print axioms CompleteLoopSavingWorkers.th_sum
#print axioms CompleteLoopSavingWorkers.Bt_eq
#print axioms CompleteLoopSavingWorkers.Bt_pos
#print axioms CompleteLoopSavingWorkers.Bt_lt_one
#print axioms CompleteLoopSavingWorkers.th_succ
#print axioms CompleteLoopSavingWorkers.vt_zero
#print axioms CompleteLoopSavingWorkers.vt_rec
#print axioms CompleteLoopSavingWorkers.vt_gt
#print axioms CompleteLoopSavingWorkers.vt_pos
#print axioms CompleteLoopSavingWorkers.avt_le_one
#print axioms CompleteLoopSavingWorkers.fN_pos
#print axioms CompleteLoopSavingWorkers.saveRate_pos
#print axioms CompleteLoopSavingWorkers.Kw_pos
#print axioms CompleteLoopSavingWorkers.Rw_pos
#print axioms CompleteLoopSavingWorkers.Om_pos
#print axioms CompleteLoopSavingWorkers.fN_eq
#print axioms CompleteLoopSavingWorkers.Kw_succ
#print axioms CompleteLoopSavingWorkers.RK
#print axioms CompleteLoopSavingWorkers.Om_succ
#print axioms CompleteLoopSavingWorkers.Omj_succ
#print axioms CompleteLoopSavingWorkers.Hw_succ
#print axioms CompleteLoopSavingWorkers.Hw_eq
#print axioms CompleteLoopSavingWorkers.Hw_nonneg
#print axioms CompleteLoopSavingWorkers.Fj_eq
#print axioms CompleteLoopSavingWorkers.RFj
#print axioms CompleteLoopSavingWorkers.Fj_succ
#print axioms CompleteLoopSavingWorkers.budget
#print axioms CompleteLoopSavingWorkers.claims_clear
#print axioms CompleteLoopSavingWorkers.Fj_zero
#print axioms CompleteLoopSavingWorkers.cj_pos
#print axioms CompleteLoopSavingWorkers.sum_cj
#print axioms CompleteLoopSavingWorkers.household_optimal
#print axioms CompleteLoopSavingWorkers.humanWealth_fixed_point
#print axioms CompleteLoopSavingWorkers.aS_mono
#print axioms CompleteLoopSavingWorkers.aq_mono
#print axioms CompleteLoopSavingWorkers.no_borrowing
#print axioms CompleteLoopSavingWorkers.saving_workers_close
#print axioms CompleteLoopSavingWorkers.adminCost_step
#print axioms CompleteLoopSavingWorkers.lamI_mono
#print axioms CompleteLoopSavingWorkers.saving_chain_closes
#print axioms CompleteLoopSavingWorkers.Dg_const
#print axioms CompleteLoopSavingWorkers.witY_lamI
#print axioms CompleteLoopSavingWorkers.witY_shyp
#print axioms CompleteLoopSavingWorkers.ellP_shyp
#print axioms CompleteLoopSavingWorkers.ellI_shyp
#print axioms CompleteLoopSavingWorkers.witY_aS
#print axioms CompleteLoopSavingWorkers.witY_q
#print axioms CompleteLoopSavingWorkers.witY_out64
#print axioms CompleteLoopSavingWorkers.ellP_v0
#print axioms CompleteLoopSavingWorkers.ellP_th0
#print axioms CompleteLoopSavingWorkers.saving_witness
#print axioms CompleteLoopSavingWorkers.ellI_v0
#print axioms CompleteLoopSavingWorkers.impatient_worker_borrows_NEGATIVE
