/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopHoursMarket
import CompleteLoopVoteHouseholds

/-!
# Chosen hours joined to the household side, for given paths

**Status: PROVED.**

`CompleteLoopVoteHouseholds` solves the household side for any path of
returns and income shares, with labour fixed. `CompleteLoopHoursMarket`
clears one date's labour and compute markets at any capital, capacity and
wage levy. This file joins them. Households choose consumption, hours and
claims at every date, and the levy on wages may change at every date.

## The inputs

`Paths` gives capital, compute capacity, three levies and invested rent.
The levies are parts of output: `τ_t` on wages, `κ_t` on capital income and
`η_t` by labour share. Compute rent that is not invested is paid to claims.

## The join

The household side is solved for consumption net of the cost of work
(`blk`). Each household's labour share is its fixed share of efficiency
hours. Capital income and net income from work are

  `capInc = (α - κ) Y + (rent - inv) + (1-δ) K`,
  `netInc = ((1-α-γ-τ)/(1+ψ) - η) Y`,

with output `Y` and rent at the hours households choose at that date.

## Results

- `joint_plan_best` (**PROVED**): if a consumption path is best when income
  is pay at the best hours less their cost, no plan of consumption, hours
  and claims beats it. The argument is that of
  `CompleteLoopHours.hours_plan_optimal`, stated for any prices.
- `hours_join` (**PROVED**): on any paths that meet `PHyp`, a solution of the
  household side whose claims add up to capital gives `HoursBlockProps`:
  each date's labour and compute markets clear, claims clear, each household
  meets its budget with what it owes written out, dues add up to the whole
  levy, goods balance with actual consumption, consumption exceeds the cost
  of work, and each whole plan of consumption, hours and claims is best, up
  to a tail that tends to zero.
- `join_exists` (**PROVED**): a solution of the household side exists on
  every path that meets `PHyp`. The match of claims with capital is a
  condition on the paths.
- `join_no_borrowing` (**PROVED**): claims are never negative with one
  curvature, labour with the most patient, and each worker's share of claims
  at least its share of labour.
- `hours_chain_is_join` (**PROVED**): every equilibrium of the chain with
  chosen hours (`CompleteLoopHours`) is one case, with the same capital and
  claims. There all compute rent is used up (`inv = rent`).
- `join_witness` (**PROVED**, non-vacuity): one economy whose dates are of
  three kinds, in any order. The wage levy, the other levies, capacity, rent
  and hours change by date, and capacity binds at some dates.

## NEGATIVE

- `capital_not_held_NEGATIVE`: drop only "claims add up to capital". The
  paths meet `PHyp` and the household side has a solution, but households
  choose to hold more than the given capital, so `HoursBlockProps` fails.

## Limits

- **The paths are given.** This file does not prove that paths with
  `Kp = K` exist for a chosen levy or vote. That is the fixed point of the
  votes branch.
- The condition on returns (`path`) is assumed for the given paths.
- `κ` or `η` may be negative, which is a rebate. The other levies must then
  pay for it, since the whole levy is not negative.
- Capacity and invested rent are separate paths. Rent invested in compute
  does not raise later capacity here.
- Wealth does not change hours. The preference rules it out.
- Compute that is used is paid for at unit cost and used up. The rent above
  cost is paid to claims or invested.
- In the witness every household has the same patience and capital is
  constant.
- Rival plans cannot borrow. A household's own plan may, unless
  `join_no_borrowing` applies.
-/

namespace CompleteLoopHoursBlock

open Filter Topology Finset Set
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopRationed
open CompleteLoopOneChain hiding witP witP_regular phi pr th Mn
open CompleteLoopVoteEconomy CompleteLoopCRRADated CompleteLoopHours
open CompleteLoopHoursMarket CompleteLoopVoteHouseholds

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]

/-! ## The given paths -/

/-- Paths of capital `K`, compute capacity `C`, the levy on wages `τ`, the
levy on capital income `κ`, the levy by labour share `η`, and rent invested
in compute `inv`. Levies are parts of output. -/
structure Paths where
  K : ℕ → ℝ
  C : ℕ → ℝ
  τ : ℕ → ℝ
  κ : ℕ → ℝ
  η : ℕ → ℝ
  inv : ℕ → ℝ

section Defs

variable (E : HEcon I κ J) (p : Paths)

/-- Output at chosen hours. -/
noncomputable def Yt (t : ℕ) : ℝ := YM E (p.K t) (p.C t) (p.τ t)

/-- Compute rent. -/
noncomputable def rt (t : ℕ) : ℝ := rentM E (p.K t) (p.C t) (p.τ t)

/-- Household `j`'s hours. -/
noncomputable def nt (j : I) (t : ℕ) : ℝ := hM E (p.K t) (p.C t) (p.τ t) j

/-- The cost of household `j`'s hours, in goods. -/
noncomputable def vt (j : I) (t : ℕ) : ℝ := cost E.ψ (E.χ j) (nt E p j t)

/-- The net wage per efficiency hour. -/
noncomputable def wt (t : ℕ) : ℝ := wM E (p.K t) (p.C t) (p.τ t)

/-- Capital income: capital's share net of its levy, compute rent that is
not invested, and undepreciated capital. -/
noncomputable def capInc (t : ℕ) : ℝ :=
  (E.P.α - p.κ t) * Yt E p t + (rt E p t - p.inv t) + (1 - E.P.δ) * p.K t

/-- Net pay less the cost of work and less the levy by labour share. -/
noncomputable def netInc (t : ℕ) : ℝ :=
  ((1 - E.P.α - E.P.γ - p.τ t) / (1 + E.ψ) - p.η t) * Yt E p t

/-- **The household side at chosen hours.** Consumption is measured net of
the cost of work, and each household's labour share is its share of
efficiency hours. -/
noncomputable def blk : HBlock I where
  σ := E.σ
  β := E.P.β
  x0 := E.P.x0
  ℓ := ell E
  K0 := E.P.K0
  R := fun t => capInc E p t / p.K t
  a := fun t => capInc E p t / (capInc E p t + netInc E p t)

/-- Household `j`'s consumption: the household side's consumption plus the cost of work. -/
noncomputable def cons (u : ℕ → ℝ) (j : I) (t : ℕ) : ℝ := cj (blk E p) u j t + vt E p j t

/-- What household `j` pays by labour share. -/
noncomputable def head (j : I) (t : ℕ) : ℝ := ell E j * (p.η t * Yt E p t)

/-- The gross wage per efficiency hour. -/
noncomputable def gw (t : ℕ) : ℝ :=
  grossW (mkt E (p.C t) (p.τ t)) (p.K t) (NM E (p.K t) (p.C t) (p.τ t))

/-- The return on claims before the levy on capital income. -/
noncomputable def grossR (t : ℕ) : ℝ :=
  (E.P.α * Yt E p t + (rt E p t - p.inv t) + (1 - E.P.δ) * p.K t) / p.K t

/-- What household `j` owes: the levy on its wages, the levy by labour
share, and the levy on the income of its claims. -/
noncomputable def dues (u : ℕ → ℝ) (j : I) (t : ℕ) : ℝ :=
  p.τ t / (1 - E.P.α - E.P.γ) * gw E p t * E.e j * nt E p j t + head E p j t
    + p.κ t * Yt E p t / p.K t * Fj (blk E p) u j t

end Defs

/-- **The hypotheses on the paths.** Each levy leaves something of the
income it falls on, the whole levy is not negative, and the rent invested is
between zero and the rent there is. -/
structure PHyp (E : HEcon I κ J) (p : Paths) (k : ℝ) : Prop where
  K_pos : ∀ t, 0 < p.K t
  C_pos : ∀ t, 0 < p.C t
  τ_nonneg : ∀ t, 0 ≤ p.τ t
  τ_lt : ∀ t, p.τ t < 1 - E.P.α - E.P.γ
  κ_lt : ∀ t, p.κ t < E.P.α
  η_lt : ∀ t, p.η t < (1 - E.P.α - E.P.γ - p.τ t) / (1 + E.ψ)
  levy_nonneg : ∀ t, 0 ≤ p.τ t + p.κ t + p.η t
  inv_nonneg : ∀ t, 0 ≤ p.inv t
  inv_le : ∀ t, p.inv t ≤ rt E p t
  path : ∀ j, PathHyp (E.σ j) (E.P.β j) (blk E p).R k

/-! ## Consumption and hours chosen together -/

/-- **A joint plan is no better than the consumption plan at the best hours
(PROVED).** If a consumption path is best up to `tl` when income is pay at
the best hours less their cost, then no plan of consumption, hours and
claims beats it. -/
theorem joint_plan_best {σ β ψ χ tl F0 : ℝ} (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hβ : 0 ≤ β) (hψ : 0 < ψ)
    (hχ : 0 < χ) {R y hd cst : ℕ → ℝ} {T : ℕ} (hy : ∀ t, 0 ≤ y t)
    (hopt : ∀ c F : ℕ → ℝ, F 0 = F0 → (∀ t, 0 ≤ F t) → (∀ t, t < T → 0 < c t) →
      (∀ t, t < T → c t + F (t + 1) = R t * F t
        + (y t * hrs ψ χ (y t) - cost ψ χ (hrs ψ χ (y t)) - hd t)) →
      utilC σ β c T ≤ utilC σ β cst T + tl)
    {c n F : ℕ → ℝ} (h0 : F 0 = F0) (hF : ∀ t, 0 ≤ F t) (hn : ∀ t, t < T → 0 ≤ n t)
    (hc : ∀ t, t < T → cost ψ χ (n t) < c t)
    (hb : ∀ t, t < T → c t + F (t + 1) = R t * F t + y t * n t - hd t) :
    utilC σ β (fun t => c t - cost ψ χ (n t)) T ≤ utilC σ β cst T + tl := by
  set sl : ℕ → ℝ := fun t =>
    (y t * hrs ψ χ (y t) - cost ψ χ (hrs ψ χ (y t))) - (y t * n t - cost ψ χ (n t)) with hsl
  have hsl0 : ∀ t, t < T → 0 ≤ sl t := fun t ht =>
    sub_nonneg.mpr (hrs_best hψ hχ (hy t) (hn t ht)).1
  refine le_trans ?_ (hopt (fun t => c t - cost ψ χ (n t) + sl t) F h0 hF
    (fun t ht => by have := hc t ht; have := hsl0 t ht; linarith)
    (fun t ht => by have := hb t ht; simp only [hsl]; linarith))
  unfold utilC
  refine Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ?_ (pow_nonneg hβ t)
  have ht' := Finset.mem_range.mp ht
  exact crra_mono hσ hσ1 (sub_pos.mpr (hc t ht')) (le_add_of_nonneg_right (hsl0 t ht'))

/-! ## Incomes -/

section Incomes

variable {E : HEcon I κ J} (H : HReg E) {p : Paths} {k : ℝ} (G : PHyp E p k)
include H G

theorem Yt_pos (t : ℕ) : 0 < Yt E p t :=
  YM_pos H (G.K_pos t) (G.C_pos t) (G.τ_nonneg t) (G.τ_lt t)

theorem capInc_pos (t : ℕ) : 0 < capInc E p t := by
  have h1 := mul_pos (sub_pos.mpr (G.κ_lt t)) (Yt_pos H G t)
  have h2 := mul_nonneg (sub_nonneg.mpr H.reg.δ_le_one) (G.K_pos t).le
  have h3 := G.inv_le t
  unfold capInc; linarith

theorem netInc_pos (t : ℕ) : 0 < netInc E p t :=
  mul_pos (sub_pos.mpr (G.η_lt t)) (Yt_pos H G t)

/-- The household side's own hypotheses hold. -/
theorem blk_hyp : BHyp (blk E p) k where
  path := G.path
  a_pos := fun t => div_pos (capInc_pos H G t) (add_pos (capInc_pos H G t) (netInc_pos H G t))
  a_lt := fun t => by
    have h1 := capInc_pos H G t
    have h2 := netInc_pos H G t
    show capInc E p t / (capInc E p t + netInc E p t) < 1
    rw [div_lt_one (add_pos h1 h2)]; linarith
  x0_nonneg := fun j => (H.reg.x0_pos j).le
  ℓ_nonneg := ell_nonneg H
  own_or_work := fun j => add_pos_of_pos_of_nonneg (H.reg.x0_pos j) (ell_nonneg H j)
  x0_sum := H.reg.x0_sum
  ℓ_sum := ell_sum H
  K0_pos := H.reg.K0_pos

theorem reg_at (t : ℕ) : HReg (mkt E (p.C t) (p.τ t)) :=
  mkt_reg H (G.C_pos t) (G.τ_nonneg t) (G.τ_lt t)

/-- Net pay is the labour share of net wages. -/
theorem pay_eq (j : I) (t : ℕ) : wt E p t * E.e j * nt E p j t
    = ell E j * ((1 - E.P.α - E.P.γ - p.τ t) * Yt E p t) :=
  net_pay (reg_at H G t) (G.K_pos t) j

theorem cost_eq (j : I) (t : ℕ) : vt E p j t
    = E.ψ / (1 + E.ψ) * (ell E j * ((1 - E.P.α - E.P.γ - p.τ t) * Yt E p t)) :=
  cost_share (reg_at H G t) (G.K_pos t) j

/-- Household `j`'s share of `netInc` is its pay less its cost of work and its head charge. -/
theorem share_netInc (j : I) (t : ℕ) : ell E j * netInc E p t
    = wt E p t * E.e j * nt E p j t - vt E p j t - head E p j t := by
  have := (one_add_psi H).ne'
  rw [cost_eq H G, pay_eq H G]
  unfold netInc head
  field_simp
  ring

/-- The levy on wages raises `τ Y`. -/
theorem wage_levy (j : I) (t : ℕ) :
    p.τ t / (1 - E.P.α - E.P.γ) * gw E p t * E.e j * nt E p j t
      = ell E j * (p.τ t * Yt E p t) ∧
    wt E p t = gw E p t - p.τ t / (1 - E.P.α - E.P.γ) * gw E p t := by
  have hN := (NM_pos H (G.K_pos t) (G.C_pos t) (G.τ_nonneg t) (G.τ_lt t)).ne'
  have hag := (one_sub_ag_pos H).ne'
  have hs : E.e j * nt E p j t = ell E j * NM E (p.K t) (p.C t) (p.τ t) :=
    ehours_share (reg_at H G t) (G.K_pos t) j
  have hg : gw E p t = (1 - E.P.α - E.P.γ) * Yt E p t / NM E (p.K t) (p.C t) (p.τ t) := rfl
  have hw : wt E p t = (1 - E.P.α - E.P.γ - p.τ t) * Yt E p t / NM E (p.K t) (p.C t) (p.τ t) := rfl
  constructor
  · rw [mul_assoc, hs, hg]; field_simp
  · rw [hw, hg]; field_simp

end Incomes

/-! ## The join -/

section Join

variable {E : HEcon I κ J} (H : HReg E) {p : Paths} {k : ℝ} (G : PHyp E p k)
  {u : ℕ → ℝ} (hK : ∀ t, Kp (blk E p) u t = p.K t)
include H G hK

/-- Resources on the household side are capital income plus net income from work. -/
theorem res_wage (t : ℕ) : CompleteLoopVoteHouseholds.res (blk E p) u t = capInc E p t + netInc E p t ∧
    wage (blk E p) u t = netInc E p t := by
  have h1 := capInc_pos H G t
  have h2 := netInc_pos H G t
  have h3 := (add_pos h1 h2).ne'
  have hr : CompleteLoopVoteHouseholds.res (blk E p) u t = capInc E p t + netInc E p t := by
    unfold CompleteLoopVoteHouseholds.res
    rw [hK]
    show capInc E p t / p.K t * p.K t / (capInc E p t / (capInc E p t + netInc E p t)) = _
    rw [div_mul_cancel₀ _ (G.K_pos t).ne']
    field_simp
  refine ⟨hr, ?_⟩
  unfold wage
  rw [hr]
  show (1 - capInc E p t / (capInc E p t + netInc E p t)) * _ = _
  field_simp
  ring

end Join

/-- **Everything the join delivers** on given paths whose capital is the
claims that households choose to hold. -/
def HoursBlockProps [DecidableEq J] (E : HEcon I κ J) (p : Paths) (u : ℕ → ℝ) : Prop :=
  -- claims start at the given shares
  (∀ j, Fj (blk E p) u j 0 = E.P.x0 j * E.P.K0) ∧
  (∀ t,
    -- the labour and compute markets of the date clear at that date's capital, capacity and levy
    MarketProps E (p.K t) (p.C t) (p.τ t) ∧
    -- claims clear, and human wealth is the value of future net pay
    ∑ j, Fj (blk E p) u j t = p.K t ∧
    HasSum (fun n => (∏ i ∈ range n, ((blk E p).R (t + 1 + i))⁻¹) * netInc E p (t + n))
      (Hw (blk E p) u t) ∧
    -- dues add up to the levy
    ∑ j, dues E p u j t = (p.τ t + p.η t + p.κ t) * Yt E p t ∧
    -- goods balance with actual consumption
    (∑ j, cons E p u j t) + p.K (t + 1) + p.inv t + (p.τ t + p.η t + p.κ t) * Yt E p t
        + uc E.P * min (computeAt (atL E.P (NM E (p.K t) (p.C t) (p.τ t))) (p.K t)) (p.C t)
      = Yt E p t + (1 - E.P.δ) * p.K t) ∧
  -- every household consumes more than the cost of its hours and meets its budget:
  -- net of levies, and with what it owes written out
  (∀ j t, vt E p j t < cons E p u j t ∧
    cons E p u j t + Fj (blk E p) u j (t + 1)
      = (blk E p).R t * Fj (blk E p) u j t + wt E p t * E.e j * nt E p j t - head E p j t ∧
    cons E p u j t + Fj (blk E p) u j (t + 1) + dues E p u j t
      = grossR E p t * Fj (blk E p) u j t + gw E p t * E.e j * nt E p j t) ∧
  -- every whole plan of consumption, hours and claims is best, up to a tail that vanishes
  ∀ j, Tendsto (tail (blk E p) u j) atTop (𝓝 0) ∧
    ∀ T (c n F : ℕ → ℝ), F 0 = Fj (blk E p) u j 0 → (∀ t, 0 ≤ F t) → (∀ t, t < T → 0 ≤ n t) →
      (∀ t, t < T → cost E.ψ (E.χ j) (n t) < c t) →
      (∀ t, t < T → c t + F (t + 1)
        = (blk E p).R t * F t + wt E p t * E.e j * n t - head E p j t) →
      utilH E j c n T ≤ utilH E j (cons E p u j) (nt E p j) T + tail (blk E p) u j T

/-- **Chosen hours join the household side (PROVED).** Take any paths of
capital, capacity, levies and invested rent that meet `PHyp`. A solution of
the household side whose claims add up to that capital delivers
`HoursBlockProps`. The levy on wages may change at every date. -/
theorem hours_join [DecidableEq J] [Nonempty I] {E : HEcon I κ J} (H : HReg E) {p : Paths} {k : ℝ}
    (G : PHyp E p k) {u : ℕ → ℝ} (hu : IsBlockEq (blk E p) u)
    (hK : ∀ t, Kp (blk E p) u t = p.K t) : HoursBlockProps E p u := by
  have B := blk_hyp H G
  have hcl : ∀ t, ∑ j, Fj (blk E p) u j t = p.K t := fun t => (claims_clear B hu t).trans (hK t)
  have hbud : ∀ j t, cons E p u j t + Fj (blk E p) u j (t + 1)
      = (blk E p).R t * Fj (blk E p) u j t + wt E p t * E.e j * nt E p j t - head E p j t := by
    intro j t
    have h1 := budget B hu j t
    have h2 := share_netInc H G j t
    rw [(res_wage H G hK t).2] at h1
    have h3 : (blk E p).ℓ j = ell E j := rfl
    rw [h3] at h1
    unfold cons; linarith
  refine ⟨Fj_zero B hu, fun t => ⟨market_clears H (G.K_pos t) (G.C_pos t) (G.τ_nonneg t) (G.τ_lt t),
    hcl t, ?_, ?_, ?_⟩, fun j t => ⟨?_, hbud j t, ?_⟩, fun j => ⟨tail_tendsto B hu j, ?_⟩⟩
  · have := Hw_hasSum B hu t
    simpa only [(res_wage H G hK _).2] using this
  · unfold dues
    simp only [(wage_levy H G _ t).1, head]
    rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← mul_sum, hcl, ell_sum H]
    have := (G.K_pos t).ne'
    field_simp
  · have h1 := goods B hu t
    rw [(res_wage H G hK t).1, hK] at h1
    have h2 : ∑ j, cons E p u j t = ∑ j, cj (blk E p) u j t + ∑ j, vt E p j t := sum_add_distrib
    have h3 : ∑ j, vt E p j t = E.ψ / (1 + E.ψ) * ((1 - E.P.α - E.P.γ - p.τ t) * Yt E p t) := by
      simp only [cost_eq H G]
      rw [← mul_sum, ← sum_mul, ell_sum H, one_mul]
    have h4 : rt E p t = E.P.γ * Yt E p t
        - uc E.P * min (computeAt (atL E.P (NM E (p.K t) (p.C t) (p.τ t))) (p.K t)) (p.C t) := by
      unfold Yt
      rw [YM_eq_outC H (G.K_pos t) (G.C_pos t) (G.τ_nonneg t) (G.τ_lt t)]; rfl
    have h5 := (one_add_psi H).ne'
    have h6 : (1 - E.P.α - E.P.γ - p.τ t) / (1 + E.ψ) * Yt E p t
        + E.ψ / (1 + E.ψ) * ((1 - E.P.α - E.P.γ - p.τ t) * Yt E p t)
        = (1 - E.P.α - E.P.γ - p.τ t) * Yt E p t := by field_simp
    rw [h2, h3]
    unfold capInc netInc at h1
    linarith
  · have := cj_pos B hu j t
    unfold cons; linarith
  · have h1 := hbud j t
    obtain ⟨-, h3⟩ := wage_levy H G j t
    have h4 : (blk E p).R t = grossR E p t - p.κ t * Yt E p t / p.K t := by
      show capInc E p t / p.K t = _
      unfold capInc grossR; ring
    rw [h1, h4, h3]
    unfold dues
    ring
  · intro T c n F h0 hF hn hc hb
    have hψ := H.ψ_pos
    have hopt : ∀ c F : ℕ → ℝ, F 0 = Fj (blk E p) u j 0 → (∀ t, 0 ≤ F t) →
        (∀ t, t < T → 0 < c t) →
        (∀ t, t < T → c t + F (t + 1) = (blk E p).R t * F t
          + (wt E p t * E.e j * hrs E.ψ (E.χ j) (wt E p t * E.e j)
            - cost E.ψ (E.χ j) (hrs E.ψ (E.χ j) (wt E p t * E.e j)) - head E p j t)) →
        utilC (E.σ j) (E.P.β j) c T
          ≤ utilC (E.σ j) (E.P.β j) (cj (blk E p) u j) T + tail (blk E p) u j T := by
      intro c F h0 hF hc hb
      refine plan_optimal B hu j T c F (by rw [h0, Fj_zero B hu]) hF hc fun t ht => ?_
      rw [hb t ht, (res_wage H G hK t).2]
      exact congrArg _ (share_netInc H G j t).symm
    have hw : ∀ t, 0 ≤ wt E p t * E.e j := fun t =>
      mul_nonneg (wK_pos (reg_at H G t) (G.K_pos t)).le (H.e_nonneg j)
    have h2 : utilH E j (cons E p u j) (nt E p j) T
        = utilC (E.σ j) (E.P.β j) (cj (blk E p) u j) T := by
      unfold utilH cons vt
      simp only [add_sub_cancel_right]
    rw [h2]
    exact joint_plan_best (G.path j).σ_pos (G.path j).σ_ne_one (H.reg.β_pos j).le hψ (H.χ_pos j)
      hw hopt h0 hF hn hc hb

/-- **For every admissible path a solution of the household side exists
(PROVED).** What the paths must still meet is that claims add up to capital. -/
theorem join_exists [DecidableEq J] [Nonempty I] {E : HEcon I κ J} (H : HReg E) {p : Paths} {k : ℝ}
    (G : PHyp E p k) : ∃ u, IsBlockEq (blk E p) u ∧
      ((∀ t, Kp (blk E p) u t = p.K t) → HoursBlockProps E p u) := by
  obtain ⟨u, hu⟩ := block_exists (blk_hyp H G)
  exact ⟨u, hu, hours_join H G hu⟩

/-- **No borrowing (PROVED)** with one curvature, labour with the most
patient, and each worker's share of claims at least its share of labour. -/
theorem join_no_borrowing [Nonempty I] {E : HEcon I κ J} (H : HReg E) {p : Paths} {k : ℝ}
    (G : PHyp E p k) {u : ℕ → ℝ} (hu : IsBlockEq (blk E p) u) (hσ : ∀ i j, E.σ i = E.σ j)
    (hPL : CompleteLoopHouseholds.PatientLabour E.P (ell E))
    (hstart : ∀ j, 0 < ell E j → ell E j ≤ E.P.x0 j) (j : I) (t : ℕ) :
    0 ≤ Fj (blk E p) u j t :=
  no_borrowing (blk_hyp H G) hu hσ hPL
    (fun j hj t => start_of_le (blk_hyp H G) hu j (hstart j hj) t) j t

/-! ## The single chain with chosen hours is one case -/

section Chain

/-- The paths of `CompleteLoopHours` on a capital path `L`: full capacity,
the constant wage levy, the rest of the levy by labour share, and all
compute rent used up. -/
noncomputable def chainPaths (E : HEcon I κ J) (L : ℕ → ℝ) : Paths where
  K := L
  C := fun _ => capTot E.P
  τ := fun _ => E.τ
  κ := fun _ => 0
  η := fun t => E.lam t - E.τ
  inv := fun t => rentM E (L t) (capTot E.P) E.τ

variable {E : HEcon I κ J} (H : HReg E)
include H

/-- At full capacity and the constant wage levy, output is the chain's. -/
theorem YM_chain (K : ℝ) : YM E K (capTot E.P) E.τ = YH E K := by
  have hc := capTot_atCap (capTot_pos H.reg) (capTot E.P)
  have hD : D2 (mkt E (capTot E.P) E.τ).P = D2 E.P := by
    show E.P.A * capTot (atCap E.P (capTot E.P)) ^ E.P.γ = _
    rw [hc]; rfl
  have hN : LN (mkt E (capTot E.P) E.τ) K = LN E K := by
    have h2 : N2 (mkt E (capTot E.P) E.τ) K = N2 E K := by unfold N2; rw [hD]; rfl
    unfold LN; rw [h2]; rfl
  unfold YM YH
  rw [hN]
  show min (outY (atL E.P (LN E K)) K) (bse (atL E.P (LN E K)) K
    * capTot (atCap E.P (capTot E.P)) ^ E.P.γ) = _
  rw [hc]; rfl

/-- **The chain of `CompleteLoopHours` is one case of the join (PROVED)**:
the same capital and the same claims. -/
theorem hours_chain_is_join [Nonempty I] {m M ρlo k lbar : ℝ} (G : HRange E m M ρlo k lbar)
    {L : ℕ → ℝ} (hEq : IsOneEq (toEcon E) L m M)
    (hh : ∀ t, 0 ≤ hI (toEcon E) L t ∧ 1 + hI (toEcon E) L t ≤ gmax (toEcon E)) :
    PHyp E (chainPaths E L) k ∧ IsBlockEq (blk E (chainPaths E L)) (uL (toEcon E) L) ∧
      (∀ t, Kp (blk E (chainPaths E L)) (uL (toEcon E) L) t = L t) ∧
      ∀ j t, Fj (blk E (chainPaths E L)) (uL (toEcon E) L) j t = FjL (toEcon E) L j t := by
  have HO := toEcon_ohyp H G
  have hL := Lp HO hEq
  have e0 : ∀ t, capInc E (chainPaths E L) t = capI (toEcon E) (L t) := fun t => by
    unfold capInc Yt rt
    show (E.P.α - 0) * YM E (L t) (capTot E.P) E.τ
      + (rentM E (L t) (capTot E.P) E.τ - rentM E (L t) (capTot E.P) E.τ) + _ = _
    rw [YM_chain H]
    show _ = E.P.α * YH E (L t) + (1 - E.P.δ) * L t
    show _ + _ + (1 - E.P.δ) * L t = _
    ring
  have e1 : ∀ t, capInc E (chainPaths E L) t + netInc E (chainPaths E L) t
      = fR (toEcon E) t (L t) := fun t => by
    have hw := workShare_eq H
    have h1 := (one_add_psi H).ne'
    rw [e0]
    show E.P.α * YH E (L t) + (1 - E.P.δ) * L t
      + ((1 - E.P.α - E.P.γ - E.τ) / (1 + E.ψ) - (E.lam t - E.τ)) * YM E (L t) (capTot E.P) E.τ
      = (1 - E.P.γ - (E.lam t + workShare E)) * YH E (L t) + (1 - E.P.δ) * L t
    rw [YM_chain H, show 1 - E.P.α - E.P.γ - E.τ = nu E from rfl, ← hw]
    unfold nu
    ring
  have hblk : blk E (chainPaths E L) = ofChain (toEcon E) L := by
    unfold blk ofChain
    congr 1
    · funext t; rw [e0]; rfl
    · funext t; rw [e1, e0]; rfl
  obtain ⟨hB, hu, hKp, hF⟩ := one_chain_is_block HO hEq hh
  rw [← hblk] at hB hu hKp hF
  refine ⟨?_, hu, hKp, hF⟩
  exact
    { K_pos := hL
      C_pos := fun _ => capTot_pos H.reg
      τ_nonneg := fun _ => H.τ_nonneg
      τ_lt := fun _ => H.wage_room
      κ_lt := fun _ => H.reg.α_pos
      η_lt := fun t => lt_of_le_of_lt (sub_le_sub_right (G.lam_le t) _) G.levy
      levy_nonneg := fun t => by
        show 0 ≤ E.τ + 0 + (E.lam t - E.τ)
        linarith [G.lam_nonneg t]
      inv_nonneg := fun t => by
        have hC := capTot_pos H.reg
        have hN := NM_pos H (hL t) hC H.τ_nonneg H.wage_room
        classical exact rentC_nonneg (atL_regular H.reg hN) (αγ_lt H) hC (hL t)
      inv_le := fun t => le_rfl
      path := hB.path }

end Chain

/-! ## Constant returns and incomes -/

/-- On a constant return the saved fraction is constant. -/
theorem sOpt_const {σ β r k : ℝ} {R : ℕ → ℝ} (H : PathHyp σ β R k) (hR : ∀ t, R t = r) (t : ℕ) :
    sOpt σ β R t = (β * r ^ (1 - σ)) ^ (1 / σ) := by
  have hr : ∀ t, rho σ β R t = (β * r ^ (1 - σ)) ^ (1 / σ) := fun t => by
    unfold rho; rw [kapT_eq, hR]
  have hz : z σ β R (t + 1) = z σ β R t := by
    unfold z prodRho; simp only [hr]
  unfold sOpt
  rw [hz, hr]
  exact mul_div_cancel_right₀ _ (z_pos H t).ne'

/-- With one saved fraction `q` for all, total wealth's saved fraction is `q`. -/
theorem Bt_const {B : HBlock I} {k q v : ℝ} (H : BHyp B k) (hv : v ∈ Icc (0 : ℝ) 1)
    (hq : ∀ j t, phi B j t = q) (t : ℕ) : Bt B v t = q := by
  rw [Bt_eq H hv]
  simp only [hq]
  rw [← sum_mul, th_sum H hv, one_mul]

/-- With constant saved fractions and income shares, every solution is constant. -/
theorem u_const [Nonempty I] {B : HBlock I} {k q a : ℝ} (H : BHyp B k)
    (hq : ∀ j t, phi B j t = q) (ha : ∀ t, B.a t = a) {u : ℕ → ℝ} (hu : IsBlockEq B u) (t : ℕ) :
    u t = u 0 := by
  have hv := u0_mem hu
  rw [eq_usol H hu t]
  conv_rhs => rw [eq_usol H hu 0]
  unfold usol ser
  simp only [Bt_const H hv hq, ha]

/-! ## Witness -/

/-- The economy of `CompleteLoopHoursMarket.witM` with patience `64/65` for everyone. -/
noncomputable def witB : HEcon (Fin 3) (Fin 1) (Fin 1) :=
  { witM with P := { witP with β := fun _ => 64 / 65 } }

theorem witB_reg : HReg witB :=
  { witM_reg with reg := { witP_regular with β_pos := fun _ => by norm_num [witB] } }

/-- Three kinds of date. Kind `0`: capacity `1/128` binds and the whole levy
is on wages. Kind `1`: capacity is slack, the wage levy is higher and capital
pays too. Kind `2`: capacity is slack, and all three levies are charged. -/
noncomputable def witPaths (d : ℕ → Fin 3) : Paths where
  K := fun _ => 1
  C := fun t => ![1 / 128, 16, 16] (d t)
  τ := fun t => ![1 / 8, 15 / 64, 1 / 8] (d t)
  κ := fun t => ![0, 21 / 128, 53 / 256] (d t)
  η := fun t => ![0, 0, 15 / 256] (d t)
  inv := fun _ => 0

theorem wit_market (d : ℕ → Fin 3) (t : ℕ) :
    Yt witB (witPaths d) t = ![3 / 4, 6, 12] (d t) ∧
      rt witB (witPaths d) t = ![21 / 64, 0, 0] (d t) := by
  obtain ⟨⟨-, -, y1, r1⟩, ⟨-, -, y2, r2⟩, ⟨-, n3, y3⟩, -⟩ := market_witness
  have hroom : (15 / 64 : ℝ) < 1 - witM.P.α - witM.P.γ := by
    show _ < 1 - witP.α - witP.γ
    norm_num [witP]
  have r3 : rentM witM 1 16 (15 / 64) = 0 := by
    have hN : 0 < NM witM 1 16 (15 / 64) := by rw [n3]; norm_num
    refine rentC_slack (atL_regular witM_reg.reg hN) (αγ_lt witM_reg)
      (by norm_num) one_pos ?_
    show computeAt (atL witP (NM witM 1 16 (15 / 64))) 1 ≤ 16
    rw [n3, witM_compute (by norm_num)]
    exact (Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
  have key : ∀ i : Fin 3, YM witM 1 (![1 / 128, 16, 16] i) (![1 / 8, 15 / 64, 1 / 8] i)
      = ![3 / 4, 6, 12] i ∧ rentM witM 1 (![1 / 128, 16, 16] i) (![1 / 8, 15 / 64, 1 / 8] i)
      = ![21 / 64, 0, 0] i := by
    intro i; fin_cases i
    · exact ⟨y2, r2⟩
    · exact ⟨y3, r3⟩
    · exact ⟨y1, r1⟩
  exact key (d t)

theorem wit_inc (d : ℕ → Fin 3) (t : ℕ) :
    capInc witB (witPaths d) t = 65 / 64 ∧ netInc witB (witPaths d) t = 3 / 64 := by
  obtain ⟨h1, h2⟩ := wit_market d t
  unfold capInc netInc
  rw [h1, h2]
  have key : ∀ i : Fin 3, ((1 / 4 : ℝ) - ![0, 21 / 128, 53 / 256] i) * ![3 / 4, 6, 12] i
      + (![21 / 64, 0, 0] i - 0) + (1 - 1 / 2) * 1 = 65 / 64 ∧
      ((1 - 1 / 4 - 1 / 2 - ![1 / 8, 15 / 64, 1 / 8] i) / (1 + 1) - ![0, 0, 15 / 256] i)
        * (![3 / 4, 6, 12] i : ℝ) = 3 / 64 := by
    intro i; fin_cases i <;> norm_num
  exact key (d t)

theorem wit_R (d : ℕ → Fin 3) (t : ℕ) : (blk witB (witPaths d)).R t = 65 / 64 := by
  show capInc witB (witPaths d) t / 1 = _
  rw [(wit_inc d t).1, div_one]

theorem wit_a (d : ℕ → Fin 3) (t : ℕ) : (blk witB (witPaths d)).a t = 65 / 68 := by
  show capInc witB (witPaths d) t / (capInc witB (witPaths d) t + netInc witB (witPaths d) t) = _
  rw [(wit_inc d t).1, (wit_inc d t).2]; norm_num

theorem wit_hyp (d : ℕ → Fin 3) : PHyp witB (witPaths d) ((64 / 65) ^ 2) where
  K_pos := fun _ => one_pos
  C_pos := fun t => by
    show (0 : ℝ) < ![1 / 128, 16, 16] (d t)
    generalize d t = i; fin_cases i <;> norm_num
  τ_nonneg := fun t => by
    show (0 : ℝ) ≤ ![1 / 8, 15 / 64, 1 / 8] (d t)
    generalize d t = i; fin_cases i <;> norm_num
  τ_lt := fun t => by
    show ![1 / 8, 15 / 64, 1 / 8] (d t) < (1 - 1 / 4 - 1 / 2 : ℝ)
    generalize d t = i; fin_cases i <;> norm_num
  κ_lt := fun t => by
    show ![0, 21 / 128, 53 / 256] (d t) < (1 / 4 : ℝ)
    generalize d t = i; fin_cases i <;> norm_num
  η_lt := fun t => by
    show ![0, 0, 15 / 256] (d t) < ((1 - 1 / 4 - 1 / 2 - ![1 / 8, 15 / 64, 1 / 8] (d t)) / (1 + 1) : ℝ)
    generalize d t = i; fin_cases i <;> norm_num
  levy_nonneg := fun t => by
    show (0 : ℝ) ≤ ![1 / 8, 15 / 64, 1 / 8] (d t) + ![0, 21 / 128, 53 / 256] (d t)
      + ![0, 0, 15 / 256] (d t)
    generalize d t = i; fin_cases i <;> norm_num
  inv_nonneg := fun _ => le_rfl
  inv_le := fun t => by
    rw [(wit_market d t).2]
    show (0 : ℝ) ≤ _
    generalize d t = i; fin_cases i <;> norm_num
  path := fun j =>
    { σ_pos := by show (0 : ℝ) < 2; norm_num
      σ_ne_one := by show (2 : ℝ) ≠ 1; norm_num
      β_pos := by show (0 : ℝ) < 64 / 65; norm_num
      R_pos := fun t => by rw [wit_R]; norm_num
      k_lt_one := by norm_num
      bound := fun t => by
        rw [wit_R]
        show (64 / 65 : ℝ) * (65 / 64) ^ (1 - 2 : ℝ) ≤ _
        rw [show (1 - 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]; norm_num }

theorem wit_phi (d : ℕ → Fin 3) (j : Fin 3) (t : ℕ) : phi (blk witB (witPaths d)) j t = 64 / 65 := by
  refine (sOpt_const ((wit_hyp d).path j) (wit_R d) t).trans ?_
  show ((64 / 65 : ℝ) * (65 / 64) ^ (1 - 2 : ℝ)) ^ (1 / 2 : ℝ) = _
  rw [show (1 - 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one,
    show (64 / 65 * (65 / 64 : ℝ)⁻¹) = (64 / 65) ^ (2 : ℝ) by norm_num,
    ← Real.rpow_mul (by norm_num)]
  norm_num

/-- **Witness (PROVED, non-vacuity).** An owner who cannot work and two
workers. Every date is of one of three kinds, in any order `d`. The levy on
wages, the levy on capital income, the levy by labour share and compute
capacity all change with the kind of date. At kind `0` capacity binds and
its rent `21/64` is paid to claims. Capital is one at every date, claims add
up to it, and all of `HoursBlockProps` holds. The first worker works `1/20`,
`1/20` or `1/5` hours, output is `3/4`, `6` or `12`, and nobody's claims
ever change or go negative. -/
theorem join_witness (d : ℕ → Fin 3) :
    HReg witB ∧ PHyp witB (witPaths d) ((64 / 65) ^ 2) ∧
      IsBlockEq (blk witB (witPaths d)) (fun _ => 1 / 4) ∧
      (∀ t, Kp (blk witB (witPaths d)) (fun _ => 1 / 4) t = (witPaths d).K t) ∧
      HoursBlockProps witB (witPaths d) (fun _ => 1 / 4) ∧
      (∀ j t, Fj (blk witB (witPaths d)) (fun _ => 1 / 4) j t = ![1 / 5, 1 / 5, 3 / 5] j) ∧
      ∀ t, Yt witB (witPaths d) t = ![3 / 4, 6, 12] (d t) ∧
        rt witB (witPaths d) t = ![21 / 64, 0, 0] (d t) ∧
        nt witB (witPaths d) 1 t = ![1 / 20, 1 / 20, 1 / 5] (d t) := by
  have G := wit_hyp d
  have B := blk_hyp witB_reg G
  have hv : (1 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hB : ∀ t, Bt (blk witB (witPaths d)) (1 / 4) t = 64 / 65 := Bt_const B hv (wit_phi d)
  have hu : IsBlockEq (blk witB (witPaths d)) (fun _ => 1 / 4) :=
    ⟨fun _ => by norm_num, fun t => by rw [wit_a, hB]; norm_num⟩
  have hK : ∀ t, Kp (blk witB (witPaths d)) (fun _ => 1 / 4) t = 1 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      show Bt (blk witB (witPaths d)) (1 / 4) t * (1 / 4)
        * ((blk witB (witPaths d)).R t * Kp (blk witB (witPaths d)) (fun _ => 1 / 4) t / (1 / 4)) = 1
      rw [ih, hB, wit_R]; norm_num
  refine ⟨witB_reg, G, hu, hK, hours_join witB_reg G hu hK, fun j t => ?_, fun t =>
    ⟨(wit_market d t).1, (wit_market d t).2, ?_⟩⟩
  · have hpr : ∀ j t, pr (blk witB (witPaths d)) j t = (64 / 65) ^ t := fun j t => by
      unfold pr; simp only [wit_phi, prod_const, card_range]
    have hth : th (blk witB (witPaths d)) (1 / 4) j t = th0 (blk witB (witPaths d)) (1 / 4) j := by
      unfold th Mn
      simp only [hpr]
      rw [← sum_mul, th0_sum B, one_mul, mul_div_cancel_right₀ _ (by positivity)]
    unfold Fj Hw Om
    rw [hth, hK, wit_R]
    have hx : th0 (blk witB (witPaths d)) (1 / 4) j
        = ![1 / 5, 1 / 5, 3 / 5] j * (1 / 4) + (blk witB (witPaths d)).ℓ j * (1 - 1 / 4) := rfl
    rw [hx]
    ring
  · obtain ⟨-, -, -, h1, -, h3, -⟩ := market_witness
    have hn : ∀ i : Fin 3, hM witM 1 (![1 / 128, 16, 16] i) (![1 / 8, 15 / 64, 1 / 8] i) 1
        = ![1 / 20, 1 / 20, 1 / 5] i := by
      intro i; fin_cases i
      · obtain ⟨-, ⟨-, n2, -⟩, -⟩ := market_witness
        have hr : (1 / 8 : ℝ) < 1 - witM.P.α - witM.P.γ := by
          show _ < 1 - witP.α - witP.γ
          norm_num [witP]
        have a1 : 1 * hM witM 1 (1 / 128) (1 / 8) 1 = ell witM 1 * NM witM 1 (1 / 128) (1 / 8) :=
          ehours_share (mkt_reg witM_reg (by norm_num) (by norm_num) hr) one_pos 1
        have e1 : ell witM 1 = 1 / 5 := by unfold witM; rw [witH_ell]; rfl
        rw [e1, n2] at a1
        show hM witM 1 (1 / 128) (1 / 8) 1 = 1 / 20
        linarith
      · exact h3
      · exact h1
    exact hn (d t)

/-! ## NEGATIVE: capital that households do not choose to hold -/

/-- Constant paths: capital one, capacity `16`, and a levy of `1/8` on wages only. -/
noncomputable def negPaths : Paths :=
  ⟨fun _ => 1, fun _ => 16, fun _ => 1 / 8, fun _ => 0, fun _ => 0, fun _ => 0⟩

theorem neg_inc (t : ℕ) : capInc witB negPaths t = 7 / 2 ∧ netInc witB negPaths t = 3 / 4 := by
  obtain ⟨⟨-, -, y1, r1⟩, -⟩ := market_witness
  have h1 : Yt witB negPaths t = 12 := y1
  have h2 : rt witB negPaths t = 0 := r1
  unfold capInc netInc
  rw [h1, h2]
  constructor
  · show ((1 / 4 : ℝ) - 0) * 12 + (0 - 0) + (1 - 1 / 2) * 1 = _; norm_num
  · show ((1 - 1 / 4 - 1 / 2 - 1 / 8) / (1 + 1) - 0) * (12 : ℝ) = _; norm_num

theorem neg_R (t : ℕ) : (blk witB negPaths).R t = 7 / 2 := by
  show capInc witB negPaths t / 1 = _
  rw [(neg_inc t).1, div_one]

theorem neg_hyp : PHyp witB negPaths (128 / 455) where
  K_pos := fun _ => one_pos
  C_pos := fun _ => by show (0 : ℝ) < 16; norm_num
  τ_nonneg := fun _ => by show (0 : ℝ) ≤ 1 / 8; norm_num
  τ_lt := fun _ => by show (1 / 8 : ℝ) < 1 - 1 / 4 - 1 / 2; norm_num
  κ_lt := fun _ => by show (0 : ℝ) < 1 / 4; norm_num
  η_lt := fun _ => by show (0 : ℝ) < (1 - 1 / 4 - 1 / 2 - 1 / 8) / (1 + 1); norm_num
  levy_nonneg := fun _ => by show (0 : ℝ) ≤ 1 / 8 + 0 + 0; norm_num
  inv_nonneg := fun _ => le_rfl
  inv_le := fun _ => by
    obtain ⟨⟨-, -, -, r1⟩, -⟩ := market_witness
    exact r1.ge
  path := fun j =>
    { σ_pos := by show (0 : ℝ) < 2; norm_num
      σ_ne_one := by show (2 : ℝ) ≠ 1; norm_num
      β_pos := by show (0 : ℝ) < 64 / 65; norm_num
      R_pos := fun t => by rw [neg_R]; norm_num
      k_lt_one := by norm_num
      bound := fun t => by
        rw [neg_R]
        show (64 / 65 : ℝ) * (7 / 2) ^ (1 - 2 : ℝ) ≤ _
        rw [show (1 - 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]; norm_num }

/-- **NEGATIVE: drop only "claims add up to capital" in `hours_join`.** The
paths meet `PHyp`, start at the households' own capital, and the household
side has a solution. On every solution households choose to hold more than
the given capital at date one, so `HoursBlockProps` fails. Given paths are
an economy only once capital is matched. -/
theorem capital_not_held_NEGATIVE :
    HReg witB ∧ PHyp witB negPaths (128 / 455) ∧ negPaths.K 0 = witB.P.K0 ∧
      (∃ u, IsBlockEq (blk witB negPaths) u) ∧
      ∀ u, IsBlockEq (blk witB negPaths) u →
        negPaths.K 1 < Kp (blk witB negPaths) u 1 ∧ ¬ HoursBlockProps witB negPaths u := by
  have B := blk_hyp witB_reg neg_hyp
  refine ⟨witB_reg, neg_hyp, rfl, block_exists B, fun u hu => ?_⟩
  set q : ℝ := (64 / 65 * (7 / 2) ^ (1 - 2 : ℝ)) ^ (1 / 2 : ℝ) with hq
  have hφ : ∀ j t, phi (blk witB negPaths) j t = q := fun j t =>
    sOpt_const (neg_hyp.path j) neg_R t
  have ha : ∀ t, (blk witB negPaths).a t = 14 / 17 := fun t => by
    show capInc witB negPaths t / (capInc witB negPaths t + netInc witB negPaths t) = _
    rw [(neg_inc t).1, (neg_inc t).2]; norm_num
  have hu1 := u_const B hφ ha hu 1
  have h0 := (hu.1 0).1
  have hq1 : 1 / 2 < q := by
    rw [hq, show (1 - 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    calc (1 / 2 : ℝ) = (1 / 4) ^ (1 / 2 : ℝ) := by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ < _ := Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  have hK1 : Kp (blk witB negPaths) u 1 = q * (7 / 2) := by
    show Bt (blk witB negPaths) (u 0) 0 * u 1 * ((blk witB negPaths).R 0 * 1 / u 0) = _
    rw [hu1, Bt_const B (u0_mem hu) hφ, neg_R]
    field_simp
  have hgt : negPaths.K 1 < Kp (blk witB negPaths) u 1 := by
    rw [hK1]; show (1 : ℝ) < _; linarith
  refine ⟨hgt, fun hP => ?_⟩
  have h1 := (hP.2.1 1).2.1
  rw [claims_clear B hu 1] at h1
  exact hgt.ne' h1

end CompleteLoopHoursBlock

#print axioms CompleteLoopHoursBlock.joint_plan_best
#print axioms CompleteLoopHoursBlock.Yt_pos
#print axioms CompleteLoopHoursBlock.capInc_pos
#print axioms CompleteLoopHoursBlock.netInc_pos
#print axioms CompleteLoopHoursBlock.blk_hyp
#print axioms CompleteLoopHoursBlock.reg_at
#print axioms CompleteLoopHoursBlock.pay_eq
#print axioms CompleteLoopHoursBlock.cost_eq
#print axioms CompleteLoopHoursBlock.share_netInc
#print axioms CompleteLoopHoursBlock.wage_levy
#print axioms CompleteLoopHoursBlock.res_wage
#print axioms CompleteLoopHoursBlock.hours_join
#print axioms CompleteLoopHoursBlock.join_exists
#print axioms CompleteLoopHoursBlock.join_no_borrowing
#print axioms CompleteLoopHoursBlock.YM_chain
#print axioms CompleteLoopHoursBlock.hours_chain_is_join
#print axioms CompleteLoopHoursBlock.sOpt_const
#print axioms CompleteLoopHoursBlock.Bt_const
#print axioms CompleteLoopHoursBlock.u_const
#print axioms CompleteLoopHoursBlock.witB_reg
#print axioms CompleteLoopHoursBlock.wit_market
#print axioms CompleteLoopHoursBlock.wit_inc
#print axioms CompleteLoopHoursBlock.wit_R
#print axioms CompleteLoopHoursBlock.wit_a
#print axioms CompleteLoopHoursBlock.wit_hyp
#print axioms CompleteLoopHoursBlock.wit_phi
#print axioms CompleteLoopHoursBlock.join_witness
#print axioms CompleteLoopHoursBlock.neg_inc
#print axioms CompleteLoopHoursBlock.neg_R
#print axioms CompleteLoopHoursBlock.neg_hyp
#print axioms CompleteLoopHoursBlock.capital_not_held_NEGATIVE
