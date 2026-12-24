import SustainablePayout

/-! Stage 802: joining the fund voluntarily, in the steady state.

**Status: PROVED.**

801 chooses the payout share `ρ`; the inflow `I` was given. Here `I = S + D`, with `S = Σ τ_h` the members'
contributions per date and `D ≥ 0` the dividend from the production tranche (788). Member `h` holds the fund share
`ω_h` (payout) and the claim share `θ_h` (its part of the claims paid), with `Σ ω = Σ θ = 1`. `κ` is the realised
claims share of the post-payout fund (at most the cap of 787). At the steady fund `B* = I / q` of 801:

(i)   `total_recv`, `pass_through`: the members together receive payout plus claims `q B* = I = S + D` per date.
      The fund creates nothing and destroys nothing: it passes the contributions back with the dividend.
(ii)  `fair_recv`: under FAIR shares, `ω_h = θ_h = τ_h / S`, member `h` receives `τ_h + τ_h D / S`.
(iii) `fair_voluntary`: so with `D ≥ 0` every member receives at least its contribution (joining is voluntary),
      and with `D > 0` every contributing member gains strictly.
(iv)  `unfair_loses`: sharp. With no dividend (`D = 0`), payout shares fair (`ω_h = τ_h / S`) but claim shares
      `θ` different from `ω`, and claims actually paid (`κ (1 − ρ) B* > 0`), some member receives strictly LESS
      than it contributes. Without a dividend, fair claim shares are needed for everyone to join.

Sharp: steady state only (the transition is 801 (ii)); `θ` is an expected claim share, taken as given here (how
claims are judged is 790, 793); the dividend `D` is given, not yet derived from the tranche (later stages). -/
noncomputable section
open scoped BigOperators
open Finset

namespace FairShares
open SustainablePayout

variable {H : Type*} [Fintype H]

/-- Member `h`'s receipts per date at fund balance `B`. -/
def recv (ω θ : H → ℝ) (κ ρ B : ℝ) (h : H) : ℝ := ω h * (ρ * B) + θ h * (κ * (1 - ρ) * B)

theorem total_recv {ω θ : H → ℝ} (hω : ∑ h, ω h = 1) (hθ : ∑ h, θ h = 1) (κ ρ B : ℝ) :
    ∑ h, recv ω θ κ ρ B h = (κ + ρ * (1 - κ)) * B := by
  unfold recv
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, hω, hθ]
  ring

/-- (i) The fund passes through its inflow. -/
theorem pass_through {ω θ : H → ℝ} (hω : ∑ h, ω h = 1) (hθ : ∑ h, θ h = 1) {κ ρ I : ℝ} (hκ0 : 0 < κ)
    (hκ1 : κ < 1) (hρ : 0 ≤ ρ) : ∑ h, recv ω θ κ ρ (fund κ I ρ) h = I := by
  rw [total_recv hω hθ]
  exact den_mul_fund hκ0 hκ1 hρ

/-- (ii) Receipts under fair shares. -/
theorem fair_recv {τ : H → ℝ} {D κ ρ : ℝ} (hS : 0 < ∑ k, τ k) (hκ0 : 0 < κ) (hκ1 : κ < 1) (hρ : 0 ≤ ρ)
    (h : H) :
    recv (fun k => τ k / ∑ j, τ j) (fun k => τ k / ∑ j, τ j) κ ρ (fund κ (∑ j, τ j + D) ρ) h
      = τ h + τ h * D / ∑ j, τ j := by
  set S := ∑ j, τ j
  set F := fund κ (S + D) ρ
  have hq : (κ + ρ * (1 - κ)) * F = S + D := den_mul_fund hκ0 hκ1 hρ
  show τ h / S * (ρ * F) + τ h / S * (κ * (1 - ρ) * F) = τ h + τ h * D / S
  have e : τ h / S * (ρ * F) + τ h / S * (κ * (1 - ρ) * F) = τ h / S * ((κ + ρ * (1 - κ)) * F) := by ring
  rw [e, hq, mul_add, div_mul_cancel₀ _ hS.ne']
  ring

/-- (iii) Joining is voluntary under fair shares; strictly so with a dividend. -/
theorem fair_voluntary {τ : H → ℝ} {D κ ρ : ℝ} (hS : 0 < ∑ k, τ k) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hρ : 0 ≤ ρ) (hD : 0 ≤ D) (h : H) (hτ : 0 ≤ τ h) :
    τ h ≤ recv (fun k => τ k / ∑ j, τ j) (fun k => τ k / ∑ j, τ j) κ ρ (fund κ (∑ j, τ j + D) ρ) h ∧
    (0 < D → 0 < τ h →
      τ h < recv (fun k => τ k / ∑ j, τ j) (fun k => τ k / ∑ j, τ j) κ ρ (fund κ (∑ j, τ j + D) ρ) h) := by
  rw [fair_recv hS hκ0 hκ1 hρ]
  refine ⟨by have := div_nonneg (mul_nonneg hτ hD) hS.le; linarith, fun hD' hτ' => ?_⟩
  have := div_pos (mul_pos hτ' hD') hS
  linarith

/-- (iv) Without a dividend, unfair claim shares make some member lose. -/
theorem unfair_loses {τ θ : H → ℝ} {κ ρ : ℝ} (hS : 0 < ∑ k, τ k) (hθ : ∑ h, θ h = 1) (hκ0 : 0 < κ)
    (hκ1 : κ < 1) (hρ : 0 ≤ ρ) (hpaid : 0 < κ * (1 - ρ) * fund κ (∑ j, τ j) ρ)
    (hne : ∃ h, θ h ≠ τ h / ∑ j, τ j) :
    ∃ h, recv (fun k => τ k / ∑ j, τ j) θ κ ρ (fund κ (∑ j, τ j) ρ) h < τ h := by
  set S := ∑ j, τ j
  set F := fund κ S ρ
  set ω : H → ℝ := fun k => τ k / S
  have hq : (κ + ρ * (1 - κ)) * F = S := den_mul_fund hκ0 hκ1 hρ
  -- receipts minus contribution
  have hgap : ∀ h, recv ω θ κ ρ F h - τ h = (θ h - ω h) * (κ * (1 - ρ) * F) := by
    intro h
    have hτ : τ h = ω h * S := (div_mul_cancel₀ (τ h) hS.ne').symm
    unfold recv; rw [hτ, ← hq]; ring
  have hω1 : ∑ h, ω h = 1 := by
    show ∑ h, τ h / S = 1
    rw [← sum_div]; exact div_self hS.ne'
  have hsum : ∑ h, (θ h - ω h) = 0 := by rw [sum_sub_distrib, hθ, hω1, sub_self]
  by_contra hall
  push Not at hall
  have hnn : ∀ h ∈ (univ : Finset H), 0 ≤ θ h - ω h := by
    intro h _
    have h1 := hgap h
    have h2 := hall h
    by_contra hlt
    push Not at hlt
    have : (θ h - ω h) * (κ * (1 - ρ) * F) < 0 := mul_neg_of_neg_of_pos hlt hpaid
    linarith
  have hz := (sum_eq_zero_iff_of_nonneg hnn).1 hsum
  obtain ⟨h, hh⟩ := hne
  exact hh (sub_eq_zero.1 (hz h (mem_univ _)))

/-! ### Concrete witness and NEGATIVE (backfill) -/

/-- Witness: headline components `pass_through` (i) and `fair_voluntary` (iii)
applied by name. Two members (`Fin 2`) contribute `τ = (1, 3)`, the dividend
is `D = 2`, the claims share is `κ = 1 / 4` and the payout share is
`ρ = 1 / 2`; pass-through uses equal payout and claim shares `1 / 2`, and
member `0` under fair shares receives at least its contribution `1`, strictly
more since `D > 0`. -/
theorem witness_802 :
    (∑ h : Fin 2, recv (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun _ : Fin 2 => (1 / 2 : ℝ))
        (1 / 4) (1 / 2)
        (SustainablePayout.fund (1 / 4) ((4 : ℝ) + 2) (1 / 2)) h = (4 : ℝ) + 2) ∧
      (fun h : Fin 2 => if h = 0 then (1 : ℝ) else 3) 0 ≤
        recv (fun k : Fin 2 =>
            (fun h : Fin 2 => if h = 0 then (1 : ℝ) else 3) k /
              ∑ j : Fin 2, (fun h : Fin 2 => if h = 0 then (1 : ℝ) else 3) j)
          (fun k : Fin 2 =>
            (fun h : Fin 2 => if h = 0 then (1 : ℝ) else 3) k /
              ∑ j : Fin 2, (fun h : Fin 2 => if h = 0 then (1 : ℝ) else 3) j)
          (1 / 4) (1 / 2)
          (SustainablePayout.fund (1 / 4)
            (∑ j : Fin 2, (fun h : Fin 2 => if h = 0 then (1 : ℝ) else 3) j + 2)
            (1 / 2)) 0 ∧
      ((0 : ℝ) < 2 → 0 < (fun h : Fin 2 => if h = 0 then (1 : ℝ) else 3) 0 →
        (fun h : Fin 2 => if h = 0 then (1 : ℝ) else 3) 0 <
          recv (fun k : Fin 2 =>
              (fun h : Fin 2 => if h = 0 then (1 : ℝ) else 3) k /
                ∑ j : Fin 2, (fun h : Fin 2 => if h = 0 then (1 : ℝ) else 3) j)
            (fun k : Fin 2 =>
              (fun h : Fin 2 => if h = 0 then (1 : ℝ) else 3) k /
                ∑ j : Fin 2, (fun h : Fin 2 => if h = 0 then (1 : ℝ) else 3) j)
            (1 / 4) (1 / 2)
            (SustainablePayout.fund (1 / 4)
              (∑ j : Fin 2, (fun h : Fin 2 => if h = 0 then (1 : ℝ) else 3) j + 2)
              (1 / 2)) 0) := by
  have hS : (0 : ℝ) < ∑ k : Fin 2, (fun h : Fin 2 => if h = 0 then (1 : ℝ) else 3) k := by
    norm_num [Fin.sum_univ_two]
  have hshare : ∑ h : Fin 2, (fun _ : Fin 2 => (1 / 2 : ℝ)) h = 1 := by
    norm_num [Fin.sum_univ_two]
  refine ⟨pass_through (ω := fun _ : Fin 2 => (1 / 2 : ℝ))
      (θ := fun _ : Fin 2 => (1 / 2 : ℝ)) (κ := 1 / 4) (ρ := 1 / 2) (I := (4 : ℝ) + 2)
      hshare hshare (by norm_num) (by norm_num) (by norm_num), ?_⟩
  exact fair_voluntary (τ := fun h : Fin 2 => if h = 0 then (1 : ℝ) else 3)
    (D := 2) (κ := 1 / 4) (ρ := 1 / 2) hS (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (0 : Fin 2) (by norm_num)

/-- NEGATIVE: same two members, contributions `τ = (1, 3)`, claims share
`κ = 1 / 4` and payout share `ρ = 1 / 2`, but the dividend is `D = -2`,
dropping `fair_voluntary`'s named hypothesis `hD` (`0 ≤ D`). Member `0` then
receives `1 + 1 * (-2) / 4 = 1 / 2` under fair shares, strictly less than its
contribution `1`. -/
theorem negative_802_drop_hD :
    ¬ (fun h : Fin 2 => if h = 0 then (1 : ℝ) else 3) 0 ≤
      recv (fun k : Fin 2 =>
          (fun h : Fin 2 => if h = 0 then (1 : ℝ) else 3) k /
            ∑ j : Fin 2, (fun h : Fin 2 => if h = 0 then (1 : ℝ) else 3) j)
        (fun k : Fin 2 =>
          (fun h : Fin 2 => if h = 0 then (1 : ℝ) else 3) k /
            ∑ j : Fin 2, (fun h : Fin 2 => if h = 0 then (1 : ℝ) else 3) j)
        (1 / 4) (1 / 2)
        (SustainablePayout.fund (1 / 4)
          (∑ j : Fin 2, (fun h : Fin 2 => if h = 0 then (1 : ℝ) else 3) j + (-2))
          (1 / 2)) 0 := by
  have hS : (0 : ℝ) < ∑ k : Fin 2, (fun h : Fin 2 => if h = 0 then (1 : ℝ) else 3) k := by
    norm_num [Fin.sum_univ_two]
  rw [fair_recv (τ := fun h : Fin 2 => if h = 0 then (1 : ℝ) else 3)
    (D := -2) (κ := 1 / 4) (ρ := 1 / 2) hS (by norm_num) (by norm_num) (by norm_num)
    (0 : Fin 2)]
  norm_num [Fin.sum_univ_two]

#print axioms FairShares.witness_802
#print axioms FairShares.negative_802_drop_hD
#print axioms FairShares.pass_through
#print axioms FairShares.fair_recv
#print axioms FairShares.fair_voluntary
#print axioms FairShares.unfair_loses

end FairShares
