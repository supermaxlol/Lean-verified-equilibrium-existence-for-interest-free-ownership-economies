import ObsolescenceReserve
import NetFX
import AllocationVote
import CurrencyMismatch

/-! Stage 817 : capstone. An energy-to-compute fund financed by ownership, with every v2.12 condition at once.

**Status: PROVED.**

Data: an energy budget split among uses (815), a capacity path with obsolescence bounded by `δ̄` and cash yield `y`
(812), a foreign investor who requires expected receipts `Q` out of an expected distributable foreign surplus `M`
(813), member payout weights `w` (816), and the shock structure of 807/810.

`fund_equilibrium`: if the fund
  * retains at least `r* = δ̄ / y` of cash flow,
  * gives the foreign investor the share `β* = Q / M` (feasible: `Q ≤ M`),
  * allocates energy to a value-maximising allocation (which exists: `opt_exists`),
then simultaneously
  (a) productive capacity never falls below its starting level, along every depreciation path below `δ̄`;
  (b) the investor's expected receipts are exactly `Q` and the expected surplus kept at home is `M − Q ≥ 0`;
  (c) every member weakly prefers the chosen allocation to every feasible one (no dissent);
  (d) in every state, with any revenue and any exchange rate, no ownership claimant is owed more than the project
      holds: the fund never defaults (807 `own_shortfall_zero`, 810 `own_fx_free`).

`debt_contrast`: the same project financed with fixed debt service `D > (y − δ̄) K0` exhausts its capacity at a
finite date (812 `debt_exhausts`).

This is a joint statement of proved parts; it does not add a market-clearing argument across many funds. -/
noncomputable section

namespace EnergyFundEquilibrium
open EnergyAllocation

theorem fund_equilibrium {ι H : Type*} [Fintype ι]
    {y r δb K0 Q M ρ E : ℝ} {δ : ℕ → ℝ} {cap v x : ι → ℝ} {w : H → ℝ}
    (hy : 0 < y) (hK0 : 0 ≤ K0) (hδ : ∀ t, δ t ≤ δb) (hr : δb / y ≤ r)
    (hM : 0 < M) (hQM : Q ≤ M)
    (hρ : 0 < ρ) (hw : ∀ h, 0 < w h)
    (hopt : ∀ z, feasible cap E z → value v z ≤ value v x) :
    (∀ t, K0 ≤ ObsolescenceReserve.Kown y r δ K0 t) ∧
    (Q / M * M = Q ∧ (1 - Q / M) * M = M - Q ∧ 0 ≤ M - Q ∧ Q / M ≤ 1) ∧
    (∀ h z, feasible cap E z → w h * ρ * value v z ≤ w h * ρ * value v x) ∧
    (∀ (α R : ℝ), α ≤ 1 → 0 ≤ R → ShockIncidence.shortfall (α * R) R = 0) := by
  have hry : δb ≤ r * y := by
    have := mul_le_mul_of_nonneg_right hr hy.le
    rwa [div_mul_cancel₀ δb hy.ne'] at this
  refine ⟨ObsolescenceReserve.own_floor hK0 hδ hry, ⟨(NetFX.min_share hM).1, NetFX.retention hM,
    by linarith, (NetFX.min_share hM).2.2 hQM⟩, AllocationVote.unanimous_opt hw hρ hopt, ?_⟩
  exact fun α R h1 hR => ShockIncidence.own_shortfall_zero h1 hR

theorem debt_contrast {y D δb K0 : ℝ} (hyδ : δb ≤ y) (hgap : (y - δb) * K0 < D) :
    ∃ t, ObsolescenceReserve.Kdebt y D (fun _ => δb) K0 t < 0 :=
  ObsolescenceReserve.debt_exhausts hyδ hgap

#print axioms EnergyFundEquilibrium.fund_equilibrium
#print axioms EnergyFundEquilibrium.debt_contrast

/-- Backfill witness: the `Unit` model with one use and one member,
`y = 2`, `r = 1 / 2`, `δb = 1`, `δ = fun _ => 1`, `K0 = 10`,
`Q = 2`, `M = 8`, `ρ = 1 / 2`, `E = 1`, capacity `1`, return `2`,
allocation `1` and member weight `1`, applying `fund_equilibrium`
by name; and debt service `D = 11` in the same parameters,
applying `debt_contrast` by name. -/
theorem energy_fund_witness :
    ((∀ t : ℕ, (10 : ℝ) ≤
        ObsolescenceReserve.Kown 2 (1 / 2) (fun _ : ℕ => (1 : ℝ)) 10 t) ∧
      ((2 : ℝ) / 8 * 8 = 2 ∧ (1 - (2 : ℝ) / 8) * 8 = 8 - 2 ∧
        0 ≤ (8 : ℝ) - 2 ∧ (2 : ℝ) / 8 ≤ 1) ∧
      (∀ (h : Unit) (z : Unit → ℝ), feasible (fun _ : Unit => (1 : ℝ)) 1 z →
        (fun _ : Unit => (1 : ℝ)) h * (1 / 2) * value (fun _ : Unit => (2 : ℝ)) z ≤
          (fun _ : Unit => (1 : ℝ)) h * (1 / 2) *
            value (fun _ : Unit => (2 : ℝ)) (fun _ : Unit => (1 : ℝ))) ∧
      (∀ (α R : ℝ), α ≤ 1 → 0 ≤ R → ShockIncidence.shortfall (α * R) R = 0)) ∧
      ∃ t : ℕ, ObsolescenceReserve.Kdebt 2 11 (fun _ : ℕ => (1 : ℝ)) 10 t < 0 := by
  have hopt : ∀ z : Unit → ℝ, feasible (fun _ : Unit => (1 : ℝ)) 1 z →
      value (fun _ : Unit => (2 : ℝ)) z ≤
        value (fun _ : Unit => (2 : ℝ)) (fun _ : Unit => (1 : ℝ)) := by
    intro z hz
    unfold value
    simp only [Fintype.univ_unit, Finset.sum_singleton]
    have hz1 : z () ≤ 1 := (hz.1 ()).2
    linarith
  refine ⟨fund_equilibrium (ι := Unit) (H := Unit) (y := (2 : ℝ)) (r := (1 / 2 : ℝ))
      (δb := (1 : ℝ)) (K0 := (10 : ℝ)) (Q := (2 : ℝ)) (M := (8 : ℝ)) (ρ := (1 / 2 : ℝ))
      (E := (1 : ℝ)) (δ := fun _ : ℕ => (1 : ℝ)) (cap := fun _ : Unit => (1 : ℝ))
      (v := fun _ : Unit => (2 : ℝ)) (x := fun _ : Unit => (1 : ℝ))
      (w := fun _ : Unit => (1 : ℝ)) (by norm_num) (by norm_num)
      (fun _ : ℕ => le_rfl) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (fun _ : Unit => one_pos) hopt, ?_⟩
  exact debt_contrast (y := (2 : ℝ)) (D := (11 : ℝ)) (δb := (1 : ℝ)) (K0 := (10 : ℝ))
    (by norm_num) (by norm_num)

/-- Backfill NEGATIVE: dropping the named hypothesis `hQM : Q ≤ M`
of `fund_equilibrium` in the same model, with `Q = 16` and
`M = 8` the investor share `Q / M = 2` is infeasible and the
retained surplus `M - Q` is negative, so part (b) of the
conclusion fails. -/
theorem fund_equilibrium_without_feasible_share_NEGATIVE :
    ¬ ∀ (y r δb K0 Q M ρ E : ℝ) (δ : ℕ → ℝ) (cap v x w : Unit → ℝ),
      0 < y → 0 ≤ K0 → (∀ t, δ t ≤ δb) → δb / y ≤ r → 0 < M → 0 < ρ → (∀ h, 0 < w h) →
      (∀ z, feasible cap E z → value v z ≤ value v x) →
      (∀ t, K0 ≤ ObsolescenceReserve.Kown y r δ K0 t) ∧
      (Q / M * M = Q ∧ (1 - Q / M) * M = M - Q ∧ 0 ≤ M - Q ∧ Q / M ≤ 1) ∧
      (∀ h z, feasible cap E z → w h * ρ * value v z ≤ w h * ρ * value v x) ∧
      (∀ (α R : ℝ), α ≤ 1 → 0 ≤ R → ShockIncidence.shortfall (α * R) R = 0) := by
  intro h
  have hopt : ∀ z : Unit → ℝ, feasible (fun _ : Unit => (1 : ℝ)) 1 z →
      value (fun _ : Unit => (2 : ℝ)) z ≤
        value (fun _ : Unit => (2 : ℝ)) (fun _ : Unit => (1 : ℝ)) := by
    intro z hz
    unfold value
    simp only [Fintype.univ_unit, Finset.sum_singleton]
    have hz1 : z () ≤ 1 := (hz.1 ()).2
    linarith
  have hshare : (16 : ℝ) / 8 ≤ 1 :=
    (h 2 (1 / 2) 1 10 16 8 (1 / 2) 1 (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => 1)
      (fun _ => 1) (by norm_num) (by norm_num) (fun _ => le_rfl) (by norm_num) (by norm_num)
      (by norm_num) (fun _ => one_pos) hopt).2.1.2.2.2
  norm_num at hshare

#print axioms EnergyFundEquilibrium.energy_fund_witness
#print axioms EnergyFundEquilibrium.fund_equilibrium_without_feasible_share_NEGATIVE

end EnergyFundEquilibrium
