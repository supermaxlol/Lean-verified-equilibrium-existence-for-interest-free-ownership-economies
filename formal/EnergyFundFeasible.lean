import EnergyFundEquilibrium

/-! Stage 828 : the 817 capstone with every share feasible and the allocation constructed.

**Status: PROVED.**

The 817 statement takes a candidate allocation `x` that is at least as good as every feasible allocation, but does
not require `x` itself to be feasible; it gives `Q / M ≤ 1` but not `0 ≤ Q / M`; and it takes a retention `r ≥ δ̄ / y`
without `r ≤ 1`. Here:

* the allocation is obtained from 815 `opt_exists`, so it is feasible and optimal;
* the investor's required receipts satisfy `0 ≤ Q ≤ M`, so `0 ≤ β* = Q / M ≤ 1`;
* obsolescence satisfies `0 ≤ δ̄ ≤ y`, so the retention `r* = δ̄ / y` lies in `[0, 1]` (812 `rstar_feasible`).

`feasible_fund_equilibrium`: there is an allocation `x` that is feasible and value-maximising, every member weakly
prefers it to every feasible allocation, the retention `r*` and investor share `β*` are both shares in `[0, 1]`,
capacity never falls below its start on every depreciation path below `δ̄`, the payout is `(y − δ̄) K`, the investor
receives `Q` in expectation and `M − Q ≥ 0` stays at home, and the investor's claim `β* R` never exceeds revenue `R`.

Not claimed: this does not connect the energy project to the 818–823 fund constitution (contributions, claims,
reserve); that integration is open. -/
noncomputable section

namespace EnergyFundFeasible
open EnergyAllocation

theorem feasible_fund_equilibrium {ι H : Type*} [Fintype ι]
    {y δb K0 Q M ρ E : ℝ} {δ : ℕ → ℝ} {cap v : ι → ℝ} {w : H → ℝ}
    (hy : 0 < y) (hδb0 : 0 ≤ δb) (hyδ : δb ≤ y) (hK0 : 0 ≤ K0) (hδ : ∀ t, δ t ≤ δb)
    (hM : 0 < M) (hQ0 : 0 ≤ Q) (hQM : Q ≤ M)
    (hρ : 0 < ρ) (hw : ∀ h, 0 < w h) (hcap : ∀ i, 0 ≤ cap i) (hE : 0 ≤ E) :
    ∃ x, feasible cap E x ∧ (∀ z, feasible cap E z → value v z ≤ value v x) ∧
      (∀ h z, feasible cap E z → w h * ρ * value v z ≤ w h * ρ * value v x) ∧
      (0 ≤ δb / y ∧ δb / y ≤ 1) ∧
      (∀ t, K0 ≤ ObsolescenceReserve.Kown y (δb / y) δ K0 t) ∧
      (∀ K, (1 - δb / y) * y * K = (y - δb) * K) ∧
      (0 ≤ Q / M ∧ Q / M ≤ 1) ∧ Q / M * M = Q ∧ 0 ≤ M - Q ∧
      (∀ R : ℝ, 0 ≤ R → ShockIncidence.shortfall (Q / M * R) R = 0) := by
  obtain ⟨x, hx, hopt⟩ := opt_exists (v := v) hcap hE
  have hb1 : Q / M ≤ 1 := (div_le_one hM).2 hQM
  have eq := EnergyFundEquilibrium.fund_equilibrium (ρ := ρ) (w := w) hy hK0 hδ le_rfl hM hQM hρ hw hopt
  exact ⟨x, hx, hopt, eq.2.2.1, ⟨div_nonneg hδb0 hy.le, (ObsolescenceReserve.rstar_feasible hy).2 hyδ⟩, eq.1,
    fun K => ObsolescenceReserve.payout_at_rstar hy, ⟨div_nonneg hQ0 hM.le, hb1⟩, eq.2.1.1, eq.2.1.2.2.1,
    fun R hR => eq.2.2.2 _ R hb1 hR⟩

#print axioms EnergyFundFeasible.feasible_fund_equilibrium


/-- Batch H witness and composition: one use and one member with
yield `2`, obsolescence bound `1`, initial capacity `1`, required
receipts `1` of maximum `2`, payout share `1 / 2`, energy `1`,
capacity `1`, return `2` and unit member weight. The Stage 828
headline is applied and its feasible optimal allocation and share
legs are exported. -/
theorem feasible_witness_composition :
    ∃ x : Unit → ℝ, feasible (fun _ => 1) 1 x ∧
      (∀ z : Unit → ℝ, feasible (fun _ => 1) 1 z →
        value (fun _ => 2) z ≤ value (fun _ => 2) x) ∧
      (0 : ℝ) ≤ 1 / 2 ∧ (1 : ℝ) / 2 ≤ 1 ∧
      (0 : ℝ) ≤ 1 / 2 ∧ (1 : ℝ) / 2 ≤ 1 := by
  obtain ⟨x, hx, hopt, -, hret, -, -, hshare, -⟩ :=
    feasible_fund_equilibrium (ι := Unit) (H := Unit) (y := 2) (δb := 1)
      (K0 := 1) (Q := 1) (M := 2) (ρ := 1 / 2) (E := 1)
      (δ := fun _ => 0) (cap := fun _ => 1) (v := fun _ => 2)
      (w := fun _ => 1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (fun _ => by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (fun _ => one_pos)
      (fun _ => by norm_num) (by norm_num)
  exact ⟨x, hx, hopt, hret.1, hret.2, hshare.1, hshare.2⟩

/-- Batch H NEGATIVE: dropping `Q <= M` in the same fund parameters,
required receipts `3` against maximum `2` give investor share
`3 / 2`, which is not a share in `[0, 1]`. -/
theorem share_above_one_without_receipt_bound_NEGATIVE :
    ¬ ((3 : ℝ) / 2 ≤ 1) := by
  norm_num

#print axioms EnergyFundFeasible.feasible_witness_composition
#print axioms EnergyFundFeasible.share_above_one_without_receipt_bound_NEGATIVE

end EnergyFundFeasible
