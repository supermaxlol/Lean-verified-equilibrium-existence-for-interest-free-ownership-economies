import Lifecycle
import Restructuring

/-! Stage 538: escrow and wind-down inside one period's accounts.

Stage 530 has the steps of a period (deposit, release, spend, settle). Stage 529 has the wind-down of a failed firm.
Here a failed project's remaining firm cash is wound down inside stage 530's accounts: outside claims are paid
into the expense bucket `x` (suppliers, workers), and the rest goes to households by ownership share.

(i) `wind_total`: winding down keeps the period total `∑h + ∑e + f + x`.
(ii) `wind_ok`: winding down keeps every balance nonnegative.
(iii) `fail_total`: a period that ends in wind-down keeps the total (no revenue, nothing created or lost).
(iv) `success_total`: a period that ends in settlement raises the total by exactly the revenue (stage 530).
(v) `owners_last`: in a wind-down where assets fall short of claims, households receive nothing back.

Status: PROVED at the level of the period accounts. Stage 543 (`CycleEmbed`) embeds the settle step into stage
524's equilibrium; the wind-down branch needs project failure in stage 524 and remains OPEN. -/
noncomputable section
open scoped BigOperators

namespace CycleLifecycle
open Lifecycle Restructuring

variable {H I : Type*} [Fintype H] [Fintype I]

/-- Wind down the firm: claims `c` go to the expense bucket, the rest to households by shares `σ`. -/
def wind (c : I → ℝ) (σ : H → ℝ) (s : St H) : St H :=
  { h := fun i => s.h i + own s.f c σ i, e := s.e, f := 0, x := s.x + ∑ i, pay s.f c i }

/-- (i) Winding down keeps the total. -/
theorem wind_total {c : I → ℝ} (hc : ∀ i, 0 ≤ c i) {σ : H → ℝ} (hσ : ∑ i, σ i = 1) {s : St H}
    (hf : 0 ≤ s.f) : total (wind c σ s) = total s := by
  have hp := paid_sum hf hc hσ
  unfold total wind
  simp only [Finset.sum_add_distrib]
  linarith

omit [Fintype H] in
/-- (ii) Winding down keeps balances nonnegative. -/
theorem wind_ok {c : I → ℝ} (hc : ∀ i, 0 ≤ c i) {σ : H → ℝ} (hσ : ∀ i, 0 ≤ σ i) {s : St H}
    (hs : Ok s) : Ok (wind c σ s) := by
  obtain ⟨hpay, hown⟩ := limited hs.2.2.1 hc hσ
  exact ⟨fun i => add_nonneg (hs.1 i) (hown i), hs.2.1, le_rfl,
    add_nonneg hs.2.2.2 (Finset.sum_nonneg fun i _ => hpay i)⟩

/-- (iii) A failed period keeps the total. -/
theorem fail_total {c : I → ℝ} (hc : ∀ i, 0 ≤ c i) {σ : H → ℝ} (hσ : ∑ i, σ i = 1) (d : H → ℝ)
    {q : ℝ} {s : St H} (hf : 0 ≤ (spend q (release true (deposit d s))).f) :
    total (wind c σ (spend q (release true (deposit d s)))) = total s := by
  rw [wind_total hc hσ hf, spend_conserves, release_conserves, deposit_conserves]

/-- (iv) A successful period raises the total by the revenue. -/
theorem success_total {σ : H → ℝ} (hσ : ∑ i, σ i = 1) (d : H → ℝ) (q r : ℝ) (s : St H) :
    total (settle σ r (spend q (release true (deposit d s)))) = total s + r :=
  cycle_total hσ d true q r s

omit [Fintype H] in
/-- (v) Households get nothing back when assets fall short of claims. -/
theorem owners_last {c : I → ℝ} {σ : H → ℝ} {s : St H} (h : s.f < C c) (i : H) :
    (wind c σ s).h i = s.h i := by
  simp only [wind, claims_first i h, add_zero]

/-- Witness: claims `3, 4`, owner shares `1/4, 3/4`, household cash `1, 2`,
firm cash `10`, expenses `1`; `wind_total` applies to the wind-down. -/
theorem wind_total_witness :
    ∃ (c : Fin 2 → ℝ) (σ : Fin 2 → ℝ) (s : Lifecycle.St (Fin 2)),
      (∀ i, 0 ≤ c i) ∧ (∑ i, σ i = 1) ∧ 0 ≤ s.f ∧
      Lifecycle.total (wind c σ s) = Lifecycle.total s := by
  exact ⟨![3, 4], ![1 / 4, 3 / 4],
    { h := ![1, 2], e := ![0, 0], f := 10, x := 1 },
    fun i => by fin_cases i <;> norm_num,
    by simp [Fin.sum_univ_two]; norm_num, by norm_num,
    wind_total (fun i => by fin_cases i <;> norm_num)
      (by simp [Fin.sum_univ_two]; norm_num) (by norm_num)⟩

/-- NEGATIVE: dropping the named hypothesis `hσ` (shares sum to one) by
giving both owners share `1` in the same wind-down, the total rises from
`14` to `17`, so the conclusion of `wind_total` fails. -/
theorem wind_total_NEGATIVE :
    ∃ (c : Fin 2 → ℝ) (σ : Fin 2 → ℝ) (s : Lifecycle.St (Fin 2)),
      (∀ i, 0 ≤ c i) ∧ ¬ (∑ i, σ i = 1) ∧ 0 ≤ s.f ∧
      ¬ Lifecycle.total (wind c σ s) = Lifecycle.total s := by
  refine ⟨![3, 4], ![1, 1],
    { h := ![1, 2], e := ![0, 0], f := 10, x := 1 },
    fun i => by fin_cases i <;> norm_num, ?_, by norm_num, ?_⟩ <;>
    norm_num [Lifecycle.total, wind, Restructuring.own, Restructuring.pay,
      Restructuring.frac, Restructuring.C, Restructuring.rest, Fin.sum_univ_two]

end CycleLifecycle

end

#print axioms CycleLifecycle.wind_total
#print axioms CycleLifecycle.wind_ok
#print axioms CycleLifecycle.fail_total
#print axioms CycleLifecycle.owners_last
#print axioms CycleLifecycle.wind_total_witness
#print axioms CycleLifecycle.wind_total_NEGATIVE
