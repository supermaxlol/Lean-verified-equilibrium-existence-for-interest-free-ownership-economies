import CycleEmbed

/-! Stage 552: success and failure in one period's accounts.

Stage 543 embeds the settle step into stage 524; stage 538 has the wind-down. Here each state `s` is marked as success
or failure, and the period ends with settlement in successful states and wind-down in failed ones, using the same
ownership shares.

(i) `period_total`: in every state the account total rises by the revenue if the project succeeds and is unchanged if
    it fails: nothing is created or lost in failure.
(ii) `period_ok`: on failure, every balance stays nonnegative: owners never owe more than they put in.
(iii) `owners_absorb`: on failure with assets short of outside claims, owners receive nothing back; the loss falls on
      owners first, and no household holds a claim fixed regardless of the outcome.
(iv) `xperiod_branch`: with stage 524's ownership shares (in proportion to final incomes), (i) holds state by state.

Status: PROVED as accounting. Stage 556 (`FailurePricing`) gives a one-project equilibrium that prices failure;
embedding failure pricing into stage 524 remains OPEN. -/
noncomputable section
open scoped BigOperators
open scoped Classical

namespace FailureBranch
open Lifecycle Restructuring CycleLifecycle

variable {H I : Type*} [Fintype H] [Fintype I]

/-- One period ending in settlement (success) or wind-down (failure). -/
def period (good : Bool) (c : I → ℝ) (σ : H → ℝ) (d : H → ℝ) (q r : ℝ) (s : St H) : St H :=
  if good then settle σ r (spend q (release true (deposit d s)))
  else wind c σ (spend q (release true (deposit d s)))

/-- (i) The period total. -/
theorem period_total (good : Bool) {c : I → ℝ} (hc : ∀ i, 0 ≤ c i) {σ : H → ℝ} (hσ : ∑ i, σ i = 1)
    (d : H → ℝ) (q r : ℝ) (s : St H) (hf : 0 ≤ (spend q (release true (deposit d s))).f) :
    total (period good c σ d q r s) = total s + (if good then r else 0) := by
  cases good
  · simp only [period, Bool.false_eq_true, ite_false, add_zero]
    exact fail_total hc hσ d hf
  · simp only [period, ite_true]
    exact success_total hσ d q r s

/-- (ii) Failure keeps balances nonnegative. -/
theorem period_ok {c : I → ℝ} (hc : ∀ i, 0 ≤ c i) {σ : H → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    {d : H → ℝ} {q r : ℝ} {s : St H} (hs : Ok (spend q (release true (deposit d s)))) :
    Ok (period false c σ d q r s) := by
  simp only [period, Bool.false_eq_true, ite_false]
  exact wind_ok hc hσ hs

/-- (iii) Owners absorb a shortfall first. -/
theorem owners_absorb {c : I → ℝ} {σ : H → ℝ} {d : H → ℝ} {q r : ℝ} {s : St H}
    (h : (spend q (release true (deposit d s))).f < C c) (i : H) :
    (period false c σ d q r s).h i = (spend q (release true (deposit d s))).h i := by
  simp only [period, Bool.false_eq_true, ite_false]
  exact owners_last h i

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]
open CombinedCycle FullCycle CycleEmbed

/-- (iv) Stage 524's shares, success or failure state by state. -/
theorem xperiod_branch [Nonempty Hh] {P : Setup Sx J Hh} {δ S : Hh → ℝ} {q : J → ℝ}
    {u : Hh → J → ℝ} (e : XEq P δ S q u) (good : Sx → Bool) {c : I → ℝ} (hc : ∀ i, 0 ≤ c i)
    (s : Sx) (d : Hh → ℝ) (cost r : ℝ) (st : St Hh)
    (hf : 0 ≤ (spend cost (release true (deposit d st))).f) :
    total (period (good s) c (shares fun k => xfinal P δ q u k s) d cost r st)
      = total st + (if good s then r else 0) :=
  period_total (good s) hc
    (shares_sum (Finset.sum_pos (fun k _ => xfinal_pos e k s) Finset.univ_nonempty)) d cost r st hf

/-- Concrete accounts for the witness: two households holding `4` each, firm cash `2`. -/
def witnessSt : St (Fin 2) := ⟨![4, 4], ![0, 0], 2, 0⟩

/-- Witness for `period_total` and `period_ok`: claims `![1]`, shares `![1 / 2, 1 / 2]`,
deposits `![1, 1]`, spend `1`, revenue `3` on `witnessSt`; success adds the revenue,
failure leaves the total unchanged and every balance nonnegative. -/
theorem period_total_witness :
    total (period true ![1] ![1 / 2, 1 / 2] ![1, 1] 1 3 witnessSt) = total witnessSt + 3 ∧
      total (period false ![1] ![1 / 2, 1 / 2] ![1, 1] 1 3 witnessSt) = total witnessSt ∧
      Ok (period false ![1] ![1 / 2, 1 / 2] ![1, 1] 1 3 witnessSt) := by
  have hf : 0 ≤ (spend 1 (release true (deposit ![1, 1] witnessSt))).f := by
    norm_num [spend, release, deposit, witnessSt, Fin.sum_univ_two]
  have hσ : ∑ i, (![1 / 2, 1 / 2] : Fin 2 → ℝ) i = 1 := by
    norm_num [Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_⟩
  · have h := period_total true (c := ![1]) (σ := ![1 / 2, 1 / 2])
      (fun i => by fin_cases i; norm_num) hσ ![1, 1] 1 3 witnessSt hf
    simpa using h
  · have h := period_total false (c := ![1]) (σ := ![1 / 2, 1 / 2])
      (fun i => by fin_cases i; norm_num) hσ ![1, 1] 1 3 witnessSt hf
    simpa using h
  · refine period_ok (c := ![1]) (σ := ![1 / 2, 1 / 2]) ?_ ?_ ?_
    · intro i
      fin_cases i
      norm_num
    · intro i
      fin_cases i <;> norm_num
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro i
        fin_cases i <;> norm_num [spend, release, deposit, witnessSt]
      · intro i
        fin_cases i <;> norm_num [spend, release, deposit, witnessSt]
      · norm_num [spend, release, deposit, witnessSt, Fin.sum_univ_two]
      · norm_num [spend, release, deposit, witnessSt]

/-- NEGATIVE for `period_total`, dropping the named hypothesis `hσ` (shares sum to
`1`) in the same model: shares `![1, 1]` sum to `2`, and on success the total rises
by `9`, not by the revenue `3`, since each household is credited the whole
firm cash plus revenue. -/
theorem period_total_NEGATIVE :
    ¬ ∑ i, (![1, 1] : Fin 2 → ℝ) i = 1 ∧
      total (period true ![1] ![1, 1] ![1, 1] 1 3 witnessSt) ≠ total witnessSt + 3 := by
  constructor
  · norm_num [Fin.sum_univ_two]
  · norm_num [period, settle, spend, release, deposit, total, witnessSt, Fin.sum_univ_two]

end FailureBranch

end

#print axioms FailureBranch.period_total
#print axioms FailureBranch.period_ok
#print axioms FailureBranch.owners_absorb
#print axioms FailureBranch.xperiod_branch
#print axioms FailureBranch.period_total_witness
#print axioms FailureBranch.period_total_NEGATIVE
