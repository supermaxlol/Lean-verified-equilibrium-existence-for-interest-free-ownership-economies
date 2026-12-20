import RetentionIdeal
import CombinedCycle

/-! Stage 745: ideal retention rates derived for CRRA households (723's assumed concavity, affine case).

Household `k` has relative risk aversion `1 + δ_k` (`δ_k > −1`; `δ_k = 0` is log), beliefs `π_k ≥ 0`, and
resources `a_k(s) > 0` if the whole surplus is paid out and `Y_k(s) > 0` if it is all retained, affine in between:
`(1 − λ)·a_k(s) + λ·Y_k(s)` (524/PoolVote `after`). Its value of the rate is 524's `VC δ_k π_k a_k Y_k λ`.
(i)   `crra_ideals`: every household has an ideal rate in `[0,1]` (524 `VC_continuousOn` + 723 `ideal_exists`).
(ii)  `crra_voted_undefeated`: the weighted median of these ideal rates is undefeated by majority for the
      households' own expected CRRA utilities (524 `VC_concave` + 723 `voted_undefeated`).
So for one-period affine payouts, 712's ideal points and single-peakedness are derived for every CRRA level.
Not claimed: concavity of continuation values inside 711's infinite loop (still OPEN); strategic voting.
Status: PROVED (REPL-clean 2026-12-01). -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Finset Set

namespace RetentionCRRA
open RetentionVote RetentionIdeal CombinedCycle

variable {Sx ι : Type*} [Fintype Sx] [Fintype ι]

omit [Fintype ι] in
/-- (i) Ideal rates exist. -/
theorem crra_ideals (δ : ι → ℝ) {π a Y : ι → Sx → ℝ} (ha : ∀ k s, 0 < a k s) (hY : ∀ k s, 0 < Y k s) :
    ∃ tk : ι → ℝ, ∀ k, tk k ∈ Icc (0 : ℝ) 1 ∧
      ∀ x ∈ Icc (0 : ℝ) 1, VC (δ k) (π k) (a k) (Y k) x ≤ VC (δ k) (π k) (a k) (Y k) (tk k) := by
  have := fun k => ideal_exists (VC_continuousOn (δ k) (p := π k) (ha k) (hY k))
  choose tk htk hmax using this
  exact ⟨tk, fun k => ⟨htk k, hmax k⟩⟩

/-- (ii) The weighted median of the ideal rates is undefeated. -/
theorem crra_voted_undefeated {δ : ι → ℝ} (hδ : ∀ k, -1 < δ k) {π a Y : ι → Sx → ℝ}
    (hπ : ∀ k s, 0 ≤ π k s) (ha : ∀ k s, 0 < a k s) (hY : ∀ k s, 0 < Y k s)
    {w : ι → ℝ} (hw : ∀ k, 0 ≤ w k) :
    ∃ tk : ι → ℝ, (∀ k, tk k ∈ Icc (0 : ℝ) 1 ∧
      ∀ x ∈ Icc (0 : ℝ) 1, VC (δ k) (π k) (a k) (Y k) x ≤ VC (δ k) (π k) (a k) (Y k) (tk k)) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∑ k, w k ≤ 2 * ∑ k ∈ univ.filter
        (fun k => VC (δ k) (π k) (a k) (Y k) x ≤ VC (δ k) (π k) (a k) (Y k) (rmed w tk)), w k := by
  obtain ⟨tk, htk⟩ := crra_ideals δ (π := π) ha hY
  refine ⟨tk, htk, fun x hx => ?_⟩
  exact voted_undefeated (Vk := fun k => VC (δ k) (π k) (a k) (Y k)) hw
    (fun k => VC_concave (hδ k) (hπ k) (ha k) (hY k)) (fun k => (htk k).1) (fun k => (htk k).2) x hx

/-- Witness: one household and one state (both `Unit`), log utility
(`δ = 0`), belief `π = 1`, resources `a = 1` if the surplus is paid out
and `Y = 2` if it is all retained, vote weight `w = 1`.
`crra_voted_undefeated` applied by name gives an ideal rate `tk` whose
weighted median is undefeated; since `VC 0 1 1 2 t = log (1 + t)` is
maximised on `[0, 1]` only at `t = 1`, the ideal rate is `tk () = 1`. -/
theorem crra_voted_undefeated_witness :
    ∃ tk : Unit → ℝ, tk () = 1 ∧
      ∀ x : ℝ, x ∈ Icc (0 : ℝ) 1 →
        ∑ _k : Unit, (1 : ℝ) ≤ 2 * ∑ k ∈ Finset.univ.filter
          (fun k : Unit => VC ((fun _ : Unit => (0 : ℝ)) k)
              ((fun (_ : Unit) (_ : Unit) => (1 : ℝ)) k)
              ((fun (_ : Unit) (_ : Unit) => (1 : ℝ)) k)
              ((fun (_ : Unit) (_ : Unit) => (2 : ℝ)) k) x ≤
            VC ((fun _ : Unit => (0 : ℝ)) k)
              ((fun (_ : Unit) (_ : Unit) => (1 : ℝ)) k)
              ((fun (_ : Unit) (_ : Unit) => (1 : ℝ)) k)
              ((fun (_ : Unit) (_ : Unit) => (2 : ℝ)) k)
              (rmed (fun _ : Unit => (1 : ℝ)) tk)), (1 : ℝ) := by
  have hVC : ∀ t : ℝ, VC (0 : ℝ) (fun _ : Unit => (1 : ℝ))
        (fun _ : Unit => (1 : ℝ)) (fun _ : Unit => (2 : ℝ)) t =
      Real.log (1 + t) := by
    intro t
    unfold VC
    simp only [Finset.univ_unique, Finset.sum_singleton, ut_zero,
      PoolVote.after, one_mul]
    congr 1
    ring
  obtain ⟨tk, htk, hund⟩ := crra_voted_undefeated (Sx := Unit) (ι := Unit)
    (δ := fun _ : Unit => (0 : ℝ))
    (fun _ : Unit => by norm_num)
    (π := fun (_ : Unit) (_ : Unit) => (1 : ℝ))
    (a := fun (_ : Unit) (_ : Unit) => (1 : ℝ))
    (Y := fun (_ : Unit) (_ : Unit) => (2 : ℝ))
    (fun (_ : Unit) (_ : Unit) => zero_le_one)
    (fun (_ : Unit) (_ : Unit) => one_pos)
    (fun (_ : Unit) (_ : Unit) => by norm_num)
    (w := fun _ : Unit => (1 : ℝ)) (fun _ : Unit => zero_le_one)
  refine ⟨tk, ?_, hund⟩
  have hmax := (htk ()).2 (1 : ℝ) ⟨zero_le_one, le_rfl⟩
  change VC (0 : ℝ) (fun _ : Unit => (1 : ℝ)) (fun _ : Unit => (1 : ℝ))
      (fun _ : Unit => (2 : ℝ)) (1 : ℝ) ≤
    VC (0 : ℝ) (fun _ : Unit => (1 : ℝ)) (fun _ : Unit => (1 : ℝ))
      (fun _ : Unit => (2 : ℝ)) (tk ()) at hmax
  rw [hVC, hVC] at hmax
  by_contra hne
  have hlt : tk () < 1 := lt_of_le_of_ne (htk ()).1.2 (Ne.symm hne)
  have hlog : Real.log (1 + tk ()) < Real.log (1 + (1 : ℝ)) :=
    Real.log_lt_log (by linarith [(htk ()).1.1]) (by linarith)
  linarith

/-- NEGATIVE: dropping the named hypothesis `hw : ∀ k, 0 ≤ w k` in
`crra_voted_undefeated`, in the same one-household log model as the
witness (`δ = 0`, `π = 1`, `a = 1`, `Y = 2`, so `hδ`, `hπ`, `ha` and
`hY` are retained) but with vote weight `w = -1`. Every ideal rate
satisfies `tk () = 1` (as in the witness), the voted median is then
`rmed w tk = 0` (the lower-median condition `-1 ≤ 2 * (filter sum)`
holds exactly for `m < 1`, whose infimum in `[0, 1]` is `0`), and
against the alternative `x = 0` the undefeated conclusion reads
`-1 ≤ 2 * (-1)`, which is false. So no ideal rate is undefeated. -/
theorem crra_voted_undefeated_without_weight_NEGATIVE :
    ¬ ∃ tk : Unit → ℝ,
      (∀ k : Unit, tk k ∈ Icc (0 : ℝ) 1 ∧
        ∀ x : ℝ, x ∈ Icc (0 : ℝ) 1 →
          VC ((fun _ : Unit => (0 : ℝ)) k)
              ((fun (_ : Unit) (_ : Unit) => (1 : ℝ)) k)
              ((fun (_ : Unit) (_ : Unit) => (1 : ℝ)) k)
              ((fun (_ : Unit) (_ : Unit) => (2 : ℝ)) k) x ≤
            VC ((fun _ : Unit => (0 : ℝ)) k)
              ((fun (_ : Unit) (_ : Unit) => (1 : ℝ)) k)
              ((fun (_ : Unit) (_ : Unit) => (1 : ℝ)) k)
              ((fun (_ : Unit) (_ : Unit) => (2 : ℝ)) k) (tk k)) ∧
      ∀ x : ℝ, x ∈ Icc (0 : ℝ) 1 →
        ∑ _k : Unit, (-1 : ℝ) ≤ 2 * ∑ k ∈ Finset.univ.filter
          (fun k : Unit => VC ((fun _ : Unit => (0 : ℝ)) k)
              ((fun (_ : Unit) (_ : Unit) => (1 : ℝ)) k)
              ((fun (_ : Unit) (_ : Unit) => (1 : ℝ)) k)
              ((fun (_ : Unit) (_ : Unit) => (2 : ℝ)) k) x ≤
            VC ((fun _ : Unit => (0 : ℝ)) k)
              ((fun (_ : Unit) (_ : Unit) => (1 : ℝ)) k)
              ((fun (_ : Unit) (_ : Unit) => (1 : ℝ)) k)
              ((fun (_ : Unit) (_ : Unit) => (2 : ℝ)) k)
              (rmed (fun _ : Unit => (-1 : ℝ)) tk)), (-1 : ℝ) := by
  have hVC : ∀ t : ℝ, VC (0 : ℝ) (fun _ : Unit => (1 : ℝ))
        (fun _ : Unit => (1 : ℝ)) (fun _ : Unit => (2 : ℝ)) t =
      Real.log (1 + t) := by
    intro t
    unfold VC
    simp only [Finset.univ_unique, Finset.sum_singleton, ut_zero,
      PoolVote.after, one_mul]
    congr 1
    ring
  rintro ⟨tk, htk, hund⟩
  have htk1 : tk () = 1 := by
    have hmax := (htk ()).2 (1 : ℝ) ⟨zero_le_one, le_rfl⟩
    change VC (0 : ℝ) (fun _ : Unit => (1 : ℝ)) (fun _ : Unit => (1 : ℝ))
        (fun _ : Unit => (2 : ℝ)) (1 : ℝ) ≤
      VC (0 : ℝ) (fun _ : Unit => (1 : ℝ)) (fun _ : Unit => (1 : ℝ))
        (fun _ : Unit => (2 : ℝ)) (tk ()) at hmax
    rw [hVC, hVC] at hmax
    by_contra hne
    have hlt : tk () < 1 := lt_of_le_of_ne (htk ()).1.2 (Ne.symm hne)
    have hlog : Real.log (1 + tk ()) < Real.log (1 + (1 : ℝ)) :=
      Real.log_lt_log (by linarith [(htk ()).1.1]) (by linarith)
    linarith
  have hrmed : rmed (fun _ : Unit => (-1 : ℝ)) tk = 0 := by
    unfold rmed
    refine le_antisymm (csInf_le ⟨0, fun _m hm => hm.1.1⟩ ?_)
      (le_csInf ⟨0, ?_⟩ fun _m hm => hm.1.1)
    · refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
      unfold ControlVotesForeseen.Low
      simp only [Finset.sum_filter, Finset.univ_unique, Finset.sum_singleton, htk1]
      norm_num
    · refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
      unfold ControlVotesForeseen.Low
      simp only [Finset.sum_filter, Finset.univ_unique, Finset.sum_singleton, htk1]
      norm_num
  have h0 := hund (0 : ℝ) ⟨le_rfl, zero_le_one⟩
  rw [hrmed, Finset.filter_true_of_mem (fun (_k : Unit) (_hk : _k ∈ Finset.univ) =>
    le_rfl)] at h0
  simp only [Finset.univ_unique, Finset.sum_singleton] at h0
  norm_num at h0

end RetentionCRRA

end

#print axioms RetentionCRRA.crra_voted_undefeated
#print axioms RetentionCRRA.crra_voted_undefeated_witness
#print axioms RetentionCRRA.crra_voted_undefeated_without_weight_NEGATIVE
