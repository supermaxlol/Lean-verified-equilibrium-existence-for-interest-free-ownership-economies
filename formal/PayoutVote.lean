import PoolVote

/-! Stage 548: owners who value both growth and today's payout.

Stage 540 lets owners vote on the scale share `σ` when they value only the growth bound. Here owner `k` values
`V k σ = p k σ + g k σ`: a payout part `p k` (what is paid out now, which falls with `σ`) and a growth part `g k`.

(i) `payout_vote`: if both parts are concave on `[0, 1]` and continuous, some share is beaten by no other share by any
    majority of weight (stage 494's `condorcet`).
(ii) `growth_not_chosen`: an explicit case where every owner strictly prefers `σ = 0` to the share that maximises the
     growth bound, so the vote can settle below the growth-maximising share.

Status: PROVED. Concavity is assumed, not derived: the min-of-sides bound of stage 537 is concave when both sides are
(e.g. affine), and payout `1 − σ` is affine. Owners who value payout highly may vote for less scale than growth
alone would pick; whether that is good is not a question this stage answers. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Set

namespace PayoutVote

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- (i) Concave payout and growth parts: some share is beaten by no share. -/
theorem payout_vote (w : ι → ℝ) (hw : ∀ k, 0 ≤ w k) {p g : ι → ℝ → ℝ}
    (hp : ∀ k, ConcaveOn ℝ (Icc (0 : ℝ) 1) (p k)) (hg : ∀ k, ConcaveOn ℝ (Icc (0 : ℝ) 1) (g k))
    (hpc : ∀ k, ContinuousOn (p k) (Icc 0 1)) (hgc : ∀ k, ContinuousOn (g k) (Icc 0 1)) :
    ∃ m ∈ Icc (0 : ℝ) 1, ∀ σ ∈ Icc (0 : ℝ) 1,
      ∑ k, w k ≤ 2 * ∑ k ∈ Finset.univ.filter
        (fun k => p k σ + g k σ ≤ p k m + g k m), w k := by
  have hbest : ∀ k, ∃ t ∈ Icc (0 : ℝ) 1, ∀ σ ∈ Icc (0 : ℝ) 1, p k σ + g k σ ≤ p k t + g k t :=
    fun k => by
      obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
        ((hpc k).add (hgc k))
      exact ⟨t, ht, fun σ hσ => hmax hσ⟩
  choose t ht hmax using hbest
  obtain ⟨m, hm, hund, -⟩ := PoolVote.condorcet w t hw (fun k σ => p k σ + g k σ)
    (fun k => (hp k).add (hg k)) ht hmax
  exact ⟨m, hm, hund⟩

/-- Growth bound with sides `1 − σ` and `σ`: maximised at `σ = 1/2`. -/
def φ (σ : ℝ) : ℝ := min (1 - σ) σ

theorem φ_max : ∀ σ ∈ Icc (0 : ℝ) 1, φ σ ≤ φ (1 / 2) := by
  intro σ _
  unfold φ
  rcases le_total σ (1 / 2) with h | h
  · rw [min_eq_right (by linarith), min_eq_right (by norm_num)]; exact h
  · rw [min_eq_left (by linarith), min_eq_right (by norm_num)]; linarith

/-- (ii) Every owner with value `2 (1 − σ) + φ σ` strictly prefers `σ = 0` to the growth maximiser `1/2`. -/
theorem growth_not_chosen :
    (∀ σ ∈ Icc (0 : ℝ) 1, φ σ ≤ φ (1 / 2)) ∧ 2 * (1 - 1 / 2) + φ (1 / 2) < 2 * (1 - 0) + φ 0 := by
  refine ⟨φ_max, ?_⟩
  unfold φ
  norm_num

/-- Witness: two owners of weight `1`, payout part `1 - σ` and growth part
`σ / 2`, both concave and continuous on `[0,1]`; `payout_vote` applies. -/
theorem payout_vote_witness :
    ∃ (w : Fin 2 → ℝ) (p g : Fin 2 → ℝ → ℝ),
      (∀ k, 0 ≤ w k) ∧ (∀ k, ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (p k)) ∧
      (∀ k, ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (g k)) ∧
      (∀ k, ContinuousOn (p k) (Set.Icc 0 1)) ∧ (∀ k, ContinuousOn (g k) (Set.Icc 0 1)) ∧
      ∃ m ∈ Set.Icc (0 : ℝ) 1, ∀ σ ∈ Set.Icc (0 : ℝ) 1,
        ∑ k, w k ≤ 2 * ∑ k ∈ Finset.univ.filter
          (fun k => p k σ + g k σ ≤ p k m + g k m), w k := by
  have haffine : ∀ a b : ℝ, ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun σ => a * σ + b) := by
    intro a b
    refine ⟨convex_Icc 0 1, ?_⟩
    intro x _ y _ u v _ _ huv
    simp only [smul_eq_mul]
    have h : u * (a * x + b) + v * (a * y + b) = a * (u * x + v * y) + b := by
      linear_combination b * huv
    exact h.le
  have hp : ∀ k : Fin 2, ConcaveOn ℝ (Set.Icc (0 : ℝ) 1)
      ((fun _ σ => 1 - σ) k) := fun _k => by
    show ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun σ : ℝ => 1 - σ)
    have e : (fun σ : ℝ => 1 - σ) = fun σ => (-1) * σ + 1 := by
      funext σ; ring
    rw [e]; exact haffine (-1) 1
  have hg : ∀ k : Fin 2, ConcaveOn ℝ (Set.Icc (0 : ℝ) 1)
      ((fun _ σ => σ / 2) k) := fun _k => by
    show ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun σ : ℝ => σ / 2)
    have e : (fun σ : ℝ => σ / 2) = fun σ => (1 / 2) * σ + 0 := by
      funext σ; ring
    rw [e]; exact haffine (1 / 2) 0
  exact ⟨![1, 1], fun _ σ => 1 - σ, fun _ σ => σ / 2,
    fun k => by fin_cases k <;> norm_num, hp, hg,
    fun _ => (continuous_const.sub continuous_id).continuousOn,
    fun _ => (continuous_id.div_const 2).continuousOn,
    payout_vote ![1, 1] (fun k => by fin_cases k <;> norm_num) hp hg
      (fun _ => (continuous_const.sub continuous_id).continuousOn)
      (fun _ => (continuous_id.div_const 2).continuousOn)⟩

/-- NEGATIVE: dropping the named hypothesis `hw` (nonnegative weights) with
weights `(-1, 0)` and the same concave payout and growth parts, no share is
undefeated: against itself the inequality would read `-1 ≤ -2`. -/
theorem payout_vote_NEGATIVE :
    ∃ (w : Fin 2 → ℝ) (p g : Fin 2 → ℝ → ℝ),
      ¬ (∀ k, 0 ≤ w k) ∧ (∀ k, ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (p k)) ∧
      (∀ k, ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (g k)) ∧
      (∀ k, ContinuousOn (p k) (Set.Icc 0 1)) ∧ (∀ k, ContinuousOn (g k) (Set.Icc 0 1)) ∧
      ¬ ∃ m ∈ Set.Icc (0 : ℝ) 1, ∀ σ ∈ Set.Icc (0 : ℝ) 1,
        ∑ k, w k ≤ 2 * ∑ k ∈ Finset.univ.filter
          (fun k => p k σ + g k σ ≤ p k m + g k m), w k := by
  have haffine : ∀ a b : ℝ, ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun σ => a * σ + b) := by
    intro a b
    refine ⟨convex_Icc 0 1, ?_⟩
    intro x _ y _ u v _ _ huv
    simp only [smul_eq_mul]
    have h : u * (a * x + b) + v * (a * y + b) = a * (u * x + v * y) + b := by
      linear_combination b * huv
    exact h.le
  have hp : ∀ k : Fin 2, ConcaveOn ℝ (Set.Icc (0 : ℝ) 1)
      ((fun _ σ => 1 - σ) k) := fun _k => by
    show ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun σ : ℝ => 1 - σ)
    have e : (fun σ : ℝ => 1 - σ) = fun σ => (-1) * σ + 1 := by
      funext σ; ring
    rw [e]; exact haffine (-1) 1
  have hg : ∀ k : Fin 2, ConcaveOn ℝ (Set.Icc (0 : ℝ) 1)
      ((fun _ σ => σ / 2) k) := fun _k => by
    show ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun σ : ℝ => σ / 2)
    have e : (fun σ : ℝ => σ / 2) = fun σ => (1 / 2) * σ + 0 := by
      funext σ; ring
    rw [e]; exact haffine (1 / 2) 0
  refine ⟨![-1, 0], fun _ σ => 1 - σ, fun _ σ => σ / 2,
    fun h => by have := h 0; norm_num at this, hp, hg,
    fun _ => (continuous_const.sub continuous_id).continuousOn,
    fun _ => (continuous_id.div_const 2).continuousOn, ?_⟩
  rintro ⟨m, hm, hdef⟩
  have h := hdef m hm
  rw [Finset.filter_true_of_mem (fun k _ => le_rfl)] at h
  simp [Fin.sum_univ_two] at h

end PayoutVote

end

#print axioms PayoutVote.payout_vote
#print axioms PayoutVote.growth_not_chosen
#print axioms PayoutVote.payout_vote_witness
#print axioms PayoutVote.payout_vote_NEGATIVE
