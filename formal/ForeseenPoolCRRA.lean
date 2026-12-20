import EquilibriumContinuity

/-! Stage 652: a foreseen pooling rate in stage 524 with different beliefs and any CRRA.

Stage 524 does not let households foresee the pooling rate when they buy. Stage 525 needs a continuous or
increasing vote map; 534 needs increasing differences, which fail (542); 550/554 need favourites that are continuous
in the anticipated rate, which 554 obtains from values that are jointly continuous and strictly concave; 554 left
both properties OPEN for 524's `VC` beyond log utility.

Strict concavity: stage 585 (`StrictPoolCRRA`), used through 645's `holder_strict`, for every `δ > −1`, whenever
own pre-pool income differs from the mean in some state the household thinks possible. Joint continuity: stage
651 (`EquilibriumContinuity`), from uniqueness + closed equilibrium set + compact range.

`foreseen_pool_of_supplied_equilibrium_graph`: when the market anticipates pooling rate `τ`, let `A k τ` be household `k`'s pre-pool income
(state by state) and `m τ` the mean. If these come from unique equilibria with closed graph and compact range,
positive, and each household's income differs from the mean in some state it thinks possible, then some `τ ∈ [0,1]`
is an equal-weight median of the favourite rates of households anticipating `τ`. With single-peaked values no rate
beats it in a one-household-one-vote majority (stage 494), so the rate households anticipate when they buy is the
rate they then vote for.

The pool rule is 524's: income after pooling at rate `t` is `(1 − t) a + t m` (`PoolVote.after`).
Not claimed: uniqueness of the foreseen rate. Households whose income equals the mean in every state they think
possible are indifferent and are excluded by hypothesis (`hdiff`). The 516 closed-graph and compact-range
conditions are verified on paper in 651.
Status: PARTIAL. Integrated and compiled in the library. -/
noncomputable section
open Set

namespace ForeseenPoolCRRA

/-- A foreseen pooling rate, any CRRA, different beliefs, from a supplied
unique equilibrium graph with closed graph and compact range. The graph
itself is not constructed here. -/
theorem foreseen_pool_of_supplied_equilibrium_graph {ι Sx : Type*} [Fintype ι] [DecidableEq ι] [Fintype Sx]
    {δ : ι → ℝ} (hδ : ∀ k, -1 < δ k) {π : ι → Sx → ℝ} (hπ : ∀ k s, 0 ≤ π k s)
    {Eq : ℝ → (ι → Sx → ℝ) × (ι → Sx → ℝ) × (ι → ℝ) → Prop}
    (hE : IsClosed {p : ℝ × ((ι → Sx → ℝ) × (ι → Sx → ℝ) × (ι → ℝ)) | Eq p.1 p.2})
    {f : ℝ → (ι → Sx → ℝ) × (ι → Sx → ℝ) × (ι → ℝ)} (hU : ∀ τ x, Eq τ x ↔ x = f τ)
    {K : Set ((ι → Sx → ℝ) × (ι → Sx → ℝ) × (ι → ℝ))} (hK : IsCompact K) (hfK : ∀ τ, f τ ∈ K)
    (hmean : ∀ τ k s, (f τ).2.1 k s = (∑ i, (f τ).1 i s) / Fintype.card ι)
    (hone : ∀ τ k, (f τ).2.2 k = 1)
    (hA : ∀ k τ s, 0 < (f τ).1 k s)
    (hdiff : ∀ k τ, ∃ s, 0 < π k s ∧ (f τ).1 k s ≠ (f τ).2.1 k s) :
    ∃ fav : ι → ℝ → ℝ, (∀ k τ, fav k τ ∈ Icc (0 : ℝ) 1 ∧ ∀ a ∈ Icc (0 : ℝ) 1,
        CombinedCycle.VC (δ k) (π k) ((f (BeliefVote.cl τ)).1 k) ((f (BeliefVote.cl τ)).2.1 k) a
          ≤ CombinedCycle.VC (δ k) (π k) ((f (BeliefVote.cl τ)).1 k) ((f (BeliefVote.cl τ)).2.1 k) (fav k τ)) ∧
      ∃ τ ∈ Icc (0 : ℝ) 1,
        (Fintype.card ι : ℝ) ≤ 2 * (Finset.univ.filter (fun k => fav k τ ≤ τ)).card ∧
        (Fintype.card ι : ℝ) ≤ 2 * (Finset.univ.filter (fun k => τ ≤ fav k τ)).card := by
  have hB : ∀ k τ s, 0 < (f τ).2.1 k s := fun k τ s => by
    rw [hmean]
    have hc : (0 : ℝ) < Fintype.card ι := by
      have : Nonempty ι := ⟨k⟩
      exact_mod_cast Fintype.card_pos
    exact div_pos (Finset.sum_pos (fun i _ => hA i τ s) ⟨k, Finset.mem_univ _⟩) hc
  obtain ⟨fav, hfav, τ, hτ, h1, h2⟩ := EquilibriumContinuity.foreseen_vote_unique hδ hπ hE hU hK hfK hA hB hdiff
    (fun k τ => by rw [hone]; exact zero_le_one)
  refine ⟨fav, hfav, τ, hτ, ?_, ?_⟩
  · simpa [hone, Finset.sum_const, Finset.card_univ] using h1
  · simpa [hone, Finset.sum_const, Finset.card_univ] using h2

/-! ## Concrete witness and NEGATIVE for `foreseen_pool_of_supplied_equilibrium_graph`

Two households and two states (`Fin 2` throughout), `δ = 0`, beliefs
`π k s = if s = k then 1 else 0`, mean income `2` and weights `1`.
Household `k`'s own income in its believed state `k` is `1` in the
first regime and `3` in the second (`jumpA`), and the other way round
in the other state, so the mean is `2` in both regimes. The witness
keeps the first regime at every anticipated rate. The NEGATIVE lets
the regime jump at `τ = 1 / 2` (`jumpF`) and drops the named
hypothesis `hU` (uniqueness: `Eq τ x ↔ x = f τ`, here `Eq` is
constantly true); every other hypothesis is retained, including the
closed graph of the constantly-true `Eq` and the compact range
`Set.range jumpF`. Both favourites are `1` below `1 / 2` and `0` at or
above it, so no anticipated rate is a median of the favourites. -/

/-- Own incomes in the two regimes: `1` in the believed state before
the jump, `3` after it, and conversely in the other state. -/
def jumpA (τ : ℝ) (k s : Fin 2) : ℝ :=
  if τ < 1 / 2 then (if k = s then 1 else 3) else (if k = s then 3 else 1)

/-- The jumping equilibrium outcome `(A, B, w)`: own incomes `jumpA τ`,
mean income `2`, weights `1`. -/
def jumpF (τ : ℝ) : (Fin 2 → Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  (jumpA τ, fun _ _ => 2, fun _ => 1)

theorem jumpA_eq_one_or_three (τ : ℝ) (k s : Fin 2) :
    jumpA τ k s = 1 ∨ jumpA τ k s = 3 := by
  unfold jumpA
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem jumpA_pos (τ : ℝ) (k s : Fin 2) : 0 < jumpA τ k s := by
  rcases jumpA_eq_one_or_three τ k s with h | h
  · rw [h]; norm_num
  · rw [h]; norm_num

theorem jumpA_ne_two (τ : ℝ) (k s : Fin 2) : jumpA τ k s ≠ 2 := by
  rcases jumpA_eq_one_or_three τ k s with h | h
  · rw [h]; norm_num
  · rw [h]; norm_num

theorem jumpA_sum (τ : ℝ) (s : Fin 2) : ∑ i, jumpA τ i s = 4 := by
  by_cases h : τ < 1 / 2
  · fin_cases s
    · rw [Fin.sum_univ_two]
      unfold jumpA
      rw [ite_eq_left h, ite_eq_left h]
      norm_num
    · rw [Fin.sum_univ_two]
      unfold jumpA
      rw [ite_eq_left h, ite_eq_left h]
      norm_num
  · fin_cases s
    · rw [Fin.sum_univ_two]
      unfold jumpA
      rw [ite_eq_right h, ite_eq_right h]
      norm_num
    · rw [Fin.sum_univ_two]
      unfold jumpA
      rw [ite_eq_right h, ite_eq_right h]
      norm_num

/-- With `δ = 0` and beliefs concentrated on state `k`, the value is
the log of the pooled income in that state. -/
theorem VC_jump (k : Fin 2) (τ t : ℝ) :
    CombinedCycle.VC 0 (fun s => if s = k then 1 else 0) (jumpA τ k) (fun _ => 2) t
      = Real.log ((1 - t) * jumpA τ k k + t * 2) := by
  unfold CombinedCycle.VC
  rw [Finset.sum_eq_single k]
  · simp only [ite_true, one_mul, CombinedCycle.ut_zero, PoolVote.after]
  · intro s _ hsk
    simp only [ite_eq_right hsk, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ k) h

/-- Non-vacuity witness. The constant supplied graph `f = fun _ => jumpF 0`
(first regime at every anticipated rate) satisfies every hypothesis of
`foreseen_pool_of_supplied_equilibrium_graph`, which is applied by name. -/
theorem foreseen_pool_of_supplied_equilibrium_graph_witness :
    ∃ fav : Fin 2 → ℝ → ℝ, ∃ τ ∈ Icc (0 : ℝ) 1,
      (2 : ℝ) ≤ 2 * (Finset.univ.filter (fun k => fav k τ ≤ τ)).card ∧
      (2 : ℝ) ≤ 2 * (Finset.univ.filter (fun k => τ ≤ fav k τ)).card := by
  obtain ⟨fav, -, τ, hτ, h1, h2⟩ := foreseen_pool_of_supplied_equilibrium_graph
    (ι := Fin 2) (Sx := Fin 2) (δ := fun _ => 0) (fun _ => by norm_num)
    (π := fun k s => if s = k then 1 else 0)
    (fun k s => by
      show 0 ≤ (if s = k then (1 : ℝ) else 0)
      by_cases h : s = k
      · rw [ite_eq_left h]; exact zero_le_one
      · rw [ite_eq_right h])
    (Eq := fun _ x => x = jumpF 0)
    (isClosed_eq continuous_snd continuous_const)
    (f := fun _ => jumpF 0) (fun _ _ => Iff.rfl)
    (K := {jumpF 0}) isCompact_singleton (fun _ => rfl)
    (fun _ k s => by
      show (2 : ℝ) = (∑ i, jumpA 0 i s) / (Fintype.card (Fin 2) : ℝ)
      rw [jumpA_sum]
      norm_num)
    (fun _ _ => rfl)
    (fun k _ s => jumpA_pos 0 k s)
    (fun k _ => ⟨k, by show (0 : ℝ) < (if k = k then (1 : ℝ) else 0); rw [ite_eq_left rfl]; exact one_pos, jumpA_ne_two 0 k k⟩)
  exact ⟨fav, τ, hτ, by simpa using h1, by simpa using h2⟩

/-- NEGATIVE. The jumping graph `jumpF` with `Eq` constantly true:
`hδ`, `hπ`, `hE`, `hK`, `hfK`, `hmean`, `hone`, `hA` and `hdiff` are
retained, but the named hypothesis `hU` of
`foreseen_pool_of_supplied_equilibrium_graph` is dropped, and the
conclusion fails: both favourites jump from `1` to `0` at `τ = 1 / 2`,
so no anticipated rate is a median of them. -/
theorem foreseen_pool_hU_drop_NEGATIVE :
    (∀ k : Fin 2, -1 < (fun _ : Fin 2 => (0 : ℝ)) k) ∧
    (∀ k s : Fin 2, 0 ≤ (fun (k s : Fin 2) => if s = k then (1 : ℝ) else 0) k s) ∧
    IsClosed {p : ℝ × ((Fin 2 → Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ) × (Fin 2 → ℝ)) |
      (fun _ _ => True) p.1 p.2} ∧
    IsCompact (Set.range jumpF) ∧
    (∀ τ, jumpF τ ∈ Set.range jumpF) ∧
    (∀ τ k s, (jumpF τ).2.1 k s = (∑ i, (jumpF τ).1 i s) / Fintype.card (Fin 2)) ∧
    (∀ τ k, (jumpF τ).2.2 k = 1) ∧
    (∀ k τ s, 0 < (jumpF τ).1 k s) ∧
    (∀ k τ, ∃ s, 0 < (fun (k s : Fin 2) => if s = k then (1 : ℝ) else 0) k s ∧
      (jumpF τ).1 k s ≠ (jumpF τ).2.1 k s) ∧
    ¬ (∀ τ x, (fun _ _ => True) τ x ↔ x = jumpF τ) ∧
    ¬ (∃ fav : Fin 2 → ℝ → ℝ, (∀ k τ, fav k τ ∈ Icc (0 : ℝ) 1 ∧ ∀ a ∈ Icc (0 : ℝ) 1,
        CombinedCycle.VC ((fun _ : Fin 2 => (0 : ℝ)) k) ((fun (k s : Fin 2) => if s = k then (1 : ℝ) else 0) k)
            ((jumpF (BeliefVote.cl τ)).1 k) ((jumpF (BeliefVote.cl τ)).2.1 k) a
          ≤ CombinedCycle.VC ((fun _ : Fin 2 => (0 : ℝ)) k) ((fun (k s : Fin 2) => if s = k then (1 : ℝ) else 0) k)
            ((jumpF (BeliefVote.cl τ)).1 k) ((jumpF (BeliefVote.cl τ)).2.1 k) (fav k τ)) ∧
      ∃ τ ∈ Icc (0 : ℝ) 1,
        (Fintype.card (Fin 2) : ℝ) ≤ 2 * (Finset.univ.filter (fun k => fav k τ ≤ τ)).card ∧
        (Fintype.card (Fin 2) : ℝ) ≤ 2 * (Finset.univ.filter (fun k => τ ≤ fav k τ)).card) := by
  refine ⟨fun _ => by norm_num, fun k s => ?_, isClosed_univ, ?_,
    fun τ => ⟨τ, rfl⟩, fun τ k s => ?_, fun _ _ => rfl,
    fun k τ s => jumpA_pos τ k s, fun k τ => ?_, fun hU => ?_, fun hcon => ?_⟩
  · show 0 ≤ (if s = k then (1 : ℝ) else 0)
    by_cases h : s = k
    · rw [ite_eq_left h]; exact zero_le_one
    · rw [ite_eq_right h]
  · apply Set.Finite.isCompact
    apply Set.Finite.subset (Set.finite_insert (jumpF 0) (Set.finite_singleton (jumpF 1)))
    rintro _ ⟨τ, rfl⟩
    by_cases h : τ < 1 / 2
    · rw [Set.mem_insert_iff]
      left
      show jumpF τ = jumpF 0
      refine Prod.ext ?_ rfl
      show jumpA τ = jumpA 0
      funext k s
      unfold jumpA
      rw [ite_eq_left h, ite_eq_left (by norm_num : (0 : ℝ) < 1 / 2)]
    · rw [Set.mem_insert_iff]
      right
      rw [Set.mem_singleton_iff]
      show jumpF τ = jumpF 1
      refine Prod.ext ?_ rfl
      show jumpA τ = jumpA 1
      funext k s
      unfold jumpA
      rw [ite_eq_right h, ite_eq_right (by norm_num : ¬ (1 : ℝ) < 1 / 2)]
  · show (2 : ℝ) = (∑ i, jumpA τ i s) / (Fintype.card (Fin 2) : ℝ)
    rw [jumpA_sum]
    norm_num
  · exact ⟨k, by show (0 : ℝ) < (if k = k then (1 : ℝ) else 0); rw [ite_eq_left rfl]; exact one_pos, jumpA_ne_two τ k k⟩
  · have h := (hU 0 ((fun _ _ => 0), (fun _ _ => 0), (fun _ => 0))).1 trivial
    have hA : (0 : ℝ) = jumpA 0 0 0 := congrArg (fun x => x.1 0 0) h
    unfold jumpA at hA
    rw [ite_eq_left (by norm_num : (0 : ℝ) < 1 / 2), ite_eq_left rfl] at hA
    norm_num at hA
  · obtain ⟨fav, hfav, τ, hτ, h1, h2⟩ := hcon
    have hcl : BeliefVote.cl τ = τ := BeliefVote.cl_of_mem hτ
    have hself : ∀ k, jumpA τ k k = if τ < 1 / 2 then 1 else 3 := by
      intro k
      unfold jumpA
      by_cases h : τ < 1 / 2
      · rw [ite_eq_left h, ite_eq_left rfl, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_left rfl, ite_eq_right h]
    have hfav_eq : ∀ k, fav k τ = if τ < 1 / 2 then 1 else 0 := by
      intro k
      obtain ⟨hfavmem, hfavmax⟩ := hfav k τ
      by_cases h : τ < 1 / 2
      · rw [ite_eq_left h]
        have hle := hfavmax 1 ⟨zero_le_one, le_rfl⟩
        rw [hcl] at hle
        have hle' : CombinedCycle.VC 0 (fun s => if s = k then (1 : ℝ) else 0)
              (jumpA τ k) (fun _ => 2) 1
            ≤ CombinedCycle.VC 0 (fun s => if s = k then (1 : ℝ) else 0)
              (jumpA τ k) (fun _ => 2) (fav k τ) := hle
        rw [VC_jump, VC_jump, hself k, ite_eq_left h] at hle'
        have hrw : (1 - fav k τ) * 1 + fav k τ * 2 = 1 + fav k τ := by ring
        rw [hrw] at hle'
        norm_num at hle'
        have hlog := (Real.log_le_log_iff (by norm_num : (0 : ℝ) < 2)
          (by linarith [hfavmem.1] : (0 : ℝ) < 1 + fav k τ)).1 hle'
        linarith [hfavmem.2]
      · rw [ite_eq_right h]
        have hle := hfavmax 0 ⟨le_rfl, zero_le_one⟩
        rw [hcl] at hle
        have hle' : CombinedCycle.VC 0 (fun s => if s = k then (1 : ℝ) else 0)
              (jumpA τ k) (fun _ => 2) 0
            ≤ CombinedCycle.VC 0 (fun s => if s = k then (1 : ℝ) else 0)
              (jumpA τ k) (fun _ => 2) (fav k τ) := hle
        rw [VC_jump, VC_jump, hself k, ite_eq_right h] at hle'
        have hrw : (1 - fav k τ) * 3 + fav k τ * 2 = 3 - fav k τ := by ring
        rw [hrw] at hle'
        norm_num at hle'
        have hlog := (Real.log_le_log_iff (by norm_num : (0 : ℝ) < 3)
          (by linarith [hfavmem.2] : (0 : ℝ) < 3 - fav k τ)).1 hle'
        linarith [hfavmem.1]
    by_cases h : τ < 1 / 2
    · have hempty : Finset.univ.filter (fun k => fav k τ ≤ τ) = ∅ :=
        Finset.filter_false_of_mem (fun k _ => by
          rw [hfav_eq k, ite_eq_left h]
          exact not_le.2 (by linarith))
      rw [hempty] at h1
      simp only [Finset.card_empty, Nat.cast_zero, mul_zero, Fintype.card_fin] at h1
      norm_num at h1
    · have hempty : Finset.univ.filter (fun k => τ ≤ fav k τ) = ∅ :=
        Finset.filter_false_of_mem (fun k _ => by
          rw [hfav_eq k, ite_eq_right h]
          exact not_le.2 (by linarith))
      rw [hempty] at h2
      simp only [Finset.card_empty, Nat.cast_zero, mul_zero, Fintype.card_fin] at h2
      norm_num at h2


end ForeseenPoolCRRA

end

#print axioms ForeseenPoolCRRA.foreseen_pool_of_supplied_equilibrium_graph
#print axioms ForeseenPoolCRRA.foreseen_pool_of_supplied_equilibrium_graph_witness
#print axioms ForeseenPoolCRRA.foreseen_pool_hU_drop_NEGATIVE
