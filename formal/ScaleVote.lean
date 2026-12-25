import ChosenScale
import PoolVote

/-! Stage 540: owners vote on the share of savings spent on scale.

**Status: PROVED.**

Stage 537 shows that some `σ*` maximises the growth bound `φ σ = min (A σ) (B σ)` (falling savings side `A`, rising
scale side `B`), but leaves open who sets `σ`. Here owners vote. Each owner `k` may hold different beliefs about the
two sides (`A k`, `B k`), and values `σ` through `h k (φ k σ)` with `h k` rising: more growth bound is better.

(i) `peak_left`, `peak_right`: the bound `min A B` is single-peaked around any of its maximisers.
(ii) `vote_undefeated`: the weighted median of the owners' best shares is beaten by no share in the set, by any
     majority of weight.
(iii) `shared_unanimous`: when owners share the same beliefs, the growth-maximising share is weakly preferred by every
      owner to every other share.
(iv) `scale_vote`: stage 527's sides, with owner-specific `β0 L`, `dep`, `κ`: a median share exists on `[0, σm]`.

Limits: owners here value the growth bound only. Owners who also value what is paid out now are stage 548
(`PayoutVote`): a median share still exists with concave values, and the vote need not pick the growth-maximising share. The bound is a sufficient condition
for growth (stage 527), not the growth rate itself.

**Witness/NEGATIVE (fix pass).** `scale_vote_witness` applies `scale_vote` to one owner with `c = ![4]`,
`dep = ![0]`, `κ = ![1]`, `σm = 1/2`, value `h k = id` and weight `w = ![1]`.
`scale_vote_hσm0_drop_NEGATIVE` drops `hσm0` (`0 ≤ σm`) at `σm = -1/2` for the same owner, retaining `hc`, `hκ`,
`hσm`, `hh` and `hw`: the interval `Icc 0 (-1/2)` is empty, so no median share in it exists. A single owner makes
the median step degenerate; this does not test disagreement between owners. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Set

namespace ScaleVote

/-- (i) Left of a maximiser the bound rises. -/
theorem peak_left {A B : ℝ → ℝ} {I : Set ℝ} (hA : AntitoneOn A I) (hB : MonotoneOn B I) {t : ℝ}
    (ht : t ∈ I) (hmax : ∀ σ ∈ I, min (A σ) (B σ) ≤ min (A t) (B t)) {a b : ℝ} (ha : a ∈ I)
    (hb : b ∈ I) (hab : a ≤ b) (hbt : b ≤ t) : min (A a) (B a) ≤ min (A b) (B b) := by
  refine le_min ?_ ((min_le_right _ _).trans (hB ha hb hab))
  exact (hmax a ha).trans ((min_le_left _ _).trans (hA hb ht hbt))

/-- (i) Right of a maximiser the bound falls. -/
theorem peak_right {A B : ℝ → ℝ} {I : Set ℝ} (hA : AntitoneOn A I) (hB : MonotoneOn B I) {t : ℝ}
    (ht : t ∈ I) (hmax : ∀ σ ∈ I, min (A σ) (B σ) ≤ min (A t) (B t)) {a b : ℝ} (ha : a ∈ I)
    (hb : b ∈ I) (htb : t ≤ b) (hba : b ≤ a) : min (A a) (B a) ≤ min (A b) (B b) := by
  refine le_min ((min_le_left _ _).trans (hA hb ha hba)) ?_
  exact (hmax a ha).trans ((min_le_right _ _).trans (hB ht hb htb))

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- (ii) The median best share is beaten by no share. -/
theorem vote_undefeated {I : Set ℝ} {A B : ι → ℝ → ℝ} (hA : ∀ k, AntitoneOn (A k) I)
    (hB : ∀ k, MonotoneOn (B k) I) {t : ι → ℝ} (ht : ∀ k, t k ∈ I)
    (hmax : ∀ k, ∀ σ ∈ I, min (A k σ) (B k σ) ≤ min (A k (t k)) (B k (t k)))
    {h : ι → ℝ → ℝ} (hh : ∀ k, Monotone (h k)) {w : ι → ℝ} (hw : ∀ k, 0 ≤ w k) :
    ∃ i, ∀ σ ∈ I, ∑ k, w k ≤ 2 * ∑ k ∈ Finset.univ.filter
      (fun k => h k (min (A k σ) (B k σ)) ≤ h k (min (A k (t i)) (B k (t i)))), w k := by
  obtain ⟨i, h1, h2⟩ := PoolVote.weighted_median w t hw
  refine ⟨i, fun σ hσ => ?_⟩
  rcases le_total σ (t i) with hs | hs
  · refine h2.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_
      fun k _ _ => hw k) zero_le_two)
    intro k hk
    have hik := (Finset.mem_filter.1 hk).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      hh k (peak_left (hA k) (hB k) (ht k) (hmax k) hσ (ht i) hs hik)⟩
  · refine h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_
      fun k _ _ => hw k) zero_le_two)
    intro k hk
    have hki := (Finset.mem_filter.1 hk).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      hh k (peak_right (hA k) (hB k) (ht k) (hmax k) hσ (ht i) hki hs)⟩

omit [Fintype ι] [Nonempty ι] in
/-- (iii) Shared beliefs: every owner weakly prefers the growth-maximising share. -/
theorem shared_unanimous {I : Set ℝ} {A B : ℝ → ℝ} {t : ℝ}
    (hmax : ∀ σ ∈ I, min (A σ) (B σ) ≤ min (A t) (B t)) {h : ι → ℝ → ℝ}
    (hh : ∀ k, Monotone (h k)) : ∀ k, ∀ σ ∈ I, h k (min (A σ) (B σ)) ≤ h k (min (A t) (B t)) :=
  fun k σ hσ => hh k (hmax σ hσ)

open ChosenScale in
/-- (iv) Stage 527's sides with owner-specific beliefs: a median share on `[0, σm]` beaten by no share. -/
theorem scale_vote {c dep κ : ι → ℝ} (hc : ∀ k, 0 ≤ c k) (hκ : ∀ k, 0 ≤ κ k) {σm : ℝ}
    (hσm0 : 0 ≤ σm) (hσm : σm < 1) {h : ι → ℝ → ℝ} (hh : ∀ k, Monotone (h k)) {w : ι → ℝ}
    (hw : ∀ k, 0 ≤ w k) :
    ∃ m ∈ Icc 0 σm, ∀ σ ∈ Icc 0 σm, ∑ k, w k ≤ 2 * ∑ k ∈ Finset.univ.filter
      (fun k => h k (min (A (c k) σ) (B (dep k) (κ k) σ))
        ≤ h k (min (A (c k) m) (B (dep k) (κ k) m))), w k := by
  have hbest : ∀ k, ∃ σs ∈ Icc 0 σm, ∀ σ ∈ Icc 0 σm,
      min (A (c k) σ) (B (dep k) (κ k) σ) ≤ min (A (c k) σs) (B (dep k) (κ k) σs) := fun k => by
    obtain ⟨hAc, hBc⟩ := AB_cont (c := c k) (dep := dep k) (κ := κ k) hσm
    exact best_exists hσm0 (A_anti (hc k) σm) (B_mono (hκ k) hσm) hAc hBc
  choose t ht hmax using hbest
  obtain ⟨i, hi⟩ := vote_undefeated (A := fun k => A (c k)) (B := fun k => B (dep k) (κ k))
    (fun k => A_anti (hc k) σm) (fun k => B_mono (hκ k) hσm) ht hmax hh hw
  exact ⟨t i, ht i, hi⟩

/-- Witness for `scale_vote`: one owner (`Fin 1`) with savings-side
coefficient `c = ![4]`, `dep = ![0]`, `κ = ![1]`, cap `σm = 1/2`, value
function `h k = id` and weight `w = ![1]`. The named hypotheses `hc`,
`hκ`, `hσm0`, `hσm`, `hh` and `hw` are checked, and `scale_vote` gives a
median share on `[0, 1/2]` beaten by no share in the interval. -/
theorem scale_vote_witness :
    ∃ m ∈ Icc (0 : ℝ) (1 / 2), ∀ σ ∈ Icc (0 : ℝ) (1 / 2),
      ∑ k : Fin 1, (![1] : Fin 1 → ℝ) k ≤ 2 * ∑ k ∈ Finset.univ.filter
        (fun k : Fin 1 => (fun (_ : Fin 1) (x : ℝ) => x) k
            (min (ChosenScale.A ((![4] : Fin 1 → ℝ) k) σ)
              (ChosenScale.B ((![0] : Fin 1 → ℝ) k) ((![1] : Fin 1 → ℝ) k) σ))
          ≤ (fun (_ : Fin 1) (x : ℝ) => x) k
            (min (ChosenScale.A ((![4] : Fin 1 → ℝ) k) m)
              (ChosenScale.B ((![0] : Fin 1 → ℝ) k) ((![1] : Fin 1 → ℝ) k) m))),
        (![1] : Fin 1 → ℝ) k :=
  scale_vote (ι := Fin 1) (c := ![4]) (dep := ![0]) (κ := ![1]) (σm := 1 / 2)
    (h := fun (_ : Fin 1) (x : ℝ) => x) (w := ![1])
    (fun k => by fin_cases k ; norm_num) (fun k => by fin_cases k ; norm_num)
    (by norm_num) (by norm_num) (fun _ => monotone_id)
    (fun k => by fin_cases k ; norm_num)

/-- NEGATIVE for `scale_vote`: same single owner (`c = ![4]`, `dep = ![0]`,
`κ = ![1]`, `h k = id`, `w = ![1]`, with `hc`, `hκ`, `hσm`, `hh`, `hw`
retained), but the named hypothesis `hσm0` (`0 ≤ σm`) is dropped at
`σm = -1/2`. The interval `Icc 0 (-1/2)` is empty, so no median share in
it exists and the conclusion of `scale_vote` fails. -/
theorem scale_vote_hσm0_drop_NEGATIVE :
    (∀ k : Fin 1, 0 ≤ (![4] : Fin 1 → ℝ) k) ∧
      (∀ k : Fin 1, 0 ≤ (![1] : Fin 1 → ℝ) k) ∧
      (-1 / 2 : ℝ) < 1 ∧
      (∀ k : Fin 1, Monotone ((fun (_ : Fin 1) (x : ℝ) => x) k)) ∧
      (∀ k : Fin 1, 0 ≤ (![1] : Fin 1 → ℝ) k) ∧
      ¬ (0 : ℝ) ≤ -1 / 2 ∧
      ¬ ∃ m ∈ Icc (0 : ℝ) (-1 / 2), ∀ σ ∈ Icc (0 : ℝ) (-1 / 2),
        ∑ k : Fin 1, (![1] : Fin 1 → ℝ) k ≤ 2 * ∑ k ∈ Finset.univ.filter
          (fun k : Fin 1 => (fun (_ : Fin 1) (x : ℝ) => x) k
              (min (ChosenScale.A ((![4] : Fin 1 → ℝ) k) σ)
                (ChosenScale.B ((![0] : Fin 1 → ℝ) k) ((![1] : Fin 1 → ℝ) k) σ))
            ≤ (fun (_ : Fin 1) (x : ℝ) => x) k
              (min (ChosenScale.A ((![4] : Fin 1 → ℝ) k) m)
                (ChosenScale.B ((![0] : Fin 1 → ℝ) k) ((![1] : Fin 1 → ℝ) k) m))),
          (![1] : Fin 1 → ℝ) k := by
  refine ⟨fun k => by fin_cases k ; norm_num, fun k => by fin_cases k ; norm_num,
    by norm_num, fun _ => monotone_id, fun k => by fin_cases k ; norm_num,
    by norm_num, fun hex => ?_⟩
  obtain ⟨m, hm, -⟩ := hex
  linarith [hm.1, hm.2]

end ScaleVote

end

#print axioms ScaleVote.peak_left
#print axioms ScaleVote.vote_undefeated
#print axioms ScaleVote.shared_unanimous
#print axioms ScaleVote.scale_vote
#print axioms ScaleVote.scale_vote_witness
#print axioms ScaleVote.scale_vote_hσm0_drop_NEGATIVE
