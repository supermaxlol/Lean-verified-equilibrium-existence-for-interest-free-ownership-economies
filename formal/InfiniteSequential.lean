import SequentialEconomy

/-! Stage 843: an infinite horizon with a budget at every date.

**Status: PROVED.**

Time is an infinite sequence of periods `k = 0, 1, 2, …`. Each period is a finite sequential economy of stage 840:
it has its own dates `d ∈ D` (so production can take inputs at early dates of the period and deliver outputs at
later ones), its own goods, technologies, endowments and capital-call bounds, all of which may change from period to
period. Households and enterprises persist, and ownership shares are the same in every period. A household values a
whole infinite path by `Σ_k β^k U_k(x_k)` with `0 ≤ β < 1` and every `U_k` between `0` and `B`.

`infinite_sequential` proves that there is an infinite-horizon equilibrium: a price path for every period and date,
production plans and consumption paths such that, at every date of every period, enterprises maximise value,
markets clear, every household satisfies its budget for that date, and every owner's wealth at that date is positive;
and no infinite consumption path that satisfies every date budget gives a household higher discounted utility
(the infinite sum converges for every path).

Not claimed: production or storage that links one period to the next (a plan cannot carry goods across periods);
efficiency of the infinite path; uniqueness. Within a period the finite theory of 840 applies unchanged.
-/

noncomputable section
open scoped BigOperators
open Finset GEOverlap MaximumTheorem ArrowDebreu SequentialEconomy

namespace InfiniteSequential

variable {I J D G : Type*} [Fintype I] [Fintype J] [Fintype D] [Fintype G] [Nonempty D] [Nonempty G]
  [DecidableEq D] [DecidableEq G]

/-- Discounted utility of a bounded path is summable. -/
theorem summable_disc {β B : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (u : ℕ → ℝ) (hu : ∀ k, 0 ≤ u k ∧ u k ≤ B) :
    Summable (fun k => β ^ k * u k) := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg hβ0 k) (hu k).1)
    (fun k => ?_) ((summable_geometric_of_lt_one hβ0 hβ1).mul_right B)
  exact mul_le_mul_of_nonneg_left (hu k).2 (pow_nonneg hβ0 k)

/-- **An infinite-horizon sequential equilibrium.** -/
theorem infinite_sequential (E : ℕ → SeqEconomy I J D G) (hθ : ∀ k, (E k).θ = (E 0).θ)
    (hss : ∀ k (i : I) (x x' : D × G → ℝ), (E k).U i x < (E k).U i x' → ∀ t : ℝ, 0 < t → t < 1 →
      (E k).U i x < (E k).U i ((1 - t) • x + t • x'))
    {β B : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hU : ∀ k i x, 0 ≤ (E k).U i x ∧ (E k).U i x ≤ B) :
    ∃ p : ℕ → D × G → ℝ, ∃ x : ℕ → I → D × G → ℝ, ∃ y : ℕ → J → D × G → ℝ,
      (∀ k, p k ∈ Pset D G) ∧
      (∀ k j, y k j ∈ (E k).Y j ∧ ∀ y' ∈ (E k).Y j, val (p k) y' ≤ val (p k) (y k j)) ∧
      (∀ k s, ∑ i, x k i s ≤ ∑ i, (E k).ω i s + ∑ j, y k j s) ∧
      (∀ k i, (∀ s, 0 ≤ x k i s) ∧
        ∀ d, vd (p k) d (x k i) ≤ vd (p k) d ((E k).ω i) + ∑ j, (E 0).θ i j * vd (p k) d (y k j)) ∧
      (∀ k i d, 0 < vd (p k) d ((E k).ω i) + ∑ j, (E 0).θ i j * vd (p k) d (y k j)) ∧
      (∀ i, Summable (fun k => β ^ k * (E k).U i (x k i)) ∧
        ∀ x' : ℕ → D × G → ℝ, (∀ k s, 0 ≤ x' k s) →
          (∀ k d, vd (p k) d (x' k) ≤ vd (p k) d ((E k).ω i) + ∑ j, (E 0).θ i j * vd (p k) d (y k j)) →
          ∑' k, β ^ k * (E k).U i (x' k) ≤ ∑' k, β ^ k * (E k).U i (x k i)) := by
  choose p hp x y hy hx hf using fun k => (E k).sequential_equilibrium (hss k)
  refine ⟨p, x, y, hp, hy, hf, fun k i => ⟨(hx k i).1, fun d => hθ k ▸ (hx k i).2.1 d⟩,
    fun k i d => hθ k ▸ (E k).owner_solvent_each_date (p k) (hp k) (y k) (fun j => (hy k j).1) i d,
    fun i => ⟨summable_disc hβ0 hβ1 _ (fun k => hU k i _), fun x' hx'0 hx'b => ?_⟩⟩
  refine Summable.tsum_le_tsum (fun k => ?_) (summable_disc hβ0 hβ1 _ (fun k => hU k i _))
    (summable_disc hβ0 hβ1 _ (fun k => hU k i _))
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hβ0 k)
  exact (hx k i).2.2 (x' k) (hx'0 k) (fun d => (hθ k).symm ▸ hx'b k d)


/-- Concrete one-household, one-enterprise, one-date, one-good sequential economy
used by the Stage 843 witness and NEGATIVE: constant utility `1 / 2`, unit
endowment, full ownership, zero production only, no capital calls. -/
def witnessSeqEconomy : SeqEconomy Unit Unit Unit Unit where
  U := fun _ _ => 1 / 2
  U_cont := fun _ => continuous_const
  U_qc := fun _ r x hx _y _hy _a _b _ha _hb _hab => ⟨Set.mem_univ _, hx.2⟩
  ω := fun _ _ => 1
  ω_pos := fun _ _ => by norm_num
  θ := fun _ _ => 1
  θ_nonneg := fun _ _ => by norm_num
  θ_sum := fun _ => by simp
  Y := fun _ => {(0 : Unit × Unit → ℝ)}
  Y_compact := fun _ => isCompact_singleton
  Y_convex := fun _ => convex_singleton _
  Y_zero := fun _ => rfl
  M := 1
  M_nonneg := by norm_num
  c := fun _ _ => 0
  Y_call := fun _ y hy _ => by
    rw [Set.mem_singleton_iff.1 hy]
    norm_num
  funded := fun _ _ => by simp

/-- Witness (Stage 843): `infinite_sequential` applied by name to the constant
sequence of `witnessSeqEconomy` economies with discount factor `β = 1 / 2`
(and utility bound `B = 1`), exporting the full infinite-horizon equilibrium
conclusion. -/
theorem infinite_sequential_witness :
    ∃ p : ℕ → Unit × Unit → ℝ, ∃ x : ℕ → Unit → Unit × Unit → ℝ,
      ∃ y : ℕ → Unit → Unit × Unit → ℝ,
      (∀ k, p k ∈ Pset Unit Unit) ∧
      (∀ k j, y k j ∈ witnessSeqEconomy.Y j ∧
        ∀ y' ∈ witnessSeqEconomy.Y j, val (p k) y' ≤ val (p k) (y k j)) ∧
      (∀ k s, ∑ i, x k i s ≤ ∑ i, witnessSeqEconomy.ω i s + ∑ j, y k j s) ∧
      (∀ k i, (∀ s, 0 ≤ x k i s) ∧
        ∀ d, vd (p k) d (x k i) ≤ vd (p k) d (witnessSeqEconomy.ω i) +
          ∑ j, witnessSeqEconomy.θ i j * vd (p k) d (y k j)) ∧
      (∀ k i d, 0 < vd (p k) d (witnessSeqEconomy.ω i) +
        ∑ j, witnessSeqEconomy.θ i j * vd (p k) d (y k j)) ∧
      (∀ i, Summable (fun k => (1 / 2 : ℝ) ^ k * witnessSeqEconomy.U i (x k i)) ∧
        ∀ x' : ℕ → Unit × Unit → ℝ, (∀ k s, 0 ≤ x' k s) →
          (∀ k d, vd (p k) d (x' k) ≤ vd (p k) d (witnessSeqEconomy.ω i) +
            ∑ j, witnessSeqEconomy.θ i j * vd (p k) d (y k j)) →
          ∑' k, (1 / 2 : ℝ) ^ k * witnessSeqEconomy.U i (x' k) ≤
            ∑' k, (1 / 2 : ℝ) ^ k * witnessSeqEconomy.U i (x k i)) := by
  refine infinite_sequential (I := Unit) (J := Unit) (D := Unit) (G := Unit)
    (β := (1 / 2 : ℝ)) (B := (1 : ℝ)) (fun _ => witnessSeqEconomy) (fun _ => rfl) ?_
    (by norm_num) (by norm_num) ?_
  · intro _k _i _x _x' h _t _ht0 _ht1
    exact absurd h (lt_irrefl (1 / 2 : ℝ))
  · intro _k _i _x
    refine ⟨?_, ?_⟩
    · show (0 : ℝ) ≤ 1 / 2
      norm_num
    · show (1 / 2 : ℝ) ≤ 1
      norm_num

/-- NEGATIVE (Stage 843): the same constant sequence of `witnessSeqEconomy`
economies with discount factor `β = 1`, dropping the single named hypothesis
`hβ1` (`β < 1`; `hθ`, `hss`, `hβ0` and `hU` with `B = 1` still hold). The
headline conclusion is then false: utility is constantly `1 / 2`, so the
required summability of `fun k => (1 : ℝ) ^ k * (1 / 2)` fails. -/
theorem infinite_sequential_NEGATIVE :
    ¬ ∃ p : ℕ → Unit × Unit → ℝ, ∃ x : ℕ → Unit → Unit × Unit → ℝ,
      ∃ y : ℕ → Unit → Unit × Unit → ℝ,
      (∀ k, p k ∈ Pset Unit Unit) ∧
      (∀ k j, y k j ∈ witnessSeqEconomy.Y j ∧
        ∀ y' ∈ witnessSeqEconomy.Y j, val (p k) y' ≤ val (p k) (y k j)) ∧
      (∀ k s, ∑ i, x k i s ≤ ∑ i, witnessSeqEconomy.ω i s + ∑ j, y k j s) ∧
      (∀ k i, (∀ s, 0 ≤ x k i s) ∧
        ∀ d, vd (p k) d (x k i) ≤ vd (p k) d (witnessSeqEconomy.ω i) +
          ∑ j, witnessSeqEconomy.θ i j * vd (p k) d (y k j)) ∧
      (∀ k i d, 0 < vd (p k) d (witnessSeqEconomy.ω i) +
        ∑ j, witnessSeqEconomy.θ i j * vd (p k) d (y k j)) ∧
      (∀ i, Summable (fun k => (1 : ℝ) ^ k * witnessSeqEconomy.U i (x k i)) ∧
        ∀ x' : ℕ → Unit × Unit → ℝ, (∀ k s, 0 ≤ x' k s) →
          (∀ k d, vd (p k) d (x' k) ≤ vd (p k) d (witnessSeqEconomy.ω i) +
            ∑ j, witnessSeqEconomy.θ i j * vd (p k) d (y k j)) →
          ∑' k, (1 : ℝ) ^ k * witnessSeqEconomy.U i (x' k) ≤
            ∑' k, (1 : ℝ) ^ k * witnessSeqEconomy.U i (x k i)) := by
  rintro ⟨_p, _x, _y, _hp, _hy, _hf, _hx, _hsolv, hlast⟩
  have hsum := (hlast ()).1
  simp only [one_pow, one_mul] at hsum
  have hconst : Summable (fun _ : ℕ => (1 / 2 : ℝ)) := hsum
  have hlim := hconst.tendsto_atTop_zero
  have heq : (1 / 2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  norm_num at heq

end InfiniteSequential

#print axioms InfiniteSequential.summable_disc
#print axioms InfiniteSequential.infinite_sequential
#print axioms InfiniteSequential.infinite_sequential_witness
#print axioms InfiniteSequential.infinite_sequential_NEGATIVE
