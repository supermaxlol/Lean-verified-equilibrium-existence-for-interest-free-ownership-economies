import SelectProfile
import NetMaster

/-! Stage 712: the retention rate chosen by a vote (689's open item; A2 of CLOSE_PLAN).

689/702/703 took the share `λ` of the protection surplus carried as reserve as GIVEN. 711 allows any rule
`Λ(state, shock, realised state) ∈ [0, 1]`. Here the rule is a vote: each household `k` has an ideal retention
rate `t_k ∈ [0, 1]` and a weight `w_k ≥ 0` (both may depend on the state), and preferences over the rate are
single-peaked at `t_k`.

(i)   `rmed_mem`: the lowest weighted median `rmed w t` lies in `[0, 1]`.
(ii)  `rmed_low`, `rmed_high`: it is a weighted median: at least half the weight has ideal rate at or below it, and
      at least half at or above it.
(iii) `rmed_undefeated`: against ANY alternative rate `x`, at least half the weight weakly prefers `rmed` (the
      median voter theorem, single-peaked preferences).
(iv)  `voted_path`: with `Λ(p, ξ, s) = rmed (w p ξ s) (t p ξ s)`, 711's master loop has exactly one path for every
      sequence of shocks and states. The retention rate is then chosen inside the model, not given.

Not claimed: derivation of the ideal rates `t_k` from households' intertemporal problems (they are taken as
state-dependent primitives); strategic voting.
Status: PARTIAL. Ideal retention rates, weights and single peaked preferences are supplied. Deriving ideal points from household optimisation is OPEN. Later stages partly close it.
Update 2026-12-02: partly closed by later stages: ideal points taken as given (723, 745). The rest stays OPEN.
-/
noncomputable section
open scoped BigOperators
open scoped Classical
open Finset Set

namespace RetentionVote
open ControlVotesForeseen SelectProfile

variable {ι : Type*} [Fintype ι]

/-- The lowest weighted median of ideal rates in `[0, 1]`. -/
def rmed (w t : ι → ℝ) : ℝ := sInf {m | m ∈ Icc (0 : ℝ) 1 ∧ Low w t m}

section
variable {w t : ι → ℝ} (hw : ∀ k, 0 ≤ w k) (ht : ∀ k, t k ∈ Icc (0 : ℝ) 1)
include hw ht

lemma one_mem : (1 : ℝ) ∈ {m | m ∈ Icc (0 : ℝ) 1 ∧ Low w t m} := by
  refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
  unfold Low
  rw [filter_true_of_mem fun k _ => (ht k).2]
  have : 0 ≤ ∑ k, w k := sum_nonneg fun k _ => hw k
  linarith

omit hw ht in
lemma bdd : BddBelow {m | m ∈ Icc (0 : ℝ) 1 ∧ Low w t m} := ⟨0, fun _m hm => hm.1.1⟩

/-- (i) The median rate lies in `[0, 1]`. -/
theorem rmed_mem : rmed w t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_csInf ⟨1, one_mem hw ht⟩ fun _m hm => hm.1.1, csInf_le (bdd (w := w) (t := t)) (one_mem hw ht)⟩

/-- (ii) At least half the weight is at or below it. -/
theorem rmed_low : Low w t (rmed w t) :=
  low_inf hw ⟨1, one_mem hw ht⟩ fun _m hm => hm.2

/-- (ii) At least half the weight is at or above it. -/
theorem rmed_high : High w t (rmed w t) := by
  by_contra hH
  obtain ⟨m', hm0, hlt, hl⟩ := low_of_not_high hw (fun k => (ht k).1) hH
  have hm1 : m' ≤ 1 := hlt.le.trans (rmed_mem hw ht).2
  have := csInf_le (bdd (w := w) (t := t)) (show m' ∈ {m | m ∈ Icc (0 : ℝ) 1 ∧ Low w t m} from ⟨⟨hm0, hm1⟩, hl⟩)
  exact absurd hlt (not_lt.2 this)

/-- (iii) No alternative rate is preferred by a strict majority of the weight. -/
theorem rmed_undefeated {U : ι → ℝ → ℝ}
    (hsp : ∀ k a b, (t k ≤ a ∧ a ≤ b) ∨ (b ≤ a ∧ a ≤ t k) → U k b ≤ U k a) (x : ℝ) :
    ∑ k, w k ≤ 2 * ∑ k ∈ univ.filter (fun k => U k x ≤ U k (rmed w t)), w k := by
  rcases le_total (rmed w t) x with hx | hx
  · have hL := rmed_low hw ht
    unfold Low at hL
    have hsub : univ.filter (fun k => t k ≤ rmed w t) ⊆ univ.filter (fun k => U k x ≤ U k (rmed w t)) :=
      fun k hk => Finset.mem_filter.2 ⟨Finset.mem_univ _, hsp k _ _ (Or.inl ⟨(Finset.mem_filter.1 hk).2, hx⟩)⟩
    have := sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hw k
    linarith
  · have hH := rmed_high hw ht
    unfold High at hH
    have hsub : univ.filter (fun k => rmed w t ≤ t k) ⊆ univ.filter (fun k => U k x ≤ U k (rmed w t)) :=
      fun k hk => Finset.mem_filter.2 ⟨Finset.mem_univ _, hsp k _ _ (Or.inr ⟨hx, (Finset.mem_filter.1 hk).2⟩)⟩
    have := sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hw k
    linarith

end

open OverlapUniqueness OverlapHeteroExistence EndogenousCycle InstalledCapital JointLoop PooledLoop
  Reserves OperatingCost OutsideClaims CombinedLoop EndogenousMenu FailureLoop FullCycle NetVote MasterLoop
  NetMaster

/-- (iv) The master loop with a voted retention rate has exactly one path. -/
theorem voted_path {Sx J Hh Ξ : Type*} [Fintype Sx] [Fintype J] [Fintype Hh] [Nonempty Hh]
    {Av : (J → ℝ) → Finset J} {P : ∀ X : J → ℝ, Ξ → (J → ℝ) → Setup Sx (Av X) Hh}
    {oc : ∀ X : J → ℝ, Ξ → Sx → Av X → ℝ} {ω : J → Icc (0 : ℝ) 1} {F : Sx → J → Prop}
    {dS : Sx → J → ℝ} {lr : J → ℝ} (hd1 : ∀ s j, dS s j ≤ 1) (hr0 : ∀ j, 0 ≤ lr j) (hr1 : ∀ j, lr j < 1)
    {wv tv : MSt Hh J → Ξ → Sx → ι → ℝ} (hw : ∀ p ξ s k, 0 ≤ wv p ξ s k)
    (ht : ∀ p ξ s k, tv p ξ s k ∈ Icc (0 : ℝ) 1) {p0 : MSt Hh J} (hp0 : MOk p0)
    (ξ : ℕ → Ξ) (σ : ℕ → Sx) :
    ∃ Pa : ℕ → MSt Hh J,
      (Pa 0 = p0 ∧ ∀ t, NMStep Av P oc ω F dS lr (fun p ξ s => rmed (wv p ξ s) (tv p ξ s))
        (Pa t) (ξ t) (σ t) (Pa (t + 1))) ∧
      (∀ t, MOk (Pa t)) ∧
      ∀ Qa : ℕ → MSt Hh J,
        (Qa 0 = p0 ∧ ∀ t, NMStep Av P oc ω F dS lr (fun p ξ s => rmed (wv p ξ s) (tv p ξ s))
          (Qa t) (ξ t) (σ t) (Qa (t + 1))) → Qa = Pa :=
  nmpath_exists_unique hd1 (fun p ξ s => (rmed_mem (hw p ξ s) (ht p ξ s)).1)
    (fun p ξ s => (rmed_mem (hw p ξ s) (ht p ξ s)).2) hr0 hr1 hp0 ξ σ

/-! ## Concrete witness and NEGATIVE for `voted_path`

One state, one project, one household, one shock, one voter
(`Fin 1` throughout), menu `Av = fun _ => Finset.univ` with 682's
`menuUnitSetup` on the menu type, operating cost `oc = 0`,
outside share `ω = 1 / 2`, no failure (`F = fun _ _ => False`),
depreciation `dS = fun _ _ => 1 / 2`, learning rate
`lr = fun _ => 1 / 2`, vote weight `wv = fun _ _ _ _ => 1` and
ideal rate `tv = fun _ _ _ _ => 1 / 2`, so the retention rule is
the voted median of the single ideal rate `1 / 2`. Initial
savings, installed holdings and reserve all `1`, initial
contract value `8`, shock and state sequences `fun _ => 0`. The
witness applies `voted_path` by name. The NEGATIVE keeps the
same menu, setup family, operating cost, outside share, failure
event, learning rate, vote weight, ideal rate, initial state and
sequences, retains `hr0`, `hr1`, `hw`, `ht` and `hp0`, but takes
`dS = fun _ _ => 2`, dropping the named hypothesis
`hd1 : ∀ s j, dS s j ≤ 1`; the first step then forces next
holdings `(1 - 2) * (1 + u 0 ⟨0, _⟩) ≤ -1`, contradicting
admissibility, so no path as in the conclusion exists. -/

/-- Non-vacuity witness: `voted_path` applied by name to the
menu unit setup with a single voter of weight `1` and ideal
retention rate `1 / 2`. -/
theorem voted_path_witness :
    ∃ Pa : ℕ → MSt (Fin 1) (Fin 1),
      (Pa 0 = ((fun _ => (1 : ℝ)), fun _ _ => (1 : ℝ), (1 : ℝ), fun _ => (8 : ℝ)) ∧
        ∀ t, NMStep (fun _ => Finset.univ) (fun _ _ _ => menuUnitSetup)
          (fun _ _ _ _ => (0 : ℝ))
          (fun _ : Fin 1 => (⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1))
          (fun _ _ => False) (fun _ _ => (1 / 2 : ℝ)) (fun _ => (1 / 2 : ℝ))
          (fun _p _ξ _s => rmed (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 / 2 : ℝ)))
          (Pa t) (0 : Fin 1) (0 : Fin 1) (Pa (t + 1))) ∧
      (∀ t, MOk (Pa t)) ∧
      ∀ Qa : ℕ → MSt (Fin 1) (Fin 1),
        (Qa 0 = ((fun _ => (1 : ℝ)), fun _ _ => (1 : ℝ), (1 : ℝ), fun _ => (8 : ℝ)) ∧
          ∀ t, NMStep (fun _ => Finset.univ) (fun _ _ _ => menuUnitSetup)
            (fun _ _ _ _ => (0 : ℝ))
            (fun _ : Fin 1 => (⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1))
            (fun _ _ => False) (fun _ _ => (1 / 2 : ℝ)) (fun _ => (1 / 2 : ℝ))
            (fun _p _ξ _s => rmed (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 / 2 : ℝ)))
            (Qa t) (0 : Fin 1) (0 : Fin 1) (Qa (t + 1))) →
        Qa = Pa :=
  voted_path (ι := Fin 1) (Sx := Fin 1) (J := Fin 1) (Hh := Fin 1) (Ξ := Fin 1)
    (Av := fun _ => Finset.univ) (P := fun _ _ _ => menuUnitSetup)
    (oc := fun _ _ _ _ => (0 : ℝ))
    (ω := fun _ : Fin 1 => (⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1))
    (F := fun _ _ => False) (dS := fun _ _ => (1 / 2 : ℝ)) (lr := fun _ => (1 / 2 : ℝ))
    (wv := fun _ _ _ _ => (1 : ℝ)) (tv := fun _ _ _ _ => (1 / 2 : ℝ))
    (p0 := (((fun _ : Fin 1 => (1 : ℝ)), (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)),
      (1 : ℝ), (fun _ : Fin 1 => (8 : ℝ))) : MSt (Fin 1) (Fin 1)))
    (fun _ _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ _ _ _ => zero_le_one)
    (fun _ _ _ _ => ⟨by norm_num, by norm_num⟩)
    ⟨fun _ => one_pos, fun _ _ => zero_le_one, zero_le_one, fun _ => by norm_num⟩
    (fun _ => (0 : Fin 1)) (fun _ => (0 : Fin 1))

/-- NEGATIVE: the same menu, setup family, operating cost,
outside share, failure event, learning rate, vote weight, ideal
rate, initial state and sequences with depreciation
`dS = fun _ _ => 2`. `hr0`, `hr1`, `hw`, `ht` and `hp0` are
retained, the named hypothesis `hd1` is dropped, and the
conclusion fails: any first step gives next holdings
`(1 - 2) * (1 + u 0 ⟨0, _⟩) ≤ -1`. -/
theorem voted_path_hd1_drop_NEGATIVE :
    (∀ _j : Fin 1, (0 : ℝ) ≤ 1 / 2) ∧ (∀ _j : Fin 1, (1 / 2 : ℝ) < 1) ∧
    (∀ _p : MSt (Fin 1) (Fin 1), ∀ _ξ _s _k : Fin 1, (0 : ℝ) ≤ 1) ∧
    (∀ _p : MSt (Fin 1) (Fin 1), ∀ _ξ _s _k : Fin 1, (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1) ∧
    MOk (((fun _ : Fin 1 => (1 : ℝ)), (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)), (1 : ℝ),
      (fun _ : Fin 1 => (8 : ℝ))) : MSt (Fin 1) (Fin 1)) ∧
    ¬ (∀ _s _j : Fin 1, (2 : ℝ) ≤ 1) ∧
    ¬ ∃ Pa : ℕ → MSt (Fin 1) (Fin 1),
      (Pa 0 = ((fun _ => (1 : ℝ)), fun _ _ => (1 : ℝ), (1 : ℝ), fun _ => (8 : ℝ)) ∧
        ∀ t, NMStep (fun _ => Finset.univ) (fun _ _ _ => menuUnitSetup)
          (fun _ _ _ _ => (0 : ℝ))
          (fun _ : Fin 1 => (⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1))
          (fun _ _ => False) (fun _ _ => (2 : ℝ)) (fun _ => (1 / 2 : ℝ))
          (fun _p _ξ _s => rmed (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 / 2 : ℝ)))
          (Pa t) (0 : Fin 1) (0 : Fin 1) (Pa (t + 1))) ∧
      (∀ t, MOk (Pa t)) ∧
      ∀ Qa : ℕ → MSt (Fin 1) (Fin 1),
        (Qa 0 = ((fun _ => (1 : ℝ)), fun _ _ => (1 : ℝ), (1 : ℝ), fun _ => (8 : ℝ)) ∧
          ∀ t, NMStep (fun _ => Finset.univ) (fun _ _ _ => menuUnitSetup)
            (fun _ _ _ _ => (0 : ℝ))
            (fun _ : Fin 1 => (⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1))
            (fun _ _ => False) (fun _ _ => (2 : ℝ)) (fun _ => (1 / 2 : ℝ))
            (fun _p _ξ _s => rmed (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 / 2 : ℝ)))
            (Qa t) (0 : Fin 1) (0 : Fin 1) (Qa (t + 1))) →
        Qa = Pa := by
  refine ⟨fun _ => by norm_num, fun _ => by norm_num,
    fun _ _ _ _ => zero_le_one,
    fun _ _ _ _ => ⟨by norm_num, by norm_num⟩,
    ⟨fun _ => one_pos, fun _ _ => zero_le_one, zero_le_one, fun _ => by norm_num⟩,
    fun hd1 => by
      have h0 := hd1 (0 : Fin 1) (0 : Fin 1)
      norm_num at h0,
    fun hP => ?_⟩
  obtain ⟨Pa, hstep, hadm, _huniq⟩ := hP
  obtain ⟨HA, hk, hH, _hm⟩ := hstep.2 0
  obtain ⟨_q, u, e, _hn, hm, _hr⟩ := hk
  have hm0 := hm 0 ⟨0, Finset.mem_univ 0⟩
  unfold FailureLoop.Dd at hm0
  dsimp only [EndogenousMenu.res] at hm0
  rw [ite_eq_right not_false] at hm0
  have hnext : (Pa (0 + 1)).2.1 0 0 = HA 0 ⟨0, Finset.mem_univ 0⟩ := by
    rw [hH]
    show EndogenousMenu.ext Finset.univ (HA 0) 0 = HA 0 ⟨0, Finset.mem_univ 0⟩
    unfold EndogenousMenu.ext
    exact dite_eq_left (Finset.mem_univ 0)
  have hhold : (Pa 0).2.1 0 0 = 1 := by rw [hstep.1]
  rw [hhold] at hm0
  have hu : 0 ≤ u 0 ⟨0, Finset.mem_univ 0⟩ := (e.kelly 0).nonneg _
  obtain ⟨_hsav, hnn, _hres, _hcon⟩ := hadm (0 + 1)
  have hadm1 : 0 ≤ (Pa (0 + 1)).2.1 0 0 := hnn 0 0
  linarith

end RetentionVote

end

#print axioms RetentionVote.rmed_undefeated
#print axioms RetentionVote.voted_path
#print axioms RetentionVote.voted_path_witness
#print axioms RetentionVote.voted_path_hd1_drop_NEGATIVE
