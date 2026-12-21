import PooledLoop
import ControlVotesForeseen

/-! Stage 684: prices that anticipate every control vote, inside the loop.

In stages 679–683 the control votes are taken after prices are set (507's `votes`), so prices do not anticipate how
projects will be run. Stage 657 (`ControlVotesForeseen.foreseen_profile`) shows, for one period, that some
anticipated profile `τ ∈ [0,1]^J` is for every project a holding-weighted median of the favourites it induces
(Kakutani), so by 653 no rival mixture beats it, project by project. Here that is done at every date of the loop.

The date's setup is `P X τ`: technology, contract and claims at installed capacity `X`, with each project run under
the anticipated mixture `τ` (so the date's prices are formed under `τ`). Holder `k`'s favourite for project `j` is
`fav X j k τ ∈ [0,1]`, its voting weight `w X j k τ ≥ 0`, both continuous in `τ` (657's conditions, via 645/651).
- `Fore X`: the profiles that are, for every project, a weighted median of the favourites they induce.
- `TStep`: the period runs as in stage 680 at `P X τ` for some `τ ∈ Fore X`.

(i)   `fore_nonempty`: at every installed capacity some foreseen profile exists (657).
(ii)  `tstep_exists`: from every state a next state exists with prices anticipating the votes.
(iii) `tpath_sel`: for every selection `σ X ∈ Fore X` there is exactly one path following it, and every step of it
      is a `TStep`; savings stay positive and holdings nonnegative.
(iv)  `tpath_exists`: a path with prices anticipating every control vote at every date exists for every sequence of
      states.

Different beliefs are allowed: favourites and weights are any continuous functions, as in 657. 521's counterexample
concerns a different object (a single foreseen majority RATE under increasing differences) and is not contradicted.
Not claimed: uniqueness of the foreseen profile (so the path is unique only given the selection `σ`); a
selection continuous in `X`; robustness to joint deviations across projects; that 524/507 favourites satisfy the
continuity conditions is 651's on-paper argument, not re-proved here.
Status: PARTIAL. Integrated and compiled in the library. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Set

namespace ForeseenLoop
open OverlapUniqueness OverlapHeteroExistence EndogenousCycle FullCycle InstalledCapital JointLoop
  PooledLoop ControlVotesForeseen

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- Foreseen profiles: for every project a weighted median of the favourites they induce. -/
def Fore (fav w : J → Hh → (J → ℝ) → ℝ) : Set (J → ℝ) :=
  {τ | τ ∈ cube J ∧ ∀ j, Low (fun k => w j k τ) (fun k => fav j k τ) (τ j) ∧
    High (fun k => w j k τ) (fun k => fav j k τ) (τ j)}

/-- One period with prices anticipating the control votes. -/
def TStep (P : (J → ℝ) → (J → ℝ) → Setup Sx J Hh) (fav w : (J → ℝ) → J → Hh → (J → ℝ) → ℝ)
    (d : J → ℝ) (p : (Hh → ℝ) × (Hh → J → ℝ)) (s : Sx) (p' : (Hh → ℝ) × (Hh → J → ℝ)) : Prop :=
  ∃ τ ∈ Fore (fav (Xc p.2)) (w (Xc p.2)), PStep (fun X => P X τ) d p s p'

variable {fav w : (J → ℝ) → J → Hh → (J → ℝ) → ℝ}

/-- (i) Foreseen profiles exist at every capacity. -/
theorem fore_nonempty [Nonempty Hh] (hfav : ∀ X j k, Continuous (fav X j k))
    (hw : ∀ X j k, Continuous (w X j k)) (hw0 : ∀ X j k τ, 0 ≤ w X j k τ)
    (hI : ∀ X j k τ, fav X j k τ ∈ Icc (0 : ℝ) 1) (X : J → ℝ) :
    ∃ τ, τ ∈ Fore (fav X) (w X) := by
  obtain ⟨τ, hc, h⟩ := foreseen_profile (fav := fav X) (w := w X) (hfav X) (hw X) (hw0 X) (hI X)
  exact ⟨τ, hc, h⟩

/-- (ii) A next state exists. -/
theorem tstep_exists [Nonempty Hh] (P : (J → ℝ) → (J → ℝ) → Setup Sx J Hh) (d : J → ℝ)
    (hfav : ∀ X j k, Continuous (fav X j k)) (hw : ∀ X j k, Continuous (w X j k))
    (hw0 : ∀ X j k τ, 0 ≤ w X j k τ) (hI : ∀ X j k τ, fav X j k τ ∈ Icc (0 : ℝ) 1)
    {p : (Hh → ℝ) × (Hh → J → ℝ)} (hS : ∀ h, 0 < p.1 h) (s : Sx) :
    ∃ p', TStep P fav w d p s p' := by
  obtain ⟨τ, hτ⟩ := fore_nonempty hfav hw hw0 hI (Xc p.2)
  obtain ⟨p', hp'⟩ := pstep_exists (fun X => P X τ) d hS s
  exact ⟨p', τ, hτ, hp'⟩

/-- (iii) Exactly one path for each selection of foreseen profiles; every step anticipates the votes. -/
theorem tpath_sel [Nonempty Hh] {P : (J → ℝ) → (J → ℝ) → Setup Sx J Hh} {d : J → ℝ}
    (hd1 : ∀ j, d j ≤ 1) {σ : (J → ℝ) → J → ℝ} (hσ : ∀ X, σ X ∈ Fore (fav X) (w X))
    {p0 : (Hh → ℝ) × (Hh → J → ℝ)} (hp0 : (∀ h, 0 < p0.1 h) ∧ ∀ h j, 0 ≤ p0.2 h j)
    (ω : ℕ → Sx) :
    ∃ Pa : ℕ → (Hh → ℝ) × (Hh → J → ℝ),
      (Pa 0 = p0 ∧ ∀ t, PStep (fun X => P X (σ X)) d (Pa t) (ω t) (Pa (t + 1))) ∧
      (∀ t, TStep P fav w d (Pa t) (ω t) (Pa (t + 1))) ∧
      (∀ t, (∀ h, 0 < (Pa t).1 h) ∧ ∀ h j, 0 ≤ (Pa t).2 h j) ∧
      ∀ Qa : ℕ → (Hh → ℝ) × (Hh → J → ℝ),
        (Qa 0 = p0 ∧ ∀ t, PStep (fun X => P X (σ X)) d (Qa t) (ω t) (Qa (t + 1))) → Qa = Pa := by
  obtain ⟨Pa, ⟨h0, hs⟩, hpos, huniq⟩ :=
    ppath_exists_unique (P := fun X => P X (σ X)) hd1 hp0 ω
  exact ⟨Pa, ⟨h0, hs⟩, fun t => ⟨σ (Xc (Pa t).2), hσ _, hs t⟩, hpos, huniq⟩

/-- (iv) A path with foreseen control at every date exists. -/
theorem tpath_exists [Nonempty Hh] {P : (J → ℝ) → (J → ℝ) → Setup Sx J Hh} {d : J → ℝ}
    (hd1 : ∀ j, d j ≤ 1)
    (hfav : ∀ X j k, Continuous (fav X j k)) (hw : ∀ X j k, Continuous (w X j k))
    (hw0 : ∀ X j k τ, 0 ≤ w X j k τ) (hI : ∀ X j k τ, fav X j k τ ∈ Icc (0 : ℝ) 1)
    {p0 : (Hh → ℝ) × (Hh → J → ℝ)} (hp0 : (∀ h, 0 < p0.1 h) ∧ ∀ h j, 0 ≤ p0.2 h j)
    (ω : ℕ → Sx) :
    ∃ Pa : ℕ → (Hh → ℝ) × (Hh → J → ℝ), Pa 0 = p0 ∧
      (∀ t, TStep P fav w d (Pa t) (ω t) (Pa (t + 1))) ∧
      ∀ t, (∀ h, 0 < (Pa t).1 h) ∧ ∀ h j, 0 ≤ (Pa t).2 h j := by
  choose σ hσ using fore_nonempty hfav hw hw0 hI
  obtain ⟨Pa, ⟨h0, _⟩, ht, hpos, _⟩ := tpath_sel (P := P) hd1 hσ hp0 ω
  exact ⟨Pa, h0, ht, hpos⟩


/-! ## Concrete witness and NEGATIVE for `tpath_exists`

One state, one project, one household (`Fin 1` throughout): the
constant setup family `fun _ _ => unitSetup` (679's unit setup),
constant favourites `fav = fun _ _ _ _ => 1 / 2` and weights
`w = fun _ _ _ _ => 1`, depreciation `d = fun _ => 1 / 2`, initial
savings and installed holdings both `1`, shock sequence
`fun _ => 0`. The NEGATIVE keeps the same setup family, favourites,
weights, initial state and shocks, retains `hfav`, `hw`, `hw0`,
`hI` and `hp0`, but takes `d = fun _ => 2`, dropping the named
hypothesis `hd1 : ∀ j, d j ≤ 1`; the first step then forces next
holdings `(1 - 2) * (1 + u 0 0) ≤ -1`, contradicting admissibility,
so no path as in the conclusion exists. -/

/-- Non-vacuity witness: `tpath_exists` applied by name to the unit
setup with constant favourites and weights, depreciation `1 / 2`. -/
theorem tpath_exists_witness :
    ∃ Pa : ℕ → (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ), Pa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1) ∧
      (∀ t, TStep (fun _ _ => unitSetup) (fun _ _ _ _ => 1 / 2) (fun _ _ _ _ => 1)
        (fun _ => 1 / 2) (Pa t) 0 (Pa (t + 1))) ∧
      ∀ t, (∀ h, 0 < (Pa t).1 h) ∧ ∀ h j, 0 ≤ (Pa t).2 h j :=
  tpath_exists (P := fun _ _ => unitSetup) (d := fun _ => 1 / 2)
    (fav := fun _ _ _ _ => 1 / 2) (w := fun _ _ _ _ => 1)
    (p0 := ((fun _ => (1 : ℝ)), fun _ _ => 1))
    (fun _ => by norm_num) (fun _ _ _ => continuous_const)
    (fun _ _ _ => continuous_const) (fun _ _ _ _ => zero_le_one)
    (fun _ _ _ _ => ⟨by norm_num, by norm_num⟩)
    ⟨fun _ => one_pos, fun _ _ => zero_le_one⟩ (fun _ => 0)

/-- NEGATIVE: the same unit setup, favourites, weights, initial
state and shocks with depreciation `d = fun _ => 2`. `hfav`, `hw`,
`hw0`, `hI` and `hp0` are retained, the named hypothesis `hd1` is
dropped, and the conclusion fails: any first step gives next
holdings `(1 - 2) * (1 + u 0 0) ≤ -1`. -/
theorem tpath_exists_hd1_drop_NEGATIVE :
    (∀ (_X : Fin 1 → ℝ) (_j _k : Fin 1), Continuous (fun _ : Fin 1 → ℝ => (1 / 2 : ℝ))) ∧
    (∀ (_X : Fin 1 → ℝ) (_j _k : Fin 1), Continuous (fun _ : Fin 1 → ℝ => (1 : ℝ))) ∧
    (∀ (_X : Fin 1 → ℝ) (_j _k : Fin 1) (_τ : Fin 1 → ℝ), (0 : ℝ) ≤ 1) ∧
    (∀ (_X : Fin 1 → ℝ) (_j _k : Fin 1) (_τ : Fin 1 → ℝ), (1 / 2 : ℝ) ∈ Icc 0 1) ∧
    ((∀ _h : Fin 1, (0 : ℝ) < 1) ∧ ∀ _h _j : Fin 1, (0 : ℝ) ≤ 1) ∧
    ¬ (∀ _j : Fin 1, (2 : ℝ) ≤ 1) ∧
    ¬ ∃ Pa : ℕ → (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ),
      Pa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1) ∧
      (∀ t, TStep (fun _ _ => unitSetup) (fun _ _ _ _ => 1 / 2) (fun _ _ _ _ => 1)
        (fun _ => 2) (Pa t) 0 (Pa (t + 1))) ∧
      ∀ t, (∀ h, 0 < (Pa t).1 h) ∧ ∀ h j, 0 ≤ (Pa t).2 h j := by
  refine ⟨fun _ _ _ => continuous_const, fun _ _ _ => continuous_const,
    fun _ _ _ _ => zero_le_one, fun _ _ _ _ => ⟨by norm_num, by norm_num⟩,
    ⟨fun _ => one_pos, fun _ _ => zero_le_one⟩,
    fun hd1 => by
      have h := hd1 (0 : Fin 1)
      norm_num at h, fun hP => ?_⟩
  obtain ⟨Pa, h0, hstep, hadm⟩ := hP
  obtain ⟨_τ, _hτ, hPS⟩ := hstep 0
  obtain ⟨_q, u, e, _hn, hm⟩ := hPS
  have hm0 : (Pa (0 + 1)).2 0 0 = (1 - 2) * ((Pa 0).2 0 0 + u 0 0) := hm 0 0
  have hhold : (Pa 0).2 0 0 = 1 := by rw [h0]
  rw [hhold] at hm0
  have hu : 0 ≤ u 0 0 := (e.kelly 0).nonneg 0
  have hadm1 : 0 ≤ (Pa (0 + 1)).2 0 0 := (hadm (0 + 1)).2 0 0
  linarith

end ForeseenLoop

end

#print axioms ForeseenLoop.fore_nonempty
#print axioms ForeseenLoop.tpath_sel
#print axioms ForeseenLoop.tpath_exists
#print axioms ForeseenLoop.tpath_exists_witness
#print axioms ForeseenLoop.tpath_exists_hd1_drop_NEGATIVE
