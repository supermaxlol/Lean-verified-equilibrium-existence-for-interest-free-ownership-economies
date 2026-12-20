import PooledLoop

/-! Stage 682: the menu of projects is determined by the loop.

In stages 507–681 the set of projects `J` is fixed. Here the projects open at a date are a function of installed
capacity: `Av X ⊆ J`. The date's setup is `P X`, a stage-507 setup on the projects in `Av X` only. The period is
stage 680's (effort, financing, votes, claims and income pools with installed output, saving) on that menu, with
installed holdings of open projects carried in.

- Entry: a project opens when installed capacity makes it available (any rule `Av`; the spillover rule `spill`
  opens `j` once know-how `Σ_i w i j X_i` reaches the threshold `thr j`, and a base menu `B0` is always open).
- Exit: a project that is not open at the date earns nothing in it and its installed units are written off
  (`H' h j = 0`). Open projects follow `H' = (1 − d)(H + u)`.

(i)   `estep_exists`, `estep_pos`, `estep_unique`, `epath_exists_unique`: exactly one path of savings and installed
      holdings for every sequence of states, the menu changing along it.
(ii)  `exit_writeoff`: closed projects carry no installed units into the next date.
(iii) `spill_base`, `spill_mono`, `spill_entry`: under the spillover rule the base menu is always open, the menu
      grows when capacity grows, and a project opens as soon as know-how reaches its threshold.

So which projects exist next date is decided by this date's financing (through installed capacity), not supplied
from outside.
Not claimed: resale or salvage of written-off units (failure-priced wind-down with recovery is 683); projects
opening because of prices rather than capacity; a menu that never shrinks (capacity can fall through depreciation,
and then projects can close).
Status: PARTIAL. Integrated and compiled in the library. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Set

namespace EndogenousMenu
open OverlapUniqueness OverlapHeteroExistence EndogenousCycle FullCycle InstalledCapital JointLoop
  PooledLoop

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- Holdings restricted to a menu. -/
def res (A : Finset J) (H : Hh → J → ℝ) : Hh → A → ℝ := fun h i => H h i.1

/-- Extension by zero off the menu. -/
def ext (A : Finset J) (v : A → ℝ) (j : J) : ℝ := if hj : j ∈ A then v ⟨j, hj⟩ else 0

/-- One period. -/
def EStep (Av : (J → ℝ) → Finset J) (P : ∀ X : J → ℝ, Setup Sx (Av X) Hh) (d : J → ℝ)
    (p : (Hh → ℝ) × (Hh → J → ℝ)) (s : Sx) (p' : (Hh → ℝ) × (Hh → J → ℝ)) : Prop :=
  ∃ HA : Hh → Av (Xc p.2) → ℝ,
    PStep (fun _ => P (Xc p.2)) (fun i => d i.1) (p.1, res (Av (Xc p.2)) p.2) s (p'.1, HA) ∧
      p'.2 = fun h => ext (Av (Xc p.2)) (HA h)

variable {Av : (J → ℝ) → Finset J}

omit [Fintype J] in
/-- (i) A next state exists. -/
theorem estep_exists [Nonempty Hh] (P : ∀ X : J → ℝ, Setup Sx (Av X) Hh) (d : J → ℝ)
    {p : (Hh → ℝ) × (Hh → J → ℝ)} (hS : ∀ h, 0 < p.1 h) (s : Sx) :
    ∃ p', EStep Av P d p s p' := by
  obtain ⟨⟨a, b⟩, hab⟩ := pstep_exists (fun _ => P (Xc p.2)) (fun i => d i.1)
    (p := (p.1, res (Av (Xc p.2)) p.2)) hS s
  exact ⟨(a, fun h => ext (Av (Xc p.2)) (b h)), b, hab, rfl⟩

omit [Fintype J] in
/-- (i) Positivity is preserved. -/
theorem estep_pos [Nonempty Hh] {P : ∀ X : J → ℝ, Setup Sx (Av X) Hh} {d : J → ℝ}
    (hd1 : ∀ j, d j ≤ 1) {p p' : (Hh → ℝ) × (Hh → J → ℝ)} {s : Sx} (hH : ∀ h j, 0 ≤ p.2 h j)
    (hs : EStep Av P d p s p') : (∀ h, 0 < p'.1 h) ∧ ∀ h j, 0 ≤ p'.2 h j := by
  obtain ⟨HA, h1, h2⟩ := hs
  obtain ⟨a, b⟩ := pstep_pos (P := fun _ => P (Xc p.2)) (d := fun i => d i.1)
    (fun i => hd1 i.1) (p := (p.1, res (Av (Xc p.2)) p.2)) (p' := (p'.1, HA))
    (fun h i => hH h i.1) h1
  refine ⟨a, fun h j => ?_⟩
  simp only [h2, ext]
  split_ifs with hj
  · exact b h ⟨j, hj⟩
  · exact le_rfl

omit [Fintype J] in
/-- (i) The next state is unique. -/
theorem estep_unique {P : ∀ X : J → ℝ, Setup Sx (Av X) Hh} {d : J → ℝ}
    {p : (Hh → ℝ) × (Hh → J → ℝ)} (hS : ∀ h, 0 < p.1 h) {s : Sx}
    {p1 p2 : (Hh → ℝ) × (Hh → J → ℝ)} (h1 : EStep Av P d p s p1) (h2 : EStep Av P d p s p2) :
    p1 = p2 := by
  obtain ⟨HA1, a1, b1⟩ := h1
  obtain ⟨HA2, a2, b2⟩ := h2
  have h := pstep_unique (P := fun _ => P (Xc p.2)) (p := (p.1, res (Av (Xc p.2)) p.2)) hS a1 a2
  simp only [Prod.mk.injEq] at h
  exact Prod.ext h.1 (by rw [b1, b2, h.2])

omit [Fintype J] in
/-- (i) Exactly one path for every sequence of states. -/
theorem epath_exists_unique [Nonempty Hh] {P : ∀ X : J → ℝ, Setup Sx (Av X) Hh} {d : J → ℝ}
    (hd1 : ∀ j, d j ≤ 1)
    {p0 : (Hh → ℝ) × (Hh → J → ℝ)} (hp0 : (∀ h, 0 < p0.1 h) ∧ ∀ h j, 0 ≤ p0.2 h j)
    (ω : ℕ → Sx) :
    ∃ Pa : ℕ → (Hh → ℝ) × (Hh → J → ℝ), (Pa 0 = p0 ∧ ∀ t, EStep Av P d (Pa t) (ω t) (Pa (t + 1))) ∧
      (∀ t, (∀ h, 0 < (Pa t).1 h) ∧ ∀ h j, 0 ≤ (Pa t).2 h j) ∧
      ∀ Qa : ℕ → (Hh → ℝ) × (Hh → J → ℝ),
        (Qa 0 = p0 ∧ ∀ t, EStep Av P d (Qa t) (ω t) (Qa (t + 1))) → Qa = Pa := by
  choose f hf using fun (p : Adm Hh J) (s : Sx) => estep_exists P d p.2.1 s
  let g : ℕ → Adm Hh J := fun t =>
    Nat.rec ⟨p0, hp0⟩ (fun n p => ⟨f p (ω n), estep_pos hd1 p.2.2 (hf p (ω n))⟩) t
  have hstep : ∀ t, EStep Av P d (g t).1 (ω t) (g (t + 1)).1 := fun t => hf (g t) (ω t)
  refine ⟨fun t => (g t).1, ⟨rfl, hstep⟩, fun t => (g t).2, fun Qa hQ => ?_⟩
  funext t
  induction t with
  | zero => exact hQ.1
  | succ n ih =>
      have h1 := hQ.2 n
      rw [ih] at h1
      exact estep_unique (g n).2.1 h1 (hstep n)

omit [Fintype J] in
/-- (ii) Closed projects carry no installed units forward. -/
theorem exit_writeoff {P : ∀ X : J → ℝ, Setup Sx (Av X) Hh} {d : J → ℝ}
    {p p' : (Hh → ℝ) × (Hh → J → ℝ)} {s : Sx} (hs : EStep Av P d p s p') {j : J}
    (hj : j ∉ Av (Xc p.2)) (h : Hh) : p'.2 h j = 0 := by
  obtain ⟨HA, _, h2⟩ := hs
  simp [h2, ext, hj]

/-- The spillover menu. -/
def spill (B0 : Finset J) (w : J → J → ℝ) (thr : J → ℝ) (X : J → ℝ) : Finset J :=
  B0 ∪ Finset.univ.filter fun j => thr j ≤ ∑ i, w i j * X i

/-- (iii) The base menu is always open. -/
theorem spill_base (B0 : Finset J) (w : J → J → ℝ) (thr X : J → ℝ) : B0 ⊆ spill B0 w thr X :=
  Finset.subset_union_left

/-- (iii) More capacity never closes a project. -/
theorem spill_mono {B0 : Finset J} {w : J → J → ℝ} (hw : ∀ i j, 0 ≤ w i j) (thr : J → ℝ)
    {X X' : J → ℝ} (hX : ∀ i, X i ≤ X' i) : spill B0 w thr X ⊆ spill B0 w thr X' := by
  intro j hj
  simp only [spill, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  rcases hj with h | h
  · exact Or.inl h
  · exact Or.inr (le_trans h (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hX i) (hw i j)))

/-- (iii) A project opens once know-how reaches its threshold. -/
theorem spill_entry (B0 : Finset J) (w : J → J → ℝ) {thr X : J → ℝ} {j : J}
    (h : thr j ≤ ∑ i, w i j * X i) : j ∈ spill B0 w thr X := by
  simp only [spill, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Or.inr h


/-! ## Concrete witness and NEGATIVE for `epath_exists_unique`

One state, one project, one household (`Fin 1` throughout), menu
`Av = fun _ => Finset.univ`, so the open project type is
`MenuUnit = ↥(Finset.univ : Finset (Fin 1))`. The setup on that
menu, `menuUnitSetup`, copies 679's `unitSetup` (unit economy,
`κ = 1`, `m = 8`, unit claims, `B = 2`, `γ = 1`) to the menu
type. Initial savings and installed holdings both `1`, shock
sequence `fun _ => 0`, depreciation `d = fun _ => 1 / 2`. The
NEGATIVE keeps the same menu, setup family, initial state and
shocks, retains `hp0`, but takes `d = fun _ => 2`, dropping the
named hypothesis `hd1 : ∀ j, d j ≤ 1`; the first step then forces
next holdings `(1 - 2) * (1 + u 0 ⟨0, _⟩) ≤ -1`, contradicting
admissibility, so no path as in the conclusion exists. -/

/-- The one open project of the witness menu. -/
abbrev MenuUnit := ↥(Finset.univ : Finset (Fin 1))

/-- Unit economy on the menu type, as in 678's `unitEconomy`. -/
def menuUnitEconomy : Economy (Fin 1) MenuUnit (Fin 1) where
  θ := fun _ => 1
  K := fun _ => 1
  c := fun _ => 0
  R := fun _ _ => 1
  π := fun _ _ => 1
  ς := fun _ => 1
  β := fun _ => 1
  τ := 0
  b := 1
  hθ := fun _ => one_pos
  hK := fun _ => one_pos
  hc := fun _ => le_refl 0
  hR := fun _ _ => zero_le_one
  hcov := fun _ => ⟨⟨0, Finset.mem_univ 0⟩, one_pos⟩
  hpay := fun _ => ⟨0, one_pos⟩
  hπ := fun _ _ => one_pos
  hπ1 := fun _ => by simp [Fin.sum_univ_one]
  hς := fun _ => zero_le_one
  hς1 := by simp [Fin.sum_univ_one]
  hβ := fun _ => one_pos
  hβb := fun _ => le_refl 1
  hτ0 := le_refl 0
  hτ1 := zero_le_one

/-- Unit claims on the menu type, as in 679's `unitClaims`. -/
def menuUnitClaims : ClaimsCycle.Claims (Fin 1) MenuUnit (Fin 1) where
  D := fun _ _ => 1
  φ := fun _ _ => 1
  z := fun _ _ => 1 / 2
  d := fun _ _ => 1
  ρ := fun _ => 1
  τ := 1 / 10
  hD := fun _ _ => zero_le_one
  hφ := fun _ _ => zero_le_one
  hz := fun _ _ => by norm_num
  hz1 := fun _ _ => by norm_num
  hd := fun _ _ => zero_le_one
  hρ := fun _ => zero_le_one
  hρ1 := by simp [Fin.sum_univ_one]
  hτ0 := by norm_num
  hτ1 := by norm_num

/-- Owners' payoff in the menu unit setup, as in 679. -/
lemma owners_menuUnit (r : Fin 1 → MenuUnit → ℝ) (s : Fin 1) (j : MenuUnit) :
    owners (fun _ => (1 : ℝ)) (fun _ => 8) r s j = 2 * r s j := by
  unfold owners
  rw [EffortContract.pay_half (fun _ => one_pos)]
  norm_num

/-- Net payoff of the menu unit economy under the menu unit claims. -/
lemma net_menuUnit :
    ClaimsCycle.net menuUnitClaims (owners (fun _ => (1 : ℝ)) (fun _ => 8) menuUnitEconomy.R) =
      fun _ _ => 1 := by
  funext s j
  change max (owners (fun _ => (1 : ℝ)) (fun _ => 8) menuUnitEconomy.R s j - 1 * 1) 0 = 1
  rw [owners_menuUnit]
  show max (2 * (1 : ℝ) - 1 * 1) 0 = 1
  norm_num

/-- The unit setup on the menu type, as in 679's `unitSetup`. -/
def menuUnitSetup : Setup (Fin 1) MenuUnit (Fin 1) where
  E := menuUnitEconomy
  κ := fun _ => 1
  m := fun _ => 8
  C := menuUnitClaims
  B := fun _ _ => 2
  γ := fun _ => 1
  hκ := fun _ => one_pos
  hm := fun _ => by norm_num
  hB := fun _ _ => by norm_num
  hγ := fun _ => one_pos
  hcov := fun _ => ⟨⟨0, Finset.mem_univ 0⟩, by rw [net_menuUnit]; exact one_pos⟩
  hpay := fun _ => ⟨0, by rw [net_menuUnit]; exact one_pos⟩
  hnet := fun s j _ => by
    change 0 < max (owners (fun _ => (1 : ℝ)) (fun _ => 8)
      (fun _ _ => (2 : ℝ)) s j - 1 * 1) 0
    rw [owners_menuUnit]
    norm_num
  hinj := fun x y h => by
    funext j
    have hj : j = ⟨0, Finset.mem_univ 0⟩ := Subtype.ext (Subsingleton.elim j.1 0)
    subst hj
    have h0 := h 0
    rw [net_menuUnit] at h0
    have hsum : ∀ z : MenuUnit → ℝ,
        W (fun _ _ => (1 : ℝ)) z 0 = z ⟨0, Finset.mem_univ 0⟩ := by
      intro z
      unfold W
      rw [Finset.sum_eq_single ⟨0, Finset.mem_univ 0⟩]
      · simp
      · intro b _ hb
        exact (hb (Subtype.ext (Subsingleton.elim b.1 0))).elim
      · intro hcon
        exact absurd (Finset.mem_univ _) hcon
    rw [hsum x, hsum y] at h0
    exact h0

/-- Non-vacuity witness: `epath_exists_unique` applied by name to
the menu unit setup with depreciation `1 / 2`. -/
theorem epath_exists_unique_witness :
    ∃ Pa : ℕ → (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ),
      (Pa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1) ∧
        ∀ t, EStep (fun _ => Finset.univ) (fun _ => menuUnitSetup) (fun _ => 1 / 2)
          (Pa t) 0 (Pa (t + 1))) ∧
      (∀ t, (∀ h, 0 < (Pa t).1 h) ∧ ∀ h j, 0 ≤ (Pa t).2 h j) ∧
      ∀ Qa : ℕ → (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ),
        (Qa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1) ∧
          ∀ t, EStep (fun _ => Finset.univ) (fun _ => menuUnitSetup) (fun _ => 1 / 2)
            (Qa t) 0 (Qa (t + 1))) →
        Qa = Pa :=
  epath_exists_unique (Av := fun _ => Finset.univ) (P := fun _ => menuUnitSetup)
    (d := fun _ => 1 / 2) (p0 := ((fun _ => (1 : ℝ)), fun _ _ => 1))
    (fun _ => by norm_num)
    ⟨fun _ => one_pos, fun _ _ => zero_le_one⟩ (fun _ => 0)

/-- NEGATIVE: the same menu, setup family, initial state and shocks
with depreciation `d = fun _ => 2`. `hp0` is retained, the named
hypothesis `hd1` is dropped, and the conclusion fails: any first
step gives next holdings `(1 - 2) * (1 + u 0 ⟨0, _⟩) ≤ -1`. -/
theorem epath_exists_unique_hd1_drop_NEGATIVE :
    ((∀ _h : Fin 1, (0 : ℝ) < 1) ∧ ∀ _h _j : Fin 1, (0 : ℝ) ≤ 1) ∧
    ¬ (∀ j : Fin 1, (2 : ℝ) ≤ 1) ∧
    ¬ ∃ Pa : ℕ → (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ),
      (Pa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1) ∧
        ∀ t, EStep (fun _ => Finset.univ) (fun _ => menuUnitSetup) (fun _ => 2)
          (Pa t) 0 (Pa (t + 1))) ∧
      (∀ t, (∀ h, 0 < (Pa t).1 h) ∧ ∀ h j, 0 ≤ (Pa t).2 h j) ∧
      ∀ Qa : ℕ → (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ),
        (Qa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1) ∧
          ∀ t, EStep (fun _ => Finset.univ) (fun _ => menuUnitSetup) (fun _ => 2)
            (Qa t) 0 (Qa (t + 1))) →
        Qa = Pa := by
  refine ⟨⟨fun _ => one_pos, fun _ _ => zero_le_one⟩,
    fun hd1 => by norm_num [hd1 0], fun hP => ?_⟩
  obtain ⟨Pa, hstep, hadm, _huniq⟩ := hP
  obtain ⟨HA, hPS, hExt⟩ := hstep.2 0
  obtain ⟨_q, u, e, _hn, hm⟩ := hPS
  have hm0 : HA 0 ⟨0, Finset.mem_univ 0⟩ =
      (1 - 2) * ((Pa 0).2 0 0 + u 0 ⟨0, Finset.mem_univ 0⟩) :=
    hm 0 ⟨0, Finset.mem_univ 0⟩
  have hnext : (Pa (0 + 1)).2 0 0 = HA 0 ⟨0, Finset.mem_univ 0⟩ := by
    rw [hExt]
    show ext Finset.univ (HA 0) 0 = HA 0 ⟨0, Finset.mem_univ 0⟩
    unfold ext
    exact dif_pos (Finset.mem_univ 0)
  have hhold : (Pa 0).2 0 0 = 1 := by rw [hstep.1]
  rw [hhold] at hm0
  have hu : 0 ≤ u 0 ⟨0, Finset.mem_univ 0⟩ := (e.kelly 0).nonneg _
  have hadm1 : 0 ≤ (Pa (0 + 1)).2 0 0 := (hadm (0 + 1)).2 0 0
  linarith

end EndogenousMenu

end

#print axioms EndogenousMenu.epath_exists_unique
#print axioms EndogenousMenu.exit_writeoff
#print axioms EndogenousMenu.spill_mono
#print axioms EndogenousMenu.epath_exists_unique_witness
#print axioms EndogenousMenu.epath_exists_unique_hd1_drop_NEGATIVE
