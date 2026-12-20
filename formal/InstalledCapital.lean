import EndogenousCycle

/-! Stage 678: installed capital carried across periods (the missing joint of the v2.9 loop plan).

In stage 491 every period re-forms the economy from scratch: what households finance this period is gone next
period, and cashflows reach the next round only through savings. Here capacity persists.

State at a date: savings `S h > 0` and installed holdings `H h j ≥ 0` (units of project `j` owned by household `h`),
with installed capacity `Xc H j = Σ_h H h j`.
- Technology depends on installed capital: the date's economy is `E (Xc H)`, any family of stage-491 economies.
  Scale `θ`, capacity `K`, start-up cost `c`, payoffs `R` and beliefs may all depend on what is installed (learning,
  crowding-in, congestion, a project becoming cheap to extend once built).
- The stage-490 equilibrium of `E (Xc H)` fixes, jointly, which projects are financed, new capacity, issue prices
  and who owns the new units.
- Income in state `s` is the 491 income (new units' payoff and founders' surplus) plus the output of installed
  units, `Σ_j R s j · H h j`, paid to their owners. Pooling and saving as in 491.
- Units depreciate at rate `d j ∈ [0,1]`: `H' h j = (1 − d j)(H h j + u h j)`.

So financing determines capacity, capacity determines output and the next date's technology, output determines
savings, and savings plus technology determine the next financing.

(i)   `lstep_exists`, `lstep_pos`: from positive savings and nonnegative holdings, a next state exists with the same
      properties.
(ii)  `lstep_unique`: it does not depend on which equilibrium is selected, when payoffs determine holdings (`hinj`
      for every economy in the family, as in 507).
(iii) `lpath_exists_unique`: for every sequence of realised states there is exactly one path of savings and
      installed holdings.
(iv)  `capacity_law`: installed capacity follows `X' = (1 − d)(X + new capacity)`, new capacity being the 490
      equilibrium supply at the date's technology. `installed_output`: the output paid to owners of installed units
      is exactly the output of installed capacity, `Σ_j R s j X j`; nothing is created or lost.

Not claimed: a resale market for installed units (they are held until they depreciate); households foreseeing how
installed capital changes later technology (saving rates are 491's rules; 676/677 give the forward-looking rates,
joined in the later stage 684); effort, control votes, failure and disputes inside this loop (stages 679–683).
Status: PARTIAL. Integrated and compiled in the library. -/
noncomputable section
open scoped BigOperators
open scoped Classical

namespace InstalledCapital
open OverlapUniqueness OverlapHeteroExistence EndogenousCycle

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- Installed capacity. -/
def Xc (H : Hh → J → ℝ) (j : J) : ℝ := ∑ h, H h j

/-- Income: stage 491 income plus the output of installed units. -/
def inc (F : Economy Sx J Hh) (H : Hh → J → ℝ) (q : J → ℝ) (u : Hh → J → ℝ) (s : Sx) (h : Hh) : ℝ :=
  income F q u s h + ∑ j, F.R s j * H h j

/-- Next savings after pooling. -/
def next2 (F : Economy Sx J Hh) (H : Hh → J → ℝ) (q : J → ℝ) (u : Hh → J → ℝ) (s : Sx) (h : Hh) : ℝ :=
  F.β h * ((1 - F.τ) * inc F H q u s h + F.τ * ((∑ k, inc F H q u s k) / Fintype.card Hh))

/-- One period with installed capital. -/
def LStep (E : (J → ℝ) → Economy Sx J Hh) (d : J → ℝ) (p : (Hh → ℝ) × (Hh → J → ℝ)) (s : Sx)
    (p' : (Hh → ℝ) × (Hh → J → ℝ)) : Prop :=
  ∃ q u, Eqm (E (Xc p.2)) p.1 q u ∧ (∀ h, p'.1 h = next2 (E (Xc p.2)) p.2 q u s h) ∧
    ∀ h j, p'.2 h j = (1 - d j) * (p.2 h j + u h j)

lemma inc_pos (F : Economy Sx J Hh) {S : Hh → ℝ} {H : Hh → J → ℝ} {q : J → ℝ} {u : Hh → J → ℝ}
    (e : Eqm F S q u) (hH : ∀ h j, 0 ≤ H h j) (s : Sx) (h : Hh) : 0 < inc F H q u s h :=
  add_pos_of_pos_of_nonneg (income_pos F e s h)
    (Finset.sum_nonneg fun j _ => mul_nonneg (F.hR s j) (hH h j))

lemma next2_pos [Nonempty Hh] (F : Economy Sx J Hh) {S : Hh → ℝ} {H : Hh → J → ℝ} {q : J → ℝ}
    {u : Hh → J → ℝ} (e : Eqm F S q u) (hH : ∀ h j, 0 ≤ H h j) (s : Sx) (h : Hh) :
    0 < next2 F H q u s h := by
  have hN : (0 : ℝ) < Fintype.card Hh := by exact_mod_cast Fintype.card_pos
  have hy := inc_pos F e hH s h
  have ha : 0 < (∑ k, inc F H q u s k) / (Fintype.card Hh : ℝ) :=
    div_pos (Finset.sum_pos (fun k _ => inc_pos F e hH s k) Finset.univ_nonempty) hN
  refine mul_pos (F.hβ h) ?_
  rcases eq_or_lt_of_le F.hτ1 with h1 | h1
  · rw [h1]; simpa using ha
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h1) hy) (mul_nonneg F.hτ0 ha.le)

/-- (i) A next state exists. -/
theorem lstep_exists [Nonempty Hh] (E : (J → ℝ) → Economy Sx J Hh) (d : J → ℝ)
    {p : (Hh → ℝ) × (Hh → J → ℝ)} (hS : ∀ h, 0 < p.1 h) (s : Sx) : ∃ p', LStep E d p s p' := by
  set F := E (Xc p.2)
  obtain ⟨q, u, e⟩ := sel_exists F.hθ F.hc F.hK hS F.hπ F.hπ1 F.hR F.hcov F.hpay
  exact ⟨(fun h => next2 F p.2 q u s h, fun h j => (1 - d j) * (p.2 h j + u h j)),
    q, u, e, fun _ => rfl, fun _ _ => rfl⟩

/-- (i) It keeps savings positive and holdings nonnegative. -/
theorem lstep_pos [Nonempty Hh] {E : (J → ℝ) → Economy Sx J Hh} {d : J → ℝ} (hd1 : ∀ j, d j ≤ 1)
    {p p' : (Hh → ℝ) × (Hh → J → ℝ)} {s : Sx} (hH : ∀ h j, 0 ≤ p.2 h j) (hs : LStep E d p s p') :
    (∀ h, 0 < p'.1 h) ∧ ∀ h j, 0 ≤ p'.2 h j := by
  obtain ⟨q, u, e, hn, hm⟩ := hs
  refine ⟨fun h => by rw [hn h]; exact next2_pos _ e hH s h, fun h j => ?_⟩
  rw [hm h j]
  exact mul_nonneg (by linarith [hd1 j]) (add_nonneg (hH h j) ((e.kelly h).nonneg j))

/-- Two equilibria of one economy with injective payoffs have the same holdings and founders' surplus. -/
lemma eqm_det (F : Economy Sx J Hh) {S : Hh → ℝ} (hS : ∀ h, 0 < S h)
    (hinj : ∀ z w : J → ℝ, (∀ s, W F.R z s = W F.R w s) → z = w)
    {q q' : J → ℝ} {u u' : Hh → J → ℝ} (e : Eqm F S q u) (e' : Eqm F S q' u') :
    u = u' ∧ surplus F q u = surplus F q' u' := by
  obtain ⟨hW, _, hq⟩ := sel_unique F.hθ hS F.hπ F.hπ1 e e'
  have hu : u = u' := funext fun h => hinj _ _ (hW h)
  subst hu
  refine ⟨rfl, ?_⟩
  unfold surplus
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun h (_ : h ∈ Finset.univ) =>
    (e.kelly h).nonneg j) with h0 | h0
  · simp only [← h0, mul_zero]
  · rw [hq j h0]

/-- (ii) The next state does not depend on the equilibrium selected. -/
theorem lstep_unique {E : (J → ℝ) → Economy Sx J Hh} {d : J → ℝ}
    (hinj : ∀ X, ∀ z w : J → ℝ, (∀ s, W (E X).R z s = W (E X).R w s) → z = w)
    {p : (Hh → ℝ) × (Hh → J → ℝ)} (hS : ∀ h, 0 < p.1 h) {s : Sx}
    {p1 p2 : (Hh → ℝ) × (Hh → J → ℝ)} (h1 : LStep E d p s p1) (h2 : LStep E d p s p2) :
    p1 = p2 := by
  obtain ⟨q, u, e, hn, hm⟩ := h1
  obtain ⟨q', u', e', hn', hm'⟩ := h2
  obtain ⟨hu, hsur⟩ := eqm_det _ hS (hinj _) e e'
  subst hu
  have hinc : ∀ h, inc (E (Xc p.2)) p.2 q u s h = inc (E (Xc p.2)) p.2 q' u s h := fun h => by
    unfold inc income
    rw [hsur]
  refine Prod.ext (funext fun h => ?_) (funext fun h => funext fun j => ?_)
  · rw [hn h, hn' h]
    unfold next2
    simp only [hinc]
  · rw [hm h j, hm' h j]

/-- Admissible states. -/
abbrev Adm (Hh J : Type*) := {p : (Hh → ℝ) × (Hh → J → ℝ) // (∀ h, 0 < p.1 h) ∧ ∀ h j, 0 ≤ p.2 h j}

/-- (iii) Exactly one path of savings and installed holdings for every sequence of states. -/
theorem lpath_exists_unique [Nonempty Hh] {E : (J → ℝ) → Economy Sx J Hh} {d : J → ℝ}
    (hd1 : ∀ j, d j ≤ 1)
    (hinj : ∀ X, ∀ z w : J → ℝ, (∀ s, W (E X).R z s = W (E X).R w s) → z = w)
    {p0 : (Hh → ℝ) × (Hh → J → ℝ)} (hp0 : (∀ h, 0 < p0.1 h) ∧ ∀ h j, 0 ≤ p0.2 h j)
    (ω : ℕ → Sx) :
    ∃ P : ℕ → (Hh → ℝ) × (Hh → J → ℝ), (P 0 = p0 ∧ ∀ t, LStep E d (P t) (ω t) (P (t + 1))) ∧
      (∀ t, (∀ h, 0 < (P t).1 h) ∧ ∀ h j, 0 ≤ (P t).2 h j) ∧
      ∀ Q : ℕ → (Hh → ℝ) × (Hh → J → ℝ),
        (Q 0 = p0 ∧ ∀ t, LStep E d (Q t) (ω t) (Q (t + 1))) → Q = P := by
  choose f hf using fun (p : Adm Hh J) (s : Sx) => lstep_exists E d p.2.1 s
  let g : ℕ → Adm Hh J := fun t =>
    Nat.rec ⟨p0, hp0⟩ (fun n p => ⟨f p (ω n), lstep_pos hd1 p.2.2 (hf p (ω n))⟩) t
  have hstep : ∀ t, LStep E d (g t).1 (ω t) (g (t + 1)).1 := fun t => hf (g t) (ω t)
  refine ⟨fun t => (g t).1, ⟨rfl, hstep⟩, fun t => (g t).2, fun Q hQ => ?_⟩
  funext t
  induction t with
  | zero => exact hQ.1
  | succ n ih =>
      have h1 := hQ.2 n
      rw [ih] at h1
      exact lstep_unique hinj (g n).2.1 h1 (hstep n)

omit [Fintype J] in
/-- (iv) Law of motion of installed capacity. -/
theorem capacity_law {d : J → ℝ}
    {p p' : (Hh → ℝ) × (Hh → J → ℝ)} {u : Hh → J → ℝ}
    (hm : ∀ h j, p'.2 h j = (1 - d j) * (p.2 h j + u h j)) (j : J) :
    Xc p'.2 j = (1 - d j) * (Xc p.2 j + ∑ h, u h j) := by
  unfold Xc
  rw [Finset.sum_congr rfl fun h _ => hm h j, ← Finset.mul_sum, Finset.sum_add_distrib]

/-- (iv) New capacity is the equilibrium supply at the date's technology. -/
theorem new_capacity {F : Economy Sx J Hh} {S : Hh → ℝ} {q : J → ℝ} {u : Hh → J → ℝ}
    (e : Eqm F S q u) (j : J) : ∑ h, u h j = supplyC (F.θ j) (F.K j) (F.c j) (q j) :=
  e.clears j

/-- (iv) Owners of installed units receive exactly the output of installed capacity. -/
theorem installed_output (F : Economy Sx J Hh) (H : Hh → J → ℝ) (s : Sx) :
    ∑ h, ∑ j, F.R s j * H h j = ∑ j, F.R s j * Xc H j := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by rw [Xc, Finset.mul_sum]

/-! ## Concrete witness and NEGATIVE for `lpath_exists_unique`

One state, one project, one household (`Fin 1` throughout): the
constant economy family `fun _ => unitEconomy` below (all
primitives `1`, except start-up cost `c = 0` and pooling rate
`τ = 0`), initial savings and installed holdings both `1`, shock
sequence `fun _ => 0`. The witness takes depreciation
`d = fun _ => 1 / 2`. The NEGATIVE keeps the same economy family,
initial state and shocks, retains `hinj` and `hp0`, but takes
`d = fun _ => 2`, dropping the named hypothesis
`hd1 : ∀ j, d j ≤ 1`; the first step then forces next holdings
`(1 - 2) * (1 + u 0 0) ≤ -1`, contradicting admissibility, so no
path as in the conclusion exists. -/

/-- The one-state, one-project, one-household economy used below. -/
def unitEconomy : Economy (Fin 1) (Fin 1) (Fin 1) where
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
  hcov := fun _ => ⟨0, one_pos⟩
  hpay := fun _ => ⟨0, one_pos⟩
  hπ := fun _ _ => one_pos
  hπ1 := fun _ => by simp [Fin.sum_univ_one]
  hς := fun _ => zero_le_one
  hς1 := by simp [Fin.sum_univ_one]
  hβ := fun _ => one_pos
  hβb := fun _ => le_refl 1
  hτ0 := le_refl 0
  hτ1 := zero_le_one

/-- Payoffs of the unit economy determine holdings. -/
lemma unitEconomy_hinj :
    ∀ X : Fin 1 → ℝ, ∀ z w : Fin 1 → ℝ,
      (∀ s, W ((fun _ => unitEconomy) X).R z s =
        W ((fun _ => unitEconomy) X).R w s) → z = w := by
  intro _X z w h
  funext j
  have hj : j = 0 := Subsingleton.elim j 0
  subst hj
  have h0 := h 0
  simpa [W, Fin.sum_univ_one, unitEconomy] using h0

/-- Non-vacuity witness: `lpath_exists_unique` applied by name to
the unit economy with depreciation `1 / 2`. -/
theorem lpath_exists_unique_witness :
    ∃ P : ℕ → (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ),
      (P 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1) ∧
        ∀ t, LStep (fun _ => unitEconomy) (fun _ => 1 / 2) (P t) 0 (P (t + 1))) ∧
      (∀ t, (∀ h, 0 < (P t).1 h) ∧ ∀ h j, 0 ≤ (P t).2 h j) ∧
      ∀ Q : ℕ → (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ),
        (Q 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1) ∧
          ∀ t, LStep (fun _ => unitEconomy) (fun _ => 1 / 2) (Q t) 0 (Q (t + 1))) →
        Q = P :=
  lpath_exists_unique (E := fun _ => unitEconomy) (d := fun _ => 1 / 2)
    (p0 := ((fun _ => (1 : ℝ)), fun _ _ => 1)) (ω := fun _ => 0)
    (fun _ => by norm_num) unitEconomy_hinj
    ⟨fun _ => one_pos, fun _ _ => zero_le_one⟩ (fun _ => 0)

/-- NEGATIVE: the same unit economy, initial state and shocks with
depreciation `d = fun _ => 2`. `hinj` and `hp0` are retained, the
named hypothesis `hd1` is dropped, and the conclusion fails: any
first step gives next holdings `(1 - 2) * (1 + u 0 0) ≤ -1`. -/
theorem lpath_exists_unique_hd1_drop_NEGATIVE :
    (∀ X : Fin 1 → ℝ, ∀ z w : Fin 1 → ℝ,
      (∀ s, W ((fun _ => unitEconomy) X).R z s =
        W ((fun _ => unitEconomy) X).R w s) → z = w) ∧
    ((∀ _h : Fin 1, (0 : ℝ) < 1) ∧ ∀ _h _j : Fin 1, (0 : ℝ) ≤ 1) ∧
    ¬ (∀ j : Fin 1, (2 : ℝ) ≤ 1) ∧
    ¬ ∃ P : ℕ → (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ),
      (P 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1) ∧
        ∀ t, LStep (fun _ => unitEconomy) (fun _ => 2) (P t) 0 (P (t + 1))) ∧
      (∀ t, (∀ h, 0 < (P t).1 h) ∧ ∀ h j, 0 ≤ (P t).2 h j) ∧
      ∀ Q : ℕ → (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ),
        (Q 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1) ∧
          ∀ t, LStep (fun _ => unitEconomy) (fun _ => 2) (Q t) 0 (Q (t + 1))) →
        Q = P := by
  refine ⟨unitEconomy_hinj, ⟨fun _ => one_pos, fun _ _ => zero_le_one⟩,
    fun hd1 => by norm_num [hd1 0], fun hP => ?_⟩
  obtain ⟨P, hstep, hadm, _huniq⟩ := hP
  obtain ⟨_q, u, e, _hn, hm⟩ := hstep.2 0
  have hm0 := hm 0 0
  dsimp only at hm0
  have hhold : (P 0).2 0 0 = 1 := by rw [hstep.1]
  rw [hhold] at hm0
  have hu : 0 ≤ u 0 0 := (e.kelly 0).nonneg 0
  have hadm1 : 0 ≤ (P (0 + 1)).2 0 0 := (hadm (0 + 1)).2 0 0
  linarith

end InstalledCapital

end

#print axioms InstalledCapital.lpath_exists_unique
#print axioms InstalledCapital.capacity_law
#print axioms InstalledCapital.installed_output
#print axioms InstalledCapital.lpath_exists_unique_witness
#print axioms InstalledCapital.lpath_exists_unique_hd1_drop_NEGATIVE
