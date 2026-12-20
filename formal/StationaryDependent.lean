import StationaryShares

/-! Stage 640: the stationary share process when every household contributes, for DEPENDENT returns.

Stage 612 built the backward limit `Zlim` and a stationary law for i.i.d. states (product-measure step on paper);
stage 638 left "the stationary law of shares among contributors under dependent returns" OPEN. Here the states are
a two-sided sequence `ω : ℤ → A` with ANY dependence, and everything is pathwise, so no independence is used.

`past ω t i = ω (t − 1 − i)` lists the states before `t`, most recent first; `X ω t = Zlim (past ω t)`.

(i)   `X_step`: `X (t+1) = next (X t) (g (ω t)) (e (ω t))`: `X` is a solution of the share dynamics for all
      `t ∈ ℤ`, above the floor `ε/D`, summing to one (`X_simplex`). It depends only on the past.
(ii)  `forward_close`, `forward_tendsto`: every forward path started at time 0 from any shares above the floor
      tracks `X`: `|x_n h − X_n h| ≤ θ̄ⁿ (1/φ² − 1)` (stage 611 `forget`).
(iii) `unique`: any two-sided solution above the floor equals `X` (backward contraction, 612 `Z_close`).
(iv)  `law_shift`: if the law `μ` of `ω` is shift invariant (stationary; any dependence), the law of the whole
      process `(X t)_t` is shift invariant: `X` is a STATIONARY share process, and by (iii) the only one.

So for stationary dependent returns there is exactly one stationary share process among contributors, a function
of past states, and every start converges to it geometrically on every path. With 612 (i.i.d.) this closes the
stationary-law item. Not claimed: an explicit formula for the law.
Note: stage 622 (EnvStationary) already gives the a.s./in-law version via windows; this stage is the
pathwise, every-period-contribution special case.
Status: PARTIAL. Integrated and compiled in the library. -/
noncomputable section
open scoped BigOperators Topology
open Finset Filter MeasureTheory

namespace StationaryDependent
open ShareDynamics ShareForgetting StationaryShares

variable {H : Type*} [Fintype H] [Nonempty H] {A : Type*} [Nonempty A]
variable {g e : A → H → ℝ} {G ε D : ℝ}

/-- The states before time `t`, most recent first. -/
def past (ω : ℤ → A) (t : ℤ) : ℕ → A := fun i => ω (t - 1 - i)

/-- The two-sided time shift. -/
def T (ω : ℤ → A) : ℤ → A := fun i => ω (i + 1)

/-- The stationary share process. -/
def X (g e : A → H → ℝ) (x₀ : H → ℝ) (ω : ℤ → A) (t : ℤ) : H → ℝ := Zlim g e x₀ (past ω t)

omit [Nonempty A] in
lemma shift_past (ω : ℤ → A) (t : ℤ) : StationaryShares.shift (past ω t) = past ω (t - 1) := by
  funext i
  show ω (t - 1 - ((i + 1 : ℕ) : ℤ)) = ω (t - 1 - 1 - (i : ℤ))
  congr 1
  push_cast
  ring

omit [Nonempty A] in
lemma past_zero (ω : ℤ → A) (t : ℤ) : past ω t 0 = ω (t - 1) := by
  show ω (t - 1 - ((0 : ℕ) : ℤ)) = ω (t - 1)
  simp

omit [Nonempty A] in
lemma past_T (ω : ℤ → A) (t : ℤ) : past (T ω) t = past ω (t + 1) := by
  funext i
  show ω (t - 1 - (i : ℤ) + 1) = ω (t + 1 - 1 - (i : ℤ))
  congr 1
  ring

/-- `X` lies above the floor and sums to one. -/
theorem X_simplex (hb : Bounds g e G ε D) {x₀ : H → ℝ} (hxφ : ∀ h, ε / D ≤ x₀ h)
    (hx1 : ∑ k, x₀ k = 1) (ω : ℤ → A) (t : ℤ) :
    (∀ h, ε / D ≤ X g e x₀ ω t h) ∧ ∑ k, X g e x₀ ω t k = 1 :=
  Zlim_simplex hb hxφ hx1 (past ω t)

/-- (i) `X` solves the share dynamics. -/
theorem X_step (hb : Bounds g e G ε D) {x₀ : H → ℝ} (hxφ : ∀ h, ε / D ≤ x₀ h)
    (hx1 : ∑ k, x₀ k = 1) (ω : ℤ → A) (t : ℤ) :
    X g e x₀ ω (t + 1) = next (X g e x₀ ω t) (g (ω t)) (e (ω t)) := by
  unfold X
  rw [Zlim_fixed hb hxφ hx1 (past ω (t + 1)), shift_past, past_zero, add_sub_cancel_right]

/-- (ii) Every forward path from shares above the floor tracks `X` geometrically. -/
theorem forward_close (hb : Bounds g e G ε D) {x₀ : H → ℝ} (hxφ : ∀ h, ε / D ≤ x₀ h)
    (hx1 : ∑ k, x₀ k = 1) (ω : ℤ → A) {x : ℕ → H → ℝ} (hy0φ : ∀ h, ε / D ≤ x 0 h)
    (hy01 : ∑ k, x 0 k = 1) (hxs : ∀ n : ℕ, x (n + 1) = next (x n) (g (ω n)) (e (ω n))) (n : ℕ) (h : H) :
    |x n h - X g e x₀ ω n h| ≤ (G / (G + ε)) ^ n * (1 / (ε / D) ^ 2 - 1) := by
  have hφ : 0 < ε / D := div_pos hb.hε (D_pos hb)
  have hXs := X_simplex hb hxφ hx1 ω
  obtain ⟨hxp, hyp, hxs1, hys1, hR⟩ :=
    forget (x := x) (y := fun m : ℕ => X g e x₀ ω m) (g := fun m : ℕ => g (ω m))
      (e := fun m : ℕ => e (ω m)) (fun k => hφ.trans_le (hy0φ k))
      (fun k => hφ.trans_le ((hXs ((0 : ℕ) : ℤ)).1 k)) hy01 (hXs ((0 : ℕ) : ℤ)).2
      (fun _ _ => hb.hg _ _) (fun _ _ => hb.hgG _ _) hb.hε (fun _ _ => hb.he _ _) hxs
      (fun m => by
        show X g e x₀ ω ((m + 1 : ℕ) : ℤ) = _
        push_cast
        exact X_step hb hxφ hx1 ω m)
      (Rb_floor hφ hy0φ (hXs ((0 : ℕ) : ℤ)).1 hy01 (hXs ((0 : ℕ) : ℤ)).2) n
  have := close hxp hyp hxs1 hys1 hR h
  linarith

/-- (ii) Hence convergence to the stationary process on every path. -/
theorem forward_tendsto (hb : Bounds g e G ε D) {x₀ : H → ℝ} (hxφ : ∀ h, ε / D ≤ x₀ h)
    (hx1 : ∑ k, x₀ k = 1) (ω : ℤ → A) {x : ℕ → H → ℝ} (hy0φ : ∀ h, ε / D ≤ x 0 h)
    (hy01 : ∑ k, x 0 k = 1) (hxs : ∀ n : ℕ, x (n + 1) = next (x n) (g (ω n)) (e (ω n))) (h : H) :
    Tendsto (fun n : ℕ => x n h - X g e x₀ ω n h) atTop (𝓝 0) := by
  obtain ⟨hθ0, hθ1⟩ := theta_bounds hb
  have hg0 : Tendsto (fun n : ℕ => (G / (G + ε)) ^ n * (1 / (ε / D) ^ 2 - 1)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul_const (1 / (ε / D) ^ 2 - 1)
    rwa [zero_mul] at this
  refine squeeze_zero_norm (fun n => ?_) hg0
  simpa [Real.norm_eq_abs] using forward_close hb hxφ hx1 ω hy0φ hy01 hxs n h

omit [Nonempty H] in
omit [Nonempty A] in
/-- Any two-sided solution is the backward composition of its own earlier values. -/
lemma Z_back (ω : ℤ → A) {Y : ℤ → H → ℝ} (hYs : ∀ t, Y (t + 1) = next (Y t) (g (ω t)) (e (ω t))) :
    ∀ (n : ℕ) (t : ℤ), Z g e n (past ω t) (Y (t - n)) = Y t := by
  intro n
  induction n with
  | zero =>
    intro t
    show Y (t - ((0 : ℕ) : ℤ)) = Y t
    simp
  | succ n ih =>
    intro t
    show next (Z g e n (StationaryShares.shift (past ω t)) (Y (t - ((n + 1 : ℕ) : ℤ))))
      (g (past ω t 0)) (e (past ω t 0)) = Y t
    rw [shift_past, show t - ((n + 1 : ℕ) : ℤ) = t - 1 - (n : ℤ) by push_cast; ring, ih, past_zero]
    conv_rhs => rw [← sub_add_cancel t 1, hYs]

/-- (iii) Uniqueness: any two-sided solution above the floor is `X`. -/
theorem unique (hb : Bounds g e G ε D) {x₀ : H → ℝ} (hxφ : ∀ h, ε / D ≤ x₀ h)
    (hx1 : ∑ k, x₀ k = 1) (ω : ℤ → A) {Y : ℤ → H → ℝ} (hYφ : ∀ t h, ε / D ≤ Y t h)
    (hY1 : ∀ t, ∑ k, Y t k = 1) (hYs : ∀ t, Y (t + 1) = next (Y t) (g (ω t)) (e (ω t))) :
    Y = X g e x₀ ω := by
  obtain ⟨hθ0, hθ1⟩ := theta_bounds hb
  have hXs := X_simplex hb hxφ hx1 ω
  funext t h
  have hg0 : Tendsto (fun n : ℕ => (G / (G + ε)) ^ n * (1 / (ε / D) ^ 2 - 1)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul_const (1 / (ε / D) ^ 2 - 1)
    rwa [zero_mul] at this
  have hle : ∀ n : ℕ, |Y t h - X g e x₀ ω t h| ≤ (G / (G + ε)) ^ n * (1 / (ε / D) ^ 2 - 1) := by
    intro n
    have hZ := Z_close hb (hYφ (t - n)) (hXs (t - n)).1 (hY1 (t - n)) (hXs (t - n)).2 n (past ω t) h
    rwa [Z_back ω hYs n t, Z_back ω (fun s => X_step hb hxφ hx1 ω s) n t] at hZ
  have h0 : |Y t h - X g e x₀ ω t h| ≤ 0 := ge_of_tendsto' hg0 hle
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)

omit [Nonempty H] in
omit [Nonempty A] in
/-- (iv) Stationary dependent states give a stationary share process. -/
theorem law_shift [MeasurableSpace A] {μ : Measure (ℤ → A)} {x₀ : H → ℝ}
    (hT : Measurable (T : (ℤ → A) → (ℤ → A))) (hXm : Measurable fun ω => X g e x₀ ω)
    (hinv : μ.map T = μ) :
    μ.map (fun ω t => X g e x₀ ω (t + 1)) = μ.map (fun ω => X g e x₀ ω) := by
  have hc : (fun ω t => X g e x₀ ω (t + 1)) = (fun ω => X g e x₀ ω) ∘ T := by
    funext ω t
    show Zlim g e x₀ (past ω (t + 1)) = Zlim g e x₀ (past (T ω) t)
    rw [past_T]
  rw [hc, ← Measure.map_map hXm hT, hinv]

/-! ## Concrete witness and NEGATIVE for `unique`

Two households, one state (`A = Fin 1`), `g a h = e a h = 1`,
`G = ε = 1`, `D = 4` (floor `ε / D = 1 / 4`), start
`x₀ = ![1 / 2, 1 / 2]` and `ω = fun _ => 0`. The constant process
`Y t h = 1 / 2` is a two-sided solution above the floor, so `unique`
identifies `X` with it. The NEGATIVE keeps the same bounds, start and
state sequence but takes the two-sided solution `witnessY`, whose
deviation from `1 / 2` is `(1 / 3) ^ t`, dropping the named hypothesis
`hYφ : ∀ t h, ε / D ≤ Y t h` (at `t = 0`, `h = 1` the value is
`-1 / 2`); `hb`, `hxφ`, `hx1`, `hY1` and `hYs` are retained and
`witnessY ≠ X`. -/

/-- NEGATIVE two-sided solution: deviation `(1 / 3) ^ t` from `1 / 2`,
so it solves the dynamics and sums to one but dips below the floor. -/
def witnessY (t : ℤ) (h : Fin 2) : ℝ :=
  if h = 0 then 1 / 2 + (1 / 3 : ℝ) ^ t else 1 / 2 - (1 / 3 : ℝ) ^ t

/-- Non-vacuity witness. Every hypothesis of `unique` holds for the
concrete model (`hb`, `hxφ`, `hx1`, `hYφ`, `hY1` and `hYs` for the
constant process `fun _ _ => 1 / 2` checked directly), and the headline
is applied by name: the constant process equals `X`. -/
theorem unique_witness :
    (fun (_ : ℤ) (_ : Fin 2) => (1 / 2 : ℝ)) =
      X (fun (_ : Fin 1) (_ : Fin 2) => (1 : ℝ))
        (fun (_ : Fin 1) (_ : Fin 2) => (1 : ℝ))
        (![1 / 2, 1 / 2] : Fin 2 → ℝ) (fun _ : ℤ => (0 : Fin 1)) := by
  have hb : Bounds (fun (_ : Fin 1) (_ : Fin 2) => (1 : ℝ))
      (fun (_ : Fin 1) (_ : Fin 2) => (1 : ℝ)) 1 1 4 :=
    ⟨fun _ _ => by norm_num, fun _ _ => by norm_num, by norm_num,
      fun _ _ => by norm_num, fun _ => by norm_num [Fin.sum_univ_two]⟩
  refine unique (g := fun (_ : Fin 1) (_ : Fin 2) => (1 : ℝ))
    (e := fun (_ : Fin 1) (_ : Fin 2) => (1 : ℝ)) (G := 1) (ε := 1)
    (D := 4) (x₀ := (![1 / 2, 1 / 2] : Fin 2 → ℝ)) hb ?_ ?_
    (fun _ : ℤ => (0 : Fin 1)) ?_ ?_ ?_
  · intro h
    fin_cases h <;> norm_num
  · norm_num [Fin.sum_univ_two]
  · intro t h
    norm_num
  · intro t
    norm_num [Fin.sum_univ_two]
  · intro t
    funext h
    fin_cases h <;> norm_num [next, raw, Fin.sum_univ_two]

/-- NEGATIVE. The same bounds, start and state sequence as the witness,
with `Y = witnessY`: `hb`, `hxφ`, `hx1`, `hY1` and `hYs` are retained,
but the named hypothesis `hYφ : ∀ t h, ε / D ≤ Y t h` of `unique` is
dropped, since `witnessY 0 1 = -1 / 2 < 1 / 4`. The conclusion fails:
`witnessY ≠ X`, as `unique_witness` identifies `X 0 1` with `1 / 2`. -/
theorem unique_hYφ_drop_NEGATIVE :
    Bounds (fun (_ : Fin 1) (_ : Fin 2) => (1 : ℝ))
        (fun (_ : Fin 1) (_ : Fin 2) => (1 : ℝ)) 1 1 4 ∧
      (∀ h : Fin 2, (1 : ℝ) / 4 ≤ (![1 / 2, 1 / 2] : Fin 2 → ℝ) h) ∧
      (∑ k : Fin 2, (![1 / 2, 1 / 2] : Fin 2 → ℝ) k = 1) ∧
      (∀ t : ℤ, ∑ k : Fin 2, witnessY t k = 1) ∧
      (∀ t : ℤ, witnessY (t + 1) =
          next (witnessY t) (fun _ : Fin 2 => (1 : ℝ))
            (fun _ : Fin 2 => (1 : ℝ))) ∧
      ¬ (∀ (t : ℤ) (h : Fin 2), (1 : ℝ) / 4 ≤ witnessY t h) ∧
      ¬ witnessY = X (fun (_ : Fin 1) (_ : Fin 2) => (1 : ℝ))
          (fun (_ : Fin 1) (_ : Fin 2) => (1 : ℝ))
          (![1 / 2, 1 / 2] : Fin 2 → ℝ) (fun _ : ℤ => (0 : Fin 1)) := by
  have hb : Bounds (fun (_ : Fin 1) (_ : Fin 2) => (1 : ℝ))
      (fun (_ : Fin 1) (_ : Fin 2) => (1 : ℝ)) 1 1 4 :=
    ⟨fun _ _ => by norm_num, fun _ _ => by norm_num, by norm_num,
      fun _ _ => by norm_num, fun _ => by norm_num [Fin.sum_univ_two]⟩
  refine ⟨hb, fun h => by fin_cases h <;> norm_num,
    by norm_num [Fin.sum_univ_two], ?_, ?_, ?_, ?_⟩
  · intro t
    rw [Fin.sum_univ_two]
    change (1 / 2 + (1 / 3 : ℝ) ^ t) + (1 / 2 - (1 / 3 : ℝ) ^ t) = 1
    ring
  · intro t
    have hz : (1 / 3 : ℝ) ^ (t + 1) = (1 / 3 : ℝ) ^ t / 3 := by
      rw [zpow_add_one₀ (by norm_num)]
      ring
    have hsum : ∑ k, raw (witnessY t) (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) k
        = 3 := by
      rw [Fin.sum_univ_two]
      change ((1 / 2 + (1 / 3 : ℝ) ^ t) * 1 + 1) +
          ((1 / 2 - (1 / 3 : ℝ) ^ t) * 1 + 1) = 3
      ring
    funext h
    fin_cases h <;> simp [next, raw, witnessY, hz, hsum] <;> ring
  · intro hYφ
    have h := hYφ 0 1
    norm_num [witnessY] at h
  · intro hYX
    have hX : X (fun (_ : Fin 1) (_ : Fin 2) => (1 : ℝ))
        (fun (_ : Fin 1) (_ : Fin 2) => (1 : ℝ))
        (![1 / 2, 1 / 2] : Fin 2 → ℝ) (fun _ : ℤ => (0 : Fin 1)) 0 1 = 1 / 2 := by
      rw [← unique_witness]
    have hY : witnessY 0 1 = -1 / 2 := by norm_num [witnessY]
    have h1 := congrFun (congrFun hYX 0) 1
    rw [hY, hX] at h1
    norm_num at h1

end StationaryDependent

end

#print axioms StationaryDependent.X_step
#print axioms StationaryDependent.forward_tendsto
#print axioms StationaryDependent.unique
#print axioms StationaryDependent.law_shift
#print axioms StationaryDependent.unique_witness
#print axioms StationaryDependent.unique_hYφ_drop_NEGATIVE
