import StochasticInfinite

/-! Stage 744: history-dependent policies in the finite-shock infinite-horizon problem (739's open item).

A history-dependent policy `τ : List Sx → X → Act` chooses the action from the list of shocks seen so far (most
recent first) and the current state. From a fixed start this covers every non-anticipating policy: date, past
states and past actions are all functions of the start and the shock history.
(i)   `JH`: its expected discounted `n`-period value.
(ii)  `history_le`: no history-dependent policy beats `v*` beyond the tail `βⁿ‖v*‖` (same induction as 739
      `policy_le`, generalised over the policy subtree).
(iii) `markov_eq`: Markov policies are the special case `τ h = τM (length h)`, with the same value as 739 `J`.
(iv)  `history_limsup`: hence for every history-dependent policy whose value converges, the limit is ≤ v*(x); the greedy
      stationary policy of 739 attains `v*` (739 `greedy_tendsto`); so `v*` is the optimal value over all
      non-anticipating policies.
Status: PROVED (REPL-clean 2026-12-01). -/
noncomputable section
open scoped BigOperators
open Set Filter Topology Finset
open scoped BoundedContinuousFunction

namespace StochasticHistory
open StochasticInfinite

variable {X Act Sx : Type*} [TopologicalSpace X] [TopologicalSpace Act] [Fintype Sx]
variable {A : Set Act} {r : X → Act → ℝ} {f : X → Act → Sx → X} {p : Sx → ℝ} {β Rb : ℝ}

/-- (i) Value of a history-dependent policy. -/
def JH (r : X → Act → ℝ) (f : X → Act → Sx → X) (p : Sx → ℝ) (β : ℝ) :
    ℕ → (List Sx → X → Act) → X → ℝ
  | 0, _, _ => 0
  | n + 1, τ, x => r x (τ [] x) + β * ∑ s, p s * JH r f p β n (fun h => τ (h ++ [s])) (f x (τ [] x) s)

/-- (ii) No history-dependent policy beats `v*` up to the tail. -/
theorem history_le (H : Hyp A r f p β Rb) (n : ℕ) :
    ∀ (τ : List Sx → X → Act), (∀ h x, τ h x ∈ A) → ∀ x, JH r f p β n τ x ≤ vstar H x + β ^ n * ‖vstar H‖ := by
  induction n with
  | zero => intro τ _ x; simp only [JH, pow_zero, one_mul]; linarith [neg_abs_le (vstar H x), vabs H x]
  | succ n ih =>
    intro τ hτ x
    have hE : ∑ s, p s * JH r f p β n (fun h => τ (h ++ [s])) (f x (τ [] x) s) ≤
        Ev f p (vstar H) x (τ [] x) + β ^ n * ‖vstar H‖ := by
      rw [← Ev_add H]
      exact Finset.sum_le_sum fun s _ =>
        mul_le_mul_of_nonneg_left (ih _ (fun h y => hτ _ y) _) (H.hp0 s)
    have h1 := le_bell H x (hτ [] x)
    have h2 := mul_le_mul_of_nonneg_left hE H.hβ0
    simp only [JH]
    rw [pow_succ]
    nlinarith

omit [TopologicalSpace X] [TopologicalSpace Act] in
/-- (iii) Markov policies are the history-dependent policies that read only the length of the history. -/
theorem markov_eq (n : ℕ) :
    ∀ (τ : ℕ → X → Act) (x : X), JH r f p β n (fun h => τ h.length) x = J r f p β n τ x := by
  induction n with
  | zero => intro τ x; rfl
  | succ n ih =>
    intro τ x
    simp only [JH, J, List.length_nil]
    congr 2
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← ih (fun t => τ (t + 1))]
    simp only [List.length_append, List.length_singleton]

/-- (iv) `v*` bounds the limit value of every history-dependent policy. -/
theorem history_limsup (H : Hyp A r f p β Rb) {τ : List Sx → X → Act} (hτ : ∀ h x, τ h x ∈ A) (x : X)
    {L : ℝ} (hL : Tendsto (fun n => JH r f p β n τ x) atTop (𝓝 L)) : L ≤ vstar H x := by
  have ht : Tendsto (fun n => vstar H x + β ^ n * ‖vstar H‖) atTop (𝓝 (vstar H x)) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one H.hβ0 H.hβ1).mul_const ‖vstar H‖
    simpa using tendsto_const_nhds.add this
  exact le_of_tendsto_of_tendsto' hL ht fun n => history_le H n τ hτ x

/-- Witness: state, action and shock all `Unit`, action set `univ`,
constant reward `1`, unchanged state, shock probability `1`, discount
`1 / 2`, reward bound `1`, and the constant history-dependent policy
`τ h x = ()`. `history_le` applied by name at `n = 1` bounds its
one-period value, which is exactly `1`, by `vstar H () + (1 / 2) * ‖vstar H‖`. -/
theorem history_le_witness :
    ∃ H : Hyp (Set.univ : Set Unit) (fun (_ : Unit) (_ : Unit) => (1 : ℝ))
        (fun (x : Unit) (_ : Unit) (_ : Unit) => x) (fun _ : Unit => (1 : ℝ))
        (1 / 2 : ℝ) (1 : ℝ),
      JH (fun (_ : Unit) (_ : Unit) => (1 : ℝ))
          (fun (x : Unit) (_ : Unit) (_ : Unit) => x) (fun _ : Unit => (1 : ℝ))
          (1 / 2 : ℝ) 1 (fun (_ : List Unit) (_ : Unit) => ()) () = 1 ∧
        (1 : ℝ) ≤ vstar H () + (1 / 2 : ℝ) * ‖vstar H‖ := by
  let H : Hyp (Set.univ : Set Unit) (fun (_ : Unit) (_ : Unit) => (1 : ℝ))
      (fun (x : Unit) (_ : Unit) (_ : Unit) => x) (fun _ : Unit => (1 : ℝ))
      (1 / 2 : ℝ) (1 : ℝ) :=
    ⟨isCompact_univ, ⟨(), Set.mem_univ ()⟩, continuous_const,
      fun _ : Unit => continuous_fst,
      fun (_ : Unit) (_ : Unit) => le_of_eq abs_one,
      fun _ : Unit => zero_le_one,
      by simp only [Finset.univ_unique, Finset.sum_singleton],
      by norm_num, by norm_num⟩
  have hJH : JH (fun (_ : Unit) (_ : Unit) => (1 : ℝ))
        (fun (x : Unit) (_ : Unit) (_ : Unit) => x) (fun _ : Unit => (1 : ℝ))
        (1 / 2 : ℝ) 1 (fun (_ : List Unit) (_ : Unit) => ()) () = 1 := by
    simp only [JH, Finset.univ_unique, Finset.sum_singleton]
    norm_num
  have hle := history_le H 1 (fun (_ : List Unit) (_ : Unit) => ())
    (fun (_h : List Unit) (_x : Unit) => Set.mem_univ ()) ()
  rw [hJH] at hle
  refine ⟨H, hJH, ?_⟩
  have hpow : ((1 / 2 : ℝ) ^ (1 : ℕ)) = 1 / 2 := pow_one (1 / 2 : ℝ)
  rw [hpow] at hle
  exact hle

/-- NEGATIVE: dropping the named hypothesis `hτ : ∀ h x, τ h x ∈ A` in
`history_le`. State `Unit`, action `Fin 2`, shock `Unit`, action set
`A = {0}`, reward `r x a = a` (so the feasible action earns `0` and the
infeasible action `1` earns `1`), unchanged state, shock probability
`1`, discount `1 / 2`, reward bound `1`; every field of `Hyp` is
retained. The constant history-dependent policy `τ h x = 1` never takes
a feasible action, its two-period value is `1 + 1 / 2 = 3 / 2`, while
`vstar H () = 0` (the greedy policy of 739 must take action `0`), so
the conclusion `JH … 2 τ () ≤ vstar H () + (1 / 2) ^ 2 * ‖vstar H‖`
fails. -/
theorem history_le_without_feasible_NEGATIVE :
    ∃ H : Hyp ({0} : Set (Fin 2)) (fun (_ : Unit) (a : Fin 2) => (a : ℝ))
        (fun (x : Unit) (_ : Fin 2) (_ : Unit) => x) (fun _ : Unit => (1 : ℝ))
        (1 / 2 : ℝ) (1 : ℝ),
      (∀ (h : List Unit) (x : Unit),
        (fun (_ : List Unit) (_ : Unit) => (1 : Fin 2)) h x ∉ ({0} : Set (Fin 2))) ∧
      ¬ JH (fun (_ : Unit) (a : Fin 2) => (a : ℝ))
          (fun (x : Unit) (_ : Fin 2) (_ : Unit) => x) (fun _ : Unit => (1 : ℝ))
          (1 / 2 : ℝ) 2 (fun (_ : List Unit) (_ : Unit) => (1 : Fin 2)) () ≤
        vstar H () + (1 / 2 : ℝ) ^ (2 : ℕ) * ‖vstar H‖ := by
  have hrb : ∀ (_ : Unit) (a : Fin 2), |(a : ℝ)| ≤ 1 := by
    intro _x a
    fin_cases a
    · norm_num
    · norm_num
  let H : Hyp ({0} : Set (Fin 2)) (fun (_ : Unit) (a : Fin 2) => (a : ℝ))
      (fun (x : Unit) (_ : Fin 2) (_ : Unit) => x) (fun _ : Unit => (1 : ℝ))
      (1 / 2 : ℝ) (1 : ℝ) :=
    ⟨isCompact_singleton, ⟨0, rfl⟩, continuous_of_discreteTopology,
      fun _ : Unit => continuous_of_discreteTopology, hrb,
      fun _ : Unit => zero_le_one,
      by simp only [Finset.univ_unique, Finset.sum_singleton],
      by norm_num, by norm_num⟩
  obtain ⟨σ, hσ⟩ := StochasticInfinite.greedy H
  have hσ0 : σ () = 0 := (hσ ()).1
  have hv : vstar H () = 0 := by
    have h := (hσ ()).2
    rw [hσ0] at h
    change vstar H () = ((0 : Fin 2) : ℝ) + (1 / 2 : ℝ) *
      Ev (fun (x : Unit) (_ : Fin 2) (_ : Unit) => x) (fun _ : Unit => (1 : ℝ))
        (vstar H) () (0 : Fin 2) at h
    have hEv : Ev (fun (x : Unit) (_ : Fin 2) (_ : Unit) => x)
        (fun _ : Unit => (1 : ℝ)) (vstar H) () (0 : Fin 2) = vstar H () := by
      unfold Ev
      simp only [Finset.univ_unique, Finset.sum_singleton, one_mul]
    rw [hEv] at h
    norm_num at h
    linarith
  have hnorm : ‖vstar H‖ = 0 := by
    have hfun : vstar H = 0 := by
      apply BoundedContinuousFunction.ext
      intro x
      cases x
      simpa using hv
    rw [hfun, norm_zero]
  have hJH : JH (fun (_ : Unit) (a : Fin 2) => (a : ℝ))
        (fun (x : Unit) (_ : Fin 2) (_ : Unit) => x) (fun _ : Unit => (1 : ℝ))
        (1 / 2 : ℝ) 2 (fun (_ : List Unit) (_ : Unit) => (1 : Fin 2)) () = 3 / 2 := by
    simp only [JH, Finset.univ_unique, Finset.sum_singleton, Fin.val_one,
      Nat.cast_one]
    norm_num
  refine ⟨H, fun (_h : List Unit) (_x : Unit) => by
      show (1 : Fin 2) ∉ ({0} : Set (Fin 2))
      simp only [Set.mem_singleton_iff]
      norm_num, ?_⟩
  rw [hJH, hv, hnorm]
  norm_num

end StochasticHistory

end

#print axioms StochasticHistory.history_le
#print axioms StochasticHistory.markov_eq
#print axioms StochasticHistory.history_limsup
#print axioms StochasticHistory.history_le_witness
#print axioms StochasticHistory.history_le_without_feasible_NEGATIVE
