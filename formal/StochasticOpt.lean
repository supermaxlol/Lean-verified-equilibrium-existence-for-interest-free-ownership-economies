import Mathlib

/-! Stage 730: optimal policies with random transitions, finite horizon (726's open item; 708).

As 726, but the next state is random: `f x a s` with finitely many shocks `s` of weights `p s ≥ 0`. Policies are
closed-loop (`σ n x`: action with `n + 1` periods left at state `x`).
(i)   `V`: `V (n+1) x = sup_{a∈A} (r x a + Σ_s p s · V n (f x a s))`.
(ii)  `V_cont`: every `V n` is continuous.
(iii) `policy_le`: no feasible policy beats `V`.
(iv)  `policy_attains`: the greedy policy (a maximiser at every `(n, x)`) attains `V`: an optimal policy exists.
Not claimed: measurability or continuity of the greedy policy (not needed with finitely many shocks); infinite
horizon; log rewards without truncation.
Status: PARTIAL. Integrated and compiled in the library.
Update 2026-12-02: closed by later stages: infinite horizon; log without truncation (735, 736, 739, 740, 744, 746).
-/
noncomputable section
open scoped BigOperators
open Set

namespace StochasticOpt

variable {X Act Sx : Type*} [TopologicalSpace X] [TopologicalSpace Act] [Fintype Sx]

/-- (i) Backward induction with expected continuation. -/
def V (A : Set Act) (r : X → Act → ℝ) (f : X → Act → Sx → X) (p : Sx → ℝ) (g : X → ℝ) : ℕ → X → ℝ
  | 0 => g
  | n + 1 => fun x => sSup ((fun a => r x a + ∑ s, p s * V A r f p g n (f x a s)) '' A)

/-- Expected total reward of a closed-loop policy. -/
def tot (r : X → Act → ℝ) (f : X → Act → Sx → X) (p : Sx → ℝ) (g : X → ℝ) (σ : ℕ → X → Act) :
    ℕ → X → ℝ
  | 0 => g
  | n + 1 => fun x => r x (σ n x) + ∑ s, p s * tot r f p g σ n (f x (σ n x) s)

variable {A : Set Act} {r : X → Act → ℝ} {f : X → Act → Sx → X} {p : Sx → ℝ} {g : X → ℝ}

/-- (ii) Continuity. -/
theorem V_cont (hA : IsCompact A) (hr : Continuous (Function.uncurry r))
    (hf : ∀ s, Continuous fun xa : X × Act => f xa.1 xa.2 s) (hg : Continuous g) (n : ℕ) :
    Continuous (V A r f p g n) := by
  induction n with
  | zero => exact hg
  | succ n ih =>
    show Continuous fun x => sSup ((fun a => r x a + ∑ s, p s * V A r f p g n (f x a s)) '' A)
    exact hA.continuous_sSup (f := fun x a => r x a + ∑ s, p s * V A r f p g n (f x a s))
      (hr.add (continuous_finsetSum _ fun s _ => continuous_const.mul (ih.comp (hf s))))

lemma objc (hA : IsCompact A) (hr : Continuous (Function.uncurry r))
    (hf : ∀ s, Continuous fun xa : X × Act => f xa.1 xa.2 s) (hg : Continuous g) (n : ℕ) (x : X) :
    ContinuousOn (fun a => r x a + ∑ s, p s * V A r f p g n (f x a s)) A :=
  ((hr.comp (Continuous.prodMk_right x)).add (continuous_finsetSum _ fun s _ =>
    continuous_const.mul ((V_cont hA hr hf hg n).comp ((hf s).comp (Continuous.prodMk_right x))))).continuousOn

/-- (iii) No feasible policy beats the value. -/
theorem policy_le (hA : IsCompact A) (hr : Continuous (Function.uncurry r))
    (hf : ∀ s, Continuous fun xa : X × Act => f xa.1 xa.2 s) (hg : Continuous g) (hp : ∀ s, 0 ≤ p s)
    {σ : ℕ → X → Act} (hσ : ∀ n x, σ n x ∈ A) (n : ℕ) : ∀ x, tot r f p g σ n x ≤ V A r f p g n x := by
  induction n with
  | zero => intro x; exact le_rfl
  | succ n ih =>
    intro x
    show r x (σ n x) + ∑ s, p s * tot r f p g σ n (f x (σ n x) s) ≤
      sSup ((fun a => r x a + ∑ s, p s * V A r f p g n (f x a s)) '' A)
    have h1 : ∑ s, p s * tot r f p g σ n (f x (σ n x) s) ≤ ∑ s, p s * V A r f p g n (f x (σ n x) s) :=
      Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (ih _) (hp s)
    have h2 := le_csSup ((hA.image_of_continuousOn (objc hA hr hf hg n x)).bddAbove) (⟨σ n x, hσ n x, rfl⟩ :
      r x (σ n x) + ∑ s, p s * V A r f p g n (f x (σ n x) s) ∈
        (fun a => r x a + ∑ s, p s * V A r f p g n (f x a s)) '' A)
    linarith

/-- (iv) An optimal policy exists. -/
theorem policy_attains (hA : IsCompact A) (hne : A.Nonempty) (hr : Continuous (Function.uncurry r))
    (hf : ∀ s, Continuous fun xa : X × Act => f xa.1 xa.2 s) (hg : Continuous g) :
    ∃ σ : ℕ → X → Act, (∀ n x, σ n x ∈ A) ∧ ∀ n x, tot r f p g σ n x = V A r f p g n x := by
  have hex : ∀ n x, ∃ a ∈ A, IsMaxOn (fun a => r x a + ∑ s, p s * V A r f p g n (f x a s)) A a :=
    fun n x => hA.exists_isMaxOn hne (objc hA hr hf hg n x)
  choose σ hσA hσmax using hex
  refine ⟨σ, hσA, fun n => ?_⟩
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    show r x (σ n x) + ∑ s, p s * tot r f p g σ n (f x (σ n x) s) =
      sSup ((fun a => r x a + ∑ s, p s * V A r f p g n (f x a s)) '' A)
    simp only [ih]
    refine (IsGreatest.csSup_eq (s := (fun a => r x a + ∑ s, p s * V A r f p g n (f x a s)) '' A)
      ⟨⟨σ n x, hσA n x, rfl⟩, ?_⟩).symm
    rintro _ ⟨b, hb, rfl⟩
    exact hσmax n x hb

/-- Witness: one period, state and action both `ℝ`, one shock (`Fin 1`) of
weight `1`, action set `Icc 0 1`, reward equal to the action, state
unchanged, terminal value `0`. `policy_attains` gives a feasible policy
attaining `V` at every horizon and state, and `policy_le` applied to the
constant policy `1` (which earns `1` in one period) shows `1 ≤ V 1 0`. -/
theorem policy_attains_witness :
    (∃ σ : ℕ → ℝ → ℝ, (∀ (n : ℕ) (x : ℝ), σ n x ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ (n : ℕ) (x : ℝ),
        tot (fun (_ : ℝ) (a : ℝ) => a) (fun (x : ℝ) (_ : ℝ) (_ : Fin 1) => x)
            (fun _ : Fin 1 => (1 : ℝ)) (fun _ : ℝ => (0 : ℝ)) σ n x =
          V (Set.Icc (0 : ℝ) 1) (fun (_ : ℝ) (a : ℝ) => a)
            (fun (x : ℝ) (_ : ℝ) (_ : Fin 1) => x) (fun _ : Fin 1 => (1 : ℝ))
            (fun _ : ℝ => (0 : ℝ)) n x) ∧
      (1 : ℝ) ≤ V (Set.Icc (0 : ℝ) 1) (fun (_ : ℝ) (a : ℝ) => a)
          (fun (x : ℝ) (_ : ℝ) (_ : Fin 1) => x) (fun _ : Fin 1 => (1 : ℝ))
          (fun _ : ℝ => (0 : ℝ)) 1 0 := by
  have hr : Continuous (Function.uncurry (fun (_ : ℝ) (a : ℝ) => a)) :=
    continuous_snd
  have hf : ∀ s : Fin 1, Continuous
      (fun xa : ℝ × ℝ => (fun (x : ℝ) (_ : ℝ) (_ : Fin 1) => x) xa.1 xa.2 s) :=
    fun _ : Fin 1 => continuous_fst
  have hg : Continuous (fun _ : ℝ => (0 : ℝ)) := continuous_const
  refine ⟨policy_attains (X := ℝ) (Act := ℝ) (Sx := Fin 1)
    (A := Set.Icc (0 : ℝ) 1) (r := fun (_ : ℝ) (a : ℝ) => a)
    (f := fun (x : ℝ) (_ : ℝ) (_ : Fin 1) => x) (p := fun _ : Fin 1 => (1 : ℝ))
    (g := fun _ : ℝ => (0 : ℝ)) isCompact_Icc
    ⟨0, left_mem_Icc.2 zero_le_one⟩ hr hf hg, ?_⟩
  have hle := policy_le (X := ℝ) (Act := ℝ) (Sx := Fin 1)
    (A := Set.Icc (0 : ℝ) 1) (r := fun (_ : ℝ) (a : ℝ) => a)
    (f := fun (x : ℝ) (_ : ℝ) (_ : Fin 1) => x) (p := fun _ : Fin 1 => (1 : ℝ))
    (g := fun _ : ℝ => (0 : ℝ)) isCompact_Icc hr hf hg
    (fun _ : Fin 1 => zero_le_one)
    (σ := fun (_ : ℕ) (_ : ℝ) => (1 : ℝ))
    (fun (_ : ℕ) (_ : ℝ) => ⟨zero_le_one, le_rfl⟩) 1 0
  have htot : tot (fun (_ : ℝ) (a : ℝ) => a)
      (fun (x : ℝ) (_ : ℝ) (_ : Fin 1) => x) (fun _ : Fin 1 => (1 : ℝ))
      (fun _ : ℝ => (0 : ℝ)) (fun (_ : ℕ) (_ : ℝ) => (1 : ℝ)) 1 0 = 1 := by
    show (1 : ℝ) + (∑ _s : Fin 1, (1 : ℝ) * 0) = 1
    simp only [Fin.sum_univ_one, mul_zero, add_zero]
  rw [htot] at hle
  exact hle

/-- NEGATIVE: dropping the named hypothesis `hA : IsCompact A` in
`policy_attains`, in the same one-period/one-shock model but with the
non-compact action set `Ico 0 1` (nonempty, reward/transition/terminal
value still continuous). The value is `sSup (Ico 0 1) = 1`, but every
feasible policy earns its first action, which is `< 1`, so no feasible
policy attains `V` at horizon `1`, state `0`. -/
theorem policy_attains_without_compact_NEGATIVE :
    ¬ ∃ σ : ℕ → ℝ → ℝ, (∀ (n : ℕ) (x : ℝ), σ n x ∈ Set.Ico (0 : ℝ) 1) ∧
      ∀ (n : ℕ) (x : ℝ),
        tot (fun (_ : ℝ) (a : ℝ) => a) (fun (x : ℝ) (_ : ℝ) (_ : Fin 1) => x)
            (fun _ : Fin 1 => (1 : ℝ)) (fun _ : ℝ => (0 : ℝ)) σ n x =
          V (Set.Ico (0 : ℝ) 1) (fun (_ : ℝ) (a : ℝ) => a)
            (fun (x : ℝ) (_ : ℝ) (_ : Fin 1) => x) (fun _ : Fin 1 => (1 : ℝ))
            (fun _ : ℝ => (0 : ℝ)) n x := by
  rintro ⟨σ, hσ, hatt⟩
  have hV : V (Set.Ico (0 : ℝ) 1) (fun (_ : ℝ) (a : ℝ) => a)
      (fun (x : ℝ) (_ : ℝ) (_ : Fin 1) => x) (fun _ : Fin 1 => (1 : ℝ))
      (fun _ : ℝ => (0 : ℝ)) 1 0 = 1 := by
    show sSup ((fun a : ℝ => a + (∑ _s : Fin 1, (1 : ℝ) * 0)) ''
      Set.Ico (0 : ℝ) 1) = 1
    simp only [Fin.sum_univ_one, mul_zero, add_zero]
    have himg : (fun a : ℝ => a) '' Set.Ico (0 : ℝ) 1 = Set.Ico (0 : ℝ) 1 := by
      ext y
      simp only [Set.mem_image, Set.mem_Ico]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ha
      · intro hy
        exact ⟨y, hy, rfl⟩
    rw [himg]
    exact csSup_Ico zero_lt_one
  have htot : tot (fun (_ : ℝ) (a : ℝ) => a)
      (fun (x : ℝ) (_ : ℝ) (_ : Fin 1) => x) (fun _ : Fin 1 => (1 : ℝ))
      (fun _ : ℝ => (0 : ℝ)) σ 1 0 = σ 0 0 := by
    show σ 0 0 + (∑ _s : Fin 1, (1 : ℝ) * 0) = σ 0 0
    simp only [Fin.sum_univ_one, mul_zero, add_zero]
  have heq := hatt 1 0
  rw [htot, hV] at heq
  exact absurd heq (ne_of_lt (hσ 0 0).2)

end StochasticOpt

end

#print axioms StochasticOpt.policy_le
#print axioms StochasticOpt.policy_attains
#print axioms StochasticOpt.policy_attains_witness
#print axioms StochasticOpt.policy_attains_without_compact_NEGATIVE
