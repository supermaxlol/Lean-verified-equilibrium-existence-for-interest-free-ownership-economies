import Mathlib

/-! Stage 726: optimal policies exist in size-reactive environments, finite horizon (708's open item).

708 showed that when the environment reacts to the SIZE of a household's position the optimal rate depends on
wealth. Here: an optimal plan still exists. State `x` (wealth and environment, any topological space), actions in a
fixed nonempty compact set `A` (consumption rate and portfolio shares), deterministic transition `f x a` (which may
depend on size, e.g. price impact), period reward `r x a` and terminal value `g`, all continuous.

(i)   `V`: backward induction, `V 0 = g`, `V (n+1) x = sup_{a∈A} (r x a + V n (f x a))`.
(ii)  `V_cont`: every `V n` is continuous (maximum theorem on a fixed compact set).
(iii) `plan_le`: every feasible plan earns at most `V n x`.
(iv)  `plan_attains`: some feasible plan earns exactly `V n x`, so an optimal plan exists and `V` is the optimal
      value.
Instance (708): log rewards are continuous once the consumption rate is kept in `[δ, 1 − δ]` and wealth stays
positive; the truncation is an assumption here, removing it (showing the optimum is interior) is not done.
Not claimed: stochastic transitions (expected continuation; the same argument with an integral, not formalised);
infinite horizon.
Status: PARTIAL. Integrated and compiled in the library.
Update 2026-12-02: closed by later stages: log without truncation; infinite horizon; stochastic (735, 736, 739, 740, 744).
-/
noncomputable section
open Set

namespace FiniteHorizonOpt

variable {X Act : Type*} [TopologicalSpace X] [TopologicalSpace Act]

/-- (i) Backward induction. -/
def V (A : Set Act) (r : X → Act → ℝ) (f : X → Act → X) (g : X → ℝ) : ℕ → X → ℝ
  | 0 => g
  | n + 1 => fun x => sSup ((fun a => r x a + V A r f g n (f x a)) '' A)

/-- Total reward of an open-loop plan. -/
def tot (r : X → Act → ℝ) (f : X → Act → X) (g : X → ℝ) : ℕ → X → (ℕ → Act) → ℝ
  | 0 => fun x _ => g x
  | n + 1 => fun x p => r x (p 0) + tot r f g n (f x (p 0)) (fun i => p (i + 1))

variable {A : Set Act} {r : X → Act → ℝ} {f : X → Act → X} {g : X → ℝ}

/-- (ii) Continuity of every value function. -/
theorem V_cont (hA : IsCompact A) (hr : Continuous (Function.uncurry r))
    (hf : Continuous (Function.uncurry f)) (hg : Continuous g) (n : ℕ) : Continuous (V A r f g n) := by
  induction n with
  | zero => exact hg
  | succ n ih =>
    show Continuous fun x => sSup ((fun a => r x a + V A r f g n (f x a)) '' A)
    exact hA.continuous_sSup (f := fun x a => r x a + V A r f g n (f x a)) (hr.add (ih.comp hf))

lemma bdd (hA : IsCompact A) (hr : Continuous (Function.uncurry r))
    (hf : Continuous (Function.uncurry f)) (hg : Continuous g) (n : ℕ) (x : X) :
    BddAbove ((fun a => r x a + V A r f g n (f x a)) '' A) :=
  (hA.image_of_continuousOn (((hr.comp (Continuous.prodMk_right x)).add
    ((V_cont hA hr hf hg n).comp (hf.comp (Continuous.prodMk_right x)))).continuousOn)).bddAbove

/-- (iii) No feasible plan beats the value. -/
theorem plan_le (hA : IsCompact A) (hr : Continuous (Function.uncurry r))
    (hf : Continuous (Function.uncurry f)) (hg : Continuous g) (n : ℕ) :
    ∀ x (p : ℕ → Act), (∀ i, p i ∈ A) → tot r f g n x p ≤ V A r f g n x := by
  induction n with
  | zero => intro x p _; exact le_rfl
  | succ n ih =>
    intro x p hp
    show r x (p 0) + tot r f g n (f x (p 0)) (fun i => p (i + 1)) ≤
      sSup ((fun a => r x a + V A r f g n (f x a)) '' A)
    have h1 := ih (f x (p 0)) (fun i => p (i + 1)) (fun i => hp (i + 1))
    have h2 := le_csSup (bdd hA hr hf hg n x) (⟨p 0, hp 0, rfl⟩ :
      r x (p 0) + V A r f g n (f x (p 0)) ∈ (fun a => r x a + V A r f g n (f x a)) '' A)
    linarith

/-- (iv) Some feasible plan attains the value. -/
theorem plan_attains (hA : IsCompact A) (hne : A.Nonempty) (hr : Continuous (Function.uncurry r))
    (hf : Continuous (Function.uncurry f)) (hg : Continuous g) (n : ℕ) :
    ∀ x, ∃ p : ℕ → Act, (∀ i, p i ∈ A) ∧ tot r f g n x p = V A r f g n x := by
  induction n with
  | zero =>
    intro x
    obtain ⟨a, ha⟩ := hne
    exact ⟨fun _ => a, fun _ => ha, rfl⟩
  | succ n ih =>
    intro x
    have hc : ContinuousOn (fun a => r x a + V A r f g n (f x a)) A :=
      ((hr.comp (Continuous.prodMk_right x)).add
        ((V_cont hA hr hf hg n).comp (hf.comp (Continuous.prodMk_right x)))).continuousOn
    obtain ⟨a, ha, hmax⟩ := hA.exists_isMaxOn hne hc
    obtain ⟨p', hp', hval⟩ := ih (f x a)
    refine ⟨fun i => Nat.casesOn i a p', fun i => ?_, ?_⟩
    · cases i with
      | zero => exact ha
      | succ i => exact hp' i
    · show r x a + tot r f g n (f x a) p' = sSup ((fun a => r x a + V A r f g n (f x a)) '' A)
      rw [hval]
      refine (IsGreatest.csSup_eq (s := (fun a => r x a + V A r f g n (f x a)) '' A) ⟨⟨a, ha, rfl⟩, ?_⟩).symm
      rintro _ ⟨b, hb, rfl⟩
      exact hmax hb

/-- Witness: one period, state and action both `ℝ`, action set `Icc 0 1`,
reward equal to the action, state unchanged, terminal value `0`.
`plan_attains` gives a feasible plan attaining `V` at `x = 0`, and
`plan_le` applied to the constant plan `1` (which earns `1`) shows
`1 ≤ V 1 0`. -/
theorem plan_attains_witness :
    (∃ p : ℕ → ℝ, (∀ i : ℕ, p i ∈ Set.Icc (0 : ℝ) 1) ∧
      tot (fun (_ : ℝ) (a : ℝ) => a) (fun (x : ℝ) (_ : ℝ) => x)
          (fun _ : ℝ => (0 : ℝ)) 1 0 p =
        V (Set.Icc (0 : ℝ) 1) (fun (_ : ℝ) (a : ℝ) => a)
          (fun (x : ℝ) (_ : ℝ) => x) (fun _ : ℝ => (0 : ℝ)) 1 0) ∧
      (1 : ℝ) ≤ V (Set.Icc (0 : ℝ) 1) (fun (_ : ℝ) (a : ℝ) => a)
          (fun (x : ℝ) (_ : ℝ) => x) (fun _ : ℝ => (0 : ℝ)) 1 0 := by
  have hr : Continuous (Function.uncurry (fun (_ : ℝ) (a : ℝ) => a)) :=
    continuous_snd
  have hf : Continuous (Function.uncurry (fun (x : ℝ) (_ : ℝ) => x)) :=
    continuous_fst
  have hg : Continuous (fun _ : ℝ => (0 : ℝ)) := continuous_const
  refine ⟨plan_attains (X := ℝ) (Act := ℝ) (A := Set.Icc (0 : ℝ) 1)
    (r := fun (_ : ℝ) (a : ℝ) => a) (f := fun (x : ℝ) (_ : ℝ) => x)
    (g := fun _ : ℝ => (0 : ℝ)) isCompact_Icc
    ⟨0, left_mem_Icc.2 zero_le_one⟩ hr hf hg 1 0, ?_⟩
  have hle := plan_le (X := ℝ) (Act := ℝ) (A := Set.Icc (0 : ℝ) 1)
    (r := fun (_ : ℝ) (a : ℝ) => a) (f := fun (x : ℝ) (_ : ℝ) => x)
    (g := fun _ : ℝ => (0 : ℝ)) isCompact_Icc hr hf hg 1 0
    (fun _ : ℕ => (1 : ℝ)) (fun _ : ℕ => ⟨zero_le_one, le_rfl⟩)
  have htot : tot (fun (_ : ℝ) (a : ℝ) => a) (fun (x : ℝ) (_ : ℝ) => x)
      (fun _ : ℝ => (0 : ℝ)) 1 0 (fun _ : ℕ => (1 : ℝ)) = 1 := by simp [tot]
  rw [htot] at hle
  exact hle

/-- NEGATIVE: dropping the named hypothesis `hA : IsCompact A` in
`plan_attains`, in the same one-period model but with the non-compact
action set `Ico 0 1` (nonempty, reward/transition/terminal value still
continuous). The value is `sSup (Ico 0 1) = 1`, but every feasible plan
earns its first action, which is `< 1`, so no feasible plan attains `V`. -/
theorem plan_attains_without_compact_NEGATIVE :
    ¬ ∃ p : ℕ → ℝ, (∀ i : ℕ, p i ∈ Set.Ico (0 : ℝ) 1) ∧
      tot (fun (_ : ℝ) (a : ℝ) => a) (fun (x : ℝ) (_ : ℝ) => x)
          (fun _ : ℝ => (0 : ℝ)) 1 0 p =
        V (Set.Ico (0 : ℝ) 1) (fun (_ : ℝ) (a : ℝ) => a)
          (fun (x : ℝ) (_ : ℝ) => x) (fun _ : ℝ => (0 : ℝ)) 1 0 := by
  rintro ⟨p, hp, heq⟩
  have hV : V (Set.Ico (0 : ℝ) 1) (fun (_ : ℝ) (a : ℝ) => a)
      (fun (x : ℝ) (_ : ℝ) => x) (fun _ : ℝ => (0 : ℝ)) 1 0 = 1 := by
    show sSup ((fun a : ℝ => a + 0) '' Set.Ico (0 : ℝ) 1) = 1
    have himg : (fun a : ℝ => a + 0) '' Set.Ico (0 : ℝ) 1 = Set.Ico (0 : ℝ) 1 := by
      ext y
      simp only [Set.mem_image, Set.mem_Ico, add_zero]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ha
      · intro hy
        exact ⟨y, hy, rfl⟩
    rw [himg]
    exact csSup_Ico zero_lt_one
  have htot : tot (fun (_ : ℝ) (a : ℝ) => a) (fun (x : ℝ) (_ : ℝ) => x)
      (fun _ : ℝ => (0 : ℝ)) 1 0 p = p 0 := by
    show p 0 + 0 = p 0
    exact add_zero _
  rw [htot, hV] at heq
  exact absurd heq (ne_of_lt (hp 0).2)

end FiniteHorizonOpt

end

#print axioms FiniteHorizonOpt.plan_le
#print axioms FiniteHorizonOpt.plan_attains
#print axioms FiniteHorizonOpt.plan_attains_witness
#print axioms FiniteHorizonOpt.plan_attains_without_compact_NEGATIVE
