import FiniteHorizonOpt

/-! Stage 735: log rewards WITHOUT truncating the consumption rate (708/726's open item).

726 needed continuous rewards, so log utility was handled only with the consumption rate kept in `[δ, 1 − δ]`.
Here no truncation. Per-period consumption `c x a ≥ 0` and terminal wealth `gT x ≥ 0`, continuous, over the FULL
compact action set `A` (rates in `[0, 1]` allowed). Log utility is `Σ log c + log gT = log (Π c · gT)`.
(i)   `tot_aug`: run 726 on the augmented state `(x, π)` (`π` = running product), zero reward, terminal `π · gT`:
      its total is `π · prodc`.
(ii)  `log_eq`: when the product is positive, the log sum equals the log of the product (no factor is zero).
(iii) `log_optimal`: an optimal plan for the product exists (726); if ANY feasible plan gives positive consumption
      throughout, the optimal plan does too, and it maximises the log sum among all plans with finite log
      utility. Plans with a zero consumption have log utility `−∞` and are beaten.
So the optimum is automatically interior; no `[δ, 1 − δ]` truncation is needed.
Status: PARTIAL. Integrated and compiled in the library. -/
noncomputable section
open Set

namespace LogNoTruncation
open FiniteHorizonOpt

variable {X Act : Type*} [TopologicalSpace X] [TopologicalSpace Act]

/-- Product of consumptions along an open-loop plan, times terminal wealth. -/
def prodc (c : X → Act → ℝ) (gT : X → ℝ) (f : X → Act → X) : ℕ → X → (ℕ → Act) → ℝ
  | 0 => fun x _ => gT x
  | n + 1 => fun x p => c x (p 0) * prodc c gT f n (f x (p 0)) (fun i => p (i + 1))

/-- Log utility along an open-loop plan. -/
def lsum (c : X → Act → ℝ) (gT : X → ℝ) (f : X → Act → X) : ℕ → X → (ℕ → Act) → ℝ
  | 0 => fun x _ => Real.log (gT x)
  | n + 1 => fun x p => Real.log (c x (p 0)) + lsum c gT f n (f x (p 0)) (fun i => p (i + 1))

def raug : X × ℝ → Act → ℝ := fun _ _ => 0
def faug (c : X → Act → ℝ) (f : X → Act → X) : X × ℝ → Act → X × ℝ := fun y a => (f y.1 a, y.2 * c y.1 a)
def gaug (gT : X → ℝ) : X × ℝ → ℝ := fun y => y.2 * gT y.1

variable {c : X → Act → ℝ} {gT : X → ℝ} {f : X → Act → X}

omit [TopologicalSpace X] [TopologicalSpace Act] in
/-- (i) The augmented total is the running product. -/
lemma tot_aug (n : ℕ) : ∀ (x : X) (π : ℝ) (p : ℕ → Act),
    tot raug (faug c f) (gaug gT) n (x, π) p = π * prodc c gT f n x p := by
  induction n with
  | zero => intro x π p; simp [tot, prodc, gaug]
  | succ n ih =>
    intro x π p
    simp only [tot, raug, faug, zero_add]
    rw [ih]
    simp only [prodc]
    ring

omit [TopologicalSpace X] [TopologicalSpace Act] in
lemma prodc_nonneg (hc0 : ∀ x a, 0 ≤ c x a) (hg0 : ∀ x, 0 ≤ gT x) (n : ℕ) :
    ∀ x p, 0 ≤ prodc c gT f n x p := by
  induction n with
  | zero => intro x p; exact hg0 x
  | succ n ih => intro x p; exact mul_nonneg (hc0 _ _) (ih _ _)

omit [TopologicalSpace X] [TopologicalSpace Act] in
/-- (ii) Log of a positive product is the log sum. -/
lemma log_eq (hc0 : ∀ x a, 0 ≤ c x a) (hg0 : ∀ x, 0 ≤ gT x) (n : ℕ) :
    ∀ x p, 0 < prodc c gT f n x p → lsum c gT f n x p = Real.log (prodc c gT f n x p) := by
  induction n with
  | zero => intro x p _; rfl
  | succ n ih =>
    intro x p h
    simp only [prodc] at h
    have hr0 := prodc_nonneg (f := f) hc0 hg0 n (f x (p 0)) (fun i => p (i + 1))
    have hcpos : 0 < c x (p 0) := lt_of_le_of_ne (hc0 _ _) fun h0 => by
      rw [← h0, zero_mul] at h; exact lt_irrefl _ h
    have hrpos : 0 < prodc c gT f n (f x (p 0)) (fun i => p (i + 1)) := lt_of_le_of_ne hr0 fun h0 => by
      rw [← h0, mul_zero] at h; exact lt_irrefl _ h
    simp only [lsum, prodc]
    rw [ih _ _ hrpos, Real.log_mul hcpos.ne' hrpos.ne']

/-- (iii) An optimal plan exists over the full action set and is log-optimal. -/
theorem log_optimal {A : Set Act} (hA : IsCompact A) (hne : A.Nonempty)
    (hc : Continuous (Function.uncurry c)) (hc0 : ∀ x a, 0 ≤ c x a) (hgc : Continuous gT)
    (hg0 : ∀ x, 0 ≤ gT x) (hf : Continuous (Function.uncurry f)) (n : ℕ) (x0 : X) :
    ∃ p : ℕ → Act, (∀ i, p i ∈ A) ∧
      (∀ p' : ℕ → Act, (∀ i, p' i ∈ A) → prodc c gT f n x0 p' ≤ prodc c gT f n x0 p) ∧
      ∀ p' : ℕ → Act, (∀ i, p' i ∈ A) → 0 < prodc c gT f n x0 p' →
        0 < prodc c gT f n x0 p ∧ lsum c gT f n x0 p' ≤ lsum c gT f n x0 p := by
  have hr' : Continuous (Function.uncurry (raug : X × ℝ → Act → ℝ)) := continuous_const
  have hf' : Continuous (Function.uncurry (faug c f)) := by
    show Continuous fun z : (X × ℝ) × Act => (f z.1.1 z.2, z.1.2 * c z.1.1 z.2)
    have hp : Continuous fun z : (X × ℝ) × Act => (z.1.1, z.2) :=
      (continuous_fst.comp continuous_fst).prodMk continuous_snd
    exact (hf.comp hp).prodMk ((continuous_snd.comp continuous_fst).mul (hc.comp hp))
  have hg' : Continuous (gaug gT) := continuous_snd.mul (hgc.comp continuous_fst)
  obtain ⟨p, hp, hval⟩ := plan_attains hA hne hr' hf' hg' n (x0, 1)
  have hle : ∀ p' : ℕ → Act, (∀ i, p' i ∈ A) → prodc c gT f n x0 p' ≤ prodc c gT f n x0 p := by
    intro p' hp'
    have := plan_le hA hr' hf' hg' n (x0, 1) p' hp'
    rw [← hval] at this
    simpa only [tot_aug, one_mul] using this
  refine ⟨p, hp, hle, fun p' hp' hpos => ?_⟩
  have hP : 0 < prodc c gT f n x0 p := hpos.trans_le (hle p' hp')
  refine ⟨hP, ?_⟩
  rw [log_eq hc0 hg0 n _ _ hpos, log_eq hc0 hg0 n _ _ hP]
  exact Real.log_le_log hpos (hle p' hp')

/-- Witness: state and action both `ℝ`, full action set `Icc 0 1` (no
truncation), consumption `c x a = max a 0`, terminal wealth `gT x = 1`,
state unchanged, one period from `x0 = 0`. `log_optimal` is applied by
name: an optimal feasible plan exists, it maximises the consumption
product, and it is log-optimal against every feasible plan with positive
product. The constant plan `1` (product `1`, log sum `0`) shows the
optimum's product is at least `1` and its log sum at least `0`. -/
theorem log_optimal_witness :
    ∃ p : ℕ → ℝ, (∀ i : ℕ, p i ∈ Icc (0 : ℝ) 1) ∧
      (∀ p' : ℕ → ℝ, (∀ i : ℕ, p' i ∈ Icc (0 : ℝ) 1) →
        prodc (fun (_ : ℝ) (a : ℝ) => max a 0) (fun _ : ℝ => (1 : ℝ))
            (fun (x : ℝ) (_ : ℝ) => x) 1 0 p' ≤
          prodc (fun (_ : ℝ) (a : ℝ) => max a 0) (fun _ : ℝ => (1 : ℝ))
            (fun (x : ℝ) (_ : ℝ) => x) 1 0 p) ∧
      (∀ p' : ℕ → ℝ, (∀ i : ℕ, p' i ∈ Icc (0 : ℝ) 1) →
        0 < prodc (fun (_ : ℝ) (a : ℝ) => max a 0) (fun _ : ℝ => (1 : ℝ))
            (fun (x : ℝ) (_ : ℝ) => x) 1 0 p' →
        0 < prodc (fun (_ : ℝ) (a : ℝ) => max a 0) (fun _ : ℝ => (1 : ℝ))
            (fun (x : ℝ) (_ : ℝ) => x) 1 0 p ∧
          lsum (fun (_ : ℝ) (a : ℝ) => max a 0) (fun _ : ℝ => (1 : ℝ))
              (fun (x : ℝ) (_ : ℝ) => x) 1 0 p' ≤
            lsum (fun (_ : ℝ) (a : ℝ) => max a 0) (fun _ : ℝ => (1 : ℝ))
              (fun (x : ℝ) (_ : ℝ) => x) 1 0 p) ∧
      (1 : ℝ) ≤ prodc (fun (_ : ℝ) (a : ℝ) => max a 0) (fun _ : ℝ => (1 : ℝ))
          (fun (x : ℝ) (_ : ℝ) => x) 1 0 p ∧
      (0 : ℝ) ≤ lsum (fun (_ : ℝ) (a : ℝ) => max a 0) (fun _ : ℝ => (1 : ℝ))
          (fun (x : ℝ) (_ : ℝ) => x) 1 0 p := by
  obtain ⟨p, hp, hprod, hlog⟩ := log_optimal (X := ℝ) (Act := ℝ)
    (A := Icc (0 : ℝ) 1)
    (c := fun (_ : ℝ) (a : ℝ) => max a 0) (gT := fun _ : ℝ => (1 : ℝ))
    (f := fun (x : ℝ) (_ : ℝ) => x)
    isCompact_Icc ⟨0, left_mem_Icc.2 zero_le_one⟩
    (continuous_snd.max continuous_const)
    (fun (_x : ℝ) (a : ℝ) => le_max_right a 0)
    continuous_const (fun _x : ℝ => zero_le_one) continuous_fst 1 0
  have hone : prodc (fun (_ : ℝ) (a : ℝ) => max a 0) (fun _ : ℝ => (1 : ℝ))
      (fun (x : ℝ) (_ : ℝ) => x) 1 0 (fun _ : ℕ => (1 : ℝ)) = 1 := by
    norm_num [prodc]
  have hlogone : lsum (fun (_ : ℝ) (a : ℝ) => max a 0) (fun _ : ℝ => (1 : ℝ))
      (fun (x : ℝ) (_ : ℝ) => x) 1 0 (fun _ : ℕ => (1 : ℝ)) = 0 := by
    norm_num [lsum]
  have hfeas : ∀ i : ℕ, (fun _ : ℕ => (1 : ℝ)) i ∈ Icc (0 : ℝ) 1 :=
    fun _i : ℕ => ⟨zero_le_one, le_rfl⟩
  refine ⟨p, hp, hprod, hlog, ?_, ?_⟩
  · have hle := hprod (fun _ : ℕ => (1 : ℝ)) hfeas
    rw [hone] at hle
    exact hle
  · have hle := (hlog (fun _ : ℕ => (1 : ℝ)) hfeas (by rw [hone]; norm_num)).2
    rw [hlogone] at hle
    exact hle

/-- NEGATIVE: dropping the named hypothesis `hA : IsCompact A` in
`log_optimal`, in the same one-period model (consumption `max a 0`,
terminal wealth `1`, state unchanged) but with the non-compact action set
`Ico 0 1`, which is still nonempty with all continuity and nonnegativity
hypotheses retained. Every feasible plan has product `max (p 0) 0 = p 0`
with `p 0 < 1`, and the constant plan `(p 0 + 1) / 2` is feasible with a
strictly larger product, so no feasible plan maximises the product: the
existence conclusion of `log_optimal` fails. -/
theorem log_optimal_without_compact_NEGATIVE :
    (Ico (0 : ℝ) 1).Nonempty ∧
    ¬ ∃ p : ℕ → ℝ, (∀ i : ℕ, p i ∈ Ico (0 : ℝ) 1) ∧
        ∀ p' : ℕ → ℝ, (∀ i : ℕ, p' i ∈ Ico (0 : ℝ) 1) →
          prodc (fun (_ : ℝ) (a : ℝ) => max a 0) (fun _ : ℝ => (1 : ℝ))
              (fun (x : ℝ) (_ : ℝ) => x) 1 0 p' ≤
            prodc (fun (_ : ℝ) (a : ℝ) => max a 0) (fun _ : ℝ => (1 : ℝ))
              (fun (x : ℝ) (_ : ℝ) => x) 1 0 p := by
  refine ⟨⟨0, left_mem_Ico.2 zero_lt_one⟩, ?_⟩
  rintro ⟨p, hp, hmax⟩
  have hprodc : ∀ r : ℕ → ℝ,
      prodc (fun (_ : ℝ) (a : ℝ) => max a 0) (fun _ : ℝ => (1 : ℝ))
          (fun (x : ℝ) (_ : ℝ) => x) 1 0 r = max (r 0) 0 := by
    intro r
    norm_num [prodc]
  have hp0 : p 0 ∈ Ico (0 : ℝ) 1 := hp 0
  have hfeas : ∀ i : ℕ, (fun _ : ℕ => (p 0 + 1) / 2) i ∈ Ico (0 : ℝ) 1 :=
    fun _i : ℕ => ⟨by linarith [hp0.1], by linarith [hp0.2]⟩
  have h := hmax (fun _ : ℕ => (p 0 + 1) / 2) hfeas
  rw [hprodc, hprodc] at h
  rw [max_eq_left hp0.1] at h
  have hmid : max ((p 0 + 1) / 2) 0 = (p 0 + 1) / 2 :=
    max_eq_left (by linarith [hp0.1])
  rw [hmid] at h
  linarith [hp0.2]

end LogNoTruncation

end

#print axioms LogNoTruncation.log_optimal
#print axioms LogNoTruncation.log_optimal_witness
#print axioms LogNoTruncation.log_optimal_without_compact_NEGATIVE
