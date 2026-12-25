import FrechetLink
import IssuanceContinuation

/-! Stage 583: stage 580's nondegeneracy hypothesis, reduced to a linear-algebra statement.

**Status: PARTIAL.**

Stage 580 (`unique_all_model`) proves Gap B on `[0, ē]` under the hypothesis that at every positive
zero `(x, e)` of the class map `Φ` the price-Jacobian `v ↦ DΦ(x, e)(v, 0)` is injective. Stage 570
computed that Jacobian only at `e = 0`. Here it is computed at every issuance level.

(1) `deriv_formula_e`: along the line `x + s v`, component `i ≥ 1` of `Φ(·, e)` has derivative
    `Lin x v i`: the derivative of `x_i^p`, minus the private part
    `∑_j π_j (T_j(v,i) T_j(x,0) − T_j(x,i) T_j(v,0)) / T_j(x,0)²`, minus `e` times the transfer part
    `∑_{1≤l<i} [p x_l^{p−1} v_l ∑_j w_j T_j(x,i)/T_j(x,l) + x_l^p ∑_j w_j (T_j(v,i) T_j(x,l) − T_j(x,i) T_j(v,l)) / T_j(x,l)²]`.
(2) `inj_of_kernel`: if the linear system `v_0 = 0`, `Lin x v t = 0` (`1 ≤ t ≤ N`) has only the
    solution `v = 0`, then the price-Jacobian at `(x, e)` is injective.
(3) `unique_of_kernel`: Gap B on `[0, ē]` follows from that kernel statement at every positive zero.

So Gap B for a given horizon is now a statement about one finite linear system, with no calculus left.

Status: DRAFT (unpublished). -/

noncomputable section

open Finset CohortNondegenerate FrechetLink

namespace IssuanceDeriv

variable {N m : ℕ}

/-- The linearised cohort system at issuance `e`, component `i`. -/
def Lin (N m : ℕ) (B π w : ℕ → ℝ) (p e : ℝ) (x v : ℕ → ℝ) (i : ℕ) : ℝ :=
  p * x i ^ (p - 1) * v i -
    (∑ j ∈ range m, π j * ((T N (B j) v i * T N (B j) x 0 - T N (B j) x i * T N (B j) v 0)
        / T N (B j) x 0 ^ 2)
      + e * ∑ l ∈ Ico 1 i, (p * x l ^ (p - 1) * v l * ∑ j ∈ range m, w j * (T N (B j) x i / T N (B j) x l)
          + x l ^ p * ∑ j ∈ range m, w j * ((T N (B j) v i * T N (B j) x l - T N (B j) x i * T N (B j) v l)
              / T N (B j) x l ^ 2)))

theorem hlin' (a b : ℝ) : HasDerivAt (fun s : ℝ => a + s * b) b 0 := by
  simpa using ((hasDerivAt_id' (x := (0 : ℝ))).mul_const b).const_add a

/-- (1) The derivative along a line, component `i ≥ 1`, at any issuance level. -/
theorem deriv_formula_e {B π w : ℕ → ℝ} {p : ℝ} (hB : ∀ j < m, 0 < B j)
    {ρ : Fin (N + 1) → ℝ} (hρ : ∀ i, 0 < ρ i) (v : Fin (N + 1) → ℝ) (e : ℝ) (i : Fin (N + 1))
    (hi : (i : ℕ) ≠ 0) :
    HasDerivAt (fun s : ℝ => Φ N m B π w p (ρ + s • v, e) i)
      (Lin N m B π w p e (ext ρ) (ext v) i) 0 := by
  have hiN : (i : ℕ) ≤ N := Nat.lt_succ_iff.1 i.2
  have hρ' : ∀ k ≤ N, 0 < ext ρ k := fun k hk => by rw [ext_lt ρ (by omega)]; exact hρ _
  have hTp : ∀ j ∈ range m, ∀ l ≤ N, T N (B j) (ext ρ) l ≠ 0 := fun j hj l hl =>
    (T_pos' (hB j (mem_range.1 hj)) hρ hl).ne'
  have hfun : (fun s : ℝ => Φ N m B π w p (ρ + s • v, e) i) = fun s =>
      (ext ρ i + s * ext v i) ^ p - (∑ j ∈ range m, π j *
        ((T N (B j) (ext ρ) i + s * T N (B j) (ext v) i)
          / (T N (B j) (ext ρ) 0 + s * T N (B j) (ext v) 0))
        + e * ∑ l ∈ Ico 1 (i : ℕ), (ext ρ l + s * ext v l) ^ p *
          ∑ j ∈ range m, w j * ((T N (B j) (ext ρ) i + s * T N (B j) (ext v) i)
            / (T N (B j) (ext ρ) l + s * T N (B j) (ext v) l))) := by
    funext s
    simp only [Φ, hi, ite_false]
    have he : ext (ρ + s • v) = fun k => ext ρ k + s * ext v k := funext (ext_line ρ v s)
    rw [he]
    simp only [T_line]
  rw [hfun]
  have hq : ∀ j ∈ range m, ∀ l ≤ N, HasDerivAt (fun s : ℝ =>
      (T N (B j) (ext ρ) i + s * T N (B j) (ext v) i) / (T N (B j) (ext ρ) l + s * T N (B j) (ext v) l))
      ((T N (B j) (ext v) i * T N (B j) (ext ρ) l - T N (B j) (ext ρ) i * T N (B j) (ext v) l)
        / T N (B j) (ext ρ) l ^ 2) 0 := fun j hj l hl => by
    have := (hlin' (T N (B j) (ext ρ) i) (T N (B j) (ext v) i)).fun_div
      (hlin' (T N (B j) (ext ρ) l) (T N (B j) (ext v) l)) (by simpa using hTp j hj l hl)
    simpa using this
  have hpw : ∀ l ≤ N, HasDerivAt (fun s : ℝ => (ext ρ l + s * ext v l) ^ p)
      (p * ext ρ l ^ (p - 1) * ext v l) 0 := fun l hl => by
    have := (hlin' (ext ρ l) (ext v l)).rpow_const (p := p) (Or.inl (by simpa using (hρ' l hl).ne'))
    simp only [zero_mul, add_zero] at this
    exact this.congr_deriv (by ring)
  have h2 := HasDerivAt.fun_sum (u := range m) fun j hj => (hq j hj 0 (Nat.zero_le N)).const_mul (π j)
  have h3 := (HasDerivAt.fun_sum (u := Ico 1 (i : ℕ)) fun l hl =>
    have hl' : l ≤ N := by have := (mem_Ico.1 hl).2; omega
    (hpw l hl').mul (HasDerivAt.fun_sum (u := range m) fun j hj => (hq j hj l hl').const_mul (w j))).const_mul e
  have h := (hpw i hiN).sub (h2.add h3)
  refine h.congr_deriv ?_
  unfold Lin
  simp only [zero_mul, add_zero]

/-- (2) A trivial kernel of the linearised system gives an injective price-Jacobian. -/
theorem inj_of_kernel {B π w : ℕ → ℝ} {p : ℝ} (hB : ∀ j < m, 0 < B j)
    {x : Fin (N + 1) → ℝ} (hx : ∀ i, 0 < x i) (e : ℝ)
    (hker : ∀ v : Fin (N + 1) → ℝ, v 0 = 0 →
      (∀ t, 1 ≤ t → t ≤ N → Lin N m B π w p e (ext x) (ext v) t = 0) → v = 0) :
    Function.Injective fun v => fderiv ℝ (Φ N m B π w p) (x, e) (v, 0) := by
  have hS := (cd_Φ (π := π) (w := w) (p := p) hB hx e).hasStrictFDerivAt one_ne_zero
  set Φ' := fderiv ℝ (Φ N m B π w p) (x, e) with hΦ'
  have hline : ∀ v, HasDerivAt (fun s : ℝ => Φ N m B π w p (x + s • v, e)) (Φ' (v, 0)) 0 := by
    intro v
    have hl : HasDerivAt (fun s : ℝ => ((x + s • v, e) : (Fin (N + 1) → ℝ) × ℝ)) ((v, 0)) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      exact h1.prodMk (hasDerivAt_const (0 : ℝ) e)
    exact hS.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have hzero : ∀ v, Φ' (v, 0) = 0 → v = 0 := by
    intro v hv
    have hcomp := fun i => (hasDerivAt_pi.1 (hline v)) i
    have hv0 : v 0 = 0 := by
      have h0' : HasDerivAt (fun s : ℝ => Φ N m B π w p (x + s • v, e) 0) (v 0) 0 := by
        have : (fun s : ℝ => Φ N m B π w p (x + s • v, e) 0) = fun s => (x 0 - 1) + s * v 0 := by
          funext s; simp [Φ]; ring
        rw [this]; exact hlin' _ _
      have := (hcomp 0).unique h0'
      rw [hv] at this; simpa using this.symm
    refine hker v hv0 fun t ht1 htN => ?_
    have h1 := hcomp ⟨t, by omega⟩
    have h2 := deriv_formula_e (π := π) (w := w) (p := p) hB hx v e ⟨t, by omega⟩ (by simp; omega)
    have := h1.unique h2
    rw [hv] at this
    simpa using this.symm
  intro a b hab
  have : Φ' (a - b, 0) = 0 := by
    have hsub : ((a - b, (0 : ℝ)) : (Fin (N + 1) → ℝ) × ℝ) = (a, 0) - (b, 0) := by simp
    rw [hsub, map_sub]; exact sub_eq_zero.2 hab
  exact sub_eq_zero.1 (hzero _ this)

/-- (3) **Gap B on `[0, ē]` from the kernel statement.** -/
theorem unique_of_kernel {B π : ℕ → ℝ} {n : ℕ → ℕ} {p : ℝ} (hp : 1 < p) (hN : 1 ≤ N)
    (hB : ∀ j < m, 0 < B j) (hπ : ∀ j < m, 0 ≤ π j) (hπp : 0 < ∑ j ∈ range m, π j)
    (hn : ∀ j < m, 0 < n j) {ē : ℝ} (hē : 0 ≤ ē)
    (hker : ∀ x : Fin (N + 1) → ℝ, ∀ e, (∀ i, 0 < x i) → 0 ≤ e → e ≤ ē →
      Φ N m B π (fun j => (n j : ℝ)) p (x, e) = 0 →
      ∀ v : Fin (N + 1) → ℝ, v 0 = 0 →
        (∀ t, 1 ≤ t → t ≤ N → Lin N m B π (fun j => (n j : ℝ)) p e (ext x) (ext v) t = 0) → v = 0) :
    ∀ e, 0 ≤ e → e ≤ ē → ∀ x y : Fin (N + 1) → ℝ, (∀ i, 0 < x i) → (∀ i, 0 < y i) →
      Φ N m B π (fun j => (n j : ℝ)) p (x, e) = 0 →
      Φ N m B π (fun j => (n j : ℝ)) p (y, e) = 0 → x = y :=
  IssuanceContinuation.unique_all_model hp hN hB hπ hπp hn hē fun x e hx he0 he1 hz =>
    inj_of_kernel hB hx e (hker x e hx he0 he1 hz)

/-! ## Concrete witness and NEGATIVE for `unique_of_kernel`

One class, patience `1`, weight `5 / 2`, one household, horizon `1`,
issuance interval `[0, 1]`. The witness has `p = 2`; the NEGATIVE has
`p = 1 / 2`. At horizon `1` the transfer sum in `Φ` (and in `Lin`) is
empty, so neither depends on `e`; this is what lets the kernel
hypothesis `hker` be discharged here from stage 570
(`FrechetLink.frechet_link`, which is at `e = 0`) together with
`deriv_formula_e`. It does not discharge `hker` in general: for
horizon at least `2`, where `e` enters `Φ`, `hker` stays the open
content of the reduction and the stage label stays PARTIAL. -/

/-- At horizon `1`, `Φ` does not depend on the issuance level. -/
theorem phi_one_e (x : Fin (1 + 1) → ℝ) (e p : ℝ) :
    Φ 1 1 (fun _ => 1) (fun _ => 5 / 2) (fun _ => ((1 : ℕ) : ℝ)) p (x, e) =
      Φ 1 1 (fun _ => 1) (fun _ => 5 / 2) (fun _ => ((1 : ℕ) : ℝ)) p (x, 0) := by
  funext i
  fin_cases i <;> simp [Φ]

/-- Non-vacuity witness. Every hypothesis of `unique_of_kernel` holds
for the concrete model, including `hker`, discharged from
`FrechetLink.frechet_link` at `e = 0` together with `phi_one_e` and
`deriv_formula_e`; the headline is then applied by name. -/
theorem unique_of_kernel_witness :
    ∀ e, 0 ≤ e → e ≤ 1 → ∀ x y : Fin (1 + 1) → ℝ, (∀ i, 0 < x i) →
      (∀ i, 0 < y i) →
      Φ 1 1 (fun _ => 1) (fun _ => 5 / 2) (fun _ => ((1 : ℕ) : ℝ)) 2 (x, e) = 0 →
      Φ 1 1 (fun _ => 1) (fun _ => 5 / 2) (fun _ => ((1 : ℕ) : ℝ)) 2 (y, e) = 0 →
      x = y := by
  have hker : ∀ x : Fin (1 + 1) → ℝ, ∀ e, (∀ i, 0 < x i) → 0 ≤ e → e ≤ 1 →
      Φ 1 1 (fun _ => 1) (fun _ => 5 / 2) (fun _ => ((1 : ℕ) : ℝ)) 2 (x, e) = 0 →
      ∀ v : Fin (1 + 1) → ℝ, v 0 = 0 →
        (∀ t, 1 ≤ t → t ≤ 1 →
          Lin 1 1 (fun _ => 1) (fun _ => 5 / 2) (fun _ => ((1 : ℕ) : ℝ)) 2 e
            (ext x) (ext v) t = 0) → v = 0 := by
    intro x e hx _ _ hz v hv hl
    have hz0 : Φ 1 1 (fun _ => 1) (fun _ => 5 / 2) (fun _ => ((1 : ℕ) : ℝ)) 2
        (x, 0) = 0 := by
      rw [← phi_one_e x e 2]; exact hz
    obtain ⟨Φ', hS, c, hc, hA⟩ := FrechetLink.frechet_link (N := 1) (m := 1)
      (B := fun _ => 1) (π := fun _ => 5 / 2) (w := fun _ => ((1 : ℕ) : ℝ))
      (p := 2) (ρ := x)
      (by norm_num) (fun j _ => one_pos) (fun i j hij hj => by omega)
      (fun j _ => by norm_num) hx hz0
    have hline : HasDerivAt
        (fun s : ℝ => Φ 1 1 (fun _ => 1) (fun _ => 5 / 2)
          (fun _ => ((1 : ℕ) : ℝ)) 2 (x + s • v, 0)) (Φ' (v, 0)) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      have hl' : HasDerivAt
          (fun s : ℝ => ((x + s • v, (0 : ℝ)) : (Fin (1 + 1) → ℝ) × ℝ))
          (v, 0) 0 :=
        h1.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
      exact hS.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl' (by simp)
    have hΦ'v : Φ' (v, 0) = 0 := by
      funext i
      fin_cases i
      · have hcomp := (hasDerivAt_pi.1 hline) 0
        have h0' : HasDerivAt
            (fun s : ℝ => Φ 1 1 (fun _ => 1) (fun _ => 5 / 2)
              (fun _ => ((1 : ℕ) : ℝ)) 2 (x + s • v, 0) 0) (v 0) 0 := by
          have heq : (fun s : ℝ => Φ 1 1 (fun _ => 1) (fun _ => 5 / 2)
                (fun _ => ((1 : ℕ) : ℝ)) 2 (x + s • v, 0) 0) =
              fun s => (x 0 - 1) + s * v 0 := by
            funext s; simp [Φ]; ring
          rw [heq]; exact hlin' _ _
        have huniq := hcomp.unique h0'
        rw [hv] at huniq
        simpa using huniq
      · have hcomp := (hasDerivAt_pi.1 hline) 1
        have h2 := deriv_formula_e (m := 1) (B := fun _ => 1) (π := fun _ => 5 / 2)
          (w := fun _ => ((1 : ℕ) : ℝ)) (p := 2)
          (fun j _ => one_pos) hx v 0 1 (by decide)
        have hLin : Lin 1 1 (fun _ => 1) (fun _ => 5 / 2)
            (fun _ => ((1 : ℕ) : ℝ)) 2 0 (ext x) (ext v)
            ((1 : Fin (1 + 1)) : ℕ) = 0 := by
          have h := hl 1 le_rfl le_rfl
          have h1val : ((1 : Fin (1 + 1)) : ℕ) = 1 := by decide
          rw [h1val]
          simp only [Lin, Finset.Ico_self, Finset.sum_empty, mul_zero,
            add_zero] at h ⊢
          exact h
        have huniq := hcomp.unique h2
        rw [hLin] at huniq
        simpa using huniq
    have hle := hA v
    rw [hΦ'v] at hle
    simp only [norm_zero] at hle
    have hnorm : ‖v‖ = 0 := by
      by_contra hn
      have hpos : 0 < c * ‖v‖ :=
        mul_pos hc (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn))
      linarith
    exact norm_eq_zero.1 hnorm
  exact unique_of_kernel (N := 1) (m := 1) (B := fun _ => 1)
    (π := fun _ => 5 / 2) (n := fun _ => 1) (p := 2) (ē := 1)
    (by norm_num) (by norm_num) (fun j _ => one_pos) (fun j _ => by norm_num)
    (by norm_num [Finset.sum_range_one]) (fun j _ => one_pos) (by norm_num)
    hker

/-- One zero in the NEGATIVE below: `x = ![1, 4]`. -/
theorem phi_NEGATIVE_four :
    Φ 1 1 (fun _ => 1) (fun _ => 5 / 2) (fun _ => ((1 : ℕ) : ℝ)) (1 / 2)
      (![1, 4], 0) = 0 := by
  have hsqrt : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
    rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  funext i
  fin_cases i
  · unfold Φ; norm_num
  · unfold Φ; simp only [FrechetLink.ext, CohortNondegenerate.T,
      Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
    norm_num [CohortNondegenerate.T, FrechetLink.ext,
      Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]

/-- A second zero in the NEGATIVE below: `x = ![1, 1 / 4]`. -/
theorem phi_NEGATIVE_quarter :
    Φ 1 1 (fun _ => 1) (fun _ => 5 / 2) (fun _ => ((1 : ℕ) : ℝ)) (1 / 2)
      (![1, 1 / 4], 0) = 0 := by
  have hsqrt : (1 / 4 : ℝ) ^ ((1 : ℝ) / 2) = 1 / 2 := by
    rw [← Real.sqrt_eq_rpow, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  funext i
  fin_cases i
  · unfold Φ; norm_num
  · unfold Φ; simp only [FrechetLink.ext, CohortNondegenerate.T,
      Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
    norm_num [CohortNondegenerate.T, FrechetLink.ext,
      Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]

/-- NEGATIVE. The same model with the named hypothesis `hp : 1 < p`
dropped and `p = 1 / 2`; the elementary hypotheses `hN`, `hB`, `hπ`,
`hπp`, `hn` and `hē` are retained (`hker` is not asserted for this
instance). At `e = 0` both `![1, 4]` and `![1, 1 / 4]` are positive
zeros, so uniqueness fails. -/
theorem unique_of_kernel_hp_drop_NEGATIVE :
    1 ≤ 1 ∧ (∀ j < 1, (0 : ℝ) < 1) ∧ (∀ j < 1, (0 : ℝ) ≤ 5 / 2) ∧
      0 < ∑ _j ∈ Finset.range 1, (5 / 2 : ℝ) ∧ (∀ j < 1, 0 < 1) ∧
      (0 : ℝ) ≤ 1 ∧ ¬ (1 : ℝ) < 1 / 2 ∧
      ¬ ∀ e, 0 ≤ e → e ≤ 1 → ∀ x y : Fin (1 + 1) → ℝ, (∀ i, 0 < x i) →
        (∀ i, 0 < y i) →
        Φ 1 1 (fun _ => 1) (fun _ => 5 / 2) (fun _ => ((1 : ℕ) : ℝ)) (1 / 2)
          (x, e) = 0 →
        Φ 1 1 (fun _ => 1) (fun _ => 5 / 2) (fun _ => ((1 : ℕ) : ℝ)) (1 / 2)
          (y, e) = 0 →
        x = y := by
  refine ⟨le_refl 1, fun j _ => one_pos, fun j _ => by norm_num,
    by norm_num [Finset.sum_range_one], fun j _ => by norm_num, zero_le_one,
    by norm_num, fun h => ?_⟩
  have heq := h 0 le_rfl zero_le_one ![1, 4] ![1, 1 / 4]
    (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num)
    phi_NEGATIVE_four phi_NEGATIVE_quarter
  have h1 := congrFun heq 1
  norm_num at h1

end IssuanceDeriv

end

#print axioms IssuanceDeriv.unique_of_kernel
#print axioms IssuanceDeriv.unique_of_kernel_witness
#print axioms IssuanceDeriv.unique_of_kernel_hp_drop_NEGATIVE
