import KnifeWindow
import Mathlib.Probability.Independence.InfinitePi

/-! Stage 631: the visit-sum criterion for recurrence, any i.i.d. real moves (no boundedness, no moments).

If `∑ₙ P(|S_n| < ε) = ∞` then almost surely `|S_n| < 2ε` infinitely often.

Proof (fixed times only, no strong Markov property).
(i)   `shift_law`: the shifted move sequence `(X_{m+i})_i` has the same law as `(X_i)_i` (both are the product
      measure, Mathlib `iIndepFun.map_fun_eq_infinitePi_map`); it is measurable for the future σ-algebra of 617.
(ii)  Fix `k`. Let `A_m = {|S_m| < ε, |S_n| ≥ ε for all n ≥ m + k}`. Two such events with indices `k` apart cannot
      both hold, so every path lies in at most `k` of them: `∑ₘ P(A_m) ≤ k`.
(iii) `A_m ⊇ {|S_m| < ε} ∩ {|S_{m+j} − S_m| ≥ 2ε for all j ≥ k}`; the two events are independent (past/future at
      time `m`) and the second has probability `β_k = P(|S_j| ≥ 2ε for all j ≥ k)` by (i).
(iv)  So `β_k · ∑ₘ P(|S_m| < ε) ≤ k`, and the sum is infinite: `β_k = 0` for every `k`. The union over `k` is null,
      which is the claim.

Status: PARTIAL. Integrated and compiled in the library. -/
noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter Finset

namespace KnifeSum

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : ℕ → Ω → ℝ}

/-- The move sequence from time `m` on. -/
def shift (X : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) : ℕ → ℝ := fun i => X (m + i) ω

/-- The walk read off a move sequence. -/
def W (n : ℕ) (x : ℕ → ℝ) : ℝ := ∑ i ∈ range n, x i

theorem W_meas (n : ℕ) : Measurable (W n) :=
  Finset.measurable_sum _ fun i _ => measurable_pi_apply i

theorem S_eq (n : ℕ) (ω : Ω) : KnifeWindow.S id X n ω = W n (shift X 0 ω) := by
  simp [KnifeWindow.S, W, shift]

theorem S_sub (m j : ℕ) (ω : Ω) :
    KnifeWindow.S id X (m + j) ω - KnifeWindow.S id X m ω = W j (shift X m ω) := by
  simp only [KnifeWindow.S, W, shift, id, sum_range_add, add_sub_cancel_left]

theorem S_meas (hXm : ∀ i, Measurable (X i)) (n : ℕ) : Measurable (KnifeWindow.S id X n) := by
  unfold KnifeWindow.S
  exact Finset.measurable_sum _ fun i _ => measurable_id.comp (hXm i)

theorem shift_meas (hXm : ∀ i, Measurable (X i)) (m : ℕ) : Measurable (shift X m) :=
  measurable_pi_iff.2 fun i => hXm (m + i)

/-- (i) The shifted sequence is measurable for the future after `m`. -/
theorem shift_future (m : ℕ) : Measurable[KnifeWindow.future X m] (shift X m) := by
  let := KnifeWindow.future X m
  refine measurable_pi_iff.2 fun i => ?_
  exact (comap_measurable (X (m + i))).mono
    (le_iSup₂ (f := fun j (_ : j ∈ {j : ℕ | m ≤ j}) => MeasurableSpace.comap (X j) inferInstance)
      (m + i) (Nat.le_add_right m i)) le_rfl

omit [IsProbabilityMeasure μ] in
/-- (i) The shifted sequence has the law of the original one. -/
theorem shift_law (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (m : ℕ) :
    μ.map (shift X m) = Measure.infinitePi (fun _ : ℕ => μ.map (X 0)) := by
  have h : μ.map (fun ω i => X (m + i) ω) = Measure.infinitePi (fun i => μ.map (X (m + i))) :=
    (hX.precomp (add_right_injective m)).map_fun_eq_infinitePi_map (fun i => hXm (m + i))
  have e : (fun i => μ.map (X (m + i))) = fun _ : ℕ => μ.map (X 0) :=
    funext fun i => (hid (m + i)).map_eq
  unfold shift
  rw [h, e]

omit [IsProbabilityMeasure μ] in
theorem shift_prob (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (m : ℕ) {C : Set (ℕ → ℝ)} (hC : MeasurableSet C) :
    μ (shift X m ⁻¹' C) = μ (shift X 0 ⁻¹' C) := by
  rw [← Measure.map_apply (shift_meas hXm m) hC, ← Measure.map_apply (shift_meas hXm 0) hC,
    shift_law hXm hX hid m, shift_law hXm hX hid 0]

/-- The visit-sum criterion: an infinite expected number of visits to `(−ε, ε)` forces infinitely many
visits to `(−2ε, 2ε)`, almost surely. -/
theorem io_of_sum (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {ε : ℝ}
    (hsum : ∑' n, μ {ω | |KnifeWindow.S id X n ω| < ε} = ∞) :
    ∀ᵐ ω ∂μ, ∀ m, ∃ n, m ≤ n ∧ |KnifeWindow.S id X n ω| < 2 * ε := by
  have hSabs : ∀ n, Measurable fun ω => |KnifeWindow.S id X n ω| := fun n =>
    continuous_abs.measurable.comp (S_meas hXm n)
  have hWabs : ∀ n, Measurable fun x : ℕ → ℝ => |W n x| := fun n =>
    continuous_abs.measurable.comp (W_meas n)
  -- the escape set beyond time `k`
  let C : ℕ → Set (ℕ → ℝ) := fun k => {x | ∀ j, k ≤ j → 2 * ε ≤ |W j x|}
  have hC : ∀ k, MeasurableSet (C k) := fun k => by
    have e : C k = ⋂ j ∈ Set.Ici k, {x | 2 * ε ≤ |W j x|} := by ext x; simp [C]
    rw [e]
    exact MeasurableSet.biInter (Set.to_countable _) fun j _ => measurableSet_le measurable_const (hWabs j)
  have hE1 : ∀ m, MeasurableSet[KnifeWindow.past (m0 := m0) X hXm m] {ω | |KnifeWindow.S id X m ω| < ε} :=
    fun m => KnifeWindow.S_past measurable_id hXm m (measurableSet_lt continuous_abs.measurable measurable_const)
  have hβ : ∀ k, μ (shift X 0 ⁻¹' C k) = 0 := by
    intro k
    let A : ℕ → Set Ω := fun m =>
      {ω | |KnifeWindow.S id X m ω| < ε ∧ ∀ n, m + k ≤ n → ε ≤ |KnifeWindow.S id X n ω|}
    have hA : ∀ m, MeasurableSet (A m) := fun m => by
      have e : A m = {ω | |KnifeWindow.S id X m ω| < ε} ∩
          ⋂ n ∈ Set.Ici (m + k), {ω | ε ≤ |KnifeWindow.S id X n ω|} := by ext ω; simp [A]
      rw [e]
      exact (measurableSet_lt (hSabs m) measurable_const).inter
        (MeasurableSet.biInter (Set.to_countable _) fun n _ => measurableSet_le measurable_const (hSabs n))
    -- (ii) every path lies in at most `k` of the `A m`
    have hcount : ∀ ω N, ∑ m ∈ range N, (A m).indicator (1 : Ω → ℝ≥0∞) ω ≤ k := by
      intro ω N
      classical
      set F := (range N).filter (fun m => ω ∈ A m) with hF
      have hs : ∑ m ∈ range N, (A m).indicator (1 : Ω → ℝ≥0∞) ω = F.card := by
        rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
        refine sum_congr rfl fun m _ => ?_
        by_cases h : ω ∈ A m <;> simp [h]
      rw [hs]
      by_cases hne : F.Nonempty
      · have hm0 : ω ∈ A (F.min' hne) := (mem_filter.1 (F.min'_mem hne)).2
        have hsub : F ⊆ Ico (F.min' hne) (F.min' hne + k) := fun m hm => by
          rw [mem_Ico]
          refine ⟨F.min'_le m hm, ?_⟩
          by_contra hlt
          push Not at hlt
          exact absurd (mem_filter.1 hm).2.1 (not_lt.2 (hm0.2 m hlt))
        have hc := card_le_card hsub
        rw [Nat.card_Ico, Nat.add_sub_cancel_left] at hc
        exact_mod_cast hc
      · rw [not_nonempty_iff_eq_empty.1 hne]
        simp
    have hsumA : ∑' m, μ (A m) ≤ k := by
      have e : ∑' m, μ (A m) = ∫⁻ ω, ∑' m, (A m).indicator (1 : Ω → ℝ≥0∞) ω ∂μ := by
        rw [lintegral_tsum fun m => (measurable_one.indicator (hA m)).aemeasurable]
        congr 1
        funext m
        rw [lintegral_indicator_one (hA m)]
      rw [e]
      calc ∫⁻ ω, ∑' m, (A m).indicator (1 : Ω → ℝ≥0∞) ω ∂μ ≤ ∫⁻ _ω, (k : ℝ≥0∞) ∂μ :=
            lintegral_mono fun ω => ENNReal.tsum_le_of_sum_range_le (hcount ω)
        _ = k := by rw [lintegral_const, measure_univ, mul_one]
    -- (iii) each `A m` contains an independent product event
    have hsub : ∀ m, shift X m ⁻¹' C k ∩ {ω | |KnifeWindow.S id X m ω| < ε} ⊆ A m := by
      intro m ω hω
      obtain ⟨h2, h1⟩ := hω
      refine ⟨h1, fun n hn => ?_⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right m k) hn)
      have hj : 2 * ε ≤ |W j (shift X m ω)| := h2 j (by omega)
      rw [← S_sub] at hj
      have htri := abs_add_le (KnifeWindow.S id X (m + j) ω) (-KnifeWindow.S id X m ω)
      rw [abs_neg, ← sub_eq_add_neg] at htri
      have h1' : |KnifeWindow.S id X m ω| < ε := h1
      linarith
    have hlow : ∀ m, μ {ω | |KnifeWindow.S id X m ω| < ε} * μ (shift X 0 ⁻¹' C k) ≤ μ (A m) := by
      intro m
      have hi := (Indep_iff _ _ μ).1 (KnifeWindow.future_indep hXm hX m) _ _
        ((shift_future m) (hC k)) (hE1 m)
      rw [← shift_prob hXm hX hid m (hC k), mul_comm, ← hi]
      exact measure_mono (hsub m)
    -- (iv) the visit sum is infinite, so the escape probability is zero
    by_contra hne
    have h : (∑' m, μ {ω | |KnifeWindow.S id X m ω| < ε}) * μ (shift X 0 ⁻¹' C k) ≤ k :=
      calc (∑' m, μ {ω | |KnifeWindow.S id X m ω| < ε}) * μ (shift X 0 ⁻¹' C k)
          = ∑' m, μ {ω | |KnifeWindow.S id X m ω| < ε} * μ (shift X 0 ⁻¹' C k) :=
            ENNReal.tsum_mul_right.symm
        _ ≤ ∑' m, μ (A m) := ENNReal.tsum_le_tsum hlow
        _ ≤ k := hsumA
    rw [hsum, ENNReal.top_mul hne] at h
    exact ENNReal.natCast_ne_top k (top_le_iff.1 h)
  have hall : ∀ᵐ ω ∂μ, ∀ k, shift X 0 ω ∉ C k :=
    ae_all_iff.2 fun k => measure_eq_zero_iff_ae_notMem.1 (hβ k)
  filter_upwards [hall] with ω hω m
  have h := hω m
  simp only [C, Set.mem_ofPred_eq, not_forall, not_le, exists_prop] at h
  obtain ⟨n, hn, hlt⟩ := h
  exact ⟨n, hn, by rw [S_eq]; exact hlt⟩

/-! ## Concrete witness and NEGATIVE for `io_of_sum`

One-point space with the Dirac measure. Witness moves are constantly
`0`, so `S n = 0`, every visit probability is `1` and `hsum` holds at
`ε = 1`. The NEGATIVE keeps the same space and `ε = 1` but moves are
constantly `1`, dropping the named hypothesis `hsum`: then `S n = n`,
the visit sum is `1`, and `|S n| < 2` fails for every `n ≥ 2`. -/

/-- Non-vacuity witness. Every hypothesis of `io_of_sum` holds for
constant zero moves on the one-point space (`hXm`, `hX`, `hid` and
`hsum` at `ε = 1` are checked in the proof), and the headline is
applied by name: almost surely `|S n| < 2` infinitely often. -/
theorem io_of_sum_witness :
    ∀ᵐ ω ∂(Measure.dirac ()), ∀ m, ∃ n, m ≤ n ∧
      |KnifeWindow.S id (fun (_ : ℕ) (_ : Unit) => (0 : ℝ)) n ω| < 2 * 1 := by
  have hX : iIndepFun (fun (_ : ℕ) (_ : Unit) => (0 : ℝ)) (Measure.dirac ()) := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun _ => measurable_const)]
    simp
  have hsum : ∑' n, (Measure.dirac ())
      {ω | |KnifeWindow.S id (fun (_ : ℕ) (_ : Unit) => (0 : ℝ)) n ω| < 1} = ∞ := by
    have h : ∀ n, (Measure.dirac ())
        {ω | |KnifeWindow.S id (fun (_ : ℕ) (_ : Unit) => (0 : ℝ)) n ω| < 1} = 1 := by
      intro n
      have hset : {ω : Unit | |KnifeWindow.S id (fun (_ : ℕ) (_ : Unit) => (0 : ℝ)) n ω| < 1}
          = Set.univ := by
        ext ω
        simp [KnifeWindow.S]
      rw [hset]
      simp
    simp_rw [h]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  exact io_of_sum (Ω := Unit) (μ := Measure.dirac ())
    (X := fun (_ : ℕ) (_ : Unit) => (0 : ℝ)) (ε := 1)
    (fun _ => measurable_const) hX
    (fun _ => IdentDistrib.refl measurable_const.aemeasurable) hsum

/-- NEGATIVE. The same one-point space and `ε = 1`, but moves are
constantly `1`: `hXm`, `hX` and `hid` are retained, while the named
hypothesis `hsum` of `io_of_sum` is dropped, since `S n = n` makes the
visit sum equal to `1`, not `∞`. The conclusion fails: `|S n| < 2`
never holds for `n ≥ 2`. -/
theorem io_of_sum_hsum_drop_NEGATIVE :
    (∀ i, Measurable ((fun (_ : ℕ) (_ : Unit) => (1 : ℝ)) i)) ∧
      iIndepFun (fun (_ : ℕ) (_ : Unit) => (1 : ℝ)) (Measure.dirac ()) ∧
      (∀ i, IdentDistrib ((fun (_ : ℕ) (_ : Unit) => (1 : ℝ)) i)
        ((fun (_ : ℕ) (_ : Unit) => (1 : ℝ)) 0) (Measure.dirac ()) (Measure.dirac ())) ∧
      ¬ (∑' n, (Measure.dirac ())
          {ω | |KnifeWindow.S id (fun (_ : ℕ) (_ : Unit) => (1 : ℝ)) n ω| < 1} = ∞) ∧
      ¬ ∀ᵐ ω ∂(Measure.dirac ()), ∀ m, ∃ n, m ≤ n ∧
          |KnifeWindow.S id (fun (_ : ℕ) (_ : Unit) => (1 : ℝ)) n ω| < 2 * 1 := by
  have hX : iIndepFun (fun (_ : ℕ) (_ : Unit) => (1 : ℝ)) (Measure.dirac ()) := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun _ => measurable_const)]
    simp
  have hS : ∀ n (ω : Unit),
      KnifeWindow.S id (fun (_ : ℕ) (_ : Unit) => (1 : ℝ)) n ω = n := by
    intro n ω
    simp [KnifeWindow.S]
  refine ⟨fun _ => measurable_const, hX,
    fun _ => IdentDistrib.refl measurable_const.aemeasurable, ?_, ?_⟩
  · have h : ∀ n, (Measure.dirac ())
        {ω | |KnifeWindow.S id (fun (_ : ℕ) (_ : Unit) => (1 : ℝ)) n ω| < 1}
        = if n = 0 then 1 else 0 := by
      intro n
      cases n with
      | zero =>
        have hset : {ω : Unit | |KnifeWindow.S id (fun (_ : ℕ) (_ : Unit) => (1 : ℝ)) 0 ω| < 1}
            = Set.univ := by
          ext ω
          simp [KnifeWindow.S]
        rw [hset]
        simp
      | succ n =>
        have hset : {ω : Unit |
            |KnifeWindow.S id (fun (_ : ℕ) (_ : Unit) => (1 : ℝ)) (n + 1) ω| < 1} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
          rw [hS]
          have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          rw [abs_of_nonneg (by positivity)]
          push_cast
          linarith
        rw [hset]
        simp
    simp_rw [h]
    rw [tsum_eq_single 0 (fun b hb => by simp [hb])]
    simp
  · intro hcon
    obtain ⟨ω, hω⟩ := hcon.exists
    obtain ⟨n, hn, hlt⟩ := hω 2
    rw [hS] at hlt
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rw [abs_of_nonneg (Nat.cast_nonneg n)] at hlt
    linarith


end KnifeSum

end

#print axioms KnifeSum.shift_law
#print axioms KnifeSum.io_of_sum
#print axioms KnifeSum.io_of_sum_witness
#print axioms KnifeSum.io_of_sum_hsum_drop_NEGATIVE
