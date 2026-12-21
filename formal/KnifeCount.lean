import KnifeSum

/-! Stage 632: the counting lemma, any i.i.d. real moves.

`∑ₙ P(|S_n| < kε) ≤ 2k · ∑ₙ P(|S_n| < ε)` for every `k` and `ε > 0`.

Proof (fixed times only).
(i)  `cell`: for a cell `I = [a, a + ε)`, split each visit to `I` by the first time `j` the walk entered `I`.
     A later visit at time `n` then has `|S_n − S_j| < ε`; the first-entry event lies in the past at `j`, the
     increment `S_n − S_j` is a function of the shifted moves, independent with the law of `S_{n−j}` (631).
     Summing over `n`, then `j` (Tonelli in `ℝ≥0∞`): `∑ₙ P(S_n ∈ I) ≤ ∑ⱼ P(first entry at j) · ∑ₘ P(|S_m| < ε)`,
     and the first-entry events are disjoint, so their probabilities sum to at most `1`.
(ii) `count`: `(−kε, kε)` is covered by `2k` such cells.

Status: PARTIAL. Integrated and compiled in the library. -/
noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter Finset

namespace KnifeCount

open KnifeSum

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : ℕ → Ω → ℝ}

local notation "S" => KnifeWindow.S id X

/-- (i) Visits to one cell of width `ε` are dominated by visits to `(−ε, ε)`. -/
theorem cell (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {ε : ℝ} (a : ℝ) :
    ∑' n, μ {ω | S n ω ∈ Set.Ico a (a + ε)} ≤ ∑' m, μ {ω | |S m ω| < ε} := by
  classical
  set I := Set.Ico a (a + ε) with hIdef
  have hI : MeasurableSet I := measurableSet_Ico
  set A := ∑' m, μ {ω | |S m ω| < ε} with hAdef
  have hSpast : ∀ i j, i ≤ j → ∀ {B : Set ℝ}, MeasurableSet B →
      MeasurableSet[KnifeWindow.past (m0 := m0) X hXm j] {ω | S i ω ∈ B} := fun i j hij B hB =>
    (KnifeWindow.past (m0 := m0) X hXm).mono hij _ (KnifeWindow.S_past measurable_id hXm i hB)
  -- first entry into the cell at time `j`
  let Fst : ℕ → Set Ω := fun j => {ω | S j ω ∈ I} ∩ ⋂ i ∈ range j, {ω | S i ω ∈ Iᶜ}
  have hFpast : ∀ j, MeasurableSet[KnifeWindow.past (m0 := m0) X hXm j] (Fst j) := fun j =>
    (hSpast j j le_rfl hI).inter
      (Finset.measurableSet_biInter _ fun i hi => hSpast i j (le_of_lt (mem_range.1 hi)) hI.compl)
  have hFm : ∀ j, MeasurableSet (Fst j) := fun j =>
    (KnifeWindow.past (m0 := m0) X hXm).le j _ (hFpast j)
  have hFdisj : Pairwise (Function.onFun Disjoint Fst) := by
    intro i j hij
    refine Set.disjoint_left.2 fun ω hi hj => ?_
    simp only [Fst, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, mem_range, Set.mem_compl_iff]
      at hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact hj.2 i h hi.1
    · exact hi.2 j h hj.1
  have hFsum : ∑' j, μ (Fst j) ≤ 1 := by
    rw [← measure_iUnion hFdisj hFm]
    exact prob_le_one
  -- the joint events
  let B : ℕ → ℕ → Set Ω := fun j n => Fst j ∩ {ω | j ≤ n ∧ |S n ω - S j ω| < ε}
  have hcover : ∀ n, {ω | S n ω ∈ I} ⊆ ⋃ j, B j n := by
    intro n ω h
    have hex : ∃ j, S j ω ∈ I := ⟨n, h⟩
    have hj : S (Nat.find hex) ω ∈ I := Nat.find_spec hex
    have hjn : Nat.find hex ≤ n := Nat.find_min' hex h
    refine Set.mem_iUnion.2 ⟨Nat.find hex, ⟨hj, ?_⟩, hjn, ?_⟩
    · simp only [Set.mem_iInter, mem_range, Set.mem_ofPred_eq, Set.mem_compl_iff]
      exact fun i hi => Nat.find_min hex hi
    · have h1 : S n ω ∈ I := h
      obtain ⟨h1a, h1b⟩ : a ≤ S n ω ∧ S n ω < a + ε := by rw [← Set.mem_Ico, ← hIdef]; exact h1
      obtain ⟨hja, hjb⟩ : a ≤ S (Nat.find hex) ω ∧ S (Nat.find hex) ω < a + ε := by
        rw [← Set.mem_Ico, ← hIdef]; exact hj
      rw [abs_sub_lt_iff]
      constructor <;> linarith
  have hDm : ∀ m, MeasurableSet {x : ℕ → ℝ | |W m x| < ε} := fun m =>
    measurableSet_lt (continuous_abs.measurable.comp (W_meas m)) measurable_const
  -- each row sums to `P(first entry at j) · A`
  have hrow : ∀ j, ∑' n, μ (B j n) = μ (Fst j) * A := by
    intro j
    have hzero : ∀ n, n < j → B j n = ∅ := fun n hn => by
      ext ω
      simp only [B, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ hjn
      omega
    have hsupp : Function.support (fun n => μ (B j n)) ⊆ Set.range (j + ·) := by
      intro n hn
      by_contra hr
      have hnj : n < j := by
        by_contra hge
        exact hr ⟨n - j, by simp only; omega⟩
      exact hn (by simp only [hzero n hnj, measure_empty])
    rw [← (add_right_injective j).tsum_eq hsupp]
    have hterm : ∀ m, μ (B j (j + m)) = μ (Fst j) * μ {ω | |S m ω| < ε} := by
      intro m
      have e : B j (j + m) = shift X j ⁻¹' {x | |W m x| < ε} ∩ Fst j := by
        ext ω
        simp only [B, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
        rw [S_sub]
        constructor
        · rintro ⟨h1, -, h2⟩; exact ⟨h2, h1⟩
        · rintro ⟨h2, h1⟩; exact ⟨h1, Nat.le_add_right j m, h2⟩
      have hi := (Indep_iff _ _ μ).1 (KnifeWindow.future_indep hXm hX j) _ _
        ((shift_future j) (hDm m)) (hFpast j)
      have hlaw : μ (shift X j ⁻¹' {x | |W m x| < ε}) = μ {ω | |S m ω| < ε} := by
        rw [shift_prob hXm hX hid j (hDm m)]
        congr 1
        ext ω
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        rw [S_eq]
      rw [e, hi, hlaw, mul_comm]
    simp_rw [hterm]
    exact ENNReal.tsum_mul_left
  calc ∑' n, μ {ω | S n ω ∈ I} ≤ ∑' n, ∑' j, μ (B j n) :=
        ENNReal.tsum_le_tsum fun n => (measure_mono (hcover n)).trans (measure_iUnion_le _)
    _ = ∑' j, ∑' n, μ (B j n) := ENNReal.tsum_comm
    _ = ∑' j, μ (Fst j) * A := by simp_rw [hrow]
    _ = (∑' j, μ (Fst j)) * A := ENNReal.tsum_mul_right
    _ ≤ 1 * A := by gcongr
    _ = A := one_mul A

/-- (ii) The counting lemma. -/
theorem count (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    ∑' n, μ {ω | |S n ω| < k * ε} ≤ 2 * k * ∑' m, μ {ω | |S m ω| < ε} := by
  set z : ℕ → ℝ := fun i => -(k * ε) + i * ε with hz
  have hcov : ∀ n, {ω | |S n ω| < k * ε} ⊆
      ⋃ i ∈ range (2 * k), {ω | S n ω ∈ Set.Ico (z i) (z i + ε)} := by
    intro n ω h
    have h' : |S n ω| < k * ε := h
    obtain ⟨hlo, hhi⟩ := abs_lt.1 h'
    have hx0 : 0 ≤ (S n ω + k * ε) / ε := div_nonneg (by linarith) hε.le
    refine Set.mem_iUnion₂.2 ⟨⌊(S n ω + k * ε) / ε⌋₊, ?_, ?_⟩
    · rw [mem_range]
      refine (Nat.floor_lt hx0).2 ?_
      rw [div_lt_iff₀ hε]
      push_cast
      linarith
    · simp only [Set.mem_ofPred_eq, Set.mem_Ico, hz]
      constructor
      · have := (le_div_iff₀ hε).1 (Nat.floor_le hx0)
        linarith
      · have := (div_lt_iff₀ hε).1 (Nat.lt_floor_add_one ((S n ω + k * ε) / ε))
        linarith
  calc ∑' n, μ {ω | |S n ω| < k * ε}
      ≤ ∑' n, ∑ i ∈ range (2 * k), μ {ω | S n ω ∈ Set.Ico (z i) (z i + ε)} :=
        ENNReal.tsum_le_tsum fun n => (measure_mono (hcov n)).trans (measure_biUnion_finset_le _ _)
    _ = ∑ i ∈ range (2 * k), ∑' n, μ {ω | S n ω ∈ Set.Ico (z i) (z i + ε)} :=
        Summable.tsum_finsetSum fun _ _ => ENNReal.summable
    _ ≤ ∑ _i ∈ range (2 * k), ∑' m, μ {ω | |S m ω| < ε} :=
        sum_le_sum fun i _ => cell hXm hX hid (z i)
    _ = 2 * k * ∑' m, μ {ω | |S m ω| < ε} := by
        rw [sum_const, card_range, nsmul_eq_mul]
        push_cast
        ring

/-! ## Concrete witness and NEGATIVE for `count`

One-point space with the Dirac measure, `ε = 1`, `k = 2`. Witness
moves are constantly `0`. The NEGATIVE keeps the same space, `ε` and
`k`, with a single unit move at time `0` and zero moves afterwards, so
`S n = 1` for `n ≥ 1`: `hXm`, `hX` and `hε` are retained, while the
named hypothesis `hid` is dropped (move `1` is `0`, move `0` is `1`),
and the counting inequality fails (`∞ ≤ 4 · 1` is false). -/

/-- Non-vacuity witness. Every hypothesis of `count` holds for
constant zero moves on the one-point space at `ε = 1`, `k = 2`
(`hXm`, `hX`, `hid` and `hε` are checked in the proof), and the
headline is applied by name. -/
theorem count_witness :
    ∑' n, (Measure.dirac ())
        {ω | |KnifeWindow.S id (fun (_ : ℕ) (_ : Unit) => (0 : ℝ)) n ω| < ((2 : ℕ) : ℝ) * 1}
      ≤ 2 * ((2 : ℕ) : ℝ≥0∞) * ∑' m, (Measure.dirac ())
        {ω | |KnifeWindow.S id (fun (_ : ℕ) (_ : Unit) => (0 : ℝ)) m ω| < 1} := by
  have hX : iIndepFun (fun (_ : ℕ) (_ : Unit) => (0 : ℝ)) (Measure.dirac ()) := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun _ => measurable_const)]
    simp
  exact count (Ω := Unit) (μ := Measure.dirac ())
    (X := fun (_ : ℕ) (_ : Unit) => (0 : ℝ)) (ε := 1)
    (fun _ => measurable_const) hX
    (fun _ => IdentDistrib.refl measurable_const.aemeasurable) one_pos 2

/-- NEGATIVE. The same one-point space, `ε = 1` and `k = 2`, but the
first move is `1` and later moves are `0`, so `S 0 = 0` and
`S n = 1` for `n ≥ 1`: `hXm`, `hX` and `hε` are retained, while the
named hypothesis `hid` of `count` is dropped, since move `1` is
constantly `0` and move `0` is constantly `1`. The conclusion fails:
the left sum is `∞` and the right sum is `1`. -/
theorem count_hid_drop_NEGATIVE :
    (∀ i, Measurable ((fun (i : ℕ) (_ : Unit) => if i = 0 then (1 : ℝ) else 0) i)) ∧
      iIndepFun (fun (i : ℕ) (_ : Unit) => if i = 0 then (1 : ℝ) else 0)
        (Measure.dirac ()) ∧
      (0 : ℝ) < 1 ∧
      ¬ (∀ i, IdentDistrib
          ((fun (i : ℕ) (_ : Unit) => if i = 0 then (1 : ℝ) else 0) i)
          ((fun (i : ℕ) (_ : Unit) => if i = 0 then (1 : ℝ) else 0) 0)
          (Measure.dirac ()) (Measure.dirac ())) ∧
      ¬ (∑' n, (Measure.dirac ())
            {ω | |KnifeWindow.S id
              (fun (i : ℕ) (_ : Unit) => if i = 0 then (1 : ℝ) else 0) n ω|
              < ((2 : ℕ) : ℝ) * 1}
          ≤ 2 * ((2 : ℕ) : ℝ≥0∞) * ∑' m, (Measure.dirac ())
            {ω | |KnifeWindow.S id
              (fun (i : ℕ) (_ : Unit) => if i = 0 then (1 : ℝ) else 0) m ω| < 1}) := by
  have hX : iIndepFun (fun (i : ℕ) (_ : Unit) => if i = 0 then (1 : ℝ) else 0)
      (Measure.dirac ()) := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun _ => measurable_const)]
    simp
  have hS : ∀ n (ω : Unit), KnifeWindow.S id
      (fun (i : ℕ) (_ : Unit) => if i = 0 then (1 : ℝ) else 0) n ω
      = if n = 0 then 0 else 1 := by
    intro n ω
    cases n with
    | zero => simp [KnifeWindow.S]
    | succ n =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      simp only [KnifeWindow.S, id]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
  refine ⟨fun _ => measurable_const, hX, one_pos, ?_, ?_⟩
  · intro hid
    have hmap := (hid 1).map_eq
    have h1 : (Measure.dirac ()).map
        ((fun (i : ℕ) (_ : Unit) => if i = 0 then (1 : ℝ) else 0) 1)
        = Measure.dirac 0 := by simp
    have h0 : (Measure.dirac ()).map
        ((fun (i : ℕ) (_ : Unit) => if i = 0 then (1 : ℝ) else 0) 0)
        = Measure.dirac 1 := by simp
    rw [h1, h0] at hmap
    have hcontra := congrFun (congrArg DFunLike.coe hmap) {0}
    simp at hcontra
  · have hlhs : ∑' n, (Measure.dirac ())
        {ω | |KnifeWindow.S id
          (fun (i : ℕ) (_ : Unit) => if i = 0 then (1 : ℝ) else 0) n ω|
          < ((2 : ℕ) : ℝ) * 1} = ∞ := by
      have h : ∀ n, (Measure.dirac ())
          {ω | |KnifeWindow.S id
            (fun (i : ℕ) (_ : Unit) => if i = 0 then (1 : ℝ) else 0) n ω|
            < ((2 : ℕ) : ℝ) * 1} = 1 := by
        intro n
        have hset : {ω : Unit | |KnifeWindow.S id
            (fun (i : ℕ) (_ : Unit) => if i = 0 then (1 : ℝ) else 0) n ω|
            < ((2 : ℕ) : ℝ) * 1} = Set.univ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          rw [hS]
          split <;> norm_num
        rw [hset]
        simp
      simp_rw [h]
      exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
    have hrhs : ∑' m, (Measure.dirac ())
        {ω | |KnifeWindow.S id
          (fun (i : ℕ) (_ : Unit) => if i = 0 then (1 : ℝ) else 0) m ω| < 1} = 1 := by
      have h : ∀ m, (Measure.dirac ())
          {ω | |KnifeWindow.S id
            (fun (i : ℕ) (_ : Unit) => if i = 0 then (1 : ℝ) else 0) m ω| < 1}
          = if m = 0 then 1 else 0 := by
        intro m
        cases m with
        | zero =>
          have hset : {ω : Unit | |KnifeWindow.S id
              (fun (i : ℕ) (_ : Unit) => if i = 0 then (1 : ℝ) else 0) 0 ω| < 1}
              = Set.univ := by
            ext ω
            simp [hS]
          rw [hset]
          simp
        | succ m =>
          have hset : {ω : Unit | |KnifeWindow.S id
              (fun (i : ℕ) (_ : Unit) => if i = 0 then (1 : ℝ) else 0) (m + 1) ω| < 1}
              = ∅ := by
            ext ω
            simp [hS]
          rw [hset]
          simp
      simp_rw [h]
      rw [tsum_eq_single 0 (fun b hb => by simp [hb])]
      simp
    rw [hlhs, hrhs]
    simp only [mul_one]
    exact fun h => (ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top 2)) (top_le_iff.1 h)


end KnifeCount

end

#print axioms KnifeCount.cell
#print axioms KnifeCount.count
#print axioms KnifeCount.count_witness
#print axioms KnifeCount.count_hid_drop_NEGATIVE
