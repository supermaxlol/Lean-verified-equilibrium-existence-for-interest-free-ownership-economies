import KnifeLattice
import Mathlib.Probability.Martingale.BorelCantelli
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.IdentDistrib

/-! Stage 609: exact return for every lattice knife edge, step (c) in Lean, without the strong Markov
property.

Stage 604 proves (a) a lattice path that keeps coming back to a bounded window visits some point `x*` infinitely
often, and (b) from any reachable point some finite word of moves leads back to `0`. Step (c), "each visit is
followed by the word infinitely often", was left on paper because it seemed to need the strong Markov property,
which Mathlib does not have. It does not: fixed times suffice.

(i)   `residue`: if `P n` holds infinitely often then, for some residue `r`, `P (k L + r)` holds for infinitely
      many `k` (pigeonhole on `n mod L`).
(ii)  `levy_io`: let `V t` be known at time `t` and let `E t` be known at time `t + L` and independent of the
      past at `t`, with `P(E t) = p > 0` for every `t`. Then almost surely, if `V` happens infinitely often, so does
      `V ∩ E`. Proof: along the times `k L + r` of (i), the events `V ∩ E` are adapted to the filtration at
      `(k + 1) L + r`, and the conditional probability of the next one given the present is `p · 1_V`. Lévy's
      conditional Borel–Cantelli lemma (Mathlib `ae_mem_limsup_atTop_iff`) then says `V ∩ E` happens infinitely
      often exactly where `∑ p · 1_V = ∞`, that is where `V` happens infinitely often.
(iii) `word_prob`: for i.i.d. integer moves, the event "the next `L` moves spell the word `w`" is independent of
      the past and has the same probability `∏ P(X = w_i)` at every time.
(iv)  `lattice_return`: i.i.d. integer moves, a positive and a negative move each with positive probability, and a
      path that almost surely visits some point infinitely often (stage 594 + 604 (a)). Then the walk returns to
      `0` infinitely often, almost surely.

With stage 604 this closes exact return for lattice knife edges in Lean, except for 594's window recurrence,
which enters as the hypothesis `hio`. Status: PARTIAL. Integrated and compiled in the library. -/
noncomputable section
open scoped BigOperators
open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace KnifeLevy

/-- (i) Pigeonhole on residues. -/
theorem residue {L : ℕ} (hL : 0 < L) {P : ℕ → Prop} (h : ∀ m, ∃ n, m ≤ n ∧ P n) :
    ∃ r, ∀ m, ∃ k, m ≤ k ∧ P (k * L + r) := by
  by_contra hno
  push Not at hno
  choose M hM using hno
  set B : ℕ := ∑ r ∈ range L, M r with hB
  obtain ⟨n, hn, hP⟩ := h (B * L)
  have hr : n % L < L := Nat.mod_lt _ hL
  have hMB : M (n % L) ≤ B := single_le_sum (f := M) (fun _ _ => Nat.zero_le _) (mem_range.2 hr)
  have hk : B ≤ n / L := (Nat.le_div_iff_mul_le hL).2 hn
  have hn' : n / L * L + n % L = n := by rw [mul_comm]; exact Nat.div_add_mod n L
  have := hM (n % L) (n / L) (hMB.trans hk)
  rw [hn'] at this
  exact this hP

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- (ii) Lévy's conditional Borel–Cantelli at fixed times: an independent event of fixed positive probability,
checked after each occurrence of an adapted event, happens infinitely often wherever that event does. -/
theorem levy_io (ℱ : Filtration ℕ m0) {L : ℕ} (hL : 0 < L) {V E : ℕ → Set Ω}
    {mE : ℕ → MeasurableSpace Ω} (hV : ∀ t, MeasurableSet[ℱ t] (V t))
    (hEL : ∀ t, MeasurableSet[ℱ (t + L)] (E t)) (hEm : ∀ t, MeasurableSet[mE t] (E t))
    (hmE : ∀ t, mE t ≤ m0) (hind : ∀ t, Indep (mE t) (ℱ t) μ) {p : ℝ} (hp0 : 0 < p)
    (hp : ∀ t, μ.real (E t) = p) :
    ∀ᵐ ω ∂μ, (∀ m, ∃ n, m ≤ n ∧ ω ∈ V n) → ∀ m, ∃ n, m ≤ n ∧ ω ∈ V n ∧ ω ∈ E n := by
  have key : ∀ r : ℕ, ∀ᵐ ω ∂μ, (∀ m, ∃ k, m ≤ k ∧ ω ∈ V (k * L + r)) →
      ∀ m, ∃ k, m ≤ k ∧ ω ∈ V (k * L + r) ∧ ω ∈ E (k * L + r) := by
    intro r
    let G : Filtration ℕ m0 :=
      { seq := fun k => ℱ ((k + 1) * L + r)
        mono' := fun a b hab => ℱ.mono (Nat.add_le_add_right (Nat.mul_le_mul_right L (by omega)) r)
        le' := fun k => ℱ.le _ }
    let s : ℕ → Set Ω := fun k => V (k * L + r) ∩ E (k * L + r)
    have hs : ∀ k, MeasurableSet[G k] (s k) := fun k => by
      have e : (k + 1) * L + r = k * L + r + L := by ring
      show MeasurableSet[ℱ ((k + 1) * L + r)] (V (k * L + r) ∩ E (k * L + r))
      rw [e]
      exact (ℱ.mono (by omega) _ (hV _)).inter (hEL _)
    have hlevy := ae_mem_limsup_atTop_iff (ℱ := G) μ hs
    -- the conditional probability of the next event is `p` on `V`, `0` off it
    have hce : ∀ k, μ[(s (k + 1)).indicator (1 : Ω → ℝ) | G k]
        =ᵐ[μ] (V ((k + 1) * L + r)).indicator (fun _ => p) := fun k => by
      show μ[(V ((k + 1) * L + r) ∩ E ((k + 1) * L + r)).indicator (1 : Ω → ℝ) | ℱ ((k + 1) * L + r)] =ᵐ[μ] _
      set t := (k + 1) * L + r
      rw [← Set.indicator_indicator]
      have hEmeas : MeasurableSet (E t) := hmE t _ (hEm t)
      have hEint : Integrable ((E t).indicator (1 : Ω → ℝ)) μ :=
        (integrable_const (1 : ℝ)).indicator hEmeas
      refine (condExp_indicator hEint (hV t)).trans ?_
      have hsm : StronglyMeasurable[mE t] ((E t).indicator (1 : Ω → ℝ)) :=
        stronglyMeasurable_const.indicator (hEm t)
      have hind' := condExp_indep_eq (hmE t) (ℱ.le t) hsm (hind t)
      filter_upwards [hind'] with ω hω
      by_cases hv : ω ∈ V t
      · simp only [Set.indicator, hv, ite_true]
        rw [hω, integral_indicator_one hEmeas, hp]
      · simp only [Set.indicator, hv, ite_false]
    have hall := ae_all_iff.2 hce
    filter_upwards [hlevy, hall] with ω hω hc
    intro hvis m
    have hsum : (fun n => ∑ k ∈ range n, (μ[(s (k + 1)).indicator (1 : Ω → ℝ) | G k]) ω)
        = fun n => ∑ k ∈ range n, (V ((k + 1) * L + r)).indicator (fun _ => p) ω := by
      funext n
      exact sum_congr rfl fun k _ => hc k
    have hV' : ω ∈ limsup (fun k => V ((k + 1) * L + r)) atTop := by
      rw [Filter.mem_limsup_iff_frequently_mem, frequently_atTop]
      intro a
      obtain ⟨k, hk, hv⟩ := hvis (a + 1)
      refine ⟨k - 1, by omega, ?_⟩
      have e : k - 1 + 1 = k := by omega
      rw [e]
      exact hv
    rw [Set.limsup_eq_tendsto_sum_indicator_atTop hp0] at hV'
    have hs' : ω ∈ limsup s atTop := hω.2 (by rw [hsum]; exact hV')
    rw [Filter.mem_limsup_iff_frequently_mem, frequently_atTop] at hs'
    obtain ⟨k, hk, hv, he⟩ := hs' m
    exact ⟨k, hk, hv, he⟩
  have hall := ae_all_iff.2 key
  filter_upwards [hall] with ω hω
  intro hvis m
  obtain ⟨r, hr⟩ := residue hL hvis
  obtain ⟨k, hk, hv, he⟩ := hω r hr m
  exact ⟨k * L + r, by nlinarith, hv, he⟩

/-! The i.i.d. integer walk. -/

variable {X : ℕ → Ω → ℤ}

/-- The past before time `n`: generated by the moves `X j`, `j < n`. -/
def past (X : ℕ → Ω → ℤ) (hXm : ∀ i, Measurable (X i)) : Filtration ℕ m0 where
  seq n := ⨆ j ∈ {j : ℕ | j < n}, MeasurableSpace.comap (X j) inferInstance
  mono' := fun _a _b hab => biSup_mono fun _j hj => lt_of_lt_of_le hj hab
  le' := fun _ => iSup₂_le fun j _ => (hXm j).comap_le

/-- The future from time `t`. -/
@[instance_reducible]
def future (X : ℕ → Ω → ℤ) (t : ℕ) : MeasurableSpace Ω :=
  ⨆ j ∈ {j : ℕ | t ≤ j}, MeasurableSpace.comap (X j) inferInstance

/-- The walk. -/
def S (X : ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) : ℤ := ∑ i ∈ range n, X i ω

/-- The next `L` moves from time `t` spell the word `w`. -/
def word (X : ℕ → Ω → ℤ) (L : ℕ) (w : ℕ → ℤ) (t : ℕ) : Set Ω :=
  ⋂ i ∈ range L, X (t + i) ⁻¹' {w i}

omit [IsProbabilityMeasure μ] in
theorem future_indep (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ) (t : ℕ) :
    Indep (future X t) (past (m0 := m0) X hXm t) μ := by
  have hI := (iIndepFun_iff_iIndep (fun _ => (inferInstance : MeasurableSpace ℤ)) X μ).1 hX
  exact indep_iSup_of_disjoint (fun j => (hXm j).comap_le) hI
    (Set.disjoint_left.2 fun j h1 h2 => absurd (show j < t from h2) (not_lt.2 (show t ≤ j from h1)))

theorem future_le (hXm : ∀ i, Measurable (X i)) (t : ℕ) : future X t ≤ m0 :=
  iSup₂_le fun j _ => (hXm j).comap_le

theorem word_future (L : ℕ) (w : ℕ → ℤ) (t : ℕ) : MeasurableSet[future X t] (word X L w t) := by
  refine Finset.measurableSet_biInter (range L) fun i _ => ?_
  exact (le_iSup₂ (f := fun j (_ : j ∈ {j : ℕ | t ≤ j}) => MeasurableSpace.comap (X j) inferInstance)
    (t + i) (Nat.le_add_right t i)) _ ⟨{w i}, measurableSet_singleton _, rfl⟩

theorem word_past (hXm : ∀ i, Measurable (X i)) (L : ℕ) (w : ℕ → ℤ) (t : ℕ) :
    MeasurableSet[past (m0 := m0) X hXm (t + L)] (word X L w t) := by
  refine Finset.measurableSet_biInter (range L) fun i hi => ?_
  have hlt : t + i < t + L := by have := mem_range.1 hi; omega
  exact (le_iSup₂ (f := fun j (_ : j ∈ {j : ℕ | j < t + L}) => MeasurableSpace.comap (X j) inferInstance)
    (t + i) hlt) _ ⟨{w i}, measurableSet_singleton _, rfl⟩

theorem S_past (hXm : ∀ i, Measurable (X i)) (t : ℕ) (x : ℤ) :
    MeasurableSet[past (m0 := m0) X hXm t] {ω | S X t ω = x} := by
  have hmi : ∀ i : Fin t, Measurable[past (m0 := m0) X hXm t] (X i) := fun i =>
    measurable_iff_comap_le.2
      (le_iSup₂ (f := fun j (_ : j ∈ {j : ℕ | j < t}) => MeasurableSpace.comap (X j) inferInstance) i i.2)
  have hvec : Measurable[past (m0 := m0) X hXm t] (fun ω (i : Fin t) => X i ω) := by
    let := past (m0 := m0) X hXm t
    exact measurable_pi_iff.2 hmi
  have hset : MeasurableSet {v : Fin t → ℤ | ∑ i, v i = x} := (Set.to_countable _).measurableSet
  have e : {ω | S X t ω = x} = (fun ω (i : Fin t) => X i ω) ⁻¹' {v : Fin t → ℤ | ∑ i, v i = x} := by
    ext ω
    simp only [S, Set.mem_ofPred_eq, Set.mem_preimage]
    rw [Fin.sum_univ_eq_sum_range (fun i => X i ω) t]
  rw [e]
  exact hvec hset

omit [IsProbabilityMeasure μ] in
/-- (iii) A word has the same probability at every time. -/
theorem word_prob (hX : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (L : ℕ) (w : ℕ → ℤ)
    (t : ℕ) : μ.real (word X L w t) = ∏ i ∈ range L, μ.real (X 0 ⁻¹' {w i}) := by
  have hIt := (iIndepFun_iff_iIndep (fun _ => (inferInstance : MeasurableSpace ℤ)) (fun i => X (t + i)) μ).1
    (hX.precomp (add_right_injective t))
  have hm : μ (word X L w t) = ∏ i ∈ range L, μ (X (t + i) ⁻¹' {w i}) :=
    hIt.meas_biInter fun i _ => ⟨{w i}, measurableSet_singleton _, rfl⟩
  rw [measureReal_def, hm, ENNReal.toReal_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [measureReal_def, (hid (t + i)).measure_mem_eq (measurableSet_singleton _)]

/-- Following the word from `x` lands at `x + ∑ w`. -/
theorem S_word {L : ℕ} {w : ℕ → ℤ} {t : ℕ} {ω : Ω} (hω : ω ∈ word X L w t) :
    S X (t + L) ω = S X t ω + ∑ i ∈ range L, w i := by
  unfold S
  rw [sum_range_add]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have := Set.mem_iInter₂.1 hω i hi
  simpa using this

/-- A list read off as a word. -/
theorem sum_getD (l : List ℤ) : ∑ i ∈ range l.length, l.getD i 0 = l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, sum_range_succ', List.sum_cons]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [ih, add_comm]

/-- (iv) Exact return for every lattice knife edge, almost surely. -/
theorem lattice_return (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {a b : ℤ} (ha : 0 < a) (hb : b < 0)
    (hpa : 0 < μ.real (X 0 ⁻¹' {a})) (hpb : 0 < μ.real (X 0 ⁻¹' {b}))
    (hio : ∀ᵐ ω ∂μ, ∃ x : ℤ, ∀ m, ∃ n, m ≤ n ∧ S X n ω = x)
    (hreach : ∀ x : ℤ, x ∈ AddSubmonoid.closure {v : ℤ | 0 < μ.real (X 0 ⁻¹' {v})}) :
    ∀ᵐ ω ∂μ, ∀ m, ∃ n, m ≤ n ∧ S X n ω = 0 := by
  set Vs : Set ℤ := {v : ℤ | 0 < μ.real (X 0 ⁻¹' {v})} with hVs
  -- for each nonzero point, a word back to `0`, every letter of positive probability
  have hword : ∀ x : ℤ, ∃ l : List ℤ, (∀ y ∈ l, y ∈ Vs) ∧ l.sum = -x := fun x =>
    AddSubmonoid.exists_list_of_mem_closure
      (KnifeLattice.neg_closure (V := Vs) hpa ha hpb hb (hreach x))
  choose l hlV hlsum using hword
  have hpos : ∀ x, 0 < ∏ i ∈ range (l x).length, μ.real (X 0 ⁻¹' {(l x).getD i 0}) := fun x =>
    prod_pos fun i hi => by
      have hi' := mem_range.1 hi
      rw [List.getD_eq_getElem _ _ hi']
      exact hlV x _ (List.getElem_mem hi')
  have hx : ∀ x : ℤ, ∀ᵐ ω ∂μ, (∀ m, ∃ n, m ≤ n ∧ S X n ω = x) → ∀ m, ∃ n, m ≤ n ∧ S X n ω = 0 := by
    intro x
    by_cases hx0 : x = 0
    · subst hx0
      exact Eventually.of_forall fun ω hv => hv
    set L := (l x).length
    set w : ℕ → ℤ := fun i => (l x).getD i 0
    have hwsum : ∑ i ∈ range L, w i = -x := (sum_getD (l x)).trans (hlsum x)
    have hL : 0 < L := by
      rcases Nat.eq_zero_or_pos L with h | h
      · exfalso; rw [h, range_zero, sum_empty] at hwsum; exact hx0 (by linarith)
      · exact h
    have hlev := levy_io (past X hXm) hL (V := fun t => {ω | S X t ω = x}) (E := word X L w)
      (mE := future X) (fun t => S_past hXm t x) (fun t => word_past hXm L w t) (fun t => word_future L w t)
      (fun t => future_le hXm t) (fun t => future_indep hXm hX t) (hpos x) (fun t => word_prob hX hid L w t)
    filter_upwards [hlev] with ω hω
    intro hvis m
    obtain ⟨n, hn, hv, he⟩ := hω hvis m
    refine ⟨n + L, by omega, ?_⟩
    rw [S_word he, hwsum]
    rw [hv]
    ring
  -- a union over the countably many points keeps this almost sure
  filter_upwards [hio, ae_all_iff.2 hx] with ω hω hall
  obtain ⟨x, hxv⟩ := hω
  exact hall x hxv

/-- Variant used by stage 627: only the visited point must be a sum of moves (no condition on all of `ℤ`). -/
theorem lattice_return' (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {a b : ℤ} (ha : 0 < a) (hb : b < 0)
    (hpa : 0 < μ.real (X 0 ⁻¹' {a})) (hpb : 0 < μ.real (X 0 ⁻¹' {b}))
    (hio : ∀ᵐ ω ∂μ, ∃ x : ℤ, x ∈ AddSubmonoid.closure {v : ℤ | 0 < μ.real (X 0 ⁻¹' {v})} ∧
      ∀ m, ∃ n, m ≤ n ∧ S X n ω = x) :
    ∀ᵐ ω ∂μ, ∀ m, ∃ n, m ≤ n ∧ S X n ω = 0 := by
  set Vs : Set ℤ := {v : ℤ | 0 < μ.real (X 0 ⁻¹' {v})} with hVs
  have hx : ∀ x : ℤ, ∀ᵐ ω ∂μ, x ∈ AddSubmonoid.closure Vs →
      (∀ m, ∃ n, m ≤ n ∧ S X n ω = x) → ∀ m, ∃ n, m ≤ n ∧ S X n ω = 0 := by
    intro x
    by_cases hxc : x ∈ AddSubmonoid.closure Vs
    swap
    · exact Eventually.of_forall fun ω h => absurd h hxc
    by_cases hx0 : x = 0
    · subst hx0
      exact Eventually.of_forall fun ω _ hv => hv
    obtain ⟨l, hlV, hlsum⟩ := AddSubmonoid.exists_list_of_mem_closure
      (KnifeLattice.neg_closure (V := Vs) hpa ha hpb hb hxc)
    set L := l.length
    set w : ℕ → ℤ := fun i => l.getD i 0
    have hpos : 0 < ∏ i ∈ range L, μ.real (X 0 ⁻¹' {w i}) :=
      prod_pos fun i hi => by
        have hi' := mem_range.1 hi
        show 0 < μ.real (X 0 ⁻¹' {l.getD i 0})
        rw [List.getD_eq_getElem _ _ hi']
        exact hlV _ (List.getElem_mem hi')
    have hwsum : ∑ i ∈ range L, w i = -x := (sum_getD l).trans hlsum
    have hL : 0 < L := by
      rcases Nat.eq_zero_or_pos L with h | h
      · exfalso; rw [h, range_zero, sum_empty] at hwsum; exact hx0 (by linarith)
      · exact h
    have hlev := levy_io (past X hXm) hL (V := fun t => {ω | S X t ω = x}) (E := word X L w)
      (mE := future X) (fun t => S_past hXm t x) (fun t => word_past hXm L w t) (fun t => word_future L w t)
      (fun t => future_le hXm t) (fun t => future_indep hXm hX t) hpos (fun t => word_prob hX hid L w t)
    filter_upwards [hlev] with ω hω
    intro _ hvis m
    obtain ⟨n, hn, hv, he⟩ := hω hvis m
    refine ⟨n + L, by omega, ?_⟩
    rw [S_word he, hwsum]
    rw [hv]
    ring
  filter_upwards [hio, ae_all_iff.2 hx] with ω hω hall
  obtain ⟨x, hxc, hxv⟩ := hω
  exact hall x hxc hxv

/-! ## Concrete witness and NEGATIVE

The fair-coin product model of stage 563 (`KnifeSpread.witnessμ` on
paths `ℕ → Fin 2`). The witness moves are `witnessX i x = ![-1, 1]
(x i)`: i.i.d. `±1` steps. The hypothesis `hio` is supplied by stage
594 (`KnifeReturn.ae_returns_witness`: `|S n| ≤ 1` at arbitrarily late
dates, almost surely) together with stage 604 (`KnifeLattice.
visited_io`), and `hreach` holds since both `1` and `-1` have
probability `1/2`. The NEGATIVE keeps the same measure and the same
one-period law but reads coordinate `0` at every date with a sign
pattern `+, +, -, +, -, …` (`corrX`), dropping the named hypothesis
`hX : iIndepFun X μ` of `lattice_return`. -/

/-- Witness moves: i.i.d. `±1` steps reading coordinate `i`. -/
def witnessX (i : ℕ) (x : ℕ → Fin 2) : ℤ := (![-1, 1] : Fin 2 → ℤ) (x i)

/-- NEGATIVE moves: every date reads coordinate `0`, with signs
`+, +, -, +, -, …`, so the walk alternates between `v` and `2v` where
`v = ![-1, 1] (x 0)`. -/
def corrX (i : ℕ) (x : ℕ → Fin 2) : ℤ :=
  (if i = 0 ∨ Odd i then (1 : ℤ) else -1) * (![-1, 1] : Fin 2 → ℤ) (x 0)

/-- Coordinate `0` is fair under the witness measure. -/
theorem witnessμ_eval_prob (s : Fin 2) :
    KnifeSpread.witnessμ.real ((fun x : ℕ → Fin 2 => x 0) ⁻¹' {s}) = 1 / 2 := by
  rw [MeasureTheory.measureReal_def,
    ← MeasureTheory.Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton s)]
  show (MeasureTheory.Measure.map (fun x : ℕ → Fin 2 => x 0)
    KnifeSpread.witnessμ {s}).toReal = 1 / 2
  unfold KnifeSpread.witnessμ
  rw [MeasureTheory.Measure.infinitePi_map_eval,
    MeasureTheory.Measure.uniformOfFinset_apply_singleton]
  simp [one_div]

theorem witnessX_prob_one :
    KnifeSpread.witnessμ.real (witnessX 0 ⁻¹' {1}) = 1 / 2 := by
  have hset : witnessX 0 ⁻¹' {(1 : ℤ)} = (fun x : ℕ → Fin 2 => x 0) ⁻¹' {1} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, witnessX]
    generalize x 0 = s
    fin_cases s <;> norm_num
  rw [hset]
  exact witnessμ_eval_prob 1

theorem witnessX_prob_neg_one :
    KnifeSpread.witnessμ.real (witnessX 0 ⁻¹' {-1}) = 1 / 2 := by
  have hset : witnessX 0 ⁻¹' {(-1 : ℤ)} = (fun x : ℕ → Fin 2 => x 0) ⁻¹' {0} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, witnessX]
    generalize x 0 = s
    fin_cases s <;> norm_num
  rw [hset]
  exact witnessμ_eval_prob 0

theorem corrX_prob_one :
    KnifeSpread.witnessμ.real (corrX 0 ⁻¹' {1}) = 1 / 2 := by
  have hset : corrX 0 ⁻¹' {(1 : ℤ)} = (fun x : ℕ → Fin 2 => x 0) ⁻¹' {1} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, corrX]
    generalize x 0 = s
    fin_cases s <;> norm_num
  rw [hset]
  exact witnessμ_eval_prob 1

theorem corrX_prob_neg_one :
    KnifeSpread.witnessμ.real (corrX 0 ⁻¹' {-1}) = 1 / 2 := by
  have hset : corrX 0 ⁻¹' {(-1 : ℤ)} = (fun x : ℕ → Fin 2 => x 0) ⁻¹' {0} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, corrX]
    generalize x 0 = s
    fin_cases s <;> norm_num
  rw [hset]
  exact witnessμ_eval_prob 0

/-- Non-vacuity witness. Every hypothesis of `lattice_return` holds
for the i.i.d. `±1` walk `witnessX` under `KnifeSpread.witnessμ`
(`hXm`, `hX`, `hid` from the product structure; `hpa`, `hpb` since
both moves have probability `1/2`; `hio` from stages 594 and 604;
`hreach` since `±1` generate `ℤ`), and `lattice_return` is applied by
name: the walk returns to `0` at arbitrarily late dates, almost
surely. -/
theorem lattice_return_witness :
    ∀ᵐ x ∂KnifeSpread.witnessμ, ∀ m, ∃ n, m ≤ n ∧ S witnessX n x = 0 := by
  have hXm : ∀ i, Measurable (witnessX i) :=
    fun i => (measurable_of_countable (![-1, 1] : Fin 2 → ℤ)).comp (measurable_pi_apply i)
  have hX : iIndepFun witnessX KnifeSpread.witnessμ := by
    unfold witnessX KnifeSpread.witnessμ
    exact ProbabilityTheory.iIndepFun_infinitePi
      (X := fun _ s => (![-1, 1] : Fin 2 → ℤ) s) (fun _ => measurable_of_countable _)
  have hid : ∀ i, IdentDistrib (witnessX i) (witnessX 0)
      KnifeSpread.witnessμ KnifeSpread.witnessμ :=
    fun i => (KnifeSpread.witnessω_ident i).comp (measurable_of_countable (![-1, 1] : Fin 2 → ℤ))
  have hpa : 0 < KnifeSpread.witnessμ.real (witnessX 0 ⁻¹' {1}) := by
    rw [witnessX_prob_one]; norm_num
  have hpb : 0 < KnifeSpread.witnessμ.real (witnessX 0 ⁻¹' {-1}) := by
    rw [witnessX_prob_neg_one]; norm_num
  have hpsum : ∀ (n : ℕ) (x : ℕ → Fin 2),
      KnifeWander.psum (![-1, 1] : Fin 2 → ℝ) KnifeSpread.witnessω n x
        = (S witnessX n x : ℝ) := by
    intro n x
    unfold KnifeWander.psum S witnessX KnifeSpread.witnessω
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    generalize x i = s
    fin_cases s <;> norm_num
  have hio : ∀ᵐ x ∂KnifeSpread.witnessμ,
      ∃ z : ℤ, ∀ m, ∃ n, m ≤ n ∧ S witnessX n x = z := by
    filter_upwards [KnifeReturn.ae_returns_witness] with x hx
    obtain ⟨z, hz⟩ := KnifeLattice.visited_io (S := fun n => (S witnessX n x : ℝ))
      (h := 1) (c := 1) one_pos (fun n => ⟨S witnessX n x, by simp⟩)
      (fun m => by
        obtain ⟨n, hn, hle⟩ := hx.2.2 m
        exact ⟨n, hn, by rwa [hpsum] at hle⟩)
    refine ⟨z, fun m => ?_⟩
    obtain ⟨n, hn, he⟩ := hz m
    refine ⟨n, hn, ?_⟩
    have he' : (S witnessX n x : ℝ) = (z : ℝ) := by simpa using he
    exact_mod_cast he'
  have hreach : ∀ z : ℤ, z ∈ AddSubmonoid.closure
      {v : ℤ | 0 < KnifeSpread.witnessμ.real (witnessX 0 ⁻¹' {v})} := by
    intro z
    have h1 : (1 : ℤ) ∈ {v : ℤ | 0 < KnifeSpread.witnessμ.real (witnessX 0 ⁻¹' {v})} := hpa
    have hm1 : (-1 : ℤ) ∈ {v : ℤ | 0 < KnifeSpread.witnessμ.real (witnessX 0 ⁻¹' {v})} := hpb
    by_cases hz : 0 ≤ z
    · have e : z = z.toNat • (1 : ℤ) := by
        rw [nsmul_eq_mul, mul_one, Int.toNat_of_nonneg hz]
      rw [e]
      exact nsmul_mem (AddSubmonoid.subset_closure h1) _
    · have e : z = (-z).toNat • (-1 : ℤ) := by
        rw [nsmul_eq_mul, Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ -z)]
        ring
      rw [e]
      exact nsmul_mem (AddSubmonoid.subset_closure hm1) _
  exact lattice_return (μ := KnifeSpread.witnessμ) (X := witnessX) hXm hX hid
    (a := 1) (b := -1) (by norm_num) (by norm_num) hpa hpb hio hreach

/-- NEGATIVE. The same measure `KnifeSpread.witnessμ` and the same
one-period `±1` law as the witness, with `hXm`, `hid`, `ha`, `hb`,
`hpa`, `hpb`, `hio` and `hreach` retained, but the moves `corrX` read
coordinate `0` at every date with signs `+, +, -, +, -, …`, dropping
the named hypothesis `hX : iIndepFun X μ` of `lattice_return`. The
walk alternates between `v` and `2v` (`v = ±1`), so it visits `v` at
every odd date (`hio` holds) but never returns to `0` after date `0`:
the conclusion fails. -/
theorem lattice_return_hX_drop_NEGATIVE :
    (∀ i, Measurable (corrX i)) ∧
      (∀ i, IdentDistrib (corrX i) (corrX 0)
        KnifeSpread.witnessμ KnifeSpread.witnessμ) ∧
      (0 : ℤ) < 1 ∧ (-1 : ℤ) < 0 ∧
      0 < KnifeSpread.witnessμ.real (corrX 0 ⁻¹' {1}) ∧
      0 < KnifeSpread.witnessμ.real (corrX 0 ⁻¹' {-1}) ∧
      (∀ᵐ x ∂KnifeSpread.witnessμ,
        ∃ z : ℤ, ∀ m, ∃ n, m ≤ n ∧ S corrX n x = z) ∧
      (∀ z : ℤ, z ∈ AddSubmonoid.closure
        {v : ℤ | 0 < KnifeSpread.witnessμ.real (corrX 0 ⁻¹' {v})}) ∧
      ¬ iIndepFun corrX KnifeSpread.witnessμ ∧
      ¬ ∀ᵐ x ∂KnifeSpread.witnessμ, ∀ m, ∃ n, m ≤ n ∧ S corrX n x = 0 := by
  have hXm : ∀ i, Measurable (corrX i) :=
    fun i => (measurable_of_countable
      (fun s : Fin 2 => (if i = 0 ∨ Odd i then (1 : ℤ) else -1)
        * (![-1, 1] : Fin 2 → ℤ) s)).comp (measurable_pi_apply 0)
  have hpa : 0 < KnifeSpread.witnessμ.real (corrX 0 ⁻¹' {1}) := by
    rw [corrX_prob_one]; norm_num
  have hpb : 0 < KnifeSpread.witnessμ.real (corrX 0 ⁻¹' {-1}) := by
    rw [corrX_prob_neg_one]; norm_num
  have hid : ∀ i, IdentDistrib (corrX i) (corrX 0)
      KnifeSpread.witnessμ KnifeSpread.witnessμ := by
    intro i
    by_cases hi : i = 0 ∨ Odd i
    · have e : corrX i = corrX 0 := funext fun x => by simp [corrX, hi]
      rw [e]
      exact IdentDistrib.refl (hXm 0).aemeasurable
    · refine ⟨(hXm i).aemeasurable, (hXm 0).aemeasurable, ?_⟩
      ext t ht
      rw [MeasureTheory.Measure.map_apply (hXm i) ht,
        MeasureTheory.Measure.map_apply (hXm 0) ht]
      have hpre_i : corrX i ⁻¹' t
          = (fun x : ℕ → Fin 2 => -(![-1, 1] : Fin 2 → ℤ) (x 0)) ⁻¹' t := by
        ext x
        simp [corrX, hi]
      have hpre_0 : corrX 0 ⁻¹' t
          = (fun x : ℕ → Fin 2 => (![-1, 1] : Fin 2 → ℤ) (x 0)) ⁻¹' t := by
        ext x
        simp [corrX]
      rw [hpre_i, hpre_0]
      have hprob : ∀ s : Fin 2,
          KnifeSpread.witnessμ ((fun x : ℕ → Fin 2 => x 0) ⁻¹' {s}) = 1 / 2 := by
        intro s
        rw [← MeasureTheory.Measure.map_apply (measurable_pi_apply 0)
          (measurableSet_singleton s)]
        show MeasureTheory.Measure.map (fun x : ℕ → Fin 2 => x 0)
          KnifeSpread.witnessμ {s} = 1 / 2
        unfold KnifeSpread.witnessμ
        rw [MeasureTheory.Measure.infinitePi_map_eval,
          MeasureTheory.Measure.uniformOfFinset_apply_singleton]
        simp [one_div]
      by_cases h1 : (1 : ℤ) ∈ t <;> by_cases hm : (-1 : ℤ) ∈ t
      · have e1 : (fun x : ℕ → Fin 2 => -(![-1, 1] : Fin 2 → ℤ) (x 0)) ⁻¹' t
            = Set.univ := by
          ext x
          simp only [Set.mem_preimage]
          generalize x 0 = s
          fin_cases s <;> simp_all
        have e2 : (fun x : ℕ → Fin 2 => (![-1, 1] : Fin 2 → ℤ) (x 0)) ⁻¹' t
            = Set.univ := by
          ext x
          simp only [Set.mem_preimage]
          generalize x 0 = s
          fin_cases s <;> simp_all
        rw [e1, e2]
      · have e1 : (fun x : ℕ → Fin 2 => -(![-1, 1] : Fin 2 → ℤ) (x 0)) ⁻¹' t
            = (fun x : ℕ → Fin 2 => x 0) ⁻¹' {0} := by
          ext x
          simp only [Set.mem_preimage]
          generalize x 0 = s
          fin_cases s <;> simp_all
        have e2 : (fun x : ℕ → Fin 2 => (![-1, 1] : Fin 2 → ℤ) (x 0)) ⁻¹' t
            = (fun x : ℕ → Fin 2 => x 0) ⁻¹' {1} := by
          ext x
          simp only [Set.mem_preimage]
          generalize x 0 = s
          fin_cases s <;> simp_all
        rw [e1, e2, hprob, hprob]
      · have e1 : (fun x : ℕ → Fin 2 => -(![-1, 1] : Fin 2 → ℤ) (x 0)) ⁻¹' t
            = (fun x : ℕ → Fin 2 => x 0) ⁻¹' {1} := by
          ext x
          simp only [Set.mem_preimage]
          generalize x 0 = s
          fin_cases s <;> simp_all
        have e2 : (fun x : ℕ → Fin 2 => (![-1, 1] : Fin 2 → ℤ) (x 0)) ⁻¹' t
            = (fun x : ℕ → Fin 2 => x 0) ⁻¹' {0} := by
          ext x
          simp only [Set.mem_preimage]
          generalize x 0 = s
          fin_cases s <;> simp_all
        rw [e1, e2, hprob, hprob]
      · have e1 : (fun x : ℕ → Fin 2 => -(![-1, 1] : Fin 2 → ℤ) (x 0)) ⁻¹' t
            = ∅ := by
          ext x
          simp only [Set.mem_preimage]
          generalize x 0 = s
          fin_cases s <;> simp_all
        have e2 : (fun x : ℕ → Fin 2 => (![-1, 1] : Fin 2 → ℤ) (x 0)) ⁻¹' t
            = ∅ := by
          ext x
          simp only [Set.mem_preimage]
          generalize x 0 = s
          fin_cases s <;> simp_all
        rw [e1, e2]
  have hS : ∀ (n : ℕ) (x : ℕ → Fin 2),
      S corrX n x = (![-1, 1] : Fin 2 → ℤ) (x 0)
        * ∑ i ∈ Finset.range n, (if i = 0 ∨ Odd i then (1 : ℤ) else -1) := by
    intro n x
    unfold S corrX
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hT : ∀ m : ℕ,
      (∑ i ∈ Finset.range (2 * m + 1), (if i = 0 ∨ Odd i then (1 : ℤ) else -1)) = 1 ∧
      (∑ i ∈ Finset.range (2 * m + 2), (if i = 0 ∨ Odd i then (1 : ℤ) else -1)) = 2 := by
    intro m
    induction m with
    | zero => norm_num [Finset.sum_range_succ]
    | succ m ih =>
      have hc1 : (if 2 * m + 1 = 0 ∨ Odd (2 * m + 1) then (1 : ℤ) else -1) = 1 := by
        simp only [show 2 * m + 1 = 0 ∨ Odd (2 * m + 1) from Or.inr ⟨m, by ring⟩, ite_true]
      have hc2 : (if 2 * m + 2 = 0 ∨ Odd (2 * m + 2) then (1 : ℤ) else -1) = -1 := by
        have hcond : ¬ (2 * m + 2 = 0 ∨ Odd (2 * m + 2)) := by
          rintro (h | ⟨k, hk⟩) <;> omega
        simp only [hcond, ite_false]
      have hc3 : (if 2 * m + 3 = 0 ∨ Odd (2 * m + 3) then (1 : ℤ) else -1) = 1 := by
        simp only [show 2 * m + 3 = 0 ∨ Odd (2 * m + 3) from Or.inr ⟨m + 1, by ring⟩,
          ite_true]
      constructor
      · rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by ring,
          Finset.sum_range_succ, Finset.sum_range_succ, ih.1, hc1, hc2]
        norm_num
      · rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 1 + 1 by ring,
          Finset.sum_range_succ, Finset.sum_range_succ, ih.2, hc2, hc3]
        norm_num
  have hio : ∀ᵐ x ∂KnifeSpread.witnessμ,
      ∃ z : ℤ, ∀ m, ∃ n, m ≤ n ∧ S corrX n x = z :=
    Filter.Eventually.of_forall fun x =>
      ⟨(![-1, 1] : Fin 2 → ℤ) (x 0), fun m =>
        ⟨2 * m + 1, by omega, by rw [hS, (hT m).1, mul_one]⟩⟩
  have hreach : ∀ z : ℤ, z ∈ AddSubmonoid.closure
      {v : ℤ | 0 < KnifeSpread.witnessμ.real (corrX 0 ⁻¹' {v})} := by
    intro z
    have h1 : (1 : ℤ) ∈ {v : ℤ | 0 < KnifeSpread.witnessμ.real (corrX 0 ⁻¹' {v})} := hpa
    have hm1 : (-1 : ℤ) ∈ {v : ℤ | 0 < KnifeSpread.witnessμ.real (corrX 0 ⁻¹' {v})} := hpb
    by_cases hz : 0 ≤ z
    · have e : z = z.toNat • (1 : ℤ) := by
        rw [nsmul_eq_mul, mul_one, Int.toNat_of_nonneg hz]
      rw [e]
      exact nsmul_mem (AddSubmonoid.subset_closure h1) _
    · have e : z = (-z).toNat • (-1 : ℤ) := by
        rw [nsmul_eq_mul, Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ -z)]
        ring
      rw [e]
      exact nsmul_mem (AddSubmonoid.subset_closure hm1) _
  refine ⟨hXm, hid, by norm_num, by norm_num, hpa, hpb, hio, hreach, ?_, ?_⟩
  · intro hX
    have hw := word_prob (μ := KnifeSpread.witnessμ) (X := corrX) hX hid 2
      (fun _ => 1) 0
    have hword : word corrX 2 (fun _ => (1 : ℤ)) 0
        = (fun x : ℕ → Fin 2 => x 0) ⁻¹' {1} := by
      ext x
      constructor
      · intro hx
        have h0 := Set.mem_iInter₂.1 hx 0 (by norm_num)
        simp only [Set.mem_preimage, Set.mem_singleton_iff, corrX] at h0
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        norm_num at h0
        generalize x 0 = s at h0 ⊢
        fin_cases s <;> simp_all
      · intro hx
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
        rw [word, Set.mem_iInter₂]
        intro i hi
        rw [Finset.mem_range] at hi
        interval_cases i <;> simp [corrX, hx]
    rw [hword, witnessμ_eval_prob] at hw
    norm_num [Finset.prod_range_succ, corrX_prob_one] at hw
  · intro hcon
    obtain ⟨x, hx⟩ := hcon.exists
    obtain ⟨n, hn, h0⟩ := hx 1
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [hk, show (j + 1) + (j + 1) = 2 * j + 2 by ring, hS, (hT j).2] at h0
      generalize x 0 = s at h0
      fin_cases s <;> norm_num at h0
    · rw [hk, hS, (hT k).1, mul_one] at h0
      generalize x 0 = s at h0
      fin_cases s <;> norm_num at h0

end KnifeLevy

end

#print axioms KnifeLevy.residue
#print axioms KnifeLevy.levy_io
#print axioms KnifeLevy.word_prob
#print axioms KnifeLevy.lattice_return
#print axioms KnifeLevy.lattice_return_witness
#print axioms KnifeLevy.lattice_return_hX_drop_NEGATIVE
