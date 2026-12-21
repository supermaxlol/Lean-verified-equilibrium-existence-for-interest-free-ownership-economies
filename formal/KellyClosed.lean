import OverlapHeteroExistence

/-! Stage 722: the period equilibrium has a closed graph once prices and wealth are floored (B3, part 1).

651 `cont_of_unique` needs the equilibrium graph to be closed. 490/680's equilibrium (`SelEq`, `Kelly`) is stated with
strict inequalities (`0 < q j`, `0 < W s`) and a first-order condition guarded by `0 < u j`, none of which is closed.

(i)   `foc_iff`: given `u ≥ 0` and `resv ≤ q`, the guarded condition `0 < u j → resv j = q j` is equivalent to
      complementary slackness `u j (q j − resv j) = 0` (a closed condition).
(ii)  `resvE_eq`: where state wealth is at least `ε > 0`, the reservation price equals `resvE`, which divides by
      `max(W, ε)` and so is continuous everywhere.
(iii) `kelly_closed`: for payoffs, beliefs and savings continuous in a parameter `τ`, the set of
      `(τ, q, u)` with `u` a log-optimal (Kelly) portfolio, all prices `≥ ε` and all state wealth `≥ ε` is closed.
(iv)  `seleq_closed`: the same for the whole period equilibrium `SelEq` (every household Kelly, markets clear).

So on any parameter set where equilibrium prices and state wealth have uniform positive floors, the graph is closed
and 651 applies (given uniqueness and a compact range). Remaining (part 2, OPEN in Lean): deriving those uniform
floors for the 507 setups from primitives (516's interior bound, PROVED ON PAPER).
Status: PARTIAL. Integrated and compiled in the library.
Update 2026-12-02: closed by later stages: floors from primitives; continuity wiring (724, 729).
-/
noncomputable section
open scoped BigOperators
open Set

namespace KellyClosed
open OverlapUniqueness OverlapHeteroExistence

variable {Sx J : Type*} [Fintype Sx] [Fintype J]

omit [Fintype J] in
/-- (i) Guarded first-order condition ⇔ complementary slackness. -/
lemma foc_iff {u q r : J → ℝ} (hu : ∀ j, 0 ≤ u j) (_hle : ∀ j, r j ≤ q j) :
    (∀ j, 0 < u j → r j = q j) ↔ ∀ j, u j * (q j - r j) = 0 := by
  constructor
  · intro h j
    rcases (hu j).lt_or_eq with hp | h0
    · rw [h j hp]; ring
    · rw [← h0]; ring
  · intro h j hp
    rcases mul_eq_zero.1 (h j) with h1 | h1
    · exact absurd h1 hp.ne'
    · linarith

/-- Reservation price with wealth floored at `ε`. -/
def resvE (ε : ℝ) (π : Sx → ℝ) (R : Sx → J → ℝ) (S : ℝ) (u : J → ℝ) (j : J) : ℝ :=
  S * ∑ s, π s * R s j / max (W R u s) ε

/-- (ii) Above the floor the two reservation prices agree. -/
lemma resvE_eq {ε : ℝ} {π : Sx → ℝ} {R : Sx → J → ℝ} {S : ℝ} {u : J → ℝ} (hW : ∀ s, ε ≤ W R u s) (j : J) :
    resvE ε π R S u j = resv π R S u j := by
  unfold resvE resv
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [max_eq_left (hW s)]

variable {T : Type*} [TopologicalSpace T]

/-- (iii) The floored Kelly set is closed. -/
theorem kelly_closed {ε : ℝ} (hε : 0 < ε) {πf : T → Sx → ℝ} {Rf : T → Sx → J → ℝ} {Sf : T → ℝ}
    (hπ : Continuous πf) (hR : Continuous Rf) (hS : Continuous Sf) :
    IsClosed {p : T × (J → ℝ) × (J → ℝ) | Kelly (πf p.1) (Rf p.1) (Sf p.1) p.2.1 p.2.2 ∧
      (∀ j, ε ≤ p.2.1 j) ∧ ∀ s, ε ≤ W (Rf p.1) p.2.2 s} := by
  have hres : ∀ j, Continuous fun p : T × (J → ℝ) × (J → ℝ) =>
      resvE ε (πf p.1) (Rf p.1) (Sf p.1) p.2.2 j := by
    intro j
    unfold resvE W
    refine Continuous.mul (by fun_prop) (continuous_finsetSum _ fun s _ => ?_)
    refine Continuous.div (by fun_prop) (Continuous.max (by fun_prop) continuous_const) fun p => ?_
    exact (lt_of_lt_of_le hε (le_max_right _ _)).ne'
  have hq : ∀ j, Continuous fun p : T × (J → ℝ) × (J → ℝ) => p.2.1 j := fun j =>
    (continuous_apply j).comp (continuous_fst.comp continuous_snd)
  have hu : ∀ j, Continuous fun p : T × (J → ℝ) × (J → ℝ) => p.2.2 j := fun j =>
    (continuous_apply j).comp (continuous_snd.comp continuous_snd)
  have e : {p : T × (J → ℝ) × (J → ℝ) | Kelly (πf p.1) (Rf p.1) (Sf p.1) p.2.1 p.2.2 ∧
      (∀ j, ε ≤ p.2.1 j) ∧ ∀ s, ε ≤ W (Rf p.1) p.2.2 s} =
      {p | ∀ j, (0 : ℝ) ≤ p.2.2 j} ∩ {p | ∑ j, p.2.1 j * p.2.2 j = Sf p.1} ∩
      {p | ∀ s, ε ≤ W (Rf p.1) p.2.2 s} ∩
      {p | ∀ j, resvE ε (πf p.1) (Rf p.1) (Sf p.1) p.2.2 j ≤ p.2.1 j} ∩
      {p | ∀ j, p.2.2 j * (p.2.1 j - resvE ε (πf p.1) (Rf p.1) (Sf p.1) p.2.2 j) = 0} ∩
      {p | ∀ j, ε ≤ p.2.1 j} := by
    ext p
    simp only [mem_ofPred_eq, mem_inter_iff]
    constructor
    · rintro ⟨k, hqf, hW⟩
      have hr := resvE_eq (π := πf p.1) (S := Sf p.1) hW
      refine ⟨⟨⟨⟨⟨k.nonneg, k.budget⟩, hW⟩, fun j => by rw [hr]; exact k.foc_le j⟩, fun j => ?_⟩, hqf⟩
      rw [hr]; exact (foc_iff k.nonneg k.foc_le).1 k.foc_eq j
    · rintro ⟨⟨⟨⟨⟨hn, hb⟩, hW⟩, hle⟩, hcs⟩, hqf⟩
      have hr := resvE_eq (π := πf p.1) (S := Sf p.1) hW
      have hle' : ∀ j, resv (πf p.1) (Rf p.1) (Sf p.1) p.2.2 j ≤ p.2.1 j := fun j => by
        rw [← hr j]; exact hle j
      refine ⟨⟨hn, hb, fun s => lt_of_lt_of_le hε (hW s), hle', ?_⟩, hqf, hW⟩
      exact (foc_iff hn hle').2 fun j => by rw [← hr j]; exact hcs j
  rw [e]
  refine IsClosed.inter (IsClosed.inter (IsClosed.inter (IsClosed.inter (IsClosed.inter ?_ ?_) ?_) ?_) ?_) ?_
  · rw [ofPred_forall]; exact isClosed_iInter fun j => isClosed_le continuous_const (hu j)
  · exact isClosed_eq (continuous_finsetSum _ fun j _ => (hq j).mul (hu j)) (by fun_prop)
  · rw [ofPred_forall]
    refine isClosed_iInter fun s => isClosed_le continuous_const ?_
    unfold W
    exact continuous_finsetSum _ fun j _ => (by fun_prop : Continuous fun p : T × (J → ℝ) × (J → ℝ) =>
      Rf p.1 s j).mul (hu j)
  · rw [ofPred_forall]; exact isClosed_iInter fun j => isClosed_le (hres j) (hq j)
  · rw [ofPred_forall]
    exact isClosed_iInter fun j => isClosed_eq ((hu j).mul ((hq j).sub (hres j))) continuous_const
  · rw [ofPred_forall]; exact isClosed_iInter fun j => isClosed_le continuous_const (hq j)

/-- (iv) The floored period equilibrium set is closed. -/
theorem seleq_closed {Hh : Type*} [Fintype Hh] {ε : ℝ} (hε : 0 < ε) {θ K c : J → ℝ}
    {πf : T → Hh → Sx → ℝ} {Rf : T → Sx → J → ℝ} {Sf : T → Hh → ℝ}
    (hπ : Continuous πf) (hR : Continuous Rf) (hS : Continuous Sf) :
    IsClosed {p : T × (J → ℝ) × (Hh → J → ℝ) | SelEq θ K c (πf p.1) (Rf p.1) (Sf p.1) p.2.1 p.2.2 ∧
      (∀ j, ε ≤ p.2.1 j) ∧ ∀ h s, ε ≤ W (Rf p.1) (p.2.2 h) s} := by
  have hK : ∀ h, IsClosed {p : T × (J → ℝ) × (J → ℝ) | Kelly (πf p.1 h) (Rf p.1) (Sf p.1 h) p.2.1 p.2.2 ∧
      (∀ j, ε ≤ p.2.1 j) ∧ ∀ s, ε ≤ W (Rf p.1) p.2.2 s} := fun h =>
    kelly_closed (πf := fun τ => πf τ h) (Sf := fun τ => Sf τ h) hε (by fun_prop) hR (by fun_prop)
  have hm : ∀ h, Continuous fun p : T × (J → ℝ) × (Hh → J → ℝ) => (p.1, p.2.1, p.2.2 h) := fun h => by
    fun_prop
  have hq : ∀ j, Continuous fun p : T × (J → ℝ) × (Hh → J → ℝ) => p.2.1 j := fun j =>
    (continuous_apply j).comp (continuous_fst.comp continuous_snd)
  have e : {p : T × (J → ℝ) × (Hh → J → ℝ) | SelEq θ K c (πf p.1) (Rf p.1) (Sf p.1) p.2.1 p.2.2 ∧
      (∀ j, ε ≤ p.2.1 j) ∧ ∀ h s, ε ≤ W (Rf p.1) (p.2.2 h) s} =
      (⋂ h, (fun p : T × (J → ℝ) × (Hh → J → ℝ) => (p.1, p.2.1, p.2.2 h)) ⁻¹'
        {p : T × (J → ℝ) × (J → ℝ) | Kelly (πf p.1 h) (Rf p.1) (Sf p.1 h) p.2.1 p.2.2 ∧
          (∀ j, ε ≤ p.2.1 j) ∧ ∀ s, ε ≤ W (Rf p.1) p.2.2 s}) ∩
      {p | ∀ j, ∑ h, p.2.2 h j = supplyC (θ j) (K j) (c j) (p.2.1 j)} ∩ {p | ∀ j, ε ≤ p.2.1 j} := by
    ext p
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage]
    constructor
    · rintro ⟨eq, hqf, hW⟩
      exact ⟨⟨fun h => ⟨eq.kelly h, hqf, hW h⟩, eq.clears⟩, hqf⟩
    · rintro ⟨⟨hk, hcl⟩, hqf⟩
      exact ⟨⟨fun j => lt_of_lt_of_le hε (hqf j), fun h => (hk h).1, hcl⟩, hqf, fun h => (hk h).2.2⟩
  rw [e]
  refine IsClosed.inter (IsClosed.inter (isClosed_iInter fun h => (hK h).preimage (hm h)) ?_) ?_
  · rw [ofPred_forall]
    refine isClosed_iInter fun j => isClosed_eq (by fun_prop) ?_
    unfold supplyC
    exact (continuous_const.mul (((hq j).sub continuous_const).max continuous_const)).min continuous_const
  · rw [ofPred_forall]; exact isClosed_iInter fun j => isClosed_le continuous_const (hq j)

/-! ## Concrete witness and NEGATIVE for `kelly_closed`

One state and one project (`Fin 1`), parameter `τ : ℝ`, beliefs
`πf = 1`, payoff `Rf τ = τ` and savings `Sf = 1`. The witness
applies `kelly_closed` at the floor `ε = 1 / 2`. The NEGATIVE
keeps the same continuous data but drops the named hypothesis
`hε : 0 < ε`, taking `ε = 0`: the points
`(1 / (n + 1), q = 1, u = 1)` are Kelly (budget `1 * 1 = 1`,
state wealth `W = 1 / (n + 1) > 0`, reservation price
`(1 / (n + 1)) / (1 / (n + 1)) = 1 = q`) and meet the `ε = 0`
floors, but their limit `(0, q = 1, u = 1)` has `W = 0`, so it
is not Kelly and the `ε = 0` set is not closed. -/

/-- Non-vacuity witness: `kelly_closed` applied by name at
`T = ℝ`, `Sx = J = Fin 1`, `ε = 1 / 2`, `πf = 1`,
`Rf τ = τ`, `Sf = 1`. -/
theorem kelly_closed_witness :
    IsClosed {p : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) |
      Kelly ((fun (_ : ℝ) (_ : Fin 1) => (1 : ℝ)) p.1)
        ((fun (τ : ℝ) (_ _ : Fin 1) => τ) p.1)
        ((fun (_ : ℝ) => (1 : ℝ)) p.1) p.2.1 p.2.2 ∧
      (∀ j, (1 / 2 : ℝ) ≤ p.2.1 j) ∧
      ∀ s, (1 / 2 : ℝ) ≤ W ((fun (τ : ℝ) (_ _ : Fin 1) => τ) p.1) p.2.2 s} :=
  kelly_closed (Sx := Fin 1) (J := Fin 1) (T := ℝ) (ε := 1 / 2)
    (πf := fun (_ : ℝ) (_ : Fin 1) => (1 : ℝ))
    (Rf := fun (τ : ℝ) (_ _ : Fin 1) => τ)
    (Sf := fun (_ : ℝ) => (1 : ℝ)) (by norm_num) continuous_const
    (continuous_pi fun _ => continuous_pi fun _ => continuous_id)
    continuous_const

/-- NEGATIVE: the same continuous data with `ε = 0`. Continuity
of `πf`, `Rf` and `Sf` is retained, the named hypothesis
`hε : 0 < ε` is dropped, and the floored Kelly set is not
closed: `(1 / (n + 1), 1, 1)` lies in it for every `n` but the
limit `(0, 1, 1)` has state wealth `0`, failing Kelly's `wpos`
field. -/
theorem kelly_closed_without_pos_floor_NEGATIVE :
    Continuous (fun (_ : ℝ) (_ : Fin 1) => (1 : ℝ)) ∧
    Continuous (fun (τ : ℝ) (_ _ : Fin 1) => τ) ∧
    Continuous (fun (_ : ℝ) => (1 : ℝ)) ∧
    ¬ (0 : ℝ) < 0 ∧
    ¬ IsClosed {p : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) |
      Kelly ((fun (_ : ℝ) (_ : Fin 1) => (1 : ℝ)) p.1)
        ((fun (τ : ℝ) (_ _ : Fin 1) => τ) p.1)
        ((fun (_ : ℝ) => (1 : ℝ)) p.1) p.2.1 p.2.2 ∧
      (∀ j, (0 : ℝ) ≤ p.2.1 j) ∧
      ∀ s, (0 : ℝ) ≤ W ((fun (τ : ℝ) (_ _ : Fin 1) => τ) p.1) p.2.2 s} := by
  refine ⟨continuous_const,
    continuous_pi fun _ => continuous_pi fun _ => continuous_id,
    continuous_const, by norm_num, fun hclosed => ?_⟩
  have hmem : ∀ n : ℕ,
      ((1 : ℝ) / (n + 1), fun _ : Fin 1 => (1 : ℝ),
        fun _ : Fin 1 => (1 : ℝ)) ∈
        {p : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) |
          Kelly ((fun (_ : ℝ) (_ : Fin 1) => (1 : ℝ)) p.1)
            ((fun (τ : ℝ) (_ _ : Fin 1) => τ) p.1)
            ((fun (_ : ℝ) => (1 : ℝ)) p.1) p.2.1 p.2.2 ∧
          (∀ j, (0 : ℝ) ≤ p.2.1 j) ∧
          ∀ s, (0 : ℝ) ≤ W ((fun (τ : ℝ) (_ _ : Fin 1) => τ) p.1)
            p.2.2 s} := by
    intro n
    have hτ : (0 : ℝ) < 1 / (n + 1) := by positivity
    refine ⟨⟨fun _ => zero_le_one, by simp, fun _ => ?_,
      fun _ => ?_, fun _ _ => ?_⟩, fun _ => zero_le_one, fun _ => ?_⟩
    · unfold W
      simp only [Fin.sum_univ_one]
      positivity
    · unfold resv W
      simp only [Fin.sum_univ_one]
      simp
      exact le_of_eq (inv_mul_cancel₀ (one_div_pos.mp hτ).ne')
    · unfold resv W
      simp only [Fin.sum_univ_one]
      simp
      exact inv_mul_cancel₀ (one_div_pos.mp hτ).ne'
    · unfold W
      simp only [Fin.sum_univ_one]
      positivity
  have hlim : Filter.Tendsto
      (fun n : ℕ => ((1 : ℝ) / (n + 1), fun _ : Fin 1 => (1 : ℝ),
        fun _ : Fin 1 => (1 : ℝ))) Filter.atTop
      (nhds ((0 : ℝ), fun _ : Fin 1 => (1 : ℝ),
        fun _ : Fin 1 => (1 : ℝ))) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds tendsto_const_nhds)
  have hlimmem := hclosed.mem_of_tendsto hlim
    (Filter.Eventually.of_forall hmem)
  obtain ⟨hk, _hqf, _hWf⟩ := hlimmem
  have hw := hk.wpos 0
  simp [W] at hw

end KellyClosed

end

#print axioms KellyClosed.kelly_closed
#print axioms KellyClosed.seleq_closed
#print axioms KellyClosed.kelly_closed_witness
#print axioms KellyClosed.kelly_closed_without_pos_floor_NEGATIVE
