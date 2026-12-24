import Mathlib

/-! Stage 713: can a carried reserve replace storage under joint failure? (698/703's open item; A3.)

698: if every asset pays zero in some state, no household portfolio has finite expected log wealth, so no period
equilibrium exists; a storage asset paying in every state restores existence. Here, instead of storage, the household
receives a payout `y > 0` from the carried reserve in EVERY state (state-independent income).

(i)   `wealth_pos`: state wealth `Σ_j R_{sj} u_j + y` is positive for every nonnegative portfolio, even in a state
      where every project pays zero.
(ii)  `opt_exists`: so the household's log-portfolio problem on its budget set `{u ≥ 0, q · u = S}` HAS an optimum,
      whatever the payoffs: no covering condition is needed at the household level (compact budget set, continuous
      objective).

What does NOT follow (recorded, OPEN): the period EQUILIBRIUM of 490/680 is proved for wealth that comes only from
asset payoffs. With the income term `y` the household's first-order conditions change (Kelly with an endowment), and
490's existence and uniqueness arguments have to be redone; this is not done. So in the loops, storage (703
`storage_cov`) remains the proved way to allow joint failure; the reserve does the job at the household level only.
Status: PARTIAL. (i) and (ii) are PROVED in Lean at the household level (compiled in the library). The period
equilibrium with reserve income is not proved in this stage; see the updates below for what later stages prove.
Update 2026-12-02: partly closed by later stages: reserve replaces storage: period equilibrium (748/749), path (751), uniqueness for one issue (752) (748, 749, 751, 752). The rest stays OPEN.
Update 2026-12-02: equilibrium with reserve income is proved in 748/749. Storage is no longer the only proved route.
-/
noncomputable section
open scoped BigOperators
open Finset Set

namespace ReserveCover

variable {Sx J : Type*} [Fintype Sx] [Fintype J]

def wealth (R : Sx → J → ℝ) (u : J → ℝ) (y : ℝ) (s : Sx) : ℝ := ∑ j, R s j * u j + y

def obj (π : Sx → ℝ) (R : Sx → J → ℝ) (y : ℝ) (u : J → ℝ) : ℝ :=
  ∑ s, π s * Real.log (wealth R u y s)

def Bud (q : J → ℝ) (S : ℝ) : Set (J → ℝ) := {u | (∀ j, 0 ≤ u j) ∧ ∑ j, q j * u j = S}

omit [Fintype Sx] in
/-- (i) State wealth is positive in every state. -/
theorem wealth_pos {R : Sx → J → ℝ} (hR : ∀ s j, 0 ≤ R s j) {y : ℝ} (hy : 0 < y) {u : J → ℝ}
    (hu : ∀ j, 0 ≤ u j) (s : Sx) : 0 < wealth R u y s := by
  unfold wealth
  have : 0 ≤ ∑ j, R s j * u j := sum_nonneg fun j _ => mul_nonneg (hR s j) (hu j)
  linarith

lemma bud_compact {q : J → ℝ} (hq : ∀ j, 0 < q j) {S : ℝ} : IsCompact (Bud q S) := by
  refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun j => isCompact_Icc (a := 0) (b := S / q j))
    ?_ fun u hu j _ => ⟨hu.1 j, ?_⟩
  · show IsClosed ({u : J → ℝ | ∀ j, 0 ≤ u j} ∩ {u | ∑ j, q j * u j = S})
    refine IsClosed.inter ?_ (isClosed_eq (by fun_prop) continuous_const)
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
  · rw [le_div_iff₀ (hq j), mul_comm]
    rw [← hu.2]
    exact single_le_sum (f := fun k => q k * u k) (fun k _ => mul_nonneg (hq k).le (hu.1 k)) (mem_univ j)

lemma bud_nonempty [Nonempty J] {q : J → ℝ} (hq : ∀ j, 0 < q j) {S : ℝ} (hS : 0 ≤ S) :
    (Bud q S).Nonempty := by
  have hN : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  refine ⟨fun j => S / (Fintype.card J * q j), fun j => by have := hq j; positivity, ?_⟩
  have : ∀ j, q j * (S / (Fintype.card J * q j)) = S / Fintype.card J := fun j => by
    field_simp [(hq j).ne']
  simp only [this, sum_const, card_univ, nsmul_eq_mul]
  field_simp

/-- (ii) An optimal portfolio exists with reserve income, even under joint failure. -/
theorem opt_exists [Nonempty J] {π : Sx → ℝ} {R : Sx → J → ℝ} (hR : ∀ s j, 0 ≤ R s j) {y : ℝ} (hy : 0 < y)
    {q : J → ℝ} (hq : ∀ j, 0 < q j) {S : ℝ} (hS : 0 ≤ S) :
    ∃ u ∈ Bud q S, ∀ v ∈ Bud q S, obj π R y v ≤ obj π R y u := by
  have hcont : ContinuousOn (obj π R y) (Bud q S) := by
    unfold obj
    refine continuousOn_finsetSum _ fun s _ => ContinuousOn.mul continuousOn_const ?_
    refine ContinuousOn.log (Continuous.continuousOn (by unfold wealth; fun_prop)) fun u hu =>
      (wealth_pos hR hy hu.1 s).ne'
  obtain ⟨u, hu, hmax⟩ := (bud_compact hq).exists_isMaxOn (bud_nonempty hq hS) hcont
  exact ⟨u, hu, fun v hv => hmax hv⟩

/-! ## Concrete witness and NEGATIVE

One state, one project (`Fin 1` throughout) under joint failure:
payoffs `R = fun _ _ => 0`, reserve income `y = 1`, price
`q = fun _ => 1`, savings `S = 1`, state weights `π = fun _ => 1`,
portfolio `u = fun _ => 1`. The witness applies `opt_exists` by
name and evaluates `wealth` at the same model: wealth is `1`,
hence positive, even though the only project pays zero. The
NEGATIVE keeps the same payoffs and portfolio, retains `hR` and
`hu`, but takes `y = 0`, dropping the named hypothesis
`hy : 0 < y` of `wealth_pos`; wealth is then `0`, so the
positivity conclusion of (i) fails. It does not falsify
`opt_exists` itself in this model: at `y = 0` the objective is
identically `0` (Lean's `Real.log 0 = 0`), so an optimum still
exists there; `hy` is what makes state wealth, and with it the
log objective, genuinely positive rather than a junk value. -/

/-- Non-vacuity witness: `opt_exists` applied by name under
joint failure (`R = 0`) with reserve income `y = 1`, and
`wealth` at the unit portfolio equals `1`, hence is positive. -/
theorem opt_exists_witness :
    (∃ u ∈ Bud (fun _ : Fin 1 => (1 : ℝ)) 1,
      ∀ v ∈ Bud (fun _ : Fin 1 => (1 : ℝ)) 1,
        obj (fun _ : Fin 1 => (1 : ℝ)) (fun _ _ => (0 : ℝ)) 1 v ≤
          obj (fun _ : Fin 1 => (1 : ℝ)) (fun _ _ => (0 : ℝ)) 1 u) ∧
    wealth (fun _ _ => (0 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) 1 0 = 1 ∧
    0 < wealth (fun _ _ => (0 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) 1 0 := by
  refine ⟨opt_exists (Sx := Fin 1) (J := Fin 1) (π := fun _ : Fin 1 => (1 : ℝ))
      (R := fun _ _ => (0 : ℝ)) (y := 1) (q := fun _ : Fin 1 => (1 : ℝ)) (S := 1)
      (fun _ _ => le_rfl) one_pos (fun _ => one_pos) zero_le_one, ?_, ?_⟩
  · unfold wealth
    simp
  · exact wealth_pos (Sx := Fin 1) (J := Fin 1) (R := fun _ _ => (0 : ℝ)) (y := 1)
      (u := fun _ : Fin 1 => (1 : ℝ)) (fun _ _ => le_rfl) one_pos
      (fun _ => zero_le_one) 0

/-- NEGATIVE: the same zero payoffs and unit portfolio with
reserve income `y = 0`. `hR` and `hu` are retained, the named
hypothesis `hy : 0 < y` of `wealth_pos` is dropped, and state
wealth is `0`, so the positivity conclusion fails. -/
theorem wealth_pos_hy_drop_NEGATIVE :
    (∀ _s _j : Fin 1, (0 : ℝ) ≤ 0) ∧ (∀ _j : Fin 1, (0 : ℝ) ≤ 1) ∧
    ¬ (0 < (0 : ℝ)) ∧
    ¬ 0 < wealth (fun _ _ => (0 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) 0 0 := by
  refine ⟨fun _ _ => le_rfl, fun _ => zero_le_one, by norm_num, ?_⟩
  unfold wealth
  simp

end ReserveCover

end

#print axioms ReserveCover.opt_exists
#print axioms ReserveCover.opt_exists_witness
#print axioms ReserveCover.wealth_pos_hy_drop_NEGATIVE
