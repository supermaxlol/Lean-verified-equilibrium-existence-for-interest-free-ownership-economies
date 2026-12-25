import ExpectedFloor

/-! Stage 804: the productive probability derived from production and evidence.

**Status: PROVED.**

798 assumes that each date is productive AND certified with probability at least `p`. Here `p` comes from two
primitives: the production process (date `t` is productive, event `Prod_t`, with probability at least `π`) and the
evidence test (certification event `Acc_t`), which passes a productive date with probability at least `1 − β`
(false-reject rate `β`) and passes an unproductive date with probability at most `α` (false-accept rate). A false
accept is costly: the fund pays `w ≥ 0` on it (a claim or fee paid against output that did not happen).

(i)   `exp_floor_net`: 798's expected floor with a cost on a second event: if every date keeps the share
      `c ∈ [0, 1)`, adds `d` on `G_t` (probability at least `p`) and loses at most `w` on `F_t` (probability at most
      `q`), then `E[B_t] ≥ min(E[B₀], (p d − q w) / (1 − c))`.
(ii)  `derived_rates`: the productive-and-certified event has probability at least `π (1 − β)`, the false-accept
      event at most `α (1 − π)`.
(iii) `derived_floor`: hence `E[B_t] ≥ min(E[B₀], (π (1 − β) d − α (1 − π) w) / (1 − c))`, with every rate a
      primitive of production or of the evidence test.
(iv)  `tradeoff`: the floor's numerator falls with both error rates. A stricter test that lowers `α` by `a` and
      raises `β` by `b` raises it exactly when `(1 − π) w a > π d b`.

Sharp: the rates are bounds per date, not a model of how the test is built; nothing here uses independence across
dates (expectation is linear). Not claimed: a path-by-path floor (false under joint failure, 796), or the optimal
test. -/
noncomputable section
open MeasureTheory

namespace DerivedReliability

/-- (i) The expected floor with a gain event and a loss event. -/
theorem exp_floor_net {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {B : ℕ → Ω → ℝ} {G F : ℕ → Set Ω} {c d w p q : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hd : 0 ≤ d)
    (hw : 0 ≤ w) (hint : ∀ t, Integrable (B t) μ) (hG : ∀ t, MeasurableSet (G t))
    (hF : ∀ t, MeasurableSet (F t))
    (hstep : ∀ t ω, c * B t ω + (G t).indicator (fun _ => d) ω - (F t).indicator (fun _ => w) ω ≤ B (t + 1) ω)
    (hp : ∀ t, p ≤ μ.real (G t)) (hq : ∀ t, μ.real (F t) ≤ q) (t : ℕ) :
    min (∫ ω, B 0 ω ∂μ) ((p * d - q * w) / (1 - c)) ≤ ∫ ω, B t ω ∂μ := by
  have hrec : ∀ n, c * ∫ ω, B n ω ∂μ + (p * d - q * w) ≤ ∫ ω, B (n + 1) ω ∂μ := by
    intro n
    have hi1 : Integrable (fun ω => c * B n ω) μ := (hint n).const_mul c
    have hi2 : Integrable (fun ω => (G n).indicator (fun _ => d) ω) μ := (integrable_const d).indicator (hG n)
    have hi3 : Integrable (fun ω => (F n).indicator (fun _ => w) ω) μ := (integrable_const w).indicator (hF n)
    have hi12 : Integrable (fun ω => c * B n ω + (G n).indicator (fun _ => d) ω) μ := hi1.add hi2
    have hm : ∫ ω, (c * B n ω + (G n).indicator (fun _ => d) ω - (F n).indicator (fun _ => w) ω) ∂μ
        ≤ ∫ ω, B (n + 1) ω ∂μ :=
      integral_mono (hi12.sub hi3) (hint (n + 1)) (fun ω => hstep n ω)
    rw [integral_sub hi12 hi3, integral_add hi1 hi2, integral_const_mul,
      integral_indicator_const d (hG n), integral_indicator_const w (hF n), smul_eq_mul, smul_eq_mul] at hm
    have h1 := mul_le_mul_of_nonneg_right (hp n) hd
    have h2 := mul_le_mul_of_nonneg_right (hq n) hw
    linarith
  set L := min (∫ ω, B 0 ω ∂μ) ((p * d - q * w) / (1 - c))
  have hL : (1 - c) * L ≤ p * d - q * w := by
    have := min_le_right (∫ ω, B 0 ω ∂μ) ((p * d - q * w) / (1 - c))
    calc (1 - c) * L ≤ (1 - c) * ((p * d - q * w) / (1 - c)) := mul_le_mul_of_nonneg_left this (by linarith)
      _ = p * d - q * w := by field_simp
  induction t with
  | zero => exact min_le_left _ _
  | succ n ih =>
      have h1 := hrec n
      have h2 := mul_le_mul_of_nonneg_left ih hc0
      linarith

/-- (ii) The rates in terms of production and evidence. -/
theorem derived_rates {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Pr A : Set Ω} {π α β : ℝ} (hPr : MeasurableSet Pr) (hβ1 : β ≤ 1) (hα : 0 ≤ α)
    (hπ : π ≤ μ.real Pr) (hpass : (1 - β) * μ.real Pr ≤ μ.real (Pr ∩ A))
    (hfalse : μ.real (Prᶜ ∩ A) ≤ α * μ.real Prᶜ) :
    π * (1 - β) ≤ μ.real (Pr ∩ A) ∧ μ.real (Prᶜ ∩ A) ≤ α * (1 - π) := by
  have hc : μ.real Prᶜ = 1 - μ.real Pr := by rw [measureReal_compl hPr, probReal_univ]
  constructor
  · have := mul_le_mul_of_nonneg_right hπ (by linarith : 0 ≤ 1 - β)
    linarith
  · rw [hc] at hfalse
    have := mul_le_mul_of_nonneg_left (by linarith : 1 - μ.real Pr ≤ 1 - π) hα
    linarith

/-- (iii) The expected floor in terms of primitives. -/
theorem derived_floor {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {B : ℕ → Ω → ℝ} {Pr A : ℕ → Set Ω} {c d w π α β : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hd : 0 ≤ d)
    (hw : 0 ≤ w) (hβ1 : β ≤ 1) (hα : 0 ≤ α) (hint : ∀ t, Integrable (B t) μ)
    (hPr : ∀ t, MeasurableSet (Pr t)) (hA : ∀ t, MeasurableSet (A t))
    (hstep : ∀ t ω, c * B t ω + (Pr t ∩ A t).indicator (fun _ => d) ω
      - ((Pr t)ᶜ ∩ A t).indicator (fun _ => w) ω ≤ B (t + 1) ω)
    (hπ : ∀ t, π ≤ μ.real (Pr t)) (hpass : ∀ t, (1 - β) * μ.real (Pr t) ≤ μ.real (Pr t ∩ A t))
    (hfalse : ∀ t, μ.real ((Pr t)ᶜ ∩ A t) ≤ α * μ.real (Pr t)ᶜ) (t : ℕ) :
    min (∫ ω, B 0 ω ∂μ) ((π * (1 - β) * d - α * (1 - π) * w) / (1 - c)) ≤ ∫ ω, B t ω ∂μ :=
  exp_floor_net μ hc0 hc1 hd hw hint (fun t => (hPr t).inter (hA t)) (fun t => (hPr t).compl.inter (hA t))
    hstep (fun t => (derived_rates μ (hPr t) hβ1 hα (hπ t) (hpass t) (hfalse t)).1)
    (fun t => (derived_rates μ (hPr t) hβ1 hα (hπ t) (hpass t) (hfalse t)).2) t

/-- The floor's numerator. -/
def num (π d w α β : ℝ) : ℝ := π * (1 - β) * d - α * (1 - π) * w

/-- (iv) The evidence trade-off. -/
theorem tradeoff (π d w α β a b : ℝ) :
    num π d w α β < num π d w (α - a) (β + b) ↔ π * d * b < (1 - π) * w * a := by
  unfold num
  constructor <;> intro h <;> nlinarith [h]

/-! ### Concrete witness and NEGATIVE (backfill) -/

/-- Witness: headline `derived_floor` (iii) applied by name on the one-point
probability space `Unit` with Dirac measure. The balance is constantly `8`;
each date keeps the share `c = 1 / 2`, production and certification are
certain (`Pr t = A t = univ`), the dividend is `d = 4`, the false-accept
cost is `w = 2`, and the primitive rates are `π = α = β = 1 / 2`, so the
expected floor at `t = 3` is `min 8 1 = 1`. -/
theorem witness_804 :
    min (∫ ω : Unit, (fun (_t : ℕ) (_ : Unit) => (8 : ℝ)) 0 ω
        ∂(Measure.dirac ()))
        (((1 / 2 : ℝ) * (1 - 1 / 2) * 4 - 1 / 2 * (1 - 1 / 2) * 2) / (1 - 1 / 2))
      ≤ ∫ ω : Unit, (fun (_t : ℕ) (_ : Unit) => (8 : ℝ)) 3 ω
          ∂(Measure.dirac ()) := by
  refine derived_floor (Ω := Unit)
    (B := fun (_t : ℕ) (_ : Unit) => (8 : ℝ))
    (Pr := fun _t : ℕ => Set.univ) (A := fun _t : ℕ => Set.univ)
    (c := 1 / 2) (d := 4) (w := 2) (π := 1 / 2) (α := 1 / 2) (β := 1 / 2)
    (Measure.dirac ()) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun _t : ℕ => integrable_const _)
    (fun _t : ℕ => MeasurableSet.univ) (fun _t : ℕ => MeasurableSet.univ)
    (fun (t : ℕ) (ω : Unit) => ?_) (fun _t : ℕ => ?_) (fun _t : ℕ => ?_)
    (fun _t : ℕ => ?_) 3
  · show (1 / 2 : ℝ) * 8
        + (Set.univ ∩ Set.univ).indicator (fun _ : Unit => (4 : ℝ)) ω
        - ((Set.univ : Set Unit)ᶜ ∩ Set.univ).indicator (fun _ : Unit => (2 : ℝ)) ω
      ≤ 8
    rw [Set.univ_inter, Set.indicator_of_mem (Set.mem_univ ω),
      Set.indicator_of_notMem (by simp : ω ∉ (Set.univ : Set Unit)ᶜ ∩ Set.univ)]
    norm_num
  · show (1 / 2 : ℝ) ≤ (Measure.dirac ()).real Set.univ
    rw [probReal_univ]
    norm_num
  · show (1 - (1 / 2 : ℝ)) * (Measure.dirac ()).real Set.univ
      ≤ (Measure.dirac ()).real (Set.univ ∩ Set.univ)
    rw [Set.univ_inter, probReal_univ]
    norm_num
  · show (Measure.dirac ()).real ((Set.univ : Set Unit)ᶜ ∩ Set.univ)
      ≤ (1 / 2 : ℝ) * (Measure.dirac ()).real (Set.univ : Set Unit)ᶜ
    simp

/-- NEGATIVE: same one-point probability space, rates and floor `min 8 1`,
and the same initial balance `8`, but the balance now decays as
`B t = 8 * (1 / 2) ^ t`, dropping `derived_floor`'s named hypothesis
`hstep` (the replenishment step). At `t = 4` the expected balance is
`1 / 2`, below the floor `1`. -/
theorem negative_804_drop_hstep :
    ¬ min (∫ ω : Unit, (fun (t : ℕ) (_ : Unit) => (8 : ℝ) * (1 / 2 : ℝ) ^ t) 0 ω
        ∂(Measure.dirac ()))
        (((1 / 2 : ℝ) * (1 - 1 / 2) * 4 - 1 / 2 * (1 - 1 / 2) * 2) / (1 - 1 / 2))
      ≤ ∫ ω : Unit, (fun (t : ℕ) (_ : Unit) => (8 : ℝ) * (1 / 2 : ℝ) ^ t) 4 ω
          ∂(Measure.dirac ()) := by
  have e0 : (∫ ω : Unit, (fun (t : ℕ) (_ : Unit) => (8 : ℝ) * (1 / 2 : ℝ) ^ t) 0 ω
      ∂(Measure.dirac ())) = 8 := by simp
  have e4 : (∫ ω : Unit, (fun (t : ℕ) (_ : Unit) => (8 : ℝ) * (1 / 2 : ℝ) ^ t) 4 ω
      ∂(Measure.dirac ())) = 1 / 2 := by
    show (∫ _ω : Unit, (8 : ℝ) * (1 / 2 : ℝ) ^ 4 ∂(Measure.dirac ())) = 1 / 2
    norm_num [integral_const]
  rw [e0, e4]
  norm_num

#print axioms DerivedReliability.witness_804
#print axioms DerivedReliability.negative_804_drop_hstep
#print axioms DerivedReliability.exp_floor_net
#print axioms DerivedReliability.derived_rates
#print axioms DerivedReliability.derived_floor
#print axioms DerivedReliability.tradeoff

end DerivedReliability
