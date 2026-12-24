/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import GovernmentPolicyChoice1873
import CompetitionAndInteroperabilityPower2026
import EvidenceCorrection1838

/-!
# Who may correct, how votes become seats, and what it takes to enter

Three gaps that share no cause with others. Stage 1838 corrects one figure and leaves open
who may do so and what of the other entries. Stage 1873 takes the weights of its members as
given. Stage 2026 counts providers and has no costs of entry or of switching.

## Results

- `any_entry` (**PROVED**): replace the entries of a record by those of a second reading from
  the same origin. The gate then decides as it would on the second reading.
- `both_must_err` (**PROVED**): when two correctors have to agree, a wrong figure enters only if
  both give that same wrong figure.
- `seats_close` (**PROVED**): members' weights as whole seats in proportion to votes miss the
  exact proportion by less than one seat, and never exceed the seats there are.
- `districts_least` (**PROVED**): with `2 a + 1` districts of `2 b + 1` votes, whoever wins most
  districts has at least `(a + 1) (b + 1)` votes. That is little over a quarter, and
  `quarter_wins` shows that it can be enough.
- `holds_iff`, `enters_iff` (**PROVED**): a provider keeps customers for `T` dates at a price
  above a rival's exactly when the gap over those dates is within the cost of switching. A
  rival enters exactly when what it earns in that time covers the cost of entry.
- `open_market` (**PROVED**): with neither cost, no price above the rival's cost lasts.

## NEGATIVE

- `alone_NEGATIVE`: one corrector alone. A claim for 20 where the world has 12 is approved after
  one false correction.
- `count_NEGATIVE`: Stage 2026's test asks for two providers and one route between them. It
  passes while a price ten above cost lasts, because switching costs more.

## Limits

- Whether a second reading is true of the world, and whether two correctors are independent,
  are facts and are not decided here.
- Which way of turning votes into seats is fair is a judgement.
-/

namespace CorrectionsSeatsEntry

open Finset InstitutionalAccessControl

/-! ## Corrections -/

/-- The record `ev` with all that a gate reads taken from a second reading. The source and the
chain of custody of `ev` stay. -/
def mend (ev second : EvidenceRecord) : EvidenceRecord :=
  { ev with
    scope := second.scope, integrity := second.integrity, verification := second.verification
    observedAt := second.observedAt, statedQuantity := second.statedQuantity }

/-- **Any entry (PROVED).** -/
theorem any_entry (spec : GateSpec) (c : Claim) (ev second : EvidenceRecord)
    (fac : List Facility) (t : Time) (h : ev.provenance.origin = second.provenance.origin) :
    (evaluate spec c (mend ev second) fac t).outcome = (evaluate spec c second fac t).outcome ∧
      (evaluate spec c (mend ev second) fac t).evidenceUsed = [ev.source] := by
  refine ⟨?_, rfl⟩
  have e : admissibleBool (mend ev second) spec.rulebook t = admissibleBool second spec.rulebook t := by
    unfold admissibleBool Admissible mend
    simp only [h]
  simp only [evaluate, e]
  rfl

/-- What two correctors change a figure to: only a figure on which they agree. -/
def agreed (x y : ℕ) : Option ℕ := if x = y then some x else none

/-- **Both must err (PROVED).** -/
theorem both_must_err (x y w : ℕ) : agreed x y = some w ↔ x = w ∧ y = w := by
  unfold agreed
  split_ifs with h
  · simp [h]
  · simp only [false_iff]
    rintro ⟨rfl, rfl⟩
    exact h rfl

/-- **NEGATIVE: one corrector (PROVED).** The claim of 20 is false. Before the correction it is
denied. One false correction, and it is approved. -/
theorem alone_NEGATIVE : ¬ ClaimTrue canonicalWorld overstatedClaim ∧
    (evaluate recognitionGateSpec overstatedClaim canonicalEvidence [] 10).outcome
      = GateOutcome.denied ∧
    (evaluate recognitionGateSpec overstatedClaim (correctEvidence canonicalEvidence 20) []
      10).outcome = GateOutcome.approved :=
  ⟨valid_rejection_case.2.1, valid_rejection_case.1, by decide⟩

/-! ## Seats -/

section Seats

variable {ι : Type*} [Fintype ι]

/-- Whole seats in proportion to votes, out of `s`. -/
def seats (s : ℕ) (v : ι → ℕ) (i : ι) : ℕ := v i * s / ∑ j, v j

/-- **Close to the proportion (PROVED).** With `V` votes in all, `V` times the seats of `i` is at
most `v i * s`, and one more seat would be over it. All seats given are at most `s`. -/
theorem seats_close (s : ℕ) (v : ι → ℕ) (hv : 0 < ∑ j, v j) :
    (∀ i, seats s v i * ∑ j, v j ≤ v i * s ∧ v i * s < (seats s v i + 1) * ∑ j, v j) ∧
      ∑ i, seats s v i ≤ s := by
  have h1 : ∀ i, seats s v i * ∑ j, v j ≤ v i * s := fun i => Nat.div_mul_le_self _ _
  refine ⟨fun i => ⟨h1 i, ?_⟩, ?_⟩
  · have := Nat.lt_div_mul_add (a := v i * s) hv
    unfold seats; rw [add_mul, one_mul]; exact this
  · refine Nat.le_of_mul_le_mul_right ?_ hv
    calc (∑ i, seats s v i) * ∑ j, v j = ∑ i, seats s v i * ∑ j, v j := sum_mul ..
      _ ≤ ∑ i, v i * s := sum_le_sum fun i _ => h1 i
      _ = s * ∑ j, v j := by rw [← sum_mul, mul_comm]

end Seats

/-- **The least that wins (PROVED).** `w i` are the votes for one side in district `i`. It wins
a district with more than `b` of the `2 b + 1` votes. -/
theorem districts_least {a b : ℕ} (w : Fin (2 * a + 1) → ℕ)
    (h : a + 1 ≤ (univ.filter fun i => b + 1 ≤ w i).card) : (a + 1) * (b + 1) ≤ ∑ i, w i :=
  calc (a + 1) * (b + 1) ≤ (univ.filter fun i => b + 1 ≤ w i).card * (b + 1) :=
        Nat.mul_le_mul_right _ h
    _ ≤ ∑ i ∈ univ.filter (fun i => b + 1 ≤ w i), w i := by
        rw [← smul_eq_mul]
        exact card_nsmul_le_sum _ _ _ fun i hi => (mem_filter.1 hi).2
    _ ≤ ∑ i, w i := sum_le_sum_of_subset (filter_subset _ _)

/-- **A little over a quarter wins (PROVED).** Eleven districts of eleven votes. One side has 36 of
the 121 votes, six in each of six districts, and wins most districts. In seats by
proportion it would have three of eleven. -/
theorem quarter_wins : let w : Fin (2 * 5 + 1) → ℕ := fun i => if i.1 < 6 then 6 else 0
    5 + 1 ≤ (univ.filter fun i => 5 + 1 ≤ w i).card ∧ ∑ i, w i = (5 + 1) * (5 + 1) ∧
      seats 11 ![36, 85] 0 = 3 := by decide

/-! ## Entry -/

/-- A customer stays with a provider at price `p` when a rival sells at `q`, leaving costs `s`
and the customer looks `T` dates ahead. -/
def Stays (p q s : ℝ) (T : ℕ) : Prop := T * p ≤ T * q + s

/-- A rival with cost `k` and `n` customers at price `q` for `T` dates earns back `F`. -/
def Enters (q k n F : ℝ) (T : ℕ) : Prop := F ≤ T * ((q - k) * n)

/-- **How high a price holds (PROVED).** -/
theorem holds_iff {p q s : ℝ} {T : ℕ} (hT : 0 < T) : Stays p q s T ↔ p ≤ q + s / T := by
  have : (0 : ℝ) < T := by exact_mod_cast hT
  unfold Stays
  rw [← sub_le_iff_le_add' (a := p), le_div_iff₀ this]
  constructor <;> intro h <;> linarith

/-- **When a rival enters (PROVED).** To win the customers it sells at `p - s / T` or below. At
that price it earns back its cost of entry exactly when the price in force is high enough. -/
theorem enters_iff {p k s n F : ℝ} {T : ℕ} (hT : 0 < T) (hn : 0 < n) :
    Enters (p - s / T) k n F T ↔ k + s / T + F / (T * n) ≤ p := by
  have h : (0 : ℝ) < T := by exact_mod_cast hT
  unfold Enters
  rw [show (T : ℝ) * ((p - s / T - k) * n) = (p - s / T - k) * (T * n) by ring,
    ← div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- **An open market (PROVED).** Neither entry nor switching costs anything. Then a rival can
enter at every price from its cost on, and at any price above it customers leave. -/
theorem open_market {p k n : ℝ} {T : ℕ} (hT : 0 < T) (hn : 0 < n) :
    (Enters (p - 0 / T) k n 0 T ↔ k ≤ p) ∧ (k < p → ¬ Stays p k 0 T) := by
  refine ⟨by rw [enters_iff hT hn]; simp, fun h hs => ?_⟩
  rw [holds_iff hT] at hs
  simp only [zero_div, add_zero] at hs
  exact absurd hs (not_le.2 h)

/-- **NEGATIVE: counting providers (PROVED).** Stage 2026's two providers pass its test. Switching
costs 100 and customers look ten dates ahead. A price ten above the rival's holds. -/
theorem count_NEGATIVE : CountervailingPower.EffectiveCompetition CountervailingPower.canonicalProviders ∧
    Stays 30 20 100 10 ∧ ¬ Stays 31 20 100 10 := by
  refine ⟨by decide, by norm_num [Stays], by norm_num [Stays]⟩

end CorrectionsSeatsEntry

#print axioms CorrectionsSeatsEntry.any_entry
#print axioms CorrectionsSeatsEntry.both_must_err
#print axioms CorrectionsSeatsEntry.alone_NEGATIVE
#print axioms CorrectionsSeatsEntry.seats_close
#print axioms CorrectionsSeatsEntry.districts_least
#print axioms CorrectionsSeatsEntry.quarter_wins
#print axioms CorrectionsSeatsEntry.holds_iff
#print axioms CorrectionsSeatsEntry.enters_iff
#print axioms CorrectionsSeatsEntry.open_market
#print axioms CorrectionsSeatsEntry.count_NEGATIVE
