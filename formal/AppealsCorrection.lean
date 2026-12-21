/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import DisputeAudit
import DisputeFinality
import FormedDispute

/-!
# Disputes, appeals and correction (Stage 1056)

A first decision is wrong with probability `e₁`. Every wrong decision is appealed, and the appeal
corrects it except with probability `e₂`.

* `appeal_helps`: the final decision is wrong with probability `e₁ e₂`, never more than `e₁`.
* `rounds_error`: with `k` independent appeal rounds of error `e₂`, the final error is
  `e₁ e₂^k`, which goes to zero for `e₂ < 1` (`rounds_vanish`).

Built on earlier stages: Stage 413's `conservation` and `no_pay_while_disputed`
(`dispute_conservation_413`, `no_pay_disputed_413`). Stage 1068's `reversed_unpaid`
(`reversed_unpaid_1068`). Stage 793's `formed_dispute` (`funded_dispute_793`).

**Not claimed here.** That appeals are always brought. Appeal costs and delays.
-/

namespace AppealsCorrection

theorem appeal_helps {e₁ e₂ : ℝ} (h1 : 0 ≤ e₁) (h2 : e₂ ≤ 1) : e₁ * e₂ ≤ e₁ := by nlinarith

theorem rounds_error (e₁ e₂ : ℝ) (k : ℕ) :
    (fun x => x * e₂)^[k] e₁ = e₁ * e₂ ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, pow_succ, mul_assoc]

theorem rounds_vanish {e₂ : ℝ} (e₁ : ℝ) (h0 : 0 ≤ e₂) (h1 : e₂ < 1) :
    Filter.Tendsto (fun k : ℕ => e₁ * e₂ ^ k) Filter.atTop (nhds 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul e₁

/-- Stage 413: disputes keep pool accounting exact. -/
alias dispute_conservation_413 := DisputeAudit.conservation
/-- Stage 413: nothing is paid while disputed. -/
alias no_pay_disputed_413 := DisputeAudit.no_pay_while_disputed
/-- Stage 1068: a reversed event is never paid. -/
alias reversed_unpaid_1068 := DisputeFinality.reversed_unpaid
/-- Stage 793: a funded dispute process. -/
alias funded_dispute_793 := FormedDispute.formed_dispute

/-- Composition (fix-brief alias round, PARTIAL integration): `rounds_vanish`
composed with Stage 413's `conservation` (`dispute_conservation_413`), applied
in the proof, not merely cited. `no_pay_disputed_413`, `reversed_unpaid_1068`
and `funded_dispute_793` remain aliases not used in proofs; that appeals are
always brought, and appeal costs and delays, remain OPEN. -/
theorem rounds_conservation_composition {n : ℕ} {attests upholds : Fin n → Prop}
    (f0 : ℕ) (amt : Fin n → ℕ) {s : DisputeAudit.State n}
    (hr : DisputeAudit.Reachable attests upholds (DisputeAudit.initial f0 amt) s)
    {e₂ : ℝ} (e₁ : ℝ) (h0 : 0 ≤ e₂) (h1 : e₂ < 1) :
    (s.funds + ∑ i, DisputeAudit.paidAmt s i = f0) ∧
      Filter.Tendsto (fun k : ℕ => e₁ * e₂ ^ k) Filter.atTop (nhds 0) :=
  ⟨dispute_conservation_413 f0 amt hr, rounds_vanish e₁ h0 h1⟩

/-- Witness for `rounds_conservation_composition`: one claim of `3` from a pool
of `10` at the initial state; error rates `e₁ = e₂ = 1 / 2`. Hypotheses checked
and the composition applied. -/
theorem rounds_conservation_composition_witness :
    DisputeAudit.Reachable (fun _ : Fin 1 => True) (fun _ : Fin 1 => True)
        (DisputeAudit.initial 10 (fun _ => 3))
        (DisputeAudit.initial 10 (fun _ => 3)) ∧
      (0 : ℝ) ≤ 1 / 2 ∧ (1 : ℝ) / 2 < 1 ∧
      ((DisputeAudit.initial 10 (fun _ : Fin 1 => 3)).funds +
          ∑ i, DisputeAudit.paidAmt (DisputeAudit.initial 10 (fun _ : Fin 1 => 3)) i =
        10) ∧
      Filter.Tendsto (fun k : ℕ => (1 : ℝ) / 2 * (1 / 2) ^ k) Filter.atTop
        (nhds 0) := by
  have hr : DisputeAudit.Reachable (fun _ : Fin 1 => True) (fun _ : Fin 1 => True)
      (DisputeAudit.initial 10 (fun _ => 3))
      (DisputeAudit.initial 10 (fun _ => 3)) := DisputeAudit.Reachable.refl
  exact ⟨hr, by norm_num, by norm_num,
    rounds_conservation_composition 10 (fun _ => 3) hr (1 / 2) (by norm_num)
      (by norm_num)⟩

/-- NEGATIVE for `rounds_conservation_composition`: dropping its named
hypothesis `h1` (`e₂ < 1`), with `h0` and the witness's reachable state kept,
the composed conclusion fails for some error rates: at `e₁ = 1`, `e₂ = 2` the
error grows as `2 ^ k` and does not vanish. -/
theorem rounds_conservation_composition_NEGATIVE :
    ¬ ∀ (n : ℕ) (attests upholds : Fin n → Prop) (f0 : ℕ) (amt : Fin n → ℕ)
      (s : DisputeAudit.State n),
      DisputeAudit.Reachable attests upholds (DisputeAudit.initial f0 amt) s →
      ∀ e₁ e₂ : ℝ, 0 ≤ e₂ →
      (s.funds + ∑ i, DisputeAudit.paidAmt s i = f0) ∧
        Filter.Tendsto (fun k : ℕ => e₁ * e₂ ^ k) Filter.atTop (nhds 0) := by
  intro h
  have h2 := (h 1 (fun _ => True) (fun _ => True) 10 (fun _ => 3)
    (DisputeAudit.initial 10 (fun _ => 3)) DisputeAudit.Reachable.refl 1 2 (by norm_num)).2
  have hinf : Filter.Tendsto (fun k : ℕ => (1 : ℝ) * 2 ^ k) Filter.atTop Filter.atTop := by
    simpa using tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  exact not_tendsto_nhds_of_tendsto_atTop hinf 0 h2

end AppealsCorrection

#print axioms AppealsCorrection.appeal_helps
#print axioms AppealsCorrection.rounds_error
#print axioms AppealsCorrection.rounds_vanish
#print axioms AppealsCorrection.dispute_conservation_413
#print axioms AppealsCorrection.no_pay_disputed_413
#print axioms AppealsCorrection.reversed_unpaid_1068
#print axioms AppealsCorrection.funded_dispute_793
#print axioms AppealsCorrection.rounds_conservation_composition
#print axioms AppealsCorrection.rounds_conservation_composition_witness
#print axioms AppealsCorrection.rounds_conservation_composition_NEGATIVE
