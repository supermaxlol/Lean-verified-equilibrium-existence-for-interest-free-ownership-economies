/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed

**Batch F hollow audit.** PARTIAL bundle. Institutional consistency and network equilibrium are proved separately and conjoined. Payments do not set demand or prices. That link is OPEN here.

-/
import EscTransition
import IntegratedNetwork

/-!
# A unified event-driven economy (Stage 1100)

**Status: PARTIAL.**

One setting with two layers. The institutional layer is the chain of Stages 1060-1069: a
history of events, an admission rule, a book of contracts and a dispute state. The productive
layer is the network economy of Stage 1079: input coefficients, an ownership margin, wages and
final demand.

**Results.**
* `payable`, `payable_mono`: what a book of contracts owes at a set of recognised events, and
  that it grows with the set.
* `institutional_consistent`: at any reachable dispute state, what is paid is at most what is
  final, which is at most what is recognised; every recognised event was admitted; no reversed
  event is recognised.
* `institutional_and_network_bundle`: the institutional layer is consistent and, at the same time, the
  productive layer has exactly one gross output for each demand and non-negative ownership
  prices.
* `paid_without_reach_NEGATIVE` (NEGATIVE): without reachability, a paid event need not be
  final. The paid total can exceed the final total.

**Built on.** Stages 1063, 1064, 1068 (`reach_inv`), 1069 (`total_mono`), 1079
(`network_equilibrium`).

**Not claimed here.** That the payments of the first layer set the demand or prices of the
second. Stages 1103 and 1105 make that link under explicit assumptions.
-/

namespace EventEconomy

open EscPrimitives DisputeFinality RightsObligations SelfReproduction

variable {P K : Type*} [DecidableEq K]

/-- What a book of contracts owes at the recognised set `R`. -/
def payable (cs : List (Contract P K)) (h : List (Event K)) (R : Finset ℕ) : ℕ :=
  total (book cs h R)

theorem total_append (a b : List (Obligation P)) : total (a ++ b) = total a + total b := by
  simp [total]

theorem payable_mono (cs : List (Contract P K)) (h : List (Event K))
    {R R' : Finset ℕ} (hR : R ⊆ R') : payable cs h R ≤ payable cs h R' := by
  induction cs with
  | nil => simp [payable, book, total]
  | cons c cs ih =>
    simp only [payable, book, List.flatMap_cons, total_append] at ih ⊢
    exact Nat.add_le_add (EscTransition.total_mono (c := c) (h := h) hR) ih

theorem institutional_consistent {adm upholds closed : ℕ → Prop} {s : St}
    (hs : Reach adm upholds closed s) (cs : List (Contract P K)) (h : List (Event K)) :
    payable cs h s.paid ≤ payable cs h s.fin ∧ payable cs h s.fin ≤ payable cs h s.recog ∧
      (∀ i ∈ s.recog, adm i) ∧ Disjoint s.rev s.recog := by
  obtain ⟨hfr, hpf, hd, ha⟩ := reach_inv hs
  exact ⟨payable_mono cs h hpf, payable_mono cs h hfr, ha, hd⟩

theorem institutional_and_network_bundle {adm upholds closed : ℕ → Prop} {s : St}
    (hs : Reach adm upholds closed s) (cs : List (Contract P K)) (h : List (Event K))
    {G : Type*} [Fintype G] [DecidableEq G] {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j)
    (hP : Productive A) {π : ℝ} (hπ : 0 ≤ π) (hPπ : Productive (fun j g => (1 + π) * A g j))
    {w : ℝ} (hw : 0 ≤ w) {l : G → ℝ} (hl : ∀ j, 0 ≤ l j) {c : G → ℝ} (hc : ∀ g, 0 ≤ c g) :
    (payable cs h s.paid ≤ payable cs h s.fin ∧ payable cs h s.fin ≤ payable cs h s.recog ∧
      (∀ i ∈ s.recog, adm i) ∧ Disjoint s.rev s.recog) ∧
    ((∃! x : G → ℝ, (∀ g, 0 ≤ x g) ∧ ∀ g, x g = mulVec A x g + c g) ∧
      ∃ p : G → ℝ, (∀ j, 0 ≤ p j) ∧ ∀ j, p j = (1 + π) * vecMul p A j + w * l j) :=
  ⟨institutional_consistent hs cs h,
    IntegratedNetwork.network_equilibrium hA hP hπ hPπ hw hl hc⟩

/-- NEGATIVE. Drop reachability in `institutional_consistent`.
The state pays event `0`. It does not recognise or finalise it.
The contract pays one unit on that event. So the paid total exceeds the final total. -/
theorem paid_without_reach_NEGATIVE :
    ¬ Reach (fun _ => True) (fun _ => True) (fun _ => True)
        (⟨∅, ∅, ∅, {0}⟩ : St) ∧
      ¬ (payable ([⟨(), (), (), 1⟩] : List (Contract Unit Unit))
            ([⟨0, 0, ()⟩] : List (Event Unit)) ({0} : Finset ℕ) ≤
          payable ([⟨(), (), (), 1⟩] : List (Contract Unit Unit))
            ([⟨0, 0, ()⟩] : List (Event Unit)) (∅ : Finset ℕ)) := by
  have hpay : payable ([⟨(), (), (), 1⟩] : List (Contract Unit Unit))
        ([⟨0, 0, ()⟩] : List (Event Unit)) ({0} : Finset ℕ) = 1 := by
    decide
  have hfin : payable ([⟨(), (), (), 1⟩] : List (Contract Unit Unit))
        ([⟨0, 0, ()⟩] : List (Event Unit)) (∅ : Finset ℕ) = 0 := by
    decide
  refine ⟨fun hs => ?_, by rw [hpay, hfin]; norm_num⟩
  have h := (institutional_consistent hs
    ([⟨(), (), (), 1⟩] : List (Contract Unit Unit))
    ([⟨0, 0, ()⟩] : List (Event Unit))).1
  change payable ([⟨(), (), (), 1⟩] : List (Contract Unit Unit))
      ([⟨0, 0, ()⟩] : List (Event Unit)) ({0} : Finset ℕ) ≤
    payable ([⟨(), (), (), 1⟩] : List (Contract Unit Unit))
      ([⟨0, 0, ()⟩] : List (Event Unit)) (∅ : Finset ℕ) at h
  rw [hpay, hfin] at h
  norm_num at h

/-- Witness (Stage 1100): `institutional_and_network_bundle` applied by name.
The state recognises, finalises and pays event `0` (reached by recognise,
finalise and pay steps from `init`); the book has one contract paying one
unit on that event; one good with input coefficient `1 / 2`, margin
`π = 0`, wage `1`, labour coefficient `1` and final demand `1`. Every
hypothesis, including reachability and both productivity conditions, is
checked at these parameters, and the paid total is `1`. -/
theorem witness_institutional_and_network_bundle :
    ((payable ([⟨(), (), (), 1⟩] : List (Contract Unit Unit))
          ([⟨0, 0, ()⟩] : List (Event Unit)) ({0} : Finset ℕ) ≤
        payable ([⟨(), (), (), 1⟩] : List (Contract Unit Unit))
          ([⟨0, 0, ()⟩] : List (Event Unit)) ({0} : Finset ℕ) ∧
      payable ([⟨(), (), (), 1⟩] : List (Contract Unit Unit))
          ([⟨0, 0, ()⟩] : List (Event Unit)) ({0} : Finset ℕ) ≤
        payable ([⟨(), (), (), 1⟩] : List (Contract Unit Unit))
          ([⟨0, 0, ()⟩] : List (Event Unit)) ({0} : Finset ℕ) ∧
      (∀ i ∈ ({0} : Finset ℕ), (fun _ => True) i) ∧
      Disjoint (∅ : Finset ℕ) ({0} : Finset ℕ)) ∧
    ((∃! x : Unit → ℝ, (∀ g, 0 ≤ x g) ∧
        ∀ g, x g = mulVec (fun _ _ : Unit => (1 / 2 : ℝ)) x g +
          (fun _ : Unit => (1 : ℝ)) g) ∧
      ∃ p : Unit → ℝ, (∀ j, 0 ≤ p j) ∧
        ∀ j, p j = (1 + (0 : ℝ)) * vecMul p (fun _ _ : Unit => (1 / 2 : ℝ)) j +
          1 * (fun _ : Unit => (1 : ℝ)) j)) ∧
    payable ([⟨(), (), (), 1⟩] : List (Contract Unit Unit))
        ([⟨0, 0, ()⟩] : List (Event Unit)) ({0} : Finset ℕ) = 1 := by
  have hs : Reach (fun _ => True) (fun _ => True) (fun _ => True)
      (⟨{0}, {0}, ∅, {0}⟩ : St) := by
    refine Reach.step (s := (⟨{0}, {0}, ∅, ∅⟩ : St))
      (t := (⟨{0}, {0}, ∅, {0}⟩ : St))
      (Reach.step (s := (⟨{0}, ∅, ∅, ∅⟩ : St)) (t := (⟨{0}, {0}, ∅, ∅⟩ : St))
        (Reach.step (s := DisputeFinality.init) (t := (⟨{0}, ∅, ∅, ∅⟩ : St))
          Reach.init ?_) ?_) ?_
    · exact Step.recognise DisputeFinality.init 0 True.intro
        (by simp [DisputeFinality.init]) (by simp [DisputeFinality.init])
    · exact Step.finalise (⟨{0}, ∅, ∅, ∅⟩ : St) 0 (by simp) True.intro
    · exact Step.pay (⟨{0}, {0}, ∅, ∅⟩ : St) 0 (by simp) (by simp)
  have hP : Productive (fun _ _ : Unit => (1 / 2 : ℝ)) :=
    ⟨fun _ => 1, fun _ => one_pos, fun g => by
      simp only [mulVec, Finset.univ_unique, Finset.sum_singleton]
      norm_num⟩
  have hPπ : Productive
      (fun j g : Unit => (1 + (0 : ℝ)) * (fun _ _ : Unit => (1 / 2 : ℝ)) g j) :=
    ⟨fun _ => 1, fun _ => one_pos, fun g => by
      simp only [mulVec, Finset.univ_unique, Finset.sum_singleton]
      norm_num⟩
  refine ⟨institutional_and_network_bundle
    (A := fun _ _ : Unit => (1 / 2 : ℝ)) (π := 0) (w := 1)
    (l := fun _ : Unit => (1 : ℝ)) (c := fun _ : Unit => (1 : ℝ))
    hs ([⟨(), (), (), 1⟩] : List (Contract Unit Unit))
    ([⟨0, 0, ()⟩] : List (Event Unit))
    (fun _ _ => by norm_num) hP (by norm_num) hPπ (by norm_num)
    (fun _ => by norm_num) (fun _ => by norm_num), by decide⟩

/-- NEGATIVE (Stage 1100): dropping the single named hypothesis `hs`
(reachability) in the same model breaks the first conjunct of
`institutional_and_network_bundle`: with the same contract, event and
network parameters (non-negativity and both productivity conditions still
hold), a state that pays event `0` without finalising it has paid total
`1` exceeding final total `0`, and that state is not reachable. -/
theorem institutional_and_network_bundle_NEGATIVE :
    (∀ g j : Unit, 0 ≤ (fun _ _ : Unit => (1 / 2 : ℝ)) g j) ∧
    Productive (fun _ _ : Unit => (1 / 2 : ℝ)) ∧
    Productive
      (fun j g : Unit => (1 + (0 : ℝ)) * (fun _ _ : Unit => (1 / 2 : ℝ)) g j) ∧
    ¬ Reach (fun _ => True) (fun _ => True) (fun _ => True)
        (⟨∅, ∅, ∅, {0}⟩ : St) ∧
    ¬ (payable ([⟨(), (), (), 1⟩] : List (Contract Unit Unit))
          ([⟨0, 0, ()⟩] : List (Event Unit)) ({0} : Finset ℕ) ≤
        payable ([⟨(), (), (), 1⟩] : List (Contract Unit Unit))
          ([⟨0, 0, ()⟩] : List (Event Unit)) (∅ : Finset ℕ)) := by
  have hpay : payable ([⟨(), (), (), 1⟩] : List (Contract Unit Unit))
        ([⟨0, 0, ()⟩] : List (Event Unit)) ({0} : Finset ℕ) = 1 := by
    decide
  have hfin : payable ([⟨(), (), (), 1⟩] : List (Contract Unit Unit))
        ([⟨0, 0, ()⟩] : List (Event Unit)) (∅ : Finset ℕ) = 0 := by
    decide
  refine ⟨fun _ _ => by norm_num,
    ⟨fun _ => 1, fun _ => one_pos, fun g => by
      simp only [mulVec, Finset.univ_unique, Finset.sum_singleton]
      norm_num⟩,
    ⟨fun _ => 1, fun _ => one_pos, fun g => by
      simp only [mulVec, Finset.univ_unique, Finset.sum_singleton]
      norm_num⟩,
    fun hs => ?_, by rw [hpay, hfin]; norm_num⟩
  obtain ⟨-, hpf, -, -⟩ := reach_inv hs
  exact (by simp : (0 : ℕ) ∉ (∅ : Finset ℕ)) (hpf (by simp))

end EventEconomy

#print axioms EventEconomy.paid_without_reach_NEGATIVE
#print axioms EventEconomy.total_append
#print axioms EventEconomy.payable_mono
#print axioms EventEconomy.institutional_consistent
#print axioms EventEconomy.institutional_and_network_bundle
#print axioms EventEconomy.witness_institutional_and_network_bundle
#print axioms EventEconomy.institutional_and_network_bundle_NEGATIVE
