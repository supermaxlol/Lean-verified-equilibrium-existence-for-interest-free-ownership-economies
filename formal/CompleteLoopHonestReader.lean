/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopWitness
import ArbiterIncentives

/-!
# An honest reader, from what readers can lose

**Status: PROVED.**

`CompleteLoopWitness` needs one near reader at every node, and assumes it. Here
nobody is assumed honest. One hand can pay any reader for a wrong reading. A
reader has something to lose.

## The rule

- Every household is a reader. A share `τ` of the claims it carries out is at
  stake.
- A payment on wrong readings shows as claims without capital behind them
  (`CompleteLoopWitness.loss_on_claims`). Whoever counts the capital finds it.
  The count comes with chance `q`, and then the reader loses the stake.
- The hand can take at most a share `g` of the capital carried out at one date,
  so it has no more than that to pay readers with.
- A reader answers best (`Answers`): it reads wrong only when the payment covers
  the stake it can expect to lose.

## Results

- PROVED `someone_near`: when the hand has less than all the stakes together,
  weighted by the chance of a count, some reader is near. It is the sum of the
  stakes that counts, and not any one of them.
- PROVED `bought_iff`: the threshold is exact. All readers can be made to prefer
  one wrong reading exactly when the hand has more than that sum.
- PROVED `near_at_every_node`: in the core with no last date the condition is
  `g < q * τ`. It has three numbers in it, and no price, no output and no
  distribution of claims. It holds in every vote equilibrium in the band.
- PROVED `honest_no_last_date`: the Witness with no reader assumed honest. There is a vote
  equilibrium with no last date in which every reader reads true, no pause
  comes, the loop holds at every node, and at no node can the hand buy a wrong
  reading that agrees.
- PROVED `recount_near`: a recounter with a bond above `g / q` times the capital
  carried out gives a near recount.
- PROVED `honest_witness`: the yearly economy, with a tenth of the claims at stake, a
  count at every date and a limit of a twentieth.

## NEGATIVE

- `one_hand_NEGATIVE`: when `q * τ < g` one hand pays every reader, all of
  them prefer the same wrong reading, no pause comes, and more is confirmed than
  was produced. This is `agree_wrong_NEGATIVE` as a choice of the readers.
- `no_limit_NEGATIVE`: with no limit on what can be taken at one date (`g = 1`)
  no share at stake is enough, not even all claims with a sure count. The two
  sides are then at best equal. So the limit is needed.
- `flat_pay_NEGATIVE`: with nothing at stake any payment buys the reading.

## Limits

- The hand pays one reader at a time and the readers do not share what it takes.
- A lost stake is counted at its value when it was put up. The loss comes at the
  next date.
- The limit `g`, the share `τ` and the chance `q` are given. Nobody votes on them
  here.
- Readings that some readers sell while others read true cost a recount. That
  such a pattern and the equilibrium fit each other is not shown. What is shown is
  the equilibrium in which nobody sells, and that in every equilibrium the hand
  cannot buy all.
- A lost stake does not appear in the accounts, because nobody loses one in
  this equilibrium.
-/

namespace CompleteLoopHonestReader

open Finset Filter
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk CompleteLoopRepairTree
  CompleteLoopRepairLedger CompleteLoopRepairInfinite CompleteLoopVoteTreeHouse CompleteLoopVoteTree
  CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange CompleteLoopVoteTight CompleteLoopVoteNode
  CompleteLoopVoteTreeCut CompleteLoopNodeRange CompleteLoopVoteTreeJoin CompleteLoopVoteTreeBounds
  CompleteLoopWitness CrraGeneralSigma

universe u

/-! ## One node: readers, stakes and one hand -/

section Game

variable {R : Type*} [Fintype R] {ε Y B q : ℝ} {s b m : R → ℝ}

/-- **A best answer to the payment.** A reader who reads wrong does at least as well as by
reading true: the payment `b i` covers the stake `s i` it can expect to lose. The
two payoffs are those of `ArbiterIncentives`, with any fee `f`. -/
def Answers (ε Y q : ℝ) (s b m : R → ℝ) : Prop :=
  ∀ i, ¬ Near ε Y (m i) → ∀ f, ArbiterIncentives.honest f ≤ ArbiterIncentives.wrong f (b i) q (s i)

omit [Fintype R] in
theorem answers_iff : Answers ε Y q s b m ↔ ∀ i, ¬ Near ε Y (m i) → q * s i ≤ b i := by
  refine forall_congr' fun i => imp_congr_right fun _ => ?_
  unfold ArbiterIncentives.honest ArbiterIncentives.wrong
  exact ⟨fun h => by linarith [h 0], fun h f => by linarith⟩

/-- **Some reader is near (PROVED).** The hand pays out at most `B`, and `B` is below
the chance of a count times all the stakes. Then the readers' best answers leave
at least one near reading. -/
theorem someone_near (hb : ∑ i, b i ≤ B) (hB : B < q * ∑ i, s i) (h : Answers ε Y q s b m) :
    ∃ i, Near ε Y (m i) := by
  by_contra hn
  push Not at hn
  have := sum_le_sum fun i (_ : i ∈ univ) => answers_iff.1 h i (hn i)
  rw [← mul_sum] at this
  linarith

/-- **The threshold is exact (PROVED).** The hand can make every reader strictly
prefer the wrong reading exactly when it has more than the chance of a count times all
the stakes. -/
theorem bought_iff [Nonempty R] : q * ∑ i, s i < B ↔ ∃ b : R → ℝ, ∑ i, b i ≤ B ∧
    ∀ i f, ArbiterIncentives.honest f < ArbiterIncentives.wrong f (b i) q (s i) := by
  unfold ArbiterIncentives.honest ArbiterIncentives.wrong
  constructor
  · intro h
    have hc : (0 : ℝ) < Fintype.card R := Nat.cast_pos.2 Fintype.card_pos
    have hx : 0 < (B - q * ∑ i, s i) / Fintype.card R := div_pos (by linarith) hc
    refine ⟨fun i => q * s i + (B - q * ∑ i, s i) / Fintype.card R, ?_, fun i f => by linarith⟩
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hc.ne']
    linarith
  · rintro ⟨b, hb, h⟩
    have := sum_lt_sum_of_nonempty univ_nonempty fun i (_ : i ∈ univ) =>
      (by linarith [h i 0] : q * s i < b i)
    rw [← mul_sum] at this
    linarith

omit [Fintype R] in
/-- **NEGATIVE: nothing at stake (PROVED).** Any payment buys the reading. -/
theorem flat_pay_NEGATIVE {p : ℝ} (hp : 0 < p) (f : ℝ) :
    ArbiterIncentives.honest f < ArbiterIncentives.wrong f p q 0 :=
  ArbiterIncentives.flat_fee_corruptible (mul_zero q) hp

/-- **The recount (PROVED).** One recounter with a bond `D`, and `B < q * D`. Then the
recount is near. -/
theorem recount_near {D p x : ℝ} (hp : p ≤ B) (hB : B < q * D)
    (h : Answers (R := Unit) ε Y q (fun _ => D) (fun _ => p) fun _ => x) : Near ε Y x := by
  obtain ⟨-, h⟩ := someone_near (B := B) (by simpa using hp) (by simpa using hB) h
  exact h

end Game

/-! ## The stakes are claims of the core -/

section Core

variable {St : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- **A near reader at every node (PROVED).** Every household puts up a share `τ` of the
claims it carries out. The hand has at most a share `g` of the capital carried
out. With `g < q * τ`, in any vote equilibrium with positive capital, best answers
leave a near reading at every node. -/
theorem near_at_every_node [Fintype St] {W : VInf St I κ J} {cT m0 ε q τ g : ℝ} {z : Plan (IHist St)}
    {a : I → IHist St → ℝ} (hv : W.VoteEq cT z a) (h0 : 0 < m0) (hz : ∀ n, m0 ≤ z n 0)
    (hg : g < q * τ) {r b : I → IHist St → ℝ} (n : IHist St) (hb : ∑ i, b i n ≤ g * z n 0)
    (h : Answers ε 1 q (fun i => τ * a i n) (fun i => b i n) fun i => r i n) :
    ∃ i, Near ε 1 (r i n) := by
  refine someone_near hb ?_ h
  rw [← mul_sum, ← hv.clear n, ← mul_assoc]
  exact mul_lt_mul_of_pos_right hg (h0.trans_le (hz n))

/-- **NEGATIVE: one hand below the threshold (PROVED).** Now `q * τ < g`. At any node of a vote
equilibrium the hand can pay the readers out of its share so that each of them
strictly prefers the same wrong reading `c`. The readings agree, no pause comes, and more
is confirmed than was produced. -/
theorem one_hand_NEGATIVE [Fintype St] [Nonempty I] {W : VInf St I κ J} {cT m0 ε q τ g c Y m' : ℝ}
    {z : Plan (IHist St)} {a : I → IHist St → ℝ} (hv : W.VoteEq cT z a) (h0 : 0 < m0)
    (hz : ∀ n, m0 ≤ z n 0) (hg : q * τ < g) (he : 0 ≤ ε) (hY : 0 < Y) (hc : 1 + ε < c)
    (n : IHist St) :
    (∃ b : I → ℝ, ∑ i, b i ≤ g * z n 0 ∧ ∀ i f, ArbiterIncentives.honest f
        < ArbiterIncentives.wrong f (b i) q (τ * a i n)) ∧
      Calm ε (fun _ : I => c * Y) ∧ Y < confirmed ε (fun _ : I => c * Y) m' := by
  refine ⟨bought_iff.1 ?_, agree_wrong_NEGATIVE he hY hc⟩
  rw [← mul_sum, ← hv.clear n, ← mul_assoc]
  exact mul_lt_mul_of_pos_right hg (h0.trans_le (hz n))

/-- **NEGATIVE: no limit on what is taken (PROVED).** If all the capital carried out can be
taken at one date, the condition `g < q * τ` fails for every share at stake and every
chance of a count. -/
theorem no_limit_NEGATIVE {q τ : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1) (hτ : τ ≤ 1) : ¬ (1 : ℝ) < q * τ :=
  not_lt.2 ((mul_le_mul_of_nonneg_left hτ hq0).trans (by linarith))

omit [Fintype I] [DecidableEq I] in
/-- True readings are calm. -/
theorem calm_true {ε : ℝ} (h : 0 ≤ ε) : Calm ε (fun _ : I => (1 : ℝ)) := fun _ _ => by linarith

/-- **The Witness with nobody assumed honest (PROVED).** The hypotheses on the core are those
of `witness_no_last_date`. Households are the readers, with a share `τ` of their
claims at stake, and `g < q * τ`. For small enough errors there is a vote
equilibrium with no last date in which every reader reads true and

* no pause comes and `WitnessAt` holds at every node;
* a true reading is a best answer whenever the payment is below the reader's own expected
  loss;
* at every node, whatever the hand offers out of its share, best answers leave a
  near reading, so what is confirmed never exceeds output when the recount is near
  where the readings differ. -/
theorem honest_no_last_date [Fintype St] [DecidableEq St] [Nonempty St] [Nonempty I]
    {e : St → Disturbance} {x0 : InstitutionalState} {f : LevyRule St} {P : List St → St → ℝ}
    {D : VData I κ J} {v w lbar q τ g : ℝ} {k : ℕ}
    (b : VoteBase D lbar) (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1)
    (hv0 : 0 ≤ v) (hw : 0 ≤ w) (hx0 : InstitutionalViability x0)
    (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hlev : ∀ n : IHist St, (levyAt e x0 f (ihl n) : ℝ) * v + w ≤ lbar)
    (hrow : ∀ n, row (itree St) (fun n => switchAt e x0 f (ihl n)) n ≤ k) (hg : g < q * τ) :
    ∃ ε0 m0 M cT ch : ℝ, 0 < ε0 ∧ ε0 < 1 ∧ 0 < m0 ∧ 0 < cT ∧ ∀ ε, 0 ≤ ε → ε ≤ ε0 →
      ∃ (z : Plan (IHist St)) (a : I → IHist St → ℝ),
        (watched e x0 f P D v w ε (fun _ : I => fun _ => 1)).VoteEq cT z a ∧
        (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧
        (∀ n, WitnessAt e x0 f P ((watched e x0 f P D v w ε (fun _ : I => fun _ => 1)).full cT)
          v w ε (fun _ : I => fun _ => 1) (fun _ => 1) z a n) ∧
        (∀ Y, recount w ε Y (fun _ : I => fun _ : IHist St => (1 : ℝ)) = fun _ => 0) ∧
        (∀ i n p t, p ≤ q * (τ * a i n) → ArbiterIncentives.wrong t p q (τ * a i n)
          ≤ ArbiterIncentives.honest t) ∧
        ∀ n (β r : I → ℝ), ∑ i, β i ≤ g * z n 0 →
          Answers ε 1 q (fun i => τ * a i n) β r →
            (∃ i, Near ε 1 (r i)) ∧
              ∀ r', (¬ Calm ε r → Near ε 1 r') → confirmed ε r r' ≤ 1 := by
  obtain ⟨ε0, m0, M, cT, ch, h1, h2, h3, h4, h⟩ := witness_no_last_date (R := I) b hj hv0 hw hx0
    hP hP1 hlev hrow
  refine ⟨ε0, m0, M, cT, ch, h1, h2, h3, h4, fun ε he0 he => ?_⟩
  have hn : Near ε 1 1 := by simpa [Near] using he0
  obtain ⟨z, a, hv, hz, hc, hW⟩ := h ε (fun _ _ => 1) (fun _ => 1) he0 he
    (fun _ => ⟨Classical.arbitrary I, hn⟩) fun _ _ => hn
  refine ⟨z, a, hv, hz, hc, hW, fun Y => ?_, fun i n p t hp => (ArbiterIncentives.honest_iff ..).2 hp,
    fun n β r hβ hr => ?_⟩
  · funext n
    unfold recount
    rw [ite_eq_left (calm_true he0), zero_mul]
  · have hs := near_at_every_node hv h3 (fun n => (hz n).1) hg (r := fun i _ => r i)
      (b := fun i _ => β i) n hβ hr
    exact ⟨hs, fun r' hr' => confirmed_safe he0 hs hr'⟩

end Core

/-! ## Witness -/

section Example

open CompleteLoopTreeRangeWitness CompleteLoopVoteTreeHours

/-- **The yearly economy (PROVED).** A tenth of the claims at stake, a count at every date,
and at most a twentieth of the capital carried out can be taken at one date. A
recount would cost one per cent of output, and no recount comes. With a limit of a
fifth in place of a twentieth the same stakes are too small. -/
theorem honest_witness : ∃ ε0 m0 cT : ℝ, 0 < ε0 ∧ 0 < m0 ∧ 0 < cT ∧
    ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∃ (z : Plan (IHist Bool)) (a : Fin 2 → IHist Bool → ℝ),
      (watched shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP
        (hoursD yearG ![1, 0] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule)
        (1 / 20000) (1 / 100) ε (fun _ : Fin 2 => fun _ => 1)).VoteEq cT z a ∧
      (∀ n, m0 ≤ z n 0) ∧
      (∀ n (β r : Fin 2 → ℝ), ∑ i, β i ≤ 1 / 20 * z n 0 →
        Answers ε 1 1 (fun i => 1 / 10 * a i n) β r → ∃ i, Near ε 1 (r i)) ∧
      ∀ n, ∃ β : Fin 2 → ℝ, ∑ i, β i ≤ 1 / 5 * z n 0 ∧ ∀ i t, ArbiterIncentives.honest t
        < ArbiterIncentives.wrong t (β i) 1 (1 / 10 * a i n) := by
  have hb := hours_base yearG_base
  have hℓ : ∀ j, 0 < (hoursD yearG ![1, 0] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule).ℓ j :=
    fun j => div_pos (CompleteLoopHours.eff_pos yearG_base.hreg (by fin_cases j <;> norm_num [yearG]))
      (CompleteLoopHours.Th_pos yearG_base.hreg)
  have hv := canonical_institutional_viability
  have hP : ∀ (h : List Bool) (s : Bool), 0 < cutP h s := fun _ s => by cases s <;> norm_num [cutP]
  obtain ⟨ε0, m0, M, cT, ch, h1, h2, h3, h4, h⟩ := honest_no_last_date (St := Bool)
    (e := shock) (x0 := canonicalInstitutionalState) (P := cutP)
    (f := tightRule canonicalInstitutionalState) (v := 1 / 20000) (w := 1 / 100) (k := 1)
    (q := 1) (τ := 1 / 10) (g := 1 / 20) hb
    (fun j => Or.inl (hℓ j)) (by norm_num) (by norm_num) hv hP (fun _ => by norm_num [cutP])
    (fun n => by
      have h1 : levyAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState)
          (ihl n) ≤ 200 := by
        show (if _ then 2 * 100 else 100) ≤ 200
        split_ifs <;> norm_num
      have h2 : (levyAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState)
          (ihl n) : ℝ) ≤ 200 := by exact_mod_cast h1
      linarith)
    (raise_row_inf hP hv fun h s _ hc => ((tight_stock hv canonical_tight.1
      (fun s => by cases s <;> decide) h).2.2.2 s).2 hc) (by norm_num)
  refine ⟨ε0, m0, cT, h1, h3, h4, fun ε he0 he => ?_⟩
  obtain ⟨z, a, e0, e1, -, -, -, -, e2⟩ := h ε he0 he
  exact ⟨z, a, e0, fun n => (e1 n).1, fun n β r hβ hr => (e2 n β r hβ hr).1, fun n =>
    (one_hand_NEGATIVE (ε := ε) (g := 1 / 5) (c := 2 + ε) (Y := 1) (m' := 0) e0 h3
      (fun n => (e1 n).1) (by norm_num) he0 one_pos (by linarith) n).1⟩

end Example

end CompleteLoopHonestReader

#print axioms CompleteLoopHonestReader.answers_iff
#print axioms CompleteLoopHonestReader.someone_near
#print axioms CompleteLoopHonestReader.bought_iff
#print axioms CompleteLoopHonestReader.flat_pay_NEGATIVE
#print axioms CompleteLoopHonestReader.recount_near
#print axioms CompleteLoopHonestReader.near_at_every_node
#print axioms CompleteLoopHonestReader.one_hand_NEGATIVE
#print axioms CompleteLoopHonestReader.no_limit_NEGATIVE
#print axioms CompleteLoopHonestReader.calm_true
#print axioms CompleteLoopHonestReader.honest_no_last_date
#print axioms CompleteLoopHonestReader.honest_witness
