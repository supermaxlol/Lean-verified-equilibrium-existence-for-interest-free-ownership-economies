/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopDebtOverhang
import DebtContractPrimitive

/-!
# Payments that are missed, inside the core

**Status: PARTIAL.**

Old loans fall due at the first date of the core. `CompleteLoopDebtOverhang.too_much_debt` shows that when they are
too large and have to be paid in full, no returns clear. Here a debtor pays what it owes or what it has
pledged, whichever is less. Who bears the rest, and does the loop go on?

## The rule

- `face i j` is what `i` owes `j`. It is a number and carries no rate. The unit is one unit of the first capital at book value,
  which is one good. So a face of `B` here is a debt of `B` goods in `too_much_debt`.
- `g i` is the part of `i`'s claims that is pledged: of its first claims and of the claims it is paid by its own debtors. The rest,
  and all later wages, are out of reach of lenders.
- `Settles`: each debtor pays its face or its pledge, whichever is less, in claims at book value. Its lenders share by the size of
  their loans. Loans may run in a ring.
- Claims are handed over before the first plan. So the settlement needs no buyer, and it works with financing shut at
  the first date too.

## PROVED

- `settles_unique`: when everybody keeps some part (`g i < 1`), there is exactly one settlement, for any network of loans.
  That payments in a network of debts can be cleared is known (L. Eisenberg and T. Noe, "Systemic Risk in Financial
  Systems", Management Science 47, 2001). The proof here is by contraction. What is new is the join with the core.
- `who_bears`: what a debtor misses is above zero exactly when its pledge is worth less than its face. Its lenders bear all of it, each
  by the size of its loan. The shares of the first capital after the settlement add up to one and none is negative, so
  nothing else is lost. Whoever had claims still has some.
- `settled_loop`: after the settlement of loans of **any** size there is a vote equilibrium with no last date.
- `lender_gets`: what a household's claims then bring at the first date. The return there is at least `1 - δ`.
- `handed_over_or_sold`: handing over works with financing shut. A sale does not: at a node where financing is shut, if one
  household gives up `s` more than wear takes, capital carried out is lower by at least `s`. Nobody buys it.
- `missed_witness`: yearly numbers. One loan too large for any returns to clear if it is paid in full. With nine tenths of claims pledged the
  economy goes on. The lender is paid 36% of the first capital and bears more than all of the first capital.

## NEGATIVE

- `full_payment_NEGATIVE`: the same loans with full payment leave no equilibrium.
- `ring_NEGATIVE`: with everything pledged (`g = 1`) two people who own nothing and owe each other 1 settle at every number from 0 to 1.
  So `g i < 1` cannot be dropped in `settles_unique`.
- `passes_on_NEGATIVE`: a household that could pay all it owes if its debtor paid misses a payment, because its debtor misses. A pledge does not
  stop losses from passing on.

## Limits

- The loans fall due at one date, the first, and nobody foresaw a miss when lending. There are no loans at later dates. Misses at
  later dates that lenders foresee are OPEN. So the question who bears missed payments is answered here in part: PARTIAL.
- Claims pass at book value. What they bring can be more or less, since only `1 - δ` is a floor on the first return. To settle at the
  value that claims bring is a fixed point with that return. It is OPEN.
- What is not paid is written off for good. Lenders lose the part that later wages could have paid.
- Nobody chooses to miss, and settling costs nothing. No lender comes before another.
- The pledged part is given. Nobody votes on it.
-/

namespace CompleteLoopMissedPayments

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopRationed
  CompleteLoopTree CompleteLoopTreeInf CompleteLoopVoteTreeHouse CompleteLoopVoteTree
  CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange CompleteLoopVoteNode CompleteLoopVoteTreeCut
  CompleteLoopNodeRange CompleteLoopConstitution CompleteLoopDebtOverhang
open DebtContractPrimitive (debtPayoff)

universe u

/-! ## Settling a network of loans -/

section Network

variable {I : Type*} [Fintype I]

/-- All that `i` owes. -/
def due (face : I → I → ℝ) (i : I) : ℝ := ∑ j, face i j

/-- The part of what `i` pays that goes to `j`. When `i` owes nothing it is zero. -/
noncomputable def part (face : I → I → ℝ) (i j : I) : ℝ := face i j / due face i

/-- What `j` is paid. -/
noncomputable def received (face : I → I → ℝ) (pay : I → ℝ) (j : I) : ℝ := ∑ i, pay i * part face i j

/-- **The settlement.** Each debtor pays its face, or the pledged part of its first claims and of what it is
paid itself, whichever is less. -/
def Settles (face : I → I → ℝ) (g x : I → ℝ) (K : ℝ) (pay : I → ℝ) : Prop :=
  ∀ i, pay i = debtPayoff (due face i) (g i * (x i * K + received face pay i))

/-- What `i` fails to pay. -/
def missed (face : I → I → ℝ) (pay : I → ℝ) (i : I) : ℝ := due face i - pay i

/-- What `j` was owed and does not get. -/
noncomputable def bears (face : I → I → ℝ) (pay : I → ℝ) (j : I) : ℝ := ∑ i, missed face pay i * part face i j

/-- The shares of the first capital after the settlement. -/
noncomputable def after (face : I → I → ℝ) (x : I → ℝ) (K : ℝ) (pay : I → ℝ) (i : I) : ℝ :=
  x i + (received face pay i - pay i) / K

variable {face : I → I → ℝ} {g x pay : I → ℝ} {K : ℝ}

theorem due_nonneg (hf : ∀ i j, 0 ≤ face i j) (i : I) : 0 ≤ due face i := sum_nonneg fun j _ => hf i j

theorem part_nonneg (hf : ∀ i j, 0 ≤ face i j) (i j : I) : 0 ≤ part face i j :=
  div_nonneg (hf i j) (due_nonneg hf i)

theorem part_sum {i : I} (h : due face i ≠ 0) : ∑ j, part face i j = 1 := by
  unfold part; rw [← sum_div]; exact div_self h

theorem part_sum_le (i : I) : ∑ j, part face i j ≤ 1 := by
  by_cases h : due face i = 0
  · unfold part; simp [h]
  · exact (part_sum h).le

/-- One number below one serves as a bound on all pledges. -/
theorem pledge_bound (h1 : ∀ i, g i < 1) : ∃ q, 0 ≤ q ∧ q < 1 ∧ ∀ i, g i ≤ q := by
  rcases isEmpty_or_nonempty I with he | he
  · exact ⟨0, le_rfl, one_pos, fun i => he.elim i⟩
  · obtain ⟨i, hi⟩ := Finite.exists_max g
    exact ⟨max (g i) 0, le_max_right _ _, max_lt (h1 i) one_pos, fun j => (hi j).trans (le_max_left _ _)⟩

/-- What passes through the network once is not more than what went in. -/
theorem through {v : I → ℝ} (hv : ∀ i, 0 ≤ v i) :
    ∑ i, ∑ k, v k * part face k i ≤ ∑ k, v k := by
  rw [sum_comm]
  refine sum_le_sum fun k _ => ?_
  rw [← mul_sum]
  exact mul_le_of_le_one_right (hv k) (part_sum_le k)

/-- **Exactly one settlement (PROVED).** Everybody keeps some part of what it has. Loans may form any network, rings
included. -/
theorem settles_unique (hf : ∀ i j, 0 ≤ face i j) (h0 : ∀ i, 0 ≤ g i) (h1 : ∀ i, g i < 1) :
    ∃! pay, Settles face g x K pay := by
  obtain ⟨q, hq0, hq1, hq⟩ := pledge_bound h1
  let F : (I → ℝ) → I → ℝ := fun p i => debtPayoff (due face i) (g i * (x i * K + received face p i))
  let G : PiLp 1 (fun _ : I => ℝ) → PiLp 1 (fun _ : I => ℝ) := fun p => WithLp.toLp 1 (F p.ofLp)
  have hG : ContractingWith ⟨q, hq0⟩ G := by
    refine ⟨by exact_mod_cast hq1, LipschitzWith.of_dist_le_mul fun p p' => ?_⟩
    rw [PiLp.dist_eq_of_L1, PiLp.dist_eq_of_L1]
    have h2 : ∀ i, dist ((G p).ofLp i) ((G p').ofLp i)
        ≤ q * ∑ k, dist (p.ofLp k) (p'.ofLp k) * part face k i := fun i => by
      show |min _ _ - min _ _| ≤ _
      rw [min_comm (due face i), min_comm (due face i)]
      refine (abs_inf_sub_inf_le_abs _ _ _).trans ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (h0 i), add_sub_add_left_eq_sub]
      refine mul_le_mul (hq i) ?_ (abs_nonneg _) hq0
      unfold received
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
      rw [← sub_mul, abs_mul, abs_of_nonneg (part_nonneg hf k i)]
      exact le_rfl
    refine (sum_le_sum fun i _ => h2 i).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (through fun k => dist_nonneg) hq0
  refine ⟨(ContractingWith.fixedPoint G hG).ofLp, fun i => ?_, fun p hp => ?_⟩
  · exact (congrFun (congrArg WithLp.ofLp hG.fixedPoint_isFixedPt) i).symm
  · have h3 : Function.IsFixedPt G (WithLp.toLp 1 p) := congrArg (WithLp.toLp 1) (funext fun i => (hp i).symm)
    exact congrArg WithLp.ofLp (hG.fixedPoint_unique h3)

section Facts

variable (hf : ∀ i j, 0 ≤ face i j) (h0 : ∀ i, 0 ≤ g i) (h1 : ∀ i, g i < 1) (hx : ∀ i, 0 ≤ x i) (hK : 0 < K)
  (hp : Settles face g x K pay)
include hf h0 h1 hx hK hp

/-- Nobody pays less than nothing. -/
theorem pay_nonneg (i : I) : 0 ≤ pay i := by
  obtain ⟨q, hq0, hq1, hq⟩ := pledge_bound h1
  have h2 : ∀ i, max (-pay i) 0 ≤ q * ∑ k, max (-pay k) 0 * part face k i := fun i => by
    have h5 : 0 ≤ ∑ k, max (-pay k) 0 * part face k i :=
      sum_nonneg fun k _ => mul_nonneg (le_max_right _ _) (part_nonneg hf k i)
    refine max_le ?_ (mul_nonneg hq0 h5)
    have h3 : -∑ k, max (-pay k) 0 * part face k i ≤ received face pay i := by
      unfold received
      rw [← sum_neg_distrib]
      refine sum_le_sum fun k _ => ?_
      rw [← neg_mul]
      exact mul_le_mul_of_nonneg_right (by linarith [le_max_left (-pay k) 0]) (part_nonneg hf k i)
    have h4 : -(q * ∑ k, max (-pay k) 0 * part face k i) ≤ pay i := by
      rw [hp i]
      refine le_min ((neg_nonpos.2 (mul_nonneg hq0 h5)).trans (due_nonneg hf i)) ?_
      have h6 := mul_le_mul_of_nonneg_left h3 (h0 i)
      have h7 := mul_le_mul_of_nonneg_right (hq i) h5
      have h8 := mul_nonneg (h0 i) (mul_nonneg (hx i) hK.le)
      rw [mul_add]; linarith
    linarith
  have h3 := sum_le_sum fun i (_ : i ∈ univ) => h2 i
  rw [← mul_sum] at h3
  have h4 := h3.trans (mul_le_mul_of_nonneg_left (through fun k => le_max_right (-pay k) 0) hq0)
  have h5 : 0 ≤ ∑ k, max (-pay k) 0 := sum_nonneg fun k _ => le_max_right _ _
  have h6 : ∑ k, max (-pay k) 0 = 0 := le_antisymm (by nlinarith) h5
  have h7 := (sum_eq_zero_iff_of_nonneg fun k _ => le_max_right (-pay k) 0).1 h6 i (mem_univ i)
  linarith [le_max_left (-pay i) 0]

omit hf h0 h1 hx hK in
theorem pay_le (i : I) : pay i ≤ due face i := (hp i).le.trans (min_le_left _ _)

omit hf h0 h1 hx hK in
theorem pay_le_pledge (i : I) : pay i ≤ g i * (x i * K + received face pay i) := (hp i).le.trans (min_le_right _ _)

theorem received_nonneg (i : I) : 0 ≤ received face pay i :=
  sum_nonneg fun k _ => mul_nonneg (pay_nonneg hf h0 h1 hx hK hp k) (part_nonneg hf k i)

/-- **Who bears it (PROVED).** A debtor misses something exactly when its pledge is worth less than its face. What lenders bear
adds up to what is missed. What a lender gets and what it bears add up to what it was owed. Shares add up to one after the
settlement, none is negative, and whoever had claims has some left. The shares `x` before are not negative and add up
to one. -/
theorem who_bears (hx1 : ∑ i, x i = 1) :
    (∀ i, 0 ≤ missed face pay i) ∧
    (∀ i, 0 < missed face pay i ↔ g i * (x i * K + received face pay i) < due face i) ∧
    ∑ j, bears face pay j = ∑ i, missed face pay i ∧
    (∀ j, received face pay j + bears face pay j = ∑ i, face i j) ∧
    ∑ i, after face x K pay i = 1 ∧ (∀ i, 0 ≤ after face x K pay i) ∧
    ∀ i, 0 < x i → 0 < after face x K pay i := by
  have hpay := pay_nonneg hf h0 h1 hx hK hp
  have hz : ∀ i, due face i = 0 → pay i = 0 := fun i h =>
    le_antisymm (h ▸ pay_le hp i) (hpay i)
  have hall : ∀ v : I → ℝ, (∀ i, due face i = 0 → v i = 0) → ∑ j, ∑ i, v i * part face i j = ∑ i, v i :=
    fun v hv => by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_sum]
      by_cases h : due face i = 0
      · rw [hv i h, zero_mul]
      · rw [part_sum h, mul_one]
  have hleft : ∀ i, (1 - g i) * (x i * K + received face pay i) ≤ after face x K pay i * K := fun i => by
    have h2 := pay_le_pledge hp i
    have h3 : after face x K pay i * K = x i * K + received face pay i - pay i := by
      unfold after; field_simp; ring
    rw [h3]; linarith
  have hhas : ∀ i, 0 ≤ x i * K + received face pay i := fun i =>
    add_nonneg (mul_nonneg (hx i) hK.le) (received_nonneg hf h0 h1 hx hK hp i)
  refine ⟨fun i => sub_nonneg.2 (pay_le hp i), fun i => ?_, hall _ fun i h => ?_, fun j => ?_, ?_, fun i => ?_,
    fun i hi => ?_⟩
  · unfold missed
    rw [sub_pos]
    nth_rewrite 1 [hp i]
    exact ⟨fun h => (min_lt_iff.1 h).resolve_left (lt_irrefl _), fun h => min_lt_iff.2 (Or.inr h)⟩
  · unfold missed; rw [h, hz i h, sub_zero]
  · unfold received bears missed
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← add_mul, add_sub_cancel]
    unfold part
    by_cases h : due face i = 0
    · have := (sum_eq_zero_iff_of_nonneg fun k _ => hf i k).1 h j (mem_univ j)
      rw [this, h]; simp
    · exact mul_div_cancel₀ _ h
  · unfold after
    rw [sum_add_distrib, ← sum_div, sum_sub_distrib, hx1]
    rw [show ∑ i, received face pay i = ∑ i, pay i from hall pay hz, sub_self, zero_div, add_zero]
  · exact nonneg_of_mul_nonneg_left ((mul_nonneg (by linarith [h1 i]) (hhas i)).trans (hleft i)) hK
  · have h2 : 0 < x i * K + received face pay i :=
      add_pos_of_pos_of_nonneg (mul_pos hi hK) (received_nonneg hf h0 h1 hx hK hp i)
    exact pos_of_mul_pos_left ((mul_pos (by linarith [h1 i]) h2).trans_le (hleft i)) hK.le

end Facts

end Network

/-! ## The loop after the settlement -/

section Loop

variable {S : Type u} [Fintype S] {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] {W : VInf S I κ J} {lbar c : ℝ} {k : ℕ} {face : I → I → ℝ} {g pay : I → ℝ}

/-- **Loans of any size, settled, and then the loop (PROVED).** The conditions are those of the core, and everybody keeps some part of
what it has. The shares after the settlement are one more division of the first capital, so the equilibrium comes from
`CompleteLoopVoteTreeCut.vote_equilibrium_no_last_date`, by `as_ownership`. What the settlement adds is that it
exists, is the only one, and leaves everybody with labour or with claims. A household that never works has some first claims,
and it keeps the part `1 - g i` of them or more. -/
theorem settled_loop [DecidableEq S] [Nonempty S] [Nonempty I] (b : VoteBase W.toVData lbar)
    (ho : InfOK W lbar k) (hj : ∀ j, 0 < W.ℓ j ∨ W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1)
    (hf : ∀ i j, 0 ≤ face i j) (h0 : ∀ i, 0 ≤ g i) (h1 : ∀ i, g i < 1) :
    ∃ pay, Settles face g W.x0 W.P.K0 pay ∧
      ∃ (m0 M c' : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ), 0 < m0 ∧ 0 < c' ∧
        (shared W (after face W.x0 W.P.K0 pay)).VoteEq c' z a ∧ (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
        ∀ n, NodeLinks ((shared W (after face W.x0 W.P.K0 pay)).full c') z a n := by
  obtain ⟨pay, hp, -⟩ := settles_unique (x := W.x0) (K := W.P.K0) hf h0 h1
  obtain ⟨-, -, -, -, h2, h3, h4⟩ := who_bears hf h0 h1 b.x0_nonneg b.reg.K0_pos hp b.x0_sum
  exact ⟨pay, hp, as_ownership b ho hj h3 h2 fun j => (b.able j).imp_right (h4 j)⟩

omit [Fintype S] in
/-- **What claims then bring at the first date (PROVED).** Household `j`'s claims after the settlement are its first claims, what it
is paid, less what it pays, each unit at the first return. That return is at least `1 - δ`. It may be below or above one, so
claims taken at book value may bring less or more than their face. -/
theorem lender_gets (b : VoteBase W.toVData lbar) (hf : ∀ i j, 0 ≤ face i j) (h0 : ∀ i, 0 ≤ g i)
    (h1 : ∀ i, g i < 1) (hp : Settles face g W.x0 W.P.K0 pay) {z : Plan (IHist S)} {a : I → IHist S → ℝ}
    (hl : NodeLinks ((shared W (after face W.x0 W.P.K0 pay)).full c) z a root) (j : I) :
    1 - W.P.δ ≤ (shared W (after face W.x0 W.P.K0 pay)).r c z root ∧
      firstWorth W c z (after face W.x0 W.P.K0 pay) j
        = (shared W (after face W.x0 W.P.K0 pay)).r c z root
          * (W.x0 j * W.P.K0 + received face pay j - pay j) := by
  have hK := b.reg.K0_pos
  obtain ⟨-, -, -, -, h2, h3, h4⟩ := who_bears hf h0 h1 b.x0_nonneg hK hp b.x0_sum
  refine ⟨CompleteLoopGroupExit.return_left (W := shared W (after face W.x0 W.P.K0 pay))
    (shared_base b h3 h2 fun j => (b.able j).imp_right (h4 j)) hl, ?_⟩
  unfold firstWorth
  congr 1
  unfold after
  field_simp
  ring

omit [Fintype S] in
/-- **A sale where financing is shut finds no buyer (PROVED).** Everybody's plan keeps the limits. Household `i` carries
out `s` less than what wear leaves it. Then all capital carried out is lower by at least `s`, because nobody else may
add to claims there. The sale is paid for in capital. -/
theorem sale_shut {z : Plan (IHist S)} {a : I → IHist S → ℝ} {n : IHist S}
    (hl : NodeLinks (W.full c) z a n) (hlim : ∀ j, Limits (W.house c) j (a j)) (hshut : W.kap n = 0) (i : I)
    {s : ℝ} (hs : a i n ≤ (1 - W.P.δ) * ain (W.house c) i (a i) n - s) :
    z n 0 ≤ (1 - W.P.δ) * kN (W.full c) plain z n - s := by
  have h1 : ∑ j, a j n ≤ ∑ j, ((1 - W.P.δ) * ain (W.house c) j (a j) n - if j = i then s else 0) :=
    sum_le_sum fun j _ => by
      split_ifs with h
      · rw [h]; exact hs
      · rw [sub_zero]; exact (hlim j n).2 hshut
  rw [sum_sub_distrib, ← mul_sum, sum_ite_eq' univ i, ite_eq_left (mem_univ i)] at h1
  rw [hl.carried]
  refine h1.trans (le_of_eq ?_)
  congr 2
  exact hl.owned.2

/-- **Handed over, or sold (PROVED).** Side by side, with financing shut at the first date. The settlement hands claims over
before the first plan, so it needs no buyer and the loop follows. A sale after that, at the first date, finds
none. -/
theorem handed_over_or_sold [DecidableEq S] [Nonempty S] [Nonempty I] (b : VoteBase W.toVData lbar)
    (ho : InfOK W lbar k) (hj : ∀ j, 0 < W.ℓ j ∨ W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1)
    (hf : ∀ i j, 0 ≤ face i j) (h0 : ∀ i, 0 ≤ g i) (h1 : ∀ i, g i < 1) (hshut : W.kap root = 0) :
    ∃ pay, Settles face g W.x0 W.P.K0 pay ∧
      ∃ (c' : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ),
        (shared W (after face W.x0 W.P.K0 pay)).VoteEq c' z a ∧ (∀ n, 0 < z n 0) ∧
        ∀ i s, a i root ≤ (1 - W.P.δ) * (after face W.x0 W.P.K0 pay i * W.P.K0) - s →
          z root 0 ≤ (1 - W.P.δ) * W.P.K0 - s := by
  obtain ⟨pay, hp, m0, M, c', z, a, h2, -, hv, h3, hl⟩ := settled_loop b ho hj hf h0 h1
  exact ⟨pay, hp, c', z, a, hv, fun n => h2.trans_le (h3 n).1, fun i s hs =>
    sale_shut (W := shared W (after face W.x0 W.P.K0 pay)) (hl root) hv.limits hshut i hs⟩

/-- What a household is owed less what it owes, in goods: a unit of a face is one good. -/
def net (face : I → I → ℝ) (j : I) : ℝ := ∑ i, face i j - due face j

/-- **NEGATIVE: the same loans, paid in full (PROVED).** The lenders' parts `1 - thrift` of what they are owed on balance add up to
more than the goods of the first date. Then no returns, incomes and plans clear. `settled_loop` holds for these loans
too. -/
theorem full_payment_NEGATIVE (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hj : ∀ j, 0 < net face j → W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1)
    (hbig : firstGoods W.toVData
      < ∑ j ∈ univ.filter fun j => 0 < net face j, (1 - thrift W.toVData j) * net face j) :
    ¬ ∃ r y s, Clears W c (net face) r y s := too_much_debt b ho hj hbig

end Loop

/-! ## What fails -/

section Fails

/-- **NEGATIVE: with everything pledged a ring has no one settlement (PROVED).** Two people who own nothing owe each other 1. A third
owns all claims and owes nothing. Every number from 0 to 1 settles. -/
theorem ring_NEGATIVE : ∀ p ∈ Set.Icc (0 : ℝ) 1,
    Settles (![![0, 1, 0], ![1, 0, 0], ![0, 0, 0]] : Fin 3 → Fin 3 → ℝ) (fun _ => 1) ![0, 0, 1] 1
      ![p, p, 0] := fun p hp i => by
  have h1 := hp.2
  fin_cases i <;> simp [debtPayoff, due, received, part, Fin.sum_univ_three, h1]

/-- **NEGATIVE: losses pass on (PROVED).** Ten units of capital, and half of everybody's claims pledged. The first household owes 4 to
the second, and the second owes 2 to the third. If the first paid its face, the second's pledge would cover all it owes. The
first can pay only one half, and so the second misses too. -/
theorem passes_on_NEGATIVE :
    Settles (![![0, 4, 0], ![0, 0, 2], ![0, 0, 0]] : Fin 3 → Fin 3 → ℝ) (fun _ => 1 / 2)
        ![1 / 10, 1 / 10, 8 / 10] 10 ![1 / 2, 3 / 4, 0] ∧
      (2 : ℝ) ≤ 1 / 2 * (1 / 10 * 10 + 4) ∧ (3 / 4 : ℝ) < 2 := by
  refine ⟨fun i => ?_, by norm_num, by norm_num⟩
  fin_cases i <;> simp [debtPayoff, due, received, part, Fin.sum_univ_three] <;> norm_num

end Fails

/-! ## Witness at yearly numbers -/

section Witness

open CompleteLoopLongShare

/-- One loan: the fourth household owes `B` to the third. -/
def oneLoan (B : ℝ) (i j : Fin 4) : ℝ := if i = 3 ∧ j = 2 then B else 0

/-- **Witness (PROVED).** The yearly economy with one worker and three owners. The third household owns half of the first capital and
the fourth four tenths. The fourth owes the third `B` goods. For some `B` no returns clear if that is paid in full. By the
bound used here `B` is some hundreds of years of output. Nine tenths of everybody's claims are pledged. The fourth hands over
36% of the first capital and keeps 4%. It misses more than all of the first capital, and the third bears all of that. The third then owns 86%, and
there is a vote equilibrium with no last date. -/
theorem missed_witness : ∃ B : ℝ, 0 < B ∧ (∀ c, ¬ ∃ r y s, Clears fourW c (net (oneLoan B)) r y s) ∧
    ∃ pay, Settles (oneLoan B) (fun _ => 9 / 10) fourD.x0 fourD.P.K0 pay ∧
      pay 3 = 36 / 100 * fourD.P.K0 ∧ fourD.P.K0 < missed (oneLoan B) pay 3 ∧
      bears (oneLoan B) pay 2 = missed (oneLoan B) pay 3 ∧
      after (oneLoan B) fourD.x0 fourD.P.K0 pay 2 = 86 / 100 ∧
      after (oneLoan B) fourD.x0 fourD.P.K0 pay 3 = 4 / 100 ∧
      ∃ (c : ℝ) (z : Plan (IHist Unit)) (a : Fin 4 → IHist Unit → ℝ),
        (shared fourW (after (oneLoan B) fourD.x0 fourD.P.K0 pay)).VoteEq c z a ∧ ∀ n, 0 < z n 0 := by
  have hK : 0 < fourD.P.K0 := fourD_base.reg.K0_pos
  have hm : fourD.P.β 2 * (1 - fourD.P.δ) ^ (1 - fourD.σ 2) < 1 :=
    (four_means 2).resolve_left (by norm_num [fourD])
  have hp0 := mul_pos (fourD_base.reg.β_pos 2)
    (Real.rpow_pos_of_pos (by linarith [fourD_base.δ_lt_one] : 0 < 1 - fourD.P.δ) (1 - fourD.σ 2))
  have hq : thrift fourD 2 < 1 := Real.rpow_lt_one hp0.le hm (one_div_pos.2 (by linarith [fourD_base.σ_gt_one 2]))
  have hq0 : 0 < thrift fourD 2 := Real.rpow_pos_of_pos hp0 _
  have h1 : 0 < 1 - thrift fourD 2 := by linarith
  have hY : 0 < fourD.prod.Y (capTot fourD.P) fourD.P.K0 :=
    fourD_base.mreg.Y_pos (capTot_pos fourD_base.reg) hK
  have hd : (1 : ℝ) - fourD.P.δ = 23 / 25 := by
    norm_num [fourD, fourP, CompleteLoopTreeRangeWitness.scarceP, CompleteLoopCapitalRange.ordP]
  have hG : 23 / 25 * fourD.P.K0 < firstGoods fourD := by unfold firstGoods; rw [hd]; linarith
  set B := 2 * firstGoods fourD / (1 - thrift fourD 2) with hB
  have hbig : firstGoods fourD < (1 - thrift fourD 2) * B := by
    rw [hB, mul_div_cancel₀ _ h1.ne']; linarith
  have hBK : 46 / 25 * fourD.P.K0 < B := by
    rw [hB, lt_div_iff₀ h1]; nlinarith [mul_pos hK hq0]
  have hB0 : 0 < B := by linarith
  have hnet : net (oneLoan B) = ![0, 0, B, -B] := by
    funext j
    fin_cases j <;> simp [net, due, oneLoan]
  have hfil : (univ.filter fun j : Fin 4 => 0 < net (oneLoan B) j) = {2} := by
    rw [hnet]; ext j
    fin_cases j <;> simp [hB0, hB0.le]
  have hf : ∀ i j, 0 ≤ oneLoan B i j := fun i j => by
    unfold oneLoan; split_ifs; exacts [hB0.le, le_rfl]
  obtain ⟨pay, hp, m0, M, c, z, a, h2, -, hv, h3, -⟩ := settled_loop (W := fourW) (g := fun _ => 9 / 10)
    fourD_base fourW_ok four_means hf (fun _ => by norm_num) (fun _ => by norm_num)
  change Settles (oneLoan B) _ fourD.x0 fourD.P.K0 pay at hp
  have x2 : fourD.x0 2 = 5 / 10 := by simp [fourD]
  have x3 : fourD.x0 3 = 4 / 10 := by simp [fourD]
  have d3 : due (oneLoan B) 3 = B := by simp [due, oneLoan]
  have r3 : received (oneLoan B) pay 3 = 0 := by simp [received, part, oneLoan]
  have p32 : part (oneLoan B) 3 2 = 1 := by unfold part; rw [d3]; simp [oneLoan, hB0.ne']
  have r2 : received (oneLoan B) pay 2 = pay 3 := by
    unfold received; rw [Fin.sum_univ_four, p32]; simp [part, oneLoan]
  have p2 : pay 2 = 0 := by
    have h4 := hp 2
    have d2 : due (oneLoan B) 2 = 0 := by simp [due, oneLoan]
    have h5 := pay_nonneg hf (fun _ => by norm_num) (fun _ => by norm_num) fourD_base.x0_nonneg hK hp 2
    have h6 := pay_le hp 2
    linarith
  have p3 : pay 3 = 36 / 100 * fourD.P.K0 := by
    rw [hp 3, d3, r3, x3]
    unfold debtPayoff
    rw [min_eq_right (by linarith)]; ring
  refine ⟨B, hB0, fun c => full_payment_NEGATIVE (W := fourW) fourD_base fourW_ok (fun j hj => ?_) ?_,
    pay, hp, p3, ?_, ?_, ?_, ?_, c, z, a, hv, fun n => h2.trans_le (h3 n).1⟩
  · have : j ∈ (univ.filter fun j : Fin 4 => 0 < net (oneLoan B) j) := mem_filter.2 ⟨mem_univ _, hj⟩
    rw [hfil, mem_singleton] at this
    rw [this]; exact hm
  · rw [hfil, sum_singleton, hnet]; exact hbig
  · unfold missed; rw [d3, p3]; linarith
  · unfold bears; rw [Fin.sum_univ_four, p32]; simp [part, oneLoan]
  · unfold after; rw [r2, p2, p3, x2]; field_simp; ring
  · unfold after; rw [r3, p3, x3]; field_simp; ring

end Witness

end CompleteLoopMissedPayments

#print axioms CompleteLoopMissedPayments.part_sum
#print axioms CompleteLoopMissedPayments.through
#print axioms CompleteLoopMissedPayments.settles_unique
#print axioms CompleteLoopMissedPayments.pay_nonneg
#print axioms CompleteLoopMissedPayments.who_bears
#print axioms CompleteLoopMissedPayments.settled_loop
#print axioms CompleteLoopMissedPayments.lender_gets
#print axioms CompleteLoopMissedPayments.sale_shut
#print axioms CompleteLoopMissedPayments.handed_over_or_sold
#print axioms CompleteLoopMissedPayments.full_payment_NEGATIVE
#print axioms CompleteLoopMissedPayments.ring_NEGATIVE
#print axioms CompleteLoopMissedPayments.passes_on_NEGATIVE
#print axioms CompleteLoopMissedPayments.missed_witness
