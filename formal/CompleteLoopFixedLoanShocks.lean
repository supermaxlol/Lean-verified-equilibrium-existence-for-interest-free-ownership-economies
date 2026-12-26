/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopFixedLoan
import CompleteLoopBorrowSmall

/-!
# Fixed loans with shocks, and somebody owing

`CompleteLoopFixedLoan` leaves one case open in words: with real shocks, an equilibrium in
which somebody does owe at a fixed interest. Its `price_supports` prices a core equilibrium
so that nobody trades. Its `claims_to_fixed` turns a loan in claims into a fixed loan when
the return of the next date is known one date ahead. Its `fixed_witness` has somebody owing
with no shocks, from `CompleteLoopLoansUsed.loans_used`. `CompleteLoopBorrowSmall.small_limits_used`
has somebody owing at small claim limits, also with no shocks.

This file does two things.

## PROVED

- `trade_supports_alloc` and `trade_supports_quiet`: a general support theorem for a trade
  that is not zero. The claims plan is best given the income after the loans in force.
  At each node either a safe unit is worth the price `q` to the household
  (`worthX = q`, the lender and the borrower who is not at the limit), or the household
  is at its borrower limit `q * d = -s` and a safe unit is worth no more than the price.
  Then the allocation is an allocation with fixed loans, and with quiet ballots a vote
  equilibrium. The proof is `CompleteLoopFixedLoan.loan_bound` applied to the change
  `e - d` from the loans in force, not to the loans themselves. This is a support
  theorem, not an existence theorem: the traded allocation and its worths are given.
- `claims_best_of_euler`: the claims-side step used in the witness. At a known return
  `R`, a claims plan whose Euler bracket is zero, or negative at the borrower limit,
  is a best plan, when the terminal term vanishes.
- `fixed_shocks_witness`: yearly numbers on the `Bool` tree. The two households differ
  in patience, `24/25` and `47/50`. At the first date the worker earns a quarter of all
  wages. At the second date its part is `2/5` after the bad shock and `3/5` after the
  good shock, and a half from then on. The return on claims is `25/24` at every node,
  so it is known one date ahead, and `claims_to_fixed` applies. The worker owes at
  every node, the other household lends at every node, the lender has `worthX = 24/25`
  at every node, and the worker is at its borrower limit at every node with
  `worthX ≤ 24/25`. Votes hold by `quiet_votes`: the split is fixed and there is
  compute to spare, so no ballot moves anybody's income.

## NEGATIVE

- `return_differ_NEGATIVE`: `CompleteLoopFixedLoan.differ_NEGATIVE` at the witness
  return. If the return on claims differed between the two shocks, no one fixed
  payment would be the loan in claims at both. The witness does not settle that case.
- `limit_zero_no_trade`: with the limit zero nobody lends or owes, by
  `CompleteLoopFixedLoan.limit_zero`. The witness debt is really used.
- `safe_drop_NEGATIVE`: `CompleteLoopFixedLoan.default_NEGATIVE`. Drop only that loans
  are safe and a household that owes all it may can reach a shock at which it cannot pay.

## Where every quantity is paid for

- Goods lent and borrowed at a node cancel: `d 0 n + d 1 n = 0`, so the goods paid out
  for loans, `-q * d 0 n - q * d 1 n`, sum to zero. CANCELS.
- What is due at the next node cancels in the same way, at each shock, because the
  payment is fixed. CANCELS.
- Claims held after the loans sum to capital: the lender holds `K`, the worker holds
  none, and the claims plans before the loans sum to `K`. PAID, by capital.
- Meals sum to `K / 24 + w`: the return on the capital brought in, plus all wages,
  less the capital carried out. Labour parts sum to one at every node, shocks
  included. PAID, by output and wages.
- The worker's due at a node is at most its pay there, since the limit is safe.
  PAID, by wages at that shock. What the lender receives is what the worker pays.
- The worker's limit is set node by node at exactly what it owes, `s 1 n = -p 1 n`
  in claims. That is a given limit that binds everywhere, not a limit derived from
  anything. The lender may not borrow at all, `s 0 n = 0`. Named here, not hidden.
- A payment that also insured the worker against a return that differs by shock is
  NOWHERE in this file. That case is OPEN below.

## Limits

- With a return on claims that differs between shocks, somebody owing at a fixed
  interest is still **OPEN**. The witness has real income shocks and a return known
  one date ahead. It is not a differing-return equilibrium.
- Existence in general, from differing patience alone, is **OPEN**. The support
  theorem takes the traded allocation as given, and the witness is one economy.
- Existence with ballots that move incomes is **OPEN**, as in `CompleteLoopFixedLoan`.
  The witness votes are quiet.
- The shock is at the second date only. From then on labour parts are a half each,
  so meals are constant within each branch. Repeated shocks are not shown.
- Not claimed: that a fixed interest is allowed or good, or better or worse than
  sharing. This file is beside the core, as `CompleteLoopFixedLoan` is.
-/

namespace CompleteLoopFixedLoanShocks

open Finset Filter Topology
open CompleteLoopTree CompleteLoopTreeInf CompleteLoopVoteTree CompleteLoopVoteTreeHouse
  CrraGeneralSigma CompleteLoopNodeRange CompleteLoopVoteTreeRange CompleteLoopTreeRange
  CompleteLoopVoteTreeCut
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par crraE crraE_eq dat dat_succ dsum_eq)
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopVoteMarket
  CompleteLoopRationed CompleteLoopWitness CompleteLoopLongShare
open CompleteLoopBorrowFloor CompleteLoopBorrowTree CompleteLoopBorrowForever
  CompleteLoopBorrowZero CompleteLoopFixedLoan CompleteLoopBorrowSmall CompleteLoopLoansUsed
  CompleteLoopLongShareWorkers CompleteLoopOneOutcome
open CompleteLoopTreeRangeWitness (scarceP)
open CompleteLoopCapitalRange (ordP)
open CompleteLoopRationed (capTot capTot_pos)
open CompleteLoopVoteMarket (fixedL)

universe u

/-! ## A price at which somebody trades -/

section Support

variable {S : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
variable [Fintype S] (W : VInf S I κ J) (s : I → IHist S → ℝ) (c : ℝ) (q : IHist S → ℝ)
  (z : Plan (IHist S)) (a d : I → IHist S → ℝ)

/-- Marginal utility weights at the meals eaten with the loans `d` in force. -/
noncomputable def muX (j : I) (n : IHist S) : ℝ :=
  (W.house c).π j n
    * cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n ^ (-W.σ j)

/-- What a safe unit at the next date is worth to `j` at `n`, in goods now, at the
meals eaten with the loans in force. With no loans this is `CompleteLoopFixedLoan.worth`. -/
noncomputable def worthX (j : I) (n : IHist S) : ℝ :=
  (∑ t, muX W c q z a d j (ich n t)) / muX W c q z a d j n

/-- Income at a node covers the most that can be due there on a rival loan, and the
goods lent there in the allocation in force. This is the safety the change of loans
needs at the last date of a finite sum. -/
def SafeD : Prop :=
  ∀ j n, q n * d j n + bef (itree S) (fun i m => s i m / q m) j n ≤ W.y c z j n

/-- Marginal utility weights at the meals eaten with no loans. -/
noncomputable def muC (j : I) (n : IHist S) : ℝ :=
  (W.house c).π j n * cN (W.house c) (W.r c z) (W.y c z) j (a j) n ^ (-W.σ j)

variable {W s c q z a d}

/-- Value to a depth, written with true CRRA utility. -/
theorem val_eq_dsum (j : I) {y' : I → IHist S → ℝ} {b : IHist S → ℝ}
    (hb : ∀ n, 0 < cN (W.house c) (W.r c z) y' j b n) (N : ℕ) :
    valN (W.at c z y') 0 j b N
      = dsum N fun n => (W.house c).π j n
          * crraUtility (W.σ j) (cN (W.house c) (W.r c z) y' j b n) :=
  dsum_congr fun n _ => congrArg _ (crraE_eq (hb n))

omit [Fintype I] [DecidableEq I] [Fintype S] in
/-- Changing the loans from `d` to `e` is lending the difference on top of the
income after `d`. -/
theorem yF_sub {e : I → IHist S → ℝ} {y : I → IHist S → ℝ} :
    yF q (fun i n => e i n - d i n) (yF q d y) = yF q e y := by
  funext j n
  unfold yF bef
  rcases (itree S).par n with _ | m <;> ring

/-- **A traded allocation is supported at its price (PROVED).** The claims plan of
each household is best given the income after the loans in force. Where financing
is open, either a safe unit is worth the price, or the household is at its borrower
limit and a safe unit is worth no more than the price. Loans are safe, and income
covers the most that can be due plus the goods lent in force (`SafeD`). Then this
is an allocation with fixed loans. The loans `d` may be nonzero at every node.
Existence of such an allocation is not claimed. -/
theorem trade_supports_alloc [Nonempty S] [DecidableEq S] {lbar : ℝ} {k : ℕ}
    (hb : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hq : ∀ n, 0 < q n) (hsafe : Safe W s c q z) (hsafeD : SafeD W s c q z d)
    (hlim : ∀ j, Limits (W.house c) j (a j)) (hloans : ∀ j, LoanPlan W s q d j)
    (hpos : ∀ j n, 0 < cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n)
    (hyD : ∀ j n, 0 ≤ yF q d (W.y c z) j n)
    (hr0 : ∀ n, 0 ≤ W.r c z n)
    (hbest0 : ∀ j (b : IHist S → ℝ), Limits (W.house c) j b →
      (∀ n, 0 < cN (W.house c) (W.r c z) (yF q d (W.y c z)) j b n) → ∀ ε > 0,
      ∀ᶠ N in atTop, valN (W.at c z (yF q d (W.y c z))) 0 j b N
        ≤ valN (W.at c z (yF q d (W.y c z))) 0 j (a j) N + ε)
    (hQ : ∀ j, ∃ Q, Tendsto (fun N => dsum N fun n => (W.house c).π j n
      * cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n ^ (1 - W.σ j))
      atTop (𝓝 Q))
    (hworth : ∀ j n, W.kap n ≠ 0 →
      (worthX W c q z a d j n ≤ q n ∧ q n * d j n = -s j n)
        ∨ worthX W c q z a d j n = q n)
    (hclear : ∀ n, z n 0 = ∑ j, a j n) (hloans_clear : ∀ n, ∑ j, d j n = 0)
    (hbuild : ∀ n, z n 1 = capOut (W.full c) plain z n)
    (hsplit : ∀ n, z n 2 ∈ Set.Icc (W.lo n) (W.hi n))
    (hshare : ∀ n, z n 3 ∈ Set.Icc (0 : ℝ) 1) :
    AllocX W s c q z a d := by
  have hπ : ∀ j n, 0 < (W.house c).π j n := fun j n =>
    mul_pos (pow_pos (hb.reg.β_pos j) _) (ho.pr_pos n)
  have hmu : ∀ j n, 0 < muX W c q z a d j n := fun j n =>
    mul_pos (hπ j n) (Real.rpow_pos_of_pos (hpos j n) _)
  refine
    { price := hq
      safe := hsafe
      limits := hlim
      loans := hloans
      pos := hpos
      best := ?_
      clear := hclear
      loans_clear := hloans_clear
      build := hbuild
      split_mem := hsplit
      share_mem := hshare }
  intro j b e hbl hel hpc ε hε
  obtain ⟨Q, hQj⟩ := hQ j
  have ht := (hQj.const_sub Q).eventually (gt_mem_nhds (show Q - Q < ε by linarith))
  filter_upwards [ht, eventually_ge_atTop 0] with N hN _
  rw [val_eq_dsum j hpc, val_eq_dsum j (hpos j)]
  have hprice : ∀ n, ((∑ t, (W.house c).π j (ich n t)
          * cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) (ich n t) ^ (-W.σ j))
        - q n * ((W.house c).π j n
          * cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n ^ (-W.σ j)))
        * (e j n - d j n) ≤ 0 := by
    intro n
    by_cases hk : W.kap n = 0
    · rw [(hel n).2 hk, (hloans j n).2 hk]
      simp
    · have hsum : (∑ t, muX W c q z a d j (ich n t))
          = worthX W c q z a d j n * muX W c q z a d j n := by
        unfold worthX
        rw [div_mul_cancel₀ _ (hmu j n).ne']
      have hgoal : ((∑ t, (W.house c).π j (ich n t)
            * cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) (ich n t) ^ (-W.σ j))
          - q n * ((W.house c).π j n
            * cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n ^ (-W.σ j)))
          * (e j n - d j n)
          = muX W c q z a d j n * (worthX W c q z a d j n - q n) * (e j n - d j n) := by
        show ((∑ t, muX W c q z a d j (ich n t)) - q n * muX W c q z a d j n)
            * (e j n - d j n) = _
        rw [hsum]; ring
      rw [hgoal]
      rcases hworth j n hk with ⟨h1, h2⟩ | h1
      · have h3 : 0 ≤ e j n - d j n := by
          have h4 := (hel n).1
          have h5 : q n * (e j n - d j n) ≥ 0 := by linarith
          exact nonneg_of_mul_nonneg_right h5 (hq n)
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (hmu j n).le (by linarith)) h3
      · rw [h1, sub_self, mul_zero, zero_mul]
  have hsafe' : ∀ n, -bef (itree S) (fun i m => e i m - d i m) j n
      ≤ yF q d (W.y c z) j n := by
    intro n
    rcases hp : (itree S).par n with _ | m
    · have h1 := hyD j n
      simp only [yF, bef, hp] at h1 ⊢
      linarith
    · simp only [yF, bef, hp]
      have h1 : -e j m ≤ s j m / q m := by
        rw [le_div_iff₀ (hq m)]
        have h2 := (hel m).1
        linarith
      have h3 := hsafeD j n
      simp only [bef, hp] at h3
      linarith
  have hc' : ∀ n, 0 < cN (W.house c) (W.r c z)
      (yF q (fun i m => e i m - d i m) (yF q d (W.y c z))) j b n := by
    intro n
    rw [yF_sub]
    exact hpc n
  have key := loan_bound (E := W.house c) (j := j) (σ := W.σ j) (r := W.r c z) (q := q)
    (y := yF q d (W.y c z)) (y' := yF q d (W.y c z)) (a := a j) (b := b)
    (d := fun i n => e i n - d i n)
    rfl (hb.σ_gt_one j) (hπ j) (mul_nonneg (hb.x0_nonneg j) hb.reg.K0_pos.le)
    (sub_nonneg.mpr hb.reg.δ_le_one) hr0 (hyD j) (hlim j) (hpos j)
    (fun b hbl hbp ε hε => by
      filter_upwards [hbest0 j b hbl hbp ε hε] with N hN
      rwa [val_eq_dsum j hbp, val_eq_dsum j (hpos j)] at hN)
    hQj hbl hprice hsafe' hc' N
  have hzero : dsum N (fun n => (W.house c).π j n
      * cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n ^ (-W.σ j)
      * (yF q d (W.y c z) j n - yF q d (W.y c z) j n)) = 0 := by
    simp [dsum]
  rw [hzero, yF_sub] at key
  linarith

/-- **A traded allocation with quiet ballots is a vote equilibrium (PROVED).**
All hypotheses of `trade_supports_alloc`, and no ballot moves anybody's income. -/
theorem trade_supports_quiet [Nonempty S] [DecidableEq S] {lbar : ℝ} {k : ℕ}
    (hb : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (hz : ∀ n, 0 < z n 0)
    (hq : ∀ n, 0 < q n) (hsafe : Safe W s c q z) (hsafeD : SafeD W s c q z d)
    (hlim : ∀ j, Limits (W.house c) j (a j)) (hloans : ∀ j, LoanPlan W s q d j)
    (hpos : ∀ j n, 0 < cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n)
    (hyD : ∀ j n, 0 ≤ yF q d (W.y c z) j n)
    (hr0 : ∀ n, 0 ≤ W.r c z n)
    (hbest0 : ∀ j (b : IHist S → ℝ), Limits (W.house c) j b →
      (∀ n, 0 < cN (W.house c) (W.r c z) (yF q d (W.y c z)) j b n) → ∀ ε > 0,
      ∀ᶠ N in atTop, valN (W.at c z (yF q d (W.y c z))) 0 j b N
        ≤ valN (W.at c z (yF q d (W.y c z))) 0 j (a j) N + ε)
    (hQ : ∀ j, ∃ Q, Tendsto (fun N => dsum N fun n => (W.house c).π j n
      * cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n ^ (1 - W.σ j))
      atTop (𝓝 Q))
    (hworth : ∀ j n, W.kap n ≠ 0 →
      (worthX W c q z a d j n ≤ q n ∧ q n * d j n = -s j n)
        ∨ worthX W c q z a d j n = q n)
    (hclear : ∀ n, z n 0 = ∑ j, a j n) (hloans_clear : ∀ n, ∑ j, d j n = 0)
    (hbuild : ∀ n, z n 1 = capOut (W.full c) plain z n)
    (hsplit : ∀ n, z n 2 ∈ Set.Icc (W.lo n) (W.hi n))
    (hshare : ∀ n, z n 3 ∈ Set.Icc (0 : ℝ) 1)
    (h1 : ∀ n, ∀ τ ∈ Set.Icc (W.lo n) (W.hi n),
      ySplit (W.full c) plain z a n τ = W.y c z)
    (h2 : ∀ n, ∀ θ ∈ Set.Icc (0 : ℝ) 1, yInv (W.full c) plain z a n θ = W.y c z) :
    VoteEqX W s c q z a d :=
  quiet_votes hb hz
    (trade_supports_alloc hb ho hq hsafe hsafeD hlim hloans hpos hyD hr0 hbest0 hQ
      hworth hclear hloans_clear hbuild hsplit hshare) h1 h2

/-- With no loans, `worthX` is the `worth` of `price_supports`. That theorem is the
zero-trade case: the price is at least what a safe unit is worth to each household,
and just that for who may owe, and nobody trades. Somebody owing needs the other
case of `trade_supports_alloc`, worth below the price at the borrower limit, or
worth equal to the price with a loan that is not zero. -/
theorem worthX_zero (j : I) (n : IHist S) :
    worthX W c q z a (fun _ _ => 0) j n = worth W c z a j n := by
  unfold worthX muX worth
  rw [yF_none]
  rfl

/-- **NEGATIVE: with the limit zero nobody trades (PROVED).** -/
theorem limit_zero_no_trade (h : AllocX W (fun _ _ => 0) c q z a d) : d = fun _ _ => 0 := by
  funext j n
  exact limit_zero h j n

/-- **NEGATIVE: a differing return is not a fixed payment (PROVED).** If claims
bring `r₁` at one shock and `r₂ ≠ r₁` at another, no fixed payment equals what a
loan of claims `x ≠ 0` pays at both. -/
theorem return_differ_NEGATIVE {r₁ r₂ x : ℝ} (hr : r₁ ≠ r₂) (hx : x ≠ 0) :
    ¬ ∃ d : ℝ, d = r₁ * x ∧ d = r₂ * x :=
  differ_NEGATIVE hr hx

end Support

/-! ## Best plans in claims, from the Euler bracket -/

section Euler

variable {S : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
variable [Fintype S] {W : VInf S I κ J} {s : I → IHist S → ℝ} {c : ℝ}
  {z : Plan (IHist S)} {a : I → IHist S → ℝ}

/-- **A claims plan at its Euler bracket is best (PROVED).** The return is the same
`R` at every node. At each node the bracket `R * ∑ t, muC (ich n t) - muC n`,
times any change of claims within the limit, is at most zero: the bracket is zero
for a household inside its limit, and at most zero for a household at its borrower
limit, whose change of claims can only go up. The terminal term vanishes. Then the
plan catches up with every rival plan within the limit. -/
theorem claims_best_of_euler [Nonempty S] {lbar : ℝ} {k : ℕ} {R : ℝ}
    (hb : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hr : ∀ n, W.r c z n = R)
    (hpos : ∀ j n, 0 < cN (W.house c) (W.r c z) (W.y c z) j (a j) n)
    (heuler : ∀ j n (b : ℝ), -s j n ≤ b →
      (R * (∑ t, muC W c z a j (ich n t)) - muC W c z a j n) * (b - a j n) ≤ 0)
    (hterm : ∀ j, Tendsto (fun N => dat N fun n => muC W c z a j n * (a j n + s j n))
      atTop (𝓝 0)) :
    ∀ j (b : IHist S → ℝ), Limits (W.house c) j (fun n => b n + s j n) →
      (∀ n, 0 < cN (W.house c) (W.r c z) (W.y c z) j b n) → ∀ ε > 0,
      ∀ᶠ N in atTop, valN (W.at c z (W.y c z)) 0 j b N
        ≤ valN (W.at c z (W.y c z)) 0 j (a j) N + ε := by
  intro j b hbnd hpc ε hε
  have hπ : ∀ n, 0 < (W.house c).π j n := fun n =>
    mul_pos (pow_pos (hb.reg.β_pos j) _) (ho.pr_pos n)
  have hmu : ∀ n, 0 < muC W c z a j n := fun n =>
    mul_pos (hπ n) (Real.rpow_pos_of_pos (hpos j n) _)
  have hbnd' : ∀ n, -s j n ≤ b n := fun n => by
    have := (hbnd n).1
    linarith
  obtain ⟨M0, hM0⟩ := eventually_atTop.1 ((hterm j).eventually (gt_mem_nhds hε))
  refine eventually_atTop.2 ⟨M0 + 1, fun N hN => ?_⟩
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have htermM : dat M (fun n => muC W c z a j n * (a j n + s j n)) < ε := hM0 M (by omega)
  rw [val_eq_dsum j hpc, val_eq_dsum j (hpos j)]
  set diff : IHist S → ℝ := fun n => b n - a j n with hdiff
  have hsuper : dsum (M + 1) (fun n => (W.house c).π j n
        * crraUtility (W.σ j) (cN (W.house c) (W.r c z) (W.y c z) j b n))
      ≤ dsum (M + 1) (fun n => (W.house c).π j n
          * crraUtility (W.σ j) (cN (W.house c) (W.r c z) (W.y c z) j (a j) n))
        + dsum (M + 1) (fun n => muC W c z a j n
          * (cN (W.house c) (W.r c z) (W.y c z) j b n
            - cN (W.house c) (W.r c z) (W.y c z) j (a j) n)) := by
    have hadd : ∀ f g : IHist S → ℝ, dsum (M + 1) (fun n => f n + g n)
        = dsum (M + 1) f + dsum (M + 1) g := fun f g => by
      unfold dsum; simp only [sum_add_distrib]
    rw [← hadd]
    refine dsum_mono' (fun n => ?_) (M + 1)
    have g := (crra_supergradient_general (by linarith [hb.σ_gt_one j] : (0 : ℝ) < W.σ j)
      (hb.σ_gt_one j).ne' (hpos j n)).2 _ (hpc n)
    have g2 := mul_le_mul_of_nonneg_left g (hπ n).le
    unfold muC
    linarith
  have hcdiff : ∀ n, cN (W.house c) (W.r c z) (W.y c z) j b n
        - cN (W.house c) (W.r c z) (W.y c z) j (a j) n
      = R * bef (itree S) (fun _ m => diff m) j n - diff n := by
    intro n
    have hain : ain (W.house c) j b n - ain (W.house c) j (a j) n
        = bef (itree S) (fun _ m => diff m) j n := by
      unfold ain bef
      rw [show (W.house c).tr.par n = (itree S).par n from rfl]
      rcases (itree S).par n with _ | m <;> simp [hdiff]
    unfold cN
    rw [hr n]
    simp only [hdiff] at hain ⊢
    linear_combination R * hain
  have htele : dsum (M + 1) (fun n => muC W c z a j n
        * (cN (W.house c) (W.r c z) (W.y c z) j b n
          - cN (W.house c) (W.r c z) (W.y c z) j (a j) n))
      = dsum M (fun n => (R * (∑ t, muC W c z a j (ich n t)) - muC W c z a j n) * diff n)
        - dat M (fun n => muC W c z a j n * diff n) := by
    have hsub : ∀ (N : ℕ) (f g : IHist S → ℝ), dsum N (fun n => f n - g n)
        = dsum N f - dsum N g := fun N f g => by
      unfold dsum; simp only [sum_sub_distrib]
    have hmul : ∀ (N : ℕ) (f : IHist S → ℝ), dsum N (fun n => R * f n)
        = R * dsum N f := fun N f => by
      unfold dsum
      rw [Finset.mul_sum]
      exact sum_congr rfl fun t _ => by rw [Finset.mul_sum]
    have e1 : dsum (M + 1) (fun n => muC W c z a j n
          * (cN (W.house c) (W.r c z) (W.y c z) j b n
            - cN (W.house c) (W.r c z) (W.y c z) j (a j) n))
        = R * dsum (M + 1) (fun n => muC W c z a j n
            * bef (itree S) (fun _ m => diff m) j n)
          - dsum (M + 1) (fun n => muC W c z a j n * diff n) := by
      rw [show (fun n => muC W c z a j n
            * (cN (W.house c) (W.r c z) (W.y c z) j b n
              - cN (W.house c) (W.r c z) (W.y c z) j (a j) n))
          = fun n => R * (muC W c z a j n * bef (itree S) (fun _ m => diff m) j n)
            - muC W c z a j n * diff n from
        funext fun n => by rw [hcdiff n]; ring, hsub, hmul]
    have e2 := due_sum (j := j) (muC W c z a j) (fun _ m => diff m) M
    have e3 : dsum (M + 1) (fun n => muC W c z a j n * diff n)
        = dsum M (fun n => muC W c z a j n * diff n)
          + dat M (fun n => muC W c z a j n * diff n) := by
      rw [dsum_eq, dsum_eq, sum_range_succ]
    have e4 : dsum M (fun n => (R * (∑ t, muC W c z a j (ich n t))
          - muC W c z a j n) * diff n)
        = R * dsum M (fun n => (∑ t, muC W c z a j (ich n t)) * diff n)
          - dsum M (fun n => muC W c z a j n * diff n) := by
      rw [show (fun n => (R * (∑ t, muC W c z a j (ich n t)) - muC W c z a j n) * diff n)
          = fun n => R * ((∑ t, muC W c z a j (ich n t)) * diff n)
            - muC W c z a j n * diff n from funext fun n => by ring, hsub, hmul]
    linear_combination e1 + R * e2 - e3 - e4
  have hbracket : dsum M (fun n => (R * (∑ t, muC W c z a j (ich n t))
      - muC W c z a j n) * diff n) ≤ 0 := by
    unfold dsum
    refine sum_nonpos fun t _ => sum_nonpos fun h _ => ?_
    exact heuler j ⟨t, h⟩ (b ⟨t, h⟩) (hbnd' ⟨t, h⟩)
  have hdat : -dat M (fun n => muC W c z a j n * diff n)
      ≤ dat M (fun n => muC W c z a j n * (a j n + s j n)) := by
    unfold dat
    rw [← sum_neg_distrib]
    refine sum_le_sum fun h _ => ?_
    have h1 := mul_le_mul_of_nonneg_left
      (show a j ⟨M, h⟩ - b ⟨M, h⟩ ≤ a j ⟨M, h⟩ + s j ⟨M, h⟩ by
        linarith [hbnd' ⟨M, h⟩]) (hmu ⟨M, h⟩).le
    simp only [hdiff]
    linarith
  linarith [hsuper, htele, hbracket, hdat, htermM]

end Euler

/-! ## The yearly economy with a shock at the second date -/

section Witness

/-- The first shock in a history, `false` at the root. -/
def good (n : IHist Bool) : Bool :=
  if h : 0 < n.1 then n.2 ⟨0, h⟩ else false

theorem good_ich (n : IHist Bool) (t : Bool) :
    good (ich n t) = if n.1 = 0 then t else good n := by
  unfold good ich
  by_cases h : n.1 = 0
  · rw [ite_eq_left h, dite_eq_left (by omega : 0 < n.1 + 1)]
    obtain ⟨k, v⟩ := n
    simp only at h
    subst h
    exact Fin.snoc_last (α := fun _ => Bool) t v
  · rw [ite_eq_right h, dite_eq_left (by omega : 0 < n.1 + 1), dite_eq_left (Nat.pos_of_ne_zero h)]
    obtain ⟨k, v⟩ := n
    cases k with
    | zero => exact absurd rfl h
    | succ k =>
      show Fin.snoc (α := fun _ => Bool) v t ⟨0, Nat.zero_lt_succ _⟩
          = v ⟨0, Nat.zero_lt_succ k⟩
      rw [show (⟨0, Nat.zero_lt_succ _⟩ : Fin (k + 1 + 1))
          = Fin.castSucc ⟨0, Nat.zero_lt_succ k⟩ from Fin.ext rfl]
      exact Fin.snoc_castSucc (α := fun _ => Bool) t v ⟨0, Nat.zero_lt_succ k⟩

theorem exists_ich {n : IHist Bool} (h : 0 < n.1) : ∃ m t, n = ich m t := by
  obtain ⟨t, v⟩ := n
  cases t with
  | zero => simp at h
  | succ t =>
    exact ⟨⟨t, Fin.init v⟩, v (Fin.last t),
      Sigma.ext rfl (heq_of_eq (Fin.snoc_init_self (α := fun _ => Bool) v).symm)⟩

/-- Labour parts. A quarter for the worker at the first date, `2/5` or `3/5` at
the second date by the shock, a half each from then on. -/
noncomputable def shockLab (j : Fin 2) (n : IHist Bool) : ℝ :=
  if n.1 = 0 then ![3 / 4, 1 / 4] j
  else if n.1 = 1 then (if good n then ![2 / 5, 3 / 5] j else ![3 / 5, 2 / 5] j)
  else 1 / 2

/-- The yearly primitives, with patience `24/25` and `47/50`. -/
noncomputable def shockP (K q : ℝ) : CanonicalPrimitives (Fin 2) (Fin 1) (Fin 1) :=
  { restP K q with β := ![24 / 25, 47 / 50] }

/-- The yearly economy on the shock tree. The levy is `1/100` with one split,
financing is open, each shock has chance a half, and the first household holds
all first claims. -/
noncomputable def shockW (K q : ℝ) : VInf Bool (Fin 2) (Fin 1) (Fin 1) :=
  { twinD q 0 0 0 with
    P := shockP K q, prod := fixedL (shockP K q), x0 := ![1, 0]
    lam := fun _ => 1 / 100, kap := fun _ => 1, pr := fun n => (1 / 2) ^ n.1
    lq := 1 / 2, lab := shockLab
    keep :=
      { lq_pos := by norm_num
        lq_le := by norm_num
        lab_low := fun j n => by
          show 1 / 2 * (1 / 2 : ℝ) ≤ shockLab j n
          unfold shockLab
          split_ifs <;> fin_cases j <;> norm_num
        lab_sum := fun _ n => by
          unfold shockLab
          split_ifs <;> norm_num [Fin.sum_univ_two]
        lab_shut := fun _ _ _ h0 _ => absurd h0 one_ne_zero
        lo_ge := fun _ => le_rfl
        lo_le := fun h _ => h
        hi_le := fun _ => le_rfl
        quota := fun h _ => h
        cont := fun h _ j => h j } }

theorem shockP_regular {K q : ℝ} (hK : 0 < K) (hq : 0 < q) : Regular (shockP K q) :=
  { restP_regular hK hq with
    β_pos := fun j => by fin_cases j <;> norm_num [shockP] }

theorem shockW_base {K q : ℝ} (hK : 0 < K) (hq : 0 < q) :
    VoteBase (shockW K q).toVData (1 / 50) :=
  { twinD_base (q := q) (lo := 0) (hi := 0) (d := 0) hq le_rfl le_rfl zero_le_one le_rfl
      one_pos with
    reg := shockP_regular hK hq
    mreg := fixedL_reg (shockP_regular hK hq) (by norm_num [shockP, restP, twinP, scarceP, ordP])
    top := fixedL_top (shockP_regular hK hq) (by norm_num [shockP, restP, twinP, scarceP, ordP])
    β_lt_one := fun j => by
      show (shockP K q).β j < 1
      fin_cases j <;> norm_num [shockP]
    able := fun _ => Or.inl (by show (0 : ℝ) < 1 / 2; norm_num)
    x0_nonneg := fun j => by
      show 0 ≤ (![1, 0] : Fin 2 → ℝ) j
      fin_cases j <;> norm_num
    x0_sum := by show ∑ j, (![1, 0] : Fin 2 → ℝ) j = 1; rw [Fin.sum_univ_two]; simp }

theorem shockW_ok (K q : ℝ) : InfOK (shockW K q) (1 / 50) 0 where
  lam_nonneg := fun _ => by show (0 : ℝ) ≤ 1 / 100; norm_num
  lam_le := fun _ => by show (1 / 100 : ℝ) ≤ 1 / 50; norm_num
  open_or := fun _ => Or.inr rfl
  rows := fun n => by rw [row_eq]; simp [shockW]
  pr_pos := fun n => by show 0 < (1 / 2 : ℝ) ^ n.1; positivity
  pr_root := fun _ => rfl
  pr_sum := fun n => by
    show (∑ t : Bool, (1 / 2 : ℝ) ^ (ich n t).1) = (1 / 2) ^ n.1
    rw [Fintype.sum_bool]
    show (1 / 2 : ℝ) ^ (n.1 + 1) + (1 / 2) ^ (n.1 + 1) = (1 / 2) ^ n.1
    rw [pow_succ]
    ring

/-- Capital, capacity, split and share that do not move. -/
def stillB (K C : ℝ) : Plan (IHist Bool) := fun _ => ![K, C, 0, 0]

/-- Prices, incomes and ballots of the shock economy at rest. The return is
`25/24` at every node, so it is known one date ahead. All wages are
`w = 61/100` of output. -/
theorem shock_facts {K q : ℝ} (hK : 0 < K) (hq : 0 < q)
    (hD : (fixedL (restP K q)).D K = q)
    (hR : 24 / 25 * (33 / 100 * (fixedL (restP K q)).Y q K / K + 23 / 25) = 1) :
    let z := stillB K (capTot (shockW K q).P)
    let w := 61 / 100 * (fixedL (shockP K q)).Y q K
    (∀ n, kN ((shockW K q).full q) plain z n = K)
      ∧ (∀ n, (shockW K q).r q z n = 25 / 24)
      ∧ (∀ j n, (shockW K q).y q z j n = shockLab j n * w)
      ∧ (∀ n, capOut ((shockW K q).full q) plain z n = capTot (shockW K q).P)
      ∧ ∀ (a : Fin 2 → IHist Bool → ℝ) n θ,
          yInv ((shockW K q).full q) plain z a n θ = (shockW K q).y q z := by
  intro z w
  have hb := shockW_base hK hq
  have hcq : capTot (shockW K q).P = q := by show ∑ _j : Fin 1, q = q; simp
  have eα : ((shockW K q).full q).prod.α = 33 / 100 := by
    show (shockP K q).α = 33 / 100
    norm_num [shockP, restP, twinP, scarceP, ordP]
  have eδ : ((shockW K q).full q).P.δ = 2 / 25 := by
    show (shockP K q).δ = 2 / 25
    norm_num [shockP, restP, twinP, scarceP, ordP]
  have eω : ((shockW K q).full q).prod.ω = 62 / 100 := by
    show 1 - (shockP K q).α - (shockP K q).γ = 62 / 100
    norm_num [shockP, restP, twinP, scarceP, ordP]
  have hY : ((shockW K q).full q).prod.Y q K = (fixedL (restP K q)).Y q K := rfl
  have hY2 : ((shockW K q).full q).prod.Y q K = (fixedL (shockP K q)).Y q K := rfl
  have hD' : (shockW K q).prod.D K ≤ capTot (shockP K q) := by
    show (fixedL (shockP K q)).D K ≤ capTot (shockP K q)
    rw [show capTot (shockP K q) = q from hcq]
    have h1 : (fixedL (shockP K q)).D K = (fixedL (restP K q)).D K := rfl
    rw [h1, hD]
  have eK : ∀ n, kN ((shockW K q).full q) plain z n = K := fun n => by
    unfold kN
    rcases ((shockW K q).full q).tr.par n with _ | m <;> rfl
  have eC : ∀ n, cap ((shockW K q).full q) z n = capTot (shockW K q).P := fun n => by
    unfold cap
    rcases ((shockW K q).full q).tr.par n with _ | m <;> rfl
  have ern : ∀ n, rnN ((shockW K q).full q) plain z n = 0 := fun n => by
    unfold rnN
    rw [eK, eC]
    have hC : 0 < capTot (shockP K q) := by
      rw [show capTot (shockP K q) = q from hcq]
      exact hq
    show (shockW K q).prod.rn (capTot (shockP K q)) K = 0
    have hnn : 0 ≤ (shockW K q).prod.rn (capTot (shockP K q)) K :=
      hb.mreg.rn_nonneg hC hK
    have hiff : 0 < (shockW K q).prod.rn (capTot (shockP K q)) K
        ↔ capTot (shockP K q) < (shockW K q).prod.D K :=
      hb.mreg.rn_pos_iff hC hK
    refine le_antisymm (not_lt.1 fun h' => ?_) hnn
    exact absurd (hiff.1 h') (not_lt.2 hD')
  have ebase : ∀ n, baseN ((shockW K q).full q) z n = 0 := fun n => by
    unfold baseN
    rw [eC, show ((shockW K q).full q).dc = 0 from rfl,
      show ((shockW K q).full q).cl n = q from rfl, ← hcq]
    simp
  have etop : ∀ n, topN ((shockW K q).full q) plain z n = 0 := fun n => by
    unfold topN
    rw [ern]
    exact min_eq_left (mul_nonneg hb.bc_pos.le (le_max_left _ _))
  have esp : ∀ n θ, spN ((shockW K q).full q) plain z n θ = 0 := fun n θ => by
    unfold spN
    rw [ebase, etop]
    split_ifs <;> ring
  have ei : ∀ n, iN ((shockW K q).full q) plain z n = 0 := fun n => esp n _
  refine ⟨eK, fun n => ?_, fun j n => ?_, fun n => ?_, fun a n θ => ?_⟩
  · show capI ((shockW K q).full q) plain z n / kN ((shockW K q).full q) plain z n = 25 / 24
    unfold capI yN
    rw [ern, ei, eK, eC, hcq, show z n 2 = 0 from rfl,
      show ((shockW K q).full q).lam n = 1 / 100 from rfl, eα, eδ, hY]
    have hK' : K ≠ 0 := hK.ne'
    have hR2 : 24 / 25 * (33 / 100 * (fixedL (restP K q)).Y q K + 23 / 25 * K) = K := by
      have h1 := congrArg (· * K) hR
      field_simp at h1
      linarith [h1]
    field_simp
    linarith [hR2]
  · show shockLab j n * wgN ((shockW K q).full q) plain z n = shockLab j n * w
    congr 1
    unfold wgN yN
    rw [eK, eC, hcq, show z n 2 = 0 from rfl,
      show ((shockW K q).full q).lam n = 1 / 100 from rfl, eω, hY2]
    ring
  · unfold capOut
    rw [ite_eq_left (inner_full n), ei, eC]
    show (1 - ((shockW K q).full q).dc) * capTot (shockW K q).P + 0 / ((shockW K q).full q).bc
      = capTot (shockW K q).P
    rw [show ((shockW K q).full q).dc = 0 from rfl]
    simp
  · funext i m
    unfold yInv
    have e1 : capTh ((shockW K q).full q) plain z n θ
        = capTh ((shockW K q).full q) plain z n (z n 3) := by
      unfold capTh
      rw [esp, esp]
    rw [ei, esp, e1, sub_self, sub_self, mul_zero, ite_self, ite_self, add_zero, add_zero]
    rfl

/-- The debt at which the lender's Euler equation holds at the root. Below
`6w/25` a safe unit is worth more than `24/25` to the lender, by convexity of
`1 / c ^ 2` across the two shocks. At `241w/1000` it is worth less. -/
theorem debt_level {K w : ℝ} (hK : 0 ≤ K) (hw : 0 < w) :
    ∃ D, 6 * w / 25 ≤ D ∧ D ≤ 241 * w / 1000 ∧
      1 / (K / 24 + 3 * w / 4 - D) ^ 2
        = (1 / 2) * (1 / (K / 24 + 63 * w / 125 + D / 24) ^ 2
          + 1 / (K / 24 + 62 * w / 125 + D / 24) ^ 2) := by
  set f : ℝ → ℝ := fun D => (1 / 2) * (1 / (K / 24 + 63 * w / 125 + D / 24) ^ 2
    + 1 / (K / 24 + 62 * w / 125 + D / 24) ^ 2) - 1 / (K / 24 + 3 * w / 4 - D) ^ 2 with hf
  have hpos : ∀ D ∈ Set.Icc (6 * w / 25) (241 * w / 1000),
      0 < K / 24 + 3 * w / 4 - D ∧ 0 < K / 24 + 63 * w / 125 + D / 24
        ∧ 0 < K / 24 + 62 * w / 125 + D / 24 := fun D hD => by
    refine ⟨by linarith [hD.2], by linarith [hD.1], by linarith [hD.1]⟩
  have hcont : ContinuousOn f (Set.Icc (6 * w / 25) (241 * w / 1000)) := by
    rw [hf]
    refine ContinuousOn.sub (ContinuousOn.mul continuousOn_const
      (ContinuousOn.add ?_ ?_)) ?_
    · exact ContinuousOn.div continuousOn_const
        (ContinuousOn.pow (by fun_prop) 2)
        (fun D hD => pow_ne_zero 2 (hpos D hD).2.1.ne')
    · exact ContinuousOn.div continuousOn_const
        (ContinuousOn.pow (by fun_prop) 2)
        (fun D hD => pow_ne_zero 2 (hpos D hD).2.2.ne')
    · exact ContinuousOn.div continuousOn_const
        (ContinuousOn.pow (by fun_prop) 2)
        (fun D hD => pow_ne_zero 2 (hpos D hD).1.ne')
  have hfa : 0 < f (6 * w / 25) := by
    set A : ℝ := K / 24 + 51 * w / 100 with hA_def
    set u : ℝ := w / 250 with hu_def
    have hA : 51 * w / 100 ≤ A := by rw [hA_def]; linarith
    have hu : 0 < u := by rw [hu_def]; linarith
    have hAu : u < A := by rw [hu_def]; linarith
    have e1 : K / 24 + 63 * w / 125 + 6 * w / 25 / 24 = A + u := by
      rw [hA_def, hu_def]; ring
    have e2 : K / 24 + 62 * w / 125 + 6 * w / 25 / 24 = A - u := by
      rw [hA_def, hu_def]; ring
    have e3 : K / 24 + 3 * w / 4 - 6 * w / 25 = A := by
      rw [hA_def]; ring
    have hid : f (6 * w / 25)
        = u ^ 2 * (3 * A ^ 2 - u ^ 2) / (A ^ 2 * (A - u) ^ 2 * (A + u) ^ 2) := by
      rw [hf]
      simp only
      rw [e1, e2, e3]
      have hA0 : A ≠ 0 := by linarith
      have h1 : A - u ≠ 0 := by linarith
      have h2 : A + u ≠ 0 := by linarith
      field_simp
      ring
    rw [hid]
    refine div_pos (mul_pos (by positivity) ?_) (by positivity)
    nlinarith [hA, hu, hw]
  have hfb : f (241 * w / 1000) < 0 := by
    set B : ℝ := K / 24 + 12241 * w / 24000 with hB_def
    set u : ℝ := w / 250 with hu_def
    have hB : w / 2 ≤ B := by rw [hB_def]; linarith
    have hu : 0 < u := by rw [hu_def]; linarith
    have hBu : u < B := by rw [hu_def]; linarith
    have e1 : K / 24 + 63 * w / 125 + 241 * w / 1000 / 24 = B + u := by
      rw [hB_def, hu_def]; ring
    have e2 : K / 24 + 62 * w / 125 + 241 * w / 1000 / 24 = B - u := by
      rw [hB_def, hu_def]; ring
    have e3 : K / 24 + 3 * w / 4 - 241 * w / 1000 = B - w / 960 := by
      rw [hB_def]; ring
    have hid : f (241 * w / 1000)
        = ((B ^ 2 + u ^ 2) * (B - w / 960) ^ 2 - (B ^ 2 - u ^ 2) ^ 2)
          / ((B ^ 2 - u ^ 2) ^ 2 * (B - w / 960) ^ 2) := by
      rw [hf]
      simp only
      rw [e1, e2, e3]
      have h1 : B - u ≠ 0 := by linarith
      have h2 : B + u ≠ 0 := by linarith
      have h3 : B - w / 960 ≠ 0 := by linarith
      have h4 : B ^ 2 - u ^ 2 ≠ 0 := by
        have : (0 : ℝ) < B ^ 2 - u ^ 2 := by nlinarith [hBu, hu, hB, hw]
        exact this.ne'
      have h5 : (B - u) ^ 2 ≠ 0 := pow_ne_zero 2 h1
      have h6 : (B + u) ^ 2 ≠ 0 := pow_ne_zero 2 h2
      have h7 : (B - w / 960) ^ 2 ≠ 0 := pow_ne_zero 2 h3
      have h8 : (B ^ 2 - u ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 h4
      have hsum : (1 / 2 : ℝ) * (1 / (B + u) ^ 2 + 1 / (B - u) ^ 2)
          = (B ^ 2 + u ^ 2) / (B ^ 2 - u ^ 2) ^ 2 := by
        rw [div_add_div _ _ h6 h5, ← mul_div_assoc,
          div_eq_div_iff (mul_ne_zero h6 h5) h8]
        ring
      rw [hsum, div_sub_div _ _ h8 h7]
      congr 1
      ring
    rw [hid]
    refine div_neg_of_neg_of_pos ?_ (mul_pos
      (pow_pos (by nlinarith [hBu, hu, hB, hw] : (0:ℝ) < B ^ 2 - u ^ 2) 2)
      (pow_pos (by linarith : (0:ℝ) < B - w / 960) 2))
    have hpoly : (B ^ 2 - u ^ 2) ^ 2 - (B ^ 2 + u ^ 2) * (B - w / 960) ^ 2
        = B ^ 3 * w / 480 - 28273 * B ^ 2 * w ^ 2 / 576000000
          + B * w ^ 3 / 30000000 + 8591 * w ^ 4 / 36000000000000 := by
      rw [hu_def]
      ring
    have hpos' : 0 < (B ^ 2 - u ^ 2) ^ 2 - (B ^ 2 + u ^ 2) * (B - w / 960) ^ 2 := by
      rw [hpoly]
      have hBpos : 0 < B := by linarith
      have hbound : 28273 * B ^ 2 * w ^ 2 / 576000000 ≤ B ^ 3 * w / 960 := by
        rw [div_le_iff₀ (by norm_num : (0:ℝ) < 576000000)]
        have h1 : B ^ 2 * w * w ≤ B ^ 2 * w * (2 * B) :=
          mul_le_mul_of_nonneg_left (by linarith : w ≤ 2 * B)
            (mul_nonneg (sq_nonneg B) hw.le)
        have h2 : 0 ≤ B ^ 3 * w := by positivity
        linarith [h1, h2]
      have hmain : 0 < B ^ 3 * w / 960 := by positivity
      have hrest : 0 < B * w ^ 3 / 30000000 + 8591 * w ^ 4 / 36000000000000 := by
        positivity
      linarith [hbound, hmain, hrest]
    linarith
  obtain ⟨D, hD, hfD⟩ := intermediate_value_Icc' (by linarith : 6 * w / 25 ≤ 241 * w / 1000)
    hcont ⟨hfb.le, hfa.le⟩
  refine ⟨D, hD.1, hD.2, ?_⟩
  have : f D = 0 := hfD
  rw [hf] at this
  simp only at this
  linarith

/-- What the worker holds in claims. It owes `D` at the first date. After the
good shock it owes `D - 12w/125`, after the bad shock `D + 12w/125`, and then
the same at every later date in that branch. -/
noncomputable def debtClaims (w D : ℝ) (n : IHist Bool) : ℝ :=
  if n.1 = 0 then -D else if good n then 12 * w / 125 - D else -12 * w / 125 - D

/-- Claims plans of the two households. They sum to `K` at every node. -/
noncomputable def shockClaims (K w D : ℝ) (j : Fin 2) (n : IHist Bool) : ℝ :=
  if j = 1 then debtClaims w D n else K - debtClaims w D n

/-- Borrower limits. The worker's limit is exactly what it owes, node by node.
The lender may not borrow. -/
noncomputable def shockLimits (w D : ℝ) (j : Fin 2) (n : IHist Bool) : ℝ :=
  if j = 1 then -debtClaims w D n else 0

/-- **Witness: somebody owes at a fixed interest, with real shocks (PROVED).**
Yearly numbers. Patience differs, `24/25` against `47/50`. The worker earns a
quarter of all wages at the first date, `2/5` after the bad shock and `3/5`
after the good shock at the second date, and a half from then on. The return
on claims is `25/24` at every node, known one date ahead. At the fixed price
`24/25` the worker owes at every node and is at its borrower limit there, with
a safe unit worth no more than the price to it. The lender lends at every node
and a safe unit is worth exactly the price to it. This is a vote equilibrium
with no last date. The votes are quiet. A return that differs by shock is not
shown, and remains OPEN. -/
theorem fixed_shocks_witness :
    ∃ (K q c w D : ℝ) (z : Plan (IHist Bool)) (a d s : Fin 2 → IHist Bool → ℝ),
      0 < K ∧ 0 < w ∧ 6 * w / 25 ≤ D ∧ D ≤ 241 * w / 1000 ∧
      VoteBase (shockW K q).toVData (1 / 50) ∧ InfOK (shockW K q) (1 / 50) 0 ∧
      (shockW K q).P.β 0 = 24 / 25 ∧ (shockW K q).P.β 1 = 47 / 50 ∧
      VoteEqX (shockW K q) s c (fun _ => 24 / 25) z a d ∧
      (∀ n, d 1 n < 0 ∧ 0 < d 0 n) ∧
      (∀ n t, (shockW K q).r c z (ich n t) = 25 / 24) ∧
      (shockW K q).y c z 1 (ich ⟨0, Fin.elim0⟩ false) = 2 / 5 * w ∧
      (shockW K q).y c z 1 (ich ⟨0, Fin.elim0⟩ true) = 3 / 5 * w ∧
      (∀ n, worthX (shockW K q) c (fun _ => 24 / 25) z a d 0 n = 24 / 25) ∧
      ∀ n, worthX (shockW K q) c (fun _ => 24 / 25) z a d 1 n ≤ 24 / 25
        ∧ (24 / 25) * d 1 n = -s 1 n := by
  obtain ⟨K, q, hK, hq, hDcap, hR⟩ := rest_level
  have hb := shockW_base hK hq
  have ho := shockW_ok K q
  have hcq : capTot (shockW K q).P = q := by show ∑ _j : Fin 1, q = q; simp
  set w : ℝ := 61 / 100 * (fixedL (shockP K q)).Y q K with hw_def
  have hw : 0 < w := by
    refine mul_pos (by norm_num) ?_
    exact hb.mreg.Y_pos (by rw [← hcq]; exact capTot_pos hb.reg) hK
  obtain ⟨D, hD1, hD2, hDeq⟩ := debt_level hK.le hw
  set z : Plan (IHist Bool) := stillB K (capTot (shockW K q).P) with hz_def
  obtain ⟨eK, er, ey, eco, eiv⟩ := shock_facts hK hq hDcap hR
  rw [← hz_def] at eK er ey eco eiv
  rw [← hw_def] at ey
  set p : Fin 2 → IHist Bool → ℝ := shockClaims K w D with hp_def
  set s : Fin 2 → IHist Bool → ℝ := shockLimits w D with hs_def
  have hp1 : ∀ n, p 1 n = debtClaims w D n := fun n => rfl
  have hp0 : ∀ n, p 0 n = K - debtClaims w D n := fun n => rfl
  have hs1 : ∀ n, s 1 n = -debtClaims w D n := fun n => rfl
  have hs0 : ∀ n, s 0 n = 0 := fun n => rfl
  have hdebt_neg : ∀ n, debtClaims w D n < 0 := by
    intro n
    unfold debtClaims
    split_ifs <;> linarith
  have hdebt_low : ∀ n, -D - 12 * w / 125 ≤ debtClaims w D n := by
    intro n
    unfold debtClaims
    split_ifs <;> linarith
  have hβ0 : (shockW K q).P.β 0 = 24 / 25 := rfl
  have hβ1 : (shockW K q).P.β 1 = 47 / 50 := rfl
  -- meals in claims
  have hcons1 : ∀ n, cN ((shockW K q).house q) ((shockW K q).r q z) ((shockW K q).y q z)
        1 (p 1) n
      = if n.1 = 0 then w / 4 + D
        else if good n then 63 * w / 125 - D / 24 else 62 * w / 125 - D / 24 := by
    intro n
    rcases Nat.eq_zero_or_pos n.1 with h0 | h0
    · have hain : ain ((shockW K q).house q) 1 (p 1) n = 0 := by
        unfold ain
        rw [show ((shockW K q).house q).tr.par n = (itree Bool).par n from rfl]
        have hp : (itree Bool).par n = none := by
          obtain ⟨t, v⟩ := n
          cases t with
          | zero => rfl
          | succ t => simp at h0
        rw [hp]
        show (shockW K q).x0 1 * K = 0
        norm_num [shockW]
      unfold cN
      rw [er, ey, hain, hp1]
      unfold shockLab debtClaims
      rw [ite_eq_left h0, ite_eq_left h0, ite_eq_left h0]
      norm_num
      ring
    · obtain ⟨m, t, rfl⟩ := exists_ich h0
      have hain : ain ((shockW K q).house q) 1 (p 1) (ich m t) = p 1 m := by
        unfold ain
        rw [show ((shockW K q).house q).tr.par (ich m t) = (itree Bool).par (ich m t)
          from rfl, show (itree Bool).par (ich m t) = some m from ipar_ich m t]
      unfold cN
      rw [er, ey, hain, hp1, hp1]
      by_cases hm : m.1 = 0
      · have hn : (ich m t).1 = 1 := by show m.1 + 1 = 1; omega
        unfold shockLab debtClaims
        rw [ite_eq_right (by omega : (ich m t).1 ≠ 0), ite_eq_left hn, good_ich, ite_eq_left hm,
          ite_eq_left hm, ite_eq_right (by omega : (ich m t).1 ≠ 0),
          ite_eq_right (by omega : (ich m t).1 ≠ 0)]
        cases t <;> norm_num <;> ring
      · have hn0 : (ich m t).1 ≠ 0 := by show m.1 + 1 ≠ 0; omega
        have hn1 : (ich m t).1 ≠ 1 := by show m.1 + 1 ≠ 1; omega
        unfold shockLab debtClaims
        rw [ite_eq_right hn0, ite_eq_right hn1, good_ich, ite_eq_right hm, ite_eq_right hm, ite_eq_right hn0]
        split_ifs <;> ring
  have hcons0 : ∀ n, cN ((shockW K q).house q) ((shockW K q).r q z) ((shockW K q).y q z)
        0 (p 0) n
      = if n.1 = 0 then K / 24 + 3 * w / 4 - D
        else if good n then K / 24 + 62 * w / 125 + D / 24
        else K / 24 + 63 * w / 125 + D / 24 := by
    intro n
    rcases Nat.eq_zero_or_pos n.1 with h0 | h0
    · have hain : ain ((shockW K q).house q) 0 (p 0) n = K := by
        unfold ain
        rw [show ((shockW K q).house q).tr.par n = (itree Bool).par n from rfl]
        have hp : (itree Bool).par n = none := by
          obtain ⟨t, v⟩ := n
          cases t with
          | zero => rfl
          | succ t => simp at h0
        rw [hp]
        show (shockW K q).x0 0 * K = K
        norm_num [shockW]
      unfold cN
      rw [er, ey, hain, hp0]
      unfold shockLab debtClaims
      rw [ite_eq_left h0, ite_eq_left h0, ite_eq_left h0]
      norm_num
      ring
    · obtain ⟨m, t, rfl⟩ := exists_ich h0
      have hain : ain ((shockW K q).house q) 0 (p 0) (ich m t) = p 0 m := by
        unfold ain
        rw [show ((shockW K q).house q).tr.par (ich m t) = (itree Bool).par (ich m t)
          from rfl, show (itree Bool).par (ich m t) = some m from ipar_ich m t]
      unfold cN
      rw [er, ey, hain, hp0, hp0]
      by_cases hm : m.1 = 0
      · have hn : (ich m t).1 = 1 := by show m.1 + 1 = 1; omega
        unfold shockLab debtClaims
        rw [ite_eq_right (by omega : (ich m t).1 ≠ 0), ite_eq_left hn, good_ich, ite_eq_left hm,
          ite_eq_left hm, ite_eq_right (by omega : (ich m t).1 ≠ 0),
          ite_eq_right (by omega : (ich m t).1 ≠ 0)]
        cases t <;> norm_num <;> ring
      · have hn0 : (ich m t).1 ≠ 0 := by show m.1 + 1 ≠ 0; omega
        have hn1 : (ich m t).1 ≠ 1 := by show m.1 + 1 ≠ 1; omega
        unfold shockLab debtClaims
        rw [ite_eq_right hn0, ite_eq_right hn1, good_ich, ite_eq_right hm, ite_eq_right hm, ite_eq_right hn0]
        split_ifs <;> ring
  have hpos : ∀ j n, 0 < cN ((shockW K q).house q) ((shockW K q).r q z)
      ((shockW K q).y q z) j (p j) n := by
    intro j n
    rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> simp) with rfl | rfl
    · rw [hcons0]
      split_ifs <;> linarith
    · rw [hcons1]
      split_ifs <;> linarith
  -- marginal utility weights in claims
  have hmuC : ∀ j n, muC (shockW K q) q z p j n
      = (shockW K q).P.β j ^ n.1 * (1 / 2) ^ n.1
        * cN ((shockW K q).house q) ((shockW K q).r q z) ((shockW K q).y q z) j (p j) n
          ^ (-2 : ℝ) := by
    intro j n
    unfold muC
    rfl
  have hmu_pos : ∀ j n, 0 < muC (shockW K q) q z p j n := by
    intro j n
    rw [hmuC]
    refine mul_pos (mul_pos (pow_pos ?_ _) (by positivity))
      (Real.rpow_pos_of_pos (hpos j n) _)
    rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> simp) with rfl | rfl
    · rw [hβ0]; norm_num
    · rw [hβ1]; norm_num
  have hcons_child : ∀ j n t, n.1 ≠ 0 →
      cN ((shockW K q).house q) ((shockW K q).r q z) ((shockW K q).y q z) j (p j) (ich n t)
        = cN ((shockW K q).house q) ((shockW K q).r q z) ((shockW K q).y q z) j (p j) n := by
    intro j n t hn
    rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> simp) with rfl | rfl
    · rw [hcons0, hcons0, ite_eq_right hn, ite_eq_right (by show n.1 + 1 ≠ 0; omega),
        good_ich, ite_eq_right hn]
    · rw [hcons1, hcons1, ite_eq_right hn, ite_eq_right (by show n.1 + 1 ≠ 0; omega),
        good_ich, ite_eq_right hn]
  have hsum_child : ∀ j n, n.1 ≠ 0 →
      (∑ t, muC (shockW K q) q z p j (ich n t))
        = (shockW K q).P.β j * muC (shockW K q) q z p j n := by
    intro j n hn
    rw [Fintype.sum_bool, hmuC, hmuC, hmuC, hcons_child j n false hn,
      hcons_child j n true hn]
    show (shockW K q).P.β j ^ (n.1 + 1) * (1 / 2) ^ (n.1 + 1) * _ 
        + (shockW K q).P.β j ^ (n.1 + 1) * (1 / 2) ^ (n.1 + 1) * _
      = (shockW K q).P.β j * ((shockW K q).P.β j ^ n.1 * (1 / 2) ^ n.1 * _)
    rw [pow_succ, pow_succ]
    ring
  -- the Euler bracket, at the root and after it
  have hbracket : ∀ j n,
      25 / 24 * (∑ t, muC (shockW K q) q z p j (ich n t)) - muC (shockW K q) q z p j n ≤ 0
      ∧ (j = 0 → 25 / 24 * (∑ t, muC (shockW K q) q z p j (ich n t))
          - muC (shockW K q) q z p j n = 0) := by
    intro j n
    by_cases hn : n.1 = 0
    · -- root: children are the two branches
      have hroot : ∀ j, muC (shockW K q) q z p j n
          = cN ((shockW K q).house q) ((shockW K q).r q z) ((shockW K q).y q z) j (p j) n
            ^ (-2 : ℝ) := by
        intro j
        rw [hmuC, hn]
        simp only [pow_zero, one_mul]
      have hchild : ∀ j (t : Bool), muC (shockW K q) q z p j (ich n t)
          = (shockW K q).P.β j / 2
            * cN ((shockW K q).house q) ((shockW K q).r q z) ((shockW K q).y q z) j (p j)
                (ich n t) ^ (-2 : ℝ) := by
        intro j t
        rw [hmuC]
        show (shockW K q).P.β j ^ (n.1 + 1) * (1 / 2) ^ (n.1 + 1) * _ = _
        rw [hn]
        norm_num only [pow_one]
        ring
      have hcn : ∀ t : Bool, (ich n t).1 ≠ 0 ∧ good (ich n t) = t := fun t =>
        ⟨by show n.1 + 1 ≠ 0; omega, by rw [good_ich, ite_eq_left hn]⟩
      rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> simp) with rfl | rfl
      · have hcroot : cN ((shockW K q).house q) ((shockW K q).r q z) ((shockW K q).y q z)
            0 (p 0) n = K / 24 + 3 * w / 4 - D := by rw [hcons0, ite_eq_left hn]
        have hcbad : cN ((shockW K q).house q) ((shockW K q).r q z) ((shockW K q).y q z)
            0 (p 0) (ich n false) = K / 24 + 63 * w / 125 + D / 24 := by
          rw [hcons0, ite_eq_right (hcn false).1, ite_eq_right (by rw [(hcn false).2]; simp)]
        have hcgood : cN ((shockW K q).house q) ((shockW K q).r q z) ((shockW K q).y q z)
            0 (p 0) (ich n true) = K / 24 + 62 * w / 125 + D / 24 := by
          rw [hcons0, ite_eq_right (hcn true).1, ite_eq_left (by rw [(hcn true).2])]
        have heq : 25 / 24 * (∑ t, muC (shockW K q) q z p 0 (ich n t))
            - muC (shockW K q) q z p 0 n = 0 := by
          rw [Fintype.sum_bool, hchild, hchild, hroot, hcroot, hcbad, hcgood, hβ0]
          have e1 : ∀ x : ℝ, x ^ (-2 : ℝ) = 1 / x ^ 2 := fun x => by
            rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
            simp [zpow_neg, one_div]
          rw [e1, e1, e1]
          linarith [hDeq]
        exact ⟨heq.le, fun _ => heq⟩
      · have hcroot : cN ((shockW K q).house q) ((shockW K q).r q z) ((shockW K q).y q z)
            1 (p 1) n = w / 4 + D := by rw [hcons1, ite_eq_left hn]
        have hcbad : cN ((shockW K q).house q) ((shockW K q).r q z) ((shockW K q).y q z)
            1 (p 1) (ich n false) = 62 * w / 125 - D / 24 := by
          rw [hcons1, ite_eq_right (hcn false).1, ite_eq_right (by rw [(hcn false).2]; simp)]
        have hcgood : cN ((shockW K q).house q) ((shockW K q).r q z) ((shockW K q).y q z)
            1 (p 1) (ich n true) = 63 * w / 125 - D / 24 := by
          rw [hcons1, ite_eq_right (hcn true).1, ite_eq_left (by rw [(hcn true).2])]
        refine ⟨?_, fun h => absurd h (by norm_num)⟩
        rw [Fintype.sum_bool, hchild, hchild, hroot, hcroot, hcbad, hcgood, hβ1]
        have e1 : ∀ x : ℝ, 0 < x → x ^ (-2 : ℝ) = 1 / x ^ 2 := fun x hx => by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx.le,
            Real.rpow_natCast]
          simp [one_div]
        have hbad_pos : 0 < 62 * w / 125 - D / 24 := by linarith
        have hgood_pos : 0 < 63 * w / 125 - D / 24 := by linarith
        have hroot_pos : 0 < w / 4 + D := by linarith
        rw [e1 _ hbad_pos, e1 _ hgood_pos, e1 _ hroot_pos]
        have hbad_low : 11663 * w / 24000 ≤ 62 * w / 125 - D / 24 := by linarith
        have hgood_low : 11855 * w / 24000 ≤ 63 * w / 125 - D / 24 := by linarith
        have hroot_high : w / 4 + D ≤ 491 * w / 1000 := by linarith
        have h1 : 1 / (62 * w / 125 - D / 24) ^ 2 ≤ 1 / (11663 * w / 24000) ^ 2 :=
          one_div_le_one_div_of_le (by positivity)
            (pow_le_pow_left₀ (by positivity) hbad_low 2)
        have h2 : 1 / (63 * w / 125 - D / 24) ^ 2 ≤ 1 / (11855 * w / 24000) ^ 2 :=
          one_div_le_one_div_of_le (by positivity)
            (pow_le_pow_left₀ (by positivity) hgood_low 2)
        have h3 : 1 / (491 * w / 1000) ^ 2 ≤ 1 / (w / 4 + D) ^ 2 :=
          one_div_le_one_div_of_le (by positivity)
            (pow_le_pow_left₀ hroot_pos.le hroot_high 2)
        have hnum : (25 / 24) * (47 / 50 / 2 * ((24000 / 11663) ^ 2 + (24000 / 11855) ^ 2))
            ≤ (1000 / 491) ^ 2 := by norm_num
        have hscale : (25 / 24) * (47 / 50 / 2
              * (1 / (11663 * w / 24000) ^ 2 + 1 / (11855 * w / 24000) ^ 2))
            ≤ 1 / (491 * w / 1000) ^ 2 := by
          have hw' : w ≠ 0 := hw.ne'
          have eL : (25 / 24) * (47 / 50 / 2
                * (1 / (11663 * w / 24000) ^ 2 + 1 / (11855 * w / 24000) ^ 2))
              = ((25 / 24) * (47 / 100)
                * ((24000 / 11663) ^ 2 + (24000 / 11855) ^ 2)) / w ^ 2 := by
            field_simp
            ring
          have eR : 1 / (491 * w / 1000) ^ 2 = (1000 / 491) ^ 2 / w ^ 2 := by
            field_simp
          rw [eL, eR]
          gcongr
          norm_num
        linarith [h1, h2, h3, hscale]
    · rw [hsum_child j n hn]
      rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> simp) with rfl | rfl
      · have heq : 25 / 24 * ((shockW K q).P.β 0 * muC (shockW K q) q z p 0 n)
            - muC (shockW K q) q z p 0 n = 0 := by rw [hβ0]; ring
        exact ⟨heq.le, fun _ => heq⟩
      · refine ⟨?_, fun h => absurd h (by norm_num)⟩
        rw [hβ1]
        have := hmu_pos 1 n
        linarith
  -- terminal term
  have hterm : ∀ j, Tendsto (fun N => dat N fun n => muC (shockW K q) q z p j n
      * (p j n + s j n)) atTop (𝓝 0) := by
    intro j
    rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> simp) with rfl | rfl
    · -- lender: meals are at least `49w/100`, claims at most `K + D + 12w/125`
      set C : ℝ := (49 * w / 100) ^ (-2 : ℝ) * (K + D + 12 * w / 125) with hC_def
      have hC : 0 ≤ C := by
        refine mul_nonneg (Real.rpow_nonneg (by positivity) _) (by linarith)
      refine squeeze_zero (fun N => ?_) (fun N => ?_)
        (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0 : ℝ) ≤ 24 / 25) (by norm_num)).mul_const C)
      · unfold dat
        refine sum_nonneg fun h _ => mul_nonneg (hmu_pos 0 ⟨N, h⟩).le ?_
        rw [hp0, hs0]
        have := hdebt_neg ⟨N, h⟩
        linarith
      · have hbound : ∀ h : Fin N → Bool,
            muC (shockW K q) q z p 0 ⟨N, h⟩ * (p 0 ⟨N, h⟩ + s 0 ⟨N, h⟩)
              ≤ (24 / 25) ^ N * C * (1 / 2) ^ N := by
          intro h
          have hc_low : 49 * w / 100
              ≤ cN ((shockW K q).house q) ((shockW K q).r q z) ((shockW K q).y q z)
                  0 (p 0) ⟨N, h⟩ := by
            rw [hcons0]
            split_ifs <;> linarith
          have hmu_le : muC (shockW K q) q z p 0 ⟨N, h⟩
              ≤ (24 / 25) ^ N * (1 / 2) ^ N * (49 * w / 100) ^ (-2 : ℝ) := by
            rw [hmuC, hβ0]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Real.rpow_le_rpow_of_nonpos (by positivity) hc_low (by norm_num)
          have hp_le : p 0 ⟨N, h⟩ + s 0 ⟨N, h⟩ ≤ K + D + 12 * w / 125 := by
            rw [hp0, hs0]
            have := hdebt_low ⟨N, h⟩
            linarith
          have hp_nonneg : 0 ≤ p 0 ⟨N, h⟩ + s 0 ⟨N, h⟩ := by
            rw [hp0, hs0]
            have := hdebt_neg ⟨N, h⟩
            linarith
          calc muC (shockW K q) q z p 0 ⟨N, h⟩ * (p 0 ⟨N, h⟩ + s 0 ⟨N, h⟩)
              ≤ ((24 / 25) ^ N * (1 / 2) ^ N * (49 * w / 100) ^ (-2 : ℝ))
                * (K + D + 12 * w / 125) :=
                mul_le_mul hmu_le hp_le hp_nonneg (by positivity)
            _ = (24 / 25) ^ N * C * (1 / 2) ^ N := by rw [hC_def]; ring
        unfold dat
        calc (∑ h : Fin N → Bool, muC (shockW K q) q z p 0 ⟨N, h⟩
              * (p 0 ⟨N, h⟩ + s 0 ⟨N, h⟩))
            ≤ ∑ _h : Fin N → Bool, (24 / 25) ^ N * C * (1 / 2) ^ N :=
              sum_le_sum fun h _ => hbound h
          _ = (24 / 25) ^ N * C := by
              rw [sum_const, card_univ]
              simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
                nsmul_eq_mul]
              rw [show (1 / 2 : ℝ) ^ N = (2 ^ N)⁻¹ by rw [one_div, inv_pow]]
              field_simp
              push_cast
              ring
    · have : (fun N => dat N fun n => muC (shockW K q) q z p 1 n * (p 1 n + s 1 n))
          = fun _ => 0 := by
        funext N
        unfold dat
        refine sum_eq_zero fun h _ => ?_
        show muC (shockW K q) q z p 1 ⟨N, h⟩ * (p 1 ⟨N, h⟩ + s 1 ⟨N, h⟩) = 0
        rw [hp1, hs1]
        simp
      exact this.symm ▸ tendsto_const_nhds
  -- allocation in claims
  have hAllocF : AllocF (shockW K q) s q z p := by
    refine ⟨?_, hpos, ?_, ?_, ?_, ?_, ?_⟩
    · intro j n
      refine ⟨?_, fun hκ => absurd hκ one_ne_zero⟩
      rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> simp) with rfl | rfl
      · show 0 ≤ p 0 n + s 0 n
        rw [hp0, hs0]
        have := hdebt_neg n
        linarith
      · show 0 ≤ p 1 n + s 1 n
        rw [hp1, hs1]
        simp
    · refine claims_best_of_euler hb ho er hpos (fun j n b hbnd => ?_) hterm
      rcases hbracket j n with ⟨h1, h2⟩
      rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> simp) with rfl | rfl
      · rw [h2 rfl]
        simp
      · refine mul_nonpos_of_nonpos_of_nonneg h1 ?_
        rw [hs1] at hbnd
        rw [hp1]
        linarith
    · intro n
      show z n 0 = ∑ j, p j n
      rw [Fin.sum_univ_two, hp0, hp1]
      show K = (K - debtClaims w D n) + debtClaims w D n
      ring
    · intro n
      show z n 1 = capOut ((shockW K q).full q) plain z n
      rw [eco n]
      rfl
    · intro n
      show z n 2 ∈ Set.Icc ((shockW K q).lo n) ((shockW K q).hi n)
      exact ⟨le_rfl, le_rfl⟩
    · intro n
      show z n 3 ∈ Set.Icc (0 : ℝ) 1
      exact ⟨le_rfl, zero_le_one⟩
  -- fixed loans, by `claims_to_fixed`
  set d : Fin 2 → IHist Bool → ℝ :=
    fun j n => 25 / 24 * (p j n - keepClaims p j n) with hd_def
  have hs_nonneg : ∀ j n, 0 ≤ s j n := by
    intro j n
    rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> simp) with rfl | rfl
    · rw [hs0]
    · rw [hs1]
      have := hdebt_neg n
      linarith
  have hsafe : Safe (shockW K q) s q (fun _ => 1 / (25 / 24)) z := by
    intro j n t
    rw [ey]
    rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> simp) with rfl | rfl
    · rw [hs0]
      simp only [zero_div]
      refine mul_nonneg ?_ hw.le
      unfold shockLab
      split_ifs <;> norm_num
    · rw [hs1]
      have hlab : 2 / 5 ≤ shockLab 1 (ich n t) := by
        unfold shockLab
        by_cases hn : n.1 = 0
        · have h1 : (ich n t).1 = 1 := by show n.1 + 1 = 1; omega
          rw [ite_eq_right (by omega : (ich n t).1 ≠ 0), ite_eq_left h1, good_ich, ite_eq_left hn]
          cases t <;> norm_num
        · rw [ite_eq_right (by show n.1 + 1 ≠ 0; omega),
            ite_eq_right (by show n.1 + 1 ≠ 1; omega)]
          norm_num
      have hdebt : -debtClaims w D n ≤ D + 12 * w / 125 := by
        have := hdebt_low n
        linarith
      have h1 : (-debtClaims w D n) / (1 / (25 / 24)) ≤ 2 / 5 * w := by
        rw [div_div_eq_mul_div, div_one]
        linarith [hdebt, hw, hD2]
      exact h1.trans (mul_le_mul_of_nonneg_right hlab hw.le)
  have hAllocX : AllocX (shockW K q) s q (fun _ => 24 / 25) z (keepClaims p) d := by
    have h1 := claims_to_fixed (rr := fun _ => 25 / 24) hAllocF hs_nonneg
      (fun _ => rfl) (fun n => hK) (fun n t => er (ich n t))
      (fun _ => by norm_num) hsafe
    have hprice : (fun _ : IHist Bool => 1 / (25 / 24 : ℝ)) = fun _ => 24 / 25 := by
      funext n
      norm_num
    rw [hprice] at h1
    exact h1
  have hVote : VoteEqX (shockW K q) s q (fun _ => 24 / 25) z (keepClaims p) d := by
    refine quiet_votes hb (fun n => hK) hAllocX (fun n τ hτ => ?_)
      (fun n θ _ => eiv (keepClaims p) n θ)
    have hτ' : τ = z n 2 := le_antisymm hτ.2 hτ.1
    funext i m
    unfold ySplit VInf.y
    rw [hτ', sub_self, zero_mul, zero_mul, ite_self, add_zero]
  -- claims held, loans, and worths
  have hkeep1 : ∀ n, keepClaims p 1 n = 0 := by
    intro n
    unfold keepClaims
    rw [hp1, max_eq_left (hdebt_neg n).le, mul_zero]
  have hkeep0 : ∀ n, keepClaims p 0 n = K := by
    intro n
    unfold keepClaims lentPart
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hp0, hp1,
      max_eq_left (show -(K - debtClaims w D n) ≤ 0 by
        have := hdebt_neg n; linarith),
      max_eq_right (show (0 : ℝ) ≤ -debtClaims w D n by
        have := hdebt_neg n; linarith),
      max_eq_right (show (0 : ℝ) ≤ K - debtClaims w D n by
        have := hdebt_neg n; linarith),
      max_eq_left (hdebt_neg n).le]
    have hne : K - debtClaims w D n ≠ 0 := by
      have := hdebt_neg n
      linarith [hK]
    field_simp
    ring_nf
    field_simp
    ring
  have hd1 : ∀ n, d 1 n = 25 / 24 * debtClaims w D n := by
    intro n
    show 25 / 24 * (p 1 n - keepClaims p 1 n) = _
    rw [hp1, hkeep1, sub_zero]
  have hd0 : ∀ n, d 0 n = 25 / 24 * (-debtClaims w D n) := by
    intro n
    show 25 / 24 * (p 0 n - keepClaims p 0 n) = _
    rw [hp0, hkeep0]
    ring
  have hcd : ∀ j n, cN ((shockW K q).house q) ((shockW K q).r q z)
        (yF (fun _ => 24 / 25) d ((shockW K q).y q z)) j (keepClaims p j) n
      = cN ((shockW K q).house q) ((shockW K q).r q z) ((shockW K q).y q z) j (p j) n := by
    intro j n
    have h1 := eats_same ((shockW K q).house q) rfl (rr := fun _ => 25 / 24)
      (fun n t => er (ich n t)) (fun _ => by norm_num) ((shockW K q).y q z)
      (keepClaims p j) d j n
    have hprice : (fun _ : IHist Bool => 1 / (25 / 24 : ℝ)) = fun _ => 24 / 25 := by
      funext n
      norm_num
    rw [hprice] at h1
    rw [h1]
    congr 1
    funext m
    show keepClaims p j m + 1 / (25 / 24) * d j m = p j m
    show keepClaims p j m + 1 / (25 / 24)
        * (25 / 24 * (p j m - keepClaims p j m)) = p j m
    field_simp
    ring
  have hmuX : ∀ j n, muX (shockW K q) q (fun _ => 24 / 25) z (keepClaims p) d j n
      = muC (shockW K q) q z p j n := by
    intro j n
    unfold muX muC
    rw [hcd]
  have hworth : ∀ j n, worthX (shockW K q) q (fun _ => 24 / 25) z (keepClaims p) d j n
      = (∑ t, muC (shockW K q) q z p j (ich n t)) / muC (shockW K q) q z p j n := by
    intro j n
    unfold worthX
    rw [hmuX]
    congr 1
    exact sum_congr rfl fun t _ => hmuX j (ich n t)
  refine ⟨K, q, q, w, D, z, keepClaims p, d, s, hK, hw, hD1, hD2, hb, ho, hβ0, hβ1,
    hVote, fun n => ⟨?_, ?_⟩, fun n t => er (ich n t), ?_, ?_, fun n => ?_, fun n => ⟨?_, ?_⟩⟩
  · rw [hd1]
    exact mul_neg_of_pos_of_neg (by norm_num) (hdebt_neg n)
  · rw [hd0]
    exact mul_pos (by norm_num) (by linarith [hdebt_neg n])
  · rw [ey]
    show shockLab 1 (ich ⟨0, Fin.elim0⟩ false) * w = 2 / 5 * w
    unfold shockLab
    rw [ite_eq_right (by decide : (ich ⟨0, Fin.elim0⟩ false).1 ≠ 0),
      ite_eq_left (by rfl : (ich ⟨0, Fin.elim0⟩ false).1 = 1), good_ich,
      ite_eq_left rfl]
    norm_num
  · rw [ey]
    show shockLab 1 (ich ⟨0, Fin.elim0⟩ true) * w = 3 / 5 * w
    unfold shockLab
    rw [ite_eq_right (by decide : (ich ⟨0, Fin.elim0⟩ true).1 ≠ 0),
      ite_eq_left (by rfl : (ich ⟨0, Fin.elim0⟩ true).1 = 1), good_ich,
      ite_eq_left rfl]
    norm_num
  · rw [hworth, div_eq_iff (hmu_pos 0 n).ne']
    have h1 := (hbracket 0 n).2 rfl
    linarith
  · rw [hworth, div_le_iff₀ (hmu_pos 1 n)]
    have h1 := (hbracket 1 n).1
    linarith
  · rw [hd1, hs1]
    ring



end Witness


#print axioms CompleteLoopFixedLoanShocks.trade_supports_alloc
#print axioms CompleteLoopFixedLoanShocks.trade_supports_quiet
#print axioms CompleteLoopFixedLoanShocks.worthX_zero
#print axioms CompleteLoopFixedLoanShocks.limit_zero_no_trade
#print axioms CompleteLoopFixedLoanShocks.return_differ_NEGATIVE
#print axioms CompleteLoopFixedLoanShocks.claims_best_of_euler
#print axioms CompleteLoopFixedLoanShocks.shock_facts
#print axioms CompleteLoopFixedLoanShocks.debt_level
#print axioms CompleteLoopFixedLoanShocks.fixed_shocks_witness

end CompleteLoopFixedLoanShocks
