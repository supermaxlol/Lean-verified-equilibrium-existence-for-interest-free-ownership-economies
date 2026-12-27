/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopConstitution
import CompleteLoopWitness

/-!
# Debts that are too large, and the same start as ownership

The core starts with claims on capital and no debts. Here households also owe each other at
the first date: household `j` is owed `owed j` in goods, or owes it when the number is
negative. The question is whether any returns clear the market.

The idea that inherited debt can leave no equilibrium is Proposition 3 of A. Ndiaye, "Debt
Overhang versus Liquidity", arXiv 2612.10055, for an economy without production, in
continuous time, with a last date. The statement and the proof here are for the core:
production, capital, shocks, and no last date.

## What lenders can hold

Loans at any rate, and capital. Capital returns at least what does not wear out, `1 - δ`. So a
saver gets at least `1 - δ` at every node. The proof uses nothing else about returns.

## PROVED

- `spends`: at such returns, a household with a best plan uses at least the part `1 - thrift`
  of all it has at the first date. Here `thrift = (β (1 - δ) ^ (1 - σ)) ^ (1 / σ)`, and
  `thrift < 1` is the core's own condition for owners who never work. Shocks, wages and
  closures are allowed.
- `too_much_debt`: if the lenders' parts `1 - thrift` of what they are owed add up to more than output and the capital that is left
  at the first date, no returns, incomes and plans clear the goods of the first date, as long as the
  loans are paid in full.
- `as_ownership`: the same people, technology and first capital, with the first capital
  owned in any shares, have a vote equilibrium with no last date.
- `lender_loses`: what a lender then gets at the first date, for any share. If this lender alone was
  owed too much, it is less than the part `1 - thrift` of the loan. So
  ownership works because lenders are not paid in full.
- `overhang_witness`: the yearly economy with one worker and three owners has such debts.

## NEGATIVE

- `small_debts_clear`: loans as such do not fail. When each debtor's first claims cover what it
  owes, the economy with loans clears at the returns of the core with the shares moved.

## Limits

- **The sizes are very large.** `too_much_debt` gives a size that is enough, and it is not the exact
  limit. At yearly numbers (`β = 0.94`, `δ = 0.08`, `σ = 3/2`) `1 - thrift` is about 0.013. So
  the debts have to be some hundreds of years of output. Nothing here is about debts of the usual
  size. The exact limit is what debtors can ever pay out of later income. It is OPEN.
- Loans are paid in full or the economy does not clear. Default is not modeled.
- Lenders do not borrow themselves. What debtors do is left free, which only makes the
  statement stronger.
- With `σ > 1` the floor on returns is needed: if lenders could hold nothing but loans, a low enough
  rate would make them spend little.
-/

namespace CompleteLoopDebtOverhang

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopRationed
  CompleteLoopTree CompleteLoopTreeInf CompleteLoopVoteTreeHouse CompleteLoopVoteTree
  CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange CompleteLoopVoteNode CompleteLoopVoteTreeCut
  CompleteLoopNodeRange CompleteLoopConstitution CompleteLoopWitness CrraGeneralSigma
open CompleteLoopTreeRangeInfinite (ich ipar_ich dat dat_mono dat_mul dat_p)

universe u

variable {S : Type u} [Fintype S] {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] {W : VInf S I κ J} {lbar c : ℝ} {k : ℕ}

/-- The part of its means that a household saves at most, when returns are at the floor `1 - δ`. -/
noncomputable def thrift (D : VData I κ J) (j : I) : ℝ :=
  (D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j)) ^ (1 / D.σ j)

/-- **A plan nothing beats at given returns and incomes**, on the tree. -/
structure BestAt (W : VInf S I κ J) (c : ℝ) (r : IHist S → ℝ) (y : I → IHist S → ℝ) (j : I)
    (p : IHist S → ℝ) : Prop where
  limits : Limits (W.house c) j p
  pos : ∀ n, 0 < cN (W.house c) r y j p n
  best : ∀ b, Limits (W.house c) j b → (∀ n, 0 < cN (W.house c) r y j b n) → ∀ ε > 0,
    ∀ᶠ N in atTop, valN (atNum (W.house c) r y) 0 j b N ≤ valN (atNum (W.house c) r y) 0 j p N + ε

/-- The loss after the first date, to depth `N + 1`. -/
noncomputable def later (W : VInf S I κ J) (c : ℝ) (r : IHist S → ℝ) (y : I → IHist S → ℝ) (j : I)
    (p : IHist S → ℝ) (N : ℕ) : ℝ :=
  ∑ t ∈ range N, dat (t + 1) fun n => (W.house c).π j n * cN (W.house c) r y j p n ^ (1 - W.σ j)

omit [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] in
/-- A sum to a depth is the first node and what comes later. -/
theorem dsum_first (f : IHist S → ℝ) (N : ℕ) :
    dsum (N + 1) f = f root + ∑ t ∈ range N, dat (t + 1) f := by
  rw [CompleteLoopTreeRangeInfinite.dsum_eq, sum_range_succ', add_comm]
  congr 1
  unfold dat
  rw [Fintype.sum_unique]
  exact congrArg f (Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _)))

omit [Fintype S] in
theorem ain_first (j : I) (p : IHist S → ℝ) : ain (W.house c) j p root = W.x0 j * W.P.K0 := rfl

/-- Two plans compared: the first beats the second at no late depth by a fixed amount. -/
theorem compare {j : I} (hσ : 1 < W.σ j) (h0 : (W.house c).π j root = 1)
    {r : IHist S → ℝ} {y : I → IHist S → ℝ} {p b : IHist S → ℝ} (h : BestAt W c r y j p)
    (hb : Limits (W.house c) j b) (hbp : ∀ n, 0 < cN (W.house c) r y j b n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, cN (W.house c) r y j p root ^ (1 - W.σ j) + later W c r y j p N
      ≤ cN (W.house c) r y j b root ^ (1 - W.σ j) + later W c r y j b N + ε := by
  have hs : 0 < W.σ j - 1 := by linarith
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (h.best b hb hbp (ε / (W.σ j - 1))
    (div_pos hε hs))] with N hN
  rw [value_loss hσ hbp, value_loss hσ h.pos, ← add_div, div_le_div_iff_of_pos_right hs] at hN
  rw [dsum_first (fun n => (W.house c).π j n * cN (W.house c) r y j b n ^ (1 - W.σ j)),
    dsum_first (fun n => (W.house c).π j n * cN (W.house c) r y j p n ^ (1 - W.σ j)), h0,
    one_mul, one_mul] at hN
  unfold later
  linarith

/-- The bound from small steps, on numbers. Eating the part `θ` of the saving `s0` at once is no gain
for any small `θ`. Then what is used first is at least the part `1 - q` of all there is. -/
theorem small_step {σ c0 s0 q : ℝ} (hσ : 1 < σ) (hc0p : 0 < c0) (hsp : 0 < s0) (hq0 : 0 < q)
    (hq1 : q < 1) (hF : ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
      0 ≤ ((1 - θ) ^ (1 - σ) - 1) * ((q / (1 - q)) ^ σ * s0 ^ (1 - σ))
        + ((c0 + θ * s0) ^ (1 - σ) - c0 ^ (1 - σ))) : (1 - q) * (c0 + s0) ≤ c0 := by
  have h1q : 0 < 1 - q := by linarith
  set Q := (q / (1 - q)) ^ σ * s0 ^ (1 - σ) with hQ
  -- so the first small step can't be a gain
  have hD : HasDerivAt (fun θ : ℝ => ((1 - θ) ^ (1 - σ) - 1) * Q
      + ((c0 + θ * s0) ^ (1 - σ) - c0 ^ (1 - σ)))
      ((σ - 1) * (Q - c0 ^ (-σ) * s0)) 0 := by
    have e1 : HasDerivAt (fun θ : ℝ => (1 - θ) ^ (1 - σ)) (σ - 1) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).const_sub 1).rpow_const (p := 1 - σ) (Or.inl (by norm_num))
      refine this.congr_deriv ?_
      norm_num
    have e2 : HasDerivAt (fun θ : ℝ => (c0 + θ * s0) ^ (1 - σ)) (s0 * (1 - σ) * c0 ^ (-σ)) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).mul_const s0).const_add c0).rpow_const (p := 1 - σ)
        (Or.inl (by simpa using hc0p.ne'))
      refine this.congr_deriv ?_
      simp only [id, zero_mul, add_zero, one_mul]
      rw [show 1 - σ - 1 = -σ by ring]
    refine (((e1.sub_const 1).mul_const Q).add (e2.sub_const _)).congr_deriv ?_
    ring
  have hd0 : 0 ≤ (σ - 1) * (Q - c0 ^ (-σ) * s0) := by
    have h1 := hD.tendsto_slope_zero_right
    refine ge_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with θ hθ
    have := hF θ hθ
    simp only [zero_add, smul_eq_mul, sub_zero, Real.one_rpow, sub_self, zero_mul, add_zero]
    exact mul_nonneg (inv_nonneg.2 hθ.1.le) this
  have h1 : c0 ^ (-σ) * s0 ≤ Q := by
    have := nonneg_of_mul_nonneg_right hd0 (by linarith : 0 < σ - 1)
    linarith
  -- which is the bound
  have h2 : c0 ^ (-σ) ≤ (s0 * (1 - q) / q) ^ (-σ) := by
    have e1 : (s0 * (1 - q) / q) ^ (-σ) = (q / (1 - q)) ^ σ * s0 ^ (-σ) := by
      have hu : 0 < q / (1 - q) := div_pos hq0 h1q
      rw [show s0 * (1 - q) / q = (q / (1 - q))⁻¹ * s0 by rw [inv_div]; ring,
        Real.mul_rpow (inv_pos.2 hu).le hsp.le, Real.inv_rpow hu.le, Real.rpow_neg hu.le, inv_inv]
    have e2 : s0 ^ (1 - σ) = s0 ^ (-σ) * s0 := by
      rw [show 1 - σ = -σ + 1 by ring, Real.rpow_add hsp, Real.rpow_one]
    rw [e1]
    rw [hQ, e2, ← mul_assoc] at h1
    exact le_of_mul_le_mul_right h1 hsp
  have h3 : s0 * (1 - q) / q ≤ c0 := by
    by_contra hlt
    exact absurd h2 (not_le.2 (Real.rpow_lt_rpow_of_neg hc0p (not_le.1 hlt) (by linarith)))
  rw [div_le_iff₀ hq0] at h3
  linarith

/-- **What a household uses at the first date (PROVED).** Returns after the first date are at least
`1 - δ` and incomes after it are not negative. Then a household with a best plan uses at
least the part `1 - thrift` of its means. -/
theorem spends (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) {r : IHist S → ℝ}
    {y : I → IHist S → ℝ} {j : I} {p : IHist S → ℝ}
    (hj : W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1)
    (hr : ∀ n : IHist S, n.1 ≠ 0 → 1 - W.P.δ ≤ r n) (hy : ∀ n : IHist S, n.1 ≠ 0 → 0 ≤ y j n)
    (h : BestAt W c r y j p) :
    (1 - thrift W.toVData j) * (r root * (W.x0 j * W.P.K0) + y j root)
      ≤ cN (W.house c) r y j p root := by
  have hσ := b.σ_gt_one j
  set σ := W.σ j with hσd
  have hσ0 : 0 < σ := by linarith
  have hβ := b.reg.β_pos j
  set g := 1 - W.P.δ with hg
  have hg0 : 0 < g := by rw [hg]; linarith [b.δ_lt_one]
  have hB0 : 0 < W.P.β j * g ^ (1 - σ) := mul_pos hβ (Real.rpow_pos_of_pos hg0 _)
  set q := thrift W.toVData j with hq
  have hqd : q = (W.P.β j * g ^ (1 - σ)) ^ (1 / σ) := rfl
  have hq0 : 0 < q := by rw [hqd]; exact Real.rpow_pos_of_pos hB0 _
  have hq1 : q < 1 := by rw [hqd]; exact Real.rpow_lt_one hB0.le hj (by positivity)
  have hqσ : q ^ σ = W.P.β j * g ^ (1 - σ) := by
    rw [hqd, ← Real.rpow_mul hB0.le, one_div_mul_cancel hσ0.ne', Real.rpow_one]
  have hπ : ∀ n, 0 < (W.house c).π j n := fun n => mul_pos (pow_pos hβ _) (ho.pr_pos n)
  have hπ1 : (W.house c).π j root = 1 := by
    show W.P.β j ^ 0 * W.pr root = 1
    rw [pow_zero, one_mul]; exact ho.pr_root _
  set s0 := p root with hs0
  set c0 := cN (W.house c) r y j p root with hc0
  have hc0p : 0 < c0 := h.pos _
  have hm : r root * (W.x0 j * W.P.K0) + y j root = c0 + s0 := by
    rw [hc0]; unfold cN; rw [ain_first]; ring
  rw [hm]
  rcases (h.limits root).1.eq_or_lt with hz | hsp
  · rw [← hs0] at hz
    rw [← hz, add_zero]; nlinarith
  rw [← hs0] at hsp
  have hσn : 1 - σ < 0 := by linarith
  -- after the first date a parent exists
  have hpar : ∀ n : IHist S, n.1 ≠ 0 → ∃ m, (itree S).par n = some m := fun n hn => by
    rcases hp : (itree S).par n with _ | m
    · exact absurd ((itree S).rank_root n hp) hn
    · exact ⟨m, rfl⟩
  have hroot : ∀ n : IHist S, n.1 = 0 → n = root := fun n hn => by
    obtain ⟨t, v⟩ := n
    obtain rfl : t = 0 := hn
    exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))
  have hainp : ∀ {n m : IHist S}, (itree S).par n = some m → ∀ a, ain (W.house c) j a n = a m :=
    fun {n m} hp a => by unfold ain; rw [show (W.house c).tr.par n = some m from hp]
  -- the rival that lives off the saving at the floor return
  set pl : IHist S → ℝ := fun n => s0 * (q * g) ^ n.1 with hpl
  have hqg : 0 < q * g := mul_pos hq0 hg0
  have hplp : ∀ n, 0 < pl n := fun n => mul_pos hsp (pow_pos hqg _)
  have hpl0 : pl root = s0 := by show s0 * (q * g) ^ 0 = s0; rw [pow_zero, mul_one]
  have hplain : ∀ {n m : IHist S}, (itree S).par n = some m → pl n = q * g * pl m := fun {n m} hp => by
    have : n.1 = m.1 + 1 := (itree S).rank_par n m hp
    show s0 * _ ^ n.1 = _ * (s0 * _ ^ m.1)
    rw [this, pow_succ]; ring
  have hlc : ∀ n : IHist S, n.1 ≠ 0 → (1 - q) / q * pl n ≤ cN (W.house c) r y j pl n := fun n hn => by
    obtain ⟨m, hp⟩ := hpar n hn
    unfold cN
    rw [hainp hp, hplain hp]
    have h1 := mul_le_mul_of_nonneg_right (hr n hn) (hplp m).le
    have h2 : (1 - q) / q * (q * g * pl m) = (1 - q) * g * pl m := by field_simp
    rw [h2]
    have := hy n hn
    linarith
  have hplL : Limits (W.house c) j pl := fun n => ⟨(hplp n).le, fun hcl => by
    by_cases hn : n.1 = 0
    · rw [hroot n hn, hpl0, ain_first]
      have := (h.limits root).2 (by rw [← hroot n hn]; exact hcl)
      rwa [ain_first] at this
    · obtain ⟨m, hp⟩ := hpar n hn
      rw [hainp hp, hplain hp]
      show q * g * pl m ≤ g * pl m
      exact mul_le_mul_of_nonneg_right (by nlinarith) (hplp m).le⟩
  have hplroot : cN (W.house c) r y j pl root = c0 := by
    rw [hc0]; unfold cN; rw [ain_first, ain_first, hpl0]
  have hplpos : ∀ n, 0 < cN (W.house c) r y j pl n := fun n => by
    by_cases hn : n.1 = 0
    · rw [hroot n hn, hplroot]; exact hc0p
    · exact (mul_pos (div_pos (by linarith) hq0) (hplp n)).trans_le (hlc n hn)
  -- its loss after the first date
  set Q := (q / (1 - q)) ^ σ * s0 ^ (1 - σ) with hQ
  have h1q : 0 < 1 - q := by linarith
  have hw0 : 0 < (1 - q) / q * s0 := mul_pos (div_pos h1q hq0) hsp
  have hstep : W.P.β j * (q * g) ^ (1 - σ) = q := by
    rw [Real.mul_rpow hq0.le hg0.le, show W.P.β j * (q ^ (1 - σ) * g ^ (1 - σ))
      = q ^ (1 - σ) * (W.P.β j * g ^ (1 - σ)) by ring, ← hqσ, ← Real.rpow_add hq0]
    norm_num
  have hlat : ∀ N, later W c r y j pl N ≤ Q := fun N => by
    have h1 : ∀ t, dat (t + 1) (fun n => (W.house c).π j n * cN (W.house c) r y j pl n ^ (1 - σ))
        ≤ ((1 - q) / q * s0) ^ (1 - σ) * q ^ (t + 1) := fun t => by
      refine (dat_mono (g := fun n => ((1 - q) / q * s0) ^ (1 - σ) * q ^ (t + 1) * W.pr n)
        fun n hn => ?_).trans_eq ?_
      · have hn0 : n.1 ≠ 0 := by rw [hn]; exact Nat.succ_ne_zero _
        have h2 := Real.rpow_le_rpow_of_nonpos (mul_pos (div_pos h1q hq0) (hplp n)) (hlc n hn0) hσn.le
        have h3 : ((1 - q) / q * pl n) ^ (1 - σ)
            = ((1 - q) / q * s0) ^ (1 - σ) * ((q * g) ^ (1 - σ)) ^ (t + 1) := by
          rw [show (1 - q) / q * pl n = (1 - q) / q * s0 * (q * g) ^ (t + 1) by
            rw [hpl]; simp only; rw [hn]; ring, Real.mul_rpow hw0.le (pow_pos hqg _).le]
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hqg.le,
            ← Real.rpow_mul hqg.le, mul_comm (1 - σ)]
        have h4 : (W.house c).π j n = W.P.β j ^ (t + 1) * W.pr n := by
          show W.P.β j ^ n.1 * W.pr n = _; rw [hn]
        refine (mul_le_mul_of_nonneg_left h2 (hπ n).le).trans_eq ?_
        rw [h3, h4, ← hstep, mul_pow, hstep]
        ring
      · rw [dat_mul, dat_p (chance_of ho), mul_one]
    unfold later
    refine (sum_le_sum fun t _ => h1 t).trans ?_
    rw [← mul_sum]
    have h2 : ∑ t ∈ range N, q ^ (t + 1) ≤ q / (1 - q) := by
      have h3 : ∑ t ∈ range N, q ^ (t + 1) = q * ∑ t ∈ range N, q ^ t := by
        rw [mul_sum]; exact sum_congr rfl fun t _ => pow_succ' _ _
      rw [h3, div_eq_mul_inv, ← tsum_geometric_of_lt_one hq0.le hq1]
      exact mul_le_mul_of_nonneg_left ((summable_geometric_of_lt_one hq0.le hq1).sum_le_tsum _
        fun t _ => (pow_pos hq0 t).le) hq0.le
    refine (mul_le_mul_of_nonneg_left h2 (Real.rpow_pos_of_pos hw0 _).le).trans_eq ?_
    rw [hQ, Real.mul_rpow (div_pos h1q hq0).le hsp.le]
    have h5 : ((1 - q) / q) ^ (1 - σ) * (q / (1 - q)) = (q / (1 - q)) ^ σ := by
      have hu : 0 < q / (1 - q) := div_pos hq0 h1q
      rw [show (1 - q) / q = (q / (1 - q))⁻¹ by rw [inv_div], Real.inv_rpow hu.le,
        ← Real.rpow_neg hu.le]
      nth_rewrite 2 [← Real.rpow_one (q / (1 - q))]
      rw [← Real.rpow_add hu]; congr 1; ring
    calc _ = ((1 - q) / q) ^ (1 - σ) * (q / (1 - q)) * s0 ^ (1 - σ) := by ring
      _ = _ := by rw [h5]
  have hQ0 : 0 < Q := mul_pos (Real.rpow_pos_of_pos (div_pos hq0 h1q) _) (Real.rpow_pos_of_pos hsp _)
  -- the rival that eats a part `θ` of the saving at once
  have hF : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ ((1 - θ) ^ (1 - σ) - 1) * Q
      + ((c0 + θ * s0) ^ (1 - σ) - c0 ^ (1 - σ)) := by
    rintro θ ⟨h0, h1⟩
    have hθ : 0 < 1 - θ := by linarith
    set d : IHist S → ℝ := fun n => (1 - θ) * p n with hd
    have hdL : Limits (W.house c) j d := fun n => ⟨mul_nonneg hθ.le (h.limits n).1, fun hcl => by
      by_cases hn : n.1 = 0
      · have h3 := (h.limits n).2 hcl
        rw [hroot n hn, ain_first] at h3 ⊢
        have h4 : (1 - θ) * p root ≤ p root := by nlinarith
        exact h4.trans h3
      · obtain ⟨m, hp⟩ := hpar n hn
        have h3 := (h.limits n).2 hcl
        rw [hainp hp] at h3 ⊢
        show (1 - θ) * p n ≤ (1 - (W.house c).dep) * ((1 - θ) * p m)
        have := mul_le_mul_of_nonneg_left h3 hθ.le
        linarith⟩
    have hdr : cN (W.house c) r y j d root = c0 + θ * s0 := by
      rw [hc0]; unfold cN; rw [ain_first, ain_first]; show _ - (1 - θ) * p root = _; ring
    have hdl : ∀ n : IHist S, n.1 ≠ 0 → (1 - θ) * cN (W.house c) r y j p n
        ≤ cN (W.house c) r y j d n := fun n hn => by
      obtain ⟨m, hp⟩ := hpar n hn
      unfold cN; rw [hainp hp, hainp hp]
      show _ ≤ r n * ((1 - θ) * p m) + y j n - (1 - θ) * p n
      nlinarith [mul_nonneg h0.le (hy n hn)]
    have hdp : ∀ n, 0 < cN (W.house c) r y j d n := fun n => by
      by_cases hn : n.1 = 0
      · rw [hroot n hn, hdr]; positivity
      · exact (mul_pos hθ (h.pos n)).trans_le (hdl n hn)
    have hla : ∀ N, later W c r y j d N ≤ (1 - θ) ^ (1 - σ) * later W c r y j p N := fun N => by
      unfold later
      rw [mul_sum]
      refine sum_le_sum fun t _ => ?_
      rw [← dat_mul]
      refine dat_mono fun n hn => ?_
      have hn0 : n.1 ≠ 0 := by rw [hn]; exact Nat.succ_ne_zero _
      have h3 := Real.rpow_le_rpow_of_nonpos (mul_pos hθ (h.pos n)) (hdl n hn0) hσn.le
      rw [Real.mul_rpow hθ.le (h.pos n).le] at h3
      refine (mul_le_mul_of_nonneg_left h3 (hπ n).le).trans_eq ?_
      ring
    have hG : 0 ≤ (1 - θ) ^ (1 - σ) - 1 :=
      sub_nonneg.2 (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hθ (by linarith) hσn.le)
    set G := (1 - θ) ^ (1 - σ) - 1 with hGd
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hε' : 0 < ε / (G + 1) := div_pos hε (by linarith)
    obtain ⟨N, h3, h4⟩ := ((compare hσ hπ1 h hplL hplpos hε').and
      (compare hσ hπ1 h hdL hdp hε')).exists
    rw [hplroot] at h3
    rw [hdr] at h4
    change c0 ^ (1 - σ) + _ ≤ c0 ^ (1 - σ) + _ + _ at h3
    change c0 ^ (1 - σ) + _ ≤ (c0 + θ * s0) ^ (1 - σ) + _ + _ at h4
    have h5 := hlat N
    have h6 := hla N
    have h7 : later W c r y j p N ≤ Q + ε / (G + 1) := by linarith
    have h8 := mul_le_mul_of_nonneg_left h7 hG
    have h9 : G * (ε / (G + 1)) + ε / (G + 1) = ε := by field_simp
    have h10 : (1 - θ) ^ (1 - σ) = G + 1 := by rw [hGd]; ring
    rw [h10] at h6
    have h11 : (G + 1) * later W c r y j p N = G * later W c r y j p N + later W c r y j p N := by ring
    have h12 : G * (Q + ε / (G + 1)) = G * Q + G * (ε / (G + 1)) := by ring
    rw [h11] at h6
    rw [h12] at h8
    linarith
  exact small_step hσ hc0p hsp hq0 hq1 hF

/-! ## Too much debt -/

/-- The goods there are at the first date: output and the capital that is left. -/
noncomputable def firstGoods (D : VData I κ J) : ℝ :=
  D.prod.Y (capTot D.P) D.P.K0 + (1 - D.P.δ) * D.P.K0

/-- What household `j` has beside its claims: its income, and at the first date what it is owed. -/
noncomputable def withLoans (y : I → IHist S → ℝ) (owed : I → ℝ) (j : I) (n : IHist S) : ℝ :=
  y j n + if n.1 = 0 then owed j else 0

/-- **What an equilibrium with loans needs at least.** Savers get at least what capital returns, and
incomes are not negative. The loans are paid in full, and each lender has a best plan. Everybody
uses something, and at the first date no more is used than there is. Nothing is asked of the debtors' plans or
of later dates, so every notion of equilibrium that pays the loans has these properties. -/
structure Clears (W : VInf S I κ J) (c : ℝ) (owed : I → ℝ) (r : IHist S → ℝ) (y s : I → IHist S → ℝ) :
    Prop where
  returns : ∀ n, 1 - W.P.δ ≤ r n
  incomes : ∀ j n, 0 ≤ y j n
  lenders : ∀ j, 0 < owed j → BestAt W c r (withLoans y owed) j (s j)
  used : ∀ j, 0 < cN (W.house c) r (withLoans y owed) j (s j) root
  goods : ∑ j, cN (W.house c) r (withLoans y owed) j (s j) root ≤ firstGoods W.toVData

/-- **Debts that are too large leave no equilibrium (PROVED).** The lenders' parts `1 - thrift` of what
they are owed add up to more than the goods of the first date. Then no returns, incomes and plans
clear, whatever the rate on loans, and whether or not new loans are made. -/
theorem too_much_debt (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) {owed : I → ℝ}
    (hj : ∀ j, 0 < owed j → W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1)
    (hbig : firstGoods W.toVData
      < ∑ j ∈ univ.filter fun j => 0 < owed j, (1 - thrift W.toVData j) * owed j) :
    ¬ ∃ r y s, Clears W c owed r y s := by
  rintro ⟨r, y, s, h⟩
  have h1 : ∀ j ∈ univ.filter (fun j => 0 < owed j), (1 - thrift W.toVData j) * owed j
      ≤ cN (W.house c) r (withLoans y owed) j (s j) root := fun j hjm => by
    have hp := (mem_filter.1 hjm).2
    refine le_trans ?_ (spends b ho (hj j hp) (fun n _ => h.returns n) (fun n hn => ?_) (h.lenders j hp))
    · have hq : thrift W.toVData j ≤ 1 := Real.rpow_le_one
        (mul_pos (b.reg.β_pos j) (Real.rpow_pos_of_pos (by linarith [b.δ_lt_one]) _)).le (hj j hp).le
        (one_div_nonneg.2 (by linarith [b.σ_gt_one j]))
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      have h2 : 0 ≤ r root * (W.x0 j * W.P.K0) :=
        mul_nonneg ((by linarith [b.δ_lt_one] : (0 : ℝ) ≤ 1 - W.P.δ).trans (h.returns _))
          (mul_nonneg (b.x0_nonneg j) b.reg.K0_pos.le)
      have h3 : withLoans y owed j root = y j root + owed j := by
        unfold withLoans; rw [ite_eq_left (show (root : IHist S).1 = 0 from rfl)]
      rw [h3]; linarith [h.incomes j root]
    · unfold withLoans; rw [ite_eq_right hn, add_zero]; exact h.incomes j n
  have h2 := (sum_le_sum h1).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun j _ _ => (h.used j).le)
  linarith [h.goods]

/-! ## The same start as ownership -/

/-- The economy with the first capital owned in the shares `x`. -/
def shared (W : VInf S I κ J) (x : I → ℝ) : VInf S I κ J := { W with x0 := x }

omit [Fintype S] in
theorem shared_base (b : VoteBase W.toVData lbar) {x : I → ℝ} (h0 : ∀ j, 0 ≤ x j) (h1 : ∑ j, x j = 1)
    (ha : ∀ j, 0 < W.ℓ j ∨ 0 < x j) : VoteBase (shared W x).toVData lbar :=
  { b with x0_nonneg := h0, x0_sum := h1, able := ha }

/-- **As ownership it works (PROVED).** The same people, technology, levies, shocks and first capital,
and no debts. The first capital is owned in any shares, and everybody has some claims or some labour. Then there is a
vote equilibrium with no last date. -/
theorem as_ownership [DecidableEq S] [Nonempty S] [Nonempty I] (b : VoteBase W.toVData lbar)
    (ho : InfOK W lbar k) (hj : ∀ j, 0 < W.ℓ j ∨ W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1) {x : I → ℝ}
    (h0 : ∀ j, 0 ≤ x j) (h1 : ∑ j, x j = 1) (ha : ∀ j, 0 < W.ℓ j ∨ 0 < x j) :
    ∃ (m0 M c' : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ), 0 < m0 ∧ 0 < c' ∧
      (shared W x).VoteEq c' z a ∧ (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
      ∀ n, NodeLinks ((shared W x).full c') z a n := by
  have hb := shared_base b h0 h1 ha
  have ho' : InfOK (shared W x) lbar k := { ho with }
  obtain ⟨m0, M, cT, ch, z, a, h2, h3, hv, h4, h5, hfull, hzB⟩ :=
    vote_equilibrium_no_last_date (W := shared W x) hb ho' hj
  exact ⟨m0, M, cT, z, a, h2, h3, hv, h4, fun n => (links_of_vote (W := shared W x) hb
    ho'.lam_nonneg ho'.lam_le hv h2 h3 h4 (fun n => (h5 n).1) hfull hzB n).1⟩

/-- What the claims of household `j` bring at the first date. -/
noncomputable def firstWorth (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S)) (x : I → ℝ) (j : I) : ℝ :=
  (shared W x).r c z root * (x j * W.P.K0)

/-- What the claims of one household bring at the first date is at most all the goods there are. -/
theorem firstWorth_le (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) {x : I → ℝ}
    {z : Plan (IHist S)} {a : I → IHist S → ℝ} (hx : ∀ j, 0 ≤ x j)
    (hl : NodeLinks ((shared W x).full c) z a root) (j : I) :
    firstWorth W c z x j ≤ firstGoods W.toVData := by
  have hK := hl.owned.1
  have h1 : firstWorth W c z x j ≤ ∑ i, firstWorth W c z x i := by
    refine single_le_sum (f := fun i => firstWorth W c z x i) (fun i _ => ?_) (mem_univ j)
    refine mul_nonneg ?_ (mul_nonneg (hx i) b.reg.K0_pos.le)
    refine div_nonneg ?_ hK.le
    have h2 : 0 < (_ - z root 2 * _) * W.prod.Y (cap ((shared W x).full c) z root)
      (kN ((shared W x).full c) plain z root) + (_ - _) := hl.pays
    have h4 := mul_nonneg (sub_nonneg.2 b.δ_lt_one.le) hK.le
    show 0 ≤ (_ - z root 2 * _) * W.prod.Y (cap ((shared W x).full c) z root)
      (kN ((shared W x).full c) plain z root) + (rnN _ plain z root - iN _ plain z root)
      + (1 - W.P.δ) * kN _ plain z root
    linarith
  refine h1.trans ?_
  -- all incomes are consumption and claims carried out
  have h2 : ∀ i, firstWorth W c z x i ≤ eats ((shared W x).full c) z a i root + a i root := fun i => by
    have h3 : 0 ≤ (nums ((shared W x).full c) plain z).2 i root :=
      mul_nonneg ((mul_nonneg W.keep.lq_pos.le (b.ℓ_nonneg i)).trans (W.keep.lab_low i _)) hl.covers.2.le
    have h4 := b.work_nonneg i _ _ hl.room hK
    have h5 : cons ((shared W x).full c) z a i root
        = firstWorth W c z x i + (nums ((shared W x).full c) plain z).2 i root - a i root := rfl
    have h6 : eats ((shared W x).full c) z a i root = cons ((shared W x).full c) z a i root
      + W.work i (cap ((shared W x).full c) z root) (kN ((shared W x).full c) plain z root) := rfl
    linarith
  refine (sum_le_sum fun i _ => h2 i).trans ?_
  rw [sum_add_distrib, ← hl.carried]
  have h3 := hl.goods
  have h4 := hl.capacity.1
  have hY : 0 < yN ((shared W x).full c) plain z root := b.mreg.Y_pos hl.room hK
  have h5 : 0 ≤ ((shared W x).full c).lam root * yN ((shared W x).full c) plain z root :=
    mul_nonneg (ho.lam_nonneg _) hY.le
  have h6 : 0 ≤ ((shared W x).full c).prod.uc * min (((shared W x).full c).prod.D
      (kN ((shared W x).full c) plain z root)) (cap ((shared W x).full c) z root) :=
    mul_nonneg b.mreg.uc_pos.le (le_min (b.mreg.D_pos hK).le hl.room.le)
  have h7 : yN ((shared W x).full c) plain z root
      + (1 - ((shared W x).full c).P.δ) * kN ((shared W x).full c) plain z root
        = firstGoods W.toVData := rfl
  linarith

/-- **What the lender loses (PROVED).** One lender is owed so much that no returns clear. After the
change to ownership, in any shares, its claims bring less than the part `1 - thrift` of the loan at the
first date. -/
theorem lender_loses (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) {x : I → ℝ}
    {z : Plan (IHist S)} {a : I → IHist S → ℝ} (hx : ∀ j, 0 ≤ x j)
    (hl : NodeLinks ((shared W x).full c) z a root) {j : I} {owed : ℝ}
    (hbig : firstGoods W.toVData < (1 - thrift W.toVData j) * owed) :
    firstWorth W c z x j < (1 - thrift W.toVData j) * owed :=
  (firstWorth_le b ho hx hl j).trans_lt hbig

/-! ## NEGATIVE: small debts -/

/-- **NEGATIVE: loans as such do not fail (PROVED).** Take a vote equilibrium of the economy with first
shares `x`, in which financing is open at the first date, and let the economy with shares `W.x0` have the loans that make up the difference at
the first date's return. Every debtor's first claims cover what it owes, because `x` is not negative. Then the economy
with loans clears, at the same returns, incomes and plans. -/
theorem small_debts_clear (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) {x : I → ℝ}
    {z : Plan (IHist S)} {a : I → IHist S → ℝ} (hv : (shared W x).VoteEq c z a)
    (hb : VoteBase (shared W x).toVData lbar) (hl : ∀ n, NodeLinks ((shared W x).full c) z a n) (hopen : W.kap root ≠ 0) :
    (∑ j, (x j - W.x0 j) * ((shared W x).r c z root * W.P.K0) = 0) ∧
    Clears W c (fun j => (x j - W.x0 j) * ((shared W x).r c z root * W.P.K0))
      ((shared W x).r c z) ((shared W x).y c z) a := by
  set owed : I → ℝ := fun j => (x j - W.x0 j) * ((shared W x).r c z root * W.P.K0) with hod
  have hcN : ∀ j p n, cN (W.house c) ((shared W x).r c z) (withLoans ((shared W x).y c z) owed) j p n
      = cN ((shared W x).house c) ((shared W x).r c z) ((shared W x).y c z) j p n := fun j p n => by
    unfold cN withLoans ain
    rcases hp : (itree S).par n with _ | m
    · have hn : n.1 = 0 := (itree S).rank_root n hp
      have hr : n = root := by
        obtain ⟨t, v⟩ := n
        obtain rfl : t = 0 := hn
        exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))
      rw [show (W.house c).tr.par n = none from hp, show ((shared W x).house c).tr.par n = none from hp,
        ite_eq_left hn, hr, hod]
      show _ * (W.x0 j * W.P.K0) + (_ + (x j - W.x0 j) * (_ * W.P.K0)) - _ = _ * (x j * W.P.K0) + _ - _
      ring
    · have hn : n.1 ≠ 0 := by
        have : n.1 = m.1 + 1 := (itree S).rank_par n m hp
        omega
      rw [show (W.house c).tr.par n = some m from hp,
        show ((shared W x).house c).tr.par n = some m from hp, ite_eq_right hn, add_zero]
  have hval : ∀ j p N, valN (atNum (W.house c) ((shared W x).r c z)
      (withLoans ((shared W x).y c z) owed)) 0 j p N
      = valN (atNum ((shared W x).house c) ((shared W x).r c z) ((shared W x).y c z)) 0 j p N :=
    fun j p N => by
      unfold valN
      refine dsum_congr fun n _ => ?_
      rw [cN_eq, cN_eq, hcN]; rfl
  -- the limits agree, because the first node is open
  have hlim : ∀ j p, Limits (W.house c) j p ↔ Limits ((shared W x).house c) j p := fun j p => by
    refine forall_congr' fun n => and_congr_right fun _ => ?_
    rcases hp : (itree S).par n with _ | m
    · have hr : n = root := by
        obtain ⟨t, v⟩ := n
        obtain rfl : t = 0 := (itree S).rank_root _ hp
        exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))
      rw [hr]
      exact iff_of_true (fun h => absurd h hopen) fun h => absurd h hopen
    · unfold ain
      rw [show (W.house c).tr.par n = some m from hp, show ((shared W x).house c).tr.par n = some m from hp]
      exact Iff.rfl
  refine ⟨?_, ⟨fun n => CompleteLoopGroupExit.return_left (W := shared W x) hb (hl n),
    fun j n => mul_nonneg ((mul_nonneg W.keep.lq_pos.le (b.ℓ_nonneg j)).trans (W.keep.lab_low j n)) (hl n).covers.2.le, fun j _ => ⟨(hlim j _).2 (hv.limits j),
      fun n => by rw [hcN]; exact hv.pos j n, fun p h1 h2 ε hε => ?_⟩,
    fun j => by rw [hcN]; exact hv.pos j _, ?_⟩⟩
  · rw [← sum_mul, sum_sub_distrib, show ∑ j, x j = 1 from hb.x0_sum, b.x0_sum, sub_self, zero_mul]
  · have h3 := hv.best j p ((hlim j p).1 h1) (fun n => by rw [← hcN]; exact h2 n) ε hε
    filter_upwards [h3] with N hN
    rw [hval, hval]; exact hN
  · rw [sum_congr rfl fun j _ => hcN j (a j) root]
    have hl0 := hl root
    have hK := hl0.owned.1
    have h1 : ∀ j, cN ((shared W x).house c) ((shared W x).r c z) ((shared W x).y c z) j (a j) root
        ≤ eats ((shared W x).full c) z a j root := fun j =>
      le_add_of_nonneg_right (b.work_nonneg j _ _ hl0.room hK)
    refine (sum_le_sum fun j _ => h1 j).trans ?_
    have h3 := hl0.goods
    have h4 := hl0.capacity.1
    have hY : 0 < yN ((shared W x).full c) plain z root := b.mreg.Y_pos hl0.room hK
    have h5 : 0 ≤ ((shared W x).full c).lam root * yN ((shared W x).full c) plain z root :=
      mul_nonneg (ho.lam_nonneg _) hY.le
    have h6 : 0 ≤ ((shared W x).full c).prod.uc * min (((shared W x).full c).prod.D
        (kN ((shared W x).full c) plain z root)) (cap ((shared W x).full c) z root) :=
      mul_nonneg b.mreg.uc_pos.le (le_min (b.mreg.D_pos hK).le hl0.room.le)
    have h7 : yN ((shared W x).full c) plain z root
        + (1 - ((shared W x).full c).P.δ) * kN ((shared W x).full c) plain z root
          = firstGoods W.toVData := rfl
    have h8 : 0 ≤ z root 0 := by
      rw [hl0.carried]; exact sum_nonneg fun j _ => (hl0.saving j).1
    linarith

/-! ## Witness at yearly numbers -/

section Witness

open CompleteLoopLongShare

/-- **Witness (PROVED).** The yearly economy with one worker and three owners. The third household owns half of the capital and
is owed `B` by the fourth, which owns four tenths. For some `B` no returns clear. With the
debt turned into claims, so that the third household owns eight tenths and the fourth a tenth, there
is a vote equilibrium with no last date, and the third household's claims bring less than
the part `1 - thrift` of `B`. -/
theorem overhang_witness : ∃ B : ℝ, 0 < B ∧ thrift fourD 2 < 1 ∧
    (∀ c, ¬ ∃ r y s, Clears fourW c ![0, 0, B, -B] r y s) ∧
    ∃ (c : ℝ) (z : Plan (IHist Unit)) (a : Fin 4 → IHist Unit → ℝ),
      (shared fourW ![0, 1 / 10, 8 / 10, 1 / 10]).VoteEq c z a ∧ (∀ n, 0 < z n 0) ∧
      firstWorth fourW c z ![0, 1 / 10, 8 / 10, 1 / 10] 2 < (1 - thrift fourD 2) * B := by
  have hm : ∀ j : Fin 4, j ≠ 0 → fourD.P.β j * (1 - fourD.P.δ) ^ (1 - fourD.σ j) < 1 := fun j hj =>
    (four_means j).resolve_left (by fin_cases j <;> simp_all [fourD])
  have hq : thrift fourD 2 < 1 := Real.rpow_lt_one
    (mul_pos (fourD_base.reg.β_pos 2) (Real.rpow_pos_of_pos (by linarith [fourD_base.δ_lt_one]) _)).le
    (hm 2 (by decide)) (one_div_pos.2 (by linarith [fourD_base.σ_gt_one 2]))
  have h1 : 0 < 1 - thrift fourD 2 := by linarith
  have hG : 0 < firstGoods fourD := add_pos
    (fourD_base.mreg.Y_pos (capTot_pos fourD_base.reg) fourD_base.reg.K0_pos)
    (mul_pos (by linarith [fourD_base.δ_lt_one]) fourD_base.reg.K0_pos)
  set B := 2 * firstGoods fourD / (1 - thrift fourD 2) with hB
  have hB0 : 0 < B := div_pos (by linarith) h1
  have hbig : firstGoods fourD < (1 - thrift fourD 2) * B := by
    rw [hB, mul_div_cancel₀ _ h1.ne']; linarith
  have hfil : (univ.filter fun j : Fin 4 => 0 < (![0, 0, B, -B] : Fin 4 → ℝ) j) = {2} := by
    ext j
    fin_cases j <;> simp [hB0, hB0.le]
  have hx : ∀ j, 0 ≤ (![0, 1 / 10, 8 / 10, 1 / 10] : Fin 4 → ℝ) j := fun j => by
    fin_cases j <;> norm_num
  refine ⟨B, hB0, hq, fun c => too_much_debt (W := fourW) fourD_base fourW_ok (fun j hj => hm j ?_) ?_, ?_⟩
  · rintro rfl; exact lt_irrefl _ hj
  · rw [hfil, sum_singleton]; exact hbig
  · obtain ⟨m0, M, c, z, a, h2, -, hv, h3, hl⟩ := as_ownership (W := fourW) fourD_base fourW_ok four_means
      hx (by norm_num [Fin.sum_univ_four]) (fun j => by fin_cases j <;> norm_num [fourW, fourD])
    exact ⟨c, z, a, hv, fun n => h2.trans_le (h3 n).1,
      lender_loses (W := fourW) fourD_base fourW_ok hx (hl _) hbig⟩

end Witness

end CompleteLoopDebtOverhang

#print axioms CompleteLoopDebtOverhang.dsum_first
#print axioms CompleteLoopDebtOverhang.ain_first
#print axioms CompleteLoopDebtOverhang.compare
#print axioms CompleteLoopDebtOverhang.small_step
#print axioms CompleteLoopDebtOverhang.spends
#print axioms CompleteLoopDebtOverhang.too_much_debt
#print axioms CompleteLoopDebtOverhang.shared_base
#print axioms CompleteLoopDebtOverhang.as_ownership
#print axioms CompleteLoopDebtOverhang.firstWorth_le
#print axioms CompleteLoopDebtOverhang.lender_loses
#print axioms CompleteLoopDebtOverhang.small_debts_clear
#print axioms CompleteLoopDebtOverhang.overhang_witness
