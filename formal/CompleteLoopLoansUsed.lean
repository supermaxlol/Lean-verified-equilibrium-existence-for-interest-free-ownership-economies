/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopBorrowLimit
import CompleteLoopLongShareWorkers

/-!
# An equilibrium in which somebody borrows

`CompleteLoopBorrowLimit` puts a limit on loans into the core and shows economies in which nobody uses it. Here somebody does. Some households earn a smaller part of all wages at the first date than
later on. Who holds few claims borrows then, and pays what those claims bring at every date after.

A loan is as in `CompleteLoopBorrowLimit`: who owes, owes claims, and the lender gets what those claims bring. Without shocks that is a loan at the return on capital.

## The economy

No shocks, financing open, a steady levy with one split, compute that is plentiful and does not wear out, and a first capital at which the return is what patience asks: `β R = 1` for everybody. All wages are `w` at
every date. Household `j` earns the part `f j` of them at the first date, and the part `ℓ j` from then on. Curvature may differ in any way.

## PROVED

- `loans_used`: a vote equilibrium with no last date for every limit that is high enough, in closed form. Household `j` holds `x₀ j * K - (ℓ j - f j) * β * w` claims from the first date on, and eats the same at every date. Capital,
  capacity and output do not move.
- `who_borrows`: household `j` owes, at every date, exactly when what it lacks at the first date, in present value, is more than its first claims. So the limit is used by some households and not by others.
- `loan_helps`: a household that would owe `d` more than its limit allows is worse off for it. At the same prices each plan within the lower limit is worth less by a fixed amount.
- `loans_witness`: yearly numbers. A worker with no claims earns a quarter of all wages in the first year and half of them after. It borrows `6/25` of a year's wages of the whole economy and never pays the loan back, only what
  it brings. A limit of a quarter of those wages is enough.

## NEGATIVE

- `limit_zero_NEGATIVE`: with the limit of the core, zero, the allocation of the witness is not an equilibrium. So loans are really used there.

## Limits

- This is one class of economies with a closed form. For small limits, `CompleteLoopBorrowForever.small_limit_loop` gives an equilibrium in every economy of the core. For limits that are not small that is OPEN.
- `loan_helps` is at given prices. With the lower limit other prices would clear the market, and then somebody else may gain or lose.
- The debt is never paid down. It is not a debt that grows: what is owed is the same at every date.
- There are no shocks here, so nothing is said about loans that go wrong.
- The split of the levy is fixed. With a ballot on the split, those who owe and those who hold claims want different splits.
-/

namespace CompleteLoopLoansUsed

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopTree CompleteLoopTreeInf CompleteLoopVoteTreeHouse CompleteLoopVoteMarket
  CompleteLoopVoteTree CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange CompleteLoopVoteNode
  CompleteLoopVoteTreeCut CompleteLoopNodeRange CompleteLoopLongShare CompleteLoopRationed
  CompleteLoopWitness CompleteLoopOneOutcome CrraGeneralSigma CompleteLoopLongShareWorkers
  CompleteLoopBorrowLimit
open CompleteLoopTreeRangeInfinite (crraE crraE_eq)

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  {W : VInf Unit I κ J} {lbar c l : ℝ} {k : ℕ} {f : I → ℝ}

/-- The return at the first capital, when compute is plentiful. -/
noncomputable def rate (W : VInf Unit I κ J) (l : ℝ) : ℝ :=
  (W.prod.α - W.tlo * l) * W.prod.Y (capTot W.P) W.P.K0 / W.P.K0 + (1 - W.P.δ)

/-- All wages at the first capital, after labour's part of the levy. -/
noncomputable def wages (W : VInf Unit I κ J) (l : ℝ) : ℝ :=
  (W.prod.ω - (1 - W.tlo) * l) * W.prod.Y (capTot W.P) W.P.K0

/-- What `j` holds from the first date on. Below zero it owes. -/
noncomputable def held (W : VInf Unit I κ J) (l : ℝ) (f : I → ℝ) (j : I) : ℝ :=
  W.x0 j * W.P.K0 - (W.ℓ j - f j) * (W.P.β j * wages W l)

/-- **The conditions**: the class of economies of this file. -/
structure Rests (W : VInf Unit I κ J) (c l : ℝ) (f : I → ℝ) : Prop where
  opened : ∀ n, W.kap n = 1
  levy : ∀ n, W.lam n = l
  wear : W.dc = 0
  plenty : W.prod.D W.P.K0 ≤ capTot W.P
  floor : c ≤ capTot W.P
  split : W.tlo = W.thi
  patience : ∀ j, W.P.β j * rate W l = 1
  first : ∀ j, W.lab j (at' 0) = f j
  later : ∀ j t, W.lab j (at' (t + 1)) = W.ℓ j

/-- Prices, incomes and ballots of the economy at rest. -/
theorem rest_facts (b : VoteBase W.toVData lbar) (h : Rests W c l f) :
    let z := still W.P.K0 (capTot W.P) W.tlo
    (∀ n, kN (W.full c) plain z n = W.P.K0) ∧ (∀ n, W.r c z n = rate W l) ∧
      (∀ j n, W.y c z j n = W.lab j n * wages W l) ∧ (∀ n, capOut (W.full c) plain z n = capTot W.P) ∧
      ∀ a n θ, yInv (W.full c) plain z a n θ = W.y c z := by
  intro z
  set K := W.P.K0 with hKd
  set C := capTot W.P with hCd
  have hK : 0 < K := b.reg.K0_pos
  have hC : 0 < C := capTot_pos b.reg
  have eK : ∀ n, kN (W.full c) plain z n = K := fun n => by
    unfold kN; rcases (W.full c).tr.par n with _ | m <;> rfl
  have eC : ∀ n, cap (W.full c) z n = C := fun n => by
    unfold cap; rcases (W.full c).tr.par n with _ | m <;> rfl
  have ern : ∀ n, rnN (W.full c) plain z n = 0 := fun n => by
    unfold rnN; rw [eK, eC]
    refine le_antisymm (not_lt.1 fun h' => ?_) (b.mreg.rn_nonneg hC hK)
    exact absurd ((b.mreg.rn_pos_iff hC hK).1 h') (not_lt.2 h.plenty)
  have ebase : ∀ n, baseN (W.full c) z n = 0 := fun n => by
    unfold baseN
    rw [eC, show (W.full c).dc = 0 from h.wear, show (W.full c).cl n = c from rfl,
      max_eq_left (by linarith [h.floor]), mul_zero]
  have etop : ∀ n, topN (W.full c) plain z n = 0 := fun n => by
    unfold topN
    rw [ern, show (W.full c).dc = 0 from h.wear, sub_zero, one_mul, eC, max_eq_left (by
      show W.prod.D K - C ≤ 0; linarith [h.plenty]), mul_zero]
    exact min_eq_right (add_nonneg le_rfl (mul_nonneg W.topUp_ok.1 (mul_nonneg (le_max_left _ _)
      (by unfold yN; rw [eC, eK]; exact (b.mreg.Y_pos hC hK).le))))
  have esp : ∀ n θ, spN (W.full c) plain z n θ = 0 := fun n θ => by
    unfold spN; rw [ebase, etop]; split_ifs <;> ring
  have ei : ∀ n, iN (W.full c) plain z n = 0 := fun n => esp n _
  refine ⟨eK, fun n => ?_, fun j n => ?_, fun n => ?_, fun a n θ => ?_⟩
  · show capI (W.full c) plain z n / kN (W.full c) plain z n = _
    unfold capI yN
    rw [ern, ei, eK, eC, show (W.full c).lam n = l from h.levy n]
    show ((W.prod.α - W.tlo * l) * W.prod.Y C K + (0 - 0) + (1 - W.P.δ) * K) / K = (W.prod.α - W.tlo * l) * W.prod.Y C K / K + (1 - W.P.δ)
    field_simp; ring
  · show W.lab j n * wgN (W.full c) plain z n = _
    unfold wgN yN
    rw [eK, eC, show (W.full c).lam n = l from h.levy n]; rfl
  · unfold capOut
    rw [ite_eq_left (inner_full n), ei, eC, show (W.full c).dc = 0 from h.wear]; ring
  · funext i m
    unfold yInv
    have e1 : capTh (W.full c) plain z n θ = capTh (W.full c) plain z n (z n 3) := by
      unfold capTh; rw [esp, esp]
    rw [ei, esp, e1, sub_self, sub_self, mul_zero, ite_self, ite_self, add_zero, add_zero]; rfl

/-- What `j` eats at every date. -/
noncomputable def meal (W : VInf Unit I κ J) (l : ℝ) (f : I → ℝ) (j : I) : ℝ :=
  (rate W l - 1) * held W l f j + W.ℓ j * wages W l

/-- Everybody eats a positive amount, the same at every date, and what a rival plan changes folds up to what it leaves at the end. -/
theorem rest_eats (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (h : Rests W c l f) (j : I) :
    let z := still W.P.K0 (capTot W.P) W.tlo
    0 < meal W l f j ∧ (∀ n, cN (W.house c) (W.r c z) (W.y c z) j (fun _ => held W l f j) n = meal W l f j) ∧
      ∀ (p : IHist Unit → ℝ) (N : ℕ), ∑ s ∈ range (N + 1), W.P.β j ^ s
        * (cN (W.house c) (W.r c z) (W.y c z) j p (at' s) - meal W l f j) = W.P.β j ^ N * (held W l f j - p (at' N)) := by
  intro z
  obtain ⟨-, er, ey, -, -⟩ := rest_facts b h
  have hK := b.reg.K0_pos
  have hR := h.patience j
  have hβ0 : 0 < W.P.β j := b.reg.β_pos j
  have hβ1 : W.P.β j < 1 := b.β_lt_one j
  set R := rate W l with hRd
  set w := wages W l with hwd
  set β := W.P.β j with hβ
  have hR1 : 1 < R := by
    by_contra h4
    have := mul_le_mul_of_nonneg_left (not_lt.1 h4) hβ0.le
    linarith
  have hw0 : 0 < w := by
    refine mul_pos ?_ (b.mreg.Y_pos (capTot_pos b.reg) hK)
    have hl1 : l ≤ lbar := h.levy (at' 0) ▸ ho.lam_le _
    have e1 : (1 - W.tlo) * l ≤ (1 - W.tlo) * lbar :=
      mul_le_mul_of_nonneg_left hl1 (by linarith [b.tlo_le, b.thi_le_one])
    linarith [b.wage_ok]
  have hf0 : 0 ≤ f j := by
    have := W.keep.lab_low j (at' 0)
    rw [h.first] at this
    exact (mul_nonneg W.keep.lq_pos.le (b.ℓ_nonneg j)).trans this
  have em : meal W l f j = (R - 1) * (W.x0 j * W.P.K0) + (β * W.ℓ j + (1 - β) * f j) * w := by
    unfold meal held; linear_combination (-(W.ℓ j - f j) * w) * hR
  have e0 : R * (W.x0 j * W.P.K0) + f j * w - held W l f j = meal W l f j := by
    unfold meal held; linear_combination ((W.ℓ j - f j) * w) * hR
  refine ⟨?_, fun n => ?_, fun p N => ?_⟩
  · rw [em]
    have h2 := mul_nonneg (sub_pos.2 hR1).le (mul_nonneg (b.x0_nonneg j) hK.le)
    have h3 := mul_nonneg (mul_nonneg (sub_pos.2 hβ1).le hf0) hw0.le
    have h5 := mul_nonneg (mul_nonneg hβ0.le (b.ℓ_nonneg j)) hw0.le
    rcases b.able j with h4 | h4
    · linarith [mul_pos (mul_pos hβ0 h4) hw0]
    · linarith [mul_pos (sub_pos.2 hR1) (mul_pos h4 hK)]
  · rw [at_eq n]
    rcases n.1 with _ | t
    · unfold cN; rw [ain_zero, er, ey, h.first]; exact e0
    · unfold cN; rw [ain_succ, er, ey, h.later]; unfold meal; ring
  · induction N with
    | zero =>
      rw [sum_range_one, ← e0]
      unfold cN
      rw [ain_zero, er, ey, h.first]
      ring
    | succ N ih =>
      rw [sum_range_succ, ih]
      unfold cN
      rw [ain_succ, er, ey, h.later, pow_succ]
      unfold meal
      linear_combination (β ^ N * (p (at' N) - held W l f j)) * hR

/-- **An equilibrium in which loans are used (PROVED).** In an economy that rests, take any limits `b j` that are not below zero and allow what each household owes. Then the first capital, capacity and split at every date, with the claims
`held`, are a vote equilibrium with no last date and loans. -/
theorem loans_used (hb : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (h : Rests W c l f) {b : I → ℝ}
    (hl : ∀ j, -b j ≤ held W l f j) :
    VoteEqB W b c (still W.P.K0 (capTot W.P) W.tlo) (fun j _ => held W l f j) := by
  classical
  obtain ⟨eK, er, ey, eco, eiv⟩ := rest_facts hb h
  set z := still W.P.K0 (capTot W.P) W.tlo with hz
  have hfe := fun j => rest_eats hb ho h j
  have hpos : ∀ j n, 0 < cN (W.house c) (W.r c z) (W.y c z) j (fun _ => held W l f j) n := fun j n => by
    rw [(hfe j).2.1]; exact (hfe j).1
  have hbest : ∀ j p, LimitsB (W.house c) (b j) j p → (∀ n, 0 < cN (W.house c) (W.r c z) (W.y c z) j p n) →
      ∀ ε > 0, ∀ᶠ N in atTop,
        valN (W.at c z (W.y c z)) 0 j p N ≤ valN (W.at c z (W.y c z)) 0 j (fun _ => held W l f j) N + ε := by
    intro j p hp hpc ε hε
    obtain ⟨he0, hcc, hfold⟩ := hfe j
    set e := meal W l f j
    set u' := e ^ (-W.σ j) with hu'
    have hu0 : 0 < u' := Real.rpow_pos_of_pos he0 _
    have hσ1 := hb.σ_gt_one j
    have hβ0 : 0 < W.P.β j := hb.reg.β_pos j
    have hβ1 : W.P.β j < 1 := hb.β_lt_one j
    have hgain : ∀ N, valN (W.at c z (W.y c z)) 0 j p (N + 1)
        ≤ valN (W.at c z (W.y c z)) 0 j (fun _ => held W l f j) (N + 1) + u' * (held W l f j + b j) * W.P.β j ^ N := fun N => by
      rw [val_line ho hpc, val_line ho (hpos j)]
      have h1 : ∀ s ∈ range (N + 1), W.P.β j ^ s
          * crraUtility (W.σ j) (cN (W.house c) (W.r c z) (W.y c z) j p (at' s))
          ≤ W.P.β j ^ s * crraUtility (W.σ j) (cN (W.house c) (W.r c z) (W.y c z) j (fun _ => held W l f j) (at' s))
            + u' * (W.P.β j ^ s * (cN (W.house c) (W.r c z) (W.y c z) j p (at' s) - e)) := fun s _ => by
        rw [hcc]
        have h2 := (crra_supergradient_general (by linarith : 0 < W.σ j) (by linarith) he0).2 _ (hpc (at' s))
        have h3 := mul_le_mul_of_nonneg_left h2 (pow_pos hβ0 s).le
        linarith
      refine (sum_le_sum h1).trans ?_
      rw [sum_add_distrib, ← mul_sum, hfold]
      have h4 := mul_le_mul_of_nonneg_left (hp (at' N)).1 (mul_pos hu0 (pow_pos hβ0 N)).le
      linarith
    have ht : Tendsto (fun N : ℕ => u' * (held W l f j + b j) * W.P.β j ^ N) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).const_mul (u' * (held W l f j + b j))
    obtain ⟨N0, hN0⟩ := eventually_atTop.1 (ht.eventually_lt_const hε)
    filter_upwards [eventually_ge_atTop (N0 + 1)] with N hN
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    linarith [hgain N', hN0 N' (by omega)]
  -- a ballot that leaves incomes as they are gives nobody a gain
  have hstay : ∀ n y', y' = W.y c z → ¬ MovesB W b c z (fun j _ => held W l f j) n y' := by
    rintro n y' rfl ⟨G, hG, hg⟩
    obtain ⟨i, hi⟩ := decisive_nonempty (W.keep.quota hb.quota n) (fun j => le_max_left 0 _) hG
    obtain ⟨p, hp, -, hpc, η, hη, hfr⟩ := hg i hi
    obtain ⟨N, h1, h2⟩ := (hfr.and_eventually (hbest i p hp hpc (η / 2) (half_pos hη))).exists
    linarith
  have hlo : ∀ n, W.lo n = W.tlo ∧ W.hi n = W.tlo := fun n => by
    have h1 := W.keep.lo_ge n
    have h2 := W.keep.lo_le hb.tlo_le n
    have h3 := W.keep.hi_le n
    have h4 := h.split
    exact ⟨by linarith, by linarith⟩
  refine
    { limits := fun j n => ⟨hl j, fun h0 => absurd ((h.opened n).symm.trans h0) one_ne_zero⟩
      pos := hpos
      best := hbest
      clear := fun n => ?_
      build := fun n => (eco n).symm
      split_mem := fun n => ⟨(hlo n).1.le, (hlo n).2.ge⟩
      share_mem := fun n => ⟨le_rfl, zero_le_one⟩
      split_unbeaten := fun n τ hτ => ?_
      invest_unbeaten := fun n θ _ => hstay n _ (eiv _ n θ) }
  · -- what some owe, others hold
    show W.P.K0 = ∑ j, held W l f j
    have hR0 : 0 < rate W l := by
      obtain ⟨j0⟩ : Nonempty I := by
        by_contra hne
        rw [not_nonempty_iff] at hne
        have := hb.ℓ_sum
        rw [univ_eq_empty, sum_empty] at this
        exact zero_ne_one this
      by_contra hn
      linarith [h.patience j0, mul_nonpos_of_nonneg_of_nonpos (hb.reg.β_pos j0).le (not_lt.1 hn)]
    have hβe : ∀ j, W.P.β j = 1 / rate W l := fun j => eq_div_of_mul_eq hR0.ne' (h.patience j)
    have hs : ∑ j, f j = 1 := by
      rw [← W.keep.lab_sum hb.ℓ_sum (at' 0)]; exact sum_congr rfl fun j _ => (h.first j).symm
    have h1 : ∀ j, held W l f j = W.x0 j * W.P.K0 - W.ℓ j * (1 / rate W l * wages W l) + f j * (1 / rate W l * wages W l) := fun j => by
      unfold held; rw [hβe]; ring
    rw [sum_congr rfl fun j _ => h1 j, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, ← sum_mul, hs, hb.ℓ_sum, hb.x0_sum]
    ring
  · have h1 : τ = z n 2 := le_antisymm (hτ.2.trans (hlo n).2.le) ((hlo n).1.ge.trans hτ.1)
    refine hstay n _ ?_
    funext i m
    unfold ySplit VInf.y
    rw [h1, sub_self, zero_mul, zero_mul, ite_self, add_zero]

/-- **Who borrows (PROVED).** Household `j` owes exactly when what it lacks at the first date, in present value, is more than its first claims. -/
theorem who_borrows (j : I) : held W l f j < 0 ↔ W.x0 j * W.P.K0 < (W.ℓ j - f j) * (W.P.β j * wages W l) := sub_neg

/-- A gap that does not close: eating less than `e` by `d` or more costs more than the slope at `e` says, by a fixed amount. -/
theorem gap {σ e d : ℝ} (hσ : 1 < σ) (he : 0 < e) (hd : 0 < d) :
    ∃ g > 0, ∀ x, 0 < x → x ≤ e - d → crraUtility σ x ≤ crraUtility σ e + e ^ (-σ) * (x - e) - g := by
  rcases le_or_gt (e - d) 0 with h | h
  · exact ⟨1, one_pos, fun x h1 h2 => absurd h1 (not_lt.2 (h2.trans h))⟩
  have hsc := CompleteLoopTreeRange.crra_sconc (zero_lt_one.trans hσ) hσ.ne'
  have hsg := (crra_supergradient_general (zero_lt_one.trans hσ) hσ.ne' he).2
  have h1 := hsc.2 (Set.mem_Ioi.2 he) (Set.mem_Ioi.2 h) (by linarith : e ≠ e - d) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have h2 := hsg (1 / 2 * e + 1 / 2 * (e - d)) (by linarith)
  simp only [smul_eq_mul] at h1
  refine ⟨crraUtility σ e - e ^ (-σ) * d - crraUtility σ (e - d), by linarith, fun x hx hxe => ?_⟩
  have hex : 0 < e - x := by linarith
  set t := d / (e - x) with ht
  have t0 : 0 < t := div_pos hd hex
  have t1 : t ≤ 1 := (div_le_one hex).2 (by linarith)
  have h3 := hsc.concaveOn.2 (Set.mem_Ioi.2 hx) (Set.mem_Ioi.2 he) t0.le (by linarith : 0 ≤ 1 - t) (by ring)
  simp only [smul_eq_mul] at h3
  have h4 : t * x + (1 - t) * e = e - d := by
    have : t * (e - x) = d := div_mul_cancel₀ _ hex.ne'
    linarith
  rw [h4] at h3
  -- `h3` gives the change per unit of `t`
  set g := crraUtility σ e - e ^ (-σ) * d - crraUtility σ (e - d) with hg
  have hg0 : 0 < g := by linarith
  have h5 : t * (crraUtility σ x - crraUtility σ e) ≤ t * (e ^ (-σ) * (x - e) - g) := by
    have h6 : t * (e ^ (-σ) * (x - e)) = -(e ^ (-σ) * d) := by
      have : t * (e - x) = d := div_mul_cancel₀ _ hex.ne'
      linear_combination (-(e ^ (-σ))) * this
    have h7 := mul_le_of_le_one_left hg0.le t1
    rw [mul_sub, mul_sub, h6]
    linarith
  linarith [le_of_mul_le_mul_left h5 t0]

/-- **The loan helps (PROVED).** Household `j` would hold `held`. Under a limit `l'` that lets it owe `d` less than that, every plan is worth less by a fixed amount, at the same prices. -/
theorem loan_helps (hb : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (h : Rests W c l f) {j : I} {l' d : ℝ} (hd : 0 < d)
    (hl : held W l f j + d ≤ -l') :
    let z := still W.P.K0 (capTot W.P) W.tlo
    ∃ g > 0, ∀ p, LimitsB (W.house c) l' j p → (∀ n, 0 < cN (W.house c) (W.r c z) (W.y c z) j p n) →
      ∀ N ≥ 1, valN (W.at c z (W.y c z)) 0 j p N + g ≤ valN (W.at c z (W.y c z)) 0 j (fun _ => held W l f j) N := by
  intro z
  obtain ⟨he0, hcc, hfold⟩ := rest_eats hb ho h j
  set e := meal W l f j
  have hσ1 := hb.σ_gt_one j
  have hβ0 : 0 < W.P.β j := hb.reg.β_pos j
  have hu0 : 0 < e ^ (-W.σ j) := Real.rpow_pos_of_pos he0 _
  obtain ⟨g, hg, hgap⟩ := gap hσ1 he0 hd
  refine ⟨g, hg, fun p hp hpc N hN => ?_⟩
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  rw [val_line ho hpc, val_line ho (fun n => by rw [hcc]; exact he0)]
  have h0 : cN (W.house c) (W.r c z) (W.y c z) j p (at' 0) ≤ e - d := by
    have h1 := hfold p 0
    simp only [zero_add, sum_range_one, pow_zero, one_mul] at h1
    linarith [(hp (at' 0)).1]
  have h1 : ∀ s ∈ range (N' + 1), W.P.β j ^ s
      * crraUtility (W.σ j) (cN (W.house c) (W.r c z) (W.y c z) j p (at' s))
      ≤ W.P.β j ^ s * crraUtility (W.σ j) (cN (W.house c) (W.r c z) (W.y c z) j (fun _ => held W l f j) (at' s))
        + e ^ (-W.σ j) * (W.P.β j ^ s * (cN (W.house c) (W.r c z) (W.y c z) j p (at' s) - e)) - if s = 0 then g else 0 := fun s _ => by
    rw [hcc]
    split_ifs with hs
    · subst hs
      have := hgap _ (hpc (at' 0)) h0
      simp only [pow_zero, one_mul]; linarith
    · have h2 := (crra_supergradient_general (by linarith : 0 < W.σ j) (by linarith) he0).2 _ (hpc (at' s))
      have h3 := mul_le_mul_of_nonneg_left h2 (pow_pos hβ0 s).le
      linarith
  have h2 := sum_le_sum h1
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, hfold, sum_ite_eq' (range (N' + 1)) 0 fun _ => g,
    ite_eq_left (mem_range.2 (Nat.succ_pos N'))] at h2
  have h4 : held W l f j - p (at' N') ≤ 0 := by linarith [(hp (at' N')).1]
  have h5 := mul_nonpos_of_nonneg_of_nonpos (mul_pos hu0 (pow_pos hβ0 N')).le h4
  linarith

/-! ## Witness at yearly numbers -/

section Example

open CompleteLoopTreeRangeWitness CompleteLoopCapitalRange

/-- Parts of all wages at the first date. -/
noncomputable def firstPart : Fin 2 → ℝ := ![3 / 4, 1 / 4]

/-- Parts of all wages: a half each, but for the first date. -/
noncomputable def lateLab (j : Fin 2) (n : IHist Unit) : ℝ := if n.1 = 0 then firstPart j else 1 / 2

/-- The yearly economy at rest. The first household holds all first claims. The second earns a quarter of all wages in the first year and half of them after. The levy is 1% of output and falls on wages. -/
noncomputable def lateW (K q : ℝ) : VInf Unit (Fin 2) (Fin 1) (Fin 1) :=
  { twinD q 0 0 0 with
    P := restP K q, prod := fixedL (restP K q), x0 := ![1, 0]
    lam := fun _ => 1 / 100, kap := fun _ => 1, pr := fun _ => 1
    lq := 1 / 2, lab := lateLab
    keep :=
      { lq_pos := by norm_num
        lq_le := by norm_num
        lab_low := fun j n => by
          show 1 / 2 * (1 / 2 : ℝ) ≤ _
          unfold lateLab firstPart; split_ifs <;> fin_cases j <;> norm_num
        lab_sum := fun _ n => by unfold lateLab firstPart; split_ifs <;> norm_num [Fin.sum_univ_two]
        lab_shut := fun _ _ _ h0 _ => absurd h0 one_ne_zero
        lo_ge := fun _ => le_rfl
        lo_le := fun h _ => h
        hi_le := fun _ => le_rfl
        quota := fun h _ => h
        cont := fun h _ j => h j } }

theorem lateW_base {K q : ℝ} (hK : 0 < K) (hq : 0 < q) : VoteBase (lateW K q).toVData (1 / 50) :=
  { twinD_base (q := q) (lo := 0) (hi := 0) (d := 0) hq le_rfl le_rfl zero_le_one le_rfl one_pos with
    reg := restP_regular hK hq
    mreg := fixedL_reg (restP_regular hK hq) (by norm_num [restP, twinP, scarceP, ordP])
    top := fixedL_top (restP_regular hK hq) (by norm_num [restP, twinP, scarceP, ordP])
    able := fun _ => Or.inl (by show (0 : ℝ) < 1 / 2; norm_num)
    x0_nonneg := fun j => by
      show 0 ≤ (![1, 0] : Fin 2 → ℝ) j
      fin_cases j <;> norm_num
    x0_sum := by show ∑ j, (![1, 0] : Fin 2 → ℝ) j = 1; rw [Fin.sum_univ_two]; simp }

/-- **Witness: a worker borrows (PROVED).** Yearly numbers. The second household has no claims. It earns a quarter of all wages in the first year and half of them after. There is a vote equilibrium with no last date in which it owes `6/25` of a year's
wages of the whole economy at every date. A limit of a quarter of those wages serves for both. The first household holds all of the capital and that loan. -/
theorem loans_witness : ∃ (K q w : ℝ) (z : Plan (IHist Unit)) (a : Fin 2 → IHist Unit → ℝ), 0 < K ∧ 0 < w ∧
    VoteBase (lateW K q).toVData (1 / 50) ∧ InfOK (lateW K q) (1 / 50) 0 ∧ VoteEqB (lateW K q) (fun _ => w / 4) q z a ∧
    (∀ n, (lateW K q).y q z 1 n = if n.1 = 0 then w / 4 else w / 2) ∧
    ∀ n, a 1 n = -(6 / 25 * w) ∧ a 0 n = K + 6 / 25 * w := by
  obtain ⟨K, q, hK, hq, hD, hR⟩ := rest_level
  have b := lateW_base hK hq
  have ho : InfOK (lateW K q) (1 / 50) 0 := line_ok rfl rfl rfl
  have hcq : capTot (lateW K q).P = q := by show ∑ _j : Fin 1, q = q; simp
  have eα : (lateW K q).prod.α = 33 / 100 := by show (twinP q).α = _; norm_num [twinP, scarceP, ordP]
  have eδ : (lateW K q).P.δ = 2 / 25 := by show (twinP q).δ = _; norm_num [twinP, scarceP, ordP]
  have h : Rests (lateW K q) q (1 / 100) firstPart :=
    { opened := fun _ => rfl, levy := fun _ => rfl, wear := rfl
      plenty := by rw [hcq]; exact hD.le
      floor := hcq.ge
      split := rfl
      patience := fun j => by
        unfold rate
        rw [hcq, eα, eδ]
        show 24 / 25 * ((33 / 100 - 0 * (1 / 100)) * (fixedL (restP K q)).Y q K / K + (1 - 2 / 25)) = 1
        linear_combination hR
      first := fun j => by show lateLab j (at' 0) = _; unfold lateLab; exact ite_eq_left rfl
      later := fun j t => by show lateLab j (at' (t + 1)) = _; unfold lateLab; exact ite_eq_right (Nat.succ_ne_zero t) }
  set w := wages (lateW K q) (1 / 100) with hw
  have hw0 : 0 < w := by
    have eω : (lateW K q).prod.ω = 62 / 100 := by
      show 1 - (twinP q).α - (twinP q).γ = _; norm_num [twinP, scarceP, ordP]
    refine mul_pos ?_ (b.mreg.Y_pos (capTot_pos b.reg) hK)
    rw [eω]; show (0 : ℝ) < 62 / 100 - (1 - 0) * (1 / 100); norm_num
  have h1 : held (lateW K q) (1 / 100) firstPart 1 = -(6 / 25 * w) := by
    show 0 * K - (1 / 2 - 1 / 4) * (24 / 25 * w) = _; ring
  have h0 : held (lateW K q) (1 / 100) firstPart 0 = K + 6 / 25 * w := by
    show 1 * K - (1 / 2 - 3 / 4) * (24 / 25 * w) = _; ring
  refine ⟨K, q, w, _, _, hK, hw0, b, ho, loans_used b ho h (b := fun _ => w / 4) (fun j => ?_), fun n => ?_, fun n => ⟨h1, h0⟩⟩
  · fin_cases j
    · show _ ≤ held (lateW K q) (1 / 100) firstPart 0
      rw [h0]; linarith
    · show _ ≤ held (lateW K q) (1 / 100) firstPart 1
      rw [h1]; linarith
  · rw [(rest_facts b h).2.2.1]
    show lateLab 1 n * w = _
    unfold lateLab; split_ifs
    · show 1 / 4 * w = _; ring
    · ring

end Example

/-- **NEGATIVE: not with the limit zero (PROVED).** Where somebody owes at some node, the allocation is not an equilibrium for the limit zero of the core. -/
theorem limit_zero_NEGATIVE {S : Type*} [Fintype S] {V : VInf S I κ J} {z : Plan (IHist S)} {a : I → IHist S → ℝ} {j : I} {n : IHist S}
    (h : a j n < 0) : ¬ VoteEqB V (fun _ => 0) c z a := fun hv => by
  have := (hv.limits j n).1; linarith

end CompleteLoopLoansUsed

#print axioms CompleteLoopLoansUsed.rest_facts
#print axioms CompleteLoopLoansUsed.rest_eats
#print axioms CompleteLoopLoansUsed.loans_used
#print axioms CompleteLoopLoansUsed.who_borrows
#print axioms CompleteLoopLoansUsed.gap
#print axioms CompleteLoopLoansUsed.loan_helps
#print axioms CompleteLoopLoansUsed.lateW_base
#print axioms CompleteLoopLoansUsed.loans_witness
#print axioms CompleteLoopLoansUsed.limit_zero_NEGATIVE
