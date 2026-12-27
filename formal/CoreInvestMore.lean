/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopWitness
import CompleteLoopPlanUnique
import CompleteLoopLongShareWorkers
import CompleteLoopOutcomes
import CorePriceWhenShut
import CompleteLoopAmendForever
import CompleteLoopBorrowZero

/-!
# Compute paid for from more than its own rent

In the core new compute is paid from the rent that compute earns, and from nothing else. So where compute is plentiful today nothing can be built,
even when next year needs more. `topUp` in `VData` loosens this: a part `φ` of what claims earn from output, counted as if they bore the whole levy,
may be added to the rent. It is below one, and zero unless an economy says otherwise. This file says what that changes.

The owners pay for what is built, each by its claims, out of what claims pay in that year. A household without claims pays nothing now.

## PROVED

- `room_loop`: for every economy of the core and every `φ` below one there is an equilibrium with votes and no last date.
- `old_cap_test`, exact: an equilibrium in which the rent alone pays stays one with the part `φ`, prices, claims, capital, compute and the split
  unchanged, **if and only if** at no node a group that decides gains, all of it, from some amount above the rent, within the new limit and
  within what the next date needs. So where the rent covers what the next date needs, the old limit held nobody back.

## NEGATIVE

- `rent_only_NEGATIVE`: the old limit can hold a majority back. Yearly technology, a first capital of one, one owner, three workers who start with
  nothing, one vote each. At the first date compute earns nothing. With `φ` one half there is an equilibrium, and every equilibrium invests there.
  With the rent alone nothing is invested, and none of its equilibria is one of the wider economy.
- `no_limit_NEGATIVE`: with no limit at all there may be **no** equilibrium. Two dates, the same people and technology, little compute at the start and
  dear to build. Workers pay nothing now and earn more next year, so they vote for nearly all that next year can use. The owner can then only live if next
  year's capital is tiny, and in so poor a year everybody would rather have saved. With any `φ` below one the same economy has an equilibrium.

So some limit on what a majority may charge to the owners is needed for the theorem. It need not be the rent.

## Limits

- `φ` is given from outside, one number for the economy. How it is chosen is **OPEN**.
- `φ` equal to one, and a limit that also counts old capital, are **OPEN**. The floor under capital in `room_loop` goes to zero as `φ` goes to one, by
  this proof.
- `no_limit_NEGATIVE` has two dates and no risk, and one vote each. With no last date, or when only claims vote, it is **OPEN**. `FreeEq` is `VoteEq` with
  the share of investment read as an amount. It is a definition of this file, used only for that result.
- In `rent_only_NEGATIVE` the levy is certain and financing never closes. The floor on compute is at most `4/25`, so that keeping it costs nothing at the first date.
- `old_cap_test` keeps everything but the ballot as it was. It does not say where the economy goes when the test fails.
- `old_cap_test` takes two facts as given: the links at every node (`NodeLinks`), and that the floor on compute fits under the old top. The equilibria of the
  existence theorem have both.
- In `no_limit_NEGATIVE` the workers take the owner's plan and all returns as given. They don't count that the owner couldn't pay. So it says that such
  votes and best plans can't fit together, and not that people who saw this would vote the same way.
- Nothing is said about who is better off. The numbers are examples and are not fitted to data.
-/

namespace CoreInvestMore

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopRationed
  CompleteLoopTree CompleteLoopTreeInf CompleteLoopNodeRange CompleteLoopVoteTreeHouse
  CompleteLoopVoteTree CompleteLoopVoteTreeRange CompleteLoopVoteNode CompleteLoopVoteTreeCut
  CompleteLoopVoteMarket CompleteLoopVoteEconomy CrraGeneralSigma
open CompleteLoopTreeRangeInfinite (ich ipar_ich crraE crraE_eq)
open CompleteLoopWitness (links_of_vote)

universe u

section Room

variable {S : Type u} [Fintype S] {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- The same economy, in which the part `φ` of what claims earn may be added to the rent that pays for compute. -/
def more (W : VInf S I κ J) (φ : ℝ) (h : 0 ≤ φ ∧ φ < 1) : VInf S I κ J :=
  { W with topUp := φ, topUp_ok := h }

variable {W : VInf S I κ J} {φ lbar : ℝ} {hφ : 0 ≤ φ ∧ φ < 1} {k : ℕ}

omit [Fintype S] in
theorem more_base (b : VoteBase W.toVData lbar) : VoteBase (more W φ hφ).toVData lbar :=
  { b with }

theorem more_ok (h : InfOK W lbar k) : InfOK (more W φ hφ) lbar k :=
  ⟨h.lam_nonneg, h.lam_le, h.open_or, h.rows, h.pr_pos, h.pr_root, h.pr_sum⟩

/-- **There is an equilibrium for every part below one (PROVED).** -/
theorem room_loop [DecidableEq S] [Nonempty S] [Nonempty I] (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hj : ∀ j, 0 < W.ℓ j ∨ W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1) (hφ : 0 ≤ φ ∧ φ < 1) :
    ∃ (m0 M c ch : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ), 0 < m0 ∧ 0 < c ∧
      (more W φ hφ).VoteEq c z a ∧ (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, c ≤ z n 1 ∧ z n 1 ≤ ch) ∧
      ∀ n, NodeLinks ((more W φ hφ).full c) z a n := by
  obtain ⟨m0, M, c, ch, z, a, h1, h2, hv, h3, h4, hfull, hzB⟩ :=
    vote_equilibrium_no_last_date (W := more W φ hφ) (more_base b) (more_ok ho) hj
  exact ⟨m0, M, c, ch, z, a, h1, h2, hv, h3, h4, fun n =>
    (links_of_vote (W := more W φ hφ) (more_base b) ho.lam_nonneg ho.lam_le hv h1 h2 h3 (fun n => (h4 n).1) hfull hzB n).1⟩

end Room

/-! ## When the old limit held nobody back -/

section Test

variable {S : Type u} [Fintype S] {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  {W : VInf S I κ J} {φ c : ℝ} {hφ : 0 ≤ φ ∧ φ < 1} {z : Plan (IHist S)} {a : I → IHist S → ℝ}

open Classical in
/-- Incomes when investment at node `n` becomes the amount `x`: the owners of claims pay for it there, and incomes at the next nodes move
with capacity. Prices, claims and every other decision stay. -/
noncomputable def yAmt (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ) (n : IHist S) (x : ℝ) (j : I) (k : IHist S) : ℝ :=
  W.y c z j k
    + ((if k = n then xN (W.full c) plain z a n j * (iN (W.full c) plain z n - x) else 0)
      + if (W.full c).tr.par k = some n then
          incN (W.full c) plain z a j k ((1 - W.dc) * cap (W.full c) z n + x / W.bc)
            - incN (W.full c) plain z a j k ((1 - W.dc) * cap (W.full c) z n + iN (W.full c) plain z n / W.bc) else 0)

omit [Fintype S] in
theorem yInv_amt (n : IHist S) (θ : ℝ) :
    yInv (W.full c) plain z a n θ = yAmt W c z a n (spN (W.full c) plain z n θ) := by
  funext j k
  unfold yInv yAmt
  congr 2 <;> split_ifs <;> rfl

/-- What the next date needs at node `n`, in goods. -/
noncomputable def need (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S)) (n : IHist S) : ℝ :=
  W.bc * max 0 (W.prod.D (z n 0) - (1 - W.dc) * cap (W.full c) z n)

/-- The same decisions, with investment written as a share of the wider range. -/
noncomputable def same (W : VInf S I κ J) (φ : ℝ) (hφ : 0 ≤ φ ∧ φ < 1) (c : ℝ) (z : Plan (IHist S)) : Plan (IHist S) := fun n =>
  ![z n 0, z n 1, z n 2, (iN (W.full c) plain z n - baseN (W.full c) z n)
    / (topN ((more W φ hφ).full c) plain z n - baseN (W.full c) z n)]

omit [Fintype S] in
theorem inner_all [Nonempty S] (n : IHist S) : Inner (W.full c) n := inner_full n

section Facts

variable [Nonempty S] (h0 : W.topUp = 0) (hC : ∀ n, 0 < cap (W.full c) z n) (hK : ∀ n, 0 < kN (W.full c) plain z n)
  (hP : MktReg W.prod) (hb : ∀ n, baseN (W.full c) z n ≤ topN (W.full c) plain z n)

omit [Fintype S] [Nonempty S] in
theorem same_K (n : IHist S) : kN ((more W φ hφ).full c) plain (same W φ hφ c z) n = kN (W.full c) plain z n := by
  unfold kN
  rcases h : ipar n with _ | m
  · rw [show (W.full c).tr.par n = none from h, show ((more W φ hφ).full c).tr.par n = none from h]; rfl
  · rw [show (W.full c).tr.par n = some m from h, show ((more W φ hφ).full c).tr.par n = some m from h]; rfl

omit [Fintype S] [Nonempty S] in
theorem same_C (n : IHist S) : cap ((more W φ hφ).full c) (same W φ hφ c z) n = cap (W.full c) z n := by
  unfold cap
  rcases h : ipar n with _ | m
  · rw [show (W.full c).tr.par n = none from h, show ((more W φ hφ).full c).tr.par n = none from h]; rfl
  · rw [show (W.full c).tr.par n = some m from h, show ((more W φ hφ).full c).tr.par n = some m from h]; rfl

omit [Fintype S] [Nonempty S] in
theorem same_Y (n : IHist S) : yN ((more W φ hφ).full c) plain (same W φ hφ c z) n = yN (W.full c) plain z n ∧
    rnN ((more W φ hφ).full c) plain (same W φ hφ c z) n = rnN (W.full c) plain z n := by
  unfold yN rnN; rw [same_K, same_C]; exact ⟨rfl, rfl⟩

omit [Fintype S] [Nonempty S] in
theorem same_base (n : IHist S) : baseN ((more W φ hφ).full c) (same W φ hφ c z) n = baseN (W.full c) z n := by
  unfold baseN; rw [same_C]; rfl

omit [Fintype S] [Nonempty S] in
theorem same_top (n : IHist S) : topN ((more W φ hφ).full c) plain (same W φ hφ c z) n = topN ((more W φ hφ).full c) plain z n := by
  have e1 : kN ((more W φ hφ).full c) plain z n = kN (W.full c) plain z n := rfl
  have e2 : cap ((more W φ hφ).full c) z n = cap (W.full c) z n := rfl
  unfold topN topUpN rnN yN
  rw [same_K, same_C, e1, e2]; rfl

omit [Fintype S] [Nonempty S] in
/-- The wider top, in plain terms. -/
theorem wide_top (n : IHist S) : topN ((more W φ hφ).full c) plain z n
    = min (rnN (W.full c) plain z n + φ * (max 0 (W.prod.α - W.lam n) * yN (W.full c) plain z n)) (need W c z n) := rfl

include h0 in
omit [Fintype S] [Nonempty S] in
theorem old_top (n : IHist S) : topN (W.full c) plain z n = min (rnN (W.full c) plain z n) (need W c z n) := by
  unfold topN; rw [topUpN_zero _ _ _ h0, add_zero]; rfl

include h0 hC hK hP in
omit [Fintype S] [Nonempty S] in
theorem top_le (n : IHist S) : topN (W.full c) plain z n ≤ topN ((more W φ hφ).full c) plain z n := by
  rw [old_top (c := c) (z := z) h0, wide_top]
  exact min_le_min_right _ (le_add_of_nonneg_right (mul_nonneg hφ.1 (mul_nonneg (le_max_left _ _) (hP.Y_pos (hC n) (hK n)).le)))

omit [Fintype S] in
include h0 hC hK hP hb in
/-- Investment is the same amount. -/
theorem same_i (n : IHist S) : iN ((more W φ hφ).full c) plain (same W φ hφ c z) n = iN (W.full c) plain z n := by
  have h1 := top_le (hφ := hφ) h0 hC hK hP n
  have h2 : iN (W.full c) plain z n = baseN (W.full c) z n + z n 3 * (topN (W.full c) plain z n - baseN (W.full c) z n) :=
    ite_eq_left (inner_all n)
  have h3 : iN ((more W φ hφ).full c) plain (same W φ hφ c z) n = baseN (W.full c) z n
      + (iN (W.full c) plain z n - baseN (W.full c) z n) / (topN ((more W φ hφ).full c) plain z n - baseN (W.full c) z n)
        * (topN ((more W φ hφ).full c) plain z n - baseN (W.full c) z n) := by
    rw [← same_base (hφ := hφ), ← same_top (hφ := hφ)]
    exact ite_eq_left (inner_all (W := more W φ hφ) n)
  rw [h3]
  rcases (sub_nonneg.2 ((hb n).trans h1)).eq_or_lt with h4 | h4
  · have h5 : topN (W.full c) plain z n - baseN (W.full c) z n = 0 := by linarith [hb n]
    rw [← h4, h2, h5]; ring
  · rw [div_mul_cancel₀ _ h4.ne']; ring

omit [Fintype S] [Nonempty S] in
theorem same_x (n : IHist S) : xN ((more W φ hφ).full c) plain (same W φ hφ c z) a n = xN (W.full c) plain z a n := by
  funext j; unfold xN; rw [same_K]; rfl

omit [Fintype S] [Nonempty S] in
theorem same_inc (j : I) (k : IHist S) (C : ℝ) : incN ((more W φ hφ).full c) plain (same W φ hφ c z) a j k C = incN (W.full c) plain z a j k C := by
  unfold incN; rw [same_K, same_x]; rfl

omit [Fintype S] in
include h0 hC hK hP hb in
/-- Returns and incomes are the same. -/
theorem same_nums : (more W φ hφ).r c (same W φ hφ c z) = W.r c z ∧ (more W φ hφ).y c (same W φ hφ c z) = W.y c z := by
  constructor
  · funext n
    show capI _ plain _ n / kN _ plain _ n = capI _ plain _ n / kN _ plain _ n
    unfold capI
    rw [same_i h0 hC hK hP hb, same_K, (same_Y n).1, (same_Y n).2]; rfl
  · funext j n
    show _ * wgN _ plain _ n = _ * wgN _ plain _ n
    unfold wgN
    rw [(same_Y n).1]; rfl

omit [Fintype S] in
include h0 hC hK hP hb in
theorem same_amt (n : IHist S) (x : ℝ) : yAmt (more W φ hφ) c (same W φ hφ c z) a n x = yAmt W c z a n x := by
  funext j k
  unfold yAmt
  rw [(same_nums (hφ := hφ) h0 hC hK hP hb).2, same_i h0 hC hK hP hb, same_x, same_inc, same_inc, same_C]; rfl

include h0 hC hK hP hb in
theorem same_moves (n : IHist S) (y' : I → IHist S → ℝ) :
    (more W φ hφ).Moves c (same W φ hφ c z) a n y' ↔ W.Moves c z a n y' := by
  obtain ⟨e1, e2⟩ := same_nums (hφ := hφ) (c := c) (z := z) h0 hC hK hP hb
  unfold VInf.Moves VInf.Gains VInf.at
  rw [e1, e2, same_x]; rfl

end Facts

/-- **When does an equilibrium of the old limit stay one? (PROVED, and exact.)** Take an equilibrium in which the rent alone pays for compute, and
let a part `φ` of what claims earn be added. Prices, claims, capital, compute and the split stay as they were. This is an equilibrium of the wider
economy if and only if at no node does a group that decides gain, all of it, from an amount `x` that is **more than the rent**, within the new
limit, and no more than the next date needs. So where compute's rent covers what the next date needs, the old limit never mattered. -/
theorem old_cap_test [Nonempty S] {lbar : ℝ} (b : VoteBase W.toVData lbar) (h0 : W.topUp = 0) (h : W.VoteEq c z a)
    (hl : ∀ n, NodeLinks (W.full c) z a n) (hb : ∀ n, baseN (W.full c) z n ≤ topN (W.full c) plain z n) :
    (more W φ hφ).VoteEq c (same W φ hφ c z) a ↔
      ∀ n x, rnN (W.full c) plain z n < x →
        x ≤ rnN (W.full c) plain z n + φ * (max 0 (W.prod.α - W.lam n) * yN (W.full c) plain z n) → x ≤ need W c z n →
        ¬ W.Moves c z a n (yAmt W c z a n x) := by
  have hC := fun n => (hl n).room
  have hK := fun n => (hl n).owned.1
  have hP := b.mreg
  obtain ⟨e1, e2⟩ := same_nums (hφ := hφ) (c := c) (z := z) h0 hC hK hP hb
  have ht := top_le (hφ := hφ) (c := c) (z := z) h0 hC hK hP
  have hsp : ∀ n θ, spN ((more W φ hφ).full c) plain (same W φ hφ c z) n θ
      = baseN (W.full c) z n + θ * (topN ((more W φ hφ).full c) plain z n - baseN (W.full c) z n) := fun n θ => by
    rw [← same_base (hφ := hφ), ← same_top (hφ := hφ)]
    exact ite_eq_left (inner_all (W := more W φ hφ) n)
  have hsp0 : ∀ n θ, spN (W.full c) plain z n θ
      = baseN (W.full c) z n + θ * (topN (W.full c) plain z n - baseN (W.full c) z n) := fun n θ => ite_eq_left (inner_all n)
  constructor
  · intro h' n x h1 h2 h3 hm
    have h4 : topN (W.full c) plain z n < x := by
      rw [old_top h0]; exact (min_le_left _ _).trans_lt h1
    have h5 : x ≤ topN ((more W φ hφ).full c) plain z n := by rw [wide_top]; exact le_min h2 h3
    have h6 : 0 < topN ((more W φ hφ).full c) plain z n - baseN (W.full c) z n := by linarith [hb n]
    refine h'.invest_unbeaten n ((x - baseN (W.full c) z n) / (topN ((more W φ hφ).full c) plain z n - baseN (W.full c) z n))
      ⟨div_nonneg (by linarith [hb n]) h6.le, (div_le_one h6).2 (by linarith)⟩ ?_
    rw [yInv_amt, same_amt h0 hC hK hP hb, same_moves h0 hC hK hP hb, hsp, div_mul_cancel₀ _ h6.ne', add_sub_cancel]
    exact hm
  · intro hno
    have h9 : ∀ n, iN ((more W φ hφ).full c) plain (same W φ hφ c z) n = iN (W.full c) plain z n := same_i h0 hC hK hP hb
    refine ⟨⟨h.limits, ?_, ?_, h.clear, fun n => ?_, h.split_mem, fun n => ?_⟩, fun n τ hτ => ?_, fun n θ hθ => ?_⟩
    · rw [e1, e2]; exact h.pos
    · unfold VInf.at; rw [e1, e2]; exact h.best
    · show z n 1 = _
      rw [h.build n]; unfold capOut
      rw [same_C, h9]; rfl
    · show (iN (W.full c) plain z n - _) / _ ∈ _
      have h1 : iN (W.full c) plain z n = _ := hsp0 n (z n 3)
      have h2 := h.share_mem n
      have h3 := mul_nonneg h2.1 (sub_nonneg.2 (hb n))
      have h4 := mul_le_mul_of_nonneg_right h2.2 (sub_nonneg.2 (hb n))
      exact ⟨div_nonneg (by linarith) (by linarith [hb n, ht n]), div_le_one_of_le₀ (by linarith [ht n]) (by linarith [hb n, ht n])⟩
    · rw [same_moves h0 hC hK hP hb]
      have e : ySplit ((more W φ hφ).full c) plain (same W φ hφ c z) a n τ = ySplit (W.full c) plain z a n τ := by
        funext j k
        show (more W φ hφ).y c (same W φ hφ c z) j k + _ = W.y c z j k + _
        rw [e2, same_x, (same_Y n).1]; rfl
      rw [e]; exact h.split_unbeaten n τ hτ
    · rw [yInv_amt, same_amt h0 hC hK hP hb, same_moves h0 hC hK hP hb, hsp]
      set x := baseN (W.full c) z n + θ * (topN ((more W φ hφ).full c) plain z n - baseN (W.full c) z n) with hx
      have h1 : baseN (W.full c) z n ≤ x := by
        rw [hx]; exact le_add_of_nonneg_right (mul_nonneg hθ.1 (by linarith [hb n, ht n]))
      have h2 : x ≤ topN ((more W φ hφ).full c) plain z n := by
        have := mul_le_mul_of_nonneg_right hθ.2 (show 0 ≤ topN ((more W φ hφ).full c) plain z n - baseN (W.full c) z n by linarith [hb n, ht n])
        rw [hx]; linarith
      rcases le_or_gt x (topN (W.full c) plain z n) with h3 | h3
      · -- the old ballot had this amount
        have h4 : ∃ t ∈ Set.Icc (0 : ℝ) 1, spN (W.full c) plain z n t = x := by
          rcases (hb n).eq_or_lt with h5 | h5
          · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [hsp0]; linarith⟩
          · have h6 := sub_pos.2 h5
            exact ⟨(x - baseN (W.full c) z n) / (topN (W.full c) plain z n - baseN (W.full c) z n),
              ⟨div_nonneg (by linarith) h6.le, (div_le_one h6).2 (by linarith)⟩, by rw [hsp0, div_mul_cancel₀ _ h6.ne']; ring⟩
        obtain ⟨t, ht1, ht2⟩ := h4
        rw [← ht2, ← yInv_amt]; exact h.invest_unbeaten n t ht1
      · rw [wide_top] at h2
        rw [old_top h0] at h3
        have h5 := h2.trans (min_le_right _ _)
        refine hno n x ?_ (h2.trans (min_le_left _ _)) h5
        rcases min_lt_iff.1 h3 with h6 | h6
        · exact h6
        · exact absurd h5 (not_le.2 h6)

end Test

/-! ## An economy in which the old limit does hold a majority back -/

section Example

open CompleteLoopLongShare CompleteLoopTreeRangeWitness CompleteLoopCapitalRange CompleteLoopJoins CompleteLoopOutcomes

/-- Yearly technology, patience `0.94` for everybody, and a first capital of one. -/
noncomputable def newP : CanonicalPrimitives (Fin 4) (Fin 1) (Fin 1) := { fourP with β := fun _ => 47 / 50, K0 := 1 }

theorem newP_regular : Regular newP :=
  { fourP_regular with
    β_pos := fun _ => by norm_num [newP]
    K0_pos := one_pos }

/-- One owner who never works and three workers who start with nothing. Each household has one vote, and more than half is needed. -/
noncomputable def newD : VData (Fin 4) (Fin 1) (Fin 1) :=
  { fourD with P := newP, x0 := ![1, 0, 0, 0], ℓ := ![0, 1 / 3, 1 / 3, 1 / 3], prod := fixedL newP, rule := headRule (Fin 4) }

theorem newD_base : VoteBase newD (1 / 50) where
  reg := newP_regular
  mreg := fixedL_reg newP_regular (by norm_num [newP, fourP, scarceP, ordP])
  top := fixedL_top newP_regular (by norm_num [newP, fourP, scarceP, ordP])
  β_lt_one := fun j => by norm_num [newD, newP]
  σ_gt_one := fun _ => by norm_num [newD, fourD]
  ℓ_nonneg := fun j => by fin_cases j <;> norm_num [newD]
  ℓ_sum := by simp [newD, Fin.sum_univ_four]; norm_num
  δ_pos := by norm_num [newD, newP, fourP, scarceP, ordP]
  δ_lt_one := by norm_num [newD, newP, fourP, scarceP, ordP]
  lbar_nonneg := by norm_num
  tlo_nonneg := le_rfl
  tlo_le := by norm_num [newD, fourD]
  thi_le_one := le_rfl
  cap_ok := by norm_num [newD, fourD, fixedL, newP, fourP, scarceP, ordP]
  wage_ok := by norm_num [newD, fourD, fixedL, newP, fourP, scarceP, ordP]
  x0_nonneg := fun j => by fin_cases j <;> norm_num [newD]
  x0_sum := by simp [newD, Fin.sum_univ_four]
  able := fun j => by fin_cases j <;> norm_num [newD]
  work_nonneg := fun _ _ _ _ _ => le_rfl
  work_sum := fun C K _ _ => by
    show ∑ _j : Fin 4, (0 : ℝ) = (1 - newP.α - newP.γ - (1 - newP.α - newP.γ)) * _
    simp
  dc_nonneg := by norm_num [newD, fourD]
  dc_lt_one := by norm_num [newD, fourD]
  bc_pos := by norm_num [newD, fourD]
  quota := le_rfl
  weights_cont := fun _ => continuous_const

/-- The economy with a certain levy of 1% and open financing. The rent alone pays for compute. -/
noncomputable def newW : VInf Unit (Fin 4) (Fin 1) (Fin 1) :=
  { newD with lam := fun _ => 1 / 100, kap := fun _ => 1, pr := fun _ => 1 }

theorem newW_ok : InfOK newW (1 / 50) 0 where
  lam_nonneg := fun _ => by norm_num [newW]
  lam_le := fun _ => by norm_num [newW]
  open_or := fun _ => Or.inr rfl
  rows := fun n => by rw [row_eq]; simp [newW]
  pr_pos := fun _ => one_pos
  pr_root := fun _ => rfl
  pr_sum := fun _ => by simp [newW]

theorem new_means (j : Fin 4) : 0 < newD.ℓ j ∨ newD.P.β j * (1 - newD.P.δ) ^ (1 - newD.σ j) < 1 := by
  fin_cases j
  · exact Or.inr ((four_means 1).resolve_left (by norm_num [fourD]))
  all_goals left; norm_num [newD]

/-! ### Numbers -/

theorem n_bse (K : ℝ) : bse newP K = 16 * K ^ (33 / 100 : ℝ) := by
  unfold bse FirmOptimalComputeDemand.base
  simp [newP, fourP, scarceP, ordP, CompleteLoopProduction.witY]

theorem n_D (K : ℝ) : computeAt newP K = (1 / 5 * K ^ (33 / 100 : ℝ)) ^ (20 / 19 : ℝ) := by
  have hu : uc newP = 4 := by
    norm_num [uc, JointComputeFactorChoice.unitCost, newP, fourP, scarceP, ordP, CompleteLoopProduction.witY]
  unfold computeAt FirmOptimalComputeDemand.Cstar
  rw [show FirmOptimalComputeDemand.base newP.A newP.α newP.γ K newP.Lbar = _ from n_bse K, hu]
  norm_num [newP, fourP, scarceP, ordP]
  congr 1; ring

theorem n_Y {K : ℝ} (hK : 0 < K) : outY newP K = 16 * K ^ (33 / 100 : ℝ) * (1 / 5 * K ^ (33 / 100 : ℝ)) ^ (1 / 19 : ℝ) := by
  have := Real.rpow_pos_of_pos hK (33 / 100 : ℝ)
  show bse newP K * computeAt newP K ^ newP.γ = _
  rw [n_bse, n_D, ← Real.rpow_mul (by positivity)]
  congr 2; norm_num [newP, fourP, scarceP, ordP]

/-- `x ^ (p / q) ≤ y` from whole powers. -/
theorem pow_up {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (p q : ℕ) (hq : q ≠ 0) (h : x ^ p ≤ y ^ q) : x ^ ((p : ℝ) / q) ≤ y := by
  have h1 : x ^ ((p : ℝ) / q) = (x ^ p) ^ ((q : ℝ)⁻¹) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx, div_eq_mul_inv]
  rw [h1]
  refine (Real.rpow_le_rpow (by positivity) h (by positivity)).trans (le_of_eq ?_)
  exact Real.pow_rpow_inv_natCast hy hq

/-- `y ≤ x ^ (p / q)` from whole powers. -/
theorem pow_dn {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (p q : ℕ) (hq : q ≠ 0) (h : y ^ q ≤ x ^ p) : y ≤ x ^ ((p : ℝ) / q) := by
  have h1 : x ^ ((p : ℝ) / q) = (x ^ p) ^ ((q : ℝ)⁻¹) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx, div_eq_mul_inv]
  rw [h1]
  exact (Real.pow_rpow_inv_natCast hy hq).ge.trans (Real.rpow_le_rpow (by positivity) h (by positivity))

theorem n_s : (114 / 100 : ℝ) ≤ (3 / 2 : ℝ) ^ (33 / 100 : ℝ) ∧ (3 / 2 : ℝ) ^ (33 / 100 : ℝ) ≤ 1144 / 1000 := by
  have h1 := pow_dn (x := 3 / 2) (y := 114 / 100) (by norm_num) (by norm_num) 33 100 (by norm_num) (by norm_num)
  have h2 := pow_up (x := 3 / 2) (y := 1144 / 1000) (by norm_num) (by norm_num) 33 100 (by norm_num) (by norm_num)
  norm_num at h1 h2 ⊢; exact ⟨h1, h2⟩

theorem n_D1 : computeAt newP 1 ≤ 1 / 5 := by
  rw [n_D, Real.one_rpow, mul_one]
  have h2 := pow_up (x := 1 / 5) (y := 1 / 5) (by norm_num) (by norm_num) 20 19 (by norm_num) (by norm_num)
  norm_num at h2 ⊢; exact h2

theorem n_D2 : computeAt newP (3 / 2) ≤ 218 / 1000 := by
  rw [n_D]
  have h2 := pow_up (x := 1 / 5 * (1144 / 1000)) (y := 218 / 1000) (by norm_num) (by norm_num) 20 19 (by norm_num) (by norm_num)
  refine (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left n_s.2 (by norm_num)) (by norm_num)).trans ?_
  norm_num at h2 ⊢; exact h2

theorem n_D3 : 1 / 5 < computeAt newP (3 / 2) := by
  rw [n_D]
  have h2 := pow_dn (x := 1 / 5 * (114 / 100)) (y := 201 / 1000) (by norm_num) (by norm_num) 20 19 (by norm_num) (by norm_num)
  refine lt_of_lt_of_le ?_ (Real.rpow_le_rpow (by norm_num) (mul_le_mul_of_nonneg_left n_s.1 (by norm_num)) (by norm_num))
  norm_num at h2 ⊢; linarith

theorem n_Y1 : 14 ≤ outY newP 1 := by
  rw [n_Y one_pos, Real.one_rpow, mul_one, mul_one]
  have h2 := pow_dn (x := 1 / 5) (y := 7 / 8) (by norm_num) (by norm_num) 1 19 (by norm_num) (by norm_num)
  norm_num at h2 ⊢; linarith

theorem n_Y2 : outY newP (3 / 2) ≤ 117 / 100 * outY newP 1 := by
  rw [n_Y one_pos, n_Y (by norm_num), Real.one_rpow, mul_one, mul_one, Real.mul_rpow (by norm_num) (by positivity)]
  have h0 : (0 : ℝ) ≤ (1 / 5 : ℝ) ^ (1 / 19 : ℝ) := by positivity
  have h2 := pow_up (x := 1144 / 1000) (y := 102 / 100) (by norm_num) (by norm_num) 1 19 (by norm_num) (by norm_num)
  have h3 : ((3 / 2 : ℝ) ^ (33 / 100 : ℝ)) ^ (1 / 19 : ℝ) ≤ 102 / 100 := by
    refine (Real.rpow_le_rpow (by positivity) n_s.2 (by norm_num)).trans ?_
    norm_num at h2 ⊢; exact h2
  have h4 : (3 / 2 : ℝ) ^ (33 / 100 : ℝ) * ((3 / 2 : ℝ) ^ (33 / 100 : ℝ)) ^ (1 / 19 : ℝ) ≤ 1144 / 1000 * (102 / 100) :=
    mul_le_mul n_s.2 h3 (by positivity) (by norm_num)
  nlinarith

/-- With a fifth of a unit of compute, output is at least 14 from a capital of one on. -/
theorem n_low {C K : ℝ} (hC : 1 / 5 ≤ C) (hK : 1 ≤ K) : 14 ≤ outC newP C K := by
  refine le_trans ?_ (outC_mono newP_regular (by norm_num : (0 : ℝ) < 1 / 5) hC one_pos hK)
  refine le_min n_Y1 ?_
  rw [n_bse, Real.one_rpow, show newP.γ = 1 / 20 by norm_num [newP, fourP, scarceP, ordP]]
  have h2 := pow_dn (x := 1 / 5) (y := 7 / 8) (by norm_num) (by norm_num) 1 20 (by norm_num) (by norm_num)
  norm_num at h2 ⊢; linarith

/-- The slope of output in compute, from a capital of 3/2 on and up to a little above a fifth of a unit. -/
theorem n_slope {C K : ℝ} (hC0 : 0 < C) (hC : C ≤ 204 / 1000) (hK : 3 / 2 ≤ K) :
    41 / 10 ≤ 1 / 20 * (bse newP K * C ^ (1 / 20 - 1 : ℝ)) := by
  rw [n_bse]
  have h1 : (114 / 100 : ℝ) ≤ K ^ (33 / 100 : ℝ) := n_s.1.trans (Real.rpow_le_rpow (by norm_num) hK (by norm_num))
  have h2 : (9 / 2 : ℝ) ≤ C ^ (1 / 20 - 1 : ℝ) := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_nonpos hC0 hC (by norm_num))
    have h3 := pow_dn (x := 1000 / 204) (y := 9 / 2) (by norm_num) (by norm_num) 19 20 (by norm_num) (by norm_num)
    rw [show (1 / 20 - 1 : ℝ) = -(19 / 20) by norm_num, Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]
    norm_num at h3 ⊢; exact h3
  have := mul_le_mul h1 h2 (by norm_num) (by linarith)
  nlinarith

/-! ### What every equilibrium does at the first date -/

/-- The same economy, in which half of what claims earn may be added to the rent. -/
noncomputable def newV : VInf Unit (Fin 4) (Fin 1) (Fin 1) := more newW (1 / 2) ⟨by norm_num, by norm_num⟩

instance : newV.Plain := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem newV_base : VoteBase newV.toVData (1 / 50) := more_base (W := newW) newD_base
theorem newV_ok : InfOK newV (1 / 50) 0 := more_ok newW_ok

section First

variable {c : ℝ} {z : Plan (IHist Unit)} {a : Fin 4 → IHist Unit → ℝ}

theorem f_K : kN (newV.full c) plain z (at' 0) = 1 := by
  unfold kN; rw [show (newV.full c).tr.par (at' 0) = none from par_zero]; rfl

theorem f_K1 : kN (newV.full c) plain z (at' 1) = z (at' 0) 0 := by
  unfold kN; rw [show (newV.full c).tr.par (at' 1) = some (at' 0) from par_succ 0]; rfl

theorem f_C : cap (newV.full c) z (at' 0) = 1 / 4 := by
  unfold cap; rw [show (newV.full c).tr.par (at' 0) = none from par_zero]
  show capTot newP = _
  simp [capTot, newP, fourP, scarceP]

theorem f_C1 (h : newV.VoteEq c z a) : cap (newV.full c) z (at' 1) = 1 / 5 + iN (newV.full c) plain z (at' 0) / 100 := by
  have e : cap (newV.full c) z (at' 1) = z (at' 0) 1 := by
    unfold cap; rw [show (newV.full c).tr.par (at' 1) = some (at' 0) from par_succ 0]
  rw [e, h.build]; unfold capOut
  rw [ite_eq_left (inner_all (W := newV) (at' 0)), f_C]
  show (1 - 1 / 5) * (1 / 4) + _ / (100 : ℝ) = _
  norm_num

theorem f_rn : rnN (newV.full c) plain z (at' 0) = 0 := by
  unfold rnN; rw [f_K, f_C]
  exact le_antisymm (not_lt.1 fun h => absurd ((newV_base.mreg.rn_pos_iff (by norm_num) one_pos).1 h) (not_lt.2 (n_D1.trans (by norm_num))))
    (newV_base.mreg.rn_nonneg (by norm_num) one_pos)

theorem f_Y : yN (newV.full c) plain z (at' 0) = outY newP 1 := by
  unfold yN; rw [f_K, f_C]
  exact min_eq_left (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (computeAt_pos newP_regular one_pos).le (n_D1.trans (by norm_num))
    newP_regular.γ_pos.le) (bse_pos newP_regular one_pos).le)

theorem f_base (hc : c ≤ 1 / 5) : baseN (newV.full c) z (at' 0) = 0 := by
  unfold baseN; rw [f_C]
  show 100 * max 0 (c - (1 - 1 / 5) * (1 / 4)) = 0
  rw [max_eq_left (by linarith), mul_zero]

theorem f_top : topN (newV.full c) plain z (at' 0)
    = min (1 / 2 * ((33 / 100 - 1 / 100) * outY newP 1)) (100 * max 0 (computeAt newP (z (at' 0) 0) - 1 / 5)) := by
  unfold topN topUpN; rw [f_rn, f_Y, f_C, zero_add]
  have e : (33 / 100 - 1 / 100 : ℝ) = max 0 (newP.α - 1 / 100) := by
    rw [show newP.α = 33 / 100 by norm_num [newP, fourP, scarceP, ordP], max_eq_right (by norm_num)]
  rw [e]
  show min (1 / 2 * _) (100 * max 0 (_ - (1 - 1 / 5) * (1 / 4))) = _
  norm_num
  rfl

theorem f_i (hc : c ≤ 1 / 5) : iN (newV.full c) plain z (at' 0) = z (at' 0) 3 * topN (newV.full c) plain z (at' 0) := by
  have : iN (newV.full c) plain z (at' 0) = _ := ite_eq_left (inner_all (W := newV) (at' 0))
  rw [this, f_base hc]; ring

/-- What everybody eats together. -/
theorem f_eat (h : newV.VoteEq c z a) (t : ℕ) : ∑ j, eat newV c z a j t
    = newV.r c z (at' t) * kN (newV.full c) plain z (at' t) + wgN (newV.full c) plain z (at' t) - z (at' t) 0 := by
  have h1 : ∑ j, ain (newV.house c) j (a j) (at' t) = kN (newV.full c) plain z (at' t) := by
    cases t with
    | zero =>
      rw [f_K]; simp only [ain_zero]
      show ∑ j, (![1, 0, 0, 0] : Fin 4 → ℝ) j * 1 = 1
      simp [Fin.sum_univ_four]
    | succ t =>
      simp only [ain_succ]
      rw [← h.clear]; unfold kN; rw [show (newV.full c).tr.par (at' (t + 1)) = some (at' t) from par_succ t]; rfl
  have h2 : ∑ j, newV.y c z j (at' t) = wgN (newV.full c) plain z (at' t) := by
    show ∑ j, newV.lab j (at' t) * wgN (newV.full c) plain z (at' t) = _
    rw [← sum_mul, newV.keep.lab_sum newV_base.ℓ_sum, one_mul]
  unfold eat cN
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, h1, h2, ← h.clear]

/-- The numbers of the economy. -/
theorem n_num : newV.prod.α = 33 / 100 ∧ newV.prod.γ = 1 / 20 ∧ newV.prod.ω = 31 / 50 ∧ newV.P.δ = 2 / 25 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show newP.α = _; norm_num [newP, fourP, scarceP, ordP]
  · show newP.γ = _; norm_num [newP, fourP, scarceP, ordP]
  · show 1 - newP.α - newP.γ = _; norm_num [newP, fourP, scarceP, ordP]
  · show newP.δ = _; norm_num [newP, fourP, scarceP, ordP]

/-- What claims and work get together at a date. -/
theorem f_all (t : ℕ) (hK : 0 < kN (newV.full c) plain z (at' t)) :
    newV.r c z (at' t) * kN (newV.full c) plain z (at' t) = (33 / 100 - z (at' t) 2 / 100) * yN (newV.full c) plain z (at' t)
        + (rnN (newV.full c) plain z (at' t) - iN (newV.full c) plain z (at' t)) + 23 / 25 * kN (newV.full c) plain z (at' t) ∧
      wgN (newV.full c) plain z (at' t) = (31 / 50 - (1 - z (at' t) 2) / 100) * yN (newV.full c) plain z (at' t) := by
  obtain ⟨eα, -, eω, eδ⟩ := n_num
  constructor
  · show capI (newV.full c) plain z (at' t) / _ * _ = _
    rw [div_mul_cancel₀ _ hK.ne']
    show (newV.prod.α - z (at' t) 2 * (1 / 100)) * _ + _ + (1 - newV.P.δ) * _ = _
    rw [eα, eδ]; ring
  · show (newV.prod.ω - (1 - z (at' t) 2) * (1 / 100)) * _ = _
    rw [eω]; ring

/-- **Next year's capital passes 3/2 (PROVED).** Otherwise the return would be so high that everybody would want to save more. -/
theorem f_big (hc : c ≤ 4 / 25) (h : newV.VoteEq c z a) : 3 / 2 < z (at' 0) 0 := by
  by_contra hcon
  push Not at hcon
  have hP := newV_base.mreg
  have hown : ∀ t, 0 < z (at' t) 0 := fun t => by
    rw [h.clear]
    exact (owner_carries (W := newV) h (j := 0) rfl t).1.trans_le
      (single_le_sum (f := fun j => a j (at' t)) (fun j _ => (h.limits j _).1) (mem_univ 0))
  obtain ⟨eα, eγ, eω, eδ⟩ := n_num
  have hY0 := n_Y1
  -- the first date
  have ht0 : 0 ≤ topN (newV.full c) plain z (at' 0) := by
    rw [f_top]; exact le_min (by linarith) (mul_nonneg (by norm_num) (le_max_left _ _))
  have hs0 := h.share_mem (at' 0)
  have i0 : 0 ≤ iN (newV.full c) plain z (at' 0) := by rw [f_i (by linarith)]; exact mul_nonneg hs0.1 ht0
  have i0' : iN (newV.full c) plain z (at' 0) ≤ 9 / 5 := by
    rw [f_i (by linarith)]
    refine (mul_le_of_le_one_left ht0 hs0.2).trans ?_
    rw [f_top]
    refine (min_le_right _ _).trans ?_
    have h1 := (computeAt_mono newP_regular (hown 0) hcon).trans n_D2
    have h2 : max 0 (computeAt newP (z (at' 0) 0) - 1 / 5) ≤ 18 / 1000 := max_le (by norm_num) (by linarith)
    linarith
  -- the second date
  have hC1 : 1 / 5 ≤ cap (newV.full c) z (at' 1) := by rw [f_C1 h]; linarith
  have hK1 : 0 < kN (newV.full c) plain z (at' 1) := by rw [f_K1]; exact hown 0
  have hYn : 0 < yN (newV.full c) plain z (at' 1) := hP.Y_pos (by linarith) hK1
  have hYl : 28 / 3 * z (at' 0) 0 ≤ yN (newV.full c) plain z (at' 1) := by
    have h1 := hP.Y_div_anti (C := cap (newV.full c) z (at' 1)) (by linarith) (hown 0) hcon
    have h2 : 14 ≤ newV.prod.Y (cap (newV.full c) z (at' 1)) (3 / 2) := n_low hC1 (by norm_num)
    have h3 : yN (newV.full c) plain z (at' 1) = newV.prod.Y (cap (newV.full c) z (at' 1)) (z (at' 0) 0) := by unfold yN; rw [f_K1]; rfl
    rw [h3]
    have h4 : 28 / 3 ≤ newV.prod.Y (cap (newV.full c) z (at' 1)) (z (at' 0) 0) / z (at' 0) 0 := le_trans (by linarith) h1
    rwa [le_div_iff₀ (hown 0)] at h4
  have hYu : yN (newV.full c) plain z (at' 1) ≤ 117 / 100 * outY newP 1 := by
    refine le_trans ?_ n_Y2
    refine (hP.Y_le_top (by linarith) hK1).trans ?_
    rw [f_K1]; exact outY_mono newP_regular (hown 0) hcon
  have hr1 := hP.rn_nonneg (C := cap (newV.full c) z (at' 1)) (by linarith) hK1
  have hr1' := rn_le hP (C := cap (newV.full c) z (at' 1)) (by linarith) hK1
  rw [eγ] at hr1'
  change 0 ≤ rnN (newV.full c) plain z (at' 1) at hr1
  change rnN (newV.full c) plain z (at' 1) ≤ 1 / 20 * yN (newV.full c) plain z (at' 1) at hr1'
  have hb1 : baseN (newV.full c) z (at' 1) = 0 := by
    unfold baseN
    show 100 * max 0 (c - (1 - 1 / 5) * cap (newV.full c) z (at' 1)) = 0
    rw [max_eq_left (by linarith), mul_zero]
  have i1 : iN (newV.full c) plain z (at' 1) = z (at' 1) 3 * topN (newV.full c) plain z (at' 1) := by
    have : iN (newV.full c) plain z (at' 1) = _ := ite_eq_left (inner_all (W := newV) (at' 1))
    rw [this, hb1]; ring
  have eu : topUpN (newV.full c) plain z (at' 1) = 4 / 25 * yN (newV.full c) plain z (at' 1) := by
    unfold topUpN
    show 1 / 2 * (max 0 (newV.prod.α - 1 / 100) * _) = _
    rw [eα, max_eq_right (by norm_num)]; ring
  have ht1 : 0 ≤ topN (newV.full c) plain z (at' 1) :=
    le_min (by rw [eu]; linarith) (mul_nonneg newV_base.bc_pos.le (le_max_left _ _))
  have ht1' : topN (newV.full c) plain z (at' 1) ≤ rnN (newV.full c) plain z (at' 1) + 4 / 25 * yN (newV.full c) plain z (at' 1) := by
    rw [← eu]; exact min_le_left _ _
  have hs1 := h.share_mem (at' 1)
  have i1a : 0 ≤ iN (newV.full c) plain z (at' 1) := by rw [i1]; exact mul_nonneg hs1.1 ht1
  have i1b : iN (newV.full c) plain z (at' 1) ≤ rnN (newV.full c) plain z (at' 1) + 4 / 25 * yN (newV.full c) plain z (at' 1) := by
    rw [i1]; exact (mul_le_of_le_one_left ht1 hs1.2).trans ht1'
  obtain ⟨p1, p2⟩ := f_all (c := c) (z := z) 1 hK1
  obtain ⟨q1, q2⟩ := f_all (c := c) (z := z) 0 (by rw [f_K]; exact one_pos)
  have hτ1 : z (at' 1) 2 ≤ 1 := (h.split_mem (at' 1)).2
  -- the return
  have hR : 241 / 100 ≤ newV.r c z (at' 1) := by
    have h1 : 241 / 100 * kN (newV.full c) plain z (at' 1) ≤ newV.r c z (at' 1) * kN (newV.full c) plain z (at' 1) := by
      rw [p1, f_K1]
      have h2 : 32 / 100 * yN (newV.full c) plain z (at' 1) ≤ (33 / 100 - z (at' 1) 2 / 100) * yN (newV.full c) plain z (at' 1) :=
        mul_le_mul_of_nonneg_right (by linarith) hYn.le
      have := hown 0
      linarith
    exact le_of_mul_le_mul_right h1 hK1
  -- everybody eats much more at the second date
  have hgrow : ∀ j, 17 / 10 * eat newV c z a j 0 ≤ eat newV c z a j 1 := fun j => by
    by_contra hlt
    push Not at hlt
    have h1 := euler_ge newV_base newV_ok (fun _ => rfl) h j 0
    have c0 : 0 < eat newV c z a j 0 := h.pos j _
    have c1 : 0 < eat newV c z a j 1 := h.pos j _
    have eσ : -newV.σ j = -(3 / 2) := by show -(3 / 2 : ℝ) = _; rfl
    have eβ : newV.P.β j = 47 / 50 := rfl
    rw [eσ, eβ, zero_add] at h1
    have h2 := Real.rpow_lt_rpow_of_neg c1 hlt (show (-(3 / 2) : ℝ) < 0 by norm_num)
    rw [Real.mul_rpow (by norm_num) c0.le] at h2
    have h3 : (1000 / 2225 : ℝ) ≤ (17 / 10 : ℝ) ^ (-(3 / 2) : ℝ) := by
      have h4 := pow_up (x := 17 / 10) (y := 2225 / 1000) (by norm_num) (by norm_num) 3 2 (by norm_num) (by norm_num)
      rw [Real.rpow_neg (by norm_num), le_inv_comm₀ (by norm_num) (by positivity)]
      norm_num at h4 ⊢; exact h4
    have h5 := Real.rpow_pos_of_pos c0 (-(3 / 2) : ℝ)
    have h6 : 1000 / 2225 * eat newV c z a j 0 ^ (-(3 / 2) : ℝ) < eat newV c z a j 1 ^ (-(3 / 2) : ℝ) :=
      (mul_le_mul_of_nonneg_right h3 h5.le).trans_lt h2
    have h7 : 47 / 50 * (241 / 100) * eat newV c z a j 1 ^ (-(3 / 2) : ℝ) ≤ 47 / 50 * newV.r c z (at' 1) * eat newV c z a j 1 ^ (-(3 / 2) : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg c1.le _)
    linarith
  have hsum : 17 / 10 * ∑ j, eat newV c z a j 0 ≤ ∑ j, eat newV c z a j 1 := by
    rw [mul_sum]; exact sum_le_sum fun j _ => hgrow j
  rw [f_eat h, f_eat h, p1, p2, q1, q2, f_K, f_K1, f_Y, f_rn] at hsum
  have := hown 1
  have := hown 0
  linarith

/-- The three workers make the same plan. -/
theorem f_twins (h : newV.VoteEq c z a) : a 2 = a 1 ∧ a 3 = a 1 := by
  have key : ∀ j : Fin 4, Limits (newV.house c) 1 (a j) → (∀ n, 0 < cN (newV.house c) (newV.r c z) (newV.y c z) 1 (a j) n) →
      (∀ b, Limits (newV.house c) 1 b → (∀ n, 0 < cN (newV.house c) (newV.r c z) (newV.y c z) 1 b n) → ∀ ε > 0, ∀ᶠ N in atTop,
        valN (newV.at c z (newV.y c z)) 0 1 b N ≤ valN (newV.at c z (newV.y c z)) 0 1 (a j) N + ε) → a j = a 1 := fun j k1 k2 k3 =>
    CompleteLoopPlanUnique.plan_unique (E := newV.house c) (σ := newV.σ 1) (by linarith [newV_base.σ_gt_one 1]) (newV_base.σ_gt_one 1).ne'
      (j := 1) (r := newV.r c z) (y := newV.y c z) rfl
      (fun n => mul_pos (pow_pos (newV_base.reg.β_pos 1) _) (newV_ok.pr_pos n)) k1 (h.limits 1) k2 (h.pos 1) k3 (h.best 1)
  exact ⟨key 2 (h.limits 2) (h.pos 2) (h.best 2), key 3 (h.limits 3) (h.pos 3) (h.best 3)⟩

/-- A worker brings at most a third of all claims into the second date. -/
theorem f_share (h : newV.VoteEq c z a) {j : Fin 4} (hj : j ≠ 0) (hK : 0 < z (at' 0) 0) :
    0 ≤ xN (newV.full c) plain z a (at' 1) j ∧ xN (newV.full c) plain z a (at' 1) j ≤ 1 / 3 := by
  obtain ⟨e2, e3⟩ := f_twins h
  have e : xN (newV.full c) plain z a (at' 1) j = a 1 (at' 0) / z (at' 0) 0 := by
    have e0 : xN (newV.full c) plain z a (at' 1) j = a j (at' 0) / z (at' 0) 0 := by
      unfold xN; rw [f_K1]; exact congrArg (· / _) (ain_succ (W := newV) (c := c) j (a j) 0)
    rw [e0]
    fin_cases j
    · exact absurd rfl hj
    · rfl
    · show a 2 _ / _ = _; rw [e2]
    · show a 3 _ / _ = _; rw [e3]
  have h1 := h.clear (at' 0)
  rw [Fin.sum_univ_four, e2, e3] at h1
  have h2 := (h.limits 0 (at' 0)).1
  have h3 := (h.limits 1 (at' 0)).1
  rw [e]
  exact ⟨div_nonneg h3 hK.le, by rw [div_le_iff₀ hK]; linarith⟩

/-- A gain from a later node on is a gain from an earlier one on. -/
theorem gains_back {S : Type u} [Fintype S] {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] {W : VInf S I κ J} {c : ℝ}
    {z : Plan (IHist S)} {a : I → IHist S → ℝ} {j : I} {n m : IHist S} {y' : I → IHist S → ℝ} (hm : (itree S).par m = some n)
    (h : W.Gains c z a j m y') : W.Gains c z a j n y' := by
  obtain ⟨b, h1, h2, h3⟩ := h
  refine ⟨b, h1, fun k hk => h2 k fun hb => hk ?_, h3⟩
  clear hk h2 h3
  induction hb with
  | refl => exact Below.step Below.refl hm
  | step _ hp ih => exact Below.step ih hp

/-- **The majority wants more than the rent (PROVED).** -/
theorem f_more (hc : c ≤ 4 / 25) (h : newV.VoteEq c z a) : 0 < iN (newV.full c) plain z (at' 0) := by
  have hbig := f_big hc h
  have hP := newV_base.mreg
  obtain ⟨eα, eγ, eω, eδ⟩ := n_num
  set K := z (at' 0) 0 with hK
  have hK0 : 0 < K := by linarith
  have hDK : 1 / 5 < computeAt newP K := n_D3.trans_le (computeAt_mono newP_regular (by norm_num) hbig.le)
  set T := topN (newV.full c) plain z (at' 0) with hT
  have hT0 : 0 < T := by
    rw [hT, f_top]
    exact lt_min (by linarith [n_Y1]) (mul_pos (by norm_num) (lt_max_of_lt_right (sub_pos.2 hDK)))
  have hTD : T ≤ 100 * (computeAt newP K - 1 / 5) := by
    rw [hT, f_top]; refine (min_le_right _ _).trans ?_
    rw [max_eq_right (sub_pos.2 hDK).le]
  have hs0 := h.share_mem (at' 0)
  rw [f_i (by linarith)]
  refine mul_pos (lt_of_le_of_ne hs0.1 fun h0 => ?_) hT0
  have hi0 : iN (newV.full c) plain z (at' 0) = 0 := by rw [f_i (by linarith), ← h0, zero_mul]
  -- a small amount, which every worker likes
  set x := min T (2 / 5) with hx
  have hx0 : 0 < x := lt_min hT0 (by norm_num)
  have hxT : x ≤ T := min_le_left _ _
  have hx1 : x ≤ 2 / 5 := min_le_right _ _
  have hsp : spN (newV.full c) plain z (at' 0) (x / T) = x := by
    have : spN (newV.full c) plain z (at' 0) (x / T) = _ := ite_eq_left (inner_all (W := newV) (at' 0))
    rw [this, f_base (by linarith), ← hT, sub_zero, zero_add, div_mul_cancel₀ _ hT0.ne']
  refine h.invest_unbeaten (at' 0) (x / T) ⟨div_nonneg hx0.le hT0.le, (div_le_one hT0).2 hxT⟩ ?_
  rw [yInv_amt, hsp]
  refine ⟨{1, 2, 3}, ?_, fun j hj => ?_⟩
  · show 1 / 2 * ∑ _i : Fin 4, (1 : ℝ) < ∑ _i ∈ ({1, 2, 3} : Finset (Fin 4)), (1 : ℝ)
    rw [sum_const, sum_const, show ({1, 2, 3} : Finset (Fin 4)).card = 3 from rfl]; norm_num
  have hj0 : j ≠ 0 := by rintro rfl; simp at hj
  have hjx : newV.x0 j = 0 := by
    fin_cases j
    · exact absurd rfl hj0
    all_goals rfl
  have hjl : newV.ℓ j = 1 / 3 := by
    fin_cases j
    · exact absurd rfl hj0
    all_goals rfl
  -- nothing is paid at the first date
  have e0 : xN (newV.full c) plain z a (at' 0) j = 0 := by
    unfold xN
    rw [show ain (frame (newV.full c) fun j => crraUtility ((newV.full c).σ j)) j (a j) (at' 0) = _ from
      ain_zero (W := newV) (c := c) j (a j), hjx, zero_mul, zero_div]
  -- more is earned at the second
  have e1 : 0 < incN (newV.full c) plain z a j (at' 1) (1 / 5 + x / 100) - incN (newV.full c) plain z a j (at' 1) (1 / 5) := by
    obtain ⟨x1, x2⟩ := f_share h hj0 hK0
    have hC' : 1 / 5 + x / 100 ≤ computeAt newP K := by linarith
    have o1 : newV.prod.Y (1 / 5) K = bse newP K * (1 / 5 : ℝ) ^ (1 / 20 : ℝ) := by
      have := outC_binding newP_regular (C := 1 / 5) (by norm_num) hK0 hDK.le
      rwa [show newP.γ = 1 / 20 from eγ] at this
    have o2 : newV.prod.Y (1 / 5 + x / 100) K = bse newP K * (1 / 5 + x / 100) ^ (1 / 20 : ℝ) := by
      have := outC_binding newP_regular (C := 1 / 5 + x / 100) (by linarith) hK0 hC'
      rwa [show newP.γ = 1 / 20 from eγ] at this
    have hu : newV.prod.uc = 4 := by
      show uc newP = 4
      norm_num [uc, JointComputeFactorChoice.unitCost, newP, fourP, scarceP, ordP, CompleteLoopProduction.witY]
    have r1 := hP.rn_eq (C := 1 / 5) (by norm_num) hK0
    have r2 := hP.rn_eq (C := 1 / 5 + x / 100) (by linarith) hK0
    rw [show newV.prod.D K = computeAt newP K from rfl, min_eq_right hDK.le, eγ, hu] at r1
    rw [show newV.prod.D K = computeAt newP K from rfl, min_eq_right hC', eγ, hu] at r2
    have ht := CompleteLoopVoteBallot.rpow_tangent (g := 1 / 20) (x := 1 / 5 + x / 100) (y := 1 / 5) (by norm_num) (by norm_num) (by linarith) (by norm_num)
    have hsl := n_slope (C := 1 / 5 + x / 100) (K := K) (by linarith) (by linarith) hbig.le
    set Y1 := newV.prod.Y (1 / 5) K
    set Y2 := newV.prod.Y (1 / 5 + x / 100) K
    have hdY : 41 / 10 * (x / 100) ≤ Y2 - Y1 := by
      have h1 := mul_le_mul_of_nonneg_left ht (bse_pos newP_regular hK0).le
      have h2 := mul_le_mul_of_nonneg_right hsl (show 0 ≤ x / 100 by linarith)
      rw [o1, o2]
      linarith
    have hτ := h.split_mem (at' 1)
    have t0 : 0 ≤ z (at' 1) 2 := hτ.1
    have t1 : z (at' 1) 2 ≤ 1 := hτ.2
    unfold incN
    rw [f_K1]
    show 0 < xN (newV.full c) plain z a (at' 1) j * ((newV.prod.α - z (at' 1) 2 * (1 / 100)) * Y2 + newV.prod.rn (1 / 5 + x / 100) K)
        + newV.ℓ j * ((newV.prod.ω - (1 - z (at' 1) 2) * (1 / 100)) * Y2)
      - (xN (newV.full c) plain z a (at' 1) j * ((newV.prod.α - z (at' 1) 2 * (1 / 100)) * Y1 + newV.prod.rn (1 / 5) K)
        + newV.ℓ j * ((newV.prod.ω - (1 - z (at' 1) 2) * (1 / 100)) * Y1))
    rw [r1, r2, eα, eω, hjl]
    set X := xN (newV.full c) plain z a (at' 1) j
    set τ := z (at' 1) 2
    have hA : 38 / 100 * X + 61 / 300 ≤ X * (38 / 100 - τ / 100) + 1 / 3 * (61 / 100 + τ / 100) := by
      nlinarith [mul_nonneg t0 (sub_nonneg.2 x2)]
    have h3 := mul_le_mul hA hdY (by linarith) ((by linarith : (0 : ℝ) ≤ 38 / 100 * X + 61 / 300).trans hA)
    have h4 : 0 < (38 / 100 * X + 61 / 300) * (41 / 10 * (x / 100)) - 4 * X * (x / 100) := by
      have : 0 < ((38 / 100 * X + 61 / 300) * (41 / 10) - 4 * X) * (x / 100) := mul_pos (by linarith) (by linarith)
      linarith
    linarith
  -- so the worker gains
  have hy : ∀ k, yAmt newV c z a (at' 0) x j k = newV.y c z j k
      + if k = at' 1 then incN (newV.full c) plain z a j (at' 1) (1 / 5 + x / 100) - incN (newV.full c) plain z a j (at' 1) (1 / 5) else 0 := fun k => by
    unfold yAmt
    rw [e0, zero_mul, ite_self, zero_add]
    congr 1
    by_cases hk : k = at' 1
    · rw [ite_eq_left hk, hk, ite_eq_left (show (newV.full c).tr.par (at' 1) = some (at' 0) from par_succ 0), f_C, hi0]
      show incN _ plain z a j _ ((1 - 1 / 5) * (1 / 4) + x / 100) - incN _ plain z a j _ ((1 - 1 / 5) * (1 / 4) + 0 / 100) = _
      norm_num
    · rw [ite_eq_right hk, ite_eq_right]
      intro hp
      have h1 : k.1 = 1 := (itree Unit).rank_par k _ hp
      exact hk (by rw [at_eq k, h1])
  refine gains_back (m := at' 1) (par_succ 0) (CompleteLoopAmendForever.raise_gain h.toAlloc (newV_base.σ_gt_one j) (newV_base.reg.β_pos j)
    newV_ok.pr_pos (fun k => ?_) ?_)
  · rw [hy]; split_ifs <;> linarith
  · rw [hy, ite_eq_left rfl]; linarith

end First

/-- **The rent alone holds a majority back (NEGATIVE, by an example).** Yearly technology, a first capital of one, a levy of 1%, open financing, one
owner and three workers who start with nothing, one vote each. At the first date compute is plentiful, so it earns nothing.
1. If half of what claims earn may be added to the rent, there is an equilibrium, and **every** equilibrium invests at the first date more than the
   rent, which is zero.
2. If the rent alone pays, every equilibrium invests nothing there, and none of them is an equilibrium of the wider economy.
The floor `c` on compute is any number up to `4/25`, so that keeping it asks for nothing at the first date. -/
theorem rent_only_NEGATIVE :
    (∃ c z a, 0 < c ∧ c ≤ 4 / 25 ∧ newV.VoteEq c z a) ∧ ∀ c ≤ (4 / 25 : ℝ),
      (∀ z a, newV.VoteEq c z a → rnN (newV.full c) plain z (at' 0) = 0 ∧ 0 < iN (newV.full c) plain z (at' 0)) ∧
      ∀ z a, newW.VoteEq c z a → iN (newW.full c) plain z (at' 0) = 0 ∧
        ¬ newV.VoteEq c (same newW (1 / 2) ⟨by norm_num, by norm_num⟩ c z) a := by
  refine ⟨?_, fun c hc => ⟨fun z a h => ⟨f_rn, f_more hc h⟩, fun z a h => ?_⟩⟩
  · obtain ⟨m0, M, c1, c, ch, B⟩ := CompleteLoopVoteTreeBounds.votes_consumption_floor.{0} newV_base 0
    obtain ⟨z, a, hv, -, -, hfull, -⟩ := vote_equilibrium_in_band (W := newV) newV_base newV_ok new_means B
    have hc0 : 0 < c := B.2.2.2.1.trans_le B.2.2.2.2.1
    refine ⟨c, z, a, hc0, ?_, hv⟩
    by_contra hlt
    push Not at hlt
    have hm1 : m0 ≤ 1 := B.2.1
    have h1 := hfull.floor_rent (at' 1) c 1 (by
        unfold cFl; rw [show (newV.full c).tr.par (at' 1) = some (at' 0) from par_succ 0]; exact le_rfl) (hfull.cl_le (at' 0)) (by
        unfold kFl; rw [show (newV.full c).tr.par (at' 1) = some (at' 0) from par_succ 0]; exact hm1) hfull.K0_le
    have h2 := rn_le newV_base.mreg hc0 one_pos
    rw [n_num.2.1] at h2
    have h3 := newV_base.mreg.Y_le_top hc0 one_pos
    have h4 : outY newP 1 ≤ 16 := by
      rw [n_Y one_pos, Real.one_rpow, mul_one, mul_one]
      have := Real.rpow_le_one (x := 1 / 5) (z := 1 / 19) (by norm_num) (by norm_num) (by norm_num)
      linarith
    change 100 * (c - (1 - 1 / 5) * c) ≤ newV.prod.rn c 1 at h1
    change newV.prod.Y c 1 ≤ outY newP 1 at h3
    linarith
  · have e1 : rnN (newW.full c) plain z (at' 0) = 0 := f_rn (c := c) (z := z)
    have e2 : baseN (newW.full c) z (at' 0) = 0 := f_base (c := c) (z := z) (by linarith)
    have e3 : topN (newW.full c) plain z (at' 0) = 0 := by
      rw [old_top rfl, e1]
      exact min_eq_left (mul_nonneg newD_base.bc_pos.le (le_max_left _ _))
    have e4 : iN (newW.full c) plain z (at' 0) = 0 := by
      have : iN (newW.full c) plain z (at' 0) = _ := ite_eq_left (inner_all (W := newW) (at' 0))
      rw [this, e2, e3]; ring
    refine ⟨e4, fun h' => ?_⟩
    have h1 := f_more hc h'
    rw [f_i (by linarith)] at h1
    have h2 : same newW (1 / 2) ⟨by norm_num, by norm_num⟩ c z (at' 0) 3 = 0 := by
      show (iN (newW.full c) plain z (at' 0) - baseN (newW.full c) z (at' 0)) / _ = 0
      rw [e4, e2, sub_zero, zero_div]
    rw [h2, zero_mul] at h1
    exact lt_irrefl _ h1

end Example

/-! ## With no limit at all there may be no equilibrium -/

section NoLimit

variable {Nd I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- What claims return when investment is the amount `z n 3`, paid by the owners. -/
noncomputable def freeR (V : VTree Nd I κ J) (z : Plan Nd) (n : Nd) : ℝ :=
  ((V.prod.α - z n 2 * V.lam n) * yN V plain z n + (rnN V plain z n - z n 3) + (1 - V.P.δ) * kN V plain z n) / kN V plain z n

open Classical in
/-- The amounts that may be put to a vote when there is no limit: from what keeps compute at its floor to all that the next date can use.
Nothing is invested at a last date. -/
noncomputable def amounts (V : VTree Nd I κ J) (z : Plan Nd) (n : Nd) : Set ℝ :=
  if Inner V n then Set.Icc (baseN V z n) (max (baseN V z n) (V.bc * max 0 (V.prod.D (z n 0) - (1 - V.dc) * cap V z n))) else {0}

open Classical in
/-- Incomes when investment at `n` becomes the amount `x`. -/
noncomputable def freeInv (V : VTree Nd I κ J) (z : Plan Nd) (a : I → Nd → ℝ) (n : Nd) (x : ℝ) (j : I) (k : Nd) : ℝ :=
  (nums V plain z).2 j k
    + ((if k = n then xN V plain z a n j * (z n 3 - x) else 0)
      + if V.tr.par k = some n then
          incN V plain z a j k ((1 - V.dc) * cap V z n + x / V.bc)
            - incN V plain z a j k ((1 - V.dc) * cap V z n + z n 3 / V.bc) else 0)

open Classical in
/-- **A vote equilibrium with no limit on investment**, on a finite tree. It is `VoteEq` with one change: `z n 3` is an amount, and any
amount up to what the next date can use may be chosen, whatever claims earn. -/
structure FreeEq [Fintype Nd] (V : VTree Nd I κ J) (z : Plan Nd) (a : I → Nd → ℝ) : Prop where
  best : ∀ j, BestN (frame V fun j => crraUtility (V.σ j)) (V.σ j) (freeR V z) (nums V plain z).2 j (a j)
  clear : ∀ n, z n 0 = ∑ j, a j n
  build : ∀ n, z n 1 = if Inner V n then (1 - V.dc) * cap V z n + z n 3 / V.bc else V.cl n
  split_mem : ∀ n, z n 2 ∈ Set.Icc (V.lo n) (V.hi n)
  amount_mem : ∀ n, z n 3 ∈ amounts V z n
  split_unbeaten : ∀ n, ∀ τ ∈ Set.Icc (V.lo n) (V.hi n), ¬ ∃ G : Finset I,
    VotingPower.Decisive ((V.rl n).weights (xN V plain z a n)) (V.rl n).quota G ∧
      ∀ i ∈ G, Gains V a i n (freeR V z) (nums V plain z).2 (ySplit V plain z a n τ)
  invest_unbeaten : ∀ n, ∀ x ∈ amounts V z n, ¬ ∃ G : Finset I,
    VotingPower.Decisive ((V.rl n).weights (xN V plain z a n)) (V.rl n).quota G ∧
      ∀ i ∈ G, Gains V a i n (freeR V z) (nums V plain z).2 (freeInv V z a n x)

omit [Fintype I] [DecidableEq I] in
/-- Two best plans of one household eat the same at every node. -/
theorem best_same [Fintype Nd] {E : TreeEcon Nd I} {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≠ 1) {r : Nd → ℝ} {y : I → Nd → ℝ} {j : I}
    (hπ : ∀ n, 0 < E.π j n) {p q : Nd → ℝ} (hp : BestN E σ r y j p) (hq : BestN E σ r y j q) (n : Nd) : cN E r y j p n = cN E r y j q n := by
  have h1 := first_order hσ hσ1 hπ hp hq.1
  have h2 := first_order hσ hσ1 hπ hq hp.1
  have e : ∀ a b : Nd → ℝ, ∀ n, dir E r j a b n = cN E r y j b n - cN E r y j a n := fun a b n => by unfold dir cN; ring
  simp only [e] at h1 h2
  have ht : ∀ n, 0 ≤ E.π j n * ((cN E r y j p n ^ (-σ) - cN E r y j q n ^ (-σ)) * (cN E r y j q n - cN E r y j p n)) := fun n => by
    refine mul_nonneg (hπ n).le ?_
    rcases le_total (cN E r y j p n) (cN E r y j q n) with h | h
    · exact mul_nonneg (sub_nonneg.2 (Real.rpow_le_rpow_of_nonpos (hp.2.1 n) h (by linarith))) (sub_nonneg.2 h)
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (Real.rpow_le_rpow_of_nonpos (hq.2.1 n) h (by linarith))) (sub_nonpos.2 h)
  have h3 : ∑ n, E.π j n * ((cN E r y j p n ^ (-σ) - cN E r y j q n ^ (-σ)) * (cN E r y j q n - cN E r y j p n)) ≤ 0 := by
    refine le_trans (le_of_eq ?_) (add_nonpos h1 h2)
    rw [← sum_add_distrib]; exact sum_congr rfl fun n _ => by ring
  have h4 := (sum_eq_zero_iff_of_nonneg fun n _ => ht n).1 (le_antisymm h3 (sum_nonneg fun n _ => ht n)) n (mem_univ n)
  rcases mul_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left (hπ n).ne') with h5 | h5
  · by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd h5 (sub_pos.2 (Real.rpow_lt_rpow_of_neg (hp.2.1 n) h (by linarith))).ne'
    · exact absurd h5 (sub_neg.2 (Real.rpow_lt_rpow_of_neg (hq.2.1 n) h (by linarith))).ne
  · linarith

end NoLimit

section Scarce

open CompleteLoopLongShare CompleteLoopTreeRangeWitness CompleteLoopCapitalRange CompleteLoopJoins CompleteLoopOutcomes
open CompleteLoopVoteTreeWitness

/-- The households and technology of `newD`, with a hundredth of a unit of compute at the start, and a unit that costs 1000 to build. The part `φ` of what
claims earn may be added to the rent. -/
noncomputable def dryD (φ : ℝ) (h : 0 ≤ φ ∧ φ < 1) : VData (Fin 4) (Fin 1) (Fin 1) :=
  { newD with P := { newP with cap := fun _ => 1 / 100 }, bc := 1000, topUp := φ, topUp_ok := h }

theorem dryD_base {φ : ℝ} {h : 0 ≤ φ ∧ φ < 1} : VoteBase (dryD φ h) (1 / 50) :=
  { newD_base with
    reg := { newP_regular with
      cap_nonneg := fun _ => by norm_num [dryD]
      cap_pos := by norm_num [dryD] }
    bc_pos := by norm_num [dryD] }

/-- **Two dates**, a levy of 1%, open financing, no risk, and the floor `c` on compute. -/
noncomputable def dryV (φ : ℝ) (h : 0 ≤ φ ∧ φ < 1) (c : ℝ) : VTree (Fin 2) (Fin 4) (Fin 1) (Fin 1) :=
  { dryD φ h with tr := twoTree, lam := fun _ => 1 / 100, kap := fun _ => 1, pr := fun _ => 1, cl := fun _ => c }

theorem dry_ok {φ : ℝ} {h : 0 ≤ φ ∧ φ < 1} (c : ℝ) :
    TreeOK (dryV φ h c).tr (dryV φ h c).lam (dryV φ h c).kap (dryV φ h c).pr (1 / 50) 0 where
  lam_nonneg := fun n => by norm_num [dryV]
  lam_le := fun n => by norm_num [dryV]
  open_or := fun _ => .inr rfl
  rows := fun n => by rw [row_eq]; simp [dryV]
  pr_pos := fun _ => one_pos
  pr_sum := fun n hn => by
    obtain ⟨k, hk⟩ := hn
    have h0 : n = 0 := by
      fin_cases k
      · exact absurd hk (by simp [dryV, twoTree])
      · exact (Option.some.inj hk).symm
    subst h0
    show ∑ _i ∈ univ.filter (fun i : Fin 2 => twoTree.par i = some 0), (1 : ℝ) = 1
    rw [show univ.filter (fun i : Fin 2 => twoTree.par i = some 0) = {1} by decide]
    simp

/-! ### Numbers -/

theorem d_D1 : 1 / 10 ≤ computeAt newP 1 := by
  rw [n_D, Real.one_rpow, mul_one]
  have h2 := pow_dn (x := 1 / 5) (y := 1 / 10) (by norm_num) (by norm_num) 20 19 (by norm_num) (by norm_num)
  norm_num at h2 ⊢; exact h2

theorem d_low {C : ℝ} (hC : 8 / 1000 ≤ C) : 12 ≤ outC newP C 1 := by
  refine le_trans ?_ (outC_mono newP_regular (by norm_num : (0 : ℝ) < 8 / 1000) hC one_pos le_rfl)
  refine le_min (by linarith [n_Y1]) ?_
  rw [n_bse, Real.one_rpow, show newP.γ = 1 / 20 by norm_num [newP, fourP, scarceP, ordP]]
  have h2 := pow_dn (x := 8 / 1000) (y := 3 / 4) (by norm_num) (by norm_num) 1 20 (by norm_num) (by norm_num)
  norm_num at h2 ⊢; linarith

theorem d_high : outY newP 1 ≤ 16 := by
  rw [n_Y one_pos, Real.one_rpow, mul_one, mul_one]
  have := Real.rpow_le_one (x := 1 / 5) (z := 1 / 19) (by norm_num) (by norm_num) (by norm_num)
  linarith

theorem d_uc : uc newP = 4 := by
  norm_num [uc, JointComputeFactorChoice.unitCost, newP, fourP, scarceP, ordP, CompleteLoopProduction.witY]

/-- Where compute is at least a fortieth below demand, one more unit adds more than 4.08 to output. -/
theorem d_slope {C K : ℝ} (hK : 0 < K) (hC0 : 0 < C) (hC : C ≤ 39 / 40 * computeAt newP K) :
    408 / 100 ≤ 1 / 20 * (bse newP K * C ^ (1 / 20 - 1 : ℝ)) := by
  have hD := computeAt_pos newP_regular hK
  have h1 : 1 / 20 * (bse newP K * computeAt newP K ^ (1 / 20 - 1 : ℝ)) = 4 := by
    have h := (fixedL_reg newP_regular (by norm_num [newP, fourP, scarceP, ordP])).at_demand hK
    change newP.γ * (bse newP K * computeAt newP K ^ (newP.γ - 1)) = uc newP at h
    rwa [d_uc, show newP.γ = 1 / 20 by norm_num [newP, fourP, scarceP, ordP]] at h
  have h2 : 102 / 100 * computeAt newP K ^ (1 / 20 - 1 : ℝ) ≤ C ^ (1 / 20 - 1 : ℝ) := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_nonpos hC0 hC (by norm_num))
    rw [Real.mul_rpow (by norm_num) hD.le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hD.le _)
    have h3 := pow_dn (x := 40 / 39) (y := 102 / 100) (by norm_num) (by norm_num) 19 20 (by norm_num) (by norm_num)
    rw [show (1 / 20 - 1 : ℝ) = -(19 / 20) by norm_num, Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]
    norm_num at h3 ⊢; exact h3
  have h4 := mul_le_mul_of_nonneg_left h2 (bse_pos newP_regular hK).le
  linarith

section Free

variable {φ : ℝ} {hφ : 0 ≤ φ ∧ φ < 1} {c : ℝ} {z : Plan (Fin 2)} {a : Fin 4 → Fin 2 → ℝ}

theorem d_inner : Inner (dryV φ hφ c) 0 := ⟨1, rfl⟩
theorem d_last : ¬ Inner (dryV φ hφ c) 1 := by
  rintro ⟨k, hk⟩
  fin_cases k <;> simp [dryV, twoTree] at hk

theorem d_C : capTot (dryD φ hφ).P = 1 / 100 := by simp [capTot, dryD]

theorem d_C1 (h : FreeEq (dryV φ hφ c) z a) : cap (dryV φ hφ c) z 1 = 8 / 1000 + z 0 3 / 1000 := by
  have e : cap (dryV φ hφ c) z 1 = z 0 1 := rfl
  have e0 : cap (dryV φ hφ c) z 0 = 1 / 100 := d_C (hφ := hφ)
  rw [e, h.build 0, ite_eq_left d_inner, e0]
  show (1 - 1 / 5) * (1 / 100) + z 0 3 / (1000 : ℝ) = _
  norm_num

/-- What a household eats at the two dates. -/
theorem d_eat (j : Fin 4) (r : Fin 2 → ℝ) (y : Fin 4 → Fin 2 → ℝ) (p : Fin 2 → ℝ) :
    cN (frame (dryV φ hφ c) fun j => crraUtility ((dryV φ hφ c).σ j)) r y j p 0 = r 0 * newD.x0 j + y j 0 - p 0 ∧
    cN (frame (dryV φ hφ c) fun j => crraUtility ((dryV φ hφ c).σ j)) r y j p 1 = r 1 * p 0 + y j 1 - p 1 := by
  constructor
  · show r 0 * (newD.x0 j * 1) + y j 0 - p 0 = _; rw [mul_one]
  · rfl

theorem d_num : (dryV φ hφ c).prod.α = 33 / 100 ∧ (dryV φ hφ c).prod.γ = 1 / 20 ∧ (dryV φ hφ c).prod.ω = 31 / 50 ∧
    (dryV φ hφ c).P.δ = 2 / 25 ∧ (dryV φ hφ c).prod.uc = 4 := ⟨n_num.1, n_num.2.1, n_num.2.2.1, n_num.2.2.2, d_uc⟩

theorem d_ret (n : Fin 2) (hK : 0 < kN (dryV φ hφ c) plain z n) :
    freeR (dryV φ hφ c) z n * kN (dryV φ hφ c) plain z n = (33 / 100 - z n 2 / 100) * yN (dryV φ hφ c) plain z n
      + (rnN (dryV φ hφ c) plain z n - z n 3) + 23 / 25 * kN (dryV φ hφ c) plain z n ∧
    wgN (dryV φ hφ c) plain z n = (31 / 50 - (1 - z n 2) / 100) * yN (dryV φ hφ c) plain z n := by
  obtain ⟨eα, -, eω, eδ, -⟩ := d_num (φ := φ) (hφ := hφ) (c := c)
  constructor
  · unfold freeR
    rw [div_mul_cancel₀ _ hK.ne', eα, eδ]
    show (33 / 100 - z n 2 * (1 / 100)) * _ + _ + _ = _
    ring
  · unfold wgN
    rw [eω]
    show (31 / 50 - (1 - z n 2) * (1 / 100)) * _ = _
    ring

/-- Saving a little more is not worth it, so nobody eats less at the second date when the return beats impatience. -/
theorem d_euler (h : FreeEq (dryV φ hφ c) z a) (hr : 50 / 47 ≤ freeR (dryV φ hφ c) z 1) (j : Fin 4) :
    freeR (dryV φ hφ c) z 0 * newD.x0 j + (nums (dryV φ hφ c) plain z).2 j 0 - a j 0
      ≤ freeR (dryV φ hφ c) z 1 * a j 0 + (nums (dryV φ hφ c) plain z).2 j 1 - a j 1 := by
  have hb := h.best j
  obtain ⟨e0, e1⟩ := d_eat (hφ := hφ) (c := c) j (freeR (dryV φ hφ c) z) (nums (dryV φ hφ c) plain z).2 (a j)
  have hσ : 1 < (dryV φ hφ c).σ j := dryD_base (φ := φ) (h := hφ).σ_gt_one j
  have c0 := hb.2.1 0
  have c1 := hb.2.1 1
  have hl : Limits (frame (dryV φ hφ c) fun j => crraUtility ((dryV φ hφ c).σ j)) j ![a j 0 + 1, a j 1] := fun n => by
    refine ⟨?_, fun h0 => absurd (show (1 : ℝ) = 0 from h0) one_ne_zero⟩
    fin_cases n
    · exact add_nonneg (hb.1 0).1 zero_le_one
    · exact (hb.1 1).1
  have h1 := first_order (one_pos.trans hσ) hσ.ne'
    (fun n => mul_pos (pow_pos (dryD_base (φ := φ) (h := hφ).reg.β_pos j) _) one_pos) hb hl
  rw [Fin.sum_univ_two] at h1
  have d0 : dir (frame (dryV φ hφ c) fun j => crraUtility ((dryV φ hφ c).σ j)) (freeR (dryV φ hφ c) z) j (a j) ![a j 0 + 1, a j 1] 0 = -1 := by
    show freeR (dryV φ hφ c) z 0 * (_ - _) - ((a j 0 + 1) - a j 0) = -1
    rw [show ∀ x y : ℝ, freeR (dryV φ hφ c) z 0 * (x - y) - ((a j 0 + 1) - a j 0) = freeR (dryV φ hφ c) z 0 * (x - y) - 1 from fun _ _ => by ring]
    have : ain (frame (dryV φ hφ c) fun j => crraUtility ((dryV φ hφ c).σ j)) j ![a j 0 + 1, a j 1] 0
      - ain (frame (dryV φ hφ c) fun j => crraUtility ((dryV φ hφ c).σ j)) j (a j) 0 = 0 := sub_self _
    rw [this]; ring
  have d1 : dir (frame (dryV φ hφ c) fun j => crraUtility ((dryV φ hφ c).σ j)) (freeR (dryV φ hφ c) z) j (a j) ![a j 0 + 1, a j 1] 1
      = freeR (dryV φ hφ c) z 1 := by
    show freeR (dryV φ hφ c) z 1 * ((a j 0 + 1) - a j 0) - (a j 1 - a j 1) = _
    ring
  have p0 : (frame (dryV φ hφ c) fun j => crraUtility ((dryV φ hφ c).σ j)).π j 0 = 1 := by
    show (47 / 50 : ℝ) ^ 0 * 1 = 1; norm_num
  have p1 : (frame (dryV φ hφ c) fun j => crraUtility ((dryV φ hφ c).σ j)).π j 1 = 47 / 50 := by
    show (47 / 50 : ℝ) ^ 1 * 1 = _; norm_num
  rw [d0, d1, p0, p1] at h1
  rw [← e0, ← e1]
  by_contra hlt
  push Not at hlt
  have h2 := Real.rpow_lt_rpow_of_neg c1 hlt (show -(dryV φ hφ c).σ j < 0 by linarith)
  have h3 := Real.rpow_pos_of_pos c1 (-(dryV φ hφ c).σ j)
  have h4 := mul_le_mul_of_nonneg_left hr h3.le
  linarith

/-- A worker brings at most a third of all claims into the second date. -/
theorem d_share (h : FreeEq (dryV φ hφ c) z a) {j : Fin 4} (hj : j ≠ 0) (hK : 0 < z 0 0) :
    0 ≤ xN (dryV φ hφ c) plain z a 1 j ∧ xN (dryV φ hφ c) plain z a 1 j ≤ 1 / 3 := by
  have hπ : ∀ n, 0 < (frame (dryV φ hφ c) fun j => crraUtility ((dryV φ hφ c).σ j)).π 1 n := fun n =>
    mul_pos (pow_pos (dryD_base (φ := φ) (h := hφ).reg.β_pos 1) _) one_pos
  have key : ∀ j : Fin 4, BestN (frame (dryV φ hφ c) fun j => crraUtility ((dryV φ hφ c).σ j)) ((dryV φ hφ c).σ 1) (freeR (dryV φ hφ c) z)
      (nums (dryV φ hφ c) plain z).2 1 (a j) → a j 0 = a 1 0 := fun j hb => by
    have h1 := best_same (one_pos.trans (dryD_base (φ := φ) (h := hφ).σ_gt_one 1)) (dryD_base (φ := φ) (h := hφ).σ_gt_one 1).ne' hπ hb (h.best 1) 0
    rw [(d_eat 1 _ _ _).1, (d_eat 1 _ _ _).1] at h1
    linarith
  have e2 := key 2 (h.best 2)
  have e3 := key 3 (h.best 3)
  have e : xN (dryV φ hφ c) plain z a 1 j = a 1 0 / z 0 0 := by
    have e0 : xN (dryV φ hφ c) plain z a 1 j = a j 0 / z 0 0 := rfl
    rw [e0]
    fin_cases j
    · exact absurd rfl hj
    · rfl
    · show a 2 _ / _ = _; rw [e2]
    · show a 3 _ / _ = _; rw [e3]
  have h1 := h.clear 0
  rw [Fin.sum_univ_four, e2, e3] at h1
  have h2 := ((h.best 0).1 0).1
  have h3 := ((h.best 1).1 0).1
  rw [e]
  exact ⟨div_nonneg h3 hK.le, by rw [div_le_iff₀ hK]; linarith⟩

theorem d_amount (h : FreeEq (dryV φ hφ c) z a) : 0 ≤ z 0 3 ∧ z 1 3 = 0 := by
  constructor
  · have h1 := h.amount_mem 0
    unfold amounts at h1
    rw [ite_eq_left d_inner] at h1
    exact (mul_nonneg (dryD_base (φ := φ) (h := hφ).bc_pos.le) (le_max_left _ _)).trans h1.1
  · have h1 := h.amount_mem 1
    unfold amounts at h1
    rw [ite_eq_right d_last] at h1
    exact h1

/-- **The workers vote for nearly all that the next date can use**, since they pay nothing now. -/
theorem d_push (h : FreeEq (dryV φ hφ c) z a) (hK : 0 < z 0 0) : 97 / 100 * computeAt newP (z 0 0) < cap (dryV φ hφ c) z 1 := by
  by_contra hcon
  push Not at hcon
  have hP := (dryD_base (φ := φ) (h := hφ)).mreg
  obtain ⟨eα, eγ, eω, -, hu⟩ := d_num (φ := φ) (hφ := hφ) (c := c)
  obtain ⟨i0, -⟩ := d_amount h
  have hC1 := d_C1 h
  set K := z 0 0 with hKd
  set C := cap (dryV φ hφ c) z 1 with hC
  have hC0 : 0 < C := by linarith
  set x := z 0 3 + 5 * C with hx
  have hDpos := computeAt_pos newP_regular hK
  have hC' : C + 5 * C / 1000 ≤ 39 / 40 * computeAt newP K := by linarith
  have hxm : x ∈ amounts (dryV φ hφ c) z 0 := by
    have h1 := h.amount_mem 0
    unfold amounts at h1 ⊢
    rw [ite_eq_left d_inner] at h1 ⊢
    refine ⟨h1.1.trans (by linarith), le_max_of_le_right ?_⟩
    have e0 : cap (dryV φ hφ c) z 0 = 1 / 100 := d_C (hφ := hφ)
    rw [e0]
    show x ≤ 1000 * max 0 (computeAt newP K - (1 - 1 / 5) * (1 / 100))
    have := le_max_right 0 (computeAt newP K - (1 - 1 / 5) * (1 / 100))
    linarith
  refine h.invest_unbeaten 0 x hxm ⟨{1, 2, 3}, ?_, fun j hj => ?_⟩
  · show 1 / 2 * ∑ _i : Fin 4, (1 : ℝ) < ∑ _i ∈ ({1, 2, 3} : Finset (Fin 4)), (1 : ℝ)
    rw [sum_const, sum_const, show ({1, 2, 3} : Finset (Fin 4)).card = 3 from rfl]; norm_num
  have hj0 : j ≠ 0 := by rintro rfl; simp at hj
  have hjx : newD.x0 j = 0 := by
    fin_cases j
    · exact absurd rfl hj0
    all_goals rfl
  have hjl : newD.ℓ j = 1 / 3 := by
    fin_cases j
    · exact absurd rfl hj0
    all_goals rfl
  have e0 : xN (dryV φ hφ c) plain z a 0 j = 0 := by
    show newD.x0 j * 1 / 1 = 0; rw [hjx]; norm_num
  have e1 : 0 < incN (dryV φ hφ c) plain z a j 1 (C + 5 * C / 1000) - incN (dryV φ hφ c) plain z a j 1 C := by
    obtain ⟨x1, x2⟩ := d_share h hj0 hK
    have hγ : newP.γ = 1 / 20 := by norm_num [newP, fourP, scarceP, ordP]
    have o1 : (dryV φ hφ c).prod.Y C K = bse newP K * C ^ (1 / 20 : ℝ) := by
      have := outC_binding newP_regular hC0 hK (by linarith : C ≤ computeAt newP K)
      rwa [hγ] at this
    have o2 : (dryV φ hφ c).prod.Y (C + 5 * C / 1000) K = bse newP K * (C + 5 * C / 1000) ^ (1 / 20 : ℝ) := by
      have := outC_binding newP_regular (C := C + 5 * C / 1000) (by linarith) hK (by linarith)
      rwa [hγ] at this
    have r1 := hP.rn_eq hC0 hK
    have r2 := hP.rn_eq (C := C + 5 * C / 1000) (by linarith) hK
    change (dryV φ hφ c).prod.rn C K = (dryV φ hφ c).prod.γ * (dryV φ hφ c).prod.Y C K - (dryV φ hφ c).prod.uc * min (computeAt newP K) C at r1
    change (dryV φ hφ c).prod.rn (C + 5 * C / 1000) K = (dryV φ hφ c).prod.γ * (dryV φ hφ c).prod.Y (C + 5 * C / 1000) K
      - (dryV φ hφ c).prod.uc * min (computeAt newP K) (C + 5 * C / 1000) at r2
    rw [min_eq_right (by linarith), eγ, hu] at r1 r2
    have ht := CompleteLoopVoteBallot.rpow_tangent (g := 1 / 20) (x := C + 5 * C / 1000) (y := C) (by norm_num) (by norm_num) (by linarith) hC0
    have hsl := d_slope (C := C + 5 * C / 1000) hK (by linarith) hC'
    set Y1 := (dryV φ hφ c).prod.Y C K
    set Y2 := (dryV φ hφ c).prod.Y (C + 5 * C / 1000) K
    have hdY : 408 / 100 * (5 * C / 1000) ≤ Y2 - Y1 := by
      have h1 := mul_le_mul_of_nonneg_left ht (bse_pos newP_regular hK).le
      have h2 := mul_le_mul_of_nonneg_right hsl (show 0 ≤ 5 * C / 1000 by linarith)
      rw [o1, o2]
      linarith
    have hτ := h.split_mem 1
    have t0 : 0 ≤ z 1 2 := hτ.1
    have t1 : z 1 2 ≤ 1 := hτ.2
    unfold incN
    show 0 < xN (dryV φ hφ c) plain z a 1 j * (((dryV φ hφ c).prod.α - z 1 2 * (1 / 100)) * Y2 + (dryV φ hφ c).prod.rn (C + 5 * C / 1000) K)
        + newD.ℓ j * (((dryV φ hφ c).prod.ω - (1 - z 1 2) * (1 / 100)) * Y2)
      - (xN (dryV φ hφ c) plain z a 1 j * (((dryV φ hφ c).prod.α - z 1 2 * (1 / 100)) * Y1 + (dryV φ hφ c).prod.rn C K)
        + newD.ℓ j * (((dryV φ hφ c).prod.ω - (1 - z 1 2) * (1 / 100)) * Y1))
    rw [r1, r2, eα, eω, hjl]
    set X := xN (dryV φ hφ c) plain z a 1 j
    set τ := z 1 2
    have hA : 38 / 100 * X + 61 / 300 ≤ X * (38 / 100 - τ / 100) + 1 / 3 * (61 / 100 + τ / 100) := by
      nlinarith [mul_nonneg t0 (sub_nonneg.2 x2)]
    have h3 := mul_le_mul hA hdY (by linarith) ((by linarith : (0 : ℝ) ≤ 38 / 100 * X + 61 / 300).trans hA)
    have h4 : 0 < (38 / 100 * X + 61 / 300) * (408 / 100 * (5 * C / 1000)) - 4 * X * (5 * C / 1000) := by
      have : 0 < ((38 / 100 * X + 61 / 300) * (408 / 100) - 4 * X) * (5 * C / 1000) := mul_pos (by linarith) (by linarith)
      linarith
    linarith
  have b0 : cap (dryV φ hφ c) z 0 = 1 / 100 := d_C (hφ := hφ)
  have hy0 : freeInv (dryV φ hφ c) z a 0 x j 0 = (nums (dryV φ hφ c) plain z).2 j 0 := by
    unfold freeInv
    rw [e0, zero_mul, ite_self, ite_eq_right (show ¬ (dryV φ hφ c).tr.par 0 = some 0 by simp [dryV, twoTree])]; ring
  have hy1 : freeInv (dryV φ hφ c) z a 0 x j 1 = (nums (dryV φ hφ c) plain z).2 j 1
      + (incN (dryV φ hφ c) plain z a j 1 (C + 5 * C / 1000) - incN (dryV φ hφ c) plain z a j 1 C) := by
    unfold freeInv
    rw [e0, zero_mul, ite_self, ite_eq_left (show (dryV φ hφ c).tr.par 1 = some 0 from rfl), b0, zero_add]
    have q1 : (1 - (dryV φ hφ c).dc) * (1 / 100) + x / (dryV φ hφ c).bc = C + 5 * C / 1000 := by
      show (1 - 1 / 5) * (1 / 100) + x / (1000 : ℝ) = _
      rw [hx]; linarith
    have q2 : (1 - (dryV φ hφ c).dc) * (1 / 100) + z 0 3 / (dryV φ hφ c).bc = C := by
      show (1 - 1 / 5) * (1 / 100) + z 0 3 / (1000 : ℝ) = _
      linarith
    rw [q1, q2]
  -- the worker keeps its plan and eats more at the second date
  have hb := h.best j
  have g0 : cN (frame (dryV φ hφ c) fun j => crraUtility ((dryV φ hφ c).σ j)) (freeR (dryV φ hφ c) z) (freeInv (dryV φ hφ c) z a 0 x) j (a j) 0
      = cN (frame (dryV φ hφ c) fun j => crraUtility ((dryV φ hφ c).σ j)) (freeR (dryV φ hφ c) z) (nums (dryV φ hφ c) plain z).2 j (a j) 0 := by
    unfold cN; rw [hy0]
  have g1 : cN (frame (dryV φ hφ c) fun j => crraUtility ((dryV φ hφ c).σ j)) (freeR (dryV φ hφ c) z) (nums (dryV φ hφ c) plain z).2 j (a j) 1
      < cN (frame (dryV φ hφ c) fun j => crraUtility ((dryV φ hφ c).σ j)) (freeR (dryV φ hφ c) z) (freeInv (dryV φ hφ c) z a 0 x) j (a j) 1 := by
    unfold cN; rw [hy1]; linarith
  refine ⟨a j, hb.1, fun _ _ => rfl, fun k => ?_, ?_⟩
  · fin_cases k
    · exact (hb.2.1 0).trans_eq g0.symm
    · exact (hb.2.1 1).trans g1
  · unfold uN
    rw [Fin.sum_univ_two, Fin.sum_univ_two, g0]
    refine add_lt_add_right (mul_lt_mul_of_pos_left (CompleteLoopBorrowZero.crra_lt (dryD_base (φ := φ) (h := hφ).σ_gt_one j) (hb.2.1 1) g1)
      (mul_pos (pow_pos (dryD_base (φ := φ) (h := hφ).reg.β_pos j) _) one_pos)) _

/-- **No equilibrium when nothing limits investment.** The workers push investment so far that the owner can only live if next year's capital is tiny.
Then next year is so poor that everybody would rather save now. -/
theorem no_free : ¬ FreeEq (dryV φ hφ c) z a := by
  intro h
  have hP := (dryD_base (φ := φ) (h := hφ)).mreg
  obtain ⟨eα, eγ, eω, -, hu⟩ := d_num (φ := φ) (hφ := hφ) (c := c)
  obtain ⟨i0, i1⟩ := d_amount h
  have hC1 := d_C1 h
  have ha : ∀ j n, 0 ≤ a j n := fun j n => ((h.best j).1 n).1
  -- the first date
  have b0 : cap (dryV φ hφ c) z 0 = 1 / 100 := d_C (hφ := hφ)
  have k0 : kN (dryV φ hφ c) plain z 0 = 1 := rfl
  have k1 : kN (dryV φ hφ c) plain z 1 = z 0 0 := rfl
  have y0 : yN (dryV φ hφ c) plain z 0 = outC newP (1 / 100) 1 := by unfold yN; rw [b0, k0]; rfl
  have y0l : 12 ≤ yN (dryV φ hφ c) plain z 0 := by rw [y0]; exact d_low (by norm_num)
  have y0u : yN (dryV φ hφ c) plain z 0 ≤ 16 := by rw [y0]; exact (min_le_left _ _).trans d_high
  have rn0 : rnN (dryV φ hφ c) plain z 0 ≤ 1 / 20 * yN (dryV φ hφ c) plain z 0 := by
    have := rn_le hP (C := cap (dryV φ hφ c) z 0) (K := 1) (by rw [b0]; norm_num) one_pos
    rwa [show (dryD φ hφ).prod.γ = 1 / 20 from eγ] at this
  obtain ⟨q1, q2⟩ := d_ret (φ := φ) (hφ := hφ) (c := c) (z := z) 0 (by rw [k0]; exact one_pos)
  rw [k0, mul_one, mul_one] at q1
  have t0 : 0 ≤ z 0 2 := (h.split_mem 0).1
  have t0' : z 0 2 ≤ 1 := (h.split_mem 0).2
  have ho : ∀ n, (nums (dryV φ hφ c) plain z).2 0 n = 0 := fun n => zero_mul _
  have o0 := (h.best 0).2.1 0
  have o1 := (h.best 0).2.1 1
  rw [(d_eat 0 _ _ _).1, ho, show newD.x0 0 = 1 from rfl] at o0
  rw [(d_eat 0 _ _ _).2, ho] at o1
  have r0 : 0 < freeR (dryV φ hφ c) z 0 := by linarith [ha 0 0]
  have hC1u : cap (dryV φ hφ c) z 1 ≤ 15 / 1000 := by
    have := mul_nonneg t0 (show 0 ≤ yN (dryV φ hφ c) plain z 0 by linarith)
    linarith
  -- next year's capital
  have a0 : 0 < a 0 0 := lt_of_le_of_ne (ha 0 0) fun e => by rw [← e, mul_zero] at o1; linarith [ha 0 1]
  have hK : 0 < z 0 0 := by
    rw [h.clear]; exact a0.trans_le (single_le_sum (f := fun j => a j 0) (fun j _ => ha j 0) (mem_univ 0))
  have hD := d_push h hK
  have hK1 : z 0 0 < 1 := by
    by_contra hge
    push Not at hge
    linarith [d_D1.trans (computeAt_mono newP_regular one_pos hge)]
  -- the second date
  have hC1l : 8 / 1000 ≤ cap (dryV φ hφ c) z 1 := by linarith
  have y1l : 12 * z 0 0 ≤ yN (dryV φ hφ c) plain z 1 := by
    have h1 := hP.Y_div_anti (C := cap (dryV φ hφ c) z 1) (by linarith) hK hK1.le
    rw [div_one] at h1
    have h2 : 12 ≤ (dryD φ hφ).prod.Y (cap (dryV φ hφ c) z 1) 1 := d_low hC1l
    have h3 := h2.trans h1
    rw [le_div_iff₀ hK] at h3
    exact h3
  have y1u : yN (dryV φ hφ c) plain z 1 ≤ 5 / 4 := by
    have h1 : yN (dryV φ hφ c) plain z 1 ≤ outY newP (z 0 0) := min_le_left _ _
    have h2 := CompleteLoopComputeRent.share_demand newP_regular hK
    rw [d_uc, show newP.γ = 1 / 20 from eγ] at h2
    linarith
  have rn1 : 0 ≤ rnN (dryV φ hφ c) plain z 1 := hP.rn_nonneg (by linarith) hK
  have rn1' : rnN (dryV φ hφ c) plain z 1 ≤ 1 / 20 * yN (dryV φ hφ c) plain z 1 := by
    have := rn_le hP (C := cap (dryV φ hφ c) z 1) (by linarith) hK
    rwa [show (dryD φ hφ).prod.γ = 1 / 20 from eγ] at this
  obtain ⟨p1, p2⟩ := d_ret (φ := φ) (hφ := hφ) (c := c) (z := z) 1 hK
  rw [k1, i1] at p1
  have t1 : 0 ≤ z 1 2 := (h.split_mem 1).1
  have t1' : z 1 2 ≤ 1 := (h.split_mem 1).2
  have hR : 50 / 47 ≤ freeR (dryV φ hφ c) z 1 := by
    refine le_of_mul_le_mul_right ?_ hK
    rw [p1]
    have h2 : 32 / 100 * yN (dryV φ hφ c) plain z 1 ≤ (33 / 100 - z 1 2 / 100) * yN (dryV φ hφ c) plain z 1 :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  -- everybody together
  have hs := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin 4))) => d_euler h hR j
  have w : ∀ n, ∑ j, (nums (dryV φ hφ c) plain z).2 j n = wgN (dryV φ hφ c) plain z n := fun n => by
    show ∑ j, (dryV φ hφ c).lab j n * wgN (dryV φ hφ c) plain z n = _
    rw [← sum_mul, (dryV φ hφ c).keep.lab_sum newD_base.ℓ_sum, one_mul]
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at hs
  rw [w, w, ← h.clear, ← h.clear, newD_base.x0_sum, mul_one, p1, p2, q2] at hs
  have hl : 0 ≤ z 1 0 := by rw [h.clear]; exact sum_nonneg fun j _ => ha j 1
  have e1 : 61 / 100 * yN (dryV φ hφ c) plain z 0 ≤ (31 / 50 - (1 - z 0 2) / 100) * yN (dryV φ hφ c) plain z 0 :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hY1 : 0 ≤ yN (dryV φ hφ c) plain z 1 := by linarith
  linarith

end Free

/-- **With no limit there may be no equilibrium (NEGATIVE).** Two dates, no risk, open financing, a levy of 1%. One household owns everything and never
works. Three workers start with nothing and have one vote each, as the owner has. Compute is scarce at the start and dear to build. The cost of
running compute, technology and tastes are those of `rent_only_NEGATIVE`.
1. For every part `φ` below one there is an equilibrium in which what is added to the rent is at most that part of what claims earn.
2. If any amount up to what the next date can use may be voted, there is none, whatever the floor on compute. -/
theorem no_limit_NEGATIVE : (∀ φ (hφ : 0 ≤ φ ∧ φ < 1), ∃ c z a, 0 < c ∧ VoteEq (dryV φ hφ c) plain z a) ∧
    ∀ φ (hφ : 0 ≤ φ ∧ φ < 1) c z a, ¬ FreeEq (dryV φ hφ c) z a := by
  refine ⟨fun φ hφ => ?_, fun φ hφ c z a => no_free⟩
  obtain ⟨m0, M, c, ch, h1, h2, h3, h4, h⟩ := votes_on_every_tree.{0} (dryD_base (φ := φ) (h := hφ)) 0
  obtain ⟨-, z, a, hv, -⟩ := h (Fin 2) (dryV φ hφ c) rfl rfl (dry_ok c)
  exact ⟨c, z, a, h4, hv⟩

end Scarce

end CoreInvestMore

#print axioms CoreInvestMore.more_base
#print axioms CoreInvestMore.more_ok
#print axioms CoreInvestMore.room_loop
#print axioms CoreInvestMore.same_i
#print axioms CoreInvestMore.same_nums
#print axioms CoreInvestMore.same_moves
#print axioms CoreInvestMore.old_cap_test
#print axioms CoreInvestMore.newD_base
#print axioms CoreInvestMore.newW_ok
#print axioms CoreInvestMore.f_big
#print axioms CoreInvestMore.f_twins
#print axioms CoreInvestMore.f_more
#print axioms CoreInvestMore.rent_only_NEGATIVE
#print axioms CoreInvestMore.best_same
#print axioms CoreInvestMore.dryD_base
#print axioms CoreInvestMore.dry_ok
#print axioms CoreInvestMore.d_euler
#print axioms CoreInvestMore.d_push
#print axioms CoreInvestMore.no_free
#print axioms CoreInvestMore.no_limit_NEGATIVE
