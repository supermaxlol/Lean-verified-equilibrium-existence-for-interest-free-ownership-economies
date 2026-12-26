/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopOneOutcome
import CompleteLoopWitness

/-!
# A limit on loans, with the core as limit zero

In the core nobody can owe anything: claims are never below zero. Here household `j` may owe up to `b j` claims, and the limit is given from outside. The core is the case `b = 0`.

**What a loan is here.** Who owes, owes claims. At the next date it pays what those claims bring, so the lender shares good and bad years. Claims still add up to capital, and there is no
new price. This is not the bond with a fixed interest of A. Ndiaye, "Debt Overhang versus Liquidity" (arXiv 2612.10055). Only the limit zero, the no-borrowing setting, is common to both. Bonds
in the core are not in this file.

## PROVED

- `shift`: a household that may owe up to `b` is a household of the core that counts its claims from `-b` up, and earns `(1 - r) * b` more at each node.
- `slack_same`: one fixed number of claims above zero, for all dates and histories. Take a vote equilibrium of the core in which no household ever holds fewer than that. Then it is an equilibrium for every limit on loans: the
  same prices, claims and votes. Nobody takes a loan, though it could. Closures are allowed. A decisive group whose voters may borrow gains nothing either.
- `alike_any_limit`: a class of economies in which nobody ever borrows. Households have the same patience and curvature, and each starts with the same part of claims as of labour. There is a vote equilibrium
  with no last date, and it stays one for every limit. It says nothing about economies in which loans are used.
- `eats_at_limit`: a household that owes all it may can eat exactly when what it earns is more than `(r - 1) * b`.
- `room_helps`: at given prices a higher limit makes no household worse off.
- `any_limit_witness`: yearly numbers and real shocks, two households, any limit.

## NEGATIVE

- `at_limit_NEGATIVE`: at given prices, a household that owes the limit and earns no more than `(r - 1) * b` has nothing to eat, whatever it plans. At a return of `21/20` a year that is twenty years of its earnings
  (`limit_in_years`). Whether an equilibrium brings such prices is not claimed.
- `no_work_NEGATIVE`: a household that never works and starts with nothing. Take a history on which returns, multiplied up, pass every bound. Then no limit on loans, however high, lets it eat
  at every date: its debt would have to pass the limit. So a loan does not replace means.
- `no_worker_on_loans_NEGATIVE`: so without shocks no vote equilibrium has such a household and also another one that always holds claims and never eats less than a fixed amount.
- `at_par_it_can`: the condition on returns is needed. At returns of one for ever such a household can live on loans, always owing a little more and never reaching the limit.
- `returns_pass_every_bound`: without shocks and with financing open, the condition holds when one other household holds claims at every date and never eats less than a fixed amount. With real
  shocks it is not checked.

## Limits

- `slack_same` needs that nobody comes near zero. When somebody does want to borrow, `CompleteLoopBorrowForever.small_limit_loop` gives an equilibrium for small limits, in every economy of the core. For limits that are not small, existence is OPEN.
- After a closure the core's line stays: no position in claims goes up beyond what wear leaves. For a debtor this means that it can't pay down faster than wear, and that it may still
  owe more, up to its limit.
- Votes: a household that owes has no votes from claims. Its share counts as zero.
- `room_helps` and `at_limit_NEGATIVE` are at given prices. When prices move, somebody may lose from a higher limit. That is OPEN here.
- That a limit of zero is best is not claimed. Where the limit comes from is not modeled, and neither is law.
-/

namespace CompleteLoopBorrowLimit

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction CompleteLoopRationed
  CompleteLoopTree CompleteLoopTreeInf CompleteLoopVoteTreeHouse CompleteLoopVoteTree CompleteLoopVoteTreeChain
  CompleteLoopVoteTreeRange CompleteLoopVoteNode CompleteLoopVoteTreeCut CompleteLoopNodeRange CompleteLoopVoteTreeJoin
  CompleteLoopVoteTreeBounds CompleteLoopOneOutcome CompleteLoopTreeGain CrraGeneralSigma
open CompleteLoopTreeRangeInfinite (ich ipar_ich crraE crraE_eq)
open CompleteLoopWitness (links_of_vote)

universe u

/-! ## Plans that may owe -/

section House

variable {Nd I : Type*} {E : TreeEcon Nd I} {j : I}

/-- **The limits when `j` may owe up to `b` claims.** At a node with financing shut no position in claims goes up beyond what wear leaves of it. -/
def LimitsB (E : TreeEcon Nd I) (b : ℝ) (j : I) (a : Nd → ℝ) : Prop :=
  ∀ n, -b ≤ a n ∧ (E.κ n = 0 → a n ≤ (1 - E.dep) * ain E j a n)

/-- With the limit zero these are the limits of the core. -/
theorem limitsB_zero {a : Nd → ℝ} : LimitsB E 0 j a ↔ Limits E j a := by
  unfold LimitsB Limits; simp only [neg_zero]

/-- A higher limit allows more plans. -/
theorem limitsB_mono {b b' : ℝ} (h : b ≤ b') {a : Nd → ℝ} (ha : LimitsB E b j a) : LimitsB E b' j a :=
  fun n => ⟨(neg_le_neg h).trans (ha n).1, (ha n).2⟩

/-- **Loans are a shift of the core's household (PROVED).** Count claims from the limit up: `p = a + b`, and start with `b` more. Then `p` is never below zero, and
consumption is that of a household of the core that earns `(1 - r n) * b` more at each node. At a shut node the bound moves by the wear on `b`. -/
theorem shift (r : Nd → ℝ) (y : I → Nd → ℝ) (b : ℝ) (a : Nd → ℝ) :
    let E' : TreeEcon Nd I := { E with F0 := fun i => E.F0 i + b }
    (∀ n, cN E r y j a n = cN E' r (fun i m => y i m + (1 - r m) * b) j (fun m => a m + b) n) ∧
    (LimitsB E b j a ↔ ∀ n, 0 ≤ a n + b ∧ (E.κ n = 0 → a n + b ≤ (1 - E.dep) * ain E' j (fun m => a m + b) n + E.dep * b)) := by
  intro E'
  have h : ∀ n, ain E' j (fun m => a m + b) n = ain E j a n + b := fun n => by
    unfold ain
    show (match E.tr.par n with | none => E.F0 j + b | some m => a m + b) = _
    rcases E.tr.par n with _ | m <;> rfl
  refine ⟨fun n => ?_, forall_congr' fun n => ?_⟩
  · unfold cN; rw [h]; ring
  · rw [h]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, fun hk => by linarith [h2 hk]⟩
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, fun hk => by linarith [h2 hk]⟩

/-- The plan a part `t` of the way from `a` to `p`. -/
def mix (t : ℝ) (a p : Nd → ℝ) (n : Nd) : ℝ := a n + t * (p n - a n)

theorem ain_mix (t : ℝ) (a p : Nd → ℝ) (n : Nd) :
    ain E j (mix t a p) n = ain E j a n + t * (ain E j p n - ain E j a n) := by
  unfold ain
  rcases E.tr.par n with _ | m
  · show E.F0 j = E.F0 j + t * (E.F0 j - E.F0 j); ring
  · rfl

/-- Consumption moves in the same proportion when incomes do. -/
theorem cN_mix (t : ℝ) (r : Nd → ℝ) (y y' : I → Nd → ℝ) (a p : Nd → ℝ) (n : Nd) :
    cN E r (fun i m => y i m + t * (y' i m - y i m)) j (mix t a p) n
      = (1 - t) * cN E r y j a n + t * cN E r y' j p n := by
  unfold cN; rw [ain_mix]; unfold mix; ring

/-- **A small step towards a plan that owes does not owe (PROVED).** When `a` keeps at least `m` claims at every node, the plan a part `t` of the way
to any plan with limit `b` keeps the core's limits, for `t` up to `m / (m + b)`. -/
theorem mix_limits {b m t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (ht : t * (m + b) ≤ m) {a p : Nd → ℝ} (ha : Limits E j a)
    (hm : ∀ n, m ≤ a n) (hp : LimitsB E b j p) : Limits E j (mix t a p) := fun n => by
  have h2 := mul_le_mul_of_nonneg_left (hm n) (by linarith : 0 ≤ 1 - t)
  have h3 := mul_le_mul_of_nonneg_left (hp n).1 h0
  refine ⟨by unfold mix; linarith, fun hk => ?_⟩
  have h4 := mul_le_mul_of_nonneg_left ((ha n).2 hk) (by linarith : 0 ≤ 1 - t)
  have h5 := mul_le_mul_of_nonneg_left ((hp n).2 hk) h0
  rw [ain_mix]; unfold mix; linarith

/-- **Eating at the limit (PROVED).** A household that brings a debt of `b` into a node, and may owe `b` there, can choose a plan with something to eat exactly when it earns
more than `(r - 1) * b`. -/
theorem eats_at_limit {b r y : ℝ} : (∃ x, -b ≤ x ∧ 0 < r * -b + y - x) ↔ (r - 1) * b < y :=
  ⟨fun ⟨x, h1, h2⟩ => by linarith, fun h => ⟨-b, le_rfl, by linarith⟩⟩

/-- **NEGATIVE: a limit that is too high for what one earns (PROVED).** At given returns and incomes, `j` owes `b` when it comes to node `n`, and earns no more than `(r n - 1) * b` there. Then no plan within the limit lets it eat. -/
theorem at_limit_NEGATIVE {r : Nd → ℝ} {y : I → Nd → ℝ} {b : ℝ} {p : Nd → ℝ} (hp : LimitsB E b j p) {n : Nd}
    (hin : ain E j p n = -b) (hy : y j n ≤ (r n - 1) * b) : ¬ 0 < cN E r y j p n := fun h => by
  unfold cN at h; rw [hin] at h
  exact absurd ((eats_at_limit (b := b) (r := r n) (y := y j n)).1 ⟨p n, (hp n).1, h⟩) (not_lt.2 hy)

/-- At a return of `21/20` a year, who owes `b` can eat exactly when it owes less than twenty years of what it earns. -/
theorem limit_in_years {b y : ℝ} : (∃ x, -b ≤ x ∧ 0 < 21 / 20 * -b + y - x) ↔ b < 20 * y := by
  rw [eats_at_limit]; constructor <;> intro h <;> linarith

end House

/-! ## Who never works -/

section NoWork

variable {S I : Type*} {E : TreeEcon (IHist S) I} {j : I}

/-- The node at date `t` of the endless history `s`. -/
def along (s : ℕ → S) (t : ℕ) : IHist S := ⟨t, fun i => s i⟩

theorem ain_along (htr : E.tr = itree S) (p : IHist S → ℝ) (s : ℕ → S) (t : ℕ) :
    ain E j p (along s (t + 1)) = p (along s t) := by
  unfold ain
  rw [htr, show (itree S).par (along s (t + 1)) = some (along s t) from by
    change ipar (along s (t + 1)) = some (along s t)
    unfold ipar along
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    rfl]

theorem ain_first (htr : E.tr = itree S) (p : IHist S → ℝ) (s : ℕ → S) : ain E j p (along s 0) = E.F0 j := by
  unfold ain
  rw [htr, show (itree S).par (along s 0) = none from by change ipar (along s 0) = none; unfold ipar along; simp]

/-- Returns multiplied up along a history, from the second date on. -/
def grown (r : IHist S → ℝ) (s : ℕ → S) (t : ℕ) : ℝ := ∏ i ∈ range t, r (along s (i + 1))

/-- **NEGATIVE: who never works can't live on loans (PROVED).** `j` starts with nothing and earns nothing. On some history returns, multiplied up, pass every bound. Then with no limit `b`, however high, is there a
plan on which it eats at every date of that history. -/
theorem no_work_NEGATIVE (htr : E.tr = itree S) {r : IHist S → ℝ} {y : I → IHist S → ℝ} (hF : E.F0 j = 0) (hy : ∀ n, y j n = 0)
    (hr : ∀ n, 0 ≤ r n) {s : ℕ → S} (hR : ∀ B, ∃ t, B < grown r s t) (b : ℝ) :
    ¬ ∃ p, LimitsB E b j p ∧ ∀ t, 0 < cN E r y j p (along s t) := by
  rintro ⟨p, hp, hc⟩
  have h0 : p (along s 0) < 0 := by
    have := hc 0; unfold cN at this; rw [ain_first htr, hF, hy] at this; linarith
  have key : ∀ t, p (along s t) ≤ p (along s 0) * grown r s t := fun t => by
    induction t with
    | zero => simp [grown]
    | succ t ih =>
      have h1 := hc (t + 1)
      unfold cN at h1; rw [ain_along htr, hy] at h1
      have h2 := mul_le_mul_of_nonneg_left ih (hr (along s (t + 1)))
      unfold grown at h2 ⊢
      rw [prod_range_succ]; linarith
  obtain ⟨t, ht⟩ := hR (b / -p (along s 0))
  rw [div_lt_iff₀ (by linarith)] at ht
  linarith [key t, (hp (along s t)).1]

/-- **The condition on returns is needed (PROVED).** At returns of one for ever, with financing open, a household that never works and starts with nothing eats at every node by owing always a
little more. It never reaches the limit `b`. -/
theorem at_par_it_can (htr : E.tr = itree S) {y : I → IHist S → ℝ} (hF : E.F0 j = 0) (hy : ∀ n, y j n = 0) (hk : ∀ n, E.κ n = 1) {b : ℝ}
    (hb : 0 < b) : ∃ p, LimitsB E b j p ∧ (∀ n, -b < p n) ∧ ∀ n, 0 < cN E (fun _ => 1) y j p n := by
  have hpow : ∀ t : ℕ, 0 < (1 / 2 : ℝ) ^ t := fun t => by positivity
  refine ⟨fun n => -b * (1 - (1 / 2) ^ (n.1 + 1)), fun n => ⟨?_, fun h => ?_⟩, fun n => ?_, fun n => ?_⟩
  · nlinarith [mul_pos hb (hpow (n.1 + 1))]
  · rw [hk] at h; exact absurd h one_ne_zero
  · nlinarith [mul_pos hb (hpow (n.1 + 1))]
  · have h1 : ain E j (fun n => -b * (1 - (1 / 2) ^ (n.1 + 1))) n = -b * (1 - (1 / 2) ^ n.1) := by
      unfold ain
      rw [htr, show (itree S).par n = ipar n from rfl]
      rcases hp : ipar n with _ | m
      · have h0 : n.1 = 0 := by
          unfold ipar at hp; by_contra hc; simp [hc] at hp
        show E.F0 j = _
        rw [hF, h0]; norm_num
      · have h2 : n.1 = m.1 + 1 := (itree S).rank_par n m hp
        rw [h2]
    unfold cN
    rw [h1, hy]
    simp only [pow_succ]
    nlinarith [mul_pos hb (hpow n.1)]

end NoWork

/-! ## Equilibrium with a limit on loans -/

section Equilibrium

variable {S : Type u} [Fintype S] {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- A household gains, when it may owe up to `b j` claims. -/
def GainsB (W : VInf S I κ J) (b : I → ℝ) (c : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ) (j : I) (n : IHist S)
    (y' : I → IHist S → ℝ) : Prop :=
  ∃ p, LimitsB (W.house c) (b j) j p ∧ (∀ k, ¬ Below (itree S) n k → p k = a j k) ∧
    (∀ k, 0 < cN (W.house c) (W.r c z) y' j p k) ∧
    ∃ η > 0, ∃ᶠ N in atTop, valN (W.at c z (W.y c z)) 0 j (a j) N + η ≤ valN (W.at c z y') 0 j p N

/-- A decisive group gains. A household that owes has no votes from claims: its share counts as zero. -/
def MovesB (W : VInf S I κ J) (b : I → ℝ) (c : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ) (n : IHist S)
    (y' : I → IHist S → ℝ) : Prop :=
  ∃ G : Finset I, VotingPower.Decisive ((W.rl n).weights fun j => max 0 (xN (W.full c) plain z a n j)) (W.rl n).quota G ∧
    ∀ i ∈ G, GainsB W b c z a i n y'

/-- **A vote equilibrium with no last date and a limit on loans.** It is `VInf.VoteEq` with the limit `b j` in place of zero, for the plans in force, for the plans they are
compared with, and for the plans of voters. Who owes, owes claims: at the next date it pays what those claims bring. Claims still add up to capital. -/
structure VoteEqB (W : VInf S I κ J) (b : I → ℝ) (c : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ) : Prop where
  limits : ∀ j, LimitsB (W.house c) (b j) j (a j)
  pos : ∀ j n, 0 < cN (W.house c) (W.r c z) (W.y c z) j (a j) n
  best : ∀ j p, LimitsB (W.house c) (b j) j p → (∀ n, 0 < cN (W.house c) (W.r c z) (W.y c z) j p n) →
    ∀ ε > 0, ∀ᶠ N in atTop,
      valN (W.at c z (W.y c z)) 0 j p N ≤ valN (W.at c z (W.y c z)) 0 j (a j) N + ε
  clear : ∀ n, z n 0 = ∑ j, a j n
  build : ∀ n, z n 1 = capOut (W.full c) plain z n
  split_mem : ∀ n, z n 2 ∈ Set.Icc (W.lo n) (W.hi n)
  share_mem : ∀ n, z n 3 ∈ Set.Icc (0 : ℝ) 1
  split_unbeaten : ∀ n, ∀ τ ∈ Set.Icc (W.lo n) (W.hi n), ¬ MovesB W b c z a n (ySplit (W.full c) plain z a n τ)
  invest_unbeaten : ∀ n, ∀ θ ∈ Set.Icc (0 : ℝ) 1, ¬ MovesB W b c z a n (yInv (W.full c) plain z a n θ)

variable {W : VInf S I κ J} {c : ℝ} {z : Plan (IHist S)} {a : I → IHist S → ℝ} {b : I → ℝ}

/-- The value of a plan in between is at least the same mean of the values. -/
theorem val_mix {j : I} (hσ : 1 < W.σ j) (hπ : ∀ n, 0 < (W.house c).π j n) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    {y' : I → IHist S → ℝ} {p q : IHist S → ℝ} (hq : ∀ n, 0 < cN (W.house c) (W.r c z) (W.y c z) j q n)
    (hp : ∀ n, 0 < cN (W.house c) (W.r c z) y' j p n) (N : ℕ) :
    (1 - t) * valN (W.at c z (W.y c z)) 0 j q N + t * valN (W.at c z y') 0 j p N
      ≤ valN (W.at c z fun i m => W.y c z i m + t * (y' i m - W.y c z i m)) 0 j (mix t q p) N := by
  unfold valN
  rw [← dsum_cmul, ← dsum_cmul, ← dsum_add]
  refine dsum_mono' (fun n => ?_) N
  show (1 - t) * ((W.house c).π j n * crraE (W.σ j) (cN (W.house c) (W.r c z) (W.y c z) j q n))
    + t * ((W.house c).π j n * crraE (W.σ j) (cN (W.house c) (W.r c z) y' j p n))
    ≤ (W.house c).π j n * crraE (W.σ j) (cN (W.house c) (W.r c z) (fun i m => W.y c z i m + t * (y' i m - W.y c z i m)) j (mix t q p) n)
  have hu := (CompleteLoopTreeRange.crra_sconc (zero_lt_one.trans hσ) hσ.ne').concaveOn
  have h2 := hu.2 (hq n) (hp n) (by linarith : 0 ≤ 1 - t) h0 (by ring)
  have h3 : 0 < (1 - t) * cN (W.house c) (W.r c z) (W.y c z) j q n + t * cN (W.house c) (W.r c z) y' j p n := by
    rcases h0.eq_or_lt with rfl | h0'
    · simpa using hq n
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (hq n).le) (mul_pos h0' (hp n))
  rw [cN_mix, crraE_eq (hq n), crraE_eq (hp n), crraE_eq h3]
  simp only [smul_eq_mul] at h2
  have := mul_le_mul_of_nonneg_left h2 (hπ n).le
  linarith

/-- **A gain with loans gives a smaller gain without (PROVED).** Household `j` keeps at least `m > 0` claims at every node. If it gains at incomes `y'` when it may
owe up to `b j`, then it gains without any loan when incomes move a part `t` of the way, or by more. -/
theorem gain_small {j : I} (hv : W.VoteEq c z a) (hσ : 1 < W.σ j) (hπ : ∀ n, 0 < (W.house c).π j n) {m t : ℝ}
    (h0 : 0 < t) (h1 : t ≤ 1) (ht : t * (m + b j) ≤ m) (hm : ∀ n, m ≤ a j n) {n : IHist S} {y' y'' : I → IHist S → ℝ}
    (hy : ∀ k, W.y c z j k + t * (y' j k - W.y c z j k) ≤ y'' j k) (hg : GainsB W b c z a j n y') : W.Gains c z a j n y'' := by
  obtain ⟨p, hpl, hpo, hpp, η, hη, hf⟩ := hg
  have hpos : ∀ k, 0 < cN (W.house c) (W.r c z) (fun i m => W.y c z i m + t * (y' i m - W.y c z i m)) j (mix t (a j) p) k := fun k => by
    rw [cN_mix]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (hv.pos j k).le) (mul_pos h0 (hpp k))
  have hle : ∀ k, cN (W.house c) (W.r c z) (fun i m => W.y c z i m + t * (y' i m - W.y c z i m)) j (mix t (a j) p) k
      ≤ cN (W.house c) (W.r c z) y'' j (mix t (a j) p) k := fun k => by
    unfold cN; linarith [hy k]
  refine ⟨mix t (a j) p, mix_limits h0.le h1 ht (hv.limits j) hm hpl, fun k hk => by unfold mix; rw [hpo k hk]; ring,
    fun k => (hpos k).trans_le (hle k), t * η, mul_pos h0 hη, hf.mono fun N hN => ?_⟩
  have h2 := val_mix (W := W) (c := c) (z := z) hσ hπ h0.le h1 (hv.pos j) hpp N
  have h3 : valN (W.at c z fun i m => W.y c z i m + t * (y' i m - W.y c z i m)) 0 j (mix t (a j) p) N
      ≤ valN (W.at c z y'') 0 j (mix t (a j) p) N := by
    refine dsum_mono' (fun k => mul_le_mul_of_nonneg_left ?_ (hπ k).le) N
    show crraE (W.σ j) (cN (W.house c) (W.r c z) (fun i m => W.y c z i m + t * (y' i m - W.y c z i m)) j (mix t (a j) p) k)
      ≤ crraE (W.σ j) (cN (W.house c) (W.r c z) y'' j (mix t (a j) p) k)
    rw [crraE_eq (hpos k), crraE_eq ((hpos k).trans_le (hle k))]
    exact CompleteLoopTreeRange.crra_mono (zero_lt_one.trans hσ) hσ.ne' (hpos k) (hle k)
  have h4 := mul_le_mul_of_nonneg_left hN h0.le
  linarith

/-- **Income from capacity bends down (PROVED).** Income at a next node, as the share invested moves, is at least the mean of its values at the ends. -/
theorem inc_bends {Nd : Type*} {V : VTree Nd I κ J} {lbar M ch MM : ℝ} {ψ : Nd → ℝ} (h : VHypT V lbar M ch ψ)
    {z : Plan Nd} (hz : z ∈ ZBox V MM ch) {a : I → Nd → ℝ} {n k : Nd} (hk : V.tr.par k = some n)
    (hJ : 0 < topN V (hold ψ M) z n - baseN V z n) {θ0 θ t : ℝ} (hθ0 : θ0 ∈ Set.Icc (0 : ℝ) 1) (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (h0 : 0 ≤ t) (h1 : t ≤ 1) (j : I) (hx : 0 ≤ xN V (hold ψ M) z a k j) :
    incN V (hold ψ M) z a j k (capTh V (hold ψ M) z n θ0)
        + t * (incN V (hold ψ M) z a j k (capTh V (hold ψ M) z n θ) - incN V (hold ψ M) z a j k (capTh V (hold ψ M) z n θ0))
      ≤ incN V (hold ψ M) z a j k (capTh V (hold ψ M) z n (θ0 + t * (θ - θ0))) := by
  have hi : Inner V n := ⟨k, hk⟩
  have hP := h.mreg
  have hK := kN_pos h z k
  have hKe : kN V (hold ψ M) z k = hold ψ M n (z n 0) := by unfold kN; rw [hk]
  have hθt : θ0 + t * (θ - θ0) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor <;> nlinarith [hθ0.1, hθ0.2, hθ.1, hθ.2]
  obtain ⟨hC0, hD0⟩ := capTh_dem h hz hi hJ hθ0
  obtain ⟨hC1, hD1⟩ := capTh_dem h hz hi hJ hθ
  obtain ⟨hC2, hD2⟩ := capTh_dem h hz hi hJ hθt
  rw [← hKe] at hD0 hD1 hD2
  have hsp : ∀ s, spN V (hold ψ M) z n s
      = baseN V z n + s * (topN V (hold ψ M) z n - baseN V z n) := fun s => by unfold spN; exact ite_eq_left hi
  have hmid : capTh V (hold ψ M) z n (θ0 + t * (θ - θ0))
      = (1 - t) * capTh V (hold ψ M) z n θ0 + t * capTh V (hold ψ M) z n θ := by
    unfold capTh; rw [hsp, hsp, hsp]; ring
  have hg0 : 0 ≤ V.prod.g := (hP.γ_pos.trans_le hP.γ_le_g).le
  have hpow := (Real.concaveOn_rpow hg0 hP.g_lt_one.le).2 (Set.mem_Ici.2 hC0.le) (Set.mem_Ici.2 hC1.le)
    (by linarith : 0 ≤ 1 - t) h0 (by ring)
  simp only [smul_eq_mul] at hpow
  rw [← hmid] at hpow
  have o0 := hP.Y_binding hC0 hK hD0
  have o1 := hP.Y_binding hC1 hK hD1
  have o2 := hP.Y_binding hC2 hK hD2
  have r0 := hP.rn_eq hC0 hK
  have r1 := hP.rn_eq hC1 hK
  have r2 := hP.rn_eq hC2 hK
  rw [min_eq_right hD0] at r0
  rw [min_eq_right hD1] at r1
  rw [min_eq_right hD2] at r2
  have hY : (1 - t) * V.prod.Y (capTh V (hold ψ M) z n θ0) (kN V (hold ψ M) z k)
      + t * V.prod.Y (capTh V (hold ψ M) z n θ) (kN V (hold ψ M) z k)
      ≤ V.prod.Y (capTh V (hold ψ M) z n (θ0 + t * (θ - θ0))) (kN V (hold ψ M) z k) := by
    have := mul_le_mul_of_nonneg_left hpow (hP.bs_pos hK).le
    rw [o0, o1, o2]; linarith
  obtain ⟨-, -, hc1, hc2⟩ := split_pos h hz k
  have hcoef : 0 ≤ xN V (hold ψ M) z a k j * ((V.prod.α - z k 2 * V.lam k) + V.prod.γ)
      + V.lab j k * (V.prod.ω - (1 - z k 2) * V.lam k) :=
    add_nonneg (mul_nonneg hx (by linarith [hP.γ_pos])) (mul_nonneg (lab_nonneg h j k) hc2.le)
  have h2 := mul_le_mul_of_nonneg_left hY hcoef
  unfold incN
  rw [r0, r1, r2]
  rw [hmid] at h2 ⊢
  linarith

/-- **When nobody is near zero, the limit does not matter (PROVED).** Take a vote equilibrium of the core, with its band. If every household keeps at least `m > 0` claims at every node, then it is an
equilibrium for every limit on loans: the same prices, the same claims, the same votes. -/
theorem slack_same [Nonempty S] {lbar M ch m0 m : ℝ} (hv : W.VoteEq c z a) (hfull : VHypT (W.full c) lbar M ch (fun _ => m0))
    (hzB : z ∈ ZBox (W.full c) M ch) (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) (hm0 : 0 < m) (hm : ∀ j n, m ≤ a j n)
    (hb : ∀ j, 0 ≤ b j) : VoteEqB W b c z a := by
  classical
  have hσ := hfull.σ_gt_one
  have hπ : ∀ j n, 0 < (W.house c).π j n := fun j n => mul_pos (pow_pos (hfull.reg.β_pos j) _) (hfull.pr_pos n)
  -- one step size serves everybody
  set B := ∑ j, b j with hB
  have hbB : ∀ j, b j ≤ B := fun j => single_le_sum (fun i _ => hb i) (mem_univ j)
  have hB0 : 0 ≤ B := sum_nonneg fun i _ => hb i
  set t := m / (m + B) with ht
  have hmB : 0 < m + B := by linarith
  have t0 : 0 < t := div_pos hm0 hmB
  have t1 : t ≤ 1 := (div_le_one hmB).2 (by linarith)
  have t2 : ∀ j, t * (m + b j) ≤ m := fun j => by
    have h1 := mul_le_mul_of_nonneg_left (add_le_add_right (hbB j) m) t0.le
    rw [ht, div_mul_cancel₀ _ hmB.ne'] at h1
    exact h1
  have hr' : ∀ n, Inner (W.full c) n → m0 ≤ z n 0 ∧ z n 0 ≤ M := fun n _ => hband n
  have hk := kN_plain (V := W.full c) hr'
  have hsp := spN_plain (V := W.full c) hr'
  obtain ⟨hxe, -, -, -⟩ := marg_hold_plain (W := W) (c := c) (a := a) hband
  have hcte : capTh (W.full c) (hold (fun _ => m0) M) z = capTh (W.full c) plain z := by
    funext n s; unfold capTh; rw [hsp]
  have hince : incN (W.full c) (hold (fun _ => m0) M) z a = incN (W.full c) plain z a := by
    funext j k C; unfold incN; rw [hxe, hk]
  have hin : ∀ n, Inner (W.full c) n := fun n => inner_full n
  have hKp : ∀ n, 0 < kN (W.full c) plain z n := fun n => by rw [← hk]; exact kN_pos hfull z n
  have hx : ∀ n j, 0 ≤ xN (W.full c) plain z a n j := fun n j => by
    refine div_nonneg ?_ (hKp n).le
    unfold ain
    rcases (frame (W.full c) fun j => crraUtility ((W.full c).σ j)).tr.par n with _ | p
    · exact mul_nonneg (hfull.x0_nonneg j) hfull.reg.K0_pos.le
    · exact (hv.limits j p).1
  have hmax : ∀ n, (fun j => max 0 (xN (W.full c) plain z a n j)) = xN (W.full c) plain z a n := fun n =>
    funext fun j => max_eq_right (hx n j)
  refine
    { limits := fun j n => ⟨by linarith [hm j n, hb j], (hv.limits j n).2⟩
      pos := hv.pos
      best := fun j p hp hpp ε hε => ?_
      clear := hv.clear, build := hv.build, split_mem := hv.split_mem, share_mem := hv.share_mem
      split_unbeaten := ?_
      invest_unbeaten := ?_ }
  · have hcm : ∀ n, cN (W.house c) (W.r c z) (W.y c z) j (mix t (a j) p) n
        = (1 - t) * cN (W.house c) (W.r c z) (W.y c z) j (a j) n + t * cN (W.house c) (W.r c z) (W.y c z) j p n := fun n => by
      rw [← cN_mix]; congr 1; funext i m; ring
    have h1 := hv.best j (mix t (a j) p) (mix_limits t0.le t1 (t2 j) (hv.limits j) (hm j) hp)
      (fun n => by
        rw [hcm]
        exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (hv.pos j n).le) (mul_pos t0 (hpp n)))
      (t * ε) (mul_pos t0 hε)
    filter_upwards [h1] with N hN
    have h2 := val_mix (W := W) (c := c) (z := z) (hσ j) (hπ j) t0.le t1 (hv.pos j) hpp N
    have h3 : (fun i m => W.y c z i m + t * (W.y c z i m - W.y c z i m)) = W.y c z := by funext i m; ring
    rw [h3] at h2
    have h4 : t * valN (W.at c z (W.y c z)) 0 j p N ≤ t * (valN (W.at c z (W.y c z)) 0 j (a j) N + ε) := by linarith
    exact le_of_mul_le_mul_left h4 t0
  · rintro n τ hτ ⟨G, hG, hg⟩
    rw [hmax] at hG
    have hmid : z n 2 + t * (τ - z n 2) ∈ Set.Icc (W.lo n) (W.hi n) := by
      have h1 := hv.split_mem n
      constructor <;> nlinarith [h1.1, h1.2, hτ.1, hτ.2]
    refine hv.split_unbeaten n _ hmid ⟨G, hG, fun i hi => gain_small hv (hσ i) (hπ i) t0 t1 (t2 i) (hm i) (fun k => le_of_eq ?_) (hg i hi)⟩
    show W.y c z i k + t * (ySplit (W.full c) plain z a n τ i k - W.y c z i k) = _
    unfold ySplit VInf.y
    split_ifs <;> ring
  · rintro n θ hθ ⟨G, hG, hg⟩
    rw [hmax] at hG
    have hs := hv.share_mem n
    have hmid : z n 3 + t * (θ - z n 3) ∈ Set.Icc (0 : ℝ) 1 := by
      constructor <;> nlinarith [hs.1, hs.2, hθ.1, hθ.2]
    refine hv.invest_unbeaten n _ hmid ⟨G, hG, fun i hi => gain_small hv (hσ i) (hπ i) t0 t1 (t2 i) (hm i) (fun k => ?_) (hg i hi)⟩
    have hspn : ∀ s, spN (W.full c) plain z n s
        = baseN (W.full c) z n + s * (topN (W.full c) plain z n - baseN (W.full c) z n) := fun s => by
      unfold spN; exact ite_eq_left (hin n)
    have e1 : (if k = n then xN (W.full c) plain z a n i
          * (iN (W.full c) plain z n - spN (W.full c) plain z n (z n 3 + t * (θ - z n 3))) else 0)
        = t * if k = n then xN (W.full c) plain z a n i * (iN (W.full c) plain z n - spN (W.full c) plain z n θ) else 0 := by
      split_ifs
      · unfold iN; rw [hspn, hspn, hspn]; ring
      · ring
    have e2 : t * (if (W.full c).tr.par k = some n then incN (W.full c) plain z a i k (capTh (W.full c) plain z n θ)
          - incN (W.full c) plain z a i k (capTh (W.full c) plain z n (z n 3)) else 0)
        ≤ if (W.full c).tr.par k = some n then incN (W.full c) plain z a i k (capTh (W.full c) plain z n (z n 3 + t * (θ - z n 3)))
          - incN (W.full c) plain z a i k (capTh (W.full c) plain z n (z n 3)) else 0 := by
      split_ifs with hp
      · rcases (sub_nonneg.2 (base_le_top hfull hzB n)).eq_or_lt with hJ | hJ
        · have hJ' : topN (W.full c) plain z n - baseN (W.full c) z n = 0 := by
            rw [← topN_plain hr' (hin n)]; exact hJ.symm
          have hct : ∀ s, capTh (W.full c) plain z n s = capTh (W.full c) plain z n (z n 3) := fun s => by
            unfold capTh; rw [hspn, hspn, hJ']; ring
          rw [hct θ, hct (z n 3 + t * (θ - z n 3)), sub_self, mul_zero]
        · have := inc_bends hfull hzB (a := a) hp hJ hs hθ t0.le t1 i (by rw [hxe]; exact hx k i)
          rw [hcte, hince] at this
          linarith
      · rw [mul_zero]
    show W.y c z i k + t * (yInv (W.full c) plain z a n θ i k - W.y c z i k) ≤ _
    unfold yInv VInf.y
    split_ifs at e1 e2 ⊢ <;> linarith

omit [Fintype I] [DecidableEq I] in
/-- **At given prices a higher limit harms nobody (PROVED).** Take any returns and incomes. `p` is best among plans with the limit `b`, and `q` among those with the limit `b' ≥ b`. Then `q` is worth at least as much, in the
catching-up sense. -/
theorem room_helps {E : TreeEcon (IHist S) I} {j : I} {l l' : ℝ} (hl : l ≤ l') {p q : IHist S → ℝ} (hp : LimitsB E l j p)
    (hc : ∀ n, 0 < cnsA E 0 j p n) (hq : ∀ p', LimitsB E l' j p' → (∀ n, 0 < cnsA E 0 j p' n) → ∀ ε > 0, ∀ᶠ N in atTop,
      valN E 0 j p' N ≤ valN E 0 j q N + ε) : ∀ ε > 0, ∀ᶠ N in atTop, valN E 0 j p N ≤ valN E 0 j q N + ε :=
  hq p (limitsB_mono hl hp) hc

/-- **An equilibrium for every limit on loans (PROVED).** Households have the same patience and curvature, and each starts with the same part of claims as of labour. Then one vote equilibrium with no last date serves
every limit. Every household holds its part of all claims at every node, so nobody takes a loan. -/
theorem alike_any_limit [DecidableEq S] [Nonempty S] [Nonempty I] [W.Plain] {lbar : ℝ} {k : ℕ} (hb : VoteBase W.toVData lbar)
    (ho : InfOK W lbar k) (hA : InProportion W.toVData) :
    ∃ (c : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ), 0 < c ∧ W.VoteEq c z a ∧ (∀ j n, a j n = W.ℓ j * z n 0) ∧
      (∃ m > 0, ∀ j n, m ≤ a j n) ∧ ∀ b : I → ℝ, (∀ j, 0 ≤ b j) → VoteEqB W b c z a := by
  have hℓ : ∀ j, 0 < W.ℓ j := fun j => (hb.able j).elim id fun h => lt_of_lt_of_eq h (hA.own j)
  obtain ⟨m0, M, c, ch, z, a, h1, h2, hv, h3, -, hfull, hzB⟩ := vote_equilibrium_no_last_date hb ho fun j => Or.inl (hℓ j)
  have ha : ∀ j n, a j n = W.ℓ j * z n 0 := fun j n => by
    obtain ⟨s⟩ := ‹Nonempty S›
    have h4 := alike_share hb ho hA hv (ich n s) j
    have h5 : ain (W.house c) j (a j) (ich n s) = a j n := by
      unfold ain; rw [show (W.house c).tr.par (ich n s) = some n from ipar_ich n s]
    have h6 : kN (W.full c) plain z (ich n s) = z n 0 := by
      unfold kN; rw [show (W.full c).tr.par (ich n s) = some n from ipar_ich n s]; rfl
    rwa [h5, h6] at h4
  obtain ⟨i, -, hi⟩ := exists_min_image univ W.ℓ univ_nonempty
  have hm : 0 < W.ℓ i * m0 := mul_pos (hℓ i) h1
  have hma : ∀ j n, W.ℓ i * m0 ≤ a j n := fun j n => by
    rw [ha]; exact mul_le_mul (hi j (mem_univ _)) (h3 n).1 h1.le (hℓ j).le
  exact ⟨c, z, a, h2, hv, ha, ⟨_, hm, hma⟩, fun b h => slack_same hv hfull hzB h3 hm hma h⟩

end Equilibrium

/-! ## Returns in ordinary equilibria -/

section Returns

open CompleteLoopLongShare

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] {W : VInf Unit I κ J} {lbar c : ℝ} {k : ℕ}

/-- **Returns pass every bound (PROVED).** There are no shocks and financing is open. One household `i` has a best plan on which it holds claims at every date and never eats less than `e > 0`. Then returns,
multiplied up, pass every bound. This is the condition of `no_work_NEGATIVE`. -/
theorem returns_pass_every_bound (hβ : ∀ j, 0 < W.P.β j) (hβ1 : ∀ j, W.P.β j < 1) (hσ : ∀ j, 1 < W.σ j) (ho : InfOK W lbar k)
    (hk : ∀ n, W.kap n = 1) {r : IHist Unit → ℝ} {y : I → IHist Unit → ℝ} {i : I} {p : IHist Unit → ℝ} (h : BestP W c r y i p)
    (ha : ∀ t, 0 < p (at' t)) {ε : ℝ} (hε : 0 < ε) (he : ∀ t, ε ≤ eatP W c r y i p t) (B : ℝ) :
    ∃ t, B < grown r (fun _ => ()) t := by
  set m : ℕ → ℝ := fun t => eatP W c r y i p t ^ (-W.σ i) with hmdef
  have hm : ∀ t, 0 < m t := fun t => Real.rpow_pos_of_pos (hε.trans_le (he t)) _
  have hmε : ∀ t, m t ≤ ε ^ (-W.σ i) := fun t =>
    Real.rpow_le_rpow_of_nonpos hε (he t) (by linarith [hσ i])
  have key : ∀ t, m 0 = W.P.β i ^ t * grown r (fun _ => ()) t * m t := fun t => by
    induction t with
    | zero => simp [grown]
    | succ t ih =>
      have h1 : m t = W.P.β i * r (at' (t + 1)) * m (t + 1) := plan_euler (hβ i) (hσ i) ho hk h (ha t)
      rw [ih, h1]; unfold grown; rw [prod_range_succ, pow_succ]
      show _ = _ * (_ * r (at' (t + 1))) * _
      ring
  have hq : Tendsto (fun t => W.P.β i ^ t) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (hβ i).le (hβ1 i)
  have hE : 0 < ε ^ (-W.σ i) := Real.rpow_pos_of_pos hε _
  set B' := max B 1 with hB'
  have hB0 : 0 < B' := lt_max_of_lt_right one_pos
  obtain ⟨t, ht⟩ := (hq.eventually_lt_const (show 0 < m 0 / (B' * ε ^ (-W.σ i)) from div_pos (hm 0) (mul_pos hB0 hE))).exists
  refine ⟨t, (le_max_left B 1).trans_lt ?_⟩
  by_contra hle
  push Not at hle
  rw [lt_div_iff₀ (mul_pos hB0 hE)] at ht
  have hβt : 0 < W.P.β i ^ t := pow_pos (hβ i) t
  have h2 : m 0 ≤ W.P.β i ^ t * B' * m t := by
    rw [key t]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hβt.le) (hm t).le
  have h3 := mul_le_mul_of_nonneg_left (hmε t) (mul_pos hβt hB0).le
  linarith

/-- **NEGATIVE: no equilibrium with loans for who never works (PROVED).** There are no shocks and financing is open. Household `j` never works and starts with nothing. For every limit on loans there is no
vote equilibrium in which some other household holds claims at every date and never eats less than a fixed amount, with returns not below zero. -/
theorem no_worker_on_loans_NEGATIVE (hβ : ∀ j, 0 < W.P.β j) (hβ1 : ∀ j, W.P.β j < 1) (hσ : ∀ j, 1 < W.σ j) (ho : InfOK W lbar k)
    (hk : ∀ n, W.kap n = 1) {j : I} (hx : W.x0 j = 0) (hl : ∀ n, W.lab j n = 0) (b : I → ℝ) (hb : ∀ i, 0 ≤ b i) :
    ¬ ∃ (z : Plan (IHist Unit)) (a : I → IHist Unit → ℝ), VoteEqB W b c z a ∧ (∀ n, 0 ≤ W.r c z n) ∧
      ∃ i, (∀ t, 0 < a i (at' t)) ∧ ∃ ε > 0, ∀ t, ε ≤ eatP W c (W.r c z) (W.y c z) i (a i) t := by
  rintro ⟨z, a, hv, hr, i, ha, ε, hε, he⟩
  have hB : BestP W c (W.r c z) (W.y c z) i (a i) :=
    { limits := fun n => ⟨by rw [at_eq n]; exact (ha n.1).le, (hv.limits i n).2⟩
      pos := hv.pos i
      best := fun p hp => hv.best i p (limitsB_mono (hb i) (limitsB_zero.2 hp)) }
  refine no_work_NEGATIVE (E := W.house c) (j := j) (y := W.y c z) rfl ?_ (fun n => ?_) hr
    (returns_pass_every_bound hβ hβ1 hσ ho hk hB ha hε he) (b j) ⟨a j, hv.limits j, fun t => hv.pos j _⟩
  · show W.x0 j * W.P.K0 = 0
    rw [hx, zero_mul]
  · show W.lab j n * _ = 0
    rw [hl, zero_mul]

end Returns

/-! ## Witness at yearly numbers -/

section Witness

/-- **Witness (PROVED).** The yearly economy with two households that are alike, the tight levy, and a cut with chance `1/4` after every history, which shuts financing for a date. One vote equilibrium with no last date serves every
limit on loans. Each household holds half of all claims at every node. -/
theorem any_limit_witness : ∃ (c : ℝ) (z : Plan (IHist Bool)) (a : Fin 2 → IHist Bool → ℝ), 0 < c ∧
    (∀ j n, a j n = 1 / 2 * z n 0) ∧ ∀ b : Fin 2 → ℝ, (∀ j, 0 ≤ b j) → VoteEqB (twinRisk 1) b c z a := by
  obtain ⟨hb, ho⟩ := twinRisk_ok one_pos
  obtain ⟨c, z, a, h1, -, h2, -, h3⟩ := alike_any_limit hb ho ((twin_alike _ _ _ _).inProportion hb)
  exact ⟨c, z, a, h1, h2, h3⟩

end Witness

end CompleteLoopBorrowLimit

#print axioms CompleteLoopBorrowLimit.limitsB_zero
#print axioms CompleteLoopBorrowLimit.shift
#print axioms CompleteLoopBorrowLimit.mix_limits
#print axioms CompleteLoopBorrowLimit.eats_at_limit
#print axioms CompleteLoopBorrowLimit.at_limit_NEGATIVE
#print axioms CompleteLoopBorrowLimit.limit_in_years
#print axioms CompleteLoopBorrowLimit.no_work_NEGATIVE
#print axioms CompleteLoopBorrowLimit.at_par_it_can
#print axioms CompleteLoopBorrowLimit.val_mix
#print axioms CompleteLoopBorrowLimit.gain_small
#print axioms CompleteLoopBorrowLimit.inc_bends
#print axioms CompleteLoopBorrowLimit.slack_same
#print axioms CompleteLoopBorrowLimit.room_helps
#print axioms CompleteLoopBorrowLimit.alike_any_limit
#print axioms CompleteLoopBorrowLimit.returns_pass_every_bound
#print axioms CompleteLoopBorrowLimit.no_worker_on_loans_NEGATIVE
#print axioms CompleteLoopBorrowLimit.any_limit_witness
