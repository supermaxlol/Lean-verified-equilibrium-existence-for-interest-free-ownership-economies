/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CorePartPrices
import CompleteLoopOutOfOrder

/-!
# The price of an old claim where nothing new can be built

In the core a claim is worth one unit of the good where financing is open, because a unit of the good can be turned into
a claim there. Where financing is shut no goods can be turned into claims. A household may keep at most what wear leaves
of its own. The core lets nobody buy an old claim from another there. Here they may, and the price is found.

## The budget

A household brings in claims. Each pays its dividend and leaves `1 - δ` of a claim (`eatO`). The household turns `o` of those into
goods, one for one. It buys and sells old claims at `q`. Where financing is shut, `o` can't be negative: goods can't be turned into
claims. That is why `q` can't be below one: whoever holds a claim would turn it into a good. And it is why `q` is
one where people keep less than the limit allows: they turn claims into goods there.

## Results

- `claimPrice`: the price. It is one where the limit does not bind. Where it binds, it is the mean over the next nodes of
  `β (c'/c) ^ (-σ) (r' + (1 - δ) (q' - 1))`. The last term is the gain on what wear leaves of the claim. So a price above one
  tomorrow is part of the price today.
- `claim_fix` (**PROVED**): the rule above. It ends, because at most `k` closures come in a row.
- `price_is_mean` (**PROVED**): the mean equals the price at every node, also where the limit does not bind, and the price is
  never below one. This is what the household's own best plan in the core says.
- `trade_best` (**PROVED**): with no last date, no plan with any trade in old claims at this price does better than the core's plan.
- `same_price`, `market` (**PROVED**): for people alike in proportion the price is the same, whoever computes it. So the market for old
  claims clears with nobody trading, and the core's equilibrium stays as it is.
- `dear_when_short` (**PROVED**): an inequality in one node's output, levy and capital under which the price is above one.
- `shut_witness` (**PROVED**, non-vacuity): yearly numbers, a country that starts with one unit of capital, and an institution out
  of order that its levy rule repairs. At most two closures come in a row. At the first date an old claim costs more than one.

## NEGATIVE

- `one_when_shut_NEGATIVE`: where the price is above one, a price of one does not clear. Every household has a plan that buys
  more and is ahead for good, and nobody sells.

## Limits

- Nobody trades in the end, because **people are alike in proportion**. It is not a theory of a stock market. Trade between
  people who differ would change the core. `CoreClaimsForever.claims_market` has it, in an economy of its own.
- The price never falls below one, because a claim can always be turned into goods. In
  `CoreClaimsForever` capital can't be turned back, and `CoreClaimsPrice.cheap_witness` has a price below one.
- The closures are those of the levy rule. They are data of the tree.
-/

namespace CorePriceWhenShut

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopRationed
  CompleteLoopTree CompleteLoopTreeInf CompleteLoopNodeRange CompleteLoopVoteTreeHouse
  CompleteLoopVoteTree CompleteLoopVoteTreeRange CompleteLoopVoteNode CompleteLoopVoteTreeCut
  CompleteLoopVoteMarket CompleteLoopOneOutcome CrraGeneralSigma
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par dat dat_succ dat_mono dat_add dsum_eq crraE crraE_eq)
open CorePartPrices (eatN worthP)

universe u

variable {S : Type u} [Fintype S] {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-! ## Sums along the tree -/

section Sums

/-- What a plan held at the node before, and nothing at the start. -/
def inn (f : IHist S → ℝ) (n : IHist S) : ℝ :=
  match ipar n with
  | none => 0
  | some m => f m

omit [Fintype S] in
theorem inn_ich (f : IHist S → ℝ) (n : IHist S) (s : S) : inn f (ich n s) = f n := by
  unfold inn; rw [ipar_ich]

/-- **Summing by parts on the tree.** If a unit at a node is worth what `ρ` gives at the next nodes, what a plan `f` brings
in and pays out adds up to what is still held in the end. -/
theorem tele {μ ρ m f : IHist S → ℝ} (h : ∀ n, μ n * m n = ∑ s, μ (ich n s) * ρ (ich n s)) (T : ℕ) :
    dsum (T + 1) (fun n => μ n * (ρ n * inn f n - m n * f n)) = -dat T fun n => μ n * m n * f n := by
  have hstep : ∀ n, ∑ s, μ (ich n s) * (ρ (ich n s) * inn f (ich n s) - m (ich n s) * f (ich n s))
      = μ n * m n * f n - ∑ s, μ (ich n s) * m (ich n s) * f (ich n s) := fun n => by
    rw [h, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun s _ => by rw [inn_ich]; ring
  induction T with
  | zero =>
    rw [dsum_eq, sum_range_one]
    unfold dat
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun v _ => ?_
    have h0 : inn f (⟨0, v⟩ : IHist S) = 0 := by unfold inn ipar; simp
    show μ _ * (ρ _ * inn f ⟨0, v⟩ - m _ * f _) = _
    rw [h0]
    ring
  | succ T ih =>
    rw [dsum_eq, sum_range_succ, ← dsum_eq, ih, dat_succ]
    simp only [hstep]
    rw [dat_succ]
    unfold dat
    rw [sum_sub_distrib]
    ring

/-- A sum to a depth of something that lives at one node. -/
theorem dsum_at {N : ℕ} {n : IHist S} (hn : n.1 < N) (f : IHist S → ℝ) (hf : ∀ k, k ≠ n → f k = 0) :
    dsum N f = f n := by
  classical
  unfold dsum
  rw [sum_eq_single n.1 (fun t _ ht => sum_eq_zero fun v _ => hf _ fun e => ht (congrArg Sigma.fst e))
    (fun h => absurd (mem_range.2 hn) h)]
  exact sum_eq_single n.2 (fun v _ hv => hf _ fun e => hv (by cases n; cases e; rfl)) (fun h => absurd (mem_univ _) h)

end Sums

/-! ## The price of an old claim -/

section Price

variable (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ)

/-- Household `j` carries all that the limit allows: financing is shut and it keeps every claim that wear leaves. -/
def Full (j : I) (n : IHist S) : Prop :=
  W.kap n = 0 ∧ a j n = (1 - W.P.δ) * ain (W.house c) j (a j) n

/-- What a claim gives at a node when old claims cost `q`: its return in the core, where what wear leaves of it counts at one, and
the gain on that part. -/
noncomputable def paysAt (q : IHist S → ℝ) (n : IHist S) : ℝ := W.r c z n + (1 - W.P.δ) * (q n - 1)

/-- The mean over the next nodes of what a claim gives there, weighed by what a unit is worth to `j`. -/
noncomputable def meanOf (j : I) (q : IHist S → ℝ) (n : IHist S) : ℝ :=
  W.P.β j * ∑ s, W.pr (ich n s) / W.pr n * (eatN W c z a j (ich n s) / eatN W c z a j n) ^ (-W.σ j)
    * paysAt W c z q (ich n s)

open Classical in
/-- The price when the closures ahead are followed `i` nodes far. -/
noncomputable def stepP (j : I) : ℕ → IHist S → ℝ
  | 0, _ => 1
  | i + 1, n => if Full W c a j n then meanOf W c z a j (stepP j i) n else 1

/-- **The price of an old claim.** At most `k` closures come in a row, so `k + 1` steps are all. -/
noncomputable def claimPrice (k : ℕ) (j : I) : IHist S → ℝ := stepP W c z a j (k + 1)

/-- **The budget when old claims are traded at `q`.** A household brings in claims, each of which pays its dividend and leaves
`1 - δ` of a claim. It turns `o` of those into goods, one for one (where financing is open `o` may be negative: goods
into claims). It carries out `b`, and buys at `q` what `b` has over the claims it still has. -/
noncomputable def eatO (q : IHist S → ℝ) (j : I) (b o : IHist S → ℝ) (n : IHist S) : ℝ :=
  (W.r c z n - (1 - W.P.δ)) * ain (W.house c) j b n + W.y c z j n + o n
    - q n * (b n - ((1 - W.P.δ) * ain (W.house c) j b n - o n))

variable {W c z a}

omit [Fintype S] in
theorem ain_diff (j : I) (b b' : IHist S → ℝ) (n : IHist S) :
    ain (W.house c) j b n - ain (W.house c) j b' n = inn (fun m => b m - b' m) n := by
  unfold inn
  rcases h0 : ipar n with _ | m
  · rw [CoreReads.ain_root h0, CoreReads.ain_root h0, sub_self]
  · rw [CoreReads.ain_next h0, CoreReads.ain_next h0]

omit [Fintype S] in
/-- In the core nobody trades: a household turns into goods what it does not carry on, and eats what it eats there. -/
theorem own_eats (q : IHist S → ℝ) (j : I) (n : IHist S) :
    eatO W c z q j (a j) (fun n => (1 - W.P.δ) * ain (W.house c) j (a j) n - a j n) n = eatN W c z a j n := by
  unfold eatO eatN cN; ring

omit [Fintype S] in
theorem Full.shut {j : I} {n : IHist S} (h : Full W c a j n) :
    row (itree S) W.kap n = rowBefore (itree S) W.kap n + 1 := by
  rw [row_eq, ite_eq_right (by rw [h.1]; exact zero_ne_one)]

theorem step_not {j : I} {n : IHist S} (h : ¬ Full W c a j n) (i : ℕ) : stepP W c z a j i n = 1 := by
  cases i with
  | zero => rfl
  | succ i => simp only [stepP]; exact ite_eq_right h

theorem step_full {j : I} {n : IHist S} (h : Full W c a j n) (i : ℕ) :
    stepP W c z a j (i + 1) n = meanOf W c z a j (stepP W c z a j i) n := by
  simp only [stepP]; exact ite_eq_left h

variable {lbar : ℝ} {k : ℕ}

theorem step_stable (ho : InfOK W lbar k) (j : I) : ∀ (i : ℕ) (n : IHist S),
    (Full W c a j n → k + 1 ≤ row (itree S) W.kap n + i) → stepP W c z a j i n = stepP W c z a j (i + 1) n := by
  intro i
  induction i with
  | zero =>
    intro n h
    by_cases hF : Full W c a j n
    · have := h hF; have := ho.rows n; omega
    · rw [step_not hF, step_not hF]
  | succ i ih =>
    intro n h
    by_cases hF : Full W c a j n
    · rw [step_full hF, step_full hF]
      unfold meanOf paysAt
      congr 1
      refine sum_congr rfl fun s _ => ?_
      rw [ih (ich n s) fun hs => ?_]
      have h1 := h hF
      have h2 := hs.shut
      have h3 : rowBefore (itree S) W.kap (ich n s) = row (itree S) W.kap n := by
        unfold rowBefore; rw [show (itree S).par (ich n s) = some n from ipar_ich n s]
      omega
    · rw [step_not hF, step_not hF]

/-- **The price in one line (PROVED)**: one where a household carries less than the limit allows, and otherwise the mean of
what a claim gives at the next nodes, the next price included. -/
theorem claim_fix (ho : InfOK W lbar k) (j : I) (n : IHist S) :
    (Full W c a j n → claimPrice W c z a k j n = meanOf W c z a j (claimPrice W c z a k j) n) ∧
      (¬ Full W c a j n → claimPrice W c z a k j n = 1) := by
  refine ⟨fun hF => ?_, fun hF => step_not hF _⟩
  unfold claimPrice
  rw [step_full hF]
  unfold meanOf paysAt
  congr 1
  refine sum_congr rfl fun s _ => ?_
  rw [step_stable ho j k (ich n s) fun hs => ?_]
  have := hs.shut
  omega

/-- What a unit is worth at a node, seen from the start. -/
noncomputable def wt (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ) (j : I) (n : IHist S) : ℝ :=
  W.P.β j ^ n.1 * W.pr n * eatN W c z a j n ^ (-W.σ j)

theorem wt_pos (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (h : W.VoteEq c z a) (j : I) (n : IHist S) :
    0 < wt W c z a j n :=
  mul_pos (mul_pos (pow_pos (b.reg.β_pos j) _) (ho.pr_pos n)) (Real.rpow_pos_of_pos (h.pos j n) _)

theorem wt_mean (ho : InfOK W lbar k) (h : W.VoteEq c z a) (j : I) (q : IHist S → ℝ) (n : IHist S) :
    wt W c z a j n * meanOf W c z a j q n = ∑ s, wt W c z a j (ich n s) * paysAt W c z q (ich n s) := by
  have hp := ho.pr_pos n
  have hc : ∀ m, 0 < eatN W c z a j m := h.pos j
  unfold meanOf wt
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [Real.div_rpow (hc _).le (hc _).le]
  have := (Real.rpow_pos_of_pos (hc n) (-W.σ j)).ne'
  have e : (ich n s).1 = n.1 + 1 := rfl
  rw [e, pow_succ]
  field_simp

/-! ## One more unit, kept while the limit binds -/

open Classical in
/-- One more claim at `n0`, and after it, as long as the limit binds, what wear leaves of it. -/
noncomputable def pushF (W : VInf S I κ J) (c : ℝ) (a : I → IHist S → ℝ) (j : I) (n0 : IHist S) :
    (t : ℕ) → (Fin t → S) → ℝ
  | 0, v => if (⟨0, v⟩ : IHist S) = n0 then 1 else 0
  | t + 1, v => if (⟨t + 1, v⟩ : IHist S) = n0 then 1 else if Full W c a j ⟨t + 1, v⟩ then
      (1 - W.P.δ) * pushF W c a j n0 t (fun i => v (Fin.castLE (Nat.le_succ t) i)) else 0

noncomputable def push (W : VInf S I κ J) (c : ℝ) (a : I → IHist S → ℝ) (j : I) (n0 n : IHist S) : ℝ :=
  pushF W c a j n0 n.1 n.2

omit [Fintype S] in
theorem push_self (j : I) (n0 : IHist S) : push W c a j n0 n0 = 1 := by
  obtain ⟨t, v⟩ := n0
  cases t <;> simp [push, pushF]

omit [Fintype S] in
theorem push_not {j : I} {n0 n : IHist S} (hn : n ≠ n0) (hF : ¬ Full W c a j n) : push W c a j n0 n = 0 := by
  obtain ⟨t, v⟩ := n
  cases t with
  | zero => simp only [push, pushF]; exact ite_eq_right hn
  | succ t => simp only [push, pushF]; rw [ite_eq_right hn, ite_eq_right hF]

omit [Fintype S] in
theorem push_full {j : I} {n0 n : IHist S} (hn : n ≠ n0) (hF : Full W c a j n) :
    push W c a j n0 n = (1 - W.P.δ) * inn (push W c a j n0) n := by
  obtain ⟨t, v⟩ := n
  cases t with
  | zero =>
    have h0 : ipar (⟨0, v⟩ : IHist S) = none := by unfold ipar; simp
    unfold inn; rw [h0]
    simp only [push, pushF]; rw [ite_eq_right hn, mul_zero]
  | succ t =>
    have h0 : ipar (⟨t + 1, v⟩ : IHist S) = some ⟨t, fun i => v (Fin.castLE (Nat.le_succ t) i)⟩ := by
      unfold ipar; simp only [Nat.succ_ne_zero, ite_false]; rfl
    unfold inn; rw [h0]
    simp only [push, pushF]; rw [ite_eq_right hn, ite_eq_left hF]

omit [Fintype S] in
theorem push_where {j : I} {n0 : IHist S} : ∀ (t : ℕ) (n : IHist S), n.1 = t → push W c a j n0 n ≠ 0 →
    n0.1 ≤ n.1 ∧ n.1 ≤ n0.1 + row (itree S) W.kap n := by
  intro t
  induction t with
  | zero =>
    intro n hn h
    by_cases e : n = n0
    · subst e; exact ⟨le_rfl, by omega⟩
    · by_cases hF : Full W c a j n
      · rw [push_full e hF] at h
        have h0 : ipar n = none := by unfold ipar; exact ite_eq_left hn
        unfold inn at h; rw [h0, mul_zero] at h; exact absurd rfl h
      · exact absurd (push_not e hF) h
  | succ t ih =>
    intro n hn h
    by_cases e : n = n0
    · subst e; exact ⟨le_rfl, by omega⟩
    · by_cases hF : Full W c a j n
      · rw [push_full e hF] at h
        unfold inn at h
        rcases hp : ipar n with _ | m
        · rw [hp, mul_zero] at h; exact absurd rfl h
        · rw [hp] at h
          have hm : n.1 = m.1 + 1 := (itree S).rank_par n m hp
          obtain ⟨i1, i2⟩ := ih m (by omega) (right_ne_zero_of_mul h)
          have h2 := hF.shut
          have h3 : rowBefore (itree S) W.kap n = row (itree S) W.kap m := by
            unfold rowBefore; rw [show (itree S).par n = some m from hp]
          exact ⟨by omega, by omega⟩
      · exact absurd (push_not e hF) h

/-- What the plan with the push adds to consumption, for each unit pushed. -/
noncomputable def adds (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ) (j : I) (n0 n : IHist S) :
    ℝ := W.r c z n * inn (push W c a j n0) n - push W c a j n0 n

omit [Fintype S] in
theorem inn_self (j : I) (n0 : IHist S) : inn (push W c a j n0) n0 = 0 := by
  unfold inn
  rcases hp : ipar n0 with _ | m
  · rfl
  · by_contra h
    have h1 := (push_where _ m rfl h).1
    have : n0.1 = m.1 + 1 := (itree S).rank_par n0 m hp
    omega

theorem push_far (ho : InfOK W lbar k) {j : I} {n0 n : IHist S} (hn : n0.1 + k + 1 < n.1) :
    push W c a j n0 n = 0 ∧ inn (push W c a j n0) n = 0 := by
  constructor
  · by_contra h
    have := (push_where _ n rfl h).2; have := ho.rows n; omega
  · unfold inn
    rcases hp : ipar n with _ | m
    · rfl
    · by_contra h
      have h1 := (push_where _ m rfl h).2
      have h2 := ho.rows m
      have : n.1 = m.1 + 1 := (itree S).rank_par n m hp
      omega

/-- **What one more unit is worth (PROVED).** Summed over the tree it is the mean of what a claim gives at the next nodes, less the
unit it costs. -/
theorem push_worth (ho : InfOK W lbar k) (h : W.VoteEq c z a) (j : I) (n0 : IHist S) :
    dsum (n0.1 + k + 2 + 1) (fun n => wt W c z a j n * adds W c z a j n0 n)
      = wt W c z a j n0 * (meanOf W c z a j (claimPrice W c z a k j) n0 - 1) := by
  classical
  set q := claimPrice W c z a k j with hq
  set m := meanOf W c z a j q with hm
  set d := push W c a j n0 with hd
  have e : ∀ n, wt W c z a j n * adds W c z a j n0 n
      = wt W c z a j n * (paysAt W c z q n * inn d n - m n * d n)
        + if n = n0 then wt W c z a j n0 * (m n0 - 1) else 0 := fun n => by
    unfold adds paysAt
    rw [← hd]
    by_cases hn : n = n0
    · subst hn
      rw [ite_eq_left rfl, hd, inn_self, push_self]; ring
    · rw [ite_eq_right hn]
      by_cases hF : Full W c a j n
      · have h1 : q n = m n := (claim_fix ho j n).1 hF
        rw [← h1, show d n = (1 - W.P.δ) * inn d n from push_full hn hF]; ring
      · have h1 : q n = 1 := (claim_fix ho j n).2 hF
        rw [h1, show d n = 0 from push_not hn hF]; ring
  have h1 := tele (f := d) (wt_mean ho h j q) (n0.1 + k + 2)
  have h2 : dat (n0.1 + k + 2) (fun n => wt W c z a j n * m n * d n) = 0 :=
    sum_eq_zero fun v _ => by
      have : d ⟨n0.1 + k + 2, v⟩ = 0 := (push_far ho (by show _ < n0.1 + k + 2; omega)).1
      show _ * _ * d ⟨n0.1 + k + 2, v⟩ = 0
      rw [this, mul_zero]
  rw [h2, neg_zero] at h1
  rw [show (fun n => wt W c z a j n * adds W c z a j n0 n) = _ from funext e]
  have h3 := dsum_at (N := n0.1 + k + 2 + 1) (n := n0) (by omega)
    (fun n => if n = n0 then wt W c z a j n0 * (m n0 - 1) else 0) (fun k' hk' => ite_eq_right hk')
  rw [ite_eq_left rfl] at h3
  refine Eq.trans ?_ h3
  unfold dsum at h1 ⊢
  simp only [sum_add_distrib]
  exact add_eq_right.2 h1

/-- The value to a depth when `ε` units are pushed. -/
noncomputable def valE (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ) (j : I) (n0 : IHist S)
    (N : ℕ) (ε : ℝ) : ℝ :=
  worthP W j (fun n => eatN W c z a j n + ε * adds W c z a j n0 n) N

theorem valE_deriv (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (h : W.VoteEq c z a) (j : I) (n0 : IHist S) :
    HasDerivAt (valE W c z a j n0 (n0.1 + k + 2 + 1))
      (wt W c z a j n0 * (meanOf W c z a j (claimPrice W c z a k j) n0 - 1)) 0 := by
  rw [← push_worth ho h j n0]
  unfold valE worthP dsum
  refine HasDerivAt.fun_sum fun t _ => HasDerivAt.fun_sum fun v _ => ?_
  have hne : W.σ j ≠ 1 := (b.σ_gt_one j).ne'
  set n : IHist S := ⟨t, v⟩
  have e2 : HasDerivAt (fun x : ℝ => eatN W c z a j n + x * adds W c z a j n0 n) (adds W c z a j n0 n) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (adds W c z a j n0 n)).const_add (eatN W c z a j n)
  have f2 := CompleteLoopTreeRange.crra_deriv hne (x := eatN W c z a j n + 0 * adds W c z a j n0 n)
    (by rw [zero_mul, add_zero]; exact h.pos j n)
  have f5 := (f2.comp (0 : ℝ) e2).const_mul (W.P.β j ^ t * W.pr n)
  rw [zero_mul, add_zero] at f5
  refine f5.congr_deriv ?_
  show _ = W.P.β j ^ t * W.pr n * _ * _
  ring

/-- Near zero the pushed plan always leaves something to eat. -/
theorem push_eats (ho : InfOK W lbar k) (h : W.VoteEq c z a) (j : I) (n0 : IHist S) :
    ∀ᶠ ε : ℝ in 𝓝 0, ∀ n, 0 < eatN W c z a j n + ε * adds W c z a j n0 n := by
  have h1 : ∀ᶠ ε : ℝ in 𝓝 0, ∀ t ∈ range (n0.1 + k + 2), ∀ v : Fin t → S,
      0 < eatN W c z a j ⟨t, v⟩ + ε * adds W c z a j n0 ⟨t, v⟩ := by
    rw [Filter.eventually_all_finset]
    refine fun t _ => eventually_all.2 fun v => ?_
    have e : Continuous fun ε : ℝ => eatN W c z a j ⟨t, v⟩ + ε * adds W c z a j n0 ⟨t, v⟩ := by fun_prop
    exact (e.tendsto 0).eventually_const_lt (by rw [zero_mul, add_zero]; exact h.pos j ⟨t, v⟩)
  filter_upwards [h1] with ε h2 n
  by_cases hn : n.1 < n0.1 + k + 2
  · exact h2 n.1 (mem_range.2 hn) n.2
  · obtain ⟨i1, i2⟩ := push_far (W := W) (c := c) (a := a) (j := j) ho (show n0.1 + k + 1 < n.1 by omega)
    unfold adds
    rw [i1, i2, mul_zero, sub_zero, mul_zero, add_zero]
    exact h.pos j n

/-- A pushed plan that keeps the limits gains nothing. -/
theorem push_no_gain (ho : InfOK W lbar k) (h : W.VoteEq c z a) (j : I) (n0 : IHist S) {ε : ℝ}
    (hl : Limits (W.house c) j fun n => a j n + ε * push W c a j n0 n)
    (hp : ∀ n, 0 < eatN W c z a j n + ε * adds W c z a j n0 n) :
    valE W c z a j n0 (n0.1 + k + 2 + 1) ε ≤ valE W c z a j n0 (n0.1 + k + 2 + 1) 0 := by
  set N := n0.1 + k + 2 + 1 with hN
  set b : IHist S → ℝ := fun n => a j n + ε * push W c a j n0 n with hb
  have hcb : ∀ n, cN (W.house c) (W.r c z) (W.y c z) j b n = eatN W c z a j n + ε * adds W c z a j n0 n := fun n => by
    have h1 : ain (W.house c) j b n = ain (W.house c) j (a j) n + ε * inn (push W c a j n0) n := by
      have := ain_diff (W := W) (c := c) j b (a j) n
      have e : inn (fun m => b m - a j m) n = ε * inn (push W c a j n0) n := by
        unfold inn; rcases ipar n with _ | m
        · simp
        · simp only [hb]; ring
      linarith
    unfold eatN adds cN
    rw [h1, hb]; ring
  have hval : ∀ (q : IHist S → ℝ) (N' : ℕ), (∀ m, 0 < cN (W.house c) (W.r c z) (W.y c z) j q m) →
      valN (W.at c z (W.y c z)) 0 j q N' = worthP W j (cN (W.house c) (W.r c z) (W.y c z) j q) N' :=
    fun q N' hq => dsum_congr fun m _ => by
      show W.P.β j ^ m.1 * W.pr m * crraE (W.σ j) (cN (W.house c) (W.r c z) (W.y c z) j q m) = _
      rw [crraE_eq (hq m)]
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨N', hN', hNN⟩ := ((h.best j b hl (fun n => by rw [hcb]; exact hp n) η hη).and
    (eventually_ge_atTop N)).exists
  rw [hval b N' (fun n => by rw [hcb]; exact hp n), hval (a j) N' (h.pos j),
    show cN (W.house c) (W.r c z) (W.y c z) j b = _ from funext hcb] at hN'
  have hfar : ∀ n : IHist S, N ≤ n.1 → adds W c z a j n0 n = 0 := fun n hn => by
    obtain ⟨i1, i2⟩ := push_far (W := W) (c := c) (a := a) (j := j) ho (show n0.1 + k + 1 < n.1 by omega)
    unfold adds; rw [i1, i2]; ring
  unfold worthP at hN'
  rw [dsum_split hNN, dsum_split hNN] at hN'
  have htail : dIco N N' (fun n => W.P.β j ^ n.1 * W.pr n * crraUtility (W.σ j)
      (eatN W c z a j n + ε * adds W c z a j n0 n))
      = dIco N N' fun n => W.P.β j ^ n.1 * W.pr n * crraUtility (W.σ j) (cN (W.house c) (W.r c z) (W.y c z) j (a j) n) := by
    unfold dIco
    refine sum_congr rfl fun t ht => sum_congr rfl fun v _ => ?_
    show _ * crraUtility _ (_ + ε * adds W c z a j n0 ⟨t, v⟩) = _
    rw [hfar ⟨t, v⟩ (Finset.mem_Ico.1 ht).1, mul_zero, add_zero]
    rfl
  rw [htail] at hN'
  unfold valE worthP
  simp only [zero_mul, add_zero]
  have e : (fun n => W.P.β j ^ n.1 * W.pr n * crraUtility (W.σ j) (eatN W c z a j n))
    = fun n => W.P.β j ^ n.1 * W.pr n * crraUtility (W.σ j) (cN (W.house c) (W.r c z) (W.y c z) j (a j) n) := rfl
  rw [e]
  linarith

/-- Near zero the pushed plan keeps the limits, downwards always and upwards where the limit does not bind. -/
theorem push_limits (ho : InfOK W lbar k) (h : W.VoteEq c z a) {j : I} (ha : ∀ n, 0 < a j n) (n0 : IHist S) :
    ∀ᶠ ε : ℝ in 𝓝 0, (Full W c a j n0 → ε ≤ 0) → Limits (W.house c) j fun n => a j n + ε * push W c a j n0 n := by
  have hain : ∀ (ε : ℝ) n, ain (W.house c) j (fun n => a j n + ε * push W c a j n0 n) n
      = ain (W.house c) j (a j) n + ε * inn (push W c a j n0) n := fun ε n => by
    have := ain_diff (W := W) (c := c) j (fun n => a j n + ε * push W c a j n0 n) (a j) n
    have e : inn (fun m => a j m + ε * push W c a j n0 m - a j m) n = ε * inn (push W c a j n0) n := by
      unfold inn; rcases ipar n with _ | m
      · simp
      · ring
    linarith
  have key : ∀ n, ∀ᶠ ε : ℝ in 𝓝 0, (Full W c a j n0 → ε ≤ 0) → 0 ≤ a j n + ε * push W c a j n0 n ∧
      (W.kap n = 0 → a j n + ε * push W c a j n0 n
        ≤ (1 - W.P.δ) * (ain (W.house c) j (a j) n + ε * inn (push W c a j n0) n)) := fun n => by
    have e1 : Continuous fun ε : ℝ => a j n + ε * push W c a j n0 n := by fun_prop
    have e2 : Continuous fun ε : ℝ => (1 - W.P.δ) * (ain (W.house c) j (a j) n + ε * inn (push W c a j n0) n) := by
      fun_prop
    have h1 := (e1.tendsto 0).eventually_const_lt (show (0 : ℝ) < a j n + 0 * push W c a j n0 n by rw [zero_mul, add_zero]; exact ha n)
    by_cases hF : Full W c a j n
    · filter_upwards [h1] with ε h2 h3
      refine ⟨h2.le, fun _ => ?_⟩
      by_cases hn : n = n0
      · subst hn
        rw [inn_self, push_self, mul_zero, add_zero, mul_one, ← hF.2]
        linarith [h3 hF]
      · rw [push_full hn hF, hF.2]
        refine le_of_eq ?_
        have := hF.2
        ring
    · by_cases hk : W.kap n = 0
      · have h4 : a j n < (1 - W.P.δ) * ain (W.house c) j (a j) n :=
          lt_of_le_of_ne ((h.limits j n).2 hk) fun e => hF ⟨hk, e⟩
        have h5 := (e1.tendsto 0).eventually_lt (e2.tendsto 0) (by simpa using h4)
        filter_upwards [h1, h5] with ε h2 h6 _
        exact ⟨h2.le, fun _ => h6.le⟩
      · filter_upwards [h1] with ε h2 _
        exact ⟨h2.le, fun h0 => absurd h0 hk⟩
  have h1 : ∀ᶠ ε : ℝ in 𝓝 0, ∀ t ∈ range (n0.1 + k + 2), ∀ v : Fin t → S, (Full W c a j n0 → ε ≤ 0) →
      0 ≤ a j ⟨t, v⟩ + ε * push W c a j n0 ⟨t, v⟩ ∧ (W.kap ⟨t, v⟩ = 0 → a j ⟨t, v⟩ + ε * push W c a j n0 ⟨t, v⟩
        ≤ (1 - W.P.δ) * (ain (W.house c) j (a j) ⟨t, v⟩ + ε * inn (push W c a j n0) ⟨t, v⟩)) := by
    rw [Filter.eventually_all_finset]
    exact fun t _ => eventually_all.2 fun v => key ⟨t, v⟩
  filter_upwards [h1] with ε h2 h3 n
  rw [hain]
  by_cases hn : n.1 < n0.1 + k + 2
  · exact h2 n.1 (mem_range.2 hn) n.2 h3
  · obtain ⟨i1, i2⟩ := push_far (W := W) (c := c) (a := a) (j := j) ho (show n0.1 + k + 1 < n.1 by omega)
    dsimp only
    rw [i1, i2, mul_zero, add_zero, add_zero]
    exact h.limits j n

/-- **The price is what a claim gives, and never below one (PROVED).** At every node the price is the mean of what a claim gives at
the next nodes, the next price included. It is at least one. It is one where financing is open, and where
the household carries less than the limit allows. -/
theorem price_is_mean (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (h : W.VoteEq c z a) {j : I}
    (ha : ∀ n, 0 < a j n) (n : IHist S) :
    claimPrice W c z a k j n = meanOf W c z a j (claimPrice W c z a k j) n ∧ 1 ≤ claimPrice W c z a k j n := by
  have hw := wt_pos b ho h j n
  have hd := valE_deriv b ho h j n
  by_cases hF : Full W c a j n
  · have h1 := (claim_fix (z := z) ho j n).1 hF
    refine ⟨h1, ?_⟩
    rw [h1]
    have hev : ∀ᶠ ε : ℝ in 𝓝[<] 0, 0 ≤ slope (valE W c z a j n (n.1 + k + 2 + 1)) 0 ε := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (push_eats ho h j n),
        nhdsWithin_le_nhds (push_limits ho h ha n)] with ε h2 h3 h4
      have h2 : ε < 0 := h2
      have h5 := push_no_gain ho h j n (h4 fun _ => h2.le) h3
      rw [slope_def_field]
      exact div_nonneg_of_nonpos (by linarith) (by linarith)
    have h6 := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Set.Iio 0) fun x hx => (Set.mem_Iio.1 hx).ne)
    have h7 := ge_of_tendsto h6 hev
    have := nonneg_of_mul_nonneg_right h7 hw
    linarith
  · have h1 := (claim_fix (z := z) ho j n).2 hF
    refine ⟨?_, h1.ge⟩
    have hmax : IsLocalMax (valE W c z a j n (n.1 + k + 2 + 1)) 0 := by
      filter_upwards [push_eats ho h j n, push_limits ho h ha n] with ε h3 h4
      exact push_no_gain ho h j n (h4 fun h' => absurd h' hF) h3
    have h2 := hmax.hasDerivAt_eq_zero hd
    have := (mul_eq_zero.1 h2).resolve_left hw.ne'
    rw [h1]; linarith

/-! ## Nobody does better by trading at the price -/

theorem step_nonneg (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (h : W.VoteEq c z a)
    (hr : ∀ n, 1 - W.P.δ ≤ W.r c z n) (j : I) : ∀ (i : ℕ) (n : IHist S), 0 ≤ stepP W c z a j i n := by
  intro i
  induction i with
  | zero => exact fun _ => zero_le_one
  | succ i ih =>
    intro n
    by_cases hF : Full W c a j n
    · rw [step_full hF]
      refine mul_nonneg (b.reg.β_pos j).le (sum_nonneg fun s _ => mul_nonneg (mul_nonneg
        (div_pos (ho.pr_pos _) (ho.pr_pos _)).le (Real.rpow_nonneg (div_pos (h.pos j _) (h.pos j _)).le _)) ?_)
      unfold paysAt
      have := mul_nonneg (by linarith [b.δ_lt_one] : (0 : ℝ) ≤ 1 - W.P.δ) (ih (ich n s))
      linarith [hr (ich n s)]
    · rw [step_not hF]; exact zero_le_one

/-- What is held in the end, at the price, weighs nothing in the limit. -/
theorem held_fades (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (h : W.VoteEq c z a)
    (hr : ∀ n, 1 - W.P.δ ≤ W.r c z n) {j : I} (hy : ∀ n, 0 ≤ W.y c z j n) {fl X : ℝ} (hfl : 0 < fl)
    (he : ∀ n, fl ≤ eatN W c z a j n) (hX : ∀ n, a j n ≤ X) (i : ℕ) :
    Tendsto (fun T => dat T fun n => wt W c z a j n * stepP W c z a j i n * a j n) atTop (𝓝 0) := by
  have hβ := b.reg.β_pos j
  have hσ := b.σ_gt_one j
  have ha0 : ∀ n, 0 ≤ a j n := fun n => (h.limits j n).1
  have hw := fun n => (wt_pos b ho h j n).le
  have hs := step_nonneg b ho h hr j
  have hprsum : ∀ T, dat T W.pr = 1 := fun T => by
    induction T with
    | zero =>
      unfold dat
      rw [sum_congr rfl fun v _ => ho.pr_root v]; simp
    | succ T ih => rw [dat_succ]; simpa only [ho.pr_sum] using ih
  -- something bounded, weighed at one date, fades
  have hfade : ∀ (f : IHist S → ℝ) (B : ℝ), (∀ n, 0 ≤ f n) →
      (∀ n, eatN W c z a j n ^ (-W.σ j) * f n ≤ B) →
      Tendsto (fun T => dat T fun n => wt W c z a j n * f n) atTop (𝓝 0) := fun f B hf hB => by
    have h1 : ∀ T, dat T (fun n => wt W c z a j n * f n) ≤ W.P.β j ^ T * B := fun T => by
      have h2 := dat_mono (t := T) (f := fun n => wt W c z a j n * f n) (g := fun n => W.P.β j ^ T * B * W.pr n)
        fun n hn => by
          have := mul_le_mul_of_nonneg_left (hB n) (mul_pos (pow_pos hβ T) (ho.pr_pos n)).le
          unfold wt; rw [hn]; linarith
      refine h2.trans (le_of_eq ?_)
      unfold dat; rw [← mul_sum]
      have := hprsum T
      unfold dat at this
      rw [this, mul_one]
    have hlim : Tendsto (fun T => W.P.β j ^ T * B) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one hβ.le (b.β_lt_one j)).mul_const B
      rwa [zero_mul] at this
    exact squeeze_zero (fun T => sum_nonneg fun v _ => mul_nonneg (hw _) (hf _)) h1 hlim
  have hA := hfade (a j) (fl ^ (-W.σ j) * X) ha0 fun n =>
    mul_le_mul (Real.rpow_le_rpow_of_nonpos hfl (he n) (by linarith)) (hX n) (ha0 n) (Real.rpow_nonneg hfl.le _)
  have hE := hfade (eatN W c z a j) (fl ^ (1 - W.σ j)) (fun n => (h.pos j n).le) fun n => by
    have h1 : eatN W c z a j n ^ (-W.σ j) * eatN W c z a j n = eatN W c z a j n ^ (1 - W.σ j) := by
      have h0 : eatN W c z a j n ≠ 0 := (h.pos j n).ne'
      rw [← Real.rpow_add_one h0]; congr 1; ring
    rw [h1]; exact Real.rpow_le_rpow_of_nonpos hfl (he n) (by linarith)
  induction i with
  | zero => simpa only [stepP, mul_one] using hA
  | succ i ih =>
    have key : ∀ T, dat T (fun n => wt W c z a j n * stepP W c z a j (i + 1) n * a j n)
        ≤ dat T (fun n => wt W c z a j n * a j n) + (dat (T + 1) (fun n => wt W c z a j n * eatN W c z a j n)
          + dat (T + 1) fun n => wt W c z a j n * stepP W c z a j i n * a j n) := fun T => by
      rw [← dat_add, dat_succ, ← dat_add]
      refine dat_mono fun n _ => ?_
      have hR : 0 ≤ ∑ s, (wt W c z a j (ich n s) * eatN W c z a j (ich n s)
          + wt W c z a j (ich n s) * stepP W c z a j i (ich n s) * a j (ich n s)) :=
        sum_nonneg fun s _ => add_nonneg (mul_nonneg (hw _) (h.pos j _).le)
          (mul_nonneg (mul_nonneg (hw _) (hs i _)) (ha0 _))
      by_cases hF : Full W c a j n
      · refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (hw n) (ha0 n)))
        rw [step_full hF, wt_mean ho h, sum_mul]
        refine sum_le_sum fun s _ => ?_
        have h1 : paysAt W c z (stepP W c z a j i) (ich n s) * a j n
            = eatN W c z a j (ich n s) - W.y c z j (ich n s) + stepP W c z a j i (ich n s) * a j (ich n s) := by
          have e1 : eatN W c z a j (ich n s) = W.r c z (ich n s) * a j n + W.y c z j (ich n s) - a j (ich n s) := by
            show W.r c z _ * ain (W.house c) j (a j) _ + _ - _ = _
            rw [CoreReads.ain_next (ipar_ich n s)]
          rw [e1]
          unfold paysAt
          by_cases hs' : Full W c a j (ich n s)
          · have h2 := hs'.2
            rw [CoreReads.ain_next (ipar_ich n s)] at h2
            rw [h2]; ring
          · rw [step_not hs']; ring
        rw [mul_assoc, h1, mul_assoc, ← mul_add]
        exact mul_le_mul_of_nonneg_left (by linarith [hy (ich n s)]) (hw _)
      · rw [step_not hF, mul_one]
        linarith
    have hlim := hA.add ((hE.comp (tendsto_add_atTop_nat 1)).add (ih.comp (tendsto_add_atTop_nat 1)))
    rw [add_zero, add_zero] at hlim
    exact squeeze_zero (fun T => sum_nonneg fun v _ => mul_nonneg (mul_nonneg (hw _) (hs _ _)) (ha0 _)) key hlim

/-- **Nobody does better by trading old claims (PROVED).** Take any plan `b`, none below zero, with any trade in old claims at the
price. `o` is what it turns into goods, and where financing is shut `o` is not negative: goods can't be turned into
claims there. If it always leaves something to eat, the plan of the core catches up with it. -/
theorem trade_best (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (h : W.VoteEq c z a)
    (hr : ∀ n, 1 - W.P.δ ≤ W.r c z n) {j : I} (ha : ∀ n, 0 < a j n) (hy : ∀ n, 0 ≤ W.y c z j n) {fl X : ℝ}
    (hfl : 0 < fl) (he : ∀ n, fl ≤ eatN W c z a j n) (hX : ∀ n, a j n ≤ X) {p o : IHist S → ℝ}
    (hp : ∀ n, 0 ≤ p n) (hshut : ∀ n, W.kap n = 0 → 0 ≤ o n)
    (hpos : ∀ n, 0 < eatO W c z (claimPrice W c z a k j) j p o n) :
    ∀ ε > 0, ∀ᶠ T in atTop, worthP W j (eatO W c z (claimPrice W c z a k j) j p o) T
      ≤ worthP W j (eatN W c z a j) T + ε := by
  set q := claimPrice W c z a k j with hq
  have hw := wt_pos b ho h j
  have hσ := b.σ_gt_one j
  have hfix := fun n => price_is_mean b ho h ha n
  -- what the other plan eats more
  have hd : ∀ n, eatO W c z q j p o n - eatN W c z a j n
      ≤ paysAt W c z q n * inn (fun m => p m - a j m) n - q n * (p n - a j n) := fun n => by
    have h1 := ain_diff (W := W) (c := c) j p (a j) n
    have e : eatO W c z q j p o n - eatN W c z a j n = paysAt W c z q n * inn (fun m => p m - a j m) n
        - q n * (p n - a j n) - (q n - 1) * o n
        - (q n - 1) * (a j n - (1 - W.P.δ) * ain (W.house c) j (a j) n) := by
      rw [← h1]
      unfold eatO paysAt eatN cN
      ring
    rw [e]
    by_cases hF : Full W c a j n
    · have h2 := mul_nonneg (sub_nonneg.2 (hfix n).2) (hshut n hF.1)
      rw [show a j n - (1 - W.P.δ) * ain (W.house c) j (a j) n = 0 by rw [← hF.2, sub_self], mul_zero]
      linarith
    · rw [show q n = 1 from (claim_fix ho j n).2 hF]
      linarith
  have htele := tele (μ := wt W c z a j) (ρ := paysAt W c z q) (m := q) (f := fun m => p m - a j m)
    fun n => by rw [show q n = meanOf W c z a j q n from (hfix n).1]; exact wt_mean ho h j q n
  intro ε hε
  have hlim := held_fades b ho h hr hy hfl he hX (k + 1)
  obtain ⟨T0, hT0⟩ := eventually_atTop.1 (hlim.eventually_lt_const hε)
  refine eventually_atTop.2 ⟨T0 + 1, fun T hT => ?_⟩
  obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
  have h1 : worthP W j (eatO W c z q j p o) (T' + 1) ≤ worthP W j (eatN W c z a j) (T' + 1)
      + dsum (T' + 1) fun n => wt W c z a j n
        * (paysAt W c z q n * inn (fun m => p m - a j m) n - q n * (p n - a j n)) := by
    unfold worthP dsum
    rw [← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    set n : IHist S := ⟨t, v⟩
    have h2 := (crra_supergradient_general (one_pos.trans hσ) hσ.ne' (h.pos j n)).2 _ (hpos n)
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_pos (pow_pos (b.reg.β_pos j) t) (ho.pr_pos n)).le
    have h4 := mul_le_mul_of_nonneg_left (hd n) (hw n).le
    have e1 : wt W c z a j n = W.P.β j ^ t * W.pr n * eatN W c z a j n ^ (-W.σ j) := rfl
    have e2 : W.P.β j ^ t * W.pr n * (crraUtility (W.σ j) (eatN W c z a j n)
        + eatN W c z a j n ^ (-W.σ j) * (eatO W c z q j p o n - eatN W c z a j n))
      = W.P.β j ^ t * W.pr n * crraUtility (W.σ j) (eatN W c z a j n)
        + wt W c z a j n * (eatO W c z q j p o n - eatN W c z a j n) := by rw [e1]; ring
    have h5 : W.P.β j ^ t * W.pr n * crraUtility (W.σ j) (eatO W c z q j p o n)
      ≤ W.P.β j ^ t * W.pr n * (crraUtility (W.σ j) (eatN W c z a j n)
        + eatN W c z a j n ^ (-W.σ j) * (eatO W c z q j p o n - eatN W c z a j n)) := h3
    exact h5.trans (e2.le.trans (add_le_add_right h4 _))
  rw [htele] at h1
  have h2 : -dat T' (fun n => wt W c z a j n * q n * (p n - a j n))
      ≤ dat T' fun n => wt W c z a j n * q n * a j n := by
    unfold dat
    rw [← sum_neg_distrib]
    refine sum_le_sum fun v _ => ?_
    have := mul_nonneg (mul_nonneg (hw ⟨T', v⟩).le (zero_le_one.trans (hfix ⟨T', v⟩).2)) (hp ⟨T', v⟩)
    linarith
  have h3 := hT0 T' (by omega)
  have h4 : dat T' (fun n => wt W c z a j n * q n * a j n) < ε := h3
  linarith

/-- **NEGATIVE: at a price of one everybody wants more (PROVED).** Let the price of `claimPrice` be above one at `n0`, and let old
claims cost one instead. Then there is a plan that buys old claims at `n0` over what the household holds there, trades only
where financing is shut, always leaves something to eat, and is ahead of the core's plan for good. Every household
wants to buy and none to sell, so one is not a price there. -/
theorem one_when_shut_NEGATIVE (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (h : W.VoteEq c z a) {j : I}
    (ha : ∀ n, 0 < a j n) {n0 : IHist S} (hq : 1 < claimPrice W c z a k j n0) :
    ∃ p o : IHist S → ℝ, (∀ n, 0 ≤ p n) ∧ a j n0 < p n0 ∧
      (∀ n, W.kap n = 0 → o n = 0) ∧ (∀ n, W.kap n ≠ 0 → p n = (1 - W.P.δ) * ain (W.house c) j p n - o n) ∧
      (∀ n, 0 < eatO W c z (fun _ => 1) j p o n) ∧
      ∃ η > 0, ∀ᶠ T in atTop, worthP W j (eatN W c z a j) T + η ≤ worthP W j (eatO W c z (fun _ => 1) j p o) T := by
  classical
  have hw := wt_pos b ho h j n0
  have hd := valE_deriv b ho h j n0
  rw [← (price_is_mean b ho h ha n0).1] at hd
  set N := n0.1 + k + 2 + 1 with hN
  have hd0 : 0 < wt W c z a j n0 * (claimPrice W c z a k j n0 - 1) := mul_pos hw (by linarith)
  have h6 := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0)
    fun x hx => (Set.mem_Ioi.1 hx).ne')
  have h7 := h6.eventually_const_lt hd0
  have h8 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ n, 0 < eatN W c z a j n + ε * adds W c z a j n0 n :=
    nhdsWithin_le_nhds (push_eats ho h j n0)
  obtain ⟨ε, h1, h2, h3⟩ := (h7.and (h8.and self_mem_nhdsWithin)).exists
  have h3 : 0 < ε := h3
  have h4 : valE W c z a j n0 N 0 < valE W c z a j n0 N ε := by
    rw [slope_def_field, sub_zero] at h1
    have := (div_pos_iff_of_pos_right h3).1 h1
    linarith
  have hd1 : (0 : ℝ) ≤ 1 - W.P.δ := by linarith [b.δ_lt_one]
  have hpush : ∀ t, ∀ n : IHist S, n.1 = t → 0 ≤ push W c a j n0 n := by
    intro t
    induction t with
    | zero =>
      intro n hn
      by_cases e : n = n0
      · rw [e, push_self]; exact zero_le_one
      · by_cases hF : Full W c a j n
        · rw [push_full e hF]
          have h0 : inn (push W c a j n0) n = 0 := by unfold inn ipar; rw [ite_eq_left hn]
          rw [h0, mul_zero]
        · rw [push_not e hF]
    | succ t ih =>
      intro n hn
      by_cases e : n = n0
      · rw [e, push_self]; exact zero_le_one
      · by_cases hF : Full W c a j n
        · rw [push_full e hF]
          refine mul_nonneg hd1 ?_
          unfold inn
          rcases hp : ipar n with _ | m
          · exact le_rfl
          · have hm : n.1 = m.1 + 1 := (itree S).rank_par n m hp
            exact ih m (by omega)
        · rw [push_not e hF]
  set p : IHist S → ℝ := fun n => a j n + ε * push W c a j n0 n with hp
  set o : IHist S → ℝ := fun n => if W.kap n = 0 then 0 else (1 - W.P.δ) * ain (W.house c) j p n - p n with hoo
  have hain : ∀ n, ain (W.house c) j p n = ain (W.house c) j (a j) n + ε * inn (push W c a j n0) n := fun n => by
    have := ain_diff (W := W) (c := c) j p (a j) n
    have e : inn (fun m => p m - a j m) n = ε * inn (push W c a j n0) n := by
      unfold inn; rcases ipar n with _ | m
      · simp
      · simp only [hp]; ring
    linarith
  have hcb : eatO W c z (fun _ => 1) j p o = fun n => eatN W c z a j n + ε * adds W c z a j n0 n := funext fun n => by
    unfold eatO eatN adds cN
    rw [hain, hp]; ring
  refine ⟨p, o, fun n => add_nonneg (ha n).le (mul_nonneg h3.le (hpush _ n rfl)), ?_, fun n hn => ite_eq_left hn,
    fun n hn => ?_, fun n => by rw [hcb]; exact h2 n, valE W c z a j n0 N ε - valE W c z a j n0 N 0, by linarith, ?_⟩
  · show a j n0 < a j n0 + ε * push W c a j n0 n0
    rw [push_self]; linarith
  · rw [show o n = _ from ite_eq_right hn]; ring
  · refine eventually_atTop.2 ⟨N, fun T hT => ?_⟩
    rw [hcb]
    have hfar : ∀ n : IHist S, N ≤ n.1 → adds W c z a j n0 n = 0 := fun n hn => by
      obtain ⟨i1, i2⟩ := push_far (W := W) (c := c) (a := a) (j := j) ho (show n0.1 + k + 1 < n.1 by omega)
      unfold adds; rw [i1, i2]; ring
    unfold valE worthP
    simp only [zero_mul, add_zero]
    rw [dsum_split hT, dsum_split hT]
    have htail : dIco N T (fun n => W.P.β j ^ n.1 * W.pr n * crraUtility (W.σ j)
        (eatN W c z a j n + ε * adds W c z a j n0 n))
        = dIco N T fun n => W.P.β j ^ n.1 * W.pr n * crraUtility (W.σ j) (eatN W c z a j n) := by
      unfold dIco
      refine sum_congr rfl fun t ht => sum_congr rfl fun v _ => ?_
      show _ * crraUtility _ (_ + ε * adds W c z a j n0 ⟨t, v⟩) = _
      rw [hfar ⟨t, v⟩ (Finset.mem_Ico.1 ht).1, mul_zero, add_zero]
    rw [htail]
    linarith

end Price

/-! ## People alike in proportion: one price for everybody -/

section Alike

variable {W : VInf S I κ J} {lbar c m0 M cT : ℝ} {k : ℕ} {z : Plan (IHist S)} {a : I → IHist S → ℝ}

/-- **The setting**: an equilibrium of the core with no last date, in a band, with at most `k` closures in a row and people in
proportion. -/
structure Setting (W : VInf S I κ J) (lbar : ℝ) (k : ℕ) (c : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ)
    (m0 M cT : ℝ) : Prop where
  base : VoteBase W.toVData lbar
  ok : InfOK W lbar k
  alike : InProportion W.toVData
  votes : W.VoteEq c z a
  links : ∀ n, NodeLinks (W.full c) z a n
  m0_pos : 0 < m0
  cT_pos : 0 < cT
  band : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M
  cap : ∀ n, cT ≤ z n 1
  /-- only the rent pays for compute here -/
  rent_only : W.topUp = 0

theorem Setting.ℓ_pos (h : Setting W lbar k c z a m0 M cT) (j : I) : 0 < W.ℓ j :=
  (h.base.able j).elim id fun h' => by rwa [h.alike.own j] at h'

/-- What everybody together eats at a node. -/
noncomputable def allEat (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S)) (n : IHist S) : ℝ :=
  W.r c z n * kN (W.full c) plain z n + wgN (W.full c) plain z n - z n 0

variable [W.Plain] [Nonempty S]

theorem Setting.holds (h : Setting W lbar k c z a m0 M cT) (j : I) (n : IHist S) : a j n = W.ℓ j * z n 0 := by
  obtain ⟨s⟩ := ‹Nonempty S›
  have h3 := alike_share h.base h.ok h.alike h.votes (ich n s) j
  rw [CoreReads.ain_next (ipar_ich n s)] at h3
  have h5 : kN (W.full c) plain z (ich n s) = z n 0 := by
    unfold kN; rw [show (W.full c).tr.par (ich n s) = some n from ipar_ich n s]; rfl
  rwa [h5] at h3

theorem Setting.eats (h : Setting W lbar k c z a m0 M cT) (j : I) (n : IHist S) :
    eatN W c z a j n = W.ℓ j * allEat W c z n := by
  show W.r c z n * ain (W.house c) j (a j) n + W.y c z j n - a j n = _
  rw [alike_share h.base h.ok h.alike h.votes n j, h.holds j n, VInf.Plain.y]
  unfold allEat; ring

theorem Setting.held (h : Setting W lbar k c z a m0 M cT) (j : I) (n : IHist S) : 0 < a j n := by
  rw [h.holds j n]; exact mul_pos (h.ℓ_pos j) (h.m0_pos.trans_le (h.band n).1)

/-- The limit binds for everybody or for nobody. -/
theorem Setting.full_iff (h : Setting W lbar k c z a m0 M cT) (j : I) (n : IHist S) :
    Full W c a j n ↔ W.kap n = 0 ∧ z n 0 = (1 - W.P.δ) * kN (W.full c) plain z n := by
  unfold Full
  rw [h.holds j n, alike_share h.base h.ok h.alike h.votes n j]
  refine and_congr_right fun _ => ⟨fun e => mul_left_cancel₀ (h.ℓ_pos j).ne' (by rw [e]; ring), fun e => by
    rw [e]; ring⟩

/-- **One price for everybody (PROVED).** -/
theorem same_price (h : Setting W lbar k c z a m0 M cT) (i j : I) :
    claimPrice W c z a k i = claimPrice W c z a k j := by
  have key : ∀ (t : ℕ) (n : IHist S), stepP W c z a i t n = stepP W c z a j t n := by
    intro t
    induction t with
    | zero => exact fun _ => rfl
    | succ t ih =>
      intro n
      by_cases hF : Full W c a i n
      · rw [step_full hF, step_full ((h.full_iff j n).2 ((h.full_iff i n).1 hF)), funext ih]
        unfold meanOf
        rw [h.alike.β i j, h.alike.σ i j]
        congr 1
        refine sum_congr rfl fun s _ => ?_
        rw [h.eats i, h.eats i, h.eats j, h.eats j, mul_div_mul_left _ _ (h.ℓ_pos i).ne',
          mul_div_mul_left _ _ (h.ℓ_pos j).ne']
      · rw [step_not hF, step_not fun hF' => hF ((h.full_iff i n).2 ((h.full_iff j n).1 hF'))]
  exact funext fun n => key _ n

/-- **The market for old claims clears with nobody trading (PROVED).** At the one price, whoever computes it, no plan with
trade in old claims beats the core's. -/
theorem market (h : Setting W lbar k c z a m0 M cT) (i j : I) {p o : IHist S → ℝ} (hp : ∀ n, 0 ≤ p n)
    (hshut : ∀ n, W.kap n = 0 → 0 ≤ o n) (hpos : ∀ n, 0 < eatO W c z (claimPrice W c z a k i) j p o n) :
    ∀ ε > 0, ∀ᶠ T in atTop, worthP W j (eatO W c z (claimPrice W c z a k i) j p o) T
      ≤ worthP W j (eatN W c z a j) T + ε := by
  rw [same_price h i j] at hpos ⊢
  obtain ⟨yl, hyl, hyl'⟩ := CompleteLoopAmendForever.income_floor h.base h.ok h.m0_pos h.cT_pos
    h.votes.split_mem (fun n => (h.band n).1) h.cap j (h.ℓ_pos j) (c := c)
  have hr : ∀ n, 1 - W.P.δ ≤ W.r c z n := fun n => CompleteLoopGroupExit.return_left h.base (h.links n)
  have hfl := CompleteLoopOutcomes.even_floor h.base h.ok h.votes
    (fun n => (by linarith [h.base.δ_lt_one] : (0 : ℝ) ≤ 1 - W.P.δ).trans (hr n)) hyl hyl'
  exact trade_best h.base h.ok h.votes hr (h.held j) (fun n => hyl.le.trans (hyl' n))
    (mul_pos hyl (Real.rpow_pos_of_pos (by linarith [h.base.β_lt_one j]) _)) hfl
    (fun n => by rw [h.holds j n]; exact mul_le_mul_of_nonneg_left (h.band n).2 (h.ℓ_pos j).le) hp hshut hpos

omit [Nonempty S] [W.Plain] in
/-- What is eaten together, from below and from above. -/
theorem Setting.eat_range (h : Setting W lbar k c z a m0 M cT) (n : IHist S) :
    (W.prod.α + W.prod.ω - W.lam n) * yN (W.full c) plain z n + ((1 - W.P.δ) * kN (W.full c) plain z n - z n 0)
      ≤ allEat W c z n ∧
    allEat W c z n ≤ yN (W.full c) plain z n + (1 - W.P.δ) * kN (W.full c) plain z n ∧
    (1 - W.P.δ) + (W.prod.α - z n 2 * W.lam n) * yN (W.full c) plain z n / kN (W.full c) plain z n ≤ W.r c z n ∧
    0 < (W.prod.α + W.prod.ω - W.lam n) * yN (W.full c) plain z n := by
  have hn := h.links n
  have hK := hn.owned.1
  have hY : 0 < yN (W.full c) plain z n := h.base.mreg.Y_pos hn.room hK
  have e1 : W.r c z n * kN (W.full c) plain z n = capI (W.full c) plain z n := by
    show capI (W.full c) plain z n / _ * _ = _
    exact div_mul_cancel₀ _ hK.ne'
  have e2 : capI (W.full c) plain z n = (W.prod.α - z n 2 * W.lam n) * yN (W.full c) plain z n
      + (rnN (W.full c) plain z n - iN (W.full c) plain z n) + (1 - W.P.δ) * kN (W.full c) plain z n := rfl
  have e3 : wgN (W.full c) plain z n = (W.prod.ω - (1 - z n 2) * W.lam n) * yN (W.full c) plain z n := rfl
  have h1 := hn.capacity.1
  have h2 := hn.capacity.2.1
  rw [topUpN_zero _ _ _ h.rent_only, add_zero] at h2
  have h3 : rnN (W.full c) plain z n ≤ W.prod.γ * yN (W.full c) plain z n := rn_le h.base.mreg hn.room hK
  have h4 := mul_le_mul_of_nonneg_right h.base.mreg.shares hY.le
  have h5 := mul_nonneg (h.ok.lam_nonneg n) hY.le
  have h6 := h.m0_pos.trans_le (h.band n).1
  have h7 : 0 < W.prod.α - z n 2 * W.lam n := hn.covers.1
  have h8 : 0 < wgN (W.full c) plain z n := hn.covers.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold allEat; rw [e1, e2, e3]; linarith
  · unfold allEat; rw [e1, e2, e3]; linarith
  · rw [← mul_le_mul_iff_left₀ hK, e1, e2, add_mul, div_mul_cancel₀ _ hK.ne']; linarith
  · have h9 := mul_pos h7 hY
    rw [e3] at h8; linarith

/-- **When a claim costs more than one (PROVED).** Financing is shut at `n`. Write `Y` and `λ` for output and the levy at `n`, `K'` for
capital carried out, and `Y'`, `λ'`, `τ'` for output, the levy and the voted split at a next node. If after every shock
`1 < β ((Y' + (1 - δ) K') / ((α + ω - λ) Y)) ^ (-σ) ((1 - δ) + (α - τ' λ') Y' / K')`, then an old claim costs more than one. The first
bracket is at least how much consumption can grow, the second at most what a claim returns. -/
theorem dear_when_short (h : Setting W lbar k c z a m0 M cT) (j : I) {n : IHist S} (hshut : W.kap n = 0)
    (hq : ∀ s, 1 < W.P.β j * ((yN (W.full c) plain z (ich n s) + (1 - W.P.δ) * z n 0)
        / ((W.prod.α + W.prod.ω - W.lam n) * yN (W.full c) plain z n)) ^ (-W.σ j)
      * ((1 - W.P.δ) + (W.prod.α - z (ich n s) 2 * W.lam (ich n s)) * yN (W.full c) plain z (ich n s) / z n 0)) :
    1 < claimPrice W c z a k j n := by
  have hσ := h.base.σ_gt_one j
  have hβ := h.base.reg.β_pos j
  have hE : ∀ m, 0 < allEat W c z m := fun m =>
    pos_of_mul_pos_right (by rw [← h.eats j m]; exact h.votes.pos j m) (h.ℓ_pos j).le
  have hkn : ∀ s, kN (W.full c) plain z (ich n s) = z n 0 := fun s => by
    unfold kN; rw [show (W.full c).tr.par (ich n s) = some n from ipar_ich n s]; rfl
  have hd0 : 0 < 1 - W.P.δ := by linarith [h.base.δ_lt_one]
  obtain ⟨r1, -, -, r4⟩ := h.eat_range n
  have hkeep : z n 0 ≤ (1 - W.P.δ) * kN (W.full c) plain z n := by
    have h1 := (h.votes.limits j n).2 hshut
    rw [h.holds j n, alike_share h.base h.ok h.alike h.votes n j] at h1
    have h2 : W.ℓ j * z n 0 ≤ W.ℓ j * ((1 - W.P.δ) * kN (W.full c) plain z n) := by
      refine h1.trans (le_of_eq ?_)
      show (1 - W.P.δ) * _ = _
      ring
    exact le_of_mul_le_mul_left h2 (h.ℓ_pos j)
  have hw : ∀ s, 0 < W.pr (ich n s) / W.pr n := fun s => div_pos (h.ok.pr_pos _) (h.ok.pr_pos _)
  have hw1 : ∑ s, W.pr (ich n s) / W.pr n = 1 := by
    rw [← sum_div, h.ok.pr_sum, div_self (h.ok.pr_pos n).ne']
  have hp := price_is_mean h.base h.ok h.votes (h.held j)
  have hterm : ∀ s, W.pr (ich n s) / W.pr n < W.P.β j * (W.pr (ich n s) / W.pr n
      * (eatN W c z a j (ich n s) / eatN W c z a j n) ^ (-W.σ j)
        * paysAt W c z (claimPrice W c z a k j) (ich n s)) := fun s => by
    obtain ⟨-, u2, u3, -⟩ := h.eat_range (ich n s)
    rw [hkn s] at u2 u3
    set G := (yN (W.full c) plain z (ich n s) + (1 - W.P.δ) * z n 0)
        / ((W.prod.α + W.prod.ω - W.lam n) * yN (W.full c) plain z n) with hG
    set R := (1 - W.P.δ) + (W.prod.α - z (ich n s) 2 * W.lam (ich n s)) * yN (W.full c) plain z (ich n s) / z n 0
      with hR
    have hg : eatN W c z a j (ich n s) / eatN W c z a j n ≤ G := by
      rw [h.eats, h.eats, mul_div_mul_left _ _ (h.ℓ_pos j).ne']
      exact div_le_div₀ ((hE _).le.trans u2) u2 r4 (by linarith)
    have h0 : 0 < eatN W c z a j (ich n s) / eatN W c z a j n := div_pos (h.votes.pos j _) (h.votes.pos j _)
    have h1 : G ^ (-W.σ j) ≤ (eatN W c z a j (ich n s) / eatN W c z a j n) ^ (-W.σ j) :=
      Real.rpow_le_rpow_of_nonpos h0 hg (by linarith)
    have h2 : R ≤ paysAt W c z (claimPrice W c z a k j) (ich n s) := by
      unfold paysAt
      have := mul_nonneg hd0.le (sub_nonneg.2 (hp (ich n s)).2)
      linarith
    have h3 : 0 < G ^ (-W.σ j) := Real.rpow_pos_of_pos (h0.trans_le hg) _
    have h4 : 0 < R := by
      have h5 : 0 < W.P.β j * G ^ (-W.σ j) * R := one_pos.trans (hq s)
      exact pos_of_mul_pos_right h5 (mul_pos hβ h3).le
    have h5 := mul_le_mul h1 h2 h4.le (h3.le.trans h1)
    have h6 := mul_le_mul_of_nonneg_left h5 hβ.le
    have h7 := mul_lt_mul_of_pos_left ((hq s).trans_le ((mul_assoc _ _ _).le.trans h6)) (hw s)
    rw [mul_one] at h7
    refine h7.trans_le (le_of_eq ?_)
    ring
  rw [(hp n).1]
  unfold meanOf
  rw [mul_sum]
  calc (1 : ℝ) = ∑ s, W.pr (ich n s) / W.pr n := hw1.symm
    _ < _ := sum_lt_sum_of_nonempty univ_nonempty fun s _ => hterm s

end Alike

/-! ## Witness -/

section Witness

open CompleteLoopTreeRangeWitness CompleteLoopVoteTreeWitness CompleteLoopCapitalRange CorePartPrices
  CompleteLoopOutOfOrder CompleteLoopRepairEquilibrium CompleteLoopRepairInfinite CompleteLoopRepairLedger
  InstitutionalAccessControl
open CompleteLoopVoteTight (cutP_law)
open CompleteLoopVoteEconomy (outC)

/-- Yearly numbers and two households alike in proportion, in a country that starts poor: one unit of capital. -/
noncomputable def poorD : VData (Fin 2) (Fin 1) (Fin 1) := { alikeD with P := { alikeD.P with K0 := 1 } }

theorem poorD_base : VoteBase poorD (1 / 50) :=
  { alikeD_base with reg := { alikeD_base.reg with K0_pos := one_pos } }

/-- The institution starts out of order, as in `CompleteLoopOutOfOrder`. Its levy rule repairs it, with a cap of 1.5% of output, and until
then financing is shut. -/
noncomputable def poorW : VInf Bool (Fin 2) (Fin 1) (Fin 1) :=
  fromStart reviewer canonicalInstitutionalState (refound canonicalInstitutionalState brokenState)
    (capped 150) cutP poorD (1 / 10000)

instance : poorW.Plain := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem poor_ok : InfOK poorW (1 / 50) 2 := by
  have hs : ∀ s, reviewer s ≠ Disturbance.budgetCut ∧ reviewer s ≠ Disturbance.costSurge :=
    fun s => by cases s <;> decide
  have hA : adminCost brokenState = 100 := rfl
  have hin : ∀ n : IHist Bool, 1 < n.1 → InstitutionalViability (startAt reviewer canonicalInstitutionalState
      (refound canonicalInstitutionalState brokenState) (capped 150) (ihl n)) := fun n hn =>
    capped_in_order canonical_institutional_viability (refound_charter _ _) hs (L := 150) (T := 1)
      (by show adminCost brokenState ≤ 150; rw [hA]; norm_num)
      (by show 2 * adminCost brokenState ≤ brokenState.budget + 150 + 1 * (150 - adminCost brokenState)
          rw [hA]; norm_num [brokenState]) (by rw [ihl_length]; exact hn)
  exact fromStart_ok (by norm_num) (fun _ s => by cases s <;> norm_num [cutP]) cutP_law.2 (fun n => by
        have h8 : (capped 150 (ihl n) (startAt reviewer canonicalInstitutionalState
          (refound canonicalInstitutionalState brokenState) (capped 150) (ihl n)) : ℝ) ≤ 150 := by
            exact_mod_cast min_le_left _ _
        linarith)
      (row_early fun n hn => ite_eq_left (hin n hn))

/-- Financing is shut at the first date. -/
theorem poor_shut : poorW.kap first = 0 := by
  classical
  refine ite_eq_right fun h : InstitutionalViability (refound canonicalInstitutionalState brokenState) => CompleteLoopRepairRisk.failed_closes canonicalInstitutionalState 0 Disturbance.none
    h.2.2.2.2.1

theorem poor_out : computeAt scarceP 1 ≤ 1 / 5 ∧ 8 ≤ outY scarceP 1 := by
  have hb : bse scarceP 1 = 16 := by
    unfold bse FirmOptimalComputeDemand.base
    norm_num [scarceP, ordP, witY]
  have hu : uc scarceP = 4 := by
    norm_num [uc, JointComputeFactorChoice.unitCost, scarceP, ordP, witY]
  have hD : computeAt scarceP 1 = (1 / 5 : ℝ) ^ (20 / 19 : ℝ) := by
    unfold computeAt FirmOptimalComputeDemand.Cstar
    rw [show FirmOptimalComputeDemand.base scarceP.A scarceP.α scarceP.γ 1 scarceP.Lbar = 16 from hb, hu]
    norm_num [scarceP, ordP]
  constructor
  · rw [hD]
    calc (1 / 5 : ℝ) ^ (20 / 19 : ℝ) ≤ (1 / 5 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      _ = 1 / 5 := Real.rpow_one _
  · show 8 ≤ bse scarceP 1 * computeAt scarceP 1 ^ scarceP.γ
    rw [hb, hD, show scarceP.γ = 1 / 20 by norm_num [scarceP, ordP], ← Real.rpow_mul (by norm_num)]
    have h1 : (1 / 5 : ℝ) ^ (1 : ℝ) ≤ (1 / 5 : ℝ) ^ ((20 / 19 : ℝ) * (1 / 20)) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    have h2 : (1 / 2 : ℝ) ≤ (1 / 5 : ℝ) ^ ((20 / 19 : ℝ) * (1 / 20)) := by
      have h3 : ((1 / 2 : ℝ) ^ (19 : ℝ)) ^ ((20 / 19 : ℝ) * (1 / 20)) = 1 / 2 := by
        rw [← Real.rpow_mul (by norm_num)]; norm_num
      rw [← h3]
      exact Real.rpow_le_rpow (by positivity) (by norm_num) (by norm_num)
    linarith

/-- Where compute is not scarce, output is what the firm would choose with no limit. -/
theorem out_free {C K : ℝ} (hK : 0 < K) (hC : computeAt scarceP K ≤ C) : outC scarceP C K = outY scarceP K :=
  min_eq_left (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (computeAt_pos scarceP_regular hK).le hC
    scarceP_regular.γ_pos.le) (bse_pos scarceP_regular hK).le)

/-- **Witness (PROVED, non-vacuity).** Yearly numbers, a poor start, and an institution out of order at the start, which its levy rule
repairs. There is an equilibrium with no last date in which an old claim costs more than one at the first date, the
same for everybody. So `market` and `one_when_shut_NEGATIVE` both apply to it. -/
theorem shut_witness : ∃ (m0 M cT : ℝ) (z : Plan (IHist Bool)) (a : Fin 2 → IHist Bool → ℝ),
    Setting poorW (1 / 50) 2 cT z a m0 M cT ∧ poorW.kap first = 0 ∧
      ∀ j, 1 < claimPrice poorW cT z a 2 j first := by
  have hb := poorD_base
  obtain ⟨m0, M, c, cT, ch, B⟩ := CompleteLoopVoteTreeBounds.votes_consumption_floor.{0} hb 2
  have h1 : 0 < m0 := B.1
  have h2 : 0 < cT := B.2.2.2.1.trans_le B.2.2.2.2.1
  have ho := poor_ok
  obtain ⟨z, a, hv, hband, hcap, hfull, hzB⟩ := vote_equilibrium_in_band (W := poorW) hb ho
    (fun j => Or.inl (by fin_cases j <;> norm_num [poorW, fromStart, poorD, alikeD])) B
  have hn := fun n => (CompleteLoopWitness.links_of_vote (W := poorW) hb ho.lam_nonneg ho.lam_le hv h1 h2 hband
    (fun n => (hcap n).1) hfull hzB n).1
  have hset : Setting poorW (1 / 50) 2 cT z a m0 M cT :=
    { base := hb, ok := ho, votes := hv, links := hn, m0_pos := h1, cT_pos := h2, band := hband
      cap := fun n => (hcap n).1, alike := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩, rent_only := rfl }
  refine ⟨m0, M, cT, z, a, hset, poor_shut, fun j => dear_when_short hset j poor_shut fun s => ?_⟩
  obtain ⟨hD, hY⟩ := poor_out
  have hα : scarceP.α = 33 / 100 := by norm_num [scarceP, ordP]
  have hγ : scarceP.γ = 1 / 20 := by norm_num [scarceP, ordP]
  have hδ : scarceP.δ = 2 / 25 := by norm_num [scarceP, ordP]
  have hK1 : kN (poorW.full cT) plain z first = 1 := rfl
  have hC1 : cap (poorW.full cT) z first = 1 / 4 := year_start.1
  have hz0 : 0 < z first 0 := h1.trans_le (hband first).1
  have hz1 : z first 0 ≤ 23 / 25 := by
    have h3 := (hv.limits j first).2 poor_shut
    rw [hset.holds j first, alike_share hset.base hset.ok hset.alike hset.votes first j, hK1] at h3
    have h4 : (poorW.house cT).dep = 2 / 25 := hδ
    rw [h4] at h3
    have h5 := hset.ℓ_pos j
    nlinarith
  have hYn : yN (poorW.full cT) plain z first = outY scarceP 1 := by
    show outC scarceP (cap (poorW.full cT) z first) (kN (poorW.full cT) plain z first) = _
    rw [hK1, hC1]; exact out_free one_pos (hD.trans (by norm_num))
  have hC2 : 1 / 5 ≤ cap (poorW.full cT) z (ich first s) := by
    obtain ⟨c1, -, c3⟩ := (hn first).capacity
    rw [c3 (ich first s) (ipar_ich first s), hC1]
    have h3 : 0 ≤ iN (poorW.full cT) plain z first / (poorW.full cT).bc := div_nonneg c1 hb.bc_pos.le
    have h4 : (poorW.full cT).dc = 1 / 5 := rfl
    rw [h4]; linarith
  have hYs : yN (poorW.full cT) plain z (ich first s) = outY scarceP (z first 0) := by
    show outC scarceP (cap (poorW.full cT) z (ich first s)) (kN (poorW.full cT) plain z (ich first s)) = _
    have h3 : kN (poorW.full cT) plain z (ich first s) = z first 0 := by
      unfold kN; rw [show (poorW.full cT).tr.par (ich first s) = some first from ipar_ich first s]; rfl
    rw [h3]
    exact out_free hz0 (((computeAt_mono scarceP_regular hz0 (by linarith)).trans hD).trans hC2)
  have hag : scarceP.α + scarceP.γ < 1 := by rw [hα, hγ]; norm_num
  have hY1 : outY scarceP (z first 0) ≤ outY scarceP 1 := outY_mono scarceP_regular hz0 (by linarith)
  have hY2 : outY scarceP 1 ≤ outY scarceP (z first 0) / z first 0 := by
    have := outY_div_anti scarceP_regular hag hz0 (show z first 0 ≤ 1 by linarith)
    rwa [div_one] at this
  have hY0 : 0 < outY scarceP (z first 0) := outY_pos scarceP_regular hz0
  have hl1 := ho.lam_le first
  have hl2 := ho.lam_le (ich first s)
  have hl0 := ho.lam_nonneg (ich first s)
  have hτ := (poorW.full cT).wide (n := ich first s) (hv.split_mem (ich first s))
  have hτ1 : z (ich first s) 2 ≤ 1 := hτ.2.trans hb.thi_le_one
  have hτ0 : 0 ≤ z (ich first s) 2 := hb.tlo_nonneg.trans hτ.1
  rw [hYn, hYs]
  have e1 : poorW.prod.α = 33 / 100 := hα
  have e2 : poorW.prod.ω = 31 / 50 := by
    show 1 - scarceP.α - scarceP.γ = _; rw [hα, hγ]; norm_num
  have e3 : poorW.P.δ = 2 / 25 := hδ
  have e4 : poorW.P.β j = 24 / 25 := rfl
  have e5 : poorW.σ j = 2 := rfl
  rw [e1, e2, e3, e4, e5]
  set Y := outY scarceP 1
  set Y' := outY scarceP (z first 0)
  have hG : (Y' + (1 - 2 / 25) * z first 0) / ((33 / 100 + 31 / 50 - poorW.lam first) * Y) ≤ 6 / 5 := by
    have h3 : 93 / 100 * Y ≤ (33 / 100 + 31 / 50 - poorW.lam first) * Y :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hG0 : 0 < (Y' + (1 - 2 / 25) * z first 0) / ((33 / 100 + 31 / 50 - poorW.lam first) * Y) :=
    div_pos (by linarith) (mul_pos (by linarith) (by linarith))
  have hP : (25 / 36 : ℝ) ≤ ((Y' + (1 - 2 / 25) * z first 0)
      / ((33 / 100 + 31 / 50 - poorW.lam first) * Y)) ^ (-2 : ℝ) := by
    refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow_of_nonpos hG0 hG (by norm_num))
    rw [Real.rpow_neg (by norm_num)]; norm_num
  have hR : (17 / 5 : ℝ) ≤ (1 - 2 / 25) + (33 / 100 - z (ich first s) 2 * poorW.lam (ich first s)) * Y' / z first 0 := by
    have h3 : z (ich first s) 2 * poorW.lam (ich first s) ≤ 1 / 50 := by nlinarith
    rw [mul_div_assoc]
    have h4 : 31 / 100 * 8 ≤ (33 / 100 - z (ich first s) 2 * poorW.lam (ich first s)) * (Y' / z first 0) :=
      mul_le_mul (by linarith) (hY.trans hY2) (by norm_num) (by linarith)
    linarith
  have := mul_le_mul hP hR (by norm_num) ((by norm_num : (0 : ℝ) ≤ 25 / 36).trans hP)
  rw [mul_assoc]
  linarith

end Witness

end CorePriceWhenShut

#print axioms CorePriceWhenShut.claim_fix
#print axioms CorePriceWhenShut.price_is_mean
#print axioms CorePriceWhenShut.trade_best
#print axioms CorePriceWhenShut.same_price
#print axioms CorePriceWhenShut.market
#print axioms CorePriceWhenShut.dear_when_short
#print axioms CorePriceWhenShut.one_when_shut_NEGATIVE
#print axioms CorePriceWhenShut.poorD_base
#print axioms CorePriceWhenShut.poor_ok
#print axioms CorePriceWhenShut.shut_witness
