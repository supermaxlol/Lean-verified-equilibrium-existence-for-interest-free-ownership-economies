/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopWitness
import CompleteLoopPlanUnique

/-!
# The smallest owner's share in the long run

`CompleteLoopAmendShare` tells when a share of claims grows from one date to the
next, with an economy of two dates. Here there is no last date.

## PROVED

- `share_test`: the exact test at every node. A household's share grows exactly when
  what it earns from work beyond its share is more than what it consumes beyond
  its share.
- `idle_ratio`: two owners who never work, with the same patience and the same
  curvature. At every node of every vote equilibrium their claims stay in the ratio
  they started with. No vote, levy, closure or shock moves it. So for owners who
  live from claims, being small is neither made worse nor made good.
- `scaled_ratio`: the same for two households that work. One with `t` times the labour and
  `t` times the first claims of another holds `t` times its claims at every node.
- `euler_line`, `euler_ge`: what a unit of saving is worth, in a certain future with open
  financing. It is worth what it gives when the household carries claims, and never
  more than it costs.
- `plan_euler`, `plan_euler_ge`: the same for any best plan (`BestP`), wherever the
  returns and incomes come from.
- `less_patient_vanishes`: a certain future with financing always open, and two owners
  who never work with the same curvature. The claims of the less patient one, as a
  share of all claims, fall below any level: they are at most `q0 * θ ^ t` of the
  other's, with `θ = (β i / β j) ^ (1 / σ) < 1`.
- `long_share_witness`: a yearly economy with one worker and three owners who never
  work. Two of them are alike and one is less patient.

These are answers to the question whether the smallest share grows. Among owners who
never work it does not: it stays in proportion, or it goes to zero.

## NEGATIVE

- `no_vote_helps_NEGATIVE`: there is no vote equilibrium in which the smaller of two
  such owners who are alike ever closes the gap.

## Limits

- `idle_ratio` is about the ratio of one owner's claims to another's. Their share of all
  claims can still move with what workers save.
- `idle_ratio` and `less_patient_vanishes` are about owners who never work and have
  the same curvature. For a household that works the test at each node is exact, and
  where its share goes in the long run is in `CompleteLoopLongShareWorkers`.
- `less_patient_vanishes` needs a certain future and open financing.
-/

namespace CompleteLoopLongShare

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopTree CompleteLoopTreeInf CompleteLoopVoteTreeHouse CompleteLoopVoteMarket
  CompleteLoopVoteTree CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange CompleteLoopVoteNode
  CompleteLoopVoteTreeCut CompleteLoopNodeRange CompleteLoopPlanUnique CrraGeneralSigma
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par crraE crraE_eq)

universe u

variable {S : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] [Fintype S]

/-! ## The test at every node -/

omit [Fintype S] in
/-- **The exact test with no last date (PROVED).** At a node whose accounts hold, and
for any date that comes next: the share of household `j` grows exactly when what it
earns from work beyond its share is more than what it consumes beyond its
share. -/
theorem share_test {V : VTree (IHist S) I κ J} {z : Plan (IHist S)} {a : I → IHist S → ℝ}
    {n k : IHist S} (hℓ : ∑ j, V.lab j n = 1) (h : NodeLinks V z a n) (hz : 0 < z n 0)
    (hk : V.tr.par k = some n) (j : I) :
    xN V plain z a n j < xN V plain z a k j ↔
      cons V z a j n - (∑ i, cons V z a i n) * xN V plain z a n j
        < wgN V plain z n * (V.lab j n - xN V plain z a n j) := by
  have hK := h.owned.1
  have hx : ∀ i, ain (frame V fun j => crraUtility (V.σ j)) i (a i) n
      = xN V plain z a n i * kN V plain z n := fun i => (div_mul_cancel₀ _ hK.ne').symm
  have hc : ∀ i, a i n = (nums V plain z).1 n * (xN V plain z a n i * kN V plain z n)
      + V.lab i n * wgN V plain z n - cons V z a i n := fun i => by
    have e : cons V z a i n = (nums V plain z).1 n
        * ain (frame V fun j => crraUtility (V.σ j)) i (a i) n + V.lab i n * wgN V plain z n - a i n := rfl
    rw [hx] at e; linarith
  have hs : ∑ i, xN V plain z a n i = 1 := by
    unfold xN; rw [← sum_div, h.owned.2, div_self hK.ne']
  have hz' : z n 0 = (nums V plain z).1 n * kN V plain z n + wgN V plain z n
      - ∑ i, cons V z a i n := by
    rw [h.carried, sum_congr rfl fun i _ => hc i, sum_sub_distrib, sum_add_distrib, ← mul_sum,
      ← sum_mul, ← sum_mul, hs, hℓ]
    ring
  have h2 : xN V plain z a k j = a j n / z n 0 := by
    have h3 : kN V plain z k = z n 0 := by unfold kN; rw [hk]; rfl
    have h4 : ain (frame V fun j => crraUtility (V.σ j)) j (a j) k = a j n := by
      have hk' : (frame V fun j => crraUtility (V.σ j)).tr.par k = some n := hk
      unfold ain; rw [hk']
    unfold xN; rw [h4, h3]
  rw [h2, lt_div_iff₀ hz, hc j]
  have e : xN V plain z a n j * z n 0 = xN V plain z a n j * ((nums V plain z).1 n * kN V plain z n)
      + xN V plain z a n j * wgN V plain z n - xN V plain z a n j * ∑ i, cons V z a i n := by
    rw [hz']; ring
  rw [e]
  constructor <;> intro h5 <;> linarith

/-! ## Owners who never work and are alike -/

section Idle

variable {W : VInf S I κ J} [W.Plain] {lbar c : ℝ} {k : ℕ} {z : Plan (IHist S)} {a : I → IHist S → ℝ}

/-- CRRA utility of a multiple. -/
theorem crra_scale {σ : ℝ} (hσ1 : σ ≠ 1) {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    crraUtility σ (t * x) = t ^ (1 - σ) * crraUtility σ x + (t ^ (1 - σ) - 1) / (1 - σ) := by
  have h : 1 - σ ≠ 0 := sub_ne_zero.2 (Ne.symm hσ1)
  unfold crraUtility
  rw [Real.mul_rpow ht.le hx.le]
  field_simp
  ring

/-- **Two households of the same kind keep their ratio for ever (PROVED).** Household `i` has
`t` times the labour and `t` times the first claims of household `j`, with the same
patience and the same curvature. Then at every node of every vote equilibrium it
holds `t` times the claims. Shocks, closures, levies and votes do not move the
ratio, and both may work. -/
theorem scaled_ratio (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (h : W.VoteEq c z a)
    {i j : I} {t : ℝ} (ht0 : 0 < t) (hℓ : W.ℓ i = t * W.ℓ j) (hx : W.x0 i = t * W.x0 j)
    (hβ : W.P.β i = W.P.β j) (hσ : W.σ i = W.σ j) (n : IHist S) : a i n = t * a j n := by
  -- scaling a plan of one household to the other's size
  have hain : ∀ {i j : I} {t : ℝ}, W.x0 i = t * W.x0 j → ∀ p n, ain (W.house c) i
      (fun m => t * p m) n = t * ain (W.house c) j p n := by
    intro i j t hx p n
    unfold ain
    rcases (W.house c).tr.par n with _ | m
    · show W.x0 i * W.P.K0 = _ * (W.x0 j * W.P.K0)
      rw [hx]; ring
    · rfl
  have hc : ∀ {i j : I} {t : ℝ}, W.x0 i = t * W.x0 j → W.ℓ i = t * W.ℓ j → ∀ p n,
      cN (W.house c) (W.r c z) (W.y c z) i (fun m => t * p m) n
        = t * cN (W.house c) (W.r c z) (W.y c z) j p n := by
    intro i j t hx hℓ p n
    have hy : W.y c z i n = t * W.y c z j n := by
      rw [VInf.Plain.y, VInf.Plain.y, hℓ, mul_assoc]
    unfold cN; rw [hain hx, hy]; ring
  have hlim : ∀ {i j : I} {t : ℝ}, 0 < t → W.x0 i = t * W.x0 j → ∀ p, Limits (W.house c) j p →
      Limits (W.house c) i fun m => t * p m := by
    intro i j t ht hx p hp n
    refine ⟨mul_nonneg ht.le (hp n).1, fun h0 => ?_⟩
    rw [hain hx, ← mul_assoc, mul_comm (1 - (W.house c).dep), mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hp n).2 h0) ht.le
  have hx' : W.x0 j = t⁻¹ * W.x0 i := by rw [hx, inv_mul_cancel_left₀ ht0.ne']
  have hℓ' : W.ℓ j = t⁻¹ * W.ℓ i := by rw [hℓ, inv_mul_cancel_left₀ ht0.ne']
  have hs1 := b.σ_gt_one i
  have hne : W.σ i ≠ 1 := by linarith
  have key : a i = fun m => t * a j m := by
    refine plan_unique (E := W.house c) (σ := W.σ i) (by linarith) hne (j := i)
      (r := W.r c z) (y := W.y c z) rfl
      (fun n => mul_pos (pow_pos (b.reg.β_pos i) _) (ho.pr_pos n)) (h.limits i)
      (hlim ht0 hx _ (h.limits j)) (h.pos i)
      (fun n => by rw [hc hx hℓ]; exact mul_pos ht0 (h.pos j n)) (h.best i)
      fun p hp hpc ε hε => ?_
    -- a rival plan of `i`, scaled back, is a rival plan of `j`
    set q : IHist S → ℝ := fun m => t⁻¹ * p m with hq
    have hqp : ∀ n, 0 < cN (W.house c) (W.r c z) (W.y c z) j q n := fun n => by
      rw [hq, hc hx' hℓ']; exact mul_pos (inv_pos.2 ht0) (hpc n)
    have hback : (fun m => t * q m) = p := by
      funext m; rw [hq]; exact mul_inv_cancel_left₀ ht0.ne' _
    have hval : ∀ q, (∀ n, 0 < cN (W.house c) (W.r c z) (W.y c z) j q n) → ∀ N,
        valN (W.at c z (W.y c z)) 0 i (fun m => t * q m) N
          = t ^ (1 - W.σ i) * valN (W.at c z (W.y c z)) 0 j q N
            + (t ^ (1 - W.σ i) - 1) / (1 - W.σ i) * dsum N fun n => (W.house c).π i n := fun q hqc N => by
      unfold valN
      rw [← dsum_cmul, ← dsum_cmul]
      unfold dsum
      rw [← sum_add_distrib]
      refine sum_congr rfl fun T _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun h' _ => ?_
      set n : IHist S := ⟨T, h'⟩
      show (W.house c).π i n * crraE (W.σ i) (cN (W.house c) (W.r c z) (W.y c z) i (fun m => t * q m) n)
        = t ^ (1 - W.σ i) * ((W.house c).π j n
          * crraE (W.σ j) (cN (W.house c) (W.r c z) (W.y c z) j q n)) + _ * (W.house c).π i n
      have e1 : (W.house c).π j n = (W.house c).π i n := by
        show W.P.β j ^ _ * _ = W.P.β i ^ _ * _; rw [hβ]
      rw [hc hx hℓ, crraE_eq (mul_pos ht0 (hqc n)), crraE_eq (hqc n), crra_scale hne ht0 (hqc n),
        e1, hσ]
      ring
    have hT := Real.rpow_pos_of_pos ht0 (1 - W.σ i)
    filter_upwards [h.best j q (hlim (inv_pos.2 ht0) hx' _ hp) hqp (ε / t ^ (1 - W.σ i)) (div_pos hε hT)]
      with N hN
    have h1 := mul_le_mul_of_nonneg_left hN hT.le
    rw [mul_add, mul_div_cancel₀ _ hT.ne'] at h1
    have h2 := hval q hqp N
    have h3 := hval (a j) (h.pos j) N
    rw [hback] at h2
    show valN (W.at c z (W.y c z)) 0 i p N ≤ valN (W.at c z (W.y c z)) 0 i (fun m => t * a j m) N + ε
    rw [h2, h3]
    linarith
  rw [key]

/-- **Two owners who never work and are alike keep their ratio for ever (PROVED).** -/
theorem idle_ratio (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (h : W.VoteEq c z a) {i j : I}
    (hi : W.ℓ i = 0) (hj : W.ℓ j = 0) (hβ : W.P.β i = W.P.β j) (hσ : W.σ i = W.σ j) (n : IHist S) :
    a i n * W.x0 j = a j n * W.x0 i := by
  have hxi : 0 < W.x0 i := (b.able i).resolve_left (by rw [hi]; exact lt_irrefl _)
  have hxj : 0 < W.x0 j := (b.able j).resolve_left (by rw [hj]; exact lt_irrefl _)
  rw [scaled_ratio b ho h (div_pos hxi hxj) (by rw [hi, hj, mul_zero])
    (div_mul_cancel₀ _ hxj.ne').symm hβ hσ n]
  field_simp

/-- **NEGATIVE: no vote helps the smaller of two (PROVED).** Two owners who never work
and are alike, one with less claims at the start. In no vote equilibrium, at no
node, does the smaller one hold as much as the other. -/
theorem no_vote_helps_NEGATIVE (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) {i j : I}
    (hi : W.ℓ i = 0) (hj : W.ℓ j = 0) (hβ : W.P.β i = W.P.β j) (hσ : W.σ i = W.σ j)
    (hx : W.x0 i < W.x0 j) : ¬ ∃ c z a, W.VoteEq c z a ∧ ∃ n, 0 < a j n ∧ a j n ≤ a i n := by
  rintro ⟨c, z, a, h, n, h0, h1⟩
  have h2 := idle_ratio b ho h hi hj hβ hσ n
  have hxj : 0 < W.x0 j := (b.able j).resolve_left (by rw [hj]; exact lt_irrefl _)
  nlinarith [mul_le_mul_of_nonneg_right h1 hxj.le]

end Idle

/-! ## A less patient owner, with a certain future -/

section Line

/-- The node at date `t` when only one shock is possible. -/
def at' (t : ℕ) : IHist Unit := ⟨t, fun _ => ()⟩

theorem at_eq (n : IHist Unit) : n = at' n.1 := by
  obtain ⟨t, h⟩ := n; unfold at'; congr

theorem par_zero : (itree Unit).par (at' 0) = none := by
  rcases hp : (itree Unit).par (at' 0) with _ | m
  · rfl
  · have := (itree Unit).rank_par _ _ hp
    exact absurd this (Nat.succ_ne_zero _).symm

theorem at_succ (t : ℕ) : ich (at' t) () = at' (t + 1) := at_eq _

theorem par_succ (t : ℕ) : (itree Unit).par (at' (t + 1)) = some (at' t) := by
  rw [← at_succ]; exact ipar_ich _ _

theorem dsum_line (N : ℕ) (f : IHist Unit → ℝ) : dsum N f = ∑ t ∈ range N, f (at' t) :=
  sum_congr rfl fun t _ => by
    rw [Fintype.sum_unique]; exact congrArg f (at_eq _)

variable {W : VInf Unit I κ J} [W.Plain] {lbar c : ℝ} {k : ℕ} {z : Plan (IHist Unit)} {a : I → IHist Unit → ℝ}

omit [W.Plain] in
theorem ain_zero (j : I) (p : IHist Unit → ℝ) : ain (W.house c) j p (at' 0) = W.x0 j * W.P.K0 := by
  unfold ain
  show (match (itree Unit).par (at' 0) with
    | none => W.x0 j * W.P.K0
    | some m => p m) = _
  rw [par_zero]

omit [W.Plain] in
theorem ain_succ (j : I) (p : IHist Unit → ℝ) (t : ℕ) :
    ain (W.house c) j p (at' (t + 1)) = p (at' t) := by
  unfold ain
  show (match (itree Unit).par (at' (t + 1)) with
    | none => W.x0 j * W.P.K0
    | some m => p m) = _
  rw [par_succ]

omit [W.Plain] in
theorem chance_one (ho : InfOK W lbar k) (t : ℕ) : W.pr (at' t) = 1 := by
  induction t with
  | zero => exact ho.pr_root _
  | succ t ih =>
    have := ho.pr_sum (at' t)
    rw [Fintype.sum_unique, ih] at this
    rw [← this]; exact congrArg W.pr (at_succ t).symm

/-- What a household consumes at date `t`, net of the cost of its work. -/
noncomputable def eat (W : VInf Unit I κ J) (c : ℝ) (z : Plan (IHist Unit)) (a : I → IHist Unit → ℝ)
    (j : I) (t : ℕ) : ℝ := cN (W.house c) (W.r c z) (W.y c z) j (a j) (at' t)

theorem eat_succ {j : I} (hj : W.ℓ j = 0) (t : ℕ) :
    eat W c z a j (t + 1) = W.r c z (at' (t + 1)) * a j (at' t) - a j (at' (t + 1)) := by
  unfold eat cN
  rw [ain_succ]
  have : W.y c z j (at' (t + 1)) = 0 := by
    rw [VInf.Plain.y, hj, zero_mul]
  rw [this, add_zero]

/-- An owner who never works always carries claims, and the return on them is above
zero. -/
theorem owner_carries (h : W.VoteEq c z a) {j : I} (hj : W.ℓ j = 0) (t : ℕ) :
    0 < a j (at' t) ∧ 0 < W.r c z (at' (t + 1)) := by
  have h1 : 0 < eat W c z a j (t + 1) := h.pos j _
  rw [eat_succ hj] at h1
  have h2 := (h.limits j (at' (t + 1))).1
  have h3 := (h.limits j (at' t)).1
  have h4 : 0 < W.r c z (at' (t + 1)) * a j (at' t) := by linarith
  have h5 : 0 < a j (at' t) := h3.lt_of_ne fun e => by rw [← e, mul_zero] at h4; exact lt_irrefl _ h4
  exact ⟨h5, pos_of_mul_pos_left h4 h3⟩

/-- **A plan nothing beats, at given returns and incomes.** It keeps the limits,
consumes a positive amount and catches up with every rival plan. Nothing is said
about where the returns and incomes come from. -/
structure BestP (W : VInf Unit I κ J) (c : ℝ) (r : IHist Unit → ℝ) (y : I → IHist Unit → ℝ)
    (j : I) (p : IHist Unit → ℝ) : Prop where
  limits : Limits (W.house c) j p
  pos : ∀ n, 0 < cN (W.house c) r y j p n
  best : ∀ b, Limits (W.house c) j b → (∀ n, 0 < cN (W.house c) r y j b n) → ∀ ε > 0,
    ∀ᶠ N in atTop, valN (atNum (W.house c) r y) 0 j b N ≤ valN (atNum (W.house c) r y) 0 j p N + ε

/-- What a plan consumes at date `t`. -/
noncomputable def eatP (W : VInf Unit I κ J) (c : ℝ) (r : IHist Unit → ℝ) (y : I → IHist Unit → ℝ)
    (j : I) (p : IHist Unit → ℝ) (t : ℕ) : ℝ := cN (W.house c) r y j p (at' t)

omit [W.Plain] in
theorem bestP_of_vote (h : W.VoteEq c z a) (j : I) : BestP W c (W.r c z) (W.y c z) j (a j) :=
  ⟨h.limits j, h.pos j, h.best j⟩

section Plan

variable {r : IHist Unit → ℝ} {y : I → IHist Unit → ℝ} {j : I} {p : IHist Unit → ℝ}

/-- The value of moving `x` from date `t` to the next, at the return `r`. -/
noncomputable def moveP (W : VInf Unit I κ J) (c : ℝ) (r : IHist Unit → ℝ)
    (y : I → IHist Unit → ℝ) (j : I) (p : IHist Unit → ℝ) (t : ℕ) (x : ℝ) : ℝ :=
  W.P.β j ^ t * crraUtility (W.σ j) (eatP W c r y j p t - x)
    + W.P.β j ^ (t + 1) * crraUtility (W.σ j) (eatP W c r y j p (t + 1) + r (at' (t + 1)) * x)

omit [W.Plain] in
/-- **No small move that leaves the claims at zero or more is worth making (PROVED).** -/
theorem plan_move (ho : InfOK W lbar k) (hk : ∀ n, W.kap n = 1)
    (h : BestP W c r y j p) (t : ℕ) :
    ∀ᶠ x in 𝓝 (0 : ℝ), 0 ≤ p (at' t) + x → moveP W c r y j p t x ≤ moveP W c r y j p t 0 := by
  set R := r (at' (t + 1)) with hrdef
  have hc0 : 0 < eatP W c r y j p t := h.pos _
  have hc1 : 0 < eatP W c r y j p (t + 1) := h.pos _
  set g : ℝ → ℝ := moveP W c r y j p t with hg
  have hev : ∀ᶠ x : ℝ in 𝓝 0, 0 < eatP W c r y j p t - x ∧ 0 < eatP W c r y j p (t + 1) + R * x := by
    have e1 : Continuous fun x : ℝ => eatP W c r y j p t - x := by fun_prop
    have e2 : Continuous fun x : ℝ => eatP W c r y j p (t + 1) + R * x := by fun_prop
    refine ((e1.tendsto 0).eventually_const_lt (by simpa using hc0)).and
      ((e2.tendsto 0).eventually_const_lt (by simpa using hc1))
  filter_upwards [hev] with x ⟨h1, h2⟩ h3
  set q' : IHist Unit → ℝ := Function.update p (at' t) (p (at' t) + x) with hp
  have hneq : ∀ s, s ≠ t → at' s ≠ at' t := fun s hs e => hs (congrArg Sigma.fst e)
  have hpt : q' (at' t) = p (at' t) + x := Function.update_self _ _ _
  have hps : ∀ s, s ≠ t → q' (at' s) = p (at' s) := fun s hs => Function.update_of_ne (hneq s hs) _ _
  have hcp : ∀ s, cN (W.house c) r y j q' (at' s)
      = eatP W c r y j p s + (if s = t then -x else 0) + if s = t + 1 then R * x else 0 := fun s => by
    unfold eatP cN
    rcases s with _ | s
    · rw [ain_zero, ain_zero]
      by_cases h0 : 0 = t
      · subst h0; rw [hpt]; simp; ring
      · rw [hps 0 h0, ite_eq_right h0, ite_eq_right (by omega)]; ring
    · rw [ain_succ, ain_succ]
      by_cases h0 : s = t
      · subst h0
        rw [hpt, hps (s + 1) (by omega), ite_eq_right (by omega), ite_eq_left rfl]; ring
      · rw [hps s h0, ite_eq_right (fun h => h0 (by omega) : ¬ s + 1 = t + 1)]
        by_cases h1 : s + 1 = t
        · rw [h1, hpt, ite_eq_left rfl]; ring
        · rw [hps (s + 1) h1, ite_eq_right h1]; ring
  have hlim : Limits (W.house c) j q' := fun n => by
    rw [at_eq n]
    refine ⟨?_, fun h0 => absurd ((hk _).symm.trans h0) one_ne_zero⟩
    by_cases hn : n.1 = t
    · rw [hn, hpt]; exact h3
    · rw [hps _ hn]; exact (h.limits _).1
  have hpos : ∀ n, 0 < cN (W.house c) r y j q' n := fun n => by
    rw [at_eq n, hcp]
    by_cases hn : n.1 = t
    · rw [hn, ite_eq_left rfl, ite_eq_right (by omega)]; linarith
    · rw [ite_eq_right hn]
      by_cases hn1 : n.1 = t + 1
      · rw [hn1, ite_eq_left rfl]; linarith
      · rw [ite_eq_right hn1, add_zero, add_zero]; exact h.pos _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨N, hN, hNt⟩ := ((h.best q' hlim hpos ε hε).and (eventually_gt_atTop (t + 1))).exists
  have hval : ∀ q, (∀ n, 0 < cN (W.house c) r y j q n) →
      valN (atNum (W.house c) r y) 0 j q N = ∑ s ∈ range N, W.P.β j ^ s
        * crraUtility (W.σ j) (cN (W.house c) r y j q (at' s)) := fun q hq => by
    unfold valN
    rw [dsum_line]
    refine sum_congr rfl fun s _ => ?_
    show W.P.β j ^ s * W.pr (at' s) * crraE (W.σ j) (cN (W.house c) r y j q (at' s)) = _
    rw [chance_one ho, mul_one, crraE_eq (hq _)]
  rw [hval q' hpos, hval p (h.pos)] at hN
  have hd : ∑ s ∈ range N, W.P.β j ^ s
        * crraUtility (W.σ j) (cN (W.house c) r y j q' (at' s))
      - ∑ s ∈ range N, W.P.β j ^ s
        * crraUtility (W.σ j) (cN (W.house c) r y j p (at' s)) = g x - g 0 := by
    rw [← sum_sub_distrib]
    have hz : ∀ s ∈ range N, s ∉ ({t, t + 1} : Finset ℕ) → W.P.β j ^ s
        * crraUtility (W.σ j) (cN (W.house c) r y j q' (at' s)) - W.P.β j ^ s
        * crraUtility (W.σ j) (cN (W.house c) r y j p (at' s)) = 0 := by
      intro s _ hs
      simp only [mem_insert, mem_singleton, not_or] at hs
      rw [hcp, ite_eq_right hs.1, ite_eq_right hs.2, add_zero, add_zero]
      exact sub_self _
    rw [← sum_subset (s₁ := {t, t + 1}) (fun s hs => by
      simp only [mem_insert, mem_singleton] at hs
      exact mem_range.2 (by omega)) hz, sum_pair (by omega), hcp, hcp, hg]
    unfold moveP
    simp only [ite_true, Nat.succ_ne_self, ite_false, add_zero, sub_zero, mul_zero,
      show ¬ t = t + 1 by omega]
    show _ * crraUtility _ (eatP W c r y j p t + -x) - _ * crraUtility _ (eatP W c r y j p t)
      + (_ * crraUtility _ (eatP W c r y j p (t + 1) + R * x) - _ * crraUtility _ (eatP W c r y j p (t + 1))) = _
    rw [← sub_eq_add_neg]; ring
  linarith

omit [W.Plain] in
/-- The slope of the value of a move at zero. -/
theorem plan_slope (hσ : 1 < W.σ j) (h : BestP W c r y j p) (t : ℕ) :
    HasDerivAt (moveP W c r y j p t) (W.P.β j ^ t * (W.P.β j * r (at' (t + 1))
      * eatP W c r y j p (t + 1) ^ (-W.σ j) - eatP W c r y j p t ^ (-W.σ j))) 0 := by
  have hne : W.σ j ≠ 1 := by linarith
  set R := r (at' (t + 1)) with hrdef
  have hc0 : 0 < eatP W c r y j p t := h.pos _
  have hc1 : 0 < eatP W c r y j p (t + 1) := h.pos _
  have e1 : HasDerivAt (fun x : ℝ => eatP W c r y j p t - x) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_sub (eatP W c r y j p t)
  have e2 : HasDerivAt (fun x : ℝ => eatP W c r y j p (t + 1) + R * x) R 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul R).const_add (eatP W c r y j p (t + 1))
  have f1 := CompleteLoopTreeRange.crra_deriv hne (x := eatP W c r y j p t - 0) (by simpa using hc0)
  have f2 := CompleteLoopTreeRange.crra_deriv hne (x := eatP W c r y j p (t + 1) + R * 0)
    (by simpa using hc1)
  have f3 : HasDerivAt (moveP W c r y j p t) _ 0 :=
    ((f1.comp (0 : ℝ) e1).const_mul (W.P.β j ^ t)).add
      ((f2.comp (0 : ℝ) e2).const_mul (W.P.β j ^ (t + 1)))
  rw [sub_zero, mul_zero, add_zero] at f3
  convert f3 using 1
  rw [pow_succ]; ring

omit [W.Plain] in
/-- **Saving at the margin (PROVED).** With financing open, a household that carries
claims at date `t` values a unit there as it values its return at the next. -/
theorem plan_euler (hβ : 0 < W.P.β j) (hσ : 1 < W.σ j) (ho : InfOK W lbar k) (hk : ∀ n, W.kap n = 1)
    (h : BestP W c r y j p) {t : ℕ} (ha : 0 < p (at' t)) :
    eatP W c r y j p t ^ (-W.σ j)
      = W.P.β j * r (at' (t + 1)) * eatP W c r y j p (t + 1) ^ (-W.σ j) := by
  have hmax : IsLocalMax (moveP W c r y j p t) 0 := by
    have e3 : Continuous fun x : ℝ => p (at' t) + x := by fun_prop
    filter_upwards [plan_move ho hk h t,
      (e3.tendsto 0).eventually_const_lt (by simpa using ha)] with x hx h3
    exact hx h3.le
  have h0 := hmax.hasDerivAt_eq_zero (plan_slope hσ h t)
  have := (mul_eq_zero.1 h0).resolve_left (pow_pos (hβ) t).ne'
  linarith

omit [W.Plain] in
/-- **Saving is never worth less than it gives (PROVED).** With financing open, every
household values a unit at date `t` at least as it values its return at the next,
whether or not it carries claims. -/
theorem plan_euler_ge (hβ : 0 < W.P.β j) (hσ : 1 < W.σ j) (ho : InfOK W lbar k) (hk : ∀ n, W.kap n = 1)
    (h : BestP W c r y j p) (t : ℕ) :
    W.P.β j * r (at' (t + 1)) * eatP W c r y j p (t + 1) ^ (-W.σ j)
      ≤ eatP W c r y j p t ^ (-W.σ j) := by
  by_contra hlt
  push Not at hlt
  have hs := mul_pos (pow_pos (hβ) t) (sub_pos.2 hlt)
  have h1 := (plan_slope hσ h t).hasDerivWithinAt (s := Set.Ioi 0)
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at h1
  have h2 := h1.eventually_const_lt hs
  have h3 := (plan_move ho hk h t).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨x, h4, h5, h6⟩ := (h2.and (h3.and self_mem_nhdsWithin)).exists
  have hx : 0 < x := h6
  have h7 := h5 (add_nonneg (h.limits _).1 hx.le)
  rw [slope_def_field, sub_zero] at h4
  exact absurd h4 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) hx.le))

end Plan

/-- The value of moving `x` from date `t` to the next, at the return `r`. -/
noncomputable def moveVal (W : VInf Unit I κ J) (c : ℝ) (z : Plan (IHist Unit))
    (a : I → IHist Unit → ℝ) (j : I) (t : ℕ) (x : ℝ) : ℝ :=
  W.P.β j ^ t * crraUtility (W.σ j) (eat W c z a j t - x)
    + W.P.β j ^ (t + 1) * crraUtility (W.σ j) (eat W c z a j (t + 1) + W.r c z (at' (t + 1)) * x)

omit [W.Plain] in
/-- **No small move that leaves the claims at zero or more is worth making (PROVED).** -/
theorem move_worthless (ho : InfOK W lbar k) (hk : ∀ n, W.kap n = 1)
    (h : W.VoteEq c z a) (j : I) (t : ℕ) :
    ∀ᶠ x in 𝓝 (0 : ℝ), 0 ≤ a j (at' t) + x → moveVal W c z a j t x ≤ moveVal W c z a j t 0 :=
  plan_move ho hk (bestP_of_vote h j) t

omit [W.Plain] in
/-- The slope of the value of a move at zero. -/
theorem move_slope (b : VoteBase W.toVData lbar) (h : W.VoteEq c z a) (j : I) (t : ℕ) :
    HasDerivAt (moveVal W c z a j t) (W.P.β j ^ t * (W.P.β j * W.r c z (at' (t + 1))
      * eat W c z a j (t + 1) ^ (-W.σ j) - eat W c z a j t ^ (-W.σ j))) 0 :=
  plan_slope (b.σ_gt_one j) (bestP_of_vote h j) t

omit [W.Plain] in
/-- **Saving at the margin (PROVED).** With financing open, a household that carries
claims at date `t` values a unit there as it values its return at the next. -/
theorem euler_line (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (hk : ∀ n, W.kap n = 1)
    (h : W.VoteEq c z a) {j : I} {t : ℕ} (ha : 0 < a j (at' t)) :
    eat W c z a j t ^ (-W.σ j)
      = W.P.β j * W.r c z (at' (t + 1)) * eat W c z a j (t + 1) ^ (-W.σ j) :=
  plan_euler (b.reg.β_pos j) (b.σ_gt_one j) ho hk (bestP_of_vote h j) ha

omit [W.Plain] in
/-- **Saving is never worth less than it gives (PROVED).** With financing open, every
household values a unit at date `t` at least as it values its return at the next,
whether or not it carries claims. -/
theorem euler_ge (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (hk : ∀ n, W.kap n = 1)
    (h : W.VoteEq c z a) (j : I) (t : ℕ) :
    W.P.β j * W.r c z (at' (t + 1)) * eat W c z a j (t + 1) ^ (-W.σ j)
      ≤ eat W c z a j t ^ (-W.σ j) :=
  plan_euler_ge (b.reg.β_pos j) (b.σ_gt_one j) ho hk (bestP_of_vote h j) t

/-- The return on a unit held from the first date to date `t`. -/
noncomputable def grow (W : VInf Unit I κ J) (c : ℝ) (z : Plan (IHist Unit)) (t : ℕ) : ℝ :=
  ∏ s ∈ range t, W.r c z (at' (s + 1))

theorem grow_pos (h : W.VoteEq c z a) {j : I} (hj : W.ℓ j = 0) (t : ℕ) : 0 < grow W c z t :=
  prod_pos fun s _ => (owner_carries h hj s).2

omit [W.Plain] in
theorem grow_succ (t : ℕ) : grow W c z (t + 1) = grow W c z t * W.r c z (at' (t + 1)) :=
  prod_range_succ _ _

/-- What claims are worth: later consumption, and what is still held. -/
theorem claims_sum (h : W.VoteEq c z a) {j : I} (hj : W.ℓ j = 0) (t d : ℕ) :
    a j (at' t) / grow W c z t
      = ∑ s ∈ range d, eat W c z a j (t + s + 1) / grow W c z (t + s + 1)
        + a j (at' (t + d)) / grow W c z (t + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [ih, sum_range_succ, add_assoc]
    congr 1
    have h1 := grow_pos h hj (t + d)
    have h2 := (owner_carries h hj (t + d)).2
    rw [show t + (d + 1) = t + d + 1 by omega, eat_succ hj, grow_succ, ← add_div, sub_add_cancel,
      mul_comm (grow W c z (t + d)), mul_div_mul_left _ _ h2.ne']

/-- **An owner leaves nothing over (PROVED).** Held claims, discounted at the returns,
come below any level. Otherwise it could eat the rest at once and change nothing
later. -/
theorem nothing_over (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (hk : ∀ n, W.kap n = 1)
    (h : W.VoteEq c z a) {j : I} (hj : W.ℓ j = 0) {η : ℝ} (hη : 0 < η) (t0 : ℕ) :
    ∃ t, t0 ≤ t ∧ a j (at' t) / grow W c z t < η := by
  by_contra hcon
  push Not at hcon
  have hall : ∀ t, η * grow W c z t ≤ a j (at' t) := fun t => by
    have h1 : a j (at' (max t t0)) / grow W c z (max t t0) ≤ a j (at' t) / grow W c z t := by
      have h2 := claims_sum h hj t (max t t0 - t)
      rw [show t + (max t t0 - t) = max t t0 by omega] at h2
      rw [h2]
      exact le_add_of_nonneg_left (sum_nonneg fun s _ =>
        (div_pos (h.pos j _) (grow_pos h hj _)).le)
    have h3 := (hcon _ (le_max_right t t0)).trans h1
    rwa [le_div_iff₀ (grow_pos h hj t)] at h3
  set p : IHist Unit → ℝ := fun n => a j n - η * grow W c z n.1 with hp
  have hc0 : cN (W.house c) (W.r c z) (W.y c z) j p (at' 0) = eat W c z a j 0 + η := by
    unfold eat cN
    rw [ain_zero, ain_zero, hp]
    show _ - (_ - η * grow W c z 0) = _
    unfold grow; simp; ring
  have hcs : ∀ t, cN (W.house c) (W.r c z) (W.y c z) j p (at' (t + 1)) = eat W c z a j (t + 1) := by
    intro t
    unfold eat cN
    rw [ain_succ, ain_succ, hp]
    show _ * (_ - η * grow W c z t) + _ - (_ - η * grow W c z (t + 1)) = _
    rw [grow_succ]; ring
  have hlim : Limits (W.house c) j p := fun n => by
    rw [at_eq n]
    exact ⟨sub_nonneg.2 (hall _), fun h0 => absurd ((hk _).symm.trans h0) one_ne_zero⟩
  have hpos : ∀ n, 0 < cN (W.house c) (W.r c z) (W.y c z) j p n := fun n => by
    rw [at_eq n]
    rcases n.1 with _ | t
    · rw [hc0]; exact add_pos (h.pos j _) hη
    · rw [hcs]; exact h.pos j _
  have hσ := b.σ_gt_one j
  have he : 0 < eat W c z a j 0 := h.pos j _
  have hgain : crraUtility (W.σ j) (eat W c z a j 0) < crraUtility (W.σ j) (eat W c z a j 0 + η) := by
    obtain ⟨h3, h4⟩ := crra_supergradient_general (by linarith) (by linarith : W.σ j ≠ 1)
      (add_pos he hη)
    have h5 := h4 _ he
    nlinarith
  set d := crraUtility (W.σ j) (eat W c z a j 0 + η) - crraUtility (W.σ j) (eat W c z a j 0) with hd
  have hd0 : 0 < d := sub_pos.2 hgain
  obtain ⟨N, hN, hN0⟩ := ((h.best j p hlim hpos (d / 2) (by linarith)).and
    (eventually_gt_atTop 0)).exists
  obtain ⟨N, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  unfold valN at hN
  rw [dsum_line, dsum_line, sum_range_succ', sum_range_succ'] at hN
  have e0 : ∀ q, 0 < cN (W.house c) (W.r c z) (W.y c z) j q (at' 0) →
      (W.at c z (W.y c z)).π j (at' 0) * (W.at c z (W.y c z)).u j
        (cnsA (W.at c z (W.y c z)) 0 j q (at' 0))
      = crraUtility (W.σ j) (cN (W.house c) (W.r c z) (W.y c z) j q (at' 0)) := fun q hq => by
    show W.P.β j ^ 0 * W.pr (at' 0) * crraE (W.σ j) (cN (W.house c) (W.r c z) (W.y c z) j q (at' 0)) = _
    rw [chance_one ho, crraE_eq hq]; ring
  have es : ∀ s, (W.at c z (W.y c z)).π j (at' (s + 1)) * (W.at c z (W.y c z)).u j
        (cnsA (W.at c z (W.y c z)) 0 j p (at' (s + 1)))
      = (W.at c z (W.y c z)).π j (at' (s + 1)) * (W.at c z (W.y c z)).u j
        (cnsA (W.at c z (W.y c z)) 0 j (a j) (at' (s + 1))) := fun s => by
    show _ * (W.at c z (W.y c z)).u j (cN (W.house c) (W.r c z) (W.y c z) j p (at' (s + 1))) = _
    rw [hcs]; rfl
  rw [e0 p (hpos _), e0 (a j) (h.pos j _), hc0, sum_congr rfl fun s _ => es s] at hN
  have : cN (W.house c) (W.r c z) (W.y c z) j (a j) (at' 0) = eat W c z a j 0 := rfl
  rw [this] at hN
  linarith

/-- **The less patient owner's share goes to zero (PROVED).** A certain future with
financing always open. Two owners who never work have the same curvature, and `i`
is less patient than `j`. Then at every date the claims of `i` are at most
`q0 * θ ^ t` times those of `j`, with `θ = (β i / β j) ^ (1 / σ) < 1`, and the share
of `i` in all claims goes to zero. -/
theorem less_patient_vanishes (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hk : ∀ n, W.kap n = 1) (h : W.VoteEq c z a) {i j : I} (hi : W.ℓ i = 0) (hj : W.ℓ j = 0)
    (hσ : W.σ i = W.σ j) (hβ : W.P.β i < W.P.β j) :
    (W.P.β i / W.P.β j) ^ (1 / W.σ j) < 1 ∧
    (∀ t, a i (at' t) ≤ eat W c z a i 0 / eat W c z a j 0
      * ((W.P.β i / W.P.β j) ^ (1 / W.σ j)) ^ t * a j (at' t)) ∧
    Tendsto (fun t => a i (at' t) / z (at' t) 0) atTop (𝓝 0) := by
  have hβi := b.reg.β_pos i
  have hβj := b.reg.β_pos j
  have hσ1 := b.σ_gt_one j
  have hs0 : 0 < W.σ j := by linarith
  set θ := (W.P.β i / W.P.β j) ^ (1 / W.σ j) with hθ
  have hq : 0 < W.P.β i / W.P.β j := div_pos hβi hβj
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos hq _
  have hθ1 : θ < 1 := Real.rpow_lt_one hq.le ((div_lt_one hβj).2 hβ) (by positivity)
  have hei : ∀ t, 0 < eat W c z a i t := fun t => h.pos i _
  have hej : ∀ t, 0 < eat W c z a j t := fun t => h.pos j _
  -- the ratio of consumption falls by `θ` at each date
  have hstep : ∀ t, eat W c z a i (t + 1) / eat W c z a j (t + 1)
      = θ * (eat W c z a i t / eat W c z a j t) := fun t => by
    have e1 := euler_line b ho hk h (owner_carries h hi t).1
    have e2 := euler_line b ho hk h (owner_carries h hj t).1
    rw [hσ] at e1
    have hr := (owner_carries h hj t).2
    have p1 := div_pos (hei (t + 1)) (hej (t + 1))
    have p0 := div_pos (hei t) (hej t)
    have e3 : (eat W c z a i t / eat W c z a j t) ^ (-W.σ j)
        = W.P.β i / W.P.β j * (eat W c z a i (t + 1) / eat W c z a j (t + 1)) ^ (-W.σ j) := by
      rw [Real.div_rpow (hei t).le (hej t).le, Real.div_rpow (hei _).le (hej _).le, e1, e2]
      have := Real.rpow_pos_of_pos (hej (t + 1)) (-W.σ j)
      field_simp
    have e4 : (θ * (eat W c z a i t / eat W c z a j t)) ^ (-W.σ j)
        = (eat W c z a i (t + 1) / eat W c z a j (t + 1)) ^ (-W.σ j) := by
      rw [Real.mul_rpow hθ0.le p0.le, e3, hθ, ← Real.rpow_mul hq.le,
        show 1 / W.σ j * -W.σ j = -1 by field_simp, Real.rpow_neg_one, ← mul_assoc,
        inv_mul_cancel₀ hq.ne', one_mul]
    have e5 : ((θ * (eat W c z a i t / eat W c z a j t)) ^ (-W.σ j)) ^ (-W.σ j)⁻¹
        = ((eat W c z a i (t + 1) / eat W c z a j (t + 1)) ^ (-W.σ j)) ^ (-W.σ j)⁻¹ := by rw [e4]
    rw [Real.rpow_rpow_inv (mul_pos hθ0 p0).le (by linarith), Real.rpow_rpow_inv p1.le (by linarith)] at e5
    exact e5.symm
  have hratio : ∀ t, eat W c z a i t / eat W c z a j t
      = eat W c z a i 0 / eat W c z a j 0 * θ ^ t := fun t => by
    induction t with
    | zero => simp
    | succ t ih => rw [hstep, ih, pow_succ]; ring
  have hanti : ∀ t s, eat W c z a i (t + s) ≤ eat W c z a i t / eat W c z a j t * eat W c z a j (t + s) :=
    fun t s => by
      rw [← div_le_iff₀ (hej _), hratio, hratio t, pow_add]
      have h1 := mul_pos (div_pos (hei 0) (hej 0)) (pow_pos hθ0 t)
      have h2 := pow_le_one₀ (n := s) hθ0.le hθ1.le
      nlinarith
  -- claims are later consumption, so their ratio is at most the ratio of consumption
  have hcl : ∀ t, a i (at' t) ≤ eat W c z a i t / eat W c z a j t * a j (at' t) := fun t => by
    have hg := grow_pos h hj t
    rw [← div_le_div_iff_of_pos_right hg, mul_div_assoc]
    refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨T, hT, hTη⟩ := nothing_over b ho hk h hi hη t
    have h1 := claims_sum h hi t (T - t)
    have h2 := claims_sum h hj t (T - t)
    rw [show t + (T - t) = T by omega] at h1 h2
    have h3 : 0 ≤ a j (at' T) / grow W c z T :=
      (div_pos (owner_carries h hj T).1 (grow_pos h hj T)).le
    have hq0 : 0 < eat W c z a i t / eat W c z a j t := div_pos (hei t) (hej t)
    have h4 : ∑ s ∈ range (T - t), eat W c z a i (t + s + 1) / grow W c z (t + s + 1)
        ≤ eat W c z a i t / eat W c z a j t
          * ∑ s ∈ range (T - t), eat W c z a j (t + s + 1) / grow W c z (t + s + 1) := by
      rw [mul_sum]
      refine sum_le_sum fun s _ => ?_
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hanti t (s + 1)) (grow_pos h hj _).le
    rw [h1, h2, mul_add]
    have h5 := mul_nonneg hq0.le h3
    linarith
  have hcl' : ∀ t, a i (at' t) ≤ eat W c z a i 0 / eat W c z a j 0 * θ ^ t * a j (at' t) := fun t => by
    rw [← hratio]; exact hcl t
  refine ⟨hθ1, hcl', ?_⟩
  have hz : ∀ t, a j (at' t) ≤ z (at' t) 0 := fun t => by
    rw [h.clear]
    exact single_le_sum (f := fun j => a j (at' t)) (fun j _ => (h.limits j _).1) (mem_univ j)
  have hz0 : ∀ t, 0 < z (at' t) 0 := fun t => (owner_carries h hj t).1.trans_le (hz t)
  have hlim : Tendsto (fun t => eat W c z a i 0 / eat W c z a j 0 * θ ^ t) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0.le hθ1).const_mul
      (eat W c z a i 0 / eat W c z a j 0)
  refine squeeze_zero (fun t => div_nonneg (h.limits i _).1 (hz0 t).le) (fun t => ?_) hlim
  rw [div_le_iff₀ (hz0 t)]
  exact (hcl' t).trans (mul_le_mul_of_nonneg_left (hz t)
    (mul_pos (div_pos (hei 0) (hej 0)) (pow_pos hθ0 t)).le)

end Line

/-! ## Witness -/

section Example

open CompleteLoopTreeRangeWitness CompleteLoopVoteTreeWitness CompleteLoopCapitalRange

/-- The yearly technology with four households: patience `0.94` for the worker and
the first two owners, and `0.90` for the third owner. -/
noncomputable def fourP : CanonicalPrimitives (Fin 4) (Fin 1) (Fin 1) where
  β := ![47 / 50, 47 / 50, 47 / 50, 9 / 10]
  A := scarceP.A
  α := scarceP.α
  γ := scarceP.γ
  δ := scarceP.δ
  lam := scarceP.lam
  Lbar := scarceP.Lbar
  K0 := scarceP.K0
  x0 := fun _ => 1 / 4
  q := scarceP.q
  a := scarceP.a
  cap := scarceP.cap
  retainedRate := scarceP.retainedRate
  floorRate := scarceP.floorRate

theorem fourP_regular : Regular fourP where
  β_pos := fun i => by fin_cases i <;> norm_num [fourP]
  A_pos := scarceP_regular.A_pos
  α_pos := scarceP_regular.α_pos
  α_lt_one := scarceP_regular.α_lt_one
  δ_le_one := scarceP_regular.δ_le_one
  K0_pos := scarceP_regular.K0_pos
  x0_pos := fun _ => by norm_num [fourP]
  x0_sum := by simp [fourP]
  Lbar_pos := scarceP_regular.Lbar_pos
  γ_pos := scarceP_regular.γ_pos
  γ_lt_one := scarceP_regular.γ_lt_one
  unitCost_pos := scarceP_regular.unitCost_pos
  cap_nonneg := scarceP_regular.cap_nonneg
  cap_pos := scarceP_regular.cap_pos

/-- One worker who starts with nothing, and three owners who never work: a small one
with a tenth of all claims, and two with the rest. The third is less patient. The
curvature is `3/2`. -/
noncomputable def fourD : VData (Fin 4) (Fin 1) (Fin 1) where
  P := fourP
  x0 := ![0, 1 / 10, 5 / 10, 4 / 10]
  σ := fun _ => 3 / 2
  ℓ := ![1, 0, 0, 0]
  prod := fixedL fourP
  work := fun _ _ _ => 0
  dc := 1 / 5
  bc := 100
  tlo := 0
  thi := 1
  rule := VotingRulesOnMenu.majorityRule

theorem fourD_base : VoteBase fourD (1 / 50) where
  reg := fourP_regular
  mreg := fixedL_reg fourP_regular (by norm_num [fourP, scarceP, ordP])
  top := fixedL_top fourP_regular (by norm_num [fourP, scarceP, ordP])
  β_lt_one := fun j => by fin_cases j <;> norm_num [fourD, fourP]
  σ_gt_one := fun _ => by norm_num [fourD]
  ℓ_nonneg := fun j => by fin_cases j <;> norm_num [fourD]
  ℓ_sum := by simp [fourD, Fin.sum_univ_four]
  δ_pos := by norm_num [fourD, fourP, scarceP, ordP]
  δ_lt_one := by norm_num [fourD, fourP, scarceP, ordP]
  lbar_nonneg := by norm_num
  tlo_nonneg := le_rfl
  tlo_le := by norm_num [fourD]
  thi_le_one := le_rfl
  cap_ok := by norm_num [fourD, fixedL, fourP, scarceP, ordP]
  wage_ok := by norm_num [fourD, fixedL, fourP, scarceP, ordP]
  x0_nonneg := fun j => by fin_cases j <;> norm_num [fourD]
  x0_sum := by norm_num [fourD, Fin.sum_univ_four]
  able := fun j => by fin_cases j <;> norm_num [fourD]
  work_nonneg := fun _ _ _ _ _ => le_rfl
  work_sum := fun C K _ _ => by
    show ∑ _j : Fin 4, (0 : ℝ) = (1 - fourP.α - fourP.γ - (1 - fourP.α - fourP.γ)) * _
    simp
  dc_nonneg := by norm_num [fourD]
  dc_lt_one := by norm_num [fourD]
  bc_pos := by norm_num [fourD]
  quota := le_rfl
  weights_cont := fun j => continuous_apply j

/-- The four households on the line of dates, with a levy of 1% and open financing. -/
noncomputable def fourW : VInf Unit (Fin 4) (Fin 1) (Fin 1) :=
  { fourD with lam := fun _ => 1 / 100, kap := fun _ => 1, pr := fun _ => 1 }

instance : fourW.Plain := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem fourW_ok : InfOK fourW (1 / 50) 0 where
  lam_nonneg := fun _ => by show (0 : ℝ) ≤ 1 / 100; norm_num
  lam_le := fun _ => by show (1 / 100 : ℝ) ≤ 1 / 50; norm_num
  open_or := fun _ => Or.inr rfl
  rows := fun n => by rw [row_eq]; simp [fourW]
  pr_pos := fun _ => one_pos
  pr_root := fun _ => rfl
  pr_sum := fun _ => by simp [fourW]

/-- Every owner is impatient enough to live from its claims. -/
theorem four_means (j : Fin 4) :
    0 < fourD.ℓ j ∨ fourD.P.β j * (1 - fourD.P.δ) ^ (1 - fourD.σ j) < 1 := by
  have hd : (1 : ℝ) - fourD.P.δ = 23 / 25 := by norm_num [fourD, fourP, scarceP, ordP]
  have hs : ∀ j, (1 : ℝ) - fourD.σ j = -(1 / 2) := fun j => by norm_num [fourD]
  -- `(23/25) ^ (-1/2)` is below `50/47`
  have h1 : (23 / 25 : ℝ) ^ (-(1 / 2) : ℝ) < 50 / 47 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, inv_lt_comm₀ (by positivity) (by norm_num)]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have h0 : (0 : ℝ) < (23 / 25 : ℝ) ^ (-(1 / 2) : ℝ) := by positivity
  rw [hd, hs]
  fin_cases j
  · left; norm_num [fourD]
  all_goals
    right
    norm_num [fourD, fourP] at h0 h1 ⊢
    linarith

/-- **Witness (PROVED).** The yearly economy with one worker and three owners who never
work has a vote equilibrium with no last date. The small owner holds a fifth of
what the second holds, at every date for ever. The share of the less patient owner
goes to zero. -/
theorem long_share_witness : ∃ (c : ℝ) (z : Plan (IHist Unit)) (a : Fin 4 → IHist Unit → ℝ),
    fourW.VoteEq c z a ∧ (∀ n, 0 < a 1 n ∧ a 2 n = 5 * a 1 n) ∧
      Tendsto (fun t => a 3 (at' t) / z (at' t) 0) atTop (𝓝 0) := by
  obtain ⟨m0, M, cT, ch, z, a, -, -, hv, -⟩ := vote_equilibrium_no_last_date (W := fourW)
    fourD_base fourW_ok four_means
  refine ⟨cT, z, a, hv, fun n => ⟨?_, ?_⟩, ?_⟩
  · rw [at_eq n]
    exact (owner_carries hv (show fourD.ℓ 1 = 0 by norm_num [fourD]) _).1
  · have h := idle_ratio fourD_base fourW_ok hv (i := 1) (j := 2) (by simp [fourW, fourD])
      (by simp [fourW, fourD]) (by simp [fourW, fourD, fourP]) rfl n
    have e1 : fourW.x0 1 = 1 / 10 := by simp [fourW, fourD]
    have e2 : fourW.x0 2 = 5 / 10 := by simp [fourW, fourD]
    rw [e1, e2] at h
    linarith
  · exact (less_patient_vanishes fourD_base fourW_ok (fun _ => rfl) hv (i := 3) (j := 2)
      (by simp [fourW, fourD]) (by simp [fourW, fourD]) rfl
      (by simp [fourW, fourD, fourP]; norm_num)).2.2

end Example

end CompleteLoopLongShare

#print axioms CompleteLoopLongShare.share_test
#print axioms CompleteLoopLongShare.crra_scale
#print axioms CompleteLoopLongShare.scaled_ratio
#print axioms CompleteLoopLongShare.idle_ratio
#print axioms CompleteLoopLongShare.no_vote_helps_NEGATIVE
#print axioms CompleteLoopLongShare.at_eq
#print axioms CompleteLoopLongShare.par_zero
#print axioms CompleteLoopLongShare.at_succ
#print axioms CompleteLoopLongShare.par_succ
#print axioms CompleteLoopLongShare.dsum_line
#print axioms CompleteLoopLongShare.ain_zero
#print axioms CompleteLoopLongShare.ain_succ
#print axioms CompleteLoopLongShare.chance_one
#print axioms CompleteLoopLongShare.eat_succ
#print axioms CompleteLoopLongShare.owner_carries
#print axioms CompleteLoopLongShare.bestP_of_vote
#print axioms CompleteLoopLongShare.plan_move
#print axioms CompleteLoopLongShare.plan_slope
#print axioms CompleteLoopLongShare.plan_euler
#print axioms CompleteLoopLongShare.plan_euler_ge
#print axioms CompleteLoopLongShare.move_worthless
#print axioms CompleteLoopLongShare.move_slope
#print axioms CompleteLoopLongShare.euler_line
#print axioms CompleteLoopLongShare.euler_ge
#print axioms CompleteLoopLongShare.grow_pos
#print axioms CompleteLoopLongShare.grow_succ
#print axioms CompleteLoopLongShare.claims_sum
#print axioms CompleteLoopLongShare.nothing_over
#print axioms CompleteLoopLongShare.less_patient_vanishes
#print axioms CompleteLoopLongShare.fourP_regular
#print axioms CompleteLoopLongShare.fourD_base
#print axioms CompleteLoopLongShare.fourW_ok
#print axioms CompleteLoopLongShare.four_means
#print axioms CompleteLoopLongShare.long_share_witness
