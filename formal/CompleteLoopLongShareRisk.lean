/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopDebtOverhang
import CompleteLoopGroupExit

/-!
# The less patient owner's part, with real risk

`CompleteLoopLongShare.less_patient_vanishes` needs a certain future with financing open. Here the
future may be risky, financing may shut, and votes and levies go on as in the core.

## PROVED

- `compare_after`: at any node, a plan that nothing beats is compared with a plan that differs only
  from that node on. This is the tool for the rest.
- `compare_meals`: the same for meals alone, whatever plan is behind them. Plans with loans use it.
- `spends`: `CompleteLoopDebtOverhang.spends` at any node, not only at the first. A household with a
  best plan uses at least the part `1 - thrift` of all it has there. Here `thrift = (β (1 - δ) ^ (1 - σ)) ^ (1 / σ)`. Wages, shocks and closures
  are allowed.
- `odds_fall`: two owners who never work, of the same curvature, one less patient. At every node where the
  more patient one could save more, what the other saves over what it uses is at most the part
  `(β i / β j) ^ (1 / σ)` of the same number for the more patient one.
- `less_patient_vanishes_risk`: so the less patient owner's claims over the other's fall at a fixed rate along
  **every** history, not only on average. After a date that serves all histories its part of all claims is below any
  given number.
- `equal_patience_keeps`: with equal patience the split between two such owners never moves, after any
  history. So the gap in patience cannot be dropped.
- `risk_witness`: yearly numbers, a cut with chance `1/4` after every history, one worker and three owners.

## What this says

Owners who never work cannot use risk to make up for less patience. They face the same returns, and a risk on
returns moves both plans in the same way.

## Limits

- Labour, the ballot's limits and the voting rule are the same at every node here (`VInf.Plain`).
- Both owners never work. A household with wages that carry a risk of their own may save against it. For
  that household see `CompleteLoopRiskRunsOut`: it comes back to holding no claims, and may earn them back.
- Both have the same curvature. Different curvature is not treated here.
- The more patient owner meets `β (1 - δ) ^ (1 - σ) < 1`.
-/

namespace CompleteLoopLongShareRisk

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopRationed
  CompleteLoopTree CompleteLoopTreeInf CompleteLoopVoteTreeHouse CompleteLoopVoteTree
  CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange CompleteLoopVoteNode CompleteLoopVoteTreeCut
  CompleteLoopNodeRange CompleteLoopConstitution CrraGeneralSigma
open CompleteLoopDebtOverhang (thrift BestAt)
open CompleteLoopAmendForever (subsum below_rank subsum_def)
open CompleteLoopTreeRangeInfinite (ich ipar_ich dat dat_mono dat_mul dat_p dsum_eq)

universe u

variable {S : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] {W : VInf S I κ J} {lbar c : ℝ} {k : ℕ}

/-! ## Numbers: what a first small step says -/

/-- Eating the part `θ` of the saving `s0` at once is no gain for any small `θ`. -/
theorem step_eat {σ c0 s0 Q : ℝ} (hσ : 1 < σ) (hc : 0 < c0)
    (hF : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ ((1 - θ) ^ (1 - σ) - 1) * Q
      + ((c0 + θ * s0) ^ (1 - σ) - c0 ^ (1 - σ))) : c0 ^ (-σ) * s0 ≤ Q := by
  have hD : HasDerivAt (fun θ : ℝ => ((1 - θ) ^ (1 - σ) - 1) * Q
      + ((c0 + θ * s0) ^ (1 - σ) - c0 ^ (1 - σ))) ((σ - 1) * (Q - c0 ^ (-σ) * s0)) 0 := by
    have e1 : HasDerivAt (fun θ : ℝ => (1 - θ) ^ (1 - σ)) (σ - 1) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).const_sub 1).rpow_const (p := 1 - σ) (Or.inl (by norm_num))
      refine this.congr_deriv ?_
      norm_num
    have e2 : HasDerivAt (fun θ : ℝ => (c0 + θ * s0) ^ (1 - σ)) (s0 * (1 - σ) * c0 ^ (-σ)) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).mul_const s0).const_add c0).rpow_const (p := 1 - σ)
        (Or.inl (by simpa using hc.ne'))
      refine this.congr_deriv ?_
      simp only [id, zero_mul, add_zero, one_mul]
      rw [show 1 - σ - 1 = -σ by ring]
    refine (((e1.sub_const 1).mul_const Q).add (e2.sub_const _)).congr_deriv ?_
    ring
  have hd0 : 0 ≤ (σ - 1) * (Q - c0 ^ (-σ) * s0) := by
    refine ge_of_tendsto hD.tendsto_slope_zero_right ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with θ hθ
    have := hF θ hθ
    simp only [zero_add, smul_eq_mul, sub_zero, Real.one_rpow, sub_self, zero_mul, add_zero]
    exact mul_nonneg (inv_nonneg.2 hθ.1.le) this
  linarith [nonneg_of_mul_nonneg_right hd0 (by linarith : 0 < σ - 1)]

/-- Saving more by the part `θ` is no gain for any small `θ`. -/
theorem step_save {σ c0 s0 T η : ℝ} (hσ : 1 < σ) (hc : 0 < c0) (hη : 0 < η)
    (hF : ∀ θ ∈ Set.Ioo (0 : ℝ) η, 0 ≤ ((1 + θ) ^ (1 - σ) - 1) * T
      + ((c0 - θ * s0) ^ (1 - σ) - c0 ^ (1 - σ))) : T ≤ c0 ^ (-σ) * s0 := by
  have hD : HasDerivAt (fun θ : ℝ => ((1 + θ) ^ (1 - σ) - 1) * T
      + ((c0 - θ * s0) ^ (1 - σ) - c0 ^ (1 - σ))) ((σ - 1) * (c0 ^ (-σ) * s0 - T)) 0 := by
    have e1 : HasDerivAt (fun θ : ℝ => (1 + θ) ^ (1 - σ)) (1 - σ) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).const_add 1).rpow_const (p := 1 - σ) (Or.inl (by norm_num))
      refine this.congr_deriv ?_
      norm_num
    have e2 : HasDerivAt (fun θ : ℝ => (c0 - θ * s0) ^ (1 - σ)) (-s0 * (1 - σ) * c0 ^ (-σ)) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).mul_const s0).const_sub c0).rpow_const (p := 1 - σ)
        (Or.inl (by simpa using hc.ne'))
      refine this.congr_deriv ?_
      simp only [id, zero_mul, sub_zero, one_mul]
      rw [show 1 - σ - 1 = -σ by ring]
    refine (((e1.sub_const 1).mul_const T).add (e2.sub_const _)).congr_deriv ?_
    ring
  have hd0 : 0 ≤ (σ - 1) * (c0 ^ (-σ) * s0 - T) := by
    refine ge_of_tendsto hD.tendsto_slope_zero_right ?_
    filter_upwards [Ioo_mem_nhdsGT hη] with θ hθ
    have := hF θ hθ
    simp only [zero_add, smul_eq_mul, sub_zero, Real.one_rpow, sub_self, zero_mul, add_zero]
    exact mul_nonneg (inv_nonneg.2 hθ.1.le) this
  linarith [nonneg_of_mul_nonneg_right hd0 (by linarith : 0 < σ - 1)]

/-! ## Plans that differ from one node on -/

theorem bestAt_of_vote [Fintype S] {z : Plan (IHist S)} {a : I → IHist S → ℝ} (h : W.VoteEq c z a)
    (j : I) : BestAt W c (W.r c z) (W.y c z) j (a j) := ⟨h.limits j, h.pos j, h.best j⟩

/-- `m` comes after `n`. -/
def After (n m : IHist S) : Prop := Below (itree S) n m ∧ m ≠ n

theorem after_par {n m : IHist S} (h : After n m) :
    ∃ i, (itree S).par m = some i ∧ (i = n ∨ After n i) := by
  obtain ⟨hb, hne⟩ := h
  cases hb with
  | refl => exact absurd rfl hne
  | step hb hp => exact ⟨_, hp, (em _).imp id fun h => ⟨hb, h⟩⟩

theorem after_lt {n m : IHist S} (h : After n m) : n.1 < m.1 :=
  (below_rank h.1).resolve_left h.2

theorem ain_par {j : I} {n m : IHist S} (h : (itree S).par m = some n) (a : IHist S → ℝ) :
    ain (W.house c) j a m = a n := by
  unfold ain; rw [show (W.house c).tr.par m = some n from h]

open Classical in
/-- The sum to depth `N` over what comes after `n`. -/
noncomputable def aft [Fintype S] (n : IHist S) (N : ℕ) (f : IHist S → ℝ) : ℝ :=
  dsum N fun m => if After n m then f m else 0

variable [Fintype S]

theorem aft_mono {n : IHist S} {N : ℕ} {f g : IHist S → ℝ} (h : ∀ m, After n m → f m ≤ g m) :
    aft n N f ≤ aft n N g := by
  classical
  refine dsum_mono' (fun m => ?_) N
  split_ifs with hm
  exacts [h m hm, le_rfl]

theorem aft_mul (n : IHist S) (N : ℕ) (a : ℝ) (f : IHist S → ℝ) :
    aft n N (fun m => a * f m) = a * aft n N f := by
  classical
  unfold aft
  rw [← dsum_cmul]
  exact dsum_congr fun m _ => by split_ifs <;> simp

theorem aft_grows {n : IHist S} {f : IHist S → ℝ} (h : ∀ m, 0 ≤ f m) : Monotone fun N => aft n N f := by
  classical
  exact dsum_mono fun m => by split_ifs; exacts [h m, le_rfl]

open Classical in
/-- A sum to a depth, in three parts: the node `n`, what comes after it, and the rest. -/
theorem dsum_parts {n : IHist S} {N : ℕ} (hN : n.1 < N) (f : IHist S → ℝ) :
    dsum N f = f n + aft n N f + dsum N fun m => if Below (itree S) n m then 0 else f m := by
  unfold aft
  have e := dsum_one hN (fun m => if m = n then f n else 0) fun m hm => ite_eq_right hm
  simp only [ite_true] at e
  rw [← e, ← CompleteLoopTreeGain.dsum_add, ← CompleteLoopTreeGain.dsum_add]
  refine dsum_congr fun m _ => ?_
  by_cases hm : m = n
  · subst hm
    rw [ite_eq_left rfl, ite_eq_right fun h : After m m => h.2 rfl, ite_eq_left Below.refl]; ring
  · by_cases hb : Below (itree S) n m
    · rw [ite_eq_right hm, ite_eq_left (show After n m from ⟨hb, hm⟩), ite_eq_left hb]; ring
    · rw [ite_eq_right hm, ite_eq_right fun h : After n m => hb h.1, ite_eq_right hb]; ring

/-- The chances after a node, discounted at `q`, add up to at most the part `q / (1 - q)` of the
node's own weight. -/
theorem aft_disc (ho : InfOK W lbar k) {q : ℝ} (hq1 : q < 1) (hq0 : 0 < q) (n : IHist S) (N : ℕ) :
    aft n N (fun m => q ^ m.1 * W.pr m) ≤ q ^ n.1 * W.pr n * (q / (1 - q)) := by
  classical
  have hf : ∀ m, 0 ≤ q ^ m.1 * W.pr m := fun m => (mul_pos (pow_pos hq0 _) (ho.pr_pos m)).le
  refine (aft_grows hf (Nat.le_add_right N (n.1 + 1))).trans ?_
  set M := N + (n.1 + 1)
  have hM : n.1 < M := by omega
  have h1 := CompleteLoopOutcomes.subsum_sharp (chance_of ho) hq1 n M
  have h2 : subsum n M (fun m => q ^ m.1 * W.pr m)
      = q ^ n.1 * W.pr n + aft n M fun m => q ^ m.1 * W.pr m := by
    have h5 := dsum_parts hM fun m => if Below (itree S) n m then q ^ m.1 * W.pr m else 0
    rw [ite_eq_left Below.refl] at h5
    have h6 : aft n M (fun m => if Below (itree S) n m then q ^ m.1 * W.pr m else 0)
        = aft n M fun m => q ^ m.1 * W.pr m := le_antisymm
      (aft_mono fun m hm => (ite_eq_left hm.1).le) (aft_mono fun m hm => (ite_eq_left hm.1).ge)
    have h7 : dsum M (fun m => if Below (itree S) n m then (0 : ℝ) else
        if Below (itree S) n m then q ^ m.1 * W.pr m else 0) = 0 := by
      unfold dsum
      exact sum_eq_zero fun t _ => sum_eq_zero fun v _ => by dsimp only; split_ifs <;> rfl
    rw [h6, h7, add_zero] at h5
    exact h5
  have h3 : 0 ≤ q ^ max M n.1 * W.pr n / (1 - q) :=
    div_nonneg (mul_pos (pow_pos hq0 _) (ho.pr_pos n)).le (by linarith)
  have h4 : q ^ n.1 * W.pr n / (1 - q) = q ^ n.1 * W.pr n + q ^ n.1 * W.pr n * (q / (1 - q)) := by
    have : 1 - q ≠ 0 := by linarith
    field_simp; ring
  show aft n M (fun m => q ^ m.1 * W.pr m) ≤ _
  linarith

/-- **Meals that agree except from `n` on (PROVED).** Take meals `x` that catch up with the meals `x'`, in losses.
Outside `n` and what comes after they are the same, and after `n` the meals `x'` are at least `low`. Then what `x`
has at `n` and after is no worse than what `x'` has, up to any small amount. -/
theorem compare_meals (ho : InfOK W lbar k) {j : I} (hβ : 0 < W.P.β j) (hσ : 1 < W.σ j) {x x' low : IHist S → ℝ}
    (n : IHist S) (hsame : ∀ m, ¬ Below (itree S) n m → x' m = x m)
    (hlow : ∀ m, After n m → 0 < low m ∧ low m ≤ x' m) {ε : ℝ}
    (hcat : ∀ᶠ N in atTop, dsum N (fun m => (W.house c).π j m * x m ^ (1 - W.σ j))
      ≤ dsum N (fun m => (W.house c).π j m * x' m ^ (1 - W.σ j)) + ε) :
    ∀ᶠ N in atTop, W.P.β j ^ n.1 * W.pr n * x n ^ (1 - W.σ j)
        + aft n N (fun m => W.P.β j ^ m.1 * W.pr m * x m ^ (1 - W.σ j))
      ≤ W.P.β j ^ n.1 * W.pr n * x' n ^ (1 - W.σ j)
        + aft n N (fun m => W.P.β j ^ m.1 * W.pr m * low m ^ (1 - W.σ j)) + ε := by
  classical
  have hπ : ∀ m, 0 < W.P.β j ^ m.1 * W.pr m := fun m => mul_pos (pow_pos hβ _) (ho.pr_pos m)
  filter_upwards [hcat, eventually_gt_atTop n.1] with N h1 hNn
  set P := fun m => W.P.β j ^ m.1 * W.pr m * x m ^ (1 - W.σ j) with hP
  set B := fun m => W.P.β j ^ m.1 * W.pr m * x' m ^ (1 - W.σ j) with hB
  set L := fun m => W.P.β j ^ m.1 * W.pr m * low m ^ (1 - W.σ j) with hL
  have h2 : dsum N P ≤ dsum N B + ε := h1
  rw [dsum_parts hNn P, dsum_parts hNn B] at h2
  have h3 : dsum N (fun m => if Below (itree S) n m then 0 else P m)
      = dsum N fun m => if Below (itree S) n m then 0 else B m := dsum_congr fun m _ => by
    split_ifs with hm
    · rfl
    · rw [hP, hB]; simp only; rw [hsame m hm]
  have h4 : aft n N B ≤ aft n N L := aft_mono fun m hm =>
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (hlow m hm).1 (hlow m hm).2 (by linarith))
      (hπ m).le
  show P n + aft n N P ≤ B n + aft n N L + ε
  linarith

/-- **Two plans that agree except from `n` on (PROVED).** Nothing beats `p`. The plan `b` is as `p` outside
`n` and what comes after, and after `n` it uses at least `low`. Then, in losses, what `p` has at `n` and
after is no worse than what `b` has, up to any small amount. -/
theorem compare_after (ho : InfOK W lbar k) {r : IHist S → ℝ} {y : I → IHist S → ℝ} {j : I}
    (hβ : 0 < W.P.β j) (hσ : 1 < W.σ j) {p b low : IHist S → ℝ} (h : BestAt W c r y j p) (n : IHist S)
    (hb : Limits (W.house c) j b) (hout : ∀ m, ¬ Below (itree S) n m → b m = p m)
    (hbn : 0 < cN (W.house c) r y j b n)
    (hlow : ∀ m, After n m → 0 < low m ∧ low m ≤ cN (W.house c) r y j b m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, W.P.β j ^ n.1 * W.pr n * cN (W.house c) r y j p n ^ (1 - W.σ j)
        + aft n N (fun m => W.P.β j ^ m.1 * W.pr m * cN (W.house c) r y j p m ^ (1 - W.σ j))
      ≤ W.P.β j ^ n.1 * W.pr n * cN (W.house c) r y j b n ^ (1 - W.σ j)
        + aft n N (fun m => W.P.β j ^ m.1 * W.pr m * low m ^ (1 - W.σ j)) + ε := by
  classical
  have hs : 0 < W.σ j - 1 := by linarith
  have hπ : ∀ m, 0 < W.P.β j ^ m.1 * W.pr m := fun m => mul_pos (pow_pos hβ _) (ho.pr_pos m)
  have hsame : ∀ m, ¬ Below (itree S) n m → cN (W.house c) r y j b m = cN (W.house c) r y j p m :=
    fun m hm => by
      unfold cN
      rw [hout m hm]
      congr 2
      rcases hp : (itree S).par m with _ | i
      · unfold ain; rw [show (W.house c).tr.par m = none from hp]
      · rw [ain_par hp, ain_par hp, hout i fun hi => hm (hi.step hp)]
  have hbp : ∀ m, 0 < cN (W.house c) r y j b m := fun m => by
    by_cases hm : Below (itree S) n m
    · by_cases he : m = n
      · rw [he]; exact hbn
      · exact (hlow m ⟨hm, he⟩).1.trans_le (hlow m ⟨hm, he⟩).2
    · rw [hsame m hm]; exact h.pos m
  refine compare_meals (c := c) ho hβ hσ n hsame hlow ?_
  filter_upwards [h.best b hb hbp (ε / (W.σ j - 1)) (div_pos hε hs)] with N hN
  rw [value_loss hσ hbp, value_loss hσ h.pos, ← add_div, div_le_div_iff_of_pos_right hs] at hN
  linarith

/-- The loss after `n` of the consumption `x`, at household `j`'s weights. -/
noncomputable def loss (W : VInf S I κ J) (j : I) (n : IHist S) (x : IHist S → ℝ) (N : ℕ) : ℝ :=
  aft n N fun m => W.P.β j ^ m.1 * W.pr m * x m ^ (1 - W.σ j)

theorem loss_grows (ho : InfOK W lbar k) {j : I} (hβ : 0 < W.P.β j) {n : IHist S} {x : IHist S → ℝ}
    (hx : ∀ m, 0 ≤ x m) : Monotone (loss W j n x) :=
  aft_grows fun m => mul_nonneg (mul_pos (pow_pos hβ _) (ho.pr_pos m)).le (Real.rpow_nonneg (hx m) _)

/-- Scaled consumption has a scaled loss. -/
theorem loss_scale {j : I} {n : IHist S} {x : IHist S → ℝ} (hx : ∀ m, 0 ≤ x m) {t : ℝ} (ht : 0 ≤ t)
    (N : ℕ) : loss W j n (fun m => t * x m) N = t ^ (1 - W.σ j) * loss W j n x N := by
  unfold loss
  rw [← aft_mul]
  congr 1
  funext m
  rw [Real.mul_rpow ht (hx m)]; ring

section Node

variable {r : IHist S → ℝ} {y : I → IHist S → ℝ} {j : I} {p : IHist S → ℝ}

open Classical in
/-- From `n` on, the plan `q` scaled by `t`. Elsewhere, `p`. -/
noncomputable def turn (n : IHist S) (t : ℝ) (q p : IHist S → ℝ) (m : IHist S) : ℝ :=
  if Below (itree S) n m then t * q m else p m

omit [Fintype S] in
theorem turn_in {n m : IHist S} (h : Below (itree S) n m) (t : ℝ) (q p : IHist S → ℝ) :
    turn n t q p m = t * q m := ite_eq_left h

omit [Fintype S] in
theorem turn_out {n m : IHist S} (h : ¬ Below (itree S) n m) (t : ℝ) (q p : IHist S → ℝ) :
    turn n t q p m = p m := ite_eq_right h

omit [Fintype S] in
theorem par_not_below {n i : IHist S} (h : (itree S).par n = some i) : ¬ Below (itree S) n i := fun hb => by
  have h1 : n.1 = i.1 + 1 := (itree S).rank_par _ _ h
  rcases below_rank hb with e | e
  · rw [e] at h1; omega
  · omega

omit [Fintype S] in
/-- What is brought in at `n` does not change. -/
theorem turn_ain {n : IHist S} (t : ℝ) (q : IHist S → ℝ) :
    ain (W.house c) j (turn n t q p) n = ain (W.house c) j p n := by
  rcases hp : (itree S).par n with _ | i
  · unfold ain; rw [show (W.house c).tr.par n = none from hp]
  · rw [ain_par hp, ain_par hp, turn_out (par_not_below hp)]

omit [Fintype S] in
/-- After `n` everything that comes from claims is scaled. -/
theorem turn_after {n m : IHist S} (h : After n m) (t : ℝ) (q : IHist S → ℝ) :
    ain (W.house c) j (turn n t q p) m = t * ain (W.house c) j q m := by
  obtain ⟨i, hp, hi⟩ := after_par h
  rw [ain_par hp, ain_par hp, turn_in (hi.elim (fun e => e ▸ Below.refl) fun e => e.1)]

omit [Fintype S] in
/-- The limits of the scaled plan. At `n` itself they have to be asked for. -/
theorem turn_limits {n : IHist S} {t : ℝ} (ht : 0 ≤ t) {q : IHist S → ℝ} (hq : ∀ m, 0 ≤ q m)
    (hqa : ∀ m, After n m → W.kap m = 0 → q m ≤ (1 - W.P.δ) * ain (W.house c) j q m)
    (hp : Limits (W.house c) j p)
    (hn : W.kap n = 0 → t * q n ≤ (1 - W.P.δ) * ain (W.house c) j p n) :
    Limits (W.house c) j (turn n t q p) := fun m => by
  by_cases hb : Below (itree S) n m
  · rw [turn_in hb]
    refine ⟨mul_nonneg ht (hq m), fun h0 => ?_⟩
    by_cases he : m = n
    · rw [he, turn_ain]; exact hn (he ▸ h0)
    · rw [turn_after ⟨hb, he⟩]
      show t * q m ≤ (1 - W.P.δ) * _
      have := mul_le_mul_of_nonneg_left (hqa m ⟨hb, he⟩ h0) ht
      linarith
  · rw [turn_out hb]
    refine ⟨(hp m).1, fun h0 => ((hp m).2 h0).trans_eq ?_⟩
    congr 1
    rcases hp' : (itree S).par m with _ | i
    · unfold ain; rw [show (W.house c).tr.par m = none from hp']
    · rw [ain_par hp', ain_par hp', turn_out fun hi => hb (hi.step hp')]

/-- **Eating now (PROVED).** When the loss after `n` is at most `X`, the worth of one more unit at `n`, times
what is saved there, is at most `X`. -/
theorem eat_now (ho : InfOK W lbar k) (hβ : 0 < W.P.β j) (hσ : 1 < W.σ j) (h : BestAt W c r y j p)
    (n : IHist S) (hy : ∀ m, After n m → 0 ≤ y j m) {X : ℝ}
    (hX : ∀ N, loss W j n (cN (W.house c) r y j p) N ≤ X) :
    W.P.β j ^ n.1 * W.pr n * (cN (W.house c) r y j p n ^ (-W.σ j) * p n) ≤ X := by
  set A := W.P.β j ^ n.1 * W.pr n with hA
  have hA0 : 0 < A := mul_pos (pow_pos hβ _) (ho.pr_pos n)
  set ca := cN (W.house c) r y j p with hca
  have hσn : 1 - W.σ j ≤ 0 := by linarith
  rw [← le_div_iff₀' hA0]
  refine step_eat hσ (h.pos n) fun θ hθ => ?_
  have ht : 0 < 1 - θ := by linarith [hθ.2]
  have hbn : cN (W.house c) r y j (turn n (1 - θ) p p) n = ca n + θ * p n := by
    rw [hca]; unfold cN; rw [turn_ain, turn_in Below.refl]; ring
  have hG : 0 ≤ (1 - θ) ^ (1 - W.σ j) - 1 := sub_nonneg.2
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht (by linarith [hθ.1]) hσn)
  have key : 0 ≤ ((1 - θ) ^ (1 - W.σ j) - 1) * X
      + A * ((ca n + θ * p n) ^ (1 - W.σ j) - ca n ^ (1 - W.σ j)) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, hN⟩ := (compare_after ho hβ hσ h n (b := turn n (1 - θ) p p)
      (low := fun m => (1 - θ) * ca m)
      (turn_limits ht.le (fun m => (h.limits m).1) (fun m _ => (h.limits m).2) h.limits fun h0 =>
        (mul_le_of_le_one_left (h.limits n).1 (by linarith [hθ.1])).trans ((h.limits n).2 h0))
      (fun m hm => turn_out hm _ _ _)
      (by rw [hbn]; exact add_pos_of_pos_of_nonneg (h.pos n) (mul_nonneg hθ.1.le (h.limits n).1))
      (fun m hm => ⟨mul_pos ht (h.pos m), by
        rw [hca]; unfold cN; rw [turn_after hm, turn_in hm.1]
        nlinarith [mul_nonneg hθ.1.le (hy m hm)]⟩) hε).exists
    rw [hbn] at hN
    change A * ca n ^ (1 - W.σ j) + loss W j n ca N
      ≤ A * (ca n + θ * p n) ^ (1 - W.σ j) + loss W j n (fun m => (1 - θ) * ca m) N + ε at hN
    rw [loss_scale (fun m => (h.pos m).le) ht.le] at hN
    have h1 := mul_le_mul_of_nonneg_left (hX N) hG
    have h2 : A * ((ca n + θ * p n) ^ (1 - W.σ j) - ca n ^ (1 - W.σ j))
      = A * (ca n + θ * p n) ^ (1 - W.σ j) - A * ca n ^ (1 - W.σ j) := by ring
    have h3 : ((1 - θ) ^ (1 - W.σ j) - 1) * loss W j n ca N
      = (1 - θ) ^ (1 - W.σ j) * loss W j n ca N - loss W j n ca N := by ring
    rw [h2]; rw [h3] at h1
    linarith
  have h4 : ((1 - θ) ^ (1 - W.σ j) - 1) * (X / A)
      + ((ca n + θ * p n) ^ (1 - W.σ j) - ca n ^ (1 - W.σ j))
      = (((1 - θ) ^ (1 - W.σ j) - 1) * X
        + A * ((ca n + θ * p n) ^ (1 - W.σ j) - ca n ^ (1 - W.σ j))) / A := by
    field_simp
  rw [h4]
  exact div_nonneg key hA0.le

/-- **Saving more (PROVED).** An owner who never works after `n`, and who could save a little more at `n`. Its loss
after `n`, to any depth, is at most the worth of one more unit at `n`, times what it saves
there. -/
theorem save_more (ho : InfOK W lbar k) (hβ : 0 < W.P.β j) (hσ : 1 < W.σ j) (h : BestAt W c r y j p)
    (n : IHist S) (hy : ∀ m, After n m → y j m = 0) {η : ℝ} (hη : 0 < η)
    (hroom : ∀ θ ∈ Set.Ioo 0 η, W.kap n = 0 → (1 + θ) * p n ≤ (1 - W.P.δ) * ain (W.house c) j p n)
    (N0 : ℕ) : loss W j n (cN (W.house c) r y j p) N0
      ≤ W.P.β j ^ n.1 * W.pr n * (cN (W.house c) r y j p n ^ (-W.σ j) * p n) := by
  set A := W.P.β j ^ n.1 * W.pr n with hA
  have hA0 : 0 < A := mul_pos (pow_pos hβ _) (ho.pr_pos n)
  set ca := cN (W.house c) r y j p with hca
  have hcn : 0 < ca n := h.pos n
  have hpn : 0 ≤ p n := (h.limits n).1
  have hσn : 1 - W.σ j ≤ 0 := by linarith
  have hmono := loss_grows (n := n) ho hβ (x := ca) fun m => (h.pos m).le
  rw [← div_le_iff₀' hA0]
  -- small enough that something is left to use
  set η' := min η (ca n / (p n + 1)) with hη'
  have hη0 : 0 < η' := lt_min hη (div_pos hcn (by linarith))
  refine step_save hσ hcn hη0 fun θ hθ => ?_
  have hθ1 : θ < η := hθ.2.trans_le (min_le_left _ _)
  have hleft : 0 < ca n - θ * p n := by
    have h1 := hθ.2.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by linarith)] at h1
    nlinarith [hθ.1]
  have ht : 0 < 1 + θ := by linarith [hθ.1]
  have hbn : cN (W.house c) r y j (turn n (1 + θ) p p) n = ca n - θ * p n := by
    rw [hca]; unfold cN; rw [turn_ain, turn_in Below.refl]; ring
  have hH : 0 ≤ 1 - (1 + θ) ^ (1 - W.σ j) := sub_nonneg.2
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hθ.1]) hσn)
  have key : 0 ≤ ((1 + θ) ^ (1 - W.σ j) - 1) * loss W j n ca N0
      + A * ((ca n - θ * p n) ^ (1 - W.σ j) - ca n ^ (1 - W.σ j)) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, hN, hN0⟩ := ((compare_after ho hβ hσ h n (b := turn n (1 + θ) p p)
      (low := fun m => (1 + θ) * ca m)
      (turn_limits ht.le (fun m => (h.limits m).1) (fun m _ => (h.limits m).2) h.limits
        (hroom θ ⟨hθ.1, hθ1⟩))
      (fun m hm => turn_out hm _ _ _) (by rw [hbn]; exact hleft)
      (fun m hm => ⟨mul_pos ht (h.pos m), by
        rw [hca]; unfold cN; rw [turn_after hm, turn_in hm.1, hy m hm]
        exact le_of_eq (by ring)⟩) hε).and (eventually_ge_atTop N0)).exists
    rw [hbn] at hN
    change A * ca n ^ (1 - W.σ j) + loss W j n ca N
      ≤ A * (ca n - θ * p n) ^ (1 - W.σ j) + loss W j n (fun m => (1 + θ) * ca m) N + ε at hN
    rw [loss_scale (fun m => (h.pos m).le) ht.le] at hN
    have h1 := mul_le_mul_of_nonneg_left (hmono hN0) hH
    have h2 : A * ((ca n - θ * p n) ^ (1 - W.σ j) - ca n ^ (1 - W.σ j))
      = A * (ca n - θ * p n) ^ (1 - W.σ j) - A * ca n ^ (1 - W.σ j) := by ring
    have h3 : (1 - (1 + θ) ^ (1 - W.σ j)) * loss W j n ca N
      = loss W j n ca N - (1 + θ) ^ (1 - W.σ j) * loss W j n ca N := by ring
    have h4 : ((1 + θ) ^ (1 - W.σ j) - 1) * loss W j n ca N0
      = -((1 - (1 + θ) ^ (1 - W.σ j)) * loss W j n ca N0) := by ring
    rw [h2, h4]; rw [h3] at h1
    linarith
  have h4 : ((1 + θ) ^ (1 - W.σ j) - 1) * (loss W j n ca N0 / A)
      + ((ca n - θ * p n) ^ (1 - W.σ j) - ca n ^ (1 - W.σ j))
      = (((1 + θ) ^ (1 - W.σ j) - 1) * loss W j n ca N0
        + A * ((ca n - θ * p n) ^ (1 - W.σ j) - ca n ^ (1 - W.σ j))) / A := by
    field_simp
  rw [h4]
  exact div_nonneg key hA0.le

omit [Fintype S] in
theorem thrift_mem (b : VoteBase W.toVData lbar) (hj : W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1) :
    0 < thrift W.toVData j ∧ thrift W.toVData j < 1 := by
  have hB0 : 0 < W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) :=
    mul_pos (b.reg.β_pos j) (Real.rpow_pos_of_pos (by linarith [b.δ_lt_one]) _)
  exact ⟨Real.rpow_pos_of_pos hB0 _, Real.rpow_lt_one hB0.le hj
    (one_div_pos.2 (by linarith [b.σ_gt_one j]))⟩

/-- **What a household uses (PROVED).** After `n` returns are at least `1 - δ` and incomes are not
negative. Then a household with a best plan uses at `n` at least the part `1 - thrift` of all
it has there. -/
theorem spends (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hj : W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1) (h : BestAt W c r y j p) (n : IHist S)
    (hr : ∀ m, After n m → 1 - W.P.δ ≤ r m) (hy : ∀ m, After n m → 0 ≤ y j m) :
    (1 - thrift W.toVData j) * (r n * ain (W.house c) j p n + y j n)
      ≤ cN (W.house c) r y j p n := by
  have hσ := b.σ_gt_one j
  have hβ := b.reg.β_pos j
  obtain ⟨hq0, hq1⟩ := thrift_mem b hj
  set σ := W.σ j with hσd
  have hσ0 : 0 < σ := by linarith
  set g := 1 - W.P.δ with hg
  have hg0 : 0 < g := by rw [hg]; linarith [b.δ_lt_one]
  have hB0 : 0 < W.P.β j * g ^ (1 - σ) := mul_pos hβ (Real.rpow_pos_of_pos hg0 _)
  set q := thrift W.toVData j with hq
  have hqd : q = (W.P.β j * g ^ (1 - σ)) ^ (1 / σ) := rfl
  have hqσ : q ^ σ = W.P.β j * g ^ (1 - σ) := by
    rw [hqd, ← Real.rpow_mul hB0.le, one_div_mul_cancel hσ0.ne', Real.rpow_one]
  have h1q : 0 < 1 - q := by linarith
  set s0 := p n with hs0
  set ca := cN (W.house c) r y j p with hca
  have hc0p : 0 < ca n := h.pos _
  have hm : r n * ain (W.house c) j p n + y j n = ca n + s0 := by
    rw [hca]; unfold cN; ring
  rw [hm]
  rcases (h.limits n).1.eq_or_lt with hz | hsp
  · rw [← hs0] at hz; rw [← hz, add_zero]; nlinarith
  rw [← hs0] at hsp
  have hσn : 1 - σ < 0 := by linarith
  have hqg : 0 < q * g := mul_pos hq0 hg0
  -- the rival lives off the saving at the floor return
  set pl : IHist S → ℝ := fun m => (q * g) ^ (m.1 - n.1) with hpl
  have hplp : ∀ m, 0 < pl m := fun m => pow_pos hqg _
  have hpln : pl n = 1 := by show (q * g) ^ (n.1 - n.1) = 1; rw [Nat.sub_self, pow_zero]
  have hplain : ∀ m, After n m → ain (W.house c) j pl m * (q * g) = pl m := fun m hm => by
    obtain ⟨i, hp, hi⟩ := after_par hm
    have h1 : m.1 = i.1 + 1 := (itree S).rank_par _ _ hp
    have h2 : n.1 ≤ i.1 := hi.elim (fun e => e ▸ le_rfl) fun e => (after_lt e).le
    rw [ain_par hp]
    show (q * g) ^ (i.1 - n.1) * _ = (q * g) ^ (m.1 - n.1)
    rw [show m.1 - n.1 = i.1 - n.1 + 1 by omega, pow_succ]
  have hplq : ∀ m, After n m → ain (W.house c) j pl m = pl m / (q * g) := fun m hm => by
    rw [← hplain m hm, mul_div_cancel_right₀ _ hqg.ne']
  have hstep : W.P.β j * (q * g) ^ (1 - σ) = q := by
    rw [Real.mul_rpow hq0.le hg0.le, show W.P.β j * (q ^ (1 - σ) * g ^ (1 - σ))
      = q ^ (1 - σ) * (W.P.β j * g ^ (1 - σ)) by ring, ← hqσ, ← Real.rpow_add hq0]
    norm_num
  set A := W.P.β j ^ n.1 * W.pr n with hA
  have hA0 : 0 < A := mul_pos (pow_pos hβ _) (ho.pr_pos n)
  set v := (1 - q) / q * s0 with hv
  have hv0 : 0 < v := mul_pos (div_pos h1q hq0) hsp
  set Q := (q / (1 - q)) ^ σ * s0 ^ (1 - σ) with hQ
  have hlow : ∀ N, loss W j n (fun m => v * pl m) N ≤ A * Q := fun N => by
    rw [loss_scale (fun m => (hplp m).le) hv0.le]
    have h1 : loss W j n pl N ≤ W.P.β j ^ n.1 / q ^ n.1 * (q ^ n.1 * W.pr n * (q / (1 - q))) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (aft_disc ho hq1 hq0 n N)
        (div_pos (pow_pos hβ _) (pow_pos hq0 _)).le)
      rw [← aft_mul]
      refine aft_mono fun m hm => le_of_eq ?_
      have h2 := after_lt hm
      have h3 : m.1 = n.1 + (m.1 - n.1) := by omega
      have h4 : pl m ^ (1 - σ) = ((q * g) ^ (1 - σ)) ^ (m.1 - n.1) := by
        show ((q * g) ^ (m.1 - n.1)) ^ (1 - σ) = _
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hqg.le,
          ← Real.rpow_mul hqg.le, mul_comm (1 - σ)]
      have h5 : W.P.β j ^ (m.1 - n.1) * ((q * g) ^ (1 - σ)) ^ (m.1 - n.1) = q ^ (m.1 - n.1) := by
        rw [← mul_pow, hstep]
      show W.P.β j ^ m.1 * W.pr m * pl m ^ (1 - σ) = _
      rw [h4]
      generalize m.1 - n.1 = d at h3 h5 ⊢
      rw [h3, pow_add, pow_add, ← h5]
      have := pow_pos hq0 n.1
      field_simp
    refine (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hv0.le _)).trans_eq ?_
    have hu : 0 < q / (1 - q) := div_pos hq0 h1q
    have h5 : ((1 - q) / q) ^ (1 - σ) * (q / (1 - q)) = (q / (1 - q)) ^ σ := by
      rw [show (1 - q) / q = (q / (1 - q))⁻¹ by rw [inv_div], Real.inv_rpow hu.le,
        ← Real.rpow_neg hu.le]
      nth_rewrite 2 [← Real.rpow_one (q / (1 - q))]
      rw [← Real.rpow_add hu]; congr 1; ring
    rw [show W.σ j = σ from rfl, hv, Real.mul_rpow (div_pos h1q hq0).le hsp.le, hQ, ← h5, hA]
    have := (pow_pos hq0 n.1).ne'
    field_simp
  -- so the loss of the best plan is bounded
  have hbn : cN (W.house c) r y j (turn n s0 pl p) n = ca n := by
    rw [hca]; unfold cN; rw [turn_ain, turn_in Below.refl, hpln, mul_one]
  have hmono := loss_grows (n := n) ho hβ (x := ca) fun m => (h.pos m).le
  have hX : ∀ N, loss W j n ca N ≤ A * Q := fun N0 => by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, hN, hN0⟩ := ((compare_after ho hβ hσ h n (b := turn n s0 pl p)
      (low := fun m => v * pl m)
      (turn_limits hsp.le (fun m => (hplp m).le) (fun m hm _ => by
          rw [hplq m hm]
          show pl m ≤ g * _
          rw [mul_div_assoc', le_div_iff₀ hqg]
          nlinarith [mul_pos (hplp m) hg0]) h.limits fun h0 => by
          rw [hpln, mul_one]; exact (h.limits n).2 h0)
      (fun m hm => turn_out hm _ _ _) (by rw [hbn]; exact hc0p)
      (fun m hm => ⟨mul_pos hv0 (hplp m), by
        unfold cN; rw [turn_after hm, turn_in hm.1, hplq m hm]
        have h6 : 0 ≤ s0 * (pl m / (q * g)) := (mul_pos hsp (div_pos (hplp m) hqg)).le
        have h7 := mul_le_mul_of_nonneg_right (hr m hm) h6
        have h8 : v * pl m = g * (s0 * (pl m / (q * g))) - s0 * pl m := by rw [hv]; field_simp
        rw [h8]; linarith [hy m hm]⟩) hε).and (eventually_ge_atTop N0)).exists
    rw [hbn] at hN
    change A * ca n ^ (1 - σ) + loss W j n ca N
      ≤ A * ca n ^ (1 - σ) + loss W j n (fun m => v * pl m) N + ε at hN
    linarith [hlow N, hmono hN0]
  have h1 := le_of_mul_le_mul_left (eat_now ho hβ hσ h n hy hX) hA0
  change ca n ^ (-σ) * s0 ≤ Q at h1
  have h2 : ca n ^ (-σ) ≤ (s0 * (1 - q) / q) ^ (-σ) := by
    have e1 : (s0 * (1 - q) / q) ^ (-σ) = (q / (1 - q)) ^ σ * s0 ^ (-σ) := by
      have hu : 0 < q / (1 - q) := div_pos hq0 h1q
      rw [show s0 * (1 - q) / q = (q / (1 - q))⁻¹ * s0 by rw [inv_div]; ring,
        Real.mul_rpow (inv_pos.2 hu).le hsp.le, Real.inv_rpow hu.le, Real.rpow_neg hu.le, inv_inv]
    have e2 : s0 ^ (1 - σ) = s0 ^ (-σ) * s0 := by
      rw [show 1 - σ = -σ + 1 by ring, Real.rpow_add hsp, Real.rpow_one]
    rw [e1]
    rw [hQ, e2, ← mul_assoc] at h1
    exact le_of_mul_le_mul_right h1 hsp
  have h3 : s0 * (1 - q) / q ≤ ca n := by
    by_contra hlt
    exact absurd h2 (not_le.2 (Real.rpow_lt_rpow_of_neg hc0p (not_le.1 hlt) (by linarith)))
  rw [div_le_iff₀ hq0] at h3
  linarith

end Node

/-! ## Two owners who never work -/

section Two

variable {r : IHist S → ℝ} {y : I → IHist S → ℝ} {i j : I} {p q : IHist S → ℝ}

/-- An owner who never works carries claims at every node. -/
theorem carries [Nonempty S] (h : BestAt W c r y j p) (hy : ∀ m, y j m = 0) (n : IHist S) : 0 < p n := by
  obtain ⟨s⟩ := ‹Nonempty S›
  refine (h.limits n).1.lt_of_ne fun e => ?_
  have h1 := h.pos (ich n s)
  unfold cN at h1
  rw [ain_par (show (itree S).par (ich n s) = some n from ipar_ich n s), ← e, hy, mul_zero, zero_add, zero_sub] at h1
  linarith [(h.limits (ich n s)).1]

/-- **Saving over use (PROVED).** Two owners who never work, of the same curvature. The first is no more patient than
the second. Where the second could save more, what the first saves over what it uses is at most the part
`(β i / β j) ^ (1 / σ)` of the same number for the second. -/
theorem odds_fall [Nonempty S] (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (hi : BestAt W c r y i p)
    (hj : BestAt W c r y j q) (hyi : ∀ m, y i m = 0) (hyj : ∀ m, y j m = 0) (hσ : W.σ i = W.σ j)
    (hβ : W.P.β i ≤ W.P.β j) (n : IHist S) {η : ℝ} (hη : 0 < η)
    (hroom : ∀ θ ∈ Set.Ioo 0 η, W.kap n = 0 → (1 + θ) * q n ≤ (1 - W.P.δ) * ain (W.house c) j q n) :
    p n * cN (W.house c) r y j q n
      ≤ (W.P.β i / W.P.β j) ^ (1 / W.σ j) * (q n * cN (W.house c) r y i p n) := by
  have hβi := b.reg.β_pos i
  have hβj := b.reg.β_pos j
  have hs1 := b.σ_gt_one j
  have hs1' := b.σ_gt_one i
  set κ := W.P.β i / W.P.β j with hκ
  have hκ0 : 0 < κ := div_pos hβi hβj
  have hκ1 : κ ≤ 1 := (div_le_one hβj).2 hβ
  have hpn := carries hi hyi n
  have hqn := carries hj hyj n
  set ci := cN (W.house c) r y i p with hci
  set cj := cN (W.house c) r y j q with hcj
  have hcip : ∀ m, 0 < ci m := hi.pos
  have hcjp : ∀ m, 0 < cj m := hj.pos
  set t := p n / q n with ht
  have ht0 : 0 < t := div_pos hpn hqn
  have htq : t * q n = p n := div_mul_cancel₀ _ hqn.ne'
  set A := W.P.β i ^ n.1 * W.pr n with hA
  have hA0 : 0 < A := mul_pos (pow_pos hβi _) (ho.pr_pos n)
  have hsave := save_more ho hβj hs1 hj n (fun m _ => hyj m) hη hroom
  -- the first owner's weights on what comes after are smaller
  have hw : ∀ N, loss W i n cj N ≤ κ ^ (n.1 + 1) * loss W j n cj N := fun N => by
    unfold loss
    rw [← aft_mul]
    refine aft_mono fun m hm => ?_
    have h1 : κ ^ m.1 ≤ κ ^ (n.1 + 1) := pow_le_pow_of_le_one hκ0.le hκ1 (after_lt hm)
    have h2 : W.P.β i ^ m.1 = κ ^ m.1 * W.P.β j ^ m.1 := by
      rw [← mul_pow, hκ, div_mul_cancel₀ _ hβj.ne']
    rw [hσ, h2]
    have h3 : 0 ≤ W.P.β j ^ m.1 * W.pr m * cj m ^ (1 - W.σ j) :=
      mul_nonneg (mul_pos (pow_pos hβj _) (ho.pr_pos m)).le (Real.rpow_nonneg (hcjp m).le _)
    nlinarith [mul_le_mul_of_nonneg_right h1 h3]
  set X := A * (κ * (t ^ (1 - W.σ j) * (cj n ^ (-W.σ j) * q n))) with hX
  have hlow : ∀ N, loss W i n (fun m => t * cj m) N ≤ X := fun N => by
    rw [loss_scale (fun m => (hcjp m).le) ht0.le, hσ]
    have h1 := (hw N).trans (mul_le_mul_of_nonneg_left (hsave N) (pow_pos hκ0 _).le)
    refine (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ht0.le _)).trans_eq ?_
    have h2 : W.P.β i ^ n.1 = κ ^ n.1 * W.P.β j ^ n.1 := by
      rw [← mul_pow, hκ, div_mul_cancel₀ _ hβj.ne']
    rw [hX, hA, h2, pow_succ]; ring
  have hbn : cN (W.house c) r y i (turn n t q p) n = ci n := by
    rw [hci]; unfold cN; rw [turn_ain, turn_in Below.refl, htq]
  have hmono := loss_grows (n := n) ho hβi (x := ci) fun m => (hcip m).le
  have hain : ∀ m, After n m → ain (W.house c) i q m = ain (W.house c) j q m := fun m hm => by
    obtain ⟨l, hp, -⟩ := after_par hm
    rw [ain_par hp, ain_par hp]
  have hL : ∀ N, loss W i n ci N ≤ X := fun N0 => by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, hN, hN0⟩ := ((compare_after ho hβi hs1' hi n (b := turn n t q p) (low := fun m => t * cj m)
      (turn_limits ht0.le (fun m => (hj.limits m).1) (fun m hm => by
          rw [hain m hm]; exact (hj.limits m).2) hi.limits
        fun h0 => by rw [htq]; exact (hi.limits n).2 h0)
      (fun m hm => turn_out hm _ _ _) (by rw [hbn]; exact hcip n)
      (fun m hm => ⟨mul_pos ht0 (hcjp m), le_of_eq (by
        rw [hcj]; unfold cN; rw [turn_after hm, turn_in hm.1, hyi, hyj, hain m hm]
        show t * _ = r m * (t * ain (W.house c) j q m) + 0 - t * q m
        ring)⟩) hε).and (eventually_ge_atTop N0)).exists
    rw [hbn] at hN
    change A * ci n ^ (1 - W.σ i) + loss W i n ci N
      ≤ A * ci n ^ (1 - W.σ i) + loss W i n (fun m => t * cj m) N + ε at hN
    linarith [hlow N, hmono hN0]
  have h1 := le_of_mul_le_mul_left (eat_now ho hβi hs1' hi n (fun m _ => (hyi m).ge) hL) hA0
  change ci n ^ (-W.σ i) * p n ≤ _ at h1
  rw [hσ] at h1
  set σ := W.σ j with hσd
  have hσ0 : 0 < σ := by linarith
  -- the same in terms of the ratio
  set u := p n * cj n / (q n * ci n) with hu
  have hu0 : 0 < u := div_pos (mul_pos hpn (hcjp n)) (mul_pos hqn (hcip n))
  have e1 : u = t * (cj n / ci n) := by rw [hu, ht]; field_simp
  have h2 : 1 ≤ κ * u ^ (-σ) := by
    have e2 : t ^ (1 - σ) = t ^ (-σ) * t := by
      rw [show 1 - σ = -σ + 1 by ring, Real.rpow_add ht0, Real.rpow_one]
    rw [e1, Real.mul_rpow ht0.le (div_pos (hcjp n) (hcip n)).le,
      Real.div_rpow (hcjp n).le (hcip n).le]
    have hP := Real.rpow_pos_of_pos (hcip n) (-σ)
    rw [mul_div_assoc', mul_div_assoc', le_div_iff₀ hP, one_mul]
    rw [e2, show κ * (t ^ (-σ) * t * (cj n ^ (-σ) * q n)) = κ * (t ^ (-σ) * cj n ^ (-σ)) * (t * q n) by ring,
      htq] at h1
    exact le_of_mul_le_mul_right h1 hpn
  have h3 : u ^ σ ≤ κ := by
    rw [Real.rpow_neg hu0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hu0 _), one_mul] at h2
    exact h2
  have h4 : u ≤ κ ^ (1 / σ) := by
    have := Real.rpow_le_rpow (Real.rpow_nonneg hu0.le _) h3 (one_div_pos.2 hσ0).le
    rwa [← Real.rpow_mul hu0.le, mul_one_div_cancel hσ0.ne', Real.rpow_one] at this
  rwa [hu, div_le_iff₀ (mul_pos hqn (hcip n))] at h4

/-- The part by which the ratio of claims falls at a node where financing is open. -/
noncomputable def fall (D : VData I κ J) (i j : I) : ℝ :=
  (D.P.β i / D.P.β j) ^ (1 / D.σ j)
    / (1 - (1 - (D.P.β i / D.P.β j) ^ (1 / D.σ j)) * thrift D j)

omit [Fintype S] in
theorem fall_mem (b : VoteBase W.toVData lbar) (hm : W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1)
    (hβ : W.P.β i ≤ W.P.β j) : 0 < fall W.toVData i j ∧ fall W.toVData i j ≤ 1 ∧
      (W.P.β i < W.P.β j → fall W.toVData i j < 1) := by
  have hβi := b.reg.β_pos i
  have hβj := b.reg.β_pos j
  have hκ0 : 0 < W.P.β i / W.P.β j := div_pos hβi hβj
  have hs : 0 < 1 / W.σ j := one_div_pos.2 (by linarith [b.σ_gt_one j])
  obtain ⟨hq0, hq1⟩ := thrift_mem b hm
  have hθ0 : 0 < (W.P.β i / W.P.β j) ^ (1 / W.σ j) := Real.rpow_pos_of_pos hκ0 _
  have hθ1 : (W.P.β i / W.P.β j) ^ (1 / W.σ j) ≤ 1 :=
    Real.rpow_le_one hκ0.le ((div_le_one hβj).2 hβ) hs.le
  unfold fall
  set θ := (W.P.β i / W.P.β j) ^ (1 / W.σ j) with hθ
  have hD : 0 < 1 - (1 - θ) * thrift W.toVData j := by nlinarith
  refine ⟨div_pos hθ0 hD, (div_le_one hD).2 (by nlinarith), fun hlt => (div_lt_one hD).2 ?_⟩
  have : θ < 1 := Real.rpow_lt_one hκ0.le ((div_lt_one hβj).2 hlt) hs
  nlinarith

/-- **One node (PROVED).** Two owners who never work, of the same curvature, the first no more patient. What the first
carries out over what it brought in is at most the same number for the second. Where financing is open it is at
most the part `fall` of it. -/
theorem ratio_step [Nonempty S] (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hi : BestAt W c r y i p) (hj : BestAt W c r y j q) (hyi : ∀ m, y i m = 0) (hyj : ∀ m, y j m = 0)
    (hr : ∀ m, 1 - W.P.δ ≤ r m) (hσ : W.σ i = W.σ j) (hβ : W.P.β i ≤ W.P.β j)
    (hm : W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1) (n : IHist S) :
    p n * ain (W.house c) j q n ≤ q n * ain (W.house c) i p n ∧
      (W.kap n = 1 → p n * ain (W.house c) j q n
        ≤ fall W.toVData i j * (q n * ain (W.house c) i p n)) := by
  have hrn : 0 < r n := lt_of_lt_of_le (by linarith [b.δ_lt_one]) (hr n)
  have hpn := carries hi hyi n
  have hqn := carries hj hyj n
  obtain ⟨hf0, hf1, -⟩ := fall_mem b hm hβ
  set wi := ain (W.house c) i p n with hwi
  set wj := ain (W.house c) j q n with hwj
  have eci : cN (W.house c) r y i p n = r n * wi - p n := by unfold cN; rw [hyi, add_zero]
  have ecj : cN (W.house c) r y j q n = r n * wj - q n := by unfold cN; rw [hyj, add_zero]
  have hi0 : 0 < wi := by
    have := hi.pos n; rw [eci] at this
    exact pos_of_mul_pos_right (by linarith : 0 < r n * wi) hrn.le
  -- where the second could save more
  have key : ∀ η > 0, (∀ θ ∈ Set.Ioo 0 η, W.kap n = 0 → (1 + θ) * q n ≤ (1 - W.P.δ) * wj) →
      p n * wj ≤ fall W.toVData i j * (q n * wi) := fun η hη hroom => by
    have h1 := odds_fall b ho hi hj hyi hyj hσ hβ n hη hroom
    have h2 := spends b ho hm hj n (fun m _ => hr m) fun m _ => (hyj m).ge
    rw [← hwj, hyj, add_zero] at h2
    rw [eci, ecj] at h1
    rw [ecj] at h2
    obtain ⟨hq0, hq1⟩ := thrift_mem b hm
    have hκ0 : 0 < W.P.β i / W.P.β j := div_pos (b.reg.β_pos i) (b.reg.β_pos j)
    have hθ0 : 0 < (W.P.β i / W.P.β j) ^ (1 / W.σ j) := Real.rpow_pos_of_pos hκ0 _
    have hθ1 : (W.P.β i / W.P.β j) ^ (1 / W.σ j) ≤ 1 := Real.rpow_le_one hκ0.le
      ((div_le_one (b.reg.β_pos j)).2 hβ) (one_div_pos.2 (by linarith [b.σ_gt_one j])).le
    unfold fall
    change _ ≤ (W.P.β i / W.P.β j) ^ (1 / W.σ j)
      / (1 - (1 - (W.P.β i / W.P.β j) ^ (1 / W.σ j)) * thrift W.toVData j) * _
    set θ := (W.P.β i / W.P.β j) ^ (1 / W.σ j) with hθ
    set th := thrift W.toVData j with hth
    have hD : 0 < 1 - (1 - θ) * th := by nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hD]
    have h3 : q n ≤ th * (r n * wj) := by linarith
    have h4 : p n * (r n * wj) * (1 - (1 - θ) * th) ≤ θ * (q n * (r n * wi)) := by
      have h5 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hpn.le (sub_nonneg.2 hθ1))
      nlinarith
    refine le_of_mul_le_mul_left ?_ hrn
    linarith
  have hqi : 0 ≤ q n * wi := (mul_pos hqn hi0).le
  refine ⟨?_, fun h1 => key 1 one_pos fun _ _ h0 => by rw [h1] at h0; exact absurd h0 one_ne_zero⟩
  by_cases hk : W.kap n = 0
  · have h1 := (hj.limits n).2 hk
    have h2 := (hi.limits n).2 hk
    change q n ≤ (1 - W.P.δ) * wj at h1
    change p n ≤ (1 - W.P.δ) * wi at h2
    rcases h1.eq_or_lt with e | hlt
    · have hwj0 : 0 ≤ wj := by
        have : 0 < (1 - W.P.δ) * wj := e ▸ hqn
        exact (pos_of_mul_pos_right this (by linarith [b.δ_lt_one])).le
      rw [e]; nlinarith [mul_le_mul_of_nonneg_right h2 hwj0]
    · refine (key (((1 - W.P.δ) * wj - q n) / q n) (div_pos (by linarith) hqn) fun θ hθ _ => ?_).trans
        (mul_le_of_le_one_left hqi hf1)
      have := hθ.2
      rw [lt_div_iff₀ hqn] at this
      linarith
  · exact (key 1 one_pos fun _ _ h0 => absurd h0 hk).trans (mul_le_of_le_one_left hqi hf1)

/-- Along every history the ratio of claims falls at a fixed rate. The number `g` has `g ^ (k + 1) = fall`, and `k` is
the longest run of closed dates. -/
theorem ratio_falls [Nonempty S] (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hi : BestAt W c r y i p) (hj : BestAt W c r y j q) (hyi : ∀ m, y i m = 0) (hyj : ∀ m, y j m = 0)
    (hr : ∀ m, 1 - W.P.δ ≤ r m) (hσ : W.σ i = W.σ j) (hβ : W.P.β i ≤ W.P.β j)
    (hm : W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1) {g : ℝ} (hg0 : 0 < g) (hg1 : g ≤ 1)
    (hg : g ^ (k + 1) = fall W.toVData i j) (n : IHist S) :
    p n * g ^ k * W.x0 j ≤ W.x0 i * g ^ (n.1 + 1) * q n := by
  classical
  have hK := b.reg.K0_pos
  have hx := b.x0_nonneg
  have key : ∀ n : IHist S, p n * g ^ row (itree S) W.kap n * W.x0 j ≤ W.x0 i * g ^ (n.1 + 1) * q n := by
    -- one node, from what is true of what is brought in
    have step : ∀ n : IHist S, 0 < ain (W.house c) j q n →
        ain (W.house c) i p n * g ^ rowBefore (itree S) W.kap n * W.x0 j
          ≤ W.x0 i * g ^ n.1 * ain (W.house c) j q n →
        rowBefore (itree S) W.kap n ≤ k →
        p n * g ^ row (itree S) W.kap n * W.x0 j ≤ W.x0 i * g ^ (n.1 + 1) * q n := fun n hpos h hle => by
      obtain ⟨h1, h2⟩ := ratio_step b ho hi hj hyi hyj hr hσ hβ hm n
      have hqn := carries hj hyj n
      set B := rowBefore (itree S) W.kap n
      have hBx : 0 ≤ g ^ B * W.x0 j := mul_nonneg (pow_pos hg0 _).le (hx j)
      refine le_of_mul_le_mul_right ?_ hpos
      have h3 := mul_le_mul_of_nonneg_left h (mul_pos hqn hg0).le
      rw [row_eq]
      split_ifs with hk
      · have h4 := h2 hk
        have h5 : fall W.toVData i j ≤ g * g ^ B := by
          rw [← hg, pow_succ, mul_comm]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hg0.le hg1 hle) hg0.le
        have h6 : 0 ≤ q n * ain (W.house c) i p n := by
          have := carries hi hyi n
          have h7 : 0 ≤ p n * ain (W.house c) j q n := (mul_pos this hpos).le
          linarith
        have h8 := h4.trans (mul_le_mul_of_nonneg_right h5 h6)
        have h9 := mul_le_mul_of_nonneg_right h8 (hx j)
        rw [pow_zero, pow_succ]; linarith
      · have h4 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hBx hg0.le)
        rw [pow_succ, pow_succ]; linarith
    refine Tree.induction (itree S) _ (fun n hn => ?_) fun n m hnm ih => ?_
    · have e : ∀ (l : I) (x : IHist S → ℝ), ain (W.house c) l x n = W.x0 l * W.P.K0 := fun l x => by
        unfold ain; rw [show (W.house c).tr.par n = none from hn]; rfl
      have h0 : n.1 = 0 := by
        obtain ⟨t, v⟩ := n
        cases t with
        | zero => rfl
        | succ t => exact absurd hn (by simp [itree, ipar])
      have hB : rowBefore (itree S) W.kap n = 0 := by unfold rowBefore; rw [hn]
      refine step n ?_ ?_ (by rw [hB]; exact Nat.zero_le _)
      · have h1 := hj.pos n
        unfold cN at h1
        rw [hyj] at h1
        have h2 := (hj.limits n).1
        exact pos_of_mul_pos_right (by linarith : 0 < r n * ain (W.house c) j q n)
          ((by linarith [b.δ_lt_one, hr n] : 0 ≤ r n))
      · rw [hB, h0, e, e]; exact le_of_eq (by ring)
    · have hB : rowBefore (itree S) W.kap n = row (itree S) W.kap m := by unfold rowBefore; rw [hnm]
      refine step n ?_ ?_ (by rw [hB]; exact ho.rows m)
      · rw [ain_par hnm]; exact carries hj hyj m
      · rw [hB, ain_par hnm, ain_par hnm, (itree S).rank_par n m hnm |> fun h : n.1 = m.1 + 1 => h]
        exact ih
  have hpn := carries hi hyi n
  refine le_trans ?_ (key n)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hg0.le hg1 (ho.rows n)) hpn.le) (hx j)

end Two

/-! ## In the vote equilibrium -/

section Vote

variable [Nonempty S] {z : Plan (IHist S)} {a : I → IHist S → ℝ} {i j : I}

omit [Fintype S] [Nonempty S] in
theorem no_wage [W.Plain] (hj : W.ℓ j = 0) (m : IHist S) : W.y c z j m = 0 := by
  rw [VInf.Plain.y, hj, zero_mul]

omit [Fintype S] [Nonempty S] in
theorem owner_starts (b : VoteBase W.toVData lbar) (hj : W.ℓ j = 0) : 0 < W.x0 j :=
  (b.able j).resolve_left (by rw [hj]; exact lt_irrefl _)

/-- **Real risk does not save the less patient owner (PROVED).** A vote equilibrium with no last date on a
tree of shocks. Levies and closures may differ from node to node, with at most `k` closures in a row. Two owners never work and
have the same curvature, and the first is less patient. Then there is a number `g < 1` such that along every history the
claims of the first are at most `C * g ^ t` times those of the second. After some date, the same
for all histories, the first holds less than any given part of all claims. -/
theorem less_patient_vanishes_risk [W.Plain] (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (h : W.VoteEq c z a)
    (hl : ∀ n, NodeLinks (W.full c) z a n) (hi : W.ℓ i = 0) (hj : W.ℓ j = 0) (hσ : W.σ i = W.σ j)
    (hβ : W.P.β i < W.P.β j) (hm : W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1) :
    (∃ g C : ℝ, 0 < g ∧ g < 1 ∧ 0 < C ∧ ∀ n, a i n ≤ C * g ^ n.1 * a j n) ∧
      ∀ s > 0, ∃ T : ℕ, ∀ n : IHist S, T ≤ n.1 → a i n < s * z n 0 := by
  obtain ⟨hf0, hf1, hf⟩ := fall_mem b hm hβ.le
  have hxj := owner_starts b hj
  have hxi := owner_starts b hi
  set g := fall W.toVData i j ^ (1 / ((k + 1 : ℕ) : ℝ)) with hgd
  have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast k.succ_pos
  have hg0 : 0 < g := Real.rpow_pos_of_pos hf0 _
  have hg1 : g < 1 := Real.rpow_lt_one hf0.le (hf hβ) (one_div_pos.2 hk)
  have hgk : g ^ (k + 1) = fall W.toVData i j := by
    rw [hgd, ← Real.rpow_natCast, ← Real.rpow_mul hf0.le, one_div_mul_cancel hk.ne', Real.rpow_one]
  have hj' := bestAt_of_vote h j
  have hcj := carries hj' (no_wage hj)
  set C := W.x0 i * g / (g ^ k * W.x0 j) with hC
  have hden : 0 < g ^ k * W.x0 j := mul_pos (pow_pos hg0 _) hxj
  have hC0 : 0 < C := div_pos (mul_pos hxi hg0) hden
  have hle : ∀ n, a i n ≤ C * g ^ n.1 * a j n := fun n => by
    have h1 := ratio_falls b ho (bestAt_of_vote h i) hj' (no_wage hi) (no_wage hj)
      (fun m => CompleteLoopGroupExit.return_left b (hl m)) hσ hβ.le hm hg0 hg1.le hgk n
    rw [hC, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hden]
    rw [pow_succ] at h1
    linarith
  refine ⟨⟨g, C, hg0, hg1, hC0, hle⟩, fun s hs => ?_⟩
  obtain ⟨T, hT⟩ := exists_pow_lt_of_lt_one (div_pos hs hC0) hg1
  refine ⟨T, fun n hn => ?_⟩
  have h1 : C * g ^ n.1 < s := by
    have := (pow_le_pow_of_le_one hg0.le hg1.le hn).trans_lt hT
    rwa [lt_div_iff₀ hC0, mul_comm] at this
  have h2 : a j n ≤ z n 0 := by
    rw [(hl n).carried]
    exact single_le_sum (f := fun l => a l n) (fun l _ => ((hl n).saving l).1) (mem_univ j)
  calc a i n ≤ C * g ^ n.1 * a j n := hle n
    _ < s * a j n := mul_lt_mul_of_pos_right h1 (hcj n)
    _ ≤ s * z n 0 := mul_le_mul_of_nonneg_left h2 hs.le

/-- **With equal patience the split between two owners never moves (PROVED).** Not by shocks, levies, votes or
closures. -/
theorem equal_patience_keeps [W.Plain] (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (h : W.VoteEq c z a)
    (hl : ∀ n, NodeLinks (W.full c) z a n) (hi : W.ℓ i = 0) (hj : W.ℓ j = 0) (hσ : W.σ i = W.σ j)
    (hβ : W.P.β i = W.P.β j) (hm : W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1) (n : IHist S) :
    a i n * W.x0 j = a j n * W.x0 i := by
  have hr := fun m => CompleteLoopGroupExit.return_left b (hl m)
  have hf : ∀ i' j' : I, W.P.β i' = W.P.β j' → (1 : ℝ) ^ (k + 1) = fall W.toVData i' j' := fun i' j' e => by
    unfold fall
    rw [e, div_self (b.reg.β_pos j').ne', Real.one_rpow]; simp
  have h1 := ratio_falls b ho (bestAt_of_vote h i) (bestAt_of_vote h j) (no_wage hi) (no_wage hj) hr hσ hβ.le
    hm one_pos le_rfl (hf i j hβ) n
  have h2 := ratio_falls b ho (bestAt_of_vote h j) (bestAt_of_vote h i) (no_wage hj) (no_wage hi) hr hσ.symm
    hβ.ge (by rw [hβ, hσ]; exact hm) one_pos le_rfl (hf j i hβ.symm) n
  rw [one_pow, one_pow] at h1 h2
  linarith

end Vote

/-! ## Witness at yearly numbers -/

section Witness

open CompleteLoopLongShare CompleteLoopTreeRangeWitness InstitutionalAccessControl CompleteLoopRepairRisk
  CompleteLoopRepairLedger CompleteLoopRepairInfinite CompleteLoopVoteTreeJoin CompleteLoopVoteTight
  CompleteLoopRepairTree CompleteLoopOneOutcome CompleteLoopWitness

/-- One worker and three owners with real shocks and the tight levy: a cut comes with chance `1/4` after every
history, and a cut closes financing for a date. Two owners have patience `0.94`. The third has `0.90` and
starts with four tenths of all claims. -/
noncomputable def riskW : VInf Bool (Fin 4) (Fin 1) (Fin 1) :=
  onTree shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP
    fourD (1 / 10000)

instance : riskW.Plain := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem riskW_ok : InfOK riskW (1 / 50) 1 := by
  have h := (twinRisk_ok one_pos).2
  exact ⟨h.lam_nonneg, h.lam_le, h.open_or, h.rows, h.pr_pos, h.pr_root, h.pr_sum⟩

/-- **Witness, and a NEGATIVE (PROVED).** Yearly numbers and real shocks. There is a vote equilibrium with no last date.
The less patient owner starts with four tenths of all claims. After some date, the same for every
history, it holds less than one in a thousand. The first owner is as patient as the second, so it
keeps one fifth of the second's claims after every history: with equal patience
nothing vanishes. -/
theorem risk_witness : ∃ (c : ℝ) (z : Plan (IHist Bool)) (a : Fin 4 → IHist Bool → ℝ),
    riskW.VoteEq c z a ∧ fourD.x0 3 = 4 / 10 ∧
      (∃ T : ℕ, ∀ n : IHist Bool, T ≤ n.1 → a 3 n < 1 / 1000 * z n 0) ∧
      ∀ n, a 1 n = 1 / 5 * a 2 n := by
  have b : VoteBase riskW.toVData (1 / 50) := fourD_base
  have ho := riskW_ok
  obtain ⟨m0, M, c, ch, z, a, h1, h2, hv, h3, h4, hfull, hzB⟩ :=
    vote_equilibrium_no_last_date (W := riskW) b ho four_means
  have hl := fun n => (links_of_vote b ho.lam_nonneg ho.lam_le hv h1 h2 h3 (fun n => (h4 n).1) hfull hzB n).1
  have hL : ∀ j : Fin 4, j ≠ 0 → riskW.ℓ j = 0 := fun j hj => by
    show (![1, 0, 0, 0] : Fin 4 → ℝ) j = 0
    fin_cases j <;> simp_all
  have hm : riskW.P.β 2 * (1 - riskW.P.δ) ^ (1 - riskW.σ 2) < 1 :=
    (four_means 2).resolve_left (by norm_num [fourD])
  refine ⟨c, z, a, hv, by simp [fourD], ?_, fun n => ?_⟩
  · refine (less_patient_vanishes_risk b ho hv hl (hL 3 (by decide)) (hL 2 (by decide)) rfl ?_ hm).2 _
      (by norm_num)
    show fourD.P.β 3 < fourD.P.β 2
    simp [fourD, fourP]; norm_num
  · have h5 := equal_patience_keeps b ho hv hl (hL 1 (by decide)) (hL 2 (by decide)) rfl rfl hm n
    have e1 : riskW.x0 1 = 1 / 10 := by show fourD.x0 1 = _; simp [fourD]
    have e2 : riskW.x0 2 = 5 / 10 := by show fourD.x0 2 = _; simp [fourD]
    rw [e1, e2] at h5
    linarith

end Witness

end CompleteLoopLongShareRisk

#print axioms CompleteLoopLongShareRisk.step_eat
#print axioms CompleteLoopLongShareRisk.step_save
#print axioms CompleteLoopLongShareRisk.dsum_parts
#print axioms CompleteLoopLongShareRisk.aft_disc
#print axioms CompleteLoopLongShareRisk.compare_meals
#print axioms CompleteLoopLongShareRisk.compare_after
#print axioms CompleteLoopLongShareRisk.eat_now
#print axioms CompleteLoopLongShareRisk.save_more
#print axioms CompleteLoopLongShareRisk.thrift_mem
#print axioms CompleteLoopLongShareRisk.spends
#print axioms CompleteLoopLongShareRisk.odds_fall
#print axioms CompleteLoopLongShareRisk.fall_mem
#print axioms CompleteLoopLongShareRisk.ratio_step
#print axioms CompleteLoopLongShareRisk.ratio_falls
#print axioms CompleteLoopLongShareRisk.less_patient_vanishes_risk
#print axioms CompleteLoopLongShareRisk.equal_patience_keeps
#print axioms CompleteLoopLongShareRisk.riskW_ok
#print axioms CompleteLoopLongShareRisk.risk_witness
