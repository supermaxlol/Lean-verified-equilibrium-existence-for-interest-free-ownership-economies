/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopGrant
import CompleteLoopGroupExit

/-!
# Who ends with at least what they started with, rule by rule

**Status: PROVED.**

One question put to every rule on a menu. A rule of the menu (`MenuRule`) is a voting rule,
a range for the split of the levy, and an equal grant of a part of output, which may be
zero. Any levy that the core allows may go with it. The question has two readings: in claims,
and in what people use.

## PROVED

- `in_proportion_keeps`: when all have the same patience and curvature, and each holds the
  same part of the claims as of the labour, everybody keeps exactly the first part of all
  claims, at every node, whatever the shocks, levies, closures and votes. So every rule
  passes. `on_in_proportion` says when a rule leaves an economy so: with no grant always,
  and with a grant when all work the same.
- `no_rule_keeps_claims`: a certain future with open financing, two owners who never work and
  have the same curvature, and one of them less patient. Under **every** rule on the menu, the less
  patient one falls below any part of the claims, again and again. So no rule passes in claims.
- `use_test`: in the same economy the less patient owner keeps some use of goods above zero
  for ever exactly when the grant is above zero. No voting rule, no range on the ballot and no
  levy does it.
- `who_keeps`: both in one statement, for every rule on the menu at once.
- `someone_keeps`: at every node somebody holds at least the first part.
- `who_keeps_witness`: yearly numbers, one worker and three owners. The less patient owner
  starts with four tenths of all claims. With no grant and with a grant of 1% of output there is
  a vote equilibrium with no last date. In both the claims are lost. Only with the grant does
  the use of goods keep a floor.

## NEGATIVE

- `no_rule_keeps_claims` is one: an economy that no rule on this menu passes in claims. The
  condition that `in_proportion_keeps` has and it lacks is equal patience.
- `use_falls_NEGATIVE`: with no grant the less patient owner ends with less use of goods than at
  the first date, from some date on, for good.

## Limits

- Labour, the ballot's limits and the voting rule are the same at every node in
  every statement but `someone_keeps` and `use_floor` (`VInf.Plain`).
- A gap in patience is met only in a certain future with open financing. With real risk,
  `CompleteLoopLongShareRisk` treats two owners who never work. For households with wages it is OPEN.
- With a grant the use of goods has a floor above zero. That it ends at or above the use at the
  first date is not claimed.
- The menu has no grant that is locked. `CompleteLoopGrant.lock_floor` gives the floor in
  claims that a lock brings, and an equilibrium with a lock is OPEN. So the way to pass
  in claims is known as a floor only.
- `no_rule_keeps_claims` asks that both owners never work, or that the less patient household has
  some income of its own. An idle owner beside a more patient worker, with no grant, is covered by
  `use_falls_NEGATIVE` and not by the statement on claims.
-/

namespace CompleteLoopWhoKeeps

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk CompleteLoopRepairTree
  CompleteLoopRepairInfinite CompleteLoopVoteTreeHouse CompleteLoopVoteMarket CompleteLoopVoteTree
  CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange CompleteLoopVoteNode CompleteLoopVoteTreeCut
  CompleteLoopNodeRange CompleteLoopVoteTreeJoin CompleteLoopLongShare CompleteLoopLongShareWorkers
  CompleteLoopOneOutcome CompleteLoopWitness CompleteLoopGrant CrraGeneralSigma
open CompleteLoopTreeRangeInfinite (ich ipar_ich)

universe u

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- **A rule on the menu**: who has how many votes and how many carry, the range of the split
of the levy on the ballot, and the part of output that goes to everybody alike. -/
structure MenuRule (I : Type*) [Fintype I] [DecidableEq I] where
  rule : VotingRulesOnMenu.VotingRule I
  tlo : ℝ
  thi : ℝ
  grant : ℝ

/-- The economy `D` under a rule on the menu. People and technology stay as they are. -/
noncomputable def MenuRule.on (g : MenuRule I) (D : VData I κ J) : VData I κ J :=
  { grantD D g.grant with rule := g.rule, tlo := g.tlo, thi := g.thi }

/-! ## Equal patience, and claims in proportion to labour -/

section Tree

variable {S : Type u} [Fintype S] {W : VInf S I κ J} {lbar c : ℝ} {k : ℕ} {z : Plan (IHist S)}
  {a : I → IHist S → ℝ}

/-- **In proportion everybody keeps the first part of all claims (PROVED)**, at every node. -/
theorem in_proportion_keeps [Nonempty S] [W.Plain] (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hA : InProportion W.toVData) (h : W.VoteEq c z a) (j : I) (n : IHist S) :
    a j n = W.x0 j * z n 0 := by
  obtain ⟨s⟩ := ‹Nonempty S›
  have h3 := alike_share b ho hA h (ich n s) j
  have h4 : ain (W.house c) j (a j) (ich n s) = a j n := by
    unfold ain; rw [show (W.house c).tr.par (ich n s) = some n from ipar_ich n s]
  have h5 : kN (W.full c) plain z (ich n s) = z n 0 := by
    unfold kN; rw [show (W.full c).tr.par (ich n s) = some n from ipar_ich n s]; rfl
  rw [h4, h5] at h3
  rw [h3, hA.own j]

/-- **When a rule leaves the economy in proportion (PROVED).** -/
theorem on_in_proportion {D : VData I κ J} {g : MenuRule I} (hA : InProportion D)
    (hω : 0 < D.prod.ω) (hg : 0 ≤ g.grant)
    (h : g.grant = 0 ∨ ∀ j, D.ℓ j = 1 / (Fintype.card I : ℝ)) : InProportion (g.on D) := by
  refine ⟨hA.β, hA.σ, fun j => ?_⟩
  show D.x0 j = (D.prod.ω * D.ℓ j + g.grant / (Fintype.card I : ℝ)) / (D.prod.ω + g.grant)
  have h0 : D.prod.ω + g.grant ≠ 0 := by linarith
  rw [hA.own j, eq_div_iff h0]
  rcases h with h | h
  · rw [h]; ring
  · rw [h j]; ring

/-- **Somebody holds at least the first part (PROVED)**, at every node. -/
theorem someone_keeps [Nonempty I] (b : VoteBase W.toVData lbar) (h : W.VoteEq c z a)
    (n : IHist S) : ∃ j, W.x0 j * z n 0 ≤ a j n := by
  by_contra hno
  push Not at hno
  have h1 := sum_lt_sum_of_nonempty univ_nonempty fun j (_ : j ∈ univ) => hno j
  rw [← sum_mul, b.x0_sum, one_mul, ← h.clear n] at h1
  exact lt_irrefl _ h1

end Tree

/-! ## A gap in patience, in a certain future -/

section Line

variable {W : VInf Unit I κ J} {lbar c : ℝ} {k : ℕ} {z : Plan (IHist Unit)}
  {a : I → IHist Unit → ℝ}

/-- **A vote equilibrium with no last date in a band above zero.** -/
structure Banded (W : VInf Unit I κ J) (c m0 M : ℝ) (z : Plan (IHist Unit)) (a : I → IHist Unit → ℝ) :
    Prop where
  votes : W.VoteEq c z a
  floor : 0 < m0 ∧ 0 < c
  capital : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M
  compute : ∀ n, c ≤ z n 1
  links : ∀ n, NodeLinks (W.full c) z a n
  used : ∀ n, kN (W.full c) plain z n ≤ M

/-- **The core gives one (PROVED).** -/
theorem has_banded [Nonempty I] (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hj : ∀ j, 0 < W.ℓ j ∨ W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1) :
    ∃ c m0 M z a, Banded W c m0 M z a := by
  obtain ⟨m0, M, c, ch, z, a, h1, h2, hv, h3, h4, hfull, hzB⟩ := vote_equilibrium_no_last_date b ho hj
  have hl := fun n => links_of_vote b ho.lam_nonneg ho.lam_le hv h1 h2 h3 (fun n => (h4 n).1)
    hfull hzB n
  exact ⟨c, m0, M, z, a, hv, ⟨h1, h2⟩, h3, fun n => (h4 n).1, fun n => (hl n).1, fun n => (hl n).2⟩

variable {m0 M : ℝ}

/-- **The less patient falls below any part of the claims, again and again (PROVED).** -/
theorem below_any_part [W.Plain] (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (hk : ∀ n, W.kap n = 1)
    (h : Banded W c m0 M z a) {i j : I} (hσ : W.σ i = W.σ j) (hβ : W.P.β i < W.P.β j)
    (hℓ : 0 < W.ℓ i ∨ W.ℓ i = 0 ∧ W.ℓ j = 0) {s : ℝ} (hs : 0 < s) :
    ∃ᶠ t in atTop, a i (at' t) / z (at' t) 0 < s := by
  rcases hℓ with hi | ⟨hi, hj⟩
  · exact (less_patient_worker b ho hk h.votes h.floor.1 h.floor.2 h.capital h.compute h.links
      h.used hi hσ hβ).mono fun t ht => by rw [ht]; exact hs
  · exact ((less_patient_vanishes b ho hk h.votes hi hj hσ hβ).2.2.eventually_lt_const hs).frequently

/-- **NEGATIVE: with no income but claims, what the less patient owner uses goes to zero (PROVED).** The more patient
household may work. -/
theorem use_vanishes [W.Plain] (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (hk : ∀ n, W.kap n = 1)
    (h : Banded W c m0 M z a) {i j : I} (hσ : W.σ i = W.σ j) (hβ : W.P.β i < W.P.β j)
    (hi : W.ℓ i = 0) : Tendsto (fun t => eat W c z a i t) atTop (𝓝 0) := by
  have hq : 0 < W.P.β i / W.P.β j := div_pos (b.reg.β_pos i) (b.reg.β_pos j)
  have hs0 : 0 < W.σ j := by linarith [b.σ_gt_one j]
  set θ := (W.P.β i / W.P.β j) ^ (1 / W.σ j) with hθ
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos hq _
  have hθ1 : θ < 1 := Real.rpow_lt_one hq.le ((div_lt_one (b.reg.β_pos j)).2 hβ) (by positivity)
  have hei : ∀ t, 0 < eat W c z a i t := fun t => h.votes.pos i _
  have hej : ∀ t, 0 < eat W c z a j t := fun t => h.votes.pos j _
  set r0 := eat W c z a i 0 / eat W c z a j 0 with hr0
  have hr0p : 0 < r0 := div_pos (hei 0) (hej 0)
  have hratio : ∀ t, eat W c z a i t / eat W c z a j t ≤ r0 * θ ^ t := fun t => by
    induction t with
    | zero => simp [hr0]
    | succ t ih =>
      refine (loses_ground b ho hk h.votes hσ (owner_carries h.votes hi t).1).trans ?_
      rw [pow_succ, ← hθ]
      nlinarith [mul_le_mul_of_nonneg_left ih hθ0.le]
  have hB : ∀ t, eat W c z a j t ≤ W.prod.top M + M := fun t =>
    eat_le b ho (fun n => h.floor.1.le.trans (h.capital n).1) h.links h.used j t
  have hle : ∀ t, eat W c z a i t ≤ r0 * (W.prod.top M + M) * θ ^ t := fun t => by
    have h1 := (div_le_iff₀ (hej t)).1 (hratio t)
    have h2 := mul_le_mul_of_nonneg_left (hB t) (mul_pos hr0p (pow_pos hθ0 t)).le
    linarith
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0.le hθ1).const_mul
    (r0 * (W.prod.top M + M))
  rw [mul_zero] at hlim
  exact squeeze_zero (fun t => (hei t).le) hle hlim

/-- **NEGATIVE: with no grant the less patient owner ends with less use of goods than at the first
date (PROVED).** -/
theorem use_falls_NEGATIVE [W.Plain] (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hk : ∀ n, W.kap n = 1) (h : Banded W c m0 M z a) {i j : I} (hσ : W.σ i = W.σ j)
    (hβ : W.P.β i < W.P.β j) (hi : W.ℓ i = 0) : ∀ᶠ t in atTop, eat W c z a i t < eat W c z a i 0 :=
  (use_vanishes b ho hk h hσ hβ hi).eventually_lt_const (h.votes.pos i _)

/-- **With an income of its own a household keeps some use of goods for ever (PROVED).** -/
theorem use_floor (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (h : Banded W c m0 M z a)
    {i : I} (hi : 0 < W.ℓ i) : ∃ fl > 0, ∀ t, fl ≤ eat W c z a i t := by
  obtain ⟨yl, hy0, hy⟩ := CompleteLoopAmendForever.income_floor b ho h.floor.1 h.floor.2
    h.votes.split_mem (fun n => (h.capital n).1) h.compute i hi
  have hr : ∀ n, 0 ≤ W.r c z n := fun n =>
    (by linarith [b.δ_lt_one] : (0 : ℝ) ≤ 1 - W.P.δ).trans
      (CompleteLoopGroupExit.return_left b (h.links n))
  exact ⟨_, mul_pos hy0 (Real.rpow_pos_of_pos (by linarith [b.β_lt_one i]) _),
    fun t => CompleteLoopOutcomes.even_floor b ho h.votes hr hy0 hy (at' t)⟩

variable {D : VData I κ J} {g : MenuRule I}

/-- **No rule on the menu passes in claims (PROVED, NEGATIVE).** The less patient owner `i` starts
with some claims. Whatever the rule, it does not end with the first part of all claims, and
it does not end with the first amount of claims either. -/
theorem no_rule_keeps_claims [Nonempty I] [W.Plain] (hω : 0 < D.prod.ω) (hg : 0 ≤ g.grant)
    (hW : W.toVData = g.on D) (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hk : ∀ n, W.kap n = 1) (h : Banded W c m0 M z a) {i j : I} (hi : D.ℓ i = 0) (hj : D.ℓ j = 0)
    (hσ : D.σ i = D.σ j) (hβ : D.P.β i < D.P.β j) (hx : 0 < D.x0 i) :
    (¬ ∀ᶠ t in atTop, D.x0 i ≤ a i (at' t) / z (at' t) 0) ∧
      ¬ ∀ᶠ t in atTop, D.x0 i * D.P.K0 ≤ a i (at' t) := by
  obtain ⟨D', lam, kap, pr, rfl⟩ := VInf.Plain.out W
  obtain rfl : D' = _ := hW
  set W : VInf Unit I κ J := { g.on D with lam := lam, kap := kap, pr := pr }
  have hN : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hℓ : 0 < W.ℓ i ∨ W.ℓ i = 0 ∧ W.ℓ j = 0 := by
    have e : ∀ {j}, D.ℓ j = 0 →
        W.ℓ j = g.grant / (Fintype.card I : ℝ) / (D.prod.ω + g.grant) := fun {j} h => by
      show (D.prod.ω * D.ℓ j + _) / _ = _
      rw [h, mul_zero, zero_add]
    rcases hg.eq_or_lt with h0 | h0
    · right; rw [e hi, e hj, ← h0, zero_div, zero_div]; exact ⟨rfl, rfl⟩
    · left; rw [e hi]; exact div_pos (div_pos h0 hN) (by linarith)
  have hKM : 0 < M := h.floor.1.trans_le ((h.capital (at' 0)).1.trans (h.capital (at' 0)).2)
  have hK0 : 0 < D.P.K0 := b.reg.K0_pos
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · obtain ⟨t, h2, h3⟩ := ((below_any_part b ho hk h hσ hβ hℓ hx).and_eventually h1).exists
    exact absurd h3 (not_le.2 h2)
  · obtain ⟨t, h2, h3⟩ := ((below_any_part b ho hk h hσ hβ hℓ
      (div_pos (mul_pos hx hK0) hKM)).and_eventually h1).exists
    have hz : 0 < z (at' t) 0 := h.floor.1.trans_le (h.capital _).1
    rw [div_lt_iff₀ hz] at h2
    have h4 := mul_le_mul_of_nonneg_left (h.capital (at' t)).2 (div_pos (mul_pos hx hK0) hKM).le
    rw [div_mul_cancel₀ _ hKM.ne'] at h4
    linarith

/-- **In use of goods a rule passes exactly when it has a grant (PROVED).** The less patient owner
`i` never works. It keeps some use of goods above zero for ever if and only if the grant is
above zero. The more patient household may work. -/
theorem use_test [Nonempty I] [W.Plain] (hω : 0 < D.prod.ω) (hg : 0 ≤ g.grant)
    (hW : W.toVData = g.on D) (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hk : ∀ n, W.kap n = 1) (h : Banded W c m0 M z a) {i j : I} (hi : D.ℓ i = 0)
    (hσ : D.σ i = D.σ j) (hβ : D.P.β i < D.P.β j) :
    (∃ fl > 0, ∀ t, fl ≤ eat W c z a i t) ↔ 0 < g.grant := by
  obtain ⟨D', lam, kap, pr, rfl⟩ := VInf.Plain.out W
  obtain rfl : D' = _ := hW
  set W : VInf Unit I κ J := { g.on D with lam := lam, kap := kap, pr := pr }
  have hN : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have e : W.ℓ i = g.grant / (Fintype.card I : ℝ) / (D.prod.ω + g.grant) := by
    show (D.prod.ω * D.ℓ i + _) / _ = _
    rw [hi, mul_zero, zero_add]
  constructor
  · rintro ⟨fl, h0, h1⟩
    refine hg.lt_of_ne fun h2 => ?_
    have h3 : W.ℓ i = 0 := by rw [e, ← h2, zero_div, zero_div]
    exact absurd (ge_of_tendsto' (use_vanishes b ho hk h hσ hβ h3) h1) (not_le.2 h0)
  · intro h0
    exact use_floor b ho h (by rw [e]; exact div_pos (div_pos h0 hN) (by linarith))

/-- **Who keeps what, for every rule on the menu at once (PROVED).** A certain future with open
financing. Two owners never work, have the same curvature, and one is less patient. Take any
rule on the menu that the core allows, any levy with it, and any vote equilibrium with no
last date in a band. The less patient owner does not keep its first part of the claims.
It keeps some use of goods for ever exactly when the rule has a grant. -/
theorem who_keeps [Nonempty I] (hω : 0 < D.prod.ω) {i j : I} (hi : D.ℓ i = 0) (hj : D.ℓ j = 0)
    (hσ : D.σ i = D.σ j) (hβ : D.P.β i < D.P.β j) (hx : 0 < D.x0 i) :
    ∀ (g : MenuRule I) (W : VInf Unit I κ J) [W.Plain] (lbar : ℝ) (k : ℕ), 0 ≤ g.grant →
      W.toVData = g.on D → VoteBase W.toVData lbar → InfOK W lbar k → (∀ n, W.kap n = 1) →
      ∀ c m0 M z a, Banded W c m0 M z a →
        (¬ ∀ᶠ t in atTop, D.x0 i ≤ a i (at' t) / z (at' t) 0) ∧
        ((∃ fl > 0, ∀ t, fl ≤ eat W c z a i t) ↔ 0 < g.grant) :=
  fun _ _ _ _ _ hg hW b ho hk _ _ _ _ _ h =>
    ⟨(no_rule_keeps_claims hω hg hW b ho hk h hi hj hσ hβ hx).1, use_test hω hg hW b ho hk h hi hσ hβ⟩

end Line

/-! ## Witness at yearly numbers -/

section Witness

open CompleteLoopTreeRangeWitness CompleteLoopCapitalRange

/-- Simple majority of claims, a free split of the levy, and a grant of `θ` of output. -/
noncomputable def fourRule (θ : ℝ) : MenuRule (Fin 4) := ⟨VotingRulesOnMenu.majorityRule, 0, 1, θ⟩

/-- One worker and three owners under that rule, with a levy of 1% and open financing. -/
noncomputable def fourG (θ : ℝ) : VInf Unit (Fin 4) (Fin 1) (Fin 1) :=
  { (fourRule θ).on fourD with lam := fun _ => 1 / 100, kap := fun _ => 1, pr := fun _ => 1 }

instance (θ : ℝ) : (fourG θ).Plain := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem fourG_ok (θ : ℝ) : InfOK (fourG θ) (1 / 50) 0 where
  lam_nonneg := fun _ => by show (0 : ℝ) ≤ 1 / 100; norm_num
  lam_le := fun _ => by show (1 / 100 : ℝ) ≤ 1 / 50; norm_num
  open_or := fun _ => Or.inr rfl
  rows := fun n => by rw [row_eq]; simp [fourG]
  pr_pos := fun _ => one_pos
  pr_root := fun _ => rfl
  pr_sum := fun _ => by simp [fourG]

/-- With no grant the economy is the one of the base. -/
theorem fourRule_zero : (fourRule 0).on fourD = fourD := by
  have h : fourD.prod.ω ≠ 0 := by norm_num [fourD, fixedL, fourP, scarceP, ordP]
  unfold MenuRule.on fourRule grantD grantMkt
  simp only [zero_div, add_zero, sub_zero]
  have e : (fun j => fourD.prod.ω * fourD.ℓ j / fourD.prod.ω) = fourD.ℓ :=
    funext fun j => mul_div_cancel_left₀ _ h
  rw [e]
  rfl

theorem fourG_base {θ : ℝ} (h : θ = 0 ∨ θ = 1 / 100) : VoteBase (fourG θ).toVData (1 / 50) := by
  rcases h with rfl | rfl
  · show VoteBase ((fourRule 0).on fourD) (1 / 50)
    rw [fourRule_zero]; exact fourD_base
  · exact grant_base (GrantBase.of_vote fourD_base (by norm_num [fourRule])
      (by norm_num [fourRule, fourD, fixedL, fourP, scarceP, ordP]))

/-- **Witness (PROVED).** Yearly numbers. The less patient owner starts with four tenths of all claims.
With no grant, and with a grant of 1% of output, there is a vote equilibrium with no last
date. In neither does it keep four tenths of the claims. With no grant its use of goods goes
to zero. With the grant it stays above some amount for ever. -/
theorem who_keeps_witness : fourD.x0 3 = 4 / 10 ∧
    (∃ c m0 M z a, Banded (fourG 0) c m0 M z a ∧
      (¬ ∀ᶠ t in atTop, fourD.x0 3 ≤ a 3 (at' t) / z (at' t) 0) ∧
      Tendsto (fun t => eat (fourG 0) c z a 3 t) atTop (𝓝 0)) ∧
    ∃ c m0 M z a, Banded (fourG (1 / 100)) c m0 M z a ∧
      (¬ ∀ᶠ t in atTop, fourD.x0 3 ≤ a 3 (at' t) / z (at' t) 0) ∧
      ∃ fl > 0, ∀ t, fl ≤ eat (fourG (1 / 100)) c z a 3 t := by
  have hω : 0 < fourD.prod.ω := by norm_num [fourD, fixedL, fourP, scarceP, ordP]
  have h3 : fourD.ℓ 3 = 0 := by simp [fourD]
  have h2 : fourD.ℓ 2 = 0 := by simp [fourD]
  have hβ : fourD.P.β 3 < fourD.P.β 2 := by simp [fourD, fourP]; norm_num
  have hx : 0 < fourD.x0 3 := by simp [fourD]
  have key := who_keeps hω h3 h2 rfl hβ hx
  refine ⟨by simp [fourD], ?_, ?_⟩
  · have b := fourG_base (Or.inl rfl)
    obtain ⟨c, m0, M, z, a, h⟩ := has_banded b (fourG_ok 0) (by
      have e : (fourG 0).toVData = fourD := fourRule_zero
      rw [e]; exact four_means)
    refine ⟨c, m0, M, z, a, h, (key (fourRule 0) (fourG 0) _ _ le_rfl rfl b (fourG_ok 0)
      (fun _ => rfl) _ _ _ _ _ h).1, use_vanishes b (fourG_ok 0) (fun _ => rfl) h (j := 2) rfl hβ ?_⟩
    have e : (fourG 0).toVData = fourD := fourRule_zero
    rw [e]; exact h3
  · have b := fourG_base (Or.inr rfl)
    obtain ⟨c, m0, M, z, a, h⟩ := has_banded b (fourG_ok _) fun j =>
      Or.inl (grant_part_pos hω fourD_base.ℓ_nonneg (by norm_num [fourRule]) j)
    have h4 := key (fourRule (1 / 100)) (fourG (1 / 100)) _ _ (by norm_num [fourRule]) rfl b
      (fourG_ok _) (fun _ => rfl) _ _ _ _ _ h
    exact ⟨c, m0, M, z, a, h, h4.1, h4.2.2 (by norm_num [fourRule])⟩

end Witness

end CompleteLoopWhoKeeps

#print axioms CompleteLoopWhoKeeps.in_proportion_keeps
#print axioms CompleteLoopWhoKeeps.on_in_proportion
#print axioms CompleteLoopWhoKeeps.someone_keeps
#print axioms CompleteLoopWhoKeeps.has_banded
#print axioms CompleteLoopWhoKeeps.below_any_part
#print axioms CompleteLoopWhoKeeps.use_vanishes
#print axioms CompleteLoopWhoKeeps.use_falls_NEGATIVE
#print axioms CompleteLoopWhoKeeps.use_floor
#print axioms CompleteLoopWhoKeeps.no_rule_keeps_claims
#print axioms CompleteLoopWhoKeeps.use_test
#print axioms CompleteLoopWhoKeeps.who_keeps
#print axioms CompleteLoopWhoKeeps.fourG_ok
#print axioms CompleteLoopWhoKeeps.fourRule_zero
#print axioms CompleteLoopWhoKeeps.fourG_base
#print axioms CompleteLoopWhoKeeps.who_keeps_witness
