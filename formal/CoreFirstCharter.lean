/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreRuleKeepsItself

/-!
# The first charter decides

Take one town: the same people, technology, shocks and first claims. Some own and never work. The others work and start with nothing. Give the town one of two
voting rules at its start. People vote on who pays the levy at every node, and may vote on the voting rule again at every node.

## PROVED

- `first_charter_decides`, the main result. Under votes by claims the levy falls on work as far as the ballot allows, at every node, in every outcome. Under votes
  by heads it falls on claims, when the workers are more than half of the heads. Each rule keeps itself (`CoreRuleKeepsItself.KeepsItself`). So one town has
  two lasting orders, and the first voting rule alone selects between them. Real shocks, and cuts that shut financing.
- `workers_idle`: in every outcome the workers never save. No floor under capital is assumed. `gapNeeded` is the condition: a formula in people and
  technology for how much less patient a worker has to be than an owner.
- `workers_idle_on`: they would not save under any other path of splits either.
- `carried_is_worth`, `claim_worth`: what a claim is worth to somebody who carries one, and to a worker against an owner, closures included.
- `nothing_to_invest`: in a town nothing can be invested in compute under any share, so a rule matters through the split alone.
- `Town.outcome`: there is an outcome, from the core's existence theorem.
- `first_charter_witness`: one owner and two workers at yearly numbers, except the workers' patience.

## What it does not give

The charter changes who bears the levy and what people eat. **It does not change who owns.** The workers own nothing under either charter, because they are impatient and not because
of the rule. Nothing here says that a rule makes the rich richer.

## NEGATIVE

- `owners_most_heads_NEGATIVE`: when the owners are also more than half of the heads, both charters put the levy on work.

## How

At the first node where a worker saved, all claims would have come in with owners. So an owner eats well there against the worker. Later on the two can't get further
apart than fixed bounds, because a person of this kind always eats a fixed part of what it has. The owner may take one more claim there, and the worker one less. The
owner is so much more patient that both can't be content.

## Limits

- Workers have to be much less patient than owners. In the witness their patience is some number above zero, and it may be far below any yearly number. The
  condition is enough, not needed.
- Everybody has one curvature, and owners have one patience. Compute is plentiful and does not wear out.
- Another path of rules is judged by voters who take prices as given, with capital as it is. See `CoreRuleKeepsItself`.
- The levy's size and the ballot are the same under both charters. Who writes the first charter is not modelled.

## OPEN

- Workers who save, and owners who work. A small owner who works can gain from the other path by selling claims first.
-/

namespace CoreFirstCharter

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopRationed CompleteLoopTree CompleteLoopTreeInf
  CompleteLoopNodeRange CompleteLoopVoteTreeHouse CompleteLoopVoteTree CompleteLoopVoteTreeRange CompleteLoopVoteNode
  CompleteLoopVoteTreeCut CompleteLoopVoteMarket CompleteLoopOneOutcome CrraGeneralSigma CorePriceWhenShut CoreRuleKeepsItself
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par)
open CorePartPrices (eatN)
open CompleteLoopLongShareRisk
open CompleteLoopDebtOverhang (thrift)
open CoreOneWhenUnlike (odds Savers all_ret)

universe u

variable {S : Type u} [Fintype S] {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  {W : VInf S I κ J} {lbar c Kb : ℝ} {k : ℕ} {z : Plan (IHist S)} {a : I → IHist S → ℝ} {P : I → Prop}

/-! ## One claim less -/

/-- Near zero, whoever carries claims out of a node may carry a little less out of it, and less on as long as the limit binds. -/
theorem less_limits (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (h : W.VoteEq c z a) {j : I} {n0 : IHist S} (h0 : 0 < a j n0) :
    ∀ᶠ ε : ℝ in 𝓝[<] 0, Limits (W.house c) j fun n => a j n + ε * push W c a j n0 n := by
  have hain : ∀ (ε : ℝ) n, ain (W.house c) j (fun n => a j n + ε * push W c a j n0 n) n
      = ain (W.house c) j (a j) n + ε * inn (push W c a j n0) n := fun ε n => by
    have := ain_diff (W := W) (c := c) j (fun n => a j n + ε * push W c a j n0 n) (a j) n
    have e : inn (fun m => a j m + ε * push W c a j n0 m - a j m) n = ε * inn (push W c a j n0) n := by
      unfold inn; rcases ipar n with _ | m
      · simp
      · ring
    linarith
  -- what is pushed is never more than what is carried
  have hle : ∀ n, 0 ≤ push W c a j n0 n ∧ push W c a j n0 n * a j n0 ≤ a j n := fun n => by
    refine (itree S).induction (fun n => 0 ≤ push W c a j n0 n ∧ push W c a j n0 n * a j n0 ≤ a j n) (fun n hn => ?_)
      (fun n m hn ih => ?_) n
    all_goals
      by_cases e : n = n0
      · subst e; rw [push_self, one_mul]; exact ⟨zero_le_one, le_rfl⟩
      by_cases hF : Full W c a j n
      swap
      · rw [push_not e hF, zero_mul]; exact ⟨le_rfl, (h.limits j n).1⟩
      rw [push_full e hF]
    · have e1 : inn (push W c a j n0) n = 0 := by unfold inn; rw [show ipar n = none from hn]
      rw [e1, mul_zero, zero_mul]; exact ⟨le_rfl, (h.limits j n).1⟩
    · have e1 : inn (push W c a j n0) n = push W c a j n0 m := by unfold inn; rw [show ipar n = some m from hn]
      have hd : 0 ≤ 1 - W.P.δ := by linarith [b.δ_lt_one]
      rw [e1, hF.2, CoreReads.ain_next hn, mul_assoc]
      exact ⟨mul_nonneg hd ih.1, mul_le_mul_of_nonneg_left ih.2 hd⟩
  have key : ∀ n, ∀ᶠ ε : ℝ in 𝓝 0, ε ≤ 0 → W.kap n = 0 → a j n + ε * push W c a j n0 n
        ≤ (1 - W.P.δ) * (ain (W.house c) j (a j) n + ε * inn (push W c a j n0) n) := fun n => by
    by_cases hF : Full W c a j n
    · refine Eventually.of_forall fun ε hε _ => ?_
      by_cases hn : n = n0
      · subst hn
        rw [inn_self, push_self, mul_zero, add_zero, mul_one, ← hF.2]; linarith
      · rw [push_full hn hF, hF.2]
        have := hF.2
        exact le_of_eq (by ring)
    · by_cases hk : W.kap n = 0
      · have e1 : Continuous fun ε : ℝ => a j n + ε * push W c a j n0 n := by fun_prop
        have e2 : Continuous fun ε : ℝ => (1 - W.P.δ) * (ain (W.house c) j (a j) n + ε * inn (push W c a j n0) n) := by
          fun_prop
        have h4 : a j n < (1 - W.P.δ) * ain (W.house c) j (a j) n :=
          lt_of_le_of_ne ((h.limits j n).2 hk) fun e => hF ⟨hk, e⟩
        filter_upwards [(e1.tendsto 0).eventually_lt (e2.tendsto 0) (by simpa using h4)] with ε h6 _ _ using h6.le
      · exact Eventually.of_forall fun ε _ h0 => absurd h0 hk
  have h1 : ∀ᶠ ε : ℝ in 𝓝 0, ∀ t ∈ range (n0.1 + k + 2), ∀ v : Fin t → S, ε ≤ 0 → W.kap ⟨t, v⟩ = 0 →
      a j ⟨t, v⟩ + ε * push W c a j n0 ⟨t, v⟩
        ≤ (1 - W.P.δ) * (ain (W.house c) j (a j) ⟨t, v⟩ + ε * inn (push W c a j n0) ⟨t, v⟩) := by
    rw [Filter.eventually_all_finset]
    exact fun t _ => eventually_all.2 fun v => key ⟨t, v⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1,
    nhdsWithin_le_nhds (eventually_gt_nhds (show -a j n0 < (0 : ℝ) by linarith))] with ε h2 h3 h4 n
  have h2 : ε < 0 := h2
  rw [hain]
  refine ⟨?_, fun hk => ?_⟩
  · have h5 := mul_le_mul_of_nonneg_right h4.le (hle n).1
    dsimp only
    linarith [(hle n).2]
  · by_cases hn : n.1 < n0.1 + k + 2
    · exact h3 n.1 (mem_range.2 hn) n.2 h2.le hk
    · obtain ⟨i1, i2⟩ := push_far (W := W) (c := c) (a := a) (j := j) ho (show n0.1 + k + 1 < n.1 by omega)
      dsimp only
      rw [i1, i2, mul_zero, add_zero, add_zero]
      exact (h.limits j n).2 hk

/-- **Whoever carries a claim out of a node expects at least a unit from it (PROVED).** The claim it may hold no longer later on is counted at the
price that `CorePriceWhenShut` gives. -/
theorem carried_is_worth (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (h : W.VoteEq c z a) {j : I} {n : IHist S}
    (h0 : 0 < a j n) : 1 ≤ meanOf W c z a j (claimPrice W c z a k j) n := by
  have hw := wt_pos b ho h j n
  have hd := valE_deriv b ho h j n
  have hev : ∀ᶠ ε : ℝ in 𝓝[<] 0, 0 ≤ slope (valE W c z a j n (n.1 + k + 2 + 1)) 0 ε := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (push_eats ho h j n), less_limits b ho h h0] with ε h2 h3 h4
    have h2 : ε < 0 := h2
    have h5 := push_no_gain ho h j n h4 h3
    rw [slope_def_field]
    exact div_nonneg_of_nonpos (by linarith) (by linarith)
  have h6 := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
    (nhdsWithin_mono (0 : ℝ) (s := Set.Iio 0) fun x hx => (Set.mem_Iio.1 hx).ne)
  have := nonneg_of_mul_nonneg_right (ge_of_tendsto h6 hev) hw
  linarith

/-! ## Owners and workers -/

/-- What capital keeps of output at the largest levy and the split worst for it. -/
noncomputable def capLow (D : VData I κ J) (lbar : ℝ) : ℝ := D.prod.α - D.thi * lbar

/-- What labour keeps of output at the largest levy and the split worst for it. -/
noncomputable def payLow (D : VData I κ J) (lbar : ℝ) : ℝ := D.prod.ω - (1 - D.tlo) * lbar

/-- The most there is to eat or to carry on at a node, for each unit of output. `Kb` is a level that capital can't pass. -/
noncomputable def allTop (D : VData I κ J) (Kb : ℝ) : ℝ := D.prod.α + D.prod.γ + (1 - D.P.δ) * (Kb / D.prod.Y (capTot D.P) Kb)

/-- What an owner keeps for itself of what it has. -/
noncomputable def eatPart (D : VData I κ J) (i : I) : ℝ := 1 - thrift D i

/-- **How much less patient than owner `i` worker `j` has to be.** The first factor is what a claim could return more under another split. The second and the
third are how far apart the two can ever get in what a unit is worth to them. -/
noncomputable def gapNeeded (D : VData I κ J) (lbar Kb : ℝ) (i j : I) : ℝ :=
  D.prod.α / capLow D lbar * (allTop D Kb / (eatPart D i * (D.ℓ j * payLow D lbar))) ^ D.σ i
    * (D.ℓ j * D.prod.ω / (eatPart D i * (D.x0 i * capLow D lbar))) ^ D.σ i

/-- **Owners who never work, and workers who start with nothing.** The conditions are on people and technology alone. `P` says who owns. Owners hold all
claims at the start, in any division, and have one patience. Everybody has one curvature. Compute is plentiful and does not wear out. Workers are less patient
than owners by the factor `gapNeeded`. -/
structure Town (W : VInf S I κ J) (P : I → Prop) (lbar : ℝ) (k : ℕ) (Kb : ℝ) : Prop where
  base : VoteBase W.toVData lbar
  ok : InfOK W lbar k
  rent_only : W.topUp = 0
  lasts : W.dc = 0
  needs : ∀ C, W.prod.Y C 0 = 0
  start : W.P.K0 ≤ Kb
  top : W.prod.top Kb ≤ W.P.δ * Kb
  plenty : W.prod.D Kb ≤ capTot W.P
  owners : Savers W.toVData P
  some_owner : ∃ i, P i
  rest : ∀ i, P i → W.ℓ i = 0
  one_σ : ∀ i j, W.σ i = W.σ j
  uses : ∀ i, P i → W.P.β i * (1 - W.P.δ) ^ (1 - W.σ i) < 1
  apart : ∀ i j, P i → ¬ P j → W.P.β j * gapNeeded W.toVData lbar Kb i j < W.P.β i

/-- What a unit is worth to two people of one curvature can't be further apart than what they eat. -/
theorem worth_apart {σ x y X Y : ℝ} (hσ : 0 < σ) (hx : 0 < x) (hY : 0 < Y) (hX : 0 < X) (h1 : x ≤ X) (h2 : Y ≤ y) :
    y ^ (-σ) ≤ (X / Y) ^ σ * x ^ (-σ) := by
  have e : (X / Y) ^ σ * X ^ (-σ) = Y ^ (-σ) := by
    rw [Real.div_rpow hX.le hY.le, Real.rpow_neg hX.le, Real.rpow_neg hY.le]
    have := (Real.rpow_pos_of_pos hX σ).ne'
    field_simp
  calc y ^ (-σ) ≤ Y ^ (-σ) := Real.rpow_le_rpow_of_nonpos hY h2 (by linarith)
    _ = (X / Y) ^ σ * X ^ (-σ) := e.symm
    _ ≤ (X / Y) ^ σ * x ^ (-σ) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx h1 (by linarith))
      (Real.rpow_nonneg (div_pos hX hY).le _)

namespace Town

variable (T : Town W P lbar k Kb)
include T

theorem capLow_pos : 0 < capLow W.toVData lbar := by unfold capLow; linarith [T.base.cap_ok]
theorem payLow_pos : 0 < payLow W.toVData lbar := by unfold payLow; linarith [T.base.wage_ok]
theorem Kb_pos : 0 < Kb := T.base.reg.K0_pos.trans_le T.start
theorem Y_pos : 0 < W.prod.Y (capTot W.P) Kb := T.base.mreg.Y_pos (capTot_pos T.base.reg) T.Kb_pos
theorem allTop_pos : 0 < allTop W.toVData Kb := by
  have h1 := T.base.mreg.α_pos
  have h2 := T.base.mreg.γ_pos
  have h3 := mul_nonneg (show (0 : ℝ) ≤ 1 - W.P.δ by linarith [T.base.δ_lt_one]) (div_pos T.Kb_pos T.Y_pos).le
  unfold allTop; linarith
theorem eatPart_mem {i : I} (hi : P i) : 0 < eatPart W.toVData i ∧ eatPart W.toVData i < 1 := by
  obtain ⟨h1, h2⟩ := thrift_mem T.base (T.uses i hi)
  unfold eatPart; exact ⟨by linarith, by linarith⟩
theorem works {j : I} (hj : ¬ P j) : 0 < W.ℓ j :=
  (T.base.able j).elim id fun h => absurd h (by rw [T.owners.rest j hj]; exact lt_irrefl 0)

/-- The two factors of `gapNeeded` for tastes. -/
theorem factors {i j : I} (hi : P i) (hj : ¬ P j) :
    0 < (allTop W.toVData Kb / (eatPart W.toVData i * (W.ℓ j * payLow W.toVData lbar))) ^ W.σ i ∧
      0 < (W.ℓ j * W.prod.ω / (eatPart W.toVData i * (W.x0 i * capLow W.toVData lbar))) ^ W.σ i ∧
      1 ≤ W.prod.α / capLow W.toVData lbar := by
  have h1 := (T.eatPart_mem hi).1
  have h2 := T.works hj
  refine ⟨Real.rpow_pos_of_pos (div_pos T.allTop_pos (mul_pos h1 (mul_pos h2 T.payLow_pos))) _,
    Real.rpow_pos_of_pos (div_pos (mul_pos h2 T.base.mreg.ω_pos) (mul_pos h1 (mul_pos (T.owners.own i hi) T.capLow_pos))) _, ?_⟩
  rw [one_le_div T.capLow_pos]
  unfold capLow
  linarith [mul_nonneg (T.base.tlo_nonneg.trans T.base.tlo_le) T.base.lbar_nonneg]

end Town

/-! ### One outcome, node by node -/

section Outcome

variable [Nonempty S] [W.Plain] (T : Town W P lbar k Kb) (h : W.VoteEq (capTot W.P) z a)
include T h

theorem all_links (n : IHist S) : NodeLinks (W.full (capTot W.P)) z a n :=
  links_of_good T.base T.ok (good_of_vote T.base T.ok T.rent_only T.lasts T.needs T.start T.top T.plenty le_rfl h) n

/-- **In a town nothing can be invested in compute, whatever share people vote for (PROVED).** Compute is plentiful, so there is no rent. -/
theorem nothing_to_invest (n : IHist S) (θ : ℝ) : spN (W.full (capTot W.P)) plain z n θ = 0 := by
  have g := good_of_vote T.base T.ok T.rent_only T.lasts T.needs T.start T.top T.plenty le_rfl h
  have h1 := (plenty_flat T.base g.plenty g.K_pos g.C_pos g.floor T.rent_only n).1
  have h2 : topN (W.full (capTot W.P)) plain z n ≤ 0 :=
    (min_le_left _ _).trans (by rw [topUpN_zero _ _ _ T.rent_only, add_zero]; exact h1.le)
  have h3 : baseN (W.full (capTot W.P)) z n = 0 := le_antisymm ((g.floor n).trans h2) (mul_nonneg T.base.bc_pos.le (le_max_left _ _))
  have h4 : topN (W.full (capTot W.P)) plain z n = 0 := le_antisymm h2 (h3 ▸ g.floor n)
  unfold spN
  rw [h3, h4]; simp

theorem K_top (n : IHist S) : kN (W.full (capTot W.P)) plain z n ≤ Kb := by
  obtain ⟨h1, -, -⟩ := CoreOneWhenUnlike.out_of_vote (m0 := 0) T.base T.ok T.rent_only T.lasts T.needs T.start T.top T.plenty h
    fun n => by rw [h.clear n]; exact sum_nonneg fun j _ => (h.limits j n).1
  rcases hp : ipar n with _ | m
  · rw [CoreReads.kN_root hp]; exact T.start
  · obtain ⟨s, rfl⟩ := ich_of_par hp
    rw [CoreForgetsStart.kN_ich]; exact (h1.band m).2

theorem C_is (n : IHist S) : CompleteLoopVoteTree.cap (W.full (capTot W.P)) z n = capTot W.P :=
  capacity_stays T.base T.lasts (good_of_vote T.base T.ok T.rent_only T.lasts T.needs T.start T.top T.plenty le_rfl h) n

theorem out_pos (n : IHist S) : 0 < yN (W.full (capTot W.P)) plain z n :=
  T.base.mreg.Y_pos (all_links T h n).room (all_links T h n).owned.1

/-- Capital is never more than a fixed number of units of output. -/
theorem K_per_Y (n : IHist S) : kN (W.full (capTot W.P)) plain z n
    ≤ Kb / W.prod.Y (capTot W.P) Kb * yN (W.full (capTot W.P)) plain z n := by
  have hK := (all_links T h n).owned.1
  have h1 := T.base.mreg.Y_div_anti (capTot_pos T.base.reg) hK (K_top T h n)
  have e : yN (W.full (capTot W.P)) plain z n = W.prod.Y (capTot W.P) (kN (W.full (capTot W.P)) plain z n) := by
    show W.prod.Y (CompleteLoopVoteTree.cap (W.full (capTot W.P)) z n) _ = _
    rw [C_is T h n]
  rw [← e, div_le_div_iff₀ T.Kb_pos hK] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ T.Y_pos]
  linarith

/-- What all claims return, between two numbers of units of output. -/
theorem ret_bounds (n : IHist S) :
    capLow W.toVData lbar * yN (W.full (capTot W.P)) plain z n
        ≤ W.r (capTot W.P) z n * kN (W.full (capTot W.P)) plain z n ∧
      W.r (capTot W.P) z n * kN (W.full (capTot W.P)) plain z n ≤ allTop W.toVData Kb * yN (W.full (capTot W.P)) plain z n := by
  have L := all_links T h n
  have hY := out_pos T h n
  have g1 := all_ret L
  have g2 : rnN (W.full (capTot W.P)) plain z n ≤ W.prod.γ * yN (W.full (capTot W.P)) plain z n :=
    rn_le T.base.mreg L.room L.owned.1
  have hlev : z n 2 * W.lam n ≤ W.thi * lbar := mul_le_mul ((W.full (capTot W.P)).wide (h.split_mem n)).2 (T.ok.lam_le n)
    (T.ok.lam_nonneg n) (T.base.tlo_nonneg.trans T.base.tlo_le)
  have hlev0 : 0 ≤ z n 2 * W.lam n := mul_nonneg (T.base.tlo_nonneg.trans ((W.full (capTot W.P)).wide (h.split_mem n)).1)
    (T.ok.lam_nonneg n)
  have hd : 0 ≤ 1 - W.P.δ := by linarith [T.base.δ_lt_one]
  have g3 := mul_le_mul_of_nonneg_left (K_per_Y T h n) hd
  have g4 := mul_nonneg hd L.owned.1.le
  have g5 := mul_le_mul_of_nonneg_right hlev hY.le
  have g6 := mul_nonneg hlev0 hY.le
  have g7 := L.capacity.1
  have g8 := L.capacity.2.1
  rw [topUpN_zero _ _ _ T.rent_only, add_zero] at g8
  unfold capLow allTop
  constructor <;> linarith

theorem ret_pos (n : IHist S) : 0 < W.r (capTot W.P) z n :=
  pos_of_mul_pos_left ((mul_pos T.capLow_pos (out_pos T h n)).trans_le (ret_bounds T h n).1) (all_links T h n).owned.1.le

omit [Nonempty S] [W.Plain] in
theorem carried_nonneg (j : I) (n : IHist S) : 0 ≤ ain (W.house (capTot W.P)) j (a j) n := by
  rcases hp : ipar n with _ | m
  · rw [CoreReads.ain_root hp]; exact mul_nonneg (T.base.x0_nonneg j) T.base.reg.K0_pos.le
  · rw [CoreReads.ain_next hp]; exact (h.limits j m).1

omit [Nonempty S] h in
theorem owner_pay {i : I} (hi : P i) (n : IHist S) : W.y (capTot W.P) z i n = 0 := by rw [VInf.Plain.y, T.rest i hi, zero_mul]

/-- An owner never eats more than all there is. -/
theorem owner_top {i : I} (hi : P i) (n : IHist S) :
    eatN W (capTot W.P) z a i n ≤ allTop W.toVData Kb * yN (W.full (capTot W.P)) plain z n := by
  have h1 : ain (W.house (capTot W.P)) i (a i) n ≤ kN (W.full (capTot W.P)) plain z n := by
    rw [← CoreReads.ain_sum T.base h.clear n]
    exact single_le_sum (f := fun j => ain (W.house (capTot W.P)) j (a j) n) (fun j _ => carried_nonneg T h j n) (mem_univ i)
  have h2 := mul_le_mul_of_nonneg_left h1 (ret_pos T h n).le
  have h3 := (h.limits i n).1
  have h4 := (ret_bounds T h n).2
  show W.r (capTot W.P) z n * ain (W.house (capTot W.P)) i (a i) n + W.y (capTot W.P) z i n - a i n ≤ _
  rw [owner_pay T hi]; linarith

theorem owner_carries {i : I} (hi : P i) (n : IHist S) : 0 < a i n := by
  obtain ⟨s⟩ := id ‹Nonempty S›
  have h1 := CoreBrokenPromise.idle_owns h (fun j => mul_nonneg (T.base.x0_nonneg j) T.base.reg.K0_pos.le) (i := i)
    (fun n => by rw [VInf.Plain.lab]; exact T.rest i hi) (all_links T h (ich n s)).owned.1
  have h2 := (div_pos_iff_of_pos_right (all_links T h (ich n s)).owned.1).1 h1
  have h3 : ain (W.house (capTot W.P)) i (a i) (ich n s) = a i n := CoreReads.ain_next (ipar_ich n s) i (a i)
  rw [← h3]; exact h2

/-- **When no worker brings claims in, an owner eats at least a fixed part of output.** -/
theorem owner_low {i : I} (hi : P i) {n : IHist S} (h0 : ∀ j, ¬ P j → ain (W.house (capTot W.P)) j (a j) n = 0) :
    eatPart W.toVData i * (W.x0 i * capLow W.toVData lbar) * yN (W.full (capTot W.P)) plain z n ≤ eatN W (capTot W.P) z a i n := by
  have hx := T.owners.own i hi
  have h1 : ∀ i', ain (W.house (capTot W.P)) i' (a i') n = W.x0 i' / W.x0 i * ain (W.house (capTot W.P)) i (a i) n := fun i' => by
    by_cases hi' : P i'
    · rcases hp : ipar n with _ | m
      · rw [CoreReads.ain_root hp, CoreReads.ain_root hp]; field_simp
      · rw [CoreReads.ain_next hp, CoreReads.ain_next hp]
        exact CompleteLoopLongShare.scaled_ratio T.base T.ok h (div_pos (T.owners.own i' hi') hx)
          (by rw [T.rest i' hi', T.rest i hi, mul_zero]) (div_mul_cancel₀ _ hx.ne').symm
          (T.owners.β i' i hi' hi) (T.owners.σ i' i hi' hi) m
    · rw [h0 i' hi', T.owners.rest i' hi', zero_div, zero_mul]
  have h2 : ain (W.house (capTot W.P)) i (a i) n = W.x0 i * kN (W.full (capTot W.P)) plain z n := by
    rw [← CoreReads.ain_sum T.base h.clear n, sum_congr rfl fun i' _ => h1 i', ← sum_mul, ← sum_div, T.base.x0_sum]
    field_simp
  have h3 := spends T.base T.ok (T.uses i hi) (bestAt_of_vote h i) n
    (fun m _ => CompleteLoopGroupExit.return_left T.base (all_links T h m)) (fun m _ => (owner_pay T hi m).ge)
  rw [owner_pay T hi, h2, add_zero] at h3
  refine le_trans ?_ h3
  have h4 := mul_le_mul_of_nonneg_left (ret_bounds T h n).1 (mul_pos (T.eatPart_mem hi).1 hx).le
  unfold eatPart at h4 ⊢
  linarith

omit [Nonempty S] [W.Plain] h in
/-- Workers are less patient than owners. -/
theorem less_patient {i j : I} (hi : P i) (hj : ¬ P j) :
    W.P.β j < W.P.β i ∧ W.P.β j * ((allTop W.toVData Kb / (eatPart W.toVData i * (W.ℓ j * payLow W.toVData lbar))) ^ W.σ i
      * (W.ℓ j * W.prod.ω / (eatPart W.toVData i * (W.x0 i * capLow W.toVData lbar))) ^ W.σ i) < W.P.β i := by
  obtain ⟨h1, h2, h3⟩ := T.factors hi hj
  have h4 := T.apart i j hi hj
  have h5 := T.base.reg.β_pos j
  have hE := T.eatPart_mem hi
  have hx := T.owners.own i hi
  have hx1 : W.x0 i ≤ 1 := by
    rw [← T.base.x0_sum]; exact single_le_sum (fun j _ => T.base.x0_nonneg j) (mem_univ i)
  have hℓ := T.works hj
  have hω := T.base.mreg.ω_pos
  have hl := T.base.lbar_nonneg
  have a1 : capLow W.toVData lbar ≤ allTop W.toVData Kb := by
    have g1 := mul_nonneg (show (0 : ℝ) ≤ 1 - W.P.δ by linarith [T.base.δ_lt_one]) (div_pos T.Kb_pos T.Y_pos).le
    unfold capLow allTop
    linarith [mul_nonneg (T.base.tlo_nonneg.trans T.base.tlo_le) hl, T.base.mreg.γ_pos]
  have a2 : payLow W.toVData lbar ≤ W.prod.ω := by
    unfold payLow
    linarith [mul_nonneg (show 0 ≤ 1 - W.tlo by linarith [T.base.tlo_le, T.base.thi_le_one]) hl]
  -- the two factors together are at least one
  have h6 : 1 ≤ (allTop W.toVData Kb / (eatPart W.toVData i * (W.ℓ j * payLow W.toVData lbar))) ^ W.σ i
      * (W.ℓ j * W.prod.ω / (eatPart W.toVData i * (W.x0 i * capLow W.toVData lbar))) ^ W.σ i := by
    have b1 := mul_pos hE.1 (mul_pos hℓ T.payLow_pos)
    have b2 := mul_pos hE.1 (mul_pos hx T.capLow_pos)
    rw [← Real.mul_rpow (div_pos T.allTop_pos b1).le (div_pos (mul_pos hℓ hω) b2).le]
    refine Real.one_le_rpow ?_ (by linarith [T.base.σ_gt_one i])
    rw [div_mul_div_comm, one_le_div (mul_pos b1 b2)]
    have c1 : eatPart W.toVData i * (W.ℓ j * payLow W.toVData lbar) ≤ W.ℓ j * W.prod.ω :=
      (mul_le_of_le_one_left (mul_pos hℓ T.payLow_pos).le hE.2.le).trans (mul_le_mul_of_nonneg_left a2 hℓ.le)
    have c2 : eatPart W.toVData i * (W.x0 i * capLow W.toVData lbar) ≤ allTop W.toVData Kb :=
      (mul_le_of_le_one_left (mul_pos hx T.capLow_pos).le hE.2.le).trans ((mul_le_of_le_one_left T.capLow_pos.le hx1).trans a1)
    calc _ ≤ W.ℓ j * W.prod.ω * allTop W.toVData Kb := mul_le_mul c1 c2 b2.le (mul_pos hℓ hω).le
      _ = _ := mul_comm _ _
  unfold gapNeeded at h4
  have h7 := mul_pos h1 h2
  have h8 : W.P.β j * ((allTop W.toVData Kb / (eatPart W.toVData i * (W.ℓ j * payLow W.toVData lbar))) ^ W.σ i
      * (W.ℓ j * W.prod.ω / (eatPart W.toVData i * (W.x0 i * capLow W.toVData lbar))) ^ W.σ i) < W.P.β i := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ h5.le) h4
    rw [mul_assoc]
    exact le_mul_of_one_le_left h7.le h3
  exact ⟨(le_mul_of_one_le_right h5.le h6).trans_lt h8, h8⟩

/-- A worker eats at least the owners' part of its pay. -/
theorem worker_low {i j : I} (hi : P i) (hj : ¬ P j) (n : IHist S) :
    eatPart W.toVData i * W.y (capTot W.P) z j n ≤ eatN W (capTot W.P) z a j n := by
  have hβ := (less_patient T hi hj).1.le
  have hd : 0 < 1 - W.P.δ := by linarith [T.base.δ_lt_one]
  have hσ := T.one_σ j i
  have hσ1 := T.base.σ_gt_one i
  have hp := Real.rpow_pos_of_pos hd (1 - W.σ i)
  have h1 : W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) ≤ W.P.β i * (1 - W.P.δ) ^ (1 - W.σ i) := by
    rw [hσ]; exact mul_le_mul_of_nonneg_right hβ hp.le
  have hu := h1.trans_lt (T.uses i hi)
  have hy : ∀ m, 0 < W.y (capTot W.P) z j m := fun m => by
    rw [VInf.Plain.y]; exact mul_pos (T.works hj) (all_links T h m).covers.2
  have h3 := spends T.base T.ok hu (bestAt_of_vote h j) n
    (fun m _ => CompleteLoopGroupExit.return_left T.base (all_links T h m)) (fun m _ => (hy m).le)
  have h4 : thrift W.toVData j ≤ thrift W.toVData i := by
    unfold thrift
    rw [hσ] at h1 ⊢
    exact Real.rpow_le_rpow (mul_nonneg (T.base.reg.β_pos j).le hp.le) h1 (one_div_nonneg.2 (by linarith))
  have h5 := thrift_mem T.base hu
  have h6 := mul_nonneg (ret_pos T h n).le (carried_nonneg T h j n)
  refine le_trans ?_ h3
  unfold eatPart
  exact mul_le_mul (by linarith) (by linarith) (hy n).le (by linarith)

/-- Pay under any split on the ballot, between two numbers of units of output. -/
theorem pay_bounds {t : IHist S → ℝ} (ht : ∀ m, t m ∈ Set.Icc (W.lo m) (W.hi m)) (j : I) (n : IHist S) :
    W.ℓ j * payLow W.toVData lbar * yN (W.full (capTot W.P)) plain z n ≤ W.y (capTot W.P) (withSplit z t) j n ∧
      W.y (capTot W.P) (withSplit z t) j n ≤ W.ℓ j * W.prod.ω * yN (W.full (capTot W.P)) plain z n := by
  have hY := out_pos T h n
  have hℓ := T.base.ℓ_nonneg j
  have e : W.y (capTot W.P) (withSplit z t) j n
      = W.ℓ j * ((W.prod.ω - (1 - t n) * W.lam n) * yN (W.full (capTot W.P)) plain z n) := by rw [VInf.Plain.y]; rfl
  have h1 : W.tlo ≤ t n := (W.keep.lo_ge n).trans (ht n).1
  have h2 : t n ≤ W.thi := (ht n).2.trans (W.keep.hi_le n)
  have h3 : (1 - t n) * W.lam n ≤ (1 - W.tlo) * lbar := mul_le_mul (by linarith) (T.ok.lam_le n) (T.ok.lam_nonneg n)
    (by linarith [T.base.tlo_le, T.base.thi_le_one])
  have h4 : 0 ≤ (1 - t n) * W.lam n := mul_nonneg (by linarith [T.base.thi_le_one]) (T.ok.lam_nonneg n)
  rw [e, mul_assoc, mul_assoc]
  unfold payLow
  exact ⟨mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hY.le) hℓ,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hY.le) hℓ⟩

omit [Fintype S] [Nonempty S] [W.Plain] T h in
theorem pay_same (j : I) : W.y (capTot W.P) (withSplit z fun m => z m 2) j = W.y (capTot W.P) z j := funext fun n => by
  rw [pay_split]; simp

omit [Fintype S] [Nonempty S] [W.Plain] T h in
theorem ret_same : W.r (capTot W.P) (withSplit z fun m => z m 2) = W.r (capTot W.P) z := funext fun n => by
  rw [ret_split]; simp

/-! ### Workers never save -/

/-- What a unit is worth to a worker who eats at least a part of its pay, against what it is worth to an owner. -/
theorem worker_worth {i j : I} (hi : P i) (hj : ¬ P j) (n : IHist S) {x : ℝ}
    (hx : eatPart W.toVData i * (W.ℓ j * payLow W.toVData lbar) * yN (W.full (capTot W.P)) plain z n ≤ x) :
    x ^ (-W.σ i) ≤ (allTop W.toVData Kb / (eatPart W.toVData i * (W.ℓ j * payLow W.toVData lbar))) ^ W.σ i
      * eatN W (capTot W.P) z a i n ^ (-W.σ i) := by
  have hY := out_pos T h n
  have h1 := worth_apart (σ := W.σ i) (by linarith [T.base.σ_gt_one i]) (h.pos i n)
    (mul_pos (mul_pos (T.eatPart_mem hi).1 (mul_pos (T.works hj) T.payLow_pos)) hY) (mul_pos T.allTop_pos hY) (owner_top T h hi n) hx
  rwa [mul_div_mul_right _ _ hY.ne'] at h1

/-- What a unit is worth to an owner where no worker brings claims in, against what it is worth to a worker who eats at most its pay. -/
theorem owner_worth {i j : I} (hi : P i) (hj : ¬ P j) {n : IHist S} {x : ℝ} (hx0 : 0 < x)
    (hx : x ≤ W.ℓ j * W.prod.ω * yN (W.full (capTot W.P)) plain z n)
    (h0 : ∀ j, ¬ P j → ain (W.house (capTot W.P)) j (a j) n = 0) :
    eatN W (capTot W.P) z a i n ^ (-W.σ i) ≤ (W.ℓ j * W.prod.ω / (eatPart W.toVData i * (W.x0 i * capLow W.toVData lbar))) ^ W.σ i
      * x ^ (-W.σ i) := by
  have hY := out_pos T h n
  have h1 := worth_apart (σ := W.σ i) (by linarith [T.base.σ_gt_one i]) hx0
    (mul_pos (mul_pos (T.eatPart_mem hi).1 (mul_pos (T.owners.own i hi) T.capLow_pos)) hY)
    (mul_pos (mul_pos (T.works hj) T.base.mreg.ω_pos) hY) hx (owner_low T h hi h0)
  rwa [mul_div_mul_right _ _ hY.ne'] at h1

omit [Nonempty S] [W.Plain] h in
/-- Odds of two people, by date. -/
theorem odds_by {i j : I} (n : IHist S) : (W.P.β j / W.P.β i) ^ n.1 * odds W i n = odds W j n := by
  unfold odds
  rw [← mul_assoc, ← mul_pow, div_mul_cancel₀ _ (T.base.reg.β_pos i).ne']

/-- What a unit is worth to a worker, seen from the start, against what it is worth to an owner. -/
theorem worth_date {i j : I} (hi : P i) (hj : ¬ P j) (n : IHist S) : wt W (capTot W.P) z a j n
    ≤ (W.P.β j / W.P.β i) ^ n.1 * (allTop W.toVData Kb / (eatPart W.toVData i * (W.ℓ j * payLow W.toVData lbar))) ^ W.σ i
      * wt W (capTot W.P) z a i n := by
  have h1 := worker_worth T h hi hj n (x := eatN W (capTot W.P) z a j n) (by
    refine le_trans ?_ (worker_low T h hi hj n)
    have := (pay_bounds T h (t := fun m => z m 2) h.split_mem j n).1
    rw [pay_same] at this
    have := mul_le_mul_of_nonneg_left this (T.eatPart_mem hi).1.le
    linarith)
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ odds W j n from (mul_pos (pow_pos (T.base.reg.β_pos j) _) (T.ok.pr_pos n)).le)
  have e1 : wt W (capTot W.P) z a j n = odds W j n * eatN W (capTot W.P) z a j n ^ (-W.σ i) := by rw [← T.one_σ j i]; rfl
  have e2 : wt W (capTot W.P) z a i n = odds W i n * eatN W (capTot W.P) z a i n ^ (-W.σ i) := rfl
  rw [e1, e2]
  rw [← odds_by T (i := i) (j := j) n] at h2 ⊢
  refine h2.trans (le_of_eq ?_)
  ring

/-- **A claim is never worth more to a worker than to an owner, times a factor that shrinks with the date (PROVED).** Closures included. -/
theorem claim_worth {i j : I} (hi : P i) (hj : ¬ P j) : ∀ (r : ℕ) (n : IHist S), k + 1 ≤ row (itree S) W.kap n + r →
    wt W (capTot W.P) z a j n * claimPrice W (capTot W.P) z a k j n
      ≤ (W.P.β j / W.P.β i) ^ n.1 * (allTop W.toVData Kb / (eatPart W.toVData i * (W.ℓ j * payLow W.toVData lbar))) ^ W.σ i
        * (wt W (capTot W.P) z a i n * claimPrice W (capTot W.P) z a k i n) := by
  set B := (allTop W.toVData Kb / (eatPart W.toVData i * (W.ℓ j * payLow W.toVData lbar))) ^ W.σ i with hB
  have hB0 : 0 < B := (T.factors hi hj).1
  set ρ := W.P.β j / W.P.β i with hρ
  have hρ0 : 0 < ρ := div_pos (T.base.reg.β_pos j) (T.base.reg.β_pos i)
  have hρ1 : ρ ≤ 1 := (div_le_one (T.base.reg.β_pos i)).2 (less_patient T hi hj).1.le
  have hq : ∀ n, 1 ≤ claimPrice W (capTot W.P) z a k i n := fun n => (price_is_mean T.base T.ok h (owner_carries T h hi) n).2
  have hwi := fun n => wt_pos T.base T.ok h i n
  have hw := worth_date T h hi hj
  have easy : ∀ n, ¬ Full W (capTot W.P) a j n → wt W (capTot W.P) z a j n * claimPrice W (capTot W.P) z a k j n
      ≤ ρ ^ n.1 * B * (wt W (capTot W.P) z a i n * claimPrice W (capTot W.P) z a k i n) := fun n hF => by
    rw [(claim_fix T.ok j n).2 hF, mul_one]
    exact (hw n).trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (hwi n).le (hq n)) (mul_pos (pow_pos hρ0 _) hB0).le)
  intro r
  induction r with
  | zero => intro n hn; have := T.ok.rows n; omega
  | succ r ih =>
    intro n hn
    by_cases hF : Full W (capTot W.P) a j n
    swap; · exact easy n hF
    rw [(claim_fix T.ok j n).1 hF, wt_mean T.ok h, (price_is_mean T.base T.ok h (owner_carries T h hi) n).1, wt_mean T.ok h]
    have hd : 0 ≤ 1 - W.P.δ := by linarith [T.base.δ_lt_one]
    have h1 : ∀ s, wt W (capTot W.P) z a j (ich n s) * paysAt W (capTot W.P) z (claimPrice W (capTot W.P) z a k j) (ich n s)
        ≤ ρ ^ (n.1 + 1) * B * (wt W (capTot W.P) z a i (ich n s)
          * paysAt W (capTot W.P) z (claimPrice W (capTot W.P) z a k i) (ich n s)) := fun s => by
      have g1 : wt W (capTot W.P) z a j (ich n s) * claimPrice W (capTot W.P) z a k j (ich n s)
          ≤ ρ ^ (n.1 + 1) * B * (wt W (capTot W.P) z a i (ich n s) * claimPrice W (capTot W.P) z a k i (ich n s)) := by
        by_cases hF' : Full W (capTot W.P) a j (ich n s)
        · refine ih (ich n s) ?_
          have := CoreOneWhenUnlike.row_shut W.kap n s hF'.1
          omega
        · exact easy _ hF'
      have g2 : wt W (capTot W.P) z a j (ich n s) ≤ ρ ^ (n.1 + 1) * B * wt W (capTot W.P) z a i (ich n s) := hw (ich n s)
      have g3 : 0 ≤ W.r (capTot W.P) z (ich n s) - (1 - W.P.δ) :=
        sub_nonneg.2 (CompleteLoopGroupExit.return_left T.base (all_links T h _))
      have g4 := mul_le_mul_of_nonneg_right g2 g3
      have g5 := mul_le_mul_of_nonneg_left g1 hd
      unfold paysAt
      linarith
    refine (sum_le_sum fun s _ => h1 s).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hρ0.le hρ1 (Nat.le_succ _)) hB0.le) ?_
    rw [← wt_mean T.ok h, ← (price_is_mean T.base T.ok h (owner_carries T h hi) n).1]
    exact mul_nonneg (hwi n).le (by linarith [hq n])

/-- **Workers never save (PROVED)**, in every outcome. No floor under capital is asked for. At the first node where a worker saved, no worker would bring claims in, so
an owner eats well there against the worker. An owner values the claim more from then on, and does not buy it. -/
theorem workers_idle {j : I} (hj : ¬ P j) (n : IHist S) : a j n = 0 := by
  obtain ⟨i, hi⟩ := T.some_owner
  have step : ∀ n, (∀ j, ¬ P j → ain (W.house (capTot W.P)) j (a j) n = 0) → ∀ j, ¬ P j → a j n = 0 := fun n h0 j hj => by
    by_contra hne
    have hpos : 0 < a j n := lt_of_le_of_ne (h.limits j n).1 (Ne.symm hne)
    by_cases hk : W.kap n = 0
    · have h1 := (h.limits j n).2 hk
      rw [h0 j hj, mul_zero] at h1
      linarith
    set ρ := W.P.β j / W.P.β i with hρ
    have hβi := T.base.reg.β_pos i
    have hρ0 : 0 < ρ := div_pos (T.base.reg.β_pos j) hβi
    obtain ⟨hB0, hA0, -⟩ := T.factors hi hj
    have hap := (less_patient T hi hj).2
    set B := (allTop W.toVData Kb / (eatPart W.toVData i * (W.ℓ j * payLow W.toVData lbar))) ^ W.σ i with hB
    set A := (W.ℓ j * W.prod.ω / (eatPart W.toVData i * (W.x0 i * capLow W.toVData lbar))) ^ W.σ i with hA
    have hwi := wt_pos T.base T.ok h i n
    have hwj := wt_pos T.base T.ok h j n
    have hd : 0 ≤ 1 - W.P.δ := by linarith [T.base.δ_lt_one]
    -- the worker values the claim at least at a unit
    have h1 := mul_le_mul_of_nonneg_left (carried_is_worth T.base T.ok h hpos) hwj.le
    rw [mul_one, wt_mean T.ok h] at h1
    have h2 : ∑ s, wt W (capTot W.P) z a j (ich n s) * paysAt W (capTot W.P) z (claimPrice W (capTot W.P) z a k j) (ich n s)
        ≤ ρ ^ (n.1 + 1) * B * ∑ s, wt W (capTot W.P) z a i (ich n s)
          * paysAt W (capTot W.P) z (claimPrice W (capTot W.P) z a k i) (ich n s) := by
      rw [mul_sum]
      refine sum_le_sum fun s _ => ?_
      have g1 : _ ≤ ρ ^ (n.1 + 1) * B * _ := claim_worth T h hi hj (k + 1) (ich n s) (Nat.le_add_left _ _)
      have g2 : wt W (capTot W.P) z a j (ich n s) ≤ ρ ^ (n.1 + 1) * B * wt W (capTot W.P) z a i (ich n s) :=
        worth_date T h hi hj (ich n s)
      have g4 := mul_le_mul_of_nonneg_right g2 (sub_nonneg.2 (CompleteLoopGroupExit.return_left T.base (all_links T h (ich n s))))
      have g5 := mul_le_mul_of_nonneg_left g1 hd
      unfold paysAt
      linarith
    rw [← wt_mean T.ok h i, ← (price_is_mean T.base T.ok h (owner_carries T h hi) n).1,
      (claim_fix T.ok i n).2 fun hF => hk hF.1, mul_one] at h2
    -- and yet eats at most its pay, against an owner who eats well
    have h3 : wt W (capTot W.P) z a i n * ρ ^ n.1 ≤ A * wt W (capTot W.P) z a j n := by
      have g1 := owner_worth T h hi hj (n := n) (x := eatN W (capTot W.P) z a j n) (h.pos j n) (by
        have g2 := (pay_bounds T h (t := fun m => z m 2) h.split_mem j n).2
        rw [pay_same] at g2
        refine le_trans ?_ g2
        show W.r (capTot W.P) z n * ain (W.house (capTot W.P)) j (a j) n + W.y (capTot W.P) z j n - a j n ≤ _
        rw [h0 j hj, mul_zero]; linarith) h0
      have g3 := mul_le_mul_of_nonneg_left g1 (show 0 ≤ odds W j n from (mul_pos (pow_pos (T.base.reg.β_pos j) _) (T.ok.pr_pos n)).le)
      have e1 : wt W (capTot W.P) z a j n = odds W j n * eatN W (capTot W.P) z a j n ^ (-W.σ i) := by rw [← T.one_σ j i]; rfl
      have e2 : wt W (capTot W.P) z a i n = odds W i n * eatN W (capTot W.P) z a i n ^ (-W.σ i) := rfl
      rw [e1, e2]
      rw [← odds_by T (i := i) (j := j) n] at g3 ⊢
      linarith
    have h4 := h1.trans h2
    have h5 := mul_le_mul_of_nonneg_left h4 hA0.le
    have h6 := h3.trans h5
    rw [pow_succ] at h6
    have h7 : 0 < wt W (capTot W.P) z a i n * ρ ^ n.1 := mul_pos hwi (pow_pos hρ0 _)
    have h8 : ρ * (B * A) < 1 := by
      rw [hρ, div_mul_eq_mul_div, div_lt_one hβi]; exact hap
    have h9 := mul_lt_mul_of_pos_left h8 h7
    linarith
  have all : ∀ n, ∀ j, ¬ P j → ain (W.house (capTot W.P)) j (a j) n = 0 := fun n => by
    refine (itree S).induction (fun n => ∀ j, ¬ P j → ain (W.house (capTot W.P)) j (a j) n = 0) (fun n hn j hj => ?_)
      (fun n m hn ih j hj => ?_) n
    · rw [CoreReads.ain_root hn, T.owners.rest j hj, zero_mul]
    · rw [CoreReads.ain_next hn]; exact step m ih j hj
  exact step n (all n) j hj

/-- A claim can't return more under another split than a fixed number of times what it returns now. -/
theorem ret_other {t : IHist S → ℝ} (ht : ∀ m, t m ∈ Set.Icc (W.lo m) (W.hi m)) (n : IHist S) :
    W.r (capTot W.P) (withSplit z t) n ≤ W.prod.α / capLow W.toVData lbar * W.r (capTot W.P) z n := by
  have L := all_links T h n
  have hK := L.owned.1
  have hY := out_pos T h n
  have hc := T.capLow_pos
  have e1 := all_ret L
  have e2 : W.r (capTot W.P) (withSplit z t) n * kN (W.full (capTot W.P)) plain z n
      = (W.prod.α - t n * W.lam n) * yN (W.full (capTot W.P)) plain z n
        + (rnN (W.full (capTot W.P)) plain z n - iN (W.full (capTot W.P)) plain z n)
        + (1 - W.P.δ) * kN (W.full (capTot W.P)) plain z n := by
    rw [ret_split, sub_mul, e1, div_mul_cancel₀ _ hK.ne']; ring
  have h0 : 0 ≤ t n := T.base.tlo_nonneg.trans ((W.keep.lo_ge n).trans (ht n).1)
  have h1 := mul_nonneg h0 (T.ok.lam_nonneg n)
  have h2 : z n 2 * W.lam n ≤ W.thi * lbar := mul_le_mul ((W.full (capTot W.P)).wide (h.split_mem n)).2 (T.ok.lam_le n)
    (T.ok.lam_nonneg n) (T.base.tlo_nonneg.trans T.base.tlo_le)
  have h3 : capLow W.toVData lbar ≤ W.prod.α - z n 2 * W.lam n := by unfold capLow; linarith
  have h4 : capLow W.toVData lbar ≤ W.prod.α := by
    unfold capLow; linarith [mul_nonneg (T.base.tlo_nonneg.trans T.base.tlo_le) T.base.lbar_nonneg]
  have hX : 0 ≤ (rnN (W.full (capTot W.P)) plain z n - iN (W.full (capTot W.P)) plain z n)
      + (1 - W.P.δ) * kN (W.full (capTot W.P)) plain z n :=
    add_nonneg (sub_nonneg.2 (L.capacity.2.1.trans_eq (by rw [topUpN_zero _ _ _ T.rent_only, add_zero]))) (mul_nonneg (by linarith [T.base.δ_lt_one]) hK.le)
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  refine le_of_mul_le_mul_right ?_ hK
  have g1 := mul_le_mul_of_nonneg_right h4 hX
  have g2 : (W.prod.α - t n * W.lam n) * capLow W.toVData lbar ≤ W.prod.α * (W.prod.α - z n 2 * W.lam n) :=
    mul_le_mul (by linarith) h3 hc.le T.base.mreg.α_pos.le
  have g3 := mul_le_mul_of_nonneg_right g2 hY.le
  calc W.r (capTot W.P) (withSplit z t) n * capLow W.toVData lbar * kN (W.full (capTot W.P)) plain z n
      = W.r (capTot W.P) (withSplit z t) n * kN (W.full (capTot W.P)) plain z n * capLow W.toVData lbar := by ring
    _ ≤ W.prod.α * (W.r (capTot W.P) z n * kN (W.full (capTot W.P)) plain z n) := by rw [e1, e2]; linarith
    _ = _ := by ring

/-- **Workers would not save under any other path of splits either (PROVED).** The price of a claim while financing is shut is the owner's. -/
theorem workers_idle_on {t : IHist S → ℝ} (ht : ∀ m, t m ∈ Set.Icc (W.lo m) (W.hi m)) {j : I} (hj : ¬ P j) :
    Idles W (capTot W.P) (withSplit z t) j := by
  obtain ⟨i, hi⟩ := T.some_owner
  have h0 : ∀ n, ∀ j, ¬ P j → ain (W.house (capTot W.P)) j (a j) n = 0 := fun n j hj => by
    rcases hp : ipar n with _ | m
    · rw [CoreReads.ain_root hp, T.owners.rest j hj, zero_mul]
    · rw [CoreReads.ain_next hp]; exact workers_idle T h hj m
  obtain ⟨hB0, hA0, hκ⟩ := T.factors hi hj
  have hap := T.apart i j hi hj
  have hlp := (less_patient T hi hj).1
  unfold gapNeeded at hap
  have hβi := T.base.reg.β_pos i
  have hβj := T.base.reg.β_pos j
  set ρ := W.P.β j / W.P.β i with hρ
  have hρ0 : 0 < ρ := div_pos hβj hβi
  have hρ1 : ρ ≤ 1 := (div_le_one hβi).2 hlp.le
  set B := (allTop W.toVData Kb / (eatPart W.toVData i * (W.ℓ j * payLow W.toVData lbar))) ^ W.σ i with hB
  set A := (W.ℓ j * W.prod.ω / (eatPart W.toVData i * (W.x0 i * capLow W.toVData lbar))) ^ W.σ i with hA
  set κ' := W.prod.α / capLow W.toVData lbar with hκ'
  set q := claimPrice W (capTot W.P) z a k i with hq
  have hX0 : 0 < κ' * B := mul_pos (by linarith) hB0
  have hρX : ρ * (κ' * B) * A ≤ 1 := by
    have : ρ * (κ' * B) * A = W.P.β j * (κ' * B * A) / W.P.β i := by rw [hρ]; ring
    rw [this, div_le_one hβi]; exact hap.le
  have hwi := fun n => wt_pos T.base T.ok h i n
  have hq1 : ∀ n, 1 ≤ q n := fun n => (price_is_mean T.base T.ok h (owner_carries T h hi) n).2
  have hd : 0 ≤ 1 - W.P.δ := by linarith [T.base.δ_lt_one]
  have hodds : ∀ n, 0 < odds W j n := fun n => mul_pos (pow_pos hβj _) (T.ok.pr_pos n)
  have hpos : ∀ n, 0 < W.y (capTot W.P) (withSplit z t) j n := fun n =>
    (mul_pos (mul_pos (T.works hj) T.payLow_pos) (out_pos T h n)).trans_le (pay_bounds T h ht j n).1
  have hE := T.eatPart_mem hi
  -- what a unit is worth to the worker who eats its pay on the other path
  have up : ∀ n, odds W j n * W.y (capTot W.P) (withSplit z t) j n ^ (-W.σ j) ≤ ρ ^ n.1 * B * wt W (capTot W.P) z a i n := fun n => by
    have g1 := (pay_bounds T h ht j n).1
    have g2 := worker_worth T h hi hj n (x := W.y (capTot W.P) (withSplit z t) j n) (by
      refine le_trans ?_ g1
      have := mul_pos (mul_pos (T.works hj) T.payLow_pos) (out_pos T h n)
      have := mul_le_of_le_one_left this.le hE.2.le
      linarith)
    have g3 := mul_le_mul_of_nonneg_left g2 (hodds n).le
    rw [T.one_σ j i]
    refine g3.trans (le_of_eq ?_)
    rw [← odds_by T (i := i) (j := j) n]
    show _ = _ * (odds W i n * eatN W (capTot W.P) z a i n ^ (-W.σ i))
    ring
  have low : ∀ n, ρ ^ n.1 * wt W (capTot W.P) z a i n ≤ A * (odds W j n * W.y (capTot W.P) (withSplit z t) j n ^ (-W.σ j)) := fun n => by
    have g2 := owner_worth T h hi hj (n := n) (hpos n) (pay_bounds T h ht j n).2 (h0 n)
    have g3 := mul_le_mul_of_nonneg_left g2 (hodds n).le
    rw [T.one_σ j i]
    rw [← odds_by T (i := i) (j := j) n] at g3 ⊢
    show _ * (odds W i n * eatN W (capTot W.P) z a i n ^ (-W.σ i)) ≤ _
    linarith
  refine ⟨fun n => κ' * B * ρ ^ n.1 * wt W (capTot W.P) z a i n * (q n - 1), fun n => ?_, fun n hn => ?_, fun n => ?_⟩
  · exact mul_nonneg (mul_pos (mul_pos hX0 (pow_pos hρ0 _)) (hwi n)).le (by linarith [hq1 n])
  · have g1 := (claim_fix (z := z) (a := a) (c := capTot W.P) T.ok i n).2 fun hF => hn hF.1
    show _ * (claimPrice W (capTot W.P) z a k i n - 1) = 0
    rw [g1, sub_self, mul_zero]
  have h1 : ∀ s, odds W j (ich n s) * W.y (capTot W.P) (withSplit z t) j (ich n s) ^ (-W.σ j) * W.r (capTot W.P) (withSplit z t) (ich n s)
      + κ' * B * ρ ^ (ich n s).1 * wt W (capTot W.P) z a i (ich n s) * (q (ich n s) - 1) * (1 - W.P.δ)
      ≤ κ' * B * ρ ^ (n.1 + 1) * (wt W (capTot W.P) z a i (ich n s) * paysAt W (capTot W.P) z q (ich n s)) := fun s => by
    have g1 := up (ich n s)
    have g2 := ret_other T h ht (ich n s)
    have g3 := mul_le_mul_of_nonneg_left g2 (mul_pos (hodds (ich n s)) (Real.rpow_pos_of_pos (hpos (ich n s)) (-W.σ j))).le
    have g4 := mul_le_mul_of_nonneg_right g1 (mul_pos (show 0 < κ' by linarith) (ret_pos T h (ich n s))).le
    have e : (ich n s).1 = n.1 + 1 := rfl
    rw [e] at g4 ⊢
    unfold paysAt
    linarith
  refine (sum_le_sum fun s _ => h1 s).trans ?_
  rw [← mul_sum, ← wt_mean T.ok h, ← (price_is_mean T.base T.ok h (owner_carries T h hi) n).1, ← hq]
  -- it is worth less than a unit to the worker
  have g1 := low n
  have hw' : 0 < ρ ^ n.1 * wt W (capTot W.P) z a i n := mul_pos (pow_pos hρ0 _) (hwi n)
  have g2 : ρ * (κ' * B) * (ρ ^ n.1 * wt W (capTot W.P) z a i n) ≤ odds W j n * W.y (capTot W.P) (withSplit z t) j n ^ (-W.σ j) := by
    refine (mul_le_mul_of_nonneg_left g1 (mul_pos hρ0 hX0).le).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (mul_pos (hodds n) (Real.rpow_pos_of_pos (hpos n) _)).le hρX
  have g3 : ρ * (κ' * B * (ρ ^ n.1 * wt W (capTot W.P) z a i n) * (q n - 1)) ≤ κ' * B * (ρ ^ n.1 * wt W (capTot W.P) z a i n) * (q n - 1) :=
    mul_le_of_le_one_left (mul_nonneg (mul_pos hX0 hw').le (by linarith [hq1 n])) hρ1
  rw [pow_succ]
  linarith

end Outcome

/-! ## Two charters -/

/-- One head, one vote, by more than half. -/
noncomputable def headsRule (I : Type*) [Fintype I] [DecidableEq I] : VotingRulesOnMenu.VotingRule I where
  weights := fun _ _ => 1
  quota := 1 / 2
  weights_nonneg := fun _ _ _ => zero_le_one

/-- The same people, technology, shocks and first claims under another voting rule from the start. -/
noncomputable def charter (W : VInf S I κ J) (r : VotingRulesOnMenu.VotingRule I) : VInf S I κ J :=
  { { W.toVData with rule := r } with lam := W.lam, kap := W.kap, pr := W.pr }

instance (W : VInf S I κ J) (r : VotingRulesOnMenu.VotingRule I) : (charter W r).Plain := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A town stays a town under another voting rule. -/
theorem Town.under (T : Town W P lbar k Kb) {r : VotingRulesOnMenu.VotingRule I} (hq : 1 / 2 ≤ r.quota)
    (hc : ∀ j, Continuous fun x => r.weights x j) : Town (charter W r) P lbar k Kb :=
  { base := { T.base with quota := hq, weights_cont := hc }
    ok := ⟨T.ok.lam_nonneg, T.ok.lam_le, T.ok.open_or, T.ok.rows, T.ok.pr_pos, T.ok.pr_root, T.ok.pr_sum⟩
    rent_only := T.rent_only, lasts := T.lasts, needs := T.needs, start := T.start, top := T.top, plenty := T.plenty
    owners := ⟨T.owners.β, T.owners.σ, T.owners.own, T.owners.ℓ, T.owners.rest⟩
    some_owner := T.some_owner, rest := T.rest, one_σ := T.one_σ, uses := T.uses, apart := T.apart }

/-- **There is an outcome (PROVED)**, from the core's existence theorem. -/
theorem Town.outcome [Nonempty S] [DecidableEq S] [W.Plain] (T : Town W P lbar k Kb) : ∃ z a, W.VoteEq (capTot W.P) z a := by
  obtain ⟨i, hi⟩ := T.some_owner
  have : Nonempty I := ⟨i⟩
  have hj : ∀ j, 0 < W.ℓ j ∨ W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1 := fun j => by
    by_cases hj : P j
    · exact Or.inr (T.uses j hj)
    · exact Or.inl (T.works hj)
  obtain ⟨m0, M, c, ch, z, a, h1, h2, hv, h3, h4, hfull, hzB⟩ := vote_equilibrium_no_last_date T.base T.ok hj
  have hc : c ≤ capTot W.P := floor_low T.base T.ok T.start T.top T.plenty h1 (fun n => (h3 n).1)
    (fun n => (CompleteLoopWitness.links_of_vote T.base T.ok.lam_nonneg T.ok.lam_le hv h1 h2 h3
      (fun n => (h4 n).1) hfull hzB n).1) hfull
  have hg := good_of_vote T.base T.ok T.rent_only T.lasts T.needs T.start T.top T.plenty hc hv
  have hz : ∀ c', c' ≤ capTot W.P → ∀ n, baseN (W.full c') z n = 0 := fun c' h n => by
    have e : CompleteLoopVoteTree.cap (W.full c') z n = capTot W.P := capacity_stays T.base T.lasts hg n
    unfold baseN
    rw [e, show (W.full c').dc = 0 from T.lasts, show (W.full c').cl n = c' from rfl, max_eq_left (by linarith), mul_zero]
  exact ⟨z, a, floor_free (fun n => by rw [hz c hc, hz _ le_rfl]) hv⟩

section Charters

variable [Nonempty S] [W.Plain] (T : Town W P lbar k Kb)
include T

/-- **Votes by claims (PROVED).** In every outcome the owners decide at every node, the levy falls on work as far as the ballot allows, and the rule keeps itself. -/
theorem by_claims (hr : W.rule = VotingRulesOnMenu.majorityRule) (h : W.VoteEq (capTot W.P) z a) :
    (∀ n, 0 < W.lam n → z n 2 = W.tlo) ∧ KeepsItself W (capTot W.P) z a := by
  classical
  have hl := all_links T h
  obtain ⟨i, hi⟩ := T.some_owner
  have key := owners_keep T.base T.ok h hl (G := univ.filter P) (fun i hi n => by
    rw [VInf.Plain.lab]; exact T.rest i (mem_filter.1 hi).2) fun n => ?_
  · rw [VInf.Plain.lo] at key; exact key
  rw [VInf.Plain.rl, hr]
  have hx := part_nonneg T.base h hl n
  have h0 : ∀ j, ¬ P j → xN (W.full (capTot W.P)) plain z a n j = 0 := fun j hj => by
    refine div_eq_zero_iff.2 (Or.inl ?_)
    show ain (W.house (capTot W.P)) j (a j) n = 0
    rcases hp : ipar n with _ | m
    · rw [CoreReads.ain_root hp, T.owners.rest j hj, zero_mul]
    · rw [CoreReads.ain_next hp]; exact workers_idle T h hj m
  have h1 : 0 < xN (W.full (capTot W.P)) plain z a n i := CoreBrokenPromise.idle_owns h
    (fun j => mul_nonneg (T.base.x0_nonneg j) T.base.reg.K0_pos.le) (fun n => by rw [VInf.Plain.lab]; exact T.rest i hi) (hl n).owned.1
  have h2 : 0 < ∑ j ∈ univ.filter P, xN (W.full (capTot W.P)) plain z a n j :=
    h1.trans_le (single_le_sum (fun j _ => hx j) (mem_filter.2 ⟨mem_univ i, hi⟩))
  have h3 : ∑ j, xN (W.full (capTot W.P)) plain z a n j = ∑ j ∈ univ.filter P, xN (W.full (capTot W.P)) plain z a n j :=
    (sum_subset (filter_subset _ _) fun j _ hj => h0 j fun hP => hj (mem_filter.2 ⟨mem_univ j, hP⟩)).symm
  show 1 / 2 * ∑ j, xN (W.full (capTot W.P)) plain z a n j < ∑ j ∈ univ.filter P, xN (W.full (capTot W.P)) plain z a n j
  rw [h3]; linarith

/-- **Votes by heads (PROVED)**, when the workers are more than half. In every outcome they decide at every node, the levy falls on claims as far as the
ballot allows, and the rule keeps itself. -/
theorem by_heads [DecidablePred P] (hr : W.rule = headsRule I) (hm : Fintype.card I < 2 * (univ.filter fun j => ¬ P j).card)
    (h : W.VoteEq (capTot W.P) z a) : (∀ n, 0 < W.lam n → z n 2 = W.thi) ∧ KeepsItself W (capTot W.P) z a := by
  have hl := all_links T h
  have key := workers_keep T.base T.ok h hl (G := univ.filter fun j => ¬ P j) (fun j hj => T.owners.rest j (mem_filter.1 hj).2)
    (fun j hj => T.works (mem_filter.1 hj).2) (fun j hj n => workers_idle T h (mem_filter.1 hj).2 n)
    (fun j hj t ht => workers_idle_on T h ht (mem_filter.1 hj).2) fun n => ?_
  · rw [VInf.Plain.hi] at key; exact key
  rw [VInf.Plain.rl, hr]
  show 1 / 2 * ∑ _j : I, (1 : ℝ) < ∑ _j ∈ univ.filter fun j => ¬ P j, (1 : ℝ)
  rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one, card_univ]
  have : (Fintype.card I : ℝ) < 2 * ((univ.filter fun j => ¬ P j).card : ℝ) := by exact_mod_cast hm
  linarith

/-- **Votes by heads when the owners are more than half (PROVED).** Then this charter too puts the levy on work, and keeps itself. -/
theorem by_heads_of_owners [DecidablePred P] (hr : W.rule = headsRule I) (hm : Fintype.card I < 2 * (univ.filter P).card)
    (h : W.VoteEq (capTot W.P) z a) : (∀ n, 0 < W.lam n → z n 2 = W.tlo) ∧ KeepsItself W (capTot W.P) z a := by
  have key := owners_keep T.base T.ok h (all_links T h) (G := univ.filter P) (fun i hi n => by
    rw [VInf.Plain.lab]; exact T.rest i (mem_filter.1 hi).2) fun n => ?_
  · rw [VInf.Plain.lo] at key; exact key
  rw [VInf.Plain.rl, hr]
  show 1 / 2 * ∑ _j : I, (1 : ℝ) < ∑ _j ∈ univ.filter P, (1 : ℝ)
  rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one, card_univ]
  have : (Fintype.card I : ℝ) < 2 * ((univ.filter P).card : ℝ) := by exact_mod_cast hm
  linarith

end Charters

/-- **The first charter decides who pays, for good (PROVED).** Take one town: the same people, technology, shocks and first claims. The workers are more
than half of the heads. Give it one of two charters at the start.

1. Under votes by claims there is an outcome. In every outcome the levy falls on work as far as the ballot allows, at every node where there is one.
2. Under votes by heads there is an outcome. In every outcome the levy falls on claims as far as the ballot allows.

In both, the voting rule keeps itself: at no node does a coalition that is decisive under it gain from another path of rules. And in both the workers
own nothing at every node, so ownership never moves the votes. -/
theorem first_charter_decides [Nonempty S] [DecidableEq S] [DecidablePred P] (T : Town W P lbar k Kb)
    (hm : Fintype.card I < 2 * (univ.filter fun j => ¬ P j).card) :
    ((∃ z a, (charter W VotingRulesOnMenu.majorityRule).VoteEq (capTot W.P) z a) ∧
      ∀ z a, (charter W VotingRulesOnMenu.majorityRule).VoteEq (capTot W.P) z a → (∀ n, 0 < W.lam n → z n 2 = W.tlo) ∧
        KeepsItself (charter W VotingRulesOnMenu.majorityRule) (capTot W.P) z a ∧ ∀ j, ¬ P j → ∀ n, a j n = 0) ∧
    ((∃ z a, (charter W (headsRule I)).VoteEq (capTot W.P) z a) ∧
      ∀ z a, (charter W (headsRule I)).VoteEq (capTot W.P) z a → (∀ n, 0 < W.lam n → z n 2 = W.thi) ∧
        KeepsItself (charter W (headsRule I)) (capTot W.P) z a ∧ ∀ j, ¬ P j → ∀ n, a j n = 0) := by
  have T1 := T.under (r := VotingRulesOnMenu.majorityRule) le_rfl fun j => continuous_apply j
  have T2 := T.under (r := headsRule I) le_rfl fun _ => continuous_const
  refine ⟨⟨T1.outcome, fun z a h => ?_⟩, ⟨T2.outcome, fun z a h => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := by_claims T1 rfl h
    exact ⟨h1, h2, fun j hj n => workers_idle T1 h hj n⟩
  · obtain ⟨h1, h2⟩ := by_heads T2 rfl hm h
    exact ⟨h1, h2, fun j hj n => workers_idle T2 h hj n⟩

/-! ## Yearly numbers -/

section Witness

open CompleteLoopTreeRangeWitness CompleteLoopCapitalRange CompleteLoopRepairInfinite CompleteLoopVoteTreeJoin CompleteLoopRepairTree
  CompleteLoopVoteTight CompleteLoopRepairLedger InstitutionalAccessControl CompleteLoopRepairRisk

/-- The yearly technology with three households: patience `0.94` where `o` says owner, and `b` elsewhere. Compute is `q`. -/
noncomputable def threeP (o : Fin 3 → Bool) (q b : ℝ) : CanonicalPrimitives (Fin 3) (Fin 1) (Fin 1) where
  β := fun j => if o j then 47 / 50 else b
  A := scarceP.A
  α := scarceP.α
  γ := scarceP.γ
  δ := scarceP.δ
  lam := scarceP.lam
  Lbar := scarceP.Lbar
  K0 := scarceP.K0
  x0 := fun _ => 1 / 3
  q := scarceP.q
  a := scarceP.a
  cap := fun _ => q
  retainedRate := scarceP.retainedRate
  floorRate := scarceP.floorRate

theorem threeP_regular {o : Fin 3 → Bool} {q b : ℝ} (hq : 0 < q) (hb : 0 < b) : Regular (threeP o q b) where
  β_pos := fun i => by show (0 : ℝ) < if o i then 47 / 50 else b; split_ifs <;> [norm_num; exact hb]
  A_pos := scarceP_regular.A_pos
  α_pos := scarceP_regular.α_pos
  α_lt_one := scarceP_regular.α_lt_one
  δ_le_one := scarceP_regular.δ_le_one
  K0_pos := scarceP_regular.K0_pos
  x0_pos := fun _ => by norm_num [threeP]
  x0_sum := by simp [threeP]
  Lbar_pos := scarceP_regular.Lbar_pos
  γ_pos := scarceP_regular.γ_pos
  γ_lt_one := scarceP_regular.γ_lt_one
  unitCost_pos := scarceP_regular.unitCost_pos
  cap_nonneg := fun _ => hq.le
  cap_pos := by simpa [threeP] using hq

/-- Three households. Owners never work and hold equal parts of all claims, and workers hold nothing and do equal parts of the work. The curvature is
`3/2`. The whole split of the levy is on the ballot. `m` is one over the number of owners, and `l` one over the number of workers. -/
noncomputable def threeD (o : Fin 3 → Bool) (m l q b : ℝ) : VData (Fin 3) (Fin 1) (Fin 1) where
  P := threeP o q b
  x0 := fun j => if o j then m else 0
  σ := fun _ => 3 / 2
  ℓ := fun j => if o j then 0 else l
  prod := fixedL (threeP o q b)
  work := fun _ _ _ => 0
  dc := 0
  bc := 100
  tlo := 0
  thi := 1
  rule := VotingRulesOnMenu.majorityRule

/-- The three households with the canonical institution's tight levy, and real shocks after which a failed repair shuts financing. -/
noncomputable def threeW (o : Fin 3 → Bool) (m l q b : ℝ) : VInf Bool (Fin 3) (Fin 1) (Fin 1) :=
  onTree shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP (threeD o m l q b) (1 / 10000)

instance (o : Fin 3 → Bool) (m l q b : ℝ) : (threeW o m l q b).Plain := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem threeD_base {o : Fin 3 → Bool} {m l q b : ℝ} (hq : 0 < q) (hb : 0 < b) (hb1 : b < 1) (hm : 0 < m) (hl : 0 < l)
    (hms : ∑ j, (if o j then m else 0) = 1) (hls : ∑ j, (if o j then 0 else l) = 1) : VoteBase (threeD o m l q b) (1 / 50) where
  reg := threeP_regular hq hb
  mreg := fixedL_reg (threeP_regular hq hb) (by norm_num [threeP, scarceP, ordP])
  top := fixedL_top (threeP_regular hq hb) (by norm_num [threeP, scarceP, ordP])
  β_lt_one := fun j => by show (if o j then 47 / 50 else b) < (1 : ℝ); split_ifs <;> [norm_num; exact hb1]
  σ_gt_one := fun _ => by norm_num [threeD]
  ℓ_nonneg := fun j => by show (0 : ℝ) ≤ if o j then 0 else l; split_ifs <;> [exact le_rfl; exact hl.le]
  ℓ_sum := hls
  δ_pos := by norm_num [threeD, threeP, scarceP, ordP]
  δ_lt_one := by norm_num [threeD, threeP, scarceP, ordP]
  lbar_nonneg := by norm_num
  tlo_nonneg := le_rfl
  tlo_le := by norm_num [threeD]
  thi_le_one := le_rfl
  cap_ok := by norm_num [threeD, fixedL, threeP, scarceP, ordP]
  wage_ok := by norm_num [threeD, fixedL, threeP, scarceP, ordP]
  x0_nonneg := fun j => by show (0 : ℝ) ≤ if o j then m else 0; split_ifs <;> [exact hm.le; exact le_rfl]
  x0_sum := hms
  able := fun j => by
    show (0 : ℝ) < (if o j then 0 else l) ∨ (0 : ℝ) < if o j then m else 0
    by_cases h : o j <;> simp [h, hm, hl]
  work_nonneg := fun _ _ _ _ _ => le_rfl
  work_sum := fun C K _ _ => by
    show ∑ _j : Fin 3, (0 : ℝ) = (1 - (threeP o q b).α - (threeP o q b).γ - (1 - (threeP o q b).α - (threeP o q b).γ)) * _
    simp
  dc_nonneg := le_rfl
  dc_lt_one := one_pos
  bc_pos := by norm_num [threeD]
  quota := le_rfl
  weights_cont := fun j => continuous_apply j

/-- **A yearly town (PROVED)**, for some patience of the workers above zero. It may be far below any yearly number. -/
theorem three_town {o : Fin 3 → Bool} {m l : ℝ} (hm : 0 < m) (hl : 0 < l) (hms : ∑ j, (if o j then m else 0) = 1)
    (hls : ∑ j, (if o j then 0 else l) = 1) :
    ∃ q b Kb : ℝ, 0 < q ∧ 0 < b ∧ b < 1 ∧ Town (threeW o m l q b) (fun j => o j = true) (1 / 50) 1 Kb := by
  obtain ⟨Kb, hKb, hKb0, hKbp⟩ := twin_level
  set q := computeAt (twinP 1) Kb with hq
  have hq0 : 0 < q := computeAt_pos (twinP_regular one_pos) hKbp
  -- an owner and a worker
  have hio : ∃ i, o i = true := by
    by_contra hno
    push Not at hno
    rw [sum_eq_zero fun j _ => ite_eq_right (hno j)] at hms
    exact zero_ne_one hms
  -- the number that patience has to beat does not depend on the workers' patience
  set X : ℝ := (threeP o q 1).α / capLow (threeD o m l q 1) (1 / 50)
    * (allTop (threeD o m l q 1) Kb / ((1 - (47 / 50 * (1 - (threeP o q 1).δ) ^ (1 - (3 / 2 : ℝ))) ^ (1 / (3 / 2 : ℝ)))
        * (l * payLow (threeD o m l q 1) (1 / 50)))) ^ (3 / 2 : ℝ)
    * (l * (fixedL (threeP o q 1)).ω / ((1 - (47 / 50 * (1 - (threeP o q 1).δ) ^ (1 - (3 / 2 : ℝ))) ^ (1 / (3 / 2 : ℝ)))
        * (m * capLow (threeD o m l q 1) (1 / 50)))) ^ (3 / 2 : ℝ) with hX
  have hX' : ∀ b i j, o i = true → ¬ o j = true → gapNeeded (threeD o m l q b) (1 / 50) Kb i j = X := fun b i j hi hj => by
    have e1 : (threeD o m l q b).P.β i = 47 / 50 := ite_eq_left hi
    have e2 : (threeD o m l q b).ℓ j = l := ite_eq_right hj
    have e3 : (threeD o m l q b).x0 i = m := ite_eq_left hi
    unfold gapNeeded eatPart CompleteLoopDebtOverhang.thrift
    rw [e1, e2, e3]
    rfl
  have hb0 : 0 < 1 / (2 * (|X| + 1)) := by positivity
  have hb1 : 1 / (2 * (|X| + 1)) < 1 := by rw [div_lt_one (by positivity)]; linarith [abs_nonneg X]
  set b := 1 / (2 * (|X| + 1)) with hb
  have hbX : b * X < 47 / 50 := by
    have h1 : b * X ≤ b * (|X| + 1) := mul_le_mul_of_nonneg_left (by linarith [le_abs_self X]) hb0.le
    have h2 : b * (|X| + 1) = 1 / 2 := by rw [hb]; field_simp
    linarith
  have hcq : capTot (threeP o q b) = q := by show ∑ _j : Fin 1, q = q; simp
  have ho := (twinRisk_ok hq0).2
  exact ⟨q, b, Kb, hq0, hb0, hb1,
    { base := threeD_base hq0 hb0 hb1 hm hl hms hls
      ok := ⟨ho.lam_nonneg, ho.lam_le, ho.open_or, ho.rows, ho.pr_pos, ho.pr_root, ho.pr_sum⟩
      rent_only := rfl
      lasts := rfl
      needs := fun C => CompleteLoopGroupExit.nothing_without_capital (threeP_regular hq0 hb0) C
      start := hKb0
      top := hKb
      plenty := by show (fixedL (threeP o q b)).D Kb ≤ capTot (threeP o q b); rw [hcq]; exact le_rfl
      owners :=
        { β := fun i j hi hj => by
            show (if o i then (47 / 50 : ℝ) else b) = if o j then 47 / 50 else b
            rw [ite_eq_left hi, ite_eq_left hj]
          σ := fun _ _ _ _ => rfl
          own := fun j hj => by show (0 : ℝ) < if o j then m else 0; rw [ite_eq_left hj]; exact hm
          ℓ := fun i j hi hj => by
            show (if o i then 0 else l) * _ = (if o j then 0 else l) * _
            rw [ite_eq_left hi, ite_eq_left hj, zero_mul, zero_mul]
          rest := fun j hj => ite_eq_right hj }
      some_owner := hio
      rest := fun i hi => ite_eq_left hi
      one_σ := fun _ _ => rfl
      uses := fun i hi => by
        have hd : (1 : ℝ) - (threeP o q b).δ = 23 / 25 := by norm_num [threeP, scarceP, ordP]
        show (if o i then (47 / 50 : ℝ) else b) * (1 - (threeP o q b).δ) ^ (1 - (3 / 2 : ℝ)) < 1
        rw [ite_eq_left hi, hd, show (1 : ℝ) - 3 / 2 = -(1 / 2) by norm_num]
        have h1 : (23 / 25 : ℝ) ^ (-(1 / 2) : ℝ) < 50 / 47 := by
          rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, inv_lt_comm₀ (by positivity) (by norm_num)]
          exact Real.lt_sqrt_of_sq_lt (by norm_num)
        linarith
      apart := fun i j hi hj => by
        show (if o j then (47 / 50 : ℝ) else b) * gapNeeded (threeD o m l q b) (1 / 50) Kb i j < if o i then 47 / 50 else b
        rw [hX' b i j hi hj, ite_eq_left hi, ite_eq_right hj]; exact hbX }⟩

/-- There is a levy at every node. -/
theorem three_lam (o : Fin 3 → Bool) (m l q b : ℝ) (n : IHist Bool) : 0 < (threeW o m l q b).lam n := by
  show (0 : ℝ) < ((if _ then 2 * 100 else 100 : ℕ) : ℝ) * (1 / 10000)
  split_ifs <;> norm_num

/-- **Witness (PROVED, non-vacuity).** One owner who never works and two workers. Yearly numbers except the workers' patience, the tight levy, and real cuts that
shut financing. The whole split is on the ballot. Votes by claims put the levy on work at every node, for good. Votes by heads put it on claims at every node, for
good. -/
theorem first_charter_witness : ∃ q b : ℝ, 0 < q ∧ 0 < b ∧ b < 1 ∧
    ((∃ z a, (charter (threeW ![true, false, false] 1 (1 / 2) q b) VotingRulesOnMenu.majorityRule).VoteEq q z a) ∧
      ∀ z a, (charter (threeW ![true, false, false] 1 (1 / 2) q b) VotingRulesOnMenu.majorityRule).VoteEq q z a → (∀ n, z n 2 = 0) ∧
        KeepsItself (charter (threeW ![true, false, false] 1 (1 / 2) q b) VotingRulesOnMenu.majorityRule) q z a) ∧
    ((∃ z a, (charter (threeW ![true, false, false] 1 (1 / 2) q b) (headsRule (Fin 3))).VoteEq q z a) ∧
      ∀ z a, (charter (threeW ![true, false, false] 1 (1 / 2) q b) (headsRule (Fin 3))).VoteEq q z a → (∀ n, z n 2 = 1) ∧
        KeepsItself (charter (threeW ![true, false, false] 1 (1 / 2) q b) (headsRule (Fin 3))) q z a) := by
  obtain ⟨q, b, Kb, hq, hb, hb1, T⟩ := three_town (o := ![true, false, false]) (m := 1) (l := 1 / 2) one_pos (by norm_num)
    (by simp only [Fin.sum_univ_three]; norm_num) (by norm_num [Fin.sum_univ_three])
  have hcq : capTot (threeW ![true, false, false] 1 (1 / 2) q b).P = q := by show ∑ _j : Fin 1, q = q; simp
  have hlam : ∀ n, 0 < (threeW ![true, false, false] 1 (1 / 2) q b).lam n := three_lam _ _ _ _ _
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := first_charter_decides T (by decide)
  rw [hcq] at h1 h2 h3 h4
  exact ⟨q, b, hq, hb, hb1, ⟨h1, fun z a h => ⟨fun n => (h2 z a h).1 n (hlam n), (h2 z a h).2.1⟩⟩,
    ⟨h3, fun z a h => ⟨fun n => (h4 z a h).1 n (hlam n), (h4 z a h).2.1⟩⟩⟩

/-- **The charter decides nothing when the owners are also more than half of the heads (NEGATIVE).** `first_charter_decides` asks that the workers be more than half.
Two owners who never work and one worker, the same yearly numbers. Votes by claims and votes by heads both put the levy on work at every node, for good. -/
theorem owners_most_heads_NEGATIVE : ∃ q b : ℝ, 0 < q ∧ 0 < b ∧ b < 1 ∧
    ((∃ z a, (charter (threeW ![true, true, false] (1 / 2) 1 q b) VotingRulesOnMenu.majorityRule).VoteEq q z a) ∧
      ∀ z a, (charter (threeW ![true, true, false] (1 / 2) 1 q b) VotingRulesOnMenu.majorityRule).VoteEq q z a → ∀ n, z n 2 = 0) ∧
    ((∃ z a, (charter (threeW ![true, true, false] (1 / 2) 1 q b) (headsRule (Fin 3))).VoteEq q z a) ∧
      ∀ z a, (charter (threeW ![true, true, false] (1 / 2) 1 q b) (headsRule (Fin 3))).VoteEq q z a → ∀ n, z n 2 = 0) := by
  obtain ⟨q, b, Kb, hq, hb, hb1, T⟩ := three_town (o := ![true, true, false]) (m := 1 / 2) (l := 1) (by norm_num) one_pos
    (by norm_num [Fin.sum_univ_three]) (by norm_num [Fin.sum_univ_three])
  have hcq : capTot (threeW ![true, true, false] (1 / 2) 1 q b).P = q := by show ∑ _j : Fin 1, q = q; simp
  have hlam : ∀ n, 0 < (threeW ![true, true, false] (1 / 2) 1 q b).lam n := three_lam _ _ _ _ _
  have T1 := T.under (r := VotingRulesOnMenu.majorityRule) le_rfl fun j => continuous_apply j
  have T2 := T.under (r := headsRule (Fin 3)) le_rfl fun _ => continuous_const
  have o1 := T1.outcome
  have o2 := T2.outcome
  have p1 := fun z a h n => (by_claims (z := z) (a := a) T1 rfl h).1 n (hlam n)
  have p2 := fun z a h n => (by_heads_of_owners (z := z) (a := a) T2 rfl (by decide) h).1 n (hlam n)
  have e1 : capTot (charter (threeW ![true, true, false] (1 / 2) 1 q b) VotingRulesOnMenu.majorityRule).P = q := hcq
  have e2 : capTot (charter (threeW ![true, true, false] (1 / 2) 1 q b) (headsRule (Fin 3))).P = q := hcq
  rw [e1] at o1 p1
  rw [e2] at o2 p2
  exact ⟨q, b, hq, hb, hb1, ⟨o1, p1⟩, ⟨o2, p2⟩⟩

end Witness

end CoreFirstCharter

#print axioms CoreFirstCharter.less_limits
#print axioms CoreFirstCharter.carried_is_worth
#print axioms CoreFirstCharter.worth_apart
#print axioms CoreFirstCharter.Town.capLow_pos
#print axioms CoreFirstCharter.Town.payLow_pos
#print axioms CoreFirstCharter.Town.Kb_pos
#print axioms CoreFirstCharter.Town.Y_pos
#print axioms CoreFirstCharter.Town.allTop_pos
#print axioms CoreFirstCharter.Town.eatPart_mem
#print axioms CoreFirstCharter.Town.works
#print axioms CoreFirstCharter.Town.factors
#print axioms CoreFirstCharter.all_links
#print axioms CoreFirstCharter.nothing_to_invest
#print axioms CoreFirstCharter.K_top
#print axioms CoreFirstCharter.C_is
#print axioms CoreFirstCharter.out_pos
#print axioms CoreFirstCharter.K_per_Y
#print axioms CoreFirstCharter.ret_bounds
#print axioms CoreFirstCharter.ret_pos
#print axioms CoreFirstCharter.carried_nonneg
#print axioms CoreFirstCharter.owner_pay
#print axioms CoreFirstCharter.owner_top
#print axioms CoreFirstCharter.owner_carries
#print axioms CoreFirstCharter.owner_low
#print axioms CoreFirstCharter.less_patient
#print axioms CoreFirstCharter.worker_low
#print axioms CoreFirstCharter.pay_bounds
#print axioms CoreFirstCharter.pay_same
#print axioms CoreFirstCharter.ret_same
#print axioms CoreFirstCharter.worker_worth
#print axioms CoreFirstCharter.owner_worth
#print axioms CoreFirstCharter.odds_by
#print axioms CoreFirstCharter.worth_date
#print axioms CoreFirstCharter.claim_worth
#print axioms CoreFirstCharter.workers_idle
#print axioms CoreFirstCharter.ret_other
#print axioms CoreFirstCharter.workers_idle_on
#print axioms CoreFirstCharter.Town.under
#print axioms CoreFirstCharter.Town.outcome
#print axioms CoreFirstCharter.by_claims
#print axioms CoreFirstCharter.by_heads
#print axioms CoreFirstCharter.by_heads_of_owners
#print axioms CoreFirstCharter.first_charter_decides
#print axioms CoreFirstCharter.threeP_regular
#print axioms CoreFirstCharter.threeD_base
#print axioms CoreFirstCharter.three_town
#print axioms CoreFirstCharter.three_lam
#print axioms CoreFirstCharter.first_charter_witness
#print axioms CoreFirstCharter.owners_most_heads_NEGATIVE
