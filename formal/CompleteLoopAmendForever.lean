/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteTreeCut
import CompleteLoopRepairInfinite
import CompleteLoopAmendFloor
import CompleteLoopAmendValue

/-!
# Who guards the limits, when there is no last date

The levy rule may be changed inside two limits. The lower one is that a failed
repair gets covered, so that financing opens again. Who keeps people from
voting that limit away? Here the economy has no last date, and voters compare
whole economies: going on as now, or going on after the levy has ended for good.

## PROVED

- `shut_loss`: once financing stays shut, capital wears out, and the loss of a
  household that is patient enough against wear grows past every bound. This
  needs no equilibrium after the motion. It holds for all that the shut
  economy can pay for (`Shut`), and `shut_of_alloc` shows that every
  equilibrium with capital above zero is among those.
- `kept_loss`: in the equilibrium in force the loss from any node on is bounded.
- `shut_loses`: so from some depth on the shut economy is behind by more than
  any number, at every node.
- `shut_never_carries`, `voters_guard_the_limit`: from primitives, there is a
  vote equilibrium with no last date in which the motion to end the levy for good
  carries at no node with a stock below two administrations. It is enough
  that households which fail the condition on patience are not decisive.
- `income_floor`, `inst_ok`: one floor of income along the whole tree, and every
  levy rule inside the limits meets the conditions with no last date.
- `guard_witness`: yearly numbers with cuts and the tight levy. The motion fails
  at every node, whoever holds the claims.

## NEGATIVE

- `own_dues_NEGATIVE`: voters who see only their own dues do not guard the
  limit. A household that the shut gate does not hold gains from the motion.
- `conditions_clash`: the condition on patience used here cannot hold together
  with `β (1 - δ) ^ (1 - σ) < 1`, the condition under which owners who
  never work are covered elsewhere.

## Limits

- Only the lower limit is guarded here. The upper one is in
  `CompleteLoopAmendGuard`.
- Voters compare standing economies. The motion is to end the levy for good.
  Ending it for a while, or a weaker rule that leaves financing shut now and
  then, is not covered.
- Better means ahead by a fixed amount at infinitely many depths, so that no
  such coalition is the strong statement.
- That the economy after the motion has an equilibrium with no last date is not
  proved. The comparison covers any that exists, and all it can pay for.
- Every shock has a positive chance after every history, shocks to the running
  costs of the institution are left out, every household has some labour,
  and curvature is above one.
- The witness is an example that is not fitted to data.
-/

namespace CompleteLoopAmendForever

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk CompleteLoopRepairTree
  CompleteLoopNodeRange CompleteLoopVoteTreeHouse CompleteLoopVoteMarket CompleteLoopVoteTree
  CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange CompleteLoopVoteTreeCut CompleteLoopAmend
  CompleteLoopAmendFloor CrraGeneralSigma
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par dat dat_succ dat_mul dat_mono IChance
  dat_p crraE crraE_eq)
open CompleteLoopAmendValue (PowTop)

universe u

/-! ## Sums over what follows a node -/

section Sub

variable {S : Type u} [Fintype S]

open Classical in
/-- The sum of `f` to depth `N` over the node `n` and all that follows it. -/
noncomputable def subsum (n : IHist S) (N : ℕ) (f : IHist S → ℝ) : ℝ :=
  dsum N fun k => if Below (itree S) n k then f k else 0

omit [Fintype S] in
theorem below_rank {n k : IHist S} (h : Below (itree S) n k) : k = n ∨ n.1 < k.1 := by
  induction h with
  | refl => exact .inl rfl
  | @step m k _ hp ih =>
    have h1 : k.1 = m.1 + 1 := (itree S).rank_par _ _ hp
    rcases ih with rfl | h <;> right <;> omega

open Classical in
theorem subsum_def (n : IHist S) (N : ℕ) (f : IHist S → ℝ) : subsum n N f
    = ∑ t ∈ range N, ∑ v : Fin t → S, if Below (itree S) n ⟨t, v⟩ then f ⟨t, v⟩ else 0 := rfl

omit [Fintype S] in
theorem below_ich {n k : IHist S} (s : S) (h : n.1 ≤ k.1) :
    Below (itree S) n (ich k s) ↔ Below (itree S) n k := by
  refine ⟨fun hb => ?_, fun hb => hb.step (ipar_ich k s)⟩
  cases hb with
  | refl => exact absurd h (by simp [ich])
  | step hb hp =>
    have h1 : ipar (ich k s) = some _ := hp
    rw [ipar_ich] at h1
    rwa [Option.some.inj h1]

/-- The chance of being at or after `n` stays what it is at `n`. -/
theorem sub_level {kap p : IHist S → ℝ} {q : ℝ} (H : IChance kap p q) (n : IHist S) (d : ℕ) :
    (by classical exact dat (n.1 + d) fun k => if Below (itree S) n k then p k else 0) = p n := by
  classical
  induction d with
  | zero =>
    refine (dat_one rfl _ fun k hk hne => ite_eq_right fun hb => ?_).trans (ite_eq_left .refl)
    rcases below_rank hb with h | h
    · exact hne h
    · omega
  | succ d ih =>
    rw [← add_assoc, dat_succ]
    refine (sum_congr rfl fun h _ => ?_).trans ih
    show ∑ s, (if Below (itree S) n (ich ⟨n.1 + d, h⟩ s) then p (ich ⟨n.1 + d, h⟩ s) else 0) = _
    simp only [below_ich (n := n) (k := ⟨n.1 + d, h⟩) _ (Nat.le_add_right _ _)]
    split_ifs
    · exact H.p_sum _
    · simp

theorem subsum_mono {n : IHist S} {N : ℕ} {f g : IHist S → ℝ}
    (h : ∀ k, Below (itree S) n k → f k ≤ g k) : subsum n N f ≤ subsum n N g := by
  classical
  rw [subsum_def, subsum_def]
  refine sum_le_sum fun t _ => sum_le_sum fun v _ => ?_
  split_ifs with hb
  · exact h _ hb
  · exact le_rfl

/-- With discounting, the chances after a node add up to a bounded amount. -/
theorem subsum_disc {kap p : IHist S → ℝ} {q β : ℝ} (H : IChance kap p q) (hβ : 0 < β)
    (hβ1 : β < 1) (n : IHist S) (N : ℕ) : subsum n N (fun k => β ^ k.1 * p k) ≤ 1 / (1 - β) := by
  classical
  calc subsum n N (fun k => β ^ k.1 * p k) ≤ ∑ t ∈ range N, β ^ t := by
        rw [subsum_def]
        refine sum_le_sum fun t _ => ?_
        calc _ ≤ ∑ h : Fin t → S, β ^ t * p ⟨t, h⟩ := sum_le_sum fun h _ => by
              split_ifs
              · exact le_rfl
              · exact mul_nonneg (pow_nonneg hβ.le _) (H.p_pos _).le
          _ = β ^ t * dat t p := (mul_sum _ _ _).symm
          _ = β ^ t := by rw [dat_p H, mul_one]
    _ ≤ 1 / (1 - β) := by
        rw [geom_sum_eq hβ1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
        exact div_le_div_of_nonneg_right (by linarith [pow_pos hβ N]) (by linarith)

/-- A fixed amount at every date after a node adds up without bound. -/
theorem subsum_grows {kap p : IHist S → ℝ} {q : ℝ} (H : IChance kap p q) (n : IHist S) {g : ℝ}
    (hg : 0 < g) (D : ℝ) : ∀ᶠ N in atTop, D ≤ subsum n N fun k => if n.1 < k.1 then g * p k else 0 := by
  classical
  have h1 : ∀ m, m * (g * p n) = subsum n (n.1 + 1 + m) fun k => if n.1 < k.1 then g * p k else 0 := by
    intro m
    have h2 : ∀ t, dat t (fun k => if Below (itree S) n k then
        (if n.1 < k.1 then g * p k else 0) else 0) = if n.1 < t then g * p n else 0 := fun t => by
      split_ifs with ht
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht.le
        rw [← sub_level H n d, ← dat_mul]
        refine sum_congr rfl fun h _ => ?_
        simp only [ht, ite_true]
        split_ifs <;> simp
      · refine dat_none _ fun k hk => ?_
        rw [hk, ite_eq_right ht]; simp
    show _ = ∑ t ∈ range (n.1 + 1 + m), dat t (fun k => if Below (itree S) n k then
        (if n.1 < k.1 then g * p k else 0) else 0)
    rw [sum_congr rfl fun t _ => h2 t, sum_range_add, sum_eq_zero (s := range (n.1 + 1))
      fun t ht => ite_eq_right (by have := mem_range.1 ht; omega), zero_add,
      sum_congr rfl fun t _ => ite_eq_left (show n.1 < n.1 + 1 + t by omega), sum_const, card_range,
      nsmul_eq_mul]
  obtain ⟨m0, hm⟩ := exists_nat_gt (D / (g * p n))
  have hgp := mul_pos hg (H.p_pos n)
  filter_upwards [eventually_ge_atTop (n.1 + 1 + m0)] with N hN
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [add_assoc, ← h1]
  have h3 := (div_lt_iff₀ hgp).1 hm
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hgp.le]

end Sub

/-! ## What the shut economy can pay for -/

variable {S : Type u} [Fintype S] {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- **What an economy can pay for once financing stays shut after node `n`.** Any
capital `K` and any consumption `C` with these properties count, whether they
come from an equilibrium or not: right after `n` capital is at most `X`,
from then on it is at most what wear leaves, and nobody consumes more than
full output and capital together. -/
structure Shut (D : VData I κ J) (n : IHist S) (X : ℝ) (K : IHist S → ℝ) (C : I → IHist S → ℝ) :
    Prop where
  first : ∀ s, K (ich n s) ≤ X
  wears : ∀ k s, Below (itree S) n k → k ≠ n → K (ich k s) ≤ (1 - D.P.δ) * K k
  pays : ∀ k, Below (itree S) n k → 0 < K k ∧ ∀ j, 0 < C j k ∧ C j k ≤ D.prod.top (K k) + K k

/-- The expected utility of consumption `c` from node `n` on, to depth `N`. -/
noncomputable def goingOn (W : VInf S I κ J) (j : I) (c : IHist S → ℝ) (n : IHist S) (N : ℕ) : ℝ :=
  subsum n N fun k => W.P.β j ^ k.1 * W.pr k * crraUtility (W.σ j) (c k)

theorem goingOn_eq (W : VInf S I κ J) (j : I) (c : IHist S → ℝ) (n : IHist S) (N : ℕ) :
    goingOn W j c n N = (subsum n N (fun k => W.P.β j ^ k.1 * W.pr k)
      - subsum n N fun k => W.P.β j ^ k.1 * W.pr k * c k ^ (1 - W.σ j)) / (W.σ j - 1) := by
  classical
  have hu : ∀ c, crraUtility (W.σ j) c = (1 - c ^ (1 - W.σ j)) / (W.σ j - 1) := fun c => by
    unfold crraUtility
    rw [← neg_div_neg_eq, neg_sub, neg_sub]
  unfold goingOn
  rw [subsum_def, subsum_def, subsum_def]
  rw [← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun h _ => ?_
  split_ifs
  · rw [hu]; ring
  · simp

omit [Fintype S] in
theorem shut_capital {W : VInf S I κ J} {n : IHist S} {X : ℝ} {K : IHist S → ℝ}
    {C : I → IHist S → ℝ} (h : Shut W.toVData n X K C) (hδ : W.P.δ ≤ 1) {k : IHist S}
    (hb : Below (itree S) n k) (hk : k ≠ n) : K k ≤ (1 - W.P.δ) ^ (k.1 - (n.1 + 1)) * X := by
  induction hb with
  | refl => exact absurd rfl hk
  | @step m k hb hp ih =>
    obtain ⟨s, rfl⟩ := ich_of_par hp
    by_cases hm : m = n
    · subst hm
      have : (ich m s).1 - (m.1 + 1) = 0 := Nat.sub_self _
      rw [this, pow_zero, one_mul]
      exact h.first s
    · have h1 : n.1 < m.1 := (below_rank hb).resolve_left hm
      have h2 : (ich m s).1 - (n.1 + 1) = m.1 - (n.1 + 1) + 1 := by
        show m.1 + 1 - _ = _; omega
      rw [h2, pow_succ', mul_assoc]
      exact (h.wears m s hb hm).trans (mul_le_mul_of_nonneg_left (ih hm) (sub_nonneg.2 hδ))

/-- **Without financing the loss from a node on grows past every bound (PROVED)**,
for a household that is patient enough against the wear of capital. -/
theorem shut_loss {W : VInf S I κ J} {lbar : ℝ} (b : VoteBase W.toVData lbar) {q : ℝ}
    (H : IChance W.kap W.pr q) {B θ : ℝ} (hB : PowTop W.prod B θ) {n : IHist S} {X : ℝ} (hX : 0 < X)
    {K : IHist S → ℝ} {C : I → IHist S → ℝ} (h : Shut W.toVData n X K C) {j : I}
    (hβ : 1 ≤ W.P.β j * ((1 - W.P.δ) ^ θ) ^ (1 - W.σ j)) (D : ℝ) :
    ∀ᶠ N in atTop, D ≤ subsum n N fun k => W.P.β j ^ k.1 * W.pr k * C j k ^ (1 - W.σ j) := by
  classical
  have hq : 0 < 1 - W.P.δ := by linarith [b.δ_lt_one]
  have hq1 : 1 - W.P.δ ≤ 1 := by linarith [b.δ_pos]
  have hβ0 := b.reg.β_pos j
  have hσ := b.σ_gt_one j
  set ρ := (1 - W.P.δ) ^ θ with hρ
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hq θ
  have hqρ : 1 - W.P.δ ≤ ρ := by
    have := Real.rpow_le_rpow_of_exponent_ge hq hq1 hB.θ_le
    rwa [Real.rpow_one] at this
  set G := B * X ^ θ + X with hG
  have hG0 : 0 < G := by
    have := mul_nonneg hB.B_nonneg (Real.rpow_nonneg hX.le θ); linarith
  have hg : 0 < W.P.β j ^ (n.1 + 1) * G ^ (1 - W.σ j) :=
    mul_pos (pow_pos hβ0 _) (Real.rpow_pos_of_pos hG0 _)
  filter_upwards [subsum_grows H n hg D] with N hN
  refine hN.trans (subsum_mono fun k hb => ?_)
  obtain ⟨hK, hC⟩ := h.pays k hb
  obtain ⟨hC0, hC1⟩ := hC j
  split_ifs with hnk
  swap
  · exact mul_nonneg (mul_nonneg (pow_nonneg hβ0.le _) (H.p_pos k).le) (Real.rpow_nonneg hC0.le _)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hnk)
  have h3 : K k ≤ (1 - W.P.δ) ^ d * X := by
    have := shut_capital h b.δ_lt_one.le hb (fun e => by rw [e] at hnk; omega)
    rwa [show k.1 - (n.1 + 1) = d by omega] at this
  have h4 : K k ^ θ ≤ ρ ^ d * X ^ θ := by
    refine (Real.rpow_le_rpow hK.le h3 hB.θ_pos.le).trans (le_of_eq ?_)
    rw [Real.mul_rpow (pow_nonneg hq.le _) hX.le, hρ, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul hq.le, ← Real.rpow_mul hq.le, mul_comm (d : ℝ) θ]
  have h5 : K k ≤ ρ ^ d * X :=
    h3.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq.le hqρ _) hX.le)
  have hc : C j k ≤ G * ρ ^ d := by
    have h7 := mul_le_mul_of_nonneg_left h4 hB.B_nonneg
    have h6 : W.prod.top (K k) ≤ B * K k ^ θ := hB.le hK
    calc _ ≤ B * (ρ ^ d * X ^ θ) + ρ ^ d * X := by linarith
      _ = _ := by rw [hG]; ring
  have h1 := Real.rpow_le_rpow_of_nonpos hC0 hc (by linarith : 1 - W.σ j ≤ 0)
  have h2 : (G * ρ ^ d) ^ (1 - W.σ j) = G ^ (1 - W.σ j) * (ρ ^ (1 - W.σ j)) ^ d := by
    rw [Real.mul_rpow hG0.le (pow_nonneg hρ0.le _), ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul hρ0.le, ← Real.rpow_mul hρ0.le, mul_comm (d : ℝ)]
  have h8 : 1 ≤ (W.P.β j * ρ ^ (1 - W.σ j)) ^ d := one_le_pow₀ hβ
  have hp := (H.p_pos k).le
  calc _ = W.pr k * (W.P.β j ^ (n.1 + 1) * G ^ (1 - W.σ j) * 1) := by ring
    _ ≤ W.pr k * (W.P.β j ^ (n.1 + 1) * G ^ (1 - W.σ j) * (W.P.β j * ρ ^ (1 - W.σ j)) ^ d) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h8 hg.le) hp
    _ = W.pr k * W.P.β j ^ k.1 * (G * ρ ^ d) ^ (1 - W.σ j) := by
        rw [h2, hd, pow_add _ (n.1 + 1) d, mul_pow]; ring
    _ ≤ W.pr k * W.P.β j ^ k.1 * C j k ^ (1 - W.σ j) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg hp (pow_nonneg hβ0.le _))
    _ = _ := by ring

/-! ## With the levy: the loss is bounded -/

/-- **In equilibrium the loss from a node on stays bounded (PROVED).** The plan in
force catches up with leaving at `n` and living from income, and that plan
never consumes less than the floor of income after `n`. -/
theorem kept_loss {W : VInf S I κ J} {lbar c ylow : ℝ} (b : VoteBase W.toVData lbar) {q : ℝ}
    (H : IChance W.kap W.pr q) {z : Plan (IHist S)} {a : I → IHist S → ℝ} (hA : W.Alloc c z a)
    {j : I} (hy0 : 0 < ylow) (hy : ∀ k, ylow ≤ W.y c z j k) (n : IHist S) :
    ∃ L, ∀ᶠ N in atTop, subsum n N (fun k => W.P.β j ^ k.1 * W.pr k
      * cN (W.house c) (W.r c z) (W.y c z) j (a j) k ^ (1 - W.σ j)) ≤ L := by
  classical
  have hσ := b.σ_gt_one j
  have hβ0 := b.reg.β_pos j
  have hs : 0 < W.σ j - 1 := by linarith
  set ca := cN (W.house c) (W.r c z) (W.y c z) j (a j) with hca
  set w := leaveAt (itree S) (a j) n with hw
  set cb := cN (W.house c) (W.r c z) (W.y c z) j w with hcb
  have hF : 0 ≤ (W.house c).F0 j := mul_nonneg (b.x0_nonneg j) b.reg.K0_pos.le
  obtain ⟨h1, h2, h3, h4⟩ := exit_always (E := W.house c) (r := W.r c z) (y := W.y c z)
    (hA.limits j) b.δ_lt_one.le hF n (κ' := (W.house c).κ) fun _ _ h => h
  have hpos : ∀ k, 0 < ca k := hA.pos j
  have hcn : ca n ≤ cb n := by
    refine le_trans ?_ h2.ge
    show cN (W.house c) (W.r c z) (W.y c z) j (a j) n ≤ _
    unfold cN; linarith [(hA.limits j n).1]
  have hafter : ∀ k, Below (itree S) n k → k ≠ n → ylow ≤ cb k := fun k hb hk => by
    cases hb with
    | refl => exact absurd rfl hk
    | step hb hp => exact (hy _).trans (h3 _ _ hp hb).ge
  have hoff : ∀ k, ¬ Below (itree S) n k → cb k = ca k := h4
  have hcb0 : ∀ k, 0 < cb k := fun k => by
    by_cases hb : Below (itree S) n k
    · by_cases hk : k = n
      · rw [hk]; exact (hpos n).trans_le hcn
      · exact hy0.trans_le (hafter k hb hk)
    · rw [hoff k hb]; exact hpos k
  have hbest := hA.best j w h1 hcb0 1 one_pos
  set m := max (ylow ^ (1 - W.σ j)) (ca n ^ (1 - W.σ j)) with hm
  refine ⟨m * (1 / (1 - W.P.β j)) + (W.σ j - 1), hbest.mono fun N hN => ?_⟩
  have hu : ∀ c, 0 < c → crraE (W.σ j) c = (1 - c ^ (1 - W.σ j)) / (W.σ j - 1) := fun c hc => by
    rw [crraE_eq hc]
    unfold crraUtility
    rw [← neg_div_neg_eq, neg_sub, neg_sub]
  set π : IHist S → ℝ := fun k => W.P.β j ^ k.1 * W.pr k with hπ
  have hπ0 : ∀ k, 0 ≤ π k := fun k => mul_nonneg (pow_nonneg hβ0.le _) (H.p_pos k).le
  have e1 : ∀ (c' : IHist S → ℝ) (p : IHist S → ℝ), (∀ k, 0 < c' k) →
      (∀ k, cN (W.house c) (W.r c z) (W.y c z) j p k = c' k) →
      valN (W.at c z (W.y c z)) 0 j p N
        = dsum N fun k => π k * ((1 - c' k ^ (1 - W.σ j)) / (W.σ j - 1)) := fun c' p hc' hp =>
    dsum_congr fun k _ => by
      show π k * crraE (W.σ j) (cN (W.house c) (W.r c z) (W.y c z) j p k) = _
      rw [hp, hu _ (hc' k)]
  rw [e1 cb w hcb0 fun _ => rfl, e1 ca (a j) hpos fun _ => rfl] at hN
  have e2 : (dsum N fun k => π k * ((1 - cb k ^ (1 - W.σ j)) / (W.σ j - 1)))
      - (dsum N fun k => π k * ((1 - ca k ^ (1 - W.σ j)) / (W.σ j - 1)))
      = (subsum n N (fun k => π k * ca k ^ (1 - W.σ j))
          - subsum n N fun k => π k * cb k ^ (1 - W.σ j)) / (W.σ j - 1) := by
    rw [subsum_def, subsum_def]
    unfold dsum
    rw [← sum_sub_distrib, ← sum_sub_distrib, sum_div]
    refine sum_congr rfl fun t _ => ?_
    rw [← sum_sub_distrib, ← sum_sub_distrib, sum_div]
    refine sum_congr rfl fun v _ => ?_
    split_ifs with hb
    · ring
    · show π _ * ((1 - cb _ ^ (1 - W.σ j)) / (W.σ j - 1)) - _ = _
      rw [hoff _ hb]; ring
  have h5 : (subsum n N (fun k => π k * ca k ^ (1 - W.σ j))
      - subsum n N fun k => π k * cb k ^ (1 - W.σ j)) / (W.σ j - 1) ≤ 1 := by linarith
  rw [div_le_one hs] at h5
  have h6 : subsum n N (fun k => π k * cb k ^ (1 - W.σ j)) ≤ m * (1 / (1 - W.P.β j)) := by
    calc _ ≤ subsum n N (fun k => m * π k) := subsum_mono fun k hb => by
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (hπ0 k)
          by_cases hk : k = n
          · rw [hk]
            exact (Real.rpow_le_rpow_of_nonpos (hpos n) hcn (by linarith)).trans (le_max_right _ _)
          · exact (Real.rpow_le_rpow_of_nonpos hy0 (hafter k hb hk) (by linarith)).trans
              (le_max_left _ _)
      _ = m * subsum n N π := by
          rw [subsum_def, subsum_def, mul_sum]
          refine sum_congr rfl fun t _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun v _ => ?_
          split_ifs <;> simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (subsum_disc H hβ0 (b.β_lt_one j) n N)
          ((Real.rpow_nonneg hy0.le _).trans (le_max_left _ _))
  linarith

/-! ## The voters guard the lower limit -/

/-- **Shutting financing for good is worse than any amount (PROVED).** Take an
equilibrium with no last date, any node, and any economy that financing leaves
from there on. A household that is patient enough against the wear of capital
is behind in the shut economy by more than any number `D`, from some depth on. -/
theorem shut_loses {W : VInf S I κ J} {lbar c ylow : ℝ} (b : VoteBase W.toVData lbar) {q : ℝ}
    (H : IChance W.kap W.pr q) {B θ : ℝ} (hB : PowTop W.prod B θ) {z : Plan (IHist S)}
    {a : I → IHist S → ℝ} (hA : W.Alloc c z a) {j : I} (hy0 : 0 < ylow)
    (hy : ∀ k, ylow ≤ W.y c z j k) (hβ : 1 ≤ W.P.β j * ((1 - W.P.δ) ^ θ) ^ (1 - W.σ j))
    {n : IHist S} {X : ℝ} (hX : 0 < X) {K : IHist S → ℝ} {C : I → IHist S → ℝ}
    (h : Shut W.toVData n X K C) (D : ℝ) :
    ∀ᶠ N in atTop, goingOn W j (C j) n N + D
      ≤ goingOn W j (cN (W.house c) (W.r c z) (W.y c z) j (a j)) n N := by
  have hs : 0 < W.σ j - 1 := by linarith [b.σ_gt_one j]
  obtain ⟨L, hL⟩ := kept_loss b H hA hy0 hy n
  filter_upwards [hL, shut_loss b H hB hX h hβ (L + D * (W.σ j - 1))] with N h1 h2
  rw [goingOn_eq, goingOn_eq, ← le_sub_iff_add_le', ← sub_div, le_div_iff₀ hs]
  linarith

/-- Household `j` prefers the shut economy from node `n` on: some `η > 0` and
infinitely many depths where it is ahead by `η`. This is the weak reading of
a gain, as in `VInf.Gains`. -/
def PrefersShut (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ)
    (C : I → IHist S → ℝ) (n : IHist S) (j : I) : Prop :=
  ∃ η > 0, ∃ᶠ N in atTop, goingOn W j (cN (W.house c) (W.r c z) (W.y c z) j (a j)) n N + η
    ≤ goingOn W j (C j) n N

open Classical in
/-- **The voters guard the limit themselves (PROVED).** At every node of an
equilibrium with no last date, no decisive coalition prefers an economy in
which financing stays shut from there on, when voters compare whole
economies. It is enough that the households which fail the condition on
patience are not decisive by themselves. -/
theorem shut_never_carries {W : VInf S I κ J} {lbar c : ℝ} (b : VoteBase W.toVData lbar) {q : ℝ}
    (H : IChance W.kap W.pr q) {B θ : ℝ} (hB : PowTop W.prod B θ) {z : Plan (IHist S)}
    {a : I → IHist S → ℝ} (hA : W.Alloc c z a) (hy : ∀ j, ∃ ylow > 0, ∀ k, ylow ≤ W.y c z j k)
    {n : IHist S} {X : ℝ} (hX : 0 < X) {K : IHist S → ℝ} {C : I → IHist S → ℝ}
    (h : Shut W.toVData n X K C) {x : I → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hrest : ¬ VotingPower.Decisive (W.rule.weights x) W.rule.quota
      (univ.filter fun j => ¬ 1 ≤ W.P.β j * ((1 - W.P.δ) ^ θ) ^ (1 - W.σ j))) :
    ¬ ∃ G : Finset I, VotingPower.Decisive (W.rule.weights x) W.rule.quota G ∧
      ∀ i ∈ G, PrefersShut W c z a C n i := by
  rintro ⟨G, hG, hg⟩
  refine hrest (hG.trans_le (sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ =>
    W.rule.weights_nonneg x hx i))
  refine mem_filter.2 ⟨mem_univ i, fun hβ => ?_⟩
  obtain ⟨η, hη, hf⟩ := hg i hi
  obtain ⟨yl, hy0, hy1⟩ := hy i
  obtain ⟨N, h1, h2⟩ := (hf.and_eventually (shut_loses b H hB hA hy0 hy1 hβ hX h 0)).exists
  linarith

/-- **The two conditions on patience exclude each other (PROVED).** Owners who
never work are covered elsewhere under `β (1 - δ) ^ (1 - σ) < 1`. A household
that guards the limit here fails that. -/
theorem conditions_clash {β δ θ σ : ℝ} (hβ : 0 < β) (hδ0 : 0 ≤ δ) (hδ : δ < 1) (hθ : θ ≤ 1)
    (hσ : 1 < σ) (h : 1 ≤ β * ((1 - δ) ^ θ) ^ (1 - σ)) : ¬ β * (1 - δ) ^ (1 - σ) < 1 := by
  have hq : 0 < 1 - δ := by linarith
  have h1 := Real.rpow_le_rpow_of_exponent_ge hq (by linarith) hθ
  rw [Real.rpow_one] at h1
  have h2 := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hq h1 (by linarith : 1 - σ ≤ 0)) hβ.le
  linarith

/-! ## Facts of any equilibrium with no last date -/

section Facts

variable {W : VInf S I κ J} {lbar c : ℝ} {k : ℕ} {z : Plan (IHist S)} {a : I → IHist S → ℝ}

omit [Fintype S] in
/-- Capacity is positive at every node. -/
theorem cap_pos_inf [Nonempty S] (b : VoteBase W.toVData lbar) (hz : ∀ n, 0 < z n 0)
    (hbuild : ∀ n, z n 1 = capOut (W.full c) plain z n) (hsh : ∀ n, z n 3 ∈ Set.Icc (0 : ℝ) 1)
    (n : IHist S) : 0 < cap (W.full c) z n ∧ 0 ≤ iN (W.full c) plain z n := by
  have hK : ∀ n, 0 < kN (W.full c) plain z n := fun n => by
    unfold kN
    rcases (W.full c).tr.par n with _ | i
    · exact b.reg.K0_pos
    · exact hz i
  have hi : ∀ n, 0 < cap (W.full c) z n → 0 ≤ iN (W.full c) plain z n := fun n hC => by
    unfold iN spN
    rw [ite_eq_left (inner_full n)]
    have h1 : 0 ≤ baseN (W.full c) z n := mul_nonneg b.bc_pos.le (le_max_left _ _)
    have h2 : 0 ≤ topN (W.full c) plain z n :=
      le_min (add_nonneg (b.mreg.rn_nonneg hC (hK n)) (mul_nonneg W.topUp_ok.1 (mul_nonneg (le_max_left _ _) (b.mreg.Y_pos hC (hK n)).le))) (mul_nonneg b.bc_pos.le (le_max_left _ _))
    obtain ⟨h3, h4⟩ := hsh n
    nlinarith [mul_nonneg h3 h2, mul_nonneg (sub_nonneg.2 h4) h1]
  suffices h : 0 < cap (W.full c) z n from ⟨h, hi n h⟩
  refine Tree.induction (itree S) (fun n => 0 < cap (W.full c) z n) (fun n hn => ?_)
    (fun n i hn ih => ?_) n
  · unfold cap; rw [show (W.full c).tr.par n = none from hn]; exact capTot_pos b.reg
  · unfold cap; rw [show (W.full c).tr.par n = some i from hn]
    show 0 < z i 1
    rw [hbuild i]
    unfold capOut
    rw [ite_eq_left (inner_full i)]
    have h1 : 0 < (1 - (W.full c).dc) * cap (W.full c) z i :=
      mul_pos (sub_pos.2 b.dc_lt_one) ih
    have h2 : 0 ≤ iN (W.full c) plain z i / (W.full c).bc := div_nonneg (hi i ih) b.bc_pos.le
    linarith

omit [Fintype S] in
theorem kN_pos_inf (b : VoteBase W.toVData lbar) (hz : ∀ n, 0 < z n 0) (n : IHist S) :
    0 < kN (W.full c) plain z n := by
  unfold kN
  rcases (W.full c).tr.par n with _ | i
  · exact b.reg.K0_pos
  · exact hz i

omit [Fintype S] in
/-- Claims brought in add up to capital. -/
theorem owned_inf (b : VoteBase W.toVData lbar) (hcl : ∀ n, z n 0 = ∑ j, a j n) (n : IHist S) :
    ∑ j, ain (W.house c) j (a j) n = kN (W.full c) plain z n := by
  rcases hp : (W.full c).tr.par n with _ | i
  · have h1 : kN (W.full c) plain z n = W.P.K0 := by unfold kN; rw [hp]; rfl
    rw [h1]
    refine (sum_congr rfl fun j _ => CompleteLoopAmendMotion.ain_first (V := W.full c)
      (b := a j) (j := j) hp).trans ?_
    show ∑ j, W.x0 j * W.P.K0 = W.P.K0
    rw [← sum_mul, b.x0_sum, one_mul]
  · have h1 : kN (W.full c) plain z n = z i 0 := by unfold kN; rw [hp]; rfl
    rw [h1]
    refine (sum_congr rfl fun j _ => CompleteLoopAmendMotion.ain_next (V := W.full c)
      (b := a j) (j := j) hp).trans ?_
    exact (hcl i).symm

theorem ain_nonneg_inf (b : VoteBase W.toVData lbar) (hA : W.Alloc c z a) (j : I) (n : IHist S) :
    0 ≤ ain (W.house c) j (a j) n := by
  unfold ain
  rcases (W.house c).tr.par n with _ | m
  · exact mul_nonneg (b.x0_nonneg j) b.reg.K0_pos.le
  · exact (hA.limits j m).1

/-- Shares of claims are never negative. -/
theorem share_nonneg_inf (b : VoteBase W.toVData lbar) (hA : W.Alloc c z a) (hz : ∀ n, 0 < z n 0)
    (n : IHist S) (j : I) : 0 ≤ xN (W.full c) plain z a n j :=
  div_nonneg (ain_nonneg_inf b hA j n) (kN_pos_inf (c := c) b hz n).le

/-- **The income from work has one floor along the whole tree (PROVED).** -/
theorem income_floor (b : VoteBase W.toVData lbar) (h : InfOK W lbar k) {m0 cT : ℝ} (hm : 0 < m0)
    (hcT : 0 < cT) (hτ : ∀ n, z n 2 ∈ Set.Icc (W.lo n) (W.hi n)) (hz0 : ∀ n, m0 ≤ z n 0)
    (hz1 : ∀ n, cT ≤ z n 1) (j : I) (hℓj : 0 < W.ℓ j) : ∃ ylow > 0, ∀ n, ylow ≤ W.y c z j n := by
  have hm' : 0 < min m0 W.P.K0 := lt_min hm b.reg.K0_pos
  have hc' : 0 < min cT (capTot W.P) := lt_min hcT (capTot_pos b.reg)
  have hw : 0 < W.prod.ω - (1 - W.tlo) * lbar := sub_pos.2 b.wage_ok
  have hY := b.mreg.Y_pos hc' hm'
  refine ⟨W.lq * W.ℓ j * ((W.prod.ω - (1 - W.tlo) * lbar)
      * W.prod.Y (min cT (capTot W.P)) (min m0 W.P.K0)),
    mul_pos (mul_pos W.keep.lq_pos hℓj) (mul_pos hw hY), fun n => ?_⟩
  refine mul_le_mul (W.keep.lab_low j n) ?_ (mul_pos hw hY).le
    ((mul_pos W.keep.lq_pos hℓj).le.trans (W.keep.lab_low j n))
  show _ ≤ (W.prod.ω - (1 - z n 2) * W.lam n) * W.prod.Y (cap (W.full c) z n)
    (kN (W.full c) plain z n)
  have hK : min m0 W.P.K0 ≤ kN (W.full c) plain z n := by
    unfold kN
    rcases (W.full c).tr.par n with _ | i
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hz0 i)
  have hC : min cT (capTot W.P) ≤ cap (W.full c) z n := by
    unfold cap
    rcases (W.full c).tr.par n with _ | i
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hz1 i)
  have h1 : (1 - z n 2) * W.lam n ≤ (1 - W.tlo) * lbar :=
    mul_le_mul (by linarith [(hτ n).1, W.keep.lo_ge n]) (h.lam_le n) (h.lam_nonneg n)
      (by linarith [b.tlo_le, b.thi_le_one])
  exact mul_le_mul (by linarith) (b.mreg.Y_mono hc' hC hm' hK) hY.le (by linarith)

/-- **An economy that financing leaves is one of those above (PROVED).** Take
any allocation with best plans, cleared claims and the build law, under any
levies and any chances, whose gates are shut everywhere after `n`. Its
capital and its consumption meet `Shut`. -/
theorem shut_of_alloc [Nonempty S] (b : VoteBase W.toVData lbar) (hlam : ∀ n, 0 ≤ W.lam n)
    (hA : W.Alloc c z a) (hz : ∀ n, 0 < z n 0) {n : IHist S}
    (hshut : ∀ k, Below (itree S) n k → k ≠ n → W.kap k = 0) :
    Shut W.toVData n (z n 0) (kN (W.full c) plain z)
      fun j => cN (W.house c) (W.r c z) (W.y c z) j (a j) where
  first := fun s => le_of_eq (by
    unfold kN; rw [show (W.full c).tr.par (ich n s) = some n from ipar_ich n s]; rfl)
  wears := fun k s hb hk => by
    have h1 : kN (W.full c) plain z (ich k s) = z k 0 := by
      unfold kN; rw [show (W.full c).tr.par (ich k s) = some k from ipar_ich k s]; rfl
    rw [h1, hA.clear k, ← owned_inf b hA.clear k, mul_sum]
    exact sum_le_sum fun j _ => (hA.limits j k).2 (hshut k hb hk)
  pays := fun k _ => by
    have hK := kN_pos_inf (c := c) b hz k
    obtain ⟨hC, hi⟩ := cap_pos_inf (c := c) b hz hA.build hA.share_mem k
    refine ⟨hK, fun j => ⟨hA.pos j k, ?_⟩⟩
    have h1 : cN (W.house c) (W.r c z) (W.y c z) j (a j) k
        ≤ ∑ i, cN (W.house c) (W.r c z) (W.y c z) i (a i) k :=
      single_le_sum (f := fun i => cN (W.house c) (W.r c z) (W.y c z) i (a i) k)
        (fun i _ => (hA.pos i k).le) (mem_univ j)
    refine h1.trans ?_
    have h2 : ∑ i, cN (W.house c) (W.r c z) (W.y c z) i (a i) k
        = capI (W.full c) plain z k + wgN (W.full c) plain z k - z k 0 := by
      unfold cN
      rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, owned_inf b hA.clear, hA.clear k]
      show capI (W.full c) plain z k / kN (W.full c) plain z k * kN (W.full c) plain z k
        + ∑ i, W.lab i k * wgN (W.full c) plain z k - _ = _
      rw [div_mul_cancel₀ _ hK.ne', ← sum_mul, W.keep.lab_sum b.ℓ_sum k, one_mul]
    rw [h2]
    have hY : 0 < W.prod.Y (cap (W.full c) z k) (kN (W.full c) plain z k) := b.mreg.Y_pos hC hK
    have h3 := b.mreg.Y_le_top hC hK
    have h4 := rn_le b.mreg hC hK
    have h5 := mul_nonneg (hlam k) hY.le
    have h6 := mul_nonneg b.δ_pos.le hK.le
    have h7 := mul_le_mul_of_nonneg_right b.mreg.shares hY.le
    have h8 := hz k
    unfold capI wgN yN rnN
    show (W.prod.α - z k 2 * W.lam k) * W.prod.Y _ _ + (W.prod.rn _ _ - iN (W.full c) plain z k)
      + (1 - W.P.δ) * _ + (W.prod.ω - (1 - z k 2) * W.lam k) * W.prod.Y _ _ - z k 0 ≤ _
    nlinarith

end Facts

/-! ## The institution on the infinite tree -/

section Institution

open CompleteLoopRepairInfinite (ihl ihl_ich infinite_follows inst_chance reach_all fail_le_one)

variable {St : Type u} [Fintype St]

/-- **The voting economy with the institution in it and no last date.** The levy,
the gate and the chances at a node are those of its history. -/
noncomputable def instV (D : VData I κ J) (e : St → Disturbance) (x0 : InstitutionalState)
    (f : LevyRule St) (P : List St → St → ℝ) (u : ℝ) : VInf St I κ J :=
  { D with
    lam := fun n => levyAt e x0 f (ihl n) * u
    kap := fun n => switchAt e x0 f (ihl n)
    pr := fun n => histProb P (ihl n) }

instance (D : VData I κ J) (e : St → Disturbance) (x0 : InstitutionalState) (f : LevyRule St)
    (P : List St → St → ℝ) (u : ℝ) : (instV D e x0 f P u).Plain := ⟨rfl, rfl, rfl, rfl, rfl⟩

variable {D : VData I κ J} {e : St → Disturbance} {x0 : InstitutionalState} {f : LevyRule St}
  {P : List St → St → ℝ} {u lbar : ℝ} {hi : ℕ}

omit [Fintype St] in
/-- No two repairs fail in a row under a rule within the limits. -/
theorem keeps_row (hx0 : InstitutionalViability x0) (hs : ∀ s, e s ≠ Disturbance.costSurge)
    (hP : ∀ h s, 0 < P h s) (hf : f ∈ Keeps (adminCost x0) hi) (n : IHist St) :
    row (itree St) (fun n => switchAt e x0 f (ihl n)) n ≤ 1 := by
  classical
  have key : ∀ i n : IHist St, (itree St).par n = some i →
      ¬ FinancingOpen (stateAt e x0 f (ihl i)) → FinancingOpen (stateAt e x0 f (ihl n)) :=
    fun i n hp hc => by
      obtain ⟨s, hs'⟩ := (infinite_follows hP).step n i hp
      have hr := (infinite_follows hP).reach n
      rw [hs'] at hr ⊢
      refine (viable_cons_iff hx0 _ s).2.2 ((repair_le (fun _ s _ => hs s) f hr).trans ?_)
      exact (hf _ _).2 ((short_iff hx0 _).2 hc)
  rw [row_eq]
  split_ifs with hn
  · exact Nat.zero_le _
  · unfold rowBefore
    rcases hp : (itree St).par n with _ | i
    · exact le_rfl
    · have hi1 : switchAt e x0 f (ihl i) = 1 := by
        by_contra hi0
        exact hn (ite_eq_left (key i n hp fun h => hi0 (ite_eq_left h)))
      show row _ _ i + 1 ≤ 1
      rw [row_eq, ite_eq_left hi1]

/-- **A rule within the limits meets the conditions on the infinite tree (PROVED).** -/
theorem inst_ok (hx0 : InstitutionalViability x0) (hs : ∀ s, e s ≠ Disturbance.costSurge)
    (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1) (hu : 0 ≤ u) (hl : (hi : ℝ) * u ≤ lbar)
    (hf : f ∈ Keeps (adminCost x0) hi) : InfOK (instV D e x0 f P u) lbar 1 where
  lam_nonneg := fun _ => mul_nonneg (Nat.cast_nonneg _) hu
  lam_le := fun n => (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hf _ _).1) hu).trans hl
  open_or := fun n => by
    show switchAt e x0 f _ = 0 ∨ switchAt e x0 f _ = 1
    unfold switchAt; split_ifs <;> simp
  rows := keeps_row hx0 hs hP hf
  pr_pos := (inst_chance (e := e) (f := f) hx0 hP hP1 (fail_le_one hP hP1)).p_pos
  pr_root := (inst_chance (e := e) (f := f) hx0 hP hP1 (fail_le_one hP hP1)).p_root
  pr_sum := (inst_chance (e := e) (f := f) hx0 hP hP1 (fail_le_one hP hP1)).p_sum

omit [Fintype St] in
theorem below_suffix {n k : IHist St} (h : Below (itree St) n k) :
    ihl k = ihl n ∨ ∃ s t, ihl k = s :: t ∧ ihl n <:+ t := by
  induction h with
  | refl => exact .inl rfl
  | step hb hp ih =>
    obtain ⟨s, rfl⟩ := ich_of_par hp
    refine .inr ⟨s, _, ihl_ich _ s, ?_⟩
    rcases ih with h | ⟨s', t, h1, h2⟩
    · rw [h]
    · rw [h1]; exact h2.trans (List.suffix_cons s' t)

open Classical in
/-- **The voters guard the limit on repairs (PROVED).** From primitives, with no
last date. Take a levy rule within the two limits. There is a vote
equilibrium. At every node where the stock is below two administrations,
consider the motion to end the levy from there on. Compare the economy in
force with any equilibrium of the economy after the motion. If the
households that fail the condition on patience are not decisive at that node,
the motion does not carry. -/
theorem voters_guard_the_limit [DecidableEq St] [Nonempty St] [Nonempty I] (b : VoteBase D lbar)
    (hℓ : ∀ j, 0 < D.ℓ j) {B θ : ℝ} (hB : PowTop D.prod B θ) (hx0 : InstitutionalViability x0)
    (hs : ∀ s, e s ≠ Disturbance.costSurge) (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hu : 0 ≤ u) (hl : (hi : ℝ) * u ≤ lbar) (hf : f ∈ Keeps (adminCost x0) hi) :
    ∃ m0 cT z a, 0 < m0 ∧ (instV D e x0 f P u).VoteEq cT z a ∧ (∀ n, m0 ≤ z n 0) ∧
      ∀ n : IHist St, (stateAt e x0 f (ihl n)).budget < 2 * adminCost (stateAt e x0 f (ihl n)) →
        ¬ VotingPower.Decisive (D.rule.weights (xN ((instV D e x0 f P u).full cT) plain z a n))
          D.rule.quota (univ.filter fun j => ¬ 1 ≤ D.P.β j * ((1 - D.P.δ) ^ θ) ^ (1 - D.σ j)) →
        ∀ c' z' a', (instV D e x0 (amend f noLevy (ihl n)) P u).Alloc c' z' a' →
          (∀ k, 0 < z' k 0) →
          ¬ ∃ G : Finset I, VotingPower.Decisive
              (D.rule.weights (xN ((instV D e x0 f P u).full cT) plain z a n)) D.rule.quota G ∧
            ∀ i ∈ G, PrefersShut (instV D e x0 f P u) cT z a (fun j =>
              cN ((instV D e x0 (amend f noLevy (ihl n)) P u).house c')
                ((instV D e x0 (amend f noLevy (ihl n)) P u).r c' z')
                ((instV D e x0 (amend f noLevy (ihl n)) P u).y c' z') j (a' j)) n i := by
  have hok := inst_ok (D := D) hx0 hs hP hP1 hu hl hf
  have hch := inst_chance (e := e) (f := f) hx0 hP hP1 (fail_le_one hP hP1)
  obtain ⟨m0, M, cT, ch, z, a, h1, h2, h3, h4, h5⟩ :=
    vote_equilibrium_no_last_date (W := instV D e x0 f P u) b hok (fun j => Or.inl (hℓ j))
  refine ⟨m0, cT, z, a, h1, h3, fun n => (h4 n).1, fun n hst hrest c' z' a' hA' hz' => ?_⟩
  have hshut := shut_of_alloc (W := instV D e x0 (amend f noLevy (ihl n)) P u) (n := n) b
    (fun k => mul_nonneg (Nat.cast_nonneg _) hu) hA' hz' fun k hb hk => by
      show switchAt e x0 _ (ihl k) = 0
      rcases below_suffix hb with h | ⟨s, t, h6, h7⟩
      · refine absurd ?_ hk
        rcases below_rank hb with h8 | h8
        · exact h8
        · have := congrArg List.length h
          simp [ihl] at this; omega
      · obtain ⟨t', rfl⟩ := h7
        rw [h6]
        exact ite_eq_right ((noLevy_closes hx0 hst _ (List.suffix_append t' (ihl n))).2 s)
  refine shut_never_carries (W := instV D e x0 f P u) b hch hB h3.toAlloc
    (fun j => income_floor b hok h1 h2 h3.split_mem (fun n => (h4 n).1) (fun n => (h5.1 n).1) j (hℓ j)) (hz' n) hshut
    (share_nonneg_inf (W := instV D e x0 f P u) b h3.toAlloc (fun n => h1.trans_le (h4 n).1) n)
    hrest

/-! ## NEGATIVE: voters who see only their own dues -/

/-- **More income is a gain (PROVED).** Keep the plan, lose nothing anywhere
and get more at one node. -/
theorem raise_gain {W : VInf St I κ J} {c : ℝ} {z : Plan (IHist St)} {a : I → IHist St → ℝ}
    (hA : W.Alloc c z a) {j : I} (hσ : 1 < W.σ j) (hβ : 0 < W.P.β j) (hp : ∀ k, 0 < W.pr k)
    {n : IHist St} {y' : I → IHist St → ℝ} (hle : ∀ k, W.y c z j k ≤ y' j k)
    (hlt : W.y c z j n < y' j n) : W.Gains c z a j n y' := by
  classical
  set ca := cN (W.house c) (W.r c z) (W.y c z) j (a j) with hca
  set cb := cN (W.house c) (W.r c z) y' j (a j) with hcb
  have hab : ∀ k, cb k = ca k + (y' j k - W.y c z j k) := fun k => by
    rw [hcb, hca]; unfold cN; ring
  have hca0 : ∀ k, 0 < ca k := hA.pos j
  have hcab : ∀ k, ca k ≤ cb k := fun k => by rw [hab]; linarith [hle k]
  have hcb0 : ∀ k, 0 < cb k := fun k => (hca0 k).trans_le (hcab k)
  set π : IHist St → ℝ := fun k => W.P.β j ^ k.1 * W.pr k with hπ
  have hπ0 : ∀ k, 0 < π k := fun k => mul_pos (pow_pos hβ _) (hp k)
  have hu : ∀ k, crraE (W.σ j) (ca k) ≤ crraE (W.σ j) (cb k) := fun k => by
    rw [crraE_eq (hca0 k), crraE_eq (hcb0 k)]
    exact CompleteLoopTreeRange.crra_mono (one_pos.trans hσ) hσ.ne' (hca0 k) (hcab k)
  have hun : crraE (W.σ j) (ca n) < crraE (W.σ j) (cb n) := by
    rw [crraE_eq (hca0 n), crraE_eq (hcb0 n)]
    have h1 := Real.rpow_lt_rpow_of_neg (hca0 n) (show ca n < cb n by rw [hab]; linarith)
      (by linarith : 1 - W.σ j < 0)
    exact div_lt_div_of_neg_of_lt (by linarith) (sub_lt_sub_right h1 1)
  refine ⟨a j, hA.limits j, fun _ _ => rfl, hcb0,
    π n * crraE (W.σ j) (cb n) - π n * crraE (W.σ j) (ca n),
    sub_pos.2 (mul_lt_mul_of_pos_left hun (hπ0 n)), Eventually.frequently ?_⟩
  filter_upwards [eventually_gt_atTop n.1] with N hN
  have h1 : valN (W.at c z y') 0 j (a j) N - valN (W.at c z (W.y c z)) 0 j (a j) N
      = dsum N fun k => π k * crraE (W.σ j) (cb k) - π k * crraE (W.σ j) (ca k) := by
    unfold valN dsum
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun t _ => (sum_sub_distrib _ _).symm
  have h2 : (dsum N fun k => if k = n then
        π n * crraE (W.σ j) (cb n) - π n * crraE (W.σ j) (ca n) else 0)
      ≤ dsum N fun k => π k * crraE (W.σ j) (cb k) - π k * crraE (W.σ j) (ca k) := by
    refine sum_le_sum fun t _ => sum_le_sum fun v _ => ?_
    show (if _ then _ else _) ≤ _
    split_ifs with h
    · rw [h]
    · exact sub_nonneg.2 (mul_le_mul_of_nonneg_left (hu _) (hπ0 _).le)
  rw [dsum_one hN _ fun k hk => ite_eq_right hk, ite_eq_left rfl] at h2
  linarith

/-- **NEGATIVE: voters who see only their own dues do not guard the limit.** Take
the same equilibrium and the same motion. A household that owes part of the
levy, and that the gate does not hold after `n`, keeps its plan within the
new gates and gains, once it takes returns and output as given. Such are all
households that carry no claims. The comparison of whole economies is what
`voters_guard_the_limit` uses. -/
theorem own_dues_NEGATIVE [Nonempty St] (b : VoteBase D lbar) (hP : ∀ h s, 0 < P h s)
    (hu : 0 ≤ u) {c : ℝ} {z : Plan (IHist St)} {a : I → IHist St → ℝ}
    (hA : (instV D e x0 f P u).Alloc c z a) (hz : ∀ n, 0 < z n 0) {j : I} {n : IHist St}
    (hfree : ∀ k, ihl n <:+ ihl k →
      a j k ≤ (1 - D.P.δ) * ain ((instV D e x0 f P u).house c) j (a j) k)
    (hlev : 0 < (levyAt e x0 f (ihl n) : ℝ) * u)
    (hpay : 0 < CompleteLoopAmendMotion.bears ((instV D e x0 f P u).full c) z a n j) :
    Limits { (instV D e x0 f P u).house c with
        κ := fun k => switchAt e x0 (amend f noLevy (ihl n)) (ihl k) } j (a j) ∧
      (instV D e x0 f P u).Gains c z a j n (CompleteLoopAmendMotion.yMotion
        ((instV D e x0 f P u).full c) z a
        fun k => levyAt e x0 (amend f noLevy (ihl n)) (ihl k) * u) := by
  set W := instV D e x0 f P u with hW
  have hK := kN_pos_inf (W := W) (c := c) b hz
  have hC := fun k => (cap_pos_inf (W := W) (c := c) b hz hA.build hA.share_mem k).1
  have hY : ∀ k, 0 < yN (W.full c) plain z k := fun k => b.mreg.Y_pos (hC k) (hK k)
  have hain := ain_nonneg_inf (W := W) (c := c) b hA j
  have hB : ∀ k, 0 ≤ CompleteLoopAmendMotion.bears (W.full c) z a k j := fun k => by
    have := hA.split_mem k
    exact add_nonneg (mul_nonneg (div_nonneg (hain k) (hK k).le) (b.tlo_nonneg.trans this.1))
      (mul_nonneg (b.ℓ_nonneg j) (sub_nonneg.2 (this.2.trans b.thi_le_one)))
  have hle : ∀ k, 0 ≤ W.lam k - levyAt e x0 (amend f noLevy (ihl n)) (ihl k) * u := fun k => by
    by_cases hs : ihl n <:+ ihl k
    · rw [CompleteLoopAmendMotion.noLevy_at hs, Nat.cast_zero, zero_mul, sub_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hu
    · rw [(CompleteLoopAmendMotion.amend_off hs).2]; exact (sub_self _).ge
  refine ⟨fun k => ⟨(hA.limits j k).1, fun h0 => ?_⟩, raise_gain hA (b.σ_gt_one j)
    (b.reg.β_pos j) (fun k => (histProb_pos_iff (fun h s => (hP h s).le) _).2 (reach_all hP _))
    (fun k => ?_) ?_⟩
  · by_cases hs : ihl n <:+ ihl k
    · exact hfree k hs
    · refine (hA.limits j k).2 ?_
      show switchAt e x0 f (ihl k) = 0
      have h1 : switchAt e x0 (amend f noLevy (ihl n)) (ihl k) = 0 := h0
      unfold switchAt at h1 ⊢
      rwa [(CompleteLoopAmendMotion.amend_off hs).1] at h1
  · exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (hle k) (hY k).le) (hB k))
  · refine lt_add_of_pos_right _ ?_
    show 0 < ((levyAt e x0 f (ihl n) : ℝ) * u
      - levyAt e x0 (amend f noLevy (ihl n)) (ihl n) * u) * _ * _
    rw [CompleteLoopAmendMotion.noLevy_at (List.suffix_refl _), Nat.cast_zero, zero_mul, sub_zero]
    exact mul_pos (mul_pos hlev (hY n)) hpay

end Institution

/-! ## Numbers -/

section Numbers

open CompleteLoopRepairInfinite (ihl)
open CompleteLoopVoteTight CompleteLoopRepairLedger CompleteLoopTreeRangeWitness
  CompleteLoopAmendValue CompleteLoopRepairEquilibrium CompleteLoopJoins CompleteLoopCapitalRange

omit [Fintype S] in
/-- What the shut economy can pay for is never empty: let capital wear out and
eat as much as is left. -/
theorem shut_exists {D : VData I κ J} {lbar : ℝ} (b : VoteBase D lbar) (n : IHist S) :
    ∃ X K C, 0 < X ∧ Shut D n X K C := by
  have hq : 0 < 1 - D.P.δ := by linarith [b.δ_lt_one]
  have hK : ∀ k : IHist S, 0 < (1 - D.P.δ) ^ k.1 := fun k => pow_pos hq _
  refine ⟨1, fun k => (1 - D.P.δ) ^ k.1, fun _ k => (1 - D.P.δ) ^ k.1, one_pos,
    fun s => pow_le_one₀ hq.le (by linarith [b.δ_pos]), fun k s _ _ => (pow_succ' _ _).le,
    fun k _ => ⟨hK k, fun _ => ⟨hK k, ?_⟩⟩⟩
  have hC := capTot_pos b.reg
  linarith [(b.mreg.Y_pos hC (hK k)).le.trans (b.mreg.Y_le_top hC (hK k))]

/-- **Witness (PROVED).** Yearly numbers: curvature four, patience `0.96` and
`0.94`, wear `0.08`, a cut with chance `1/4` a year and the tight levy, 1% of
output while financing is open and 2% after a failed repair. There is no last
date. At every node, whatever happened before, the motion to end the levy
for good does not carry among voters who compare whole economies, whoever
holds the claims. -/
theorem guard_witness : ∃ m0 cT z a, 0 < m0 ∧
    (instV yearF shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP
      (1 / 10000)).VoteEq cT z a ∧ (∀ n, m0 ≤ z n 0) ∧
    ∀ (n : IHist Bool) (c' : ℝ) (z' : Plan (IHist Bool)) (a' : Fin 2 → IHist Bool → ℝ),
      (instV yearF shock canonicalInstitutionalState
        (amend (tightRule canonicalInstitutionalState) noLevy (ihl n)) cutP (1 / 10000)).Alloc
          c' z' a' → (∀ k, 0 < z' k 0) →
      ¬ ∃ G : Finset (Fin 2), VotingPower.Decisive (yearF.rule.weights
          (xN ((instV yearF shock canonicalInstitutionalState (tightRule canonicalInstitutionalState)
            cutP (1 / 10000)).full cT) plain z a n)) yearF.rule.quota G ∧
        ∀ i ∈ G, PrefersShut (instV yearF shock canonicalInstitutionalState
          (tightRule canonicalInstitutionalState) cutP (1 / 10000)) cT z a (fun j =>
            cN ((instV yearF shock canonicalInstitutionalState
                (amend (tightRule canonicalInstitutionalState) noLevy (ihl n)) cutP (1 / 10000)).house c')
              ((instV yearF shock canonicalInstitutionalState
                (amend (tightRule canonicalInstitutionalState) noLevy (ihl n)) cutP (1 / 10000)).r c' z')
              ((instV yearF shock canonicalInstitutionalState
                (amend (tightRule canonicalInstitutionalState) noLevy (ihl n)) cutP (1 / 10000)).y c' z')
              j (a' j)) n i := by
  classical
  have hv := canonical_institutional_viability
  have hsur : ∀ s, shock s ≠ Disturbance.costSurge := fun s => by cases s <;> decide
  have hag : scarceP.α + scarceP.γ < 1 := by norm_num [scarceP, ordP]
  obtain ⟨m0, cT, z, a, h1, h2, h3, h4⟩ := voters_guard_the_limit (St := Bool) (e := shock)
    (x0 := canonicalInstitutionalState) (P := cutP) (u := 1 / 10000) (hi := 200) yearF_base (fun _ => by norm_num [yearF, CompleteLoopVoteTreeWitness.yearD])
    (fixedL_pow scarceP_regular hag) hv hsur (fun _ s => by cases s <;> norm_num [cutP])
    cutP_law.2 (by norm_num) (by norm_num) (f := tightRule canonicalInstitutionalState)
    (fun h x => by
      rw [canonical_tight.2]
      unfold tightRule raiseRule
      rw [canonical_tight.2]
      split_ifs with hx
      · exact ⟨le_rfl, fun _ => le_rfl⟩
      · exact ⟨by norm_num, fun h => absurd h hx⟩)
  refine ⟨m0, cT, z, a, h1, h2, h3, fun n => h4 n ?_ ?_⟩
  · have hst := tight_stock (e := shock) hv canonical_tight.1 hsur (ihl n)
    have hc := hst.1
    rw [canonical_tight.2] at hc
    by_cases ho : FinancingOpen (stateAt shock canonicalInstitutionalState
        (tightRule canonicalInstitutionalState) (ihl n))
    · have := hst.2.1 ho; rw [canonical_tight.2] at this; omega
    · have := hst.2.2.1 ho; omega
  · rw [filter_false_of_mem fun j _ => not_not.2 (yearF_patient j)]
    intro hd
    have h5 := share_nonneg_inf (W := instV yearF shock canonicalInstitutionalState
      (tightRule canonicalInstitutionalState) cutP (1 / 10000)) (c := cT) yearF_base h2.toAlloc
      (fun n => h1.trans_le (h3 n)) n
    obtain ⟨i, hi⟩ := decisive_nonempty yearF_base.quota h5 hd
    exact absurd hi (notMem_empty i)

end Numbers

end CompleteLoopAmendForever

#print axioms CompleteLoopAmendForever.below_rank
#print axioms CompleteLoopAmendForever.subsum_def
#print axioms CompleteLoopAmendForever.below_ich
#print axioms CompleteLoopAmendForever.sub_level
#print axioms CompleteLoopAmendForever.subsum_mono
#print axioms CompleteLoopAmendForever.subsum_disc
#print axioms CompleteLoopAmendForever.subsum_grows
#print axioms CompleteLoopAmendForever.goingOn_eq
#print axioms CompleteLoopAmendForever.shut_capital
#print axioms CompleteLoopAmendForever.shut_loss
#print axioms CompleteLoopAmendForever.kept_loss
#print axioms CompleteLoopAmendForever.shut_loses
#print axioms CompleteLoopAmendForever.shut_never_carries
#print axioms CompleteLoopAmendForever.conditions_clash
#print axioms CompleteLoopAmendForever.cap_pos_inf
#print axioms CompleteLoopAmendForever.kN_pos_inf
#print axioms CompleteLoopAmendForever.owned_inf
#print axioms CompleteLoopAmendForever.ain_nonneg_inf
#print axioms CompleteLoopAmendForever.share_nonneg_inf
#print axioms CompleteLoopAmendForever.income_floor
#print axioms CompleteLoopAmendForever.shut_of_alloc
#print axioms CompleteLoopAmendForever.keeps_row
#print axioms CompleteLoopAmendForever.inst_ok
#print axioms CompleteLoopAmendForever.below_suffix
#print axioms CompleteLoopAmendForever.voters_guard_the_limit
#print axioms CompleteLoopAmendForever.raise_gain
#print axioms CompleteLoopAmendForever.own_dues_NEGATIVE
#print axioms CompleteLoopAmendForever.shut_exists
#print axioms CompleteLoopAmendForever.guard_witness
