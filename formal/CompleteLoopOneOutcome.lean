/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopLongShare
import CompleteLoopGroupExit

/-!
# One outcome or many

The complete loop with no last date has a vote equilibrium
(`CompleteLoopVoteTreeCut.vote_equilibrium_no_last_date`). Is it the only one? Here
are an exact case with a continuum of them, and an exact case with one.

Both are about households in proportion (`InProportion`): the same patience and the same
curvature, and each starts with the same part of all claims as of all labour. They
may be of any sizes. Each then holds that part at every node (`alike_share`).
Households that are alike are one case (`Alike.inProportion`, `alike_same`).

## Many

- PROVED `several_outcomes`: let every household have some labour, or be impatient enough
  (`β (1 - δ) ^ (1 - σ) < 1`). With the split of the levy on the ballot, there is a vote
  equilibrium for every split on the ballot, with that split at every node. Each
  household holds the same part of claims as of labour, so no split moves what it
  owes, and nobody gains from another one.
- PROVED `every_split_one_floor`: when compute is plentiful and does not wear out, one
  floor on capacity serves every split, so all these outcomes are outcomes of one
  economy with the same givens (`floor_free`).
- PROVED `lower_incomes`: a change in incomes is carried only if those whose income rises
  somewhere are decisive.
- PROVED `outcomes_differ`: on a line of dates with open financing and a levy, two of
  them with different splits do not have the same claims and capacity. The split
  changes the return on saving.
- PROVED `many_witness`: one yearly economy with two households that are alike, and one
  floor on capacity. There are as many outcomes as numbers between zero and one.
  Their capacity is the same and their claims differ.

## One

- PROVED `one_outcome`: on any tree of shocks and closures, let compute never be short,
  and fix the split where the levy takes the same part of capital's income and of
  labour's (or let there be no levy). Then any two vote equilibria have the same
  claims, capital, capacity and consumption at every node. The vote on investment
  may differ in name only: there is no rent to invest.
- PROVED `good_of_vote`: compute is never short in any vote equilibrium when capacity
  does not wear out and the first capacity covers the demand at a level of capital
  that nobody can pass. It holds in an economy plain but for its ballot
  (`VInf.PlainButBallot`): only that labour does not differ by node is used, never
  that the ballot's limits do not. `kN_le_of_vote` exports the bound on capital
  at every node that the proof of `good_of_vote` already had.
- PROVED `one_witness`: a yearly economy with real shocks, the tight levy and plenty of
  compute has a vote equilibrium, and every other one is the same.

## Leaving

- PROVED `group_exit_witness`: the numbers for `CompleteLoopGroupExit.group_exit`. In that
  yearly economy one of the two households takes out half of all claims at any node.

## What this says

The ballot on the split is where the choice between outcomes lies. When people are in
proportion it is not decided by their votes, though it matters to all of them.

## Limits

- Here the outcome is unique only when households are in proportion and compute is
  plentiful. When compute is short its rent is paid to claims, so the return is not
  output at the margin.
  `CompleteLoopOutcomes` has what holds when people differ and when compute is short.
- `good_of_vote`, `every_split_one_floor` and both witnesses need compute that never wears
  out, and plenty of it. When compute wears out or is short, `several_outcomes` still
  gives an outcome for every split, but the floor on capacity may differ from split
  to split.
- "Exactly one" is for one given floor on capacity and a split that is fixed and not
  voted on. It is about claims, capital, capacity and consumption. The voted share of
  investment is not covered: with no rent, every share invests nothing.
- The continuum comes from households whose claims are exactly in proportion to their
  labour.
-/

namespace CompleteLoopOneOutcome

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopTree CompleteLoopTreeInf CompleteLoopVoteTreeHouse CompleteLoopVoteMarket
  CompleteLoopVoteTree CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange CompleteLoopVoteNode
  CompleteLoopVoteTreeCut CompleteLoopNodeRange CompleteLoopPlanUnique CompleteLoopLongShare
  CompleteLoopRationed CompleteLoopWitness CompleteLoopGroupExit CrraGeneralSigma
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par crraE crraE_eq)

universe u

variable {S : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- **Households that are alike.** -/
structure Alike (D : VData I κ J) : Prop where
  β : ∀ i j, D.P.β i = D.P.β j
  σ : ∀ i j, D.σ i = D.σ j
  ℓ : ∀ i j, D.ℓ i = D.ℓ j
  x0 : ∀ i j, D.x0 i = D.x0 j

/-- **Households whose claims are in proportion to their labour**, with the same patience
and the same curvature. They may be of any sizes: one may have ten times the labour
and ten times the first claims of another. -/
structure InProportion (D : VData I κ J) : Prop where
  β : ∀ i j, D.P.β i = D.P.β j
  σ : ∀ i j, D.σ i = D.σ j
  own : ∀ j, D.x0 j = D.ℓ j

/-- Households that are alike are in proportion. -/
theorem Alike.inProportion {D : VData I κ J} {lbar : ℝ} (h : Alike D) (b : VoteBase D lbar) :
    InProportion D := by
  refine ⟨h.β, h.σ, fun j => ?_⟩
  have h1 := b.x0_sum
  have h2 := b.ℓ_sum
  rw [sum_congr rfl fun i _ => h.x0 i j, sum_const, nsmul_eq_mul] at h1
  rw [sum_congr rfl fun i _ => h.ℓ i j, sum_const, nsmul_eq_mul] at h2
  have h3 : ((univ : Finset I).card : ℝ) ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at h1; exact zero_ne_one h1
  exact mul_left_cancel₀ h3 (h1.trans h2.symm)

section Same

variable [Fintype S] {W : VInf S I κ J} {lbar c : ℝ} {k : ℕ} {z : Plan (IHist S)}
  {a : I → IHist S → ℝ}

/-- **Households that are alike carry the same claims (PROVED).** -/
theorem alike_same [W.Plain] (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (hA : Alike W.toVData)
    (h : W.VoteEq c z a) (i j : I) : a i = a j := by
  obtain ⟨D, lam, kap, pr, rfl⟩ := VInf.Plain.out W
  set W : VInf S I κ J := { D with lam := lam, kap := kap, pr := pr }
  funext n
  have := scaled_ratio b ho h one_pos (i := i) (j := j) (by rw [one_mul]; exact hA.ℓ i j)
    (by rw [one_mul]; exact hA.x0 i j) (hA.β i j) (hA.σ i j) n
  rwa [one_mul] at this

/-- **Each holds the same part of all claims as of all labour (PROVED)**, at every node, when
it starts so. Households may be of any sizes. -/
theorem alike_share [W.Plain] (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (hA : InProportion W.toVData)
    (h : W.VoteEq c z a) (n : IHist S) (j : I) :
    ain (W.house c) j (a j) n = W.ℓ j * kN (W.full c) plain z n := by
  obtain ⟨D, lam, kap, pr, rfl⟩ := VInf.Plain.out W
  set W : VInf S I κ J := { D with lam := lam, kap := kap, pr := pr }
  have hℓ : ∀ i, 0 < W.ℓ i := fun i => (b.able i).elim id fun h => by rwa [hA.own i] at h
  have hs : ∀ i, ain (W.house c) i (a i) n = W.ℓ i / W.ℓ j * ain (W.house c) j (a j) n := fun i => by
    have e1 : W.ℓ i = W.ℓ i / W.ℓ j * W.ℓ j := (div_mul_cancel₀ _ (hℓ j).ne').symm
    have e2 : W.x0 i = W.ℓ i / W.ℓ j * W.x0 j := by rw [hA.own i, hA.own j]; exact e1
    unfold ain
    rcases (W.house c).tr.par n with _ | m
    · show W.x0 i * _ = _ * (W.x0 j * _); rw [← mul_assoc, ← e2]
    · exact scaled_ratio b ho h (div_pos (hℓ i) (hℓ j)) e1 e2 (hA.β i j) (hA.σ i j) m
  have h1 : ∑ i, ain (W.house c) i (a i) n = kN (W.full c) plain z n :=
    owned_sum (V := W.full c) b.x0_sum h.clear n
  rw [sum_congr rfl fun i _ => hs i, ← sum_mul, ← sum_div, b.ℓ_sum] at h1
  rw [← h1]
  have := (hℓ j).ne'
  field_simp

end Same

/-! ## Many outcomes -/

section Many

variable [Fintype S]

/-- The economy with the split held at `τ`. -/
def hold1 (W : VInf S I κ J) (τ : ℝ) : VInf S I κ J :=
  { { W.toVData with tlo := τ, thi := τ } with lam := W.lam, kap := W.kap, pr := W.pr }

instance (W : VInf S I κ J) (τ : ℝ) : (hold1 W τ).Plain := ⟨rfl, rfl, rfl, rfl, rfl⟩

omit [Fintype S] in
/-- **With the split held at any value on the ballot, the economy meets the
conditions.** -/
theorem hold1_base {W : VInf S I κ J} {lbar τ : ℝ} (b : VoteBase W.toVData lbar)
    (hτ : τ ∈ Set.Icc W.tlo W.thi) : VoteBase (hold1 W τ).toVData lbar :=
  { b with
    tlo_nonneg := b.tlo_nonneg.trans hτ.1
    tlo_le := le_rfl
    thi_le_one := hτ.2.trans b.thi_le_one
    cap_ok := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hτ.2 b.lbar_nonneg) b.cap_ok
    wage_ok := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (show 1 - τ ≤ 1 - W.tlo by linarith [hτ.1])
      b.lbar_nonneg) b.wage_ok }

/-- **Only those whose incomes rise somewhere can carry a change (PROVED).** Let `L` hold
every household whose income rises at some node. If `L` is not decisive, no
coalition carries the change. -/
theorem lower_incomes {W : VInf S I κ J} [W.Plain] {lbar c : ℝ} {k : ℕ} (b : VoteBase W.toVData lbar)
    (ho : InfOK W lbar k) {z : Plan (IHist S)} {a : I → IHist S → ℝ} {n : IHist S}
    (hK : 0 < kN (W.full c) plain z n) (ha : ∀ j, 0 ≤ ain (W.house c) j (a j) n)
    (hbest : ∀ j p, Limits (W.house c) j p → (∀ n, 0 < cN (W.house c) (W.r c z) (W.y c z) j p n) →
      ∀ ε > 0, ∀ᶠ N in atTop,
        valN (W.at c z (W.y c z)) 0 j p N ≤ valN (W.at c z (W.y c z)) 0 j (a j) N + ε)
    {y' : I → IHist S → ℝ} {L : Finset I}
    (hL : ¬ VotingPower.Decisive (W.rule.weights (xN (W.full c) plain z a n)) W.rule.quota L)
    (hy : ∀ i ∉ L, ∀ m, y' i m ≤ W.y c z i m) : ¬ W.Moves c z a n y' := by
  obtain ⟨D, lam, kap, pr, rfl⟩ := VInf.Plain.out W
  set W : VInf S I κ J := { D with lam := lam, kap := kap, pr := pr }
  rintro ⟨G, hG, hg⟩
  have hw : ∀ i, 0 ≤ W.rule.weights (xN (W.full c) plain z a n) i :=
    W.rule.weights_nonneg _ fun j => div_nonneg (ha j) hK.le
  obtain ⟨i, hi, hiL⟩ : ∃ i ∈ G, i ∉ L := by
    by_contra hno
    push Not at hno
    exact hL (VotingPower.decisive_mono hw hno hG)
  obtain ⟨p, hp, -, hpc, η, hη, hf⟩ := hg i hi
  have hle : ∀ m, cN (W.house c) (W.r c z) y' i p m ≤ cN (W.house c) (W.r c z) (W.y c z) i p m :=
    fun m => by unfold cN; linarith [hy i hiL m]
  have hpc' := fun m => (hpc m).trans_le (hle m)
  have hσ := b.σ_gt_one i
  have hval : ∀ N, valN (W.at c z y') 0 i p N ≤ valN (W.at c z (W.y c z)) 0 i p N := fun N =>
    dsum_mono' (fun m => by
      show (W.house c).π i m * crraE (W.σ i) (cN (W.house c) (W.r c z) y' i p m)
        ≤ (W.house c).π i m * crraE (W.σ i) (cN (W.house c) (W.r c z) (W.y c z) i p m)
      rw [crraE_eq (hpc m), crraE_eq (hpc' m)]
      exact mul_le_mul_of_nonneg_left (CompleteLoopTreeRange.crra_mono (by linarith) (by linarith)
        (hpc m) (hle m)) (mul_pos (pow_pos (b.reg.β_pos i) _) (ho.pr_pos m)).le) N
  obtain ⟨N, h8, h9⟩ := (hf.and_eventually (hbest i p hp hpc' (η / 2) (by linarith))).exists
  linarith [hval N]

/-- **A change that moves nobody's income carries nobody (PROVED).** -/
theorem same_incomes {W : VInf S I κ J} [W.Plain] {lbar c : ℝ} {k : ℕ} (b : VoteBase W.toVData lbar)
    (ho : InfOK W lbar k) {z : Plan (IHist S)} {a : I → IHist S → ℝ} {n : IHist S}
    (hK : 0 < kN (W.full c) plain z n) (ha : ∀ j, 0 ≤ ain (W.house c) j (a j) n)
    (hbest : ∀ j p, Limits (W.house c) j p → (∀ n, 0 < cN (W.house c) (W.r c z) (W.y c z) j p n) →
      ∀ ε > 0, ∀ᶠ N in atTop,
        valN (W.at c z (W.y c z)) 0 j p N ≤ valN (W.at c z (W.y c z)) 0 j (a j) N + ε)
    {y' : I → IHist S → ℝ} (hy : ∀ i, y' i = W.y c z i) : ¬ W.Moves c z a n y' := by
  refine lower_incomes b ho hK ha hbest (L := ∅) (fun h => ?_) fun i _ m => (congrFun (hy i) m).le
  have hw : ∀ i, 0 ≤ W.rule.weights (xN (W.full c) plain z a n) i :=
    W.rule.weights_nonneg _ fun j => div_nonneg (ha j) hK.le
  have h5 : W.rule.quota * ∑ i, W.rule.weights (xN (W.full c) plain z a n) i < 0 := by
    simpa [VotingPower.Decisive, VotingPower.weight] using h
  have h7 : 0 ≤ W.rule.quota := by linarith [b.quota]
  have h6 := mul_nonneg h7 (sum_nonneg fun i (_ : i ∈ univ) => hw i)
  linarith

/-- **An outcome for every split (PROVED).** Households are in proportion. For every split `τ`
on the ballot there is a vote equilibrium with no last date in which the split is
`τ` at every node, although every other split on the ballot may be proposed at every
node. The floor `c` on capacity may differ from split to split. `every_split_one_floor`
has one floor for all. -/
theorem several_outcomes [DecidableEq S] [Nonempty S] [Nonempty I] {W : VInf S I κ J} [W.Plain] {lbar : ℝ}
    {k : ℕ} (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hj : ∀ j, 0 < W.ℓ j ∨ W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1) (hA : InProportion W.toVData) {τ : ℝ}
    (hτ : τ ∈ Set.Icc W.tlo W.thi) :
    ∃ (m0 c : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ), 0 < m0 ∧ 0 < c ∧ W.VoteEq c z a ∧
      (∀ n, z n 2 = τ) ∧ (∀ n, m0 ≤ z n 0) ∧ (∀ n, c ≤ z n 1) ∧
      (∀ n, NodeLinks (W.full c) z a n) ∧
      ∃ M ch, VHypT ((hold1 W τ).full c) lbar M ch fun _ => m0 := by
  obtain ⟨D, lam, kap, pr, rfl⟩ := VInf.Plain.out W
  set W : VInf S I κ J := { D with lam := lam, kap := kap, pr := pr }
  have b1 := hold1_base b hτ
  have ho1 : InfOK (hold1 W τ) lbar k :=
    ⟨ho.lam_nonneg, ho.lam_le, ho.open_or, ho.rows, ho.pr_pos, ho.pr_root, ho.pr_sum⟩
  obtain ⟨m0, M, c, ch, z, a, h1, h2, hv, h3, h4, hfull, hzB⟩ :=
    vote_equilibrium_no_last_date (W := hold1 W τ) b1 ho1 hj
  have hl := fun n => (links_of_vote b1 ho1.lam_nonneg ho1.lam_le hv h1 h2 h3 (fun n => (h4 n).1) hfull
    hzB n).1
  have hs : ∀ n, z n 2 = τ := fun n => le_antisymm (hv.split_mem n).2 (hv.split_mem n).1
  have hsh := alike_share b1 ho1 (W := hold1 W τ) ⟨hA.β, hA.σ, hA.own⟩ hv
  have hK : ∀ n, 0 < kN (W.full c) plain z n := fun n => by
    unfold kN
    rcases (W.full c).tr.par n with _ | p
    · exact b.reg.K0_pos
    · exact h1.trans_le (h3 p).1
  refine ⟨m0, c, z, a, h1, h2,
    { limits := hv.limits
      pos := hv.pos
      best := hv.best
      clear := hv.clear
      build := hv.build
      split_mem := fun n => by rw [hs]; exact hτ
      share_mem := hv.share_mem
      split_unbeaten := fun n t _ => ?_
      invest_unbeaten := hv.invest_unbeaten }, hs, fun n => (h3 n).1, fun n => (h4 n).1,
    fun n => ⟨(hl n).owned, (hl n).room, (hl n).dues, (hl n).covers, (hl n).compute, (hl n).income,
      (hl n).saving, (hl n).carried, (hl n).capacity, (hl n).pays, (hl n).goods⟩, M, ch, hfull⟩
  -- no split moves what anybody owes, so nobody gains
  refine same_incomes (W := W) (c := c) b ho (hK n) (fun j => ?_) hv.best fun i => ?_
  · have e : ain (W.house c) j (a j) n = W.ℓ j * kN (W.full c) plain z n := hsh n j
    rw [e]; exact mul_nonneg (b.ℓ_nonneg j) (hK n).le
  · funext m
    unfold ySplit
    have hx : xN (W.full c) plain z a n i = W.ℓ i := by
      have e : ain (W.house c) i (a i) n = W.ℓ i * kN (W.full c) plain z n := hsh n i
      show ain (W.house c) i (a i) n / _ = _
      rw [e, mul_div_cancel_right₀ _ (hK n).ne']
    rw [hx]
    have h7 : (W.full c).lab i n = W.ℓ i := rfl
    rw [h7, sub_self, mul_zero, ite_self, add_zero]
    rfl

end Many

section Differ

variable {W : VInf Unit I κ J} {lbar c c' : ℝ} {k : ℕ} {z z' : Plan (IHist Unit)}
  {a : I → IHist Unit → ℝ}

/-- **Outcomes with different splits are different outcomes (PROVED).** Households are
alike, on a line of dates with open financing and a levy. Take two vote equilibria
with the same claims and the same capacity at every date. Then the split is the
same in both at every date after the first: it sets the return that makes people
save what they save. -/
theorem outcomes_differ [W.Plain] [Nonempty I] (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hA : InProportion W.toVData) (hk : ∀ n, W.kap n = 1) (h : W.VoteEq c z a) (h' : W.VoteEq c' z' a)
    (hl : ∀ n, NodeLinks (W.full c) z a n) (hl' : ∀ n, NodeLinks (W.full c') z' a n)
    (hz : ∀ n, 0 < z n 0) (hcap : ∀ n, z' n 1 = z n 1) (t : ℕ) (hlam : 0 < W.lam (at' (t + 1))) :
    z (at' (t + 1)) 2 = z' (at' (t + 1)) 2 := by
  obtain ⟨D, lam, kap, pr, rfl⟩ := VInf.Plain.out W
  set W : VInf Unit I κ J := { D with lam := lam, kap := kap, pr := pr }
  have hz0 : ∀ n, z' n 0 = z n 0 := fun n => by rw [h.clear, h'.clear]
  have hK : ∀ n, kN (W.full c') plain z' n = kN (W.full c) plain z n := fun n => by
    unfold kN
    rcases hp : (itree Unit).par n with _ | m
    · have e1 : (W.full c').tr.par n = none := hp
      have e2 : (W.full c).tr.par n = none := hp
      rw [e1, e2]; rfl
    · have e1 : (W.full c').tr.par n = some m := hp
      have e2 : (W.full c).tr.par n = some m := hp
      rw [e1, e2]; exact hz0 m
  have hC : ∀ n, cap (W.full c') z' n = cap (W.full c) z n := fun n => by
    unfold cap
    rcases hp : (itree Unit).par n with _ | m
    · have e1 : (W.full c').tr.par n = none := hp
      have e2 : (W.full c).tr.par n = none := hp
      rw [e1, e2]; rfl
    · have e1 : (W.full c').tr.par n = some m := hp
      have e2 : (W.full c).tr.par n = some m := hp
      rw [e1, e2]; exact hcap m
  have hi : ∀ n, iN (W.full c') plain z' n = iN (W.full c) plain z n := fun n => by
    have g1 := h.build n
    have g2 := h'.build n
    unfold capOut at g1 g2
    rw [ite_eq_left (inner_full n)] at g1 g2
    rw [hcap, g1, hC] at g2
    have g3 := add_left_cancel g2
    exact ((div_left_inj' (show (W.full c).bc ≠ 0 from b.bc_pos.ne')).1 g3).symm
  have hY : ∀ n, yN (W.full c') plain z' n = yN (W.full c) plain z n := fun n => by
    unfold yN; rw [hC, hK]; rfl
  have hR : ∀ n, rnN (W.full c') plain z' n = rnN (W.full c) plain z n := fun n => by
    unfold rnN; rw [hC, hK]; rfl
  have hKp := fun n => (hl n).owned.1
  -- a household's goods do not depend on the split
  have hsame : ∀ j n, cN (W.house c) (W.r c z) (W.y c z) j (a j) n
      = cN (W.house c') (W.r c' z') (W.y c' z') j (a j) n := fun j n => by
    have f1 : cN (W.house c) (W.r c z) (W.y c z) j (a j) n
        = W.ℓ j * (capI (W.full c) plain z n + wgN (W.full c) plain z n) - a j n := by
      unfold cN
      rw [alike_share b ho hA h n j]
      show capI (W.full c) plain z n / kN (W.full c) plain z n * _ + W.ℓ j * wgN (W.full c) plain z n - _ = _
      have := hKp n
      field_simp
    have f2 : cN (W.house c') (W.r c' z') (W.y c' z') j (a j) n
        = W.ℓ j * (capI (W.full c') plain z' n + wgN (W.full c') plain z' n) - a j n := by
      unfold cN
      rw [alike_share b ho hA h' n j]
      show capI (W.full c') plain z' n / kN (W.full c') plain z' n * _
        + W.ℓ j * wgN (W.full c') plain z' n - _ = _
      have := (hl' n).owned.1
      field_simp
    have f3 : capI (W.full c') plain z' n + wgN (W.full c') plain z' n
        = capI (W.full c) plain z n + wgN (W.full c) plain z n := by
      unfold capI wgN
      rw [hY, hR, hi, hK]
      show (W.prod.α - z' n 2 * W.lam n) * _ + _ + (1 - W.P.δ) * _ + (W.prod.ω - (1 - z' n 2) * W.lam n) * _
        = (W.prod.α - z n 2 * W.lam n) * _ + _ + (1 - W.P.δ) * _ + (W.prod.ω - (1 - z n 2) * W.lam n) * _
      ring
    rw [f1, f2, f3]
  obtain ⟨j, hj⟩ : ∃ j, 0 < a j (at' t) := by
    by_contra hn
    push Not at hn
    have := hz (at' t)
    rw [h.clear] at this
    exact absurd (sum_nonpos fun j _ => hn j) (not_le.2 this)
  have e1 := euler_line b ho hk h hj
  have e2 := euler_line b ho hk h' hj
  unfold eat at e1 e2
  rw [← hsame, ← hsame] at e2
  have hp := Real.rpow_pos_of_pos (h.pos j (at' (t + 1))) (-W.σ j)
  have e3 : W.r c z (at' (t + 1)) = W.r c' z' (at' (t + 1)) :=
    mul_left_cancel₀ (b.reg.β_pos j).ne' (mul_right_cancel₀ hp.ne' (e1.symm.trans e2))
  set n := at' (t + 1)
  have e4 : capI (W.full c) plain z n = capI (W.full c') plain z' n := by
    have e5 : capI (W.full c) plain z n / kN (W.full c) plain z n
      = capI (W.full c') plain z' n / kN (W.full c') plain z' n := e3
    rw [hK] at e5
    exact (div_left_inj' (hKp n).ne').1 e5
  have hYp : 0 < yN (W.full c) plain z n := b.mreg.Y_pos (hl n).room (hKp n)
  unfold capI at e4
  rw [hY, hR, hi, hK] at e4
  have e6 : (W.prod.α - z n 2 * W.lam n) * yN (W.full c) plain z n
      = (W.prod.α - z' n 2 * W.lam n) * yN (W.full c) plain z n := by
    have e7 : (W.prod.α - z n 2 * W.lam n) * yN (W.full c) plain z n
        + (rnN (W.full c) plain z n - iN (W.full c) plain z n) + (1 - W.P.δ) * kN (W.full c) plain z n
      = (W.prod.α - z' n 2 * W.lam n) * yN (W.full c) plain z n
        + (rnN (W.full c) plain z n - iN (W.full c) plain z n) + (1 - W.P.δ) * kN (W.full c) plain z n := e4
    linarith
  have e8 := mul_right_cancel₀ hYp.ne' e6
  exact mul_right_cancel₀ hlam.ne' (by linarith : z n 2 * W.lam n = z' n 2 * W.lam n)

end Differ

/-! ## One outcome -/

section One

variable [Fintype S] {W : VInf S I κ J} {lbar c : ℝ} {k : ℕ}

/-- **Output lies under its tangent**, valued at capital's share, while compute is not
short: what capital `K'` would make is at most what it earns at the prices of
capital `K`, wages included. -/
def Tangent (m : Mkt) : Prop := ∀ C K K' : ℝ, 0 < K → 0 < K' → m.D K ≤ C → m.D K' ≤ C →
  (m.α + m.ω) * m.Y C K' ≤ m.α * m.Y C K / K * K' + m.ω * m.Y C K

/-- Compute is never short in an outcome. -/
def Plenty (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S)) : Prop :=
  ∀ n, W.prod.D (kN (W.full c) plain z n) ≤ cap (W.full c) z n

omit [Fintype S] in
/-- With plenty of compute there is no rent and no investment, and capacity only
wears out. -/
theorem plenty_flat (b : VoteBase W.toVData lbar) {z : Plan (IHist S)} (hp : Plenty W c z)
    (hK : ∀ n, 0 < kN (W.full c) plain z n) (hC : ∀ n, 0 < cap (W.full c) z n)
    (hf : ∀ n, baseN (W.full c) z n ≤ topN (W.full c) plain z n) (hu : W.topUp = 0)
    (n : IHist S) : rnN (W.full c) plain z n = 0 ∧ iN (W.full c) plain z n = 0 := by
  have h1 : rnN (W.full c) plain z n = 0 := by
    refine le_antisymm (not_lt.1 fun h => ?_) (b.mreg.rn_nonneg (hC n) (hK n))
    exact absurd ((b.mreg.rn_pos_iff (hC n) (hK n)).1 h) (not_lt.2 (hp n))
  refine ⟨h1, ?_⟩
  have h2 : topN (W.full c) plain z n ≤ 0 :=
    (min_le_left _ _).trans (by rw [topUpN_zero _ _ _ hu, add_zero]; exact h1.le)
  have h3 : 0 ≤ baseN (W.full c) z n := mul_nonneg b.bc_pos.le (le_max_left _ _)
  have h4 : baseN (W.full c) z n = 0 := le_antisymm ((hf n).trans h2) h3
  have h5 : topN (W.full c) plain z n = 0 := le_antisymm h2 (h4 ▸ hf n)
  unfold iN spN
  split_ifs
  · rw [h4, h5]; ring
  · rfl

/-- An outcome whose stocks are positive and whose rent can keep the floor. The
existence theorem gives these. Only the rent pays for compute here. -/
structure Good (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ) : Prop where
  votes : W.VoteEq c z a
  K_pos : ∀ n, 0 < kN (W.full c) plain z n
  C_pos : ∀ n, 0 < cap (W.full c) z n
  floor : ∀ n, baseN (W.full c) z n ≤ topN (W.full c) plain z n
  plenty : Plenty W c z
  rent_only : W.topUp = 0

/-- **At the prices of one outcome, the claims of another buy at least what they buy
there (PROVED).** -/
theorem buys_more [W.Plain] (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (hA : InProportion W.toVData)
    (hT : Tangent W.prod) {τ : ℝ} (hτ : ∀ n, W.lam n * (τ * (W.prod.α + W.prod.ω) - W.prod.α) = 0)
    (hlam : ∀ n, W.lam n ≤ W.prod.α + W.prod.ω) {z z' : Plan (IHist S)} {a a' : I → IHist S → ℝ}
    (h : Good W c z a) (h' : Good W c z' a') (hs : ∀ n, z n 2 = τ) (hs' : ∀ n, z' n 2 = τ)
    (hcap : ∀ n, cap (W.full c) z' n = cap (W.full c) z n) (j : I) (n : IHist S) :
    cN (W.house c) (W.r c z') (W.y c z') j (a' j) n ≤ cN (W.house c) (W.r c z) (W.y c z) j (a' j) n := by
  obtain ⟨D, lam, kap, pr, rfl⟩ := VInf.Plain.out W
  set W : VInf S I κ J := { D with lam := lam, kap := kap, pr := pr }
  obtain ⟨r1, i1⟩ := plenty_flat b h.plenty h.K_pos h.C_pos h.floor h.rent_only n
  obtain ⟨r2, i2⟩ := plenty_flat b h'.plenty h'.K_pos h'.C_pos h'.floor h'.rent_only n
  have hK := h.K_pos n
  have hK' := h'.K_pos n
  have hsum : 0 < W.prod.α + W.prod.ω := add_pos b.mreg.α_pos b.mreg.ω_pos
  set K := kN (W.full c) plain z n with hKd
  set K' := kN (W.full c) plain z' n with hKd'
  set C := cap (W.full c) z n with hCd
  have hp := h.plenty n
  have hp' := h'.plenty n
  rw [hcap] at hp'
  have ht := hT C K K' hK hK' hp hp'
  -- the levy takes the same part of both incomes
  set g := 1 - W.lam n / (W.prod.α + W.prod.ω) with hg
  have hg0 : 0 ≤ g := by rw [hg, sub_nonneg, div_le_one hsum]; exact hlam n
  have eα : W.prod.α - τ * W.lam n = g * W.prod.α := by
    have := hτ n; rw [hg]; field_simp; linarith
  have eω : W.prod.ω - (1 - τ) * W.lam n = g * W.prod.ω := by
    have := hτ n; rw [hg]; field_simp; linarith
  have hr : W.r c z n = g * (W.prod.α * W.prod.Y C K) / K + (1 - W.P.δ) := by
    show capI (W.full c) plain z n / K = _
    unfold capI
    rw [r1, i1, hs]
    show ((W.prod.α - τ * W.lam n) * W.prod.Y C K + (0 - 0) + (1 - W.P.δ) * K) / K = _
    rw [eα]; field_simp; ring
  have hr' : W.r c z' n = g * (W.prod.α * W.prod.Y C K') / K' + (1 - W.P.δ) := by
    show capI (W.full c) plain z' n / K' = _
    unfold capI yN
    rw [r2, i2, hs', hcap]
    show ((W.prod.α - τ * W.lam n) * W.prod.Y C K' + (0 - 0) + (1 - W.P.δ) * K') / K' = _
    rw [eα]; field_simp; ring
  have hy : W.y c z j n = W.ℓ j * (g * W.prod.ω * W.prod.Y C K) := by
    show W.ℓ j * ((W.prod.ω - (1 - z n 2) * W.lam n) * W.prod.Y C K) = _
    rw [hs, eω]
  have hy' : W.y c z' j n = W.ℓ j * (g * W.prod.ω * W.prod.Y C K') := by
    show W.ℓ j * ((W.prod.ω - (1 - z' n 2) * W.lam n) * W.prod.Y (cap (W.full c) z' n) K') = _
    rw [hs', eω, hcap]
  unfold cN
  rw [alike_share b ho hA h'.votes n j, hr, hr', hy, hy']
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hg0) (b.ℓ_nonneg j)
  have e1 : (g * (W.prod.α * W.prod.Y C K') / K' + (1 - W.P.δ)) * (W.ℓ j * K')
      + W.ℓ j * (g * W.prod.ω * W.prod.Y C K')
      = W.ℓ j * (g * ((W.prod.α + W.prod.ω) * W.prod.Y C K')) + (1 - W.P.δ) * (W.ℓ j * K') := by
    field_simp; ring
  have e2 : (g * (W.prod.α * W.prod.Y C K) / K + (1 - W.P.δ)) * (W.ℓ j * K')
      + W.ℓ j * (g * W.prod.ω * W.prod.Y C K)
      = W.ℓ j * (g * (W.prod.α * W.prod.Y C K / K * K' + W.prod.ω * W.prod.Y C K))
        + (1 - W.P.δ) * (W.ℓ j * K') := by
    ring
  rw [e1, e2]
  linarith

/-- **One outcome (PROVED).** Households are in proportion, on any tree of shocks and closures.
Compute is never short, output lies under its tangent, and the split is held where
the levy takes the same part of capital's income as of labour's, or there is no
levy. Then two vote equilibria have the same claims, the same capital, the same
capacity and the same consumption at every node. -/
theorem one_outcome [W.Plain] [Nonempty S] (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hA : InProportion W.toVData) (hT : Tangent W.prod)
    (hτ : ∀ n, W.lam n * (W.tlo * (W.prod.α + W.prod.ω) - W.prod.α) = 0) (hfix : W.tlo = W.thi)
    (hlam : ∀ n, W.lam n ≤ W.prod.α + W.prod.ω) {z z' : Plan (IHist S)} {a a' : I → IHist S → ℝ}
    (h : Good W c z a) (h' : Good W c z' a') :
    a = a' ∧ (∀ n, z n 0 = z' n 0) ∧ (∀ n, z n 1 = z' n 1) ∧
      ∀ j n, cN (W.house c) (W.r c z) (W.y c z) j (a j) n
        = cN (W.house c) (W.r c z') (W.y c z') j (a' j) n := by
  obtain ⟨D, lam, kap, pr, rfl⟩ := VInf.Plain.out W
  set W : VInf S I κ J := { D with lam := lam, kap := kap, pr := pr }
  have hs : ∀ n, z n 2 = W.tlo := fun n =>
    le_antisymm ((h.votes.split_mem n).2.trans hfix.ge) (h.votes.split_mem n).1
  have hs' : ∀ n, z' n 2 = W.tlo := fun n =>
    le_antisymm ((h'.votes.split_mem n).2.trans hfix.ge) (h'.votes.split_mem n).1
  -- capacity only wears out, so it is the same
  have hbuild : ∀ {z : Plan (IHist S)} {a : I → IHist S → ℝ}, Good W c z a → ∀ n,
      z n 1 = (1 - W.dc) * cap (W.full c) z n := fun {z a} h n => by
    have hi := (plenty_flat b h.plenty h.K_pos h.C_pos h.floor h.rent_only n).2
    have := h.votes.build n
    unfold capOut at this
    split_ifs at this with hin
    · rw [this, hi, zero_div, add_zero]; rfl
    · exact absurd (inner_full n) hin
  have hcap : ∀ n, cap (W.full c) z' n = cap (W.full c) z n := fun n => by
    refine (itree S).induction (fun n => cap (W.full c) z' n = cap (W.full c) z n) (fun n hn => ?_)
      (fun n m hn ih => ?_) n
    · unfold cap
      have : (W.full c).tr.par n = none := hn
      rw [this]
    · have e : ∀ z : Plan (IHist S), cap (W.full c) z n = z m 1 := fun z => by
        unfold cap
        have : (W.full c).tr.par n = some m := hn
        rw [this]
      rw [e, e, hbuild h, hbuild h', ih]
  have m1 := buys_more b ho hA hT hτ hlam h h' hs hs' hcap
  have m2 := buys_more b ho hA hT hτ hlam h' h hs' hs fun n => (hcap n).symm
  -- each household is as well off in both, and half of each would be better
  have hcc : ∀ j n, cN (W.house c) (W.r c z) (W.y c z) j (a j) n
      = cN (W.house c) (W.r c z') (W.y c z') j (a' j) n := by
    intro j n
    by_contra hne
    set c1 := fun n => cN (W.house c) (W.r c z) (W.y c z) j (a j) n with hc1
    set c2 := fun n => cN (W.house c) (W.r c z') (W.y c z') j (a' j) n with hc2
    have p1 : ∀ n, 0 < c1 n := h.votes.pos j
    have p2 : ∀ n, 0 < c2 n := h'.votes.pos j
    have hσ1 := b.σ_gt_one j
    have hσ : 0 < W.σ j := by linarith
    have hne1 : W.σ j ≠ 1 := by linarith
    have hπ : ∀ n, 0 < (W.house c).π j n := fun n =>
      mul_pos (pow_pos (b.reg.β_pos j) _) (ho.pr_pos n)
    set V := fun (f : IHist S → ℝ) N => dsum N fun n => (W.house c).π j n * crraUtility (W.σ j) (f n)
      with hV
    have hVmono : ∀ {f g : IHist S → ℝ}, (∀ n, 0 < f n) → (∀ n, f n ≤ g n) → ∀ N, V f N ≤ V g N :=
      fun hf hfg N => dsum_mono' (fun n => mul_le_mul_of_nonneg_left
        (CompleteLoopTreeRange.crra_mono hσ hne1 (hf n) (hfg n)) (hπ n).le) N
    have hval : ∀ (z : Plan (IHist S)) q, (∀ n, 0 < cN (W.house c) (W.r c z) (W.y c z) j q n) → ∀ N,
        valN (W.at c z (W.y c z)) 0 j q N = V (cN (W.house c) (W.r c z) (W.y c z) j q) N :=
      fun z q hq N => dsum_congr fun n _ => by
        show (W.house c).π j n * crraE (W.σ j) (cN (W.house c) (W.r c z) (W.y c z) j q n) = _
        rw [crraE_eq (hq n)]
    set p : IHist S → ℝ := fun m => a j m + 1 / 2 * (a' j m - a j m) with hp
    have hpc : ∀ n, 1 / 2 * c1 n + 1 / 2 * c2 n ≤ cN (W.house c) (W.r c z) (W.y c z) j p n := fun n => by
      have e : cN (W.house c) (W.r c z) (W.y c z) j p n = 1 / 2 * c1 n
          + 1 / 2 * cN (W.house c) (W.r c z) (W.y c z) j (a' j) n := by
        rw [hp, cN_mix]; unfold dir; rw [hc1]; unfold cN; ring
      rw [e]; linarith [m1 j n]
    have hhalf : ∀ n, 0 < 1 / 2 * c1 n + 1 / 2 * c2 n := fun n => by linarith [p1 n, p2 n]
    have hsc := CompleteLoopTreeRange.crra_sconc hσ hne1
    have hle : ∀ m, 1 / 2 * crraUtility (W.σ j) (c1 m) + 1 / 2 * crraUtility (W.σ j) (c2 m)
        ≤ crraUtility (W.σ j) (1 / 2 * c1 m + 1 / 2 * c2 m) := fun m => by
      have := hsc.concaveOn.2 (p1 m) (p2 m) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simpa only [smul_eq_mul] using this
    have hlt : 1 / 2 * crraUtility (W.σ j) (c1 n) + 1 / 2 * crraUtility (W.σ j) (c2 n)
        < crraUtility (W.σ j) (1 / 2 * c1 n + 1 / 2 * c2 n) := by
      have := hsc.2 (p1 n) (p2 n) hne (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      simpa only [smul_eq_mul] using this
    set η := (W.house c).π j n * (crraUtility (W.σ j) (1 / 2 * c1 n + 1 / 2 * c2 n)
      - (1 / 2 * crraUtility (W.σ j) (c1 n) + 1 / 2 * crraUtility (W.σ j) (c2 n))) with hη
    have hη0 : 0 < η := mul_pos (hπ n) (by linarith)
    have hpp : ∀ n, 0 < cN (W.house c) (W.r c z) (W.y c z) j p n := fun n => (hhalf n).trans_le (hpc n)
    have hq2 : ∀ n, 0 < cN (W.house c) (W.r c z') (W.y c z') j (a j) n := fun n =>
      (p1 n).trans_le (m2 j n)
    obtain ⟨N, h1, h2, h3⟩ := ((h.votes.best j p (limits_mix (h.votes.limits j) (h'.votes.limits j)
      (by norm_num) (by norm_num)) hpp (η / 3) (by linarith)).and
      ((h'.votes.best j (a j) (h.votes.limits j) hq2 (η / 3) (by linarith)).and
        (eventually_gt_atTop n.1))).exists
    rw [hval z p hpp, hval z (a j) (h.votes.pos j)] at h1
    rw [hval z' (a j) hq2, hval z' (a' j) (h'.votes.pos j)] at h2
    have h4 : V c1 N ≤ V (cN (W.house c) (W.r c z') (W.y c z') j (a j)) N := hVmono p1 (m2 j) N
    have h5 : V (fun n => 1 / 2 * c1 n + 1 / 2 * c2 n) N
        ≤ V (cN (W.house c) (W.r c z) (W.y c z) j p) N := hVmono hhalf hpc N
    have h6 : η ≤ V (fun n => 1 / 2 * c1 n + 1 / 2 * c2 n) N - (1 / 2 * V c1 N + 1 / 2 * V c2 N) := by
      have hnn : ∀ m, 0 ≤ (W.house c).π j m * crraUtility (W.σ j) (1 / 2 * c1 m + 1 / 2 * c2 m)
        - (1 / 2 * ((W.house c).π j m * crraUtility (W.σ j) (c1 m))
          + 1 / 2 * ((W.house c).π j m * crraUtility (W.σ j) (c2 m))) := fun m => by
        have := mul_le_mul_of_nonneg_left (hle m) (hπ m).le
        linarith
      have e : V (fun n => 1 / 2 * c1 n + 1 / 2 * c2 n) N - (1 / 2 * V c1 N + 1 / 2 * V c2 N)
          = dsum N fun m => (W.house c).π j m * crraUtility (W.σ j) (1 / 2 * c1 m + 1 / 2 * c2 m)
            - (1 / 2 * ((W.house c).π j m * crraUtility (W.σ j) (c1 m))
              + 1 / 2 * ((W.house c).π j m * crraUtility (W.σ j) (c2 m))) := by
        rw [hV]; unfold dsum
        simp only [sum_sub_distrib, sum_add_distrib, mul_sum]
      rw [e]
      unfold dsum
      refine le_trans ?_ (single_le_sum (fun t _ => sum_nonneg fun h _ => hnn ⟨t, h⟩)
        (mem_range.2 h3))
      refine le_trans (le_of_eq ?_) (single_le_sum (fun h _ => hnn ⟨n.1, h⟩) (mem_univ n.2))
      rw [hη]; ring
    have h1' : V (cN (W.house c) (W.r c z) (W.y c z) j p) N ≤ V c1 N + η / 3 := h1
    have h2' : V (cN (W.house c) (W.r c z') (W.y c z') j (a j)) N ≤ V c2 N + η / 3 := h2
    linarith
  -- from the start on, the same consumption leaves the same claims
  have hall : ∀ n, (∀ j, a j n = a' j n) ∧ kN (W.full c) plain z n = kN (W.full c) plain z' n := by
    have step : ∀ n, kN (W.full c) plain z n = kN (W.full c) plain z' n → ∀ j, a j n = a' j n := by
      intro n hKn j
      obtain ⟨r1, i1⟩ := plenty_flat b h.plenty h.K_pos h.C_pos h.floor h.rent_only n
      obtain ⟨r2, i2⟩ := plenty_flat b h'.plenty h'.K_pos h'.C_pos h'.floor h'.rent_only n
      have hr : W.r c z n = W.r c z' n := by
        show capI (W.full c) plain z n / _ = capI (W.full c) plain z' n / _
        unfold capI yN
        rw [r1, i1, r2, i2, hs, hs', hcap, hKn]
      have hy : W.y c z j n = W.y c z' j n := by
        show W.ℓ j * wgN (W.full c) plain z n = W.ℓ j * wgN (W.full c) plain z' n
        unfold wgN yN
        rw [hs, hs', hcap, hKn]
      have h1 := hcc j n
      unfold cN at h1
      rw [alike_share b ho hA h.votes n j, alike_share b ho hA h'.votes n j, hr, hy, hKn] at h1
      linarith
    refine fun n => (itree S).induction (fun n => (∀ j, a j n = a' j n)
      ∧ kN (W.full c) plain z n = kN (W.full c) plain z' n) (fun n hn => ?_) (fun n m hn ih => ?_) n
    · have e : kN (W.full c) plain z n = kN (W.full c) plain z' n := by
        unfold kN
        have : (W.full c).tr.par n = none := hn
        rw [this]
      exact ⟨step n e, e⟩
    · have e : kN (W.full c) plain z n = kN (W.full c) plain z' n := by
        unfold kN
        have : (W.full c).tr.par n = some m := hn
        rw [this]
        show z m 0 = z' m 0
        rw [h.votes.clear, h'.votes.clear]
        exact sum_congr rfl fun j _ => ih.1 j
      exact ⟨step n e, e⟩
  refine ⟨funext fun j => funext fun n => (hall n).1 j, fun n => ?_, fun n => ?_, hcc⟩
  · rw [h.votes.clear, h'.votes.clear]; exact sum_congr rfl fun j _ => (hall n).1 j
  · rw [hbuild h, hbuild h', hcap]

/-- **Compute that is never short, and capital nobody can pass (PROVED).** Let
capacity not wear out, let nothing be made without capital, and let the first
capacity cover the demand at a level `Kb` of capital that nobody can pass. Then
every vote equilibrium has positive capital and capacity, never less compute
than is asked for, and capital at most `Kb` at every node. The economy need only
be plain but for its ballot: the one place constancy by node is used is that a
household's income is its one amount of labour times the wage
(`VInf.PlainButBallot.y`); the ballot's limits and the voting rule may differ by
node and are never used. -/
theorem good_and_le_of_vote [Nonempty S] {W : VInf S I κ J} [W.PlainButBallot] {c lbar Kb : ℝ} {k : ℕ}
    (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (hu : W.topUp = 0) (hdc : W.dc = 0)
    (hY0 : ∀ C, W.prod.Y C 0 = 0) (hKb : W.P.K0 ≤ Kb) (htop : W.prod.top Kb ≤ W.P.δ * Kb)
    (hD : W.prod.D Kb ≤ capTot W.P) (hc : c ≤ capTot W.P) {z : Plan (IHist S)}
    {a : I → IHist S → ℝ} (h : W.VoteEq c z a) :
    Good W c z a ∧ ∀ n, kN (W.full c) plain z n ≤ Kb := by
  set V := W.full c with hV
  have hown := fun n => owned_sum (V := V) (z := z) (a := a) b.x0_sum h.clear n
  have hdV : V.dc = 0 := hdc
  have hclV : ∀ n, V.cl n = c := fun _ => rfl
  have hC0 : 0 < capTot W.P := capTot_pos b.reg
  -- the floor asks for nothing when capacity is at least the first one
  have hbase : ∀ n, capTot W.P ≤ cap V z n → baseN V z n = 0 := fun n hn => by
    unfold baseN
    rw [hdV, hclV, max_eq_left (by linarith), mul_zero]
  have htopN : ∀ n, 0 < kN V plain z n → 0 < cap V z n → 0 ≤ topN V plain z n := fun n h1 h2 =>
    le_min (by rw [topUpN_zero _ _ _ hu, add_zero]; exact b.mreg.rn_nonneg h2 h1) (mul_nonneg b.bc_pos.le (le_max_left _ _))
  have hinv : ∀ n, 0 < kN V plain z n → capTot W.P ≤ cap V z n → 0 ≤ iN V plain z n := fun n h1 h2 => by
    have e : iN V plain z n = baseN V z n + z n 3 * (topN V plain z n - baseN V z n) :=
      ite_eq_left (inner_full n)
    rw [e, hbase n h2, zero_add, sub_zero]
    exact mul_nonneg (h.share_mem n).1 (htopN n h1 (hC0.trans_le h2))
  -- the claims carried out of a node are positive
  have hz : ∀ m, 0 < z m 0 := fun m => by
    have h0 : 0 ≤ z m 0 := by rw [h.clear]; exact sum_nonneg fun j _ => (h.limits j m).1
    rcases h0.lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      let s := Classical.arbitrary S
      have hp : (itree S).par (ich m s) = some m := ipar_ich m s
      have hI : Nonempty I := by
        by_contra hI
        rw [not_nonempty_iff] at hI
        have := b.ℓ_sum
        rw [univ_eq_empty, sum_empty] at this
        exact zero_ne_one this
      let j := Classical.arbitrary I
      have h2 : a j m = 0 := by
        have h3 : ∑ j, a j m = 0 := by rw [← h.clear, ← h1]
        exact (sum_eq_zero_iff_of_nonneg fun j _ => (h.limits j m).1).1 h3 j (mem_univ j)
      have h4 : ain (W.house c) j (a j) (ich m s) = 0 := by
        unfold ain
        have h5 : (W.house c).tr.par (ich m s) = some m := hp
        rw [h5]; exact h2
      have h6 : W.y c z j (ich m s) = 0 := by
        have h7 : kN V plain z (ich m s) = 0 := by
          unfold kN
          have h5 : V.tr.par (ich m s) = some m := hp
          rw [h5]; exact h1.symm
        rw [VInf.PlainButBallot.y]
        show W.ℓ j * ((W.prod.ω - _) * W.prod.Y _ (kN V plain z (ich m s))) = 0
        rw [h7, hY0, mul_zero, mul_zero]
      have h8 := h.pos j (ich m s)
      have h9 := (h.limits j (ich m s)).1
      unfold cN at h8
      rw [h4, h6] at h8
      linarith
  have hall : ∀ n, 0 < kN V plain z n ∧ kN V plain z n ≤ Kb ∧ capTot W.P ≤ cap V z n := by
    refine fun n => (itree S).induction
      (fun n => 0 < kN V plain z n ∧ kN V plain z n ≤ Kb ∧ capTot W.P ≤ cap V z n)
      (fun n hn => ?_) (fun n m hn ih => ?_) n
    · have hn' : V.tr.par n = none := hn
      unfold kN cap
      rw [hn']
      exact ⟨b.reg.K0_pos, hKb, le_rfl⟩
    · have hn' : V.tr.par n = some m := hn
      obtain ⟨i1, i2, i3⟩ := ih
      have hCm : 0 < cap V z m := hC0.trans_le i3
      have e : kN V plain z n = z m 0 := by unfold kN; rw [hn']; rfl
      have hi := hinv m i1 i3
      refine ⟨by rw [e]; exact hz m, ?_, ?_⟩
      · rw [e]
        have g1 := goods_gap (V := V) b (hown m) i1 hCm
        rw [h.clear m, sub_self, add_zero, ← h.clear m] at g1
        have hYm : yN V plain z m ≤ W.prod.top Kb :=
          (b.mreg.Y_le_top hCm i1).trans (b.mreg.top_mono i1 i2)
        have hY1 : 0 < yN V plain z m := b.mreg.Y_pos hCm i1
        have g2 : 0 ≤ ∑ j, eats V z a j m := sum_nonneg fun j _ =>
          add_nonneg (h.pos j m).le (b.work_nonneg j _ _ hCm i1)
        have g3 : 0 ≤ V.lam m * yN V plain z m := mul_nonneg (ho.lam_nonneg m) hY1.le
        have g4 : 0 ≤ V.prod.uc * min (V.prod.D (kN V plain z m)) (cap V z m) :=
          mul_nonneg b.mreg.uc_pos.le (le_min (b.mreg.D_pos i1).le hCm.le)
        have hd : V.P.δ = W.P.δ := rfl
        rw [hd] at g1
        have g6 := mul_le_mul_of_nonneg_left i2 (by linarith [b.δ_lt_one] : 0 ≤ 1 - W.P.δ)
        linarith
      · have e1 : cap V z n = z m 1 := by unfold cap; rw [hn']
        have e2 : z m 1 = (1 - V.dc) * cap V z m + iN V plain z m / V.bc :=
          (h.build m).trans (ite_eq_left (inner_full m))
        have g5 : 0 ≤ iN V plain z m / V.bc := div_nonneg hi b.bc_pos.le
        rw [e1, e2, hdV]; linarith
  refine ⟨⟨h, fun n => (hall n).1, fun n => hC0.trans_le (hall n).2.2, fun n => ?_, fun n =>
    (b.mreg.D_mono (hall n).1 (hall n).2.1).trans (hD.trans (hall n).2.2), hu⟩, fun n => (hall n).2.1⟩
  rw [hbase n (hall n).2.2]
  exact htopN n (hall n).1 (hC0.trans_le (hall n).2.2)

/-- **Compute that is never short (PROVED)**, in an economy plain but for its
ballot: `good_and_le_of_vote` without the bound on capital. -/
theorem good_of_vote [Nonempty S] {W : VInf S I κ J} [W.PlainButBallot] {c lbar Kb : ℝ} {k : ℕ}
    (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (hu : W.topUp = 0) (hdc : W.dc = 0)
    (hY0 : ∀ C, W.prod.Y C 0 = 0) (hKb : W.P.K0 ≤ Kb) (htop : W.prod.top Kb ≤ W.P.δ * Kb)
    (hD : W.prod.D Kb ≤ capTot W.P) (hc : c ≤ capTot W.P) {z : Plan (IHist S)}
    {a : I → IHist S → ℝ} (h : W.VoteEq c z a) : Good W c z a :=
  (good_and_le_of_vote b ho hu hdc hY0 hKb htop hD hc h).1

/-- **Capital nobody can pass (PROVED)**, in an economy plain but for its
ballot: in every vote equilibrium capital at every node is at most the level
`Kb` whose demand the first capacity covers. This is the bound inside the proof
of `good_of_vote`, exported; no new field of `Good` is added. -/
theorem kN_le_of_vote [Nonempty S] {W : VInf S I κ J} [W.PlainButBallot] {c lbar Kb : ℝ} {k : ℕ}
    (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (hu : W.topUp = 0) (hdc : W.dc = 0)
    (hY0 : ∀ C, W.prod.Y C 0 = 0) (hKb : W.P.K0 ≤ Kb) (htop : W.prod.top Kb ≤ W.P.δ * Kb)
    (hD : W.prod.D Kb ≤ capTot W.P) (hc : c ≤ capTot W.P) {z : Plan (IHist S)}
    {a : I → IHist S → ℝ} (h : W.VoteEq c z a) (n : IHist S) :
    kN (W.full c) plain z n ≤ Kb :=
  (good_and_le_of_vote b ho hu hdc hY0 hKb htop hD hc h).2 n

/-- The links at every node of a good outcome. -/
theorem links_of_good {W : VInf S I κ J} {c lbar : ℝ} {k : ℕ} (b : VoteBase W.toVData lbar)
    (ho : InfOK W lbar k) {z : Plan (IHist S)} {a : I → IHist S → ℝ} (h : Good W c z a)
    (n : IHist S) : NodeLinks (W.full c) z a n :=
  node_links (V := W.full c) b ho.lam_nonneg ho.lam_le
    ⟨h.votes.limits, h.votes.pos, h.votes.clear, h.votes.build, h.votes.split_mem, h.votes.share_mem⟩
    h.K_pos h.C_pos (fun n _ => h.floor n) n

omit [Fintype S] in
/-- The numbers of an economy use the floor on capacity only through the first call on
the rent. -/
theorem sp_free {W : VInf S I κ J} {c c' : ℝ} {z : Plan (IHist S)}
    (hb : ∀ n, baseN (W.full c) z n = baseN (W.full c') z n) (n : IHist S) (θ : ℝ) :
    spN (W.full c) plain z n θ = spN (W.full c') plain z n θ := by
  unfold spN
  rw [hb n]; rfl

/-- **A floor that asks for nothing does not matter (PROVED).** If two floors on capacity
make the same first call on the rent at every node, a vote equilibrium at one is a
vote equilibrium at the other. -/
theorem floor_free [Nonempty S] {W : VInf S I κ J} {c c' : ℝ} {z : Plan (IHist S)}
    {a : I → IHist S → ℝ} (hb : ∀ n, baseN (W.full c) z n = baseN (W.full c') z n)
    (h : W.VoteEq c z a) : W.VoteEq c' z a := by
  have hi : iN (W.full c) plain z = iN (W.full c') plain z := funext fun n => sp_free hb n _
  have hcI : capI (W.full c) plain z = capI (W.full c') plain z := funext fun n => by
    unfold capI; rw [hi]; rfl
  have hr : W.r c z = W.r c' z := funext fun n => by
    show capI (W.full c) plain z n / _ = capI (W.full c') plain z n / _
    rw [hcI]; rfl
  have hy : W.y c z = W.y c' z := rfl
  have hs : ∀ n τ, ySplit (W.full c) plain z a n τ = ySplit (W.full c') plain z a n τ := fun _ _ => rfl
  have ht : ∀ n θ, capTh (W.full c) plain z n θ = capTh (W.full c') plain z n θ := fun n θ => by
    unfold capTh; rw [sp_free hb]; rfl
  have hv : ∀ n θ, yInv (W.full c) plain z a n θ = yInv (W.full c') plain z a n θ := fun n θ => by
    funext j k
    unfold yInv
    rw [hi, sp_free hb, ht, ht]; rfl
  have hat : ∀ y', W.at c z y' = W.at c' z y' := fun y' => by
    unfold VInf.at; rw [hr]; rfl
  have hm : ∀ n y', W.Moves c' z a n y' → W.Moves c z a n y' := by
    rintro n y' ⟨G, h1, h2⟩
    refine ⟨G, h1, fun i hi => ?_⟩
    obtain ⟨p, h3, h4, h5, h6⟩ := h2 i hi
    refine ⟨p, h3, h4, ?_, ?_⟩
    · rw [hr]; exact h5
    · rw [hat, hat, hy]; exact h6
  refine ⟨⟨h.limits, ?_, ?_, h.clear, fun n => ?_, h.split_mem, h.share_mem⟩, fun n τ hτ hM => ?_,
    fun n θ hθ hM => ?_⟩
  · have := h.pos
    rw [hr, hy] at this; exact this
  · have := h.best
    simp only [hr, hy, hat] at this
    exact this
  · rw [h.build n]
    unfold capOut
    rw [ite_eq_left (inner_full n), ite_eq_left (inner_full n), hi]; rfl
  · exact h.split_unbeaten n τ hτ (hm n _ (by rw [hs]; exact hM))
  · exact h.invest_unbeaten n θ hθ (hm n _ (by rw [hv]; exact hM))

/-- The floor on capacity that comes with a band is below the first capacity, when that
covers the demand at a level of capital that nobody can pass. -/
theorem floor_low {W : VInf S I κ J} {c lbar Kb m0 M ch : ℝ} {k : ℕ} (b : VoteBase W.toVData lbar)
    (ho : InfOK W lbar k) (hKb : W.P.K0 ≤ Kb) (htop : W.prod.top Kb ≤ W.P.δ * Kb)
    (hD : W.prod.D Kb ≤ capTot W.P) {z : Plan (IHist S)} {a : I → IHist S → ℝ} (h1 : 0 < m0)
    (h3 : ∀ n, m0 ≤ z n 0) (hl : ∀ n, NodeLinks (W.full c) z a n)
    (hfull : VHypT (W.full c) lbar M ch fun _ => m0) : c ≤ capTot W.P := by
  let n : IHist S := ⟨0, Fin.elim0⟩
  have g1 := (hl n).goods
  have hK : kN (W.full c) plain z n = W.P.K0 := rfl
  have hK0 := (hl n).owned.1
  have hY1 : yN (W.full c) plain z n ≤ W.prod.top Kb :=
    (b.mreg.Y_le_top (hl n).room hK0).trans (b.mreg.top_mono hK0 (hK.le.trans hKb))
  have g2 : 0 ≤ ∑ j, eats (W.full c) z a j n := sum_nonneg fun j _ =>
    add_nonneg ((hl n).saving j).2.le (b.work_nonneg j _ _ (hl n).room hK0)
  have g3 : 0 ≤ (W.full c).lam n * yN (W.full c) plain z n :=
    mul_nonneg (ho.lam_nonneg n) (b.mreg.Y_pos (hl n).room hK0).le
  have g4 : 0 ≤ (W.full c).prod.uc * min ((W.full c).prod.D (kN (W.full c) plain z n))
      (cap (W.full c) z n) :=
    mul_nonneg b.mreg.uc_pos.le (le_min (b.mreg.D_pos hK0).le (hl n).room.le)
  have g5 := (hl n).capacity.1
  have hd : (W.full c).P.δ = W.P.δ := rfl
  rw [hd, hK] at g1
  rw [hK] at g4
  have g6 := mul_le_mul_of_nonneg_left hKb (by linarith [b.δ_lt_one] : 0 ≤ 1 - W.P.δ)
  have g7 := h3 n
  exact (hfull.cl_demand n).trans ((b.mreg.D_mono h1 (by linarith)).trans hD)

/-- With plenty of compute that does not wear out, capacity stays what it was. -/
theorem capacity_stays [Nonempty S] {W : VInf S I κ J} {c lbar : ℝ} (b : VoteBase W.toVData lbar)
    (hdc : W.dc = 0) {z : Plan (IHist S)} {a : I → IHist S → ℝ} (h : Good W c z a) (n : IHist S) :
    cap (W.full c) z n = capTot W.P := by
  refine (itree S).induction (fun n => cap (W.full c) z n = capTot W.P) (fun n hn => ?_)
    (fun n m hn ih => ?_) n
  · have hn' : (W.full c).tr.par n = none := hn
    unfold cap; rw [hn']; rfl
  · have hn' : (W.full c).tr.par n = some m := hn
    have e : cap (W.full c) z n = z m 1 := by unfold cap; rw [hn']
    have e2 : z m 1 = (1 - W.dc) * cap (W.full c) z m + iN (W.full c) plain z m / W.bc :=
      (h.votes.build m).trans (ite_eq_left (inner_full m))
    rw [e, e2, (plenty_flat b h.plenty h.K_pos h.C_pos h.floor h.rent_only m).2, hdc, ih]; ring

/-- **Every split on the ballot, at one floor on capacity (PROVED).** Households are in proportion,
capacity does not wear out, and the first capacity covers the demand at a level of
capital that nobody can pass. Take any floor on capacity up to the first capacity.
For every split `τ` on the ballot there is a vote equilibrium at that floor with the
split `τ` at every node. So the outcomes differ through the split and nothing else
that is given. -/
theorem every_split_one_floor [DecidableEq S] [Nonempty S] [Nonempty I] {W : VInf S I κ J} [W.Plain]
    {lbar Kb c : ℝ} {k : ℕ} (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hj : ∀ j, 0 < W.ℓ j ∨ W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1) (hA : InProportion W.toVData)
    (hu : W.topUp = 0) (hdc : W.dc = 0) (hY0 : ∀ C, W.prod.Y C 0 = 0) (hKb : W.P.K0 ≤ Kb)
    (htop : W.prod.top Kb ≤ W.P.δ * Kb) (hD : W.prod.D Kb ≤ capTot W.P) (hc : c ≤ capTot W.P)
    {τ : ℝ} (hτ : τ ∈ Set.Icc W.tlo W.thi) :
    ∃ (z : Plan (IHist S)) (a : I → IHist S → ℝ), Good W c z a ∧ ∀ n, z n 2 = τ := by
  obtain ⟨D, lam, kap, pr, rfl⟩ := VInf.Plain.out W
  set W : VInf S I κ J := { D with lam := lam, kap := kap, pr := pr }
  obtain ⟨m0, c1, z, a, h1, h2, hv, hs, h3, h4, hl, M, ch, hfull⟩ := several_outcomes b ho hj hA hτ
  have hc1 : c1 ≤ capTot W.P := (floor_low (W := hold1 W τ) (hold1_base b hτ)
    ⟨ho.lam_nonneg, ho.lam_le, ho.open_or, ho.rows, ho.pr_pos, ho.pr_root, ho.pr_sum⟩ hKb htop hD h1 h3
    (fun n => ⟨(hl n).owned, (hl n).room, (hl n).dues, (hl n).covers, (hl n).compute, (hl n).income,
      (hl n).saving, (hl n).carried, (hl n).capacity, (hl n).pays, (hl n).goods⟩) hfull)
  have hg := good_of_vote b ho hu hdc hY0 hKb htop hD hc1 hv
  have hcap : ∀ n, cap (W.full c1) z n = capTot W.P := fun n => capacity_stays b hdc hg n
  have hz : ∀ c', c' ≤ capTot W.P → ∀ n, baseN (W.full c') z n = 0 := fun c' h n => by
    have e : cap (W.full c') z n = capTot W.P := hcap n
    unfold baseN
    rw [e, show (W.full c').dc = 0 from hdc, show (W.full c').cl n = c' from rfl,
      max_eq_left (by linarith), mul_zero]
  exact ⟨z, a, good_of_vote b ho hu hdc hY0 hKb htop hD hc
    (floor_free (fun n => by rw [hz c1 hc1, hz c hc]) hv), hs⟩

end One

/-! ## Witnesses -/

section Tech

variable {P : CanonicalPrimitives I κ J}

omit [DecidableEq I] in
/-- Output under the tangent for the core's technology: `K ^ θ` is concave. -/
theorem tangent_fixedL (hP : Regular P) (hag : P.α + P.γ < 1) : Tangent (fixedL P) := by
  intro C K K' hK hK' hD hD'
  have slack : ∀ {K}, 0 < K → (fixedL P).D K ≤ C → (fixedL P).Y C K
      = CompleteLoopJoins.Atil P * K ^ CompleteLoopJoins.theta P := fun {K} hK hD => by
    rw [← CompleteLoopJoins.outY_power hP hK]
    show min (outY P K) (bse P K * C ^ P.γ) = _
    refine min_eq_left ?_
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (computeAt_pos hP hK).le hD hP.γ_pos.le) ?_
    exact (FirmOptimalComputeDemand.base_pos _ _ _ _ _ hP.A_pos hK hP.Lbar_pos).le
  rw [slack hK hD, slack hK' hD']
  have h1 : 0 < 1 - P.γ := by linarith [hP.γ_lt_one]
  set θ := CompleteLoopJoins.theta P with hθ
  have hθe : P.α = θ * (1 - P.γ) := by
    rw [hθ]; unfold CompleteLoopJoins.theta; field_simp
  have hθ0 : 0 < θ := by rw [hθ]; exact div_pos hP.α_pos h1
  have hθ1 : θ < 1 := by
    rw [hθ]; unfold CompleteLoopJoins.theta; rw [div_lt_one h1]; linarith
  have hA := CompleteLoopJoins.Atil_pos hP
  have hKt := Real.rpow_pos_of_pos hK θ
  -- the weighted mean of `K' / K` and one
  have h2 : (K' / K) ^ θ ≤ θ * (K' / K) + (1 - θ) := by
    have := Real.geom_mean_le_arith_mean2_weighted hθ0.le (by linarith : 0 ≤ 1 - θ)
      (div_pos hK' hK).le zero_le_one (by ring)
    rwa [Real.one_rpow, mul_one, mul_one] at this
  rw [Real.div_rpow hK'.le hK.le, div_le_iff₀ hKt] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_pos hA h1).le
  show (P.α + (1 - P.α - P.γ)) * _ ≤ P.α * _ / K * K' + (1 - P.α - P.γ) * _
  have e1 : P.α * (CompleteLoopJoins.Atil P * K ^ θ) / K * K' + (1 - P.α - P.γ)
      * (CompleteLoopJoins.Atil P * K ^ θ)
      = CompleteLoopJoins.Atil P * (1 - P.γ) * ((θ * (K' / K) + (1 - θ)) * K ^ θ) := by
    rw [hθe]; field_simp; ring
  rw [e1]
  have e2 : (P.α + (1 - P.α - P.γ)) * (CompleteLoopJoins.Atil P * K' ^ θ)
      = CompleteLoopJoins.Atil P * (1 - P.γ) * K' ^ θ := by ring
  rw [e2]; exact h3

end Tech

section Example

open CompleteLoopTreeRangeWitness CompleteLoopCapitalRange InstitutionalAccessControl
  CompleteLoopRepairRisk CompleteLoopRepairLedger CompleteLoopRepairInfinite CompleteLoopVoteTreeJoin
  CompleteLoopVoteTight CompleteLoopRepairTree

/-- The yearly technology with two households that are alike, and compute `q`. -/
noncomputable def twinP (q : ℝ) : CanonicalPrimitives (Fin 2) (Fin 1) (Fin 1) :=
  { scarceP with β := fun _ => 24 / 25, x0 := fun _ => 1 / 2, cap := fun _ => q }

theorem twinP_regular {q : ℝ} (hq : 0 < q) : Regular (twinP q) :=
  { scarceP_regular with
    β_pos := fun _ => by norm_num [twinP]
    x0_pos := fun _ => by norm_num [twinP]
    x0_sum := by simp [twinP]
    cap_nonneg := fun _ => hq.le
    cap_pos := by simpa [twinP] using hq }

/-- Two households that are alike, with half of all claims and of all labour each. The
split of the levy may be anything from `lo` to `hi`, and compute wears out at the
rate `d`. -/
noncomputable def twinD (q lo hi d : ℝ) : VData (Fin 2) (Fin 1) (Fin 1) where
  P := twinP q
  x0 := fun _ => 1 / 2
  σ := fun _ => 2
  ℓ := fun _ => 1 / 2
  prod := fixedL (twinP q)
  work := fun _ _ _ => 0
  dc := d
  bc := 100
  tlo := lo
  thi := hi
  rule := VotingRulesOnMenu.majorityRule

theorem twin_alike (q lo hi d : ℝ) : Alike (twinD q lo hi d) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem twinD_base {q lo hi d : ℝ} (hq : 0 < q) (h0 : 0 ≤ lo) (h1 : lo ≤ hi) (h2 : hi ≤ 1) (hd : 0 ≤ d)
    (hd1 : d < 1) : VoteBase (twinD q lo hi d) (1 / 50) where
  reg := twinP_regular hq
  mreg := fixedL_reg (twinP_regular hq) (by norm_num [twinP, scarceP, ordP])
  top := fixedL_top (twinP_regular hq) (by norm_num [twinP, scarceP, ordP])
  β_lt_one := fun _ => by norm_num [twinD, twinP]
  σ_gt_one := fun _ => by norm_num [twinD]
  ℓ_nonneg := fun _ => by norm_num [twinD]
  ℓ_sum := by simp [twinD]
  δ_pos := by norm_num [twinD, twinP, scarceP, ordP]
  δ_lt_one := by norm_num [twinD, twinP, scarceP, ordP]
  lbar_nonneg := by norm_num
  tlo_nonneg := h0
  tlo_le := h1
  thi_le_one := h2
  cap_ok := by
    show hi * (1 / 50) < (twinP q).α
    have : (twinP q).α = 33 / 100 := by norm_num [twinP, scarceP, ordP]
    rw [this]; linarith
  wage_ok := by
    show (1 - lo) * (1 / 50) < 1 - (twinP q).α - (twinP q).γ
    have e1 : (twinP q).α = 33 / 100 := by norm_num [twinP, scarceP, ordP]
    have e2 : (twinP q).γ = 1 / 20 := by norm_num [twinP, scarceP, ordP]
    rw [e1, e2]; linarith
  x0_nonneg := fun _ => by norm_num [twinD]
  x0_sum := by simp [twinD]
  able := fun _ => Or.inl (by norm_num [twinD])
  work_nonneg := fun _ _ _ _ _ => le_rfl
  work_sum := fun C K _ _ => by
    show ∑ _j : Fin 2, (0 : ℝ)
      = (1 - (twinP q).α - (twinP q).γ - (1 - (twinP q).α - (twinP q).γ)) * _
    simp
  dc_nonneg := hd
  dc_lt_one := hd1
  bc_pos := by norm_num [twinD]
  quota := le_rfl
  weights_cont := fun j => continuous_apply j

/-- A level of capital that nobody can pass in the yearly technology. -/
theorem twin_level : ∃ Kb, outY (twinP 1) Kb ≤ (twinP 1).δ * Kb ∧ (twinP 1).K0 ≤ Kb ∧ 0 < Kb := by
  have hreg1 := twinP_regular (q := 1) one_pos
  have hδ : 0 < (twinP 1).δ := by norm_num [twinP, scarceP, ordP]
  obtain ⟨Kb, hKb, hKb0⟩ : ∃ Kb, outY (twinP 1) Kb / Kb ≤ (twinP 1).δ ∧ (twinP 1).K0 ≤ Kb :=
    (((fixedL_top hreg1 (by norm_num [twinP, scarceP, ordP])).inf.eventually (ge_mem_nhds hδ)).and
      (eventually_ge_atTop _)).exists
  have hKbp : 0 < Kb := hreg1.K0_pos.trans_le hKb0
  exact ⟨Kb, (div_le_iff₀ hKbp).1 hKb, hKb0, hKbp⟩

/-- The two households on a line of dates with a levy of 1%, any split on the ballot, and
compute `q` that does not wear out. -/
noncomputable def twinLine (q : ℝ) : VInf Unit (Fin 2) (Fin 1) (Fin 1) :=
  { twinD q 0 1 0 with lam := fun _ => 1 / 100, kap := fun _ => 1, pr := fun _ => 1 }

instance (q : ℝ) : (twinLine q).Plain := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Witness: as many outcomes as numbers between zero and one (PROVED).** One yearly
economy with two households that are alike, and one floor `q` on capacity. Every
split from zero to one is the split at every date of some vote equilibrium. Two of
them with different splits have the same capacity and different claims. -/
theorem many_witness : ∃ q : ℝ, 0 < q ∧
    (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∃ z a, (twinLine q).VoteEq q z a ∧ ∀ n, z n 2 = τ) ∧
    ∀ (τ τ' : ℝ) (z z' : Plan (IHist Unit)) (a a' : Fin 2 → IHist Unit → ℝ), τ ≠ τ' →
      (twinLine q).VoteEq q z a → (twinLine q).VoteEq q z' a' → (∀ n, z n 2 = τ) →
      (∀ n, z' n 2 = τ') → (∀ n, z' n 1 = z n 1) ∧ a ≠ a' := by
  obtain ⟨Kb, hKb, hKb0, hKbp⟩ := twin_level
  set q := computeAt (twinP 1) Kb with hq
  have hq0 : 0 < q := computeAt_pos (twinP_regular one_pos) hKbp
  have b : VoteBase (twinLine q).toVData (1 / 50) := twinD_base hq0 le_rfl zero_le_one le_rfl le_rfl one_pos
  have ho : InfOK (twinLine q) (1 / 50) 0 :=
    { lam_nonneg := fun _ => by show (0 : ℝ) ≤ 1 / 100; norm_num
      lam_le := fun _ => by show (1 / 100 : ℝ) ≤ 1 / 50; norm_num
      open_or := fun _ => Or.inr rfl
      rows := fun n => by rw [row_eq]; simp [twinLine]
      pr_pos := fun _ => one_pos
      pr_root := fun _ => rfl
      pr_sum := fun _ => by simp [twinLine] }
  have hj : ∀ j, 0 < (twinLine q).ℓ j
      ∨ (twinLine q).P.β j * (1 - (twinLine q).P.δ) ^ (1 - (twinLine q).σ j) < 1 :=
    fun _ => Or.inl (by show (0 : ℝ) < 1 / 2; norm_num)
  have hA : InProportion (twinLine q).toVData := (twin_alike _ _ _ _).inProportion b
  have hcq : capTot (twinLine q).P = q := by show ∑ _j : Fin 1, q = q; simp
  have hY0 : ∀ C, (twinLine q).prod.Y C 0 = 0 := fun C => nothing_without_capital (twinP_regular hq0) C
  have hD : (twinLine q).prod.D Kb ≤ capTot (twinLine q).P := by rw [hcq]; exact le_rfl
  have hg : ∀ {z a}, (twinLine q).VoteEq q z a → Good (twinLine q) q z a := fun h =>
    good_of_vote b ho rfl rfl hY0 hKb0 hKb hD hcq.ge h
  refine ⟨q, hq0, fun τ hτ => ?_, fun τ τ' z z' a a' hne h h' hs hs' => ?_⟩
  · obtain ⟨z, a, h1, h2⟩ := every_split_one_floor b ho hj hA rfl rfl hY0 hKb0 hKb hD hcq.ge hτ
    exact ⟨z, a, h1.votes, h2⟩
  · have e : ∀ {z a}, (twinLine q).VoteEq q z a → ∀ n, z n 1 = q := fun {z a} h n => by
      have h1 : cap ((twinLine q).full q) z (ich n ()) = capTot (twinLine q).P := capacity_stays b rfl (hg h) (ich n ())
      have h2 : ((twinLine q).full q).tr.par (ich n ()) = some n := ipar_ich n ()
      unfold cap at h1
      rw [h2] at h1
      exact h1.trans hcq
    have hcap : ∀ n, z' n 1 = z n 1 := fun n => by rw [e h, e h']
    refine ⟨hcap, ?_⟩
    rintro rfl
    have := outcomes_differ b ho hA (fun _ => rfl) h h' (links_of_good b ho (hg h))
      (links_of_good b ho (hg h')) (fun n => ?_) hcap 0 (by show (0 : ℝ) < 1 / 100; norm_num)
    · rw [hs, hs'] at this
      exact hne this
    · have h1 := (hg h).K_pos (ich n ())
      have h2 : ((twinLine q).full q).tr.par (ich n ()) = some n := ipar_ich n ()
      unfold kN at h1
      rw [h2] at h1
      exact h1

/-- The two households with real risk and the tight levy, split where it takes the same
part of both incomes, and compute `q` that does not wear out. -/
noncomputable def twinRisk (q : ℝ) : VInf Bool (Fin 2) (Fin 1) (Fin 1) :=
  onTree shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP
    (twinD q (33 / 95) (33 / 95) 0) (1 / 10000)

instance (q : ℝ) : (twinRisk q).Plain := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem twinRisk_ok {q : ℝ} (hq : 0 < q) :
    VoteBase (twinRisk q).toVData (1 / 50) ∧ InfOK (twinRisk q) (1 / 50) 1 := by
  have b := twinD_base (q := q) (lo := 33 / 95) (hi := 33 / 95) (d := 0) hq (by norm_num) le_rfl
    (by norm_num) le_rfl one_pos
  have hv0 := canonical_institutional_viability
  have hP : ∀ (h : List Bool) (s : Bool), 0 < cutP h s := fun _ s => by cases s <;> norm_num [cutP]
  have hlv : ∀ h : List Bool, levyAt shock canonicalInstitutionalState
      (tightRule canonicalInstitutionalState) h ≤ 200 := fun h => by
    show (if _ then 2 * 100 else 100) ≤ 200
    split_ifs <;> norm_num
  exact ⟨b, onTree_ok (by norm_num) hP
    (fun _ => by norm_num [cutP]) (fun n => by
      have : (levyAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState)
          (ihl n) : ℝ) ≤ 200 := by exact_mod_cast hlv _
      linarith)
    (raise_row_inf hP hv0 fun h s _ hc => ((tight_stock hv0 canonical_tight.1
      (fun s => by cases s <;> decide) h).2.2.2 s).2 hc)⟩

/-- **Witness: exactly one outcome (PROVED).** The yearly economy with two households that
are alike, the tight levy, a cut with chance `1/4` after every history, and enough
compute. It has a vote equilibrium with no last date. Every other one has the same
claims, capital, capacity and consumption at every node. -/
theorem one_witness : ∃ (q c : ℝ) (z : Plan (IHist Bool)) (a : Fin 2 → IHist Bool → ℝ), 0 < q ∧
    0 < c ∧ (twinRisk q).VoteEq c z a ∧ ∀ z' a', (twinRisk q).VoteEq c z' a' →
      a = a' ∧ (∀ n, z n 0 = z' n 0) ∧ (∀ n, z n 1 = z' n 1) ∧
      ∀ j n, cN ((twinRisk q).house c) ((twinRisk q).r c z) ((twinRisk q).y c z) j (a j) n
        = cN ((twinRisk q).house c) ((twinRisk q).r c z') ((twinRisk q).y c z') j (a' j) n := by
  have hag : (twinP 1).α + (twinP 1).γ < 1 := by norm_num [twinP, scarceP, ordP]
  obtain ⟨Kb, hKb, hKb0, hKbp⟩ := twin_level
  set q := computeAt (twinP 1) Kb with hq
  have hq0 : 0 < q := computeAt_pos (twinP_regular one_pos) hKbp
  obtain ⟨b, ho⟩ := twinRisk_ok hq0
  have hj : ∀ j, 0 < (twinRisk q).ℓ j
      ∨ (twinRisk q).P.β j * (1 - (twinRisk q).P.δ) ^ (1 - (twinRisk q).σ j) < 1 :=
    fun _ => Or.inl (by show (0 : ℝ) < 1 / 2; norm_num)
  obtain ⟨m0, M, c, ch, z, a, h1, h2, hv, h3, h4, hfull, hzB⟩ :=
    vote_equilibrium_no_last_date (W := twinRisk q) b ho hj
  have hcq : capTot (twinRisk q).P = q := by show ∑ _j : Fin 1, q = q; simp
  have hD : (twinRisk q).prod.D Kb ≤ capTot (twinRisk q).P := by rw [hcq]; exact le_rfl
  have hc : c ≤ capTot (twinRisk q).P := floor_low b ho hKb0 hKb hD h1 (fun n => (h3 n).1)
    (fun n => (links_of_vote (W := twinRisk q) b ho.lam_nonneg ho.lam_le hv h1 h2 h3
      (fun n => (h4 n).1) hfull hzB n).1) hfull
  have hg : ∀ {z' a'}, (twinRisk q).VoteEq c z' a' → Good (twinRisk q) c z' a' := fun h =>
    good_of_vote b ho rfl rfl (fun C => nothing_without_capital (twinP_regular hq0) C) hKb0 hKb
      hD hc h
  have eα : (twinRisk q).prod.α = 33 / 100 := by
    show (twinP q).α = _; norm_num [twinP, scarceP, ordP]
  have eω : (twinRisk q).prod.ω = 62 / 100 := by
    show 1 - (twinP q).α - (twinP q).γ = _; norm_num [twinP, scarceP, ordP]
  refine ⟨q, c, z, a, hq0, h2, hv, fun z' a' h' => one_outcome b ho ((twin_alike _ _ _ _).inProportion b)
    (tangent_fixedL (twinP_regular hq0) hag) (fun n => ?_) rfl (fun n => ?_) (hg hv) (hg h')⟩
  · rw [eα, eω]
    show _ * ((33 / 95 : ℝ) * _ - _) = 0
    norm_num
  · rw [eα, eω]; exact (ho.lam_le n).trans (by norm_num)

/-- **Witness for a group that leaves (PROVED).** In the yearly economy with real shocks,
take any node. One of the two households takes out its claims there, which are half
of all claims. A vote equilibrium goes on from the other half, whichever shock
comes next, and goods balance at the node where it leaves. -/
theorem group_exit_witness : ∃ (c : ℝ) (z : Plan (IHist Bool)) (a : Fin 2 → IHist Bool → ℝ),
    (twinRisk 1).VoteEq c z a ∧ ∀ m,
      a 0 m = z m 0 / 2 ∧ 0 < a 0 m ∧ left a {0} m = z m 0 / 2 ∧
      ∑ j, (eats ((twinRisk 1).full c) z a j m + if j ∈ ({0} : Finset (Fin 2)) then a j m else 0)
          + left a {0} m + iN ((twinRisk 1).full c) plain z m
          + (twinRisk 1).lam m * yN ((twinRisk 1).full c) plain z m
          + (twinRisk 1).prod.uc * min ((twinRisk 1).prod.D (kN ((twinRisk 1).full c) plain z m))
            (cap ((twinRisk 1).full c) z m)
        = yN ((twinRisk 1).full c) plain z m
          + (1 - (twinRisk 1).P.δ) * kN ((twinRisk 1).full c) plain z m ∧
      ∀ s, ∃ (c1 : ℝ) (z1 : Plan (IHist Bool)) (a1 : Fin 2 → IHist Bool → ℝ),
        (goesOn (twinRisk 1) z a {0} m s).VoteEq c1 z1 a1 := by
  obtain ⟨b, ho⟩ := twinRisk_ok one_pos
  have hℓ : ∀ j, (twinRisk 1).ℓ j = 1 / 2 := fun _ => rfl
  have hj : ∀ j, 0 < (twinRisk 1).ℓ j
      ∨ (twinRisk 1).P.β j * (1 - (twinRisk 1).P.δ) ^ (1 - (twinRisk 1).σ j) < 1 :=
    fun _ => Or.inl (by rw [hℓ]; norm_num)
  obtain ⟨m0, M, c, ch, z, a, h1, h2, hv, h3, h4, hfull, hzB⟩ :=
    vote_equilibrium_no_last_date (W := twinRisk 1) b ho hj
  have hl := fun n => (links_of_vote (W := twinRisk 1) b ho.lam_nonneg ho.lam_le hv h1 h2 h3
    (fun n => (h4 n).1) hfull hzB n).1
  refine ⟨c, z, a, hv, fun m => ?_⟩
  have hz : 0 < z m 0 := h1.trans_le (h3 m).1
  have e01 : a 0 m = a 1 m := congrFun (alike_same b ho (twin_alike _ _ _ _) hv 0 1) m
  have e2 : z m 0 = a 0 m + a 1 m := by rw [hv.clear, Fin.sum_univ_two]
  have e3 : left a {0} m = a 1 m := by
    unfold left
    rw [show (univ : Finset (Fin 2)) \ {0} = {1} by decide, sum_singleton]
  have hl0 : 0 < left a {0} m := by rw [e3]; linarith
  obtain ⟨g1, g2⟩ := group_exit b ho hj (hl m) (h2.trans_le (h4 m).1) (G := {0})
    (fun j _ => by rw [hℓ]; norm_num) (fun j _ => Or.inl (by rw [hℓ]; norm_num)) hl0
  refine ⟨by linarith, by linarith, by rw [e3]; linarith, g1, fun s => ?_⟩
  obtain ⟨-, -, c1, -, -, z1, a1, -, -, -, g3, -⟩ := g2 s
  exact ⟨c1, z1, a1, g3⟩

end Example

end CompleteLoopOneOutcome

#print axioms CompleteLoopOneOutcome.Alike.inProportion
#print axioms CompleteLoopOneOutcome.alike_same
#print axioms CompleteLoopOneOutcome.alike_share
#print axioms CompleteLoopOneOutcome.hold1_base
#print axioms CompleteLoopOneOutcome.lower_incomes
#print axioms CompleteLoopOneOutcome.same_incomes
#print axioms CompleteLoopOneOutcome.several_outcomes
#print axioms CompleteLoopOneOutcome.outcomes_differ
#print axioms CompleteLoopOneOutcome.plenty_flat
#print axioms CompleteLoopOneOutcome.buys_more
#print axioms CompleteLoopOneOutcome.one_outcome
#print axioms CompleteLoopOneOutcome.good_of_vote
#print axioms CompleteLoopOneOutcome.links_of_good
#print axioms CompleteLoopOneOutcome.sp_free
#print axioms CompleteLoopOneOutcome.floor_free
#print axioms CompleteLoopOneOutcome.floor_low
#print axioms CompleteLoopOneOutcome.capacity_stays
#print axioms CompleteLoopOneOutcome.every_split_one_floor
#print axioms CompleteLoopOneOutcome.tangent_fixedL
#print axioms CompleteLoopOneOutcome.twinP_regular
#print axioms CompleteLoopOneOutcome.twin_alike
#print axioms CompleteLoopOneOutcome.twinD_base
#print axioms CompleteLoopOneOutcome.twin_level
#print axioms CompleteLoopOneOutcome.many_witness
#print axioms CompleteLoopOneOutcome.twinRisk_ok
#print axioms CompleteLoopOneOutcome.one_witness
#print axioms CompleteLoopOneOutcome.group_exit_witness
#print axioms CompleteLoopOneOutcome.good_and_le_of_vote
#print axioms CompleteLoopOneOutcome.kN_le_of_vote
