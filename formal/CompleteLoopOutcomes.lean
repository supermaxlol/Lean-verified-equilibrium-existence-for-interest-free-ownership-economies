/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopOneOutcome
import CompleteLoopAmendForever

/-!
# One outcome or many, when people differ and when compute is short

`CompleteLoopOneOutcome` has a continuum of outcomes and a case with exactly one. Both
are about households whose claims are in proportion to their labour, and the case
with one needs plenty of compute. Here people differ, and compute may be short.

## Many, when people differ

- PROVED `split_kept`: under `VoteBase` and `InfOK`, take an outcome with the split held
  at `τ` in `[tlo, thi]`, with capital and capacity above zero at every node. When neither
  those who hold less of the claims than of the labour, nor those who hold more, are
  decisive at that outcome's weights at any node, the same plans are an outcome when
  every split in `[tlo, thi]` may be proposed.
- PROVED `held_outcomes`: under `VoteBase`, `InfOK` and `hj`, one band for capital and
  one floor on compute serve every split held in `[tlo, thi]`, with capital and capacity
  above zero. These are held-split outcomes. `split_kept` is what removes the holding,
  under its non-decisive conditions.
- PROVED `unanimity_many`: when no group short of everybody is decisive at any weights,
  one economy has an outcome for every split in `[tlo, thi]`. Households may differ in
  labour, claims, patience and curvature, within `VoteBase`, `InfOK` and `hj` below.
- PROVED `even_vote_many`: the same when neither those who work nor the owners who never
  work are decisive at any weights. Those who work have one patience and one curvature,
  with first claims in proportion to labour, and may be of any sizes. The owners may
  differ, within the same conditions.
- PROVED `even_witness`: two workers who start with nothing and two owners who never work
  and differ in patience, one vote each, more than half to carry a change. Yearly
  numbers, real shocks, closures. For every part of the levy from none to all there is
  an outcome in which that part falls on claims, and the rest on wages, at every node.

A split shares the levy between claims and wages, not between persons. Workers who save
hold claims later and bear part of what falls on claims. In these economies nothing
settles the split: each one on the ballot lasts once it is there.

## NEGATIVE

- `split_moves_NEGATIVE`: at a node with a levy, if every member of some decisive group
  would owe less under another split on the ballot, the plans are not an outcome. So
  `split_kept` fails when a side that is decisive has something to gain. It does not say
  where the split goes, and it says nothing when the split is already where the
  decisive side wants it.

## One, when compute is short

- PROVED `same_compute_same_outcome`: households are in proportion, of any sizes, and
  financing is open at every node. Compute may be short, may wear out and may be
  built, and shocks may be real. Take two outcomes with the same floor on compute, in the
  same band, that keep the accounts of the loop at every node (`Banded`, with
  `NodeLinks` at every node: capital owned, dues, income, saving, carrying and the
  capacity law). Let them have the
  same split and the same compute at every node. Then they have the same claims, capital
  and consumption at every node.
  Technology has to meet two conditions, with `e` not below zero. Output for each unit
  of capital falls by at least a part `e` of the rise in capital (`Falls`), and
  `(α + γ - thi * lbar) e > γ`. For the core's technology `fixedL`, under `Regular` and
  `α + γ < 1`, `e = 1 - α / (1 - γ)` (`fixedL_falls`).
  The voted share of investment is not claimed to be the same. Two shares can build the
  same compute when there is nothing to choose between.
- PROVED `short_witness`: yearly numbers, two households of different sizes, a levy of
  1% of output at the first node and then 1% or 2% by the last shock, the split fixed
  at one half, and financing always open. Compute earns a rent at the first node. The
  outcome is in a band (`Banded`), and the same claims, capital and consumption hold
  against another `Banded` outcome with the same compute at every node.
- `CompleteLoopOneOutcome.many_witness` shows that the split has to be the same. Its
  compute is plentiful and does not wear out, the levy is 1% at every date, and one
  floor serves every split from none to all. With the same capacity and other splits
  the claims differ. Each split is held at every date. No movement of the split over
  time is shown.

## The steps for short compute, each PROVED

- `return_falls`: for a market meeting `MktReg` and `Falls`, with compute and capital
  above zero, capital not falling, `t` at most `α`, and investment at most the rent,
  the return falls when capital rises, by a named amount, when `(α + γ - t) e > γ`.
- `euler_tree`: what a unit of saving is worth on the tree, for a household that carries
  claims while financing is open.
- `even_floor`: under `VoteBase` and `InfOK`, in a vote equilibrium with returns not
  below zero, one floor on consumption for all nodes, however unlikely a node is. It
  is for a household whose pay has a floor above zero at every node, so not for an
  owner who never works.
- `never_apart`: an abstract step. Two Euler paths with positive chances, a positive
  floor on one consumption path, a top on the other, a transfer bound between their
  capital paths, and a return gap by a fixed factor when capital parts, cannot part.
- `subsum_sharp`: an exact discounted-chance sum, under `IChance` and patience below
  one. It is a step in the floor argument, not an outcome result.

## Conditions

- The headline results use `VoteBase` and `InfOK`, but not every step uses both.
  `VoteBase` includes `Regular`, the market conditions, patience below one, curvature
  above one, labour shares adding to one, a ballot inside `[0, 1]`, `cap_ok` and
  `wage_ok`, first claims adding to one with labour or claims for each household, the
  work and building conditions, a quota of at least one half, and continuous weights.
  `InfOK` bounds levies by `lbar`, has financing open or closed with at most `k`
  closures in a row, and positive chances that add up. `hj` is the alternative for a
  household with no labour: `β (1 - δ) ^ (1 - σ) < 1`. With `VoteBase` it then starts
  with some claims. `split_kept` and `same_compute_same_outcome` do not use `hj`.
- The two theorems on many outcomes ask that no side is decisive at any weights. A rule
  under which not even everybody can carry a change meets that too, and then says
  little. In `even_witness` three votes of four carry a change.

## Limits

- Whether the vote on new compute can have two answers, with the split fixed and compute
  short, is **OPEN**. A voter on investment counts the next dates' incomes and not
  the compute left after them, so the outcome is not the best plan of one owner.
- Whether there is one outcome when people differ, the split is fixed in `[tlo, thi]`
  and nobody can move it, is **OPEN**. The many-outcome results do not settle it.
- `same_compute_same_outcome` needs financing open at every node. After a failed repair a
  household may want to save more than it can, and this proof does not cover that.
- It compares outcomes inside one band. The existence theorem gives an outcome in a band. It
  does not say that every outcome is in one.
- In `even_vote_many` those who work are of one patience and one curvature, with first
  claims in proportion to their labour.
-/

namespace CompleteLoopOutcomes

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopTree CompleteLoopTreeInf CompleteLoopVoteTreeHouse CompleteLoopVoteMarket
  CompleteLoopVoteTree CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange CompleteLoopVoteNode
  CompleteLoopVoteTreeCut CompleteLoopNodeRange CompleteLoopLongShare CompleteLoopRationed
  CompleteLoopWitness CompleteLoopOneOutcome CompleteLoopAmendForever CrraGeneralSigma
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par crraE crraE_eq dat dat_succ dsum_eq)

universe u

variable {S : Type u} [Fintype S] {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-! ## Many outcomes when people differ -/

section Many

variable {W : VInf S I κ J} {lbar : ℝ} {k : ℕ}

omit [Fintype S] in
/-- Shares of claims add up to one and are not negative. -/
theorem shares_sum (b : VoteBase W.toVData lbar) {c : ℝ} {z : Plan (IHist S)} {a : I → IHist S → ℝ}
    (hlim : ∀ j, Limits (W.house c) j (a j)) (hcl : ∀ n, z n 0 = ∑ j, a j n)
    (hK : ∀ n, 0 < kN (W.full c) plain z n) (n : IHist S) :
    ∑ j, xN (W.full c) plain z a n j = 1 ∧ ∀ j, 0 ≤ xN (W.full c) plain z a n j := by
  have h1 : ∑ j, ain (W.house c) j (a j) n = kN (W.full c) plain z n :=
    owned_sum (V := W.full c) b.x0_sum hcl n
  have h2 : ∀ j, 0 ≤ ain (W.house c) j (a j) n := fun j => by
    unfold ain
    rcases (W.house c).tr.par n with _ | m
    · exact mul_nonneg (b.x0_nonneg j) b.reg.K0_pos.le
    · exact (hlim j m).1
  refine ⟨?_, fun j => div_nonneg (h2 j) (hK n).le⟩
  show ∑ j, ain (W.house c) j (a j) n / _ = 1
  rw [← sum_div, h1, div_self (hK n).ne']

/-- **A split that nobody can move is an outcome (PROVED).** Hold the split at `τ` and take a
vote equilibrium. At every node let those who hold less of the claims than of the
labour not be decisive, and those who hold more not be decisive. Then the same
plans are a vote equilibrium when every split on the ballot may be proposed. -/
theorem split_kept [W.Plain] (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) {τ : ℝ}
    (hτ : τ ∈ Set.Icc W.tlo W.thi) {c : ℝ} {z : Plan (IHist S)} {a : I → IHist S → ℝ}
    (hv : (hold1 W τ).VoteEq c z a) (hK : ∀ n, 0 < kN (W.full c) plain z n)
    (hC : ∀ n, 0 < cap (W.full c) z n)
    (hup : ∀ n, ¬ VotingPower.Decisive (W.rule.weights (xN (W.full c) plain z a n)) W.rule.quota
      (univ.filter fun j => xN (W.full c) plain z a n j < W.ℓ j))
    (hdn : ∀ n, ¬ VotingPower.Decisive (W.rule.weights (xN (W.full c) plain z a n)) W.rule.quota
      (univ.filter fun j => W.ℓ j < xN (W.full c) plain z a n j)) :
    W.VoteEq c z a ∧ ∀ n, z n 2 = τ := by
  obtain ⟨D, lam, kap, pr, rfl⟩ := VInf.Plain.out W
  set W : VInf S I κ J := { D with lam := lam, kap := kap, pr := pr }
  have hs : ∀ n, z n 2 = τ := fun n => le_antisymm (hv.split_mem n).2 (hv.split_mem n).1
  refine ⟨{ limits := hv.limits
            pos := hv.pos
            best := hv.best
            clear := hv.clear
            build := hv.build
            split_mem := fun n => by rw [hs]; exact hτ
            share_mem := hv.share_mem
            split_unbeaten := fun n t _ => ?_
            invest_unbeaten := hv.invest_unbeaten }, hs⟩
  have ha : ∀ j, 0 ≤ ain (W.house c) j (a j) n := fun j => by
    unfold ain
    rcases (W.house c).tr.par n with _ | m
    · exact mul_nonneg (b.x0_nonneg j) b.reg.K0_pos.le
    · exact (hv.limits j m).1
  have hY : 0 ≤ W.lam n * yN (W.full c) plain z n :=
    mul_nonneg (ho.lam_nonneg n) (b.mreg.Y_pos (hC n) (hK n)).le
  have key : ∀ i m, (t - z n 2) * (W.ℓ i - xN (W.full c) plain z a n i) ≤ 0 →
      ySplit (W.full c) plain z a n t i m ≤ W.y c z i m := fun i m h => by
    unfold ySplit
    refine (add_le_add_right (?_ : _ ≤ (0 : ℝ)) _).trans_eq (add_zero _)
    split_ifs
    · have := mul_nonpos_of_nonneg_of_nonpos hY h
      show (t - z n 2) * (W.lam n * yN (W.full c) plain z n) * (W.ℓ i - xN (W.full c) plain z a n i) ≤ 0
      linarith
    · exact le_rfl
  rcases le_total (z n 2) t with h | h
  · refine lower_incomes b ho (hK n) ha hv.best (hup n) fun i hi m => key i m ?_
    have h1 : W.ℓ i ≤ xN (W.full c) plain z a n i := not_lt.1 fun h => hi (mem_filter.2 ⟨mem_univ _, h⟩)
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  · refine lower_incomes b ho (hK n) ha hv.best (hdn n) fun i hi m => key i m ?_
    have h1 : xN (W.full c) plain z a n i ≤ W.ℓ i := not_lt.1 fun h => hi (mem_filter.2 ⟨mem_univ _, h⟩)
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

/-- **One band and one floor for every split held (PROVED).** One economy, floor on compute
included, has for every split `τ` on the ballot an outcome with the split held at `τ`.
Capital and compute carried out stay in the same band for all of them. -/
theorem held_outcomes [DecidableEq S] [Nonempty S] [Nonempty I] (b : VoteBase W.toVData lbar)
    (ho : InfOK W lbar k) (hj : ∀ j, 0 < W.ℓ j ∨ W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1) :
    ∃ m0 M c ch : ℝ, 0 < m0 ∧ 0 < c ∧ ∀ τ ∈ Set.Icc W.tlo W.thi,
      ∃ (z : Plan (IHist S)) (a : I → IHist S → ℝ), (hold1 W τ).VoteEq c z a ∧
        (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, c ≤ z n 1 ∧ z n 1 ≤ ch) ∧
        (∀ n, 0 < kN (W.full c) plain z n) ∧ ∀ n, 0 < cap (W.full c) z n := by
  obtain ⟨m0, M, c0, c, ch, B⟩ := bands_ballot.{u} b k
  have B0 := B W.tlo W.thi le_rfl b.tlo_le le_rfl
  have h1 : 0 < m0 := B0.1
  have h2 : 0 < c := B0.2.2.2.1.trans_le B0.2.2.2.2.1
  refine ⟨m0, M, c, ch, h1, h2, fun τ hτ => ?_⟩
  obtain ⟨z, a, hv, h3, h4, -, -⟩ :=
    vote_equilibrium_in_band (W := hold1 W τ) (hold1_base b hτ)
      ⟨ho.lam_nonneg, ho.lam_le, ho.open_or, ho.rows, ho.pr_pos, ho.pr_root, ho.pr_sum⟩ hj
      (B τ τ hτ.1 le_rfl hτ.2)
  refine ⟨z, a, hv, h3, h4, fun n => ?_, fun n => ?_⟩
  · unfold kN
    rcases (W.full c).tr.par n with _ | p
    · exact b.reg.K0_pos
    · exact h1.trans_le (h3 p).1
  · unfold cap
    rcases (W.full c).tr.par n with _ | p
    · exact capTot_pos b.reg
    · exact h2.trans_le (h4 p).1

/-- **When everybody has to agree, every split is an outcome, however people differ
(PROVED).** Under a rule by which no group short of everybody is decisive, there is for
every split on the ballot a vote equilibrium with that split at every node.
Households may differ in labour, claims, patience and curvature. Somebody always
holds as much of the claims as of the labour, or more, and somebody as little or
less, so nobody can move the split. One band and one floor on compute serve every
split. -/
theorem unanimity_many [W.Plain] [DecidableEq S] [Nonempty S] [Nonempty I] (b : VoteBase W.toVData lbar)
    (ho : InfOK W lbar k) (hj : ∀ j, 0 < W.ℓ j ∨ W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1)
    (hU : ∀ x (L : Finset I), L ≠ univ → ¬ VotingPower.Decisive (W.rule.weights x) W.rule.quota L) :
    ∃ m0 M c ch : ℝ, 0 < m0 ∧ 0 < c ∧ ∀ τ ∈ Set.Icc W.tlo W.thi,
      ∃ (z : Plan (IHist S)) (a : I → IHist S → ℝ), W.VoteEq c z a ∧ (∀ n, z n 2 = τ) ∧
        (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ ∀ n, c ≤ z n 1 ∧ z n 1 ≤ ch := by
  obtain ⟨m0, M, c, ch, h1, h2, hall⟩ := held_outcomes b ho hj
  refine ⟨m0, M, c, ch, h1, h2, fun τ hτ => ?_⟩
  obtain ⟨z, a, hv, hB, hB', hK, hC⟩ := hall τ hτ
  have hsum := fun n => (shares_sum b (z := z) hv.limits hv.clear hK n).1
  have key := split_kept b ho hτ hv hK hC (fun n => hU _ _ fun h => ?_) fun n => hU _ _ fun h => ?_
  · exact ⟨z, a, key.1, key.2, hB, hB'⟩
  · have h1 : ∑ j, xN (W.full c) plain z a n j < ∑ j, W.ℓ j :=
      sum_lt_sum_of_nonempty univ_nonempty fun j _ => by
        have h2 := mem_univ j
        rw [← h] at h2
        exact (mem_filter.1 h2).2
    rw [hsum, b.ℓ_sum] at h1; exact lt_irrefl _ h1
  · have h1 : ∑ j, W.ℓ j < ∑ j, xN (W.full c) plain z a n j :=
      sum_lt_sum_of_nonempty univ_nonempty fun j _ => by
        have h2 := mem_univ j
        rw [← h] at h2
        exact (mem_filter.1 h2).2
    rw [hsum, b.ℓ_sum] at h1; exact lt_irrefl _ h1

/-- **When neither those who work nor those who don't carry the vote, every split is an
outcome (PROVED).** The households that work are of one kind, of any sizes, with first
claims in proportion to their labour. The owners who never work may differ in any
way. Neither group is decisive on its own. Then for every split on the ballot there
is a vote equilibrium with that split at every node, with one band and one floor on
compute for all of them. How much of the levy falls on claims and how much on wages is
then not settled by the economy. -/
theorem even_vote_many [W.Plain] [DecidableEq S] [Nonempty S] [Nonempty I] (b : VoteBase W.toVData lbar)
    (ho : InfOK W lbar k) (hj : ∀ j, 0 < W.ℓ j ∨ W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1)
    (hkind : ∀ i j, 0 < W.ℓ i → 0 < W.ℓ j →
      W.P.β i = W.P.β j ∧ W.σ i = W.σ j ∧ W.x0 i * W.ℓ j = W.x0 j * W.ℓ i)
    (hw : ∀ x, ¬ VotingPower.Decisive (W.rule.weights x) W.rule.quota (univ.filter fun j => 0 < W.ℓ j))
    (hn : ∀ x, ¬ VotingPower.Decisive (W.rule.weights x) W.rule.quota (univ.filter fun j => W.ℓ j = 0)) :
    ∃ m0 M c ch : ℝ, 0 < m0 ∧ 0 < c ∧ ∀ τ ∈ Set.Icc W.tlo W.thi,
      ∃ (z : Plan (IHist S)) (a : I → IHist S → ℝ), W.VoteEq c z a ∧ (∀ n, z n 2 = τ) ∧
        (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ ∀ n, c ≤ z n 1 ∧ z n 1 ≤ ch := by
  obtain ⟨m0, M, c, ch, h1, h2, hall⟩ := held_outcomes b ho hj
  refine ⟨m0, M, c, ch, h1, h2, fun τ hτ => ?_⟩
  obtain ⟨z, a, hv, hB, hB', hK, hC⟩ := hall τ hτ
  have b1 := hold1_base b hτ
  have ho1 : InfOK (hold1 W τ) lbar k :=
    ⟨ho.lam_nonneg, ho.lam_le, ho.open_or, ho.rows, ho.pr_pos, ho.pr_root, ho.pr_sum⟩
  have hsh := fun n => shares_sum b (z := z) hv.limits hv.clear hK n
  -- those who work keep their claims in proportion to their labour
  have hprop : ∀ n i j, 0 < W.ℓ i → 0 < W.ℓ j →
      xN (W.full c) plain z a n i * W.ℓ j = xN (W.full c) plain z a n j * W.ℓ i := fun n i j hi hj' => by
    obtain ⟨e1, e2, e3⟩ := hkind i j hi hj'
    have t1 : W.ℓ i = W.ℓ i / W.ℓ j * W.ℓ j := (div_mul_cancel₀ _ hj'.ne').symm
    have t2 : W.x0 i = W.ℓ i / W.ℓ j * W.x0 j := by field_simp; linarith
    have h3 : ain (W.house c) i (a i) n = W.ℓ i / W.ℓ j * ain (W.house c) j (a j) n := by
      unfold ain
      rcases (W.house c).tr.par n with _ | m
      · show W.x0 i * _ = _ * (W.x0 j * _); rw [← mul_assoc, ← t2]
      · exact scaled_ratio b1 ho1 hv (div_pos hi hj') t1 t2 e1 e2 m
    show ain (W.house c) i (a i) n / _ * _ = ain (W.house c) j (a j) n / _ * _
    rw [h3]; field_simp
  -- so they hold at most as much of the claims as of the labour
  have hle : ∀ n j, 0 < W.ℓ j → xN (W.full c) plain z a n j ≤ W.ℓ j := fun n j hj' => by
    have h3 : ∑ i, xN (W.full c) plain z a n j * W.ℓ i ≤ ∑ i, xN (W.full c) plain z a n i * W.ℓ j :=
      sum_le_sum fun i _ => by
        rcases (b.ℓ_nonneg i).lt_or_eq with h | h
        · exact (hprop n i j h hj').ge
        · rw [← h, mul_zero]; exact mul_nonneg ((hsh n).2 i) hj'.le
    rwa [← mul_sum, ← sum_mul, (hsh n).1, b.ℓ_sum, mul_one, one_mul] at h3
  have hw0 : ∀ n i, 0 ≤ W.rule.weights (xN (W.full c) plain z a n) i := fun n =>
    W.rule.weights_nonneg _ (hsh n).2
  have key := split_kept b ho hτ hv hK hC (fun n h => hw (xN (W.full c) plain z a n) ?_)
    fun n h => hn (xN (W.full c) plain z a n) ?_
  · exact ⟨z, a, key.1, key.2, hB, hB'⟩
  · refine VotingPower.decisive_mono (hw0 n) (fun j hj' => ?_) h
    exact mem_filter.2 ⟨mem_univ _, ((hsh n).2 j).trans_lt (mem_filter.1 hj').2⟩
  · refine VotingPower.decisive_mono (hw0 n) (fun j hj' => ?_) h
    refine mem_filter.2 ⟨mem_univ _, le_antisymm (not_lt.1 fun h3 => ?_) (b.ℓ_nonneg j)⟩
    exact absurd (mem_filter.1 hj').2 (not_lt.2 (hle n j h3))

/-- **NEGATIVE: a group that carries the vote and gains leaves no such choice (PROVED).** Take a
node with a levy, and another split on the ballot. If a decisive group would each owe
less under it, the plans are not an outcome. So `split_kept` fails when a decisive side
has something to gain. Where the split goes from there is not said. -/
theorem split_moves_NEGATIVE [W.Plain] (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) {c : ℝ}
    {z : Plan (IHist S)} {a : I → IHist S → ℝ} {n : IHist S} (hK : 0 < kN (W.full c) plain z n)
    (hC : 0 < cap (W.full c) z n) (hlam : 0 < W.lam n) {τ : ℝ} (hτ : τ ∈ Set.Icc W.tlo W.thi)
    {G : Finset I}
    (hG : VotingPower.Decisive (W.rule.weights (xN (W.full c) plain z a n)) W.rule.quota G)
    (hg : ∀ i ∈ G, 0 < (τ - z n 2) * (W.ℓ i - xN (W.full c) plain z a n i)) : ¬ W.VoteEq c z a := by
  obtain ⟨D, lam, kap, pr, rfl⟩ := VInf.Plain.out W
  set W : VInf S I κ J := { D with lam := lam, kap := kap, pr := pr }
  classical
  intro hv
  refine hv.split_unbeaten n τ hτ ⟨G, hG, fun i hi => ?_⟩
  set d := (τ - z n 2) * (W.lam n * yN (W.full c) plain z n) * (W.ℓ i - xN (W.full c) plain z a n i) with hd
  have hd0 : 0 < d := by
    have := mul_pos (hg i hi) (mul_pos hlam (b.mreg.Y_pos hC hK))
    rw [hd]
    have e : (τ - z n 2) * (W.ℓ i - xN (W.full c) plain z a n i) * (W.lam n * W.prod.Y (cap (W.full c) z n)
      (kN (W.full c) plain z n)) = (τ - z n 2) * (W.lam n * yN (W.full c) plain z n)
        * (W.ℓ i - xN (W.full c) plain z a n i) := by
      show _ = (τ - z n 2) * (W.lam n * W.prod.Y (cap (W.full c) z n) (kN (W.full c) plain z n))
        * (W.ℓ i - xN (W.full c) plain z a n i)
      ring
    rwa [e] at this
  have hyn : ∀ m, m ≠ n → ySplit (W.full c) plain z a n τ i m = W.y c z i m := fun m hm => by
    unfold ySplit; rw [ite_eq_right hm, add_zero]; rfl
  have hyy : ySplit (W.full c) plain z a n τ i n = W.y c z i n + d := by
    unfold ySplit; rw [ite_eq_left rfl]; rfl
  have hcn : ∀ m, m ≠ n → cN (W.house c) (W.r c z) (ySplit (W.full c) plain z a n τ) i (a i) m
      = cN (W.house c) (W.r c z) (W.y c z) i (a i) m := fun m hm => by unfold cN; rw [hyn m hm]
  have hcc : cN (W.house c) (W.r c z) (ySplit (W.full c) plain z a n τ) i (a i) n
      = cN (W.house c) (W.r c z) (W.y c z) i (a i) n + d := by unfold cN; rw [hyy]; ring
  have hpos : ∀ m, 0 < cN (W.house c) (W.r c z) (ySplit (W.full c) plain z a n τ) i (a i) m := fun m => by
    by_cases hm : m = n
    · rw [hm, hcc]; linarith [hv.pos i n]
    · rw [hcn m hm]; exact hv.pos i m
  have hσ := b.σ_gt_one i
  set c0 := cN (W.house c) (W.r c z) (W.y c z) i (a i) n with hc0
  have hstrict : crraUtility (W.σ i) c0 < crraUtility (W.σ i) (c0 + d) := by
    obtain ⟨h6, h7⟩ := crra_supergradient_general (by linarith : 0 < W.σ i) (by linarith)
      (show 0 < c0 + d by linarith [hv.pos i n])
    have h8 := h7 _ (hv.pos i n)
    have h9 := mul_pos h6 hd0
    linarith
  have hπ : 0 < (W.house c).π i n := mul_pos (pow_pos (b.reg.β_pos i) _) (ho.pr_pos n)
  refine ⟨a i, hv.limits i, fun _ _ => rfl, hpos, (W.house c).π i n * (crraUtility (W.σ i) (c0 + d)
    - crraUtility (W.σ i) c0), mul_pos hπ (sub_pos.2 hstrict), Eventually.frequently ?_⟩
  filter_upwards [eventually_gt_atTop n.1] with N hN
  have e : valN (W.at c z (ySplit (W.full c) plain z a n τ)) 0 i (a i) N
      = valN (W.at c z (W.y c z)) 0 i (a i) N
        + dsum N fun m => if m = n then (W.house c).π i n * (crraUtility (W.σ i) (c0 + d)
          - crraUtility (W.σ i) c0) else 0 := by
    unfold valN dsum
    rw [← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    set m : IHist S := ⟨t, v⟩
    show (W.house c).π i m * crraE (W.σ i) (cN (W.house c) (W.r c z) (ySplit (W.full c) plain z a n τ) i (a i) m)
      = (W.house c).π i m * crraE (W.σ i) (cN (W.house c) (W.r c z) (W.y c z) i (a i) m) + _
    rw [crraE_eq (hpos m), crraE_eq (hv.pos i m)]
    beta_reduce
    by_cases hm : m = n
    · rw [ite_eq_left hm, hm, hcc]; ring
    · rw [ite_eq_right hm, hcn m hm, add_zero]
  rw [e, dsum_eq, sum_eq_single n.1]
  · rw [dat_one rfl _ fun k _ hne => ite_eq_right hne, ite_eq_left rfl]
  · intro t _ ht
    exact sum_eq_zero fun v _ => ite_eq_right fun e => ht (congrArg Sigma.fst e)
  · intro ht; exact absurd (mem_range.2 hN) ht

end Many

/-! ## Compute that is short -/

section Floor

/-- With `β < 1`, the chances after a node add up to at most what the node itself
weighs, over `1 - β`. -/
theorem subsum_sharp {kap p : IHist S → ℝ} {q β : ℝ}
    (H : CompleteLoopTreeRangeInfinite.IChance kap p q) (hβ1 : β < 1) (n : IHist S) (N : ℕ) :
    subsum n N (fun k => β ^ k.1 * p k) + β ^ max N n.1 * p n / (1 - β)
      = β ^ n.1 * p n / (1 - β) := by
  classical
  have h1 : (1 - β) ≠ 0 := by linarith
  have hlev : ∀ t, dat t (fun k => if Below (itree S) n k then β ^ k.1 * p k else 0)
      = if n.1 ≤ t then β ^ t * p n else 0 := fun t => by
    split_ifs with ht
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
      have h2 := sub_level H n d
      rw [← h2]
      unfold dat
      rw [mul_sum]
      refine sum_congr rfl fun h _ => ?_
      show (if _ then _ else (0 : ℝ)) = _ * if _ then _ else (0 : ℝ)
      split_ifs <;> simp
    · refine sum_eq_zero fun h _ => ite_eq_right fun hb => ?_
      rcases below_rank hb with e | e
      · exact ht (by rw [← e])
      · exact ht (le_of_lt e)
  unfold subsum
  induction N with
  | zero => rw [dsum_eq, range_zero, sum_empty, Nat.zero_max, zero_add]
  | succ N ih =>
    rw [dsum_eq, sum_range_succ, ← dsum_eq, hlev]
    split_ifs with ht
    · rw [max_eq_left ht] at ih
      rw [max_eq_left (by omega : n.1 ≤ N + 1), ← ih, pow_succ]
      field_simp; ring
    · rw [max_eq_right (by omega : N ≤ n.1)] at ih
      rw [max_eq_right (by omega : N + 1 ≤ n.1), add_zero, ih]

variable {W : VInf S I κ J} {lbar c : ℝ} {k : ℕ} {z : Plan (IHist S)} {a : I → IHist S → ℝ}

/-- **One floor on consumption for all nodes (PROVED).** A household whose income from work
is at least `w` at every node consumes at least `w * (1 - β) ^ (1 / (σ - 1))` at every
node of every vote equilibrium, however unlikely the node is. Otherwise it would
eat its claims there and live on its pay from then on. -/
theorem even_floor (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (h : W.VoteEq c z a)
    (hr : ∀ n, 0 ≤ W.r c z n) {j : I} {w : ℝ} (hw0 : 0 < w) (hw : ∀ n, w ≤ W.y c z j n) (n : IHist S) :
    w * (1 - W.P.β j) ^ (1 / (W.σ j - 1)) ≤ cN (W.house c) (W.r c z) (W.y c z) j (a j) n := by
  classical
  set σ := W.σ j with hσd
  set β := W.P.β j with hβd
  have hσ1 : 1 < σ := b.σ_gt_one j
  have hs : 0 < σ - 1 := by linarith
  have hβ : 0 < β := b.reg.β_pos j
  have hβ1 : β < 1 := b.β_lt_one j
  have h1β : 0 < 1 - β := by linarith
  set ca := cN (W.house c) (W.r c z) (W.y c z) j (a j) with hca
  have hcap : ∀ m, 0 < ca m := h.pos j
  set p : IHist S → ℝ := fun m => if Below (itree S) n m then 0 else a j m with hp
  set cp := cN (W.house c) (W.r c z) (W.y c z) j p with hcp
  have hp0 : ∀ m, 0 ≤ p m := fun m => by
    rw [hp]; dsimp only; split_ifs
    · exact le_rfl
    · exact (h.limits j m).1
  have hx : ∀ m, 0 ≤ ain (W.house c) j p m := fun m => by
    unfold ain
    rcases (W.house c).tr.par m with _ | i
    · exact mul_nonneg (b.x0_nonneg j) b.reg.K0_pos.le
    · exact hp0 i
  have hin : ∀ m, Below (itree S) n m → w ≤ cp m := fun m hb => by
    have e : p m = 0 := ite_eq_left hb
    show w ≤ W.r c z m * ain (W.house c) j p m + W.y c z j m - p m
    rw [e, sub_zero]
    linarith [hw m, mul_nonneg (hr m) (hx m)]
  have hainq : ∀ m, ¬ Below (itree S) n m → ain (W.house c) j p m = ain (W.house c) j (a j) m := by
    intro m hb
    unfold ain
    rcases hm : (W.house c).tr.par m with _ | i
    · rfl
    · exact ite_eq_right fun hi => hb (hi.step hm)
  have hout : ∀ m, ¬ Below (itree S) n m → cp m = ca m := fun m hb => by
    rw [hcp, hca]; unfold cN
    rw [hainq m hb, show p m = a j m from ite_eq_right hb]
  have hcpp : ∀ m, 0 < cp m := fun m => by
    by_cases hb : Below (itree S) n m
    · exact hw0.trans_le (hin m hb)
    · rw [hout m hb]; exact hcap m
  have hlim : Limits (W.house c) j p := fun m => by
    refine ⟨hp0 m, fun h0 => ?_⟩
    by_cases hb : Below (itree S) n m
    · rw [show p m = 0 from ite_eq_left hb]
      exact mul_nonneg (show (0 : ℝ) ≤ 1 - W.P.δ by linarith [b.δ_lt_one]) (hx m)
    · rw [show p m = a j m from ite_eq_right hb, hainq m hb]; exact (h.limits j m).2 h0
  have hcr : ∀ x, crraUtility σ x = 1 / (σ - 1) - x ^ (1 - σ) / (σ - 1) := fun x => by
    unfold crraUtility
    rw [← neg_div_neg_eq, neg_sub, neg_sub, ← sub_div]
  have hπ : ∀ m, 0 < β ^ m.1 * W.pr m := fun m => mul_pos (pow_pos hβ _) (ho.pr_pos m)
  have hval : ∀ q, (∀ m, 0 < cN (W.house c) (W.r c z) (W.y c z) j q m) → ∀ N,
      valN (W.at c z (W.y c z)) 0 j q N = dsum N fun m => β ^ m.1 * W.pr m
        * crraUtility σ (cN (W.house c) (W.r c z) (W.y c z) j q m) := fun q hq N => dsum_congr fun m _ => by
    show β ^ m.1 * W.pr m * crraE σ (cN (W.house c) (W.r c z) (W.y c z) j q m) = _
    rw [crraE_eq (hq m)]
  set B := w ^ (1 - σ) with hB
  have hB0 : 0 < B := Real.rpow_pos_of_pos hw0 _
  have hπn := hπ n
  -- the weight of the node itself
  have key : ca n ^ (1 - σ) ≤ B / (1 - β) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, h1, h2⟩ := ((h.best j p hlim hcpp (ε * (β ^ n.1 * W.pr n) / (σ - 1))
      (div_pos (mul_pos hε hπn) hs)).and (eventually_gt_atTop n.1)).exists
    rw [hval p hcpp, hval (a j) hcap] at h1
    have h3 : dsum N (fun m => (if m = n then β ^ n.1 * W.pr n * ca n ^ (1 - σ) else 0)
        - B * if Below (itree S) n m then β ^ m.1 * W.pr m else 0)
        ≤ dsum N fun m => (σ - 1) * (β ^ m.1 * W.pr m * crraUtility σ (cp m)
          - β ^ m.1 * W.pr m * crraUtility σ (ca m)) := by
      refine dsum_mono' (fun m => ?_) N
      have e : (σ - 1) * (β ^ m.1 * W.pr m * crraUtility σ (cp m)
          - β ^ m.1 * W.pr m * crraUtility σ (ca m))
          = β ^ m.1 * W.pr m * (ca m ^ (1 - σ) - cp m ^ (1 - σ)) := by
        rw [hcr, hcr]; field_simp; ring
      rw [e]
      by_cases hb : Below (itree S) n m
      · have h4 : cp m ^ (1 - σ) ≤ B :=
          Real.rpow_le_rpow_of_nonpos hw0 (hin m hb) (by linarith)
        have h5 := mul_le_mul_of_nonneg_left h4 (hπ m).le
        have h6 := mul_pos (hπ m) (Real.rpow_pos_of_pos (hcap m) (1 - σ))
        rw [ite_eq_left hb]
        split_ifs with hmn
        · subst hmn; linarith
        · linarith
      · have hmn : m ≠ n := fun h => hb (h ▸ .refl)
        rw [ite_eq_right hb, ite_eq_right hmn, hout m hb]; simp
    have h4 : dsum N (fun m => (if m = n then β ^ n.1 * W.pr n * ca n ^ (1 - σ) else 0)
        - B * if Below (itree S) n m then β ^ m.1 * W.pr m else 0)
        = β ^ n.1 * W.pr n * ca n ^ (1 - σ) - B * subsum n N fun k => β ^ k.1 * W.pr k := by
      unfold subsum
      rw [← dsum_cmul]
      have e : dsum N (fun m => if m = n then β ^ n.1 * W.pr n * ca n ^ (1 - σ) else 0)
          = β ^ n.1 * W.pr n * ca n ^ (1 - σ) := by
        rw [dsum_eq, sum_eq_single n.1]
        · rw [dat_one rfl _ fun k _ hne => ite_eq_right hne, ite_eq_left rfl]
        · intro t _ ht
          exact sum_eq_zero fun v _ => ite_eq_right fun e => ht (congrArg Sigma.fst e)
        · intro ht; exact absurd (mem_range.2 h2) ht
      nth_rw 2 [← e]
      unfold dsum
      simp only [sum_sub_distrib]
    have h5 := subsum_sharp (chance_of ho) hβ1 n N
    have h6 : 0 ≤ β ^ max N n.1 * W.pr n / (1 - β) :=
      div_nonneg (mul_nonneg (pow_nonneg hβ.le _) (ho.pr_pos n).le) h1β.le
    have h7 : subsum n N (fun k => β ^ k.1 * W.pr k) ≤ β ^ n.1 * W.pr n / (1 - β) := by linarith
    have h8 := mul_le_mul_of_nonneg_left h7 hB0.le
    have h9 : dsum N (fun m => (σ - 1) * (β ^ m.1 * W.pr m * crraUtility σ (cp m)
          - β ^ m.1 * W.pr m * crraUtility σ (ca m))) ≤ ε * (β ^ n.1 * W.pr n) := by
      rw [dsum_cmul]
      have e : dsum N (fun m => β ^ m.1 * W.pr m * crraUtility σ (cp m)
          - β ^ m.1 * W.pr m * crraUtility σ (ca m))
          = dsum N (fun m => β ^ m.1 * W.pr m * crraUtility σ (cp m))
            - dsum N fun m => β ^ m.1 * W.pr m * crraUtility σ (ca m) := by
        unfold dsum; simp only [sum_sub_distrib]
      rw [e]
      have h10 : dsum N (fun m => β ^ m.1 * W.pr m * crraUtility σ (cp m))
            - dsum N (fun m => β ^ m.1 * W.pr m * crraUtility σ (ca m))
          ≤ ε * (β ^ n.1 * W.pr n) / (σ - 1) := by linarith [h1]
      have h11 := mul_le_mul_of_nonneg_left h10 hs.le
      rwa [mul_div_cancel₀ _ hs.ne'] at h11
    rw [h4] at h3
    have h12 : β ^ n.1 * W.pr n * ca n ^ (1 - σ) ≤ β ^ n.1 * W.pr n * (B / (1 - β) + ε) := by
      have e : B * (β ^ n.1 * W.pr n / (1 - β)) = β ^ n.1 * W.pr n * (B / (1 - β)) := by ring
      rw [e] at h8
      linarith
    exact le_of_mul_le_mul_left h12 hπn
  by_contra hlt
  push Not at hlt
  have h5 := Real.rpow_lt_rpow_of_neg (hcap n) hlt (by linarith : 1 - σ < 0)
  rw [Real.mul_rpow hw0.le (Real.rpow_nonneg h1β.le _), ← Real.rpow_mul h1β.le,
    show 1 / (σ - 1) * (1 - σ) = -1 by field_simp; ring, Real.rpow_neg_one, ← div_eq_mul_inv] at h5
  exact absurd key (not_le.2 h5)

/-- **Saving at the margin on the tree (PROVED).** With financing open at every node, a
household that carries claims out of a node values a unit there as it values what
the unit returns at the next nodes. -/
theorem euler_tree (b : VoteBase W.toVData lbar) (hk : ∀ n, W.kap n = 1)
    (h : W.VoteEq c z a) {j : I} {n : IHist S} (ha : 0 < a j n) :
    W.pr n * cN (W.house c) (W.r c z) (W.y c z) j (a j) n ^ (-W.σ j)
      = W.P.β j * ∑ s, W.pr (ich n s) * W.r c z (ich n s)
        * cN (W.house c) (W.r c z) (W.y c z) j (a j) (ich n s) ^ (-W.σ j) := by
  classical
  have hβ := b.reg.β_pos j
  have hσ := b.σ_gt_one j
  have hne : W.σ j ≠ 1 := by linarith
  set ca := cN (W.house c) (W.r c z) (W.y c z) j (a j) with hca
  set r := W.r c z with hr
  have hcap : ∀ m, 0 < ca m := h.pos j
  set π : IHist S → ℝ := fun m => W.P.β j ^ m.1 * W.pr m with hπ
  set g : ℝ → ℝ := fun x => π n * crraUtility (W.σ j) (ca n - x)
    + ∑ s, π (ich n s) * crraUtility (W.σ j) (ca (ich n s) + r (ich n s) * x) with hg
  have hmax : IsLocalMax g 0 := by
    have e1 : Continuous fun x : ℝ => ca n - x := by fun_prop
    have e3 : Continuous fun x : ℝ => a j n + x := by fun_prop
    have hev : ∀ᶠ x : ℝ in 𝓝 0, ∀ s, 0 < ca (ich n s) + r (ich n s) * x :=
      eventually_all.2 fun s => by
        have e2 : Continuous fun x : ℝ => ca (ich n s) + r (ich n s) * x := by fun_prop
        exact (e2.tendsto 0).eventually_const_lt (by simpa using hcap _)
    filter_upwards [hev, (e1.tendsto 0).eventually_const_lt (by simpa using hcap n),
      (e3.tendsto 0).eventually_const_lt (by simpa using ha)] with x h2 h1 h3
    set p : IHist S → ℝ := Function.update (a j) n (a j n + x) with hp
    have hpn : p n = a j n + x := Function.update_self _ _ _
    have hpo : ∀ m, m ≠ n → p m = a j m := fun m hm => Function.update_of_ne hm _ _
    have hchn : ∀ s, ich n s ≠ n := fun s e => by
      have := congrArg Sigma.fst e
      exact absurd this (Nat.succ_ne_self n.1)
    set cp := cN (W.house c) r (W.y c z) j p with hcp
    have h_n : cp n = ca n - x := by
      have e : ain (W.house c) j p n = ain (W.house c) j (a j) n := by
        unfold ain
        rcases hm : (W.house c).tr.par n with _ | i
        · rfl
        · refine hpo i fun e => ?_
          have := (itree S).rank_par _ _ hm
          rw [e] at this
          exact absurd this (Nat.succ_ne_self _).symm
      show r n * ain (W.house c) j p n + W.y c z j n - p n = r n * ain (W.house c) j (a j) n
        + W.y c z j n - a j n - x
      rw [e, hpn]; ring
    have h_ch : ∀ s, cp (ich n s) = ca (ich n s) + r (ich n s) * x := fun s => by
      have hm : (W.house c).tr.par (ich n s) = some n := ipar_ich n s
      have e1 : ain (W.house c) j p (ich n s) = a j n + x := by unfold ain; rw [hm]; exact hpn
      have e2 : ain (W.house c) j (a j) (ich n s) = a j n := by unfold ain; rw [hm]
      show r _ * ain (W.house c) j p _ + W.y c z j _ - p _ = r _ * ain (W.house c) j (a j) _
        + W.y c z j _ - a j _ + _
      rw [e1, e2, hpo _ (hchn s)]; ring
    have h_o : ∀ m, m ≠ n → (∀ s, m ≠ ich n s) → cp m = ca m := fun m hm hs => by
      have e : ain (W.house c) j p m = ain (W.house c) j (a j) m := by
        unfold ain
        rcases hi : (W.house c).tr.par m with _ | i
        · rfl
        · refine hpo i fun e => ?_
          rw [e] at hi
          obtain ⟨s, hs'⟩ := ich_of_par hi
          exact hs s hs'
      show r m * ain (W.house c) j p m + W.y c z j m - p m = r m * ain (W.house c) j (a j) m
        + W.y c z j m - a j m
      rw [e, hpo m hm]
    have hlim : Limits (W.house c) j p := fun m => by
      refine ⟨?_, fun h0 => absurd ((hk _).symm.trans h0) one_ne_zero⟩
      by_cases hm : m = n
      · rw [hm, hpn]; exact h3.le
      · rw [hpo m hm]; exact (h.limits j m).1
    have hpos : ∀ m, 0 < cp m := fun m => by
      by_cases hm : m = n
      · rw [hm, h_n]; exact h1
      · by_cases hs : ∃ s, m = ich n s
        · obtain ⟨s, rfl⟩ := hs
          rw [h_ch]; exact h2 s
        · push Not at hs
          rw [h_o m hm hs]; exact hcap m
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, hN, hNt⟩ := ((h.best j p hlim hpos ε hε).and (eventually_gt_atTop (n.1 + 1))).exists
    have hval : ∀ q, (∀ m, 0 < cN (W.house c) r (W.y c z) j q m) →
        valN (W.at c z (W.y c z)) 0 j q N = dsum N fun m => π m
          * crraUtility (W.σ j) (cN (W.house c) r (W.y c z) j q m) := fun q hq => dsum_congr fun m _ => by
      show W.P.β j ^ m.1 * W.pr m * crraE (W.σ j) (cN (W.house c) r (W.y c z) j q m) = _
      rw [crraE_eq (hq m)]
    rw [hval p hpos, hval (a j) hcap] at hN
    set D : IHist S → ℝ := fun m => π m * crraUtility (W.σ j) (cp m) - π m * crraUtility (W.σ j) (ca m)
      with hD
    have hDz : ∀ m, m ≠ n → (∀ s, m ≠ ich n s) → D m = 0 := fun m hm hs => by
      rw [hD]; dsimp only; rw [h_o m hm hs, sub_self]
    have hDs : dsum N D = D n + ∑ s, D (ich n s) := by
      rw [dsum_eq, ← sum_subset (s₁ := {n.1, n.1 + 1}) (fun t ht => by
        simp only [mem_insert, mem_singleton] at ht
        exact mem_range.2 (by omega)) (fun t _ ht => ?_), sum_pair (by omega)]
      · congr 1
        · refine dat_one rfl _ fun m hm hne' => hDz m hne' fun s e => ?_
          have : m.1 = n.1 + 1 := congrArg Sigma.fst e
          omega
        · rw [dat_succ]
          refine dat_one (n := n) rfl _ fun m hm hne' => sum_eq_zero fun s _ => hDz _ (fun e => ?_) fun s' e => ?_
          · have : m.1 + 1 = n.1 := congrArg Sigma.fst e
            omega
          · have e1 : ipar (ich m s) = ipar (ich n s') := by rw [e]
            rw [ipar_ich, ipar_ich] at e1
            exact hne' (Option.some.inj e1)
      · simp only [mem_insert, mem_singleton, not_or] at ht
        refine sum_eq_zero fun v _ => hDz _ (fun e => ht.1 (congrArg Sigma.fst e)) fun s e =>
          ht.2 (congrArg Sigma.fst e)
    have hd : dsum N (fun m => π m * crraUtility (W.σ j) (cp m))
        - dsum N (fun m => π m * crraUtility (W.σ j) (ca m)) = g x - g 0 := by
      have e : dsum N (fun m => π m * crraUtility (W.σ j) (cp m))
        - dsum N (fun m => π m * crraUtility (W.σ j) (ca m)) = dsum N D := by
        rw [hD]; unfold dsum; simp only [sum_sub_distrib]
      rw [e, hDs, hg, hD]
      simp only [h_n, h_ch, sub_zero, mul_zero, add_zero, sum_sub_distrib]
      ring
    linarith
  have hd1 : HasDerivAt g (π n * (ca n ^ (-W.σ j) * (-1))
      + ∑ s, π (ich n s) * (ca (ich n s) ^ (-W.σ j) * r (ich n s))) 0 := by
    have e1 : HasDerivAt (fun x : ℝ => ca n - x) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub (ca n)
    have f1 := CompleteLoopTreeRange.crra_deriv hne (x := ca n - 0) (by simpa using hcap n)
    have f3 := (f1.comp (0 : ℝ) e1).const_mul (π n)
    have f4 : HasDerivAt (fun x => ∑ s, π (ich n s) * crraUtility (W.σ j) (ca (ich n s) + r (ich n s) * x))
        (∑ s, π (ich n s) * (ca (ich n s) ^ (-W.σ j) * r (ich n s))) 0 := by
      refine HasDerivAt.fun_sum fun s _ => ?_
      have e2 : HasDerivAt (fun x : ℝ => ca (ich n s) + r (ich n s) * x) (r (ich n s)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (r (ich n s))).const_add (ca (ich n s))
      have f2 := CompleteLoopTreeRange.crra_deriv hne (x := ca (ich n s) + r (ich n s) * 0)
        (by simpa using hcap (ich n s))
      have f5 := (f2.comp (0 : ℝ) e2).const_mul (π (ich n s))
      rwa [mul_zero, add_zero] at f5
    rw [sub_zero] at f3
    exact f3.add f4
  have h0 := hmax.hasDerivAt_eq_zero hd1
  have hb := pow_pos hβ n.1
  have e : ∑ s, π (ich n s) * (ca (ich n s) ^ (-W.σ j) * r (ich n s))
      = W.P.β j ^ n.1 * (W.P.β j * ∑ s, W.pr (ich n s) * r (ich n s) * ca (ich n s) ^ (-W.σ j)) := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    show W.P.β j ^ (n.1 + 1) * W.pr (ich n s) * _ = _
    rw [pow_succ]; ring
  rw [e] at h0
  have h1 : W.P.β j ^ n.1 * (W.P.β j * ∑ s, W.pr (ich n s) * r (ich n s) * ca (ich n s) ^ (-W.σ j)
      - W.pr n * ca n ^ (-W.σ j)) = 0 := by
    show _ = _
    have e2 : π n = W.P.β j ^ n.1 * W.pr n := rfl
    rw [e2] at h0
    linarith
  linarith [(mul_eq_zero.1 h1).resolve_left hb.ne']

end Floor

/-! ## Two outcomes with the same compute -/

section Abstract

/-- **Two paths that part keep parting (PROVED).** Two paths of capital `K`, `K'`, consumption
`C`, `C'` and returns `R`, `R'` on the tree of shocks, both with saving that is right at
the margin. More capital means a lower return, with a gap in returns whenever there
is a gap in capital. Where the second path has at least as much capital and
consumes no more, it carries on more. Consumption stays between two positive
numbers. Then the first path never consumes more where the second has at least as
much capital: if it did, some next shock would find it further ahead in consumption,
by a fixed factor, for ever. -/
theorem never_apart [Nonempty S] {σ β fl top : ℝ} (hσ : 0 < σ) (hβ : 0 < β)
    {p K K' C C' R R' : IHist S → ℝ} (hp : ∀ n, 0 < p n) (hR' : ∀ n, 0 < R' n) (hfl : 0 < fl)
    (hC : ∀ n, 0 < C n) (hC' : ∀ n, fl ≤ C' n) (htop : ∀ n, C n ≤ top)
    (E1 : ∀ n, p n * C n ^ (-σ) = β * ∑ s, p (ich n s) * R (ich n s) * C (ich n s) ^ (-σ))
    (E2 : ∀ n, p n * C' n ^ (-σ) = β * ∑ s, p (ich n s) * R' (ich n s) * C' (ich n s) ^ (-σ))
    (hT : ∀ n s, K n ≤ K' n → K (ich n s) + (C n - C' n) ≤ K' (ich n s))
    (hgap : ∀ ε > 0, ∃ g > 1, ∀ m, K m + ε ≤ K' m → g * R' m ≤ R m)
    {n : IHist S} (hK : K n ≤ K' n) : C n ≤ C' n := by
  by_contra hlt
  push Not at hlt
  have hCp : ∀ n, 0 < C' n := fun n => hfl.trans_le (hC' n)
  set q0 := C n / C' n with hq0
  have hq1 : 1 < q0 := (one_lt_div (hCp n)).2 hlt
  obtain ⟨g, hg, hgR⟩ := hgap ((q0 - 1) * fl) (mul_pos (by linarith) hfl)
  have hg0 : 0 < g := by linarith
  set g1 := g ^ (1 / σ) with hg1
  have hg1' : 1 < g1 := Real.one_lt_rpow hg (by positivity)
  have hg1p : 0 < g1 := by linarith
  have key : ∀ t : ℕ, ∃ m, K m ≤ K' m ∧ q0 * g1 ^ t * C' m ≤ C m := fun t => by
    induction t with
    | zero => exact ⟨n, hK, by rw [pow_zero, mul_one, hq0, div_mul_cancel₀ _ (hCp n).ne']⟩
    | succ t ih =>
      obtain ⟨m, hm, hq⟩ := ih
      set Q := q0 * g1 ^ t with hQ
      have hQ1 : q0 ≤ Q := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hg1'.le)
      have hQ0 : 0 < Q := by linarith
      have hsep : ∀ s, K (ich m s) + (q0 - 1) * fl ≤ K' (ich m s) := fun s => by
        have h1 := hT m s hm
        have h2 : (q0 - 1) * fl ≤ (Q - 1) * C' m :=
          mul_le_mul (by linarith) (hC' m) hfl.le (by linarith)
        linarith
      by_contra hno
      push Not at hno
      have hbad : ∀ s, C (ich m s) < Q * g1 * C' (ich m s) := fun s => by
        have := hno (ich m s) (by
          have := mul_pos (sub_pos.2 hq1) hfl
          linarith [hsep s])
        rwa [pow_succ, ← mul_assoc] at this
      -- then saving on the first path would be worth too much
      have h1 : ∀ s, Q ^ (-σ) * (p (ich m s) * R' (ich m s) * C' (ich m s) ^ (-σ))
          < p (ich m s) * R (ich m s) * C (ich m s) ^ (-σ) := fun s => by
        have h2 := Real.rpow_lt_rpow_of_neg (hC (ich m s)) (hbad s) (by linarith : -σ < 0)
        rw [Real.mul_rpow (mul_pos hQ0 hg1p).le (hCp _).le, Real.mul_rpow hQ0.le hg1p.le, hg1,
          ← Real.rpow_mul hg0.le, show 1 / σ * -σ = -1 by field_simp, Real.rpow_neg_one] at h2
        have h3 := hgR _ (hsep s)
        have x1 := Real.rpow_pos_of_pos (hCp (ich m s)) (-σ)
        have x2 := Real.rpow_pos_of_pos hQ0 (-σ)
        have x3 := Real.rpow_pos_of_pos (hC (ich m s)) (-σ)
        have h4 : R' (ich m s) * (Q ^ (-σ) * C' (ich m s) ^ (-σ))
            < R (ich m s) * C (ich m s) ^ (-σ) := by
          have h5 : Q ^ (-σ) * C' (ich m s) ^ (-σ) < g * C (ich m s) ^ (-σ) := by
            have := mul_lt_mul_of_pos_left h2 hg0
            have e : g * (Q ^ (-σ) * g⁻¹ * C' (ich m s) ^ (-σ)) = Q ^ (-σ) * C' (ich m s) ^ (-σ) := by
              field_simp
            rwa [e] at this
          calc R' (ich m s) * (Q ^ (-σ) * C' (ich m s) ^ (-σ))
              < R' (ich m s) * (g * C (ich m s) ^ (-σ)) := mul_lt_mul_of_pos_left h5 (hR' _)
            _ = g * R' (ich m s) * C (ich m s) ^ (-σ) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right h3 x3.le
        have := mul_lt_mul_of_pos_left h4 (hp (ich m s))
        linarith
      have h2 := sum_lt_sum_of_nonempty (univ_nonempty (α := S)) fun s _ => h1 s
      rw [← mul_sum] at h2
      have h3 := mul_lt_mul_of_pos_left h2 hβ
      rw [← E1 m, mul_left_comm, ← E2 m] at h3
      have h4 : C m ^ (-σ) ≤ Q ^ (-σ) * C' m ^ (-σ) := by
        rw [← Real.mul_rpow hQ0.le (hCp m).le]
        exact Real.rpow_le_rpow_of_nonpos (mul_pos hQ0 (hCp m)) hq (by linarith)
      have h5 := mul_le_mul_of_nonneg_left h4 (hp m).le
      linarith
  have hlim : Tendsto (fun t : ℕ => q0 * g1 ^ t * fl) atTop atTop :=
    ((tendsto_pow_atTop_atTop_of_one_lt hg1').const_mul_atTop (by linarith : 0 < q0)).atTop_mul_const hfl
  obtain ⟨t, ht⟩ := (hlim.eventually_gt_atTop top).exists
  obtain ⟨m, -, hm⟩ := key t
  have h1 : q0 * g1 ^ t * fl ≤ q0 * g1 ^ t * C' m :=
    mul_le_mul_of_nonneg_left (hC' m) (mul_pos (by linarith) (pow_pos hg1p t)).le
  linarith [htop m]

end Abstract

section Falls

/-- **Output for each unit of capital falls by at least the part `e` of the rise in
capital**, at any compute. -/
def Falls (m : Mkt) (e : ℝ) : Prop := ∀ C K K', 0 < C → 0 < K → K ≤ K' →
  m.Y C K' / K' ≤ m.Y C K / K * (1 - e * (1 - K / K'))

/-- A power of capital below one, for each unit of capital. -/
theorem power_falls {A t θ K K' : ℝ} (hA : 0 ≤ A) (ht : t ≤ θ) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1) (hK : 0 < K)
    (hKK : K ≤ K') : A * K' ^ t / K' ≤ A * K ^ t / K * (1 - (1 - θ) * (1 - K / K')) := by
  have hK' : 0 < K' := hK.trans_le hKK
  have hρ : 0 < K / K' := div_pos hK hK'
  have hρ1 : K / K' ≤ 1 := (div_le_one hK').2 hKK
  have e : A * K' ^ t / K' = A * K ^ t / K * (K / K') ^ (1 - t) := by
    rw [Real.rpow_sub hρ, Real.rpow_one, Real.div_rpow hK.le hK'.le]
    have := Real.rpow_pos_of_pos hK t
    have := Real.rpow_pos_of_pos hK' t
    field_simp
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (mul_nonneg hA (Real.rpow_nonneg hK.le _)) hK.le)
  have h1 : (K / K') ^ (1 - t) ≤ (K / K') ^ (1 - θ) :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)
  have h2 := _root_.rpow_one_add_le_one_add_mul_self (s := K / K' - 1) (by linarith)
    (p := 1 - θ) (by linarith) (by linarith)
  rw [add_sub_cancel] at h2
  linarith

omit [DecidableEq I] in
/-- The core's technology with fixed labour: output for each unit of capital falls by at
least `1 - α / (1 - γ)`. -/
theorem fixedL_falls [DecidableEq J] {P : CanonicalPrimitives I κ J} (hP : Regular P)
    (hag : P.α + P.γ < 1) : Falls (fixedL P) (1 - CompleteLoopJoins.theta P) := by
  intro C K K' hC hK hKK
  have hK' : 0 < K' := hK.trans_le hKK
  have h1 : 0 < 1 - P.γ := by linarith [hP.γ_lt_one]
  have hθ0 := (CompleteLoopJoins.theta_pos hP).le
  have hθ1 : CompleteLoopJoins.theta P ≤ 1 := by
    unfold CompleteLoopJoins.theta; rw [div_le_one h1]; linarith
  have hαθ : P.α ≤ CompleteLoopJoins.theta P := by
    unfold CompleteLoopJoins.theta; rw [le_div_iff₀ h1]
    linarith [mul_pos hP.α_pos hP.γ_pos]
  have hb : ∀ K, bse P K = P.A * P.Lbar ^ (1 - P.α - P.γ) * K ^ P.α := fun K => by
    unfold bse FirmOptimalComputeDemand.base; ring
  set B := P.A * P.Lbar ^ (1 - P.α - P.γ) * C ^ P.γ with hB
  have hB0 : 0 ≤ B := mul_nonneg (mul_pos hP.A_pos (Real.rpow_pos_of_pos hP.Lbar_pos _)).le
    (Real.rpow_nonneg hC.le _)
  have e : ∀ {K}, 0 < K → (fixedL P).Y C K
      = min (CompleteLoopJoins.Atil P * K ^ CompleteLoopJoins.theta P) (B * K ^ P.α) := fun {K} hK => by
    show min (outY P K) (bse P K * C ^ P.γ) = _
    rw [CompleteLoopJoins.outY_power hP hK, hb, hB]; congr 1; ring
  have hfac : 0 ≤ 1 - (1 - CompleteLoopJoins.theta P) * (1 - K / K') := by
    have h2 : 0 ≤ K / K' := (div_pos hK hK').le
    have h3 : K / K' ≤ 1 := (div_le_one hK').2 hKK
    nlinarith
  rw [show 1 - (1 - CompleteLoopJoins.theta P) * (1 - K / K')
    = 1 - (1 - CompleteLoopJoins.theta P) * (1 - K / K') from rfl, e hK, e hK']
  rcases min_choice (CompleteLoopJoins.Atil P * K ^ CompleteLoopJoins.theta P) (B * K ^ P.α) with h | h
  · rw [h]
    exact (div_le_div_of_nonneg_right (min_le_left _ _) hK'.le).trans
      (power_falls (CompleteLoopJoins.Atil_pos hP).le le_rfl hθ0 hθ1 hK hKK)
  · rw [h]
    exact (div_le_div_of_nonneg_right (min_le_right _ _) hK'.le).trans
      (power_falls hB0 hαθ hθ0 hθ1 hK hKK)

/-- Rent does not fall when capital rises. -/
theorem rent_mono {m : Mkt} (H : MktReg m) {C K K' : ℝ} (hC : 0 < C) (hK : 0 < K) (hKK : K ≤ K') :
    m.rn C K ≤ m.rn C K' := by
  have hK' : 0 < K' := hK.trans_le hKK
  by_cases h : C < m.D K
  · have h1 := H.D_mono hK hKK
    rw [H.rn_eq hC hK, H.rn_eq hC hK', min_eq_right h.le, min_eq_right (h.le.trans h1)]
    have := mul_le_mul_of_nonneg_left (H.Y_mono hC le_rfl hK hKK) H.γ_pos.le
    linarith
  · have h1 : m.rn C K ≤ 0 := not_lt.1 fun h2 => h ((H.rn_pos_iff hC hK).1 h2)
    exact h1.trans (H.rn_nonneg hC hK')

/-- **More capital, a lower return (PROVED)**, at the same compute, levy, split and
investment `i`. The rent is paid to claims, so the return is more than output at the
margin. It still falls when the part `e` by which output for each unit of capital
falls is large enough next to compute's share. `t` is capital's part of the levy. -/
theorem return_falls {m : Mkt} (H : MktReg m) {e : ℝ} (he : Falls m e) {C K K' t i : ℝ} (hC : 0 < C)
    (hK : 0 < K) (hKK : K ≤ K') (ht : t ≤ m.α) (hi0 : i ≤ m.rn C K) :
    ((m.α - t) * m.Y C K' + (m.rn C K' - i)) / K'
        + m.Y C K / K * (1 - K / K') * ((m.α + m.γ - t) * e - m.γ)
      ≤ ((m.α - t) * m.Y C K + (m.rn C K - i)) / K := by
  have hK' : 0 < K' := hK.trans_le hKK
  have h1 := he C K K' hC hK hKK
  have hD := min_le_min_right C (H.D_mono hK hKK)
  have huD := mul_le_mul_of_nonneg_left hD H.uc_pos.le
  rw [H.rn_eq hC hK] at hi0 ⊢
  rw [H.rn_eq hC hK']
  set x := m.Y C K / K with hx
  set y := m.Y C K' / K' with hy
  have ex : m.Y C K = x * K := (div_mul_cancel₀ _ hK.ne').symm
  have ey : m.Y C K' = y * K' := (div_mul_cancel₀ _ hK'.ne').symm
  set ρ := K / K' with hρ
  have eK : K = ρ * K' := (div_mul_cancel₀ _ hK'.ne').symm
  have hρ1 : ρ ≤ 1 := (div_le_one hK').2 hKK
  have hρ0 : 0 < ρ := div_pos hK hK'
  set u := m.uc * min (m.D K) C with hu
  set u' := m.uc * min (m.D K') C with hu'
  rw [ex] at hi0 ⊢
  rw [ey]
  have hA : 0 ≤ m.α + m.γ - t := by linarith [H.γ_pos]
  -- what the return pays, less running compute and investment
  have e1 : ((m.α - t) * (y * K') + (m.γ * (y * K') - u' - i)) / K'
      = (m.α + m.γ - t) * y - (u' + i) / K' := by field_simp; ring
  have e2 : ((m.α - t) * (x * K) + (m.γ * (x * K) - u - i)) / K
      = (m.α + m.γ - t) * x - (u + i) / K := by field_simp; ring
  rw [e1, e2]
  have h2 := mul_le_mul_of_nonneg_left h1 hA
  have h3 : (u + i) / K' ≤ (u' + i) / K' := div_le_div_of_nonneg_right (by linarith) hK'.le
  have h4 : (u + i) / K - (u + i) / K' ≤ m.γ * x * (1 - ρ) := by
    have e3 : (u + i) / K - (u + i) / K' = (u + i) / K * (1 - ρ) := by
      rw [hρ]; field_simp
    rw [e3]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    rw [div_le_iff₀ hK]; linarith
  linarith

end Falls

section Same

variable {W : VInf S I κ J} {lbar c : ℝ} {k : ℕ}

/-- An outcome that stays in a band: capital between `m1` and `M`, capacity at least `c1`. The
existence theorem gives one. -/
structure Banded (W : VInf S I κ J) (c m1 M c1 : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ) :
    Prop where
  votes : W.VoteEq c z a
  links : ∀ n, NodeLinks (W.full c) z a n
  K_low : ∀ n, m1 ≤ kN (W.full c) plain z n
  K_top : ∀ n, kN (W.full c) plain z n ≤ M
  C_low : ∀ n, c1 ≤ cap (W.full c) z n

/-- What all households consume at a node, net of the cost of work. -/
noncomputable def totC (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S)) (n : IHist S) : ℝ :=
  capI (W.full c) plain z n + wgN (W.full c) plain z n - z n 0

/-- When households are in proportion, each consumes its part of the whole. -/
theorem part_of_total [W.Plain] [Nonempty S] (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hA : InProportion W.toVData) {z : Plan (IHist S)} {a : I → IHist S → ℝ} (h : W.VoteEq c z a)
    (hK : ∀ n, 0 < kN (W.full c) plain z n) (j : I) (n : IHist S) :
    cN (W.house c) (W.r c z) (W.y c z) j (a j) n = W.ℓ j * totC W c z n ∧ a j n = W.ℓ j * z n 0 := by
  obtain ⟨D, lam, kap, pr, rfl⟩ := VInf.Plain.out W
  set W : VInf S I κ J := { D with lam := lam, kap := kap, pr := pr }
  have e : a j n = W.ℓ j * z n 0 := by
    have h1 := alike_share b ho hA h (ich n (Classical.arbitrary S)) j
    have hp : (itree S).par (ich n (Classical.arbitrary S)) = some n := ipar_ich n _
    have h2 : ain (W.house c) j (a j) (ich n (Classical.arbitrary S)) = a j n := by
      unfold ain
      have : (W.house c).tr.par (ich n (Classical.arbitrary S)) = some n := hp
      rw [this]
    have h3 : kN (W.full c) plain z (ich n (Classical.arbitrary S)) = z n 0 := by
      unfold kN
      have : (W.full c).tr.par (ich n (Classical.arbitrary S)) = some n := hp
      rw [this]; rfl
    rwa [h2, h3] at h1
  refine ⟨?_, e⟩
  unfold cN totC
  rw [alike_share b ho hA h n j, e]
  show capI (W.full c) plain z n / kN (W.full c) plain z n * _ + W.ℓ j * wgN (W.full c) plain z n - _ = _
  have := (hK n).ne'
  field_simp

/-- **One path of compute, one outcome, also when compute is short (PROVED).** Households are
in proportion, of any sizes. Financing is open at every node. Shocks may be real.
Compute may be short at some nodes or at all of them, may wear out, and may be
built. Output for each unit of capital falls by at least `e` of the rise in capital,
and `(α + γ - t) e > γ` for capital's largest part `t` of the levy, so that a
return with the rent in it still falls. Take two outcomes with one floor on compute that
stay in one band and keep the accounts of the loop, with the same split and the same
compute at every node. Then they have the same claims,
the same capital and the same consumption at every node. The voted share of investment
is left out: two shares can build the same compute. -/
theorem same_compute_same_outcome [W.Plain] [Nonempty S] [Nonempty I] (b : VoteBase W.toVData lbar)
    (ho : InfOK W lbar k) (hk : ∀ n, W.kap n = 1) (hA : InProportion W.toVData) {e : ℝ}
    (he0 : 0 ≤ e) (he : Falls W.prod e) (hbig : W.prod.γ < (W.prod.α + W.prod.γ - W.thi * lbar) * e)
    {m1 M c1 : ℝ} (hm1 : 0 < m1) (hc1 : 0 < c1) {z z' : Plan (IHist S)} {a a' : I → IHist S → ℝ}
    (h : Banded W c m1 M c1 z a) (h' : Banded W c m1 M c1 z' a') (hs : ∀ n, z n 2 = z' n 2)
    (hcap : ∀ n, z n 1 = z' n 1) :
    a = a' ∧ (∀ n, z n 0 = z' n 0) ∧ ∀ j n, cN (W.house c) (W.r c z) (W.y c z) j (a j) n
        = cN (W.house c) (W.r c z') (W.y c z') j (a' j) n := by
  obtain ⟨D, lam, kap, pr, rfl⟩ := VInf.Plain.out W
  set W : VInf S I κ J := { D with lam := lam, kap := kap, pr := pr }
  obtain ⟨j⟩ := ‹Nonempty I›
  have hℓ : 0 < W.ℓ j := (b.able j).elim id fun h => by rwa [hA.own j] at h
  have hM : 0 < M := hm1.trans_le ((h.K_low ⟨0, Fin.elim0⟩).trans (h.K_top _))
  have hCe : ∀ n, cap (W.full c) z' n = cap (W.full c) z n := fun n => by
    unfold cap; rcases (W.full c).tr.par n with _ | m
    · rfl
    · exact (hcap m).symm
  -- facts about one of them
  have fact : ∀ {z : Plan (IHist S)} {a : I → IHist S → ℝ}, Banded W c m1 M c1 z a →
      (∀ n, 0 < kN (W.full c) plain z n) ∧ (∀ n, 0 < cap (W.full c) z n) ∧
      (∀ n, 0 < W.r c z n) ∧
      (∀ n, W.r c z n ≤ (W.prod.α + W.prod.γ) * W.prod.top M / m1 + 1) ∧
      (∀ n, (W.prod.ω - (1 - W.tlo) * lbar) * W.prod.Y c1 m1 * (1 - W.P.β j) ^ (1 / (W.σ j - 1))
        ≤ totC W c z n) ∧
      (∀ n, totC W c z n ≤ W.prod.top M + M) ∧
      (∀ n, W.pr n * totC W c z n ^ (-W.σ j) = W.P.β j * ∑ s, W.pr (ich n s) * W.r c z (ich n s)
        * totC W c z (ich n s) ^ (-W.σ j)) := by
    intro z a h
    have hK : ∀ n, 0 < kN (W.full c) plain z n := fun n => hm1.trans_le (h.K_low n)
    have hC : ∀ n, 0 < cap (W.full c) z n := fun n => hc1.trans_le (h.C_low n)
    have hδ : 0 < 1 - W.P.δ := by linarith [b.δ_lt_one]
    have hr : ∀ n, 0 < W.r c z n := fun n =>
      hδ.trans_le (CompleteLoopGroupExit.return_left b (h.links n))
    have hp := part_of_total b ho hA h.votes hK
    have hY1 : 0 < W.prod.Y c1 m1 := b.mreg.Y_pos hc1 hm1
    have hω : 0 < W.prod.ω - (1 - W.tlo) * lbar := by linarith [b.wage_ok]
    have hYlo : ∀ n, W.prod.Y c1 m1 ≤ yN (W.full c) plain z n := fun n =>
      b.mreg.Y_mono hc1 (h.C_low n) hm1 (h.K_low n)
    have hYtop : ∀ n, yN (W.full c) plain z n ≤ W.prod.top M := fun n =>
      (b.mreg.Y_le_top (hC n) (hK n)).trans (b.mreg.top_mono (hK n) (h.K_top n))
    have hlev : ∀ n, (1 - z n 2) * W.lam n ≤ (1 - W.tlo) * lbar := fun n =>
      mul_le_mul (by linarith [(h.votes.split_mem n).1]) (ho.lam_le n) (ho.lam_nonneg n)
        (by linarith [b.tlo_le, b.thi_le_one])
    have hw : ∀ n, W.ℓ j * ((W.prod.ω - (1 - W.tlo) * lbar) * W.prod.Y c1 m1) ≤ W.y c z j n := fun n => by
      show _ ≤ W.ℓ j * ((W.prod.ω - (1 - z n 2) * W.lam n) * yN (W.full c) plain z n)
      exact mul_le_mul_of_nonneg_left (mul_le_mul (by linarith [hlev n]) (hYlo n) hY1.le
        (by linarith [hlev n])) hℓ.le
    have hz : ∀ n, 0 < z n 0 := fun n => by
      have h1 := hK (ich n (Classical.arbitrary S))
      have hp : (W.full c).tr.par (ich n (Classical.arbitrary S)) = some n := ipar_ich n _
      unfold kN at h1
      rw [hp] at h1; exact h1
    refine ⟨hK, hC, hr, fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_⟩
    · show capI (W.full c) plain z n / kN (W.full c) plain z n ≤ _
      rw [div_le_iff₀ (hK n)]
      have g1 : rnN (W.full c) plain z n ≤ W.prod.γ * yN (W.full c) plain z n :=
        CompleteLoopVoteMarket.rn_le b.mreg (hC n) (hK n)
      have g2 := (h.links n).capacity.1
      have g3 : 0 ≤ z n 2 * W.lam n := mul_nonneg (b.tlo_nonneg.trans (h.votes.split_mem n).1)
        (ho.lam_nonneg n)
      have hY0 := hY1.le.trans (hYlo n)
      have g4 : (W.prod.α - z n 2 * W.lam n) * yN (W.full c) plain z n
          ≤ W.prod.α * yN (W.full c) plain z n := mul_le_mul_of_nonneg_right (by linarith) hY0
      have hαγ : 0 < W.prod.α + W.prod.γ := add_pos b.mreg.α_pos b.mreg.γ_pos
      have g5 := mul_le_mul_of_nonneg_left (hYtop n) hαγ.le
      have hT0 : 0 ≤ (W.prod.α + W.prod.γ) * W.prod.top M / m1 :=
        div_nonneg (mul_nonneg hαγ.le (hY0.trans (hYtop n))) hm1.le
      have g6 : (W.prod.α + W.prod.γ) * W.prod.top M
          ≤ (W.prod.α + W.prod.γ) * W.prod.top M / m1 * kN (W.full c) plain z n := by
        calc _ = (W.prod.α + W.prod.γ) * W.prod.top M / m1 * m1 := (div_mul_cancel₀ _ hm1.ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (h.K_low n) hT0
      have g7 : 0 ≤ W.P.δ * kN (W.full c) plain z n := mul_nonneg b.δ_pos.le (hK n).le
      have e : capI (W.full c) plain z n = (W.prod.α - z n 2 * W.lam n) * yN (W.full c) plain z n
        + (rnN (W.full c) plain z n - iN (W.full c) plain z n)
        + (1 - W.P.δ) * kN (W.full c) plain z n := rfl
      rw [e]
      linarith
    · have h1 := even_floor b ho h.votes (fun n => (hr n).le) (mul_pos hℓ (mul_pos hω hY1)) hw n
      rw [(hp j n).1, mul_assoc] at h1
      exact le_of_mul_le_mul_left h1 hℓ
    · have g1 := goods_gap (V := W.full c) (z := z) (a := a) b (h.links n).owned.2 (hK n) (hC n)
      have g2 := fun i => (hp i n).1
      have g3 : totC W c z n = ∑ i, cons (W.full c) z a i n := by
        have : ∀ i, cons (W.full c) z a i n = W.ℓ i * totC W c z n := g2
        rw [sum_congr rfl fun i _ => this i, ← sum_mul, b.ℓ_sum, one_mul]
      have g4 : ∑ i, cons (W.full c) z a i n ≤ ∑ i, eats (W.full c) z a i n :=
        sum_le_sum fun i _ => le_add_of_nonneg_right (b.work_nonneg i _ _ (hC n) (hK n))
      have g5 := (h.links n).goods
      have g6 := (h.links n).capacity.1
      have g7 := hYtop n
      have g8 : 0 ≤ (W.full c).lam n * yN (W.full c) plain z n :=
        mul_nonneg (ho.lam_nonneg n) (hY1.le.trans (hYlo n))
      have g9 : 0 ≤ (W.full c).prod.uc * min ((W.full c).prod.D (kN (W.full c) plain z n))
          (cap (W.full c) z n) :=
        mul_nonneg b.mreg.uc_pos.le (le_min (b.mreg.D_pos (hK n)).le (hC n).le)
      have g10 : (1 - (W.full c).P.δ) * kN (W.full c) plain z n ≤ M := by
        have h1 := mul_nonneg b.δ_pos.le (hK n).le
        have h2 := h.K_top n
        show (1 - W.P.δ) * _ ≤ _
        linarith
      have g11 := hz n
      rw [g3]
      linarith
    · have haj : 0 < a j n := by rw [(hp j n).2]; exact mul_pos hℓ (hz n)
      have h1 := euler_tree b hk h.votes haj
      simp only [(hp j _).1] at h1
      have hpos : ∀ n, 0 ≤ totC W c z n := fun n => by
        have h2 := h.votes.pos j n
        rw [(hp j n).1] at h2
        exact (pos_of_mul_pos_right h2 hℓ.le).le
      simp only [Real.mul_rpow hℓ.le (hpos _)] at h1
      have hx := Real.rpow_pos_of_pos hℓ (-W.σ j)
      have e : ∑ s, W.pr (ich n s) * W.r c z (ich n s) * (W.ℓ j ^ (-W.σ j) * totC W c z (ich n s) ^ (-W.σ j))
          = W.ℓ j ^ (-W.σ j) * ∑ s, W.pr (ich n s) * W.r c z (ich n s) * totC W c z (ich n s) ^ (-W.σ j) := by
        rw [mul_sum]; exact sum_congr rfl fun s _ => by ring
      rw [e] at h1
      exact mul_left_cancel₀ hx.ne' (by linarith)
  -- investment and rent
  have hi : ∀ n, iN (W.full c) plain z' n = iN (W.full c) plain z n := fun n => by
    have g1 := h.votes.build n
    have g2 := h'.votes.build n
    unfold capOut at g1 g2
    rw [ite_eq_left (inner_full n)] at g1 g2
    rw [← hcap, g1, hCe] at g2
    have g3 := add_left_cancel g2
    exact ((div_left_inj' (show (W.full c).bc ≠ 0 from b.bc_pos.ne')).1 g3).symm
  -- the comparison, for either order of the two
  have cmp : ∀ {z z' : Plan (IHist S)} {a a' : I → IHist S → ℝ}, Banded W c m1 M c1 z a →
      Banded W c m1 M c1 z' a' → (∀ n, z n 2 = z' n 2) →
      (∀ n, cap (W.full c) z' n = cap (W.full c) z n) →
      (∀ n, iN (W.full c) plain z' n = iN (W.full c) plain z n) → ∀ n,
      kN (W.full c) plain z n ≤ kN (W.full c) plain z' n →
      totC W c z n ≤ totC W c z' n := by
    intro z z' a a' h h' hs hCe hi n hKn
    obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := fact h
    obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := fact h'
    have hY1 : 0 < W.prod.Y c1 m1 := b.mreg.Y_pos hc1 hm1
    have hω : 0 < W.prod.ω - (1 - W.tlo) * lbar := by linarith [b.wage_ok]
    have hfl : 0 < (W.prod.ω - (1 - W.tlo) * lbar) * W.prod.Y c1 m1
        * (1 - W.P.β j) ^ (1 / (W.σ j - 1)) :=
      mul_pos (mul_pos hω hY1) (Real.rpow_pos_of_pos (by linarith [b.β_lt_one j]) _)
    have hσ : 0 < W.σ j := by linarith [b.σ_gt_one j]
    refine never_apart hσ (b.reg.β_pos j) ho.pr_pos q3 hfl (fun n => hfl.trans_le (p5 n)) q5 p6 p7 q7
      (fun n s hKn => ?_) (fun ε hε => ?_) hKn
    · -- more capital leaves more to carry on
      have e1 : ∀ z : Plan (IHist S), kN (W.full c) plain z (ich n s) = z n 0 := fun z => by
        unfold kN
        have hp : (W.full c).tr.par (ich n s) = some n := ipar_ich n s
        rw [hp]; rfl
      rw [e1, e1]
      have g1 : yN (W.full c) plain z n ≤ yN (W.full c) plain z' n := by
        unfold yN; rw [hCe]; exact b.mreg.Y_mono (p2 n) le_rfl (p1 n) hKn
      have g2 : rnN (W.full c) plain z n ≤ rnN (W.full c) plain z' n := by
        unfold rnN; rw [hCe]; exact rent_mono b.mreg (p2 n) (p1 n) hKn
      have g3 := (h.links n).covers.1.le
      have hY0 : 0 < yN (W.full c) plain z n := b.mreg.Y_pos (p2 n) (p1 n)
      have g4 : 0 ≤ W.prod.ω - (1 - z n 2) * W.lam n :=
        (pos_of_mul_pos_left (h.links n).covers.2 hY0.le).le
      have g5 : (W.prod.α - z n 2 * W.lam n) * yN (W.full c) plain z n
          ≤ (W.prod.α - z n 2 * W.lam n) * yN (W.full c) plain z' n := mul_le_mul_of_nonneg_left g1 g3
      have g6 := mul_le_mul_of_nonneg_left g1 g4
      have g7 := mul_le_mul_of_nonneg_left hKn (by linarith [b.δ_lt_one] : 0 ≤ 1 - W.P.δ)
      have t1 : totC W c z n = (W.prod.α - z n 2 * W.lam n) * yN (W.full c) plain z n
          + (rnN (W.full c) plain z n - iN (W.full c) plain z n)
          + (1 - W.P.δ) * kN (W.full c) plain z n
          + (W.prod.ω - (1 - z n 2) * W.lam n) * yN (W.full c) plain z n - z n 0 := rfl
      have t2 : totC W c z' n = (W.prod.α - z' n 2 * W.lam n) * yN (W.full c) plain z' n
          + (rnN (W.full c) plain z' n - iN (W.full c) plain z' n)
          + (1 - W.P.δ) * kN (W.full c) plain z' n
          + (W.prod.ω - (1 - z' n 2) * W.lam n) * yN (W.full c) plain z' n - z' n 0 := rfl
      rw [t1, t2, ← hs, hi]
      linarith
    · -- a gap in capital is a gap in returns
      set Rt := (W.prod.α + W.prod.γ) * W.prod.top M / m1 + 1 with hRt
      have hRt0 : 0 < Rt := (q3 n).trans_le (q4 n)
      set d := (W.prod.α + W.prod.γ - W.thi * lbar) * e - W.prod.γ with hd
      have hd0 : 0 < d := by linarith
      set κ0 := W.prod.Y c1 m1 / M * (ε / M) * d with hκ0
      have hκ : 0 < κ0 := mul_pos (mul_pos (div_pos hY1 hM) (div_pos hε hM)) hd0
      refine ⟨1 + κ0 / Rt, by linarith [div_pos hκ hRt0], fun m hm => ?_⟩
      have hKm : kN (W.full c) plain z m ≤ kN (W.full c) plain z' m := by linarith
      have hlev : z m 2 * W.lam m ≤ W.thi * lbar :=
        mul_le_mul (h.votes.split_mem m).2 (ho.lam_le m) (ho.lam_nonneg m)
          (b.tlo_nonneg.trans b.tlo_le)
      have g1 := return_falls b.mreg he (t := z m 2 * W.lam m) (i := iN (W.full c) plain z m)
        (p2 m) (p1 m) hKm (by linarith [b.cap_ok]) (h.links m).capacity.2.1
      have r1 : W.r c z m = ((W.prod.α - z m 2 * W.lam m) * W.prod.Y (cap (W.full c) z m)
          (kN (W.full c) plain z m) + (W.prod.rn (cap (W.full c) z m) (kN (W.full c) plain z m)
          - iN (W.full c) plain z m)) / kN (W.full c) plain z m + (1 - W.P.δ) := by
        show capI (W.full c) plain z m / _ = _
        have := (p1 m).ne'
        have e : capI (W.full c) plain z m = (W.prod.α - z m 2 * W.lam m) * W.prod.Y (cap (W.full c) z m)
          (kN (W.full c) plain z m) + (W.prod.rn (cap (W.full c) z m) (kN (W.full c) plain z m)
          - iN (W.full c) plain z m) + (1 - W.P.δ) * kN (W.full c) plain z m := rfl
        rw [e]; field_simp
      have r2 : W.r c z' m = ((W.prod.α - z m 2 * W.lam m) * W.prod.Y (cap (W.full c) z m)
          (kN (W.full c) plain z' m) + (W.prod.rn (cap (W.full c) z m) (kN (W.full c) plain z' m)
          - iN (W.full c) plain z m)) / kN (W.full c) plain z' m + (1 - W.P.δ) := by
        show capI (W.full c) plain z' m / _ = _
        have := (q1 m).ne'
        have e : capI (W.full c) plain z' m = (W.prod.α - z' m 2 * W.lam m) * W.prod.Y (cap (W.full c) z' m)
          (kN (W.full c) plain z' m) + (W.prod.rn (cap (W.full c) z' m) (kN (W.full c) plain z' m)
          - iN (W.full c) plain z' m) + (1 - W.P.δ) * kN (W.full c) plain z' m := rfl
        rw [e, ← hs, hCe, hi]; field_simp
      have g2 : κ0 ≤ W.prod.Y (cap (W.full c) z m) (kN (W.full c) plain z m) / kN (W.full c) plain z m
          * (1 - kN (W.full c) plain z m / kN (W.full c) plain z' m)
          * ((W.prod.α + W.prod.γ - z m 2 * W.lam m) * e - W.prod.γ) := by
        have x1 : W.prod.Y c1 m1 / M ≤ W.prod.Y (cap (W.full c) z m) (kN (W.full c) plain z m)
            / kN (W.full c) plain z m :=
          div_le_div₀ (b.mreg.Y_pos (p2 m) (p1 m)).le (b.mreg.Y_mono hc1 (h.C_low m) hm1 (h.K_low m))
            (p1 m) (h.K_top m)
        have x2 : ε / M ≤ 1 - kN (W.full c) plain z m / kN (W.full c) plain z' m := by
          have e : 1 - kN (W.full c) plain z m / kN (W.full c) plain z' m
              = (kN (W.full c) plain z' m - kN (W.full c) plain z m) / kN (W.full c) plain z' m := by
            have := (q1 m).ne'
            field_simp
          rw [e]
          exact div_le_div₀ (by linarith) (by linarith) (q1 m) (h'.K_top m)
        have x3 : d ≤ (W.prod.α + W.prod.γ - z m 2 * W.lam m) * e - W.prod.γ := by
          have := mul_le_mul_of_nonneg_right (show W.prod.α + W.prod.γ - W.thi * lbar
            ≤ W.prod.α + W.prod.γ - z m 2 * W.lam m by linarith) he0
          linarith
        have y1 := div_pos hY1 hM
        have y2 := div_pos hε hM
        exact mul_le_mul (mul_le_mul x1 x2 y2.le (y1.le.trans x1)) x3 hd0.le
          (mul_nonneg (y1.le.trans x1) (y2.le.trans x2))
      have g3 : W.r c z' m + κ0 ≤ W.r c z m := by rw [r1, r2]; linarith
      have g4 : κ0 / Rt * W.r c z' m ≤ κ0 := by
        calc _ ≤ κ0 / Rt * Rt := mul_le_mul_of_nonneg_left (q4 m) (div_pos hκ hRt0).le
          _ = κ0 := div_mul_cancel₀ _ hRt0.ne'
      linarith
  -- so they never part
  have hz : ∀ n, kN (W.full c) plain z n = kN (W.full c) plain z' n → z n 0 = z' n 0 := fun n hKn => by
    have h1 := le_antisymm (cmp h h' hs hCe hi n hKn.le)
      (cmp h' h (fun n => (hs n).symm) (fun n => (hCe n).symm) (fun n => (hi n).symm) n hKn.ge)
    have e1 : yN (W.full c) plain z' n = yN (W.full c) plain z n := by unfold yN; rw [hCe, hKn]
    have e2 : rnN (W.full c) plain z' n = rnN (W.full c) plain z n := by unfold rnN; rw [hCe, hKn]
    unfold totC capI wgN at h1
    rw [e1, e2, hi, ← hs, hKn] at h1
    linarith
  have hall : ∀ n, kN (W.full c) plain z n = kN (W.full c) plain z' n := by
    refine fun n => (itree S).induction
      (fun n => kN (W.full c) plain z n = kN (W.full c) plain z' n) (fun n hn => ?_)
      (fun n m hn ih => ?_) n
    · have hn' : (W.full c).tr.par n = none := hn
      unfold kN; rw [hn']
    · have hn' : (W.full c).tr.par n = some m := hn
      have := hz m ih
      unfold kN; rw [hn']; exact this
  have hz0 := fun n => hz n (hall n)
  have ha : ∀ i n, a i n = a' i n := fun i n => by
    rw [(part_of_total b ho hA h.votes (fact h).1 i n).2,
      (part_of_total b ho hA h'.votes (fact h').1 i n).2, hz0]
  refine ⟨funext fun i => funext (ha i), hz0, fun i n => ?_⟩
  rw [(part_of_total b ho hA h.votes (fact h).1 i n).1,
    (part_of_total b ho hA h'.votes (fact h').1 i n).1,
    le_antisymm (cmp h h' hs hCe hi n (hall n).le)
      (cmp h' h (fun n => (hs n).symm) (fun n => (hCe n).symm) (fun n => (hi n).symm) n (hall n).ge)]

end Same

/-! ## Witnesses at yearly numbers -/

section Example

open CompleteLoopTreeRangeWitness CompleteLoopCapitalRange InstitutionalAccessControl
  CompleteLoopRepairRisk CompleteLoopRepairLedger CompleteLoopRepairInfinite CompleteLoopVoteTreeJoin
  CompleteLoopVoteTight CompleteLoopRepairTree

/-- One vote for each household, and more than half to carry a change. -/
noncomputable def headRule (I : Type*) [Fintype I] [DecidableEq I] : VotingRulesOnMenu.VotingRule I where
  weights := fun _ _ => 1
  quota := 1 / 2
  weights_nonneg := fun _ _ _ => zero_le_one

/-- Two workers who start with nothing and two owners who never work. The first owner has
patience `0.94` and the second `0.90`. Each household has one vote. -/
noncomputable def evenD : VData (Fin 4) (Fin 1) (Fin 1) :=
  { fourD with x0 := ![0, 0, 1 / 2, 1 / 2], ℓ := ![1 / 2, 1 / 2, 0, 0], rule := headRule (Fin 4) }

theorem evenD_base : VoteBase evenD (1 / 50) :=
  { fourD_base with
    ℓ_nonneg := fun j => by fin_cases j <;> norm_num [evenD]
    ℓ_sum := by simp [evenD, Fin.sum_univ_four]; norm_num
    x0_nonneg := fun j => by fin_cases j <;> norm_num [evenD]
    x0_sum := by simp [evenD, Fin.sum_univ_four]; norm_num
    able := fun j => by fin_cases j <;> norm_num [evenD]
    quota := le_rfl
    weights_cont := fun _ => continuous_const }

theorem even_means (j : Fin 4) :
    0 < evenD.ℓ j ∨ evenD.P.β j * (1 - evenD.P.δ) ^ (1 - evenD.σ j) < 1 := by
  fin_cases j
  · left; norm_num [evenD]
  · left; norm_num [evenD]
  · exact Or.inr ((four_means 2).resolve_left (by norm_num [fourD]))
  · exact Or.inr ((four_means 3).resolve_left (by norm_num [fourD]))

/-- The four households with real shocks and the tight levy: a cut comes with chance `1/4`
after every history, and a cut closes financing for a date. -/
noncomputable def evenW : VInf Bool (Fin 4) (Fin 1) (Fin 1) :=
  onTree shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP
    evenD (1 / 10000)

instance : evenW.Plain := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem evenW_ok : InfOK evenW (1 / 50) 1 := by
  have h := (twinRisk_ok one_pos).2
  exact ⟨h.lam_nonneg, h.lam_le, h.open_or, h.rows, h.pr_pos, h.pr_root, h.pr_sum⟩

/-- **Witness: workers or owners, any split of the levy (PROVED).** Two workers who start with
nothing, and two owners who never work and differ in patience, with one vote each.
Shocks are real, financing closes after a cut, and compute wears out. For every part
`τ` of the levy from none to all there is a vote equilibrium in which that part falls on
claims at every node. It is one economy: the floor on compute and the band are the same
for every `τ`. The workers, owners, shocks and levy are those of `evenD` and `evenW`. -/
theorem even_witness : ∃ m0 M c ch : ℝ, 0 < m0 ∧ 0 < c ∧ ∀ τ ∈ Set.Icc (0 : ℝ) 1,
    ∃ (z : Plan (IHist Bool)) (a : Fin 4 → IHist Bool → ℝ), evenW.VoteEq c z a ∧ (∀ n, z n 2 = τ) ∧
      (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ ∀ n, c ≤ z n 1 ∧ z n 1 ≤ ch := by
  have h2 : ∀ L : Finset (Fin 4), L.card ≤ 2 → ∀ x : Fin 4 → ℝ,
      ¬ VotingPower.Decisive (evenW.rule.weights x) evenW.rule.quota L := fun L hL x hd => by
    have h1 : 1 / 2 * ∑ _j : Fin 4, (1 : ℝ) < ∑ _j ∈ L, (1 : ℝ) := hd
    rw [sum_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at h1
    have h3 : (L.card : ℝ) ≤ 2 := by exact_mod_cast hL
    norm_num at h1
    linarith
  have hw : ∀ j, 0 < evenW.ℓ j → j = 0 ∨ j = 1 := fun j hj => by
    have h1 : 0 < (![1 / 2, 1 / 2, 0, 0] : Fin 4 → ℝ) j := hj
    fin_cases j <;> simp at h1 ⊢
  have hn : ∀ j, evenW.ℓ j = 0 → j = 2 ∨ j = 3 := fun j hj => by
    have h1 : (![1 / 2, 1 / 2, 0, 0] : Fin 4 → ℝ) j = 0 := hj
    fin_cases j <;> simp at h1 ⊢
  refine even_vote_many (W := evenW) evenD_base evenW_ok even_means (fun i j hi hj => ?_)
    (fun x => h2 _ ?_ x) (fun x => h2 _ ?_ x)
  · rcases hw i hi with rfl | rfl <;> rcases hw j hj with rfl | rfl <;>
      refine ⟨?_, rfl, ?_⟩ <;> simp [evenW, onTree, evenD, fourD, fourP]
  · refine (card_le_card (t := {0, 1}) fun j hj => ?_).trans (by decide)
    have := hw j (mem_filter.1 hj).2
    simpa using this
  · refine (card_le_card (t := {2, 3}) fun j hj => ?_).trans (by decide)
    have := hn j (mem_filter.1 hj).2
    simpa using this

/-- Two households of different sizes, with three quarters and one quarter of all labour
and of all claims. The levy is split evenly and that is not voted on. Compute is a
quarter of a unit at the start and loses a fifth a year. -/
noncomputable def sizesD : VData (Fin 2) (Fin 1) (Fin 1) :=
  { twinD (1 / 4) (1 / 2) (1 / 2) (1 / 5) with x0 := ![3 / 4, 1 / 4], ℓ := ![3 / 4, 1 / 4] }

theorem sizesD_base : VoteBase sizesD (1 / 50) :=
  { twinD_base (q := 1 / 4) (lo := 1 / 2) (hi := 1 / 2) (d := 1 / 5) (by norm_num) (by norm_num) le_rfl
      (by norm_num) (by norm_num) (by norm_num) with
    ℓ_nonneg := fun j => by fin_cases j <;> norm_num [sizesD]
    ℓ_sum := by simp [sizesD, Fin.sum_univ_two]; norm_num
    x0_nonneg := fun j => by fin_cases j <;> norm_num [sizesD]
    x0_sum := by simp [sizesD, Fin.sum_univ_two]; norm_num
    able := fun j => by fin_cases j <;> norm_num [sizesD] }

/-- The two households with real shocks. After every history the levy of the next date is 1%
or 2% of output, with even chances. Financing stays open. -/
noncomputable def sizesW : VInf Bool (Fin 2) (Fin 1) (Fin 1) :=
  { sizesD with
    lam := fun n => if (ihl n).head? = some true then 1 / 50 else 1 / 100
    kap := fun _ => 1
    pr := fun n => (1 / 2) ^ n.1 }

instance : sizesW.Plain := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem sizesW_ok : InfOK sizesW (1 / 50) 0 where
  lam_nonneg := fun n => by
    show (0 : ℝ) ≤ if (ihl n).head? = some true then 1 / 50 else 1 / 100
    split_ifs <;> norm_num
  lam_le := fun n => by
    show (if (ihl n).head? = some true then (1 / 50 : ℝ) else 1 / 100) ≤ 1 / 50
    split_ifs <;> norm_num
  open_or := fun _ => Or.inr rfl
  rows := fun n => by rw [row_eq]; simp [sizesW]
  pr_pos := fun _ => pow_pos (by norm_num) _
  pr_root := fun _ => pow_zero _
  pr_sum := fun n => by
    show ∑ _s : Bool, (1 / 2 : ℝ) ^ (n.1 + 1) = (1 / 2) ^ n.1
    rw [Fintype.sum_bool, pow_succ]; ring

/-- **Witness: short compute, real shocks, households of different sizes (PROVED).** Yearly
numbers, the split fixed at one half and financing always open (`sizesW`). Compute is
short at the start: it earns a rent. There is an outcome in a band. Every other outcome in that band with the same path of compute has the same
claims, capital and consumption at every node. -/
theorem short_witness : ∃ (c m1 M c1 : ℝ) (z : Plan (IHist Bool)) (a : Fin 2 → IHist Bool → ℝ),
    0 < c ∧ 0 < m1 ∧ 0 < c1 ∧ Banded sizesW c m1 M c1 z a ∧
      0 < rnN (sizesW.full c) plain z ⟨0, Fin.elim0⟩ ∧
      sizesW.lam (ich ⟨0, Fin.elim0⟩ true) ≠ sizesW.lam (ich ⟨0, Fin.elim0⟩ false) ∧
      ∀ z' a', Banded sizesW c m1 M c1 z' a' → (∀ n, z n 1 = z' n 1) →
        a = a' ∧ (∀ n, z n 0 = z' n 0) ∧ ∀ j n,
          cN (sizesW.house c) (sizesW.r c z) (sizesW.y c z) j (a j) n
            = cN (sizesW.house c) (sizesW.r c z') (sizesW.y c z') j (a' j) n := by
  have b : VoteBase sizesW.toVData (1 / 50) := sizesD_base
  have ho := sizesW_ok
  have hℓ : ∀ j, 0 < sizesW.ℓ j := fun j => by
    show 0 < (![3 / 4, 1 / 4] : Fin 2 → ℝ) j
    fin_cases j <;> norm_num
  obtain ⟨m0, M, c, ch, z, a, h1, h2, hv, h3, h4, hfull, hzB⟩ :=
    vote_equilibrium_no_last_date (W := sizesW) b ho fun j => Or.inl (hℓ j)
  have hl := fun n => links_of_vote b ho.lam_nonneg ho.lam_le hv h1 h2 h3 (fun n => (h4 n).1) hfull hzB n
  have hB : Banded sizesW c (min m0 sizesW.P.K0) M (min c (capTot sizesW.P)) z a :=
    { votes := hv
      links := fun n => (hl n).1
      K_low := fun n => by
        unfold kN
        rcases (sizesW.full c).tr.par n with _ | p
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (h3 p).1
      K_top := fun n => (hl n).2
      C_low := fun n => by
        unfold cap
        rcases (sizesW.full c).tr.par n with _ | p
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (h4 p).1 }
  have hreg : Regular (twinP (1 / 4)) := twinP_regular (by norm_num)
  have eα : (twinP (1 / 4)).α = 33 / 100 := by norm_num [twinP, scarceP, ordP]
  have eγ : (twinP (1 / 4)).γ = 1 / 20 := by norm_num [twinP, scarceP, ordP]
  have hm1 : 0 < min m0 sizesW.P.K0 := lt_min h1 b.reg.K0_pos
  have hc1 : 0 < min c (capTot sizesW.P) := lt_min h2 (capTot_pos b.reg)
  refine ⟨c, _, M, _, z, a, h2, hm1, hc1, hB, ?_, ?_, fun z' a' h' hz => ?_⟩
  · have h5 := CompleteLoopVoteTreeWitness.year_start
    show 0 < CompleteLoopVoteEconomy.rentC (twinP (1 / 4)) (capTot (twinP (1 / 4))) (twinP (1 / 4)).K0
    have e1 : capTot (twinP (1 / 4)) = 1 / 4 := by simp [capTot, twinP]
    have e2 : (twinP (1 / 4)).K0 = 64 := by norm_num [twinP, scarceP, ordP, witY]
    rw [e1, e2]
    have h6 := h5.2.1
    rw [h5.1] at h6
    exact h6
  · have e : ∀ m, sizesW.lam m = if (ihl m).head? = some true then (1 / 50 : ℝ) else 1 / 100 := fun _ => rfl
    rw [e, e, ihl_ich, ihl_ich]
    norm_num
  · refine same_compute_same_outcome b ho (fun _ => rfl) ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
      (e := 1 - CompleteLoopJoins.theta (twinP (1 / 4))) ?_ (fixedL_falls hreg (by rw [eα, eγ]; norm_num))
      ?_ hm1 hc1 hB h' (fun n => ?_) hz
    · unfold CompleteLoopJoins.theta; rw [eα, eγ]; norm_num
    · show (twinP (1 / 4)).γ < ((twinP (1 / 4)).α + (twinP (1 / 4)).γ - 1 / 2 * (1 / 50)) * _
      unfold CompleteLoopJoins.theta; rw [eα, eγ]; norm_num
    · have e : ∀ {z : Plan (IHist Bool)} {a}, sizesW.VoteEq c z a → z n 2 = 1 / 2 := fun h =>
        le_antisymm (h.split_mem n).2 (h.split_mem n).1
      rw [e hv, e h'.votes]

end Example

end CompleteLoopOutcomes

#print axioms CompleteLoopOutcomes.shares_sum
#print axioms CompleteLoopOutcomes.split_kept
#print axioms CompleteLoopOutcomes.held_outcomes
#print axioms CompleteLoopOutcomes.unanimity_many
#print axioms CompleteLoopOutcomes.even_vote_many
#print axioms CompleteLoopOutcomes.split_moves_NEGATIVE
#print axioms CompleteLoopOutcomes.subsum_sharp
#print axioms CompleteLoopOutcomes.even_floor
#print axioms CompleteLoopOutcomes.euler_tree
#print axioms CompleteLoopOutcomes.never_apart
#print axioms CompleteLoopOutcomes.power_falls
#print axioms CompleteLoopOutcomes.fixedL_falls
#print axioms CompleteLoopOutcomes.rent_mono
#print axioms CompleteLoopOutcomes.return_falls
#print axioms CompleteLoopOutcomes.part_of_total
#print axioms CompleteLoopOutcomes.same_compute_same_outcome
#print axioms CompleteLoopOutcomes.evenD_base
#print axioms CompleteLoopOutcomes.even_means
#print axioms CompleteLoopOutcomes.evenW_ok
#print axioms CompleteLoopOutcomes.even_witness
#print axioms CompleteLoopOutcomes.sizesD_base
#print axioms CompleteLoopOutcomes.sizesW_ok
#print axioms CompleteLoopOutcomes.short_witness
