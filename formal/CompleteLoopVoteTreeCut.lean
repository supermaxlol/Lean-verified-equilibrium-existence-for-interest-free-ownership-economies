/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteTreeOwners
import CompleteLoopTreeFamily
import CompleteLoopTreeCatch
import CompleteLoopTreeRangeInfinite
import CompleteLoopTreeGain

/-!
# Vote equilibria with no last date

The voting economy of `CompleteLoopVoteTree` on the infinite tree of shock
histories (`VInf`), and the existence of its vote equilibria. The equilibrium
with no last date (`VInf.VoteEq`) says at every node what
`CompleteLoopVoteTree.VoteEq` says on a finite tree. Its node laws and best
plans are `VInf.Alloc`; the ballots use the original `ySplit` and `yInv`.

## Results

- PROVED `vote_equilibrium_no_last_date`: from `VoteBase` (no tree, no range)
  and an infinite tree with levies at most `lbar`, at most `k` closures in a
  row and positive chances that add up (`InfOK`), there is a vote equilibrium
  with no last date. Capital stays in `[m0, M]` and capacity carried out in
  `[cT, ch]` at every node.
  Each household has some labour, or starts with some claims and has
  `β (1 - δ) ^ (1 - σ) < 1`. So an owner may never work.
- PROVED `no_last_date_witness`: the year economy on the infinite line of
  dates meets the conditions.
- PROVED `owner_no_last_date_witness`: the year economy with chosen hours in
  which one household owns all claims at the start and cannot work, with a levy
  of 1% of output.
- The NEGATIVE is `CompleteLoopVoteTreeJoin.no_means_inf_NEGATIVE`: a household
  with neither labour nor claims leaves no vote equilibrium.
- PROVED `limit_core_from`, `vote_equilibrium_in_band`: the same with the constants given
  first. `Bands` says that one band for capital and one floor on capacity serve every
  tree with levies at most `lbar` and at most `k` closures in a row. They do not
  depend on the levies, so one band serves many levy rules. PROVED `bands_ballot`: one
  set serves every ballot on the split inside the economy's own, too.
- Labour, the ballot's limits and the voting rule may differ by node, within
  `CompleteLoopVoteTree.NodeData`. `VInf.Plain` names the case where they do not.
- The steps, each PROVED:
  - `cut_ok`, `votes_consumption_floor`: every cut of the tree at date `T` has a
    vote equilibrium, with bounds that do not depend on `T`.
  - `safe_plan`: a plan that each household can follow whatever the returns and
    incomes in the bounds, whose value adds up over the whole tree. A worker
    carries nothing. An owner carries a fixed part of its claims.
  - `limit_core_from`, `limit_core`: a subsequence converges node by node; the limit keeps the
    band, each household's limits, positive consumption and catching up
    (`CompleteLoopTreeCatch.catch_limit`), claims adding up to capital, the
    build law and the ranges (`build_ge`, `full_hyp`, the agreement lemmas
    `*_loc`).
  - `slopes_of_limit`: the ballots' slopes pass to the limit, with the value
    of investment summed over the next shocks (`VInf.dInv`).
  - `gain_pos_inf`, `split_unbeaten_inf`, `invest_unbeaten_inf`: through
    `CompleteLoopTreeGain.gain_bound`, a household that gains has a positive
    income gain at its own marginal utility, so the slopes leave no decisive
    coalition that gains.

## Conventions and limits

- A gain is read weakly: some `η > 0` and infinitely many depths where the
  rival beats the plan in force by `η`. So "no coalition gains" is the strong
  statement. A household's gain keeps its plan outside the subtree below the
  node, as on the finite tree.
- A voter values a change in incomes at the returns in force; a voter who
  also counts a new return on claims not yet chosen is outside the votes'
  convention.
- The gain bound needs financing open or closed (`κ` zero or one) where
  income rises; `CompleteLoopTreeGain.gain_NEGATIVE` shows that this cannot be
  dropped.
- An owner without labour needs `β (1 - δ) ^ (1 - σ) < 1`, so that living off
  its claims at the worst return is worth a finite amount. Returns in the band
  are higher, so this is stronger than it has to be. It holds at the yearly
  numbers with curvature `3/2` and patience `0.94`, and fails at curvature two.
  It can't be dropped: `CompleteLoopPatientOwner.patient_owner_NEGATIVE` is an economy
  that meets every other condition and has no vote equilibrium with no last date.
- `cuts_finEq`, `opt_cut`, `flat_opt` and `fam_hyp` are the earlier way through
  `CompleteLoopTreeFamily`, for households that all work. The headline no longer
  uses them.
-/

namespace CompleteLoopVoteTreeCut

open Finset Filter Topology
open CompleteLoopTree CompleteLoopTreeInf CompleteLoopVoteTree CompleteLoopVoteTreeHouse CrraGeneralSigma
  CompleteLoopNodeRange CompleteLoopVoteTreeRange CompleteLoopTreeRange CompleteLoopTreeFamily
  CompleteLoopVoteTreeBounds
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par IChance ILevy cut_data crraE crraE_eq
  crra_low topU dat)
open CompleteLoopTreeGain (incomeUp gain_bound)

universe u

variable {S : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- **The voting economy on the infinite tree of shock histories.** The levy,
the switch for financing and the chance of each history. Labour, the ballot's limits and
the voting rule may differ by history, as in `VTree`. When they are not named they are those
of `VData` everywhere. -/
structure VInf (S : Type u) (I κ J : Type*) [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
    extends VData I κ J where
  lam : IHist S → ℝ
  kap : IHist S → ℝ
  pr : IHist S → ℝ
  lq : ℝ := 1
  lab : I → IHist S → ℝ := fun j _ => ℓ j
  lo : IHist S → ℝ := fun _ => tlo
  hi : IHist S → ℝ := fun _ => thi
  rl : IHist S → VotingRulesOnMenu.VotingRule I := fun _ => rule
  keep : NodeData ℓ tlo thi rule (itree S) kap lq lab lo hi rl := by
    exact nodeData_same _ _ _ _ _ _

/-- What differs by history keeps its bounds on a tree cut at a last date. -/
theorem VInf.keep_cut (W : VInf S I κ J) (T : ℕ) :
    NodeData W.ℓ W.tlo W.thi W.rule (histTree S T) (fun n => W.kap (emb T n)) W.lq
      (fun j n => W.lab j (emb T n)) (fun n => W.lo (emb T n)) (fun n => W.hi (emb T n))
      fun n => W.rl (emb T n) where
  lq_pos := W.keep.lq_pos
  lq_le := W.keep.lq_le
  lab_low := fun j n => W.keep.lab_low j _
  lab_sum := fun h n => W.keep.lab_sum h _
  lab_shut := fun j n k h0 hk => W.keep.lab_shut j _ _ h0 (by
    show ipar (emb T k) = some (emb T n)
    rw [emb_par, show histPar k = some n from hk]; rfl)
  lo_ge := fun n => W.keep.lo_ge _
  lo_le := fun h n => W.keep.lo_le h _
  hi_le := fun n => W.keep.hi_le _
  quota := fun h n => W.keep.quota h _
  cont := fun h n j => W.keep.cont h _ j

/-- **Nothing but the levy, the gate and the chances differs by history.** Economies written
without the data by node are of this kind, and so is `onTree`. -/
class VInf.Plain (W : VInf S I κ J) : Prop where
  lq : W.lq = 1
  lab : W.lab = fun j _ => W.ℓ j
  lo : W.lo = fun _ => W.tlo
  hi : W.hi = fun _ => W.thi
  rl : W.rl = fun _ => W.rule

theorem VInf.Plain.out (W : VInf S I κ J) [hW : W.Plain] :
    ∃ (D : VData I κ J) (lam kap pr : IHist S → ℝ),
      W = { D with lam := lam, kap := kap, pr := pr } := by
  obtain ⟨D, lam, kap, pr, lq, lab, lo, hi, rl, keep⟩ := W
  obtain ⟨h1, h2, h3, h4, h5⟩ := hW
  obtain rfl : lq = 1 := h1
  obtain rfl : lab = fun j _ => D.ℓ j := h2
  obtain rfl : lo = fun _ => D.tlo := h3
  obtain rfl : hi = fun _ => D.thi := h4
  obtain rfl : rl = fun _ => D.rule := h5
  exact ⟨D, lam, kap, pr, rfl⟩

/-- **The economy cut at date `T`**, with the least capacity `c` to carry out
of every node. -/
def VInf.cut (W : VInf S I κ J) (T : ℕ) (c : ℝ) : VTree (Hist S T) I κ J :=
  { W.toVData with
    tr := histTree S T
    lam := fun n => W.lam (emb T n)
    kap := fun n => W.kap (emb T n)
    pr := fun n => W.pr (emb T n)
    cl := fun _ => c
    lq := W.lq
    lab := fun j n => W.lab j (emb T n)
    lo := fun n => W.lo (emb T n)
    hi := fun n => W.hi (emb T n)
    rl := fun n => W.rl (emb T n)
    keep := W.keep_cut T }

/-- **The conditions on the infinite tree**: levies between zero and `lbar`,
financing open or closed with at most `k` closures in a row, positive chances
that are one at the root and add up over the next shock. -/
structure InfOK [Fintype S] (W : VInf S I κ J) (lbar : ℝ) (k : ℕ) : Prop where
  lam_nonneg : ∀ n, 0 ≤ W.lam n
  lam_le : ∀ n, W.lam n ≤ lbar
  open_or : ∀ n, W.kap n = 0 ∨ W.kap n = 1
  rows : ∀ n, row (itree S) W.kap n ≤ k
  pr_pos : ∀ n, 0 < W.pr n
  pr_root : ∀ h, W.pr ⟨0, h⟩ = 1
  pr_sum : ∀ n, ∑ s, W.pr (ich n s) = W.pr n

/-- Probability laws that permit zero-probability branches.  Unlike
`InfOK`, this structure imposes nonnegativity rather than strict positivity
at every history. -/
structure SupportProb [Fintype S] (W : VInf S I κ J) : Prop where
  pr_nonneg : ∀ n, 0 ≤ W.pr n
  pr_root : ∀ h, W.pr ⟨0, h⟩ = 1
  pr_sum : ∀ n, ∑ s, W.pr (ich n s) = W.pr n

/-- A history belongs to the probability support exactly when its
unconditional history probability is positive. -/
def Supported (W : VInf S I κ J) (n : IHist S) : Prop := 0 < W.pr n

/-- Classical decidability is introduced locally in proofs that split the support. -/

/-- Probability-weighted node data are determined entirely by
their values on the probability support. At an unsupported history the
unconditional probability is zero, so its contribution vanishes. -/
theorem SupportProb.weighted_eq_of_supported_eq [Fintype S]
    {W : VInf S I κ J} (h : SupportProb W)
    {f g : IHist S → ℝ}
    (hfg : ∀ n, Supported W n → f n = g n) :
    ∀ n, W.pr n * f n = W.pr n * g n := by
  classical
  intro n
  by_cases hn : Supported W n
  · rw [hfg n hn]
  · have hle : W.pr n ≤ 0 := le_of_not_gt hn
    have hz : W.pr n = 0 := le_antisymm hle (h.pr_nonneg n)
    simp [hz]

/-- Finite discounted expected sums depend only on payoff values
at supported histories. The discount factor is kept separate from the
unconditional history probability, matching the household weights in
`VInf.house`. -/
theorem SupportProb.dsum_weighted_eq [Fintype S]
    {W : VInf S I κ J} (h : SupportProb W) (j : I) (N : ℕ)
    {f g : IHist S → ℝ}
    (hfg : ∀ n, Supported W n → f n = g n) :
    dsum N (fun n => W.P.β j ^ (itree S).rank n * W.pr n * f n) =
      dsum N (fun n => W.P.β j ^ (itree S).rank n * W.pr n * g n) := by
  have hterm : ∀ n,
      W.P.β j ^ (itree S).rank n * W.pr n * f n =
        W.P.β j ^ (itree S).rank n * W.pr n * g n := by
    intro n
    have hw := h.weighted_eq_of_supported_eq hfg n
    calc
      W.P.β j ^ (itree S).rank n * W.pr n * f n =
          W.P.β j ^ (itree S).rank n * (W.pr n * f n) := by ring
      _ = W.P.β j ^ (itree S).rank n * (W.pr n * g n) :=
        congrArg (fun x : ℝ => W.P.β j ^ (itree S).rank n * x) hw
      _ = W.P.β j ^ (itree S).rank n * W.pr n * g n := by ring
  unfold dsum
  apply Finset.sum_congr rfl
  intro t ht
  apply Finset.sum_congr rfl
  intro p hp
  exact hterm ⟨t, p⟩

/-- If two payoff streams agree on probability support, and their
finite discounted expected sums converge, then the limiting values agree.
This separates the support argument from the analytic assumptions needed
for infinite-horizon valuation. -/
theorem SupportProb.dsum_limit_eq [Fintype S]
    {W : VInf S I κ J} (h : SupportProb W) (j : I)
    {f g : IHist S → ℝ} {Lf Lg : ℝ}
    (hfg : ∀ n, Supported W n → f n = g n)
    (hf : Tendsto (fun N => dsum N
      (fun n => W.P.β j ^ (itree S).rank n * W.pr n * f n))
      atTop (𝓝 Lf))
    (hg : Tendsto (fun N => dsum N
      (fun n => W.P.β j ^ (itree S).rank n * W.pr n * g n))
      atTop (𝓝 Lg)) : Lf = Lg := by
  have heq : (fun N => dsum N
      (fun n => W.P.β j ^ (itree S).rank n * W.pr n * f n)) =
      (fun N => dsum N
      (fun n => W.P.β j ^ (itree S).rank n * W.pr n * g n)) := by
    funext N
    exact h.dsum_weighted_eq j N hfg
  rw [heq] at hf
  exact tendsto_nhds_unique hf hg

/-- Every child probability is bounded by its parent's probability. -/
theorem SupportProb.child_le_parent [Fintype S] {W : VInf S I κ J}
    (h : SupportProb W) (n : IHist S) (s : S) :
    W.pr (ich n s) ≤ W.pr n := by
  rw [← h.pr_sum n]
  exact Finset.single_le_sum (fun r hr => h.pr_nonneg (ich n r)) (Finset.mem_univ s)

/-- Probability mass is conserved when the sum is taken only over
supported children. Zero-probability children contribute no mass. -/
theorem SupportProb.supported_children_sum [Fintype S] {W : VInf S I κ J}
    (h : SupportProb W) (n : IHist S) :
    ∑ s, (if Supported W (ich n s) then W.pr (ich n s) else 0) = W.pr n := by
  classical
  rw [← h.pr_sum n]
  apply Finset.sum_congr rfl
  intro s hs
  by_cases hp : 0 < W.pr (ich n s)
  · simp [hp]
  · have hle : W.pr (ich n s) ≤ 0 := le_of_not_gt hp
    have hz : W.pr (ich n s) = 0 :=
      le_antisymm hle (h.pr_nonneg (ich n s))
    simp [hp, hz]

/-- The probability support is prefix-closed: a supported child has a
supported parent. -/
theorem SupportProb.child_supported_parent [Fintype S] {W : VInf S I κ J}
    (h : SupportProb W) (n : IHist S) (s : S)
    (hs : Supported W (ich n s)) : Supported W n :=
  lt_of_lt_of_le hs (h.child_le_parent n s)

/-- Every root history is supported, even when some later transitions
have zero probability. -/
theorem SupportProb.root_supported [Fintype S] {W : VInf S I κ J}
    (h : SupportProb W) (r : Fin 0 → S) : Supported W ⟨0, r⟩ := by
  change 0 < W.pr ⟨0, r⟩
  rw [h.pr_root r]
  exact zero_lt_one

/-- Histories in the probability support.  This is a subtype of the
original history space, so economic objects remain indexed by their
original histories without changing their values. -/
abbrev SupportHist (W : VInf S I κ J) := {n : IHist S // Supported W n}

/-- The parent of a supported non-root history is itself supported. -/
theorem SupportProb.parent_supported [Fintype S] {W : VInf S I κ J}
    (h : SupportProb W) {n p : IHist S} (hn : ipar n = some p)
    (hs : Supported W n) : Supported W p := by
  obtain ⟨s, hsEq⟩ := ich_of_par hn
  rw [hsEq] at hs
  exact h.child_supported_parent p s hs

/-- The tree induced by positive-probability histories.  Zero-probability
branches are absent, while every retained node keeps its original date. -/
def SupportProb.tree [Fintype S] {W : VInf S I κ J}
    (h : SupportProb W) : CompleteLoopTree.Tree (SupportHist W) where
  par n :=
    match hp : ipar n.1 with
    | none => none
    | some p => some ⟨p, h.parent_supported hp n.2⟩
  rank n := n.1.1
  rank_par := by
    intro n p hp
    change (match ipar n.1 with
      | none => none
      | some q => some ⟨q, h.parent_supported (show ipar n.1 = some q from rfl) n.2⟩) = some p at hp
    cases hpar : ipar n.1 with
    | none => simp [hpar] at hp
    | some q =>
      simp only [hpar, Option.some.injEq] at hp
      cases hp
      exact (CompleteLoopTreeInf.itree S).rank_par n.1 q hpar
  rank_root := by
    intro n hn
    change (match ipar n.1 with
      | none => none
      | some p => some ⟨p, h.parent_supported (show ipar n.1 = some p from rfl) n.2⟩) = none at hn
    cases hpar : ipar n.1 with
    | none => exact (CompleteLoopTreeInf.itree S).rank_root n.1 hpar
    | some p => simp [hpar] at hn

/-- A canonical supported root history. -/
def SupportProb.rootHist [Fintype S] {W : VInf S I κ J}
    (h : SupportProb W) (r : Fin 0 → S) : SupportHist W :=
  ⟨⟨0, r⟩, h.root_supported r⟩

/-- The support tree has the same date as its underlying history. -/
theorem SupportProb.tree_rank [Fintype S] {W : VInf S I κ J}
    (h : SupportProb W) (n : SupportHist W) :
    (h.tree).rank n = n.1.1 := rfl

/-- Conditional probability of a child, defined on a supported parent.
The denominator is positive by membership in SupportHist. -/
noncomputable def SupportProb.transition [Fintype S] {W : VInf S I κ J}
    (h : SupportProb W) (n : SupportHist W) (s : S) : ℝ :=
  W.pr (ich n.1 s) / W.pr n.1

/-- The conditional transition probability reconstructs the
unconditional probability of every child from its supported parent. -/
theorem SupportProb.transition_mul_parent_eq_child [Fintype S]
    {W : VInf S I κ J} (h : SupportProb W)
    (n : SupportHist W) (s : S) :
    W.pr n.1 * h.transition n s = W.pr (ich n.1 s) := by
  unfold SupportProb.transition
  field_simp [ne_of_gt n.2]

/-- Conditional transition probabilities are nonnegative. -/
theorem SupportProb.transition_nonneg [Fintype S] {W : VInf S I κ J}
    (h : SupportProb W) (n : SupportHist W) (s : S) :
    0 ≤ h.transition n s := by
  unfold SupportProb.transition
  exact div_nonneg (h.pr_nonneg _) (le_of_lt n.2)

/-- Conditional transition probabilities sum to one at every
supported history. -/
theorem SupportProb.transition_sum_one [Fintype S] {W : VInf S I κ J}
    (h : SupportProb W) (n : SupportHist W) :
    ∑ s, h.transition n s = 1 := by
  classical
  change (∑ s, W.pr (ich n.1 s) / W.pr n.1) = 1
  calc
    (∑ s, W.pr (ich n.1 s) / W.pr n.1)
        = (∑ s, W.pr (ich n.1 s)) / W.pr n.1 := by
            rw [← Finset.sum_div]
    _ = W.pr n.1 / W.pr n.1 := by rw [h.pr_sum n.1]
    _ = 1 := div_self (ne_of_gt n.2)

/-- A child has positive conditional probability exactly when it
belongs to the probability support. -/
theorem SupportProb.transition_pos_iff [Fintype S] {W : VInf S I κ J}
    (h : SupportProb W) (n : SupportHist W) (s : S) :
    0 < h.transition n s ↔ Supported W (ich n.1 s) := by
  unfold SupportProb.transition Supported
  exact div_pos_iff_of_pos_right n.2

/-- Conditional probability mass is unchanged when the sum is
restricted to supported children. Unsupported children have zero
conditional probability and therefore contribute no mass. -/
theorem SupportProb.supported_transition_sum_one [Fintype S]
    {W : VInf S I κ J}
    (h : SupportProb W) (n : SupportHist W) :
    ∑ s, (if Supported W (ich n.1 s) then h.transition n s else 0) = 1 := by
  classical
  calc
    ∑ s, (if Supported W (ich n.1 s) then h.transition n s else 0)
        = ∑ s, h.transition n s := by
            apply Finset.sum_congr rfl
            intro s hs
            by_cases hp : Supported W (ich n.1 s)
            · simp [hp]
            · have hz : h.transition n s = 0 :=
                le_antisymm (le_of_not_gt (by
                  intro hpos
                  exact hp ((h.transition_pos_iff n s).mp hpos)))
                  (h.transition_nonneg n s)
              simp [hp, hz]
    _ = 1 := h.transition_sum_one n

/-- Form a supported child without changing its underlying history. -/
def SupportProb.child [Fintype S] {W : VInf S I κ J}
    (h : SupportProb W) (n : SupportHist W) (s : S)
    (hs : Supported W (ich n.1 s)) : SupportHist W :=
  ⟨ich n.1 s, hs⟩

/-- The induced support-tree parent of a supported child is its original
supported parent. -/
theorem SupportProb.parent_child [Fintype S] {W : VInf S I κ J}
    (h : SupportProb W) (n : SupportHist W) (s : S)
    (hs : Supported W (ich n.1 s)) :
    (h.tree).par (h.child n s hs) = some n := by
  simp [SupportProb.tree, SupportProb.child, ipar_ich]

omit [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] in
/-- Closures in a row on the cut tree are those on the infinite tree. -/
theorem row_emb (kap : IHist S → ℝ) (T : ℕ) (n : Hist S T) :
    row (histTree S T) (fun n => kap (emb T n)) n = row (itree S) kap (emb T n) := by
  classical
  refine Tree.induction (histTree S T)
    (fun n => row (histTree S T) (fun n => kap (emb T n)) n = row (itree S) kap (emb T n))
    (fun n hn => ?_) (fun n i hni ih => ?_) n
  · have h1 : (itree S).par (emb T n) = none := by
      show ipar (emb T n) = none
      rw [emb_par, show histPar n = none from hn]; rfl
    rw [row_eq, row_eq]
    unfold rowBefore
    rw [hn, h1]
  · have h1 : (itree S).par (emb T n) = some (emb T i) := by
      show ipar (emb T n) = some (emb T i)
      rw [emb_par, show histPar n = some i from hni]; rfl
    rw [row_eq, row_eq]
    unfold rowBefore
    rw [hni, h1]
    simp only [ih]

/-- **Each cut meets the conditions on a tree (PROVED).** -/
theorem cut_ok [Fintype S] [DecidableEq S] {W : VInf S I κ J} {lbar : ℝ} {k : ℕ}
    (h : InfOK W lbar k) (T : ℕ) (c : ℝ) :
    TreeOK (W.cut T c).tr (W.cut T c).lam (W.cut T c).kap (W.cut T c).pr lbar k := by
  have hch : IChance W.kap W.pr 1 :=
    { p_pos := h.pr_pos
      p_root := h.pr_root
      p_sum := h.pr_sum
      close := fun n => by
        rw [one_mul, ← h.pr_sum n]
        refine sum_le_sum fun s _ => ?_
        split_ifs
        · exact (h.pr_pos _).le
        · exact le_rfl }
  have hl : ILevy (S := S) (CompleteLoopVoteTreeRange.full W.toVData) 0 (fun _ _ => 0) W.kap :=
    { kap_nonneg := fun n => by rcases h.open_or n with e | e <;> rw [e]; exact zero_le_one
      kap_le := fun n => (h.open_or n).elim (fun e => by simp [e]) fun e => by simp [e]
      tx_cont := fun _ => continuousOn_const
      tx_nonneg := fun _ _ _ => le_rfl
      tx_le := fun _ _ _ => by simp }
  have hd := cut_data hch hl T
  exact
    { lam_nonneg := fun n => h.lam_nonneg _
      lam_le := fun n => h.lam_le _
      open_or := fun n => h.open_or _
      rows := fun n => by
        show row (histTree S T) (fun n => W.kap (emb T n)) n ≤ k
        rw [row_emb]; exact h.rows _
      pr_pos := fun n => h.pr_pos _
      pr_sum := hd.p_sum }

/-! ## Best for true utility is best for utility flattened low enough -/

omit [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] in
/-- **A plan that is best for CRRA utility among plans with positive
consumption is best for utility flattened below some `δ0 > 0`, among all
plans with consumption at least zero (PROVED).** A plan that consumes less
than `δ` somewhere is worth at most `π u(δ)` there, and that is very low
when `δ` is small. The bound `δ0` may depend on the tree. -/
theorem flat_opt {Nd : Type*} [Fintype Nd] [Nonempty Nd] {π : Nd → ℝ} (hπ : ∀ n, 0 < π n)
    {σ : ℝ} (hσ : 1 < σ) {ca : Nd → ℝ} (hca : ∀ n, 0 < ca n) :
    ∃ δ0 > 0, ∀ δ, 0 < δ → δ ≤ δ0 → (∀ n, δ ≤ ca n) ∧
      ∀ cb : Nd → ℝ, ((∀ n, 0 < cb n) →
          ∑ n, π n * crraUtility σ (cb n) ≤ ∑ n, π n * crraUtility σ (ca n)) →
        ∑ n, π n * crraE σ (max (cb n) δ) ≤ ∑ n, π n * crraUtility σ (ca n) := by
  classical
  set L := ∑ n, π n * crraUtility σ (ca n)
  set Λ := 1 / (σ - 1)
  set P := ∑ n, π n
  obtain ⟨n0, -, hn0⟩ := exists_min_image univ π univ_nonempty
  obtain ⟨n1, -, hn1⟩ := exists_min_image univ ca univ_nonempty
  have hp0 := hπ n0
  set L' := min ((L - Λ * P) / π n0) 0
  obtain ⟨ε, hε, hlow⟩ := crra_low hσ L'
  refine ⟨min (ε / 2) (ca n1), lt_min (half_pos hε) (hca n1), fun δ hδ hδ0 => ⟨fun n =>
    hδ0.trans ((min_le_right _ _).trans (hn1 n (mem_univ _))), fun cb hb => ?_⟩⟩
  have hu : ∀ c, crraE σ (max c δ) = crraUtility σ (max c δ) := fun c =>
    crraE_eq (lt_of_lt_of_le hδ (le_max_right _ _))
  have htop : ∀ c, crraUtility σ (max c δ) ≤ Λ := fun c => flat_le hσ hδ c
  by_cases hall : ∀ n, δ ≤ cb n
  · have h1 : ∀ n, crraE σ (max (cb n) δ) = crraUtility σ (cb n) := fun n => by
      rw [hu, max_eq_left (hall n)]
    simp only [h1]
    exact hb fun n => lt_of_lt_of_le hδ (hall n)
  · simp only [not_forall, not_le] at hall
    obtain ⟨n, hn⟩ := hall
    have hlt : crraUtility σ δ < L' := by
      by_contra hc
      have := hlow δ hδ (by rw [crraE_eq hδ]; exact not_lt.mp hc)
      linarith [min_le_left (ε / 2) (ca n1)]
    have hL' : L' ≤ 0 := min_le_right _ _
    have h2 : π n * crraUtility σ δ ≤ π n0 * L' := by
      have := mul_le_mul_of_nonneg_left hlt.le (hπ n).le
      have := mul_le_mul_of_nonpos_right (hn0 n (mem_univ _)) hL'
      linarith
    have h3 : π n0 * L' ≤ L - Λ * P := by
      have := mul_le_mul_of_nonneg_left (min_le_left ((L - Λ * P) / π n0) 0) hp0.le
      rwa [mul_div_cancel₀ _ hp0.ne'] at this
    have h4 : ∑ k, π k * crraE σ (max (cb k) δ)
        ≤ ∑ k, (if k = n then π n * crraUtility σ δ else 0) + ∑ k, π k * Λ := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun k _ => ?_
      rw [hu]
      have := mul_le_mul_of_nonneg_left (htop (cb k)) (hπ k).le
      by_cases hk : k = n
      · subst hk
        have hΛ : 0 ≤ Λ := one_div_nonneg.mpr (by linarith)
        simp only [↓reduceIte, max_eq_right hn.le]
        nlinarith [mul_nonneg (hπ k).le hΛ]
      · simp only [hk, ↓reduceIte]; linarith
    simp only [sum_ite_eq', mem_univ, ↓reduceIte] at h4
    rw [← sum_mul] at h4
    have : Λ * P = P * Λ := mul_comm _ _
    linarith

/-! ## The vote equilibrium with no last date -/

section NoLastDate

variable [Fintype S] (W : VInf S I κ J) (c : ℝ)

/-- **The voting economy on the infinite tree**, with least capacity `c`
carried out of every node. Every node has a next date. -/
def VInf.full : VTree (IHist S) I κ J :=
  { W.toVData with
    tr := itree S
    lam := W.lam
    kap := W.kap
    pr := W.pr
    cl := fun _ => c
    lq := W.lq
    lab := W.lab
    lo := W.lo
    hi := W.hi
    rl := W.rl
    keep := W.keep }

/-- The households' side, with CRRA utility (zero where consumption is not
positive, a value no plan with positive consumption meets). -/
noncomputable def VInf.house : TreeEcon (IHist S) I :=
  frame (W.full c) fun j => crraE (W.σ j)

variable (z : Plan (IHist S)) (a : I → IHist S → ℝ)

/-- The returns on claims the households face. -/
noncomputable def VInf.r : IHist S → ℝ := (nums (W.full c) plain z).1
/-- The incomes the households face. -/
noncomputable def VInf.y : I → IHist S → ℝ := (nums (W.full c) plain z).2

omit [Fintype S] in
/-- In a plain economy a household earns its one amount of labour times the wage. -/
theorem VInf.Plain.y {W : VInf S I κ J} [hW : W.Plain] {c : ℝ} {z : Plan (IHist S)} (j : I)
    (n : IHist S) : W.y c z j n = W.ℓ j * wgN (W.full c) plain z n := by
  show W.lab j n * _ = _; rw [hW.lab]

/-- The economy a household faces, at incomes `y'`. -/
noncomputable def VInf.at (y' : I → IHist S → ℝ) : TreeEcon (IHist S) I :=
  atNum (W.house c) (W.r c z) y'

/-- **Household `j` gains, with no last date**, when its incomes become `y'`.
From node `n` on it has a plan that keeps the limits, consumes a positive
amount everywhere and leaves the rest of the tree as it was, and some
`η > 0` such that its value to depth `N` beats the value of its plan in force
by `η` for infinitely many `N`. This is the weak reading of a gain, so that
"no coalition gains" is the strong statement. -/
def VInf.Gains (j : I) (n : IHist S) (y' : I → IHist S → ℝ) : Prop :=
  ∃ b, Limits (W.house c) j b ∧ (∀ k, ¬ Below (itree S) n k → b k = a j k) ∧
    (∀ k, 0 < cN (W.house c) (W.r c z) y' j b k) ∧
    ∃ η > 0, ∃ᶠ N in atTop, valN (W.at c z (W.y c z)) 0 j (a j) N + η
      ≤ valN (W.at c z y') 0 j b N

/-- **A coalition carries a change**: it is decisive under the rule and every
member gains. -/
def VInf.Moves (n : IHist S) (y' : I → IHist S → ℝ) : Prop :=
  ∃ G : Finset I, VotingPower.Decisive ((W.rl n).weights (xN (W.full c) plain z a n)) (W.rl n).quota G ∧
    ∀ i ∈ G, W.Gains c z a i n y'

/-- **The node laws and best plans with no last date.** At every node: each
household keeps its limits and consumes a positive amount, the claims add up
to capital, capacity is what the floor rule and the voted investment build,
and the split and the share are in their ranges. Each plan catches up with
every plan that keeps the limits and consumes a positive amount. -/
structure VInf.Alloc : Prop where
  limits : ∀ j, Limits (W.house c) j (a j)
  pos : ∀ j n, 0 < cN (W.house c) (W.r c z) (W.y c z) j (a j) n
  best : ∀ j b, Limits (W.house c) j b → (∀ n, 0 < cN (W.house c) (W.r c z) (W.y c z) j b n) →
    ∀ ε > 0, ∀ᶠ N in atTop,
      valN (W.at c z (W.y c z)) 0 j b N ≤ valN (W.at c z (W.y c z)) 0 j (a j) N + ε
  clear : ∀ n, z n 0 = ∑ j, a j n
  build : ∀ n, z n 1 = capOut (W.full c) plain z n
  split_mem : ∀ n, z n 2 ∈ Set.Icc (W.lo n) (W.hi n)
  share_mem : ∀ n, z n 3 ∈ Set.Icc (0 : ℝ) 1

/-- A support-relative allocation. Household limit feasibility and
optimality retain their original global meanings, because they are
tree-wide properties of feasible plans and continuation values. The
pointwise node laws, by contrast, are required only at histories with
positive probability. -/
structure VInf.SupportAlloc (hp : SupportProb W) : Prop where
  limits : ∀ j, Limits (W.house c) j (a j)
  pos : ∀ j n, Supported W n → 0 < cN (W.house c) (W.r c z) (W.y c z) j (a j) n
  best : ∀ j b, Limits (W.house c) j b →
    (∀ n, 0 < cN (W.house c) (W.r c z) (W.y c z) j b n) →
    ∀ ε > 0, ∀ᶠ N in atTop,
      valN (W.at c z (W.y c z)) 0 j b N ≤
        valN (W.at c z (W.y c z)) 0 j (a j) N + ε
  clear : ∀ n, Supported W n → z n 0 = ∑ j, a j n
  build : ∀ n, Supported W n → z n 1 = capOut (W.full c) plain z n
  split_mem : ∀ n, Supported W n → z n 2 ∈ Set.Icc (W.lo n) (W.hi n)
  share_mem : ∀ n, Supported W n → z n 3 ∈ Set.Icc (0 : ℝ) 1

/-- Every global allocation restricts to a support-relative allocation.
The household optimality clause is preserved with its original global
meaning; all node-by-node equilibrium laws are restricted to support. -/
theorem VInf.Alloc.toSupportAlloc (hp : SupportProb W)
    (h : W.Alloc c z a) : W.SupportAlloc c z a hp where
  limits := h.limits
  pos := fun j n hn => h.pos j n
  best := h.best
  clear := fun n hn => h.clear n
  build := fun n hn => h.build n
  split_mem := fun n hn => h.split_mem n
  share_mem := fun n hn => h.share_mem n

/-- **A vote equilibrium with no last date.** At every node: each household
keeps its limits and consumes a positive amount, the claims add up to
capital, capacity is what the floor rule and the voted investment build, and
the split and the share are in their ranges. Each plan catches up with every
plan that keeps the limits and consumes a positive amount. No decisive
coalition gains from another split or another investment share at any node.
The changed incomes are those of `CompleteLoopVoteTree`, `ySplit` and `yInv`,
on this economy. A household's gain keeps its plan outside the subtree below
the node. -/
structure VInf.VoteEq : Prop extends VInf.Alloc W c z a where
  split_unbeaten : ∀ n, ∀ τ ∈ Set.Icc (W.lo n) (W.hi n), ¬ W.Moves c z a n (ySplit (W.full c) plain z a n τ)
  invest_unbeaten : ∀ n, ∀ θ ∈ Set.Icc (0 : ℝ) 1, ¬ W.Moves c z a n (yInv (W.full c) plain z a n θ)

end NoLastDate

section SupportVote

variable [Fintype S] (W : VInf S I κ J) (c : ℝ)
variable (z : Plan (IHist S)) (a : I → IHist S → ℝ)

/-- A support-relative voting equilibrium. Node laws and no-deviation
conditions are imposed only at histories with positive probability.
Household gain comparisons retain the original infinite-tree definition,
so off-support continuation constraints inside a deviation are not silently
discarded. -/
structure VInf.SupportVoteEq (hp : SupportProb W) : Prop
    extends W.SupportAlloc c z a hp where
  split_unbeaten : ∀ n, Supported W n →
    ∀ τ ∈ Set.Icc (W.lo n) (W.hi n),
      ¬ W.Moves c z a n (ySplit (W.full c) plain z a n τ)
  invest_unbeaten : ∀ n, Supported W n →
    ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ¬ W.Moves c z a n (yInv (W.full c) plain z a n θ)

/-- A global vote equilibrium induces a support-relative vote equilibrium. -/
theorem VInf.VoteEq.toSupportVoteEq (hp : SupportProb W)
    (h : W.VoteEq c z a) : W.SupportVoteEq c z a hp where
  toSupportAlloc := VInf.Alloc.toSupportAlloc W c z a hp h.toAlloc
  split_unbeaten := fun n hn τ hτ => h.split_unbeaten n τ hτ
  invest_unbeaten := fun n hn θ hθ => h.invest_unbeaten n θ hθ

end SupportVote

end

/-! ## Each finite vote equilibrium is a finite-date equilibrium of one family -/

section Family

/-- What the family reads at a node: the return, the incomes and the node's
four decisions. -/
abbrev Vt (I : Type*) := ℝ × (I → ℝ) × (Fin 4 → ℝ)

/-- **The family of economies**: at votes `w` the return at a node is `w.1`
and the incomes are `w.2.1`. -/
noncomputable def VInf.fam (W : VInf S I κ J) (c : ℝ) : VEcon S I (Vt I) where
  base := W.house c
  Rv := fun _ w _ => w.1
  yv := fun j _ w _ => w.2.1 j

/-- Clamp to an interval. -/
noncomputable def clampR (lo hi x : ℝ) : ℝ := max lo (min x hi)

omit [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] in
theorem clampR_mem {lo hi : ℝ} (h : lo ≤ hi) (x : ℝ) : clampR lo hi x ∈ Set.Icc lo hi :=
  ⟨le_max_left _ _, max_le h (min_le_right _ _)⟩

omit [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] in
theorem clampR_eq {lo hi x : ℝ} (h : x ∈ Set.Icc lo hi) : clampR lo hi x = x := by
  unfold clampR; rw [min_eq_left h.2, max_eq_right h.1]

/-- **The votes read from an allocation of the economy cut at `T`**, kept in
the box. Inside the bounds the clamps change nothing. -/
noncomputable def VInf.vOf (W : VInf S I κ J) (T : ℕ) (cT Rb Yb : ℝ) (yl : I → ℝ)
    (lo hi : IHist S → Fin 4 → ℝ) (z : Plan (Hist S T)) (n : IHist S) : Vt I :=
  (clampR 0 Rb (ext T (nums (W.cut T cT) plain z).1 n),
    fun j => clampR (yl j) Yb (ext T ((nums (W.cut T cT) plain z).2 j) n),
    fun i => clampR (lo n i) (hi n i) (ext T (fun m => z m i) n))

variable [Fintype S] {W : VInf S I κ J} {T : ℕ} {cT Rb Yb δ : ℝ} {yl : I → ℝ} {lo hi : IHist S → Fin 4 → ℝ}
  {z : Plan (Hist S T)}

/-- The households' side of the cut, with CRRA utility. -/
noncomputable abbrev frT (W : VInf S I κ J) (T : ℕ) (cT : ℝ) : TreeEcon (Hist S T) I :=
  frame (W.cut T cT) fun j => crraUtility (W.σ j)

section Read

variable (hR : ∀ n, (nums (W.cut T cT) plain z).1 n ∈ Set.Icc 0 Rb)
  (hy : ∀ j n, (nums (W.cut T cT) plain z).2 j n ∈ Set.Icc (yl j) Yb)
include hR hy

omit [Fintype S] in
/-- **The cut family economy's consumption is the cut voting economy's (PROVED).** -/
theorem cns_cut (Sp : Hist S T → ℝ) (j : I) (b : Hist S T → ℝ) (n : Hist S T) :
    cnsA (trunc ((W.fam cT).at (W.vOf T cT Rb Yb yl lo hi z)) T δ) Sp j b n
      = cN (frT W T cT) (nums (W.cut T cT) plain z).1 (nums (W.cut T cT) plain z).2 j b n := by
  unfold cnsA VA Vof cN
  simp only [trunc, VInf.fam, VInf.vOf, ext_emb, clampR_eq (hR n), clampR_eq (hy j n)]
  rfl

omit [Fintype S] in
/-- **Feasible in the cut family economy is keeping the limits with
consumption at least zero (PROVED).** -/
theorem feas_cut (hκ : ∀ n, W.kap n = 0 ∨ W.kap n = 1) (Sp : Hist S T → ℝ) (j : I)
    (b : Hist S T → ℝ) :
    Feasible (trunc ((W.fam cT).at (W.vOf T cT Rb Yb yl lo hi z)) T δ) Sp j b ↔
      Limits (frT W T cT) j b ∧
        ∀ n, 0 ≤ cN (frT W T cT) (nums (W.cut T cT) plain z).1 (nums (W.cut T cT) plain z).2 j b n := by
  set E' := trunc ((W.fam cT).at (W.vOf T cT Rb Yb yl lo hi z)) T δ
  have hV : ∀ n, VA E' Sp j b n
      = cN (frT W T cT) (nums (W.cut T cT) plain z).1 (nums (W.cut T cT) plain z).2 j b n + b n :=
    fun n => by
      have := cns_cut hR hy (δ := δ) (lo := lo) (hi := hi) Sp j b n
      unfold cnsA at this; linarith
  have hx : ∀ n, ain E' j b n = ain (frT W T cT) j b n := fun n => rfl
  have hk : ∀ n, E'.κ n = W.kap (emb T n) := fun n => rfl
  have hd : E'.dep = W.P.δ := rfl
  have hk' : ∀ n, (frT W T cT).κ n = W.kap (emb T n) := fun n => rfl
  have hd' : (frT W T cT).dep = W.P.δ := rfl
  constructor
  · intro hf
    refine ⟨fun n => ⟨(hf n).1, fun h0 => ?_⟩, fun n => ?_⟩
    · have h1 := (hf n).2
      unfold capA capOf at h1
      rw [hk' n] at h0
      rw [hk n, h0, hd, hx] at h1
      rw [hd']
      have := h1.trans (min_le_left _ _)
      linarith
    · have h1 := (hf n).2
      unfold capA capOf at h1
      have := h1.trans (min_le_right _ _)
      have h2 := hV n
      unfold VA at h2
      linarith
  · rintro ⟨hl, hc⟩ n
    refine ⟨(hl n).1, ?_⟩
    have h2 := hV n
    unfold VA at h2
    unfold capA capOf
    rcases hκ (emb T n) with h | h
    · have h3 := (hl n).2 (by rw [hk']; exact h)
      rw [hk n, h, hd, hx]
      rw [hx] at h2
      rw [hd'] at h3
      refine le_min (by linarith) (by linarith [hc n])
    · rw [hk n, h]
      refine le_min (by linarith [hc n]) (by linarith [hc n])

/-- **A best plan of the cut voting economy is best in the cut family economy
once utility is flattened low enough (PROVED).** -/
theorem opt_cut (hκ : ∀ n, W.kap n = 0 ∨ W.kap n = 1) {j : I} (hσ : 1 < W.σ j)
    (hπ : ∀ n, 0 < (frT W T cT).π j n) {a : Hist S T → ℝ}
    (hb : BestN (frT W T cT) (W.σ j) (nums (W.cut T cT) plain z).1 (nums (W.cut T cT) plain z).2 j a) :
    ∃ δ0 > 0, ∀ δ, 0 < δ → δ ≤ δ0 → ∀ (Sp : Hist S T → ℝ) b,
      Feasible (trunc ((W.fam cT).at (W.vOf T cT Rb Yb yl lo hi z)) T δ) Sp j b →
      valA (trunc ((W.fam cT).at (W.vOf T cT Rb Yb yl lo hi z)) T δ) Sp j b
        ≤ valA (trunc ((W.fam cT).at (W.vOf T cT Rb Yb yl lo hi z)) T δ) Sp j a := by
  have : Nonempty (Hist S T) := ⟨⟨⟨0, Nat.succ_pos T⟩, Fin.elim0⟩⟩
  obtain ⟨δ0, hδ0, H⟩ := flat_opt hπ hσ hb.2.1
  refine ⟨δ0, hδ0, fun δ hδ hle Sp b hf => ?_⟩
  obtain ⟨hca, H2⟩ := H δ hδ hle
  have hval : ∀ b', valA (trunc ((W.fam cT).at (W.vOf T cT Rb Yb yl lo hi z)) T δ) Sp j b'
      = ∑ n, (frT W T cT).π j n * crraE (W.σ j) (max (cN (frT W T cT)
        (nums (W.cut T cT) plain z).1 (nums (W.cut T cT) plain z).2 j b' n) δ) := fun b' => by
    unfold valA
    refine sum_congr rfl fun n _ => ?_
    rw [cns_cut hR hy]
    rfl
  rw [hval, hval]
  have he : ∑ n, (frT W T cT).π j n * crraE (W.σ j) (max (cN (frT W T cT)
        (nums (W.cut T cT) plain z).1 (nums (W.cut T cT) plain z).2 j a n) δ)
      = uN (frT W T cT) (W.σ j) (nums (W.cut T cT) plain z).1 (nums (W.cut T cT) plain z).2 j a :=
    sum_congr rfl fun n _ => by rw [max_eq_left (hca n), crraE_eq (hb.2.1 n)]
  rw [he]
  exact H2 _ fun hpos => hb.2.2 b ((feas_cut hR hy hκ Sp j b).1 hf).1 hpos

end Read

/-! ## Every cut, with the same bounds -/

/-- The top of returns, the same on every cut. -/
noncomputable def VInf.rTop (W : VInf S I κ J) (m0 M : ℝ) : ℝ :=
  (W.prod.α + W.prod.γ) * W.prod.top M / m0 + 1
/-- The top of incomes from work, the same on every cut. -/
noncomputable def VInf.yTop (W : VInf S I κ J) (M : ℝ) : ℝ := W.prod.ω * W.prod.top M
/-- The bottom of the box for a node's decisions. -/
def VInf.zlo (W : VInf S I κ J) (m0 c : ℝ) (n : IHist S) : Fin 4 → ℝ := ![m0, c, W.lo n, 0]
/-- The top of the box for a node's decisions. -/
def VInf.zhi (W : VInf S I κ J) (M ch : ℝ) (n : IHist S) : Fin 4 → ℝ := ![M, ch, W.hi n, 1]

/-- The first node of a cut has chance one. -/
theorem root_sum [DecidableEq S] {W : VInf S I κ J} {lbar : ℝ} {k : ℕ}
    (h : InfOK W lbar k) (T : ℕ) (c : ℝ) :
    ∑ n ∈ univ.filter (fun n => (W.cut T c).tr.par n = none), (W.cut T c).pr n ≤ 1 := by
  set r0 : Hist S T := ⟨⟨0, Nat.succ_pos T⟩, Fin.elim0⟩
  have hsub : univ.filter (fun n => (W.cut T c).tr.par n = none) ⊆ {r0} := by
    intro n hn
    have h1 : histPar n = none := (mem_filter.1 hn).2
    have h0 : n.1.val = 0 := by
      unfold histPar at h1
      by_contra hc
      simp [hc] at h1
    rw [mem_singleton]
    obtain ⟨⟨t, ht⟩, v⟩ := n
    simp only at h0
    subst h0
    exact Sigma.ext rfl (heq_of_eq (funext fun i => i.elim0))
  calc _ ≤ ∑ n ∈ {r0}, (W.cut T c).pr n :=
        sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => (h.pr_pos _).le
    _ = 1 := by rw [sum_singleton]; exact h.pr_root _

/-- **Every cut has a vote equilibrium that is a finite-date equilibrium of
one family (PROVED).** The levels are those of `votes_consumption_floor`. On
the economy cut at `T` the votes read by `vOf` give an economy of the family
whose finite-date equilibrium is the vote equilibrium's plans, with utility
flattened below some `δ ≤ 1/(T+1)`. -/
theorem cuts_finEq [DecidableEq S] [Nonempty I] {W : VInf S I κ J} {lbar : ℝ}
    {k : ℕ} (hb : VoteBase W.toVData lbar) (h : InfOK W lbar k) (hℓ : ∀ j, 0 < W.ℓ j) :
    ∃ m0 M c cT ch, 0 < m0 ∧ m0 ≤ W.P.K0 ∧ W.P.K0 ≤ M ∧ 0 < c ∧ c ≤ cT ∧
      (∀ j, 0 < W.lq * yLow W.toVData lbar m0 c j) ∧
      ∀ T : ℕ, ∃ (z : Plan (Hist S T)) (a : I → Hist S T → ℝ) (δ : ℝ), 0 < δ ∧ δ ≤ 1 / (T + 1) ∧
        VHypT (W.cut T cT) lbar M ch (fun _ => m0) ∧ VoteEq (W.cut T cT) plain z a ∧
        Slopes (W.cut T cT) plain z a ∧ (∀ n, NodeBounds (W.cut T cT) lbar m0 M c ch z a n) ∧
        FinEq ((W.fam cT).at (W.vOf T cT (W.rTop m0 M) (W.yTop M) (fun j => W.lq * yLow W.toVData lbar m0 c j)
          (W.zlo m0 cT) (W.zhi M ch) z)) T δ (fun n => z n 0) a := by
  obtain ⟨m0, M, c, cT, ch, h1, h2, h3, h4, h5, h6, hV⟩ := votes_consumption_floor.{u} hb k
  refine ⟨m0, M, c, cT, ch, h1, h2, h3, h4, h5, fun j => mul_pos W.keep.lq_pos (h6 j (hℓ j)), fun T => ?_⟩
  obtain ⟨hyp, ⟨z, a, hv, hs, hr⟩, hnb⟩ :=
    hV (Hist S T) (W.cut T cT) rfl rfl (cut_ok h T cT) (root_sum h T cT)
  have hn := hnb z a hv hr
  have hR : ∀ n, (nums (W.cut T cT) plain z).1 n ∈ Set.Icc 0 (W.rTop m0 M) := fun n =>
    (hn n).returns
  have hy : ∀ j n, (nums (W.cut T cT) plain z).2 j n
      ∈ Set.Icc (W.lq * yLow W.toVData lbar m0 c j) (W.yTop M) := fun j n => (hn n).income j
  have hπ : ∀ j n, 0 < (frT W T cT).π j n := fun j n =>
    mul_pos (pow_pos (hb.reg.β_pos j) _) (h.pr_pos _)
  choose d hd hD using fun j => opt_cut (lo := W.zlo m0 cT) (hi := W.zhi M ch) hR hy h.open_or
    (hb.σ_gt_one j) (hπ j) (hv.best j)
  set δ := min (1 / ((T : ℝ) + 1)) (univ.inf' univ_nonempty d)
  have hδ : 0 < δ := lt_min (by positivity) ((lt_inf'_iff _).2 fun j _ => hd j)
  refine ⟨z, a, δ, hδ, min_le_left _ _, hyp, hv, hs, hn,
    { feas := fun j => (feas_cut hR hy h.open_or _ j (a j)).2
        ⟨(hv.best j).1, fun n => ((hv.best j).2.1 n).le⟩
      opt := fun j b hfb => hD j δ hδ ((min_le_right _ _).trans (inf'_le _ (mem_univ j))) _ b hfb
      clear := hv.clear }⟩

end Family

/-! ## What a cut says at a node with a next date is what the whole tree says -/

section Local

variable {W : VInf S I κ J} {c m0 M : ℝ} {T : ℕ} {z : Plan (Hist S T)} {z' : Plan (IHist S)}
  {n : Hist S T}

theorem full_par (W : VInf S I κ J) (c : ℝ) (T : ℕ) (n : Hist S T) :
    (W.full c).tr.par (emb T n) = (histPar n).map (emb T) := emb_par T n

theorem cut_par (W : VInf S I κ J) (c : ℝ) (T : ℕ) (n : Hist S T) :
    (W.cut T c).tr.par n = histPar n := rfl

/-- At a node, the plan on the whole tree agrees with the plan on the cut, there
and at the parent, and capital there and at the parent is in the band. -/
structure Agree (z : Plan (Hist S T)) (z' : Plan (IHist S)) (m0 M : ℝ) (n : Hist S T) : Prop where
  here : ∀ i, z' (emb T n) i = z n i
  band : m0 ≤ z n 0 ∧ z n 0 ≤ M
  par : ∀ m, histPar n = some m → (∀ i, z' (emb T m) i = z m i) ∧ m0 ≤ z m 0 ∧ z m 0 ≤ M

omit [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] in
theorem hold_in {x : ℝ} (h : m0 ≤ x ∧ x ≤ M) (k : IHist S) : hold (fun _ => m0) M k x = x := by
  unfold hold; rw [min_eq_left h.2, max_eq_right h.1]

variable (hA : Agree z z' m0 M n)
include hA

theorem kN_loc : kN (W.full c) (hold (fun _ => m0) M) z' (emb T n) = kN (W.cut T c) plain z n := by
  unfold kN
  rw [full_par, cut_par]
  rcases h : histPar n with _ | m
  · rfl
  · obtain ⟨e, hm⟩ := hA.par m h
    show hold (fun _ => m0) M (emb T m) (z' (emb T m) 0) = z m 0
    rw [e, hold_in hm]

theorem cap_loc : cap (W.full c) z' (emb T n) = cap (W.cut T c) z n := by
  unfold cap
  rw [full_par, cut_par]
  rcases h : histPar n with _ | m
  · rfl
  · exact (hA.par m h).1 1

theorem yN_loc : yN (W.full c) (hold (fun _ => m0) M) z' (emb T n) = yN (W.cut T c) plain z n := by
  unfold yN; rw [kN_loc hA, cap_loc hA]; rfl

theorem rnN_loc : rnN (W.full c) (hold (fun _ => m0) M) z' (emb T n) = rnN (W.cut T c) plain z n := by
  unfold rnN; rw [kN_loc hA, cap_loc hA]; rfl

theorem baseN_loc : baseN (W.full c) z' (emb T n) = baseN (W.cut T c) z n := by
  unfold baseN; rw [cap_loc hA]; rfl

theorem topN_loc : topN (W.full c) (hold (fun _ => m0) M) z' (emb T n) = topN (W.cut T c) plain z n := by
  unfold topN topUpN; rw [rnN_loc hA, yN_loc hA, cap_loc hA, hA.here 0, hold_in hA.band]; rfl

omit hA in
theorem inner_full [Nonempty S] (k : IHist S) : Inner (W.full c) k :=
  ⟨ich k (Classical.arbitrary S), ipar_ich k _⟩

omit hA in
theorem inner_cut [Nonempty S] (hn : n.1.val < T) : Inner (W.cut T c) n :=
  ⟨CompleteLoopRepairRisk.child n hn (Classical.arbitrary S), CompleteLoopRepairRisk.par_child n hn _⟩

theorem iN_loc [Nonempty S] (hn : n.1.val < T) :
    iN (W.full c) (hold (fun _ => m0) M) z' (emb T n) = iN (W.cut T c) plain z n := by
  unfold iN spN
  rw [ite_eq_left (inner_full _), ite_eq_left (inner_cut hn), baseN_loc hA, topN_loc hA, hA.here 3]

theorem capI_loc [Nonempty S] (hn : n.1.val < T) :
    capI (W.full c) (hold (fun _ => m0) M) z' (emb T n) = capI (W.cut T c) plain z n := by
  unfold capI; rw [yN_loc hA, rnN_loc hA, iN_loc hA hn, kN_loc hA, hA.here 2]; rfl

theorem wgN_loc : wgN (W.full c) (hold (fun _ => m0) M) z' (emb T n) = wgN (W.cut T c) plain z n := by
  unfold wgN; rw [yN_loc hA, hA.here 2]; rfl

/-- **The returns and incomes agree (PROVED).** -/
theorem nums_loc [Nonempty S] (hn : n.1.val < T) :
    (nums (W.full c) (hold (fun _ => m0) M) z').1 (emb T n) = (nums (W.cut T c) plain z).1 n ∧
      ∀ j, (nums (W.full c) (hold (fun _ => m0) M) z').2 j (emb T n)
        = (nums (W.cut T c) plain z).2 j n := by
  refine ⟨?_, fun j => ?_⟩
  · show capI _ _ _ _ / kN _ _ _ _ = capI _ _ _ _ / kN _ _ _ _
    rw [capI_loc hA hn, kN_loc hA]
  · show _ * wgN _ _ _ _ = _ * wgN _ _ _ _
    rw [wgN_loc hA]; rfl

/-- **Capacity carried out agrees (PROVED).** -/
theorem capOut_loc [Nonempty S] (hn : n.1.val < T) :
    capOut (W.full c) (hold (fun _ => m0) M) z' (emb T n) = capOut (W.cut T c) plain z n := by
  unfold capOut
  rw [ite_eq_left (inner_full _), ite_eq_left (inner_cut hn), cap_loc hA, iN_loc hA hn]; rfl

end Local

/-! ## Capacity carried out is at least the floor -/

section Floor

variable {Nd : Type*} [Fintype Nd] {V : VTree Nd I κ J} {lbar M ch : ℝ} {ψ : Nd → ℝ}
  {z : Plan Nd} {a : I → Nd → ℝ}

/-- **In a vote equilibrium in the band, every node carries out at least the
least capacity (PROVED).** -/
theorem build_ge (h : VHypT V lbar M ch ψ) (hv : VoteEq V plain z a)
    (hr : ∀ n, Inner V n → ψ n ≤ z n 0 ∧ z n 0 ≤ M) (hcap : ∀ n, cap V z n ≤ ch) :
    ∀ n, V.cl n ≤ z n 1 := by
  have hk : ∀ n, kFl V ψ n ≤ kN V plain z n ∧ kN V plain z n ≤ M := fun n => by
    unfold kN kFl
    rcases hp : V.tr.par n with _ | m
    · exact ⟨le_rfl, h.K0_le⟩
    · exact hr m ⟨n, hp⟩
  have key : ∀ n, cFl V n ≤ cap V z n → V.cl n ≤ z n 1 := fun n hc => by
    have hcp : 0 < cap V z n := (cFl_pos h n).trans_le hc
    have hKp : 0 < kN V plain z n := (kFl_pos h n).trans_le (hk n).1
    have hb := h.bc_pos
    rw [hv.build n]
    unfold capOut
    by_cases hi : Inner V n
    · rw [ite_eq_left hi]
      have hrent : baseN V z n ≤ rnN V plain z n := by
        unfold baseN
        rcases le_total (V.cl n - (1 - V.dc) * cap V z n) 0 with hs | hs
        · rw [max_eq_left hs, mul_zero]; exact h.mreg.rn_nonneg hcp hKp
        · rw [max_eq_right hs]
          exact h.floor_rent n _ _ hc (hcap n) (hk n).1 (hk n).2
      have hdem : baseN V z n
          ≤ V.bc * max 0 (V.prod.D (plain n (z n 0)) - (1 - V.dc) * cap V z n) :=
        mul_le_mul_of_nonneg_left (max_le_max le_rfl (sub_le_sub_right
          ((h.cl_demand n).trans (h.mreg.D_mono (h.ψ_pos n) (hr n hi).1)) _)) hb.le
      have htop : baseN V z n ≤ topN V plain z n := le_min (hrent.trans (le_add_of_nonneg_right (mul_nonneg V.topUp_ok.1 (mul_nonneg (le_max_left _ _) (h.mreg.Y_pos hcp hKp).le)))) hdem
      have hθ := hv.share_mem n
      have hi' : iN V plain z n
          = baseN V z n + z n 3 * (topN V plain z n - baseN V z n) := by
        unfold iN spN; rw [ite_eq_left hi]
      have h1 : baseN V z n ≤ iN V plain z n := by
        rw [hi']; nlinarith [hθ.1]
      have h2 : V.cl n - (1 - V.dc) * cap V z n ≤ baseN V z n / V.bc := by
        unfold baseN; rw [mul_div_cancel_left₀ _ hb.ne']; exact le_max_right _ _
      have h3 : baseN V z n / V.bc ≤ iN V plain z n / V.bc := div_le_div_of_nonneg_right h1 hb.le
      linarith
    · rw [ite_eq_right hi]
  intro n
  refine Tree.induction V.tr (fun n => V.cl n ≤ z n 1) (fun n hn => key n ?_)
    (fun n m hnm ih => key n ?_) n
  · unfold cFl cap; rw [hn]
  · unfold cFl cap; rw [hnm]; exact ih

end Floor

/-! ## The family's conditions and the whole tree's -/

section Hyps

variable [Fintype S] {W : VInf S I κ J} {lbar : ℝ} {k : ℕ}

/-- The chances as `IChance`. -/
theorem chance_of (h : InfOK W lbar k) : IChance W.kap W.pr 1 :=
  { p_pos := h.pr_pos
    p_root := h.pr_root
    p_sum := h.pr_sum
    close := fun n => by
      rw [one_mul, ← h.pr_sum n]
      refine sum_le_sum fun s _ => ?_
      split_ifs
      · exact (h.pr_pos _).le
      · exact le_rfl }

/-- The box of votes at every node. -/
def box (rT yT : ℝ) (yl : I → ℝ) (lo hi : Fin 4 → ℝ) : Set (Vt I) :=
  Set.Icc 0 rT ×ˢ (Set.pi Set.univ fun j => Set.Icc (yl j) yT) ×ˢ
    Set.pi Set.univ fun i => Set.Icc (lo i) (hi i)

/-- **The family meets the conditions of the family theorem (PROVED).** Capital
lies in `[m0, M]` at every node, incomes from work are at least `yl j > 0`, and
utility is CRRA, bounded above by `topU`. -/
theorem fam_hyp (hb : VoteBase W.toVData lbar) (h : InfOK W lbar k) {m0 M rT yT c : ℝ}
    {yl : I → ℝ} {lo hi : IHist S → Fin 4 → ℝ} (hm : 0 < m0) (hyl : ∀ j, 0 < yl j) :
    FHyp (W.fam c) (fun n => box (I := I) rT yT yl (lo n) (hi n)) (fun _ => m0) (fun _ => M) (fun j _ => yl j)
      (topU W.σ) := by
  have hσ := hb.σ_gt_one
  have htop : ∀ j, 1 / (W.σ j - 1) ≤ topU W.σ := fun j =>
    single_le_sum (f := fun j => 1 / (W.σ j - 1))
      (fun i _ => (one_div_pos.mpr (by linarith [hσ i])).le) (mem_univ j)
  have htop0 : 0 ≤ topU W.σ :=
    sum_nonneg fun i _ => (one_div_pos.mpr (by linarith [hσ i])).le
  have hπ : ∀ j n, 0 < W.P.β j ^ (itree S).rank n * W.pr n := fun j n =>
    mul_pos (pow_pos (hb.reg.β_pos j) _) (h.pr_pos n)
  have hdat : ∀ j t, dat t (fun n => W.P.β j ^ (itree S).rank n * W.pr n) = W.P.β j ^ t := by
    intro j t
    have e : dat t (fun n => W.P.β j ^ (itree S).rank n * W.pr n)
        = W.P.β j ^ t * dat t W.pr := by
      unfold dat; rw [mul_sum]; rfl
    rw [e, CompleteLoopTreeRangeInfinite.dat_p (chance_of h) t, mul_one]
  have hπs : ∀ j, ∃ P, Tendsto (fun N => dsum N (fun n => W.P.β j ^ (itree S).rank n * W.pr n))
      atTop (𝓝 P) := fun j => by
    refine CompleteLoopTreeRangeInfinite.dsum_tendsto (fun n => (hπ j n).le)
      (B := 1 / (1 - W.P.β j)) fun N => ?_
    have hb0 := hb.reg.β_pos j
    have hb1 := hb.β_lt_one j
    rw [CompleteLoopTreeRangeInfinite.dsum_eq, one_div, ← tsum_geometric_of_lt_one hb0.le hb1]
    simp only [hdat]
    exact (summable_geometric_of_lt_one hb0.le hb1).sum_le_tsum (range N)
      fun t _ => pow_nonneg hb0.le t
  have hK0 := hb.reg.K0_pos
  exact
  { tree := rfl
    B_compact := fun _ => isCompact_Icc.prod ((isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_Icc))
    π_pos := hπ
    m_pos := fun _ => hm
    R_cont := fun _ => (continuous_fst.comp continuous_fst).continuousOn
    y_cont := fun j _ => ((continuous_apply j).comp
      (continuous_fst.comp (continuous_snd.comp continuous_fst))).continuousOn
    R_nonneg := fun _ w _ hw _ => hw.1.1
    y_ge := fun j _ w _ hw _ => (hw.2.1 j (Set.mem_univ j)).1
    ybar_pos := fun j _ => hyl j
    F0_nonneg := fun j => mul_nonneg (hb.x0_nonneg j) hK0.le
    F0_sum := by
      show ∑ j, W.x0 j * W.P.K0 = W.P.K0
      rw [← sum_mul, hb.x0_sum, one_mul]
    κ_nonneg := fun n => by
      show 0 ≤ W.kap n
      rcases h.open_or n with e | e <;> simp [e]
    κ_le := fun n => by
      show W.kap n ≤ 1
      rcases h.open_or n with e | e <;> simp [e]
    dep_nonneg := hb.δ_pos.le
    dep_le := hb.reg.δ_le_one
    Λ_nonneg := htop0
    u_le := fun j c => by
      show crraE (W.σ j) c ≤ _
      by_cases hc : 0 < c
      · have := flat_le (hσ j) hc c
        rw [flat_eq le_rfl] at this
        rw [crraE_eq hc]
        exact le_trans this (htop j)
      · unfold crraE; rw [ite_eq_right hc]; exact htop0
    u_cont := fun j => crra_cont.congr fun c hc => crraE_eq hc
    u_mono := fun j a ha b hb' hab => by
      show crraE (W.σ j) a ≤ crraE (W.σ j) b
      rw [crraE_eq ha, crraE_eq hb']
      exact crra_mono (by linarith [hσ j]) (by linarith [hσ j]) ha hab
    low := fun j L => crra_low (hσ j) L
    π_sum := hπs
    u_sum := fun j => by
      obtain ⟨P, hP⟩ := hπs j
      refine ⟨|crraE (W.σ j) (yl j)| * P, ?_⟩
      have e : ∀ N, dsum N (fun n => (W.house c).π j n * |(W.house c).u j (yl j)|)
          = |crraE (W.σ j) (yl j)| * dsum N (fun n => W.P.β j ^ (itree S).rank n * W.pr n) :=
        fun N => by
          rw [← dsum_cmul]
          exact dsum_congr fun n _ => mul_comm _ _
      exact (hP.const_mul _).congr fun N => (e N).symm }

end Hyps

/-! ## The whole tree's standing conditions -/

section Full

variable {W : VInf S I κ J} {lbar : ℝ} {k : ℕ}

theorem cFl_loc (W : VInf S I κ J) (c : ℝ) (T : ℕ) (n : Hist S T) :
    cFl (W.full c) (emb T n) = cFl (W.cut T c) n := by
  unfold cFl; rw [full_par, cut_par]; rcases histPar n with _ | m <;> rfl

theorem kFl_loc (W : VInf S I κ J) (c m0 : ℝ) (T : ℕ) (n : Hist S T) :
    kFl (W.full c) (fun _ => m0) (emb T n) = kFl (W.cut T c) (fun _ => m0) n := by
  unfold kFl; rw [full_par, cut_par]; rcases histPar n with _ | m <;> rfl

/-- **The standing conditions hold on the whole tree (PROVED)**, from those on
every cut. -/
theorem full_hyp [Fintype S] (h : InfOK W lbar k) {cT M ch m0 : ℝ}
    (hyp : ∀ T, VHypT (W.cut T cT) lbar M ch (fun _ => m0)) :
    VHypT (W.full cT) lbar M ch (fun _ => m0) := by
  have h0 := hyp 0
  let r0 : Hist S 0 := ⟨⟨0, Nat.succ_pos 0⟩, Fin.elim0⟩
  exact
  { reg := h0.reg
    mreg := h0.mreg
    x0_nonneg := h0.x0_nonneg
    x0_sum := h0.x0_sum
    work_nonneg := h0.work_nonneg
    work_sum := h0.work_sum
    σ_gt_one := h0.σ_gt_one
    ℓ_nonneg := h0.ℓ_nonneg
    able := h0.able
    ℓ_sum := h0.ℓ_sum
    δ_nonneg := h0.δ_nonneg
    lam_nonneg := h.lam_nonneg
    lam_le := h.lam_le
    kap_open := h.open_or
    pr_pos := h.pr_pos
    dc_nonneg := h0.dc_nonneg
    dc_lt_one := h0.dc_lt_one
    bc_pos := h0.bc_pos
    tlo_nonneg := h0.tlo_nonneg
    tlo_le := h0.tlo_le
    thi_le_one := h0.thi_le_one
    cap_ok := h0.cap_ok
    wage_ok := h0.wage_ok
    quota := h0.quota
    weights_cont := h0.weights_cont
    K0_le := h0.K0_le
    ψ_pos := fun _ => h0.ψ_pos r0
    ψ_le := fun _ => h0.ψ_le r0
    le_ch := h0.le_ch
    demand_ch := h0.demand_ch
    cl_pos := fun _ => h0.cl_pos r0
    cl_le := fun _ => h0.cl_le r0
    cl_demand := fun _ => h0.cl_demand r0
    floor_rent := fun n C K hC hC' hK hK' =>
      (hyp n.1).floor_rent ⟨⟨n.1, Nat.lt_succ_self _⟩, n.2⟩ C K
        (by rw [← cFl_loc]; exact hC) hC' (by rw [← kFl_loc]; exact hK) hK' }

/-- **Read in the band, the numbers are the economy's own (PROVED).** -/
theorem nums_hold_plain {V : VTree (IHist S) I κ J} {ψ : IHist S → ℝ} {M : ℝ} {z : Plan (IHist S)}
    (hr : ∀ n, Inner V n → ψ n ≤ z n 0 ∧ z n 0 ≤ M) :
    nums V (hold ψ M) z = nums V plain z ∧ capOut V (hold ψ M) z = capOut V plain z := by
  have hk := kN_plain hr
  have hs := spN_plain hr
  have hi : iN V (hold ψ M) z = iN V plain z := by funext n; unfold iN; rw [hs]
  have hy : yN V (hold ψ M) z = yN V plain z := by funext n; unfold yN; rw [hk]
  have hrn : rnN V (hold ψ M) z = rnN V plain z := by funext n; unfold rnN; rw [hk]
  have hc : capI V (hold ψ M) z = capI V plain z := by
    funext n; unfold capI; rw [hk, hi, hy, hrn]
  have hw : wgN V (hold ψ M) z = wgN V plain z := by funext n; unfold wgN; rw [hy]
  refine ⟨by unfold nums; rw [hk, hc, hw], by funext n; unfold capOut; rw [hi]⟩

end Full

/-! ## The limit -/

section Limit

variable [Fintype S] {W : VInf S I κ J} {lbar : ℝ} {k : ℕ}

/-- A history of length at most `T` as a node of the cut. -/
def cutN (T : ℕ) (n : IHist S) (h : n.1 ≤ T) : Hist S T := ⟨⟨n.1, Nat.lt_succ_of_le h⟩, n.2⟩

omit [Fintype S] in
theorem ext_cut {T : ℕ} (f : Hist S T → ℝ) {n : IHist S} (h : n.1 ≤ T) :
    CompleteLoopTreeInf.ext T f n = f (cutN T n h) := by
  unfold CompleteLoopTreeInf.ext cutN; simp only [h, ↓reduceDIte]

omit [DecidableEq I] [Fintype κ] [Fintype J] [Fintype I] in
/-- Discounted chances add up over the whole tree, for any discount below one. -/
theorem disc_sum (h : IChance (S := S) kp pp 1) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ Q, Tendsto (fun N => dsum N fun n => β ^ (itree S).rank n * pp n) atTop (𝓝 Q) := by
  refine CompleteLoopTreeRangeInfinite.dsum_tendsto
    (fun n => (mul_pos (pow_pos hβ _) (h.p_pos n)).le) (B := 1 / (1 - β)) fun N => ?_
  have hdat : ∀ t, dat t (fun n => β ^ (itree S).rank n * pp n) = β ^ t := fun t => by
    have e : dat t (fun n => β ^ (itree S).rank n * pp n) = β ^ t * dat t pp := by
      unfold dat; rw [mul_sum]; rfl
    rw [e, CompleteLoopTreeRangeInfinite.dat_p h t, mul_one]
  rw [CompleteLoopTreeRangeInfinite.dsum_eq, one_div, ← tsum_geometric_of_lt_one hβ.le hβ1]
  simp only [hdat]
  exact (summable_geometric_of_lt_one hβ.le hβ1).sum_le_tsum (range N) fun t _ => pow_nonneg hβ.le t

/-- **A safe plan for every household (PROVED).** With some labour it carries
nothing and consumes at least its least income `yl`. Without labour it starts
with some claims, carries the part `q` of them and consumes a part of the
rest. For an owner the values add up when `β (1 - δ) ^ (1 - σ) < 1`. -/
theorem safe_plan (hb : VoteBase W.toVData lbar) (h : InfOK W lbar k) (c : ℝ) {j : I} {yl : ℝ}
    (hyl : 0 < W.ℓ j → 0 < yl) (hyl0 : 0 ≤ yl)
    (hj : 0 < W.ℓ j ∨ W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1) :
    ∃ (pl low : IHist S → ℝ) (Q : ℝ), Limits (W.house c) j pl ∧ (∀ n, 0 < low n) ∧
      (∀ n r y, 1 - W.P.δ ≤ r → yl ≤ y → low n ≤ r * ain (W.house c) j pl n + y - pl n) ∧
      Tendsto (fun N => dsum N fun n => (W.house c).π j n * low n ^ (1 - W.σ j)) atTop (𝓝 Q) := by
  have hβ0 := hb.reg.β_pos j
  have hd : 0 < 1 - W.P.δ := by linarith [hb.δ_lt_one]
  have hF0 : 0 ≤ W.x0 j * W.P.K0 := mul_nonneg (hb.x0_nonneg j) hb.reg.K0_pos.le
  by_cases hl : 0 < W.ℓ j
  · have hx : ∀ n, 0 ≤ ain (W.house c) j (fun _ => (0 : ℝ)) n := fun n => by
      unfold ain
      rcases (W.house c).tr.par n with _ | m
      · exact hF0
      · exact le_rfl
    obtain ⟨Q, hQ⟩ := disc_sum (chance_of h) hβ0 (hb.β_lt_one j)
    refine ⟨fun _ => 0, fun _ => yl, yl ^ (1 - W.σ j) * Q,
      fun n => ⟨le_rfl, fun _ => mul_nonneg hd.le (hx n)⟩, fun _ => hyl hl, fun n r y hr hy => ?_, ?_⟩
    · linarith [mul_nonneg (hd.le.trans hr) (hx n)]
    · refine (hQ.const_mul _).congr fun N => ?_
      rw [← dsum_cmul]
      exact dsum_congr fun n _ => mul_comm _ _
  · have hx0 : 0 < W.x0 j * W.P.K0 := mul_pos ((hb.able j).resolve_left hl) hb.reg.K0_pos
    obtain ⟨q, ⟨hq0, hq1⟩, hqb⟩ : ∃ q, (0 < q ∧ q < 1 - W.P.δ) ∧
        W.P.β j * q ^ (1 - W.σ j) < 1 := by
      have h1 : Tendsto (fun q : ℝ => W.P.β j * q ^ (1 - W.σ j)) (𝓝[<] (1 - W.P.δ))
          (𝓝 (W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j))) :=
        ((Real.continuousAt_rpow_const _ _ (Or.inl hd.ne')).tendsto.mono_left
          nhdsWithin_le_nhds).const_mul _
      have h2 : ∀ᶠ q : ℝ in 𝓝[<] (1 - W.P.δ), q < 1 - W.P.δ := self_mem_nhdsWithin
      exact ((((eventually_gt_nhds hd).filter_mono nhdsWithin_le_nhds).and h2).and
        (h1.eventually_lt_const (hj.resolve_left hl))).exists
    set F := W.x0 j * W.P.K0 with hF
    set s := 1 - W.P.δ - q with hs
    have hs0 : 0 < s := by rw [hs]; linarith
    have hx : ∀ n, 0 < q ^ (itree S).rank n * F := fun n => mul_pos (pow_pos hq0 _) hx0
    have hain : ∀ n, ain (W.house c) j (fun n => q * (q ^ (itree S).rank n * F)) n
        = q ^ (itree S).rank n * F := fun n => by
      unfold ain
      rw [show (W.house c).tr = itree S from rfl]
      rcases hp : (itree S).par n with _ | m
      · rw [(itree S).rank_root n hp, pow_zero, one_mul]; rfl
      · rw [(itree S).rank_par n m hp, pow_succ]; ring
    obtain ⟨Q, hQ⟩ := disc_sum (chance_of h) (mul_pos hβ0 (Real.rpow_pos_of_pos hq0 _)) hqb
    refine ⟨fun n => q * (q ^ (itree S).rank n * F), fun n => s * (q ^ (itree S).rank n * F),
      (s * F) ^ (1 - W.σ j) * Q, fun n => ⟨(mul_pos hq0 (hx n)).le, fun _ => ?_⟩,
      fun n => mul_pos hs0 (hx n), fun n r y hr hy => ?_, ?_⟩
    · rw [hain]; exact mul_le_mul_of_nonneg_right hq1.le (hx n).le
    · rw [hain]
      have h1 := mul_le_mul_of_nonneg_right hr (hx n).le
      have h2 : s * (q ^ (itree S).rank n * F) = (1 - W.P.δ) * (q ^ (itree S).rank n * F)
          - q * (q ^ (itree S).rank n * F) := by rw [hs]; ring
      linarith
    · refine (hQ.const_mul _).congr fun N => ?_
      rw [← dsum_cmul]
      refine dsum_congr fun n _ => ?_
      show _ = W.P.β j ^ (itree S).rank n * W.pr n
        * (s * (q ^ (itree S).rank n * F)) ^ (1 - W.σ j)
      have e1 : (q ^ (itree S).rank n) ^ (1 - W.σ j) = (q ^ (1 - W.σ j)) ^ (itree S).rank n := by
        rw [← Real.rpow_natCast q, ← Real.rpow_natCast (q ^ (1 - W.σ j)), ← Real.rpow_mul hq0.le,
          ← Real.rpow_mul hq0.le, mul_comm]
      rw [show s * (q ^ (itree S).rank n * F) = (s * F) * q ^ (itree S).rank n by ring,
        Real.mul_rpow (mul_pos hs0 hx0).le (pow_pos hq0 _).le, e1, mul_pow]
      ring

/-- **Constants that serve every tree.** One band `[m0, M]` for capital and
levels `c ≤ cT ≤ ch` for capacity, chosen before the levies, the closures and
the chances. `votes_consumption_floor` gives them. -/
def Bands (D : VData I κ J) (lbar : ℝ) (k : ℕ) (m0 M c cT ch : ℝ) : Prop :=
  0 < m0 ∧ m0 ≤ D.P.K0 ∧ D.P.K0 ≤ M ∧ 0 < c ∧ c ≤ cT ∧
    (∀ j, 0 < D.ℓ j → 0 < yLow D lbar m0 c j) ∧
    ∀ (Nd : Type u) [Fintype Nd] [DecidableEq Nd] (V : VTree Nd I κ J), V.toVData = D →
      V.cl = (fun _ => cT) → TreeOK V.tr V.lam V.kap V.pr lbar k →
      ∑ n ∈ univ.filter (fun n => V.tr.par n = none), V.pr n ≤ 1 →
      VHypT V lbar M ch (fun _ => m0) ∧
      (∃ z a, VoteEq V plain z a ∧ Slopes V plain z a ∧
        ∀ n, CompleteLoopVoteTree.Inner V n → m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
      ∀ z a, VoteEq V plain z a →
        (∀ n, CompleteLoopVoteTree.Inner V n → m0 ≤ z n 0 ∧ z n 0 ≤ M) →
        ∀ n, NodeBounds V lbar m0 M c ch z a n

/-- **One set of constants for every ballot (PROVED).** The band for capital and the floor on
compute serve every ballot `[lo, hi]` inside the economy's own, a single split among
them. -/
theorem bands_ballot [Nonempty I] {D : VData I κ J} {lbar : ℝ} (b : VoteBase D lbar) (k : ℕ) :
    ∃ m0 M c cT ch, ∀ lo hi, D.tlo ≤ lo → lo ≤ hi → hi ≤ D.thi →
      Bands.{u} { D with tlo := lo, thi := hi } lbar k m0 M c cT ch := by
  obtain ⟨m0, M, c, cT, ch, h1, h2, h3, h4, h5, h⟩ := ballot_consumption_floor.{u} b k
  exact ⟨m0, M, c, cT, ch, fun lo hi e1 e2 e3 => ⟨h1, h2, h3, h4, h5, h lo hi e1 e2 e3⟩⟩

/-- **The limit at given constants (PROVED).** `limit_core` with its band and
its levels of capacity chosen first, so that they serve every levy, closure and
chance that keeps the limits. -/
theorem limit_core_from [DecidableEq S] [Nonempty S] [Nonempty I] (hb : VoteBase W.toVData lbar)
    (h : InfOK W lbar k)
    (hj : ∀ j, 0 < W.ℓ j ∨ W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1) {m0 M c cT ch : ℝ}
    (B : Bands.{u} W.toVData lbar k m0 M c cT ch) :
    ∃ (zT : ∀ T, Plan (Hist S T)) (aT : ∀ T, I → Hist S T → ℝ) (φ : ℕ → ℕ)
      (z : Plan (IHist S)) (a : I → IHist S → ℝ),
      0 < m0 ∧ m0 ≤ M ∧ 0 < c ∧ c ≤ cT ∧ StrictMono φ ∧
      (∀ T, VHypT (W.cut T cT) lbar M ch (fun _ => m0) ∧ VoteEq (W.cut T cT) plain (zT T) (aT T) ∧
        Slopes (W.cut T cT) plain (zT T) (aT T) ∧
        ∀ n, NodeBounds (W.cut T cT) lbar m0 M c ch (zT T) (aT T) n) ∧
      (∀ n i, Tendsto (fun q => CompleteLoopTreeInf.ext (φ q) (fun m => zT (φ q) m i) n) atTop (𝓝 (z n i))) ∧
      (∀ j n, Tendsto (fun q => CompleteLoopTreeInf.ext (φ q) (aT (φ q) j) n) atTop (𝓝 (a j n))) ∧
      W.Alloc cT z a ∧ (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
      (∀ T (m : Hist S T), m.1.val < T → ∀ i, zT T m i ∈
        Set.Icc (W.zlo m0 cT (emb T m) i) (W.zhi M ch (emb T m) i)) ∧
      (∀ n i, W.zlo m0 cT n i ≤ W.zhi M ch n i) ∧ z ∈ ZBox (W.full cT) M ch ∧
      VHypT (W.full cT) lbar M ch (fun _ => m0) ∧
      (∀ n i, z n i ∈ Set.Icc (W.zlo m0 cT n i) (W.zhi M ch n i)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, hV⟩ := B
  have hT := fun T => hV (Hist S T) (W.cut T cT) rfl rfl (cut_ok h T cT) (root_sum h T cT)
  have hyp := fun T => (hT T).1
  choose zT aT hv hs hbd using fun T => (hT T).2.1
  have hnb := fun T => (hT T).2.2 (zT T) (aT T) (hv T) (hbd T)
  set yl := fun j => W.lq * yLow W.toVData lbar m0 c j
  set rT := W.rTop m0 M
  set yT := W.yTop M
  set lo := W.zlo m0 cT
  set hi := W.zhi M ch
  set v : ℕ → IHist S → Vt I := fun T => W.vOf T cT rT yT yl lo hi (zT T) with hvdef
  let r0 : Hist S 0 := ⟨⟨0, Nat.succ_pos 0⟩, Fin.elim0⟩
  have hrT : 0 ≤ rT := (hnb 0 r0).returns.1.trans (hnb 0 r0).returns.2
  have hyl : ∀ j, yl j ≤ yT := fun j => ((hnb 0 r0).income j).1.trans ((hnb 0 r0).income j).2
  have hcch : cT ≤ ch := (hyp 0).cl_le r0
  have hmM : m0 ≤ M := h2.trans h3
  have hlohi : ∀ n i, lo n i ≤ hi n i := by
    intro n i
    fin_cases i
    · exact hmM
    · exact hcch
    · exact W.keep.lo_le hb.tlo_le n
    · show (0 : ℝ) ≤ 1; norm_num
  have hvB : ∀ T n, v T n ∈ box rT yT yl (lo n) (hi n) := fun T n =>
    ⟨clampR_mem hrT _, fun j _ => clampR_mem (hyl j) _, fun i _ => clampR_mem (hlohi _ i) _⟩
  -- plans and votes converge at every node along one subsequence of dates
  have hg0 : 0 ≤ gTop W.toVData M := by
    obtain ⟨e1, e2⟩ := (hnb 0 r0).claims (Classical.arbitrary I)
    exact e1.trans e2
  have hab : ∀ T j n, CompleteLoopTreeInf.ext T (aT T j) n ∈ Set.Icc 0 (gTop W.toVData M) :=
      fun T j n => by
    unfold CompleteLoopTreeInf.ext
    split_ifs
    · exact (hnb T _).claims j
    · exact ⟨le_rfl, hg0⟩
  obtain ⟨φ, hφ, a, vs, hvs, hla, hlv⟩ : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (a : I → IHist S → ℝ) (vs : IHist S → Vt I), (∀ n, vs n ∈ box rT yT yl (lo n) (hi n)) ∧
        (∀ j n, Tendsto (fun q => CompleteLoopTreeInf.ext (φ q) (aT (φ q) j) n) atTop
          (𝓝 (a j n))) ∧ ∀ n, Tendsto (fun q => v (φ q) n) atTop (𝓝 (vs n)) := by
    have hK : IsCompact ((Set.pi Set.univ fun _ : I => Set.pi Set.univ fun _ : IHist S =>
        Set.Icc 0 (gTop W.toVData M)) ×ˢ Set.pi Set.univ fun n : IHist S =>
          box (I := I) rT yT yl (lo n) (hi n)) :=
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).prod
        (isCompact_univ_pi fun _ => isCompact_Icc.prod
          ((isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)))
    obtain ⟨⟨a, vs⟩, ⟨-, hvs⟩, φ, hφ, hl⟩ := hK.tendsto_subseq
      (x := fun T => (fun j => CompleteLoopTreeInf.ext T (aT T j), v T))
      fun T => ⟨fun j _ n _ => hab T j n, fun n _ => hvB T n⟩
    exact ⟨φ, hφ, a, vs, fun n => hvs n trivial, fun j n =>
      tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ((continuous_fst.tendsto _).comp hl) j) n,
      fun n => tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp hl) n⟩
  set z : Plan (IHist S) := fun n i => (vs n).2.2 i with hzdef
  set zc : ℕ → Plan (IHist S) := fun q n i => (v (φ q) n).2.2 i with hzcdef
  have hfull := full_hyp h hyp
  have hin : ∀ T (m : Hist S T), Inner (W.cut T cT) m →
      m0 ≤ zT T m 0 ∧ zT T m 0 ≤ M ∧ zT T m 1 ≤ ch := by
    rintro T m ⟨kk, hkk⟩
    have e1 : kN (W.cut T cT) plain (zT T) kk = zT T m 0 := by unfold kN; rw [hkk]; rfl
    have e2 : cap (W.cut T cT) (zT T) kk = zT T m 1 := by unfold cap; rw [hkk]
    exact ⟨e1 ▸ (hnb T kk).capital.1, e1 ▸ (hnb T kk).capital.2, e2 ▸ (hnb T kk).capacity.2⟩
  have hmem : ∀ T (m : Hist S T), m.1.val < T → ∀ i, zT T m i ∈
      Set.Icc (lo (emb T m) i) (hi (emb T m) i) := by
    intro T m hm i
    have hi' := hin T m (inner_cut hm)
    fin_cases i
    · exact ⟨hi'.1, hi'.2.1⟩
    · exact ⟨build_ge (hyp T) (hv T) (fun n hn => ⟨(hin T n hn).1, (hin T n hn).2.1⟩)
        (fun n => (hnb T n).capacity.2) m, hi'.2.2⟩
    · exact (hv T).split_mem m
    · exact (hv T).share_mem m
  have hev : ∀ n : IHist S, ∀ᶠ q in atTop, n.1 < φ q := fun n =>
    eventually_atTop.2 ⟨n.1 + 1, fun q hq => lt_of_lt_of_le (show n.1 < q by omega) (hφ.id_le q)⟩
  have hhere : ∀ q (m : Hist S (φ q)), m.1.val < φ q → ∀ i,
      zc q (emb (φ q) m) i = zT (φ q) m i := by
    intro q m hm i
    show clampR (lo _ i) (hi _ i) (CompleteLoopTreeInf.ext (φ q) (fun m => zT (φ q) m i)
      (emb (φ q) m)) = _
    rw [ext_emb, clampR_eq (hmem _ m hm i)]
  have hAg : ∀ q (n : IHist S) (hq : n.1 < φ q),
      Agree (zT (φ q)) (zc q) m0 M (cutN (φ q) n hq.le) := by
    intro q n hq
    refine ⟨hhere q _ hq, ⟨(hmem _ _ hq 0).1, (hmem _ _ hq 0).2⟩, fun m hm => ?_⟩
    have hr : n.1 = m.1.val + 1 := (histTree S (φ q)).rank_par _ _ hm
    have hm' : m.1.val < φ q := by omega
    exact ⟨hhere q m hm', (hmem _ m hm' 0).1, (hmem _ m hm' 0).2⟩
  have hzc : ∀ n i, Tendsto (fun q => zc q n i) atTop (𝓝 (z n i)) := fun n i =>
    (((continuous_apply i).comp (continuous_snd.comp continuous_snd)).tendsto (vs n)).comp (hlv n)
  have hzct : Tendsto zc atTop (𝓝 z) :=
    tendsto_pi_nhds.2 fun n => tendsto_pi_nhds.2 fun i => hzc n i
  have hzcB : ∀ q, zc q ∈ ZBox (W.full cT) M ch := fun q n => by
    have hb' := (hvB (φ q) n).2.2
    exact ⟨⟨h1.le.trans (hb' 0 trivial).1, (hb' 0 trivial).2⟩, hb' 1 trivial, hb' 2 trivial,
      hb' 3 trivial⟩
  have hzB : z ∈ ZBox (W.full cT) M ch := fun n => by
    have hb' := (hvs n).2.2
    exact ⟨⟨h1.le.trans (hb' 0 trivial).1, (hb' 0 trivial).2⟩, hb' 1 trivial, hb' 2 trivial,
      hb' 3 trivial⟩
  have hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M := fun n => (hvs n).2.2 0 trivial
  have hzw : Tendsto zc atTop (𝓝[ZBox (W.full cT) M ch] z) :=
    tendsto_nhdsWithin_iff.2 ⟨hzct, Eventually.of_forall hzcB⟩
  have hnums := ((nums_cont (MM := M) hfull).continuousWithinAt hzB).tendsto.comp hzw
  obtain ⟨hnp, hcp⟩ := nums_hold_plain (V := W.full cT) (ψ := fun _ => m0) (M := M) (z := z)
    fun n _ => hband n
  have hrv : ∀ n, (vs n).1 = W.r cT z n := by
    intro n
    have t1 : Tendsto (fun q => (v (φ q) n).1) atTop (𝓝 (vs n).1) :=
      (continuous_fst.tendsto _).comp (hlv n)
    have t2 : Tendsto (fun q => (nums (W.full cT) (hold (fun _ => m0) M) (zc q)).1 n) atTop
        (𝓝 ((nums (W.full cT) (hold (fun _ => m0) M) z).1 n)) :=
      tendsto_pi_nhds.1 ((continuous_fst.tendsto _).comp hnums) n
    have t3 : ∀ᶠ q in atTop,
        (v (φ q) n).1 = (nums (W.full cT) (hold (fun _ => m0) M) (zc q)).1 n := by
      filter_upwards [hev n] with q hq
      refine Eq.trans ?_ (nums_loc (hAg q n hq) hq).1.symm
      show clampR 0 rT (CompleteLoopTreeInf.ext (φ q) _ n) = _
      rw [ext_cut _ hq.le, clampR_eq (show _ ∈ Set.Icc 0 rT from (hnb _ _).returns)]
    have := tendsto_nhds_unique (t1.congr' t3) t2
    rw [this, hnp]; rfl
  have hyv : ∀ j n, (vs n).2.1 j = W.y cT z j n := by
    intro j n
    have t1 : Tendsto (fun q => (v (φ q) n).2.1 j) atTop (𝓝 ((vs n).2.1 j)) :=
      (((continuous_apply j).comp (continuous_fst.comp continuous_snd)).tendsto _).comp (hlv n)
    have t2 : Tendsto (fun q => (nums (W.full cT) (hold (fun _ => m0) M) (zc q)).2 j n) atTop
        (𝓝 ((nums (W.full cT) (hold (fun _ => m0) M) z).2 j n)) :=
      tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp hnums) j) n
    have t3 : ∀ᶠ q in atTop,
        (v (φ q) n).2.1 j = (nums (W.full cT) (hold (fun _ => m0) M) (zc q)).2 j n := by
      filter_upwards [hev n] with q hq
      refine Eq.trans ?_ ((nums_loc (hAg q n hq) hq).2 j).symm
      show clampR (yl j) yT (CompleteLoopTreeInf.ext (φ q) _ n) = _
      rw [ext_cut _ hq.le, clampR_eq (show _ ∈ Set.Icc (yl j) yT from (hnb _ _).income j)]
    have := tendsto_nhds_unique (t1.congr' t3) t2
    rw [this, hnp]; rfl
  have hclear : ∀ n, z n 0 = ∑ j, a j n := by
    intro n
    have t2 : Tendsto (fun q => ∑ j, CompleteLoopTreeInf.ext (φ q) (aT (φ q) j) n) atTop
        (𝓝 (∑ j, a j n)) := tendsto_finsetSum _ fun j _ => hla j n
    have t3 : ∀ᶠ q in atTop, zc q n 0 = ∑ j, CompleteLoopTreeInf.ext (φ q) (aT (φ q) j) n := by
      filter_upwards [hev n] with q hq
      refine ((hAg q n hq).here 0).trans ?_
      rw [(hv _).clear]
      exact sum_congr rfl fun j _ => (ext_cut _ hq.le).symm
    exact tendsto_nhds_unique (hzc n 0) (t2.congr' (t3.mono fun q e => e.symm))
  have hbuild : ∀ n, z n 1 = capOut (W.full cT) plain z n := by
    intro n
    have hco := ((capOut_cont (MM := M) hfull n).continuousWithinAt hzB).tendsto.comp hzw
    have t3 : ∀ᶠ q in atTop, zc q n 1 = capOut (W.full cT) (hold (fun _ => m0) M) (zc q) n := by
      filter_upwards [hev n] with q hq
      refine ((hAg q n hq).here 1).trans ?_
      rw [(hv _).build]
      exact (capOut_loc (hAg q n hq) hq).symm
    have := tendsto_nhds_unique (hzc n 1) (hco.congr' (t3.mono fun q e => e.symm))
    rw [this, hcp]
  -- plans stay best
  have hylp : ∀ j, 0 ≤ yl j := fun j => by
    rcases (hb.ℓ_nonneg j).eq_or_lt with e | e
    · show 0 ≤ W.lq * yLow W.toVData lbar m0 c j
      unfold yLow; rw [← e, zero_mul, mul_zero]
    · exact (mul_pos W.keep.lq_pos (h6 j e)).le
  have hplan : ∀ j, Limits (W.house cT) j (a j) ∧
      (∀ n, 0 < cN (W.house cT) (W.r cT z) (W.y cT z) j (a j) n) ∧
      ∀ b, Limits (W.house cT) j b → (∀ n, 0 < cN (W.house cT) (W.r cT z) (W.y cT z) j b n) →
        ∀ ε > 0, ∀ᶠ N in atTop, dsum N (fun n => (W.house cT).π j n
            * crraUtility (W.σ j) (cN (W.house cT) (W.r cT z) (W.y cT z) j b n))
          ≤ dsum N (fun n => (W.house cT).π j n
            * crraUtility (W.σ j) (cN (W.house cT) (W.r cT z) (W.y cT z) j (a j) n)) + ε := fun j => by
    obtain ⟨pl, low, Q, hp1, hp2, hp3, hp4⟩ := safe_plan hb h cT
      (fun e => mul_pos W.keep.lq_pos (h6 j e)) (hylp j) (hj j)
    refine CompleteLoopTreeCatch.catch_limit (E := W.house cT) (j := j) (σ := W.σ j) rfl
      (hb.σ_gt_one j) (fun n => mul_pos (pow_pos (hb.reg.β_pos j) _) (h.pr_pos n))
      (mul_nonneg (hb.x0_nonneg j) hb.reg.K0_pos.le) (sub_nonneg.mpr hb.reg.δ_le_one) hφ
      (rT := fun T => (nums (W.cut T cT) plain (zT T)).1)
      (yT := fun T => (nums (W.cut T cT) plain (zT T)).2) (aT := fun T => aT T j)
      (fun T n => (hnb T n).returns.1) (fun T n => (hylp j).trans ((hnb T n).income j).1)
      (fun T => (hv T).best j) (r := W.r cT z) (y := W.y cT z) (a := a j) (fun n => ?_)
      (fun n => ?_) (hla j) hp1 hp2 (fun T n => hp3 _ _ _ (return_ge (hyp T) (hv T) (hbd T) n)
        ((hnb T n).income j).1) hp4
    · rw [← hrv]
      refine ((continuous_fst.tendsto _).comp (hlv n)).congr' ?_
      filter_upwards [hev n] with q hq
      show clampR 0 rT (CompleteLoopTreeInf.ext (φ q) _ n) = _
      rw [ext_cut _ hq.le, clampR_eq (show _ ∈ Set.Icc 0 rT from (hnb _ _).returns)]
    · rw [← hyv]
      refine ((((continuous_apply j).comp (continuous_fst.comp continuous_snd)).tendsto _).comp
        (hlv n)).congr' ?_
      filter_upwards [hev n] with q hq
      show clampR (yl j) yT (CompleteLoopTreeInf.ext (φ q) _ n) = _
      rw [ext_cut _ hq.le, clampR_eq (show _ ∈ Set.Icc (yl j) yT from (hnb _ _).income j)]
  have hc := fun j => (hplan j).2.1
  refine ⟨zT, aT, φ, z, a, h1, hmM, h4, h5, hφ,
    fun T => ⟨hyp T, hv T, hs T, hnb T⟩, fun n i => ?_, hla, ?_, hband, hmem, hlohi, hzB, hfull,
    fun n i => (hvs n).2.2 i trivial⟩
  · refine (hzc n i).congr' ?_
    filter_upwards [hev n] with q hq
    show clampR _ _ _ = _
    rw [ext_cut _ hq.le]
    exact clampR_eq (hmem _ (cutN (φ q) n hq.le) hq i)
  · exact
    { limits := fun j => (hplan j).1
      pos := hc
      best := fun j b hl hp ε hε => by
        have e : ∀ p : IHist S → ℝ, (∀ n, 0 < cN (W.house cT) (W.r cT z) (W.y cT z) j p n) → ∀ N,
            valN (W.at cT z (W.y cT z)) 0 j p N = dsum N fun n => (W.house cT).π j n
              * crraUtility (W.σ j) (cN (W.house cT) (W.r cT z) (W.y cT z) j p n) :=
          fun p hp N => dsum_congr fun n _ => congrArg _ (crraE_eq (hp n))
        filter_upwards [(hplan j).2.2 b hl hp ε hε] with N hN
        rw [e b hp, e (a j) (hc j)]; exact hN
      clear := hclear
      build := hbuild
      split_mem := fun n => (hvs n).2.2 2 trivial
      share_mem := fun n => (hvs n).2.2 3 trivial }

end Limit

/-! ## The ballots' slopes with no last date -/

section SlopesDef

variable [Fintype S] (W : VInf S I κ J) (c : ℝ)

/-- **The households, the claims, capacity and the ranges in the limit
(PROVED).** Every cut has a vote equilibrium; a subsequence of them converges
node by node; the limit keeps the band, every household's limits, positive
consumption and catching up, the claims adding up to capital, the build law
and the ranges. -/
theorem limit_core [DecidableEq S] [Nonempty S] [Nonempty I] (hb : VoteBase W.toVData lbar)
    (h : InfOK W lbar k)
    (hj : ∀ j, 0 < W.ℓ j ∨ W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1) :
    ∃ (m0 M c cT ch : ℝ) (zT : ∀ T, Plan (Hist S T)) (aT : ∀ T, I → Hist S T → ℝ) (φ : ℕ → ℕ)
      (z : Plan (IHist S)) (a : I → IHist S → ℝ),
      0 < m0 ∧ m0 ≤ M ∧ 0 < c ∧ c ≤ cT ∧ StrictMono φ ∧
      (∀ T, VHypT (W.cut T cT) lbar M ch (fun _ => m0) ∧ VoteEq (W.cut T cT) plain (zT T) (aT T) ∧
        Slopes (W.cut T cT) plain (zT T) (aT T) ∧
        ∀ n, NodeBounds (W.cut T cT) lbar m0 M c ch (zT T) (aT T) n) ∧
      (∀ n i, Tendsto (fun q => CompleteLoopTreeInf.ext (φ q) (fun m => zT (φ q) m i) n) atTop (𝓝 (z n i))) ∧
      (∀ j n, Tendsto (fun q => CompleteLoopTreeInf.ext (φ q) (aT (φ q) j) n) atTop (𝓝 (a j n))) ∧
      W.Alloc cT z a ∧ (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
      (∀ T (m : Hist S T), m.1.val < T → ∀ i, zT T m i ∈
        Set.Icc (W.zlo m0 cT (emb T m) i) (W.zhi M ch (emb T m) i)) ∧
      (∀ n i, W.zlo m0 cT n i ≤ W.zhi M ch n i) ∧ z ∈ ZBox (W.full cT) M ch ∧
      VHypT (W.full cT) lbar M ch (fun _ => m0) ∧
      (∀ n i, z n i ∈ Set.Icc (W.zlo m0 cT n i) (W.zhi M ch n i)) := by
  obtain ⟨m0, M, c, cT, ch, B⟩ := votes_consumption_floor.{u} hb k
  exact ⟨m0, M, c, cT, ch, limit_core_from hb h hj B⟩

/-- **What one more unit of investment at `n` is worth, with no last date**: the
owners pay now and incomes rise at the next nodes, one for each shock. -/
noncomputable def VInf.dInv (ρ : IHist S → ℝ → ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ)
    (n : IHist S) (j : I) : ℝ :=
  -(mu (W.full c) ρ z a j n * xN (W.full c) ρ z a n j)
    + ∑ s, mu (W.full c) ρ z a j (ich n s) * mInc (W.full c) ρ z a (ich n s) j / W.bc

/-- **The ballots through their slopes, with no last date.** -/
structure VInf.Slopes (z : Plan (IHist S)) (a : I → IHist S → ℝ) : Prop where
  split_up : ∀ n G, VotingPower.Decisive ((W.rl n).weights (xN (W.full c) plain z a n))
    (W.rl n).quota G → (∀ i ∈ G, 0 < dSplit (W.full c) plain z a n i) → z n 2 = W.hi n
  split_down : ∀ n G, VotingPower.Decisive ((W.rl n).weights (xN (W.full c) plain z a n))
    (W.rl n).quota G → (∀ i ∈ G, dSplit (W.full c) plain z a n i < 0) → z n 2 = W.lo n
  invest_up : ∀ n G, VotingPower.Decisive ((W.rl n).weights (xN (W.full c) plain z a n))
    (W.rl n).quota G → (∀ i ∈ G, 0 < W.dInv c plain z a n i) → z n 3 = 1
  invest_down : ∀ n G, VotingPower.Decisive ((W.rl n).weights (xN (W.full c) plain z a n))
    (W.rl n).quota G → (∀ i ∈ G, W.dInv c plain z a n i < 0) → z n 3 = 0

end SlopesDef

section Children

variable {T : ℕ}

omit [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] in
/-- Summing over the next nodes of a cut is summing over the next shock. -/
theorem children_sum [Fintype S] [DecidableEq S] (n : Hist S T) (hn : n.1.val < T)
    (f : Hist S T → ℝ) :
    ∑ k, (if histPar k = some n then f k else 0) = ∑ s, f (CompleteLoopRepairRisk.child n hn s) := by
  classical
  rw [← sum_filter]
  have himg : univ.filter (fun k => histPar k = some n)
      = univ.image (CompleteLoopRepairRisk.child n hn) := by
    refine Finset.ext fun k => ?_
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hk
      obtain ⟨s, hs⟩ := CompleteLoopRepairRisk.nodeList_par (S := S) (T := T) hk
      refine ⟨s, CompleteLoopRepairRisk.nodeList_injective ?_⟩
      rw [CompleteLoopRepairRisk.nodeList_child, hs]
    · rintro ⟨s, rfl⟩
      exact CompleteLoopRepairRisk.par_child n hn s
  rw [himg, sum_image]
  intro s _ s' _ hss
  have := congrArg CompleteLoopRepairRisk.nodeList hss
  rw [CompleteLoopRepairRisk.nodeList_child, CompleteLoopRepairRisk.nodeList_child] at this
  exact (List.cons.inj this).1

omit [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] in
theorem emb_child (n : Hist S T) (hn : n.1.val < T) (s : S) :
    emb T (CompleteLoopRepairRisk.child n hn s) = ich (emb T n) s := rfl

end Children

/-! ## Marginal values agree at nodes far from the last date -/

section LocalMarginal

variable {W : VInf S I κ J} {c m0 M : ℝ} {T : ℕ} {z : Plan (Hist S T)} {z' : Plan (IHist S)}
  {n : Hist S T} {a : I → Hist S T → ℝ}

theorem ain_loc (W : VInf S I κ J) (c : ℝ) (j : I) (a : Hist S T → ℝ) (n : Hist S T)
    (u u' : I → ℝ → ℝ) :
    ain (frame (W.full c) u) j (CompleteLoopTreeInf.ext T a) (emb T n) = ain (frame (W.cut T c) u') j a n := by
  unfold ain
  rw [show (frame (W.full c) u).tr.par (emb T n) = (histPar n).map (emb T) from emb_par T n,
    show (frame (W.cut T c) u').tr.par n = histPar n from rfl]
  rcases histPar n with _ | m
  · rfl
  · simp only [Option.map_some]; rw [ext_emb]

variable (hA : Agree z z' m0 M n)
include hA

theorem xN_loc (j : I) :
    xN (W.full c) (hold (fun _ => m0) M) z' (fun j => CompleteLoopTreeInf.ext T (a j)) (emb T n) j
      = xN (W.cut T c) plain z a n j := by
  unfold xN; rw [kN_loc hA, ain_loc W c j (a j) n _ (fun j => crraUtility ((W.cut T c).σ j))]

theorem mu_loc [Nonempty S] (hn : n.1.val < T) (j : I) :
    mu (W.full c) (hold (fun _ => m0) M) z' (fun j => CompleteLoopTreeInf.ext T (a j)) j (emb T n)
      = mu (W.cut T c) plain z a j n := by
  unfold mu cN
  simp only [(nums_loc hA hn).1, (nums_loc hA hn).2 j,
    ain_loc W c j (a j) n _ (fun j => crraUtility ((W.cut T c).σ j)), ext_emb]
  rfl

theorem dSplit_loc [Nonempty S] (hn : n.1.val < T) (j : I) :
    dSplit (W.full c) (hold (fun _ => m0) M) z' (fun j => CompleteLoopTreeInf.ext T (a j)) (emb T n) j
      = dSplit (W.cut T c) plain z a n j := by
  unfold dSplit; rw [mu_loc hA hn, xN_loc hA]; rfl

theorem mpc_loc :
    mpc (W.full c) (hold (fun _ => m0) M) z' (emb T n) = mpc (W.cut T c) plain z n := by
  unfold mpc; rw [kN_loc hA, cap_loc hA]; rfl

theorem mInc_loc (j : I) :
    mInc (W.full c) (hold (fun _ => m0) M) z' (fun j => CompleteLoopTreeInf.ext T (a j)) (emb T n) j
      = mInc (W.cut T c) plain z a n j := by
  unfold mInc; rw [xN_loc hA, mpc_loc hA, hA.here 2]; rfl

end LocalMarginal

/-- **The value of investment agrees two dates before the last (PROVED).** -/
theorem dInv_loc [Fintype S] [DecidableEq S] [Nonempty S] {W : VInf S I κ J} {c m0 M : ℝ} {T : ℕ}
    {z : Plan (Hist S T)} {z' : Plan (IHist S)} {n : Hist S T} {a : I → Hist S T → ℝ}
    (hn : n.1.val + 1 < T) (hA : Agree z z' m0 M n)
    (hAc : ∀ s, Agree z z' m0 M (CompleteLoopRepairRisk.child n (by omega) s)) (j : I) :
    W.dInv c (hold (fun _ => m0) M) z' (fun j => CompleteLoopTreeInf.ext T (a j)) (emb T n) j
      = dInv (W.cut T c) plain z a n j := by
  unfold VInf.dInv dInv
  rw [mu_loc hA (by omega), xN_loc hA]
  congr 1
  refine Eq.trans ?_ ((children_sum n (by omega) (fun k => mu (W.cut T c) plain z a j k
    * mInc (W.cut T c) plain z a k j / (W.cut T c).bc)).symm.trans
    (sum_congr rfl fun k _ => by
      split_ifs with h1 h2 h2 <;> first | rfl | (exact absurd h1 h2) | (exact absurd h2 h1)))
  refine sum_congr rfl fun s _ => ?_
  rw [← emb_child n (by omega) s, mu_loc (hAc s) (by show n.1.val + 1 < T; exact hn),
    mInc_loc (hAc s)]
  rfl

/-! ## The slopes in the limit -/

section HoldPlain

variable {W : VInf S I κ J} {c m0 M : ℝ} {z : Plan (IHist S)} {a : I → IHist S → ℝ}
  (hr : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M)
include hr

/-- **Read in the band, the marginal values are the economy's own (PROVED).** -/
theorem marg_hold_plain [Fintype S] :
    xN (W.full c) (hold (fun _ => m0) M) z a = xN (W.full c) plain z a ∧
    mu (W.full c) (hold (fun _ => m0) M) z a = mu (W.full c) plain z a ∧
    dSplit (W.full c) (hold (fun _ => m0) M) z a = dSplit (W.full c) plain z a ∧
    W.dInv c (hold (fun _ => m0) M) z a = W.dInv c plain z a := by
  have hr' : ∀ n, Inner (W.full c) n → m0 ≤ z n 0 ∧ z n 0 ≤ M := fun n _ => hr n
  have hk := kN_plain (V := W.full c) hr'
  have hn := (nums_hold_plain (V := W.full c) hr').1
  have hx : xN (W.full c) (hold (fun _ => m0) M) z a = xN (W.full c) plain z a := by
    funext n j; unfold xN; rw [hk]
  have hmu : mu (W.full c) (hold (fun _ => m0) M) z a = mu (W.full c) plain z a := by
    funext j n; unfold mu; rw [hn]
  have hmp : mpc (W.full c) (hold (fun _ => m0) M) z = mpc (W.full c) plain z := by
    funext k; unfold mpc; rw [hk]
  have hmi : mInc (W.full c) (hold (fun _ => m0) M) z a = mInc (W.full c) plain z a := by
    funext k j; unfold mInc; rw [hx, hmp]
  refine ⟨hx, hmu, by funext n j; unfold dSplit; rw [hmu, hx], by
    funext n j; unfold VInf.dInv; rw [hmu, hx, hmi]⟩

end HoldPlain

omit [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] in
/-- A limit of a sequence that is eventually constant is that constant. -/
theorem lim_of_ev {f : ℕ → ℝ} {L C : ℝ} (hf : Tendsto f atTop (𝓝 L))
    (he : ∀ᶠ q in atTop, f q = C) : L = C :=
  tendsto_nhds_unique hf (tendsto_const_nhds.congr' (he.mono fun _ e => e.symm))

omit [DecidableEq I] [Fintype κ] [Fintype J] in
/-- A coalition decisive at the limit weights is decisive along the way. -/
theorem decisive_ev {w : ℕ → I → ℝ} {w0 : I → ℝ} {q : ℝ} {G : Finset I}
    (hw : ∀ j, Tendsto (fun k => w k j) atTop (𝓝 (w0 j)))
    (h : VotingPower.Decisive w0 q G) : ∀ᶠ k in atTop, VotingPower.Decisive (w k) q G := by
  unfold VotingPower.Decisive VotingPower.weight at *
  have t : Tendsto (fun k => ∑ i ∈ G, w k i - q * ∑ i ∈ univ, w k i) atTop
      (𝓝 (∑ i ∈ G, w0 i - q * ∑ i ∈ univ, w0 i)) :=
    (tendsto_finsetSum _ fun i _ => hw i).sub ((tendsto_finsetSum _ fun i _ => hw i).const_mul q)
  filter_upwards [t.eventually (lt_mem_nhds (sub_pos.mpr h))] with k hk
  linarith

section SlopesLimit

variable [Fintype S] [DecidableEq S] [Nonempty S] {W : VInf S I κ J} {lbar m0 M c cT ch : ℝ}
  {zT : ∀ T, Plan (Hist S T)} {aT : ∀ T, I → Hist S T → ℝ} {φ : ℕ → ℕ} {z : Plan (IHist S)}
  {a : I → IHist S → ℝ}

/-- **The slopes pass to the limit (PROVED).** A coalition decisive at the
limit whose members all gain from moving a ballot one way is decisive on the
cuts far enough out, its members gain there too, so the ballot sits at that
end on every such cut and in the limit. -/
theorem slopes_of_limit (hm0 : 0 < m0) (hφ : StrictMono φ)
    (hT : ∀ T, VHypT (W.cut T cT) lbar M ch (fun _ => m0) ∧ VoteEq (W.cut T cT) plain (zT T) (aT T) ∧
      Slopes (W.cut T cT) plain (zT T) (aT T) ∧
      ∀ n, NodeBounds (W.cut T cT) lbar m0 M c ch (zT T) (aT T) n)
    (hzl : ∀ n i, Tendsto (fun q => CompleteLoopTreeInf.ext (φ q) (fun m => zT (φ q) m i) n) atTop
      (𝓝 (z n i)))
    (hal : ∀ j n, Tendsto (fun q => CompleteLoopTreeInf.ext (φ q) (aT (φ q) j) n) atTop (𝓝 (a j n)))
    (hA : W.Alloc cT z a) (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M)
    (hmem : ∀ T (m : Hist S T), m.1.val < T → ∀ i,
      zT T m i ∈ Set.Icc (W.zlo m0 cT (emb T m) i) (W.zhi M ch (emb T m) i))
    (hlohi : ∀ n i, W.zlo m0 cT n i ≤ W.zhi M ch n i) (hzB : z ∈ ZBox (W.full cT) M ch)
    (hfull : VHypT (W.full cT) lbar M ch (fun _ => m0))
    (hzbox : ∀ n i, z n i ∈ Set.Icc (W.zlo m0 cT n i) (W.zhi M ch n i)) :
    W.Slopes cT z a := by
  set lo := W.zlo m0 cT
  set hi := W.zhi M ch
  set zc : ℕ → Plan (IHist S) := fun q m i =>
    clampR (lo m i) (hi m i) (CompleteLoopTreeInf.ext (φ q) (fun x => zT (φ q) x i) m) with hzcdef
  set ac : ℕ → I → IHist S → ℝ := fun q j => CompleteLoopTreeInf.ext (φ q) (aT (φ q) j) with hacdef
  set ρ : IHist S → ℝ → ℝ := hold (fun _ => m0) M
  have hev : ∀ (n : IHist S) (d : ℕ), ∀ᶠ q in atTop, n.1 + d < φ q := fun n d =>
    eventually_atTop.2 ⟨n.1 + d + 1, fun q hq => lt_of_lt_of_le (show n.1 + d < q by omega)
      (hφ.id_le q)⟩
  have hclc : ∀ n i, Continuous (clampR (lo n i) (hi n i)) := fun n i =>
    continuous_const.max (continuous_id.min continuous_const)
  have hzc : ∀ n i, Tendsto (fun q => zc q n i) atTop (𝓝 (z n i)) := fun n i => by
    have := ((hclc n i).tendsto _).comp (hzl n i)
    rwa [clampR_eq (hzbox n i)] at this
  have hzct : Tendsto zc atTop (𝓝 z) :=
    tendsto_pi_nhds.2 fun n => tendsto_pi_nhds.2 fun i => hzc n i
  have hzcB : ∀ q, zc q ∈ ZBox (W.full cT) M ch := fun q n => by
    have hb' : ∀ i, zc q n i ∈ Set.Icc (lo n i) (hi n i) := fun i => clampR_mem (hlohi n i) _
    exact ⟨⟨hm0.le.trans (hb' 0).1, (hb' 0).2⟩, hb' 1, hb' 2, hb' 3⟩
  have hhere : ∀ q (m : Hist S (φ q)), m.1.val < φ q → ∀ i,
      zc q (emb (φ q) m) i = zT (φ q) m i := by
    intro q m hm i
    show clampR (lo _ i) (hi _ i) (CompleteLoopTreeInf.ext (φ q) (fun m => zT (φ q) m i)
      (emb (φ q) m)) = _
    rw [ext_emb, clampR_eq (hmem _ m hm i)]
  have hAg : ∀ q (m : Hist S (φ q)), m.1.val < φ q → Agree (zT (φ q)) (zc q) m0 M m := by
    intro q m hq
    refine ⟨hhere q m hq, ⟨(hmem _ m hq 0).1, (hmem _ m hq 0).2⟩, fun p hp => ?_⟩
    have hr : m.1.val = p.1.val + 1 := (histTree S (φ q)).rank_par _ _ hp
    have hp' : p.1.val < φ q := by omega
    exact ⟨hhere q p hp', (hmem _ p hp' 0).1, (hmem _ p hp' 0).2⟩
  -- the whole tree's quantities at the clamped plans converge
  have hzw : Tendsto zc atTop (𝓝[ZBox (W.full cT) M ch] z) :=
    tendsto_nhdsWithin_iff.2 ⟨hzct, Eventually.of_forall hzcB⟩
  have hnums := ((nums_cont (MM := M) hfull).continuousWithinAt hzB).tendsto.comp hzw
  have hN1 : ∀ m, Tendsto (fun q => (nums (W.full cT) ρ (zc q)).1 m) atTop
      (𝓝 ((nums (W.full cT) ρ z).1 m)) := fun m =>
    tendsto_pi_nhds.1 ((continuous_fst.tendsto _).comp hnums) m
  have hN2 : ∀ j m, Tendsto (fun q => (nums (W.full cT) ρ (zc q)).2 j m) atTop
      (𝓝 ((nums (W.full cT) ρ z).2 j m)) := fun j m =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp hnums) j) m
  have hkN : ∀ m, Tendsto (fun q => kN (W.full cT) ρ (zc q) m) atTop
      (𝓝 (kN (W.full cT) ρ z m)) := fun m =>
    ((continuousOn_univ.1 (kN_cont (V := W.full cT) (ψ := fun _ => m0) (M := M) m)).tendsto z).comp
      hzct
  have hcap : ∀ m, Tendsto (fun q => cap (W.full cT) (zc q) m) atTop (𝓝 (cap (W.full cT) z m)) :=
    fun m => ((continuousOn_univ.1 (cap_cont (V := W.full cT) m)).tendsto z).comp hzct
  have hain : ∀ (u : I → ℝ → ℝ) j m, Tendsto (fun q => ain (frame (W.full cT) u) j (ac q j) m)
      atTop (𝓝 (ain (frame (W.full cT) u) j (a j) m)) := by
    intro u j m
    unfold ain
    rcases (frame (W.full cT) u).tr.par m with _ | p
    · exact tendsto_const_nhds
    · exact hal j p
  have hKp : ∀ m, 0 < kN (W.full cT) ρ z m := fun m => kN_pos hfull z m
  have hCp : ∀ m, 0 < cap (W.full cT) z m := fun m => cap_pos hfull hzB m
  have hxN : ∀ m j, Tendsto (fun q => xN (W.full cT) ρ (zc q) (ac q) m j) atTop
      (𝓝 (xN (W.full cT) ρ z a m j)) := fun m j =>
    (hain _ j m).div (hkN m) (hKp m).ne'
  obtain ⟨ex, emu, eds, edi⟩ := marg_hold_plain (W := W) (c := cT) (a := a) hband
  have hnp := (nums_hold_plain (V := W.full cT) (ψ := fun _ => m0) (M := M) (z := z)
    fun n _ => hband n).1
  have hcN : ∀ j m, Tendsto (fun q => cN (frame (W.full cT) fun j => crraUtility (W.σ j))
      (nums (W.full cT) ρ (zc q)).1 (nums (W.full cT) ρ (zc q)).2 j (ac q j) m) atTop
      (𝓝 (cN (frame (W.full cT) fun j => crraUtility (W.σ j))
        (nums (W.full cT) ρ z).1 (nums (W.full cT) ρ z).2 j (a j) m)) := fun j m =>
    (((hN1 m).mul (hain _ j m)).add (hN2 j m)).sub (hal j m)
  have hcNp : ∀ j m, 0 < cN (frame (W.full cT) fun j => crraUtility (W.σ j))
      (nums (W.full cT) ρ z).1 (nums (W.full cT) ρ z).2 j (a j) m := fun j m => by
    rw [hnp]; exact hA.pos j m
  have hmu : ∀ j m, Tendsto (fun q => mu (W.full cT) ρ (zc q) (ac q) j m) atTop
      (𝓝 (mu (W.full cT) ρ z a j m)) := fun j m =>
    tendsto_const_nhds.mul ((hcN j m).rpow_const (Or.inl (hcNp j m).ne'))
  have hdS : ∀ m j, Tendsto (fun q => dSplit (W.full cT) ρ (zc q) (ac q) m j) atTop
      (𝓝 (dSplit (W.full cT) ρ z a m j)) := fun m j =>
    (hmu j m).mul (tendsto_const_nhds.sub (hxN m j))
  have hmpc : ∀ m, Tendsto (fun q => mpc (W.full cT) ρ (zc q) m) atTop
      (𝓝 (mpc (W.full cT) ρ z m)) := fun m =>
    tendsto_const_nhds.mul
      (((hfull.mreg.bs_cont.continuousAt (Ioi_mem_nhds (hKp m))).tendsto.comp (hkN m)).mul
        ((hcap m).rpow_const (Or.inl (hCp m).ne')))
  have hmInc : ∀ m j, Tendsto (fun q => mInc (W.full cT) ρ (zc q) (ac q) m j) atTop
      (𝓝 (mInc (W.full cT) ρ z a m j)) := fun m j =>
    ((hxN m j).mul ((((tendsto_const_nhds.sub ((hzc m 2).mul tendsto_const_nhds)).mul (hmpc m)).add
      ((tendsto_const_nhds.mul (hmpc m)).sub tendsto_const_nhds)))).add
      (tendsto_const_nhds.mul (((tendsto_const_nhds.sub ((tendsto_const_nhds.sub (hzc m 2)).mul
        tendsto_const_nhds)).mul (hmpc m))))
  have hdI : ∀ m j, Tendsto (fun q => W.dInv cT ρ (zc q) (ac q) m j) atTop
      (𝓝 (W.dInv cT ρ z a m j)) := fun m j =>
    (((hmu j m).mul (hxN m j)).neg).add
      (tendsto_finsetSum _ fun s _ => ((hmu j (ich m s)).mul (hmInc (ich m s) j)).div_const _)
  have hwt : ∀ m j, Tendsto (fun q => (W.rl m).weights (xN (W.full cT) ρ (zc q) (ac q) m) j) atTop
      (𝓝 ((W.rl m).weights (xN (W.full cT) ρ z a m) j)) := fun m j =>
    ((W.keep.cont hfull.weights_cont m j).tendsto _).comp (tendsto_pi_nhds.2 fun j => hxN m j)
  -- the slopes on the cuts, read on the whole tree
  have hcut : ∀ (n : IHist S) q (hq : n.1 < φ q),
      xN (W.full cT) ρ (zc q) (ac q) n = xN (W.cut (φ q) cT) plain (zT (φ q)) (aT (φ q))
        (cutN (φ q) n hq.le) ∧
      dSplit (W.full cT) ρ (zc q) (ac q) n
        = dSplit (W.cut (φ q) cT) plain (zT (φ q)) (aT (φ q)) (cutN (φ q) n hq.le) := by
    intro n q hq
    exact ⟨funext fun j => xN_loc (hAg q (cutN (φ q) n hq.le) hq) j,
      funext fun j => dSplit_loc (hAg q (cutN (φ q) n hq.le) hq) hq j⟩
  have hcutI : ∀ (n : IHist S) q (hq : n.1 + 1 < φ q),
      W.dInv cT ρ (zc q) (ac q) n
        = dInv (W.cut (φ q) cT) plain (zT (φ q)) (aT (φ q)) (cutN (φ q) n (by omega)) := by
    intro n q hq
    exact funext fun j => dInv_loc (n := cutN (φ q) n (by omega)) hq
      (hAg q (cutN (φ q) n (by omega)) (by show n.1 < φ q; omega))
      (fun s => hAg q (CompleteLoopRepairRisk.child (cutN (φ q) n (by omega)) (by
        show n.1 < φ q; omega) s) (by show n.1 + 1 < φ q; exact hq)) j
  refine ⟨fun n G hG hp => ?_, fun n G hG hp => ?_, fun n G hG hp => ?_, fun n G hG hp => ?_⟩
  all_goals rw [← ex] at hG
  · rw [← eds] at hp
    refine lim_of_ev (hzc n 2) ?_
    filter_upwards [hev n 0, decisive_ev (hwt n) hG, (eventually_all_finset G).2 fun i hi =>
      (hdS n i).eventually (lt_mem_nhds (hp i hi))] with q hq hd hgain
    have hq' : n.1 < φ q := by omega
    obtain ⟨e1, e2⟩ := hcut n q hq'
    refine Eq.trans (hhere q (cutN (φ q) n hq'.le) hq' 2) ?_
    rw [e1] at hd
    exact (hT (φ q)).2.2.1.split_up _ G hd fun i hi => by rw [← e2]; exact hgain i hi
  · rw [← eds] at hp
    refine lim_of_ev (hzc n 2) ?_
    filter_upwards [hev n 0, decisive_ev (hwt n) hG, (eventually_all_finset G).2 fun i hi =>
      (hdS n i).eventually (gt_mem_nhds (hp i hi))] with q hq hd hgain
    have hq' : n.1 < φ q := by omega
    obtain ⟨e1, e2⟩ := hcut n q hq'
    refine Eq.trans (hhere q (cutN (φ q) n hq'.le) hq' 2) ?_
    rw [e1] at hd
    exact (hT (φ q)).2.2.1.split_down _ G hd fun i hi => by rw [← e2]; exact hgain i hi
  · rw [← edi] at hp
    refine lim_of_ev (hzc n 3) ?_
    filter_upwards [hev n 1, decisive_ev (hwt n) hG, (eventually_all_finset G).2 fun i hi =>
      (hdI n i).eventually (lt_mem_nhds (hp i hi))] with q hq hd hgain
    have hq' : n.1 < φ q := by omega
    obtain ⟨e1, -⟩ := hcut n q hq'
    refine Eq.trans (hhere q (cutN (φ q) n hq'.le) hq' 3) ?_
    rw [e1] at hd
    exact (hT (φ q)).2.2.1.invest_up _ G hd fun i hi => by
      rw [← hcutI n q hq]; exact hgain i hi
  · rw [← edi] at hp
    refine lim_of_ev (hzc n 3) ?_
    filter_upwards [hev n 1, decisive_ev (hwt n) hG, (eventually_all_finset G).2 fun i hi =>
      (hdI n i).eventually (gt_mem_nhds (hp i hi))] with q hq hd hgain
    have hq' : n.1 < φ q := by omega
    obtain ⟨e1, -⟩ := hcut n q hq'
    refine Eq.trans (hhere q (cutN (φ q) n hq'.le) hq' 3) ?_
    rw [e1] at hd
    exact (hT (φ q)).2.2.1.invest_down _ G hd fun i hi => by
      rw [← hcutI n q hq]; exact hgain i hi

end SlopesLimit

/-! ## From slopes to no gain, through the gain bound -/

section Sums

variable [Fintype S]

omit [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] in
theorem dat_one {t : ℕ} {n : IHist S} (ht : n.1 = t) (f : IHist S → ℝ)
    (hf : ∀ k : IHist S, k.1 = t → k ≠ n → f k = 0) : dat t f = f n := by
  subst ht
  unfold dat
  rw [sum_eq_single n.2]
  · intro h _ hne
    refine hf _ rfl fun e => hne ?_
    exact eq_of_heq (Sigma.mk.inj e).2
  · intro h; exact absurd (mem_univ _) h

omit [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] in
theorem dat_none {t : ℕ} (f : IHist S → ℝ) (hf : ∀ k : IHist S, k.1 = t → f k = 0) :
    dat t f = 0 := sum_eq_zero fun _ _ => hf _ rfl

omit [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] in
/-- A sum to a depth of something that lives at one node. -/
theorem dsum_one {N : ℕ} {n : IHist S} (hn : n.1 < N) (f : IHist S → ℝ)
    (hf : ∀ k, k ≠ n → f k = 0) : dsum N f = f n := by
  rw [CompleteLoopTreeRangeInfinite.dsum_eq, sum_eq_single n.1]
  · exact dat_one rfl f fun k _ hk => hf k hk
  · intro t _ ht
    exact dat_none f fun k hk => hf k fun e => ht (by rw [← hk, e])
  · intro h; exact absurd (mem_range.2 hn) h

omit [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] in
/-- A sum to a depth of something that lives at one node and its next nodes. -/
theorem dsum_two {N : ℕ} {n : IHist S} (hn : n.1 + 1 < N) (f : IHist S → ℝ)
    (hf : ∀ k, k ≠ n → ipar k ≠ some n → f k = 0) : dsum N f = f n + ∑ s, f (ich n s) := by
  have hpar : ∀ k : IHist S, ipar k = some n → k.1 = n.1 + 1 := fun k hk =>
    (itree S).rank_par k n hk
  rw [CompleteLoopTreeRangeInfinite.dsum_eq, sum_eq_add_of_mem n.1 (n.1 + 1)
    (mem_range.2 (by omega)) (mem_range.2 hn) (by omega)]
  · congr 1
    · exact dat_one rfl f fun k hk hne => hf k hne fun e => by have := hpar k e; omega
    · rw [CompleteLoopTreeRangeInfinite.dat_succ]
      refine dat_one rfl _ fun m hm hne => sum_eq_zero fun s _ => hf _ ?_ ?_
      · intro e; have := congrArg Sigma.fst e; simp [ich] at this; omega
      · rw [ipar_ich]; intro e; exact hne (Option.some.inj e)
  · intro t _ ⟨h1, h2⟩
    refine dat_none f fun k hk => hf k (fun e => h1 (by rw [← hk, e])) fun e => h2 ?_
    rw [← hk, hpar k e]

end Sums

section NoGain

variable [Fintype S] {W : VInf S I κ J} {c : ℝ} {z : Plan (IHist S)} {a : I → IHist S → ℝ}

omit [Fintype S] in
theorem at_eq (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S)) (y' : I → IHist S → ℝ) :
    W.at c z y' = atNum (W.house c) (W.r c z) y' := rfl

/-- **A household that gains, with no last date, has a positive income gain at
its own marginal utility (PROVED).** This is `gain_bound` read on the voting
economy: where its incomes change only before depth `N0`, a gain of `η` for
infinitely many depths leaves the change, valued at marginal utility, above
`η / 2`. -/
theorem gain_pos_inf (hA : W.Alloc c z a) (hσ : ∀ j, 1 < W.σ j)
    (hπ : ∀ j n, 0 < (W.house c).π j n) (hκ : ∀ n, W.kap n = 0 ∨ W.kap n = 1) {j : I}
    {n : IHist S} {y' : I → IHist S → ℝ} {N0 : ℕ}
    (hg0 : ∀ k : IHist S, N0 ≤ k.1 → y' j k - W.y c z j k = 0) (hG : W.Gains c z a j n y') :
    0 < dsum N0 (fun k => mu (W.full c) plain z a j k * (y' j k - W.y c z j k)) := by
  classical
  obtain ⟨b, hbl, -, hbp, η, hη, hfr⟩ := hG
  set g : IHist S → ℝ := fun k => y' j k - W.y c z j k with hgdef
  set E := W.at c z (W.y c z) with hE
  set y'' : I → IHist S → ℝ := fun i k => W.y c z i k + if i = j then g k else 0 with hy''
  have hEu : incomeUp E j g = atNum (W.house c) (W.r c z) y'' := rfl
  have hcy : ∀ k, cN (W.house c) (W.r c z) y'' j b k = cN (W.house c) (W.r c z) y' j b k :=
    fun k => by unfold cN; simp only [hy'', hgdef, ↓reduceIte]; ring
  have hbpos : ∀ k, 0 < cnsA (incomeUp E j g) 0 j b k := fun k => by
    rw [hEu, cN_eq, hcy]; exact hbp k
  have hbf : Feasible (incomeUp E j g) 0 j b := by
    rw [hEu]
    exact (feasible_iff hκ fun k => by rw [hcy]; exact hbp k).2 hbl
  have hval : ∀ N, valN (incomeUp E j g) 0 j b N = valN (W.at c z y') 0 j b N := fun N =>
    dsum_congr fun k _ => by
      show _ * _ = _ * _
      rw [hEu, cN_eq, at_eq, cN_eq, hcy]; rfl
  have hσ0 : ∀ j, 0 < W.σ j := fun j => by linarith [hσ j]
  have hgb := gain_bound (E := E) (X := 0) (j := j) (a := a j) (g := g) (N0 := N0)
    (du := fun x => x ^ (-W.σ j)) (hπ j)
    (fun k => by show 0 ≤ W.kap k; rcases hκ k with e | e <;> simp [e])
    (fun x hx y hy => by
      show crraE (W.σ j) y ≤ crraE (W.σ j) x + x ^ (-W.σ j) * (y - x)
      rw [crraE_eq hx, crraE_eq hy]
      exact (crra_supergradient_general (hσ0 j) (by linarith [hσ j]) hx).2 y hy)
    (fun k _ => Real.continuousAt_rpow_const _ _ (Or.inl (hA.pos j k).ne'))
    hg0 (fun k _ => hκ k) ((feasible_iff hκ (hA.pos j)).2 (hA.limits j)) (hA.pos j)
    (fun b' hb' hbp' ε hε => hA.best j b' ((feasible_iff hκ hbp').1 hb') hbp' ε hε) hbf hbpos
  obtain ⟨N, h1, h2⟩ := (hfr.and_eventually (hgb (η / 2) (half_pos hη))).exists
  rw [hval] at h2
  have hD : dsum N0 (fun k => E.π j k * ((fun x => x ^ (-W.σ j)) (cnsA E 0 j (a j) k) * g k))
      = dsum N0 (fun k => mu (W.full c) plain z a j k * (y' j k - W.y c z j k)) :=
    dsum_congr fun k _ => by
      show (W.full c).P.β j ^ (W.full c).tr.rank k * (W.full c).pr k
          * (cN (frame (W.full c) fun j => crraUtility ((W.full c).σ j)) (nums (W.full c) plain z).1
            (nums (W.full c) plain z).2 j (a j) k ^ (-(W.full c).σ j) * g k) = _
      simp only [hgdef]; unfold mu; ring
  rw [hD] at h2
  linarith

/-- **No split beats the one in force, with no last date (PROVED).** -/
theorem split_unbeaten_inf {lbar M ch m0 : ℝ} (hA : W.Alloc c z a) (hs : W.Slopes c z a)
    (hfull : VHypT (W.full c) lbar M ch (fun _ => m0)) (hzB : z ∈ ZBox (W.full c) M ch)
    (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) :
    ∀ n, ∀ τ ∈ Set.Icc (W.lo n) (W.hi n), ¬ W.Moves c z a n (ySplit (W.full c) plain z a n τ) := by
  classical
  rintro n τ hτ ⟨G, hG, hgain⟩
  have hk : kN (W.full c) plain z = kN (W.full c) (hold (fun _ => m0) M) z :=
    (kN_plain (V := W.full c) fun n _ => hband n).symm
  have hKp : 0 < kN (W.full c) plain z n := by rw [hk]; exact kN_pos hfull z n
  have hx : ∀ j, 0 ≤ xN (W.full c) plain z a n j := fun j => by
    refine div_nonneg ?_ hKp.le
    unfold ain
    rcases (frame (W.full c) fun j => crraUtility ((W.full c).σ j)).tr.par n with _ | p
    · exact mul_nonneg (hfull.x0_nonneg j) hfull.reg.K0_pos.le
    · exact (hA.limits j p).1
  have hy : 0 < yN (W.full c) plain z n := by
    unfold yN; rw [hk]; exact yN_pos hfull hzB n
  refine ballot_of_slopes (decisive_nonempty (W.keep.quota hfull.quota n) hx hG) hτ
    (mul_nonneg (hfull.lam_nonneg n) hy.le) (hs.split_up n G hG) (hs.split_down n G hG)
    fun i hi => ?_
  have hz0 : ∀ k, k ≠ n → ySplit (W.full c) plain z a n τ i k - W.y c z i k = 0 := fun k hkn => by
    unfold ySplit VInf.y; rw [ite_eq_right hkn]; ring
  have h1 := gain_pos_inf (N0 := n.1 + 1) hA hfull.σ_gt_one
    (fun j k => mul_pos (pow_pos (hfull.reg.β_pos j) _) (hfull.pr_pos k)) hfull.kap_open
    (fun (k : IHist S) (hk' : n.1 + 1 ≤ k.1) => hz0 k fun e => by rw [e] at hk'; omega)
    (hgain i hi)
  rw [dsum_one (n := n) (by omega) _ fun k hkn => by rw [hz0 k hkn, mul_zero]] at h1
  refine h1.trans_le (le_of_eq ?_)
  unfold ySplit VInf.y dSplit; rw [ite_eq_left rfl]; ring

end NoGain

/-! ## The investment ballot with no last date -/

section IncLe

variable {Nd : Type*} {V : VTree Nd I κ J} {lbar M ch MM : ℝ} {ψ : Nd → ℝ}
  (h : VHypT V lbar M ch ψ) {z : Plan Nd} (hz : z ∈ ZBox V MM ch) {a : I → Nd → ℝ}
include h hz

/-- **More capacity at a next node adds at most its marginal income there
(PROVED).** The argument of `CompleteLoopVoteTree.inc_le`, with the claims'
share at the next node above zero given directly, so that it holds on a tree
with no last date. -/
theorem inc_le' (hcap : ∀ n, z n 1 = capOut V (hold ψ M) z n) {n k : Nd}
    (hk : V.tr.par k = some n) (hJ : 0 < topN V (hold ψ M) z n - baseN V z n) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (j : I) (hx : 0 ≤ xN V (hold ψ M) z a k j) :
    incN V (hold ψ M) z a j k (capTh V (hold ψ M) z n θ)
        - incN V (hold ψ M) z a j k (capTh V (hold ψ M) z n (z n 3))
      ≤ mInc V (hold ψ M) z a k j
        * ((θ - z n 3) * (topN V (hold ψ M) z n - baseN V z n) / V.bc) := by
  have hi : Inner V n := ⟨k, hk⟩
  have hP := h.mreg
  have hK := kN_pos h z k
  have hKe : kN V (hold ψ M) z k = hold ψ M n (z n 0) := by unfold kN; rw [hk]
  have hCe : cap V z k = capTh V (hold ψ M) z n (z n 3) := by
    have e1 : cap V z k = z n 1 := by unfold cap; rw [hk]
    have e2 : capOut V (hold ψ M) z n = capTh V (hold ψ M) z n (z n 3) := by
      unfold capOut; exact ite_eq_left hi
    rw [e1, hcap n, e2]
  obtain ⟨hC, hD⟩ := capTh_dem h hz hi hJ hθ
  obtain ⟨hC2, hD2⟩ := capTh_dem h hz hi hJ (hz n).2.2.2
  rw [← hKe] at hD hD2
  have hsp : ∀ t, spN V (hold ψ M) z n t
      = baseN V z n + t * (topN V (hold ψ M) z n - baseN V z n) := fun t => by
    unfold spN; exact ite_eq_left hi
  set dC := capTh V (hold ψ M) z n θ - capTh V (hold ψ M) z n (z n 3) with hdC
  have hdC' : dC = (θ - z n 3) * (topN V (hold ψ M) z n - baseN V z n) / V.bc := by
    rw [hdC]; unfold capTh; rw [hsp, hsp]; ring
  have hbse := hP.bs_pos hK
  have o1 := hP.Y_binding hC hK hD
  have o2 := hP.Y_binding hC2 hK hD2
  have r1 := hP.rn_eq hC hK
  have r2 := hP.rn_eq hC2 hK
  rw [min_eq_right hD] at r1
  rw [min_eq_right hD2] at r2
  have hY : V.prod.Y (capTh V (hold ψ M) z n θ) (kN V (hold ψ M) z k)
      - V.prod.Y (capTh V (hold ψ M) z n (z n 3)) (kN V (hold ψ M) z k)
      ≤ mpc V (hold ψ M) z k * dC := by
    have ht := CompleteLoopVoteBallot.rpow_tangent (hP.γ_pos.trans_le hP.γ_le_g) hP.g_lt_one hC2 hC
    have := mul_le_mul_of_nonneg_left ht hbse.le
    rw [o1, o2]
    unfold mpc
    rw [hCe, hdC]
    linarith
  set Y1 := V.prod.Y (capTh V (hold ψ M) z n θ) (kN V (hold ψ M) z k)
  set Y2 := V.prod.Y (capTh V (hold ψ M) z n (z n 3)) (kN V (hold ψ M) z k)
  obtain ⟨-, -, hc1, hc2⟩ := split_pos h hz k
  rw [← hdC']
  have e : incN V (hold ψ M) z a j k (capTh V (hold ψ M) z n θ)
        - incN V (hold ψ M) z a j k (capTh V (hold ψ M) z n (z n 3))
      = (xN V (hold ψ M) z a k j * ((V.prod.α - z k 2 * V.lam k) + V.prod.γ)
          + V.lab j k * (V.prod.ω - (1 - z k 2) * V.lam k)) * (Y1 - Y2)
        - xN V (hold ψ M) z a k j * V.prod.uc * dC := by
    unfold incN; rw [r1, r2, hdC]; ring
  rw [e]
  have hcoef : 0 ≤ xN V (hold ψ M) z a k j * ((V.prod.α - z k 2 * V.lam k) + V.prod.γ)
      + V.lab j k * (V.prod.ω - (1 - z k 2) * V.lam k) :=
    add_nonneg (mul_nonneg hx (by linarith [hP.γ_pos])) (mul_nonneg (lab_nonneg h j k) hc2.le)
  have h1 := mul_le_mul_of_nonneg_left hY hcoef
  refine (sub_le_sub_right h1 _).trans (le_of_eq ?_)
  unfold mInc; ring

end IncLe

section Invest

variable [Fintype S] {W : VInf S I κ J} {c : ℝ} {z : Plan (IHist S)} {a : I → IHist S → ℝ}

/-- **No investment share beats the one in force, with no last date
(PROVED).** Incomes move at the node and at its next nodes; the gain bound
values the change at marginal utility, more capacity adds at most its
marginal income, and the slope on investment puts the share at the end that a
decisive coalition prefers. -/
theorem invest_unbeaten_inf [Nonempty S] {lbar M ch m0 : ℝ} (hA : W.Alloc c z a)
    (hs : W.Slopes c z a) (hfull : VHypT (W.full c) lbar M ch (fun _ => m0))
    (hzB : z ∈ ZBox (W.full c) M ch) (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) :
    ∀ n, ∀ θ ∈ Set.Icc (0 : ℝ) 1, ¬ W.Moves c z a n (yInv (W.full c) plain z a n θ) := by
  classical
  rintro n θ hθ ⟨G, hG, hgain⟩
  set ρ : IHist S → ℝ → ℝ := hold (fun _ => m0) M
  have hr' : ∀ n, Inner (W.full c) n → m0 ≤ z n 0 ∧ z n 0 ≤ M := fun n _ => hband n
  have hk := kN_plain (V := W.full c) hr'
  have hsp := spN_plain (V := W.full c) hr'
  obtain ⟨hxe, -, -, -⟩ := marg_hold_plain (W := W) (c := c) (a := a) hband
  have hcpe := (nums_hold_plain (V := W.full c) hr').2
  have hie : iN (W.full c) ρ z = iN (W.full c) plain z := by funext m; unfold iN; rw [hsp]
  have hcte : capTh (W.full c) ρ z = capTh (W.full c) plain z := by
    funext m t; unfold capTh; rw [hsp]
  have hince : incN (W.full c) ρ z a = incN (W.full c) plain z a := by
    funext j k C; unfold incN; rw [hxe, hk]
  have hmpe : mpc (W.full c) ρ z = mpc (W.full c) plain z := by funext k; unfold mpc; rw [hk]
  have hmie : mInc (W.full c) ρ z a = mInc (W.full c) plain z a := by
    funext k j; unfold mInc; rw [hxe, hmpe]
  have hin : ∀ m, Inner (W.full c) m := fun m => inner_full m
  have hte : topN (W.full c) ρ z n = topN (W.full c) plain z n := topN_plain hr' (hin n)
  have hKp : ∀ m, 0 < kN (W.full c) plain z m := fun m => by rw [← hk]; exact kN_pos hfull z m
  have hx : ∀ m j, 0 ≤ xN (W.full c) plain z a m j := fun m j => by
    refine div_nonneg ?_ (hKp m).le
    unfold ain
    rcases (frame (W.full c) fun j => crraUtility ((W.full c).σ j)).tr.par m with _ | p
    · exact mul_nonneg (hfull.x0_nonneg j) hfull.reg.K0_pos.le
    · exact (hA.limits j p).1
  have hJ0 : 0 ≤ topN (W.full c) plain z n - baseN (W.full c) z n := by
    rw [← hte]; exact sub_nonneg.mpr (base_le_top hfull hzB n)
  have hcap : ∀ m, z m 1 = capOut (W.full c) ρ z m := fun m => by rw [hcpe]; exact hA.build m
  have hspn : ∀ t, spN (W.full c) plain z n t
      = baseN (W.full c) z n + t * (topN (W.full c) plain z n - baseN (W.full c) z n) := fun t => by
    unfold spN; exact ite_eq_left (hin n)
  refine ballot_of_slopes (decisive_nonempty (W.keep.quota hfull.quota n) (hx n) hG) hθ
    (le_max_left 0 (topN (W.full c) plain z n - baseN (W.full c) z n)) (hs.invest_up n G hG) (hs.invest_down n G hG) fun i hi => ?_
  set g : IHist S → ℝ := fun k => yInv (W.full c) plain z a n θ i k - W.y c z i k with hgdef
  have hpar : ∀ k : IHist S, ipar k = some n → k.1 = n.1 + 1 := fun k e => (itree S).rank_par k n e
  have hzero : ∀ k, k ≠ n → ipar k ≠ some n → g k = 0 := fun k h1 h2 => by
    simp only [hgdef]
    unfold yInv VInf.y
    rw [ite_eq_right h1, ite_eq_right (show ¬ (W.full c).tr.par k = some n from h2)]
    ring
  have h1 := gain_pos_inf (N0 := n.1 + 2) hA hfull.σ_gt_one
    (fun j k => mul_pos (pow_pos (hfull.reg.β_pos j) _) (hfull.pr_pos k)) hfull.kap_open
    (fun (k : IHist S) (hk' : n.1 + 2 ≤ k.1) => hzero k (fun e => by rw [e] at hk'; omega)
      fun e => by have := hpar k e; omega)
    (hgain i hi)
  rw [dsum_two (n := n) (by omega) _ fun k h1 h2 => by
    show _ * g k = 0
    rw [hzero k h1 h2, mul_zero]] at h1
  change 0 < mu (W.full c) plain z a i n * g n
    + ∑ s, mu (W.full c) plain z a i (ich n s) * g (ich n s) at h1
  have hgn : g n = xN (W.full c) plain z a n i
      * (iN (W.full c) plain z n - spN (W.full c) plain z n θ) := by
    simp only [hgdef]
    unfold yInv VInf.y
    rw [ite_eq_left rfl, ite_eq_right (show ¬ (W.full c).tr.par n = some n from fun e => by
      have := hpar n e; omega)]
    ring
  have hgc : ∀ s, g (ich n s) = incN (W.full c) plain z a i (ich n s) (capTh (W.full c) plain z n θ)
      - incN (W.full c) plain z a i (ich n s) (capTh (W.full c) plain z n (z n 3)) := fun s => by
    simp only [hgdef]
    unfold yInv VInf.y
    rw [ite_eq_right (show ich n s ≠ n from fun e => by
        have := congrArg Sigma.fst e; simp [ich] at this),
      ite_eq_left (show (W.full c).tr.par (ich n s) = some n from ipar_ich n s)]
    ring
  have hmu : ∀ m, 0 < mu (W.full c) plain z a i m := fun m =>
    mul_pos (mul_pos (pow_pos (hfull.reg.β_pos i) _) (hfull.pr_pos m))
      (Real.rpow_pos_of_pos (hA.pos i m) _)
  set Jn := topN (W.full c) plain z n - baseN (W.full c) z n with hJn
  have hiN : iN (W.full c) plain z n - spN (W.full c) plain z n θ = (z n 3 - θ) * Jn := by
    unfold iN; rw [hspn, hspn]; ring
  rcases hJ0.eq_or_lt with hJ | hJ
  · exfalso
    have hct : capTh (W.full c) plain z n θ = capTh (W.full c) plain z n (z n 3) := by
      unfold capTh; rw [hspn, hspn, ← hJ]; ring
    rw [hgn, hiN, ← hJ] at h1
    simp only [hgc, hct, sub_self, mul_zero, sum_const_zero, add_zero] at h1
    exact lt_irrefl _ h1
  · rw [max_eq_right hJ.le]
    have hle : ∀ s, mu (W.full c) plain z a i (ich n s) * g (ich n s)
        ≤ mu (W.full c) plain z a i (ich n s)
          * (mInc (W.full c) plain z a (ich n s) i * ((θ - z n 3) * Jn / W.bc)) := fun s => by
      refine mul_le_mul_of_nonneg_left ?_ (hmu _).le
      have := inc_le' hfull hzB hcap
        (show (W.full c).tr.par (ich n s) = some n from ipar_ich n s) (by rw [hte]; exact hJ) hθ i
        (by rw [hxe]; exact hx _ i)
      rw [hcte, hince, hmie, hte] at this
      rw [hgc]; exact this
    have h2 := h1.trans_le (add_le_add le_rfl (sum_le_sum fun s _ => hle s))
    rw [hgn, hiN] at h2
    refine h2.trans_le (le_of_eq ?_)
    unfold VInf.dInv
    rw [mul_add, mul_add, mul_sum, mul_sum]
    congr 1
    · ring
    · refine sum_congr rfl fun s _ => ?_
      show _ = _ * (Jn * (mu (W.full c) plain z a i (ich n s)
        * mInc (W.full c) plain z a (ich n s) i / W.bc))
      ring

end Invest

/-! ## The headline -/

/-- **Vote equilibria with no last date, in one band (PROVED).** The band and the
levels of capacity come first. They serve every levy at most `lbar`, every
pattern of at most `k` closures in a row, and all chances. -/
theorem vote_equilibrium_in_band [Fintype S] [DecidableEq S] [Nonempty S] [Nonempty I]
    {W : VInf S I κ J} {lbar : ℝ} {k : ℕ} (hb : VoteBase W.toVData lbar) (h : InfOK W lbar k)
    (hj : ∀ j, 0 < W.ℓ j ∨ W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1) {m0 M c cT ch : ℝ}
    (B : Bands.{u} W.toVData lbar k m0 M c cT ch) :
    ∃ (z : Plan (IHist S)) (a : I → IHist S → ℝ),
      W.VoteEq cT z a ∧ (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧
      VHypT (W.full cT) lbar M ch (fun _ => m0) ∧ z ∈ ZBox (W.full cT) M ch := by
  obtain ⟨zT, aT, φ, z, a, h1, -, h4, h5, hφ, hT, hzl, hal, hA, hband, hmem,
    hlohi, hzB, hfull, hzbox⟩ := limit_core_from hb h hj B
  have hS := slopes_of_limit h1 hφ hT hzl hal hA hband hmem hlohi hzB hfull hzbox
  exact ⟨z, a,
    { toAlloc := hA
      split_unbeaten := split_unbeaten_inf hA hS hfull hzB hband
      invest_unbeaten := invest_unbeaten_inf hA hS hfull hzB hband },
    hband, fun n => hzbox n 1, hfull, hzB⟩

/-- **Vote equilibria with no last date exist (PROVED).** From the conditions
that mention no tree (`VoteBase`), a condition on households that never work
(`hj`), and an infinite tree of shocks with levies
at most `lbar`, at most `k` closures in a row and positive chances that add
up, there is a least capacity `cT` and a plan with a vote equilibrium on the
whole tree: every household keeps its limits, consumes a positive amount and
catches up with every rival plan; claims add up to capital; capacity follows
the build law; the split and the share are in their ranges; and no decisive
coalition gains from another split or another investment share at any node.
Capital stays in one band `[m0, M]` and capacity carried out in `[cT, ch]`. -/
theorem vote_equilibrium_no_last_date [Fintype S] [DecidableEq S] [Nonempty S] [Nonempty I]
    {W : VInf S I κ J} {lbar : ℝ} {k : ℕ} (hb : VoteBase W.toVData lbar) (h : InfOK W lbar k)
    (hj : ∀ j, 0 < W.ℓ j ∨ W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1) :
    ∃ (m0 M cT ch : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ), 0 < m0 ∧ 0 < cT ∧
      W.VoteEq cT z a ∧ (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧
      VHypT (W.full cT) lbar M ch (fun _ => m0) ∧ z ∈ ZBox (W.full cT) M ch := by
  obtain ⟨m0, M, c, cT, ch, B⟩ := votes_consumption_floor.{u} hb k
  obtain ⟨z, a, hv⟩ := vote_equilibrium_in_band hb h hj B
  exact ⟨m0, M, cT, ch, z, a, B.1, B.2.2.2.1.trans_le B.2.2.2.2.1, hv⟩

/-! ## Witness -/

section Witness

open CompleteLoopVoteTreeWitness

/-- The witness: the year economy of `CompleteLoopVoteTreeWitness` on the line
of dates (one shock), with no levy and financing always open. -/
noncomputable def wW : VInf Unit (Fin 2) (Fin 1) (Fin 1) :=
  { yearD with lam := fun _ => 0, kap := fun _ => 1, pr := fun _ => 1 }

instance : wW.Plain := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem wW_ok : InfOK wW (1 / 50) 0 where
  lam_nonneg := fun _ => le_rfl
  lam_le := fun _ => by show (0 : ℝ) ≤ 1 / 50; norm_num
  open_or := fun _ => Or.inr rfl
  rows := fun n => by rw [row_eq]; simp [wW]
  pr_pos := fun _ => one_pos
  pr_root := fun _ => rfl
  pr_sum := fun _ => by simp [wW]

/-- **The headline applies (PROVED)**: the year economy on the infinite line of
dates has a vote equilibrium with no last date. -/
theorem no_last_date_witness : ∃ (m0 M cT ch : ℝ) (z : Plan (IHist Unit))
    (a : Fin 2 → IHist Unit → ℝ), 0 < m0 ∧ 0 < cT ∧ wW.VoteEq cT z a ∧
      (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) := by
  obtain ⟨m0, M, cT, ch, z, a, h1, h2, h3, h4, h5, -, -⟩ := vote_equilibrium_no_last_date (W := wW)
    yearD_base wW_ok fun _ => Or.inl (by show (0 : ℝ) < 1 / 2; norm_num)
  exact ⟨m0, M, cT, ch, z, a, h1, h2, h3, h4, h5⟩

open CompleteLoopVoteTreeOwners CompleteLoopVoteTreeHours

/-- The yearly economy of `CompleteLoopVoteTreeOwners` with chosen hours, on the
line of dates. The first household works and starts with nothing. The second
owns all claims and cannot work. The levy is 1% of output at every date. -/
noncomputable def oW : VInf Unit (Fin 2) (Fin 1) (Fin 1) :=
  { hoursD ownG ![0, 1] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule with
    lam := fun _ => 1 / 100, kap := fun _ => 1, pr := fun _ => 1 }

instance : oW.Plain := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem oW_ok : InfOK oW (1 / 50) 0 where
  lam_nonneg := fun _ => by show (0 : ℝ) ≤ 1 / 100; norm_num
  lam_le := fun _ => by show (1 / 100 : ℝ) ≤ 1 / 50; norm_num
  open_or := fun _ => Or.inr rfl
  rows := fun n => by rw [row_eq]; simp [oW]
  pr_pos := fun _ => one_pos
  pr_root := fun _ => rfl
  pr_sum := fun _ => by simp [oW]

/-- The owner has no labour at all. -/
theorem owner_idle : (hoursD ownG ![0, 1] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule).ℓ 1 = 0 := by
  show CompleteLoopHours.ell ownG 1 = 0
  have h0 : CompleteLoopHours.eff ownG 1 = 0 := by
    unfold CompleteLoopHours.eff
    show (0 : ℝ) * _ = 0
    rw [zero_mul]
  unfold CompleteLoopHours.ell
  rw [h0, zero_div]

/-- The first household works, and the owner is impatient enough. -/
theorem owner_or_worker (j : Fin 2) :
    0 < (hoursD ownG ![0, 1] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule).ℓ j ∨
      ownG.P.β j * (1 - ownG.P.δ) ^ (1 - ownG.σ j) < 1 := by
  fin_cases j
  · left
    have h1 := (hours_base ownG_base).ℓ_sum
    rw [Fin.sum_univ_two, owner_idle] at h1
    show 0 < (hoursD ownG ![0, 1] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule).ℓ 0
    linarith
  · exact Or.inr owner_patience

/-- **Witness: an owner who never works, with no last date (PROVED).** The
yearly economy with chosen hours has a vote equilibrium on the infinite line of
dates. The owner has no labour at all and consumes at every date, and the
levy is positive. -/
theorem owner_no_last_date_witness : ∃ (m0 M cT : ℝ) (z : Plan (IHist Unit))
    (a : Fin 2 → IHist Unit → ℝ), 0 < m0 ∧ 0 < cT ∧ oW.VoteEq cT z a ∧
      (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ oW.ℓ 1 = 0 ∧
      ∀ n, 0 < cN (oW.house cT) (oW.r cT z) (oW.y cT z) 1 (a 1) n := by
  obtain ⟨m0, M, cT, ch, z, a, e1, e2, e3, e4, -⟩ := vote_equilibrium_no_last_date (W := oW)
    (hours_base ownG_base) oW_ok owner_or_worker
  exact ⟨m0, M, cT, z, a, e1, e2, e3, e4, owner_idle, e3.pos 1⟩

end Witness

end CompleteLoopVoteTreeCut

#print axioms CompleteLoopVoteTreeCut.row_emb
#print axioms CompleteLoopVoteTreeCut.cut_ok
#print axioms CompleteLoopVoteTreeCut.flat_opt
#print axioms CompleteLoopVoteTreeCut.clampR_mem
#print axioms CompleteLoopVoteTreeCut.clampR_eq
#print axioms CompleteLoopVoteTreeCut.cns_cut
#print axioms CompleteLoopVoteTreeCut.feas_cut
#print axioms CompleteLoopVoteTreeCut.opt_cut
#print axioms CompleteLoopVoteTreeCut.root_sum
#print axioms CompleteLoopVoteTreeCut.cuts_finEq
#print axioms CompleteLoopVoteTreeCut.full_par
#print axioms CompleteLoopVoteTreeCut.cut_par
#print axioms CompleteLoopVoteTreeCut.hold_in
#print axioms CompleteLoopVoteTreeCut.kN_loc
#print axioms CompleteLoopVoteTreeCut.cap_loc
#print axioms CompleteLoopVoteTreeCut.yN_loc
#print axioms CompleteLoopVoteTreeCut.rnN_loc
#print axioms CompleteLoopVoteTreeCut.baseN_loc
#print axioms CompleteLoopVoteTreeCut.topN_loc
#print axioms CompleteLoopVoteTreeCut.inner_full
#print axioms CompleteLoopVoteTreeCut.inner_cut
#print axioms CompleteLoopVoteTreeCut.iN_loc
#print axioms CompleteLoopVoteTreeCut.capI_loc
#print axioms CompleteLoopVoteTreeCut.wgN_loc
#print axioms CompleteLoopVoteTreeCut.nums_loc
#print axioms CompleteLoopVoteTreeCut.capOut_loc
#print axioms CompleteLoopVoteTreeCut.build_ge
#print axioms CompleteLoopVoteTreeCut.chance_of
#print axioms CompleteLoopVoteTreeCut.fam_hyp
#print axioms CompleteLoopVoteTreeCut.cFl_loc
#print axioms CompleteLoopVoteTreeCut.kFl_loc
#print axioms CompleteLoopVoteTreeCut.full_hyp
#print axioms CompleteLoopVoteTreeCut.nums_hold_plain
#print axioms CompleteLoopVoteTreeCut.ext_cut
#print axioms CompleteLoopVoteTreeCut.disc_sum
#print axioms CompleteLoopVoteTreeCut.safe_plan
#print axioms CompleteLoopVoteTreeCut.bands_ballot
#print axioms CompleteLoopVoteTreeCut.limit_core_from
#print axioms CompleteLoopVoteTreeCut.limit_core
#print axioms CompleteLoopVoteTreeCut.children_sum
#print axioms CompleteLoopVoteTreeCut.emb_child
#print axioms CompleteLoopVoteTreeCut.ain_loc
#print axioms CompleteLoopVoteTreeCut.xN_loc
#print axioms CompleteLoopVoteTreeCut.mu_loc
#print axioms CompleteLoopVoteTreeCut.dSplit_loc
#print axioms CompleteLoopVoteTreeCut.mpc_loc
#print axioms CompleteLoopVoteTreeCut.mInc_loc
#print axioms CompleteLoopVoteTreeCut.dInv_loc
#print axioms CompleteLoopVoteTreeCut.marg_hold_plain
#print axioms CompleteLoopVoteTreeCut.lim_of_ev
#print axioms CompleteLoopVoteTreeCut.decisive_ev
#print axioms CompleteLoopVoteTreeCut.slopes_of_limit
#print axioms CompleteLoopVoteTreeCut.dat_one
#print axioms CompleteLoopVoteTreeCut.dat_none
#print axioms CompleteLoopVoteTreeCut.dsum_one
#print axioms CompleteLoopVoteTreeCut.dsum_two
#print axioms CompleteLoopVoteTreeCut.at_eq
#print axioms CompleteLoopVoteTreeCut.gain_pos_inf
#print axioms CompleteLoopVoteTreeCut.split_unbeaten_inf
#print axioms CompleteLoopVoteTreeCut.inc_le'
#print axioms CompleteLoopVoteTreeCut.invest_unbeaten_inf
#print axioms CompleteLoopVoteTreeCut.vote_equilibrium_in_band
#print axioms CompleteLoopVoteTreeCut.vote_equilibrium_no_last_date
#print axioms CompleteLoopVoteTreeCut.wW_ok
#print axioms CompleteLoopVoteTreeCut.no_last_date_witness
#print axioms CompleteLoopVoteTreeCut.oW_ok
#print axioms CompleteLoopVoteTreeCut.owner_idle
#print axioms CompleteLoopVoteTreeCut.owner_or_worker
#print axioms CompleteLoopVoteTreeCut.owner_no_last_date_witness
#print axioms CompleteLoopVoteTreeCut.VInf.keep_cut
#print axioms CompleteLoopVoteTreeCut.VInf.Plain.out
#print axioms CompleteLoopVoteTreeCut.VInf.Plain.y

#print axioms CompleteLoopVoteTreeCut.SupportProb.child_le_parent
#print axioms CompleteLoopVoteTreeCut.SupportProb.child_supported_parent
#print axioms CompleteLoopVoteTreeCut.SupportProb.root_supported

#print axioms CompleteLoopVoteTreeCut.SupportProb.parent_supported
#print axioms CompleteLoopVoteTreeCut.SupportProb.tree
#print axioms CompleteLoopVoteTreeCut.SupportProb.tree_rank

#print axioms CompleteLoopVoteTreeCut.SupportProb.child
#print axioms CompleteLoopVoteTreeCut.SupportProb.parent_child

#print axioms CompleteLoopVoteTreeCut.SupportProb.supported_children_sum

#print axioms CompleteLoopVoteTreeCut.SupportProb.transition
#print axioms CompleteLoopVoteTreeCut.SupportProb.transition_nonneg
#print axioms CompleteLoopVoteTreeCut.SupportProb.transition_sum_one
#print axioms CompleteLoopVoteTreeCut.SupportProb.transition_pos_iff
