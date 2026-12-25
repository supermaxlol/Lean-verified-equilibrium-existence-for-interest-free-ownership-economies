/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopHoursVoteCut
import CompleteLoopHoursVoteTight
import CompleteLoopVoteTreeJoin

/-!
# The complete loop in which the vote on the levy moves hours, with no last date

**The theorem to cite is `hours_loop`.** Its witnesses are `year_loop` and
`fast_witness`, and its limits are listed below in full.

`CompleteLoopVoteTreeJoin` is the complete loop with no last date. A vote on
the split of the levy moves who pays there and leaves hours alone.
`CompleteLoopHoursVoteTight` has the vote that moves hours, up to a last date.
This file has both.

## Results

- `hours_loop` (**PROVED**): existence from primitives, for any levy rule whose
  levies cost at most `lbar` of output and whose closures come at most `k` in a
  row, with every shock possible after every history. One set of plans has all
  of `LoopI`: consumption, hours and claims that catch up with every rival plan,
  votes on the split and on new compute that no decisive coalition can beat, the
  milestone chain at every node, and settlement with every use of output named.
  Capital and capacity stay in bands. No condition says how fast compute wears
  out. If `SplitBase` also holds for some wear bounds, all of it is in use at every
  node, at the levy in force (`NodeAt.wanted`), and the same plans are the loop of
  the economy with no rule on the use of compute. `SplitBase` is an added
  hypothesis there, not part of `SplitCore`. The accounts are for the `LoopI`
  plans, at every node.
- `tight_loop` (**PROVED**): the same for the tight rule. The institution holds
  one administration while open and nothing after a failed repair.
- `NodeAt`, `node_at` (**PROVED**): the accounts of a node. The labour market
  clears at the levy on wages in force and the compute in use. Budgets hold in
  goods, hours and claims. Output and the capital that is left are: what
  households use with the cost of their work in it, capital carried out,
  investment in compute, the levy, and running the compute in use. The rent is
  part of capital income, so it is in what households use, save or invest.
- `SettleI` (**PROVED** in `hours_loop`): the same with the levy split into
  administration paid, the stock carried on and what a cut destroyed.
- `NodeAt.moves` (**PROVED**): where there is a levy, moving it off wages raises
  output and the hours of every household that can work, at the capital and compute
  of that node.
- `best_inf` (**PROVED**): no other plan of consumption, hours and claims does
  better.

## Witnesses, at yearly numbers

- `year_loop`: capital's share is a third, capital loses 8% a year, and patience
  is `24/25` and `47/50`. The levy is 1% of output and 2% after a failed repair.
  A cut comes with chance `1/4` a year. Compute may lose any part a year. At
  every node the levy is positive, both households work, and the split moves
  their hours. The history that starts with a cut is a closed node.
- `fast_witness`: compute loses a third a year, and none is ever idle.
- `owner_loop`: the second household owns all claims at the start and can't work. It
  votes on the levy, consumes at every node and works zero hours, and the split
  moves the hours of the other one.

## NEGATIVE

- `slow_wear_NEGATIVE`: drop only the condition that compute wears out fast.
  When compute loses 4% a year or less and a repair fails at the first date, in
  every vote equilibrium of the economy with no rule on use there is more
  compute at the second date than firms would want under the heaviest levy on
  wages. So the scarcity that `split_votes` gives fails. Under a lighter levy on
  wages firms may still want all of it, so this does not show that compute is
  idle there. In the economy with the rule on use the equilibrium of
  `idle_votes` exists, and compute does stand idle in it.
  This is not the economy of `year_loop`. The first compute is just what firms
  want under the heaviest levy on wages, the levy is 2% of output at every date,
  financing is closed at the first date only, and the future is certain.
- `no_means_hours_NEGATIVE`: drop `able`. With a household that has neither work nor
  claims there is no vote equilibrium, whatever the technology.
- `idle_next` (**PROVED**): the general form. Take a closed node with at least
  the compute that is wanted there. If compute loses less a year than the demand
  for it falls when capital only wears out, `1 - dc > (1 - δ) ^ eD`, there is more
  at every next node than firms want under the heaviest levy on wages. Under the
  rule on use the rest is idle. At yearly numbers that is any loss below 4.2%.

## Limits, in full

- At least one household can work. One that never works starts with some claims
  (`SplitCore.able`) and has `β (1 - δ) ^ (1 - σ) < 1` (`hj`), so that living off its
  claims at the worst return is worth a finite amount.
- Firms use at most the compute they would want under the heaviest levy on
  wages, and nobody may build beyond that demand. These are rules. Under
  `SplitBase` the first one never binds: capacity is at most that demand at every
  node. `hours_loop` states less, that all compute is in use and is wanted at the
  levy in force. The rest is stated by `CompleteLoopHoursVoteCut.split_votes`.
  Without the rule and without `SplitBase` an equilibrium in which investment is paid
  from the rent and compute keeps its floor may fail to exist
  (`CompleteLoopHoursNoRule.no_rule_NEGATIVE`).
- `SplitBase` asks for two things more than `SplitCore`. At the start there is no
  more compute than firms want under the heaviest levy on wages. And `Wears`
  holds: there are a part `t` of capital and a bound `g0` such that the compute
  left after a year is at most what the part `t` still demands, `g0` bounds how
  much a household cuts its consumption growth at the least return `1 - δ`, and
  capital, claims and work are each large enough next to them. `Wears` is
  enough. It is not shown to be needed.
- Between a loss of 4.2% and one of a third a year, whether compute is ever idle
  at yearly numbers is not settled here.
- The voting quota is at least one half, and the weights of the votes move
  continuously with the claims.
- The largest levy on claims is below capital's share of output, and the largest
  levy on wages is below labour's share.
- The institution starts viable.
- `tight_loop` also asks that the institution starts with at most one
  administration, that no shock is a lasting jump in costs, and that two
  administrations cost at most `lbar` of output.
- A voting rule under which no group is ever decisive is allowed, and so is a
  levy that costs nothing. There the conditions on the votes, or the effect of
  the split on hours, say nothing. What the votes do is shown by the witnesses.
- Which split wins is not computed. That another split would change hours is
  proved. That the vote changes over time is not.
- The levy's size is a rule, not a vote. What a unit of administration costs is
  given, and so are the range of the split, the voting rule and its quota.
- A voter on the split takes the investment at that node as given. A voter on
  investment looks at that node and the next ones. Both take what others carry
  as given.
- An economy in which a lasting jump in costs can happen is not covered, once
  administration costs something. Every shock can come again after every history,
  so such jumps have no bound on their number, and no levy within `lbar` then
  keeps financing from closing for good
  (`CompleteLoopRepairSurge.all_output_NEGATIVE`). With at most `N` of them along each
  history they are in `CompleteLoopRepairLasting.lasting_no_last_date`, where the vote
  on the levy leaves hours alone. The two are not joined.
- Households do not work less when they are richer. All have the same `ψ`.
- Curvature is above one, patience below one, and depreciation between zero and
  one. Nobody borrows.
- The first capital, claims, compute and stock are given.
- Uniqueness is not claimed. The numbers are an example and are not fitted.

## Label

**PROVED**, with these limits.
-/

namespace CompleteLoopHoursVoteJoin

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk
  CompleteLoopRepairTree CompleteLoopRepairLedger CompleteLoopRepairInfinite CompleteLoopNodeRange
  CompleteLoopVoteTreeHouse CompleteLoopVoteTree CompleteLoopVoteTreeChain CompleteLoopVoteTreeCut
  CompleteLoopVoteTreeJoin CrraGeneralSigma
open CompleteLoopHours CompleteLoopHoursMarket CompleteLoopHoursTree CompleteLoopHoursVoteTree
  CompleteLoopHoursVoteTight CompleteLoopHoursVoteCut
open CompleteLoopTreeRangeWitness (shock cutP)
open CompleteLoopTreeRangeInfinite (ich ipar_ich)
open CompleteLoopHoursLasts (Ls eD Wears)
open CompleteLoopHoursScarce (pw demS demS_mono)

universe u

/-! ## The accounts of a node -/

section Accounts

variable {Nd I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J]

/-- Compute in use at a node when firms use at most what they would want under
the heaviest levy `τb` on wages. -/
noncomputable def usedN (E : HEcon I κ J) (τb : ℝ) (V : VTree Nd I κ J) (z : Plan Nd) (n : Nd) : ℝ :=
  min (cap V z n) (demS E (kN V plain z n) τb)

/-- What household `j` consumes at a node beyond the cost of its work. -/
noncomputable def consF (F : Tech) (E : HEcon I κ J) (V : VTree Nd I κ J) (z : Plan Nd)
    (a : I → Nd → ℝ) (j : I) (n : Nd) : ℝ :=
  cN (frame V fun j => crraUtility (V.σ j)) (numsT F (omE E) V plain z).1
    (numsT F (omE E) V plain z).2 j (a j) n

/-- Household `j`'s hours at a node where compute `C` is in use. -/
noncomputable def hoursF (E : HEcon I κ J) (C : ℝ) (V : VTree Nd I κ J) (z : Plan Nd) (j : I)
    (n : Nd) : ℝ := hM E (kN V plain z n) C (tauN V z n) j

/-- The goods household `j` uses at a node, the cost of its work included. -/
noncomputable def eatsF (F : Tech) (E : HEcon I κ J) (C : ℝ) (V : VTree Nd I κ J) (z : Plan Nd)
    (a : I → Nd → ℝ) (j : I) (n : Nd) : ℝ :=
  consF F E V z a j n + cost E.ψ (E.χ j) (hoursF E C V z j n)

/-- **One node of the economy in which the split moves hours**, at the
technology `F`, with compute `C` in use there. -/
structure NodeAt (F : Tech) (E : HEcon I κ J) (C : ℝ) (V : VTree Nd I κ J) (z : Plan Nd)
    (a : I → Nd → ℝ) (n : Nd) : Prop where
  room : 0 < kN V plain z n ∧ 0 < C ∧ C ≤ cap V z n
  /-- the labour market clears at the levy on wages in force and the compute in
  use, and each household's hours are its one best choice -/
  clears : MarketProps E (kN V plain z n) C (tauN V z n)
  /-- output is that of this market -/
  makes : yT F V plain z n = YM E (kN V plain z n) C (tauN V z n)
  /-- firms want all the compute in use, and its rent is what it earns beyond
  its running cost -/
  wanted : C ≤ demS E (kN V plain z n) (tauN V z n) ∧
    rT F V plain z n = E.P.γ * yT F V plain z n - uc E.P * C
  /-- the claims brought in add up to the capital in use -/
  owned : ∑ j, ain (frame V fun j => crraUtility (V.σ j)) j (a j) n = kN V plain z n
  /-- each household's budget in goods, hours and claims -/
  budget : ∀ j, eatsF F E C V z a j n + a j n
    = (numsT F (omE E) V plain z).1 n * ain (frame V fun j => crraUtility (V.σ j)) j (a j) n
      + wM E (kN V plain z n) C (tauN V z n) * E.e j * hoursF E C V z j n
  saves : ∀ j, 0 ≤ a j n ∧ 0 < consF F E V z a j n
  /-- every use of output: what households use with the cost of work in it,
  capital carried out, investment in compute, the levy, and running compute -/
  goods : ∑ j, eatsF F E C V z a j n + z n 0 + iT F V plain z n
      + V.lam n * yT F V plain z n + uc E.P * C
    = yT F V plain z n + (1 - E.P.δ) * kN V plain z n
  /-- moving the levy off wages raises output, and the hours of everyone who can work -/
  moves : 0 < V.lam n → ∀ s ∈ Set.Icc (V.lo n) (V.hi n), ∀ s' ∈ Set.Icc (V.lo n) (V.hi n), s < s' →
    YM E (kN V plain z n) C ((1 - s) * V.lam n) < YM E (kN V plain z n) C ((1 - s') * V.lam n) ∧
      ∀ j, 0 < E.e j → hM E (kN V plain z n) C ((1 - s) * V.lam n) j
        < hM E (kN V plain z n) C ((1 - s') * V.lam n) j

end Accounts

section Node

variable {S : Type u} [Fintype S] {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] [DecidableEq J] {E : HEcon I κ J} {W : VInf S I κ J} {x0 : I → ℝ}
  {dc bc tlo thi lbar c : ℝ} {r : VotingRulesOnMenu.VotingRule I} {z : Plan (IHist S)}
  {a : I → IHist S → ℝ} {F : Tech}

/-- **The accounts of a node, with no last date (PROVED).** -/
theorem node_at (b : SplitCore E x0 dc bc tlo thi r lbar)
    (hW : W.toVData = splitD E x0 dc bc tlo thi r lbar) (hL : W.lab = fun j _ => W.ℓ j)
    (hA : AllocI F (omE E) W c z a) {n : IHist S} {C : ℝ} (hl0 : 0 ≤ W.lam n) (hl : W.lam n ≤ lbar)
    (hK : 0 < kN (W.full c) plain z n) (hC : 0 < C) (hCc : C ≤ cap (W.full c) z n)
    (hF : ∀ τ, 0 ≤ τ → τ ≤ (1 - tlo) * lbar →
      F.Y τ (cap (W.full c) z n) (kN (W.full c) plain z n) = YM E (kN (W.full c) plain z n) C τ ∧
      F.rn τ (cap (W.full c) z n) (kN (W.full c) plain z n) = rentM E (kN (W.full c) plain z n) C τ)
    (hs : C ≤ demS E (kN (W.full c) plain z n) ((1 - tlo) * lbar)) :
    NodeAt F E C (W.full c) z a n := by
  obtain ⟨D', lam, kap, pr, lq, lab, lo, hi, rl, keep⟩ := W
  obtain rfl : D' = _ := hW
  obtain rfl : lab = fun j _ => (splitD E x0 dc bc tlo thi r lbar).ℓ j := hL
  set W : VInf S I κ J := ⟨splitD E x0 dc bc tlo thi r lbar, lam, kap, pr,
    lq, _, lo, hi, rl, keep⟩ with hWd
  set V := W.full c with hV
  have H := b.hreg
  have hz : z n 2 ∈ Set.Icc tlo thi := V.wide (hA.split_mem n)
  have h0 : 0 ≤ tauN V z n := (levy_between b hl0 hl hz).1
  have hb : tauN V z n ≤ (1 - tlo) * lbar := (levy_between b hl0 hl hz).2
  have h1 : tauN V z n < Ls E := hb.trans_lt b.wage_ok
  have hs' : C ≤ demS E (kN V plain z n) (tauN V z n) :=
    hs.trans (demS_mono H hK le_rfl h0 hb b.wage_ok)
  have hY : yT F V plain z n = YM E (kN V plain z n) C (tauN V z n) := (hF _ h0 hb).1
  have hrn : rT F V plain z n = E.P.γ * yT F V plain z n - uc E.P * C := by
    rw [hY]; exact (hF _ h0 hb).2.trans (rent_scarce H hK hC h0 h1 hs')
  have hown : ∑ j, ain (frame V fun j => crraUtility (V.σ j)) j (a j) n = kN V plain z n := by
    unfold ain kN
    rw [show (frame V fun j => crraUtility (V.σ j)).tr.par n = V.tr.par n from rfl]
    rcases V.tr.par n with _ | m
    · show ∑ j, x0 j * E.P.K0 = E.P.K0
      rw [← sum_mul, b.x0_sum, one_mul]
    · exact (hA.clear m).symm
  have hcons : ∀ j, consF F E V z a j n
      = (numsT F (omE E) V plain z).1 n
          * ain (frame V fun j => crraUtility (V.σ j)) j (a j) n
        + ell E j * (omE E * ((Ls E - tauN V z n) * yT F V plain z n)) - a j n :=
    fun j => rfl
  refine ⟨⟨hK, hC, hCc⟩, market_clears H hK hC h0 h1, hY, ⟨hs', hrn⟩, hown, fun j => ?_,
    fun j => ⟨(hA.limits j n).1, hA.pos j n⟩, ?_, fun hlam s h3 s' h4 hss => ?_⟩
  · have h2 : ell E j * (omE E * ((Ls E - tauN V z n) * yT F V plain z n))
        = wM E (kN V plain z n) C (tauN V z n) * E.e j * hoursF E C V z j n
          - cost E.ψ (E.χ j) (hoursF E C V z j n) := by
      rw [hY]; exact work_split H hK hC h0 h1 j
    unfold eatsF
    rw [hcons, h2]
    ring
  · have h2 : ∑ j, cost E.ψ (E.χ j) (hoursF E C V z j n)
        = E.ψ / (1 + E.ψ) * ((1 - E.P.α - E.P.γ - tauN V z n) * yT F V plain z n) := by
      rw [hY]; exact workCost_eq H hK hC h0 h1
    have h3 : (numsT F (omE E) V plain z).1 n * kN V plain z n
        = (E.P.α - z n 2 * lam n) * yT F V plain z n
          + (rT F V plain z n - iT F V plain z n) + (1 - E.P.δ) * kN V plain z n :=
      div_mul_cancel₀ _ hK.ne'
    have h5 : omE E + E.ψ / (1 + E.ψ) = 1 := by
      have : (1 : ℝ) + E.ψ ≠ 0 := by linarith [H.ψ_pos]
      unfold omE; field_simp
    have h6 : tauN V z n = (1 - z n 2) * lam n := rfl
    unfold eatsF
    simp only [hcons]
    rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib, ← mul_sum, hown, ← sum_mul,
      ell_sum H, one_mul, ← hA.clear n, h2, h3, hrn]
    unfold Ls
    set Y := yT F V plain z n
    have h7 : omE E * ((1 - E.P.α - E.P.γ - tauN V z n) * Y)
        + E.ψ / (1 + E.ψ) * ((1 - E.P.α - E.P.γ - tauN V z n) * Y)
        = (1 - E.P.α - E.P.γ - tauN V z n) * Y := by rw [← add_mul, h5, one_mul]
    rw [h6] at h7 ⊢
    show _ + lam n * Y + _ = _
    linarith
  · have h5 := levy_moves_hours H hK hC (levy_between b hl0 hl (V.wide h4)).1
      (show (1 - s') * lam n < (1 - s) * lam n from mul_lt_mul_of_pos_right (by linarith) hlam)
      ((levy_between b hl0 hl (V.wide h3)).2.trans_lt b.wage_ok)
    exact ⟨h5.2.1, h5.2.2.1⟩

/-- **No plan of consumption, hours and claims does better, with no last date.**
The plan in force catches up with every plan that keeps the limits and consumes
a positive amount net of the cost of work. `C n` is the compute in use. -/
def BestI (F : Tech) (E : HEcon I κ J) (W : VInf S I κ J) (c : ℝ) (C : IHist S → ℝ)
    (z : Plan (IHist S)) (a : I → IHist S → ℝ) : Prop :=
  ∀ j (b h : IHist S → ℝ), Limits (W.house c) j b → (∀ n, 0 ≤ h n) →
    (∀ n, 0 < rI F (omE E) W c z n * ain (W.house c) j b n
      + wM E (kN (W.full c) plain z n) (C n) (tauN (W.full c) z n) * E.e j * h n
      - cost E.ψ (E.χ j) (h n) - b n) →
    ∀ ε > 0, ∀ᶠ N in atTop,
      dsum N (fun n => W.P.β j ^ (itree S).rank n * W.pr n * crraUtility (W.σ j)
        (rI F (omE E) W c z n * ain (W.house c) j b n
          + wM E (kN (W.full c) plain z n) (C n) (tauN (W.full c) z n) * E.e j * h n
          - cost E.ψ (E.χ j) (h n) - b n))
      ≤ dsum N (fun n => W.P.β j ^ (itree S).rank n * W.pr n
          * crraUtility (W.σ j) (consF F E (W.full c) z a j n)) + ε

omit [DecidableEq J] in
/-- Sums to a depth keep order. -/
theorem dsum_le {N : ℕ} {f g : IHist S → ℝ} (h : ∀ n, f n ≤ g n) : dsum N f ≤ dsum N g := by
  rw [CompleteLoopTreeRangeInfinite.dsum_eq, CompleteLoopTreeRangeInfinite.dsum_eq]
  exact sum_le_sum fun t _ => sum_le_sum fun v _ => h _

/-- **Hours, claims and consumption are best together (PROVED).** -/
theorem best_inf (hσ : ∀ j, 1 < W.σ j)
    (hπ : ∀ j n, 0 < W.P.β j ^ (itree S).rank n * W.pr n) (hA : AllocI F (omE E) W c z a)
    {C : IHist S → ℝ} (hS : ∀ n, NodeAt F E (C n) (W.full c) z a n) : BestI F E W c C z a := by
  intro j b h hb hh hpos ε hε
  have h1 : ∀ n, rI F (omE E) W c z n * ain (W.house c) j b n
        + wM E (kN (W.full c) plain z n) (C n) (tauN (W.full c) z n) * E.e j * h n
        - cost E.ψ (E.χ j) (h n) - b n
      ≤ cN (W.house c) (rI F (omE E) W c z) (yI F (omE E) W c z) j b n := fun n => by
    have h2 := ((hS n).clears.1 j (h n) (hh n)).1
    have h3 := (hS n).budget j
    have h4 : eatsF F E (C n) (W.full c) z a j n
        = (numsT F (omE E) (W.full c) plain z).1 n
            * ain (frame (W.full c) fun j => crraUtility ((W.full c).σ j)) j (a j) n
          + (numsT F (omE E) (W.full c) plain z).2 j n - a j n
          + cost E.ψ (E.χ j) (hoursF E (C n) (W.full c) z j n) := rfl
    have h5 : wM E (kN (W.full c) plain z n) (C n) (tauN (W.full c) z n) * E.e j * h n
          - cost E.ψ (E.χ j) (h n)
        ≤ wM E (kN (W.full c) plain z n) (C n) (tauN (W.full c) z n) * E.e j
            * hoursF E (C n) (W.full c) z j n
          - cost E.ψ (E.χ j) (hoursF E (C n) (W.full c) z j n) := h2
    show _ ≤ rI F (omE E) W c z n * ain (W.house c) j b n
      + (numsT F (omE E) (W.full c) plain z).2 j n - b n
    linarith
  have e : ∀ b' : IHist S → ℝ, (∀ n, 0 < cN (W.house c) (rI F (omE E) W c z)
      (yI F (omE E) W c z) j b' n) → ∀ N,
      worth W c (rI F (omE E) W c z) (yI F (omE E) W c z) j b' N
        = dsum N fun n => W.P.β j ^ (itree S).rank n * W.pr n * crraUtility (W.σ j)
          (cN (W.house c) (rI F (omE E) W c z) (yI F (omE E) W c z) j b' n) := fun b' hb' N => by
    unfold worth CompleteLoopTreeInf.valN
    exact dsum_congr fun n _ => congrArg _ (CompleteLoopTreeRangeInfinite.crraE_eq (hb' n))
  have hp := fun n => (hpos n).trans_le (h1 n)
  filter_upwards [hA.best j b hb hp ε hε] with N hN
  rw [e b hp, e (a j) (hA.pos j)] at hN
  refine le_trans (dsum_le fun n => ?_) hN
  exact mul_le_mul_of_nonneg_left (CompleteLoopTreeRange.crra_mono (one_pos.trans (hσ j))
    (hσ j).ne' (hpos n) (h1 n)) (hπ j n).le

end Node

/-! ## The institution, the levy and the votes together -/

section Main

variable {St : Type u} [Fintype St] {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] [DecidableEq J]

/-- **Settlement at `m` with every use of output named**, when `n` comes next.
What the households use with the cost of their work, the capital carried out,
the voted investment in compute, running the compute in use, the administration
paid, the stock carried on and what the shock destroyed are all of output, the
capital that is left and the stock brought in. -/
def SettleI (F : Tech) (E : HEcon I κ J) (C : IHist St → ℝ) (e : St → Disturbance)
    (x0 : InstitutionalState) (f : LevyRule St) (u : ℝ) (V : VTree (IHist St) I κ J)
    (z : Plan (IHist St)) (a : I → IHist St → ℝ) (m n : IHist St) : Prop :=
  ∃ s, ihl n = s :: ihl m ∧
    ∑ j, eatsF F E (C m) V z a j m + z m 0 + iT F V plain z m + uc E.P * C m
        + paidAdmin (stateAt e x0 f (ihl m)) (levyAt e x0 f (ihl m)) (e s) * (u * yT F V plain z m)
        + (stateAt e x0 f (ihl n)).budget * (u * yT F V plain z m)
        + cutLoss (stateAt e x0 f (ihl m)) (e s) * (u * yT F V plain z m)
      = yT F V plain z m + (1 - E.P.δ) * kN V plain z m
        + (stateAt e x0 f (ihl m)).budget * (u * yT F V plain z m)

/-- **The complete loop in which the vote on the levy moves hours, with no last
date**, at the technology `F`, with compute `C n` in use at the node `n`. -/
structure LoopI (F : Tech) (E : HEcon I κ J) (C : IHist St → ℝ) (e : St → Disturbance)
    (x0 : InstitutionalState) (f : LevyRule St) (P : List St → St → ℝ) (D : VData I κ J) (u c : ℝ)
    (z : Plan (IHist St)) (a : I → IHist St → ℝ) : Prop where
  /-- plans that catch up with every rival, claims that add up, and no ballot
  beaten, with hours, output and rent read at each split a voter compares -/
  votes : VoteEqI F (omE E) (onTree e x0 f P D u) c z a
  /-- no other plan of consumption, hours and claims does better -/
  best : BestI F E (onTree e x0 f P D u) c C z a
  /-- the accounts of every node -/
  node : ∀ n, NodeAt F E (C n) ((onTree e x0 f P D u).full c) z a n
  /-- events, evidence, recognition, financing and governance at every node -/
  event : ∀ n, EventOn (itree St) ihl e x0 f P n
  inst : ∀ n : IHist St, FinancingOpen (stateAt e x0 f (ihl n)) ↔ InstAt x0 (stateAt e x0 f (ihl n))
  /-- a failed repair stops new claims, and capital wears out -/
  closed : ∀ n : IHist St, ¬ FinancingOpen (stateAt e x0 f (ihl n)) →
    VoteClosed x0 e f ihl ((onTree e x0 f P D u).full c) z a n
  /-- settlement with every use named, whichever shock comes next -/
  settle : ∀ m n, ipar n = some m →
    SettleI F E C e x0 f u ((onTree e x0 f P D u).full c) z a m n

variable {E : HEcon I κ J} {x : I → ℝ} {dc bc tlo thi lbar t g0 u c : ℝ}
  {r : VotingRulesOnMenu.VotingRule I} {e : St → Disturbance} {x0 : InstitutionalState}
  {f : LevyRule St} {P : List St → St → ℝ} {z : Plan (IHist St)} {a : I → IHist St → ℝ}

/-- **A vote equilibrium with the accounts of its nodes is the loop (PROVED).** -/
theorem loop_of {F : Tech} {C : IHist St → ℝ} {k : ℕ} (b : SplitCore E x dc bc tlo thi r lbar)
    (hx0 : InstitutionalViability x0) (hP : ∀ h s, 0 < P h s)
    (hok : InfOK (onTree e x0 f P (splitD E x dc bc tlo thi r lbar) u) lbar k)
    (hv : VoteEqI F (omE E) (onTree e x0 f P (splitD E x dc bc tlo thi r lbar) u) c z a)
    (hS : ∀ n, NodeAt F E (C n)
      ((onTree e x0 f P (splitD E x dc bc tlo thi r lbar) u).full c) z a n) :
    LoopI F E C e x0 f P (splitD E x dc bc tlo thi r lbar) u c z a := by
  set D := splitD E x dc bc tlo thi r lbar with hD
  set W := onTree e x0 f P D u with hW
  refine ⟨hv, best_inf b.σ_gt_one (fun j n => mul_pos (pow_pos (b.hreg.reg.β_pos j) _)
    (hok.pr_pos n)) hv.toAllocI hS, hS, fun n => event_on (infinite_follows hP) hx0 n,
    fun n => (instAt_iff hx0 _).symm, fun n hn => ?_, fun m n hp => ?_⟩
  · have h0 : (W.house c).κ n = 0 := show switchAt e x0 f _ = 0 from ite_eq_right hn
    have h1 : ∀ j, a j n ≤ (1 - E.P.δ)
        * ain (frame (W.full c) fun j => crraUtility ((W.full c).σ j)) j (a j) n :=
      fun j => (hv.limits j n).2 h0
    refine ⟨fun hi => hn ((viable_iff_open hx0 _).1 hi), h1, ?_⟩
    rw [hv.clear n, ← (hS n).owned, mul_sum]
    exact sum_le_sum fun j _ => h1 j
  · obtain ⟨s, hs', h5⟩ := levy_split (e := e) (x0 := x0) (f := f) (infinite_follows hP)
      (u * yT F (W.full c) plain z m) (m := m) (n := n) hp
    have h6 := (hS m).goods
    have h7 : (W.full c).lam m = levyAt e x0 f (ihl m) * u := rfl
    rw [h7, mul_assoc] at h6
    exact ⟨s, hs', by linarith⟩

omit [Fintype St] in
/-- **The loop with no last date, however slowly compute wears out (PROVED).**
From `SplitCore`, all on primitives. One band for capital and one for capacity
serve every set of shocks, every levy rule whose levies cost at most `lbar` of
output and whose closures come at most `k` in a row, and all chances that are
positive and add up. Firms use at most the compute they would want under the
heaviest levy on wages, and the rest stands idle. Every other thing is the
economy's own. When compute is scarce at the start and wears out fast enough
(`SplitBase`), all of it is in use at every node, at the levy in force, and the
same plans are the loop of the economy with no such rule on use. -/
theorem hours_loop [Nonempty I] (b : SplitCore E x dc bc tlo thi r lbar)
    (hj : ∀ j, 0 < E.e j ∨ E.P.β j * (1 - E.P.δ) ^ (1 - E.σ j) < 1) (hu : 0 ≤ u) (k : ℕ) :
    ∃ m0 M c ch, 0 < m0 ∧ m0 ≤ E.P.K0 ∧ E.P.K0 ≤ M ∧ 0 < c ∧
      ∀ (St : Type u) [Fintype St] [DecidableEq St] [Nonempty St] (e : St → Disturbance)
        (x0 : InstitutionalState) (f : LevyRule St) (P : List St → St → ℝ),
        InstitutionalViability x0 → (∀ h s, 0 < P h s) → (∀ h, ∑ s, P h s = 1) →
        (∀ n : IHist St, (levyAt e x0 f (ihl n) : ℝ) * u ≤ lbar) →
        (∀ n, row (itree St) (fun n => switchAt e x0 f (ihl n)) n ≤ k) →
        ∃ z a, LoopI (idleMarket E ((1 - tlo) * lbar)) E
            (usedN E ((1 - tlo) * lbar)
              ((onTree e x0 f P (splitD E x dc bc tlo thi r lbar) u).full c) z)
            e x0 f P (splitD E x dc bc tlo thi r lbar) u c z a ∧
          (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, c ≤ z n 1 ∧ z n 1 ≤ ch) ∧
          ((∃ t g0, SplitBase E x dc bc tlo thi r lbar t g0) →
            LoopI (market E) E (cap ((onTree e x0 f P (splitD E x dc bc tlo thi r lbar) u).full c) z)
              e x0 f P (splitD E x dc bc tlo thi r lbar) u c z a) := by
  obtain ⟨m0, M, c, ch, h1, h2, h3, h4, hall⟩ := idle_votes.{u} b hj k
  refine ⟨m0, M, c, ch, h1, h2, h3, h4, fun St _ _ _ e x0 f P hx0 hP hP1 hlev hrow => ?_⟩
  have hok : InfOK (onTree e x0 f P (splitD E x dc bc tlo thi r lbar) u) lbar k :=
    onTree_ok hu hP hP1 hlev hrow
  obtain ⟨z, a, hv, hB, hsc⟩ := hall St _ rfl hok
  have hD0 : ∀ n, 0 < demS E (kN ((onTree e x0 f P (splitD E x dc bc tlo thi r lbar) u).full c)
      plain z n) ((1 - tlo) * lbar) := fun n => by
    rw [← CompleteLoopHoursLasts.low_D b.hreg b.tau0 b.wage_ok (hB.K_pos n)]
    exact (CompleteLoopHoursLasts.low_reg b.hreg b.wage_ok).D_pos (hB.K_pos n)
  refine ⟨z, a, loop_of b hx0 hP hok hv fun n => ?_, hB.capital, hB.compute, fun h => ?_⟩
  · exact node_at b rfl rfl hv.toAllocI (hok.lam_nonneg n) (hok.lam_le n) (hB.K_pos n)
      (lt_min (hB.C_pos n) (hD0 n)) (min_le_left _ _) (fun τ _ _ => ⟨rfl, rfl⟩) (min_le_right _ _)
  · obtain ⟨hv', hs⟩ := hsc h rfl
    exact loop_of b hx0 hP hok hv' fun n =>
      node_at b rfl rfl hv'.toAllocI (hok.lam_nonneg n) (hok.lam_le n) (hB.K_pos n) (hB.C_pos n) le_rfl
        (fun τ _ _ => ⟨rfl, rfl⟩) (hs n)

omit [Fintype St] in
/-- **The tight rule (PROVED)**: one administration while financing is open and
two after a failed repair. `hours_loop` applies, and the institution holds one
administration while open and nothing after a failure. -/
theorem tight_loop [Nonempty I] (b : SplitCore E x dc bc tlo thi r lbar)
    (hj : ∀ j, 0 < E.e j ∨ E.P.β j * (1 - E.P.δ) ^ (1 - E.σ j) < 1) (hu : 0 ≤ u) :
    ∃ m0 M c ch, 0 < m0 ∧ m0 ≤ E.P.K0 ∧ E.P.K0 ≤ M ∧ 0 < c ∧
      ∀ (St : Type u) [Fintype St] [DecidableEq St] [Nonempty St] (e : St → Disturbance)
        (x0 : InstitutionalState) (P : List St → St → ℝ),
        InstitutionalViability x0 → x0.budget ≤ adminCost x0 →
        (∀ s, e s ≠ Disturbance.costSurge) → (∀ h s, 0 < P h s) → (∀ h, ∑ s, P h s = 1) →
        2 * adminCost x0 * u ≤ lbar →
        ∃ z a, LoopI (idleMarket E ((1 - tlo) * lbar)) E
            (usedN E ((1 - tlo) * lbar)
              ((onTree e x0 (tightRule x0) P (splitD E x dc bc tlo thi r lbar) u).full c) z)
            e x0 (tightRule x0) P (splitD E x dc bc tlo thi r lbar) u c z a ∧
          (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, c ≤ z n 1 ∧ z n 1 ≤ ch) ∧
          (∀ h, (FinancingOpen (stateAt e x0 (tightRule x0) h) →
              (stateAt e x0 (tightRule x0) h).budget = adminCost x0) ∧
            (¬ FinancingOpen (stateAt e x0 (tightRule x0) h) →
              (stateAt e x0 (tightRule x0) h).budget = 0)) ∧
          ((∃ t g0, SplitBase E x dc bc tlo thi r lbar t g0) →
            LoopI (market E) E
              (cap ((onTree e x0 (tightRule x0) P (splitD E x dc bc tlo thi r lbar) u).full c) z)
              e x0 (tightRule x0) P (splitD E x dc bc tlo thi r lbar) u c z a) := by
  obtain ⟨m0, M, c, ch, h1, h2, h3, h4, hall⟩ := hours_loop.{u} b hj hu 1
  refine ⟨m0, M, c, ch, h1, h2, h3, h4, fun St _ _ _ e x0 P hx0 hb hs hP hP1 hlev => ?_⟩
  have hl : ∀ n : IHist St, (levyAt e x0 (tightRule x0) (ihl n) : ℝ) * u ≤ lbar := fun n => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hu) hlev
    have : levyAt e x0 (tightRule x0) (ihl n) ≤ 2 * adminCost x0 := by
      unfold levyAt tightRule raiseRule
      split_ifs <;> omega
    exact_mod_cast this
  obtain ⟨z, a, hL, hB, hC, hm⟩ := hall St e x0 (tightRule x0) P hx0 hP hP1 hl
    (raise_row_inf hP hx0 fun h s _ hc => ((tight_stock hx0 hb hs h).2.2.2 s).2 hc)
  exact ⟨z, a, hL, hB, hC, fun h => ⟨(tight_stock hx0 hb hs h).2.1, (tight_stock hx0 hb hs h).2.2.1⟩,
    hm⟩

end Main

/-! ## Witnesses at yearly numbers -/

section Witness

/-- The yearly economy on the tree of all histories: the levy is 1% of output,
2% after a failed repair, a cut comes with chance `1/4` a year, and compute
loses the part `dc` a year. -/
noncomputable abbrev yearT (dc : ℝ) : VInf Bool (Fin 2) (Fin 1) (Fin 1) :=
  onTree shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP
    (splitD yearH ![3 / 4, 1 / 4] dc 100 0 1 VotingRulesOnMenu.majorityRule (1 / 50)) (1 / 10000)

/-- **The year economy with no last date, at any wear of compute (PROVED).** It
has the loop of `hours_loop`. The history that starts with a cut is a closed
node. At every node the levy is positive, both households work, and moving the
levy off wages would raise the hours of both, and output. When compute loses a
third a year, none is idle and the loop is that of the economy itself. -/
theorem year_loop {dc : ℝ} (h0 : 0 ≤ dc) (h1 : dc < 1) :
    ∃ (m0 M c ch : ℝ) (z : Plan (IHist Bool)) (a : Fin 2 → IHist Bool → ℝ),
      0 < m0 ∧ m0 ≤ 64 ∧ 64 ≤ M ∧ 0 < c ∧
      LoopI (idleMarket yearH ((1 - 0) * (1 / 50))) yearH
        (usedN yearH ((1 - 0) * (1 / 50)) ((yearT dc).full c) z) shock canonicalInstitutionalState
        (tightRule canonicalInstitutionalState) cutP
        (splitD yearH ![3 / 4, 1 / 4] dc 100 0 1 VotingRulesOnMenu.majorityRule (1 / 50))
        (1 / 10000) c z a ∧
      (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, c ≤ z n 1 ∧ z n 1 ≤ ch) ∧
      ¬ FinancingOpen (stateAt shock canonicalInstitutionalState
        (tightRule canonicalInstitutionalState) [true]) ∧
      (∀ n, 0 < (yearT dc).lam n ∧
        (∀ j, 0 < hoursF yearH (usedN yearH ((1 - 0) * (1 / 50)) ((yearT dc).full c) z n)
          ((yearT dc).full c) z j n) ∧
        ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1, s < s' →
          YM yearH (kN ((yearT dc).full c) plain z n)
              (usedN yearH ((1 - 0) * (1 / 50)) ((yearT dc).full c) z n) ((1 - s) * (yearT dc).lam n)
            < YM yearH (kN ((yearT dc).full c) plain z n)
              (usedN yearH ((1 - 0) * (1 / 50)) ((yearT dc).full c) z n) ((1 - s') * (yearT dc).lam n) ∧
          ∀ j, hM yearH (kN ((yearT dc).full c) plain z n)
              (usedN yearH ((1 - 0) * (1 / 50)) ((yearT dc).full c) z n) ((1 - s) * (yearT dc).lam n) j
            < hM yearH (kN ((yearT dc).full c) plain z n)
              (usedN yearH ((1 - 0) * (1 / 50)) ((yearT dc).full c) z n)
              ((1 - s') * (yearT dc).lam n) j) ∧
      (dc = 1 / 3 → LoopI (market yearH) yearH (cap ((yearT dc).full c) z) shock
        canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP
        (splitD yearH ![3 / 4, 1 / 4] dc 100 0 1 VotingRulesOnMenu.majorityRule (1 / 50))
        (1 / 10000) c z a) := by
  obtain ⟨m0, M, c, ch, h2, h3, h4, h5, hall⟩ :=
    tight_loop.{0} (yearS_core h0 h1)
      (fun j => Or.inl (by fin_cases j <;> norm_num [yearH])) (u := 1 / 10000) (by norm_num)
  obtain ⟨z, a, hL, hB, hC, -, hm⟩ := hall Bool shock canonicalInstitutionalState cutP
    canonical_institutional_viability canonical_tight.1 (fun s => by cases s <;> decide)
    (fun _ s => by cases s <;> norm_num [cutP]) (fun _ => by norm_num [cutP])
    (by rw [canonical_tight.2]; norm_num)
  refine ⟨m0, M, c, ch, z, a, h2, h3, h4, h5, hL, hB, hC, first_cut_inf, fun n => ?_, fun hd => ?_⟩
  · have h6 : (100 : ℝ) ≤ levyAt shock canonicalInstitutionalState
        (tightRule canonicalInstitutionalState) (ihl n) := by
      have : 100 ≤ levyAt shock canonicalInstitutionalState
          (tightRule canonicalInstitutionalState) (ihl n) := by
        show 100 ≤ (if _ then 2 * 100 else 100)
        split_ifs <;> norm_num
      exact_mod_cast this
    have hl : 0 < (yearT dc).lam n := mul_pos (by linarith) (by norm_num)
    refine ⟨hl, fun j => ?_, fun s hs s' hs' hss =>
      ⟨((hL.node n).moves hl s hs s' hs' hss).1, fun j => ((hL.node n).moves hl s hs s' hs' hss).2 j
        (by fin_cases j <;> norm_num [yearH])⟩⟩
    have hw := (hL.node n).clears.2.2.2.1.1
    have he : 0 < yearH.e j := by fin_cases j <;> norm_num [yearH]
    show 0 < (_ * yearH.e j / CompleteLoopHoursTree.yearχ) ^ (1 : ℝ)
    rw [Real.rpow_one]
    exact div_pos (mul_pos hw he) yearχ_pos
  · subst hd
    exact hm ⟨_, _, yearS_base⟩

/-- **Witness: no compute is ever idle (PROVED).** Compute loses a third a year. -/
theorem fast_witness : ∃ (m0 M c : ℝ) (z : Plan (IHist Bool)) (a : Fin 2 → IHist Bool → ℝ),
    0 < m0 ∧ 0 < c ∧
    LoopI (market yearH) yearH (cap ((yearT (1 / 3)).full c) z) shock canonicalInstitutionalState
      (tightRule canonicalInstitutionalState) cutP
      (splitD yearH ![3 / 4, 1 / 4] (1 / 3) 100 0 1 VotingRulesOnMenu.majorityRule (1 / 50))
      (1 / 10000) c z a ∧
    (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
    ¬ FinancingOpen (stateAt shock canonicalInstitutionalState
      (tightRule canonicalInstitutionalState) [true]) ∧
    ∀ n, 0 < (yearT (1 / 3)).lam n ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1, s < s' → ∀ j,
        hM yearH (kN ((yearT (1 / 3)).full c) plain z n) (cap ((yearT (1 / 3)).full c) z n)
            ((1 - s) * (yearT (1 / 3)).lam n) j
          < hM yearH (kN ((yearT (1 / 3)).full c) plain z n) (cap ((yearT (1 / 3)).full c) z n)
            ((1 - s') * (yearT (1 / 3)).lam n) j := by
  obtain ⟨m0, M, c, ch, z, a, h1, -, -, h2, -, h3, -, h4, h5, h6⟩ :=
    year_loop (dc := 1 / 3) (by norm_num) (by norm_num)
  have hL := h6 rfl
  exact ⟨m0, M, c, z, a, h1, h2, hL, h3, h4, fun n => ⟨(h5 n).1, fun s hs s' hs' hss =>
    fun j => ((hL.node n).moves (h5 n).1 s hs s' hs' hss).2 j
      (by fin_cases j <;> norm_num [yearH])⟩⟩

/-- The yearly economy with chosen hours in which only the first household can
work. The second is an owner, with patience `0.94` and curvature `3/2`. -/
noncomputable def ownS : HEcon (Fin 2) (Fin 1) (Fin 1) :=
  { yearH with σ := fun _ => 3 / 2, e := ![1, 0] }

theorem ownS_core {dc : ℝ} (h0 : 0 ≤ dc) (h1 : dc < 1) :
    SplitCore ownS ![0, 1] dc 100 0 1 VotingRulesOnMenu.majorityRule (1 / 50) :=
  { yearS_core h0 h1 with
    hreg :=
      { yearH_reg with
        e_nonneg := fun j => by fin_cases j <;> norm_num [ownS]
        works := ⟨0, by norm_num [ownS]⟩ }
    σ_gt_one := fun _ => by norm_num [ownS]
    x0_nonneg := fun j => by fin_cases j <;> norm_num
    x0_sum := by simp
    able := fun j => by
      fin_cases j
      · left; norm_num [ownS]
      · right; norm_num }

theorem ownS_means (j : Fin 2) :
    0 < ownS.e j ∨ ownS.P.β j * (1 - ownS.P.δ) ^ (1 - ownS.σ j) < 1 := by
  fin_cases j
  · left; norm_num [ownS]
  · right; exact CompleteLoopVoteTreeOwners.owner_patience

/-- **Witness: an owner who never works votes on the levy that moves hours
(PROVED).** Yearly numbers, no last date. The second household owns all claims
at the start and can't work. The levy is 1% of output, 2% after a failed repair,
and a cut comes with chance `1/4` a year. There is the loop of `hours_loop`. At
every node the levy is positive, the first household works and the owner works
zero hours, both consume, and moving the levy off wages would raise hours and
output. The history that starts with a cut is a closed node. -/
theorem owner_loop {dc : ℝ} (h0 : 0 ≤ dc) (h1 : dc < 1) :
    ∃ (m0 M c ch : ℝ) (z : Plan (IHist Bool)) (a : Fin 2 → IHist Bool → ℝ) (C : IHist Bool → ℝ)
      (V : VTree (IHist Bool) (Fin 2) (Fin 1) (Fin 1)),
      V = (onTree shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP
        (splitD ownS ![0, 1] dc 100 0 1 VotingRulesOnMenu.majorityRule (1 / 50))
          (1 / 10000)).full c ∧
      C = usedN ownS ((1 - 0) * (1 / 50)) V z ∧ 0 < m0 ∧ 0 < c ∧
      LoopI (idleMarket ownS ((1 - 0) * (1 / 50))) ownS C shock canonicalInstitutionalState
        (tightRule canonicalInstitutionalState) cutP
        (splitD ownS ![0, 1] dc 100 0 1 VotingRulesOnMenu.majorityRule (1 / 50))
        (1 / 10000) c z a ∧
      (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, c ≤ z n 1 ∧ z n 1 ≤ ch) ∧
      ¬ FinancingOpen (stateAt shock canonicalInstitutionalState
        (tightRule canonicalInstitutionalState) [true]) ∧
      ∀ n, 0 < V.lam n ∧ 0 < hoursF ownS (C n) V z 0 n ∧ hoursF ownS (C n) V z 1 n = 0 ∧
        (∀ j, 0 < consF (idleMarket ownS ((1 - 0) * (1 / 50))) ownS V z a j n) ∧
        ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1, s < s' →
          YM ownS (kN V plain z n) (C n) ((1 - s) * V.lam n)
              < YM ownS (kN V plain z n) (C n) ((1 - s') * V.lam n) ∧
            hM ownS (kN V plain z n) (C n) ((1 - s) * V.lam n) 0
              < hM ownS (kN V plain z n) (C n) ((1 - s') * V.lam n) 0 := by
  obtain ⟨m0, M, c, ch, h2, h3, h4, h5, hall⟩ :=
    tight_loop.{0} (ownS_core h0 h1) ownS_means (u := 1 / 10000) (by norm_num)
  obtain ⟨z, a, hL, hB, hC, -, -⟩ := hall Bool shock canonicalInstitutionalState cutP
    canonical_institutional_viability canonical_tight.1 (fun s => by cases s <;> decide)
    (fun _ s => by cases s <;> norm_num [cutP]) (fun _ => by norm_num [cutP])
    (by rw [canonical_tight.2]; norm_num)
  refine ⟨m0, M, c, ch, z, a, _, _, rfl, rfl, h2, h5, hL, hB, hC, first_cut_inf, fun n => ?_⟩
  have h6 : (100 : ℝ) ≤ levyAt shock canonicalInstitutionalState
      (tightRule canonicalInstitutionalState) (ihl n) := by
    have : 100 ≤ levyAt shock canonicalInstitutionalState
        (tightRule canonicalInstitutionalState) (ihl n) := by
      show 100 ≤ (if _ then 2 * 100 else 100)
      split_ifs <;> norm_num
    exact_mod_cast this
  have hw := (hL.node n).clears.2.2.2.1.1
  refine ⟨mul_pos (by linarith) (by norm_num), ?_, ?_, fun j => ((hL.node n).saves j).2,
    fun s hs s' hs' hss => ?_⟩
  · show 0 < (_ * (1 : ℝ) / CompleteLoopHoursTree.yearχ) ^ (1 : ℝ)
    rw [Real.rpow_one, mul_one]
    exact div_pos hw yearχ_pos
  · show (_ * (0 : ℝ) / CompleteLoopHoursTree.yearχ) ^ (1 : ℝ) = 0
    rw [Real.rpow_one, mul_zero, zero_div]
  · have h7 := (hL.node n).moves (mul_pos (by linarith) (by norm_num)) s hs s' hs' hss
    exact ⟨h7.1, h7.2 0 (by norm_num [ownS])⟩

/-- **NEGATIVE: neither work nor claims.** Drop the condition `able` for one
household, at the first node. There it has nothing to consume, so there is no vote
equilibrium with any technology, levies, closures, chances and least capacity. -/
theorem no_means_hours_NEGATIVE {S I κ J : Type*} [Fintype S] [Fintype I] [DecidableEq I]
    [Fintype κ] [Fintype J] {W : VInf S I κ J} {F : Tech} {om : ℝ} {j : I} 
    (hℓ : W.lab j ⟨0, Fin.elim0⟩ = 0) (hx : W.x0 j = 0) : ¬ ∃ c z a, VoteEqI F om W c z a := by
  rintro ⟨c, z, a, hv⟩
  set r0 : IHist S := ⟨0, Fin.elim0⟩
  have h1 := hv.pos j r0
  have h2 := (hv.limits j r0).1
  have h3 : ain (W.house c) j (a j) r0 = 0 := by
    show W.x0 j * W.P.K0 = 0
    rw [hx, zero_mul]
  have h4 : yI F om W c z j r0 = 0 := by
    show W.lab j r0 * _ = 0
    rw [hℓ, zero_mul]
  unfold cN at h1
  rw [h3, h4] at h1
  linarith

end Witness

/-! ## What fails when compute wears out slowly -/

section Negative

variable {S : Type u} [Fintype S] {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] [DecidableEq J] {E : HEcon I κ J} {W : VInf S I κ J} {x0 : I → ℝ}
  {dc bc tlo thi lbar c : ℝ} {r : VotingRulesOnMenu.VotingRule I} {z : Plan (IHist S)}
  {a : I → IHist S → ℝ} {F : Tech}

omit [DecidableEq J] in
/-- **When there is more compute than the heaviest levy leaves room for (PROVED).**
Take a closed node where compute is at least what is wanted there under that
levy. If compute loses less a year than the demand for it falls when capital
only wears out, there is more compute at every next node than
firms would want under the heaviest levy on wages. Under the rule on use the
rest is idle. With no such rule, and a lighter levy on wages, firms may want all
of it. This holds for every plan that keeps the laws, best or not. -/
theorem idle_next (b : SplitCore E x0 dc bc tlo thi r lbar)
    (hW : W.toVData = splitD E x0 dc bc tlo thi r lbar) (hA : AllocI F (omE E) W c z a)
    {n k : IHist S} (hk : ipar k = some n) (h0 : W.kap n = 0)
    (hK : 0 < kN (W.full c) plain z n) (hrn : 0 ≤ rT F (W.full c) plain z n)
    (hown : ∑ j, ain (W.house c) j (a j) n = kN (W.full c) plain z n)
    (hc : demS E (kN (W.full c) plain z n) ((1 - tlo) * lbar) ≤ cap (W.full c) z n)
    (hd : (1 - E.P.δ) ^ eD E < 1 - dc) :
    demS E (kN (W.full c) plain z k) ((1 - tlo) * lbar) < cap (W.full c) z k := by
  obtain ⟨D', lam, kap, pr, lq, lab, lo, hi, rl, keep⟩ := W
  obtain rfl : D' = _ := hW
  set W : VInf S I κ J := ⟨splitD E x0 dc bc tlo thi r lbar, lam, kap, pr,
    lq, lab, lo, hi, rl, keep⟩ with hWd
  have hin : Inner (W.full c) n := ⟨k, hk⟩
  have hi : 0 ≤ iT F (W.full c) plain z n := by
    have h1 : 0 ≤ baseN (W.full c) z n := mul_nonneg b.bc_pos.le (le_max_left _ _)
    have h2 : 0 ≤ topT F (W.full c) plain z n :=
      le_min hrn (mul_nonneg b.bc_pos.le (le_max_left _ _))
    have h3 := hA.share_mem n
    show 0 ≤ spT F (W.full c) plain z n (z n 3)
    unfold spT
    rw [ite_eq_left hin]
    nlinarith [mul_nonneg h3.1 h2, mul_nonneg (sub_nonneg.mpr h3.2) h1]
  have e1 : cap (W.full c) z k = (1 - dc) * cap (W.full c) z n + iT F (W.full c) plain z n / bc := by
    have e2 : cap (W.full c) z k = z n 1 := by
      unfold cap; rw [show (W.full c).tr.par k = some n from hk]
    rw [e2, hA.build n]; exact ite_eq_left hin
  have e3 : kN (W.full c) plain z k = z n 0 := by
    unfold kN; rw [show (W.full c).tr.par k = some n from hk]; rfl
  have h5 : z n 0 ≤ (1 - E.P.δ) * kN (W.full c) plain z n := by
    rw [hA.clear n, ← hown, mul_sum]
    exact sum_le_sum fun j _ => (hA.limits j n).2 h0
  have h6 : 0 ≤ z n 0 := by
    rw [hA.clear n]; exact sum_nonneg fun j _ => (hA.limits j n).1
  have hτ1 : (1 - tlo) * lbar < 1 - E.P.α - E.P.γ := b.wage_ok
  have hδ : 0 < 1 - E.P.δ := by linarith [b.δ_lt_one]
  have hD0 : ∀ K, 0 < K → 0 < demS E K ((1 - tlo) * lbar) := fun K hK' => by
    rw [← CompleteLoopHoursLasts.low_D b.hreg b.tau0 b.wage_ok hK']
    exact (CompleteLoopHoursLasts.low_reg b.hreg b.wage_ok).D_pos hK'
  have h7 : demS E (z n 0) ((1 - tlo) * lbar)
      ≤ (1 - E.P.δ) ^ eD E * demS E (kN (W.full c) plain z n) ((1 - tlo) * lbar) := by
    have h8 := CompleteLoopHoursScarce.demS_scale b.hreg hK hδ b.tau0 hτ1
    rcases h6.eq_or_lt with h | h
    · rw [← h, demS_zero b.hreg]
      exact mul_nonneg (Real.rpow_nonneg hδ.le _) (hD0 _ hK).le
    · exact (demS_mono b.hreg h h5 b.tau0 le_rfl hτ1).trans h8.le
  have h8 := div_nonneg hi b.bc_pos.le
  have h9 := mul_lt_mul_of_pos_right hd (hD0 _ hK)
  have h10 := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr b.dc_lt_one.le)
  rw [e1, e3]
  linarith

open CompleteLoopTreeRangeInfinite in
/-- The first node of the tree of all histories. -/
def root0 : IHist Unit := ⟨0, Fin.elim0⟩

/-- The yearly economy on the line of dates, with financing closed at the first
date, the levy at its bound and compute that loses the part `dc` a year. -/
noncomputable def slowW (dc : ℝ) : VInf Unit (Fin 2) (Fin 1) (Fin 1) :=
  { splitD yearF ![3 / 4, 1 / 4] dc 100 0 1 VotingRulesOnMenu.majorityRule (1 / 50) with
    lam := fun _ => 1 / 50, kap := fun n => if n.1 = 0 then 0 else 1, pr := fun _ => 1 }

instance (dc : ℝ) : (slowW dc).Plain := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem slowW_ok (dc : ℝ) : InfOK (slowW dc) (1 / 50) 1 where
  lam_nonneg := fun _ => by show (0 : ℝ) ≤ 1 / 50; norm_num
  lam_le := fun _ => le_rfl
  open_or := fun n => by
    show (if n.1 = 0 then (0 : ℝ) else 1) = 0 ∨ (if n.1 = 0 then (0 : ℝ) else 1) = 1
    split_ifs <;> simp
  rows := fun n => by
    rw [row_eq]
    split_ifs with h
    · exact Nat.zero_le _
    · have h0 : n.1 = 0 := by
        by_contra hn
        exact h (show (if n.1 = 0 then (0 : ℝ) else 1) = 1 from ite_eq_right hn)
      have h1 : (itree Unit).par n = none := by
        show ipar n = none
        obtain ⟨t, v⟩ := n
        obtain rfl : t = 0 := h0
        rfl
      unfold rowBefore
      rw [h1]
  pr_pos := fun _ => one_pos
  pr_root := fun _ => rfl
  pr_sum := fun _ => by simp [slowW]

theorem slow_power : (1 - yearF.P.δ) ^ eD yearF < 24 / 25 := by
  have hδ : yearF.P.δ = 2 / 25 := rfl
  have h9 : eD yearF = 33 / 64 := yearS_shares.2.1
  rw [hδ, h9]
  have h : (24 / 25 : ℝ) = ((24 / 25 : ℝ) ^ (64 : ℕ)) ^ (1 / 64 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h' : (1 - 2 / 25 : ℝ) ^ (33 / 64 : ℝ) = ((1 - 2 / 25 : ℝ) ^ (33 : ℕ)) ^ (1 / 64 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [h, h']
  exact Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)

/-- **NEGATIVE: compute that wears out slowly.** The yearly economy starts with
just the compute it demands. With compute that loses a third a year every
condition of `SplitBase` holds. Now let compute lose 4% a year or less, against
8% for capital. All but `wears` hold, and a repair has failed at the first date.
In every vote equilibrium of the economy with no rule on use there is more
compute at the second date than firms would want under the heaviest levy on
wages. So the conclusion of `split_votes` fails. That compute is idle there is
not shown, since firms want more under a lighter levy. With the rule on use
`idle_votes` still gives an equilibrium, and compute does stand idle in it.
The economy differs from that of `year_loop` in its first compute, its levy,
which is 2% of output at every date, and its closures. -/
theorem slow_wear_NEGATIVE :
    SplitBase yearF ![3 / 4, 1 / 4] (1 / 3) 100 0 1 VotingRulesOnMenu.majorityRule (1 / 50)
      (23 / 50) (27 / 25) ∧
    ∀ dc ∈ Set.Icc (0 : ℝ) (1 / 25),
      SplitCore yearF ![3 / 4, 1 / 4] dc 100 0 1 VotingRulesOnMenu.majorityRule (1 / 50) ∧
      capTot yearF.P ≤ demS yearF yearF.P.K0 ((1 - 0) * (1 / 50)) ∧
      InfOK (slowW dc) (1 / 50) 1 ∧
      (∀ c z a, VoteEqI (market yearF) (omE yearF) (slowW dc) c z a → ∀ k, ipar k = some root0 →
        demS yearF (kN ((slowW dc).full c) plain z k) ((1 - 0) * (1 / 50))
          < cap ((slowW dc).full c) z k) ∧
      ∃ c z a, VoteEqI (idleMarket yearF ((1 - 0) * (1 / 50))) (omE yearF) (slowW dc) c z a ∧
        ∀ k, ipar k = some root0 →
          demS yearF (kN ((slowW dc).full c) plain z k) ((1 - 0) * (1 / 50))
            < cap ((slowW dc).full c) z k := by
  refine ⟨{ yearF_core (by norm_num) (by norm_num) with
      start := yearF_start.le
      wears := by norm_num; exact yearF_wears }, fun dc hdc => ?_⟩
  have hb := yearF_core (dc := dc) hdc.1 (by linarith [hdc.2])
  have hK0 : (0 : ℝ) < yearF.P.K0 := yearF_reg.reg.K0_pos
  have hC0 : 0 < capTot yearF.P := capTot_pos yearF_reg.reg
  have hown : ∀ (c : ℝ) (z : Plan (IHist Unit)) (a : Fin 2 → IHist Unit → ℝ),
      ∑ j, ain ((slowW dc).house c) j (a j) root0
      = kN ((slowW dc).full c) plain z root0 := fun c z a => by
    show ∑ j, ![3 / 4, 1 / 4] j * yearF.P.K0 = yearF.P.K0
    rw [Fin.sum_univ_two]; norm_num; ring
  have hτ : ∀ {c z a} {F : Tech}, AllocI F (omE yearF) (slowW dc) c z a →
      0 ≤ tauN ((slowW dc).full c) z root0 ∧ tauN ((slowW dc).full c) z root0 < Ls yearF :=
    fun {c z a F} hA => by
      have h1 : z root0 2 ∈ Set.Icc (0 : ℝ) 1 := hA.split_mem root0
      have h2 := levy_between hb (l := 1 / 50) (by norm_num) le_rfl h1
      exact ⟨h2.1, h2.2.trans_lt hb.wage_ok⟩
  have hp : (1 - yearF.P.δ) ^ eD yearF < 1 - dc := slow_power.trans_le (by linarith [hdc.2])
  refine ⟨hb, yearF_start.le, slowW_ok dc, fun c z a hv k hk => ?_, ?_⟩
  · refine idle_next hb rfl hv.toAllocI hk rfl hK0 ?_ (hown c z a) yearF_start.ge hp
    exact (market_clears yearF_reg hK0 hC0 (hτ hv.toAllocI).1 (hτ hv.toAllocI).2).2.2.2.2.1.2.1
  · obtain ⟨m0, M, c, ch, -, -, -, -, hall⟩ := idle_votes.{0} hb
      (fun j => Or.inl (by fin_cases j <;> norm_num [yearF, yearH])) 1
    obtain ⟨z, a, hv, -, -⟩ := hall Unit (slowW dc) rfl (slowW_ok dc)
    refine ⟨c, z, a, hv, fun k hk => ?_⟩
    refine idle_next hb rfl hv.toAllocI hk rfl hK0 ?_ (hown c z a) yearF_start.ge hp
    have h3 : 0 < min (capTot yearF.P) (demS yearF yearF.P.K0 ((1 - 0) * (1 / 50))) :=
      lt_min hC0 (hC0.trans_le yearF_start.le)
    exact (market_clears yearF_reg hK0 h3 (hτ hv.toAllocI).1 (hτ hv.toAllocI).2).2.2.2.2.1.2.1

end Negative

end CompleteLoopHoursVoteJoin

#print axioms CompleteLoopHoursVoteJoin.node_at
#print axioms CompleteLoopHoursVoteJoin.dsum_le
#print axioms CompleteLoopHoursVoteJoin.best_inf
#print axioms CompleteLoopHoursVoteJoin.loop_of
#print axioms CompleteLoopHoursVoteJoin.hours_loop
#print axioms CompleteLoopHoursVoteJoin.tight_loop
#print axioms CompleteLoopHoursVoteJoin.year_loop
#print axioms CompleteLoopHoursVoteJoin.fast_witness
#print axioms CompleteLoopHoursVoteJoin.ownS_core
#print axioms CompleteLoopHoursVoteJoin.ownS_means
#print axioms CompleteLoopHoursVoteJoin.owner_loop
#print axioms CompleteLoopHoursVoteJoin.no_means_hours_NEGATIVE
#print axioms CompleteLoopHoursVoteJoin.idle_next
#print axioms CompleteLoopHoursVoteJoin.slowW_ok
#print axioms CompleteLoopHoursVoteJoin.slow_power
#print axioms CompleteLoopHoursVoteJoin.slow_wear_NEGATIVE
