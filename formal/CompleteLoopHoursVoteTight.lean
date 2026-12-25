/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopHoursVoteTree
import CompleteLoopVoteTight
import CompleteLoopHoursTree

/-!
# The complete loop in which the vote on the levy moves hours

**The theorem to cite is `split_votes_tight`.** Its witness is `split_witness`,
and its limits are listed below in full.

`CompleteLoopVoteTight` is the finite version of the complete loop. The levy
does not change how much people work there. Here it does. Labour's part of the
levy is a levy on wages, so a vote that moves it moves hours, output, rent and
incomes. The levy rule, the institution and the account of the levy are those of
`CompleteLoopVoteTight`.

## Results

- `split_votes_tight` (**PROVED**): existence from primitives on every finite
  tree of shocks. One equilibrium has all of `SplitVotes`: best plans of
  consumption, hours and claims, votes on the split and on new compute that no
  decisive coalition can beat, the milestone chain at every node, and every use
  of output named.
- `SplitAt`, `split_at` (**PROVED**): the accounts of a node. The labour market
  clears at the levy on wages in force. All compute is used. Budgets hold in
  goods, hours and claims. Output and the capital that is left are: what
  households use with the cost of their work in it, capital carried out,
  investment in compute, the levy, and running compute. The rent is part of
  capital income, so it is in what households use, save or invest.
- `SplitAt.moves` (**PROVED**): where there is a levy, moving it off wages raises
  output and the hours of every household that can work, at the capital and compute
  of that node.
- `SplitSettle` (**PROVED** in `split_votes_tight`): the same with the levy split
  into administration paid, the stock carried on and what a cut destroyed.
- `SplitLast` (**PROVED** in `split_votes_tight`): at a last date nothing is
  carried out, invested or levied, and nothing is left over.
- `best_hours` (**PROVED**): no other plan of consumption, hours and claims does
  better.

## Witness, at yearly numbers

- `split_witness`: capital's share is a third, capital loses 8% a year and
  compute a third, and patience is `24/25` and `47/50`. The levy is 1% of output
  and 2% after a failed repair. A cut comes with chance `1/4` a year. For any
  number of dates from two on, the equilibrium exists and has a closed node with
  a next date. At every node with a next date the levy is positive, both
  households work, and the split moves their hours.
- `yearS_base`: every condition holds at these numbers, `Wears` included.

## NEGATIVE

- `no_wear_NEGATIVE`: drop only the condition that compute wears out. Capital
  falls after a failed repair, compute does not, and in every vote equilibrium
  compute is more than is demanded at the second date. So the scarcity that
  `split_votes_on_every_tree` gives is lost. Whether a vote equilibrium exists
  there is not claimed either way.
- `CompleteLoopHoursScarce.owner_jumps_NEGATIVE`: why scarcity matters. Once
  compute is not scarce an owner's best split can jump.
- `CompleteLoopVoteTight.drop_one_NEGATIVE`: leave out one of the accounts and
  output is not used up. It is about the version in which hours do not move.

## Limits, in full

- The tree is finite. `CompleteLoopHoursVoteJoin.hours_loop` has no last date.
  Here, at the last date the institution's stock and the compute
  are still there.
- At least one household can work. One that never works has some claims at the
  start (`SplitCore.able`).
- Compute is scarce at the start and wears out fast enough (`Wears`). Nobody may
  build more of it than next date's demand under the heaviest levy on wages.
- Which split wins is not computed. That another split would change hours is
  proved. That the vote changes over time is not.
- The levy's size is a rule, not a vote. What a unit of administration costs is
  given, and so are the range of the split, the voting rule and its quota.
- A voter on the split takes the investment at that node as given. A voter on
  investment looks at that node and the next ones. Both take what others carry
  as given.
- A surge in costs is left out. Every other shock and every law is covered.
- Households do not work less when they are richer. All have the same `ψ`.
- Curvature is above one, patience below one, and depreciation between zero and
  one. Nobody borrows.
- The first capital, claims, compute and stock are given.
- Uniqueness is not claimed. The numbers are an example and are not fitted.

## Label

**PROVED**, with these limits.
-/

namespace CompleteLoopHoursVoteTight

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopTree CompleteLoopRepairRisk CompleteLoopRepairTree
  CompleteLoopRepairLedger CompleteLoopNodeRange CompleteLoopVoteTreeHouse CompleteLoopVoteMarket
  CompleteLoopVoteTree CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange CompleteLoopVoteTight
  CrraGeneralSigma
open CompleteLoopHours CompleteLoopHoursMarket CompleteLoopHoursTree CompleteLoopHoursVoteTree
open CompleteLoopHoursLasts (Ls eD phi Wears)
open CompleteLoopHoursScarce (pw demS demS_mono binds_of_le withTau_reg)
open CompleteLoopJoins (theta)

universe w'

/-! ## What happens at a node -/

section Accounts

variable {Nd I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J]

/-- Household `j`'s hours at a node, at the levy on wages in force there. -/
noncomputable def hoursS (E : HEcon I κ J) (V : VTree Nd I κ J) (z : Plan Nd) (j : I) (n : Nd) : ℝ :=
  hM E (kN V plain z n) (cap V z n) (tauN V z n) j

/-- The wage at a node for one unit of effective labour, net of the levy on wages. -/
noncomputable def wageS (E : HEcon I κ J) (V : VTree Nd I κ J) (z : Plan Nd) (n : Nd) : ℝ :=
  wM E (kN V plain z n) (cap V z n) (tauN V z n)

/-- What household `j` consumes at a node beyond the cost of its work. -/
noncomputable def consS (E : HEcon I κ J) (V : VTree Nd I κ J) (z : Plan Nd) (a : I → Nd → ℝ)
    (j : I) (n : Nd) : ℝ :=
  cN (frame V fun j => crraUtility (V.σ j)) (numsT (market E) (omE E) V plain z).1
    (numsT (market E) (omE E) V plain z).2 j (a j) n

/-- The goods household `j` uses at a node, the cost of its work included. -/
noncomputable def eatsS (E : HEcon I κ J) (V : VTree Nd I κ J) (z : Plan Nd) (a : I → Nd → ℝ)
    (j : I) (n : Nd) : ℝ :=
  consS E V z a j n + cost E.ψ (E.χ j) (hoursS E V z j n)

/-- **One node of the economy in which the split moves hours.** -/
structure SplitAt (E : HEcon I κ J) (V : VTree Nd I κ J) (z : Plan Nd) (a : I → Nd → ℝ) (n : Nd) :
    Prop where
  room : 0 < kN V plain z n ∧ 0 < cap V z n
  /-- the labour market clears at the levy on wages in force, each household's
  hours are its one best choice, and output and rent are those of that market -/
  clears : MarketProps E (kN V plain z n) (cap V z n) (tauN V z n)
  /-- all compute is used, and its rent is what it earns beyond its running cost -/
  scarce : cap V z n ≤ demS E (kN V plain z n) (tauN V z n) ∧
    rT (market E) V plain z n = E.P.γ * yT (market E) V plain z n - uc E.P * cap V z n
  /-- the claims brought in add up to the capital in use -/
  owned : ∑ j, ain (frame V fun j => crraUtility (V.σ j)) j (a j) n = kN V plain z n
  /-- each household's budget in goods, hours and claims -/
  budget : ∀ j, eatsS E V z a j n + a j n
    = (numsT (market E) (omE E) V plain z).1 n
        * ain (frame V fun j => crraUtility (V.σ j)) j (a j) n
      + wageS E V z n * E.e j * hoursS E V z j n
  saves : ∀ j, 0 ≤ a j n ∧ 0 < consS E V z a j n
  /-- every use of output: what households use with the cost of work in it,
  capital carried out, investment in compute, the levy, and running compute -/
  goods : ∑ j, eatsS E V z a j n + z n 0 + iT (market E) V plain z n
      + V.lam n * yT (market E) V plain z n + uc E.P * cap V z n
    = yT (market E) V plain z n + (1 - E.P.δ) * kN V plain z n
  /-- moving the levy off wages raises output, and the hours of everyone who can work -/
  moves : 0 < V.lam n → ∀ s ∈ Set.Icc (V.lo n) (V.hi n), ∀ s' ∈ Set.Icc (V.lo n) (V.hi n), s < s' →
    YM E (kN V plain z n) (cap V z n) ((1 - s) * V.lam n)
        < YM E (kN V plain z n) (cap V z n) ((1 - s') * V.lam n) ∧
      ∀ j, 0 < E.e j → hM E (kN V plain z n) (cap V z n) ((1 - s) * V.lam n) j
        < hM E (kN V plain z n) (cap V z n) ((1 - s') * V.lam n) j

/-- No plan of consumption, hours and claims does better, within the limits
and with positive consumption net of the cost of work. -/
def BestHours [Fintype Nd] (E : HEcon I κ J) (V : VTree Nd I κ J) (z : Plan Nd)
    (a : I → Nd → ℝ) : Prop :=
  ∀ j (b h : Nd → ℝ), Limits (frame V fun j => crraUtility (V.σ j)) j b → (∀ n, 0 ≤ h n) →
    (∀ n, 0 < (numsT (market E) (omE E) V plain z).1 n
        * ain (frame V fun j => crraUtility (V.σ j)) j b n
      + wageS E V z n * E.e j * h n - cost E.ψ (E.χ j) (h n) - b n) →
    ∑ n, V.P.β j ^ V.tr.rank n * V.pr n * crraUtility (V.σ j)
        ((numsT (market E) (omE E) V plain z).1 n
          * ain (frame V fun j => crraUtility (V.σ j)) j b n
        + wageS E V z n * E.e j * h n - cost E.ψ (E.χ j) (h n) - b n)
      ≤ ∑ n, V.P.β j ^ V.tr.rank n * V.pr n * crraUtility (V.σ j) (consS E V z a j n)

variable {E : HEcon I κ J}

omit [DecidableEq I] [DecidableEq J] in
/-- What a household keeps of its wage at its chosen hours is its share of
what the cost of work leaves of net wages. -/
theorem work_split (H : HReg E) {K C τ : ℝ} (hK : 0 < K) (hC : 0 < C) (h0 : 0 ≤ τ) (h1 : τ < Ls E)
    (j : I) : ell E j * (omE E * ((Ls E - τ) * YM E K C τ))
      = wM E K C τ * E.e j * hM E K C τ j - cost E.ψ (E.χ j) (hM E K C τ j) := by
  have H' := mkt_reg H hC h0 h1
  have hψ := H.ψ_pos
  have e1 : wM E K C τ * E.e j * hM E K C τ j
      = ell E j * ((1 - E.P.α - E.P.γ - τ) * YM E K C τ) := net_pay H' hK j
  have e2 : cost E.ψ (E.χ j) (hM E K C τ j)
      = E.ψ / (1 + E.ψ) * (ell E j * ((1 - E.P.α - E.P.γ - τ) * YM E K C τ)) := cost_share H' hK j
  rw [e1, e2]
  unfold omE Ls
  have : (1 : ℝ) + E.ψ ≠ 0 := by linarith
  field_simp
  ring

omit [DecidableEq I] in
/-- Rent when all compute is used. -/
theorem rent_scarce (H : HReg E) {K C τ : ℝ} (hK : 0 < K) (hC : 0 < C) (h0 : 0 ≤ τ) (h1 : τ < Ls E)
    (hs : C ≤ demS E K τ) : rentM E K C τ = E.P.γ * YM E K C τ - uc E.P * C := by
  obtain ⟨-, -, -, -, -, h2, -, h3⟩ := market_clears H hK hC h0 h1
  rw [h2, min_eq_right (binds_of_le H hK hC h0 h1 hs)] at h3
  linarith

variable {V : VTree Nd I κ J} {x0 : I → ℝ} {dc bc tlo thi lbar : ℝ}
  {r : VotingRulesOnMenu.VotingRule I} {z : Plan Nd} {a : I → Nd → ℝ}

/-- **The accounts of a node (PROVED).** -/
theorem split_at [Fintype Nd] (b : SplitCore E x0 dc bc tlo thi r lbar)
    (hV : V.toVData = splitD E x0 dc bc tlo thi r lbar) (hL : V.lab = fun j _ => V.ℓ j)
    (hv : VoteEqT (market E) (omE E) V plain z a) {n : Nd} (hl0 : 0 ≤ V.lam n) (hl : V.lam n ≤ lbar)
    (hK : 0 < kN V plain z n) (hC : 0 < cap V z n)
    (hs : cap V z n ≤ demS E (kN V plain z n) ((1 - tlo) * lbar)) : SplitAt E V z a n := by
  obtain ⟨D', tr, lam, kap, pr, cl, lq, lab, lo, hi, rl, keep⟩ := V
  obtain rfl : D' = _ := hV
  obtain rfl : lab = fun j _ => (splitD E x0 dc bc tlo thi r lbar).ℓ j := hL
  set V : VTree Nd I κ J := ⟨splitD E x0 dc bc tlo thi r lbar, tr, lam, kap, pr, cl,
    lq, _, lo, hi, rl, keep⟩ with hVd
  have H := b.hreg
  have hz : z n 2 ∈ Set.Icc tlo thi := V.wide (hv.split_mem n)
  have hτ : ∀ s ∈ Set.Icc tlo thi, 0 ≤ (1 - s) * lam n ∧ (1 - s) * lam n ≤ (1 - tlo) * lbar :=
    fun s hs' => ⟨mul_nonneg (by linarith [hs'.2, b.thi_le_one]) hl0,
      mul_le_mul (by linarith [hs'.1]) hl hl0 (by linarith [b.tlo_le, b.thi_le_one])⟩
  have h0 : 0 ≤ tauN V z n := (hτ _ hz).1
  have hb : tauN V z n ≤ (1 - tlo) * lbar := (hτ _ hz).2
  have h1 : tauN V z n < Ls E := hb.trans_lt b.wage_ok
  have hs' : cap V z n ≤ demS E (kN V plain z n) (tauN V z n) :=
    hs.trans (demS_mono H hK le_rfl h0 hb b.wage_ok)
  have hrn : rT (market E) V plain z n
      = E.P.γ * yT (market E) V plain z n - uc E.P * cap V z n := rent_scarce H hK hC h0 h1 hs'
  have hown : ∑ j, ain (frame V fun j => crraUtility (V.σ j)) j (a j) n = kN V plain z n := by
    show ∑ j, (match tr.par n with
        | none => x0 j * E.P.K0
        | some m => a j m) = match tr.par n with
        | none => E.P.K0
        | some m => plain m (z m 0)
    rcases tr.par n with _ | m
    · show ∑ j, x0 j * E.P.K0 = E.P.K0
      rw [← sum_mul, b.x0_sum, one_mul]
    · exact (hv.clear m).symm
  have hcons : ∀ j, consS E V z a j n
      = (numsT (market E) (omE E) V plain z).1 n
          * ain (frame V fun j => crraUtility (V.σ j)) j (a j) n
        + ell E j * (omE E * ((Ls E - tauN V z n) * yT (market E) V plain z n)) - a j n :=
    fun j => rfl
  refine ⟨⟨hK, hC⟩, market_clears H hK hC h0 h1, ⟨hs', hrn⟩, hown, fun j => ?_,
    fun j => ⟨((hv.best j).1 n).1, (hv.best j).2.1 n⟩, ?_, fun hlam s h3 s' h4 hss => ?_⟩
  · have h2 : ell E j * (omE E * ((Ls E - tauN V z n) * yT (market E) V plain z n))
        = wageS E V z n * E.e j * hoursS E V z j n - cost E.ψ (E.χ j) (hoursS E V z j n) :=
      work_split H hK hC h0 h1 j
    unfold eatsS
    rw [hcons, h2]
    ring
  · have h2 : ∑ j, cost E.ψ (E.χ j) (hoursS E V z j n)
        = E.ψ / (1 + E.ψ) * ((1 - E.P.α - E.P.γ - tauN V z n) * yT (market E) V plain z n) :=
      workCost_eq H hK hC h0 h1
    have h3 : (numsT (market E) (omE E) V plain z).1 n * kN V plain z n
        = (E.P.α - z n 2 * lam n) * yT (market E) V plain z n
          + (rT (market E) V plain z n - iT (market E) V plain z n) + (1 - E.P.δ) * kN V plain z n :=
      div_mul_cancel₀ _ hK.ne'
    have h5 : omE E + E.ψ / (1 + E.ψ) = 1 := by
      have : (1 : ℝ) + E.ψ ≠ 0 := by linarith [H.ψ_pos]
      unfold omE; field_simp
    have h6 : tauN V z n = (1 - z n 2) * lam n := rfl
    unfold eatsS
    simp only [hcons]
    rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib, ← mul_sum, hown, ← sum_mul,
      ell_sum H, one_mul, ← hv.clear n, h2, h3, hrn]
    unfold Ls
    set Y := yT (market E) V plain z n
    have h7 : omE E * ((1 - E.P.α - E.P.γ - tauN V z n) * Y)
        + E.ψ / (1 + E.ψ) * ((1 - E.P.α - E.P.γ - tauN V z n) * Y)
        = (1 - E.P.α - E.P.γ - tauN V z n) * Y := by rw [← add_mul, h5, one_mul]
    rw [h6] at h7 ⊢
    show _ + lam n * Y + _ = _
    linarith
  · have h5 := levy_moves_hours H hK hC (hτ s' (V.wide h4)).1
      (show (1 - s') * lam n < (1 - s) * lam n from mul_lt_mul_of_pos_right (by linarith) hlam)
      ((hτ s (V.wide h3)).2.trans_lt b.wage_ok)
    exact ⟨h5.2.1, h5.2.2.1⟩

/-- **Hours, claims and consumption are best together (PROVED).** -/
theorem best_hours [Fintype Nd] (b : SplitCore E x0 dc bc tlo thi r lbar)
    (hV : V.toVData = splitD E x0 dc bc tlo thi r lbar)
    (hπ : ∀ j n, 0 < V.P.β j ^ V.tr.rank n * V.pr n)
    (hv : VoteEqT (market E) (omE E) V plain z a) (hS : ∀ n, SplitAt E V z a n) :
    BestHours E V z a := by
  intro j c h hc hh hpos
  have hσ : 1 < V.σ j := by rw [hV]; exact b.σ_gt_one j
  have h1 : ∀ n, (numsT (market E) (omE E) V plain z).1 n
        * ain (frame V fun j => crraUtility (V.σ j)) j c n
      + wageS E V z n * E.e j * h n - cost E.ψ (E.χ j) (h n) - c n
      ≤ cN (frame V fun j => crraUtility (V.σ j)) (numsT (market E) (omE E) V plain z).1
        (numsT (market E) (omE E) V plain z).2 j c n := fun n => by
    have h2 := ((hS n).clears.1 j (h n) (hh n)).1
    have h3 := (hS n).budget j
    have h4 : eatsS E V z a j n = (numsT (market E) (omE E) V plain z).1 n
          * ain (frame V fun j => crraUtility (V.σ j)) j (a j) n
        + (numsT (market E) (omE E) V plain z).2 j n - a j n
        + cost E.ψ (E.χ j) (hoursS E V z j n) := rfl
    show _ ≤ (numsT (market E) (omE E) V plain z).1 n
        * ain (frame V fun j => crraUtility (V.σ j)) j c n
      + (numsT (market E) (omE E) V plain z).2 j n - c n
    have h5 : wageS E V z n * E.e j * h n - cost E.ψ (E.χ j) (h n)
      ≤ wageS E V z n * E.e j * hoursS E V z j n - cost E.ψ (E.χ j) (hoursS E V z j n) := h2
    linarith
  refine le_trans (sum_le_sum fun n _ => ?_) ((hv.best j).2.2 c hc fun n => (hpos n).trans_le (h1 n))
  exact mul_le_mul_of_nonneg_left (CompleteLoopTreeRange.crra_mono (one_pos.trans hσ)
    hσ.ne' (hpos n) (h1 n)) (hπ j n).le

omit [DecidableEq J] in
/-- **At a closed node capital wears out (PROVED).** -/
theorem closed_falls [Fintype Nd] (hv : VoteEqT (market E) (omE E) V plain z a) {n : Nd}
    (hown : ∑ j, ain (frame V fun j => crraUtility (V.σ j)) j (a j) n = kN V plain z n)
    (h0 : V.kap n = 0) :
    (∀ j, a j n ≤ (1 - V.P.δ) * ain (frame V fun j => crraUtility (V.σ j)) j (a j) n) ∧
      z n 0 ≤ (1 - V.P.δ) * kN V plain z n := by
  have h1 := fun j => ((hv.best j).1 n).2 h0
  refine ⟨h1, ?_⟩
  rw [hv.clear n, ← hown, mul_sum]
  exact sum_le_sum fun j _ => h1 j

end Accounts

/-! ## The institution, the levy and the votes together -/

section Main

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J]

/-- **Settlement at `m` with every use of output named**, when `n` comes next.
What the households use with the cost of their work, the capital carried out,
the voted investment in compute, running compute, the administration paid, the
stock carried on and what the shock destroyed are all of output, the capital
that is left and the stock brought in. -/
def SplitSettle {Nd St : Type*} (hl : Nd → List St) (e : St → Disturbance) (x0 : InstitutionalState)
    (f : LevyRule St) (u : ℝ) (E : HEcon I κ J) (V : VTree Nd I κ J) (z : Plan Nd)
    (a : I → Nd → ℝ) (m n : Nd) : Prop :=
  ∃ s, hl n = s :: hl m ∧
    ∑ j, eatsS E V z a j m + z m 0 + iT (market E) V plain z m + uc E.P * cap V z m
        + paidAdmin (stateAt e x0 f (hl m)) (levyAt e x0 f (hl m)) (e s)
            * (u * yT (market E) V plain z m)
        + (stateAt e x0 f (hl n)).budget * (u * yT (market E) V plain z m)
        + cutLoss (stateAt e x0 f (hl m)) (e s) * (u * yT (market E) V plain z m)
      = yT (market E) V plain z m + (1 - E.P.δ) * kN V plain z m
        + (stateAt e x0 f (hl m)).budget * (u * yT (market E) V plain z m)

/-- **Settlement at a last date.** Nothing is carried out, invested or levied. -/
def SplitLast {Nd : Type*} (E : HEcon I κ J) (V : VTree Nd I κ J) (z : Plan Nd) (a : I → Nd → ℝ)
    (m : Nd) : Prop :=
  (∀ j, a j m = 0) ∧ z m 0 = 0 ∧ iT (market E) V plain z m = 0 ∧ V.lam m = 0 ∧
    ∑ j, eatsS E V z a j m + uc E.P * cap V z m
      = yT (market E) V plain z m + (1 - E.P.δ) * kN V plain z m

/-- The economy on the tree of shocks, with the levy that leaves nothing over
and the split that moves hours. -/
noncomputable abbrev treeV {St : Type*} (e : St → Disturbance) (x0 : InstitutionalState)
    (P : List St → St → ℝ) (T : ℕ) (D : VData I κ J) (u c : ℝ) : VTree (RHist P T) I κ J :=
  tightV e x0 P T D u c

/-- **The chain in which the vote on the levy moves hours.** -/
structure SplitVotes {St : Type*} (e : St → Disturbance) (x0 : InstitutionalState)
    (P : List St → St → ℝ) (T : ℕ) [Fintype (RHist P T)] (E : HEcon I κ J) (D : VData I κ J)
    (u c : ℝ) (z : Plan (RHist P T)) (a : I → RHist P T → ℝ) : Prop where
  /-- best plans against the risk, claims that add up, and no ballot beaten,
  with hours, output and rent read at each split a voter compares -/
  eq : VoteEqT (market E) (omE E) (treeV e x0 P T D u c) plain z a
  /-- no other plan of consumption, hours and claims does better -/
  best : BestHours E (treeV e x0 P T D u c) z a
  /-- the accounts of every node -/
  node : ∀ n, SplitAt E (treeV e x0 P T D u c) z a n
  /-- events, evidence, recognition, financing and governance at every node -/
  event : ∀ n, EventOn (reachTree P T) (fun n => nodeList n.1) e x0 (lastFree T (tightRule x0)) P n
  inst : ∀ n : RHist P T, FinancingOpen (stateAt e x0 (lastFree T (tightRule x0)) (nodeList n.1)) ↔
    InstAt x0 (stateAt e x0 (lastFree T (tightRule x0)) (nodeList n.1))
  /-- a failed repair stops new claims, and capital wears out -/
  closed : ∀ n : RHist P T,
    ¬ FinancingOpen (stateAt e x0 (lastFree T (tightRule x0)) (nodeList n.1)) →
      VoteClosed x0 e (lastFree T (tightRule x0)) (fun n => nodeList n.1)
        (treeV e x0 P T D u c) z a n
  /-- the institution holds one administration while open, and nothing after a failure -/
  stock : ∀ n : RHist P T,
    (FinancingOpen (stateAt e x0 (lastFree T (tightRule x0)) (nodeList n.1)) →
      (stateAt e x0 (lastFree T (tightRule x0)) (nodeList n.1)).budget = adminCost x0) ∧
    (¬ FinancingOpen (stateAt e x0 (lastFree T (tightRule x0)) (nodeList n.1)) →
      (stateAt e x0 (lastFree T (tightRule x0)) (nodeList n.1)).budget = 0)
  /-- settlement with every use named, whichever date comes next -/
  settle : ∀ m n, (reachTree P T).par n = some m →
    SplitSettle (fun n : RHist P T => nodeList n.1) e x0 (lastFree T (tightRule x0)) u E
      (treeV e x0 P T D u c) z a m n
  last : ∀ m, (∃ n, (reachTree P T).par n = some m) ∨ SplitLast E (treeV e x0 P T D u c) z a m

variable {E : HEcon I κ J} {x : I → ℝ} {dc bc tlo thi lbar t g0 u : ℝ}
  {r : VotingRulesOnMenu.VotingRule I}

/-- **The vote on the levy moves hours, in the complete loop on every finite
tree of shocks (PROVED). This is the theorem to cite.** From the conditions of
`SplitBase`, all on primitives, one floor and one top for capital and one floor
for capacity serve every law of shocks and every number of dates. On each tree
there is an equilibrium with all of `SplitVotes`. -/
theorem split_votes_tight [Nonempty I] (b : SplitBase E x dc bc tlo thi r lbar t g0) (hu : 0 ≤ u) :
    ∃ m0 M c, 0 < m0 ∧ m0 ≤ E.P.K0 ∧ E.P.K0 ≤ M ∧ 0 < c ∧
      ∀ (St : Type w') [Fintype St] (e : St → Disturbance) (x0 : InstitutionalState)
        (P : List St → St → ℝ) (T : ℕ) [Fintype (RHist P T)] [DecidableEq (RHist P T)],
        InstitutionalViability x0 → x0.budget ≤ adminCost x0 →
        (∀ s, e s ≠ Disturbance.costSurge) → (∀ h s, 0 ≤ P h s) → (∀ h, ∑ s, P h s = 1) →
        2 * adminCost x0 * u ≤ lbar →
        ∃ z a, SplitVotes e x0 P T E (splitD E x dc bc tlo thi r lbar) u c z a ∧
          ∀ n, (∃ k, (reachTree P T).par k = some n) → m0 ≤ z n 0 ∧ z n 0 ≤ M := by
  obtain ⟨m0, M, c, h1, h2, h3, h4, hall⟩ := split_votes_on_every_tree.{w'} b 1
  refine ⟨m0, M, c, h1, h2, h3, h4, fun St _ e x0 P T _ _ hx0 hb hs hP0 hP1 hl => ?_⟩
  set D := splitD E x dc bc tlo thi r lbar with hD
  set f : LevyRule St := lastFree T (tightRule x0) with hf
  have hw := reach_weights (T := T) hP0 hP1 (E := houses (full D) D.x0 (reachTree P T)
    (fun _ => 1) fun n => nodeProb P n.1) rfl b.hreg.reg.β_pos fun j n => rfl
  have : Nonempty (RHist P T) :=
    ⟨(node_exists (P := P) (T := T) [] trivial (Nat.zero_le T)).choose⟩
  have hok : TreeOK (treeV e x0 P T D u c).tr (treeV e x0 P T D u c).lam (treeV e x0 P T D u c).kap
      (treeV e x0 P T D u c).pr lbar 1 :=
    { lam_nonneg := fun n => mul_nonneg (Nat.cast_nonneg _) hu
      lam_le := fun n => tight_le hu hl _
      open_or := fun n => by
        show switchAt e x0 f _ = 0 ∨ switchAt e x0 f _ = 1
        unfold switchAt; split_ifs <;> simp
      rows := tight_row hx0 hb hs
      pr_pos := hw.p_pos
      pr_sum := hw.p_children }
  obtain ⟨z, a, hv, hrg, hK⟩ := hall _ (treeV e x0 P T D u c) rfl rfl rfl hok
  have hS : ∀ n, SplitAt E (treeV e x0 P T D u c) z a n := fun n =>
    split_at b.toSplitCore rfl rfl hv (hok.lam_nonneg n) (hok.lam_le n) (hK n).1 (hK n).2.1 (hK n).2.2
  have hπ : ∀ (j : I) (n : RHist P T), 0 < E.P.β j ^ (reachTree P T).rank n * nodeProb P n.1 :=
    fun j n => mul_pos (pow_pos (b.hreg.reg.β_pos j) _) (hw.p_pos n)
  refine ⟨z, a, ⟨hv, best_hours b.toSplitCore rfl hπ hv hS, hS, fun n => event_on reach_follows hx0 n,
    fun n => (instAt_iff hx0 _).symm, fun n hn => ?_, fun n => ?_, fun m n hp => ?_, fun m => ?_⟩, hrg⟩
  · exact ⟨fun hi => hn ((viable_iff_open hx0 _).1 hi),
      closed_falls hv (hS n).owned (show switchAt e x0 f _ = 0 from ite_eq_right hn)⟩
  · have h := tight_stock hx0 hb hs (nodeList n.1)
    rw [state_lastFree _ (len_le n)]
    exact ⟨h.2.1, h.2.2.1⟩
  · obtain ⟨s, hs', h5⟩ := levy_split (e := e) (x0 := x0) (f := f) (reach_follows (P := P) (T := T))
      (u * yT (market E) (treeV e x0 P T D u c) plain z m) hp
    have h6 := (hS m).goods
    have h7 : (treeV e x0 P T D u c).lam m = levyAt e x0 f (nodeList m.1) * u := rfl
    rw [h7, mul_assoc] at h6
    exact ⟨s, hs', by linarith⟩
  · by_cases hm : ∃ n, (reachTree P T).par n = some m
    · exact .inl hm
    · have h8 : ∀ j, a j m = 0 := fun j =>
        last_carries_none (one_pos.trans (b.σ_gt_one j)) (b.σ_gt_one j).ne' (hπ j) (hv.best j)
          fun n hn => hm ⟨n, hn⟩
      have h9 : z m 0 = 0 := by rw [hv.clear]; exact sum_eq_zero fun j _ => h8 j
      have h10 : iT (market E) (treeV e x0 P T D u c) plain z m = 0 := ite_eq_right hm
      have hT : (nodeList m.1).length = T := by
        refine le_antisymm (len_le m) (not_lt.1 fun hlt => hm ?_)
        obtain ⟨s, -, h1⟩ : ∃ s ∈ univ, 0 < P (nodeList m.1) s :=
          exists_lt_of_sum_lt (by rw [sum_const_zero, hP1]; exact one_pos)
        obtain ⟨n, hn⟩ := node_exists (P := P) (T := T) (s :: nodeList m.1) ⟨h1, m.2⟩ hlt
        exact ⟨n, par_of_cons hn⟩
      have h11 : (treeV e x0 P T D u c).lam m = 0 := by
        show (levyAt e x0 f (nodeList m.1) : ℝ) * u = 0
        rw [hf, levy_last hT, Nat.cast_zero, zero_mul]
      have h12 := (hS m).goods
      rw [h9, h10, h11] at h12
      exact .inr ⟨h8, h9, h10, h11, by linarith⟩

end Main

/-! ## Witness at yearly numbers -/

section Witness

open CompleteLoopTreeRangeWitness CompleteLoopCapitalRange CompleteLoopRepairEquilibrium
open CompleteLoopComputeRent (demand_foc)

theorem yearS_shares : Ls yearH = 31 / 50 ∧ eD yearH = 33 / 64 ∧ pw yearH = 31 / 69 := by
  have e1 : yearH.P.α = 33 / 100 := rfl
  have e2 : yearH.P.γ = 1 / 20 := rfl
  have e3 : yearH.ψ = 1 := rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold Ls; rw [e1, e2]; norm_num
  · unfold eD theta qx r1; rw [e1, e2, e3]; norm_num
  · unfold pw qx r2; rw [e1, e2, e3]; norm_num

theorem yearS_wears : Wears yearH (1 / 3) (1 / 50) (1 / 50) (23 / 50) (27 / 25) := by
  obtain ⟨hL, hD, hp⟩ := yearS_shares
  have hφ0 : 0 < phi yearH (1 / 50) 0 := by
    unfold phi; rw [hL]; exact Real.rpow_pos_of_pos (by norm_num) _
  have hφ : phi yearH (1 / 50) 0 ≤ 31 / 30 := by
    unfold phi; rw [hL, hp]
    calc ((31 / 50 - 0) / (31 / 50 - 1 / 50) : ℝ) ^ (31 / 69 : ℝ) ≤ ((31 / 50 - 0) / (31 / 50 - 1 / 50)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 31 / 30 := by rw [Real.rpow_one]; norm_num
  have e1 : yearH.P.α = 33 / 100 := rfl
  have e2 : yearH.P.γ = 1 / 20 := rfl
  have e3 : yearH.P.δ = 2 / 25 := rfl
  refine ⟨by norm_num, by norm_num, ?_, fun j => ?_, by rw [e3]; norm_num, ?_, ?_⟩
  · rw [hD]
    have h : (1 - 1 / 3 : ℝ) = ((2 / 3 : ℝ) ^ (64 : ℕ)) ^ (1 / 64 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have h' : (23 / 50 : ℝ) ^ (33 / 64 : ℝ) = ((23 / 50 : ℝ) ^ (33 : ℕ)) ^ (1 / 64 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h, h']
    exact Real.rpow_le_rpow (by positivity) (by norm_num) (by norm_num)
  · have hβ : 47 / 50 ≤ yearH.P.β j := by
      fin_cases j <;> norm_num [yearH, scarceP, ordP]
    have h : (25 / 27 : ℝ) = ((25 / 27 : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have h2 : (25 / 27 : ℝ) ≤ (yearH.P.β j * (1 - yearH.P.δ)) ^ (1 / yearH.σ j) := by
      rw [show yearH.σ j = 2 from rfl, h]
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      rw [e3]; nlinarith
    linarith
  · rw [e1, e2]; linarith
  · rw [hL]; linarith

theorem yearS_start : (1 / 4 : ℝ) ≤ demS yearH 64 (1 / 50) := by
  have H := yearH_reg
  have h64 : (0 : ℝ) < 64 := by norm_num
  have hP := scarceP_regular
  have hτ : (1 / 50 : ℝ) < 1 - yearH.P.α - yearH.P.γ := by
    norm_num [yearH, scarceP, ordP]
  have H' := withTau_reg H (τ := 1 / 50) (by norm_num) hτ
  set E' : HEcon (Fin 2) (Fin 1) (Fin 1) := { yearH with τ := 1 / 50 } with hE'
  have hY : 0 < outR scarceP 64 := outR_pos hP h64
  -- labour is at least nine tenths
  have hN : (9 / 10 : ℝ) ≤ N1 E' 64 := by
    refine (branch_le (r1_lt H') (c1_pos H' h64) (by norm_num)).mp ?_
    have q2 : qx E' = 2 := by show 1 + 1 / (1 : ℝ) = 2; norm_num
    have r : r1 E'.P = 62 / 95 := by
      show (1 - 33 / 100 - 1 / 20) / (1 - 1 / 20) = (62 / 95 : ℝ); norm_num
    have hg : gK E' = 5 / yearχ * (3 / 5) := by
      unfold gK nu
      rw [show Th E' = Th yearH from rfl, yearH_Th, show E'.ψ = 1 from rfl, div_one, Real.rpow_one]
      show _ * (1 - 33 / 100 - 1 / 20 - 1 / 50) = _
      norm_num
    have hy : outR scarceP 64 ≤ D1 scarceP * 64 ^ theta scarceP := by
      have h1 := CompleteLoopHoursScarce.outY_atL H h64 one_pos
      rw [Real.one_rpow, mul_one] at h1
      exact (min_le_left _ _).trans h1.le
    have hr : (9 / 10 : ℝ) ≤ (9 / 10 : ℝ) ^ (62 / 95 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one (9 / 10 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    rw [q2, r, hg]
    show _ ≤ 5 / yearχ * (3 / 5) * D1 scarceP * 64 ^ theta scarceP * _
    have h2 : (48 / 49 : ℝ) ≤ 5 / yearχ * (3 / 5) * D1 scarceP * 64 ^ theta scarceP := by
      have e : (48 / 49 : ℝ) = 5 / yearχ * (3 / 5) * outR scarceP 64 := by
        unfold yearχ; field_simp; norm_num
      rw [e, mul_assoc (5 / yearχ * (3 / 5))]
      exact mul_le_mul_of_nonneg_left hy (mul_nonneg (div_nonneg (by norm_num) yearχ_pos.le) (by norm_num))
    have h3 := mul_le_mul h2 hr (by norm_num) (by linarith)
    refine le_trans ?_ h3
    norm_num
  -- so demand is above one quarter
  show _ ≤ computeAt (atL scarceP (N1 E' 64)) 64
  have hN0 : 0 < N1 E' 64 := by linarith
  have hD := computeAt_pos (atL_regular hP hN0) h64
  have hf := demand_foc (atL_regular hP hN0) h64
  by_contra hle
  push Not at hle
  have hb : bse (atL scarceP (N1 E' 64)) 64
      = 16 * (64 : ℝ) ^ (33 / 100 : ℝ) * N1 E' 64 ^ (62 / 100 : ℝ) := by
    unfold bse FirmOptimalComputeDemand.base
    show 16 * (64 : ℝ) ^ (33 / 100 : ℝ) * N1 E' 64 ^ (1 - 33 / 100 - 1 / 20 : ℝ) = _
    norm_num
  have hu : uc (atL scarceP (N1 E' 64)) = 4 := by
    simp [uc, atL, JointComputeFactorChoice.unitCost, scarceP, ordP, witY]
  have hγ : (atL scarceP (N1 E' 64)).γ = 1 / 20 := rfl
  rw [hb, hu, hγ] at hf
  have h1 : (14 / 5 : ℝ) ≤ (64 : ℝ) ^ (33 / 100 : ℝ) := by
    have h2 : (14 / 5 : ℝ) = ((14 / 5 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h2]
    exact le_trans (Real.rpow_le_rpow (by norm_num) (by norm_num : ((14 / 5 : ℝ) ^ (4 : ℕ)) ≤ 64)
      (by norm_num)) (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
  have h2 : (9 / 10 : ℝ) ≤ N1 E' 64 ^ (62 / 100 : ℝ) := by
    calc (9 / 10 : ℝ) = (9 / 10 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (9 / 10 : ℝ) ^ (62 / 100 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) hN (by norm_num)
  have h3 : computeAt (atL scarceP (N1 E' 64)) 64 ^ (1 - 1 / 20 : ℝ) ≤ 1 / 2 := by
    calc computeAt (atL scarceP (N1 E' 64)) 64 ^ (1 - 1 / 20 : ℝ) ≤ (1 / 4 : ℝ) ^ (1 - 1 / 20 : ℝ) :=
          Real.rpow_le_rpow hD.le hle.le (by norm_num)
      _ ≤ (1 / 4 : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      _ = 1 / 2 := by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
  have h4 := mul_le_mul h1 h2 (by norm_num) (by linarith)
  linarith

theorem yearS_core {dc : ℝ} (h0 : 0 ≤ dc) (h1 : dc < 1) :
    SplitCore yearH ![3 / 4, 1 / 4] dc 100 0 1 VotingRulesOnMenu.majorityRule (1 / 50) where
  hreg := yearH_reg
  β_lt_one := yearE_plain.β_lt_one
  σ_gt_one := fun _ => by norm_num [yearH]
  δ_pos := yearE_plain.δ_pos
  δ_lt_one := by show yearE.P.δ < 1; rw [year_num.1]; norm_num
  lbar_nonneg := by norm_num
  tlo_nonneg := le_rfl
  tlo_le := zero_le_one
  thi_le_one := le_rfl
  cap_ok := by norm_num [yearH, scarceP, ordP]
  wage_ok := by norm_num [yearH, scarceP, ordP]
  x0_nonneg := fun j => by fin_cases j <;> norm_num
  x0_sum := by rw [Fin.sum_univ_two]; norm_num
  able := fun j => Or.inl (by fin_cases j <;> norm_num [yearH])
  dc_nonneg := h0
  dc_lt_one := h1
  bc_pos := by norm_num
  quota := le_rfl
  weights_cont := fun j => continuous_apply j

/-- The yearly economy whose split moves hours. -/
noncomputable abbrev yearS : VData (Fin 2) (Fin 1) (Fin 1) :=
  splitD yearH ![3 / 4, 1 / 4] (1 / 3) 100 0 1 VotingRulesOnMenu.majorityRule (1 / 50)

theorem yearS_base : SplitBase yearH ![3 / 4, 1 / 4] (1 / 3) 100 0 1
    VotingRulesOnMenu.majorityRule (1 / 50) (23 / 50) (27 / 25) :=
  { yearS_core (by norm_num) (by norm_num) with
    start := by
      have hc : capTot yearH.P = 1 / 4 := by simp [capTot, yearH, scarceP]
      rw [hc]; norm_num
      exact yearS_start
    wears := by norm_num; exact yearS_wears }

/-- **Witness at yearly numbers (PROVED).** Capital's share is a third, capital
loses 8% a year and compute a third. The levy is 1% of output, and 2% after a
failed repair. A cut comes with chance `1/4` a year and closes financing. For
every number of dates from two on there is an equilibrium with all of
`SplitVotes`, and a closed node with a next date. At every node with a next
date the levy is positive, both households work, and moving the levy off wages
would raise the hours of both, and output. -/
theorem split_witness :
    ∃ m0 M c : ℝ, 0 < m0 ∧ m0 ≤ 64 ∧ 64 ≤ M ∧ 0 < c ∧ ∀ (T : ℕ) [Fintype (RHist cutP T)]
      [DecidableEq (RHist cutP T)], 2 ≤ T → ∃ (V : VTree (RHist cutP T) (Fin 2) (Fin 1) (Fin 1))
        (z : Plan (RHist cutP T)) (a : Fin 2 → RHist cutP T → ℝ),
      V = treeV shock canonicalInstitutionalState cutP T yearS (1 / 10000) c ∧
      SplitVotes shock canonicalInstitutionalState cutP T yearH yearS (1 / 10000) c z a ∧
      (∃ n k : RHist cutP T, (reachTree cutP T).par k = some n ∧
        ¬ FinancingOpen (stateAt shock canonicalInstitutionalState
          (lastFree T (tightRule canonicalInstitutionalState)) (nodeList n.1))) ∧
      (∀ n, (∃ k, (reachTree cutP T).par k = some n) → m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
      ∀ n, (∃ k, (reachTree cutP T).par k = some n) → 0 < V.lam n ∧
        (∀ j, 0 < hoursS yearH V z j n) ∧
        ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1, s < s' →
          YM yearH (kN V plain z n) (cap V z n) ((1 - s) * V.lam n)
              < YM yearH (kN V plain z n) (cap V z n) ((1 - s') * V.lam n) ∧
            ∀ j, hM yearH (kN V plain z n) (cap V z n) ((1 - s) * V.lam n) j
              < hM yearH (kN V plain z n) (cap V z n) ((1 - s') * V.lam n) j := by
  obtain ⟨m0, M, c, h1, h2, h3, h4, h⟩ := split_votes_tight yearS_base (u := 1 / 10000) (by norm_num)
  refine ⟨m0, M, c, h1, h2, h3, h4, fun T _ _ hT => ?_⟩
  obtain ⟨z, a, e1, e2⟩ := h Bool shock canonicalInstitutionalState cutP T
    canonical_institutional_viability canonical_tight.1 (fun s => by cases s <;> decide)
    cutP_law.1 cutP_law.2 (by rw [canonical_tight.2]; norm_num)
  refine ⟨_, z, a, rfl, e1, ?_, e2, fun n ⟨k, hk⟩ => ?_⟩
  · obtain ⟨n, hn⟩ := node_exists (P := cutP) (T := T) [true] ⟨by norm_num [cutP], trivial⟩
      (show 1 ≤ T by omega)
    obtain ⟨k, hk⟩ := node_exists (P := cutP) (T := T) [true, true]
      ⟨by norm_num [cutP], by norm_num [cutP], trivial⟩ hT
    exact ⟨n, k, par_of_cons (s := true) (by rw [hk, hn]), by rw [hn]; exact first_cut (by omega)⟩
  · have h6 : (100 : ℝ) ≤ levyAt shock canonicalInstitutionalState
        (lastFree T (tightRule canonicalInstitutionalState)) (nodeList n.1) := by
      exact_mod_cast levy_pos hk
    have hl : 0 < (treeV shock canonicalInstitutionalState cutP T yearS (1 / 10000) c).lam n :=
      mul_pos (by linarith) (by norm_num)
    refine ⟨hl, fun j => ?_, fun s hs s' hs' hss =>
      ⟨((e1.node n).moves hl s hs s' hs' hss).1, fun j => ((e1.node n).moves hl s hs s' hs' hss).2 j
        (by fin_cases j <;> norm_num [yearH])⟩⟩
    have hw := (e1.node n).clears.2.2.2.1.1
    have he : 0 < yearH.e j := by fin_cases j <;> norm_num [yearH]
    show 0 < (_ * yearH.e j / yearχ) ^ (1 : ℝ)
    rw [Real.rpow_one]
    exact div_pos (mul_pos hw he) yearχ_pos

end Witness

/-! ## What fails when compute does not wear out -/

section Negative

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J]

omit [DecidableEq I] [DecidableEq J] in
/-- No capital, no demand for compute. -/
theorem demS_zero {E : HEcon I κ J} (H : HReg E) (τ : ℝ) : demS E 0 τ = 0 := by
  have h1 : 1 / (1 - E.P.γ) ≠ 0 := (one_div_pos.mpr (by linarith [H.reg.γ_lt_one])).ne'
  show ((E.P.γ * (E.P.A * (0 : ℝ) ^ E.P.α * _) / _) : ℝ) ^ (1 / (1 - E.P.γ)) = 0
  rw [Real.zero_rpow H.reg.α_pos.ne', mul_zero, zero_mul, mul_zero, zero_div, Real.zero_rpow h1]

/-- **When scarcity is lost (PROVED).** Take any vote equilibrium and a closed
node. If the compute that is left there is more than next date's demand can be,
compute is not scarce at any next node. -/
theorem scarcity_lost {Nd : Type*} [Fintype Nd] {E : HEcon I κ J} {V : VTree Nd I κ J}
    {x0 : I → ℝ} {dc bc tlo thi lbar : ℝ} {r : VotingRulesOnMenu.VotingRule I} {z : Plan Nd}
    {a : I → Nd → ℝ} (b : SplitCore E x0 dc bc tlo thi r lbar)
    (hV : V.toVData = splitD E x0 dc bc tlo thi r lbar)
    (hv : VoteEqT (market E) (omE E) V plain z a) {n k : Nd} (hk : V.tr.par k = some n)
    (h0 : V.kap n = 0) (hl0 : 0 ≤ V.lam n) (hl : V.lam n ≤ lbar) (hK : 0 < kN V plain z n)
    (hC : 0 < cap V z n)
    (hown : ∑ j, ain (frame V fun j => crraUtility (V.σ j)) j (a j) n = kN V plain z n)
    (hlost : demS E ((1 - E.P.δ) * kN V plain z n) ((1 - tlo) * lbar) < (1 - dc) * cap V z n) :
    demS E (kN V plain z k) ((1 - tlo) * lbar) < cap V z k := by
  obtain ⟨D', tr, lam, kap, pr, cl, lq, lab, lo, hi, rl, keep⟩ := V
  obtain rfl : D' = _ := hV
  set V : VTree Nd I κ J := ⟨splitD E x0 dc bc tlo thi r lbar, tr, lam, kap, pr, cl,
    lq, lab, lo, hi, rl, keep⟩ with hVd
  have hin : Inner V n := ⟨k, hk⟩
  have hz : z n 2 ∈ Set.Icc tlo thi := V.wide (hv.split_mem n)
  have hrn : 0 ≤ rT (market E) V plain z n := by
    have h3 : 0 ≤ tauN V z n := mul_nonneg (by linarith [hz.2, b.thi_le_one]) hl0
    have h4 : tauN V z n < Ls E := lt_of_le_of_lt (mul_le_mul (by linarith [hz.1]) hl hl0
      (by linarith [b.tlo_le, b.thi_le_one])) b.wage_ok
    exact (market_clears b.hreg hK hC h3 h4).2.2.2.2.1.2.1
  have hi : 0 ≤ iT (market E) V plain z n := by
    have h1 : 0 ≤ baseN V z n := mul_nonneg b.bc_pos.le (le_max_left _ _)
    have h2 : 0 ≤ topT (market E) V plain z n :=
      le_min hrn (mul_nonneg b.bc_pos.le (le_max_left _ _))
    have h3 := hv.share_mem n
    show 0 ≤ spT (market E) V plain z n (z n 3)
    unfold spT
    rw [ite_eq_left hin]
    nlinarith [mul_nonneg h3.1 h2, mul_nonneg (sub_nonneg.mpr h3.2) h1]
  have e1 : cap V z k = (1 - dc) * cap V z n + iT (market E) V plain z n / bc := by
    have e2 : cap V z k = z n 1 := by unfold cap; rw [hk]
    rw [e2, hv.build n]; exact ite_eq_left hin
  have e3 : kN V plain z k = z n 0 := by unfold kN; rw [hk]; rfl
  have h5 : z n 0 ≤ (1 - E.P.δ) * kN V plain z n := (closed_falls hv hown h0).2
  have h6 : 0 ≤ z n 0 := by
    rw [hv.clear n]; exact sum_nonneg fun j _ => ((hv.best j).1 n).1
  have hτ1 : (1 - tlo) * lbar < 1 - E.P.α - E.P.γ := b.wage_ok
  have h7 : demS E (z n 0) ((1 - tlo) * lbar) ≤ demS E ((1 - E.P.δ) * kN V plain z n) ((1 - tlo) * lbar) := by
    rcases h6.eq_or_lt with h | h
    · rw [← h, demS_zero b.hreg]
      exact (CompleteLoopProduction.computeAt_pos (atL_regular b.hreg.reg
        (N1_pos (CompleteLoopHoursScarce.withTau_reg b.hreg b.tau0 hτ1) (mul_pos (by linarith [b.δ_lt_one]) hK)))
        (mul_pos (by linarith [b.δ_lt_one]) hK)).le
    · exact demS_mono b.hreg h h5 b.tau0 le_rfl hτ1
  have h8 := div_nonneg hi b.bc_pos.le
  rw [e1, e3]
  linarith

open CompleteLoopTreeRangeWitness CompleteLoopCapitalRange CompleteLoopRepairEquilibrium

/-- The yearly economy with just the compute that is demanded at the start. -/
noncomputable def yearF : HEcon (Fin 2) (Fin 1) (Fin 1) :=
  { yearH with P := { scarceP with cap := fun _ => demS yearH 64 (1 / 50) } }

theorem yearF_reg : HReg yearF :=
  have h : 0 < demS yearH 64 (1 / 50) := by linarith [yearS_start]
  { yearH_reg with
    reg := { scarceP_regular with
      cap_nonneg := fun _ => h.le
      cap_pos := by
        show 0 < ∑ _j : Fin 1, demS yearH 64 (1 / 50)
        simpa using h } }

theorem yearF_core {dc : ℝ} (h0 : 0 ≤ dc) (h1 : dc < 1) :
    SplitCore yearF ![3 / 4, 1 / 4] dc 100 0 1 VotingRulesOnMenu.majorityRule (1 / 50) :=
  { yearS_core h0 h1 with hreg := yearF_reg }

theorem yearF_start : capTot yearF.P = demS yearF yearF.P.K0 ((1 - 0) * (1 / 50)) := by
  have h : capTot yearF.P = demS yearH 64 (1 / 50) := by simp [capTot, yearF]
  rw [h, show ((1 : ℝ) - 0) * (1 / 50) = 1 / 50 by norm_num]
  rfl

theorem yearF_wears : Wears yearF (1 / 3) (1 / 50) (1 / 50) (23 / 50) (27 / 25) :=
  have W := yearS_wears
  ⟨W.t_pos, W.g0_pos, W.wear, W.grow, W.capital, W.claims, W.work⟩

/-- **NEGATIVE: drop only the condition that compute wears out.** The yearly
economy starts with just the compute it demands. With compute that loses a
third a year every condition of `SplitBase` holds. With compute that lasts for
ever all but `wears` hold. Take two dates and a repair that has failed at the
first. Capital falls and compute does not, so in every vote equilibrium compute
is more than is demanded at the second date. The conclusion of
`split_votes_on_every_tree` fails. -/
theorem no_wear_NEGATIVE :
    SplitBase yearF ![3 / 4, 1 / 4] (1 / 3) 100 0 1 VotingRulesOnMenu.majorityRule (1 / 50)
      (23 / 50) (27 / 25) ∧
    SplitCore yearF ![3 / 4, 1 / 4] 0 100 0 1 VotingRulesOnMenu.majorityRule (1 / 50) ∧
    capTot yearF.P ≤ demS yearF yearF.P.K0 ((1 - 0) * (1 / 50)) ∧
    ∀ cl : Fin 2 → ℝ, ∃ V : VTree (Fin 2) (Fin 2) (Fin 1) (Fin 1),
      V.toVData = splitD yearF ![3 / 4, 1 / 4] 0 100 0 1 VotingRulesOnMenu.majorityRule (1 / 50) ∧
      V.cl = cl ∧ TreeOK V.tr V.lam V.kap V.pr (1 / 50) 2 ∧
      ∀ z a, VoteEqT (market yearF) (omE yearF) V plain z a →
        demS yearF (kN V plain z 1) ((1 - 0) * (1 / 50)) < cap V z 1 := by
  have hb := yearF_core (dc := 0) le_rfl one_pos
  refine ⟨{ yearF_core (by norm_num) (by norm_num) with
      start := yearF_start.le
      wears := by norm_num; exact yearF_wears }, hb, yearF_start.le, fun cl =>
    ⟨{ splitD yearF ![3 / 4, 1 / 4] 0 100 0 1 VotingRulesOnMenu.majorityRule (1 / 50) with
        tr := two, lam := fun _ => 1 / 50, kap := fun _ => 0, pr := fun _ => 1, cl := cl }, rfl, rfl, ?_, fun z a hv => ?_⟩⟩
  · refine ⟨fun _ => by norm_num, fun _ => le_rfl, fun _ => Or.inl rfl, fun n => ?_,
      fun _ => one_pos, fun n hn => ?_⟩
    · refine (row_le_rank two _ n).trans ?_
      fin_cases n <;> decide
    · obtain ⟨c, hc⟩ := hn
      have hn0 : n = 0 := by
        fin_cases c <;> simp [two] at hc
        exact hc.symm
      subst hn0
      show ∑ c ∈ univ.filter (fun c => two.par c = some 0), (1 : ℝ) = 1
      have : univ.filter (fun c : Fin 2 => two.par c = some 0) = {1} := by decide
      rw [this, sum_singleton]
  · have hK0 : (0 : ℝ) < yearF.P.K0 := yearF_reg.reg.K0_pos
    refine scarcity_lost hb rfl hv (n := 0) (k := 1) (show two.par 1 = some 0 by decide) rfl (by norm_num) le_rfl
      hK0 (capTot_pos yearF_reg.reg) ?_ ?_
    · show ∑ j, ![3 / 4, 1 / 4] j * yearF.P.K0 = yearF.P.K0
      rw [Fin.sum_univ_two]; norm_num; ring
    · show demS yearF ((1 - yearF.P.δ) * yearF.P.K0) ((1 - 0) * (1 / 50)) < (1 - 0) * capTot yearF.P
      have hδ : yearF.P.δ = 2 / 25 := rfl
      have hτ : (1 - 0) * (1 / 50 : ℝ) < 1 - yearF.P.α - yearF.P.γ := hb.wage_ok
      have hD : 0 < demS yearF yearF.P.K0 ((1 - 0) * (1 / 50)) := by
        rw [← yearF_start]; exact capTot_pos yearF_reg.reg
      have h8 : (1 - 0) * capTot yearF.P = demS yearF yearF.P.K0 ((1 - 0) * (1 / 50)) := by
        rw [← yearF_start]; ring
      rw [CompleteLoopHoursScarce.demS_scale yearF_reg hK0 (by rw [hδ]; norm_num) (by norm_num) hτ, h8]
      refine mul_lt_of_lt_one_left hD (Real.rpow_lt_one (x := 1 - yearF.P.δ) (by rw [hδ]; norm_num)
        (by rw [hδ]; norm_num) ?_)
      have h9 : eD yearF = 33 / 64 := yearS_shares.2.1
      have h10 : theta yearF.P * qx yearF / (qx yearF - r1 yearF.P) = 33 / 64 := h9
      rw [h10]; norm_num

end Negative

end CompleteLoopHoursVoteTight

#print axioms CompleteLoopHoursVoteTight.work_split
#print axioms CompleteLoopHoursVoteTight.rent_scarce
#print axioms CompleteLoopHoursVoteTight.split_at
#print axioms CompleteLoopHoursVoteTight.best_hours
#print axioms CompleteLoopHoursVoteTight.closed_falls
#print axioms CompleteLoopHoursVoteTight.split_votes_tight
#print axioms CompleteLoopHoursVoteTight.yearS_shares
#print axioms CompleteLoopHoursVoteTight.yearS_wears
#print axioms CompleteLoopHoursVoteTight.yearS_start
#print axioms CompleteLoopHoursVoteTight.yearS_core
#print axioms CompleteLoopHoursVoteTight.yearS_base
#print axioms CompleteLoopHoursVoteTight.split_witness
#print axioms CompleteLoopHoursVoteTight.demS_zero
#print axioms CompleteLoopHoursVoteTight.scarcity_lost
#print axioms CompleteLoopHoursVoteTight.yearF_reg
#print axioms CompleteLoopHoursVoteTight.yearF_core
#print axioms CompleteLoopHoursVoteTight.yearF_start
#print axioms CompleteLoopHoursVoteTight.yearF_wears
#print axioms CompleteLoopHoursVoteTight.no_wear_NEGATIVE
