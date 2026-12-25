/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopHoursLasts
import CompleteLoopVoteTreeOwners

/-!
# Votes on a levy that changes how much people work, on every finite tree

In `CompleteLoopVoteTree` the split of the levy between capital and wages moves
who pays and leaves hours alone. Here labour's part is a levy on wages. When a
vote moves it, hours, output and compute rent move too, and a voter reads them
at each split it compares, on the labour market that would clear there.

**The theorem to cite in this file is `split_votes_on_every_tree`.** The complete
loop built on it, with its witness, its accounts and its NEGATIVE, is
`CompleteLoopHoursVoteTight`.

## Results

- `VoteEqT`: a vote equilibrium when the split moves output. Plans are best
  against the risk, claims add up, capacity is what is built, and neither
  another split nor another investment is carried by a decisive coalition.
- `heldT_exists`, `rangeT`, `sim_slopes`, `sim_votes` (**PROVED**): existence and the range of
  capital on every finite tree, at the technology `sim`. It is the economy's own
  while compute is scarce, and an extension of it otherwise.
- `scarce_all` (**PROVED**): under `SplitBase` compute is scarce at every node of
  such an equilibrium.
- `split_votes_on_every_tree` (**PROVED**): so the equilibrium is one of the
  economy itself, at `market`. One floor and one top for capital and one floor
  for capacity serve every finite tree with at most `k` closures in a row. No
  range and no scarcity is assumed.

## Conditions, all on primitives

`SplitCore`: technology, patience below one, curvature above one, depreciation
between zero and one, a levy small enough for capital and wages to bear, a quota
of at least one half, and every household able to work or an owner of some claims
at the start. `SplitBase` adds two:
compute is scarce at the start even with the whole levy on wages, and it wears
out fast enough (`CompleteLoopHoursLasts.Wears`).

## Limits

- The tree is finite. `CompleteLoopHoursVoteCut` has no last date, and needs no
  condition on wear when compute that is not wanted may stand idle.
- A household that can't work has to own some claims at the start.
- Nobody may build more compute than next date's demand under the heaviest levy
  on wages. This is a rule of the economy (`topT`), not a result.
- A voter on the split takes the investment at that node as given. A voter on
  investment looks at that node and the next ones. Both take what others carry
  as given.
- The levy's size is given. The vote is on who pays.
- Households do not work less when they are richer.
- Uniqueness is not claimed.

## Label

**PROVED**, with these limits.
-/

namespace CompleteLoopHoursVoteTree

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopTree
  CompleteLoopVoteTreeHouse CompleteLoopVoteMarket CompleteLoopVoteEconomy CompleteLoopVoteTree
  CompleteLoopVoteBallot CompleteLoopRationed CrraGeneralSigma
open CompleteLoopTreeRange (flat flat_cont flat_mono flat_sconc flat_eq flat_le exists_low
  exists_pos_le Btop_nonneg)
open CompleteLoopVoteTreeRange (Base full full_prim least_output demand_top read_eq TreeOK)
open CompleteLoopNodeRange (FamOn FamNums readK row family_range euler_numbers)
open CompleteLoopCapitalRange (Prim)
open CompleteLoopTreeRange (child_growth)
open CompleteLoopHours CompleteLoopHoursMarket
open CompleteLoopHoursLasts (Ls low phi eD Wears claims_hold)
open CompleteLoopHoursScarce (pw demS)

universe w

variable {Nd I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-! ## The economy when the split moves output -/

/-- **Production of one date when wages bear a levy.** `Y τ C K` is output and
`rn τ C K` compute rent, at the levy `τ` on wages, capacity `C` and capital `K`. -/
structure Tech where
  Y : ℝ → ℝ → ℝ → ℝ
  rn : ℝ → ℝ → ℝ → ℝ

section Defs

variable (T : Tech) (om : ℝ) (V : VTree Nd I κ J) (ρ : Nd → ℝ → ℝ) (z : Plan Nd)

/-- The levy on wages at a node, as a share of output. -/
def tauN (n : Nd) : ℝ := (1 - z n 2) * V.lam n
/-- Output at a node. -/
noncomputable def yT (n : Nd) : ℝ := T.Y (tauN V z n) (cap V z n) (kN V ρ z n)
/-- Compute rent at a node. -/
noncomputable def rT (n : Nd) : ℝ := T.rn (tauN V z n) (cap V z n) (kN V ρ z n)
/-- The most useful investment: at most the rent, and never beyond the demand
`D` of the next nodes under the heaviest levy on wages. -/
noncomputable def topT (n : Nd) : ℝ :=
  min (rT T V ρ z n) (V.bc * max 0 (V.prod.D (ρ n (z n 0)) - (1 - V.dc) * cap V z n))
open Classical in
/-- Investment at a node when the voted share is `θ`. -/
noncomputable def spT (n : Nd) (θ : ℝ) : ℝ :=
  if Inner V n then baseN V z n + θ * (topT T V ρ z n - baseN V z n) else 0
/-- Investment at a node. -/
noncomputable def iT (n : Nd) : ℝ := spT T V ρ z n (z n 3)
/-- Capital income: capital's share less its part of the levy, the rent that
is paid out, and undepreciated capital. -/
noncomputable def capT (n : Nd) : ℝ :=
  (V.prod.α - z n 2 * V.lam n) * yT T V ρ z n + (rT T V ρ z n - iT T V ρ z n)
    + (1 - V.P.δ) * kN V ρ z n
/-- Net wages less the cost of work. Labour's share is `V.prod.ω`, and work
costs all but the part `om` of net wages. -/
noncomputable def wgT (n : Nd) : ℝ := om * ((V.prod.ω - tauN V z n) * yT T V ρ z n)
/-- **The returns and incomes** the households face. -/
noncomputable def numsT : (Nd → ℝ) × (I → Nd → ℝ) :=
  (fun n => capT T V ρ z n / kN V ρ z n, fun j n => V.lab j n * wgT T om V ρ z n)
open Classical in
/-- Capacity that a node carries out. -/
noncomputable def capOutT (n : Nd) : ℝ :=
  if Inner V n then (1 - V.dc) * cap V z n + iT T V ρ z n / V.bc else V.cl n
/-- Capacity carried out of `n` when the investment share there is `θ`. -/
noncomputable def capThT (n : Nd) (θ : ℝ) : ℝ := (1 - V.dc) * cap V z n + spT T V ρ z n θ / V.bc

variable (a : I → Nd → ℝ)

/-- **Household `j`'s income at node `k`**, from claims brought in and from
work net of its cost, if the split there were `s` and capacity `C`. Output
and hours follow the split. -/
noncomputable def incT (j : I) (k : Nd) (s C : ℝ) : ℝ :=
  xN V ρ z a k j * ((V.prod.α - s * V.lam k) * T.Y ((1 - s) * V.lam k) C (kN V ρ z k)
      + T.rn ((1 - s) * V.lam k) C (kN V ρ z k))
    + V.lab j k * (om * ((V.prod.ω - (1 - s) * V.lam k) * T.Y ((1 - s) * V.lam k) C (kN V ρ z k)))

open Classical in
/-- Incomes when the split at node `n` becomes `s`. Investment there is taken
as it is. -/
noncomputable def ySplitT (n : Nd) (s : ℝ) (j : I) (k : Nd) : ℝ :=
  (numsT T om V ρ z).2 j k
    + if k = n then incT T om V ρ z a j n s (cap V z n) - incT T om V ρ z a j n (z n 2) (cap V z n)
      else 0

open Classical in
/-- Incomes when the investment share at node `n` becomes `θ`: the owners of
claims pay for it there, and incomes at the next nodes move with capacity. -/
noncomputable def yInvT (n : Nd) (θ : ℝ) (j : I) (k : Nd) : ℝ :=
  (numsT T om V ρ z).2 j k
    + ((if k = n then xN V ρ z a n j * (iT T V ρ z n - spT T V ρ z n θ) else 0)
      + if V.tr.par k = some n then
          incT T om V ρ z a j k (z k 2) (capThT T V ρ z n θ)
            - incT T om V ρ z a j k (z k 2) (capThT T V ρ z n (z n 3)) else 0)

variable [Fintype Nd]

/-- **A coalition carries a change** when it is decisive under the rule and
every member gains. -/
def MovesT (n : Nd) (y' : I → Nd → ℝ) : Prop :=
  ∃ G : Finset I, VotingPower.Decisive ((V.rl n).weights (xN V ρ z a n)) (V.rl n).quota G ∧
    ∀ i ∈ G, Gains V a i n (numsT T om V ρ z).1 (numsT T om V ρ z).2 y'

/-- **A vote equilibrium on the tree when the split moves hours.** -/
structure VoteEqT : Prop where
  /-- each plan is best against the risk, among plans that never borrow -/
  best : ∀ j, BestN (frame V fun j => crraUtility (V.σ j)) (V.σ j) (numsT T om V ρ z).1
    (numsT T om V ρ z).2 j (a j)
  /-- capital carried out is the claims carried out -/
  clear : ∀ n, z n 0 = ∑ j, a j n
  /-- capacity is what the floor rule and the voted investment build -/
  build : ∀ n, z n 1 = capOutT T V ρ z n
  split_mem : ∀ n, z n 2 ∈ Set.Icc (V.lo n) (V.hi n)
  share_mem : ∀ n, z n 3 ∈ Set.Icc (0 : ℝ) 1
  /-- no split beats the one in force -/
  split_unbeaten : ∀ n, ∀ s ∈ Set.Icc (V.lo n) (V.hi n), ¬ MovesT T om V ρ z a n (ySplitT T om V ρ z a n s)
  /-- no investment share beats the one in force -/
  invest_unbeaten : ∀ n, ∀ θ ∈ Set.Icc (0 : ℝ) 1, ¬ MovesT T om V ρ z a n (yInvT T om V ρ z a n θ)

end Defs

/-! ## Output as a multiple of output under the heaviest levy -/

/-- Output at the levy `τ` over output at the levy `τb`. -/
noncomputable def ph (p L τb τ : ℝ) : ℝ := ((L - τ) / (L - τb)) ^ p

/-- **The technology of the proof**: production `m` under the heaviest levy
`τb`, times `ph`. It is the economy's own while compute is scarce. -/
noncomputable def sim (m : Mkt) (p τb : ℝ) : Tech where
  Y := fun τ C K => ph p m.ω τb τ * m.Y C K
  rn := fun τ C K => m.γ * (ph p m.ω τb τ * m.Y C K) - m.uc * min (m.D K) C

/-- The heaviest levy on wages. -/
def tb (V : VTree Nd I κ J) (lbar : ℝ) : ℝ := (1 - V.tlo) * lbar

/-- **What the split needs**: the shares of capital, compute and labour add up
to one, the power `p` is positive, and work costs less than it earns. -/
structure Moves (V : VTree Nd I κ J) (p om : ℝ) : Prop where
  shares : V.prod.α + V.prod.γ + V.prod.ω = 1
  p_pos : 0 < p
  om_pos : 0 < om
  om_le : om ≤ 1

section Facts

variable [Fintype Nd] {V : VTree Nd I κ J} {lbar M ch MM p om : ℝ} {ψ : Nd → ℝ}
  (h : VHypT V lbar M ch ψ) (g : Moves V p om)

/-- The proof's technology at this economy. -/
noncomputable abbrev simV (V : VTree Nd I κ J) (p lbar : ℝ) : Tech := sim V.prod p (tb V lbar)

include h g

omit [Fintype Nd] in
theorem ph_facts {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ tb V lbar) :
    1 ≤ ph p V.prod.ω (tb V lbar) τ ∧
      ph p V.prod.ω (tb V lbar) τ ≤ ph p V.prod.ω (tb V lbar) 0 := by
  have hg : 0 < V.prod.ω - tb V lbar := sub_pos.mpr h.wage_ok
  have h2 : 1 ≤ (V.prod.ω - τ) / (V.prod.ω - tb V lbar) := by rw [le_div_iff₀ hg]; linarith
  exact ⟨Real.one_le_rpow h2 g.p_pos.le, Real.rpow_le_rpow (by linarith)
    (div_le_div_of_nonneg_right (by linarith) hg.le) g.p_pos.le⟩

variable {z : Plan Nd} (hz : z ∈ ZBox V MM ch)
include hz

omit [Fintype Nd] g in
theorem tau_mem (n : Nd) : 0 ≤ tauN V z n ∧ tauN V z n ≤ tb V lbar := by
  have hs := V.wide (hz n).2.2.1
  have hl := h.lam_nonneg n
  exact ⟨mul_nonneg (sub_nonneg.mpr (hs.2.trans h.thi_le_one)) hl,
    mul_le_mul (by linarith [hs.1]) (h.lam_le n) hl (by linarith [h.tlo_le, h.thi_le_one])⟩

omit [Fintype Nd] in
theorem phN (n : Nd) : 1 ≤ ph p V.prod.ω (tb V lbar) (tauN V z n) ∧
    ph p V.prod.ω (tb V lbar) (tauN V z n) ≤ ph p V.prod.ω (tb V lbar) 0 :=
  ph_facts h g (tau_mem h hz n).1 (tau_mem h hz n).2

omit [Fintype Nd] in
theorem yT_low (n : Nd) : yN V (hold ψ M) z n ≤ yT (simV V p lbar) V (hold ψ M) z n ∧
    0 < yT (simV V p lbar) V (hold ψ M) z n ∧
    yT (simV V p lbar) V (hold ψ M) z n
      ≤ ph p V.prod.ω (tb V lbar) 0 * V.prod.top (kN V (hold ψ M) z n) := by
  have h1 := yN_pos h hz n
  obtain ⟨h2, h3⟩ := phN h g hz n
  have h4 : yN V (hold ψ M) z n ≤ yT (simV V p lbar) V (hold ψ M) z n := le_mul_of_one_le_left h1.le h2
  refine ⟨h4, h1.trans_le h4, mul_le_mul h3 (h.mreg.Y_le_top (cap_pos h hz n) (kN_pos h z n)) h1.le
    (by linarith)⟩

omit [Fintype Nd] in
theorem rT_bounds (n : Nd) : rnN V (hold ψ M) z n ≤ rT (simV V p lbar) V (hold ψ M) z n ∧
    0 ≤ rT (simV V p lbar) V (hold ψ M) z n ∧
    rT (simV V p lbar) V (hold ψ M) z n ≤ V.prod.γ * yT (simV V p lbar) V (hold ψ M) z n := by
  have hC := cap_pos h hz n
  have hK := kN_pos h z n
  have h1 := mul_le_mul_of_nonneg_left (yT_low h g hz n).1 h.mreg.γ_pos.le
  have h2 : rnN V (hold ψ M) z n = _ := h.mreg.rn_eq hC hK
  have h3 : rT (simV V p lbar) V (hold ψ M) z n = V.prod.γ * yT (simV V p lbar) V (hold ψ M) z n
    - V.prod.uc * min (V.prod.D (kN V (hold ψ M) z n)) (cap V z n) := rfl
  have h4 := mul_pos h.mreg.uc_pos (lt_min (h.mreg.D_pos hK) hC)
  have h5 := (rnN_bounds h hz n).1
  have h6 : V.prod.γ * V.prod.Y (cap V z n) (kN V (hold ψ M) z n)
    ≤ V.prod.γ * yT (simV V p lbar) V (hold ψ M) z n := h1
  refine ⟨?_, ?_, ?_⟩ <;> linarith

omit [Fintype Nd] in
theorem base_le_topT (n : Nd) : baseN V z n ≤ topT (simV V p lbar) V (hold ψ M) z n := by
  refine le_min ((base_le_rent h hz n).trans (rT_bounds h g hz n).1)
    (mul_le_mul_of_nonneg_left ?_ h.bc_pos.le)
  exact max_le_max le_rfl (sub_le_sub_right
    ((h.cl_demand n).trans (h.mreg.D_mono (h.ψ_pos n) (hold_mem h n _).1)) _)

omit [Fintype Nd] in
theorem spT_bounds (n : Nd) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ spT (simV V p lbar) V (hold ψ M) z n θ ∧
      spT (simV V p lbar) V (hold ψ M) z n θ ≤ rT (simV V p lbar) V (hold ψ M) z n ∧
      (Inner V n → baseN V z n ≤ spT (simV V p lbar) V (hold ψ M) z n θ ∧
        spT (simV V p lbar) V (hold ψ M) z n θ ≤ topT (simV V p lbar) V (hold ψ M) z n) := by
  have h1 := base_le_topT h g hz n
  have h2 := baseN_nonneg h z n
  have h3 : topT (simV V p lbar) V (hold ψ M) z n ≤ rT (simV V p lbar) V (hold ψ M) z n :=
    min_le_left _ _
  have h4 := mul_nonneg hθ.1 (sub_nonneg.mpr h1)
  have h5 := mul_le_mul_of_nonneg_right hθ.2 (sub_nonneg.mpr h1)
  by_cases hi : Inner V n
  · have e : spT (simV V p lbar) V (hold ψ M) z n θ
        = baseN V z n + θ * (topT (simV V p lbar) V (hold ψ M) z n - baseN V z n) := by
      unfold spT; exact ite_eq_left hi
    rw [e]
    exact ⟨by linarith, by linarith, fun _ => ⟨by linarith, by linarith⟩⟩
  · have e : spT (simV V p lbar) V (hold ψ M) z n θ = 0 := by unfold spT; exact ite_eq_right hi
    rw [e]
    exact ⟨le_rfl, (rT_bounds h g hz n).2.1, fun hh => absurd hh hi⟩

omit [Fintype Nd] in
/-- Investment takes capacity to next date's demand at most. -/
theorem capThT_le {n : Nd} (hi : Inner V n) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    capThT (simV V p lbar) V (hold ψ M) z n θ
      ≤ max (V.prod.D (hold ψ M n (z n 0))) ((1 - V.dc) * cap V z n) := by
  have hb := h.bc_pos
  have h1 := ((spT_bounds h g hz n hθ).2.2 hi).2
  have h2 : topT (simV V p lbar) V (hold ψ M) z n
    ≤ V.bc * max 0 (V.prod.D (hold ψ M n (z n 0)) - (1 - V.dc) * cap V z n) := min_le_right _ _
  have h3 : spT (simV V p lbar) V (hold ψ M) z n θ / V.bc
      ≤ max 0 (V.prod.D (hold ψ M n (z n 0)) - (1 - V.dc) * cap V z n) := by
    rw [div_le_iff₀ hb]; linarith
  unfold capThT
  rcases le_total (V.prod.D (hold ψ M n (z n 0))) ((1 - V.dc) * cap V z n) with h4 | h4
  · rw [max_eq_left (by linarith : V.prod.D (hold ψ M n (z n 0)) - (1 - V.dc) * cap V z n ≤ 0)] at h3
    rw [max_eq_right h4]; linarith
  · rw [max_eq_right (by linarith : 0 ≤ V.prod.D (hold ψ M n (z n 0)) - (1 - V.dc) * cap V z n)] at h3
    rw [max_eq_left h4]; linarith

omit [Fintype Nd] in
theorem capThT_pos {n : Nd} {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    0 < capThT (simV V p lbar) V (hold ψ M) z n θ :=
  add_pos_of_pos_of_nonneg (mul_pos (by linarith [h.dc_lt_one]) (cap_pos h hz n))
    (div_nonneg (spT_bounds h g hz n hθ).1 h.bc_pos.le)

omit [Fintype Nd] in
/-- Capacity carried out stays in its range. -/
theorem capOutT_mem (n : Nd) : V.cl n ≤ capOutT (simV V p lbar) V (hold ψ M) z n ∧
    capOutT (simV V p lbar) V (hold ψ M) z n ≤ ch := by
  have hb := h.bc_pos
  by_cases hi : Inner V n
  · have e : capOutT (simV V p lbar) V (hold ψ M) z n
        = capThT (simV V p lbar) V (hold ψ M) z n (z n 3) := by
      unfold capOutT; exact ite_eq_left hi
    rw [e]
    constructor
    · have h3 := ((spT_bounds h g hz n (hz n).2.2.2).2.2 hi).1
      have h5 : V.cl n - (1 - V.dc) * cap V z n
          ≤ spT (simV V p lbar) V (hold ψ M) z n (z n 3) / V.bc := by
        rw [le_div_iff₀ hb]
        refine le_trans ?_ h3
        unfold baseN
        have := mul_le_mul_of_nonneg_left (le_max_right 0 (V.cl n - (1 - V.dc) * cap V z n)) hb.le
        linarith
      unfold capThT; linarith
    · refine (capThT_le h g hz hi (hz n).2.2.2).trans (max_le
        ((h.mreg.D_mono (hold_pos h n _) (hold_mem h n _).2).trans h.demand_ch) ?_)
      have := mul_nonneg h.dc_nonneg (cap_pos h hz n).le
      linarith [(cap_mem h hz n).2]
  · have e : capOutT (simV V p lbar) V (hold ψ M) z n = V.cl n := by
      unfold capOutT; exact ite_eq_right hi
    rw [e]; exact ⟨le_rfl, h.cl_le n⟩

omit [Fintype Nd] in
/-- Less capacity than the next nodes want, if there is anything useful to
build. -/
theorem capThT_dem {n : Nd} (hi : Inner V n)
    (hJ : 0 < topT (simV V p lbar) V (hold ψ M) z n - baseN V z n) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    capThT (simV V p lbar) V (hold ψ M) z n θ ≤ V.prod.D (hold ψ M n (z n 0)) := by
  refine (capThT_le h g hz hi hθ).trans (max_le le_rfl ?_)
  by_contra hn
  push Not at hn
  have h3 : topT (simV V p lbar) V (hold ψ M) z n
    ≤ V.bc * max 0 (V.prod.D (hold ψ M n (z n 0)) - (1 - V.dc) * cap V z n) := min_le_right _ _
  rw [max_eq_left (by linarith), mul_zero] at h3
  linarith [baseN_nonneg h z n]

omit [Fintype Nd] in
/-- What capital and labour keep at a node. -/
theorem incomes_low (n : Nd) :
    (V.prod.α - V.thi * lbar) * yT (simV V p lbar) V (hold ψ M) z n
        + (1 - V.P.δ) * kN V (hold ψ M) z n ≤ capT (simV V p lbar) V (hold ψ M) z n ∧
      om * ((V.prod.ω - tb V lbar) * yT (simV V p lbar) V (hold ψ M) z n)
        ≤ wgT (simV V p lbar) om V (hold ψ M) z n ∧
      capT (simV V p lbar) V (hold ψ M) z n + wgT (simV V p lbar) om V (hold ψ M) z n
        ≤ yT (simV V p lbar) V (hold ψ M) z n + (1 - V.P.δ) * kN V (hold ψ M) z n ∧
      capT (simV V p lbar) V (hold ψ M) z n
        ≤ (V.prod.α + V.prod.γ) * yT (simV V p lbar) V (hold ψ M) z n
          + (1 - V.P.δ) * kN V (hold ψ M) z n ∧
      wgT (simV V p lbar) om V (hold ψ M) z n
        ≤ om * (V.prod.ω * yT (simV V p lbar) V (hold ψ M) z n) := by
  obtain ⟨s1, s2, s3, s4⟩ := split_pos h hz n
  have hY := (yT_low h g hz n).2.1
  obtain ⟨-, r1, r2⟩ := rT_bounds h g hz n
  obtain ⟨i1, i2, -⟩ := spT_bounds h g hz n (hz n).2.2.2
  obtain ⟨t1, t2⟩ := tau_mem h hz n
  have hs := g.shares
  have hzl := mul_nonneg (h.tlo_nonneg.trans ((V.keep.lo_ge n).trans (hz n).2.2.1.1)) (h.lam_nonneg n)
  have e1 := mul_le_mul_of_nonneg_right s1 hY.le
  have e2 : (V.prod.ω - tauN V z n) * yT (simV V p lbar) V (hold ψ M) z n
      ≤ V.prod.ω * yT (simV V p lbar) V (hold ψ M) z n :=
    mul_le_mul_of_nonneg_right (by linarith) hY.le
  have e3 : (V.prod.ω - tb V lbar) * yT (simV V p lbar) V (hold ψ M) z n
      ≤ (V.prod.ω - tauN V z n) * yT (simV V p lbar) V (hold ψ M) z n :=
    mul_le_mul_of_nonneg_right (by linarith) hY.le
  have e4 := mul_nonneg hzl hY.le
  have e0 : 0 ≤ (V.prod.ω - tauN V z n) * yT (simV V p lbar) V (hold ψ M) z n :=
    mul_nonneg s4.le hY.le
  have e5 := mul_le_mul_of_nonneg_left e2 g.om_pos.le
  have e6 := mul_le_mul_of_nonneg_left e3 g.om_pos.le
  have e7 := mul_le_of_le_one_left e0 g.om_le
  have e8 : (V.prod.α + V.prod.γ + V.prod.ω) * yT (simV V p lbar) V (hold ψ M) z n
    = yT (simV V p lbar) V (hold ψ M) z n := by rw [hs, one_mul]
  unfold capT wgT iT
  refine ⟨by linarith, e6, ?_, by linarith, e5⟩
  linarith

end Facts

/-! ## The numbers the households face -/

section Numbers

variable [Fintype Nd] {V : VTree Nd I κ J} {lbar M ch MM p om : ℝ} {ψ : Nd → ℝ}

/-- A bound on returns. -/
noncomputable def RbT (V : VTree Nd I κ J) (p lbar mm M : ℝ) : ℝ :=
  (V.prod.α + V.prod.γ) * (ph p V.prod.ω (tb V lbar) 0 * V.prod.top M) / mm + 1
/-- A bound on all incomes from work together. -/
noncomputable def YbT (V : VTree Nd I κ J) (p om lbar M : ℝ) : ℝ :=
  om * (V.prod.ω * (ph p V.prod.ω (tb V lbar) 0 * V.prod.top M))

variable (h : VHypT V lbar M ch ψ) (g : Moves V p om)
include h g

omit [Fintype Nd] in
theorem full_pos [Nonempty Nd] : 0 < ph p V.prod.ω (tb V lbar) 0 * V.prod.top M := by
  have h0 : 0 ≤ tb V lbar :=
    mul_nonneg (by linarith [h.tlo_le, h.thi_le_one]) (lbar_nonneg h)
  exact mul_pos (one_pos.trans_le (ph_facts h g le_rfl h0).1) (top_pos h)

omit [Fintype Nd] in
/-- **The numbers stay in one range (PROVED).** -/
theorem numsT_mem [Nonempty Nd] {mm ybar : ℝ} (hmm : 0 < mm) (hm : ∀ n, mm ≤ kFl V ψ n)
    (hy : ∀ j n, ybar ≤ V.lab j n * (om * ((V.prod.ω - tb V lbar) * V.prod.Y (cFl V n) (kFl V ψ n))))
    {z : Plan Nd} (hz : z ∈ ZBox V MM ch) :
    numsT (simV V p lbar) om V (hold ψ M) z
      ∈ Num Nd I ybar (RbT V p lbar mm M) (YbT V p om lbar M) := by
  have hF := full_pos h g
  have hαγ : 0 < V.prod.α + V.prod.γ := add_pos h.mreg.α_pos h.mreg.γ_pos
  have htop : ∀ n, yT (simV V p lbar) V (hold ψ M) z n
      ≤ ph p V.prod.ω (tb V lbar) 0 * V.prod.top M := fun n =>
    (yT_low h g hz n).2.2.trans (mul_le_mul_of_nonneg_left
      (h.mreg.top_mono (kN_pos h z n) (kN_mem h z n).2)
      ((zero_le_one.trans (phN h g hz n).1).trans (phN h g hz n).2))
  refine ⟨fun n => ?_, fun j n => ?_, fun n => ?_⟩
  · have hK := kN_pos h z n
    have hKm := (hm n).trans (kN_mem h z n).1
    obtain ⟨i1, -, -, i4, -⟩ := incomes_low h g hz n
    have hY := (yT_low h g hz n).2.1
    refine ⟨div_nonneg (le_trans ?_ i1) hK.le, ?_⟩
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr h.cap_ok.le) hY.le)
        (mul_nonneg (sub_nonneg.mpr h.reg.δ_le_one) hK.le)
    show capT (simV V p lbar) V (hold ψ M) z n / kN V (hold ψ M) z n ≤ _
    rw [div_le_iff₀ hK]
    have h4 := mul_nonneg h.δ_nonneg hK.le
    have h6 := mul_le_mul_of_nonneg_left (htop n) hαγ.le
    unfold RbT
    rw [add_mul (_ / mm), one_mul]
    refine i4.trans (add_le_add (h6.trans ?_) (by linarith))
    rw [div_mul_eq_mul_div, le_div_iff₀ hmm]
    exact mul_le_mul_of_nonneg_left hKm (mul_pos hαγ hF).le
  · refine (hy j n).trans (mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr h.wage_ok.le)) g.om_pos.le)
      (incomes_low h g hz n).2.1) (lab_nonneg h j n))
    exact (h.mreg.Y_mono (cFl_pos h n) (cap_mem h hz n).1 (kFl_pos h n) (kN_mem h z n).1).trans
      (yT_low h g hz n).1
  · show ∑ j, V.lab j n * wgT (simV V p lbar) om V (hold ψ M) z n ≤ _
    rw [← sum_mul, V.keep.lab_sum h.ℓ_sum n, one_mul]
    exact (incomes_low h g hz n).2.2.2.2.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (htop n) h.mreg.ω_pos.le) g.om_pos.le)

/-- **The households' problem is well posed.** -/
theorem houseT (hℓ : ∀ j, 0 < V.ℓ j) : ∃ δ Λ ybar : ℝ, 0 < δ ∧
    (∀ j n, ybar ≤ V.lab j n * (om * ((V.prod.ω - tb V lbar) * V.prod.Y (cFl V n) (kFl V ψ n)))) ∧
    NHyp (frame V fun j => flat (V.σ j) δ) δ Λ ybar := by
  have hσ0 : ∀ j, 0 < V.σ j := fun j => one_pos.trans (h.σ_gt_one j)
  obtain ⟨ybar, hy0, hy⟩ := exists_pos_le
    (fun q : I × Nd => V.lab q.1 q.2 * (om * ((V.prod.ω - tb V lbar)
      * V.prod.Y (cFl V q.2) (kFl V ψ q.2)))) fun q =>
      mul_pos (lab_pos (hℓ q.1) q.2) (mul_pos g.om_pos (mul_pos (sub_pos.mpr h.wage_ok)
        (h.mreg.Y_pos (cFl_pos h q.2) (kFl_pos h q.2))))
  have hπ : ∀ (j : I) (n : Nd), 0 < V.P.β j ^ V.tr.rank n * V.pr n := fun j n =>
    mul_pos (pow_pos (h.reg.β_pos j) _) (h.pr_pos n)
  set Λ := ∑ j, 1 / (V.σ j - 1)
  have hΛ : ∀ j, 1 / (V.σ j - 1) ≤ Λ := fun j =>
    single_le_sum (f := fun j => 1 / (V.σ j - 1))
      (fun i _ => (one_div_pos.mpr (sub_pos.mpr (h.σ_gt_one i))).le) (mem_univ j)
  obtain ⟨d, hd0, hdy, -, hd⟩ := exists_low h.σ_gt_one hπ hy0 Λ hy0
  refine ⟨d, Λ, ybar, hd0, fun j n => hy (j, n), ?_⟩
  exact
    { π_pos := hπ
      u_cont := fun j => flat_cont hd0
      u_mono := fun j => flat_mono (hσ0 j) (h.σ_gt_one j).ne' hd0
      u_sconc := fun j => flat_sconc (hσ0 j) (h.σ_gt_one j).ne' hd0
      δ_nonneg := hd0.le
      δ_le := hdy
      ybar_pos := hy0
      floor := Or.inr ⟨fun j c => (flat_le (h.σ_gt_one j) hd0 c).trans (hΛ j), fun j n => by
        show _ * flat (V.σ j) d d + _ < _ * flat (V.σ j) d ybar
        rw [flat_eq le_rfl, flat_eq hdy]; exact hd j n⟩
      K0_nonneg := h.reg.K0_pos.le
      F0_nonneg := fun j => mul_nonneg (h.x0_nonneg j) h.reg.K0_pos.le
      F0_sum := by
        show ∑ j, V.x0 j * V.P.K0 = V.P.K0
        rw [← sum_mul, h.x0_sum, one_mul]
      κ_nonneg := fun n => by
        show 0 ≤ V.kap n
        rcases h.kap_open n with e | e <;> rw [e]
        exact zero_le_one
      κ_le := fun n => by
        show V.kap n ≤ 1
        rcases h.kap_open n with e | e <;> rw [e]
        exact zero_le_one
      dep_nonneg := h.δ_nonneg
      dep_le := h.reg.δ_le_one }

end Numbers

/-! ## Marginal gains from a vote -/

section Marginal

variable (T : Tech) (p om : ℝ) (V : VTree Nd I κ J) (ρ : Nd → ℝ → ℝ) (z : Plan Nd)
  (a : I → Nd → ℝ)

/-- What one more unit of income at a node is worth to a household. -/
noncomputable def muT (j : I) (n : Nd) : ℝ :=
  V.P.β j ^ V.tr.rank n * V.pr n * cN (frame V fun j => crraUtility (V.σ j))
    (numsT T om V ρ z).1 (numsT T om V ρ z).2 j (a j) n ^ (-V.σ j)

/-- **What capital's bearing a little more of the levy is worth**, up to a
positive factor, when hours and output follow the split. -/
noncomputable def dSplitT (n : Nd) (j : I) : ℝ :=
  muT T om V ρ z a j n * (p * (xN V ρ z a n j * (1 - V.lam n))
    - (1 + p) * ((xN V ρ z a n j - V.lab j n * om) * (V.prod.ω - tauN V z n)))

/-- Output from one more unit of capacity, at the split in force. -/
noncomputable def mpcT (lbar : ℝ) (k : Nd) : ℝ :=
  ph p V.prod.ω (tb V lbar) (tauN V z k) * mpc V ρ z k

/-- Household `j`'s income at `k` from one more unit of capacity there. -/
noncomputable def mIncT (lbar : ℝ) (k : Nd) (j : I) : ℝ :=
  xN V ρ z a k j * ((V.prod.α - z k 2 * V.lam k) * mpcT p V ρ z lbar k
      + (V.prod.γ * mpcT p V ρ z lbar k - V.prod.uc))
    + V.lab j k * (om * ((V.prod.ω - tauN V z k) * mpcT p V ρ z lbar k))

variable [Fintype Nd]

open Classical in
/-- What one more unit of investment at `n` is worth. -/
noncomputable def dInvT (lbar : ℝ) (n : Nd) (j : I) : ℝ :=
  -(muT T om V ρ z a j n * xN V ρ z a n j)
    + ∑ k, if V.tr.par k = some n then
        muT T om V ρ z a j k * mIncT p om V ρ z a lbar k j / V.bc else 0

end Marginal

/-! ## The sign of a gain, on any tree -/

section Signs

variable {V : VTree Nd I κ J} {lbar M ch MM p om : ℝ} {ψ : Nd → ℝ}
  (h : VHypT V lbar M ch ψ) (g : Moves V p om) {z : Plan Nd} {a : I → Nd → ℝ}
  (hz : z ∈ ZBox V MM ch)
include h g hz

/-- **The sign of a gain from another split (PROVED).** If the move of the split
raises a household's income at the node, valued at a positive marginal
utility, the slope points that way. -/
theorem splitT_sign {j : I} {n : Nd}
    (hm : 0 < muT (simV V p lbar) om V (hold ψ M) z a j n) (hx0 : 0 ≤ xN V (hold ψ M) z a n j)
    {s : ℝ} (hs : s ∈ Set.Icc (V.lo n) (V.hi n))
    (h2 : 0 < muT (simV V p lbar) om V (hold ψ M) z a j n
      * (incT (simV V p lbar) om V (hold ψ M) z a j n s (cap V z n)
        - incT (simV V p lbar) om V (hold ψ M) z a j n (z n 2) (cap V z n))) :
    0 < (s - z n 2) * (V.lam n * dSplitT (simV V p lbar) p om V (hold ψ M) z a n j) := by
  set S := simV V p lbar with hS
  set x := xN V (hold ψ M) z a n j with hx
  have h3 := sub_pos.mp (pos_of_mul_pos_right h2 hm.le)
  -- the part of income that the split moves
  have hY := yN_pos h hz n
  have hg0 : 0 < V.prod.ω - tb V lbar := sub_pos.mpr h.wage_ok
  have hq := Real.rpow_pos_of_pos hg0 p
  have hl0 := h.lam_nonneg n
  have hν : ∀ {t : ℝ}, t ∈ Set.Icc (V.lo n) (V.hi n) → 0 < V.prod.ω - (1 - t) * V.lam n := fun {t} ht => by
    have : (1 - t) * V.lam n ≤ tb V lbar := mul_le_mul (by linarith [(V.wide ht).1])
      (h.lam_le n) hl0
      (by linarith [h.tlo_le, h.thi_le_one])
    linarith
  set c := yN V (hold ψ M) z n / (V.prod.ω - tb V lbar) ^ p with hc
  have hc0 : 0 < c := div_pos hY hq
  have hinc : ∀ {t : ℝ}, t ∈ Set.Icc (V.lo n) (V.hi n) → incT S om V (hold ψ M) z a j n t (cap V z n)
      = c * ((V.prod.ω - (1 - t) * V.lam n) ^ p * (x * (1 - V.lam n)
        - (x - V.lab j n * om) * (V.prod.ω - (1 - t) * V.lam n)))
        - x * (V.prod.uc * min (V.prod.D (kN V (hold ψ M) z n)) (cap V z n)) := fun {t} ht => by
    have e1 : S.Y ((1 - t) * V.lam n) (cap V z n) (kN V (hold ψ M) z n)
        = c * (V.prod.ω - (1 - t) * V.lam n) ^ p := by
      show ((V.prod.ω - (1 - t) * V.lam n) / (V.prod.ω - tb V lbar)) ^ p
        * yN V (hold ψ M) z n = _
      rw [Real.div_rpow (hν ht).le hg0.le, hc]; ring
    have e2 : S.rn ((1 - t) * V.lam n) (cap V z n) (kN V (hold ψ M) z n)
        = V.prod.γ * S.Y ((1 - t) * V.lam n) (cap V z n) (kN V (hold ψ M) z n)
          - V.prod.uc * min (V.prod.D (kN V (hold ψ M) z n)) (cap V z n) := rfl
    unfold incT
    rw [e2, e1, ← hx]
    have : V.prod.α + V.prod.γ = 1 - V.prod.ω := by linarith [g.shares]
    linear_combination (c * (V.prod.ω - (1 - t) * V.lam n) ^ p * x) * this
  have hz2 := (hz n).2.2.1
  rw [hinc hz2, hinc hs] at h3
  have h4 := lt_of_mul_lt_mul_left (sub_lt_sub_iff_right _ |>.mp h3) hc0.le
  have hpos : 0 < x * (1 - V.lam n)
      - (x - V.lab j n * om) * (V.prod.ω - (1 - z n 2) * V.lam n) := by
    have e3 : x * (1 - V.lam n) - (x - V.lab j n * om) * (V.prod.ω - (1 - z n 2) * V.lam n)
        = x * (V.prod.α - z n 2 * V.lam n + V.prod.γ)
          + V.lab j n * om * (V.prod.ω - (1 - z n 2) * V.lam n) := by
      have : V.prod.ω = 1 - V.prod.α - V.prod.γ := by linarith [g.shares]
      rw [this]; ring
    have hl1 := lab_nonneg h j n
    have h7 : 0 < V.prod.α - z n 2 * V.lam n + V.prod.γ := by
      linarith [(split_pos h hz n).2.2.1, h.mreg.γ_pos]
    rw [e3]
    rcases hl1.eq_or_lt with hl2 | hl2
    · -- without labour and claims the split moves nothing
      rcases hx0.eq_or_lt with hx2 | hx2
      · rw [← hx2, ← hl2] at h4; simp at h4
      · exact add_pos_of_pos_of_nonneg (mul_pos hx2 h7) (by rw [← hl2]; simp)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hx0 h7.le)
        (mul_pos (mul_pos hl2 g.om_pos) (hν hz2))
  have h5 : 0 < (V.prod.ω - (1 - s) * V.lam n - (V.prod.ω - (1 - z n 2) * V.lam n))
      * (p * (x * (1 - V.lam n))
        - (1 + p) * (x - V.lab j n * om) * (V.prod.ω - (1 - z n 2) * V.lam n)) := by
    by_contra hn
    refine lt_asymm h4 (CompleteLoopHoursScarce.hump g.p_pos (hν hz2) (hν hs) (fun he => ?_) hpos
      (not_lt.mp hn))
    rw [he] at h4; exact lt_irrefl _ h4
  have h6 := mul_pos h5 hm
  refine h6.trans_le (le_of_eq ?_)
  unfold dSplitT tauN
  ring

/-- More capacity at a next node adds at most its marginal income there. -/
theorem incT_le_of (hcap : ∀ n, z n 1 = capOutT (simV V p lbar) V (hold ψ M) z n) {n k : Nd}
    (hk : V.tr.par k = some n)
    (hJ : 0 < topT (simV V p lbar) V (hold ψ M) z n - baseN V z n) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (j : I) (hx : 0 ≤ xN V (hold ψ M) z a k j) :
    incT (simV V p lbar) om V (hold ψ M) z a j k (z k 2) (capThT (simV V p lbar) V (hold ψ M) z n θ)
        - incT (simV V p lbar) om V (hold ψ M) z a j k (z k 2)
          (capThT (simV V p lbar) V (hold ψ M) z n (z n 3))
      ≤ mIncT p om V (hold ψ M) z a lbar k j
        * ((θ - z n 3) * (topT (simV V p lbar) V (hold ψ M) z n - baseN V z n) / V.bc) := by
  have hi : Inner V n := ⟨k, hk⟩
  have hP := h.mreg
  have hK := kN_pos h z k
  set S := simV V p lbar with hS
  have hKe : kN V (hold ψ M) z k = hold ψ M n (z n 0) := by unfold kN; rw [hk]
  have hCe : cap V z k = capThT S V (hold ψ M) z n (z n 3) := by
    have e1 : cap V z k = z n 1 := by unfold cap; rw [hk]
    have e2 : capOutT S V (hold ψ M) z n = capThT S V (hold ψ M) z n (z n 3) := by
      unfold capOutT; exact ite_eq_left hi
    rw [e1, hcap n, e2]
  have hC := capThT_pos h g hz (n := n) hθ
  have hD := capThT_dem h g hz hi hJ hθ
  have hC2 := capThT_pos h g hz (n := n) (hz n).2.2.2
  have hD2 := capThT_dem h g hz hi hJ (hz n).2.2.2
  rw [← hKe] at hD hD2
  rw [← hS] at hC hD hC2 hD2
  have hsp : ∀ t, spT S V (hold ψ M) z n t
      = baseN V z n + t * (topT S V (hold ψ M) z n - baseN V z n) := fun t => by
    unfold spT; exact ite_eq_left hi
  set dC := capThT S V (hold ψ M) z n θ - capThT S V (hold ψ M) z n (z n 3) with hdC
  have hdC' : dC = (θ - z n 3) * (topT S V (hold ψ M) z n - baseN V z n) / V.bc := by
    rw [hdC]; unfold capThT; rw [hsp, hsp]; ring
  have hbse := hP.bs_pos hK
  have o1 := hP.Y_binding hC hK hD
  have o2 := hP.Y_binding hC2 hK hD2
  have hph := (zero_lt_one.trans_le (phN h g hz k).1)
  set f := ph p V.prod.ω (tb V lbar) (tauN V z k) with hf
  have hY : f * V.prod.Y (capThT S V (hold ψ M) z n θ) (kN V (hold ψ M) z k)
      - f * V.prod.Y (capThT S V (hold ψ M) z n (z n 3)) (kN V (hold ψ M) z k)
      ≤ mpcT p V (hold ψ M) z lbar k * dC := by
    have ht := rpow_tangent (hP.γ_pos.trans_le hP.γ_le_g) hP.g_lt_one hC2 hC
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hbse.le) hph.le
    rw [o1, o2]
    unfold mpcT CompleteLoopVoteTree.mpc
    rw [hCe, hdC]
    linarith
  set Y1 := f * V.prod.Y (capThT S V (hold ψ M) z n θ) (kN V (hold ψ M) z k) with hY1
  set Y2 := f * V.prod.Y (capThT S V (hold ψ M) z n (z n 3)) (kN V (hold ψ M) z k) with hY2
  obtain ⟨-, -, hc1, hc2⟩ := split_pos h hz k
  rw [← hdC']
  have e : incT S om V (hold ψ M) z a j k (z k 2) (capThT S V (hold ψ M) z n θ)
        - incT S om V (hold ψ M) z a j k (z k 2) (capThT S V (hold ψ M) z n (z n 3))
      = (xN V (hold ψ M) z a k j * ((V.prod.α - z k 2 * V.lam k) + V.prod.γ)
          + V.lab j k * (om * (V.prod.ω - tauN V z k))) * (Y1 - Y2)
        - xN V (hold ψ M) z a k j * V.prod.uc * dC := by
    unfold incT
    show _ * (_ * Y1 + (V.prod.γ * Y1 - V.prod.uc * min (V.prod.D (kN V (hold ψ M) z k)) _))
        + _ * (_ * (_ * Y1))
      - (_ * (_ * Y2 + (V.prod.γ * Y2 - V.prod.uc * min (V.prod.D (kN V (hold ψ M) z k)) _))
        + _ * (_ * (_ * Y2))) = _
    rw [min_eq_right hD, min_eq_right hD2, hdC]
    unfold tauN; ring
  rw [e]
  have hcoef : 0 ≤ xN V (hold ψ M) z a k j * ((V.prod.α - z k 2 * V.lam k) + V.prod.γ)
      + V.lab j k * (om * (V.prod.ω - tauN V z k)) :=
    add_nonneg (mul_nonneg hx (by linarith [hP.γ_pos]))
      (mul_nonneg (lab_nonneg h j k) (mul_nonneg g.om_pos.le hc2.le))
  have h1 := mul_le_mul_of_nonneg_left hY hcoef
  refine (sub_le_sub_right h1 _).trans (le_of_eq ?_)
  unfold mIncT; ring

end Signs

section Gains

variable [Fintype Nd] {V : VTree Nd I κ J} {lbar M ch MM p om : ℝ} {ψ : Nd → ℝ}
  (h : VHypT V lbar M ch ψ) (g : Moves V p om) {z : Plan Nd} {a : I → Nd → ℝ}

/-- **A household that gains has a positive income gain at its own marginal
utility (PROVED)**, at any returns and incomes. -/
theorem gainsT_pos (h : VHypT V lbar M ch ψ) {r : Nd → ℝ} {y y' : I → Nd → ℝ} {j : I} {n : Nd}
    (hb : BestN (frame V fun j => crraUtility (V.σ j)) (V.σ j) r y j (a j))
    (hg : Gains V a j n r y y') :
    0 < ∑ k, V.P.β j ^ V.tr.rank k * V.pr k * cN (frame V fun j => crraUtility (V.σ j)) r y j (a j) k
      ^ (-V.σ j) * (y' j k - y j k) := by
  obtain ⟨b, hbl, -, hbc, hlt⟩ := hg
  have hσ0 := one_pos.trans (h.σ_gt_one j)
  have h1 := gain_le hσ0 (h.σ_gt_one j).ne'
    (fun k => mul_pos (pow_pos (h.reg.β_pos j) _) (h.pr_pos k)) hb hbl hbc
  refine lt_of_lt_of_le (sub_pos.mpr hlt) (h1.trans (le_of_eq (sum_congr rfl fun k _ => ?_)))
  show V.P.β j ^ V.tr.rank k * V.pr k * _ = _
  ring

theorem xN_nonnegT {r : Nd → ℝ} {y : I → Nd → ℝ} (h : VHypT V lbar M ch ψ)
    (hb : ∀ j, BestN (frame V fun j => crraUtility (V.σ j)) (V.σ j) r y j (a j)) (n : Nd) (j : I) :
    0 ≤ xN V (hold ψ M) z a n j := by
  refine div_nonneg ?_ (kN_pos h z n).le
  unfold ain
  show 0 ≤ (match V.tr.par n with
    | none => V.x0 j * V.P.K0
    | some m => a j m)
  rcases V.tr.par n with _ | m
  · exact mul_nonneg (h.x0_nonneg j) h.reg.K0_pos.le
  · exact ((hb j).1 m).1

variable (hz : z ∈ ZBox V MM ch)
  (hb : ∀ j, BestN (frame V fun j => crraUtility (V.σ j)) (V.σ j)
    (numsT (simV V p lbar) om V (hold ψ M) z).1 (numsT (simV V p lbar) om V (hold ψ M) z).2 j (a j))
include h hb

theorem muT_pos (j : I) (n : Nd) : 0 < muT (simV V p lbar) om V (hold ψ M) z a j n :=
  mul_pos (mul_pos (pow_pos (h.reg.β_pos j) _) (h.pr_pos n))
    (Real.rpow_pos_of_pos ((hb j).2.1 n) _)

include g hz

/-- **Who gains from another split when hours follow it (PROVED).** A gain
means that the slope points that way, for every mix of claims and labour. -/
theorem splitT_gain {j : I} {n : Nd} {s : ℝ} (hs : s ∈ Set.Icc (V.lo n) (V.hi n))
    (hg : Gains V a j n (numsT (simV V p lbar) om V (hold ψ M) z).1
      (numsT (simV V p lbar) om V (hold ψ M) z).2 (ySplitT (simV V p lbar) om V (hold ψ M) z a n s)) :
    0 < (s - z n 2) * (V.lam n * dSplitT (simV V p lbar) p om V (hold ψ M) z a n j) := by
  classical
  have h1 := gainsT_pos h (hb j) hg
  set S := simV V p lbar with hS
  have hm := muT_pos h hb j n
  have e : ∑ k, muT S om V (hold ψ M) z a j k
        * (ySplitT S om V (hold ψ M) z a n s j k - (numsT S om V (hold ψ M) z).2 j k)
      = muT S om V (hold ψ M) z a j n * (incT S om V (hold ψ M) z a j n s (cap V z n)
          - incT S om V (hold ψ M) z a j n (z n 2) (cap V z n)) := by
    rw [sum_eq_single n]
    · unfold ySplitT; rw [ite_eq_left rfl]; ring
    · intro k _ hk; unfold ySplitT; rw [ite_eq_right hk]; ring
    · intro hn; exact absurd (mem_univ n) hn
  have h2 : 0 < ∑ k, muT S om V (hold ψ M) z a j k
      * (ySplitT S om V (hold ψ M) z a n s j k - (numsT S om V (hold ψ M) z).2 j k) := h1
  rw [e] at h2
  exact splitT_sign h g hz hm (xN_nonnegT h hb n j) hs h2
/-- **Who gains from another investment share (PROVED).** -/
theorem investT_gain (hcap : ∀ n, z n 1 = capOutT (simV V p lbar) V (hold ψ M) z n) {j : I} {n : Nd}
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hg : Gains V a j n (numsT (simV V p lbar) om V (hold ψ M) z).1
      (numsT (simV V p lbar) om V (hold ψ M) z).2 (yInvT (simV V p lbar) om V (hold ψ M) z a n θ)) :
    0 < (θ - z n 3) * (max 0 (topT (simV V p lbar) V (hold ψ M) z n - baseN V z n)
      * dInvT (simV V p lbar) p om V (hold ψ M) z a lbar n j) := by
  classical
  have h1 := gainsT_pos h (hb j) hg
  set S := simV V p lbar with hS
  replace h1 : 0 < ∑ k, muT S om V (hold ψ M) z a j k
    * (yInvT S om V (hold ψ M) z a n θ j k - (numsT S om V (hold ψ M) z).2 j k) := h1
  have hgap := sub_nonneg.mpr (base_le_topT h g hz n)
  rw [max_eq_right hgap]
  by_cases hi : Inner V n
  · have hsp : ∀ t, spT S V (hold ψ M) z n t
        = baseN V z n + t * (topT S V (hold ψ M) z n - baseN V z n) := fun t => by
      unfold spT; exact ite_eq_left hi
    rcases hgap.eq_or_lt with hJ | hJ
    · exfalso
      have hs : ∀ t, spT S V (hold ψ M) z n t = spT S V (hold ψ M) z n (z n 3) := fun t => by
        rw [hsp, hsp, ← hJ]; ring
      refine absurd h1 (not_lt.mpr (le_of_eq (sum_eq_zero fun k _ => ?_)))
      have e : yInvT S om V (hold ψ M) z a n θ j k = (numsT S om V (hold ψ M) z).2 j k := by
        unfold yInvT capThT iT; rw [hs θ]; simp
      rw [e, sub_self, mul_zero]
    · set Jn := topT S V (hold ψ M) z n - baseN V z n with hJn
      have h2 : ∀ k, muT S om V (hold ψ M) z a j k
            * (yInvT S om V (hold ψ M) z a n θ j k - (numsT S om V (hold ψ M) z).2 j k)
          ≤ (if k = n then -((θ - z n 3) * Jn * (muT S om V (hold ψ M) z a j n
              * xN V (hold ψ M) z a n j)) else 0)
            + (θ - z n 3) * Jn * (if V.tr.par k = some n then
              muT S om V (hold ψ M) z a j k * mIncT p om V (hold ψ M) z a lbar k j / V.bc else 0) :=
          fun k => by
        have hm := (muT_pos h hb j k).le
        have e : yInvT S om V (hold ψ M) z a n θ j k - (numsT S om V (hold ψ M) z).2 j k
            = (if k = n then xN V (hold ψ M) z a n j
                * (iT S V (hold ψ M) z n - spT S V (hold ψ M) z n θ) else 0)
              + if V.tr.par k = some n then
                incT S om V (hold ψ M) z a j k (z k 2) (capThT S V (hold ψ M) z n θ)
                  - incT S om V (hold ψ M) z a j k (z k 2) (capThT S V (hold ψ M) z n (z n 3))
                else 0 := by
          unfold yInvT; ring
        rw [e, mul_add]
        refine add_le_add (le_of_eq ?_) ?_
        · by_cases hkn : k = n
          · rw [ite_eq_left hkn, ite_eq_left hkn, hkn]; unfold iT; rw [hsp, hsp]; ring
          · rw [ite_eq_right hkn, ite_eq_right hkn, mul_zero]
        · by_cases hkn : V.tr.par k = some n
          · rw [ite_eq_left hkn, ite_eq_left hkn]
            refine (mul_le_mul_of_nonneg_left (incT_le_of h g hz hcap hkn hJ hθ j (xN_nonnegT h hb k j)) hm).trans
              (le_of_eq ?_)
            ring
          · rw [ite_eq_right hkn, ite_eq_right hkn, mul_zero, mul_zero]
      have h3 := h1.trans_le (sum_le_sum fun k (_ : k ∈ univ) => h2 k)
      rw [sum_add_distrib, sum_ite_eq' univ n, ite_eq_left (mem_univ n), ← mul_sum] at h3
      refine h3.trans_le (le_of_eq ?_)
      unfold dInvT; ring
  · exfalso
    have hs : ∀ t, spT S V (hold ψ M) z n t = 0 := fun t => by unfold spT; exact ite_eq_right hi
    refine absurd h1 (not_lt.mpr (le_of_eq (sum_eq_zero fun k _ => ?_)))
    have e : yInvT S om V (hold ψ M) z a n θ j k = (numsT S om V (hold ψ M) z).2 j k := by
      unfold yInvT iT
      rw [hs, hs, ite_eq_right (fun hk => hi ⟨k, hk⟩)]; simp
    rw [e, sub_self, mul_zero]

end Gains

/-! ## From slopes to ballots -/

/-- **The ballots through their slopes**, as in `CompleteLoopVoteTree.Slopes`. -/
structure SlopesT [Fintype Nd] (T : Tech) (p om lbar : ℝ) (V : VTree Nd I κ J) (ρ : Nd → ℝ → ℝ)
    (z : Plan Nd) (a : I → Nd → ℝ) : Prop where
  split_up : ∀ n G, VotingPower.Decisive ((V.rl n).weights (xN V ρ z a n)) (V.rl n).quota G →
    (∀ i ∈ G, 0 < dSplitT T p om V ρ z a n i) → z n 2 = V.hi n
  split_down : ∀ n G, VotingPower.Decisive ((V.rl n).weights (xN V ρ z a n)) (V.rl n).quota G →
    (∀ i ∈ G, dSplitT T p om V ρ z a n i < 0) → z n 2 = V.lo n
  invest_up : ∀ n G, VotingPower.Decisive ((V.rl n).weights (xN V ρ z a n)) (V.rl n).quota G →
    (∀ i ∈ G, 0 < dInvT T p om V ρ z a lbar n i) → z n 3 = 1
  invest_down : ∀ n G, VotingPower.Decisive ((V.rl n).weights (xN V ρ z a n)) (V.rl n).quota G →
    (∀ i ∈ G, dInvT T p om V ρ z a lbar n i < 0) → z n 3 = 0

theorem voteEqT_of_slopes [Fintype Nd] {V : VTree Nd I κ J} {lbar M ch MM p om : ℝ} {ψ : Nd → ℝ}
    (h : VHypT V lbar M ch ψ) (g : Moves V p om) {z : Plan Nd}
    (hz : z ∈ ZBox V MM ch) {a : I → Nd → ℝ}
    (hb : ∀ j, BestN (frame V fun j => crraUtility (V.σ j)) (V.σ j)
      (numsT (simV V p lbar) om V (hold ψ M) z).1 (numsT (simV V p lbar) om V (hold ψ M) z).2 j (a j))
    (hc : ∀ n, z n 0 = ∑ j, a j n) (hcap : ∀ n, z n 1 = capOutT (simV V p lbar) V (hold ψ M) z n)
    (hs : SlopesT (simV V p lbar) p om lbar V (hold ψ M) z a) :
    VoteEqT (simV V p lbar) om V (hold ψ M) z a := by
  refine ⟨hb, hc, hcap, fun n => (hz n).2.2.1, fun n => (hz n).2.2.2, fun n τ hτ => ?_,
    fun n θ hθ => ?_⟩
  · rintro ⟨G, hG, hg⟩
    exact ballot_of_slopes (decisive_nonempty (V.keep.quota h.quota n) (xN_nonnegT h hb n) hG) hτ
      (h.lam_nonneg n) (hs.split_up n G hG) (hs.split_down n G hG)
      fun i hi => splitT_gain h g hz hb hτ (hg i hi)
  · rintro ⟨G, hG, hg⟩
    exact ballot_of_slopes (decisive_nonempty (V.keep.quota h.quota n) (xN_nonnegT h hb n) hG) hθ
      (le_max_left _ _) (hs.invest_up n G hG) (hs.invest_down n G hG)
      fun i hi => investT_gain h g hz hb hcap hθ (hg i hi)

/-! ## Continuity on the box -/

section Cont

variable [Fintype Nd] {V : VTree Nd I κ J} {lbar M ch MM p om : ℝ} {ψ : Nd → ℝ}

omit [Fintype Nd] in
theorem tauN_cont (n : Nd) {S : Set (Plan Nd)} : ContinuousOn (fun z => tauN V z n) S :=
  (continuousOn_const.sub (zc n 2)).mul continuousOn_const

variable (h : VHypT V lbar M ch ψ) (g : Moves V p om)
include h g

omit [Fintype Nd] h in
theorem ph_cont (n : Nd) {S : Set (Plan Nd)} :
    ContinuousOn (fun z => ph p V.prod.ω (tb V lbar) (tauN V z n)) S :=
  ((continuousOn_const.sub (tauN_cont n)).div_const _).rpow_const fun _ _ => Or.inr g.p_pos.le

omit [Fintype Nd] in
theorem yT_cont (n : Nd) :
    ContinuousOn (fun z => yT (simV V p lbar) V (hold ψ M) z n) (ZBox V MM ch) :=
  (ph_cont g n).mul (yN_cont h n)

omit [Fintype Nd] in
theorem rT_cont (n : Nd) :
    ContinuousOn (fun z => rT (simV V p lbar) V (hold ψ M) z n) (ZBox V MM ch) :=
  (continuousOn_const.mul (yT_cont h g n)).sub (continuousOn_const.mul
    ((h.mreg.D_cont.comp (kN_cont n) fun z _ => kN_pos h z n).inf (cap_cont n)))

omit [Fintype Nd] in
theorem topT_cont (n : Nd) :
    ContinuousOn (fun z => topT (simV V p lbar) V (hold ψ M) z n) (ZBox V MM ch) :=
  (rT_cont h g n).inf (continuousOn_const.mul (continuousOn_const.sup
    ((h.mreg.D_cont.comp (hold_cont n 0) fun _ _ => hold_pos h n _).sub
      (continuousOn_const.mul (cap_cont n)))))

omit [Fintype Nd] in
theorem iT_cont (n : Nd) :
    ContinuousOn (fun z => iT (simV V p lbar) V (hold ψ M) z n) (ZBox V MM ch) := by
  unfold iT spT
  by_cases hi : Inner V n
  · simp only [ite_eq_left hi]
    exact (baseN_cont n).add ((zc n 3).mul ((topT_cont h g n).sub (baseN_cont n)))
  · simp only [ite_eq_right hi]
    exact continuousOn_const

omit [Fintype Nd] in
theorem capOutT_cont (n : Nd) :
    ContinuousOn (fun z => capOutT (simV V p lbar) V (hold ψ M) z n) (ZBox V MM ch) := by
  unfold capOutT
  by_cases hi : Inner V n
  · simp only [ite_eq_left hi]
    exact (continuousOn_const.mul (cap_cont n)).add ((iT_cont h g n).div_const _)
  · simp only [ite_eq_right hi]
    exact continuousOn_const

omit [Fintype Nd] in
theorem numsT_cont :
    ContinuousOn (fun z => numsT (simV V p lbar) om V (hold ψ M) z) (ZBox V MM ch) := by
  refine (continuousOn_pi.mpr fun n => ContinuousOn.div ?_ (kN_cont n) fun z _ =>
    (kN_pos h z n).ne').prodMk (continuousOn_pi.mpr fun _ => continuousOn_pi.mpr fun n =>
      continuousOn_const.mul (continuousOn_const.mul ((continuousOn_const.sub (tauN_cont n)).mul
        (yT_cont h g n))))
  exact (((continuousOn_const.sub ((zc n 2).mul continuousOn_const)).mul (yT_cont h g n)).add
    ((rT_cont h g n).sub (iT_cont h g n))).add (continuousOn_const.mul (kN_cont n))

variable {a : Plan Nd → I → Nd → ℝ}
  (ha : ∀ j n, ContinuousOn (fun z => a z j n) (ZBox V MM ch))
include ha

omit [Fintype Nd] in
theorem mIncT_cont (k : Nd) (j : I) :
    ContinuousOn (fun z => mIncT p om V (hold ψ M) z (a z) lbar k j) (ZBox V MM ch) := by
  have hm : ContinuousOn (fun z => mpcT p V (hold ψ M) z lbar k) (ZBox V MM ch) :=
    (ph_cont g k).mul (mpc_cont (MM := MM) h k)
  exact ((xN_cont h ha k j).mul (((continuousOn_const.sub ((zc k 2).mul continuousOn_const)).mul
    hm).add ((continuousOn_const.mul hm).sub continuousOn_const))).add
      (continuousOn_const.mul (continuousOn_const.mul ((continuousOn_const.sub (tauN_cont k)).mul hm)))

variable (hpos : ∀ z ∈ ZBox V MM ch, ∀ j n, 0 < cN (frame V fun j => crraUtility (V.σ j))
  (numsT (simV V p lbar) om V (hold ψ M) z).1 (numsT (simV V p lbar) om V (hold ψ M) z).2 j (a z j) n)
include hpos

omit [Fintype Nd] in
theorem muT_cont (j : I) (n : Nd) :
    ContinuousOn (fun z => muT (simV V p lbar) om V (hold ψ M) z (a z) j n) (ZBox V MM ch) := by
  have h1 : ContinuousOn (fun z => (numsT (simV V p lbar) om V (hold ψ M) z).1 n) (ZBox V MM ch) :=
    continuousOn_pi.mp (numsT_cont h g).fst n
  have h2 : ContinuousOn (fun z => (numsT (simV V p lbar) om V (hold ψ M) z).2 j n)
      (ZBox V MM ch) := continuousOn_pi.mp (continuousOn_pi.mp (numsT_cont h g).snd j) n
  exact continuousOn_const.mul ((((h1.mul (ain_cont ha j n)).add h2).sub (ha j n)).rpow_const
    fun z hz => Or.inl (hpos z hz j n).ne')

omit [Fintype Nd] in
theorem dSplitT_cont (n : Nd) (j : I) :
    ContinuousOn (fun z => dSplitT (simV V p lbar) p om V (hold ψ M) z (a z) n j)
      (ZBox V MM ch) := by
  have hx := xN_cont h ha n j
  exact (muT_cont h g ha hpos j n).mul ((continuousOn_const.mul (hx.mul continuousOn_const)).sub
    (continuousOn_const.mul ((hx.sub continuousOn_const).mul (continuousOn_const.sub (tauN_cont n)))))

theorem dInvT_cont (n : Nd) (j : I) :
    ContinuousOn (fun z => dInvT (simV V p lbar) p om V (hold ψ M) z (a z) lbar n j)
      (ZBox V MM ch) := by
  classical
  unfold dInvT
  refine ((muT_cont h g ha hpos j n).mul (xN_cont h ha n j)).neg.add
    (continuousOn_finsetSum _ fun k _ => ?_)
  by_cases hk : V.tr.par k = some n
  · simp only [ite_eq_left hk]
    exact ((muT_cont h g ha hpos j k).mul (mIncT_cont h g ha k j)).div_const _
  · simp only [ite_eq_right hk]
    exact continuousOn_const

end Cont

/-! ## Existence under the reading -/

section Exists

variable [Fintype Nd] {V : VTree Nd I κ J} {lbar M ch p om : ℝ} {ψ : Nd → ℝ}

/-- One step: households choose claims, capacity is built, and each ballot
moves toward the side with more votes. -/
noncomputable def stepT (T : Tech) (p om lbar : ℝ) (V : VTree Nd I κ J) (ρ : Nd → ℝ → ℝ)
    (a : Plan Nd → I → Nd → ℝ) (N : ℕ) (z : Plan Nd) : Plan Nd := fun n =>
  ![∑ j, a z j n, capOutT T V ρ z n,
    clamp (V.lo n) (V.hi n) (z n 2 + ∑ j, (V.rl n).weights (xN V ρ z (a z) n) j
      * sg N (dSplitT T p om V ρ z (a z) n j)),
    clamp 0 1 (z n 3 + ∑ j, (V.rl n).weights (xN V ρ z (a z) n) j
      * sg N (dInvT T p om V ρ z (a z) lbar n j))]

/-- A bound on all claims together, from the bounds on returns and incomes. -/
noncomputable def claimTopT (V : VTree Nd I κ J) (p om lbar mm M : ℝ) : ℝ :=
  V.P.K0 + ∑ n, CompleteLoopTree.Btop (RbT V p lbar mm M) (YbT V p om lbar M) V.P.K0
    (V.tr.rank n)

/-- **A vote equilibrium when the split moves hours and every household works,
under the reading, with the slopes of its ballots (PROVED).** -/
theorem heldT_workers [Nonempty Nd] (h : VHypT V lbar M ch ψ) (g : Moves V p om)
    (hℓ : ∀ j, 0 < V.ℓ j) {mm : ℝ} (hmm : 0 < mm) (hm : ∀ n, mm ≤ kFl V ψ n) :
    ∃ z a, z ∈ ZBox V (claimTopT V p om lbar mm M) ch ∧
      VoteEqT (simV V p lbar) om V (hold ψ M) z a ∧
      SlopesT (simV V p lbar) p om lbar V (hold ψ M) z a := by
  classical
  obtain ⟨δ, Λ, ybar, hδ, hy, H⟩ := houseT h g hℓ
  have hF := full_pos h g
  have hαγ : 0 < V.prod.α + V.prod.γ := add_pos h.mreg.α_pos h.mreg.γ_pos
  have hRb : 0 ≤ RbT V p lbar mm M :=
    add_nonneg (div_nonneg (mul_nonneg hαγ.le hF.le) hmm.le) zero_le_one
  have hYb : 0 ≤ YbT V p om lbar M :=
    mul_nonneg g.om_pos.le (mul_nonneg h.mreg.ω_pos.le hF.le)
  set S := simV V p lbar with hS
  set E := frame V fun j => flat (V.σ j) δ with hE
  set MM := claimTopT V p om lbar mm M with hMM
  have hnum : ∀ {z}, z ∈ ZBox V MM ch → numsT S om V (hold ψ M) z ∈ Num Nd I ybar _ _ := fun hz =>
    numsT_mem h g hmm hm hy hz
  set a : Plan Nd → I → Nd → ℝ := fun z j => clm H.u_cont (numsT S om V (hold ψ M) z) j with hadef
  have ha : ∀ j n, ContinuousOn (fun z => a z j n) (ZBox V MM ch) := fun j n =>
    (clm_cont H hRb hYb j n).comp (numsT_cont h g) fun z hz => hnum hz
  have hbest : ∀ z ∈ ZBox V MM ch, ∀ j, BestN (frame V fun j => crraUtility (V.σ j)) (V.σ j)
      (numsT S om V (hold ψ M) z).1 (numsT S om V (hold ψ M) z).2 j (a z j) := fun z hz j =>
    clm_bestN H hδ h.kap_open (fun j => one_pos.trans (h.σ_gt_one j))
      (fun j => (h.σ_gt_one j).ne') (fun _ => rfl) (hnum hz) hRb hYb j
  have hpos : ∀ z ∈ ZBox V MM ch, ∀ j n, 0 < cN (frame V fun j => crraUtility (V.σ j))
      (numsT S om V (hold ψ M) z).1 (numsT S om V (hold ψ M) z).2 j (a z j) n := fun z hz j =>
    (hbest z hz j).2.1
  have hx : ∀ z ∈ ZBox V MM ch, ∀ n j, 0 ≤ xN V (hold ψ M) z (a z) n j := fun z hz n j =>
    xN_nonnegT h (hbest z hz) n j
  have hwc : ∀ n j, ContinuousOn (fun z => (V.rl n).weights (xN V (hold ψ M) z (a z) n) j)
      (ZBox V MM ch) := fun n j =>
    (V.keep.cont h.weights_cont n j).comp_continuousOn (continuousOn_pi.mpr fun i => xN_cont h ha n i)
  have hcl : ∀ lo hi : ℝ, Continuous (clamp lo hi) := fun lo hi =>
    continuous_const.max (continuous_const.min continuous_id)
  have hstep : ∀ N n i, ContinuousOn (fun z => stepT S p om lbar V (hold ψ M) a N z n i)
      (ZBox V MM ch) := by
    intro N n i
    fin_cases i
    · exact continuousOn_finsetSum _ fun j _ => ha j n
    · exact capOutT_cont h g n
    · exact (hcl _ _).comp_continuousOn ((zc n 2).add (continuousOn_finsetSum _ fun j _ =>
        (hwc n j).mul ((sg_cont N).comp_continuousOn (dSplitT_cont h g ha hpos n j))))
    · exact (hcl _ _).comp_continuousOn ((zc n 3).add (continuousOn_finsetSum _ fun j _ =>
        (hwc n j).mul ((sg_cont N).comp_continuousOn (dInvT_cont h g ha hpos n j))))
  have hmaps : ∀ N, ∀ z ∈ ZBox V MM ch, stepT S p om lbar V (hold ψ M) a N z ∈ ZBox V MM ch := by
    intro N z hz n
    exact ⟨⟨sum_nonneg fun j _ => clm_nonneg H (hnum hz) hRb hYb j n,
      clm_sum_le H (hnum hz) hRb hYb n⟩, capOutT_mem h g hz n, clamp_mem (V.keep.lo_le h.tlo_le n) _,
      clamp_mem zero_le_one _⟩
  have hcomp : IsCompact (ZBox V MM ch) := by
    rw [zbox_eq]; exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hconv : Convex ℝ (ZBox V MM ch) := by
    rw [zbox_eq]; exact convex_pi fun _ _ => convex_pi fun _ _ => convex_Icc _ _
  have hMM0 : 0 ≤ MM := add_nonneg H.K0_nonneg
    (sum_nonneg fun n _ => Btop_nonneg hRb hYb H.K0_nonneg _)
  have hne : (ZBox V MM ch).Nonempty := ⟨fun n => ![0, V.cl n, V.lo n, 0], fun n =>
    ⟨⟨le_rfl, hMM0⟩, ⟨le_rfl, h.cl_le n⟩, ⟨le_rfl, V.keep.lo_le h.tlo_le n⟩, le_rfl, zero_le_one⟩⟩
  have hfix : ∀ N, ∃ z ∈ ZBox V MM ch, stepT S p om lbar V (hold ψ M) a N z = z := by
    intro N
    obtain ⟨x, hx⟩ := FixedPointToolkit.brouwer_interface (ZBox V MM ch) hconv hcomp hne
      ⟨fun z => ⟨stepT S p om lbar V (hold ψ M) a N z, hmaps N z z.2⟩,
        ((continuousOn_iff_continuous_domRestrict.mp
          (continuousOn_pi.mpr fun n => continuousOn_pi.mpr fun i => hstep N n i))).subtype_mk _⟩
    exact ⟨x, x.2, congrArg Subtype.val hx⟩
  choose w hw hwf using hfix
  obtain ⟨z, hz, φ, hφ, hlim⟩ := hcomp.tendsto_subseq hw
  have lim : ∀ {f : Plan Nd → ℝ}, ContinuousOn f (ZBox V MM ch) →
      Tendsto (fun n => f (w (φ n))) atTop (𝓝 (f z)) := fun hf =>
    (hf z hz).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall fun n => hw _⟩)
  have pass : ∀ (n : Nd) (i : Fin 4) {f : Plan Nd → ℝ}, ContinuousOn f (ZBox V MM ch) →
      (∀ N, w N n i = f (w N)) → z n i = f z := fun n i f hf he =>
    tendsto_nhds_unique (lim (zc n i)) ((lim hf).congr fun N => (he (φ N)).symm)
  have e0 : ∀ n, z n 0 = ∑ j, a z j n := fun n =>
    pass n 0 (continuousOn_finsetSum _ fun j _ => ha j n) fun N =>
      (congrFun (congrFun (hwf N) n) 0).symm
  have e1 : ∀ n, z n 1 = capOutT S V (hold ψ M) z n := fun n =>
    pass n 1 (capOutT_cont h g n) fun N => (congrFun (congrFun (hwf N) n) 1).symm
  have hsp := fun n G => slopes_limit (N := φ) hφ.tendsto_atTop (V.rl n) (V.keep.quota h.quota n) (V.keep.lo_le h.tlo_le n)
      (lim (zc n 2)) (hz n).2.2.1 (x := fun N => xN V (hold ψ M) (w (φ N)) (a (w (φ N))) n)
      (fun N j => hx _ (hw _) n j) (hx z hz n) (fun j => lim (hwc n j))
      (d := fun N j => dSplitT S p om V (hold ψ M) (w (φ N)) (a (w (φ N))) n j)
      (d0 := dSplitT S p om V (hold ψ M) z (a z) n) (fun j => lim (dSplitT_cont h g ha hpos n j))
      (Eventually.of_forall fun N => (congrFun (congrFun (hwf (φ N)) n) 2).symm) (G := G)
  have hin := fun n G => slopes_limit (N := φ) hφ.tendsto_atTop (V.rl n) (V.keep.quota h.quota n) zero_le_one
      (lim (zc n 3)) (hz n).2.2.2 (x := fun N => xN V (hold ψ M) (w (φ N)) (a (w (φ N))) n)
      (fun N j => hx _ (hw _) n j) (hx z hz n) (fun j => lim (hwc n j))
      (d := fun N j => dInvT S p om V (hold ψ M) (w (φ N)) (a (w (φ N))) lbar n j)
      (d0 := dInvT S p om V (hold ψ M) z (a z) lbar n) (fun j => lim (dInvT_cont h g ha hpos n j))
      (Eventually.of_forall fun N => (congrFun (congrFun (hwf (φ N)) n) 3).symm) (G := G)
  have hs : SlopesT S p om lbar V (hold ψ M) z (a z) :=
    ⟨fun n G hG => (hsp n G hG).1, fun n G hG => (hsp n G hG).2,
      fun n G hG => (hin n G hG).1, fun n G hG => (hin n G hG).2⟩
  exact ⟨z, a z, hz, voteEqT_of_slopes h g hz (hbest z hz) e0 e1 hs, hs⟩

/-! ### Households that do not work

A household with no labour and some claims is reached as a limit, as in
`CompleteLoopVoteTree.held_equilibrium_exists`: every household gets a small
equal part of labour (`mix`), and the part goes to zero. -/

/-- **One floor of consumption for every small part `ε` (PROVED).** -/
theorem mixT_floor [Nonempty I] (h : VHypT V lbar M ch ψ) (g : Moves V p om) {MM : ℝ} (j : I) :
    ∃ c : Nd → ℝ, (∀ n, 0 < c n) ∧ ∀ ε (h0 : 0 < ε) (h1 : ε ≤ 1 / 2), ∀ z ∈ ZBox V MM ch,
      ∀ b, BestN (frame V fun j => crraUtility (V.σ j)) (V.σ j)
        (numsT (simV V p lbar) om (mix V ε h0 h1) (hold ψ M) z).1
        (numsT (simV V p lbar) om (mix V ε h0 h1) (hold ψ M) z).2 j b →
      ∀ n, c n ≤ cN (frame V fun j => crraUtility (V.σ j))
        (numsT (simV V p lbar) om (mix V ε h0 h1) (hold ψ M) z).1
        (numsT (simV V p lbar) om (mix V ε h0 h1) (hold ψ M) z).2 j b n := by
  set T := frame V fun j => crraUtility (V.σ j) with hT
  set q := (1 - V.P.δ) / 2 with hq
  have hd : 0 ≤ 1 - V.P.δ := sub_nonneg.mpr h.reg.δ_le_one
  have hq0 : 0 ≤ q := by positivity
  have hF : 0 ≤ V.x0 j * V.P.K0 := mul_nonneg (h.x0_nonneg j) h.reg.K0_pos.le
  set yl : Nd → ℝ := fun n =>
    om * ((V.prod.ω - tb V lbar) * V.prod.Y (cFl V n) (kFl V ψ n)) with hyl
  have hY : ∀ n, 0 < yl n := fun n => mul_pos g.om_pos
    (mul_pos (sub_pos.mpr h.wage_ok) (h.mreg.Y_pos (cFl_pos h n) (kFl_pos h n)))
  set low : Nd → ℝ := fun n => q * (q ^ V.tr.rank n * (V.x0 j * V.P.K0))
    + V.lq * V.ℓ j / 2 * yl n with hlow
  have hl : ∀ n, 0 < low n := fun n => by
    have h1 : 0 ≤ q * (q ^ V.tr.rank n * (V.x0 j * V.P.K0)) :=
      mul_nonneg hq0 (mul_nonneg (pow_nonneg hq0 _) hF)
    have h2 := mul_nonneg (div_nonneg (mul_nonneg V.keep.lq_pos.le (h.ℓ_nonneg j)) zero_le_two) (hY n).le
    rcases h.able j with h3 | ⟨h3, h4⟩
    · exact add_pos_of_nonneg_of_pos h1 (mul_pos (half_pos (mul_pos V.keep.lq_pos h3)) (hY n))
    · have hq1 : 0 < q := by rw [hq]; linarith
      exact add_pos_of_pos_of_nonneg
        (mul_pos hq1 (mul_pos (pow_pos hq1 _) (mul_pos h3 h.reg.K0_pos))) h2
  have hπ : ∀ n, 0 < T.π j n := fun n => mul_pos (pow_pos (h.reg.β_pos j) _) (h.pr_pos n)
  set B := ∑ k, T.π j k * low k ^ (1 - V.σ j) with hB
  have hBn : ∀ n, 0 < T.π j n * low n ^ (1 - V.σ j) := fun n =>
    mul_pos (hπ n) (Real.rpow_pos_of_pos (hl n) _)
  refine ⟨fun n => (T.π j n / B) ^ (1 / (V.σ j - 1)), fun n => Real.rpow_pos_of_pos
    (div_pos (hπ n) (sum_pos (fun k _ => hBn k) ⟨n, mem_univ n⟩)) _, fun ε h0 h1 z hz b hb n => ?_⟩
  -- the plan that carries out half of what may be carried
  set pl : Nd → ℝ := fun n => q * (q ^ V.tr.rank n * (V.x0 j * V.P.K0)) with hpl
  have hain : ∀ n, ain T j pl n = q ^ V.tr.rank n * (V.x0 j * V.P.K0) := fun n => by
    show (match V.tr.par n with
      | none => V.x0 j * V.P.K0
      | some m => pl m) = _
    rcases hp : V.tr.par n with _ | m
    · simp [V.tr.rank_root n hp]
    · rw [V.tr.rank_par n m hp, pow_succ]; simp only [hpl]; ring
  have hx : ∀ n, 0 ≤ q ^ V.tr.rank n * (V.x0 j * V.P.K0) := fun n =>
    mul_nonneg (pow_nonneg hq0 _) hF
  refine best_low (b := pl) (h.σ_gt_one j) hπ hb (fun n => ⟨mul_nonneg hq0 (hx n), fun _ => ?_⟩) hl
    (fun n => ?_) hB.ge n
  · rw [hain]
    exact mul_le_mul_of_nonneg_right (by show q ≤ 1 - V.P.δ; rw [hq]; linarith) (hx n)
  · have hK := kN_pos h z n
    obtain ⟨i1, i2, -, -, -⟩ := incomes_low h g hz n
    have hYn := yT_low h g hz n
    have hr : 1 - V.P.δ ≤ (numsT (simV V p lbar) om (mix V ε h0 h1) (hold ψ M) z).1 n := by
      show _ ≤ capT (simV V p lbar) V (hold ψ M) z n / kN V (hold ψ M) z n
      rw [le_div_iff₀ hK]
      have h2 := mul_pos (sub_pos.mpr h.cap_ok) hYn.2.1
      linarith
    have hy : V.lq * V.ℓ j / 2 * yl n ≤ (numsT (simV V p lbar) om (mix V ε h0 h1) (hold ψ M) z).2 j n := by
      have h2 : V.prod.Y (cFl V n) (kFl V ψ n) ≤ yN V (hold ψ M) z n :=
        h.mreg.Y_mono (cFl_pos h n) (cap_mem h hz n).1 (kFl_pos h n) (kN_mem h z n).1
      have h3 : V.lq * V.ℓ j / 2 ≤ (1 - ε) * V.lab j n + ε / Fintype.card I := by
        have := mul_le_mul_of_nonneg_right (show 1 / 2 ≤ 1 - ε by linarith) (lab_nonneg h j n)
        have := V.keep.lab_low j n
        have : 0 ≤ ε / Fintype.card I := by positivity
        linarith
      have h4 : yl n ≤ wgT (simV V p lbar) om V (hold ψ M) z n :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h2.trans hYn.1)
          (sub_pos.mpr h.wage_ok).le) g.om_pos.le).trans i2
      exact mul_le_mul h3 h4 (hY n).le ((div_nonneg (mul_nonneg V.keep.lq_pos.le (h.ℓ_nonneg j)) zero_le_two).trans h3)
    have h5 := mul_le_mul_of_nonneg_right hr (hx n)
    unfold cN
    rw [hain]
    show q * _ + _ ≤ _ * _ + _ - q * _
    have h6 : (1 - V.P.δ) = q + q := by rw [hq]; ring
    rw [h6] at h5
    linarith

/-- **A vote equilibrium when the split moves hours, under the reading, with
the slopes of its ballots (PROVED).** A household may have no labour, when it
starts with some claims (`VHypT.able`). -/
theorem heldT_slopes [Nonempty I] [Nonempty Nd] (h : VHypT V lbar M ch ψ) (g : Moves V p om) :
    ∃ MM z a, z ∈ ZBox V MM ch ∧ VoteEqT (simV V p lbar) om V (hold ψ M) z a ∧
      SlopesT (simV V p lbar) p om lbar V (hold ψ M) z a := by
  classical
  obtain ⟨mm, hmm, hm⟩ := exists_pos_le (kFl V ψ) (kFl_pos h)
  set MM := claimTopT V p om lbar mm M
  set F := simV V p lbar with hF
  set T := frame V fun j => crraUtility (V.σ j) with hT
  have he : ∀ N : ℕ, 0 < 1 / ((N : ℝ) + 2) ∧ 1 / ((N : ℝ) + 2) ≤ 1 / 2 := fun N =>
    ⟨by positivity, one_div_le_one_div_of_le two_pos (by linarith [N.cast_nonneg (α := ℝ)])⟩
  set e : ℕ → ℝ := fun N => 1 / ((N : ℝ) + 2) with hedef
  have hex : ∀ N, ∃ z a, z ∈ ZBox V MM ch ∧ VoteEqT F om (mix V (e N) (he N).1 (he N).2) (hold ψ M) z a ∧
      SlopesT F p om lbar (mix V (e N) (he N).1 (he N).2) (hold ψ M) z a := fun N => by
    obtain ⟨h1, h2⟩ := mix_hyp h (he N).1 (he N).2
    exact heldT_workers h1 ⟨g.shares, g.p_pos, g.om_pos, g.om_le⟩ h2 hmm hm
  choose w b hw hv hs using hex
  have hb0 : ∀ N j n, 0 ≤ b N j n := fun N j n => (((hv N).best j).1 n).1
  have hbM : ∀ N j n, b N j n ≤ MM := fun N j n =>
    (single_le_sum (f := fun j => b N j n) (fun i _ => hb0 N i n) (mem_univ j)).trans
      (((hv N).clear n).symm.le.trans (hw N n).1.2)
  have hcomp : IsCompact (ZBox V MM ch ×ˢ
      Set.pi Set.univ fun _ : I => Set.pi Set.univ fun _ : Nd => Set.Icc 0 MM) := by
    rw [zbox_eq]
    exact (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc)
  obtain ⟨⟨z, a⟩, ⟨hz, -⟩, φ, hφ, hlim⟩ := hcomp.tendsto_subseq (x := fun N => (w N, b N))
    fun N => ⟨hw N, fun j _ n _ => ⟨hb0 N j n, hbM N j n⟩⟩
  have hlz : Tendsto (fun N => w (φ N)) atTop (𝓝 z) := (continuous_fst.tendsto _).comp hlim
  have hla : ∀ j n, Tendsto (fun N => b (φ N) j n) atTop (𝓝 (a j n)) := fun j n =>
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ((continuous_snd.tendsto _).comp hlim) j) n
  have lim : ∀ {f : Plan Nd → ℝ}, ContinuousOn f (ZBox V MM ch) →
      Tendsto (fun N => f (w (φ N))) atTop (𝓝 (f z)) := fun hf =>
    (hf z hz).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hlz, Eventually.of_forall fun n => hw _⟩)
  have hle : ∀ j n, Tendsto (fun N => (mix V (e (φ N)) (he _).1 (he _).2).lab j n) atTop
      (𝓝 (V.lab j n)) := fun j n => by
    have h1 : Tendsto e atTop (𝓝 0) := by
      have := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ)))
      exact this.inv_tendsto_atTop.congr fun N => by simp [hedef]
    have h2 := h1.comp hφ.tendsto_atTop
    have h3 := ((h2.const_sub 1).mul_const (V.lab j n)).add (h2.div_const (Fintype.card I : ℝ))
    rw [sub_zero, one_mul, zero_div, add_zero] at h3
    exact h3
  -- returns and incomes
  have hr : ∀ n, Tendsto (fun N => (numsT F om (mix V (e (φ N)) (he _).1 (he _).2) (hold ψ M) (w (φ N))).1 n) atTop
      (𝓝 ((numsT F om V (hold ψ M) z).1 n)) := fun n =>
    lim (continuousOn_pi.mp (numsT_cont h g).fst n)
  have hwg : ∀ n, ContinuousOn (fun z => wgT F om V (hold ψ M) z n) (ZBox V MM ch) := fun n =>
    continuousOn_const.mul ((continuousOn_const.sub (tauN_cont n)).mul (yT_cont h g n))
  have hy : ∀ j n, Tendsto (fun N => (numsT F om (mix V (e (φ N)) (he _).1 (he _).2) (hold ψ M) (w (φ N))).2 j n)
      atTop (𝓝 ((numsT F om V (hold ψ M) z).2 j n)) := fun j n => (hle j n).mul (lim (hwg n))
  have hcl : ∀ j (p : ℕ → Nd → ℝ) (p0 : Nd → ℝ), (∀ n, Tendsto (fun N => p N n) atTop (𝓝 (p0 n))) →
      ∀ n, Tendsto (fun N => ain T j (p N) n) atTop (𝓝 (ain T j p0 n)) := fun j p p0 hp n => by
    unfold ain
    rcases T.tr.par n with _ | m
    · exact tendsto_const_nhds
    · exact hp m
  have hcn : ∀ j (p : ℕ → Nd → ℝ) (p0 : Nd → ℝ), (∀ n, Tendsto (fun N => p N n) atTop (𝓝 (p0 n))) →
      ∀ n, Tendsto (fun N => cN T (numsT F om (mix V (e (φ N)) (he _).1 (he _).2) (hold ψ M) (w (φ N))).1
        (numsT F om (mix V (e (φ N)) (he _).1 (he _).2) (hold ψ M) (w (φ N))).2 j (p N) n) atTop
        (𝓝 (cN T (numsT F om V (hold ψ M) z).1 (numsT F om V (hold ψ M) z).2 j p0 n)) :=
      fun j p p0 hp n => (((hr n).mul (hcl j p p0 hp n)).add (hy j n)).sub (hp n)
  have hu : ∀ j (p : ℕ → Nd → ℝ) (p0 : Nd → ℝ), (∀ n, Tendsto (fun N => p N n) atTop (𝓝 (p0 n))) →
      (∀ n, 0 < cN T (numsT F om V (hold ψ M) z).1 (numsT F om V (hold ψ M) z).2 j p0 n) →
      Tendsto (fun N => uN T (V.σ j) (numsT F om (mix V (e (φ N)) (he _).1 (he _).2) (hold ψ M) (w (φ N))).1
        (numsT F om (mix V (e (φ N)) (he _).1 (he _).2) (hold ψ M) (w (φ N))).2 j (p N)) atTop
        (𝓝 (uN T (V.σ j) (numsT F om V (hold ψ M) z).1 (numsT F om V (hold ψ M) z).2 j p0)) :=
      fun j p p0 hp hpos => tendsto_finsetSum _ fun n _ => Tendsto.const_mul _ (by
    unfold crraUtility
    exact (((hcn j p p0 hp n).rpow_const (Or.inl (hpos n).ne')).sub_const 1).div_const _)
  -- plans stay best
  have hpos : ∀ j n, 0 < cN T (numsT F om V (hold ψ M) z).1 (numsT F om V (hold ψ M) z).2 j (a j) n :=
      fun j n => by
    obtain ⟨c, hc0, hc⟩ := mixT_floor (MM := MM) h g j
    exact (hc0 n).trans_le (ge_of_tendsto' (hcn j (fun N => b (φ N) j) (a j) (hla j) n) fun N =>
      hc _ (he _).1 (he _).2 _ (hw _) _ ((hv (φ N)).best j) n)
  have hbest : ∀ j, BestN T (V.σ j) (numsT F om V (hold ψ M) z).1 (numsT F om V (hold ψ M) z).2 j
      (a j) := fun j => by
    refine ⟨fun n => ⟨ge_of_tendsto' (hla j n) fun N => hb0 _ j n, fun hκ =>
      le_of_tendsto_of_tendsto' (hla j n) ((hcl j _ _ (hla j) n).const_mul _) fun N =>
        (((hv (φ N)).best j).1 n).2 hκ⟩, hpos j, fun p hp hpc => ?_⟩
    have h1 := hu j (fun _ => p) p (fun n => tendsto_const_nhds) hpc
    refine le_of_tendsto_of_tendsto h1 (hu j (fun N => b (φ N) j) (a j) (hla j) (hpos j)) ?_
    filter_upwards [eventually_all.mpr fun n => (hcn j (fun _ => p) p
      (fun n => tendsto_const_nhds) n).eventually_const_lt (hpc n)] with N hN
    exact ((hv (φ N)).best j).2.2 p hp hN
  -- the slopes of the ballots
  have hx : ∀ n j, Tendsto (fun N => xN V (hold ψ M) (w (φ N)) (b (φ N)) n j) atTop
      (𝓝 (xN V (hold ψ M) z a n j)) := fun n j =>
    (hcl j _ _ (hla j) n).div (lim (kN_cont n)) (kN_pos h z n).ne'
  have hmu : ∀ j n, Tendsto (fun N => muT F om (mix V (e (φ N)) (he _).1 (he _).2) (hold ψ M) (w (φ N)) (b (φ N)) j n)
      atTop (𝓝 (muT F om V (hold ψ M) z a j n)) := fun j n =>
    Tendsto.const_mul _ ((hcn j _ _ (hla j) n).rpow_const (Or.inl (hpos j n).ne'))
  have hd1 : ∀ n j, Tendsto (fun N => dSplitT F p om (mix V (e (φ N)) (he _).1 (he _).2) (hold ψ M) (w (φ N))
      (b (φ N)) n j) atTop (𝓝 (dSplitT F p om V (hold ψ M) z a n j)) := fun n j =>
    (hmu j n).mul ((((hx n j).mul_const _).const_mul p).sub
      ((((hx n j).sub ((hle j n).mul_const om)).mul
        (lim (continuousOn_const.sub (tauN_cont n)))).const_mul (1 + p)))
  have hmi : ∀ k j, Tendsto (fun N => mIncT p om (mix V (e (φ N)) (he _).1 (he _).2) (hold ψ M) (w (φ N)) (b (φ N))
      lbar k j) atTop (𝓝 (mIncT p om V (hold ψ M) z a lbar k j)) := fun k j => by
    have hm : ContinuousOn (fun z => mpcT p V (hold ψ M) z lbar k) (ZBox V MM ch) :=
      (ph_cont g k).mul (mpc_cont (MM := MM) h k)
    exact ((hx k j).mul (lim (((continuousOn_const.sub ((zc k 2).mul continuousOn_const)).mul
      hm).add ((continuousOn_const.mul hm).sub continuousOn_const)))).add
        ((hle j k).mul (lim (continuousOn_const.mul ((continuousOn_const.sub (tauN_cont k)).mul hm))))
  have hd2 : ∀ n j, Tendsto (fun N => dInvT F p om (mix V (e (φ N)) (he _).1 (he _).2) (hold ψ M) (w (φ N)) (b (φ N))
      lbar n j) atTop (𝓝 (dInvT F p om V (hold ψ M) z a lbar n j)) := fun n j => by
    refine ((hmu j n).mul (hx n j)).neg.add (tendsto_finsetSum _ fun k _ => ?_)
    show Tendsto (fun N => if V.tr.par k = some n then _ else _) _ _
    by_cases hk : V.tr.par k = some n
    · simp only [ite_eq_left hk]
      exact ((hmu j k).mul (hmi k j)).div_const _
    · simp only [ite_eq_right hk]
      exact tendsto_const_nhds
  have hdec : ∀ n G, VotingPower.Decisive ((V.rl n).weights (xN V (hold ψ M) z a n)) (V.rl n).quota G →
      ∀ᶠ N in atTop, VotingPower.Decisive ((V.rl n).weights
        (xN V (hold ψ M) (w (φ N)) (b (φ N)) n)) (V.rl n).quota G := fun n G hG => by
    have h1 : ∀ j, Tendsto (fun N => (V.rl n).weights (xN V (hold ψ M) (w (φ N)) (b (φ N)) n) j)
        atTop (𝓝 ((V.rl n).weights (xN V (hold ψ M) z a n) j)) := fun j =>
      ((V.keep.cont h.weights_cont n j).tendsto _).comp (tendsto_pi_nhds.mpr (hx n))
    exact ((tendsto_finsetSum _ fun j _ => h1 j).const_mul _).eventually_lt
      (tendsto_finsetSum _ fun j _ => h1 j) hG
  have hup : ∀ (d : I → ℝ) (dN : ℕ → I → ℝ), (∀ j, Tendsto (fun N => dN N j) atTop (𝓝 (d j))) →
      ∀ G : Finset I, ((∀ i ∈ G, 0 < d i) → ∀ᶠ N in atTop, ∀ i ∈ G, 0 < dN N i) ∧
        ((∀ i ∈ G, d i < 0) → ∀ᶠ N in atTop, ∀ i ∈ G, dN N i < 0) := fun d dN hd G =>
    ⟨fun hG => (eventually_all_finset G).mpr fun i hi => (hd i).eventually_const_lt (hG i hi),
      fun hG => (eventually_all_finset G).mpr fun i hi => (hd i).eventually_lt_const (hG i hi)⟩
  have hend : ∀ (n : Nd) (i : Fin 4) (o : ℝ), (∀ᶠ N in atTop, w (φ N) n i = o) → z n i = o :=
    fun n i o ho => tendsto_nhds_unique (lim (zc n i))
      ((tendsto_const_nhds (x := o)).congr' (ho.mono fun N hN => hN.symm))
  have hsl : SlopesT F p om lbar V (hold ψ M) z a :=
    { split_up := fun n G hG hd => hend n 2 _ (((hdec n G hG).and
        ((hup _ _ (hd1 n) G).1 hd)).mono fun N hN => (hs (φ N)).split_up n G hN.1 hN.2)
      split_down := fun n G hG hd => hend n 2 _ (((hdec n G hG).and
        ((hup _ _ (hd1 n) G).2 hd)).mono fun N hN => (hs (φ N)).split_down n G hN.1 hN.2)
      invest_up := fun n G hG hd => hend n 3 _ (((hdec n G hG).and
        ((hup _ _ (hd2 n) G).1 hd)).mono fun N hN => (hs (φ N)).invest_up n G hN.1 hN.2)
      invest_down := fun n G hG hd => hend n 3 _ (((hdec n G hG).and
        ((hup _ _ (hd2 n) G).2 hd)).mono fun N hN => (hs (φ N)).invest_down n G hN.1 hN.2) }
  have e0 : ∀ n, z n 0 = ∑ j, a j n := fun n =>
    tendsto_nhds_unique (lim (zc n 0)) ((tendsto_finsetSum _ fun j _ => hla j n).congr fun N =>
      ((hv (φ N)).clear n).symm)
  have e1 : ∀ n, z n 1 = capOutT F V (hold ψ M) z n := fun n =>
    tendsto_nhds_unique (lim (zc n 1)) ((lim (capOutT_cont h g n)).congr fun N =>
      ((hv (φ N)).build n).symm)
  exact ⟨MM, z, a, hz, voteEqT_of_slopes h g hz hbest e0 e1 hsl, hsl⟩

/-- **A vote equilibrium when the split moves hours, under the reading
(PROVED).** -/
theorem heldT_exists [Nonempty I] [Nonempty Nd] (h : VHypT V lbar M ch ψ) (g : Moves V p om) :
    ∃ MM z a, z ∈ ZBox V MM ch ∧ VoteEqT (simV V p lbar) om V (hold ψ M) z a := by
  obtain ⟨MM, z, a, hz, hv, -⟩ := heldT_slopes h g
  exact ⟨MM, z, a, hz, hv⟩

end Exists

/-! ## The range of capital -/

section Range

/-- The economy with full output, at the lightest levy on wages. -/
noncomputable def fullT (D : VData I κ J) (c : ℝ) : CompleteLoopOneChain.Econ I κ J :=
  { full D with Y := fun K => c * D.prod.top K }

theorem fullT_prim {D : VData I κ J} {lbar c : ℝ} (b : Base D lbar) (hc : 0 < c) :
    Prim (fullT D c) 0 :=
  { full_prim b with
    Y_pos := fun hK => mul_pos hc ((full_prim b).Y_pos hK)
    Y_mono := fun hK hKK => mul_le_mul_of_nonneg_left ((full_prim b).Y_mono hK hKK) hc.le
    Y_cont := continuousOn_const.mul (full_prim b).Y_cont
    Y_anti := fun {K K'} hK hKK => by
      show c * D.prod.top K' / K' ≤ c * D.prod.top K / K
      rw [mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left ((full_prim b).Y_anti hK hKK) hc.le }

/-- **The capital range when the split moves hours (PROVED).** -/
theorem rangeT [Nonempty I] {D : VData I κ J} {lbar q p om : ℝ} (b : Base D lbar)
    (hsh : D.prod.α + D.prod.γ + D.prod.ω = 1) (hp : 0 < p) (hom : 0 < om) (hom1 : om ≤ 1)
    (hq : 0 < q) (hq1 : q ≤ 1) (k : ℕ) :
    ∃ m1 M, 0 < m1 ∧ m1 ≤ D.P.K0 ∧ D.P.K0 ≤ M ∧ ∀ m, 0 < m → m ≤ m1 →
      ∀ (Nd : Type w) [Fintype Nd] [DecidableEq Nd] (V : VTree Nd I κ J) (ch MM : ℝ) (z : Plan Nd)
        (a : I → Nd → ℝ),
        V.toVData = D → VHypT V lbar M ch (fun _ => m * (1 - D.P.δ) ^ k) →
        (∀ n, row V.tr V.kap n ≤ k) →
        (∀ n, (∃ c, V.tr.par c = some n) →
          ∑ c ∈ univ.filter (fun c => V.tr.par c = some n), V.pr c = V.pr n) →
        q * D.prod.D (m * (1 - D.P.δ) ^ k) ≤ capTot D.P →
        (∀ n, q * D.prod.D (m * (1 - D.P.δ) ^ k) ≤ V.cl n) → z ∈ ZBox V MM ch →
        VoteEqT (simV V p lbar) om V (hold (fun _ => m * (1 - D.P.δ) ^ k) M) z a →
        ∀ n, Inner V n → m * (1 - D.P.δ) ^ k ≤ z n 0 ∧ z n 0 ≤ M := by
  have hd : 0 < 1 - D.P.δ := by linarith [b.δ_lt_one]
  have hd1 : 1 - D.P.δ ≤ 1 := by linarith [b.δ_pos]
  have hs := pow_pos hd k
  have hs1 : (1 - D.P.δ) ^ k ≤ 1 := pow_le_one₀ hd.le hd1
  have htb : 0 ≤ (1 - D.tlo) * lbar :=
    mul_nonneg (sub_nonneg.mpr (b.tlo_le.trans b.thi_le_one)) b.lbar_nonneg
  have hg0 : 0 < D.prod.ω - (1 - D.tlo) * lbar := by linarith [b.wage_ok]
  set F := ph p D.prod.ω ((1 - D.tlo) * lbar) 0 with hF
  have hF1 : 1 ≤ F := Real.one_le_rpow (by rw [le_div_iff₀ hg0]; linarith) hp.le
  have hF0 : 0 < F := one_pos.trans_le hF1
  have ha : 0 < D.prod.α - D.thi * lbar := by linarith [b.cap_ok]
  have hw : 0 < om * (D.prod.ω - (1 - D.tlo) * lbar) := mul_pos hom hg0
  have haw : D.prod.α - D.thi * lbar + om * (D.prod.ω - (1 - D.tlo) * lbar) < 1 := by
    have h1 := mul_nonneg (b.tlo_nonneg.trans b.tlo_le) b.lbar_nonneg
    have h2 := mul_le_of_le_one_left hg0.le hom1
    linarith [b.mreg.γ_pos]
  have hqs := mul_pos hq hs
  have hη0 := Real.rpow_pos_of_pos hqs D.prod.g
  have hη1 : (q * (1 - D.P.δ) ^ k) ^ D.prod.g ≤ 1 :=
    Real.rpow_le_one hqs.le ((mul_le_of_le_one_left hs.le hq1).trans hs1)
      (b.mreg.γ_pos.le.trans b.mreg.γ_le_g)
  have hη := div_pos hη0 hF0
  have hη2 : (q * (1 - D.P.δ) ^ k) ^ D.prod.g / F ≤ 1 := by
    rw [div_le_one hF0]; exact hη1.trans hF1
  have hdiv : ∀ K, F * D.prod.top K / K = F * (D.prod.top K / K) := fun K => mul_div_assoc _ _ _
  have hz0 : Tendsto (fun K => F * D.prod.top K / K) (𝓝[>] 0) atTop :=
    (b.top.zero.const_mul_atTop hF0).congr fun K => (hdiv K).symm
  have hzi : Tendsto (fun K => F * D.prod.top K / K) atTop (𝓝 0) := by
    have := b.top.inf.const_mul F
    rw [mul_zero] at this
    exact this.congr fun K => (hdiv K).symm
  obtain ⟨m1, M, h1, h2, h3, hall⟩ := family_range (fullT_prim b hF0) ha hw haw hη hη2 b.δ_pos
    b.δ_lt_one hz0 hzi k
  refine ⟨m1, M, h1, h2, h3, fun m hm hmm Nd _ _ V ch MM z a hV h hrow hsum hroot hcl hz hv n hn => ?_⟩
  subst hV
  have g : Moves V p om := ⟨hsh, hp, hom, hom1⟩
  have hread := read_eq h hv.clear
  have hψ : ∀ n, m * (1 - V.P.δ) ^ k ≤ m * (1 - V.P.δ) ^ row V.tr V.kap n := fun n =>
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hd.le hd1 (hrow n)) hm.le
  have hcapq : ∀ n, q * V.prod.D ((1 - V.P.δ) ^ k * m) ≤ cap V z n := fun n => by
    rw [mul_comm _ m]
    unfold cap
    rcases V.tr.par n with _ | i
    · exact hroot
    · exact (hcl i).trans (hz i).2.1.1
  set ρ := hold (fun _ : Nd => m * (1 - V.P.δ) ^ k) M with hρ
  have hread' : ∀ n, readK (fullT V.toVData F) V.tr (fun _ => m * (1 - V.P.δ) ^ k) M
      (fun n => ∑ j, a j n) n = kN V ρ z n := hread
  have hA : FamOn (fullT V.toVData F) V.x0 V.tr V.kap V.pr (V.prod.α - V.thi * lbar)
      (om * (V.prod.ω - (1 - V.tlo) * lbar)) ((q * (1 - V.P.δ) ^ k) ^ V.prod.g / F) m M
      (fun _ => m * (1 - V.P.δ) ^ k) (fun n => m * (1 - V.P.δ) ^ row V.tr V.kap n)
      (yT (simV V p lbar) V ρ z) (numsT (simV V p lbar) om V ρ z).1
      (numsT (simV V p lbar) om V ρ z).2 a V.lab :=
    { lab := ⟨lab_nonneg h, V.keep.lab_sum h.ℓ_sum, V.keep.lab_shut⟩
      x0_nonneg := h.x0_nonneg
      x0_sum := h.x0_sum
      θ_pos := fun _ => mul_pos hm hs
      θ_le := hψ
      open_or := h.kap_open
      p_pos := h.pr_pos
      p_sum := hsum
      best := hv.best
      nums :=
        { out := fun n x hx _ hxK hxm => by
            rw [hread'] at hxK
            show _ / F * (F * V.prod.top x) ≤ _
            rw [show (q * (1 - V.P.δ) ^ k) ^ V.prod.g / F * (F * V.prod.top x)
              = (q * (1 - V.P.δ) ^ k) ^ V.prod.g * V.prod.top x by field_simp]
            exact (least_output b.mreg b.top hx hxK hxm hq hq1 hs hs1 (hcapq n)).trans
              (yT_low h g hz n).1
          ret := fun n => by
            rw [hread']
            have hK := kN_pos h z n
            show _ + (1 - V.P.δ) ≤ capT (simV V p lbar) V _ z n / kN V _ z n
            rw [le_div_iff₀ hK, add_mul, div_mul_cancel₀ _ hK.ne']
            exact (incomes_low h g hz n).1
          wage := fun j n => mul_le_mul_of_nonneg_left (by
            have := (incomes_low h g hz n).2.1
            rw [mul_assoc]; exact this) (lab_nonneg h j n)
          pay := fun j n => by
            rw [hread']
            have hK := kN_pos h z n
            obtain ⟨i1, -, i3, -, -⟩ := incomes_low h g hz n
            obtain ⟨-, hY, hY2⟩ := yT_low h g hz n
            have h5 : 0 ≤ (V.prod.α - V.thi * lbar) * yT (simV V p lbar) V ρ z n :=
              mul_nonneg ha.le hY.le
            have h6 := mul_nonneg hd.le hK.le
            refine mul_le_mul_of_nonneg_left ?_ (lab_nonneg h j n)
            show wgT (simV V p lbar) om V ρ z n
              ≤ F * V.prod.top (kN V ρ z n) + (1 - V.P.δ) * kN V ρ z n
            have hY3 : yT (simV V p lbar) V ρ z n ≤ F * V.prod.top (kN V ρ z n) := hY2
            linarith
          goods := fun n => by
            rw [hread']
            have hK := kN_pos h z n
            obtain ⟨-, -, i3, -, -⟩ := incomes_low h g hz n
            have hY3 : yT (simV V p lbar) V ρ z n ≤ F * V.prod.top (kN V ρ z n) :=
              (yT_low h g hz n).2.2
            show capT (simV V p lbar) V ρ z n / kN V ρ z n * kN V ρ z n
              + ∑ j, V.lab j n * wgT (simV V p lbar) om V ρ z n
              ≤ F * V.prod.top (kN V ρ z n) + (1 - V.P.δ) * kN V ρ z n
            rw [div_mul_cancel₀ _ hK.ne', ← sum_mul, V.keep.lab_sum h.ℓ_sum n, one_mul]
            linarith } }
  have h4 := hall m hm hmm Nd V.tr V.x0 V.kap V.pr _ _ _ _ a V.lab hrow hA n hn
  rw [hv.clear n]
  exact ⟨(hψ n).trans h4.1, h4.2⟩

end Range

/-! ## The same equilibrium under another reading and technology -/

/-- **An equilibrium only sees the values it uses (PROVED).** Two readings and
two technologies that agree at the capital in force, at every split of the
ballot and at every capacity the ballot on investment can reach, have the
same vote equilibria. -/
theorem voteEqT_congr [Fintype Nd] {V : VTree Nd I κ J} {T T' : Tech} {om : ℝ} {ρ ρ' : Nd → ℝ → ℝ}
    {z : Plan Nd} {a : I → Nd → ℝ} (hk : kN V ρ z = kN V ρ' z)
    (hD : ∀ n, Inner V n → ρ n (z n 0) = ρ' n (z n 0))
    (hY : ∀ n, ∀ s ∈ Set.Icc (V.lo n) (V.hi n),
      T.Y ((1 - s) * V.lam n) (cap V z n) (kN V ρ' z n)
          = T'.Y ((1 - s) * V.lam n) (cap V z n) (kN V ρ' z n) ∧
        T.rn ((1 - s) * V.lam n) (cap V z n) (kN V ρ' z n)
          = T'.rn ((1 - s) * V.lam n) (cap V z n) (kN V ρ' z n))
    (hI : ∀ n k, V.tr.par k = some n → ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      T.Y ((1 - z k 2) * V.lam k) (capThT T V ρ z n θ) (kN V ρ' z k)
          = T'.Y ((1 - z k 2) * V.lam k) (capThT T V ρ z n θ) (kN V ρ' z k) ∧
        T.rn ((1 - z k 2) * V.lam k) (capThT T V ρ z n θ) (kN V ρ' z k)
          = T'.rn ((1 - z k 2) * V.lam k) (capThT T V ρ z n θ) (kN V ρ' z k))
    (hv : VoteEqT T om V ρ z a) : VoteEqT T' om V ρ' z a := by
  have hy : yT T V ρ z = yT T' V ρ' z := by
    funext n; unfold yT; rw [hk]; exact (hY n _ (hv.split_mem n)).1
  have hr : rT T V ρ z = rT T' V ρ' z := by
    funext n; unfold rT; rw [hk]; exact (hY n _ (hv.split_mem n)).2
  have hs : spT T V ρ z = spT T' V ρ' z := by
    funext n θ
    unfold spT
    by_cases hi : Inner V n
    · simp only [ite_eq_left hi]
      unfold topT; rw [hr, hD n hi]
    · simp only [ite_eq_right hi]
  have hi : iT T V ρ z = iT T' V ρ' z := by funext n; unfold iT; rw [hs]
  have hc : capT T V ρ z = capT T' V ρ' z := by funext n; unfold capT; rw [hk, hi, hy, hr]
  have hw : wgT T om V ρ z = wgT T' om V ρ' z := by funext n; unfold wgT; rw [hy]
  have hn : numsT T om V ρ z = numsT T' om V ρ' z := by unfold numsT; rw [hk, hc, hw]
  have hx : xN V ρ z a = xN V ρ' z a := by funext n j; unfold xN; rw [hk]
  have ho : capOutT T V ρ z = capOutT T' V ρ' z := by funext n; unfold capOutT; rw [hi]
  have ht : capThT T V ρ z = capThT T' V ρ' z := by funext n θ; unfold capThT; rw [hs]
  have h1 : ∀ n, ∀ s ∈ Set.Icc (V.lo n) (V.hi n), ySplitT T om V ρ z a n s = ySplitT T' om V ρ' z a n s :=
      fun n s hs' => by
    have e : ∀ j, ∀ t ∈ Set.Icc (V.lo n) (V.hi n), incT T om V ρ z a j n t (cap V z n)
        = incT T' om V ρ' z a j n t (cap V z n) := fun j t ht' => by
      unfold incT; rw [hk, hx, (hY n t ht').1, (hY n t ht').2]
    funext j k
    unfold ySplitT
    rw [hn, e j s hs', e j _ (hv.split_mem n)]
  have h2 : ∀ n, ∀ θ ∈ Set.Icc (0 : ℝ) 1, yInvT T om V ρ z a n θ = yInvT T' om V ρ' z a n θ :=
      fun n θ hθ => by
    have e : ∀ j k, V.tr.par k = some n → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        incT T om V ρ z a j k (z k 2) (capThT T V ρ z n t)
          = incT T' om V ρ' z a j k (z k 2) (capThT T' V ρ' z n t) := fun j k hkn t ht' => by
      rw [← ht]
      unfold incT; rw [hk, hx, (hI n k hkn t ht').1, (hI n k hkn t ht').2]
    funext j k
    unfold yInvT
    rw [hn, hx, hi, hs]
    by_cases hkn : V.tr.par k = some n
    · rw [ite_eq_left hkn, ite_eq_left hkn, e j k hkn θ hθ, e j k hkn _ (hv.share_mem n)]
    · rw [ite_eq_right hkn, ite_eq_right hkn]
  have hm : ∀ n y', MovesT T om V ρ z a n y' → MovesT T' om V ρ' z a n y' := fun n y' hh => by
    unfold MovesT at hh ⊢; rwa [← hx, ← hn]
  have hm' : ∀ n y', MovesT T' om V ρ' z a n y' → MovesT T om V ρ z a n y' := fun n y' hh => by
    unfold MovesT at hh ⊢; rwa [hx, hn]
  refine ⟨fun j => hn ▸ hv.best j, hv.clear, fun n => ho ▸ hv.build n, hv.split_mem, hv.share_mem,
    fun n s hs' hh => hv.split_unbeaten n s hs' ?_, fun n θ hθ hh => hv.invest_unbeaten n θ hθ ?_⟩
  · rw [h1 n s hs']; exact hm' n _ hh
  · rw [h2 n θ hθ]; exact hm' n _ hh

/-! ## The economy with chosen hours -/

section Hours

/-- **The data of the economy.** Production is that of chosen hours. `prod` is
read under the heaviest levy on wages. Its demand `D` caps what may be built. -/
noncomputable def splitD (E : HEcon I κ J) (x0 : I → ℝ) (dc bc tlo thi : ℝ)
    (r : VotingRulesOnMenu.VotingRule I) (lbar : ℝ) : VData I κ J where
  P := E.P
  x0 := x0
  σ := E.σ
  ℓ := ell E
  prod := low E ((1 - tlo) * lbar)
  work := fun _ _ _ => 0
  dc := dc
  bc := bc
  tlo := tlo
  thi := thi
  rule := r

/-- **The economy's own technology**: output and compute rent on the labour
market that clears at the levy on wages in force. -/
noncomputable def market (E : HEcon I κ J) : Tech where
  Y := fun τ C K => YM E K C τ
  rn := fun τ C K => rentM E K C τ

/-- The part of net wages that the cost of work leaves. -/
noncomputable def omE (E : HEcon I κ J) : ℝ := 1 / (1 + E.ψ)

variable {E : HEcon I κ J} {x0 : I → ℝ} {dc bc tlo thi lbar t g0 : ℝ}
  {r : VotingRulesOnMenu.VotingRule I}

/-- **Compute stays scarce at every node (PROVED).** Compute is scarce at the
start, nobody builds beyond next date's demand under the heaviest levy on
wages, and compute wears out fast enough (`Wears`). Then no vote equilibrium
on any finite tree reaches a node with more compute than it can use, whatever
the shocks, the closures and the votes. -/
theorem scarce_all {Nd : Type*} [Fintype Nd] [DecidableEq Nd] {V : VTree Nd I κ J} {M ch MM : ℝ}
    {ψ : Nd → ℝ} (H : HReg E) (hV : V.toVData = splitD E x0 dc bc tlo thi r lbar)
    (hL : V.lab = fun j _ => V.ℓ j) (h : VHypT V lbar M ch ψ) (g : Moves V (pw E) (omE E))
    (W : Wears E dc (thi * lbar) ((1 - tlo) * lbar) t g0) (hb1 : (1 - tlo) * lbar < Ls E)
    (hb0 : 0 ≤ (1 - tlo) * lbar)
    (h0 : capTot E.P ≤ (low E ((1 - tlo) * lbar)).D E.P.K0)
    (hsum : ∀ n, (∃ c, V.tr.par c = some n) →
      ∑ c ∈ univ.filter (fun c => V.tr.par c = some n), V.pr c = V.pr n)
    {z : Plan Nd} {a : I → Nd → ℝ} (hz : z ∈ ZBox V MM ch)
    (hv : VoteEqT (simV V (pw E) lbar) (omE E) V (hold ψ M) z a)
    (hr : ∀ n, Inner V n → ψ n ≤ z n 0 ∧ z n 0 ≤ M) (n : Nd) :
    cap V z n ≤ V.prod.D (kN V (hold ψ M) z n) := by
  obtain ⟨D', tr, lam, kap, pr, cl, lq, lab, lo, hi, rl, keep⟩ := V
  obtain rfl : D' = _ := hV
  obtain rfl : lab = fun j _ => (splitD E x0 dc bc tlo thi r lbar).ℓ j := hL
  set V : VTree Nd I κ J := ⟨splitD E x0 dc bc tlo thi r lbar, tr, lam, kap, pr, cl,
    lq, _, lo, hi, rl, keep⟩ with hVd
  set ρ := hold ψ M with hρ
  set S := simV V (pw E) lbar with hS
  have hδ : 0 ≤ 1 - E.P.δ := sub_nonneg.mpr h.reg.δ_le_one
  have ht1 : t ≤ 1 - E.P.δ := by
    have h1 := W.capital
    have h2 := mul_nonneg W.t_pos.le (mul_nonneg W.g0_pos.le hδ)
    linarith
  have hδ0 : 0 < 1 - E.P.δ := W.t_pos.trans_le ht1
  have hφ0 : 1 ≤ phi E ((1 - tlo) * lbar) 0 := (ph_facts h g le_rfl hb0).1
  -- claims brought in add up to capital
  have hin : ∀ n, ∑ j, ain (frame V fun j => crraUtility (V.σ j)) j (a j) n = kN V ρ z n := fun n => by
    show ∑ j, (match V.tr.par n with
      | none => V.x0 j * V.P.K0
      | some m => a j m) = kN V ρ z n
    unfold kN
    rcases hp : V.tr.par n with _ | m
    · show ∑ j, V.x0 j * V.P.K0 = V.P.K0
      rw [← sum_mul, h.x0_sum, one_mul]
    · show ∑ j, a j m = ρ m (z m 0)
      rw [hρ, hold_id hr ⟨n, hp⟩, hv.clear m]
  have hin0 : ∀ j n, 0 ≤ ain (frame V fun j => crraUtility (V.σ j)) j (a j) n := fun j n => by
    show 0 ≤ (match V.tr.par n with
      | none => V.x0 j * V.P.K0
      | some m => a j m)
    rcases V.tr.par n with _ | m
    · exact mul_nonneg (h.x0_nonneg j) h.reg.K0_pos.le
    · exact ((hv.best j).1 m).1
  have key : ∀ q n, V.tr.rank n = q → cap V z n ≤ V.prod.D (kN V ρ z n) := by
    intro q
    induction q with
    | zero =>
      intro n hn
      rcases hp : V.tr.par n with _ | m
      · unfold cap kN; rw [hp]; exact h0
      · have := V.tr.rank_par n m hp; omega
    | succ q ih =>
      intro n hn
      rcases hp : V.tr.par n with _ | m
      · unfold cap kN; rw [hp]; exact h0
      have hm := ih m (by have := V.tr.rank_par n m hp; omega)
      have hi : Inner V m := ⟨n, hp⟩
      by_contra hlt
      push Not at hlt
      have hKn := kN_pos h z n
      have hKm := kN_pos h z m
      have hCm := cap_pos h hz m
      set K' := kN V ρ z n with hK'
      set K := kN V ρ z m with hK
      set C := cap V z m with hC
      have hKr : ∀ c, V.tr.par c = some m → kN V ρ z c = ρ m (z m 0) := fun c hc => by
        unfold kN; rw [hc]
      have hK'e : K' = z m 0 := by rw [hK', hKr n hp, hρ, hold_id hr hi]
      -- too much old capacity
      have h1 : V.prod.D K' < (1 - dc) * C := by
        have e1 : cap V z n = capThT S V ρ z m (z m 3) := by
          have e2 : cap V z n = z m 1 := by unfold cap; rw [hp]
          rw [e2, hv.build m]; unfold capOutT; exact ite_eq_left hi
        have h2 := capThT_le h g hz hi (hz m).2.2.2
        rw [← hρ, ← hS, ← e1, ← hKr n hp] at h2
        rcases le_max_iff.mp h2 with h3 | h3
        · exact absurd h3 (not_le.mpr hlt)
        · exact hlt.trans_le h3
      -- so capital fell far
      have h2 : ¬ t * K ≤ K' := fun hh => by
        have h3 := h.mreg.D_mono (mul_pos W.t_pos hKm) hh
        have h4 : V.prod.D (t * K) = t ^ eD E * V.prod.D K :=
          CompleteLoopHoursLasts.low_scale H hb0 hb1 hKm W.t_pos
        have h5 := mul_le_mul_of_nonneg_right W.wear (h.mreg.D_pos hKm).le
        have h6 := mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr h.dc_lt_one.le : 0 ≤ 1 - dc)
        linarith
      apply h2
      -- a household whose claims fell at least as far
      obtain ⟨j, hx, hax⟩ : ∃ j, 0 < ain (frame V fun j => crraUtility (V.σ j)) j (a j) m ∧
          a j m * K ≤ ain (frame V fun j => crraUtility (V.σ j)) j (a j) m * K' := by
        by_contra hne
        push Not at hne
        obtain ⟨i, hi0⟩ : ∃ i, 0 < ain (frame V fun j => crraUtility (V.σ j)) i (a i) m := by
          by_contra hno
          push Not at hno
          have := sum_nonpos fun i (_ : i ∈ univ) => hno i
          rw [hin m] at this
          exact absurd hKm (not_lt.mpr this)
        have h3 : ∑ j, ain (frame V fun j => crraUtility (V.σ j)) j (a j) m * K'
            < ∑ j, a j m * K := by
          refine sum_lt_sum (fun j _ => ?_) ⟨i, mem_univ i, hne i hi0⟩
          rcases (hin0 j m).eq_or_lt with h4 | h4
          · rw [← h4, zero_mul]; exact mul_nonneg ((hv.best j).1 m).1 hKm.le
          · exact (hne j h4).le
        rw [← sum_mul, ← sum_mul, hin m, ← hv.clear m, ← hK'e] at h3
        linarith [mul_comm K K']
      set x := ain (frame V fun j => crraUtility (V.σ j)) j (a j) m with hxd
      push Not at h2
      have hroom : a j m < (1 - E.P.δ) * x := by
        have h3 : a j m * K < x * (t * K) := hax.trans_lt (mul_lt_mul_of_pos_left h2 hx)
        have h4 : a j m < x * t := lt_of_mul_lt_mul_right (by linarith) hKm.le
        nlinarith
      -- returns at the next nodes are at least `1 - δ`
      have hret : ∀ c, 1 - E.P.δ ≤ (numsT S (omE E) V ρ z).1 c := fun c => by
        have hKc := kN_pos h z c
        show _ ≤ capT S V ρ z c / kN V ρ z c
        rw [le_div_iff₀ hKc]
        have h3 := (incomes_low h g hz c).1
        have h4 := mul_nonneg (sub_nonneg.mpr h.cap_ok.le) (yT_low h g hz c).2.1.le
        exact (le_add_of_nonneg_left h4).trans h3
      have hc0 := (hv.best j).2.1
      have hσ0 := one_pos.trans (h.σ_gt_one j)
      have he := euler_numbers (T := frame V fun j => crraUtility (V.σ j)) hσ0 (h.σ_gt_one j).ne'
        (fun c => mul_pos (pow_pos (h.reg.β_pos j) _) (h.pr_pos c)) h.reg.δ_le_one (hv.best j)
        (n := m) (sub_pos.mpr hroom) fun _ => by
          show a j m + ((1 - E.P.δ) * x - a j m) ≤ (1 - E.P.δ) * x
          linarith
      obtain ⟨c, hc, hgr⟩ := child_growth (tr := V.tr) (p := V.pr) hσ0 (h.reg.β_pos j) hδ0 h.pr_pos
        hc0 (n := m) ⟨n, hp⟩ (hsum m ⟨n, hp⟩) (by
          refine le_trans (sum_le_sum fun c _ => ?_) he
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hret c)
            (Real.rpow_nonneg (hc0 c).le _)) (mul_pos (pow_pos (h.reg.β_pos j) _) (h.pr_pos c)).le)
      have hKc : kN V ρ z c = K' := by rw [hK', hKr c hc, hKr n hp]
      have hK'0 : 0 < K' := hKn
      have hYm := yN_pos h hz m
      obtain ⟨i1, i2, -, -, -⟩ := incomes_low h g hz m
      obtain ⟨l1, l2, -⟩ := yT_low h g hz m
      obtain ⟨-, -, -, i4, i5⟩ := incomes_low h g hz c
      obtain ⟨-, u2, u3⟩ := yT_low h g hz c
      rw [← hρ, hKc] at i4 u3
      refine claims_hold W (x := x) (a := a j m) (l := V.ℓ j)
        (R := (numsT S (omE E) V ρ z).1 m) (R' := (numsT S (omE E) V ρ z).1 c)
        (w := wgT S (omE E) V ρ z m) (w' := wgT S (omE E) V ρ z c) (om := omE E)
        (Y := yN V ρ z m) (Y' := yT S V ρ z c) hKm hx (h.ℓ_nonneg j) g.om_pos.le hYm hax ?_ ?_ ?_ i5
        ?_ (hδ.trans (hret c)) hδ (add_pos h.mreg.α_pos h.mreg.γ_pos) h.mreg.ω_pos.le ?_
      · show _ ≤ capT S V ρ z m / kN V ρ z m * K
        rw [div_mul_cancel₀ _ hKm.ne']
        have := mul_le_mul_of_nonneg_left l1 (sub_nonneg.mpr h.cap_ok.le)
        exact (add_le_add this le_rfl).trans i1
      · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l1
          (sub_nonneg.mpr h.wage_ok.le)) g.om_pos.le).trans i2
      · show capT S V ρ z c / kN V ρ z c * K' ≤ _
        rw [hKc, div_mul_cancel₀ _ hK'0.ne']
        exact i4
      · -- next date's output is at most what worn capacity can make
        have h3 := demand_top h.mreg (CompleteLoopHoursLasts.low_top H hb1) hK'0
        have h4 : 0 ≤ V.prod.γ * yN V ρ z m - V.prod.uc * C := by
          have h5 := (rnN_bounds h hz m).1
          have h6 : rnN V ρ z m = _ := h.mreg.rn_eq hCm hKm
          rw [← hρ, h6, min_eq_right hm] at h5
          exact h5
        have h7 := mul_lt_mul_of_pos_left h1 h.mreg.uc_pos
        have h8 : 0 ≤ 1 - dc := sub_nonneg.mpr h.dc_lt_one.le
        have h9 := mul_le_mul_of_nonneg_left h4 h8
        have h10 : V.prod.γ * V.prod.top K' ≤ V.prod.γ * ((1 - dc) * yN V ρ z m) := by
          have : V.prod.uc * V.prod.D K' = V.prod.γ * V.prod.top K' := h3
          linarith
        have h11 := le_of_mul_le_mul_left h10 h.mreg.γ_pos
        have h12 := mul_le_mul_of_nonneg_left h11 (zero_le_one.trans hφ0)
        calc yT S V ρ z c ≤ phi E ((1 - tlo) * lbar) 0 * V.prod.top K' := u3
          _ ≤ _ := h12
          _ = _ := by ring
      · -- the household's own first-order condition
        have h3 : cN (frame V fun j => crraUtility (V.σ j)) (numsT S (omE E) V ρ z).1
            (numsT S (omE E) V ρ z).2 j (a j) m
            ≤ g0 * cN (frame V fun j => crraUtility (V.σ j)) (numsT S (omE E) V ρ z).1
              (numsT S (omE E) V ρ z).2 j (a j) c := by
          have h4 := mul_le_mul_of_nonneg_right (W.grow j) (hc0 m).le
          have h5 := mul_le_mul_of_nonneg_left hgr W.g0_pos.le
          have h6 : g0 * ((V.P.β j * (1 - E.P.δ)) ^ (1 / V.σ j)
              * cN (frame V fun j => crraUtility (V.σ j)) (numsT S (omE E) V ρ z).1
                (numsT S (omE E) V ρ z).2 j (a j) m)
            = (E.P.β j * (1 - E.P.δ)) ^ (1 / E.σ j) * g0
              * cN (frame V fun j => crraUtility (V.σ j)) (numsT S (omE E) V ρ z).1
                (numsT S (omE E) V ρ z).2 j (a j) m := by
            show g0 * ((E.P.β j * (1 - E.P.δ)) ^ (1 / E.σ j) * _) = _
            ring
          rw [h6] at h5
          linarith
        refine h3.trans (mul_le_mul_of_nonneg_left ?_ W.g0_pos.le)
        have h7 : ain (frame V fun j => crraUtility (V.σ j)) j (a j) c = a j m := by
          show (match V.tr.par c with
            | none => V.x0 j * V.P.K0
            | some m => a j m) = _
          rw [hc]
        have h8 := ((hv.best j).1 c).1
        unfold cN
        rw [h7]
        show _ + V.ℓ j * wgT S (omE E) V ρ z c - a j c ≤ _
        linarith
  exact key _ n rfl

/-! ## The theorem -/

/-- **The conditions of the votes with chosen hours, all on primitives.** Every
household can work or starts with some claims. Nothing here says that compute is scarce. -/
structure SplitCore (E : HEcon I κ J) (x0 : I → ℝ) (dc bc tlo thi : ℝ)
    (r : VotingRulesOnMenu.VotingRule I) (lbar : ℝ) : Prop where
  hreg : HReg E
  β_lt_one : ∀ j, E.P.β j < 1
  σ_gt_one : ∀ j, 1 < E.σ j
  δ_pos : 0 < E.P.δ
  δ_lt_one : E.P.δ < 1
  lbar_nonneg : 0 ≤ lbar
  tlo_nonneg : 0 ≤ tlo
  tlo_le : tlo ≤ thi
  thi_le_one : thi ≤ 1
  cap_ok : thi * lbar < E.P.α
  wage_ok : (1 - tlo) * lbar < 1 - E.P.α - E.P.γ
  x0_nonneg : ∀ j, 0 ≤ x0 j
  x0_sum : ∑ j, x0 j = 1
  /-- each household can work, or owns some claims at the start -/
  able : ∀ j, 0 < E.e j ∨ 0 < x0 j
  dc_nonneg : 0 ≤ dc
  dc_lt_one : dc < 1
  bc_pos : 0 < bc
  quota : 1 / 2 ≤ r.quota
  weights_cont : ∀ j, Continuous fun x => r.weights x j

/-- **The conditions of the theorem, all on primitives**: those of `SplitCore`,
compute is scarce at the start, and it wears out fast enough next to capital. -/
structure SplitBase (E : HEcon I κ J) (x0 : I → ℝ) (dc bc tlo thi : ℝ)
    (r : VotingRulesOnMenu.VotingRule I) (lbar t g0 : ℝ) : Prop
    extends SplitCore E x0 dc bc tlo thi r lbar where
  /-- compute is scarce at the start, even with the whole levy on wages -/
  start : capTot E.P ≤ demS E E.P.K0 ((1 - tlo) * lbar)
  wears : Wears E dc (thi * lbar) ((1 - tlo) * lbar) t g0

theorem SplitCore.tau0 (b : SplitCore E x0 dc bc tlo thi r lbar) : 0 ≤ (1 - tlo) * lbar :=
  mul_nonneg (sub_nonneg.mpr (b.tlo_le.trans b.thi_le_one)) b.lbar_nonneg

theorem SplitCore.base (b : SplitCore E x0 dc bc tlo thi r lbar) :
    Base (splitD E x0 dc bc tlo thi r lbar) lbar where
  reg := b.hreg.reg
  mreg := CompleteLoopHoursLasts.low_reg b.hreg b.wage_ok
  top := CompleteLoopHoursLasts.low_top b.hreg b.wage_ok
  β_lt_one := b.β_lt_one
  σ_gt_one := b.σ_gt_one
  ℓ_nonneg := ell_nonneg b.hreg
  ℓ_sum := ell_sum b.hreg
  δ_pos := b.δ_pos
  δ_lt_one := b.δ_lt_one
  lbar_nonneg := b.lbar_nonneg
  tlo_nonneg := b.tlo_nonneg
  tlo_le := b.tlo_le
  thi_le_one := b.thi_le_one
  cap_ok := b.cap_ok
  wage_ok := b.wage_ok

/-- The conditions of the other votes' economy hold for this one. -/
theorem SplitCore.voteBase (b : SplitCore E x0 dc bc tlo thi r lbar) :
    CompleteLoopVoteTreeRange.VoteBase (splitD E x0 dc bc tlo thi r lbar) lbar :=
  { b.base with
    x0_nonneg := b.x0_nonneg
    able := fun j => (b.able j).imp_left fun hj => div_pos (eff_pos b.hreg hj) (Th_pos b.hreg)
    x0_sum := b.x0_sum
    work_nonneg := fun _ _ _ _ _ => le_rfl
    work_sum := fun C K _ _ => by
      show ∑ _j : I, (0 : ℝ)
        = (1 - E.P.α - E.P.γ - (1 - E.P.α - E.P.γ)) * (low E ((1 - tlo) * lbar)).Y C K
      rw [sub_self, zero_mul, sum_const_zero]
    dc_nonneg := b.dc_nonneg
    dc_lt_one := b.dc_lt_one
    bc_pos := b.bc_pos
    quota := b.quota
    weights_cont := b.weights_cont }

/-- **A vote equilibrium at the proof's technology, with its slopes (PROVED).**
The band for capital and the floor and the top for capacity serve every finite
tree. Compute need not be scarce here. -/
theorem sim_slopes [Nonempty I] (b : SplitCore E x0 dc bc tlo thi r lbar) (k : ℕ) :
    ∃ m0 M c ch, 0 < m0 ∧ m0 ≤ E.P.K0 ∧ E.P.K0 ≤ M ∧ 0 < c ∧ c ≤ capTot E.P ∧
      ∀ (Nd : Type w) [Fintype Nd] [DecidableEq Nd] [Nonempty Nd] (V : VTree Nd I κ J),
        V.toVData = splitD E x0 dc bc tlo thi r lbar → V.cl = (fun _ => c) →
        TreeOK V.tr V.lam V.kap V.pr lbar k →
        VHypT V lbar M ch (fun _ => m0) ∧ Moves V (pw E) (omE E) ∧ ∃ MM z a, z ∈ ZBox V MM ch ∧
          VoteEqT (simV V (pw E) lbar) (omE E) V (hold (fun _ => m0) M) z a ∧
          SlopesT (simV V (pw E) lbar) (pw E) (omE E) lbar V (hold (fun _ => m0) M) z a ∧
          ∀ n, Inner V n → m0 ≤ z n 0 ∧ z n 0 ≤ M := by
  set D := splitD E x0 dc bc tlo thi r lbar with hDd
  have B := b.base
  have hτ0 := b.tau0
  have hτ1 : (1 - tlo) * lbar < Ls E := b.wage_ok
  have hψ := b.hreg.ψ_pos
  have hd : 0 < 1 - E.P.δ := by linarith [b.δ_lt_one]
  have hs := pow_pos hd k
  have hs1 : (1 - E.P.δ) ^ k ≤ 1 := pow_le_one₀ hd.le (by linarith [b.δ_pos])
  have hK0 := B.reg.K0_pos
  have hD0 := B.mreg.D_pos hK0
  have hct := capTot_pos B.reg
  obtain ⟨q0, h1, h2, hq⟩ :=
    CompleteLoopVoteTreeChain.floor_share B.mreg b.dc_nonneg b.dc_lt_one b.bc_pos
  set q := min q0 (capTot D.P / D.prod.D D.P.K0) with hqd
  have hq0 : 0 < q := lt_min h1 (div_pos hct hD0)
  have hsh : D.prod.α + D.prod.γ + D.prod.ω = 1 := by
    show E.P.α + E.P.γ + (1 - E.P.α - E.P.γ) = 1; ring
  have hp := CompleteLoopHoursScarce.pw_pos b.hreg
  have hom : 0 < omE E := one_div_pos.mpr (by linarith)
  have hom1 : omE E ≤ 1 := by unfold omE; rw [div_le_one (by linarith)]; linarith
  obtain ⟨m, M, h3, h4, h5, hr⟩ := rangeT.{w} B hsh hp hom hom1 hq0 ((min_le_left _ _).trans h2) k
  set m0 := m * (1 - E.P.δ) ^ k with hm0
  have hm : 0 < m0 := mul_pos h3 hs
  have hmK : m0 ≤ E.P.K0 := (mul_le_of_le_one_right h3.le hs1).trans h4
  have hDm := B.mreg.D_pos hm
  set c := q * D.prod.D m0 with hc
  have hc0 : 0 < c := mul_pos hq0 hDm
  have hcq : c ≤ q0 * D.prod.D m0 := mul_le_mul_of_nonneg_right (min_le_left _ _) hDm.le
  obtain ⟨hcD, hrent⟩ := hq m0 hm c hc0 hcq
  have hcT : c ≤ capTot E.P := by
    have h6 := mul_le_mul_of_nonneg_left (B.mreg.D_mono hm hmK) hq0.le
    have h7 := mul_le_mul_of_nonneg_right (min_le_right q0 (capTot D.P / D.prod.D D.P.K0)) hD0.le
    rw [div_mul_cancel₀ _ hD0.ne'] at h7
    exact h6.trans h7
  refine ⟨m0, M, c, max (capTot D.P) (D.prod.D M), hm, hmK, h5, hc0, hcT, fun Nd _ _ _ V hV hcl T => ?_⟩
  obtain ⟨D', tr, lam, kap, pr, cl, lq, lab, lo, hi, rl, keep⟩ := V
  obtain rfl : D' = _ := hV
  set V : VTree Nd I κ J := ⟨D, tr, lam, kap, pr, cl,
    lq, lab, lo, hi, rl, keep⟩ with hVd
  replace hcl : V.cl = fun _ => c := hcl
  have h : VHypT V lbar M (max (capTot V.P) (V.prod.D M)) (fun _ => m0) :=
    { reg := B.reg
      mreg := B.mreg
      x0_nonneg := b.x0_nonneg
      x0_sum := b.x0_sum
      work_nonneg := fun _ _ _ _ _ => le_rfl
      work_sum := fun C K _ _ => by
        show ∑ _j : I, (0 : ℝ) = (1 - D.prod.α - D.prod.γ - D.prod.ω) * _
        rw [show 1 - D.prod.α - D.prod.γ - D.prod.ω = 0 by linarith, zero_mul, sum_const_zero]
      σ_gt_one := b.σ_gt_one
      ℓ_nonneg := B.ℓ_nonneg
      able := fun j => (b.able j).imp
        (fun hj => div_pos (eff_pos b.hreg hj) (Th_pos b.hreg)) fun hj => ⟨hj, b.δ_lt_one⟩
      ℓ_sum := B.ℓ_sum
      δ_nonneg := b.δ_pos.le
      lam_nonneg := T.lam_nonneg
      lam_le := T.lam_le
      kap_open := T.open_or
      pr_pos := T.pr_pos
      dc_nonneg := b.dc_nonneg
      dc_lt_one := b.dc_lt_one
      bc_pos := b.bc_pos
      tlo_nonneg := b.tlo_nonneg
      tlo_le := b.tlo_le
      thi_le_one := b.thi_le_one
      cap_ok := b.cap_ok
      wage_ok := b.wage_ok
      quota := b.quota
      weights_cont := b.weights_cont
      K0_le := h5
      ψ_pos := fun _ => hm
      ψ_le := fun _ => hmK.trans h5
      le_ch := le_max_left _ _
      demand_ch := le_max_right _ _
      cl_pos := fun n => by rw [hcl]; exact hc0
      cl_le := fun n => by rw [hcl]; exact hcT.trans (le_max_left _ _)
      cl_demand := fun n => by rw [hcl]; exact hcD
      floor_rent := fun n C K hC _ hK _ => by
        rw [hcl]
        refine hrent C K ?_ ?_
        · refine le_trans ?_ hC
          unfold cFl
          rcases V.tr.par n with _ | i
          · exact hcT
          · show c ≤ V.cl i
            rw [hcl]
        · refine le_trans ?_ hK
          unfold kFl
          rcases V.tr.par n with _ | i
          · exact hmK
          · exact le_rfl }
  have g : Moves V (pw E) (omE E) := ⟨hsh, hp, hom, hom1⟩
  obtain ⟨MM, z, a, hz, hv, hs'⟩ := heldT_slopes h g
  have hrg := hr m h3 le_rfl Nd V _ MM z a rfl h T.rows T.pr_sum hcT (fun n => by rw [hcl]; exact le_rfl) hz hv
  exact ⟨h, g, MM, z, a, hz, hv, hs', hrg⟩

/-- **A vote equilibrium at the proof's technology (PROVED)**, with capital in
its range on every finite tree. Compute need not be scarce here. -/
theorem sim_votes [Nonempty I] (b : SplitCore E x0 dc bc tlo thi r lbar) (k : ℕ) :
    ∃ m0 M c, 0 < m0 ∧ m0 ≤ E.P.K0 ∧ E.P.K0 ≤ M ∧ 0 < c ∧
      ∀ (Nd : Type w) [Fintype Nd] [DecidableEq Nd] [Nonempty Nd] (V : VTree Nd I κ J),
        V.toVData = splitD E x0 dc bc tlo thi r lbar → V.cl = (fun _ => c) →
        TreeOK V.tr V.lam V.kap V.pr lbar k →
        ∃ ch MM z a, VHypT V lbar M ch (fun _ => m0) ∧ Moves V (pw E) (omE E) ∧ z ∈ ZBox V MM ch ∧
          VoteEqT (simV V (pw E) lbar) (omE E) V (hold (fun _ => m0) M) z a ∧
          ∀ n, Inner V n → m0 ≤ z n 0 ∧ z n 0 ≤ M := by
  obtain ⟨m0, M, c, ch, h1, h2, h3, h4, -, hall⟩ := sim_slopes.{w} b k
  refine ⟨m0, M, c, h1, h2, h3, h4, fun Nd _ _ _ V hV hcl T => ?_⟩
  obtain ⟨h, g, MM, z, a, hz, hv, -, hrg⟩ := hall Nd V hV hcl T
  exact ⟨ch, MM, z, a, h, g, hz, hv, hrg⟩

/-- **Votes that move hours, on every finite tree, from primitives (PROVED).**
Under `SplitBase` and a bound `k` on closures in a row, one floor and one top
for capital and one floor for capacity serve every finite tree. On each there
are plans, capital, capacity, splits and investment that form a vote
equilibrium of the economy itself: at every split a voter compares, output and
rent are those of the labour market that clears at that split. Compute is
scarce at every node. No range and no scarcity is assumed. -/
theorem split_votes_on_every_tree [Nonempty I] (b : SplitBase E x0 dc bc tlo thi r lbar t g0)
    (k : ℕ) :
    ∃ m0 M c, 0 < m0 ∧ m0 ≤ E.P.K0 ∧ E.P.K0 ≤ M ∧ 0 < c ∧
      ∀ (Nd : Type w) [Fintype Nd] [DecidableEq Nd] [Nonempty Nd] (V : VTree Nd I κ J),
        V.toVData = splitD E x0 dc bc tlo thi r lbar → V.lab = (fun j _ => V.ℓ j) → V.cl = (fun _ => c) →
        TreeOK V.tr V.lam V.kap V.pr lbar k →
        ∃ z a, VoteEqT (market E) (omE E) V plain z a ∧
          (∀ n, Inner V n → m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
          ∀ n, 0 < kN V plain z n ∧ 0 < cap V z n ∧
            cap V z n ≤ demS E (kN V plain z n) ((1 - tlo) * lbar) := by
  have hτ0 := b.tau0
  have hτ1 : (1 - tlo) * lbar < Ls E := b.wage_ok
  have hK0 := b.hreg.reg.K0_pos
  obtain ⟨m0, M, c, h1, h2, h3, h4, hall⟩ := sim_votes.{w} b.toSplitCore k
  refine ⟨m0, M, c, h1, h2, h3, h4, fun Nd _ _ _ V hV hL hcl T => ?_⟩
  obtain ⟨ch, MM, z, a, h, g, hz, hv, hrg⟩ := hall Nd V hV hcl T
  obtain ⟨D', tr, lam, kap, pr, cl, lq, lab, lo, hi, rl, keep⟩ := V
  obtain rfl : D' = _ := hV
  set V : VTree Nd I κ J := ⟨splitD E x0 dc bc tlo thi r lbar, tr, lam, kap, pr, cl,
    lq, lab, lo, hi, rl, keep⟩ with hVd
  have hst : capTot E.P ≤ (low E ((1 - tlo) * lbar)).D E.P.K0 :=
    b.start.trans (CompleteLoopHoursLasts.low_D b.hreg hτ0 hτ1 hK0).ge
  have hsc := scarce_all b.hreg rfl hL h g b.wears hτ1 hτ0 hst T.pr_sum hz hv hrg
  have hk := kN_plain hrg
  have hK : ∀ n, 0 < kN V plain z n := fun n => by rw [← hk]; exact kN_pos h z n
  have hsc' : ∀ n, cap V z n ≤ V.prod.D (kN V plain z n) := fun n => by rw [← hk]; exact hsc n
  have hτm : ∀ n, ∀ s ∈ Set.Icc tlo thi, 0 ≤ (1 - s) * V.lam n ∧
      (1 - s) * V.lam n ≤ (1 - tlo) * lbar := fun n s hs' =>
    ⟨mul_nonneg (sub_nonneg.mpr (hs'.2.trans b.thi_le_one)) (T.lam_nonneg n),
      mul_le_mul (by linarith [hs'.1]) (T.lam_le n) (T.lam_nonneg n)
        (by linarith [b.tlo_le, b.thi_le_one])⟩
  refine ⟨z, a, voteEqT_congr (T := simV V (pw E) lbar) (ρ := hold (fun _ => m0) M) hk
    (fun n hn => hold_id hrg hn) (fun n s hs' => ?_) (fun n i hi θ hθ => ?_) hv, hrg,
    fun n => ⟨hK n, cap_pos h hz n, ?_⟩⟩
  · obtain ⟨t0, t1⟩ := hτm n s (V.wide hs')
    exact ⟨(CompleteLoopHoursLasts.YM_low b.hreg hτ0 hτ1 (hK n) (cap_pos h hz n) (hsc' n) t0 t1).symm,
      (CompleteLoopHoursLasts.rentM_low b.hreg hτ0 hτ1 (hK n) (cap_pos h hz n) (hsc' n) t0 t1).symm⟩
  · obtain ⟨t0, t1⟩ := hτm i _ (V.wide (hz i).2.2.1)
    have hin : Inner V n := ⟨i, hi⟩
    have hKe : kN V (hold (fun _ => m0) M) z i = hold (fun _ => m0) M n (z n 0) := by
      unfold kN; rw [hi]
    -- old capacity alone fits next date's demand
    have hold' : (1 - V.dc) * cap V z n ≤ V.prod.D (kN V plain z i) := by
      have e1 : cap V z i = capThT (simV V (pw E) lbar) V (hold (fun _ => m0) M) z n (z n 3) := by
        have e2 : cap V z i = z n 1 := by unfold cap; rw [hi]
        rw [e2, hv.build n]; unfold capOutT; exact ite_eq_left hin
      have h6 := div_nonneg (spT_bounds h g hz n (hz n).2.2.2).1 h.bc_pos.le
      have h7 := hsc' i
      rw [e1] at h7
      unfold capThT at h7
      linarith
    have hCθ : capThT (simV V (pw E) lbar) V (hold (fun _ => m0) M) z n θ
        ≤ V.prod.D (kN V plain z i) := by
      refine (capThT_le h g hz hin hθ).trans (max_le ?_ hold')
      exact (congrArg V.prod.D (hKe.symm.trans (congrFun hk i))).le
    exact ⟨(CompleteLoopHoursLasts.YM_low b.hreg hτ0 hτ1 (hK i) (capThT_pos h g hz hθ) hCθ t0 t1).symm,
      (CompleteLoopHoursLasts.rentM_low b.hreg hτ0 hτ1 (hK i) (capThT_pos h g hz hθ) hCθ t0 t1).symm⟩
  · exact (hsc' n).trans (CompleteLoopHoursLasts.low_D b.hreg hτ0 hτ1 (hK n)).le

end Hours

end CompleteLoopHoursVoteTree

#print axioms CompleteLoopHoursVoteTree.ph_facts
#print axioms CompleteLoopHoursVoteTree.tau_mem
#print axioms CompleteLoopHoursVoteTree.phN
#print axioms CompleteLoopHoursVoteTree.yT_low
#print axioms CompleteLoopHoursVoteTree.rT_bounds
#print axioms CompleteLoopHoursVoteTree.base_le_topT
#print axioms CompleteLoopHoursVoteTree.spT_bounds
#print axioms CompleteLoopHoursVoteTree.capThT_le
#print axioms CompleteLoopHoursVoteTree.capThT_pos
#print axioms CompleteLoopHoursVoteTree.capOutT_mem
#print axioms CompleteLoopHoursVoteTree.capThT_dem
#print axioms CompleteLoopHoursVoteTree.incomes_low
#print axioms CompleteLoopHoursVoteTree.full_pos
#print axioms CompleteLoopHoursVoteTree.numsT_mem
#print axioms CompleteLoopHoursVoteTree.houseT
#print axioms CompleteLoopHoursVoteTree.splitT_sign
#print axioms CompleteLoopHoursVoteTree.incT_le_of
#print axioms CompleteLoopHoursVoteTree.gainsT_pos
#print axioms CompleteLoopHoursVoteTree.xN_nonnegT
#print axioms CompleteLoopHoursVoteTree.muT_pos
#print axioms CompleteLoopHoursVoteTree.splitT_gain
#print axioms CompleteLoopHoursVoteTree.investT_gain
#print axioms CompleteLoopHoursVoteTree.voteEqT_of_slopes
#print axioms CompleteLoopHoursVoteTree.tauN_cont
#print axioms CompleteLoopHoursVoteTree.ph_cont
#print axioms CompleteLoopHoursVoteTree.yT_cont
#print axioms CompleteLoopHoursVoteTree.rT_cont
#print axioms CompleteLoopHoursVoteTree.topT_cont
#print axioms CompleteLoopHoursVoteTree.iT_cont
#print axioms CompleteLoopHoursVoteTree.capOutT_cont
#print axioms CompleteLoopHoursVoteTree.numsT_cont
#print axioms CompleteLoopHoursVoteTree.mIncT_cont
#print axioms CompleteLoopHoursVoteTree.muT_cont
#print axioms CompleteLoopHoursVoteTree.dSplitT_cont
#print axioms CompleteLoopHoursVoteTree.dInvT_cont
#print axioms CompleteLoopHoursVoteTree.heldT_workers
#print axioms CompleteLoopHoursVoteTree.mixT_floor
#print axioms CompleteLoopHoursVoteTree.heldT_slopes
#print axioms CompleteLoopHoursVoteTree.heldT_exists
#print axioms CompleteLoopHoursVoteTree.fullT_prim
#print axioms CompleteLoopHoursVoteTree.rangeT
#print axioms CompleteLoopHoursVoteTree.voteEqT_congr
#print axioms CompleteLoopHoursVoteTree.scarce_all
#print axioms CompleteLoopHoursVoteTree.SplitCore.tau0
#print axioms CompleteLoopHoursVoteTree.SplitCore.base
#print axioms CompleteLoopHoursVoteTree.SplitCore.voteBase
#print axioms CompleteLoopHoursVoteTree.sim_slopes
#print axioms CompleteLoopHoursVoteTree.sim_votes
#print axioms CompleteLoopHoursVoteTree.split_votes_on_every_tree
