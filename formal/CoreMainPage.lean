/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreOneEconomy

/-!
# The main theorem on one page, with every condition named

`CoreOneEconomy.one_economy` joins named stocks, steady growth and people
born and dying in families in one equilibrium with no last date. Two things
were hard to read from its statement. The conditions on the economy are
carried in the bundle `VoteBase`, unnamed. And the conclusion carries the
bands on capital and capacity and the parts of `OneEconomy` inside
structures, so a reader cannot see who receives what without unfolding.

This file states the same theorem with both opened up. It proves nothing
new about the economy: the proof is `one_economy` itself, read field by
field. Its use is that the statement below is the whole claim, on one page.

## PROVED

- `vote_base_named`: `VoteBase D lbar` is exactly the list of conditions
  below, no more. Regular primitives and market, patience below one,
  curvature above one, labour parts adding to one, wear between zero and
  one, the levy cap, the ballot inside `[0, 1]`, capital and labour each
  keeping something at the largest levy, first claims nonnegative, adding
  to one, and every household starting with labour or claims, the cost of
  work nonnegative and adding up, capacity wearing at a rate in `[0, 1)`,
  a positive floor on capacity, a quota of at least one half, and voting
  weights that move continuously.
- `main_one_page`: the one-economy theorem with those conditions named in
  the hypothesis and every part of the conclusion named: the institution
  closes (`Complete`), the growing equilibrium in levels (`GrowEq`),
  capital between `m0 * (Γ * H) ^ t` and `M * (Γ * H) ^ t` and capacity
  between `cT * (Γ * H) ^ t` and `ch * (Γ * H) ^ t` at every node, and for
  any people born and dying in families: every stock owned in full by the
  living at every node (`StocksAt`, whose fields name the owners, the
  receivers of new claims, the budgets and every use of output), each
  family's plan catching up with every plan it can pay for, and no
  decisive group of living people gaining from another split or another
  investment. `FamilyLoop` holds for the same people.
- The yearly witness is `CoreOneEconomy.one_economy_witness`; it drops the
  bands, so it is not a witness for this page. A witness keeping the bands
  is still to be written.

## NEGATIVE

- Dropping the condition that every family always has a living member
  breaks the conclusion: `CoreOneEconomy.stock_without_heir_NEGATIVE`
  shows the claims of the living then fall short on every stock. That is
  the NEGATIVE for this page; it is not reproved here.

## Limits: what one theorem does not yet join

- Unlike baskets of goods (`CoreGoods`), stocks wearing at unlike rates
  (`CoreWear`), a shock damaging one stock (`CoreHits`), people joining
  with no family (`CoreNewcomers`), chosen hours
  (`CompleteLoopHoursVoteJoin`), lasting jumps in costs
  (`CompleteLoopRepairLasting`) and rules people choose
  (`CompleteLoopConstitution`) are each proved beside this economy, not
  inside it. One theorem joining all of them is **OPEN**. The limits of
  `CoreOneEconomy` stay: one rate of wear, first stocks in the best
  proportions, steady given growth, fixed hours, everybody born into a
  family that always has a living member.
-/

namespace CoreMainPage

open Finset Filter
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk
  CompleteLoopRepairTree CompleteLoopRepairLedger CompleteLoopRepairInfinite CompleteLoopNodeRange
  CompleteLoopVoteTreeHouse CompleteLoopVoteMarket CompleteLoopVoteEconomy CompleteLoopVoteTree
  CompleteLoopVoteTreeRange CompleteLoopVoteTight CompleteLoopVoteNode CompleteLoopVoteTreeChain
  CompleteLoopVoteTreeCut CompleteLoopVoteTreeJoin CrraGeneralSigma CoreFirms CoreGrowth
  CoreOneEconomy
open CoreSectors (Net NetReg lam sα sω netD)
open CoreFamilies (People PeopleOK FamilyLoop)

universe u

variable {S : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- **`VoteBase`, named field by field (PROVED).** The bundle is exactly
these conditions. -/
theorem vote_base_named {D : VData I κ J} {lbar : ℝ} (b : VoteBase D lbar) :
    Regular D.P ∧ MktReg D.prod ∧ TopReg D.prod ∧ (∀ j, D.P.β j < 1) ∧
    (∀ j, 1 < D.σ j) ∧ (∀ j, 0 ≤ D.ℓ j) ∧ ∑ j, D.ℓ j = 1 ∧ 0 < D.P.δ ∧
    D.P.δ < 1 ∧ 0 ≤ lbar ∧ 0 ≤ D.tlo ∧ D.tlo ≤ D.thi ∧ D.thi ≤ 1 ∧
    D.thi * lbar < D.prod.α ∧ (1 - D.tlo) * lbar < D.prod.ω ∧
    (∀ j, 0 ≤ D.x0 j) ∧ (∀ j, 0 < D.ℓ j ∨ 0 < D.x0 j) ∧ ∑ j, D.x0 j = 1 ∧
    (∀ j C K, 0 < C → 0 < K → 0 ≤ D.work j C K) ∧
    (∀ C K, 0 < C → 0 < K →
      ∑ j, D.work j C K = (1 - D.prod.α - D.prod.γ - D.prod.ω) * D.prod.Y C K) ∧
    0 ≤ D.dc ∧ D.dc < 1 ∧ 0 < D.bc ∧ 1 / 2 ≤ D.rule.quota ∧
    ∀ j, Continuous fun x => D.rule.weights x j :=
  ⟨b.reg, b.mreg, b.top, b.β_lt_one, b.σ_gt_one, b.ℓ_nonneg, b.ℓ_sum, b.δ_pos,
    b.δ_lt_one, b.lbar_nonneg, b.tlo_nonneg, b.tlo_le, b.thi_le_one, b.cap_ok,
    b.wage_ok, b.x0_nonneg, b.able, b.x0_sum, b.work_nonneg, b.work_sum,
    b.dc_nonneg, b.dc_lt_one, b.bc_pos, b.quota, b.weights_cont⟩

/-- **The main theorem on one page (PROVED).** One equilibrium with no last
date: named stocks owned by living people, steady growth, families with
births and deaths, an institution with a levy, financing that closes after
a failed repair, and votes by claims on the split and on investment. Every
condition is the named list of `vote_base_named` together with the network,
growth and levy conditions below; every part of the conclusion is named,
including the bands and who owns, receives and pays at every node. -/
theorem main_one_page {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G] [Fintype S]
    [DecidableEq S] [Nonempty S] [Nonempty I] [DecidableEq J] {N : Net G} (r : NetReg N)
    (hl : ∀ g, 0 < lam N g) {D : VData I κ J} {lbar u : ℝ} (b : VoteBase D lbar)
    (hc : D.thi * lbar < sα N) (hw : (1 - D.tlo) * lbar < sω N) {Γ H : ℝ} {w : I → ℝ}
    (hok : GrowOK (grown N D Γ H w)) (hrule : ∀ x j, D.rule.weights x j = x j)
    (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) * (w j * H ^ (D.σ j - 1)) < 1)
    {e : S → Disturbance} {x0 : InstitutionalState} {f : LevyRule S} {P : List S → S → ℝ}
    {k : ℕ} (hu : 0 ≤ u) (hx0 : InstitutionalViability x0) (hP : ∀ h s, 0 < P h s)
    (hP1 : ∀ h, ∑ s, P h s = 1) (hlev : ∀ n : IHist S, (levyAt e x0 f (ihl n) : ℝ) * u ≤ lbar)
    (hrow : ∀ n, row (itree S) (fun n => switchAt e x0 f (ihl n)) n ≤ k) :
    ∃ (m0 M cT ch : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ), 0 < m0 ∧ 0 < cT ∧
      Complete e x0 f P (grown N D Γ H w).det u cT z a ∧
      GrowEq (grown N D Γ H w) (fun n => levyAt e x0 f (ihl n) * u)
        (fun n => switchAt e x0 f (ihl n)) (fun n => histProb P (ihl n)) cT
        (levZ (grown N D Γ H w) z) (levA (grown N D Γ H w) a) ∧
      (∀ n, m0 * (Γ * H) ^ n.1 ≤ levZ (grown N D Γ H w) z n 0 ∧
        levZ (grown N D Γ H w) z n 0 ≤ M * (Γ * H) ^ n.1) ∧
      (∀ n, cT * (Γ * H) ^ n.1 ≤ levZ (grown N D Γ H w) z n 1 ∧
        levZ (grown N D Γ H w) z n 1 ≤ ch * (Γ * H) ^ n.1) ∧
      ∀ (L : Type) (Q : People S I L), PeopleOK Q →
        (∀ n, StocksAt N Q (grown N D Γ H w) (fun n => levyAt e x0 f (ihl n) * u)
          (fun n => switchAt e x0 f (ihl n)) cT (levZ (grown N D Γ H w) z)
          (levA (grown N D Γ H w) a) n) ∧
        (∀ j b' x, PaysQ Q (grown N D Γ H w) (fun n => levyAt e x0 f (ihl n) * u)
            (fun n => switchAt e x0 f (ihl n)) cT (levZ (grown N D Γ H w) z)
            (yL (grown N D Γ H w) (fun n => levyAt e x0 f (ihl n) * u)
              (levZ (grown N D Γ H w) z)) j b' x → ∀ ε > 0, ∀ᶠ T in atTop,
            valQ Q (grown N D Γ H w) (fun n => histProb P (ihl n)) j x T
              ≤ valQ Q (grown N D Γ H w) (fun n => histProb P (ihl n)) j
                (fun h n => eatsP Q (grown N D Γ H w) (fun n => levyAt e x0 f (ihl n) * u)
                  cT (levZ (grown N D Γ H w) z) (levA (grown N D Γ H w) a) n h) T + ε) ∧
        (∀ n, ∀ τ ∈ Set.Icc (grown N D Γ H w).D.tlo (grown N D Γ H w).D.thi,
          ¬ MovesQ Q (grown N D Γ H w) (fun n => levyAt e x0 f (ihl n) * u)
            (fun n => switchAt e x0 f (ihl n)) (fun n => histProb P (ihl n)) cT
            (levZ (grown N D Γ H w) z) (levA (grown N D Γ H w) a) n
            (ySplitL (grown N D Γ H w) (fun n => levyAt e x0 f (ihl n) * u)
              (levZ (grown N D Γ H w) z) (levA (grown N D Γ H w) a) n τ)) ∧
        (∀ n, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
          ¬ MovesQ Q (grown N D Γ H w) (fun n => levyAt e x0 f (ihl n) * u)
            (fun n => switchAt e x0 f (ihl n)) (fun n => histProb P (ihl n)) cT
            (levZ (grown N D Γ H w) z) (levA (grown N D Γ H w) a) n
            (yInvL (grown N D Γ H w) (fun n => levyAt e x0 f (ihl n) * u) cT
              (levZ (grown N D Γ H w) z) (levA (grown N D Γ H w) a) n θ)) ∧
        FamilyLoop Q (onTree e x0 f P (grown N D Γ H w).det u) cT z a := by
  obtain ⟨m0, M, cT, ch, z, a, h1, h2, h3, h4, h5, h6, h7⟩ :=
    one_economy r hl b hc hw hok hrule hj hu hx0 hP hP1 hlev hrow
  refine ⟨m0, M, cT, ch, z, a, h1, h2, h3, h4, h5, h6, fun L Q hQ => ?_⟩
  obtain ⟨h8, h9⟩ := h7 L Q hQ
  exact ⟨h8.node, h8.best, h8.split_unbeaten, h8.invest_unbeaten, h9⟩

end CoreMainPage

#print axioms CoreMainPage.vote_base_named
#print axioms CoreMainPage.main_one_page
