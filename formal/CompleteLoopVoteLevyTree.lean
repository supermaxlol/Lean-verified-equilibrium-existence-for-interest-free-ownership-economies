/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteLevyHours
import CompleteLoopVoteTreeHours

/-!
# Votes on the tree when labour's levy part is collected on wages

**Status: PARTIAL / OPEN.** It introduces
split-dependent production and work data: at a node with total levy `lam`
and voted capital share `s`, the wage levy rate is `tau lam s = (1 - s) * lam`
and output, rent, hours, work cost and incomes are recomputed at that rate,
reusing `CompleteLoopVoteLevyHours`. It does not yet prove finite-tree or
infinite-horizon existence. The exact remaining obligations are listed at
the end of this header.

## What is defined here

- `mktAt G τ`: production at chosen hours with wage levy rate `τ`, the
  `τ`-generalisation of `hoursMkt` (which is the case `τ = 0`).
- `SData` / `STree`: voting data whose production and work cost take the
  node's levy and split as arguments, replacing the fixed `VData.prod`
  and `VData.work`.
- `yS`, `rnS`, `hoursS`, `workS`, `capIS`, `wgS`, `numsS`: node output,
  rent, hours, work cost, capital income, net wages and household numbers,
  all recomputed at `tau (lam n) (z n 2)`.
- `ySplitS`: the split counterfactual. Changing the split at node `n`
  recomputes output, rent, hours and incomes at the new rate. This is the
  point where the old `ySplit` only redivided a fixed levy amount.
- `MovesS`: a coalition carries a change under the recomputed incomes.
  Vote equilibrium existence is not proved here.

## Remaining obligations before existence can be claimed

1. `mktAt_reg`: `MktReg (mktAt G τ)` for `0 ≤ τ < 1 - α - γ`, by the
   `hoursMkt_reg` proof with `1 - α - γ - τ` in place of `1 - α - γ`.
2. `mktAt_out` / `mktAt_rent`: `(mktAt G τ).Y C K = YM G K C τ` and the
   rent analogue, generalising `hours_out` / `hours_rent`.
3. Range: capital and capacity floors uniform in the split, using
   monotonicity of output in `s` (`split_market_moves`) so the worst
   split `tlo` (largest wage rate) bounds every node.
4. Household optimality at split-dependent wages: `hours_best` with
   `wageN` read at `tau (lam n) (z n 2)` and no head charge.
5. Ballot slopes: sign of the exact finite difference `nodeRes_sub`
   divided by `s' - s`, including output and rent corrections; the
   smoothed-majority limit `slopes_limit` then needs continuity of the
   corrected slope in the plan, from `continuousOn_nodeRes`.
6. Investment ballot with split-dependent rent in `topN` / `spN`.
7. Infinite horizon: floors from (3) uniform in tree length, then the
   existing limit argument; positive net wages at the worst split,
   `(1 - tlo) * lbar < 1 - α - γ`, is the binding condition.
-/

namespace CompleteLoopVoteLevyTree

open Finset
open CompleteLoopHours CompleteLoopHoursMarket CompleteLoopVoteHours
  CompleteLoopVoteLevyHours CompleteLoopVoteMarket CompleteLoopVoteTree
  CompleteLoopTree

variable {I κ J Nd : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- The labour-market constant at wage levy rate `τ`. -/
noncomputable def Gτ (G : HEcon I κ J) (τ : ℝ) : ℝ :=
  Th G ^ (1 / G.ψ) * (1 - G.P.α - G.P.γ - τ)

/-- Output scale, compute slack, at wage levy rate `τ`. -/
noncomputable def s1τ (G : HEcon I κ J) (τ : ℝ) : ℝ :=
  (Gτ G τ)⁻¹ * (Gτ G τ * D1 G.P) ^ (qx G / (qx G - r1 G.P))

/-- Output scale, capacity binding, at wage levy rate `τ`. -/
noncomputable def s2τ (G : HEcon I κ J) (τ : ℝ) : ℝ :=
  (Gτ G τ)⁻¹ * (Gτ G τ * G.P.A) ^ (qx G / (qx G - r2 G.P))

/-- **Production at chosen hours with wage levy rate `τ`.** Labour keeps
the share `(1 - α - γ - τ) / (1 + ψ)` of the output its hours induce.
At `τ = 0` this is `hoursMkt`. -/
noncomputable def mktAt (G : HEcon I κ J) (τ : ℝ) : Mkt :=
  cd G.P.α G.P.γ ((1 - G.P.α - G.P.γ - τ) / (1 + G.ψ)) (uc G.P)
    (s1τ G τ) (s2τ G τ)
    (theta G.P * (qx G / (qx G - r1 G.P))) (G.P.α * (qx G / (qx G - r2 G.P)))
    (G.P.γ * (qx G / (qx G - r2 G.P)))

/-- **Split-dependent voting data.** Production and work cost take the
node's total levy and voted split. -/
structure SData (I κ J : Type*) [Fintype I] [DecidableEq I] [Fintype κ]
    [Fintype J] where
  G : HEcon I κ J
  x0 : I → ℝ
  dc : ℝ
  bc : ℝ
  tlo : ℝ
  thi : ℝ
  rule : VotingRulesOnMenu.VotingRule I

/-- Production at total levy `lam` and capital share `s`. -/
noncomputable def prodAt (D : SData I κ J) (lam s : ℝ) : Mkt :=
  mktAt D.G (tau lam s)

/-- Household `j`'s work cost at capacity `C`, capital `K`, levy `lam`
and split `s`, at the hours it chooses there. -/
noncomputable def workAt (D : SData I κ J) (j : I) (C K lam s : ℝ) : ℝ :=
  cost D.G.ψ (D.G.χ j) (hoursAt D.G K C lam s j)

/-- The split-dependent economy on a finite tree of shocks. -/
structure STree (Nd I κ J : Type*) [Fintype I] [DecidableEq I] [Fintype κ]
    [Fintype J] extends SData I κ J where
  tr : CompleteLoopTree.Tree Nd
  lam : Nd → ℝ
  kap : Nd → ℝ
  pr : Nd → ℝ
  cl : Nd → ℝ

section Node

variable (V : STree Nd I κ J) (z : Plan Nd)

/-- Capital at a node, as in `kN` with the plain reading. -/
noncomputable def kS (n : Nd) : ℝ :=
  match V.tr.par n with
  | none => V.G.P.K0
  | some m => z m 0

/-- Capacity at a node. -/
noncomputable def capS (n : Nd) : ℝ :=
  match V.tr.par n with
  | none => capTot V.G.P
  | some m => z m 1

/-- **Output at a node, recomputed at the voted split.** -/
noncomputable def yS (n : Nd) : ℝ := out V.G (kS V z n) (capS V z n) (V.lam n) (z n 2)

/-- **Compute rent at a node, recomputed at the voted split.** -/
noncomputable def rnS (n : Nd) : ℝ :=
  rentAt V.G (kS V z n) (capS V z n) (V.lam n) (z n 2)

/-- **Chosen hours at a node, responding to the split.** -/
noncomputable def hoursS (j : I) (n : Nd) : ℝ :=
  hoursAt V.G (kS V z n) (capS V z n) (V.lam n) (z n 2) j

/-- Capital income at a node: capital's share less its part of the levy,
rent paid out, undepreciated capital. Investment is `z n 3`'s share of
the rent above the floor, as in `spN`; here kept as the plan's own
investment amount through `investS`. -/
noncomputable def investS (n : Nd) : ℝ :=
  z n 3 * rnS V z n

noncomputable def capIS (n : Nd) : ℝ :=
  (V.G.P.α - z n 2 * V.lam n) * yS V z n + (rnS V z n - investS V z n)
    + (1 - V.G.P.δ) * kS V z n

/-- Net wages: labour's share of the output the split induces, less the
cost of work, divided by labour shares through `ell`. The wage levy is
already inside the market, so there is no head charge. -/
noncomputable def wgS (n : Nd) : ℝ :=
  ((1 - V.G.P.α - V.G.P.γ - tau (V.lam n) (z n 2)) / (1 + V.G.ψ)) * yS V z n

/-- The returns and incomes households face, split-dependent. -/
noncomputable def numsS : (Nd → ℝ) × (I → Nd → ℝ) :=
  (fun n => capIS V z n / kS V z n, fun j n => ell V.G j * wgS V z n)

end Node

section Counterfactual

variable [Fintype Nd] (V : STree Nd I κ J) (z : Plan Nd) (a : I → Nd → ℝ)

/-- Claim share brought into a node. -/
noncomputable def xS (n : Nd) (j : I) : ℝ :=
  (match V.tr.par n with
    | none => V.x0 j * V.G.P.K0
    | some m => a j m) / kS V z n

/-- **Incomes when the split at node `n` becomes `s`, recomputed.**
Output, rent, hours and work cost at `n` are those of the labour market
at wage levy rate `tau (lam n) s`. Household resources there are
`nodeRes` at the new split; the income change is the exact finite
difference `nodeRes_sub`, including output and rent corrections. -/
noncomputable def ySplitS (n : Nd) (s : ℝ) (j : I) (k : Nd) : ℝ :=
  (numsS V z).2 j k
    + if k = n then
        nodeRes V.G (kS V z n) (capS V z n) (V.lam n) s (xS V z a n j)
            (ell V.G j) (investS V z n)
          - nodeRes V.G (kS V z n) (capS V z n) (V.lam n) (z n 2)
            (xS V z a n j) (ell V.G j) (investS V z n)
      else 0

/-- A coalition carries a change under the recomputed incomes. -/
def MovesS (n : Nd) (y' : I → Nd → ℝ) : Prop :=
  ∃ G : Finset I, VotingPower.Decisive (V.rule.weights (xS V z a n)) V.rule.quota G ∧
    ∀ i ∈ G, ∃ b, (∀ k, ¬ Below V.tr n k → b k = a i k) ∧
      (∀ k, 0 < (numsS V z).1 k *
          (match V.tr.par k with | none => V.x0 i * V.G.P.K0 | some m => b m)
        + y' i k - b k)

end Counterfactual

/-- **Standing conditions**, including quota at least one half and
positive net wages at the worst split. -/
structure SHypS (V : STree Nd I κ J) (lbar : ℝ) : Prop where
  hreg : HReg V.G
  σ_gt_one : ∀ j, 1 < V.G.σ j
  lam_nonneg : ∀ n, 0 ≤ V.lam n
  lam_le : ∀ n, V.lam n ≤ lbar
  tlo_nonneg : 0 ≤ V.tlo
  tlo_le : V.tlo ≤ V.thi
  thi_le_one : V.thi ≤ 1
  cap_ok : V.thi * lbar < V.G.P.α
  /-- positive net wages even at the smallest capital share -/
  wage_ok : (1 - V.tlo) * lbar < 1 - V.G.P.α - V.G.P.γ
  quota : 1 / 2 ≤ V.rule.quota
  weights_cont : ∀ j, Continuous fun x => V.rule.weights x j

end CompleteLoopVoteLevyTree
