/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreSectors
import CoreGoods

/-!
# Different input mixes and different tastes, in one loop

Two files each hold half of this. `CoreSectors` has sectors that spend unlike
parts of their sales on capital, labour, compute and each other's goods
(`Net.α`, `Net.ω`, `Net.γ`, `Net.M` all differ by sector), named stocks, and
the complete loop — but every sector's good goes into one final good with one
list of parts `Net.θ`, the same for everybody. `CoreGoods` has households
with unlike tastes `θ j g` and unlike baskets — but its sectors all add value
with the same parts, so its prices are one fixed list, and it records
"Unlike parts AND unlike baskets together are OPEN."

This file joins the halves at the level the core allows. Households have
unlike tastes `θ j g` over the sectors' goods and spend the parts `s j` of
what households eat, `E = ∑ j, eats … j n` at a node — not parts of output.
That distinction is the repair of a leak in the first version of this file:
baskets spending `s j * Y` are worth the whole output `Y` together, while
`SectorNode.uses` already assigns that same `Y` to eating, new capital,
investment, the levy and compute, so the baskets were assigned twice. Now
the baskets together cost exactly `E`, they are the `E / Y` part of final
use good by good, and the rest of final use is worth exactly
`Y - E = new capital + investment + levy + compute`
(`baskets_cost_total`, `baskets_final_share`, `baskets_rest_value`, and the
balance in `tastes_loop`, which is `SectorNode.uses` itself). Spending the
whole output on baskets while any other use is positive cannot be paid
from what households eat (`baskets_worth_output_NEGATIVE`).

What the final good is made of is then not given: it is the
spending-weighted sum of the households' tastes, `aggθ θ s`. The network
with that final basket, `netTastes N θ s`, is again a network
(`netTastes_reg`), so `CoreSectors.sector_loop` gives the complete loop with
unlike input mixes and named stocks, and at every node each household's
basket is the best for its own tastes at that node's sector prices
(`basket_best_at`), and no firm makes a profit and every stock is owned
and rolls on, as `SectorNode` says. Prices move with capital, as
`CoreSectors.price_moves` shows; the baskets are best at each node's own
prices, which is how the join survives moving prices.

## PROVED

- `aggθ_sum`, `netTastes_reg`: the aggregate basket is a basket, and the
  network with it meets `NetReg`. Only the final parts change; the unlike
  input mixes are untouched.
- `basket_cost`, `basket_best_at`: at any positive price list, in
  particular a node's sector prices, household `j` spending `e` buys
  `θ j g * e / p g` of good `g`, it costs exactly `e`, and no basket
  costing at most `e` has a larger composite `CoreGoods.comp (θ j) ·`.
  This rests on `CoreSectors.cd_costs`.
- `baskets_agg`, `baskets_cost_total`, `baskets_final_share`,
  `baskets_rest_value`: the households' baskets, spending `s j * E` each
  where `E` is what households eat in total, add up to
  `aggθ θ s g * E / p g` of good `g`, cost `E` together, and at a node's
  prices are the `E / Y` part of `CoreSectors.toFinal` of the aggregate
  network, good by good. The rest of final use is worth `Y - E` exactly.
- `tastes_loop`: the complete loop with no last date, unlike input mixes,
  unlike tastes, named stocks, and all of the above at every node. It rests
  on `CoreSectors.sector_loop` applied to `netTastes N θ s`.
- `tastes_witness`: yearly numbers, the two unlike sectors of
  `CoreSectors.twoN`, two households with tastes `![3/4, 1/4]` and
  `![1/4, 3/4]` spending half of what households eat each. The aggregate
  basket is `![1/2, 1/2]`, the loop holds, and the first cut closes
  financing.

## NEGATIVE

- `shares_NEGATIVE`: drop the condition that the spending parts add up to
  one. Then the aggregate parts do not add up to one either
  (`aggθ_sum`), and the aggregate network is not a network: `NetReg` fails
  on its `θ_sum` field. Somebody's spending is counted twice or not at all,
  and final use is not output.
- `baskets_worth_output_NEGATIVE`: spend the whole output `Y` on baskets
  while new capital, investment, the levy and compute together take a
  positive part of `Y`, as `SectorNode.uses` assigns them. Then the
  baskets cost more than households eat: the same output is assigned
  twice, and the baskets are not paid from eating.

## Limits

- PARTIAL. The spending parts `s j` are given shares of what households
  eat in total, so the baskets are paid from eating in total exactly, but
  they are not derived from each household's own eating, income and claims
  in the loop: `s j * E = eats … j n` for each `j` is not shown, and only
  under that condition does household `j`'s basket cost exactly what it
  eats (`basket_cost_of_eats`). Eating shares move from node to node while
  the aggregate basket and the network are fixed, so deriving `s` inside
  the loop is OPEN. The composite
  `CoreGoods.comp (θ j) ·` that each basket maximises is not the core's
  utility, so plans and votes are not shown to stand in baskets here as
  `CoreGoods.basket_eq` shows them at fixed prices. Joining the composite
  to the one utility at moving prices is OPEN.
- Tastes are Cobb-Douglas with every part positive, and hours are fixed.
  Capital, compute and administration are not separate baskets here; they
  are inside the sectors' unlike mixes and the core's named uses.
- The sales parts `lam` of the aggregate network must be positive
  (`hl` in `tastes_loop`), as in `CoreSectors.sector_loop`; unlike tastes
  can in principle leave a sector selling nothing.
-/

namespace CoreMixesTastes

open Finset
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk
  CompleteLoopRepairTree CompleteLoopRepairLedger CompleteLoopRepairInfinite CompleteLoopNodeRange
  CompleteLoopVoteTreeHouse CompleteLoopVoteMarket CompleteLoopVoteEconomy CompleteLoopVoteTree
  CompleteLoopVoteTreeRange CompleteLoopVoteTight CompleteLoopVoteNode CompleteLoopVoteTreeChain
  CompleteLoopVoteTreeCut CompleteLoopVoteTreeJoin CrraGeneralSigma CoreSectors CoreJointTuple
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par)

universe u

variable {G I : Type*} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]

/-- **The aggregate basket**: what the final good is made of when household
`j` has tastes `θ j` and spends the part `s j` of what households eat. -/
noncomputable def aggθ (θ : I → G → ℝ) (s : I → ℝ) (g : G) : ℝ := ∑ j, s j * θ j g

/-- **The network whose final basket is the households' tastes together.**
The unlike input mixes `α`, `ω`, `γ`, `M` are untouched. -/
noncomputable def netTastes (N : Net G) (θ : I → G → ℝ) (s : I → ℝ) : Net G :=
  { N with θ := aggθ θ s }

omit [Fintype G] [DecidableEq G] [DecidableEq I] in
theorem aggθ_nonneg {θ : I → G → ℝ} {s : I → ℝ} (hθ : ∀ j g, 0 ≤ θ j g)
    (hs : ∀ j, 0 ≤ s j) (g : G) : 0 ≤ aggθ θ s g :=
  sum_nonneg fun j _ => mul_nonneg (hs j) (hθ j g)

omit [DecidableEq G] [DecidableEq I] in
/-- **The aggregate parts add up to the spending parts (PROVED).** -/
theorem aggθ_sum {θ : I → G → ℝ} {s : I → ℝ} (hθ : ∀ j, ∑ g, θ j g = 1) :
    ∑ g, aggθ θ s g = ∑ j, s j := by
  unfold aggθ
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by rw [← mul_sum, hθ j, mul_one]

omit [DecidableEq G] [DecidableEq I] in
/-- **The aggregate network is a network (PROVED).** -/
theorem netTastes_reg {N : Net G} (r : NetReg N) {θ : I → G → ℝ} {s : I → ℝ}
    (hθ : ∀ j g, 0 ≤ θ j g) (hθ1 : ∀ j, ∑ g, θ j g = 1)
    (hs : ∀ j, 0 ≤ s j) (hs1 : ∑ j, s j = 1) : NetReg (netTastes N θ s) where
  A_pos := r.A_pos
  α_pos := r.α_pos
  ω_pos := r.ω_pos
  γ_pos := r.γ_pos
  M_nonneg := r.M_nonneg
  one := r.one
  θ_nonneg := aggθ_nonneg hθ hs
  θ_sum := by
    show ∑ g, aggθ θ s g = 1
    rw [aggθ_sum hθ1, hs1]

/-! ## Baskets at a node's prices -/

/-- **What household `j` buys** spending `e` at prices `p`, with tastes
`θ j`: the part `θ j g` of its spending on good `g`. -/
noncomputable def basketAt (θ : I → G → ℝ) (p : G → ℝ) (j : I) (e : ℝ) (g : G) : ℝ :=
  θ j g * e / p g

omit [DecidableEq G] [Fintype I] [DecidableEq I] in
/-- **The basket costs exactly what is spent (PROVED).** -/
theorem basket_cost {θ : I → G → ℝ} {p : G → ℝ} (hp : ∀ g, p g ≠ 0) {j : I}
    (hθ1 : ∑ g, θ j g = 1) (e : ℝ) :
    ∑ g, p g * basketAt θ p j e g = e := by
  have : ∀ g ∈ univ, p g * basketAt θ p j e g = θ j g * e := fun g _ => by
    have hpg := hp g
    unfold basketAt
    field_simp
  rw [sum_congr rfl this, ← sum_mul, hθ1, one_mul]

omit [DecidableEq G] [Fintype I] [DecidableEq I] in
/-- **The basket is the best for the household's tastes (PROVED).** At any
positive prices, no basket costing at most `e` has a larger composite.
This is `CoreSectors.cd_costs` at the basket itself. -/
theorem basket_best_at {θ : I → G → ℝ} {p : G → ℝ} (hp : ∀ g, 0 < p g) {j : I}
    (hθ : ∀ g, 0 < θ j g) (hθ1 : ∑ g, θ j g = 1) {e : ℝ} (he : 0 < e)
    {x : G → ℝ} (hx : ∀ g, 0 ≤ x g) (hcost : ∑ g, p g * x g ≤ e) :
    CoreGoods.comp (θ j) x ≤ CoreGoods.comp (θ j) (basketAt θ p j e) := by
  have hB : ∀ g, 0 < basketAt θ p j e g := fun g =>
    div_pos (mul_pos (hθ g) he) (hp g)
  have h := cd_costs (w := θ j) (X := basketAt θ p j e) (x := x) (B := 1) one_pos
    (fun g => (hθ g).le) hθ1 hB hx
  have hterm : ∀ g ∈ univ, θ j g * (1 * ∏ i, basketAt θ p j e i ^ θ j i)
        / basketAt θ p j e g * x g
      = CoreGoods.comp (θ j) (basketAt θ p j e) / e * (p g * x g) := fun g _ => by
    have hθg := (hθ g).ne'
    have hpg := (hp g).ne'
    have he' := he.ne'
    unfold basketAt CoreGoods.comp
    field_simp
    rw [prod_congr rfl (fun i _ => by ring :
      ∀ i ∈ univ, (θ j i * e / p i) ^ θ j i = (e * θ j i / p i) ^ θ j i)]
    ring
  rw [sum_congr rfl hterm, ← mul_sum] at h
  have hC : 0 ≤ CoreGoods.comp (θ j) (basketAt θ p j e) / e :=
    div_nonneg (prod_nonneg fun g _ => Real.rpow_nonneg (hB g).le _) he.le
  have h2 := mul_le_mul_of_nonneg_left hcost hC
  rw [div_mul_cancel₀ _ he.ne'] at h2
  simpa [CoreGoods.comp] using h.trans h2

omit [Fintype G] [DecidableEq G] [DecidableEq I] in
/-- **The households' baskets add up to the aggregate basket (PROVED).** -/
theorem baskets_agg {θ : I → G → ℝ} {s : I → ℝ} {p : G → ℝ} (E : ℝ) (g : G) :
    ∑ j, basketAt θ p j (s j * E) g = aggθ θ s g * E / p g := by
  unfold basketAt aggθ
  rw [← sum_div]
  congr 1
  rw [sum_mul]
  exact sum_congr rfl fun j _ => by ring

omit [DecidableEq G] [DecidableEq I] in
/-- **The baskets together cost what households eat (PROVED).** Household
`j` spends the part `s j` of the total `E` that households eat, the parts
add up to one, and each basket costs what is spent on it (`basket_cost`),
so together they cost `E` exactly — not the whole output. -/
theorem baskets_cost_total {θ : I → G → ℝ} {s : I → ℝ} {p : G → ℝ}
    (hp : ∀ g, p g ≠ 0) (hθ1 : ∀ j, ∑ g, θ j g = 1) (hs1 : ∑ j, s j = 1) (E : ℝ) :
    ∑ j, ∑ g, p g * basketAt θ p j (s j * E) g = E := by
  rw [sum_congr rfl fun j _ => basket_cost hp (hθ1 j) (s j * E), ← sum_mul, hs1, one_mul]

omit [DecidableEq G] [Fintype I] [DecidableEq I] in
/-- **One household's basket costs what it eats, when its part is its own
eating (PROVED).** This is the condition the loop does not derive: `s j`
is a given share of total eating, and only if `s j * E` is household `j`'s
own eating does its basket cost exactly that. -/
theorem basket_cost_of_eats {θ : I → G → ℝ} {p : G → ℝ} (hp : ∀ g, p g ≠ 0) {j : I}
    (hθ1 : ∑ g, θ j g = 1) {s : I → ℝ} {E e : ℝ} (h : e = s j * E) :
    ∑ g, p g * basketAt θ p j (s j * E) g = e := by
  rw [basket_cost hp hθ1, ← h]

omit [DecidableEq I] in
/-- **The baskets are the eaten part of final use (PROVED).** At a node's
sector prices for the aggregate network, with output `Y` and total eating
`E`, what the households buy of good `g` is the `E / Y` part of what goes
to final use of `g`. The rest of final use is not eaten: it is the new
capital, investment, levy and compute of `SectorNode.uses`. -/
theorem baskets_final_share {N : Net G} {θ : I → G → ℝ} {s : I → ℝ}
    {E Y K L C : ℝ} (hY : Y ≠ 0) (hl : ∀ g, lam (netTastes N θ s) g ≠ 0) (g : G) :
    ∑ j, basketAt θ (price (netTastes N θ s) Y K L C) j (s j * E) g
      = (E / Y) * toFinal (netTastes N θ s) K L C g := by
  rw [baskets_agg]
  have hg := (gross_pos (netTastes N θ s) K L C g).ne'
  have hlg := hl g
  unfold price toFinal netTastes
  field_simp

/-- **Final use is worth the output (PROVED).** At the node's prices, what
goes to final use of every good together is worth `Y`. -/
theorem final_value {N : Net G} (hθ : ∑ g, N.θ g = 1)
    (hl : ∀ g, lam N g ≠ 0) (Y K L C : ℝ) :
    ∑ g, price N Y K L C g * toFinal N K L C g = Y := by
  have hterm : ∀ g ∈ univ, price N Y K L C g * toFinal N K L C g = N.θ g * Y :=
    fun g _ => by
      have hg := (gross_pos N K L C g).ne'
      have hlg := hl g
      unfold price toFinal
      field_simp
  rw [sum_congr rfl hterm, ← sum_mul, hθ, one_mul]

omit [DecidableEq I] in
/-- **The rest of final use is worth what is not eaten (PROVED).** Final
use less the households' baskets, at the node's prices, is worth
`Y - E` exactly: the part of output that `SectorNode.uses` assigns to new
capital, investment, the levy and compute, with nothing left over and
nothing counted twice. -/
theorem baskets_rest_value {N : Net G} {θ : I → G → ℝ} {s : I → ℝ}
    (hθ1 : ∀ j, ∑ g, θ j g = 1) (hs1 : ∑ j, s j = 1)
    (hl : ∀ g, lam (netTastes N θ s) g ≠ 0) {Y : ℝ} (hY : Y ≠ 0) (E K L C : ℝ) :
    ∑ g, price (netTastes N θ s) Y K L C g
        * (toFinal (netTastes N θ s) K L C g
          - ∑ j, basketAt θ (price (netTastes N θ s) Y K L C) j (s j * E) g)
      = Y - E := by
  have hp : ∀ g, price (netTastes N θ s) Y K L C g ≠ 0 := fun g => by
    unfold price
    exact div_ne_zero (mul_ne_zero (hl g) hY) (gross_pos _ _ _ _ g).ne'
  have hθsum : ∑ g, (netTastes N θ s).θ g = 1 := by
    show ∑ g, aggθ θ s g = 1
    rw [aggθ_sum hθ1, hs1]
  have h1 : ∑ g, price (netTastes N θ s) Y K L C g
        * (toFinal (netTastes N θ s) K L C g
          - ∑ j, basketAt θ (price (netTastes N θ s) Y K L C) j (s j * E) g)
      = (∑ g, price (netTastes N θ s) Y K L C g * toFinal (netTastes N θ s) K L C g)
        - ∑ j, ∑ g, price (netTastes N θ s) Y K L C g
            * basketAt θ (price (netTastes N θ s) Y K L C) j (s j * E) g := by
    rw [sum_comm]
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun g _ => by rw [mul_sub, mul_sum]
  rw [h1, final_value hθsum hl, baskets_cost_total hp hθ1 hs1]

/-! ## The loop -/

section Loop

variable {S : Type u} {κ J : Type*} [Fintype κ] [Fintype J] [DecidableEq J]

/-- **The complete loop with unlike input mixes and unlike tastes, baskets
paid from eating (PROVED).** Take any network of sectors with unlike
mixes, households with unlike tastes spending parts `s j` of what
households eat in total, and the core's conditions for the aggregate
network. There is an equilibrium with no last date: the sectors, their
named stocks, prices and owners at every node (`SectorLoop` for
`netTastes N θ s`, by `CoreSectors.sector_loop`), and at every node, with
`E` what households eat there and `Y` output: each household's basket,
spending `s j * E`, is best for its tastes at that node's prices; the
baskets are the `E / Y` part of final use good by good; together they cost
exactly `E`; eating, new capital, investment, the levy and compute add up
to `Y` exactly (`SectorNode.uses`); and the rest of final use is worth
exactly `Y - E`. No part of output is assigned twice. -/
theorem tastes_loop [Nonempty G] [DecidableEq S] [Nonempty S] [Nonempty I] [Fintype S]
    {N : Net G} (r : NetReg N) {θ : I → G → ℝ} {s : I → ℝ}
    (hθ : ∀ j g, 0 < θ j g) (hθ1 : ∀ j, ∑ g, θ j g = 1)
    (hs : ∀ j, 0 ≤ s j) (hs1 : ∑ j, s j = 1)
    (hl : ∀ g, 0 < lam (netTastes N θ s) g)
    {D : VData I κ J} {e : S → Disturbance} {x0 : InstitutionalState} {f : LevyRule S}
    {P : List S → S → ℝ} {u lbar : ℝ} {k : ℕ}
    (b : VoteBase D lbar) (hc : D.thi * lbar < sα (netTastes N θ s))
    (hw : (1 - D.tlo) * lbar < sω (netTastes N θ s))
    (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1) (hu : 0 ≤ u)
    (hx0 : InstitutionalViability x0) (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hlev : ∀ n : IHist S, (levyAt e x0 f (ihl n) : ℝ) * u ≤ lbar)
    (hrow : ∀ n, row (itree S) (fun n => switchAt e x0 f (ihl n)) n ≤ k) :
    ∃ (m0 M cT ch : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ), 0 < m0 ∧ 0 < cT ∧
      SectorLoop (netTastes N θ s) e x0 f P D u cT z a ∧
      (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧
      ∀ n, let V := voteOn (itree S) ihl e x0 f P (netD (netTastes N θ s) D) u fun _ => cT
        let E := ∑ j, eats V z a j n
        (∀ j (x : G → ℝ), (∀ g, 0 ≤ x g) →
          ∑ g, pr' (netTastes N θ s) V z n g * x g ≤ s j * E →
          CoreGoods.comp (θ j) x
            ≤ CoreGoods.comp (θ j)
              (basketAt θ (pr' (netTastes N θ s) V z n) j (s j * E))) ∧
        (∀ g, ∑ j, basketAt θ (pr' (netTastes N θ s) V z n) j (s j * E) g
          = (E / yN V plain z n)
            * toFinal (netTastes N θ s) (kN V plain z n) V.P.Lbar (used V z n) g) ∧
        (∑ j, ∑ g, pr' (netTastes N θ s) V z n g
            * basketAt θ (pr' (netTastes N θ s) V z n) j (s j * E) g = E) ∧
        (E + (∑ g, newCap (netTastes N θ s) V z n g) + iN V plain z n
            + V.lam n * yN V plain z n + V.prod.uc * used V z n = yN V plain z n) ∧
        ∑ g, pr' (netTastes N θ s) V z n g
            * (toFinal (netTastes N θ s) (kN V plain z n) V.P.Lbar (used V z n) g
              - ∑ j, basketAt θ (pr' (netTastes N θ s) V z n) j (s j * E) g)
          = yN V plain z n - E := by
  have r' := netTastes_reg r (fun j g => (hθ j g).le) hθ1 hs hs1
  obtain ⟨m0, M, cT, ch, z, a, h1, h2, h3, h4, h5⟩ :=
    sector_loop r' hl b hc hw hj hu hx0 hP hP1 hlev hrow
  have hb := net_base r' hl b hc hw
  refine ⟨m0, M, cT, ch, z, a, h1, h2, h3, h4, h5, fun n => ?_⟩
  have hY : 0 < yN (voteOn (itree S) ihl e x0 f P (netD (netTastes N θ s) D) u fun _ => cT)
      plain z n :=
    hb.mreg.Y_pos (h3.loop.chain n).1.room (h3.loop.chain n).1.owned.1
  have hp : ∀ g, 0 < pr' (netTastes N θ s)
      (voteOn (itree S) ihl e x0 f P (netD (netTastes N θ s) D) u fun _ => cT) z n g := fun g =>
    div_pos (mul_pos (hl g) hY) (gross_pos _ _ _ _ g)
  have hE : 0 < ∑ j, eats (voteOn (itree S) ihl e x0 f P (netD (netTastes N θ s) D)
        u fun _ => cT) z a j n :=
    sum_pos (fun j _ => by
      have hcons := ((h3.loop.chain n).1.saving j).2
      unfold eats
      show 0 < cons (voteOn (itree S) ihl e x0 f P (netD (netTastes N θ s) D)
          u fun _ => cT) z a j n + 0
      simpa using hcons) univ_nonempty
  refine ⟨fun j x hx hcost => ?_, fun g => ?_, ?_, ?_, ?_⟩
  · by_cases hsj : s j = 0
    · rw [hsj, zero_mul] at hcost ⊢
      have hx0 : ∀ g, x g = 0 := fun g => by
        have hsum : ∑ g, pr' (netTastes N θ s)
            (voteOn (itree S) ihl e x0 f P (netD (netTastes N θ s) D) u fun _ => cT) z n g
            * x g = 0 :=
          le_antisymm hcost (sum_nonneg fun g _ => mul_nonneg (hp g).le (hx g))
        have := (sum_eq_zero_iff_of_nonneg
          (fun g _ => mul_nonneg (hp g).le (hx g))).1 hsum g (mem_univ g)
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h (hp g).ne'
        · exact h
      have hcomp : CoreGoods.comp (θ j) x = 0 := by
        obtain ⟨g0⟩ : Nonempty G := inferInstance
        unfold CoreGoods.comp
        exact prod_eq_zero (mem_univ g0) (by rw [hx0 g0]; exact Real.zero_rpow (hθ j g0).ne')
      rw [hcomp]
      exact prod_nonneg fun g _ => Real.rpow_nonneg
        (div_nonneg (mul_nonneg (hθ j g).le le_rfl) (hp g).le) _
    · exact basket_best_at hp (hθ j) (hθ1 j)
        (mul_pos (lt_of_le_of_ne (hs j) (Ne.symm hsj)) hE) hx hcost
  · exact baskets_final_share hY.ne' (fun g => (hl g).ne') g
  · exact baskets_cost_total (fun g => (hp g).ne') hθ1 hs1 _
  · exact (h3.sectors n).uses
  · exact baskets_rest_value hθ1 hs1 (fun g => (hl g).ne') hY.ne' _ _ _ _

end Loop

/-! ## NEGATIVE -/

omit [DecidableEq G] [DecidableEq I] in
/-- **NEGATIVE: spending parts that do not add up to one (PROVED).** Drop
`∑ j, s j = 1`. Then the aggregate parts add up to `∑ j, s j ≠ 1`
(`aggθ_sum`), so the aggregate network fails `NetReg` on `θ_sum`: final
use is not output, and `tastes_loop` has no network to apply to. -/
theorem shares_NEGATIVE {N : Net G} {θ : I → G → ℝ} {s : I → ℝ}
    (hθ1 : ∀ j, ∑ g, θ j g = 1) (hs1 : ∑ j, s j ≠ 1) :
    ¬ NetReg (netTastes N θ s) := by
  intro r'
  exact hs1 (by rw [← aggθ_sum hθ1]; exact r'.θ_sum)

omit [DecidableEq G] [DecidableEq I] in
/-- **NEGATIVE: baskets worth the whole output are assigned twice
(PROVED).** Drop the repair and let the households spend parts `s j` of
the whole output `Y` on baskets, while eating `E` and the other uses of
output together — new capital, investment, the levy and compute, as in
`SectorNode.uses` — add up to `Y` with the other uses positive. Then the
baskets together cost `Y` (`baskets_cost_total`), which is more than
households eat, so they are not paid from eating: the same output is
counted once as baskets and once as the sector uses. This is the leak
`tastes_loop` repairs by spending parts of `E`, not of `Y`. -/
theorem baskets_worth_output_NEGATIVE {θ : I → G → ℝ} {s : I → ℝ} {p : G → ℝ}
    (hp : ∀ g, p g ≠ 0) (hθ1 : ∀ j, ∑ g, θ j g = 1) (hs1 : ∑ j, s j = 1)
    {E other Y : ℝ} (huses : E + other = Y) (hother : 0 < other) :
    (∑ j, ∑ g, p g * basketAt θ p j (s j * Y) g = Y)
      ∧ E < ∑ j, ∑ g, p g * basketAt θ p j (s j * Y) g
      ∧ ¬ (∑ j, ∑ g, p g * basketAt θ p j (s j * Y) g = E) := by
  rw [baskets_cost_total hp hθ1 hs1 Y]
  refine ⟨rfl, by linarith, by linarith⟩

/-! ## Witness -/

section Witness

open CompleteLoopTreeRangeWitness CompleteLoopVoteTreeWitness

/-- Two households with unlike tastes over the two sectors' goods. -/
noncomputable def tastesW : Fin 2 → Fin 2 → ℝ := ![![3 / 4, 1 / 4], ![1 / 4, 3 / 4]]

/-- Each spends half of what households eat. -/
noncomputable def spendW : Fin 2 → ℝ := ![1 / 2, 1 / 2]

theorem tastesW_pos (j g : Fin 2) : 0 < tastesW j g := by
  fin_cases j <;> fin_cases g <;> norm_num [tastesW]

theorem tastesW_sum (j : Fin 2) : ∑ g, tastesW j g = 1 := by
  fin_cases j <;> norm_num [tastesW, Fin.sum_univ_two]

theorem spendW_nonneg (j : Fin 2) : 0 ≤ spendW j := by
  fin_cases j <;> norm_num [spendW]

theorem spendW_sum : ∑ j, spendW j = 1 := by norm_num [spendW, Fin.sum_univ_two]

/-- The aggregate basket is half and half, though neither household's is. -/
theorem aggW : aggθ tastesW spendW = ![1 / 2, 1 / 2] := by
  funext g
  fin_cases g <;> norm_num [aggθ, tastesW, spendW, Fin.sum_univ_two]

theorem lamW : lam (netTastes twoN tastesW spendW) = ![1 / 2, 5 / 8] :=
  lam_unique (netTastes_reg twoN_reg (fun j g => (tastesW_pos j g).le) tastesW_sum
    spendW_nonneg spendW_sum) fun g => by
    fin_cases g <;> norm_num [netTastes, aggW, twoN, Fin.sum_univ_two]

theorem lamW_pos (g : Fin 2) : 0 < lam (netTastes twoN tastesW spendW) g := by
  rw [lamW]; fin_cases g <;> norm_num

theorem sαW : sα (netTastes twoN tastesW spendW) = 7 / 16 := by
  unfold sα; rw [lamW]; norm_num [netTastes, twoN, Fin.sum_univ_two]

theorem sωW : sω (netTastes twoN tastesW spendW) = 63 / 128 := by
  unfold sω; rw [lamW]; norm_num [netTastes, twoN, Fin.sum_univ_two]

/-- **Witness (PROVED).** Yearly numbers: the two unlike sectors of
`CoreSectors.twoN` — capital's part a quarter in the first, a half in the
second — and two households with unlike tastes spending half of what households eat
each. The loop holds with named stocks at every node, each household's
basket is best for its tastes at the node's prices, the baskets together
cost what households eat and are that part of final use, and the first cut
closes financing. -/
theorem tastes_witness :
    ∃ (m0 M cT ch : ℝ) (z : Plan (IHist Bool)) (a : Fin 2 → IHist Bool → ℝ),
      0 < m0 ∧ 0 < cT ∧
      SectorLoop (netTastes twoN tastesW spendW) shock canonicalInstitutionalState
        (tightRule canonicalInstitutionalState) cutP ownD (1 / 10000) cT z a ∧
      (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧
      ¬ FinancingOpen (stateAt shock canonicalInstitutionalState
        (tightRule canonicalInstitutionalState) [true]) := by
  obtain ⟨m0, M, cT, ch, z, a, h1, h2, h3, h4, h5, -⟩ := tastes_loop (S := Bool)
    (D := ownD) (e := shock) (x0 := canonicalInstitutionalState)
    (f := tightRule canonicalInstitutionalState) (P := cutP) (u := 1 / 10000)
    twoN_reg tastesW_pos tastesW_sum spendW_nonneg spendW_sum lamW_pos ownD_base
    (by rw [sαW]; norm_num [ownD, yearD]) (by rw [sωW]; norm_num [ownD, yearD])
    (fun j => Or.inl (by show (0 : ℝ) < 1 / 2; norm_num)) (by norm_num)
    canonical_institutional_viability
    (fun _ s => by cases s <;> norm_num [cutP]) (fun _ => by norm_num [cutP])
    (fun n => by
      have h1 : levyAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState)
          (ihl n) ≤ 200 := by
        show (if _ then 2 * 100 else 100) ≤ 200
        split_ifs <;> norm_num
      have h2 : (levyAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState)
          (ihl n) : ℝ) ≤ 200 := by exact_mod_cast h1
      linarith)
    (raise_row_inf (P := cutP) (e := shock) (x0 := canonicalInstitutionalState)
      (fun _ s => by cases s <;> norm_num [cutP]) canonical_institutional_viability
      fun h s _ hc => ((tight_stock canonical_institutional_viability canonical_tight.1
        (fun s => by cases s <;> decide) h).2.2.2 s).2 hc)
  exact ⟨m0, M, cT, ch, z, a, h1, h2, h3, h4, h5, first_cut_inf⟩

end Witness

end CoreMixesTastes

#print axioms CoreMixesTastes.aggθ_sum
#print axioms CoreMixesTastes.netTastes_reg
#print axioms CoreMixesTastes.basket_best_at
#print axioms CoreMixesTastes.baskets_cost_total
#print axioms CoreMixesTastes.baskets_final_share
#print axioms CoreMixesTastes.baskets_rest_value
#print axioms CoreMixesTastes.baskets_worth_output_NEGATIVE
#print axioms CoreMixesTastes.tastes_loop
#print axioms CoreMixesTastes.shares_NEGATIVE
#print axioms CoreMixesTastes.tastes_witness
