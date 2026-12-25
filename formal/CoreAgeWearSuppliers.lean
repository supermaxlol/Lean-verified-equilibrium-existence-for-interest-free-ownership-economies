/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreWear

/-!
# Stocks that age at unlike rates, mended by named suppliers, paid for

## PARTIAL: limits first, including the leak this repair closes

- **The rejected version leaked.** It put `extraMend g = ε g * stock g` back
  into the stock roll and into the return numerator, and defined supplier
  receipts adding up to it, but no balance line anywhere paid for it:
  holders were charged nothing, no named use of output gave way, and
  supplier receipts were income from nowhere. `AgeNode` and `age_loop`
  below still state only that unpaid account, as the intermediate step.
  They are not a paid equilibrium and must not be read as one.
- **The repair pays on two exact lines, conditionally.** In
  `PaidAgeNode` (`paid_age_node`) holders pay `holderPay` by claim share
  out of the `eats` line of `SectorNode.uses` for the worn network:
  `uses_paid` is that line with `eatsAfter = eats - holderPay` and
  `∑ g, extraMend g` named as a use of output, the other uses unchanged.
  Supplier receipts are credited against the supplier's final-good line
  in `SectorNode.goods` for the worn network, valued at `pr'`:
  `sector_paid` is `pr' h * made h` split into intermediate sales,
  `toFinalValueAfter h = pr' h * toFinal h - supplierReceipts h`, and the
  receipts themselves, and `final_value_after` says the final-good value
  left is `yN - ∑ g, extraMend g`. Receipts are therefore not extra sector
  income on top of sales; they replace part of the supplier's final-good
  sales value.
- **Feasibility is a hypothesis, not a theorem.** `paid_age_node` assumes
  each holder's payment fits its `eats` line and each supplier's receipts
  fit its final-good value line, and concludes the after-payment lines
  are nonnegative. For large extra age rates neither fits on the same
  plan (`eats_cannot_always_pay`, `supplier_line_cannot_always_pay`), and
  the mending cannot be added on top of the old uses at all
  (`paid_on_top_NEGATIVE`): a named use must give way by exactly
  `∑ g, extraMend g`, here `eats`.
- **The same plan is not re-solved.** `SectorLoop` and the votes,
  optimality and separate-claims statements still belong to the original
  plan `z, a` with the original `eats`. An equilibrium in which households
  choose, vote and hold claims knowing `eatsAfter`, with unlike net
  returns (`net_of_payment`: gross of the payment every stock returns the
  core's return, net of `holderPay` per unit of stock it returns the
  core's return less `ε g`), is OPEN. So is the physical delivery in the
  supplier's own good, quantity `supplierReceipts h / pr' h`, and what
  the final-good aggregator loses beyond the value line when one
  supplier's `toFinal` quantity falls.
- The best split of capital is still the core's split for the common age
  rate: extra age wear is mended in full every date, so stocks stay in the
  proportions `CoreSectors` proves best. An economy that lets a
  fast-ageing stock shrink to a new split, with a claim price that moves
  with the amount of capital, is OPEN.
- Extra age rates are given and known; no shock ages one stock alone, and
  wear by use is still a fixed part of what a sector makes, as in
  `CoreWear`.

`CoreWear` lets each stock wear at its own rate through use: a sector mends
its own stock with a part `ν g` of what it makes, deducted from what it
makes in `WearNode.makes`. It records the limit: "The part of wear that
comes with age is one rate for all stocks. Unlike rates of that part move
the best split of capital with the amount of capital, and they stop the
core (`CoreSectors.unlike_wear_NEGATIVE`). OPEN." And a stock there is
mended only with its own sector's good.

Here each stock also ages at its own extra rate `ε g`, so its whole rate
is `ageRate = rate + ε g`, unlike across stocks. The extra wear is mended
by named suppliers: sector `h` supplies the part `Ssup h g` of sector
`g`'s extra mending, the parts for each `g` adding up to one, so supplier
receipts add up to the whole extra mending (`receipts_add_up`). Holders
pay for it by claim share out of `eats`, and suppliers are credited
against their final-good sales value, on the exact lines above.

## PROVED

- `age_node`: the unpaid account at a node, resting on `CoreWear`'s
  `WearNode` field by field. Each stock rolls on less its whole rate of
  wear plus mending, extra mending and new capital, holder by holder;
  receipts add up; and gross of any payment every stock returns the
  core's return (`returns_gross`), the extra wear and the extra mending
  cancelling in the roll. Nobody has paid yet in this statement.
- `paid_age_node`: the paid account. From a `WearNode`, supplier shares
  adding up to one, and the two feasibility bounds above, the whole
  `PaidAgeNode`: holder payments for each stock add up to its extra
  mending, total holder payments equal total supplier receipts,
  `uses_paid` and `sector_paid` hold on the exact `SectorNode.uses` and
  `SectorNode.goods` lines of the worn network, the final-good value
  left is `yN - ∑ g, extraMend g`, and both after-payment lines are
  nonnegative.
- `age_loop` / `age_loop_paid`: the complete loop with no last date,
  resting on `CoreWear.wear_loop`, with an `AgeNode` at every node, and
  a `PaidAgeNode` at every node where the feasibility bounds hold there.
- `age_witness`: yearly numbers, two sectors. Age wears the first stock
  at 8% a year and the second at 8% plus an extra 4%, on top of use wear
  only on the second; the first sector supplies all the extra mending
  and receives a positive amount at every node, the second receives
  nothing, total holder payments are that same positive amount, and the
  paid account holds at every node where the feasibility bounds hold.

## NEGATIVE

- `unpaid_NEGATIVE`: drop the payment for the extra mending. Then a
  stock's return is the core's return less its own extra age rate
  (`unpaid_eq`), so two stocks with unlike extra age rates return unlike
  amounts and no single return is right for both. This is the node form
  of `CoreSectors.unlike_wear_NEGATIVE`.
- `paid_on_top_NEGATIVE`: keep every old use of output and add the extra
  mending as a further use. The uses then exceed output by exactly the
  extra mending. A named use must give way; in `PaidAgeNode` it is
  `eats`, by exactly `∑ g, extraMend g`.
- `eats_cannot_always_pay` and `supplier_line_cannot_always_pay`: at any
  node there are extra age rates whose extra mending exceeds the whole
  `eats` line, and rates whose supplier receipts exceed the whole
  final-good value line. The feasibility bounds in `paid_age_node`
  cannot be dropped or proved for arbitrary `ε` on the same plan.
-/

namespace CoreAgeWearSuppliers

open Finset CoreSectors CoreWear CoreFirms
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk
  CompleteLoopRepairTree CompleteLoopRepairLedger CompleteLoopRepairInfinite CompleteLoopNodeRange
  CompleteLoopVoteTreeHouse CompleteLoopVoteMarket CompleteLoopVoteEconomy CompleteLoopVoteTree
  CompleteLoopVoteTreeRange CompleteLoopVoteTight CompleteLoopVoteNode CompleteLoopVoteTreeChain
  CompleteLoopVoteTreeCut CompleteLoopVoteTreeJoin CrraGeneralSigma CoreJointTuple

universe u

variable {G : Type*} [Fintype G] [DecidableEq G]

section Node

variable {Nd I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
variable (N : Net G) (ν ε : G → ℝ) (Ssup : G → G → ℝ) (V : VTree Nd I κ J) (z : Plan Nd)
  (a : I → Nd → ℝ)

/-- **The extra mending a stock needs** because it ages faster: its extra
age rate times the stock, in units of the final good. -/
noncomputable def extraMend (n : Nd) (g : G) : ℝ :=
  ε g * stock (worn N ν) V z n g

/-- **A stock's whole rate of wear**: the common age rate and use wear of
`CoreWear.rate`, and its own extra age rate. -/
noncomputable def ageRate (n : Nd) (g : G) : ℝ :=
  rate N ν V z n g + ε g

/-- **What a supplier receives** for extra mending at a node: sector `h`
supplies the part `Ssup h g` of each sector `g`'s extra mending. -/
noncomputable def supplierReceipts (n : Nd) (h : G) : ℝ :=
  ∑ g, Ssup h g * extraMend N ν ε V z n g

/-- **The return on a stock whose extra age wear nobody pays to mend**:
the `WearNode.returns` expression at the whole rate, with no extra
mending paid in. -/
noncomputable def unpaidRet (n : Nd) (g : G) : ℝ :=
  (N.α g * (pr' (worn N ν) V z n g * made (worn N ν) V z n g) + mend N ν V z n g
    - pK N g * (z n 2 * V.lam n * yN V plain z n)
    + pK N g * (rnN V plain z n - iN V plain z n)) / stock (worn N ν) V z n g
    + (1 - ageRate N ν ε V z n g)

/-- **What a holder pays** for the extra mending of the stocks it holds, by
claim share in each stock, in units of the final good. This is charged
against the holder's `eats` line in `PaidAgeNode.uses_paid`. -/
noncomputable def holderPay (n : Nd) (j : I) : ℝ :=
  ∑ g, extraMend N ν ε V z n g
    * (claim (worn N ν) V a n g j / stock (worn N ν) V z n g)

/-- **What a holder eats after paying** for extra mending: its `eats` line
less its holder payment. -/
noncomputable def eatsAfter (n : Nd) (j : I) : ℝ :=
  eats V z a j n - holderPay N ν ε V z a n j

/-- **The final-good value a supplier has left** after supplying extra
mending: the value at `pr'` of its `toFinal` line in `SectorNode.goods`,
less its supplier receipts. The receipts replace this part of its
final-good sales value; they are not income on top of its sales. -/
noncomputable def toFinalValueAfter (n : Nd) (h : G) : ℝ :=
  pr' (worn N ν) V z n h
      * toFinal (worn N ν) (kN V plain z n) V.P.Lbar (used V z n) h
    - supplierReceipts N ν ε Ssup V z n h

/-- **A node where stocks age at unlike rates and suppliers mend the extra
wear.** This is the unpaid account: nobody has paid for the extra mending
yet. The paid account is `PaidAgeNode`. -/
structure AgeNode (n : Nd) : Prop where
  /-- the sectors, stocks, use wear and owners, as in `CoreWear` -/
  wear : WearNode N ν V z a n
  /-- each stock at the next date is the old one, less its whole rate of
  wear, and what is put into it: mending, extra mending, new capital -/
  roll_age : ∀ k, V.tr.par k = some n → ∀ g, stock (worn N ν) V z k g
    = stock (worn N ν) V z n g - ageRate N ν ε V z n g * stock (worn N ν) V z n g
      + (mend N ν V z n g + extraMend N ν ε V z n g + newCap (worn N ν) V z n g)
  /-- the same for each holder: the whole wear and both mendings fall on
  the owners of that stock, by share -/
  roll_claim_age : ∀ k, V.tr.par k = some n → ∀ g j, claim (worn N ν) V a k g j
    = claim (worn N ν) V a n g j - ageRate N ν ε V z n g * claim (worn N ν) V a n g j
      + ((mend N ν V z n g + extraMend N ν ε V z n g)
          * (claim (worn N ν) V a n g j / stock (worn N ν) V z n g)
        + newClaim (worn N ν) V a n g j)
  /-- supplier receipts add up to the whole extra mending -/
  receipts_sum : ∑ h, supplierReceipts N ν ε Ssup V z n h
    = ∑ g, extraMend N ν ε V z n g
  /-- gross of any payment by the holders, every stock returns the same,
  the core's return: extra wear and its mending cancel in the roll. Net
  of the holder payment per unit of stock the return is the core's
  return less `ε g` (`net_of_payment`) -/
  returns_gross : ∀ g, (N.α g * (pr' (worn N ν) V z n g * made (worn N ν) V z n g)
        + mend N ν V z n g + extraMend N ν ε V z n g
        - pK N g * (z n 2 * V.lam n * yN V plain z n)
        + pK N g * (rnN V plain z n - iN V plain z n)) / stock (worn N ν) V z n g
      + (1 - ageRate N ν ε V z n g) = (nums V plain z).1 n

/-- **A node where the extra mending is paid for, on exact balance lines.**
Holders pay by claim share out of the `eats` line of `SectorNode.uses`
for the worn network, and supplier receipts are credited against the
supplier's final-good value line in `SectorNode.goods` for the worn
network. The after-payment lines are nonnegative: that feasibility is
assumed in `paid_age_node`, not proved for arbitrary extra age rates. -/
structure PaidAgeNode (n : Nd) : Prop extends AgeNode N ν ε Ssup V z a n where
  /-- holder payments for one stock add up to its extra mending -/
  pay_stock : ∀ g, ∑ j, extraMend N ν ε V z n g
      * (claim (worn N ν) V a n g j / stock (worn N ν) V z n g)
    = extraMend N ν ε V z n g
  /-- total holder payments are total supplier receipts: no leak between
  the payer line and the receiver line -/
  pay_total : ∑ j, holderPay N ν ε V z a n j
    = ∑ h, supplierReceipts N ν ε Ssup V z n h
  /-- the exact `SectorNode.uses` line of the worn network, with `eats`
  reduced by the holder payments and the extra mending named as a use of
  output; every other use is the core's, unchanged -/
  uses_paid : ∑ j, eatsAfter N ν ε V z a n j
      + (∑ g, newCap (worn N ν) V z n g) + iN V plain z n
      + V.lam n * yN V plain z n + V.prod.uc * used V z n
      + ∑ g, extraMend N ν ε V z n g
    = yN V plain z n
  /-- the exact `SectorNode.goods` line of the worn network for a
  supplier, valued at `pr'`: its sales are intermediate sales, the
  final-good value left, and its supplier receipts -/
  sector_paid : ∀ h, pr' (worn N ν) V z n h * made (worn N ν) V z n h
    = pr' (worn N ν) V z n h
        * (∑ g, inter (worn N ν) (kN V plain z n) V.P.Lbar (used V z n) h g)
      + toFinalValueAfter N ν ε Ssup V z n h
      + supplierReceipts N ν ε Ssup V z n h
  /-- the final-good value left, over all sectors, is output less the
  whole extra mending -/
  final_value_after : ∑ h, toFinalValueAfter N ν ε Ssup V z n h
    = yN V plain z n - ∑ g, extraMend N ν ε V z n g
  /-- no holder eats a negative amount after paying -/
  eats_after_nonneg : ∀ j, 0 ≤ eatsAfter N ν ε V z a n j
  /-- no supplier's final-good value line is overdrawn by its receipts -/
  final_value_after_nonneg : ∀ h, 0 ≤ toFinalValueAfter N ν ε Ssup V z n h

variable {N ν ε Ssup V z a}

/-- **Supplier receipts add up (PROVED)**, when the shares for each stock
add up to one. -/
theorem receipts_add_up (hS : ∀ g, ∑ h, Ssup h g = 1) (n : Nd) :
    ∑ h, supplierReceipts N ν ε Ssup V z n h = ∑ g, extraMend N ν ε V z n g := by
  unfold supplierReceipts
  rw [sum_comm]
  exact sum_congr rfl fun g _ => by rw [← sum_mul, hS g, one_mul]

/-- **Unlike age wear at a node, mended by suppliers (PROVED).** From a
`WearNode` and supplier shares adding up to one, the whole `AgeNode`. -/
theorem age_node {n : Nd} (h : WearNode N ν V z a n) (hS : ∀ g, ∑ h, Ssup h g = 1) :
    AgeNode N ν ε Ssup V z a n := by
  refine ⟨h, fun k hk g => ?_, fun k hk g j => ?_, receipts_add_up hS n, fun g => ?_⟩
  · rw [h.roll k hk g]
    unfold ageRate extraMend
    ring
  · rw [h.roll_claim k hk g j]
    unfold ageRate extraMend
    have hS' : stock (worn N ν) V z n g ≠ 0 := (h.sectors.stocks.1 g).ne'
    field_simp
    ring
  · have hS' : stock (worn N ν) V z n g ≠ 0 := (h.sectors.stocks.1 g).ne'
    have hr := h.returns g
    unfold ageRate extraMend
    field_simp at hr ⊢
    linarith [hr]

/-- **Unpaid extra age wear comes straight off the return (PROVED).** -/
theorem unpaid_eq {n : Nd} (h : WearNode N ν V z a n) (g : G) :
    unpaidRet N ν ε V z n g = (nums V plain z).1 n - ε g := by
  have hr := h.returns g
  unfold unpaidRet ageRate
  linarith [hr]

/-- **NEGATIVE: unlike age wear with nobody paying (PROVED).** Drop the
payment for extra mending. Two stocks with unlike extra age rates then
return unlike amounts (`unpaid_eq`), so no single return is right for
both. -/
theorem unpaid_NEGATIVE {n : Nd} (h : WearNode N ν V z a n) {g h' : G}
    (hne : ε g ≠ ε h') :
    ¬ ∃ R, ∀ i, unpaidRet N ν ε V z n i = R := by
  rintro ⟨R, hR⟩
  have hg := hR g
  have hh := hR h'
  rw [unpaid_eq h g] at hg
  rw [unpaid_eq h h'] at hh
  exact hne (by linarith [hg, hh])

/-- **The value of a sector's final-good line (PROVED).** At `pr'`, the
`toFinal` line of the worn network is worth the sector's part `θ h` of
output. This is the line supplier receipts are credited against. -/
theorem toFinal_value (hl : ∀ g, 0 < lam N g) (n : Nd) (h : G) :
    pr' (worn N ν) V z n h
        * toFinal (worn N ν) (kN V plain z n) V.P.Lbar (used V z n) h
      = N.θ h * yN V plain z n := by
  have hlam : lam (worn N ν) h ≠ 0 := (hl h).ne'
  have hgross : gross (worn N ν) (kN V plain z n) V.P.Lbar (used V z n) h ≠ 0 :=
    (gross_pos (worn N ν) _ _ _ h).ne'
  unfold pr' price toFinal
  show lam (worn N ν) h * yN V plain z n
        / gross (worn N ν) (kN V plain z n) V.P.Lbar (used V z n) h
      * (N.θ h / lam (worn N ν) h
        * gross (worn N ν) (kN V plain z n) V.P.Lbar (used V z n) h)
    = N.θ h * yN V plain z n
  field_simp [hlam, hgross]
  ring

/-- **Holder payments for one stock add up to its extra mending
(PROVED)**, by claim share, from `SectorNode.owned` of the worn network. -/
theorem holderPay_sum_stock {n : Nd} (h : WearNode N ν V z a n) (g : G) :
    ∑ j, extraMend N ν ε V z n g
        * (claim (worn N ν) V a n g j / stock (worn N ν) V z n g)
      = extraMend N ν ε V z n g := by
  have hstock : stock (worn N ν) V z n g ≠ 0 := (h.sectors.stocks.1 g).ne'
  have heach : ∀ j : I, extraMend N ν ε V z n g
        * (claim (worn N ν) V a n g j / stock (worn N ν) V z n g)
      = (extraMend N ν ε V z n g / stock (worn N ν) V z n g)
        * claim (worn N ν) V a n g j := fun j => by ring
  rw [sum_congr rfl fun j _ => heach j, ← mul_sum, h.sectors.owned g,
    div_mul_cancel₀ _ hstock]

/-- **Total holder payments are the whole extra mending (PROVED).** -/
theorem holderPay_total {n : Nd} (h : WearNode N ν V z a n) :
    ∑ j, holderPay N ν ε V z a n j = ∑ g, extraMend N ν ε V z n g := by
  unfold holderPay
  rw [sum_comm]
  exact sum_congr rfl fun g _ => holderPay_sum_stock h g

/-- **Unlike age wear at a node, mended by suppliers and paid for
(PROVED, conditional on feasibility).** From a `WearNode`, supplier shares
adding up to one, each holder's payment fitting its `eats` line and each
supplier's receipts fitting its final-good value line, the whole
`PaidAgeNode`. The payment lines are the `eats` line of
`SectorNode.uses` and the `toFinal` value line of `SectorNode.goods`,
both for the worn network, reused by name through `h.sectors`. -/
theorem paid_age_node (r : NetReg N) (hl : ∀ g, 0 < lam N g) {n : Nd}
    (h : WearNode N ν V z a n) (hS : ∀ g, ∑ h, Ssup h g = 1)
    (hpay : ∀ j, holderPay N ν ε V z a n j ≤ eats V z a j n)
    (hsup : ∀ h, supplierReceipts N ν ε Ssup V z n h
      ≤ pr' (worn N ν) V z n h
        * toFinal (worn N ν) (kN V plain z n) V.P.Lbar (used V z n) h) :
    PaidAgeNode N ν ε Ssup V z a n := by
  refine ⟨age_node h hS, fun g => holderPay_sum_stock h g, ?_, ?_, fun h' => ?_, ?_,
    fun j => sub_nonneg.2 (hpay j), fun h' => sub_nonneg.2 (hsup h')⟩
  · rw [holderPay_total h, receipts_add_up hS n]
  · have huses := h.sectors.uses
    have heats : ∑ j, eatsAfter N ν ε V z a n j
        = ∑ j, eats V z a j n - ∑ g, extraMend N ν ε V z n g := by
      unfold eatsAfter
      rw [sum_sub_distrib, holderPay_total h]
    rw [heats]
    linarith [huses]
  · have hgoods := h.sectors.goods h'
    have hmul := congrArg (fun x => pr' (worn N ν) V z n h' * x) hgoods
    rw [mul_add] at hmul
    unfold toFinalValueAfter
    linarith [hmul]
  · have hsum : ∑ h, pr' (worn N ν) V z n h
          * toFinal (worn N ν) (kN V plain z n) V.P.Lbar (used V z n) h
        = yN V plain z n := by
      rw [sum_congr rfl fun h _ => toFinal_value hl n h, ← sum_mul, r.θ_sum, one_mul]
    unfold toFinalValueAfter
    rw [sum_sub_distrib, hsum, receipts_add_up hS n]

/-- **Net of the holder payment, a stock returns less by its extra age
rate (PROVED).** The gross return in `AgeNode.returns_gross` less the
extra mending per unit of stock, which is what its holders pay, is the
core's return less `ε g`: paying for the mending makes the stock whole,
it does not make net returns equal across unlike age rates. -/
theorem net_of_payment {n : Nd} (h : WearNode N ν V z a n) (g : G) :
    (N.α g * (pr' (worn N ν) V z n g * made (worn N ν) V z n g)
        + mend N ν V z n g + extraMend N ν ε V z n g
        - pK N g * (z n 2 * V.lam n * yN V plain z n)
        + pK N g * (rnN V plain z n - iN V plain z n)) / stock (worn N ν) V z n g
      + (1 - ageRate N ν ε V z n g)
      - extraMend N ν ε V z n g / stock (worn N ν) V z n g
    = (nums V plain z).1 n - ε g := by
  have hstock : stock (worn N ν) V z n g ≠ 0 := (h.sectors.stocks.1 g).ne'
  have heq : (N.α g * (pr' (worn N ν) V z n g * made (worn N ν) V z n g)
        + mend N ν V z n g + extraMend N ν ε V z n g
        - pK N g * (z n 2 * V.lam n * yN V plain z n)
        + pK N g * (rnN V plain z n - iN V plain z n)) / stock (worn N ν) V z n g
      + (1 - ageRate N ν ε V z n g)
      - extraMend N ν ε V z n g / stock (worn N ν) V z n g
    = unpaidRet N ν ε V z n g := by
    unfold unpaidRet
    field_simp [hstock]
    ring
  rw [heq, unpaid_eq h g]

/-- **NEGATIVE: the extra mending cannot be added on top of the old uses
(PROVED).** Keep every use in `SectorNode.uses` of the worn network and
add the extra mending as a further use: the uses exceed output. A named
use must give way by exactly the extra mending; in `PaidAgeNode` it is
`eats`. -/
theorem paid_on_top_NEGATIVE {n : Nd} (h : WearNode N ν V z a n)
    (hpos : 0 < ∑ g, extraMend N ν ε V z n g) :
    ¬ (∑ j, eats V z a j n + (∑ g, newCap (worn N ν) V z n g) + iN V plain z n
        + V.lam n * yN V plain z n + V.prod.uc * used V z n
        + ∑ g, extraMend N ν ε V z n g
      = yN V plain z n) := by
  intro heq
  have huses := h.sectors.uses
  linarith [huses, heq, hpos]

/-- **NEGATIVE: the `eats` line cannot always pay (PROVED).** At any node
there are extra age rates whose whole extra mending exceeds everything
holders eat there, so the feasibility bound in `paid_age_node` cannot be
proved for arbitrary `ε` on the same plan. -/
theorem eats_cannot_always_pay [Nonempty G] {n : Nd} (h : WearNode N ν V z a n) :
    ∃ ε' : G → ℝ, ∑ j, eats V z a j n < ∑ g, extraMend N ν ε' V z n g := by
  obtain ⟨g0⟩ := ‹Nonempty G›
  have hK : 0 < kN V plain z n := by
    rw [← h.sectors.stocks.2]
    exact sum_pos (fun g _ => h.sectors.stocks.1 g) ⟨g0, mem_univ g0⟩
  refine ⟨fun _ => (|∑ j, eats V z a j n| + 1) / kN V plain z n, ?_⟩
  unfold extraMend
  beta_reduce
  rw [← mul_sum, h.sectors.stocks.2, div_mul_cancel₀ _ hK.ne']
  have habs := le_abs_self (∑ j, eats V z a j n)
  linarith [habs]

/-- **NEGATIVE: the final-good value line cannot always credit the
receipts (PROVED).** At any node there are extra age rates whose supplier
receipts exceed the whole final-good value line, so the supplier
feasibility bound in `paid_age_node` cannot be proved for arbitrary `ε`
on the same plan. -/
theorem supplier_line_cannot_always_pay [Nonempty G] (r : NetReg N)
    (hl : ∀ g, 0 < lam N g) {n : Nd} (h : WearNode N ν V z a n)
    (hS : ∀ g, ∑ h, Ssup h g = 1) :
    ∃ ε' : G → ℝ, ∑ h, pr' (worn N ν) V z n h
          * toFinal (worn N ν) (kN V plain z n) V.P.Lbar (used V z n) h
        < ∑ h, supplierReceipts N ν ε' Ssup V z n h := by
  obtain ⟨g0⟩ := ‹Nonempty G›
  have hK : 0 < kN V plain z n := by
    rw [← h.sectors.stocks.2]
    exact sum_pos (fun g _ => h.sectors.stocks.1 g) ⟨g0, mem_univ g0⟩
  have hsum : ∑ h, pr' (worn N ν) V z n h
        * toFinal (worn N ν) (kN V plain z n) V.P.Lbar (used V z n) h
      = yN V plain z n := by
    rw [sum_congr rfl fun h _ => toFinal_value hl n h, ← sum_mul, r.θ_sum, one_mul]
  refine ⟨fun _ => (|yN V plain z n| + 1) / kN V plain z n, ?_⟩
  rw [hsum, receipts_add_up hS n]
  unfold extraMend
  beta_reduce
  rw [← mul_sum, h.sectors.stocks.2, div_mul_cancel₀ _ hK.ne']
  have habs := le_abs_self (yN V plain z n)
  linarith [habs]

end Node

/-! ## No last date -/

section Loop

variable {S : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  [DecidableEq J] [Fintype S]

/-- **The complete loop with stocks ageing at unlike rates, mended by
named suppliers, and no last date (PROVED).** Any extra age rates and any
supplier shares: the loop of `CoreWear.wear_loop`, with an `AgeNode` at
every node. This is the unpaid account; the paid account at a node is
`paid_age_node`, and in the loop `age_loop_paid`. -/
theorem age_loop [Nonempty G] [DecidableEq S] [Nonempty S] [Nonempty I] {N : Net G}
    (r : NetReg N) (hl : ∀ g, 0 < lam N g) {ν ε : G → ℝ} (hν : ∀ g, ν g < 1)
    {Ssup : G → G → ℝ} (hS : ∀ g, ∑ h, Ssup h g = 1) {D : VData I κ J}
    {e : S → Disturbance} {x0 : InstitutionalState} {f : LevyRule S} {P : List S → S → ℝ}
    {u lbar : ℝ} {k : ℕ} (b : VoteBase D lbar) (hc : D.thi * lbar < sα N)
    (hw : (1 - D.tlo) * lbar < sω N)
    (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1) (hu : 0 ≤ u)
    (hx0 : InstitutionalViability x0) (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hlev : ∀ n : IHist S, (levyAt e x0 f (ihl n) : ℝ) * u ≤ lbar)
    (hrow : ∀ n, row (itree S) (fun n => switchAt e x0 f (ihl n)) n ≤ k) :
    ∃ (m0 M cT ch : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ), 0 < m0 ∧ 0 < cT ∧
      SectorLoop (worn N ν) e x0 f P D u cT z a ∧
      (∀ n, AgeNode N ν ε Ssup
        (voteOn (itree S) ihl e x0 f P (netD (worn N ν) D) u fun _ => cT) z a n) ∧
      (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ ∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch := by
  obtain ⟨m0, M, cT, ch, z, a, h1, h2, h3, h4, h5, h6⟩ :=
    wear_loop r hl hν b hc hw hj hu hx0 hP hP1 hlev hrow
  exact ⟨m0, M, cT, ch, z, a, h1, h2, h3, fun n => age_node (h4 n) hS, h5, h6⟩

/-- **The complete loop with the extra mending paid for where it fits
(PROVED, conditional on feasibility at the node).** The loop of
`age_loop`, and at every node where each holder's payment fits its
`eats` line and each supplier's receipts fit its final-good value line,
the paid account `PaidAgeNode` on the exact `SectorNode.uses` and
`SectorNode.goods` lines. The loop, votes and optimality still belong to
the original plan; an equilibrium re-solved for `eatsAfter` is OPEN. -/
theorem age_loop_paid [Nonempty G] [DecidableEq S] [Nonempty S] [Nonempty I] {N : Net G}
    (r : NetReg N) (hl : ∀ g, 0 < lam N g) {ν ε : G → ℝ} (hν : ∀ g, ν g < 1)
    {Ssup : G → G → ℝ} (hS : ∀ g, ∑ h, Ssup h g = 1) {D : VData I κ J}
    {e : S → Disturbance} {x0 : InstitutionalState} {f : LevyRule S} {P : List S → S → ℝ}
    {u lbar : ℝ} {k : ℕ} (b : VoteBase D lbar) (hc : D.thi * lbar < sα N)
    (hw : (1 - D.tlo) * lbar < sω N)
    (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1) (hu : 0 ≤ u)
    (hx0 : InstitutionalViability x0) (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hlev : ∀ n : IHist S, (levyAt e x0 f (ihl n) : ℝ) * u ≤ lbar)
    (hrow : ∀ n, row (itree S) (fun n => switchAt e x0 f (ihl n)) n ≤ k) :
    ∃ (m0 M cT ch : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ), 0 < m0 ∧ 0 < cT ∧
      SectorLoop (worn N ν) e x0 f P D u cT z a ∧
      (∀ n, AgeNode N ν ε Ssup
        (voteOn (itree S) ihl e x0 f P (netD (worn N ν) D) u fun _ => cT) z a n) ∧
      (∀ n, (∀ j, holderPay N ν ε
            (voteOn (itree S) ihl e x0 f P (netD (worn N ν) D) u fun _ => cT) z a n j
          ≤ eats (voteOn (itree S) ihl e x0 f P (netD (worn N ν) D) u fun _ => cT)
            z a j n) →
        (∀ h, supplierReceipts N ν ε Ssup
            (voteOn (itree S) ihl e x0 f P (netD (worn N ν) D) u fun _ => cT) z n h
          ≤ pr' (worn N ν)
              (voteOn (itree S) ihl e x0 f P (netD (worn N ν) D) u fun _ => cT) z n h
            * toFinal (worn N ν)
              (kN (voteOn (itree S) ihl e x0 f P (netD (worn N ν) D) u fun _ => cT)
                plain z n)
              (voteOn (itree S) ihl e x0 f P (netD (worn N ν) D) u fun _ => cT).P.Lbar
              (used (voteOn (itree S) ihl e x0 f P (netD (worn N ν) D) u fun _ => cT)
                z n) h) →
        PaidAgeNode N ν ε Ssup
          (voteOn (itree S) ihl e x0 f P (netD (worn N ν) D) u fun _ => cT) z a n) ∧
      (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ ∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch := by
  obtain ⟨m0, M, cT, ch, z, a, h1, h2, h3, h4, h5, h6⟩ :=
    wear_loop r hl hν b hc hw hj hu hx0 hP hP1 hlev hrow
  exact ⟨m0, M, cT, ch, z, a, h1, h2, h3, fun n => age_node (h4 n) hS,
    fun n hpay hsup => paid_age_node r hl (h4 n) hS hpay hsup, h5, h6⟩

end Loop

/-! ## Witness -/

section Witness

open CompleteLoopTreeRangeWitness CompleteLoopVoteTreeWitness CompleteLoopCapitalRange

/-- The second stock ages an extra 4% a year; the first does not. -/
noncomputable def ageW : Fin 2 → ℝ := ![0, 1 / 25]

/-- The first sector supplies all the extra mending, for both stocks. -/
noncomputable def supW : Fin 2 → Fin 2 → ℝ := !![1, 1; 0, 0]

theorem supW_sum (g : Fin 2) : ∑ h, supW h g = 1 := by
  fin_cases g <;> norm_num [supW, Fin.sum_univ_two]

/-- **Witness (PROVED).** Yearly numbers, two sectors, real cuts. Use wears
only the second stock (`CoreWear.useW`); age wears the first at 8% a year
and the second at 8% plus an extra 4%. The first sector supplies all the
extra mending and receives a positive amount at every node; the second
receives nothing. Total holder payments are that same positive amount,
so the payer line and the receiver line match in the witness, and the
paid account holds at every node where the feasibility bounds hold
there. The loop holds at every node. -/
theorem age_witness : ∃ (cT : ℝ) (z : Plan (IHist Bool)) (a : Fin 2 → IHist Bool → ℝ),
    SectorLoop (worn twoN useW) shock canonicalInstitutionalState
      (tightRule canonicalInstitutionalState) cutP ownD (1 / 10000) cT z a ∧
    ∀ n, let V := voteOn (itree Bool) ihl shock canonicalInstitutionalState
          (tightRule canonicalInstitutionalState) cutP (netD (worn twoN useW) ownD) (1 / 10000)
          fun _ => cT
      AgeNode twoN useW ageW supW V z a n ∧ ageRate twoN useW ageW V z n 0 = 2 / 25 ∧
        2 / 25 + 1 / 25 < ageRate twoN useW ageW V z n 1 ∧
        0 < supplierReceipts twoN useW ageW supW V z n 0 ∧
        supplierReceipts twoN useW ageW supW V z n 1 = 0 ∧
        0 < ∑ j, holderPay twoN useW ageW V z a n j ∧
        (∑ j, holderPay twoN useW ageW V z a n j)
          = supplierReceipts twoN useW ageW supW V z n 0 ∧
        ((∀ j, holderPay twoN useW ageW V z a n j ≤ eats V z a j n) →
          (∀ h, supplierReceipts twoN useW ageW supW V z n h
            ≤ pr' (worn twoN useW) V z n h
              * toFinal (worn twoN useW) (kN V plain z n) V.P.Lbar (used V z n) h) →
          PaidAgeNode twoN useW ageW supW V z a n) := by
  obtain ⟨h1, h2, -⟩ := twoN_parts
  have hv := canonical_institutional_viability
  have hP : ∀ (h : List Bool) (s : Bool), 0 < cutP h s := fun _ s => by cases s <;> norm_num [cutP]
  obtain ⟨m0, M, cT, ch, z, a, -, -, h3, h4, -, -⟩ := age_loop (S := Bool) (ε := ageW) (Ssup := supW)
    (e := shock) (x0 := canonicalInstitutionalState) (P := cutP) (u := 1 / 10000)
    (f := tightRule canonicalInstitutionalState) (k := 1) twoN_reg twoN_pos useW_lt supW_sum
    ownD_base
    (by rw [h1]; norm_num [ownD, yearD]) (by rw [h2]; norm_num [ownD, yearD])
    (fun j => Or.inl (by show (0 : ℝ) < 1 / 2; norm_num)) (by norm_num) hv hP
    (fun _ => by norm_num [cutP])
    (fun n => by
      have h1 : levyAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState)
          (ihl n) ≤ 200 := by
        show (if _ then 2 * 100 else 100) ≤ 200
        split_ifs <;> norm_num
      have h2 : (levyAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState)
          (ihl n) : ℝ) ≤ 200 := by exact_mod_cast h1
      linarith)
    (raise_row_inf hP hv fun h s _ hc => ((tight_stock hv canonical_tight.1
      (fun s => by cases s <;> decide) h).2.2.2 s).2 hc)
  have hb := net_base (worn_reg twoN_reg useW_lt) twoN_pos ownD_base
    (by show _ < sα twoN; rw [h1]; norm_num [ownD, yearD])
    (by show _ < sω twoN; rw [h2]; norm_num [ownD, yearD])
  refine ⟨cT, z, a, h3, fun n => ?_⟩
  have hK := (h3.loop.chain n).1.owned.1
  have hY := hb.mreg.Y_pos (h3.loop.chain n).1.room hK
  have hδ : ownD.P.δ = 2 / 25 := by norm_num [ownD, yearD, scarceP, ordP]
  have hstock : ∀ g, 0 < stock (worn twoN useW)
      (voteOn (itree Bool) ihl shock canonicalInstitutionalState
        (tightRule canonicalInstitutionalState) cutP (netD (worn twoN useW) ownD) (1 / 10000)
        fun _ => cT) z n g := fun g => ((h4 n).wear.sectors.stocks.1 g)
  have hrec0 : 0 < supplierReceipts twoN useW ageW supW
      (voteOn (itree Bool) ihl shock canonicalInstitutionalState
        (tightRule canonicalInstitutionalState) cutP (netD (worn twoN useW) ownD) (1 / 10000)
        fun _ => cT) z n 0 := by
    unfold supplierReceipts extraMend
    rw [Fin.sum_univ_two]
    have e0 : supW 0 0 * (ageW 0 * stock (worn twoN useW)
        (voteOn (itree Bool) ihl shock canonicalInstitutionalState
          (tightRule canonicalInstitutionalState) cutP (netD (worn twoN useW) ownD) (1 / 10000)
          fun _ => cT) z n 0) = 0 := by norm_num [supW, ageW]
    have e1 : supW 0 1 * (ageW 1 * stock (worn twoN useW)
        (voteOn (itree Bool) ihl shock canonicalInstitutionalState
          (tightRule canonicalInstitutionalState) cutP (netD (worn twoN useW) ownD) (1 / 10000)
          fun _ => cT) z n 1)
        = (1 / 25) * stock (worn twoN useW)
          (voteOn (itree Bool) ihl shock canonicalInstitutionalState
            (tightRule canonicalInstitutionalState) cutP (netD (worn twoN useW) ownD) (1 / 10000)
            fun _ => cT) z n 1 := by norm_num [supW, ageW]
    rw [e0, e1, zero_add]
    exact mul_pos (by norm_num) (hstock 1)
  have hrec1 : supplierReceipts twoN useW ageW supW
      (voteOn (itree Bool) ihl shock canonicalInstitutionalState
        (tightRule canonicalInstitutionalState) cutP (netD (worn twoN useW) ownD) (1 / 10000)
        fun _ => cT) z n 1 = 0 := by
    unfold supplierReceipts
    rw [Fin.sum_univ_two]
    norm_num [supW]
  have hpaytotal : (∑ j, holderPay twoN useW ageW
        (voteOn (itree Bool) ihl shock canonicalInstitutionalState
          (tightRule canonicalInstitutionalState) cutP (netD (worn twoN useW) ownD) (1 / 10000)
          fun _ => cT) z a n j)
      = supplierReceipts twoN useW ageW supW
        (voteOn (itree Bool) ihl shock canonicalInstitutionalState
          (tightRule canonicalInstitutionalState) cutP (netD (worn twoN useW) ownD) (1 / 10000)
          fun _ => cT) z n 0 := by
    rw [holderPay_total (h4 n).wear, ← receipts_add_up supW_sum n, Fin.sum_univ_two, hrec1,
      add_zero]
  refine ⟨h4 n, ?_, ?_, hrec0, hrec1, by rw [hpaytotal]; exact hrec0, hpaytotal,
    fun hpay hsup => paid_age_node twoN_reg twoN_pos (h4 n).wear supW_sum hpay hsup⟩
  · unfold ageRate
    rw [rate_eq twoN_reg useW_lt twoN_pos hK]
    show ownD.P.δ + (0 : ℝ) / (1 - 0) * _ * _ + ageW 0 = _
    rw [hδ]; norm_num [ageW]
  · unfold ageRate
    rw [rate_eq twoN_reg useW_lt twoN_pos hK, h1]
    show _ < ownD.P.δ + (1 / 5 : ℝ) / (1 - 1 / 5) * (3 / 8 / (1 / 2)) * _ + ageW 1
    rw [hδ]
    have hpos : 0 < (1 / 5 : ℝ) / (1 - 1 / 5) * (3 / 8 / (1 / 2))
        * (yN (voteOn (itree Bool) ihl shock canonicalInstitutionalState
            (tightRule canonicalInstitutionalState) cutP (netD (worn twoN useW) ownD) (1 / 10000)
            fun _ => cT) plain z n
          / kN (voteOn (itree Bool) ihl shock canonicalInstitutionalState
            (tightRule canonicalInstitutionalState) cutP (netD (worn twoN useW) ownD) (1 / 10000)
            fun _ => cT) plain z n) :=
      mul_pos (by norm_num) (div_pos hY hK)
    norm_num [ageW] at hpos ⊢
    linarith [hpos]
end Witness

end CoreAgeWearSuppliers

#print axioms CoreAgeWearSuppliers.receipts_add_up
#print axioms CoreAgeWearSuppliers.age_node
#print axioms CoreAgeWearSuppliers.unpaid_NEGATIVE
#print axioms CoreAgeWearSuppliers.age_loop
#print axioms CoreAgeWearSuppliers.toFinal_value
#print axioms CoreAgeWearSuppliers.holderPay_total
#print axioms CoreAgeWearSuppliers.paid_age_node
#print axioms CoreAgeWearSuppliers.net_of_payment
#print axioms CoreAgeWearSuppliers.paid_on_top_NEGATIVE
#print axioms CoreAgeWearSuppliers.eats_cannot_always_pay
#print axioms CoreAgeWearSuppliers.supplier_line_cannot_always_pay
#print axioms CoreAgeWearSuppliers.age_loop_paid
#print axioms CoreAgeWearSuppliers.age_witness
