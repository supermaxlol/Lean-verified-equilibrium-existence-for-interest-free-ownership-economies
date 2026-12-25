# Who pays for the institution, and what keeps it in order

Module: `InstitutionStaysIn.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

Stages 1861 to 1864 and 1951 prove that a repaired institution stays in order. They say
what they leave out: shocks beyond eight named ones, new rules, the feedback on the people
who seek access, and where the money comes from. Stages 1812, 1871 and 1875 leave the money
open too. This file adds each to what the core has.

## Results

- `households_pay` (**PROVED**): at every node with a next one, what the households owe is
  administration, the institution's stock and what a shock destroyed, less the stock it
  had. No household owes more than it has.
- `checkers_paid` (**PROVED**): verification, audit, appeals and upkeep are paid in full at
  a date whose repair is covered, and the capacity Stage 1875 asks for is then there.
- `any_shock` (**PROVED**): no list of shocks is needed. Whatever happens to the date, the
  people in office, the evidence, the proposed archive, the standard, the facility, the
  money and the costs, one covered repair puts the institution in order. `any_path` is the
  same for every date of any run of such shocks.
- `new_rules_inside` (**PROVED**): an institution in order that adopts the next rulebook is
  in order again when the new rules keep the scope and accept the origin of the evidence,
  the next amendment follows the procedure, and appeals under the new rules are answered.
- `person_stays_in` (**PROVED**): with the institution in the state, a person above the
  threshold keeps access while no repair fails.

## Witness and NEGATIVE

- `new_rules_witness`: the older chain's institution adopts its second rulebook.
- `charter_NEGATIVE`: a shock that gives one office every power is outside the list of
  `any_shock`. No action of Stage 1862 repairs it, at any cost.
- `open_case_NEGATIVE`: rules of another version, while a case decided under the old ones is
  open. The institution is out of order, whatever else is done. So open cases have to be
  closed, or decided again under the new rules, before the change.
- `one_closure_NEGATIVE`: one budget cut closes financing for one date. The institution is
  in order from the next date on for good. A person at the threshold never gets back in.
  So a rule that keeps institutions in order does not keep people in.

## Limits

- `households_pay` books the cost of collecting the levy as administration. It has no cost
  of its own. Who complies is in `CheckingAndMoving` and `PriceOfAccess`.
- The levy of a repair is set before the shock is known. When it is too small the repair
  fails. That is `CompleteLoopRepairRisk`.
- The person of `person_stays_in` puts back a given part of output.
- The offices in the charter are not repaired here. Who may repair them is a question about
  law.

## Older gaps this bears on

Some are settled here and some only in part. `docs/OLDER_GAPS.csv` says which, row by row.

- 1812, 1862, 1863, 1864, 1871, 1875: who pays for administration and for the checkers.
- 1861, 1862, 1863, 1864, 1951: shocks beyond the eight, new rules, and the feedback on people.

The older statements and their labels are unchanged. This result stands beside them.
