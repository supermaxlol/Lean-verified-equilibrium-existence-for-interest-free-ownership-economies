# Stage 419: any number of creditor classes; priority versus pro rata

Status: PROVED

File: [`formal/PriorityWaterfall.lean`](../../formal/PriorityWaterfall.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 10 declarations with qualified `#print axioms` lines (8 previously audited, all `[propext, Classical.choice, Quot.sound]`; the 2 witness/NEGATIVE declarations below are single-file checked locally, pending CI)).

## Results
- `total_priority`: an absolute-priority waterfall over any list of claims pays `min r (ΣP)`
  in total.
- `pay_nonneg`, `pay_le`: each class receives between 0 and its claim.
- `priority_head`: a later class receives something only if the class ahead is paid in full.
  The rule is recursive, so this holds at every level.
- `total_prorata`, `same_total`: pro-rata sharing pays the same total.
- Example: claims (6, 6) and capacity 6. Priority pays (6, 0); pro rata pays (3, 3).

## Not claimed
- Which rule is fair or lawful.
- Pricing effects beyond the two classes of stage 416.
- Strategic behaviour by classes.

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `witness_same_total` applies `same_total` and `total_priority` to claims `[6, 6]`, resources `6`: priority `[6, 0]`, pro rata `[3, 3]`, equal totals `6`.
* NEGATIVE: `total_priority_NEGATIVE` drops `∀ P ∈ Ps, 0 ≤ P` with claims `[12, -6]`, resources `6`: waterfall total `0 ≠ min 6 6 = 6`.
* Composition: Composition is within the stage (priority total versus pro-rata total on the same claims); cross-stage composition with stage 416 is OPEN.
* Hollow test: Equality of totals is derived, while the distributions differ as computed. Label unchanged: PROVED.
