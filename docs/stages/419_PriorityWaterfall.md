# Stage 419: any number of creditor classes; priority versus pro rata

Status: PROVED

File: [`formal/PriorityWaterfall.lean`](../../formal/PriorityWaterfall.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 8 clean audits).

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
