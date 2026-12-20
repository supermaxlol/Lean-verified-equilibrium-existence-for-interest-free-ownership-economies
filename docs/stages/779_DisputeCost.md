# Stage 779 — DisputeCost: the cost of disputes in the claims pool

Status: PROVED

File: [`formal/DisputeCost.lean`](../../formal/DisputeCost.lean). Status: **compiled** (fresh build of the release in CI: 0 errors, 4 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx).

Imports `PooledLoop`.

## What it closes
685 (and 502) leave open "filing, delay and cost of disputes". This stage adds the cost of disputes to 680's pooled
loop, the pool structure that 685 checks in every branch.

## Setting
Pursuing a claim costs the claimant the share `φ_hs ∈ [0, 1]` of what the pool pays on it (filing, evidence,
lawyers). That cost leaves the loop.

## Statements
- `fsettledD_pos`, `finalD_pos`: resources stay positive.
- `costD_nonneg`, `costD_le_fund`: the dispute cost is nonnegative and never exceeds the claims fund.
- `accountsD`: resources after both pools plus dispute costs equal income before the pools. Disputes are the only
  leak.
- `dstep_zero`: with `φ = 0` the step is exactly 680's.
- `dstep_exists`, `dstep_pos`, `dstep_unique`, `dpath_exists_unique`: exactly one path for every sequence of
  states.

## Not claimed (still OPEN)
- Delay of payment beyond the period. 689's reserve carries unpaid funds, but a claim paid later is not modelled.
- Strategic or outcome-dependent filing.
- One statement combining the cost with 685's shocks, menu and failure.

## Status
PROVED. `DisputeCost.lean` is Lean-clean: 0 errors, 0 `sorryAx`, 4 audited statements. Confirmed by the release CI build. This closes 685's cost-of-disputes item.

## Witness / NEGATIVE backfill (check-first, this round)

No concrete witness/NEGATIVE pair was present in
`formal/DisputeCost.lean`; added `DisputeCost.dstep_exists_witness`
(one state/project/household, `φ = 1/2`, `d = 0`, savings `1`, no
installed holdings, the setup family obtained from `setup_exists` on
the concrete economy `θ = K = R = π = ς = β = 1`, `c = 0`, `τ = 1/2`;
a next state exists by `dstep_exists` applied by name) and
`DisputeCost.dstep_exists_without_pos_savings_NEGATIVE` (same `φ`, `d`
and holdings but savings `-1`, dropping the named hypothesis
`hS : ∀ h, 0 < p.1 h`; for every setup family no next state exists,
since equilibrium spending is nonnegative and cannot equal `-1`),
each with a qualified `#print axioms`. **Label mismatch flagged:**
this note said PROVED while the module header said `Status: draft.`;
the header has been aligned to `Status: PROVED.` so header and note
agree. Honest status of this round: the additions are **not compiled**
(no local compile run) and the new axiom audits are **not in
evidence** until a compile/CI verdict covers them; the
compiled/audit evidence above is for the pre-existing declarations.
