# Stage 1345: DisputeAppealAndResolution

**Status: PARTIAL.** Integrated in v2.32. Not compiled in this backfill round
(no local compile run; CI compiles the integrated library).

## Target

Closure map: 1345 DisputeAppealAndResolution, partial — base 1219 appeals,
1223 escrow waterfall, 1214 priority, 1215 resolution, 1234 governance
appeals. Gap: one dispute-to-resolution path in the canonical economy. This
draft states that path at one package over the landed subsystem records.
Binding to the Stage 1317 canonical state awaits its integration (1317 is
itself a stage integrated in v2.32 and is not imported; neither are the 1343–1344
drafts).

## Module

`DisputeAppealAndResolution.lean`, 922 lines, 35 declarations, 35 qualified
`#print axioms` lines matching the declarations in order. Imports only landed
modules: `DynamicComputeRecognitionAppeals` (1219),
`ComputeEscrowReserveWaterfall` (1223),
`ComputeSupplierOwnerLossPriority` (1214), `ComputeEnterpriseResolution`
(1215), `ComputeGovernanceAppeals` (1234). Every cited name and signature was
checked against the landed files; legs compose the landed theorems rather
than restating their proofs.

## Headline

`dispute_to_resolution_path`: at one `DisputePackage` tuple (1219
`AppealProcess`, 1234 `GovernanceAppeal`, 1214 `Waterfall`, 1215
`Resolution`, read at one weight/threshold/liquid profile, filing date,
error value, disputed amount, escrow held and recovery), with the appeal
filed inside its gates, receipts short of dues, dues above assets and escrow
held equal to the disputed amount — the appeal can be filed, residual error
is antitone in rounds and at the allowed count at most the initial error,
total appeal cost splits into residual error loss plus delay cost, the
waterfall pays out exactly receipts with the shortfall assigned whole and
positive, no ordering pays every leg in full, the write-off is positive and
exactly closes assets to dues, and recovery is capped by the escrow held
with recovered plus unrecovered equal to the disputed amount. The path
allocates the loss; it does not remove it.

## Supplied vs derived

| Supplied (not derived here) | Derived here |
|---|---|
| Appeal technology: initial error, survival factor, rounds, delay cost | Joined dispute-to-resolution path at one package |
| Governance appeal: appellant, arbiter, bond, window; weights, threshold, liquid wealth, filing date | Filing-gate equivalence and bars; residual/cost bounds |
| Waterfall receipts and dues; priority order (supplier seniority) | Payout = receipts under shortfall; shortfall assigned whole |
| Resolution assets, dues, owner-loss and write-off fields | Write-off positive and closing assets to dues |
| Disputed amount, escrow held, recovery, error-loss value | Recovery capping; recovered + unrecovered = disputed |
| Landed legs 1219, 1223, 1214, 1215, 1234 | Composition only; no landed proof duplicated |

## NEGATIVE

- `negative_uncorrecting_rounds_and_delay` — survival factor one leaves
  residual error at its initial value at every round count; delay raises the
  required buffer past fixed subscriptions (1219).
- `negative_window_and_bond_bar` — late filing or an unpostable bond bars
  appeal at every date; appeal-theatre regime exhibited (1234).
- `negative_priority_not_elimination_at_package` — no ordering pays every
  leg in full from short receipts; total shortfall unchanged (1214).
- `negative_resolution_not_restoration_at_package` — every outcome leaves a
  positive write-off when dues exceed assets (1215).
- `negative_escrow_not_reserve_at_package` — before release operating cash
  and the seeded reserve are zero however large the locked escrow (1223).
- `negative_bailout_is_transfer_at_package` — making claimants whole costs
  exactly the shortfall and still does not pay every leg from receipts.

## Witness

`witnessPackage` (Fin 2 holders) with `witness_delay_unbounded` and
`witness_values_and_hypotheses`: large holder appellant, standing at
threshold `1/2`, bond `1` against liquid `10`, filed date `2` in window `5`;
error halving from `1`, residual `1/8` after three rounds, total appeal cost
`4` at error value `8`; waterfall receipts `7` against dues `3+2+4=9`,
shortfall `2`, no ordering pays in full; assets `5`, dues `9`, write-off
`4`; disputed `6` held in escrow, recovery `4`, unrecovered `2`; finite
optimal round count exists. The headline is applied to the witness, so every
headline hypothesis is discharged with numbers.

## Open remainders

- Canonical-state binding: package is over landed subsystem records; reading
  it off the Stage 1317 state awaits 1317 integration.
- No single transition yet moves the disputed amount from escrow held,
  through the appeal, into waterfall receipts: the escrow legs
  (`escrow_release_leg`, `negative_escrow_not_reserve_at_package`) are
  quantified over the Stage 1223 state, not read off a package field, and
  `escrowHeld = disputedAmount` is a supplied join equation in the headline.
- Thresholds, bonds, windows and the priority order are supplied rules, not
  derived from the constitution; arbiter honesty is priced, not guaranteed.
- Collectability of bond, write-off and recovery is not addressed; the
  resolution record's owner-loss/write-off fields are carried, not tied to
  `writeOffAt` by a derived equation.

## Not claimed

Appeal guarantees correction at any round count, window or bond; finality
protects the correct decision rather than the settled one; priority, escrow
or resolution removes loss rather than assigning it; any number about a real
dispute, arbiter or enterprise.

## CI risks (first compile is CI)

- Transitive names relied on without direct import: `ArbiterIncentives`,
  `DisputeFinality` (via 1234/1219), `ComputeEventRevenueLedger`,
  `EventEconomy`, `FormationLedgerCore` (via 1219), `PrimaryEscrow`,
  `ComputeFirmBudgetPath` (via 1223). If any is not re-exported transitively,
  add the direct import.
- Defeq transports: `residualAt`/`totalCostAt`/`canAppeal`/`totalDues`/
  `shortfallAt`/`writeOffAt`/`recovered` unfoldings against landed
  conclusions in `appeal_decay_leg`, `optimal_rounds_leg`, `waterfall_leg`,
  `resolution_accounting_leg`, the NEGATIVE package theorems, and the
  `rfl` cost split in `cost_split_and_nonneg`.
- Witness `norm_num [witnessPackage, …]` unfolding of nested structure
  projections (standing/bond against `![3/5, 2/5]` / `![10, 10]`), and the
  `show` + `tendsto_natCast_atTop_atTop` delay-unbounded proof.
- Anonymous-constructor obtain patterns against landed conjunctions
  (component counts checked against landed signatures by reading, not by
  compiling), notably `release_join_identity` (16), `escrow_not_reserve`
  (8), `appeal_theatre` (7), `finality_governance` (7).
- Dot-notation phase literals `.released` / `.collecting` / `.funded`
  against `PrimaryEscrow.Phase`, as in the landed 1223 statements.
- Mathlib lemma names: `pow_le_one₀`, `lt_max_of_lt_left`, `le_max_left`,
  `le_min`, `tendsto_natCast_atTop_atTop`.

## Priority 1 and 3 audit

Label before and after: PARTIAL.

Witness. `witness_values_and_hypotheses` already applies `dispute_to_resolution_path` at the concrete package.

NEGATIVE. Six named negatives cover delay, windows, priority, restoration, escrow, and bailouts.

OPEN remainder. Dispute hypotheses remain supplied as a package.

## Backfill audit (2026-12-21)

Label PARTIAL, aligned with the formal header; not upgraded. Pair already
present, so no Lean change: `witness_values_and_hypotheses` applies
`dispute_to_resolution_path` by name at `witnessPackage`, and the six
`negative_*` theorems are same-package NEGATIVEs. Count verified:
922 lines, 35 declarations, 35 qualified `#print axioms` lines.
Not compiled in this round. Stale header wording corrected above
("draft only, separate from the programme" alongside "integrated in
v2.32"); no compiled claim was present in the formal header.
