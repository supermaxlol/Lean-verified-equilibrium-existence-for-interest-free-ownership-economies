# Stage 1298 — Default and fragility

Label: **PARTIAL**, principal NEGATIVE.
29 declarations (15 theorems), each with `#print axioms`
(qualified names).
Module: `DefaultFragility.lean` (integrated; CI compiles the library).

## Question

Milestone 8 compares one restricted economy with
interest-bearing debt banned (R0) and allowed (R1). What
failure mode does R1 add, when does a shock trigger it, and
does removing it make R0 safe? The Stage 1256 economy has
one aggregate sector and no link matrix, so the cascade
object is a supplied operator/link overlay on Stage 809's
chain, not a property claimed for that economy.

## Results

- `DebtChain` — supplied faces `faces k` owed by enterprise
  `k` to `k + 1` and own receipts `receipts k` (fields each
  on their own line with their own type). `payment` is
  Stage 809's `DebtCascade.pD`, reused, not redefined.
  `defaultsAt`, `shortfall`, `slack` defined on the overlay;
  default is Stage 1291's `DebtDefault` at the chain face.
- `shockThreshold c = receipts 0 - faces 0`;
  `shock_default_iff` — a shock at link `0` defaults it
  exactly when the shock exceeds the threshold; at the
  threshold receipts meet face and there is no default.
  `shock_lowers_payments` — a non-negative shock weakly
  lowers every downstream payment (Stage 809 `debt_mono`).
- `cascade_step_iff` — default passes from link `k` to
  `k + 1` exactly when downstream slack is below the
  upstream shortfall floored at zero (Stage 809
  `contagion_iff` transported). `default_passes_overlay`
  (Stage 809 `default_passes`),
  `cascade_next_of_no_slack`, `defaults_all_from` — with no
  slack from `k` on, default at `k` is default at every
  later link.
- Settlement propagation: `contractAt` puts link `k` in
  Stage 1291 contract form (gross rate `3 / 2`, face
  `faces k`); `settlement_amount_eq_payment_succ` — the
  amount settled on link `k` is exactly the payment into
  link `k + 1`; `defaultsAt_iff_settlement_short` — default
  exactly when the settled amount falls below face, an
  obligation shortfall in the settlement layer.
- R0: `r0_no_default` — ownership payments never exceed
  receipts at any link (Stage 809 `own_never_defaults`);
  `r0_loss_travels` — losses still travel as smaller
  receipts (Stage 809 `own_mono`).

## NEGATIVE results

- `no_default_not_no_failure` (principal) — R0 has no
  default state and still fails: the Stage 1275 shocked
  budget (rent collapsing below upkeep) is not viable at
  some finite date, and the Stage 1139 upkeep kernel is
  empty after the shock (Stage 1275 `shock_kernel_empty`,
  named arguments `q B δh X c' u r`). Neither regime is
  safe; the failure modes differ.
- `cascade_needs_links` — default at a link does not by
  itself imply downstream default: link `0` defaults
  (receipts `1`, face `3 / 2`) and link `1` with receipts
  `2` pays in full. The cascade is a property of the
  supplied network's slacks; no cascade is claimed for the
  single-sector Stage 1256 economy.

## Witness

Faces `3 / 2` at every link; receipts shocked from `2` to
`1` at link `0` (threshold `1 / 2`, shock `1` above it; a
shock of exactly `1 / 2` does not default), later receipts
`1 / 4`. Payments computed link by link: `1` into link
`1`, `5 / 4` into link `2`, `3 / 2` into link `3`. Links
`0` and `1` default; link `2` meets its face exactly, so
the cascade stops where slack absorbs the shortfall. The
Stage 1215 `contagion_form` bundle is cited at these
numbers (named arguments `Y a P k`). R0 at the same
receipts with shares `1 / 2` never defaults; the Stage
1275 budget (rent `3 + (1 / 2)^t`, upkeep `2`) is viable
forever and its shocked form fails at a finite date. All
hypotheses of the threshold, cascade and R0 theorems are
discharged on these numbers.

## Supplied vs derived

| Item | Supplied/Derived | Source/notes |
|---|---|---|
| Network | Supplied |  |
| Faces | Supplied |  |
| Receipts | Supplied |  |
| Threshold | Derived |  |
| Cascade condition | Derived |  |
| Settlement shortfall | Derived |  |
| Chain direction | Supplied | One-directional, no cycles of claims (as in Stage 809) |
| Extra deadweight cost of default | Not carried | Default carries no extra deadweight cost |
| Stage 1211 capital-call stack | Not joined | Neighbouring liquidity failure mode; default here is a settlement shortfall, not a call on owners |
| Imports | Cited by qualified name | Trimmed to `DebtContractPrimitive`, `DebtCascade`, `ComputeEnterpriseResolution`, `ViabilityForever`; Stages 1139 and 1246 enter through 1275 and are named in the header |

## Not claimed

That the Stage 1256/1270 economy cascades, that R0 is
safer overall (failure modes are exhibited, not ranked),
that default is costless beyond the shortfall, or that the
threshold is a market quantity — faces and receipts are
supplied until the regime stages price them.

## Risks

Not compiled. Fix-forward spots: `simp only
[DebtCascade.pD]` equation unfolding at literal indices in
the witness and `cascade_needs_links` (mitigated with
`show … (0 + 1)` conversions); structure-projection
reduction in `shock_default_iff` / `shock_lowers_payments`
after unfolding `shockedAtZero`; the `rfl` closing
`defaultsAt_iff_settlement_short`; `Function.update_of_ne`
argument shape; anonymous-constructor flattening in
`no_default_not_no_failure`; the `Kern`/`projectSys` type
ascription matching Stage 1275's `shock_kernel_empty`
conclusion; unused-import lint (all four imports cited by
qualified name).

## Backfill pair

- `backfillChain` (face `3/2`, receipts `0`, slack `0`
  everywhere) and `witness_defaults_all_from_backfill`:
  headline `defaults_all_from` applied by name, default at
  link `2`.
- `backfillSlackChain` (face `3/2`, receipts `0` then `2`) and
  `negative_defaults_all_from_without_hslack_backfill`:
  NEGATIVE dropping the named hypothesis `hslack` on the same
  faces with link `0` still defaulting: slack at link `0` is
  `2` and link `1` does not default.
- Additions only; label stays PARTIAL, principal NEGATIVE, no
  weakening or upgrade. Counts above are now 33 declarations
  (17 theorems). Not compiled in this round; CI is the
  verdict.
