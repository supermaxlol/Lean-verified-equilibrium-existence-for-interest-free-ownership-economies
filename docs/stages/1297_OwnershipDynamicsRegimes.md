# Stage 1297: Ownership dynamics in the two regimes

**Status: PARTIAL.** Finite-horizon path comparison on the single
fixed Stage 1257 share successor, with limit legs cited from
Stages 1181/1259. No new convergence theory.

## Question

Milestone 8 runs one restricted economy with interest-bearing debt
banned (R0) and allowed (R1). Stages 1291-1292 added the contract
type and the regime overlay: lenders are households inside the
economy, holdings sum to the debt stock, interest is a transfer
firm to lender households. This stage follows that transfer into
the ownership shares: who ends up owning what, in each arm, at
identical primitives.

## Construction

One map for both arms. `carried` is carried wealth into the saving
step per unit of firm value: patience times share, plus for the
lender type patience times the interest transfer received.
`transferStep` renormalises; `regimeSuccessor` then issues at the
Stage 1253 used rule; `regimePath` iterates at constant issuance
rate and constant transfer. At zero interest the map is exactly
the Stage 1257 successor (`zero_interest_recovers`), so R0 is the
zero-interest case of the same dynamics, not a second dynamics.

Two channels are separated. Issuance: borrowing raises funds and
hence the issuance rate `gammaIOf` (monotone in funds,
`gammaIOf_mono_funds`; funds gap signed by net borrowing minus
cash interest, `funds_gap_signed`). But at full pro rata issuance
cannot move shares at all (`issuance_channel_inert_at_pro_rata`,
Stage 882 `issue_one`). The transfer channel is the one that moves
ownership.

## Results

- `lender_transferStep_strictMono`,
  `lender_share_strictMono_interest`: the lender's successor share
  is strictly increasing in the interest transfer, provided other
  types carry positive wealth in total.
- `r1_lender_share_gt_r0`: signed one-step regime difference. A
  positive debt stock at a rate above one (Stage 1292 terms) makes
  the lender's R1 successor share strictly exceed its R0 successor
  share at identical primitives.
- `lender_share_step_mono`, `lender_share_path_monotone`: at full
  pro rata every date with the lender a most patient type, the
  lender share is monotone along the R1 path.
- `r0_floor_bounds_herf`: the grant floor, composed from Stages
  1257 and 1262, bounds the concentration index in the banned arm.
  The floor, not the debt ban, does that work.

## NEGATIVE results

- `r0_concentration_unequal_patience` (headline): R0 does not
  prevent concentration. Zero interest, full pro rata, unequal
  patience: the most patient type's share is monotone and tends to
  one, others tend to zero (Stage 1259 transported along the path
  identification `regimePath_zero_interest_eq_sharePath`).
  Banning interest-bearing debt is not a deconcentration policy
  under unequal patience.
- `debt_not_necessary_for_concentration`: the concentration above
  occurs with no debt contract present at all.
- `debt_not_sufficient_for_concentration`: permission to borrow at
  zero interest transfer leaves the path identical to R0's, and
  net borrowing exactly covering cash interest leaves funds and
  issuance identical. The claim needs a positive transfer.
- `equal_patience_transfer_moves`: Stage 1258 freezes R0 at equal
  patience, but a positive transfer to one type strictly raises
  its share. Equal patience is not protection once interest flows.

## Witness

Patience `(1/2, 5/6)`, equal shares, issuance rate `1/4`, Stage
1257 witness constitution (used rule `1`). Quoted gross rate
`Rd = 2` above goods return `Rg = 3/2`, debt stock `1/4` within
cap `1`, lender the patient type, participating at the quoted
rate, cash interest `1/4`. R0 successor `(3/8, 5/8)`; R1 successor
`(2/7, 5/7)`; index `29/49` against `17/32`, strictly more
concentrated in R1. Every hypothesis is discharged at numbers.

The stock is supplied, not chosen: at a rate above the return,
Stage 1292 shows gain-optimal borrowing is zero. The exhibit is
the transfer effect of a positive stock (legacy or cap-bound),
stated as such.

## Supplied vs derived

| Item | Status | Basis |
|---|---|---|
| Parameters (incl. patience `βi`), constitution, lender type, initial shares on the simplex | Supplied | Arguments and hypotheses of the successor/path theorems |
| Issuance rate `γi` (constant along the path), interest transfer, debt terms and validity, debt stock | Supplied | Arguments/hypotheses; the stock is not chosen here (at a rate above the return, Stage 1292 gain-optimal borrowing is zero) |
| Sign/range conditions, most-patient or equal-patience condition, full pro rata (`lamUsed = 1`) where stated | Supplied | Named hypotheses, discharged only at the witness numbers |
| `carried`, `transferStep`, `regimeSuccessor`, `regimePath` | Derived (defined here) | One map for both arms; R0 is its zero-interest case |
| Zero interest recovers the Stage 1257 successor and Stage 1181 share path | Derived here | `zero_interest_recovers`, `regimePath_zero_interest_eq_sharePath` |
| Lender share strictly increasing in the transfer; signed R1 > R0 one-step difference | Derived here | `lender_share_strictMono_interest`, `r1_lender_share_gt_r0` |
| Issuance channel inert at full pro rata; funds gap signed by net borrowing minus cash interest | Derived here, citing Stage 882 | `issuance_channel_inert_at_pro_rata`, `funds_gap_signed`, `gammaIOf_mono_funds` |
| Path stays on the simplex; most-patient lender share monotone along the path | Derived here | `regimePath_simplex`, `lender_share_path_monotone` |
| R0 concentration under unequal patience (share tends to one, others to zero) | Derived by cited limit | Stage 1259 limit transported along the path identification; no new convergence theory |
| Grant floor bounds the concentration index in R0 | Derived by composition | Stages 1257 and 1262 in `r0_floor_bounds_herf`; the floor, not the debt ban, does the work |
| Witness successors and index values | Derived (evaluated) | `ownership_dynamics_witness` at the stated numbers |
| Debt stock chosen by the borrower; a cleared rate | Not derived | Supplied stock only; rate formation remains open |
| Transfer split across holders by holdings; date-varying issuance rates/constitutions; welfare ranking of concentration | Not derived | Named open / Stage 1299 territory, not proved here |

## Built on

Stage 1292 overlay terms and interest; Stage 1257 share successor,
weights, issuance rate and witness; Stage 1259 limit at full pro
rata; Stage 1262 floor bound on the index; Stage 1258 frozen
equal-patience path (identification target); Stage 882 issuance.

## Not claimed

That debt is chosen at a rate above the return; any welfare
ranking of concentration (Stage 1299); a cleared rate; splitting
the transfer across holders by holdings (same formula summed, not
proved here); date-varying issuance rates or constitutions along
the path; any number about a real economy.

## Backfill pair

- `witness_r1_lender_share_backfill`: headline
  `r1_lender_share_gt_r0` applied by name at the Stage 1257
  witness parameters/constitution, issuance `1/4`, equal
  shares, lender type `1`, witness terms, debt stock `1/4`.
- `negative_r1_lender_share_without_hdebt_backfill`: NEGATIVE
  dropping the named hypothesis `hdebt` on the same model with
  debt stock `0`: cash interest zero and the lender's
  successor share equals its R0 share, so the strict regime
  difference fails.
- Additions only; label stays PARTIAL, no weakening or upgrade.
  Not compiled in this round; CI is the verdict.
