# Stage 1644 — StockFlowSolvencyJoint

# Stock-flow solvency, joint (Stage 1644)

Roadmap Joint Endogenous Equilibrium 1617--1666, Stage 1644:
`StockFlowSolvencyJoint`. stage integrated in v2.33; integrated in v2.33 into the
formal library and integrated in v2.33. Classified BRIDGE by the overlap
audit: the balance-sheet and no-double-counting interface over the
ESC book already exists, and solvency machinery is not rebuilt.
This file defines no stock, budget, reserve, liability or solvency
object. The headline reads the existing objects off at one tuple:
the same initial dated stocks, recognition path and
clearing-quantity path whose derived budget lines and successor
solvency Stage 1252 proves, identified with the cash path of the
Stage 1334 solvency and risk-sharing package. It composes, inside
its proof, `ESCBookBudgetDynamics.budget_lines_derived` and
`ESCBookBudgetDynamics.solvency_preserved` (Stage 1252) and
`PathwiseSolvencyAndRiskSharing.supplied_package_solvency_and_accounting_bundle`
(Stage 1334), with Stage 1252 `cumulative_solvency` carrying the
dated stocks to every date. Pathwise solvency of the package is
derived from the ESC cash path under the identification, not
supplied as a separate hypothesis.

**No double counting, stated as identities.** Reserve is an
earmarking inside cash (`reserve ≤ cash` at every date and at the
successor), never an addition to it; successor cash is unchanged
when escrow held is set to zero, so escrow outside cash is not
counted as reserve; receipts enter at the recognition haircut
`psi t * (q t).p * (q t).C + (q t).falseSettled`, not at par;
balanced transfers conserve aggregate income exactly; and loss
incidence exhausts the loss exactly, statewise and in expectation
under the package law, so each unit of loss is allocated once.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Initial dated stocks `s0`, recognition path `psi`, clearing-quantity path `q` | Supplied interface, exactly as Stage 1252 takes them; generating `q` from joint clearing is Stages 1643/1646, generating `psi` from gates is Stage 1252 `recognitionFraction` |
| Opening reserve inside cash, opening escrow non-negative | Supplied hypotheses `hres0`, `hresle`, `hesc0` |
| Reserve-first earmarking bound, draw bound, free-cash cap and escrow coverage at every date | Supplied policy hypothesis `hpol`, named exactly as Stage 1252 requires; no distribution or reserve policy is derived here (Stage 1645) |
| Stage 1334 package `pkg`: law, cash state and link, income, balanced transfer, loss, exhausting incidence, canonical interface field | Supplied package data, exactly as Stage 1334 takes them; the canonical field is carried through, not proved |
| Identification `pkg.cashPath h t = (stocksPath s0 psi q t).cash` for every history and date | Supplied hypothesis `hid`; the ESC path is deterministic, so this embeds it history-independently in the package and state-contingent clearing quantities are not claimed |
| Every derived budget line at every date, retained cash and net flow identities | Derived (Stage 1252 `budget_lines_derived`) |
| Reserve inside cash, cash and escrow non-negative at every date; derived budget solvent through every horizon | Derived (Stage 1252 `cumulative_solvency`) |
| Successor reserve inside successor cash, successor cash and escrow non-negative, successor cash independent of escrow held | Derived (Stage 1252 `solvency_preserved` at every date) |
| Pathwise solvency of `pkg.cashPath` | Derived from ESC cash non-negativity under `hid` |
| Law and expected solvency, zero insolvent mass, transfer conservation, incidence exhaustion statewise and in expectation, canonical interface | Derived (Stage 1334 `pathwise_solvency_and_risk_sharing` at the derived pathwise solvency) |
| Generation of `q`, `psi`, the package data or the identification inside the common fixed point; state-contingent ESC book | Not claimed; Stages 1646/1647 and the stochastic leg cited at Stage 1656 |

**NEGATIVE.** `recognition_gap_escrow_not_reserve_NEGATIVE` reuses
Stage 1252 `recognition_gap_unfundable`: at recognition fraction
`1 / 4` with escrow `10` held alongside, closing cash is negative
at every non-negative distribution and unchanged when escrow is
set to zero. A balance sheet that counted escrow as reserve would
report resources the cash stock does not have; joint solvency
cannot be stated that way.

**Non-vacuity.** `witness_concrete` exhibits the headline
hypotheses at stated numbers: cash `3`, reserve `1` inside cash,
escrow `2` outside cash, zero clearing quantities at full
recognition, so cash, reserve and escrow are constant along the
dated stocks and every policy bound holds; and a two-state,
two-household, two-bearer package with law `1 / 2` in each state,
constant cash `3` identified with the ESC cash path, balanced
transfer moving `1` against the state, and loss `2` and `4` split
evenly between the bearers.

**Status: PARTIAL (BRIDGE).** The stock-flow, reserve, escrow,
transfer and incidence accounting is read off jointly at one
identified cash path, as stated. It is not a new solvency theorem
and not the joint fixed point: clearing quantities, recognition,
policy bounds, package data and the cash identification are
supplied, and the deterministic ESC path does not yet carry
state-contingent quantities.
