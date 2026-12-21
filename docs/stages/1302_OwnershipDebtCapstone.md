# Stage 1302: Ownership versus debt capstone

**Status: PARTIAL** (assembly of Stages 1291–1301, each PARTIAL).
Module `OwnershipDebtCapstone`, namespace `OwnershipDebtCapstone`,
9 declarations, qualified `#print axioms` each.

## Statement

In the restricted model, debt versus ownership differs exactly
through collateral (1295), default (1296/1298) and verification
(1301), with investment equivalence when none binds (1294).
Under the Stage 1300 conditions and the Stage 1301 audit bound,
R0 is weakly better on investment and first-loss incidence
(`ownership_debt_capstone`). `channels_exact` states the three
channels and the default failure of equivalence as quantified
legs. `acceptance_tests_m8` is a witness panel: one evaluated
witness leg per stage 1291–1301 in landed form. No single
witness economy is claimed; the Stage 1299 exhibits are
incompatible by construction. Backfill pair:
`capstone_backfill_witness` applies the headline
`ownership_debt_capstone` by name at the Stage 1300/1301 witness
numbers with every supplied field listed;
`capstone_backfill_negative_audit_bound_met` (NEGATIVE) is the
same model with the single named field `audit_bound_met` dropped
(audit rate `1 / 8`, below the bound `1 / 4`), the other retained
conditions stated, and the headline conclusion failing on the
leakage leg.

## NEGATIVE results retained

- `boundaries_m8`: no general welfare ranking (1299, both Pareto
  directions exhibited); underaudited R0 worse (1301, leakage
  1/2 at audit rate 1/8 against bound 1/4); R0 viability failure
  without default (1298); cascade needs supplied links (1298);
  dominance is not welfare (1300).
- `no_complete_debt_claim`: unconditional ranking is false in
  this model class.
- Retained in header/note as quantified stage legs, not
  conjoined: R0 concentration under unequal patience (1297;
  Stage 1181 still applies), replacement not an equilibrium map
  (1293), rate formation supplied not cleared (1292; cleared
  rate OPEN), cascade network supplied (1298).

## Supplied vs derived

Headline supplied items are the fields of
`OwnershipDebtAssumptions`; assembly only — no leg is proved here
that an earlier stage did not prove.

| Item | Status | Field / basis | Source stage |
|---|---|---|---|
| Quoted rate, cap, collateral share, validity | Supplied | `terms`, `terms_valid` | 1292 toggle, both arms |
| Own funds, pledgeability, land, sought, subscribed | Supplied | `own`…`subscribed` | 1295/1300 |
| Land positive, sought positive, subscriptions covering sought | Supplied | `land_pos`, `sought_pos`, `subscription_covers` | 1300 |
| Low pledgeability (binding collateral) | Supplied | `low_pledgeability` | 1300 |
| Equity, face, loss size and bounds | Supplied | `equity`, `face`, `loss`, `equity_pos`, `face_pos`, `loss_pos`, `loss_lt` | 1296/1300 |
| Audit price, rate, penalty, bound met | Supplied | `audit_price`, `audit_rate`, `audit_penalty`, `audit_penalty_pos`, `audit_bound_met` | 1301 |
| Welfare criterion | Supplied where a ranking is stated | Pareto form in `boundaries_m8`; not a field of `OwnershipDebtAssumptions` | 1299 |
| R1 investment strictly below R0, first loss strictly lower under equity, audit leakage non-positive | Derived by assembly | `ownership_debt_capstone`, from 1300 conditions and 1301 bound | 1300, 1301 |
| Three channels (collateral, default, verification) and equivalence failure under default, as quantified legs | Derived by assembly | `channels_exact` | 1294, 1295, 1296, 1301 |
| Restriction recovering R0 at zero debt; equivalence and its failure modes; collateral gap; incidence exhaustion in both regimes; audit bound | Derived in earlier stages, cited here | Stage legs assembled, not reproved | 1293, 1294, 1295, 1296, 1301 |
| One evaluated witness leg per stage 1291–1301; headline hypotheses at the 1300/1301 numbers | Derived (evaluated panel) | `acceptance_tests_m8`, `capstone_witness`; no single witness economy | 1291–1301 |
| No general welfare ranking; underaudited R0 worse; viability failure without default; cascade needs links; dominance not welfare; no unconditional ranking | Derived, retained (NEGATIVE) | `boundaries_m8`, `no_complete_debt_claim` | 1298, 1299, 1300, 1301 |
| Cleared debt rate; welfare ranking without criterion and conditions | Not derived | Rate formation supplied (1292); ranking conditional only | 1292, 1299 |
| R0 prevents concentration or viability failure by itself | Not derived | Retained NEGATIVEs say the opposite | 1297, 1298 |
| Good-set closure, governed compatibility, metering truth | Not derived | Inherited named remnants, listed below | 1256, 1270, 1252 |

No free consistency field: regime comparison rests on the
Stage 1293 restriction theorem. Inherited named remnants:
Stage 1256 good-set closure, Stage 1270 governed compatibility,
metering truth (1252). None discharged here.

## Witness panel

1291 face 3/2 premium 1/2; 1292 positive debt 1/4 at date 1;
1293 same-economy banned/allowed arms; 1294 funds 1 both arms,
default shortfall 1/2; 1295 zero-land R1 investment 0, R0 1/2;
1296 loss 3/2 split 3/4+3/4 in R0, borrower-first in R1;
1297 lender share 5/8 → 5/7 under interest; 1298 cascade
threshold 1/2; 1299 both Pareto directions; 1300 investment
1/2 vs 1, first loss 1/4 vs 1/2; 1301 audit bound 1/4, leakage
0 at bound, 1/2 below it. `capstone_witness` evaluates the
headline hypotheses at the 1300/1301 numbers.

## Not claimed

No welfare ranking without criterion and conditions; no
cleared debt rate; R0 does not by itself prevent concentration
or viability failure; nothing empirical. Release after 1302
follows the Milestone 1 checklist form; publish decision is
Shehzad's.
