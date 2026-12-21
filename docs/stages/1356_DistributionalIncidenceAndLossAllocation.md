# Stage 1356: Distributional incidence and loss allocation

**Status: PARTIAL.** Milestone 8 (distribution and welfare).
Map row: covered — 1201 incidence exhaustion, 1214 priority,
draft 1296 regime incidence; cite, canonical port only. This
stage therefore rebuilds nothing: it audits coverage against the
landed modules, joins the cited legs at one package tuple, and
adds only identification glue, one capped-leg sum, and two
derived shielding NEGATIVEs. Integrated in v2.32.

## Coverage mapping

Landed base, found by grepping `formal/` and `docs/stages/`:
Stage 1201 is `ComputeLossIncidence`, Stage 1214 is
`ComputeSupplierOwnerLossPriority`. Every target component maps
to a landed theorem, restated in the module with hypotheses
unchanged so the mapping is compiler-checked, not prose:

| Component | Landed source | Ported as |
|---|---|---|
| Incidence exhaustion, statewise + expected | 1201 `incidence_exhausts` | `package_exhaustion` |
| Proportional ownership incidence | 1201 `equity_incidence_proportional` | `package_equity_proportional` |
| Obsolescence borne by owners | 1201 `obsolescence_incidence` | `cited_obsolescence_incidence` |
| Fixed-claim concentration, defaults | 1201 `fixed_claim_incidence_concentrated` | `cited_fixed_claim_concentration` |
| Wage-channel incidence | 1201 `wage_channel_incidence` | `cited_wage_channel_incidence` |
| Rationing incidence on users | 1201 `rationing_incidence` | `cited_rationing_incidence` |
| Reserve incidence, generations | 1201 `reserve_incidence_intertemporal` | `cited_reserve_incidence_intertemporal` |
| Waterfall exhaustion | 1214 `waterfall_exhausts` | `package_waterfall` |
| Absolute priority | 1214 `absolute_priority_form` | `package_waterfall` |
| Continuity / replacement tradeoffs | 1214 `supplier_seniority_continuity`, `replacement_priority_tradeoff` | `package_priority_tradeoffs` |
| Fee/share spectrum | 1214 `fee_form` | `cited_fee_spectrum` |
| Zero-fixed-claim boundary | 1214 `optimal_priority_boundary` | `cited_optimal_priority_boundary` |
| Four landed NEGATIVEs | 1201/1214, below | restated by citation |
| Regime incidence (1296) | draft `LossIncidenceRegimes` | prose only, not imported |

Draft 1296 is integrated in v2.32 and is never imported. Its
ownership-only arm is this module's equity leg and its
fixed-claim arm is the capped leg with the buffer as cushion;
the identification lemma between its regime functions and these
legs is the remaining port work once 1296 lands.

## Model

`IncidencePackage S κ`: loss process, incidence assignment
exhausting it (Stage 1201 `Exhausts`), ownership shares summing
to one, a buffer (reserve or equity cushion), a Stage 1214
`Waterfall` (receipts; supplier, replacement, owner dues), and a
receipts process. Ported quantities — total/expected incidence,
equity and capped legs, first/residual bearer legs, total dues,
waterfall shortfall, leg incidence, three payments, three
shortfalls — are defined from the landed definitions and
identified with them in `ported_quantities_identified`.

## Headline

`headline_joined`: at one package with receipts below total
dues, total incidence equals the loss in every state, expected
total incidence equals expected loss under every supplied law,
the equity leg exhausts the loss, the capped legs sum to the
loss, waterfall payments sum to the smaller of receipts and
total dues, shortfalls sum to dues minus receipts, leg
incidence exhausts the waterfall shortfall in Stage 1201's
sense, absolute priority holds, the three legs are not all paid
in full, total incidence is never below the loss, and some
bearer class bears a strictly positive loss in every state.
Exhaustion, priority and allocation are one accounting at one
tuple; the structure assigns the loss, nothing reduces it.

## NEGATIVE

Cited, restated: `incidence_not_elimination_NEGATIVE` (1201:
no structure cuts total incidence below the loss; balanced
transfers do not remove aggregate risk),
`priority_not_elimination_NEGATIVE` (1214: below total dues no
order pays everyone in full; leg incidence never sums below
the shortfall), `senior_fixed_claim_NEGATIVE` (1214: a senior
fixed due above receipts creates a default state pure shares
lack), `equal_expected_not_equal_risk_NEGATIVE` (1201: flat
`1,1` beats spread `0,2` under every strictly concave utility
at equal mean incidence).

Derived glue: `not_all_shielded_NEGATIVE` — with positive
loss the classes cannot all bear zero, nor all bear a
nonpositive amount; some class bears a positive amount in
every state. `buffer_cannot_shield_all_NEGATIVE` — once the
loss exceeds the buffer, the residual bearer bears exactly
loss minus buffer, positively; no buffer shields everyone
from a loss larger than itself.

## Witness

`witnessPackage` / `witness_1356`: two states, three bearer
classes, constant loss `6` split `1, 2, 3`; shares `1/6, 1/3,
1/2`, so the equity leg gives the same `1, 2, 3`; buffer `4`,
capped legs `4` and `2` (residual positive, `6 > 4`); receipts
`5` against dues `4, 3, 2` (total `9`, shortfall `4`),
payments `4, 1, 0`, shortfalls `0, 2, 2`, leg incidence
`0, 2, 2`; uniform law, expected total incidence and expected
loss both `6`; not all legs paid in full. All headline
hypotheses discharged at concrete numbers.

## Supplied vs derived

| Supplied | Derived here | Cited, not re-derived |
|---|---|---|
| Loss process, incidence + exhaustion | Identifications of ported quantities | Exhaustion and expectation accounting (1201) |
| Shares, buffer, dues, receipts, receipts process | Capped-leg sum (1201 lemma is private) | Equity, fixed-claim, wage, rationing, reserve legs (1201) |
| Laws for expectations | Join at one package; headline assembly | Waterfall, priority, tradeoffs, fee, boundary (1214) |
| Landed hypotheses in `cited_*` legs | Two shielding NEGATIVEs | Four landed NEGATIVEs (1201/1214) |

## Gaps

Canonical-state join: the package is a supplied tuple, not yet
the Stage 1317 canonical economy state, so bearer classes,
shares, dues and buffer are supplied rather than derived from
an ownership register, budget lines and a reserve account in
one transition; that port is pending integration. Stage 1296
regime identification pending its integration. Equilibrium
incidence response (prices feeding back into structure choice)
remains open where Stage 1201 left it; the wage-channel payout
stays abstract pending Stage 1198 pool conditions, as in 1201.
No welfare ranking of structures, no derived priority order,
no number about a real economy.

## CI risks

No local compile is possible; CI compiles the integrated library, and
this stage is integrated until integration. Main risks, in
order: (1) the `cited_*` restatements must match landed
signatures exactly — names and binders were grep-verified
against `formal/` and section-implicit arguments supplied by
name, but only the compiler confirms the match; (2) definitional
unfolding in `package_waterfall`, `headline_joined` and the
NEGATIVE restatements, where ported definitions must reduce to
the landed forms under `exact`; (3) witness computations —
`Fin.sum_univ_three`/`Fin.sum_univ_two`, `fin_cases` and
`norm_num` on `Fin` literal equalities in the incidence and
share functions; (4) transitive imports for the wage, rationing
and reserve statements, imported directly here but heavier
than the two headline modules. Axiom prints are qualified for
every declaration, so the integration harvest checks each one.

## Priority 1 and 3 audit

`witness_1356` already applies `headline_joined` at the concrete package. The existing NEGATIVE results use the same incidence package. No Lean change was needed.

Backfill recount (this round, note only): label remains **PARTIAL** in both the formal header and this note; no label upgrade. `witness_1356` already applies `headline_joined` by name at concrete values, and 6 NEGATIVE declaration(s) are present in the same model, so no Lean addition was made. Declaration count is 39 with 39 qualified `#print axioms` lines (grep recount, comments excluded). Not compiled locally in this round; CI is the compile and axiom verdict.
