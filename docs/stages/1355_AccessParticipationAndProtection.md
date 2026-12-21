# Stage 1355: Access, participation and protection

**Status: PARTIAL.** Milestone 8 (closure map row: partial —
1198 risk pool and adverse selection, 1233 access, 1260/1261
floors and levies, draft 1306 buffer starvation; gap: minimum
participation derived, not supplied floor only). This stage
derives the minimum participation count, the minimum external
funding for full voluntary participation, and the minimum levy
rate from primitives, and joins them to the cited floor, levy
and access legs in one package. Integrated in v2.32; draft
Stage 1306 is context only and is not imported.

## Model

A `Scheme` over a finite member set: uniform `premium`,
`external` funding (levy revenue, reserve, or grant pool as one
aggregate), protection `cost`, willingness `value` per member,
and a `participants` finset, each field on its own line.
`Voluntary`: every participant's value covers the premium.
`Funded`: participant premiums plus external funding cover the
cost. Derived quantities named once:
`participationThreshold cost external premium =
(cost - external) / premium`, `minExternal a b = b - a`,
`minLevyRate a b V = (b - a) / V`.

## Results

- `funded_iff_threshold`: at positive premium, funded if and
  only if participant count reaches
  `(cost - external) / premium`. This is the derived minimum
  participation count; no floor is supplied.
- `threshold_antitone_external` / `threshold_mono_cost` /
  `external_cover_zero_participation` /
  `integer_participation_threshold`: external funding lowers
  the threshold, cost raises it, zero participation suffices
  exactly when external funding covers the cost, and the
  integer minimum lies between the threshold and the next
  integer above it.
- `voluntary_antitone_premium` /
  `funded_mono_external_and_participants`: cheaper premiums
  keep voluntary participants; more participants or external
  funding keeps funding.
- `two_type_feasible_iff_min_external` /
  `minimum_external_attained`: expected payouts `a < b`, total
  cost `a + b`; a uniform premium both types accept and that
  funds exists if and only if external funding is at least
  `b - a`, attained at premium `a` with funding equality.
- `levy_rate_funds_gap_iff` / `levy_exists_iff_gap_le_value`:
  a levy on claims value `V` closes the gap exactly at rates
  reaching `(b - a) / V`; some rate in `[0, 1]` closes it if
  and only if `b - a ≤ V`.
- `participation_premium_bound_cited` /
  `pool_floor_statewise_cited`: Stage 1198 cited —
  full-insurance participation is exactly the premium bound
  `E u(y) ≤ u(F - prem)`, fair-premium participation for
  concave utility, statewise floor funding exactly when
  premiums plus reserve cover every state's shortfall.
- `grant_floor_access` / `levy_floor_and_revenue` /
  `levy_vs_grant_equivalence_cited`: Stages 1260/1261 cited —
  grant floor `(1 - lam) * γi / card I / (1 + γi)` for shares
  and holdings; levy floor `τ / card I`, revenue exactly the
  grant pool, signed incidence `τ * (1 / card I - x i)`; levy
  equals grant at every simplex vector if and only if
  `τ = (1 - lam) * γi / (1 + γi)`.
- `fractional_and_pooled_access` /
  `access_boundary_control_cited`: Stages 1085/1233 cited —
  whole-unit exclusion, fractional holding spending exactly
  itself, pooled shares summing to one; decisive coalition
  `{0, 1}` excluding holder `2` from attester and subscriber
  sets at equal weights, no singleton decisive.
- `access_participation_protection_package` (headline): on
  `Fin 2`, premium `a`, external funding `τ * V ≥ b - a`, levy
  rate `τ`, grant regime `γi > 0`, `lam < 1`: full voluntary
  participation, funding, count at the derived threshold, rate
  at the derived minimum, levy and grant share floors, and
  risk-rated participation of both types (Stage 1198).

## NEGATIVE

- `below_threshold_not_funded_NEGATIVE`: participant count
  below `(cost - external) / premium` cannot fund; with no
  participants, external funding must cover the whole cost.
- `premium_above_all_values_NEGATIVE`: premium above every
  value empties the voluntary pool.
- `no_uniform_premium_below_gap_NEGATIVE` (headline): external
  funding below `b - a` — every uniform premium either exceeds
  the low type's value or fails to fund `a + b`.
- `levy_cap_insufficient_NEGATIVE`: gap above claims value
  `V` — every rate `τ ≤ 1` raises less than `b - a`.
- `adverse_selection_unravels_NEGATIVE`: Stage 1198 pooled
  premium `(a + b) / 2` excludes the low-risk type; derived:
  after exit, acceptable premiums leave the remaining member
  unfunded when external funding is below `(b - a) / 2`.
- `protection_without_funding_NEGATIVE`: shortfall in one
  positive-mass state — statewise funding fails, insolvent
  mass at least that state's mass, strictly positive.
- `zero_without_grant_NEGATIVE`: Stage 1260 — at `lam = 1` a
  zero share and its holdings stay zero at every date.

## Witness

`witness_access_participation_protection`: `a = 1`, `b = 3`,
`V = 8`, `τ = 1 / 4`, `γi = 1 / 4`, `lam = 0`, weights
`![1 / 2, 5 / 6]`, shares `![0, 1]`. Minimum external funding
`2`; minimum levy rate `1 / 4`; participation threshold at
cost `4`, external `2`, premium `1` exactly `2`. Scheme
premium `1`, external `2`, cost `4`, values `![1, 3]`
voluntary and funded. Levy step `![0, 1] ↦ ![1 / 8, 7 / 8]`;
grant step lifts the zero holder to `1 / 10`, holdings `1` at
capital `10` — below whole-unit price `2` (zero units),
fractional holding `1 / 2`. Pooled premium `2`: low type out,
high type in. Headline applied at these numbers, all
hypotheses discharged.

## Supplied vs derived

| Item | Supplied/Derived | Source/notes |
|---|---|---|
| Protection cost, premium rule | Supplied | scheme primitives |
| Willingness values / expected payouts | Supplied | certainty-equivalent in cited leg |
| External instrument and rate (`τ`, `γi`, `lam`, reserve) | Supplied | Stages 1260/1261; rate not selected here |
| Claims value `V`, incomes, shortfalls, law `μ` | Supplied | cited legs |
| Identity assignment, access regime, quota | Supplied | Stage 1233 |
| Minimum participation `(cost - external) / premium` | Derived | exact, with comparative statics |
| Minimum external funding `b - a` | Derived | attained, sharp below |
| Minimum levy rate `(b - a) / V` | Derived | feasibility iff `b - a ≤ V` |
| Unravelling shortfall bounds | Derived | from Stage 1198 exit |
| Grant / levy floor levels | Derived in 1260/1261 | cited, not re-derived |
| Joined headline package | Derived | threshold inequalities only |

## Built on / not claimed

Built on Stage 1198 (`VoluntaryComputeRiskPool`), Stage 1233
(`ComputeParticipationAccessGovernance`), Stage 1260
(`ZeroCapitalExit`), Stage 1261 (`LeviesAndInheritance`),
Stage 1085 (`AccessFinance`). All cited names and signatures
grep-verified against `formal/`; named arguments supplied for
section-implicit parameters (`S`, `ι`, `I`, `τ`, `V`, `γi`,
`lam`, `x`, `j`, `P`, `m`, `k`). Transitive names in cited
statements: `ConstrainedShares.stepK`/`pathK`,
`VotedOwnership.Simplex`/`issue`,
`StochasticComputeSolvency.insolventMass`,
`VotingPower.Decisive`. Stage 1306 (buffer starvation)
is prose context: liquidity below the premium can bind
separately from willingness; not imported, not depended on.

Not claimed: any premium, levy rate, grant rule, quota or
floor is right; voluntary pooling forms in equilibrium;
adverse selection is solved rather than priced; a positive
floor share is a whole-unit holding; statewise protection on
expected funding; heterogeneous premiums or screening menus;
entry/exit dynamics; endogenous cost, premium rule or levy
rate; a canonical-economy join; any real-economy number.

## Gaps and CI risks

Gaps: PARTIAL as above — uniform premium, aggregate external
funding, risk-neutral two-type values; concave-utility
participation only through the cited Stage 1198 legs;
liquidity (draft 1306), dynamics, and boundary governance
remain outside the threshold theorems.

CI risk: stage is integrated, integrated in v2.32, not compiled;
no local oleans, so the integration build and axiom harvest
are the integrated library build check. Main risks: anonymous scheme
literals matching `Scheme` field order in the headline and
witness; `fin_cases` plus `norm_num` evaluating `![a, b] j`
and `![1, 3] j` entries; definitional unfolding of
`Voluntary`/`Funded` and of the Stage 1233 admission vote to
`VotingPower.Decisive` in `access_boundary_control_cited`;
`simp [LeviesAndInheritance.levyStep]` computing the witness
levy step including the `Fin 2` card cast; `simp` reducing
empty-finset card casts in the zero-participation legs;
component projections of the cited conjunctions matching
their source order; `div_le_iff₀`/`div_lt_iff₀`/
`div_mul_cancel₀` forms in the threshold algebra.

## Priority 1 and 3 audit

`witness_access_participation_protection` already applies the package theorem at concrete scheme numbers. The existing NEGATIVE results drop funding, participation or levy capacity in the same scheme model. No Lean change was needed.

Backfill recount (this round, note only): label remains **PARTIAL** in both the formal header and this note; no label upgrade. `witness_access_participation_protection` already applies `access_participation_protection_package` by name at concrete values, and 7 NEGATIVE declaration(s) are present in the same model, so no Lean addition was made. Declaration count is 33 with 33 qualified `#print axioms` lines (grep recount, comments excluded). Not compiled locally in this round; CI is the compile and axiom verdict.
