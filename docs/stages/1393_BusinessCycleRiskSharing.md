# Stage 1393: Business-cycle risk sharing

**Status: PARTIAL.** Roadmap 1367–1416, Milestone 16
(1392–1396), Stage 1393: how different ownership and
financing structures distribute cyclical risk. Landed
base: one loss under ownership vs debt with identical
resources — ownership spreads by stakes, debt
concentrates on the entrepreneur (`ShockSharing`,
Stage 361); share claims solvent in every state, fixed
claims default below a threshold and amplify dispersion
(`SolvencyByConstruction`, Stage 272) — grep-verified in
`formal/`, cited whole in `cited_risk_sharing_legs_beside_headline`.
stage integrated in v2.32 only; integrated in v2.32. Neighbouring stages 1392, 1394–1396
prose-cited only, not imported.

## Model

One enterprise, two states: boom output, bust output.
`CycleEconomy` — entrepreneur/outsider stakes E, F,
face claim D, fixed wage w, reserve, consumption floor,
hybrid weight θ. Four structures at output Y: ownership
(outsider share s = F/(E+F), payoffs sY and (1−s)Y),
debt (creditor min D Y, entrepreneur max (Y−D) 0),
fixed wage (workers w, residual Y−w), hybrid (outsider
θ·sY + (1−θ)·min D Y, entrepreneur the rest).
Reserve need = max (floor − payoff) 0; pooled payoff =
(boom + bust)/2 for two mirror-image firms.

## Results

- `share_bounds_and_conservation`: 0 < s < 1; all four
  structures pay out exactly Y at every Y.
- `ownership_cycle_incidence`: entrepreneur absorbs
  E/(E+F) of the boom–bust swing, outsider F/(E+F);
  both positive in a downturn; sum = output swing.
- `debt_cycle_incidence_regimes`: D ≤ bust ⇒ creditor
  swing 0, entrepreneur swing = whole swing;
  bust < D < boom ⇒ creditor D−bust, entrepreneur
  boom−D; boom ≤ D ⇒ entrepreneur swing 0, creditor
  whole swing; swings always sum to output swing.
- `structure_comparison_downturn`: covered regime —
  debt and fixed wage put whole swing on residual
  claimant, none on creditor/workers; ownership
  entrepreneur swing strictly smaller; hybrid swing =
  θ·ownership swing + (1−θ)·debt swing, between them.
- `default_and_solvency_thresholds`: debt shortfall
  max (D−bust) 0 = D − creditor payoff, positive iff
  bust < D; ownership/hybrid outsider payoffs in
  [0, Y]; wage residual negative iff Y < w.
- `fixed_claim_procyclical_share`: D/boom < D/bust;
  ownership share of output constant across states;
  residual ratio (boom−D)/(bust−D) > boom/bust.
- `reserve_and_floor`: reserve holds floor iff it
  covers the gap; need reaches floor, zero iff payoff
  ≥ floor, positive iff payoff < floor, monotone
  decreasing in payoff; lower bust payoff ⇒ ≥ need.
- `pooling_idiosyncratic_vs_aggregate`: mirror firms
  pooled pay midpoint in both idiosyncratic states
  (swing 0 vs whole swing unpooled); aggregate pooled
  pays boom in boom, bust in bust — aggregate swing
  untouched.
- `intertemporal_smoothing`: transferring half the
  ownership entrepreneur swing boom→bust equalises
  consumption at payoff midpoint; feasibility iff
  payoff sum non-negative.
- `business_cycle_risk_sharing` (headline):
  conservation, ownership incidence, covered-regime
  debt incidence, default threshold vs ownership
  solvency, procyclical fixed share vs constant
  ownership share, reserve-need monotonicity, pooling
  removes idiosyncratic and no aggregate swing.

## NEGATIVE

- `aggregate_risk_unshareable_NEGATIVE`: no split of
  bust output puts two parties both at a floor with
  2·floor > bust; pooled aggregate bust payoff = bust
  < 2·floor. Aggregate bust not insurable internally.
- `debt_concentrates_small_downturn_NEGATIVE`: covered
  regime creditor absorbs exactly 0, entrepreneur all,
  strictly more than under ownership where outsider
  absorbs a positive stake share.
- `sharing_not_level_protection_NEGATIVE`: larger
  outsider share strictly lowers entrepreneur bust
  payoff; witness ownership bust payoff 18 < floor 25
  with no default. Incidence ≠ level guarantee.

## Witness (concrete)

Boom 120, bust 60, stakes 30/70, D = 50, wage 40,
reserve 10, floor 25, θ = 1/2. s = 7/10; ownership
36/18 and 84/42; debt 70/10 and 50/50; wage residual
80/20; hybrid outsider 67/46, entrepreneur 53/14;
swings 18, 42, 60, 0; reserve needs 7 (ownership),
15 (debt), 11 (hybrid); reserve 10 holds floor under
ownership (18+10 ≥ 25), not under debt (10+10 < 25);
pooled 90; equalising transfer 9 → consumption 27/27;
D/boom = 5/12, D/bust = 5/6. 30 conjuncts.

## Supplied vs derived

| Supplied | Derived |
| --- | --- |
| Boom/bust output, stakes E, F | Share bounds, conservation, swing incidence |
| Face claim D, wage w, hybrid θ | Debt regimes, hybrid swing, thresholds |
| Reserve, consumption floor | Reserve need, monotonicity, floor condition |
| Mirror-firm pooling setup | Idiosyncratic removed, aggregate untouched |
| Landed loss/solvency legs | Cited legs (361, 272) |

## Built on / not claimed / honest gaps

Built on `ShockSharing` (361), `SolvencyByConstruction`
(272), cited as proved there; cited-leg theorem carries
the extra hypothesis loss < E+F that the landed
survival/shift statements require. Not claimed / gaps:
ownership does not raise bust output, protect a level,
or dominate in welfare for every party; many states
with probabilities/expected utility; endogenous boom
and bust (1392); state-contingent prices/wages;
contracts beyond hybrid weight (1382); agency over the
cycle (1383–1384); default costs/renegotiation; reserve
accumulation as dynamic policy; contagion (1394);
stabilisation (1395); join to landed GE; no
real-economy numbers.

CI risk: stage integrated, integrated in v2.32; no local Lean
toolchain on this host, so no compile claim — first
full check is integration build + axiom harvest. Main
risks: `field_simp` share/swing identities;
`div_lt_div_of_pos_left` signature; `norm_num`
unfolding the witness structure projections; tuple
indices in the headline; named-argument citations
matching landed binders exactly.
Audit: 932 lines, 30 declarations, 30 qualified
`#print axioms`, fields one per line, clean token
audit (no sorry/admit, no lambda, no tool mentions).

## Headline witness fix

- `headline_witness`: the concrete witness record satisfies every headline
  hypothesis. Each hypothesis is a stated conjunct.
  The last leg applies the headline theorem at that
  record. Evaluating a definition at numbers does not
  count as this witness.
- Label stays PARTIAL. OPEN gaps stay as stated above.
Composition OPEN: `cited_risk_sharing_legs_beside_headline` states imported legs beside the headline. They are not used in the headline proof. Joining them at shared objects is OPEN. Status remains PARTIAL.

Backfill (1390–1394 round): `headline_witness` already
present (applies `business_cycle_risk_sharing` by
name); `headline_NEGATIVE` added — drops `hcycle`
(`bustOutput < boomOutput`) in the same witness
economy with `boomOutput := 30`, where the ownership
entrepreneur payoff does not rise from bust to boom.
Qualified `#print axioms` added. Label remains
PARTIAL, not upgraded. Audit count corrected above.
Not compiled in this round; no compile claim.
