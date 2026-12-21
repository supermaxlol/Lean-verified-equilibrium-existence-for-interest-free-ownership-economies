# Stage 1410: Comparative financial architecture

**Status: PARTIAL.** Roadmap 1367–1416, Milestone 19
(1407–1411), Stage 1410: matched comparisons of debt-based,
equity-based, ownership-based and mixed financial
architectures. Landed base: neither mixed payout rule beats
the other on both floor and reward
(`ConstitutionComparison.no_dominance`, 1094); mixed rule
pays out exactly total, respects floor, separates holders
by share gap (`GovernanceComparison.mix_total`, `mix_floor`,
`mix_gap`, 1088); equity shares summing to one clear with
no bond outstanding (`EquityDebt.equity_debt_clears`, 285);
par claims above assets leave a holder short, NAV payment
pays exactly assets (`FinancingClaims.par_trilemma`,
`nav_total`) -- grep-verified in `formal/`. stage integrated in v2.32
only; integrated in v2.32. Neighbours
1407–1409, 1411 prose-cited only, not imported. **No data
in hand and none claimed**; outcomes are supplied numbers
at a stated matched baseline.

## Model

Four architectures (debt, equity, ownership, mixed) at one
common baseline capital/population + matching tolerance.
Per architecture: baseline capital, output, investment,
downside loss, claims, broad share. Common assets/reserves.
Mixed weight on ownership side. No estimation, no causal
attribution of any gap to an architecture.

## Results

- `matching_conditions`: matching residual = architecture
  baseline − common baseline, zero iff equal; all four zero
  ⇒ pairwise equal baselines; within-tolerance band form.
- `output_comparison`: output gap = ownership − debt output,
  positive iff ownership > debt, zero iff equal; gap chain
  through equity adds up.
- `investment_comparison`: investment gap likewise, chain
  through equity adds up.
- `downside_loss_comparison`: loss reduction = debt loss −
  ownership loss, positive iff ownership loss < debt loss;
  splits through equity loss.
- `claims_and_cover_comparison`: cover surplus = assets +
  reserves − claims per architecture, ≥ 0 iff claims within
  cover; ownership−debt surplus difference = claims
  reduction (debt − ownership claims).
- `broad_ownership_comparison`: broad share gap = ownership
  − debt broad share, sign/zero forms; complements reverse
  gap; chain through equity adds up.
- `mixed_architecture_construction`: mixed value =
  w·ownership + (1−w)·debt; w=0 ⇒ debt, w=1 ⇒ ownership;
  w in [0,1], debt ≤ ownership ⇒ mixed between the two;
  mixed − debt = w·gap, ownership − mixed = (1−w)·gap.
- `mixed_outcomes_and_residuals`: zero mixed residuals ⇒
  mixed output/investment/loss/claims/broad share are
  exactly the weighted mixes.
- `dominance_and_tradeoff`: dominance on stated criteria
  iff output/investment/broad share gaps ≥ 0 and loss/claims
  reductions ≥ 0; higher output + higher loss ⇒ no
  dominance either direction on those two criteria.
- `ratio_and_per_capita_comparison`: ownership/debt output
  ratio > 1 iff ownership > positive debt output;
  per-capita gap = output gap/population.
- `tolerance_and_material_difference`: |output gap| ≤ tol
  iff gap in [−tol, tol]; outside iff below −tol or above
  tol (`abs_le`/`lt_abs`).
- `joint_matched_comparison`: zero matching + zero mixed
  residuals + ownership/debt claims in cover ⇒ baselines
  equal, mixed outcomes are mixes, cover surpluses ≥ 0,
  output chain adds up.
- `scale_and_units_architecture`: common scaling leaves
  output ratio unchanged, scales mixed value, gaps and
  cover surplus; per-capita · population = output.
- `comparative_financial_architecture` (headline): under
  matching/mixed/cover conditions — baselines equal, mixed
  outcomes are mixes, claims covered, output/investment
  chains add up, surplus difference = claims reduction,
  loss reduction = debt − ownership loss.

## NEGATIVE

- `unmatched_baseline_NEGATIVE`: same witness record, debt
  baseline 1800 ⇒ matching hypothesis fails, residual −200,
  equal-baselines leg fails.
- `mixed_weight_outside_unit_NEGATIVE`: same record, mixed
  weight 6/5 ⇒ zero-residual hypothesis fails, residual −30,
  mixed-is-the-mix leg fails.
- `claims_beyond_cover_NEGATIVE`: same record, ownership
  claims 950 vs assets 800 + reserves 100 ⇒ cover hypothesis
  fails, surplus −50, non-negative surplus leg fails.
- `output_gain_with_loss_tradeoff_NEGATIVE`: same record,
  ownership loss 150 > debt 120 ⇒ loss criterion fails, loss
  reduction −30, positive reduction leg fails.

## Witness (concrete)

Baseline capital 2000, population 50, tolerance 25, all
architecture baselines 2000. Outputs debt 950, equity 980,
ownership 1000, mixed 980. Investments 200, 230, 250, 230.
Downside losses 120, 90, 60, 84. Claims 900, 800, 750,
810. Assets 800, reserves 100; cover surpluses 0, 100,
150, 90. Broad shares 1/5, 2/5, 3/5, 11/25. Mixed weight
3/5. Ownership−debt: output gap 50, investment gap 50,
loss reduction 60, claims reduction 150, broad share gap
2/5. Per-capita debt 19, ownership 20; ratio 20/19.
22 conjuncts.

## Supplied vs derived

| Supplied | Derived |
| --- | --- |
| Common baseline capital/population, tolerance | Matching residuals, per-capita values |
| Architecture baseline capitals | Matching equality/band position |
| Outputs by architecture | Output gaps, ratio, per-capita gap |
| Investments by architecture | Investment gaps |
| Downside losses by architecture | Loss reduction |
| Claims by architecture; assets, reserves | Cover surpluses, claims reduction |
| Broad shares by architecture | Broad share gap |
| Mixed weight + mixed outcomes | Weighted mixes, mixed residuals |

No dataset supplied or claimed; supplied = baselines and
outcomes a matched comparison would have to report.

## Built on / not claimed / honest gaps

Built on `ConstitutionComparison` (1094),
`GovernanceComparison` (1088), `EquityDebt` (285),
`FinancingClaims`, cited as proved there. Not claimed /
gaps: no data in hand; supplied numbers ≠ outcomes of any
real architecture, estimates or forecasts; positive gap ≠
evidence an architecture performs better; dominance on
stated criteria ≠ welfare ranking; mixed value between
supplied values ≠ feasible mixed institution; dataset/
matched sample (1409); observables (1407); identification/
calibration (1408); out-of-sample comparison (1411);
causal attribution; heterogeneity; dynamics/transition/GE
feedback; join to landed GE; no real numbers.

CI risk: stage integrated, integrated in v2.32; no local Lean
toolchain claim — first full check is integration build +
axiom harvest. Main risks: `GovernanceComparison.mix`
citations with implicit `{ι}`/`[Fintype ι]`/`[Nonempty ι]`
and `@`-explicit instance arguments; `EquityDebt` citation
with omitted `[Fintype S]` instance assumed as transcribed;
`ConstitutionComparison.no_dominance` implicit-binder
transcription; `one_lt_div`/`sub_div`/`abs_le`/`lt_abs`/
`mul_div_mul_left` forms; `simp` on `|gap|` at zero gap and
on `|residual|` in unmatched NEGATIVE; tuple indices in
joint/headline projections; import weight of
`ConstitutionComparison`; `norm_num` on `|residual|`
NEGATIVE conjuncts; `noncomputable section` placement.
Audit: 1077 lines, 35 declarations, 35 qualified
`#print axioms` in declaration order, fields one per line,
clean token audit (no sorry/admit, no lambda, no tool
mentions).

## Headline witness fix

- `headline_witness`: the concrete witness record satisfies every headline
  hypothesis. Each hypothesis is a stated conjunct.
  The last leg applies the headline theorem at that
  record. Evaluating a definition at numbers does not
  count as this witness.
- Label stays PARTIAL. OPEN gaps stay as stated above.
- Changed: all four NEGATIVEs. Old arithmetic legs. New same record forms. One named criterion fails in each. The matching conclusion leg fails.
- Not compiled in this round: no local compile verdict; CI is the verdict.
Composition OPEN: `cited_architecture_legs_beside_headline` states imported legs beside the headline. They are not used in the headline proof. Joining them at shared objects is OPEN. Status remains PARTIAL.
