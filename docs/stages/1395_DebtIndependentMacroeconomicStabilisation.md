# Stage 1395: Debt-independent macroeconomic stabilisation

**Status: PARTIAL.** Roadmap 1367–1416, Milestone 16
(1392–1396), Stage 1395: stabilisation mechanisms that
do not depend on interest-bearing debt as the default
instrument. Landed base: reserve payout in every state
keeps wealth positive under joint failure
(`ReserveCover.wealth_pos`, Stage 713); adding debt to
spanning interest-free contracts enlarges no budget set
(`InterestFreeImpl.debt_adds_nothing`, Stage 320); share
claims solvent in every state, fixed claims short
exactly below threshold (`SolvencyByConstruction`,
Stage 272) -- grep-verified in `formal/`. stage integrated in v2.32
only; integrated in v2.32.
Neighbouring stages 1392–1394, 1396 prose-cited only,
not imported.

## Model

One shocked economy, one target. Output gap =
max (target − shocked) 0. Debt-free capacity = reserve
draw + levy proceeds (rate · base) + ownership
injection; residual = max (gap − capacity) 0; support
used = min capacity gap; stabilised output = shocked +
support. `StabilisationSystem` also carries consumption
and floor, reserve stock, baseline levy base, transfer,
debt face/rate for comparison, ownership share/receipts,
mutual pool/claim, multiplier, replenishment.

## Results

- `gap_arithmetic`: gap non-negative, positive iff
  shocked < target, zero iff target ≤ shocked, antitone
  in shocked output.
- `capacity_covers_iff`: residual zero iff capacity ≥
  gap, positive iff capacity < gap, = gap − capacity
  when short; antitone in capacity, monotone in gap.
- `instrument_capacity_addition`: capacity is the sum
  of the three instruments; each ≤ capacity at
  non-negative others; raising any one weakly lowers
  residual.
- `levy_financed_stabilisation`: proceeds non-negative,
  monotone in rate and base; levy alone covers gap iff
  rate ≥ gap/base (base > 0) — required rate derived.
- `reserve_draw_and_replenishment`: draw + reserve
  after = stock; after ≥ 0 iff draw ≤ stock;
  replenishment restores stock iff ≥ draw; two draws
  fit iff twice draw ≤ stock.
- `ownership_vs_debt_service`: service = face + burden,
  burden > 0 and service > face at positive face/rate;
  receipts short of service iff below it; ownership
  payment in [0, receipts], zero at zero receipts,
  positive at positive share/receipts; zero face ⇒
  zero service and burden.
- `automatic_stabiliser`: disposable = income − levy +
  transfer; income fall passes through scaled by
  (1 − rate), strictly damped for rate in (0,1);
  transfer reaches floor iff ≥ floor − consumption.
- `mutual_pool_stabilisation`: payout = min pool claim,
  = claim iff claim ≤ pool; uncovered = residual of
  claim against pool; two claims fit iff twice ≤ pool.
- `stabilisation_without_debt`: capacity ≥ gap ⇒
  residual 0, support = gap, stabilised = target;
  support ≤ gap and ≤ capacity; zero debt face ⇒ zero
  service/burden, capacity unchanged (no debt term).
- `multiplier_response`: monotone in support and
  multiplier; ≥ support at multiplier ≥ 1, ≤ support
  in unit interval; covers gap iff support ≥
  gap/multiplier.
- `targeted_transfer_distribution`: transfer to lower
  income closes gap by exactly the transfer; equal
  transfer to both leaves gap unchanged.
- `prefunding_vs_borrowing_cost`: borrowing amount at
  positive rate repays amount + burden > amount;
  drawing consumes exactly the amount of stock;
  difference is exactly the burden.
- `debt_independent_macroeconomic_stabilisation`
  (headline): covering capacity closes gap and restores
  target at zero debt service; required levy rate;
  damping; ownership inside receipts vs service above
  face; borrowing costs exactly the burden more.

## NEGATIVE

- `insufficient_capacity_NEGATIVE`: instruments
  15+10+15 = 40, all positive, leave residual 60
  against gap 100; general form included.
  Debt-independent ≠ unlimited.
- `procyclical_levy_base_NEGATIVE`: rate 1/10 on
  baseline base 400 raises 40 (covers gap 40), on
  shocked base 100 raises 10, residual 30. Levy sized
  on unshocked base is not sized for the shock.
- `reserve_depletion_NEGATIVE`: stock 60, draw 40
  leaves 20, second identical draw short by 20;
  general form included. Unreplenished reserve is a
  one-crisis instrument.

## Witness (concrete)

Baseline 200, shocked 140, target 180, gap 40. Reserve
90, draw 15, after 75, replenishment 15 restores 90.
Levy 1/10 · base 100 = 10; on baseline base 400 = 40.
Injection 15. Capacity 40, residual 0, support 40,
stabilised 180 = target. Consumption 68, floor 80,
transfer 12, after 80, disposable 138. Debt face 40,
rate 1/4, service 50, burden 10. Share 1/4 of receipts
80 pays 20. Pool 50, claim 40, payout 40. Multiplier
3/2 · support 40 = 60. Required levy rate gap/base =
2/5. 20 conjuncts.

## Supplied vs derived

| Supplied | Derived |
| --- | --- |
| Outputs, target, consumption, floor | Gap, stabilised output, floor threshold |
| Reserve stock/draw, replenishment | Reserve after, restoration threshold |
| Levy rate, both bases | Proceeds, required rate gap/base |
| Injection, share, receipts | Capacity, ownership payment bounds |
| Debt face/rate, pool/claim, multiplier | Service, burden, payout, response |

## Built on / not claimed / honest gaps

Built on `ReserveCover` (713),
`InterestFreeImplementation` (320),
`SolvencyByConstruction` (272), cited as proved there.
Not claimed / gaps: thresholds are accounting
boundaries at supplied capacity, not evidence any real
economy holds it; debt-independent ≠ costless (reserve
accumulated, levy paid, injection dilutes); endogenous
shock/output response (multiplier supplied); levy base
responding to levy; injection dilution/pricing; reserve
accumulation as chosen policy; monetary/price-level and
open-economy stabilisation; repeated-shock dynamics
beyond depletion bound; join to landed GE; no real
numbers.

CI risk: stage integrated, integrated in v2.32; no local Lean
toolchain on this host, so no compile claim — first
full check is integration build + axiom harvest. Main
risks: `norm_num` unfolding witness projections and
min/max; tuple indices in headline; `le_min`-style
lemma names; named-argument citations matching sources
(`ReserveCover.wealth_pos` implicit R/y/u,
`InterestFreeImpl.debt_adds_nothing` set-builder
statement restated verbatim); `noncomputable section`
placement.
Audit: 947 lines, 36 declarations, 36 qualified
`#print axioms`, fields one per line, clean token
audit (no sorry/admit, no lambda, no tool mentions).

## Headline witness fix

- `headline_witness`: the concrete witness record satisfies every headline
  hypothesis. Each hypothesis is a stated conjunct.
  The last leg applies the headline theorem at that
  record. Evaluating a definition at numbers does not
  count as this witness.
- Label stays PARTIAL. OPEN gaps stay as stated above.
Composition OPEN: `cited_stabilisation_legs_beside_headline` states imported legs beside the headline. They are not used in the headline proof. Joining them at shared objects is OPEN. Status remains PARTIAL.

Backfill check (2026-12-21): witness/NEGATIVE pair already present
in formal — `headline_witness` applies the headline theorem by
name at `witnessSystem`, with `insufficient_capacity_NEGATIVE`, `procyclical_levy_base_NEGATIVE`, `reserve_depletion_NEGATIVE` (3 NEGATIVEs).
No formal edit made in this round. Label PARTIAL aligns formal
and note; not upgraded. Not compiled locally in this round;
no compile claim — CI/lane verdict remains the check.
