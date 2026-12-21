# Stage 1388: Endogenous price discovery

**Status: PARTIAL.** Roadmap 1367–1416, Milestone 15
(1387–1391), Stage 1388: price formation and adjustment
under decentralised supply and demand. Landed base: entry
lowering the full-regime price and possibly destroying
incumbent viability
(`ComputeOperatorEntryExit.entry_lowers_price`,
`entry_can_cause_exit`, Stage 1157) — grep-verified in
`formal/`, cited whole in `cited_price_discovery_legs_beside_headline`.
Stage 1155 (price cannot create capacity) and
`TatonnementStability` (continuous adjustment stability)
prose-cited only. stage integrated in v2.32 only; integrated in v2.32,
Neighbouring Milestone 15
stages prose-cited only, not imported.

## Model

`PriceMarket`: demand `A − b·p`, supply `s0 + d·p`,
adjustment speed κ for revision `p + κ·excess p`, buyer
value v, seller cost c, bid/ask quotes, capacity cap,
per-unit wedge τ. No field is a centrally set price;
every price is derived from schedules, quotes or the
revision rule. Clearing price p\* = (A−s0)/(b+d),
quantity q\* = (dA + b·s0)/(b+d).

## Results

- `clearing_existence_uniqueness`: excess zero at p\*,
  demand = supply = q\*, unique clearing price; p\* > 0
  iff s0 < A; q\* > 0 iff 0 < dA + b·s0.
- `excess_sign_and_monotonicity`: demand strictly
  falling, supply strictly rising, excess strictly
  falling and factorising as (b+d)(p\*−p); shortage iff
  p < p\*, surplus iff p > p\*. Sign locates the price.
- `comparative_statics_shifts`: demand shift Δ raises
  p\* by Δ/(b+d), q\* by dΔ/(b+d); supply-base shift
  (entry) lowers p\* by Δ/(b+d), raises q\* by bΔ/(b+d).
- `tatonnement_dynamics`: one revision scales the gap
  by 1−κ(b+d), n revisions by its n-th power;
  0 < κ(b+d) < 1 shrinks with no overshoot, = 1 clears
  in one step, 1–2 overshoots while shrinking.
- `quotes_and_gains_split`: midpoint inside ordered
  quotes; surpluses sum to v−c; both non-negative iff
  c ≤ p ≤ v; such a price exists iff c ≤ v; value–cost
  midpoint splits gains equally.
- `capacity_rationing`: trade is the short side;
  shortage − surplus = excess, product zero; capped
  trade respects cap and demand; rationing price
  (A−cap)/b makes demand = cap and exceeds p\* by
  (q\*−cap)/b when capacity binds.
- `wedge_incidence`: buyer/seller prices differ by τ,
  demand at buyer price = supply at seller price;
  quantity falls b·d·τ/(b+d); buyer price up
  dτ/(b+d), seller price down bτ/(b+d); revenue τ·q_τ.
- `endogenous_price_discovery` (headline): unique
  clearing, sign signal, contracting no-overshoot
  revision, gains split at midpoint, rationing premium,
  wedge incidence — coordination by price signal, no
  central allocator in the model.

## NEGATIVE

- `adjustment_instability_NEGATIVE`: κ(b+d) = 2 flips
  the gap at unchanged magnitude, never reaches
  clearing from off it; > 2 strictly grows the gap;
  κ = 0 never moves despite nonzero excess. Too fast
  is as fatal as not adjusting.
- `clearing_not_viable_NEGATIVE`: explicit markets
  clear at p\* = 55, q\* = −45 and at p\* = −5, q\* = 5
  with positive slopes. Clearing algebra is not a
  viability theorem.
- `price_alone_not_quantity_NEGATIVE`: two markets
  share p\* = 20 with q\* = 80 vs 40 and gains 20 vs
  15. Price alone does not pin quantity, scale or gains.

## Witness (concrete)

A=120, b=2, s0=20, d=3, κ=1/10, v=50, c=30, bid 38,
ask 42, cap 70, τ=5. p\*=20, q\*=80, excess 50 at
p=10, −50 at p=30, revision 10→15→35/2, traded 50,
shortage/surplus 50, spread 4, midpoint 40, surpluses
10/10, rationing price 25, wedge prices 18/23, wedged
quantity 74, revenue 370, capped trade 70. 30
conjuncts, headline hypotheses discharged in statement.

## Supplied vs derived

| Supplied | Derived |
| --- | --- |
| Intercepts, slopes, linear forms | Clearing price/quantity, uniqueness |
| Adjustment speed κ | Gap dynamics, stability thresholds |
| Value, cost, bid, ask | Spread/midpoint, gains split |
| Capacity, wedge τ | Rationing premium, incidence split |
| Landed entry legs (1157) | Sign signal, shift statics, NEGATIVEs |

## Built on / not claimed / honest gaps

Built on `ComputeOperatorEntryExit` (1157, landed,
grep-verified), cited as proved there. Not claimed /
gaps: no claim adjustment reaches clearing in any real
market or at any speed (NEGATIVE proves speeds where
it does not); clearing price not claimed fair or
efficient beyond gains accounting; quotes not claimed
to reflect value/cost; many goods and cross-price
effects, nonlinear schedules, income effects; strategic
quotes/private information (1389); coalitions/entry
game (1390); planner equivalence (1391); inventories,
intertemporal arbitrage; nominal level (1380); join to
landed GE beyond citation; no real-economy numbers.

CI risk: stage integrated, integrated in v2.32; integration
build + axiom harvest are first full compiler check
with the landed import. A local Mathlib-only
stripped-copy check (landed import has no local olean
here, cited theorem removed for that check only): first
run completed and surfaced five errors (noncomputable
definitions, an unfold, a negation parse, a surplus
goal, a disjunction case), all fixed in the draft; the
rerun was killed before a verdict, so no compile claim
is made for the module as written. All other
declarations in that first run reported only the
standard axioms. Main risks:
`field_simp` division identities (clearing, rationing
premium, wedge); `div_pos_iff_of_pos_right` /
`mul_pos_iff_of_pos_left` / `mul_lt_of_lt_one_left`
names; structure-update projections in comparative
statics; `priceIter` recursion unfolding in witness
`norm_num`; cited restatement matching source exactly
(`entry_lowers_price` implicit M).
Audit: 1069 lines, 39 declarations, 39 qualified
`#print axioms`, fields one per line, clean token audit
(no sorry/admit, no lambda, no tool mentions).

Fix note. `headline_witness` applies `endogenous_price_discovery` at the witness market. `headline_NEGATIVE` drops adjustment stability. Status stays PARTIAL. OPEN: strategic quote formation.
Composition OPEN: `cited_price_discovery_legs_beside_headline` states imported legs beside the headline. They are not used in the headline proof. Joining them at shared objects is OPEN. Status remains PARTIAL.

## Backfill audit (1385–1389 round)

Witness + NEGATIVE pair already present in formal, so no Lean
change and no separate `Witness1388` module: `headline_witness`
applies `endogenous_price_discovery` by name at `witnessMarket`
(price 10), and `headline_NEGATIVE` drops the single named
hypothesis `hk1 : m.adjustmentSpeed * (m.demandSlope +
m.supplySlope) < 1` on the same model
(`{ witnessMarket with adjustmentSpeed := 1 }`), where one
revision no longer moves the price closer to clearing.
`witness_concrete` has 30 conjuncts. Count checked against
formal: 1069 lines, 39 declarations, 39 qualified
`#print axioms` lines, names matching in order (stale audit
count 1023/37/37 corrected above). Label remains PARTIAL in
formal and note (strategic quote formation and the cited-legs
composition OPEN, as above); not upgraded. Not compiled in
this round — note-only alignment; CI is the verdict.
