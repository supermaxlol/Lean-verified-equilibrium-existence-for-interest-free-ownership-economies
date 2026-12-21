# Stage 1394: Systemic crisis and contagion

**Status: PARTIAL.** Roadmap 1367–1416, Milestone 16
(1392–1396), Stage 1394: financial distress,
supply-chain failures, liquidity crises and systemic
propagation. Landed base: one-link contagion condition
and ownership payments never defaulting
(`DebtCascade.contagion_iff`, `own_never_defaults`,
Stage 809); debt shortfall passed downstream, ownership
reaching every downstream enterprise
(`SupplyChainRisk.debt_cut_off`, `own_reaches`,
Stage 1076); fixed claims above output not all payable
(`SolvencyByConstruction`, Stage 272, prose-cited in
header; cited legs use 809/1076/272) — grep-verified in
`formal/`. stage integrated in v2.32 only; integrated in v2.32, no repo
edits or commits. Neighbouring stages 1392, 1393,
1395–1396 prose-cited only, not imported.

## Model

Three-node chain: initial loss hits node 1; distress =
shortfall (buffer, incoming loss) = max (loss − buffer)
0; transmitted loss = min exposure distress, node by
node. `CrisisSystem` also carries liquidity block
(liquid reserve, withdrawal demand, illiquid assets,
liabilities, fire-sale discount, sale quantity, price
impact), supply block (capacities, input shares,
upstream/shocked output; downstream = min capacity
(share · upstream)), propagation rate for feedback
rounds. Buffer/exposure non-negativity is hypothesised
where containment needs it.

## Results

- `shortfall_arithmetic`: non-negative, positive iff
  loss > buffer, zero iff loss ≤ buffer.
- `cascade_containment_threshold`: node-1 distress
  positive iff loss > buffer1; loss ≤ buffer1 ⇒ zero
  transmitted loss and distress at every node.
- `cascade_propagation_thresholds`: node-2 (node-3)
  distress positive iff transmitted loss exceeds its
  buffer; uncapped exposures ⇒ distress2 =
  shortfall (buffer1+buffer2) loss, distress3 =
  shortfall (buffer1+buffer2+buffer3) loss — buffers
  in series add.
- `exposure_cap_containment`: exposure12 ≤ buffer2 ⇒
  cascade stops at node 2 at any loss size;
  exposure23 ≤ buffer3 ⇒ stops at node 3.
- `gross_amplification_bounds`: transmitted ≤ distress
  and ≤ exposure; gross transmitted ≤ sum of exposures;
  distress non-negative; all distress/transmitted
  monotone in initial loss.
- `liquidity_crisis_threshold`: gap positive iff
  withdrawals > liquid resources (reserve + proceeds),
  zero iff not; proceeds fall in discount; sale covers
  withdrawals iff quantity ≥ shortfall/(1−discount).
- `fire_sale_feedback`: proceeds + loss = quantity;
  net worth after loss negative iff loss > net worth;
  linear price impact: realised price falls in quantity,
  impact loss = impact · quantity².
- `supply_chain_propagation`: downstream monotone in
  upstream; within capacity = share·upstream, shock
  transmits in exact proportion through one and two
  links; capacity binding ⇒ output = capacity, shock
  absorbed; zero upstream ⇒ zero downstream.
- `ownership_vs_debt_links`: debt link min face
  receipts short of face iff receipts < face; ownership
  link share·receipts in [0, receipts], positive when
  share and receipts positive, monotone in receipts.
- `containment_policy_comparison`: buffer increase
  leaves shortfall = max (old shortfall − increase) 0;
  increase ≥ shortfall eliminates distress, smaller
  increase reduces it by exactly the increase; pool
  covers one loss iff within pool, two equal losses
  iff twice loss within pool.
- `feedback_rounds_bound`: three-round gross =
  L(1+ρ+ρ²) ≥ L, < L/(1−ρ) for ρ ∈ (0,1), L > 0;
  monotone in ρ.
- `systemic_crisis_and_contagion` (headline):
  containment, buffer addition, exposure-cap
  containment, monotonicity, liquidity threshold,
  fire-sale solvency threshold, proportional supply
  transmission, debt vs ownership link behaviour.

## NEGATIVE

- `local_solvency_not_system_NEGATIVE`: every witness
  buffer > idiosyncratic loss 9, yet loss 50 distresses
  all three nodes (30, 15, 5). Node-by-node solvency
  does not certify the system.
- `solvent_but_illiquid_NEGATIVE`: net worth 20 > 0
  with liquidity gap 30 > 0 simultaneously. Solvency
  does not imply liquidity.
- `reserve_pool_aggregate_NEGATIVE`: pool 50 covers
  loss 40 alone (shortfall 0), not both (shortfall 30);
  general form included. Idiosyncratic sizing ≠
  systemic sizing.

## Witness (concrete)

Loss 50, buffers 20/15/10, exposures 100/100: distress
30/15/5, transmitted 30/15, shortfall vs total buffers
45 = 5. Liquid reserve 10, withdrawals 60, illiquid
100, liabilities 90: net worth 20; discount 1/2, sale
40: proceeds 20, resources 30, gap 30, fire-sale loss
20, net worth after loss 0; price impact 1/80 gives
same proceeds 20 and impact loss 20. Upstream 120→60,
shares 1/2, capacities 80/100: downstream 60→30, then
30→15. ρ = 1/2: gross 175/2 < bound 100.
20 conjuncts.

## Supplied vs derived

| Supplied | Derived |
| --- | --- |
| Initial loss, buffers, exposures | Distress/transmitted per node, thresholds |
| Reserve, withdrawals, discount, sale | Liquidity gap, proceeds, solvency threshold |
| Capacities, input shares, upstream | Transmission proportion, absorption |
| Propagation rate ρ | Feedback gross loss and bound |
| Landed cascade/chain legs | Cited legs (809, 1076) |

## Built on / not claimed / honest gaps

Built on `DebtCascade` (809), `SupplyChainRisk` (1076),
`SolvencyByConstruction` (272),
cited as proved there. Not claimed / gaps: thresholds
are accounting boundaries at supplied buffers/exposures,
not safety predictions; distress is shortfall arithmetic,
not legal default or welfare; general networks with
claim cycles/clearing; endogenous exposures/buffers;
runs as equilibrium; price impact feeding other buffers;
substitution/inventories in supply chains; default costs;
backstops/stabilisation (1395); recovery (1396); join
to landed GE; no real-institution numbers.

CI risk: stage integrated, integrated in v2.32; no local Lean
toolchain on this host, so no compile claim — first
full check is integration build + axiom harvest. Main
risks: definitional unfolding of distress/transmitted
in `exact` against shortfall lemmas; `norm_num`
unfolding witness structure projections and min/max;
`nlinarith` feedback bound; tuple indices in headline;
named-argument citations (`DebtCascade.pO/pD` implicit
binders) matching sources exactly; import weight of
`SupplyChainRisk`.
Audit: 1000 lines, 34 declarations, 34 qualified
`#print axioms`, fields one per line, clean token
audit (no sorry/admit, no lambda, no tool mentions).

## Headline witness fix

- `headline_witness`: the concrete witness record satisfies every headline
  hypothesis. Each hypothesis is a stated conjunct.
  The last leg applies the headline theorem at that
  record. Evaluating a definition at numbers does not
  count as this witness.
- Label stays PARTIAL. OPEN gaps stay as stated above.
Composition OPEN: `cited_contagion_legs_beside_headline` states imported legs beside the headline. They are not used in the headline proof. Joining them at shared objects is OPEN. Status remains PARTIAL.

Backfill (1390–1394 round): `headline_witness` already
present (applies `systemic_crisis_and_contagion` by
name); `headline_NEGATIVE` added — drops `hb1`
(`0 ≤ buffer1`) in the same witness system with
`buffer1 := -10`, where node one is distressed even
at zero initial loss. Qualified `#print axioms`
added. Label remains PARTIAL, not upgraded. Audit
count corrected above. Not compiled in this round;
no compile claim.
