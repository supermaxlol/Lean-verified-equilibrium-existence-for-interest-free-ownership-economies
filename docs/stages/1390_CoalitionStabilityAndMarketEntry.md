# Stage 1390: Coalition stability and market entry

**Status: PARTIAL.** Roadmap 1367–1416, Milestone 15
(1387–1391), Stage 1390: formation, exit, bargaining,
coalitions and stability against group deviations.
Landed base: Nash split best / individually rational /
outside-option responsive (`CoalitionBargaining`,
Stage 1082), core allocations efficient with every
coalition paid at least its worth
(`OwnershipFundCore.IsInCore.le_sum`, `isEfficient`),
entry lowering price, possibly causing exit, hysteresis
band (`ComputeOperatorEntryExit`, Stage 1157) — all
grep-verified in `formal/`, cited whole in
`cited_coalition_legs_beside_headline`, including stability here =
core membership via `isInCore_iff_forall_finset`.
stage integrated in v2.32 only; integrated in v2.32. Neighbouring stages 1387–1389 and 1391
prose-cited only, not imported.

## Model

General layer: finite coalition game, worth `v` on
`Finset ι`, allocation `x`; `Blocks v x S` iff
`∑ i ∈ S, x i < v S`; `StableAlloc` = efficient +
no coalition blocks. Restricted layer:
`CoalitionMarket` — standalone value u, pair worth p,
grand worth V (symmetric three members), entry cost F,
salvage, disagreement payoffs d1, d2, market spending
M, incumbent/entrant capacities. Symmetric payoff V/3,
pair payoff p/2, marginal contribution V−p, entry gain
V−p−F−u, bargained share d1+(V−d1−d2)/2, price
M/capacity before/after entry.

## Results

- `stable_iff_no_blocking`: stability iff efficiency +
  every coalition paid at least its worth; implies
  individual rationality, empty-coalition worth ≤ 0,
  partition bound v(S)+v(Sᶜ) ≤ v(univ).
- `blocking_coalition_can_gain`: a blocking coalition
  can redistribute its worth so every member strictly
  gains (equal share of surplus); converse: a strictly
  gainful redistribution within worth proves blocking.
- `symmetric_stability_characterisation`: Stable3 iff
  u ≤ V/3 and p ≤ 2V/3; singleton blocks iff V < 3u
  (exit), pair blocks iff 2V/3 < p.
- `formation_and_exit`: FormsGrand iff 3u ≤ V and
  p+u ≤ V, surpluses named; stability ⇒ formation;
  exit gain positive iff V < 3u; stay against salvage
  iff 3·salvage ≤ V; pair forms iff 2u ≤ p.
- `bargaining_between_blocs`: shares exhaust V; gains
  over disagreement equal, each (V−d1−d2)/2; both IR
  iff d1+d2 ≤ V; better outside option raises own
  share by half, lowers other's by half; d1+d2 > V ⇒
  no efficient split IR for both (breakdown bound);
  share = `CoalitionBargaining.split` definitionally.
- `entry_and_dilution`: entry gain positive iff
  p+F+u < V; symPayoff − pairPayoff = (2V−3p)/6;
  entry raises incumbent payoff iff p < 2V/3, lowers
  iff pair blocks, unchanged at boundary — pair
  stability and non-diluting entry are one inequality.
- `market_entry_price`: entry capacity strictly lowers
  price; incumbent revenue falls from M to below M;
  price fall = M·entrantCap/(cap·(cap+entrantCap)).
- `coalition_stability_and_market_entry` (headline):
  stability ⇒ formation + no exit + no dilution;
  bargaining exhaustion/equal gains/IR bound; entry
  threshold; dilution sign; price and revenue fall.

## NEGATIVE

- `empty_core_NEGATIVE`: majority market u=0, p=1,
  V=1 has no stable allocation — three pair
  inequalities sum to 2 ≥ 3; symmetric allocation
  pair-blocked, yet grand coalition forms. Stability
  need not exist; formation can cycle.
- `formation_not_stable_NEGATIVE`: blocking market
  u=1, p=9, V=10 forms, singleton content (1 ≤ 10/3),
  pair blocks (9 > 20/3). Formation ⇏ stability;
  individual rationality ⇏ group stability.
- `profitable_entry_dilutes_NEGATIVE`: same market,
  entrant payoff 10/3 exceeds u+F=2 by 4/3 while
  incumbents fall 9/2 → 10/3 (loss 7/6). Privately
  profitable entry need not preserve incumbent payoff.

## Witness (concrete)

u=2, p=9, V=15, F=1, salvage 1, d=(3,5), M=100,
capacities 20/5. Stable and forms; symPayoff 5,
pairPayoff 9/2, marginal contribution 6, entry gain 3;
bargained shares 13/2 and 17/2, equal gains 7/2,
d1+d2=8 ≤ 15; price 5 → 4, fall 1, incumbent revenue
100 → 80. Blocking market: forms, not stable,
symPayoff 10/3, pairPayoff 9/2, marginal 1, entry
gain −1 yet entrant privately gains 4/3 over u+F.
Majority market: forms, not stable, symPayoff 1/3.
37 conjuncts, headline hypotheses discharged.

## Supplied vs derived

| Supplied | Derived |
| --- | --- |
| Worth function v, allocation x | Blocking characterisation, partition bound |
| u, p, V, entry cost, salvage | Stability/formation/exit thresholds |
| Disagreement payoffs d1, d2 | Equal gains, IR and breakdown bounds |
| Spending M, capacities | Price fall, incumbent revenue loss |
| Landed Nash/core/entry legs | Stability = core membership, cited legs |

## Built on / not claimed / honest gaps

Built on `CoalitionBargaining` (1082),
`OwnershipFundCore`, `ComputeOperatorEntryExit`
(1157), cited as proved there. Not claimed / gaps:
stability need not exist (NEGATIVE); stable allocation
not claimed fair, unique or reached by any formation
process; equal-gains split is this restricted class,
not a negotiation prediction; entry thresholds are
accounting boundaries at supplied worths; asymmetric
members/worths with computed core; bargaining among
more than two blocs or asymmetric power; formation
dynamics and cycling over time; entry of whole
coalitions; integer capacity and hysteresis inside
this market; private information about worth (1389);
price-discovery dynamics (1388); decentralised
implementation of the stable allocation (1387);
join to landed GE; no real-economy numbers.

CI risk: stage integrated, integrated in v2.32; integration
build + axiom harvest are first full compiler check
with landed imports. A local Mathlib-only stripped-copy
check (landed imports have no local oleans for these
modules, cited theorem removed for that check only) was
attempted but not completed: shared-host CPU contention
from parallel stage compiles starved it (26s CPU in
12 min wall), so it was stopped with no verdict. No
compile claim for the module as written. Main risks:
`Finset.sum_lt_sum`
witness form and card coercion in
`blocking_coalition_can_gain`; `field_simp` price
identities; `norm_num` on negated `Stable3` in
witness/NEGATIVE statements; cited restatements
matching sources exactly (`IsInCore.isEfficient`
defeq to the sum equality, `hysteresis_band` implicit
arguments, `isInCore_iff_forall_finset` name);
import weight of `OwnershipFundCore` and
`ComputeOperatorEntryExit`.
Audit: 795 lines, 30 declarations, 30 qualified
`#print axioms`, fields one per line, clean token
audit (no sorry/admit, no lambda, no tool mentions).

Fix note. `headline_witness` applies `coalition_stability_and_market_entry` at the witness market. `headline_NEGATIVE` drops positive entrant capacity. Status stays PARTIAL. OPEN: coalition formation dynamics.
Composition OPEN: `cited_coalition_legs_beside_headline` states imported legs beside the headline. They are not used in the headline proof. Joining them at shared objects is OPEN. Status remains PARTIAL.

Backfill check (1390–1394 round): `headline_witness`
(applies `coalition_stability_and_market_entry` by name)
and `headline_NEGATIVE` (drops positive entrant capacity)
already present; no formal change this round. Label
remains PARTIAL, not upgraded. Audit count corrected
above. Not compiled in this round; no compile claim.
