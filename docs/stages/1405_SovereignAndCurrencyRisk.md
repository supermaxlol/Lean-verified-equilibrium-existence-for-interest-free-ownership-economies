# Stage 1405: Sovereign and currency risk

**Status: PARTIAL.** Roadmap 1367–1416, Milestone 18
(1402–1406), Stage 1405: transfer restrictions, sovereign
default, foreign-exchange mismatch, jurisdictional risks.
Landed base: par claims above assets leave a holder short,
units at stated value recover amount raised, waterfall pays
smaller of pool and claims (`FinancingClaims.par_trilemma`,
`units_value`, `waterfall_sum`); reserve cover exactly at
capacity reaching largest claim (`ReserveChoice.covers_iff`,
829); least foreign share, home-retained surplus, net
foreign-exchange condition (`ImportedCapital.share_star`,
`home_retained`, `nfx_pos_iff`, 814) — grep-verified in
`formal/`. stage integrated in v2.32 only; integrated in v2.32, no repo
edits or commits. Neighbours 1402–1404, 1406 prose-cited
only, not imported.

## Model

One sovereign balance sheet, one period. Claims, assets,
transfers, liabilities, reserves, flows in foreign currency;
home income/revenue in home currency; nominal rate home per
foreign, stressed rate a second stated rate. Recovery,
blocked, haircut, rollover, guarantee-call shares are stated
fractions of stated amounts; no interest-bearing claim —
claims due, amounts paid, shares, limits, reserves,
conversion at stated rates.

## Results

- `sovereign_claim_and_recovery`: paid = recovery share ·
  claim; paid + shortfall = claim; shortfall positive iff
  recovery share < 1 at positive claim; zero/full recovery
  boundary cases; higher share pays at least as much.
- `assets_and_par_shortfall`: assets below claim ⇒ positive
  asset gap; payment within assets leaves shortfall ≥ gap;
  assets ≥ claim ⇒ no positive gap; extra assets reduce gap
  exactly.
- `transfer_restriction`: allowed = min(limit, request),
  within both; equals request/limit in the two cases;
  blocked amount ≥ 0; higher limit allows at least as much.
- `blocked_share_and_net_transfer`: blocked + net = request;
  net positive iff blocked share < 1 at positive request;
  higher blocked share lowers net exactly; unit share nets 0.
- `currency_mismatch_position`: net position = foreign
  assets − liabilities; negative iff liabilities exceed
  assets, zero iff equal; extra assets raise it exactly.
- `depreciation_and_mismatch_burden`: home burden = rate ·
  (liabilities − assets); stressed change = rate change ·
  net liability exactly; higher stressed rate raises a
  positive burden; equal assets/liabilities ⇒ zero burden.
- `debt_service_and_home_income`: home service = rate ·
  foreign service; income share within bound iff amount
  within bound · income at positive income; stressed change
  exact.
- `reserve_cover_and_external_balance`: cover = reserve /
  imports, ≥ multiple iff reserve ≥ multiple · imports;
  external balance = exports − imports − debt service; next
  reserve ≥ 0 iff deficit within reserve.
- `jurisdictional_haircut_and_collateral`: haircut amount +
  enforceable claim = claim; enforceable positive iff
  haircut < 1; collateral covering it ⇒ no positive
  shortfall; higher haircut lowers it exactly.
- `rollover_and_maturity_wall`: rolled + cash need =
  maturing claim; need positive iff rollover share < 1;
  need within reserve + exports at stated comparison;
  higher rollover lowers need exactly.
- `contingent_exposure_and_guarantees`: total exposure =
  claim + contingent, exceeds claim iff contingent positive;
  asset cover comparison exact; called + uncalled =
  contingent.
- `sovereign_and_currency_risk` (headline): paid + shortfall
  = claim, allowed within limit, positive net transfer,
  negative net position, stressed burden rise, reserve
  solvency, positive enforceable claim, positive asset gap.

## NEGATIVE

- `default_shortfall_NEGATIVE`: claim 200, assets 150, gap
  50; recovery 3/5 pays 120, shortfall 80. Claim due ≠
  amount paid when assets fall short.
- `transfer_blocked_NEGATIVE`: request 80, limit 50, allowed
  50, blocked 30; blocked share 3/8 nets 50. Requesting ≠
  permission to complete.
- `depreciation_mismatch_NEGATIVE`: liabilities 300, assets
  180, net liability 120; burden 480 at rate 4, 600 at
  stressed 5, increase 120. Depreciation reprices a
  mismatch; it does not create the foreign currency.
- `reserve_and_rollover_NEGATIVE`: maturing 100, rollover
  2/5, cash need 60 vs reserve 40, gap 20; exports 30,
  imports 50, service 30 ⇒ balance −50, next reserve −10.
  Rollover hoped for ≠ reserve held.

## Witness (concrete)

Claim 200, assets 150, gap 50, recovery 3/5, paid 120,
shortfall 80. Request 80, limit 50, allowed 50, blocked 30,
blocked share 3/8, net 50. Liabilities 300, foreign assets
180, net position −120, rate 4, burden 480, stressed rate 5,
stressed burden 600. Debt service 60 foreign / 240 home,
home income 900, share 4/15. Reserve 90, imports 60, cover
3/2, exports 110, external balance −10, next reserve 80.
Haircut 1/4, enforceable 150, collateral 90, shortfall 60.
Maturing 100, rollover 3/5, rolled 60, cash need 40.
Contingent 40, total exposure 240, called share 1/2,
called 20. 21 conjuncts.

## Supplied vs derived

| Supplied | Derived |
| --- | --- |
| Claim, assets, recovery share | Paid, shortfall, asset gap |
| Request, limit, blocked share | Allowed, blocked, net transfer |
| Rates, liabilities, foreign assets | Net position, burdens, change |
| Home income, debt service | Home service, income share |
| Reserve, imports, exports | Cover, external balance, next reserve |
| Haircut, collateral | Enforceable claim, collateral shortfall |
| Maturing claim, rollover share | Rolled amount, cash need |
| Contingent, call share, revenue | Total exposure, called/uncalled |

## Built on / not claimed / honest gaps

Built on `FinancingClaims`, `ReserveChoice` (829),
`ImportedCapital` (814), cited as proved there. Not claimed
/ gaps: supplied numbers, not measured exposures or
predicted defaults; recovery share ≠ restructuring outcome;
allowed transfer ≠ legal permission in any jurisdiction;
stressed rate is a stated comparison, not a forecast;
reserve cover ≠ adequacy claim; default/recovery/rollover
as negotiation, litigation or market outcomes; restrictions
as policy with circumvention and queues; rate formation and
stressed-rate distribution (1403); many creditors,
seniorities, jurisdictions, enforcement; sovereign-bank
contagion; claim-stock dynamics; ownership behind the claim
(1404); open-economy equilibrium (1406); join to landed GE;
no real numbers.

CI risk: stage integrated, integrated in v2.32; no local Lean
toolchain claim — first full check is integration build +
axiom harvest. Main risks: `min_le_left`/`min_le_right`/
`min_eq_left`/`min_eq_right`/`min_le_min` forms in transfer
restriction; `nlinarith` on burden rise and share bounds;
`div_le_iff₀`/`le_div_iff₀` forms in income share and
reserve cover; tuple indices in headline; named-argument
citations (`FinancingClaims.par_trilemma` implicit ι,
`waterfall_sum` explicit Pool/cs, `ReserveChoice.covers_iff`
implicits, `ImportedCapital` implicits); import weight of
`FinancingClaims` and `ReserveChoice`; `noncomputable
section` placement.
Audit: 951 lines, 31 declarations, 31 qualified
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
Composition OPEN: `cited_risk_legs_beside_headline` states imported legs beside the headline. They are not used in the headline proof. Joining them at shared objects is OPEN. Status remains PARTIAL.

## Backfill check (witness/NEGATIVE pair)

- Pair already present, no formal edit this round: `witness_concrete`
  plus `headline_witness`, which applies `sovereign_and_currency_risk`
  by name at `witnessSystem` — precisely, its blocked-share leg
  (`.2.2.1`): `0 < transferRequestedForeign` and `blockedShare < 1`
  are the stated conjuncts, and the last leg is that leg's positive
  net-transfer conclusion. The headline has no single top-level
  hypothesis list; its other conditional legs (liabilities above
  assets, stressed-rate burden, deficit within reserve, haircut,
  assets below claim) are not separately discharged inside
  `headline_witness`, so "every headline hypothesis" above is read
  as the blocked-share leg only. Four NEGATIVEs present:
  `default_shortfall_NEGATIVE`, `transfer_blocked_NEGATIVE`,
  `depreciation_mismatch_NEGATIVE`, `reserve_and_rollover_NEGATIVE`.
- Label stays PARTIAL, not upgraded. Supplied claim/asset/share/rate
  numbers are concrete arithmetic, not measured sovereign or
  currency evidence.
- Audit count corrected above to the current formal file
  (951 lines, 31 declarations, 31 qualified `#print axioms`).
- Not compiled in this round: no local compile was run; compile/CI
  verdict remains with the integration build and axiom harvest.
