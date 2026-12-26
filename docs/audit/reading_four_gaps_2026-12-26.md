# Reading: four gaps, known / missing / closest ours, 2026-12-25

Date: 2026-12-25 (Dhaka). Scope: literature reading only; no Lean edits.
Marking rule used throughout: **PAPER** = full text opened and quoted from
inside the paper; **ABSTRACT** = only the abstract (or abstract page) seen,
never upgraded; **NOT OPENED** = named in a search or in an opened paper's
references, full text not opened, no result claimed from it. "Missing"
means: not found in the sources opened for this report or in the searches
listed at the end — it is not a proof that nobody has done it. Exact words
are quoted with page/section; paraphrase is not put in quotes.

Ours, for comparison, is the Lean programme as recorded in the summary
table of 2026-12-25 and the draft headers named under each topic. Branch
heads there are as recorded at about 23:40 Dhaka on 2026-12-25; CI verdicts
were not re-checked for this report.

---

## a. Separate rights — income, control, sale, residual — in general equilibrium, held by different holders

### Known (opened)

- **Grossman & Hart (1986), PAPER**, *JPE* 94(4):691–719. Residual control
  is the definition of ownership, p.692 (§I.A): "Ownership is the purchase
  of these residual rights of control." And p.695 (§I.B): "the owner of an
  asset has the residual rights of control of that asset, that is, the
  right to control all aspects of the asset that have not been explicitly
  given away by contract." Sale is already separable in their discussion,
  p.694: "a firm that owns a machine may not be able to sell it without
  the permission of the lenders for which the machine serves as
  collateral". Two firms, two periods (§I.C: "assumed to last 2 periods");
  no households, no production equilibrium, no prices for separate rights.
- **Aghion & Bolton (1992), PAPER** (abstract page and §I opened),
  *ReStud* 59(3):473–494, p.473: "how should control rights be allocated
  to achieve efficiency? One of the main results of our analysis concerns
  the optimality properties of the (contingent) control allocation induced
  by standard debt financing." One entrepreneur, one investor, one
  project; control moves between the two by state. Not GE.
- **Kaplan & Strömberg (2003), PAPER** (opened version paginated 1–35;
  published *ReStud* 70(2):281–315), p.1 abstract and §1, pp.1–2: "The
  distinguishing characteristic of VC financings is that they allow VCs to
  separately allocate cash flow rights, board rights, voting rights,
  liquidation rights and other control rights." And p.2: "cash flow rights
  and control rights can be separated and made contingent on observable
  and verifiable measures of performance." Empirical contracts (213
  investments, 119 companies, §2), not an equilibrium existence theorem.
- **Lowery & Sockin (2026), PAPER** (working paper, June 2026), §1 and
  §2 (model, before §2.1): a dynamic GE model where households trade
  equity and vote on production; §1: "By contrast, we consider a dynamic
  general equilibrium setting with multiple strategic investors who have
  preferences over production externalities and trade in addition to
  voting on firm decisions." Income and vote come apart through share
  lending, §2: "A household who lends her shares forfeits her vote but
  does receive the dividend and capital gain when the stock is returned."
  But the underlying share still bundles dividend, sale and residual
  claim; separation is only vote-vs-dividend, via lending, for a
  clean/dirty technology choice. Three periods in the model, infinite
  horizon as a limit (§2: "Although our model is three periods, all
  proofs are done in the general case of T periods, and we examine the
  infinite horizon limit as T → ∞").

### Missing (in opened sources / searches)

No opened source has all four coordinates — income right, control/voting
right, sale/transfer right, residual claim — as separately held,
separately priced objects in one production general equilibrium with
households accumulating over time, i.e. different holders for each right
with market clearing in each right. Firm-level separation is old and
well documented (Grossman–Hart, Aghion–Bolton, Kaplan–Strömberg);
dynamic GE with traded votes exists (Lowery–Sockin) but with the share
bundle intact underneath. The four-way unbundled GE, and in particular
any version where the levy/tax and hours also move with who holds which
right, was not found.

### Closest ours

`SeparateRightsCoordinates` (`cc575ef7`, recorded green): eight
coordinates (title, use, control, income, transfer, exclusion, residual,
liability), each moves alone, income does not determine control
(NEGATIVE), bundle total blind to title/exclusion; header status
**PARTIAL** — "Coordinates are supplied quantities. Legal enforceability,
registration, contestation and any join to the vote core remain OPEN."
On main already in pieces per that header: `OwnershipRightsBundle`
(Stage 1538, PARTIAL), `ControlRights`, `ControlRightsVsTitle1974`,
`CapabilityVsFormalRights2019`. Honest comparison: the literature is
ahead of us on economic content (contracts, incentives, traded votes in
GE); we are ahead only in stating coordinate independence for all eight
rights in one checked place. Neither side has the four-right GE.

NOT OPENED for (a): Hart & Moore (1990); Dewatripont & Tirole (1994);
Grossman & Hart (1988) / Harris & Raviv (1988) one-share-one-vote;
Ferreira et al., "Unbundling Ownership and Control" (search result only).

---

## b. Voting rules chosen at each date — overturn, time consistency, repeated tax voting

### Known (opened)

- **Acemoglu, Egorov & Sonin (2012), PAPER**, *AER* 102(4):1446–1476.
  Abstract, p.1446: "In dynamic collective decision making, current
  decisions determine the future distribution of political power and
  influence future decisions." Existence is under acyclicity, p.1447:
  "Under natural acyclicity assumptions that rule out Condorcet-type
  cycles, we prove the existence and characterize the structure of
  (dynamically) stable states." Sharp characterisation needs patience
  plus small transaction costs, p.1447: "(i) agents have a discount
  factor sufficiently close to 1, and (ii) there are (small) transaction
  costs from changing states". The overturn mechanism is Example 1,
  pp.1448–1449: constitutional monarchy c is not stable "since starting
  from c, there will be a transition to d", so the elite may refuse a
  reform both sides prefer. Finite infinitely-lived individuals, states
  carry payoffs and decision rules; no production, no tax rate, no
  capital accumulation inside the state.
- **Lagunoff (2009), ABSTRACT only** (published abstract, *GEB*
  67(2):569–583; full text not opened in this report): "The political
  aggregation rules used at date t +1 are instrumental choices under
  rules at date t." and "The stability of a political rule is shown to
  depend on whether its choices are dynamically consistent." This is the
  closest statement of rule-at-each-date as such; only the abstract was
  read, so no theorem statement is claimed from it.
- **Barberà & Jackson (2004), ABSTRACT only** (*QJE* 119(3):1011–1048;
  abstract page): constitutions as "a voting rule for ordinary business
  and possibly a different voting rule for making changes to the
  constitution", "We prove that self-stable constitutions always exist".
  Static society, uncertain future issues; no dates, no economy.
- **Bassetto & Benhabib (2006), PAPER** (Chicago Fed WP 2006-02 full
  text; published *Review of Economic Dynamics* 9:211–223), abstract and
  §1, p.1: "a sequence of redistributive tax rates is voted upon" and
  "we prove that a median voter theorem holds if households have
  identical, Gorman aggregable preferences; furthermore, the tax policy
  preferred by the median voter has the 'bang-bang' property." §2 model:
  production, continuum of agents heterogeneous in initial wealth,
  capital depreciates fully. Crucially the whole tax sequence is voted
  once; there is no later date at which voters overturn it, and the
  voting rule itself is fixed majority.

### Missing (in opened sources / searches)

The three pieces exist separately — rule chosen again each date
(Lagunoff, abstract), dynamic stability/overturn of constitutions
(Acemoglu–Egorov–Sonin, under acyclicity), repeated/sequence tax voting
in a production economy (Bassetto–Benhabib, sequence voted once) — but
no opened source joins them: a production equilibrium (capital, hours,
ownership shares moving) in which at each date the voters choose both
the levy/tax and the rule under which the next date votes, with the
worths of rules coming from the economy itself rather than supplied
payoffs, and with cycles/overturn possible rather than assumed away by
acyclicity. Time consistency there is either imposed by concept
(Markov/time-consistent equilibrium in the tax-voting line) or bought
with acyclicity + patience + transaction costs (AES).

### Closest ours

`CompleteLoopRulesAgain` (`bf69745d`, recorded green):
`every_date_some_stands` — at every date some set of terms is beaten by
no other under its own rule, quota at least `1 - 1/m`, **provided worths
at a date do not depend on choices at other dates**; and
`date_by_date_dependence_NEGATIVE` — drop that proviso and every pair of
choices is beaten at one node under every quota below one. Also
`CompleteLoopRuleEachDate` (b409f6c6): date-by-date cycles with no last
date, quota edge. Honest comparison: AES/Lagunoff have the dynamic
game with forward-looking voters choosing future rules, which we do
not; we have the exact quota condition and an explicit cycle NEGATIVE
where AES assumes cycles away, but our worths are given numbers — the
header itself says whether the core brings such worths is OPEN. The
join to levy/hours/ownership inside the vote equilibrium is missing on
both sides.

NOT OPENED for (b): Lagunoff (2009) full text and companion Markov
equilibrium paper; Messner & Polborn (2004); Krusell, Quadrini &
Ríos-Rull (1997); Krusell & Ríos-Rull politico-economic equilibrium;
Roessler, Shelegia & Strulovici, "Collective Commitment" (search result
only); Carroll, repeated progressivity voting (search result only).

---

## c. Capital in the wrong sectors — irreversible, several sectors, existence

### Known (opened)

- **McKenzie (1976), PAPER**, *Econometrica* 44(5):841–865. Multisector
  optimal growth / turnpike, abstract p.841: "Support prices are derived
  for weakly maximal paths in an optimal growth model which is time
  dependent but without uncertainty." Existence from arbitrary starting
  stocks, §1, p.845: "The critical property of optimal balanced paths
  in these models is that they can be supported by prices. This fact may
  be used to prove that infinite optimal paths exist from any initial
  stocks." Planner's problem; capital goods are producible/convertible
  through the technology set, no irreversibility constraint of the
  installed-stock kind, no households or ownership.
- **Aguiar-Conraria & Shell (2006), PAPER** (Cornell CAE WP #06-02),
  abstract: "We analyze a simple overlapping-generations economy with
  two capital goods and irreversible investment. For each vector of
  initial capital/labor ratios, there is one and only one trajectory on
  which expectations are realized at every date." Irreversibility,
  §1: "the capitals, once installed, cannot be directly consumed or
  changed into the other type of capital. Therefore, investments are
  irreversible". Wrong-sector start is explicit, §1: initial capitals
  assigned "so that one is much scarcer (based on relative marginal
  products) than the other", investment first specialised to the
  scarcer good, marginal products eventually equalised; on bubble paths
  investment goes to the "'wrong' (lower marginal product) capital
  good". But exactly **two** capital goods, one production sector
  (§2: "1-sector, 3-output, 3-input"), OLG with a positive return
  equalised across capitals, log utility, Cobb–Douglas.
- **Faig (2000), PAPER** ("Understanding Investment Irreversibility in
  General Equilibrium", June 2000 version), §1: "a simple model of
  investment irreversibility with multiple types of capital" and "The
  model allows for many types of capital"; §2: "capital is
  differentiated into N multiple types", irreversibility constraints
  per type (eq. 2, degree of irreversibility per capital), stochastic
  shocks. Existence is assumed, not proved, §2: "A solution to this
  optimal growth problem exists under some restrictions on G (see
  Epstein and Zin [1989]) which are assumed to be satisfied throughout
  the paper." Representative consumer — a planner in GE dress; all
  factors are capital, one output good, no sectors producing different
  goods, no heterogeneous owners.

### Missing (in opened sources / searches)

Each opened source drops one leg: several sectors/types with existence
from wrong initial proportions is McKenzie (planner, reversible
technology set) or Faig (N types, representative agent, existence
assumed); irreversibility with a true decentralised equilibrium from
any initial vector is Aguiar-Conraria–Shell but only two capital goods
in one sector. Not found: existence of a decentralised equilibrium with
**several** (more than two) sector-specific irreversible stocks,
heterogeneous households holding claims on them, starting out of
proportion, with prices/claims/votes defined along the transition —
and nothing interest-free. Putty-clay / costly-reallocation models
found in search are calibrated DSGE, not existence theorems (not
opened; see below).

### Closest ours

`CoreWrongSectors` (`0d10e31f`, recorded green): for finitely
many sectors, deviation from best proportions is multiplied by `1 - δ`
each date whatever the investment path (`deviation`), tends to zero for
`0 < δ ≤ 1` (`deviation_tendsto`), stocks add up; NEGATIVEs: no wear
and no new capital never mends, new capital placed by current shares
never mends. Header limit, verbatim in substance: this is the path of
the stocks, **not yet the complete loop from a wrong start** — prices,
claims and votes while stocks are out of proportion are not built;
`CoreSectors.sector_loop` on main starts already in best proportions.
Honest comparison: Aguiar-Conraria–Shell are ahead on decentralised
equilibrium + irreversibility + wrong start (two goods); we are ahead
on arbitrary finite sector count with an exact mending rate and
NEGATIVEs, but behind on the equilibrium join, which is exactly the
missing piece on our side too.

NOT OPENED for (c): Shell & Stiglitz (1967); Ramey & Shapiro costly
capital reallocation; Gilchrist & Williams putty-clay DSGE; Eberly &
Wang two-sector reallocation; Takahashi multisector turnpike
(search results only).

---

## d. Small borrowing limits — production, real shocks, infinite horizon, just above zero

Reading of the question: borrowing limit `a ≥ -b` with `b > 0` small
(just above the no-borrowing floor `a ≥ 0`), production economy, real
(aggregate and/or idiosyncratic) shocks, infinite horizon, existence.

### Known (opened)

- **Miao (2006; March 2003 version opened), PAPER**, "Competitive
  Equilibria of Economies with a Continuum of Consumers and Aggregate
  Shocks". Abstract: "This paper studies competitive equilibria of a
  production economy with aggregate productivity shocks. There is a
  continuum of consumers who face borrowing constraints and individual
  labor endowment shocks. … The existence of competitive equilibrium is
  proven". But the constraint in the model is exactly zero, §2.1:
  "For simplicity, assume that all consumers cannot borrow so that:
  a^i_{t+1} ≥ 0". Theorem 1, §3.3: "Given Assumptions 1-6, there exists a
  sequential competitive equilibrium." Infinite horizon, aggregate +
  idiosyncratic shocks, production — at `b = 0`, not `b > 0` small.
  (Local borrowing-limits notes already flag that Miao's proof route was
  later criticised; see Prohl below.)
- **Prohl (2018), PAPER** (working paper, 20 Sept 2018), §1: "many
  theoretical questions surrounding existence and uniqueness of a
  solution to models with both aggregate and idiosyncratic risk remain
  open" and, on Miao/Cao, "these two approaches are subject to a flaw in
  the theoretical argument, namely that weak convergence of measures
  does not imply convergence of moments." Her Aiyagari–Bewley
  application again sets the floor at zero, §5, p.22: "capital holdings
  are subject to a hard borrowing constraint k_t ≥ x̄ = 0", with
  Theorem 16, p.24: "there exists a unique continuous square-integrable
  function h … which maximizes the individual optimization problem",
  under Assumption 15 (`β(1-δ)^{1-γ} < 1`). Generic model (§2) allows
  `x̄ ≤ 0`, but the production application proved is `x̄ = 0`.
- **Cao (2020), ABSTRACT only** (*JET* 186, abstract page): "It
  establishes the existence of sequential competitive equilibrium,
  generalized recursive equilibrium, recursive equilibrium with an
  extended-state space" for Krusell–Smith with aggregate and
  idiosyncratic shocks, and "the existence of recursive equilibrium
  with the natural minimal state space in Krusell and Smith's economy
  remains elusive". The abstract does not state a small negative
  borrowing floor; no claim about `b > 0` is made from it here.
- Already read whole in earlier reading: **Ndiaye (arXiv:2612.10055), PAPER** —
  continuous-time Huggett, existence can fail at zero bond supply,
  restored with positive bond supply / invariant rate band; endowment
  economy, no production, and the restoring supply is not "arbitrarily
  small" (required liquidity far exceeds calibrated levels, per that
  paper's abstract). **Borissov & Dubey (2015), ABSTRACT** in earlier
  reading: limited borrowing Ramsey existence, deterministic, no
  shocks, most patient household ends owning everything.

### Missing (in opened sources / searches)

Existence at the floor itself (`b = 0`) with production + aggregate +
idiosyncratic shocks + infinite horizon is known (Miao; Prohl with
uniqueness, under her parameter assumption; Cao for
sequential/generalised-recursive, abstract). What was **not found** in
any opened source is the step just above zero: `a ≥ -b` for small
`b > 0` in that same production/shocks/infinite setting, with the
limit binding for a positive mass — i.e. whether the `b = 0` existence
survives a small amount of genuine borrowing, uniformly as `b ↓ 0`.
The small-`b` results that do exist in adjacent settings change the
economy: deterministic Ramsey limited borrowing (no shocks), or Huggett
endowment transitions where small liquidity is exactly where existence
breaks (Ndiaye). So "just above zero" is, on this reading, a real gap
between the `b = 0` production theorems and the `b > 0` endowment/
deterministic ones — stated as not-found, not as proved-open in the
literature.

### Closest ours

`CompleteLoopBorrowLimit` / `CompleteLoopLoansUsed` (9ed79580; honest
table: loan limit `b` inside the core, core recovered at `b = 0`, claims
add up; equilibrium where somebody actually borrows and pays what
claims bring; VoteEq/no-last-date yes; head verdict unknown, prior head
green). Also `CoreBorrowBeyond` (0df3d6a0): borrowing limit
`D0 ≤ (M−m)/r` against future wages. Honest comparison: ours already
has `b > 0` borrowing inside a no-last-date vote equilibrium, which
Miao/Prohl/Cao do not state; but ours is deterministic — no aggregate
or idiosyncratic real shocks, no continuum distribution state — which
is exactly what their theorems carry. The joined statement (small
`b > 0`, production, real shocks, infinite, borrowing actually used)
is missing on both sides.

NOT OPENED for (d): Cheridito & Sagredo (2016a,b); Brumm et al. (2017);
Krusell & Smith (1998) original; Açıkgöz (2018) stationary production
existence; Cao (2020) full text.

---

## Searches run (verbatim, web, 2026-12-25)

1. "general equilibrium separation cash flow rights control rights different holders residual claim transfer rights model existence"
2. "unbundling ownership rights income control alienation general equilibrium theorem"
3. "\"cash-flow rights\" \"voting rights\" \"general equilibrium\" model households production"
4. "Grossman Hart 1986 costs benefits ownership residual rights control exact definition page"
5. "Kaplan Stromberg 2003 financial contracting theory meets practice cash flow board voting liquidation rights separately abstract"
6. "dual class shares separation voting cash flow rights general equilibrium welfare model theorem"
7. "voting rules chosen each period time consistency overturn repeated voting tax policy dynamic equilibrium theorem"
8. "Lagunoff 2009 dynamic stability reform political institutions voting rules each period full paper pdf theorem"
9. "\"voting rule\" \"each period\" constitution overturn future voters time consistency model"
10. "repeated voting tax rate every period time consistent equilibrium production Bassetto Benhabib median voter theorem"
11. "Acemoglu Egorov Sonin dynamics stability constitutions coalitions clubs theorem overturn constitution"
12. "Barbera Jackson 2004 choosing how to choose abstract constitution self-stable voting rule amendment"
13. "irreversible capital sectoral reallocation wrong sectors multisector general equilibrium existence irreversible investment"
14. "multisector growth model sector-specific capital irreversible investment equilibrium existence turnpike theorem"
15. "\"irreversible investment\" \"general equilibrium\" multisector capital existence"
16. "putty clay capital sector specific multisector general equilibrium dynamic model existence"
17. "McKenzie multisector growth equilibrium existence capital stocks proportions turnpike theorem paper"
18. "small borrowing limit production economy real shocks infinite horizon equilibrium existence arbitrarily small debt limit"
19. "\"sufficiently small\" borrowing limit equilibrium existence production shocks infinite horizon"
20. "\"arbitrarily small\" debt limit heterogeneous agent production equilibrium existence aggregate shocks"
21. "Bewley Aiyagari aggregate shocks borrowing constraint production equilibrium existence theorem Miao Cao sequential"
22. "Huggett economy small bond supply existence equilibrium transition borrowing limit positive supply threshold"
23. "Cao 2020 recursive equilibrium Krusell Smith economy abstract borrowing constraint production existence"
24. "Aghion Bolton 1992 incomplete contracts approach financial contracting abstract control rights"

Opened in full (PAPER): Grossman–Hart 1986; Kaplan–Strömberg 2003;
Lowery–Sockin 2026; Acemoglu–Egorov–Sonin 2012; Bassetto–Benhabib 2006
WP; McKenzie 1976; Aguiar-Conraria–Shell 2006; Faig 2000; Miao 2003
version; Prohl 2018. Aghion–Bolton 1992: abstract page + §I only.
ABSTRACT only: Lagunoff 2009; Barberà–Jackson 2004; Cao 2020.
Everything else named above: NOT OPENED.
