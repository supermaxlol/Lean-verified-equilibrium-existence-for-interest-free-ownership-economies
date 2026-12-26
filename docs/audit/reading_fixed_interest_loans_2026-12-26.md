# Queue6 job5 — fixed-interest loans: existence reading (local only, no push)

Date opened: 2026-12-26. Sources opened by me with browser search/open in this round.
Marking rule used exactly: **PAPER** = full text opened; **ABSTRACT** = only abstract/landing
page opened; **NOT OPENED** = full text not opened, and every field that would need the
full text is left empty below. No field is filled from memory.

## The target ("ours", as scoped by the task)

Existence, all together: (i) BOTH productive capital AND a separate riskless loan/bond,
(ii) few (finitely many) people, (iii) common (aggregate) shocks, (iv) infinite horizon,
(v) fixed-interest loans. Note (v) is read strictly: a loan rate fixed in advance is not
the same object as a riskless bond whose price/rate clears the market. Every source below
that has a bond has its price endogenous; none opened fixes the loan rate exogenously
while also clearing capital and loan markets with few people under common shocks.

## Verdict first

NOT FOUND in the searches listed at the end: no opened source proves existence for
(i)–(v) together. Each named source drops at least one leg — exchange economy with no
production capital (Magill–Quinzii, Duffie et al., Kubler–Schmedders), no common shocks
and no separate loan asset (Borissov–Dubey), or a continuum of people with one
capital/savings asset and a borrowing bound rather than a separate fixed-interest loan
(Cheridito–Sagredo). The closest proved loan limits are itemised per source; none is a
fixed-interest loan limit.

---

## a. Existence with BOTH capital + riskless loan, few people, common shocks, infinite

### A1. Magill & Quinzii (1994), "Infinite Horizon Incomplete Markets", Econometrica 62(4), 853–880
- Mark: **ABSTRACT** (Econometric Society / RePEc abstract pages opened; full text NOT OPENED)
- Exact words (abstract page): "An equilibrium with transversality condition is shown to exist"
  and, for the debt-constraint version, a bound "M" such that the constraint is "never binding".
- Section/page: abstract, journal pp. 853–880. Theorem numbers/pages inside: NOT OPENED —
- Proved loan limit, closest to ours: an explicit uniform debt ceiling M that never binds
  in equilibrium (abstract wording above); it is a Ponzi-prevention ceiling, not a
  fixed-interest loan limit, and the rate is not fixed.
- Capital + loan together? Not in the abstract: no production capital is mentioned.
  Secondary PAPER opened (Braido 2013, Theoretical Economics 8, pp. 41–42, §1) describes
  it as: exact words "infinite-horizon exchange economies", agents trade
  "one-period numeraire securities in zero net supply". That is Braido's description,
  marked as such, not Magill–Quinzii's own text.
- Few people / common shocks / infinite: infinite horizon yes (title/abstract);
  few-people and common-shock fields from the paper itself: NOT OPENED —
- Gap to ours: exchange economy (per Braido §1, p. 41), zero-net-supply numeraire
  securities, no productive capital leg, no fixed loan rate.

### A2. Duffie, Geanakoplos, Mas-Colell & McLennan (1994), "Stationary Markov Equilibria", Econometrica 62(4), 745–781
- Mark: **ABSTRACT** (Econometric Society abstract and Stanford working-paper abstract
  page opened; full text NOT OPENED)
- Exact words (abstract): applications are "(i) stochastic overlapping generations
  equilibria, (ii) an extension of the Lucas (1978) asset market equilibrium model to
  the case of heterogeneous agents, and (iii) equilibria for discounted stochastic games".
- Section/page: abstract, journal pp. 745–781. Model assumptions/theorem pages: NOT OPENED —
- Proved loan limit, closest to ours: none stated in the abstract. Secondary PAPER
  opened (Braido 2013, §1, pp. 41–42): exact words "Short sales are not allowed and
  agents cannot accumulate debt", assets are "numeraire assets of infinite maturity in
  positive net supply", in "recursive exchange economies". Braido's words, not theirs.
- Gap to ours: exchange/Lucas asset economy, no production capital accumulated by few
  people alongside a separate riskless loan, borrowing ruled out rather than priced at
  a fixed interest rate (per Braido §1). Common shocks: the Markov state is general in
  the abstract; whether the Lucas application has only common shocks: NOT OPENED —

### A3. Kubler & Schmedders (2003), "Stationary Equilibria in Asset-Pricing Models with Incomplete Markets and Collateral", Econometrica 71(6), 1767–1793
- Mark: **ABSTRACT** (Wiley / Econometric Society / Kellogg abstract pages opened;
  full text NOT OPENED)
- Exact words (abstract): "We consider an infinite-horizon exchange economy with
  incomplete markets and collateral constraints" and "competitive equilibria always exist",
  with stationary equilibria when "all exogenous variables follow a Markov chain".
- Section/page: abstract, journal pp. 1767–1793 (one CV listing says 1767–1795; the
  journal/Kellogg listing opened says 1767–1793 — discrepancy noted, not resolved).
  Assumptions/theorem pages: NOT OPENED —
- Proved loan limit, closest to ours: collateral-backed borrowing only — exact words
  (abstract): securities trade only if promises are "backed by collateral", households
  "can default on their liabilities at any time", and "the only collateral available
  consists of productive assets". So the loan limit is the collateral value, with
  default allowed; it is not a fixed-interest, must-repay loan.
- Gap to ours: exchange economy, single perishable good (abstract); "productive assets"
  are Lucas-tree-like collateral, not capital accumulated in production alongside a
  separate riskless loan. Few people: abstract says mapping from "the exogenous shock
  and the current distribution of financial wealth"; number of households: NOT OPENED —

### A4. Closest opened PAPER with capital + common shocks + few people (found in search, not named in task)
Mertens & Judd (2012), "Equilibrium Existence and Approximation for Incomplete Market
Models with Substantial Heterogeneity" (working paper, 19 Nov 2012).
- Mark: **PAPER** (full PDF opened, §1 read)
- Exact words (§1): "a dynamic stochastic general equilibrium model with aggregate risk
  in production and an endogenous capital stock"; "Households only trade claims to
  capital"; agents "finitely but arbitrarily many".
- Proved loan limit: none — there is no separate riskless loan. Borrowing is made
  costly by "a cost of deviating from a target level of capital", which "serves as an
  endogenous borrowing constraint" (§1). That cost is a model friction kept in the
  economy, not sent to zero (see b).
- Gap to ours: capital claims only, no BOTH-assets structure, no fixed-interest loan;
  existence is local (small risk, implicit function theorem) plus a continuation
  argument for large risk (§1), for that one-asset economy.

---

## b. Small holding cost → 0 proofs

Question as scoped: does any opened source prove existence for our economy by adding a
small holding cost ε > 0 and taking ε → 0? **NOT FOUND** in the searches below.
What was found, each marked:

### B1. Reiter (2015), "Solving OLG Models with Many Cohorts, Asset Choice and Large Shocks", IHS WP 320
- Mark: **PAPER** (full PDF opened, §§2–3.3 read)
- Exact words (§3.2): "introducing asset holding costs into the model, parameterized
  by a parameter κ, which will be gradually reduced towards zero"; final step
  "κ ≤ 10−7" (§3.3), wedge "several orders of magnitude smaller than the risk premium".
- What it is: a computational continuation device in an OLG model (many cohorts, finite
  lives, aggregate technology shocks, §2.1: "subject to aggregate technology shocks,
  but no idiosyncratic or cohort specific shocks"). Portfolio choice is undetermined
  without shocks; κ pins it during computation. It is not an existence proof, and
  κ → 0 is a numerical tolerance, not a limit theorem: no statement opened shows the
  κ = 0 economy has an equilibrium obtained as this limit.
- Loan limit: short-sale constraints in the model; no fixed-interest loan. Exact
  constraint form: not read beyond §§2–3.3 — left empty rather than guessed.

### B2. Mertens & Judd (2012) — see A4
- Mark: **PAPER** (§1 read). The deviation-from-target-capital cost is fixed in the
  model and does the work of a borrowing constraint; §1 contains no ε → 0 limit
  removing it. Whether later sections send it to zero: NOT OPENED (only §1 read) —

### B3. Nutz & Scheinkman, "Shorting in Speculative Markets" (search result / abstract-level)
- Mark: **ABSTRACT** (search-result text only; full text NOT OPENED)
- Exact words (search result): "as the cost for long positions converges to zero, the
  equilibrium price function converges" to a cost-independent function.
- What it is: continuous-time heterogeneous-beliefs trading, quadratic costs-of-carry,
  risk-neutral agents. A price-limit result, not existence for few people with capital
  + fixed-interest loan under common shocks. All further fields: NOT OPENED —

Scoped conclusion for b: holding-cost → 0 appears in opened sources as computation
(Reiter) or as a price limit in a beliefs model (Nutz–Scheinkman), and a fixed holding/
deviation cost appears as a borrowing-constraint substitute (Mertens–Judd). No opened
proof uses ε → 0 to get existence of the frictionless capital-plus-loan economy.
That is a statement about these searches, not about all literature.

---

## c. Borissov–Dubey 2015 and Cheridito–Sagredo, in full

### C1. Borissov & Dubey (2015), "A characterization of Ramsey equilibrium in a model with limited borrowing", Journal of Mathematical Economics 56, 67–78
- Mark: **ABSTRACT** (RePEc abstract and ScienceDirect abstract + introduction opening
  opened; full text NOT OPENED — the 2013 EUSP working-paper version was searched for
  and no open PDF was found in these searches)
- Exact words (abstract): "we allow limited borrowing by the households and prove the
  existence of a perfect foresight equilibrium"; "the most patient household owns
  entire capital stock and the debts of all other households".
- Exact words (introduction opening, ScienceDirect): "one capital good and finitely
  many infinitely-lived heterogeneous households in an infinite time horizon";
  "households can borrow against their next time wage incomes";
  "negative savings are permissible".
- Section/page: abstract + introduction opening only, journal pp. 67–78.
  Assumptions, theorem statements, proof: NOT OPENED —
- Proved loan limit, closest to ours: borrow at most against next period's wage income
  (one period of wages), i.e. savings may go negative down to that bound; impatient
  households end in "the maximum borrowing state" (abstract). The interest rate is the
  endogenous rental/loan rate of the Ramsey economy, not fixed; there are no shocks
  in anything opened (perfect foresight), and capital and debt are one savings
  position, not two separate assets held at once.
- Gap to ours: no common shocks, no separate riskless loan beside capital, rate not fixed.

### C1b. Becker, Borissov & Dubey (2015), "Ramsey Equilibrium with Liberal Borrowing" (28 June 2015 version)
- Mark: **PAPER** (full PDF opened, abstract + §1 read; later sections not read)
- Why included: it is the open full text that states the Borissov–Dubey limit and
  relaxes it; it does not substitute for C1's full text.
- Exact words (§1): Borissov and Dubey (2015) let households "borrow against their
  next period wage income"; this paper allows borrowing "against their future wage
  incomes for finitely many (N ∈ ℕ) time periods"; "The limit on a household's debt
  is determined endogenously in an equilibrium and it is always finite";
  existence proof is "along the lines of the existence result in the case of the
  limited borrowing regime in Borissov and Dubey (2015)": finite-horizon generalized
  game (Debreu 1952), then diagonalisation to infinite horizon (§1).
- Exact words (abstract): "A perfect foresight equilibrium is shown to exist";
  with liberal borrowing "an equilibrium path need not converge", two-period cycle
  example when borrowing against two periods of wages.
- Gap to ours: same as C1 — deterministic perfect foresight, one savings position,
  endogenous rate, wage-based loan limit (N periods of wages), no common shocks.

### C2. Cheridito & Sagredo (2016), "Existence of sequential competitive equilibrium in Krusell–Smith type economies" (SSRN, posted 14 June 2016, 14 pages)
- Mark: **ABSTRACT** (SSRN abstract page opened via the author's papers page;
  full text NOT OPENED)
- Exact words (abstract): "we give a proof of existence of sequential competitive
  equilibrium in Krusell-Smith type economies with different kinds of agents, taxes,
  unemployment insurance, and endogenous labor choice" and a construction of shock
  processes "exhibiting conditional-no-aggregate-uncertainty".
- Section/page: abstract only. Model, assumptions, borrowing bound, theorem: NOT OPENED —
- Proved loan limit: NOT OPENED — (field left empty; the abstract states none)
- Secondary PAPER-level descriptions opened in search results (other authors' words,
  marked as such): Cao (2020) introduction says Cheridito–Sagredo (2016b) "show the
  existence of sequential competitive equilibrium defined directly using agents' index
  space" and require bounded utility (ScienceDirect abstract/introduction text);
  Proehl (2017/2018) says they prove existence via a fixed point in aggregates after
  fixing aggregates for the value function. Neither is Cheridito–Sagredo's own text.
- Gap to ours, on abstract + secondary text only: Krusell–Smith type means a continuum
  of agents (not few people) and, in that class, one savings/capital asset with a
  borrowing bound rather than capital plus a separate fixed-interest loan — but the
  asset/bound details are NOT OPENED in their own paper, so this gap is stated at
  abstract/secondary level only.

---

## Searches run (this round) and scoped not-found

1. "Magill Quinzii infinite horizon general equilibrium capital riskless bond existence few agents common shocks"
2. "Duffie Geanakoplos Mas-Colell McLennan 1994 stationary Markov equilibria infinite horizon existence"
3. "Kubler Schmedders incomplete markets infinite horizon existence capital bond"
4. "Borissov Dubey 2015 general equilibrium incomplete markets infinite horizon"
5. "Cheridito Sagredo general equilibrium incomplete markets existence"
6. "\"Cheridito\" \"Sagredo\" equilibrium"
7. "\"Magill and Quinzii\" 1994 existence infinite horizon incomplete markets bond capital production"
8. "small holding cost tends to zero equilibrium existence incomplete markets epsilon holding cost"
9. "\"holding cost\" equilibrium existence asset markets limit zero"
10. "\"holding costs\" \"incomplete markets\" equilibrium existence epsilon"
11. "\"small holding cost\" general equilibrium"
12. "\"cost of holding\" capital epsilon equilibrium existence Ramsey borrowing"
13. "Cheridito Sagredo Krusell Smith sequential competitive equilibrium PDF SSRN"
14. "\"Infinite Horizon Incomplete Markets\" Magill Quinzii PDF 853"
15. "\"Stationary Equilibria in Asset-Pricing Models\" Kubler Schmedders PDF collateral"
16. "\"A characterization of Ramsey equilibrium\" Borissov Dubey PDF limited borrowing"
17. "\"Existence of sequential competitive equilibrium in Krusell-Smith\" PDF"
18. "\"Ec-08/13\" Borissov Dubey PDF" (no relevant hit)
19. "production economy capital riskless bond finitely many agents aggregate shocks infinite horizon equilibrium existence theorem"
20. "\"holding cost\" \"tends to zero\" equilibrium bond capital heterogeneous agents"
21. "\"small transaction costs\" limit zero equilibrium existence incomplete markets proof"
22. "fixed interest rate loan general equilibrium existence capital borrowing infinite horizon heterogeneous agents"
23. "\"fixed interest rate\" Ramsey equilibrium borrowing capital existence"
24. "\"Existence of Sequential Competitive Equilibrium in Krusell\" Sagredo SSRN abstract"

Opened in full (PAPER): Braido (2013) §§1–2; Becker–Borissov–Dubey (2015) abstract + §1;
Mertens–Judd (2012) §1; Reiter (2015) §§1–3.3.
Opened at ABSTRACT level only: Magill–Quinzii (1994), Duffie et al. (1994),
Kubler–Schmedders (2003), Borissov–Dubey (2015) (+ introduction opening),
Cheridito–Sagredo (2016), Nutz–Scheinkman (search text).
NOT OPENED full texts, fields left empty above: all six ABSTRACT items.

Scoped not-found statement: within searches 1–24 and the sources opened above, no
source proves existence with BOTH accumulated capital and a separate riskless loan,
few people, common shocks, infinite horizon, and a fixed loan interest rate; and no
source proves it by a small-holding-cost ε → 0 argument. This does not claim no such
paper exists outside these searches.
