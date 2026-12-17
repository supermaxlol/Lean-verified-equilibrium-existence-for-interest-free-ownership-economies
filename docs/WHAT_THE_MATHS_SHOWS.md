# What the maths shows

A plain-language reading of the machine-checked results, organised in layers, from the
foundations to what the models say *against* the interest-free case. Stage numbers point
to `docs/stages/` (Stages 250 on) and to `docs/PROGRAMME_STATUS.md` (earlier stages).
Each stage states its own setting and limits; read them before quoting a result.

## Where we stand (v2.30, December 2026)

**In one sentence:** we have built, and a computer has checked, an integrated productive-ownership
economy, within a stated class of models, that runs on ownership instead of interest. It clears its
markets, rebuilds its own capital, grows, and decides how new ownership is shared. It has formal
extensions into ESC finance institutions, stochastic economics and governance. Every step is proved,
and so are the places where it fails.

What has been proved, from the ground up:

1. **Markets clear with no interest rate.** A competitive equilibrium exists with positive prices,
   binding budgets and exact clearing. Both welfare theorems hold. Time value comes from patience,
   not from a lending rate. This holds with many households, incomplete markets, many dates and
   production (Stages 183–390).
2. **One economy holds all the pieces at once.** Households, enterprises, competing funds, energy
   allocation, reserves and secondary share trading sit in one simultaneous equilibrium. It runs
   over time with perfect foresight and no debt or forward contracts (Stages 846, 852, 869).
3. **The economy rebuilds its own capital.** Goods are made from goods. Outside endowments can be
   zero. A productive technology reproduces its inputs from one initial stock, and the exact
   condition for this (Hawkins–Simon) is proved (Stages 872–877).
4. **It is a lasting equilibrium, and it grows.** Over an infinite horizon the reproduction path is
   an equilibrium in which every household does as well as it possibly can. The economy grows at a
   positive rate while a fund owns part of the capital and carries it forward as a reserve
   (Stages 878–880).
5. **It decides who owns the future.** Patient savers gain ownership under pro rata issuance. An
   equal part in issuance puts a floor under everyone. A rule that responds to concentration
   settles near equal shares, which no fixed rule can do. When households vote on the rule, the
   vote picks one fixed rule and never switches, and who gets the votes decides the outcome.
   With the no-borrowing limit imposed, saving is derived from each household's problem: the most
   patient household holds all capital, the others consume their grant and sit exactly on the
   issuance floor. Without the limit the resting share is unique for any patience. The grants are
   now wages paid from production, capital wears out, and at the stationary state one statement
   holds production, wages, optimal saving, ownership and the reinvestment that rebuilds the stock.
   Tied savers saving the same fraction converge to equal shares from any start, and with any
   number of savers at fixed saving fractions the share path reaches the unique split from every
   start at a geometric rate (Stages 356, 881–994).
6. **One theorem holds the productive economy together.** Household types choose their hours and
   labour clears at every date. Output comes from technology `A K^α L^(1-α)` and equilibrium
   labour. Investment is financed by issuing ownership units at the unit price `(1 - δ) K_t`, and
   no interest-bearing claim exists. For this economy, with `λ < 1`, the infinite-horizon
   equilibrium exists and is unique, there is exactly one stationary equilibrium, and every
   equilibrium converges to it from any start. Every share keeps a positive floor. With the
   saving share `s*` the limit is the patient Ramsey state and ownership returns `1/β`. With
   technical change at the given rate `g` there is a balanced growth path (Stage 1028,
   `productive_ownership`, Stages 984–1028). This is proved with a constant saving share `s`,
   given saving fractions `κ_i` and given incomes `m_i` in the hours decision. Those are its
   limits.
7. **The given parts start to be chosen.** Saving and dividend income in hours now come from
   households' problems at the stationary state (Stages 1106–1107). Along the transition, owners'
   saving is derived and optimal for the returns the economy produces (1116–1117). Under shocks,
   saving `αβ` beats every plan (1118), and for any concave utility the optimum is a market
   equilibrium when Euler conditions hold (1119). Around the core, v2.30 adds uncertainty, evidence,
   Event-State-Contract finance, productive networks and governance, and joins the ESC chain to
   production and issuance (1040–1105). One dynamic equilibrium joining all of these is the next
   milestone.

**Why this is not nothing.**

- **Scale (historical v2.30).** 961 Lean modules and 6,918 audited results, each resting only on the three standard
  axioms of mathematics. To our knowledge this is one of the largest machine-checked bodies of
  economic theory. Anyone can rebuild it from source.
- **It removes the loan.** The classical existence theorems of Arrow, Debreu and McKenzie always
  kept the loan contract. This work takes it out and still gets equilibrium, efficiency, growth
  and capital reproduction.
- **It proves its own limits.** Each positive result comes with a proved failure case: where debt
  appears, where date-by-date budgets lose efficiency, where reproduction fails, where no fixed
  issuance rule works. A reviewer can see exactly where the claims stop.

**Not yet claimed.** In the integrated economy the saving share `s`, the saving fractions `κ_i`
and the incomes `m_i` used in the hours decision are given numbers. The fixed point that makes
them the outcome of households' own problems at equilibrium prices is not built (Stage 1028,
PARTIAL). Optimal saving is proved for one representative household with bounded utility
(Stages 1020–1021); for log utility with `δ < 1` an optimal plan is not shown to exist. Growth is
at the given rate `g`, and for this technology saving cannot change it (Stage 1022). The floor
under every share is paid by the equal grant, which is a value transfer (Stage 1013); with
`λ = 1` the floor and the unique split are lost. Welfare is proved for a representative
household only. The Stage 874 equilibrium is not shown to be the reproduction path (Stage 1019).
Voters in Stage 882 look one date ahead. Nothing here is a calibration, a legal opinion or a
Shariah ruling.

## 1. The economy is coherent without interest

- **Equilibrium exists without a risk-free asset.** Brouwer and Kakutani give
  Gale–Nikaido–Debreu, which gives a competitive equilibrium. This holds with
  utility-maximising households, any continuous strictly concave utility, incomplete
  (Radner) markets, many dates, and production.
- **Time value comes from impatience, not interest.** Discounting appears as date-event
  prices with discount factor β. The equilibrium return on ownership is exactly `1/β`
  (Stage 263). The "rate" is simply how impatient people are.
- **Both welfare theorems hold, and equilibrium lies in the core** (Stages 235, 237, 265).
  Interest-free markets are Pareto-efficient, and no coalition can block the outcome.
- **Interest-free contracts are enough.** Every Arrow–Debreu equilibrium can be traded with
  interest-free contracts alone (Stage 320).

## 2. Automation: income moves from wages to ownership (Stages 250–253)

- As the labour share falls to 0, each household's income tends to its ownership share
  times revenue, and an assetless household's income tends to zero (Stage 251).
- An ownership floor guarantees an income floor (Stage 251).
- **Issuance decides the distribution.** Pro-rata issuance of new units freezes every share
  forever. Issuing even a fraction `σ > 0` of new units equally makes shares converge
  (Stage 251).
- **Prices do not depend on who owns what.** With Cobb–Douglas preferences, aggregate
  demand and clearing prices are independent of the ownership distribution (Stage 250; the
  demand is derived from utility maximisation in Stage 352). The equilibrium is unique and
  globally stable under price adjustment, whatever the ownership distribution (Stage 351).
- The issuance-market unit price is `β d / (1 + g)`, set by dividends, growth and
  impatience only (Stage 253).

## 3. Ownership is the efficient allocation (Stages 266–285)

- With common log, homothetic or CRRA utility, every interior equilibrium and every
  efficient interior allocation is a division of ownership, and only the ownership state
  prices support it (Stages 268, 275, 276, 280, 281).
- A fixed claim layered on ownership is strictly costly (Stages 267, 270).
- **Debt is redundant even when available** (Stage 285). Offer households both a bond and a
  share: no one issues or holds the bond, and the bond market is zero in equilibrium.
  (Common preferences and beliefs; prices taken from the ownership equilibrium.)
- **Share claims are solvent in every state.** A fixed-claim issuer defaults exactly when
  `Y s < b / a`, and fixed claims exceeding output leave someone unpaid (Stage 272).
- The riskless return exists only as a shadow price, strictly below the expected return on
  ownership whenever output varies (Stage 271; log utility, one date).

## 4. Dynamics (Lucas trees, Stages 263–264, 277, 286–299)

- Asset prices come from dividends and consumption, with many assets, short sales, debt in
  zero net supply, and heterogeneous households.
- **Position limits replace the transversality condition** (Stage 297). Bounded positions
  rule out bubbles, with no interest-rate condition.
- Saving rules are optimal against whole plans, not only one-step deviations.

## 5. Where pure ownership is not enough (Stages 282–284, 290, 294)

- When risk attitudes differ, optimal sharing is shifted-linear: it has a fixed component.
- Wilson's converse: pure proportional sharing requires everyone to have the same
  cautiousness (Stage 290; `n` households, Stage 294).
- So a fixed component is justified by heterogeneity, not by interest, and it can be
  interest-free.

## 6. Information problems: the real case for debt

These results do not all favour profit sharing. They are reported, not hidden.

- **Verification (Stage 303).** A contract only divides surplus; verification cost is the
  only thing that destroys it. Debt verifies only on default. A truthful profit share must
  verify every state except the top output. Debt saves exactly `c · P(y ≥ D)`.
- **Flat repayment needs no audits** (Stage 319). An audit-free scheme exists if and only if
  every state's output covers the principal.
- **Moral hazard (Stages 309, 321).** Profit sharing dulls effort (gain `(1 − θ) ΔY`).
  Financing is capped below first-best, and limited liability leaves the borrower a rent of
  at least `κ`.
- **Innes (Stage 327).** Under MLRP, debt `min(y, D)` gives the strongest effort incentive
  among monotone limited-liability contracts.
- **Reading.** Every one of these favours the debt *shape* (a fixed repayment). None needs
  *interest*: in Stage 301 the lender's outside option is cash at zero return. Stage 350
  proves the separation: holding the debt shape fixed, any premium above the zero-return
  face lowers (weakly) total surplus, the borrower's residual and the effort incentive, and
  the lender gains at most what the borrower loses. The economics justify the shape, not
  the interest.
- **Different risk attitudes (Stage 354).** With different CRRA coefficients, the fixed
  claim is traded in every interior equilibrium of an equity-and-debt market: someone
  issues it and someone holds it. It is priced at par; no premium is involved.

## 7. Where interest itself fails

- **Credit rationing (Stage 314, Stiglitz–Weiss).** Raising the rate drives out safe
  borrowers first. In the worked example, raising the rate from 0.9 to 1.0 drops the
  lender's return from 0.675 to 0.5. The rate cannot clear the credit market.
- **Profit sharing removes risk selection but leaves selection on the mean** (Stage 318).
  Above-average types overpay by `(I − k)|μ − μ̄| / μ̄`, which falls to zero as the
  borrower's own contribution rises.

## 8. Interest-free institutional replacements

- **Audits instead of rates (Stages 308, 313, 315, 319).** The least audit probability is
  exactly `D / (D + F)`; any positive fine makes certain audits unnecessary. The
  Border–Sobel audit schedule is solved, with closed forms for two states.
- **Takaful pooling (Stages 304, 310, 322).** Pooling removes idiosyncratic risk (variance
  `v / N` when independent). It never removes the mean or correlated risk, which has a
  floor `ρ v` at any pool size. Correlated risk must be held as capital.
- **Buffer sizing (Stage 317).** Chernoff bounds give an explicit reserve that fails with
  probability at most `ε`, with no variance needed.
- **Lender of last resort without a penalty rate (Stage 305).** A haircut covering the
  worst collateral drop gives the central bank zero expected loss; a larger haircut never
  raises it.

## 9. Funding mechanism and money (Stages up to 249)

- Verified voluntary formation (an issue forms if and only if its funding floor is met),
  primary escrow, integer-money execution, persistence, reserve and stress certificates,
  integer payouts and certified price bounds. This is the deployable layer.
- Decreasing returns give strictly positive rent (Stage 232).
- A money object can be worth more than its cash flows by a convenience premium, even with
  zero cash flow (Stage 232).

## 10. Aggregate behaviour is unconstrained (Sonnenschein–Mantel–Debreu)

- On finite price sets, any excess demand consistent with Walras' law comes from rational
  households with continuous, strictly concave utility and unique demand (Stages 296, 300,
  326, 329). On the continuum, every bounded **Lipschitz** Walras excess demand on the
  price cap is a sum of rational consumers' trades (Stage 353), and the consumers can be chosen with
  strictly concave, strictly monotone utilities and unique demand (Stages 391, 395). The merely continuous case
  is open, and the uniform-Lipschitz route to it is provably closed (Stage 355).
- So an interest-free economy can have multiple equilibria and unstable price adjustment,
  like any other. Stability must be designed through solvency, position limits and
  buffers. Removing interest does not buy it.
- Price adjustment is stable under the weak axiom (Stages 255, 259), so there are known
  sufficient conditions.

## 11. Where concentration comes from (Stage 356)

The issuance equilibrium of Stage 263 assumed that everyone has the same patience, the same
saving rate and the same access to new units. Stage 356 drops all three.

- The units market still clears exactly, at a return of `1/B`, where `B` is the wealth-weighted
  saving rate. Each household's post-trade share follows from clearing.
- Under pro rata issuance, the most patient household's share tends to one and every other share
  to zero. This holds for log utility and for CRRA with a common curvature, along any return path.
- A household shut out of new issues is diluted towards zero.
- Issuing part of new units equally to every household gives each one a floor in every period;
  an excluded household keeps a long-run share near `σ/N`.

So the issuance rule decides whether ownership concentrates, and differences in patience and
access are what drive the concentration.

## 12. Where ownership settles in the long run (Stages 357, 359, 363, 365, 367, 368, 376)

- With any positive equal part of issuance there is exactly one long-run distribution, in closed
  form, and every household holds at least a fixed floor in it (357). From every starting point the
  economy converges to it geometrically (363); with common patience the limit is equal ownership (367).
- When patience or access depends on wealth, a long-run distribution still exists for every
  continuous rule (365) and for threshold rules (368). But it need not be unique: explicit economies
  have two or three rest points, one of them a **poverty trap** in which a household stays below the
  access threshold for ever, although equal shares are also a rest point (368).
- An explicit condition rules this out: if saving rates vary little with wealth relative to the
  lowest saving rate, and enough of issuance is equal, the rest point is unique and reached from
  everywhere (376).
- **Control.** Voting weight follows ownership. Under pro rata issuance a majority, once held, is
  held for ever; any positive equal part dissolves every minority majority in finite time (359).

## 13. Growth and welfare (Stages 360, 362)

- With common patience the issuance rule costs no growth at all. With different patience, spreading
  ownership costs at most half the spread of patience times the share moved (360).
- With diminishing marginal utility, equal ownership gives the most welfare from a given output, and
  full concentration is strictly worse (362). Output is held fixed, so this is about distribution, not growth.

## 14. Equilibrium paths through time (Stages 364, 370, 373, 378, 383, 387, 389, 392–394)

- With forward-looking CRRA saving, an equilibrium path exists at every finite horizon for every
  curvature `γ > 0`, and at the infinite horizon for `γ ≥ 1` (for `γ < 1` under an explicit condition) (364).
- The path is unique for log utility, for common patience, at horizon one (370); at horizon two for every
  `γ > 0` (387); at every finite horizon under a band on `γ` (378); and at every finite horizon for
  `γ ≤ 1` between ordered paths (383).
- At every finite horizon, with no ordering assumed, the path is unique when there is no issuance and
  `γ < 2` (389); when households share one patience, with or without issuance, for every `γ` (389, 392);
  and when patience differs but `(γ − 1)·tanh(Δ/4) < 1`, with `Δ = N·log(b_max/b_min)` (394). With
  patience within 1%, that allows `γ < 40.8` over 10 periods and `γ < 5.06` over 100.

## 15. Interest, money and loss (Stages 358, 361, 369, 377, 381, 384, 385)

- **The Ramsey return is paid by ownership.** The Euler condition says waiting must earn
  `(1 + g)/β` (log utility). Ownership of output pays exactly that, with no loan; a common change in
  prices leaves it unchanged, while a nominal claim loses it to inflation (358).
- **Losses.** With the same resources and the same loss, ownership splits the loss in proportion to what
  each party put in; debt puts it on the entrepreneur first and protects the creditor until the
  entrepreneur is wiped out (361).
- **Money that pays no interest can have value.** In an overlapping-generations economy, fiat money is
  valued exactly when the young would like to save at the growth rate (the Samuelson condition), and it
  makes every generation better off than autarky (369). Its return is the growth rate, not interest.
- Growing the money stock taxes money holders; a constant stock is the best steady state (377). For
  `γ ≤ 1` every non-stationary path collapses to zero with rising inflation (381, 384); for `γ > 2`
  two-period cycles exist under an explicit slope condition (385).

## 16. Many assets and incomplete markets (Stages 366, 371, 375, 380, 382, 386)

- An equity-and-bond economy with different risk attitudes has an equilibrium, and the bond is traded in
  it (366, with 354). With many assets, equilibrium exists for a common CRRA coefficient (371) and for
  different coefficients when markets are complete (375).
- With incomplete markets each household's optimum exists and is unique at every arbitrage-free price
  (380), demand is continuous (382), and equilibrium exists with any number of assets and different
  risk attitudes, for one period and one good (386). This last result is classical; it is now machine-checked.
- With dates: equilibrium exists with consumption today and incomplete markets tomorrow (388), and with
  sequential trading on a finite event tree when CRRA curvature exceeds one, payoffs are non-negative and
  traded payoffs are not redundant (390). Traded prices are positive.

## 17. Continuous excess demand (Stages 372, 374, 379)

- A continuous Walras excess demand, with no Lipschitz bound, splits into `n` consumers whose trades
  satisfy the weak and strong axioms (372), and each is the unique best choice of a **continuous**,
  monotone, quasi-concave utility, with endowments and non-negative consumption (379).
- What is still missing relative to the textbook theorem is strictness: preferences here are weakly
  monotone and convex, not strictly.

## 18. One productive-ownership economy, end to end (Stages 984–1039)

What the new stages show, in plain words. Each claim holds in the stated setting; the stage notes
give the exact conditions and labels.

- **Ownership settles, whatever the start.** With any number of households saving fixed fractions,
  and with new shares issued partly in equal parts, the distribution of ownership goes to one split
  from every starting point, and fast: the gap shrinks by a fixed factor every period (988). More
  frugal savers end up owning more, and nobody falls below a floor. If issuance is purely pro rata,
  or there is none, this fails: many splits can persist (989).
- **People choose how much to work, every period.** Each household picks its hours against leisure.
  For a given stock of capital, exactly one level of employment clears the labour market when some
  households live on wages alone (1006). With a fixed saving share, capital and employment then move
  together to one long-run state (1009).
- **One economy holds it all.** Households, one enterprise and the issuance of new ownership units
  sit in one model. Output comes from capital and labour. The enterprise pays wages and rent, and
  finances new investment by selling ownership units at the value of what it already holds. No loan
  and no interest payment appears anywhere. This economy has exactly one equilibrium path from each
  start. With an equal part in issuance it has exactly one long-run state, and every path goes to it
  (1014–1016, 1021, 1028).
- **The return on ownership is patience.** When the saving share is the one a patient household would
  pick, the long-run capital stock is the patient Ramsey stock and owning capital returns `1/β`
  (1015, 1028). The return is the rent on capital, not an interest rate.
- **Growth.** With technical progress at a given rate, the economy has a balanced growth path and
  every path approaches it (1022).
- **Extensions.** Secondary trading of ownership units clears only at their value (1030). An
  interest-free loan funds a risky project only if output always covers the principal; ownership
  finance funds it whenever expected output covers the cost (1032). A reserve that lets holders exit
  at net asset value has an exact least size, and below it a run pays (1033). Fiat money that pays
  nothing is worth nothing when finitely many households each meet their own Euler equation and
  transversality condition (1037).

What they do not show:

- **Saving is not yet chosen inside the full economy.** The saving share, each household's saving
  fraction and the non-labour income used in the hours decision are given numbers. The step that
  makes them the result of each household's own planning at the equilibrium prices is not built
  (1028, PARTIAL). Optimal saving is proved for one representative household with bounded utility
  (1020–1021 supplements), not with log utility and not inside the many-household economy.
- **The floor is not free.** The equal part of new issuance is a transfer from holders above the
  average share to those below (1013). The only transfer-free rule, pure pro rata, loses the floor
  and the unique long-run split (1016, 1023).
- **Saving does not set the growth rate here.** With diminishing returns to capital, the long-run
  growth rate is the given rate of technical progress whatever households save (1022).
- **Welfare is proved only for a representative household.** Nothing ranks the outcomes of the
  many-household economy.
- **Stability is proved for this economy only.** Global convergence holds with a constant saving
  share, given saving fractions and incomes, `0 < δ < 1` and an equal part in issuance (`λ < 1`). It
  is not claimed for other saving rules.

## 19. Around the core, and the given parts chosen (Stages 1040–1119)

What the v2.30 stages show, in plain words. Each claim holds in the stated setting; the stage notes
give the exact conditions and labels.

- **Uncertainty (1040–1049, 1108, 1110, 1118).** Markov shocks to productivity and depreciation, log
  saving under uncertainty, beliefs, incomplete and contingent markets. Every finite Markov kernel has a
  stationary law (1110). With production, full depreciation and log utility, saving `αβ` of output is
  optimal against every plan that meets transversality (1118). Existence with many households and
  production under uncertainty, and `δ < 1`, stay open (1046, 1108, PARTIAL).
- **Evidence and trust (1050–1059).** Error rates, deterrence exactly when `G ≤ aF`, proper scoring,
  audit budgets, unravelling of withheld evidence, correlated attesters, appeals and reputation. One
  equilibrium for evidence quality and financing is PARTIAL (1059).
- **Event-State-Contract finance (1060–1069).** Events, admission by an authorised quorum in time,
  recognition, rights, contracts, claims and waterfalls, disputes and finality. Every payment traces
  back to a formed contract, a recorded event admitted on evidence, consent and a final unreversed
  event (1069). Recognition is not truth: a dishonest quorum can make a false event paid.
- **Productive networks (1070–1079).** Leontief networks with unique gross output, chains,
  bottlenecks, replacement, sector investment, cross-ownership values, factor allocation and
  resilience. The return `π` and the wage `w` are given (1079, PARTIAL).
- **Governance (1080–1089).** Control and cash-flow rights, voting quotas, Nash bargaining,
  concentration, caps against unilateral control, inheritance, levies and payout floors, joined by
  conjunction only (1089, PARTIAL).
- **Verification tools (1090–1099).** Certified output bounds, a posteriori error bounds, interval
  parameters and robustness; no single best constitution (1094, NEGATIVE); refinement to executable
  code for two functions (1097); an atlas of 22 NEGATIVE boundaries (1099). Stages 1095, 1096 and 1098
  are data and simulation work and are not in Lean.
- **ESC finance in the productive economy (1100–1105).** Under the honesty bound every paid event
  happened, claims keep their totals, settlement buys ownership units, investment funds capacity, and
  no interest is paid. The settled amount is assumed equal to the investment (1105, PARTIAL).
- **Household choice (1106–1107, 1109, 1116–1117, 1119).** Saving `s = s*` and dividends inside the
  hours decision at the stationary state (1106, 1107). The stationary equilibrium is the reproduction
  path at `s*` (1109, PARTIAL). A log owner's rule is optimal for any path of returns (1116). Along the
  transition owners save `s_t = αβ - (1-β)(1-δ)K_t/Y_t`, so with `δ < 1` a constant share is not their
  choice off the stationary state (1117, PARTIAL, with a NEGATIVE part). With any concave utility the
  optimum and the market equilibrium coincide whenever Euler supergradients and transversality hold
  (1119, PARTIAL).
- **CRRA households (1111–1115).** Precautionary saving at every CRRA level; the ownership tree has a
  unique price-dividend ratio, and holding it is optimal for every `γ ≠ 1` (1114); demand moves
  continuously with state prices; the retention vote works inside the infinite loop.
- Not claimed: one dynamic equilibrium joining ESC claims, production, household choice and
  governance; the settled amount derived from market clearing (1105); the holdings `κ_i`, which the
  Euler equality leaves undetermined; network prices from households' choices (1079); optimal saving
  under shocks with `δ < 1`; Euler supergradients for the Class B optimum (1119).

## Synthesis

1. Interest is not needed for markets to work: equilibrium, time value, efficiency and
   asset pricing all exist without it.
2. Ownership is the natural allocation, and fixed claims are redundant or costly in the
   benchmark.
3. Where fixed claims help (differing risk attitudes, verification, effort), what helps is
   the shape of the contract, not interest.
4. Interest has its own failure mode: credit rationing.
5. The real costs of going interest-free are concrete: audit costs, agency rents, mean
   selection, and correlated risk that must be held as capital. Each has an instrument and
   a formula.
6. Under automation, the decisive variable is how new ownership is issued: with different
   patience or access, pro rata issuance concentrates ownership, and an equal part keeps a floor
   under every household (Stage 356). Any positive equal part gives a unique long-run
   distribution with a floor; wealth-dependent access can create a poverty trap (357, 368).
7. Time value is a return on ownership: the Ramsey return is paid by owning output, and
   interest-free money can be valued (358, 369).
8. With the same resources, ownership shares a loss; debt concentrates it (361).
9. With diminishing marginal utility, spreading ownership raises welfare from the same output,
   and with common patience it costs no growth (360, 362).
10. One economy with chosen labour, derived output and investment financed by issuing ownership has
    a unique equilibrium that converges to a unique long-run state, with a floor under every share
    and no interest-bearing claim. This is proved with a given saving share, given saving fractions
    and given incomes in the hours decision (984–1028).

## Where mathematics stops, and what comes next

Empirical magnitudes, institutional adoption and Shariah rulings are questions for markets,
regulators and scholars; no proof settles them, and these results give each of them a proved
foundation to work from. Inside mathematics, the open problems are:

- **Sequential incomplete markets with curvature at most one.** Stage 390 needs `γ > 1` and
  non-negative payoffs; log utility and below, and payoffs of either sign, remain open.
- **Strictness in continuous Mantel.** Stage 395 gives strictly concave, strictly monotone utilities for
  bounded Lipschitz excess demand; for merely continuous excess demand this remains open.
- **Saving chosen inside the integrated economy.** The fixed point that makes the saving share,
  saving fractions and hours incomes of Stage 1028 the outcome of households' own problems at
  equilibrium prices; optimal saving with log utility when capital only partly wears out.
- **Path uniqueness** with different patience outside `(γ − 1)·tanh(Δ/4) < 1` (a contraction argument
  cannot reach it; a degree argument is needed), and with issuance and different patience for any `γ > 1`.

Some stages work in the classic textbook settings
(Cobb–Douglas preferences in Stages 250–252 and 351, one date in Stages 271 and 354), and each
stage's exact hypotheses are stated in its own file.
