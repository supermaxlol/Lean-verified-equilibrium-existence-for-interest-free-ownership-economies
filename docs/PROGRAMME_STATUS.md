# What has been constructed, proved and tested

As of 5 December 2026 (release v2.17: 689 Lean modules, 4,798 audited declarations, Stages up to 845; 0 errors, 0 warnings).
The section directly below summarises what was added after 6 November. The rest of the file is the
6 November account of the foundation results; those results still hold and are not repeated above.

## Since 6 November 2026: Stages 388–845

Every module listed is in `formal/`, builds in a fresh CI `lake build` of the whole library with 0 errors and no
`sorry`, and every audited declaration uses only `propext`, `Classical.choice` and `Quot.sound`. Stage-by-stage
statements and limits are in `docs/stages/`; the full status table is `docs/INTEGRATION_STATUS.md`.

| Layer | What is now proved | Boundary |
|---|---|---|
| Sequential incomplete markets and path uniqueness (388–395, v2.5) | Two-date equilibrium with incomplete markets and heterogeneous CRRA; consumption floors; strict rationalisation; uniqueness of the equilibrium path under issuance. | Stated preference and issuance classes. |
| Integrated cycle (396–489, v2.6–v2.7) | Formation, escrow, equilibrium at every date, loss waterfall, limited liability, reinvestment, governance, evidence-gated execution and disputes composed into one run on every shock path; multi-issue existence and uniqueness for log, CRRA and CES households. | Production plans, shock laws and evidence are supplied; tested storage is not a proof of real storage. |
| Productive loop (490–762, v2.8) | Project choice, capacity and effort, output, reserves, losses, payouts, votes and reinvestment each determined inside the model; event-tree equilibrium with incomplete markets for every risk aversion; path uniqueness; Fisher markets with different beliefs. | Several links are proved one at a time; see `INTEGRATION_STATUS.md` §2c. |
| Funded cycle (763–794, v2.9) | A reserve fund `B` in the state: households receive `ω_h ρ B`, the fund pays admitted claims, takes contributions and owns a production tranche whose dividend enters its next balance. Formation, funded cycle and dated dispute register in one theorem from primitives. | The tranche share `g` is assigned by rule, not bought at a market price. Under joint failure the dividend is zero (proved limit). |
| Forward valuation (795–800, v2.10) | Buyers at formation price the whole later payout stream as a fixed point `V = C(a(V))`; date-1 and later-date claims derived; reduced date equilibrium continuous in incomes, savings and primitives; per-unit issue claims priced forward. Fund floor pathwise under recurrent productive dates (796) and in expectation under any shock law (798). | Uniqueness of the fixed point needs an extra contraction condition. Recurrence (796) and the probability bound `p` (798) are assumed, not derived. A certificate that reads the state can make the gated path jump (`cert_breaks`), so valuation needs a certificate that reads only the date's evidence and shock. |
| Fund constitution (801–806, v2.11) | The payout share is chosen unanimously (unique payout-maximising share under a reserve target); joining is voluntary under fair shares; the tranche is bought at a reserve-safe price the seller accepts; reliability derived from production and evidence error rates; incentive-compatible claims and the least covering cap; a constitution meeting all of these at once, paying the most any covering constitution can. | Steady state or in expectation; the reserve target `T` and honest claims `E` are primitives; the constitution is not unique and not shown welfare-optimal. |
| Ownership against debt (807–817, v2.12) | For one energy-to-compute project financed both ways: a worse shock, a supply-chain default or a depreciation causes debt default and (if guaranteed) public cost, while an ownership claim never defaults; ownership moves bad-state risk to the investor; a collateral gap opens iff obsolescence outpaces amortisation; the least retention `δ̄/y` keeps capacity, while debt above the net yield exhausts it; net foreign exchange differs by state but not in expectation, with the least foreign share explicit; an optimal energy allocation exists, is certified by a shadow price and is chosen unanimously by members. | Revenue verifiable; prices, exchange rates and the energy price exogenous; linear returns per use; members risk-neutral over value for unanimity; no market clearing across funds. |
| Constitution from primitives (818–828, v2.13) | One theorem derives the contributions (household optima), the dividend, the seller's valuation and the Nash tranche price (production and patience), verification and the false-claim threshold (one evidence test), the expected claims `E` and the least reserve `T*` (loss law), with a stated welfare objective that the chosen test maximises for every member, and connects 804, 805 and 806. Companions: any continuous test family, members of different patience, repeated shocks, other second-date income; 817 restated with feasible shares. | Steady state and one shock in the main theorem; `C` and `T` derived as a set; welfare objective stated; companions proved separately; not a dynamic general equilibrium; the energy fund not yet connected to the constitution. |
| Joint constitution and energy fund (829–831, v2.14) | Under the every-path criterion the capacity is `C = Lmax` and the reserve is never drawn; the companions (any continuous test family, different patiences with a unanimous tranche price, other income with a self-fulfilling return, repeated claims) hold in one theorem; the energy project's capacity and home dividend feed the constitution date by date, with all claims paid, capacity kept and no default on every depreciation and claims path. | The every-path criterion is stated; in 831 the cash yield `y` and the foreign share `β` are given; 830 and 831 are separate theorems; exogenous prices and exchange rates; no transition between steady states. |
| One theorem (832, v2.15) | The constitution and the energy fund in one statement: cash yield from the optimal energy allocation, least foreign share for the investor's required receipt, contributions at the return including the energy dividend, with the evidence test, tranche, capacity state, claims and reserve. | Primitives, the reserve `T > 0` and the every-path criterion stated; no uniqueness, price formation or transition. |
| Uniqueness, several funds, transition (833–837, v2.16) | The 832 constitution's numbers are unique (allocation and test need not be); several funds with an explicit optimal split and returns fulfilled in every fund at once; a time-varying claims bound with the exact phase-in condition `k (L1 − L0) ≤ T`; step uniqueness with several states and increasing returns; forward uniqueness without a contraction. | Several-fund returns not shown unique and their inflows given; best phase-in length not derived; 836 bound sufficient only; 837 conditions not shown for the 788 cycle. |
| A general dynamic economy (838–840, v2.16) | The constitution across a change of regime (ownership share never short, phase-in iff `k (L1 − L0) ≤ T`); Arrow–Debreu on dated goods with several enterprises owned through shares and no debt: equilibrium exists, is efficient, and derives energy prices, energy values and the real exchange rate; with a budget at every date and ownership the only link between dates, equilibrium exists with clearing at every date and owners solvent at every date. | No uniqueness, stability or convergence; finite horizon; no money or nominal exchange rates; 840 not shown efficient, its per-date normalisation is a convention; the 832 constitution not yet derived as this economy's equilibrium. |
| The constitution as an equilibrium, and the dynamic questions (841–845, v2.17) | In the 840 equilibrium with the energy fund as an enterprise: the 815 allocation at equilibrium prices, `(R − 1) S = n` with `R ≥ 1` for every enterprise calling capital, pro-rata funding, non-negative dividends, solvency at every date; uniqueness under gross substitutes and convergence of price adjustment; an infinite horizon with date budgets; money with unique price levels and nominal exchange rates; unique several-fund returns under a small-inflow condition. | Contributions pro rata, not the voluntary `S(R)`; investor's exact `Q`, evidence inflow and reserve not derived; no efficiency; no goods carried between periods; fiat money worthless in a finite horizon, cash in advance supplied; 842 conditions on excess demand supplied; 845 condition sufficient only. |

What is supplied rather than chosen: the primitives of the 823 theorem (endowments, patiences, technology, the
evidence technology, the claimant's stake and the loss law) the stated welfare objective and (v2.14) the every-path payment criterion. Since v2.11 the payout
share `ρ`, the claims cap `κ`, the fair shares and the tranche price are chosen (801–806); since v2.13 the
contributions, `D`, `v_s`, the price, verification, `E` and the reserve set `T ≥ T*` are derived (818–823). Stage 796 derives the least initial contribution for the largest guaranteed floor; it is not a
welfare-optimal fund constitution. Authentication, attester honesty, asset existence, custody, legal title, real
settlement, calibration and Shariah review are outside the formal model; the repository holds no real funds or
external evidence. Open mathematics and next targets are in `docs/ROADMAP.md`.

## Foundation results (account of 6 November 2026)

The project has progressed from benchmark-independent
valuation to a connected, conditional theory of ownership markets and selected
funding institutions. It is not merely a proposal to set an interest-rate symbol
to zero. It also is not a completed operating financial system.

### The wider picture

The book asks how an economy organized around productive participation could
provide the useful functions bundled inside debt. The focused mathematical paper
constructs valuation and equilibrium mechanisms. The seven ESC papers address
institutional design; simulations test specified rules and trade-offs. The
formal applications begin connecting economic rights to resource-conserving
execution. Each contributes something different.

The resulting architecture makes four questions explicit: **who can act, on what
evidence, with whose resources, and who bears the consequences**. Its potential
is to make ownership finance inspectable and testable, not to make real losses,
conflicting interests or institutional power disappear.

### Completed mathematical results

“Verified” below refers to the stated formal theorem under its assumptions, not
an approval of an entire institution. Only the 4.35 foundation and Stages
183–220 accepted dependency chain, Stage 222 frontier, Stage 224 strict/stress/reserve extension, Stage 226 payout/price-certificate extension, Stages 228–249 production/welfare/frontier extension, Stages 250–387 (ownership, dynamics, interest-free contracting, heterogeneous patience and access, long-run ownership distributions, equilibrium paths, interest-free money, incomplete markets, and Sonnenschein–Mantel–Debreu; see `docs/stages/`), and the later Stages 388–800 summarised above, are included in this repository release. Earlier
benchmark/diffusion results are described as programme context, not newly
released or independently rebuilt by this package.

| Part | Established achievement | Boundary / what does not follow | Evidence route |
|---|---|---|---|
| Valuation mechanism | Productive payoffs and probabilities enter household valuation; resources, preferences, supply and permitted trades determine equilibrium. No externally supplied lending benchmark is necessary in these constructions. | Time preference, state weights and discounting remain. A valuation identity alone does not determine all untraded claims. | Focused paper; original foundations and ownership extension. |
| Fixed-date example | The specified one-share economy clears at about 17.073872, distinct from its expected payoff of 13.7. Actual household optimization supports the holdings. | A solved model, not an estimated market price or every economy. | Current focused manuscript; not exported in this release. |
| Timing dependence | Changing which outcomes settle earlier/later can change prices and holdings while preserving both marginal distributions. Benchmark global ordering and broader local comparisons are established. | No universal sign; price-neutral reallocations can occur. | Earlier benchmark/comparative-statics programme, including final Stage 109 bridge. |
| Continuous-time construction | A positive valuation deflator and a scoped literal-holdings, process-level self-financing bridge are established. | Supplied dynamics, integrability and strategy domains; shorting and implied safe returns differ from the restricted household example. Not all semimartingale markets. | Accepted Stage 92; current supplement, not copied into this release. |
| Classical GE machinery | Fixed-point, maximum and equilibrium machinery supports specified preference, asset-market and date-event constructions. | Classical economic existence is not a new discovery; the original bounded and CRS constructions retain their conditions. | `GEOverlap.lean`, 25 original headline audits. |
| Actual broad ownership existence | Heterogeneous finite CRRA households, nonnegative overlapping payoffs, actual global optimization, positive prices/current consumption, exact clearing, and zero initial asset holdings are connected. Artificial portfolio caps and initial-share floors are removed. | Positive current resources and future income/weights/curvatures, positive supply and full column rank remain; technology/payoffs are supplied. | Stages 183–189; `CRRAOwnershipLimit`. |
| Actual multiplicity | A heterogeneous full-rank ownership economy has equilibria at `(2,1)` and `(3,1)`, with global optimization checked. | Universal price uniqueness for the broad class is false, not an unfinished proof. | Stage 191; `OverlapMultipleEquilibria`. |
| Conditional actual uniqueness | Around a supported no-net-trade reference, sufficiently small admissible joint primitive changes have exactly one actual equilibrium, excluding alternative actual equilibria of each admitted economy. | Local in primitive/reference data; not arbitrary remote or net-trading reference economies. | Stages 192–201; `NonlinearPhysicalBoundary`. |
| Boundary sensitivity | Unique tangent responses and a tangent-input Lipschitz bound connect to actual one-sided Hadamard price/holding responses, including simultaneous weak ownership corners. | Genuine kinks need not have ordinary derivatives. No universal global nonlinear two-shock Lipschitz or numerical-radius certificate. | Stages 199–201; `TangentMarketExistence`, `TangentSolverStability`. |
| Joint primitive changes | Resources, independent incomes, state weights, productive payoffs, ownership/supply and curvature enter the connected local response theory. | Changes must remain admissible; zero payoff entries impose relative/tangent restrictions. | Stages 195–201. |
| Proportional ownership certificates | Positive denomination preserves affordable competitors, optimality, equilibrium and statewise distributions. | A bounded certificate/sukuk application, not every sukuk contract, title, liquidity or legal/religious approval. | Stage 203; `OwnershipCertificates`, 29 endpoints. |
| Funded mutual protection | Explicit benefit caps, proportional exhaustion, residual ownership, productive backing and current-cost allocation conserve available resources. | Does not prove actual contribution demand, joint pool/ownership clearing or complete catastrophe coverage. | Stage 204; `FundedProtection`, 25 endpoints. |
| Supplied compute enterprise | Physical bottlenecks bound output; funded costs generate net receipts connected to actual ownership valuation and settlement. | Inputs, demand and operating policy supplied; no automatic fundraising, optimal scale or profitability. | Stage 205; `EnergyComputeOwnership`, 21 endpoints. |
| Dated funding | Construction plus the exact prefix-deficit buffer is necessary and sufficient for affordability along each supplied operating path. Terminal cash reconciles. | Positive terminal profit alone is insufficient. Omitted shocks/costs or delayed receipts can invalidate the cashflow premise. | Stage 207; `FormationLedgerCore`, `FormationLedgerBridge`. |
| Distribution ledger | Eight admitted operation types preserve stock/cap, funded claims, reservations and recorded cash through finite histories. | Abstract rules, not source refinement, authenticated wallets, durable storage or custody truth. Allocation policy is a premise. | Stage 207, part of its 39 endpoints. |
| Integer-lot inheritance | A divisible optimum/equilibrium inherits grid optimality/clearing when actual endowments, supply and holdings are already commensurate. | No costless rounding or general discrete-market existence theorem. | Stage 207. |
| Primary escrow lifecycle | Consented settled subscriptions fund a fixed issue; close covers construction plus reserve; gates control release; active ownership reconciles; cancellation refunds remain affordable and cannot repay the same entitlement twice; disputes pause named actions. Released operating cash meets the imported buffer criterion. | Stage 209 alone supplies price/plan, with no fees/partial draws or custody/title/liveness proof. Later formation/executable extensions are listed below. | Stage 209; `PrimaryEscrow`, `EscrowFundingBridge`, 32 endpoints. |
| Voluntary primary formation | Actual household demand and price-taking issuer participation support funded formation iff demand at the cost-covering floor covers supply; formed price and holdings are unique in the stated class. | One fresh fixed-scale issue and supplied operating plan. Independent positive future incomes and arbitrary positive CRRA curvatures are covered; not every project can raise money. | Stages 211/213; 103 endpoints across six modules. |
| Actual choices to reached escrow | Actual optimal holdings/consumption and supplier participation connect to a reached funded/released state for arbitrarily many finite buyers when the actual holdings fit natural lots. | Evidence supplied; exact compatibility, not arbitrary rounding or a general discrete-market equilibrium. | Stages 212/214; 24 endpoints. |
| Financeability frontier and safe reserve window | Same-supply formed plans have identical actual prices and holdings when household primitives/payoffs are fixed. Formation and dated affordability hold iff required buffer <= reserve <= issue proceeds minus construction and outside option. | Supplied plan and paths; changing payoffs or scale is a new economy. Cash-path safety alone does not establish terminal distribution compatibility. | Stage 222; `FinanceabilityFrontier`, seven endpoints. |
| Strict voluntary participation | Strict issuer entry iff actual demand at the funding floor strictly exceeds supply. Each subscriber strictly gains over zero investment iff its actual holding is positive; some positive subscriber exists. A supplied construction-six variant strictly benefits its issuer and both subscribers. | Specified outside options and fixed-scale plan, not universal welfare. The original construction-seven persistent fixture remains unchanged. | Stage 224; `StrictPrimaryParticipation`, seven endpoints in the joint module. |
| Cashflow stress tolerance | An adverse cumulative-receipt gap bounded by epsilon raises minimum reserve by at most epsilon; a two-sided bound gives a reserve Lipschitz bound. Stress reserves combine with the actual funding ceiling. | Supplied aligned dates/paths; conservative stress window is sufficient, not necessary for a loose bound. Payoff or settlement changes require revaluation. | Stage 224; `CashflowStressReserve`, seven endpoints in the same module. |
| Exact executable reserve certificate | Signed-integer functions return the least affordable budget and first negative prefix. Any positive currency quantum decodes exactly to real cash safety. Successful certificates compose with strict actual formation. | Exact representation, not rounding, truthful forecasts or real custody. Parser/IO remain tested. | Stage 224; `ReserveCalculator`, nine endpoints; 566 exact runtime comparisons and seven malformed rejections. |
| Integer payout and fee distribution | A declared ordered cumulative-quota rule pays integer cash after a basis-point fee with exact fee-plus-owner conservation, zero payment to zero ownership, and per-payment error below one minor unit; currency scaling preserves the budget. | The declared ordered-rounding rule, not the older largest-remainder allocator; account order/splitting affects rounding; fees must be contractual terms. | Stage 226; `ConnectedPayoutPrice`; 508 exact payout comparisons and eleven malformed rejections. |
| Certified actual price bounds | Feasible household-score certificates enclose the actual formed price and bound midpoint error, including strictly inactive households; a log-utility example gives `[199/100, 201/100]`, midpoint error at most `1/100`, from exact score signs without inserting the known price. | A conditional certificate, not a general numerical solver or a trading-convergence proof. | Stage 226; `ConnectedPayoutPrice`, `PriceCornerCertificates`; 27+3 endpoints. |
| Integer money | Accepted natural-number money operations decode to the real-valued lifecycle under a positive currency quantum. | Forward refinement under exact representation; no general rounding or fee allocation theorem. | Stage 215; 25 endpoints. |
| Executable dispatcher | The same Lean function used by runtime controls implements admitted steps, preserves full state on economic refusal, and inherits finite-history safety. | Typed pure execution with sound external-check assumptions; role labels are not signatures. | Stage 216; 10 endpoints; 20,053 tested requests. |
| Complete state codec | Full terms, resources, balances, ownership, evidence, time and pauses survive exact numeric encoding; context is bound. | Canonical representation is not authenticity. | Stage 217; 15 endpoints. |
| Atomic API protocol | Version checks, exact payload binding, retained journal/cache, retry/conflict/stale behavior and coherent result/state are proved. | A linearized protocol theorem does not prove a database or distributed consensus. | Stage 218; 25 endpoints; 2,281 requests in retained controls. |
| Complete envelope and recovery | Requests, all journal entries/cached outcomes, stores and results round-trip; serialized execution equals the accepted core; admitted recovery equals fixed-policy replay. | Trusted genesis/check policy; cannot detect a self-consistent replacement history or valid-prefix rollback without external freshness/authentication. | Stage 219; 18 endpoints. |
| Concrete SQLite adapter | Actual version-conditioned all-or-nothing updates, reopening, competing writers and process-exit/lost-response cases pass exact controls. | Tested Python/SQLite, not a kernel proof of database, filesystem, hardware or power-loss durability. Mock evidence; no real funds. | Stage 219; 150 comparisons/reopens, eight writer schedules, six process exits, 13 corruption rejections. |
| Connected economic execution | Two households' unique global optima support the specified formed issue; the actual computed request history preserves their consumption/rights and funded operating paths. Its entire final store is recovered and matched in SQLite. | One exact risky synthetic example; issuer accepts break-even equality. Operating paths are supplied, not actual telemetry or implemented operating-payment event types. | Stage 220; 18 endpoints; five actual commits, five reopens, five cached retries. |

The newer broad existence class does not exclude every certain portfolio merely
by assuming full column rank. Absence of an externally supplied lending
benchmark, absence of a primitive loan, and absence of every synthetic safe
return are different propositions.

### Writing, design, experiments and observation

| Programme part | Completed contribution | Evidence level and remaining boundary |
|---|---|---|
| The Economy We Could Own | Integrated sixteen-chapter reading draft connects ownership, protection, custody, claims, governance and distribution. | Explanatory institutional synthesis; not a theorem that every proposed institution works or final publication production. |
| Seven canonical ESC papers | A connected architecture decomposes valuation, protection, ownership, payments, liquidity, monetary incidence and constitutional integrity. | Substantial design/theory drafts; not a fully deployed replacement for every debt function. |
| Legacy 17-paper corpus | Preserved exploration, model development and evidence. | Historical material includes superseded universal scalar-kappa claims; these are not revived. |
| Four-stage study | Organized research programme and retained empirical diagnostics; a versioned WP1B merge/coding repair is complete. | Corrected associations remain descriptive; WP1C identification is separate. Data volume does not certify an entire system. |
| Connected ESC simulations | Specified custody/investment/protection/liquidity mechanisms were tested together, with explicit trade-offs. | Synthetic, supplied rules and parameters; not observed welfare effects or universal superiority. |
| Contract-comparison cadCAD work | Twelve scenarios and 1,200 terminal paths compare allocations under paired physical shocks. | Uncalibrated comparison; ownership reallocates loss rather than preventing physical loss. |
| Tested ledger reference | Stage 206 has 24 unit tests and 48 application checks, including fees/rounding, two-phase withdrawals and replay. | Offline tested code, not formally refined to the published abstract transition system. |
| SpringFish / evidence architecture | Claims-admission states, authority and contestability make evidence and incidence inspectable. | Versions, recorded observations and simulations remain distinct; no universal truth oracle or end-to-end deployment certification. |
| HAMBA | Livestock identity, evidence, marketplace and partner workflow design, prototype and prospective field protocol. | Pre-pilot; simulated paths are not observed farmers, financed animals or measured poverty effects. |
| Bangladesh infrastructure work | A dated case distinguishes installed/usable capacity, accounts and missing contractual evidence. | Does not by itself identify the entire causal loss-to-currency chain or validate every model equation. |

The mathematical manuscript and its existing supplement now explicitly include
selected formation, financeability, strict-participation and reserve results
(Stages 223/225 document revisions). The public source update does not publish
the manuscripts, private data or a new journal upload package. A matching
Word/replication/submission package remains a separate document task.

### The affirmative claim as of 6 November

> We have constructed and machine-checked defined productive-ownership markets
> and connected valuation, equilibrium, sensitivity, backing, dated funding and
> settlement mechanisms without supplying a lending benchmark. We have also
> developed institutional designs and specified simulations that make the
> allocation of authority, resources and loss explicit. The completed results
> provide a substantial conditional foundation for ownership finance. Actual
> voluntary cost-covering formation and a proved pure executable funding core
> are now included, with a bounded persistent demonstration tested against the
> same results. Authentication, real-world custody and demonstrated social
> outcomes remain distinct achievements to establish.

This is a mathematical and structural contribution to the valuation/benchmark
part of the longstanding Islamic-finance challenge. “The 50-year problem” is
not a single historically established theorem with a single agreed solution
criterion. Classical state-price and general-equilibrium predecessors prevent
treating all non-loan valuation as a first-ever discovery.
