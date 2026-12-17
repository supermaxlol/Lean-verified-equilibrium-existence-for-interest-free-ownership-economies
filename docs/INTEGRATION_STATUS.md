# Integrated productive-ownership economy: status and boundaries (2026-12-13, v2.30)

Historical v2.30 account, superseded by `docs/PROGRAMME_STATUS.md`.

Release v2.30 (13 December 2026): 961 Lean modules, 6,918 audited declarations, Stages up to 1119, Stage 871 unused.
Stages 396–489 are published in v2.6–v2.7, Stages 490–762 in v2.8 and Stages 763–794 in v2.9, 795–800 in v2.10, 801–806 in v2.11, 807–817 in v2.12, 818–828 in v2.13, 829–831 in v2.14, 832 in v2.15, 833–840 in v2.16, 841–845 in v2.17, 846–851 in v2.18, 852–857 in v2.19, 858–870 in v2.20, 872–877 in v2.21, 878–881 in v2.22, 882 in v2.23, 883–906 in v2.24, 907–918 in v2.25, 919–942 in v2.26, 943–962 in v2.27, 963–983 in v2.28, 984–1039 in v2.29 and 1040–1119 in v2.30, under `formal/`. Each row is marked **proved** only after its log
shows 0 errors, clean axioms and no `sorryAx`; since v2.11 every module builds with 0 linter warnings (counted per module in
`evidence/verification-manifest.json`). Until then it reads *drafted*. The v2.29 rows (§2x) give each stage note's
own label; every one compiles with 0 errors and 0 warnings, and its audit log is in `evidence/axioms/`.

**Combined check (2026-11-23):** `AllDrafts.lean` imports every draft module 399–486 (87 imports) in one
environment and audits twenty-two headline theorems, including the outcome-8 suite
`ValidationSuite.validation` (457), `EndToEndRun.e2e_invariants`/`e2e_replay` (430) and
`EvidenceGate.certified_not_true` (428). It compiles with 0 errors, 0 warnings, 22 clean audits
and no `sorryAx`, so the modules are mutually consistent (no name clashes, no conflicting instances).
The 399–447 combined check of stage 448 is subsumed.

## 1. What the integrated theorem says (Stage 404, `IntegratedCycle.integrated_cycle`)

Given a plan, CRRA buyers, and a formation equilibrium (q, a) whose holdings are whole lots:

1. **Execution.** An escrow history is reachable that ends released. In it, units equal
   optimal holdings, the operating account holds exactly the reserve B, and every supplied
   operating-flow path is cash-safe. (Accepted: `CRRALotsExecution`.)
2. **First-date loss accounting.** For a realised state s and operating loss L, the
   amounts absorbed by the reserve, by owners and by the write-off sum exactly to L.
   Owners' share is capped at gross output (limited liability).
3. **Hand-off.** Period-1 holdings become the next market's ownership. Resources are
   income plus output share minus loss share, and they are strictly positive for every
   loss.
4. **Every later date.** An ownership-market equilibrium exists, with consumption > 0 and
   supply conserved. Holdings carry forward and resources are income plus net
   distribution. Losses follow the order reserve → protection pool → owners (limited) →
   write-off. Accounting is exact at each date. (Stages 400–402.)

## 2. Proved / tested / external evidence / open

| Item | Status |
|---|---|
| Formation by actual CRRA optima, uniqueness, participation | proved (accepted) |
| Escrow execution, role separation, ledger value = optimum | proved (accepted) |
| Formation → next-market hand-off, resources > 0 below the loss boundary | **proved** (399: 5 clean audits) |
| Above the boundary under unlimited liability, resources ≤ 0 | proved (399 `resources_nonpos_of_large_loss`; 402 counterexample) |
| Equilibrium at every date of the repeated cycle | **proved** (400: 3 clean audits) |
| Loss waterfall with the accepted `FundedProtection` pool, exact accounting | **proved** (401: 8 clean audits) |
| Limited liability keeps the cycle running for every loss sequence | **proved** (402: 7 clean audits) |
| CRRA demand monotone in cash; reinvestment from dominating resources | **proved** (403: 5 clean audits) |
| Integrated composition theorem | **proved** (404: 3 clean audits) |
| Two-household example: good state 11/2 each, bad state 1 each and write-off 3 | **proved** (405: 4 clean audits) |
| Evidence-gated execution of the canonical run | **proved** (428: 9 clean audits): a date executes only with a quorum of `k` authorized signers on every loss and output figure plus settlement evidence, otherwise the state is held; every executed step was certified; invariants hold in every state; the record of executed steps is append-only; replaying it from the initial state reproduces the current state exactly; certified figures are true IF fewer than `k` authorized attesters are dishonest (`quorum_truth`), and not otherwise (`certified_not_true`). Who is authorized, signatures and settlement remain **external evidence** |
| General end-to-end run: uncertainty + state-dependent governance + protection + evidence gating + audit | **proved** (430: 7 clean audits): for any finite households and enterprises, every shock path, every governance rule and every evidence pattern: date equilibrium and exact loss accounting at certified dates, shares a distribution and resources > 0 at every date, provenance, append-only record with exact audit replay, non-anticipation. Welfare comparison of distribution rules: 432 |
| Welfare comparison of distribution rules | **proved** (432: 9 clean audits): every full-payout rule is Pareto efficient; utilitarian bound attained by equalizing; pro rata (ownership rights) is not utilitarian-optimal and equal split violates pro-rata claims (counterexample); pro rata rewards stake, equal split does not. Choice of welfare criterion: **normative, not settled by mathematics** |
| Issuance as a state transition (435 law derived) | **proved** (439: 8 clean audits): growing state carrying units `N`; `issue` allocates `γN` new units (`lam` pro rata, rest equal) and is a valid canonical state; resulting shares are exactly the 435 law; `grow` alternates the 409 market step with issuance and keeps equilibrium and invariants at every date; without secondary trade shares converge to 1/n for `lam < 1`. Cash side added in 440; secondary trade bounded in 441 |
| Paid reinvestment (cash side of issuance) | **proved** (440: 3 clean audits): households pay issue price `p_j` for new units, proceeds go to enterprise reserves; valid canonical state under affordability; shares still follow the 435 law; household payments equal reserve receipts (no money created); simple sufficient affordability condition. No lending benchmark |
| Ownership convergence with secondary trading | **proved** (441: 2 clean audits): if trade moves a share by at most `E` per date, then with `lam < 1` and `γ_t ≥ g0 > 0` the distance from `1/n` is at most `ρ^t·(initial) + Eρ/(1−ρ)`; holds for the actual 439 growing economy with any market inputs. Exact convergence under trade: see 472. Open: whether real trade is bounded |
| Endogenous contribution responses | **proved** (442: 9 clean audits): linear-cost contribution game under the mixed payout rule; contribute fully iff marginal return `m = θ(lam+(1−lam)/n) − k > 0`; equal split causes free riding, pro rata gives full contribution; raising `lam` strengthens incentives but slows deconcentration (435 `ρ`); `lam = 1/2` example achieves both. Nonlinear (convex) costs: 452. Risk aversion: 454. Dynamic (ownership-feeding) contributions: 455 |
| Composed stochastic multi-period run with alternative rules | **proved** (443: 10 clean audits): shock path selects market inputs (losses, output, income) and reinvestment rate; on every path: 409 equilibrium, exact loss waterfall, shares sum to 1, resources positive, unit growth, non-anticipation; rules compared on the same path: pro rata keeps initial shares, mixed converges to 1/n, bounded-trade bound, incentive trade-off. Gating added in 444; i.i.d. probability law and expectations in 445 |
| Evidence gating inside the growing stochastic run | **proved** (444: 7 clean audits): dates execute only with quorum-signed loss/output and settlement evidence; provenance, invariants, equilibrium and exact loss accounting at certified dates, 435 share law, append-only record, audit replay, non-anticipation, truth under the honest-quorum condition. Open: correctness of the authorization adapter and attester honesty (external); claim-level disputes wired in 447 |
| Probability law and expectations for the stochastic run | **proved** (445: 5 clean audits): i.i.d. shocks with law π; path probabilities sum to 1; units on every path are the product of growth factors; expected units (1 + mean rate)^T · N₀; expected distance from equal shares ≤ ρ^T × initial (no secondary trade); two-state instance 7/4. Serially correlated shocks: 449. Expected welfare: 450 |
| CES existence for gross complements | **proved** (446: 2 clean audits): for 0 ≤ σ ≤ 1 the CES denominator is bounded on the price box, so the low-price condition holds and a joint multi-issue equilibrium exists; with 431, existence for every σ ≥ 0. Uniqueness for 0 < σ < 1 proved in 471; fails at σ = 0 |
| Disputes wired into the growing run | **proved** (447: 3 clean audits): a date executes only with gate certification AND closed 413 claims whose payouts match the run's protection payouts; every payout was auditor-attested and, if disputed, arbiter-upheld; total payout ≤ pool funds; invariants at every date. Auditor/arbiter honesty remains external |
| Reproducibility across all stages | **checked** (448 `AllStages.lean`): all 49 modules 399–447 import together in one environment with 0 errors/warnings; every stage log has 0 errors, 0 warnings, 0 sorryAx, clean audits only. Stages 449–486 each checked by their own full compile log (same criteria). The sources are published in `formal/` (v2.6–v2.8); `evidence/verification-manifest.json` pins the SHA-256 of every module source and its axiom log against the toolchain revision, and `scripts/verify_release.py` re-checks them. A cold build of the whole library was completed on 3 December 2026 at `d7f1ede`: 602/602 modules, 0 errors, 0 `sorryAx`, 8 h 45 m (`docs/COLD_BUILD_2026-12-03.md`). Not done: the same build on a second, independent machine |
| Serially correlated (Markov) shocks | **proved** (449: 6 clean audits): path probabilities sum to 1; expected units of the 443 run = backward recursion V_T(s)·N_0; reduces to 445's (1+r̄)^T for i.i.d.; example: persistence raises two-date expected growth from 49/16 to 99/32 (i.i.d. formula fails under correlation); 445 share bound holds pathwise under any law. Open: expected welfare |
| Expected household welfare | **proved** (450: 4 clean audits): expected total welfare under any full-payout rule ≤ expected equalizing bound, attained by equalizing in every state; per household, expected welfare ≤ welfare of expected resources (Jensen), so mean-preserving protection weakly raises it; 434 example: pro-rata payout risk (9 or 7) costs household 2 welfare under log utility. Welfare criterion normative. Open: discounted welfare over many dates of the stochastic run |
| Discounted welfare over many dates | **proved** (451: 3 clean audits): for any path law, expected discounted welfare under any full-payout rule ≤ discounted equalizing bound, attained by equalizing every date and path; bounded by nM/(1−β) for all horizons. Open: rule effects on future resources via reinvestment |
| Convex-cost contribution responses | **proved** (452: 6 clean audits): with cost κc²/2 the unique best contribution is θα/κ, α = lam + (1−lam)/n; efficient level θ/κ; any rule with lam < 1 under-provides in proportion α; response strictly increasing in lam and continuous; equal split gives θ/(nκ) > 0 (no cliff, falls like 1/n). Open: risk-averse contributors, later-period payoffs |
| Outcome-dependent payoffs in the multi-issue equilibrium | **proved** (453: 2 clean audits): issues paying only in their own outcome state; log households optimally spend π_j S on issue j whatever the payoffs and prices (Gibbs); the induced demand is the 414 log form, so the joint equilibrium exists (414) and is unique (421); payoffs affect welfare, not spending (by definition). Open: overlapping payoffs (household problem: 480; equilibrium open); non-log utility now 477/478 |
| Risk-averse contributors | **proved** (454: 5 clean audits): mean-variance contributors; unique best contribution θα/(κ+vα²) ≤ risk-neutral level; increasing in α when v ≤ κ; COUNTEREXAMPLE (θ=κ=1, v=4, n=2): equal split 1/4 > full pro rata 1/5, so with high risk aversion more pro rata lowers contribution. The ranking of rules depends on empirical risk parameters. Open: non-mean-variance preferences, later-period payoffs |
| Contributions feeding later-period ownership | **proved** (455: 5 clean audits): constant contributions c_i buying one unit each; exact gap share_i(t) − c_i/C = (u0_i C − N0 c_i)/(C(N0+tC)); shares → c_i/C (initial endowment washes out); equal contributions → 1/n; one-sided convergence (an initial lead shrinks but is never reversed). Open: holdings-dependent contributions, market-priced issuance |
| Distribution rules and future resources via reinvestment | **proved** (456: 5 clean audits): next resources Σ m_i d_i; with common productivity every rule gives the same; in general ≤ T·max m, attained by concentrating on the most productive reinvestor; exact identity next(pro rata) − next(equal) = T Σ (x_i − 1/n) m_i; example: pro rata 7 vs equal 6 future resources while equal split has higher current log welfare. Open: rule-dependent productivities, infinite-horizon welfare with feedback |
| Validation suite as one theorem (outcome 8) | **proved** (457: `validation`, clean audit): initial funding, full-cycle run under two rules on every path, the 423 three-household multi-date trace (adverse event, reserve/pool/owners, distributions, reinvestment, next-cycle resources), uncertainty (434), alternative rules, failure condition (loss 30), counterexamples 442/454/456, certified by a single axiom check |
| Holdings-dependent contributions | **proved** (458: 5 clean audits): contribution a_i + k u_i(t); closed form; shares → (k u0_i + a_i)/(k N0 + A), so the initial endowment persists; with a = 0 shares stay exactly at u0_i/N0 forever. Contrast 455 (fixed flows wash endowments out): the financing of contributions decides whether ownership inequality persists. Open: nonlinear dependence, market-priced issuance |
| Ownership issued at a market price | **proved** (459: 6 clean audits): contributions buy c_i/p_s units; exact share gap; if Σ 1/p = ∞ endowments wash out (→ c_i/C); if Σ 1/p < ∞ they persist (→ (u0_i + c_i S∞)/(N0 + C S∞)); p_s = 2^s example with S∞ = 2. Rising ownership prices protect incumbents against dilution. Prices determined jointly with contributions under value-per-unit pricing: see 470 |
| Rule-dependent productivity | **proved** (460: 5 clean audits): surplus under pro-rata weight lam is θ²α(2−α)/(2κ), α = lam + (1−lam)/n; strictly increasing in α ≤ 1; pro rata is efficient; loss θ²(1−α)²/(2κ); equal split n=2 gives 3/8 vs 1/2. Pro rata maximises output, equalising maximises welfare of a fixed payout; neither dominates. Open: risk-averse version; infinite-horizon combination |
| Rule productivity with risk aversion; stationary infinite horizon | **proved** (461: 7 clean audits): risk-adjusted surplus θ²α(2−α)/(2(κ+vα²)); for v > 0 every α in (κ/(κ+2v), 1) beats pro rata and no α ≤ κ/(κ+2v) does; θ=κ=1, v=4, n=2: equal split 3/16 vs pro rata 1/10 (reverses 460); discounted total s/(1−β) preserves rankings. Open: infinite horizon with holdings feedback |
| Infinite horizon with holdings feedback | **proved** (462: 9 clean audits): payouts pro rata to holdings, contributions θx_i/κ buy units; every holding grows by the same factor so shares are preserved forever; per-period surplus θ²/κ − (θ²/2κ)Σx²; discounted total surplus(u₀)/(1−β); maximised by equal initial holdings (Cauchy–Schwarz). Initial inequality is permanent and costs output each period. Open: mixed payout rules (see 463); risk aversion (lam = 0 dynamic: see 467); non-quadratic costs (lam = 0 dynamic: see 468) |
| Mixed payout rules with holdings feedback | **proved** (463: 7 clean audits): fraction lam to contributors, 1−lam pro rata to holdings; totals grow by D per date; gaps from 1/n shrink by common factor (N+A)/(N+D); exact product formula; lam = 0 freezes shares (462); any lam > 0 drives every share to 1/n (harmonic divergence; slow, not geometric). Open: welfare path (see 464); rate of convergence (see 475); risk aversion and non-quadratic costs with lam > 0 (lam = 0 dynamics: see 467, 468) |
| Welfare path under mixed payout rules | **proved** (464: 5 clean audits): total surplus = equal-holdings level − (θ²(1−lam)²/2κ)·Σ(x_i − 1/n)²; squared gaps scale by P_t²; surplus never falls; with lam > 0 it converges to the equal-holdings level. Open: risk aversion; non-quadratic costs; individual households' welfare paths |
| Individual households' surplus paths under mixed payout rules | **proved** (465: 9 clean audits): households at or below the equal share never lose surplus from one date to the next; those at or above it never gain; with lam > 0 every household converges to the equal-holdings level. Equalisation is therefore not a Pareto improvement. Open: risk aversion; non-quadratic costs (payouts received: see 466) |
| Payouts received under mixed payout rules | **proved** (466: 7 clean audits): payouts sum to total output; payout = (θ²/κ)(m + (1−lam)(lam+n·m)(x_i − 1/n)), with the gap scaling by P_t; households at or below the equal share never receive less than at the previous date, those at or above it never receive more; with lam > 0 all payouts converge to (θ²/κ)m. Open: risk aversion; non-quadratic costs |
| Risk aversion in the holdings-feedback dynamic | **proved** (467: 9 clean audits): contribution θx_i/(κ+v x_i²) buys holdings; growth factor 1+θ/(N(κ+v x_i²)) is smaller for larger holders; a larger holder's lead u_j/u_i never widens; for v ≤ κ ranking is preserved and the ratio is non-increasing along the path; v = 0 recovers 462 (frozen shares). Risk aversion equalises. Open: strict decrease and limit (closed for v ≤ κ by 473); v > κ (with lam > 0: 479); risk aversion with lam > 0 (476, 479) |
| Non-quadratic (power) contribution costs in the holdings-feedback dynamic | **proved** (468: 10 clean audits): cost κc^p/p, p > 1; optimum c* = (w/κ)^(1/(p−1)) (Bernoulli); dynamic u_i' = u_i + (b x_i)^r, r = 1/(p−1); ranking preserved; for p ≥ 2 the larger/smaller holdings ratio never rises (equalising), for 1 < p ≤ 2 it never falls (concentrating); p = 2 is the knife edge (462). Open: strict monotonicity and limits (p > 2: 474; 1 < p < 2 concentrates: 481); other cost families; power costs with lam > 0 (476, 479) |
| Discounted infinite-horizon welfare under mixed payout rules | **proved** (469: 10 clean audits): W_t = β^t S(lam) − c(lam) G₀ β^t P_t²; sum exists for 0 ≤ β < 1; (S − cG₀)/(1−β) ≤ Σ W_t ≤ S/(1−β); lam = 1 attains S(1)/(1−β) and maximises discounted total surplus over lam ∈ [0,1]. Efficiency only; distribution per 460/465/466. Rate of P_t: 475. Open: closed form of Σ β^t P_t² for 0 < lam < 1; discounted sums with risk aversion or power costs |
| Issue prices set jointly with contributions | **proved** (470: 9 clean audits): price = value per unit `V_t/N_t`, contributions buy units at that price; unit count equals the 459 form `N0 + C·Σ1/p`; with no own value growth (`q = 1`) the price is constant and endowments wash out (shares → c_i/C); with `q > 1` the unit count stays bounded and endowments persist (shares → (u0_i + L c_i)/(N0 + L C)). Open: exact L; market-clearing price rules other than value per unit; strategic contributions |
| CES uniqueness for gross complements | **proved** (471: 6 clean audits): at an equilibrium `q_j^σ·s_j(q_j) = a_j·W/Den(q)`; the left side strictly increases in `q_j` for σ > 0, and a higher common level `W/Den` would raise every price and so lower `W/Den` (as 1 − σ ≥ 0), so the equilibrium is unique for 0 < σ ≤ 1; with 429, unique for every σ > 0. At σ = 0 uniqueness fails: two issues, θ = K = a = 1, W = 3, both (1, 2) and (2, 1) are equilibria. Open: non-CES demand with complements |
| Exact limit of ownership under secondary trade | **proved** (472: 5 clean audits): if per-date trade e_t → 0 then shares → 1/n (with γ_t ≥ g0 > 0, lam < 1); constant trade e gives the exact limit 1/n + ρe/(1−ρ), so it misses 1/n by ρe/(1−ρ) ≠ 0; for constant γ, shares → 1/n if and only if e_t → 0; holds for the 439 growing economy. Open: whether real trade vanishes; trade responding to holdings |
| Secondary trade that responds to holdings | **proved** (486: 6 clean audits): with trade depending on the own distance d_t from 1/n, trade bounded by β|d_t| with ρ(1+β) < 1 still gives shares → 1/n; linear trade β d_t converges iff ρ|1+β| < 1 or d_0 = 0; rebalancing (−1 ≤ β ≤ 0) always converges; momentum β ≥ γ(1−lam)/(1+γ lam) prevents convergence from any unequal start. Open: trade rules derived from optimisation; feasibility of trades; trade depending on others' holdings |
| Rate of convergence under mixed payout rules | **proved** (475: 7 clean audits): with α = (D − A)/D = n·lam/((1 − lam) + n·lam), the gap factor satisfies (N₀/(N₀ + tD))^α ≤ P_t ≤ ((N₀ + D)/(N₀ + (t+1)D))^α, so gaps decay like t^(−α) (power law, not geometric) and the welfare shortfall like t^(−2α), between c·G₀·(N₀/(N₀ + tD))^(2α) and c·G₀·((N₀ + D)/(N₀ + (t+1)D))^(2α); slower the smaller lam. Open: exact constant (Gamma-function ratio); closed form of Σ β^t P_t² |
| Limit of the risk-averse holdings dynamic | **proved** (473: 12 clean audits): one step contracts the excess ratio by a factor 1 − 2θv x_i²/((N(κ+v)+θ)(κ+v)); strict decrease for θ, v > 0; harmonic contraction lemma; for θ > 0 and 0 < v ≤ κ every ratio → 1 and every share → 1/n under pure pro-rata payout; for v > κ the order of holdings can reverse in one step (explicit example). Open: rate; the limit for v > κ is proved in 484 |
| Risk-averse limit for every v > 0 | **proved** (484: 7 clean audits): two-sided pair inequality ex = max(w_j/w_i, w_i/w_j) − 1 satisfies ex' ≤ max(ex(1 − B), θ/(Nκ)); a reversal overshoots by at most θ/(Nκ); total holdings grow at least θ/(κ+v) per date, so shares stay bounded away from zero and ex → 0; for every θ, κ, v > 0 every ratio → 1 and every share → 1/n under pure pro-rata payout (removes 473's v ≤ κ; lam > 0 with any v ≥ 0 is 479). Open: rates |
| Persistence under strongly convex costs | **proved** (485: 6 clean audits): two households, mixed payout; if ρx_0 ≤ x_1 forces ρg(k_0) ≤ g(k_1) then ρw_0 ≤ w_1 is invariant; with g(k) = k^4, lam = 1/10 (inside 479's open region lam(lam^(−r) − 1) ≥ 1) and ρ = 2 the leader keeps share ≥ 2/3 forever, so shares do not equalise. Open: exact boundary (local calculation suggests r(1 − lam) = 1 + (n − 1)lam, unproved); limit of persistent shares |
| Limit of the power-cost holdings dynamic | **proved** (474: 9 clean audits): for 0 ≤ r ≤ 1, ρ' − 1 ≤ (ρ − 1)(1 − (1−r)(b x_i)^r/(u_i + (b x_i)^r)); strict decrease for r < 1; for b > 0 and 0 ≤ r < 1 (p > 2) every ratio → 1 and every share → 1/n under pure pro-rata payout. Open: other cost families (limit for 1 < p < 2: 481) |
| Mixed payout rules with general contribution responses | **proved** (476: 9 clean audits): contribution g(k_i) with k_i = lam + (1−lam)x_i; if g > 0, nondecreasing and g(k)/k nonincreasing on [lam, 1], every ratio → 1 and every share → 1/n for any lam > 0; covers power costs with p ≥ 2 and risk aversion with v ≤ κ. Open: rates |
| Mixed payout rules without monotone contributions | **proved** (479: 11 clean audits): if lam > 0 and g is bounded in [gmin, gmax] with gmin > 0 on [lam, 1] and satisfies a chord condition with L(1−lam) < 1, then every share → 1/n even though the order of holdings can flip (a flip leaves the pair within (gmax−gmin)/(w_i+gmin)); covers risk aversion with any v ≥ 0 and power costs with r ≥ 1 when lam(lam^(−r) − 1) < 1. Open: r > 1 with lam(lam^(−r) − 1) ≥ 1; rates |
| Concentration under power costs flatter than quadratic | **proved** (481: 9 clean audits): for 1 < p < 2 (r > 1) under pure pro-rata payout, the ratio of the initial leader to any strictly smaller household → ∞ (exact step ρ' − ρ = (ρ^r − ρ)a_f/(w_f + a_f), harmonic divergence); every household below the leader has share → 0; a unique leader's share → 1; ties stay tied. So p > 2 equalises (474), p = 2 freezes (462), 1 < p < 2 concentrates. Open: rates |
| CRRA utility in the state-contingent multi-issue equilibrium | **proved** (477: 8 clean audits): CRRA households (γ > 0) optimally spend y_j = S w_j/Σw with w_j = (π_j z_j^(1−γ))^(1/γ); the units bought are the 429 CES demand with σ = 1/γ; the joint equilibrium exists (446) and is unique (471) for every γ > 0; at γ = 1 the weights are π (453). For γ ≠ 1 payoffs change spending and prices, not only welfare |
| Households with different risk aversion and beliefs | **proved** (478: 7 clean audits): gross substitution and spending scaling survive summing household demands; an equilibrium exists for CRRA households with any γ_h > 0 and any positive beliefs; it is unique when every γ_h ≤ 1; for any γ_h > 0 see 482 |
| Uniqueness for every mixture of CES / CRRA households | **proved** (482: 9 clean audits): for two equilibria, Σ_j (D(q)_j − D(q')_j)(q_j − q'_j) is ≥ 0 by upward-sloping supply and ≤ 0 for each CES household with σ_h > 0 (weighted Chebyshev sum inequality for r_j = q'_j/q_j against r_j^(−σ)); equality for a household with positive wealth forces q = q'. So the joint issue equilibrium is unique for any households with σ_h > 0, and CRRA households with any γ_h > 0 and any positive beliefs have exactly one equilibrium. No gross substitutes needed; σ = 0 fails (471). Open: non-CES complements |
| Log portfolios with overlapping payoffs | **proved** (480: 8 clean audits): with general payoffs R(s, j) ≥ 0, a portfolio satisfying the Kelly first-order condition maximises expected log utility among portfolios with the same spending; the multiplier is 1/S; non-overlapping payoffs recover 453; explicit two-state example where optimal spending is (3, 1), not the proportional (2, 2), with strictly higher expected utility. Open: existence of a Kelly portfolio in general; existence and uniqueness of the joint equilibrium with overlapping payoffs |
| Uniqueness with overlapping payoffs | **proved** (483: 5 clean audits): log households with any positive beliefs, Kuhn–Tucker (Kelly) portfolios over issues with overlapping payoffs R(s, j) ≥ 0; Kelly portfolios are optimal including corners; two equilibria have the same prices and give every household the same wealth in every state (unit holdings can differ when issues are redundant). Open: existence; non-log utility with overlap |
| Integrated theorem on a concrete accepted economy | **proved** (438: 4 clean audits): the 433 master theorem instantiated on the accepted 405 formation (2 CRRA households, price 2, 3 units each, first loss 8) for any shock path, rule and evidence; two alternative rules on the same path both keep all invariants; equal formation holders stay equal under every 435 rule |
| Ownership dynamics composed with the integrated run | **proved** (437: 2 clean audits): the 433 run's actual formation shares fed into the 435 law: shares sum to 1 at every date, converge to 1/n if `lam < 1`, persist if `lam = 1`. Share law derived from a state transition in 439 |
| Stochastic multi-period ownership example | **proved** (436: 5 clean audits): all four two-date Good/Bad paths × three rules (equal, mixed, pro rata) computed exactly; pro rata freezes concentration and excludes a zero holder on every path; any `lam < 1` deconcentrates on every path |
| Long-run ownership convergence | **proved** (435: 8 clean audits): with a share `lam < 1` of reinvested units allocated equally and issuance `γ_t ≥ g0 > 0` on any shock path, every share converges geometrically to 1/n; with pure pro rata (`lam = 1`) the initial distribution persists forever; a zero-holder enters after one period. Reduced-form share law; applied to the integrated run's formation shares in 437 |
| Worked example under uncertainty with alternative rules | **proved** (434: 15 clean audits): two-state date 2 (no loss / workshop loss 14); pro rata vs equal split (welfare higher in both states, but below pro-rata claims); reserve 4 vs 0 (owners bear 4 vs 8); reinvestment shares sum to 1 and resources positive in every state |
| One environment, formation → general gated run | **proved** (433: 1 clean audit): all 34 stage modules import together; `integrated_economy` chains accepted formation to every later date under any shocks, governance rule and evidence |
| Persistent database, wire round-trip, replay | **tested** (executable, `decide` on fixtures), not a model of real storage |
| Buyer consent, settlement, receipts | **external evidence**: hypotheses `consent`, `settled`, `hevidence` |
| Operating cash-flow paths, losses L_t, output, income, pool resources R_t | **external evidence / supplied data** |
| Production chosen optimally at every cycle date, law of supply | **proved** (407: 5 clean audits; price-taking, sequential) |
| Production and ownership demand in joint same-date equilibrium, proceeds-funded | **proved** (408: 4 clean audits; one issue, convex cost, continuum capacity) |
| Joint equilibrium with a discrete capacity menu | **fails in general** (408 counterexample) |
| Joint equilibrium of several issues | **proved** (414: 4 clean audits): Brouwer / Poincaré–Miranda; exists given continuous, budget-bounded multi-price demand; holds for log households. Continuity of CRRA demand under incomplete markets: in state prices **proved** (382); in asset prices on the whole arbitrage-free set, for aggregate and portfolio demand, **proved** (424: 10 clean audits; no redundant assets in price form). CRRA saving households meet all three 414 conditions; the multi-issue CRRA equilibrium exists and is unique, and the CRRA closed form is the household optimum: **proved** (426: 5 clean audits; segmented per-issue budgets, interior plans). With cross-issue substitution: uniqueness **proved** (429, gross substitutes; CES σ ≥ 1), existence for CES **proved** (431); state-contingent payoffs inside 414: **open** |
| Joint equilibrium with the same-date secondary market | **proved** (415: 4 clean audits): general clearing from 414; for log households the secondary price is Σβc / Σ(1−β)a and the new issue clears at optimal, proceeds-funded capacity; with no willing sellers the secondary market clears at no positive price (counterexample). Non-log CRRA and uniqueness: **open**. |
| Uniqueness of the log-household equilibria (414, 415) | **proved** (421: 5 clean audits): issue proceeds q·min(θq, K) strictly increase in price, so the multi-issue log equilibrium and the new-issue + secondary log equilibrium are unique. Beyond log: **proved** (425: 9 clean audits) for separable demand that is strictly decreasing or has nonincreasing spending, including any finite number of CRRA saving households per issue (every γ > 0); counterexample: flat demand gives two equilibria. Uniqueness with cross-price substitution between issues: **proved** (429: 5 clean audits) under gross substitutes plus spending not rising under uniform price scaling; CES demand across issues with σ ≥ 1 satisfies both and has a unique equilibrium. CES existence: **proved** (431: 2 clean audits). Gross complements (σ < 1): **open**. |
| One canonical state type with invariants; verified step interfaces; formation → run | **proved** (409: 5 clean audits) |
| Ownership shares on the cycle; share / capped / equal voting; issuance dilution | **proved** (406: 8 clean audits) |
| Control affecting production or payoffs | **proved** (410: 9 clean audits): owners vote on capacity; unanimity without private benefits; share vs equal voting counterexample with a harmed minority; governed repeated cycle |
| Pricing of protection contributions, moral hazard, verification of effort | **proved** (411: 9 clean audits): full coverage induces shirking; exact incentive-compatible coverage bound; fair contributions; verified effort restores full coverage. Risk aversion, correlated losses, and cost of verification: **open** |
| Protection for a risk-averse member | **proved** (417: 8 clean audits): mean–variance member; unique optimal coverage α* = 1 − m/(γL(1−p)); full coverage at fair contributions (Mossin), partial under any loading; when the stage-411 incentive cap is below α*, the cap is optimal, so incentives set the retained share. General concave utility, correlated losses: **open**. |
| Correlated losses across pool members | **proved** (420: 9 clean audits): equicorrelated covariance; variance share per member σ²(1+(n−1)ρ)/n, never below ρσ² for any pool size; ρ = 1 leaves σ² (pooling removes nothing). Variance only; ruin probabilities, tail dependence: **open**. |
| Who bears the write-off, as an equilibrium | **proved** (412: 5 clean audits): competitive trade creditor bears realised write-offs, the markup equals the expected write-off, rationing when capacity < cost. Several creditors / priority: **open** |
| Claim attestation and dispute resolution | **proved** (413: 6 clean audits): for every reachable state the pool conserves funds, every paid claim was attested, and a disputed claim is paid only if upheld. The auditor and arbiter rulings are **external evidence** (predicates). Arbiter incentives, appeals and deadlines: **open** |
| Incentives of the dispute arbiter | **proved** (418: 9 clean audits): a fee alone does not deter side payments; honesty iff side payment ≤ audit probability × stake; a one-sided (contingent) fee acts as a side payment; the least deterring audit probability is B/S and falls with the stake. Audit accuracy, arbiter–auditor collusion, feasibility of stakes: **open** / assumed. |
| Several creditors with legal priority | **proved** (416: 9 clean audits): senior/junior absolute priority; total paid per state = min(R, Ps+Pj); junior paid only after senior in full; both tranches competitively funded iff total expected capacity covers total cost; each markup = own expected write-off. More than two classes, pro rata within a class, enforceability: **open**. |
| Any number of creditor classes; priority vs pro rata | **proved** (419: 8 clean audits): absolute-priority waterfall over a list of classes pays min(r, ΣP) in total; each class paid between 0 and its claim; a junior class is paid only if every class ahead is paid in full; pro rata pays the same total, so the rule decides who bears the shortfall, not its size. Which rule is fair or lawful: **not claimed**. |
| Growth of resources over time | **not claimed**: it depends on the supplied data |
| Concentration, exclusion and convergence of ownership | **proved** (422: 16 clean audits): equal per-unit returns keep shares; differing returns concentrate ownership (2^t/(2^t+1)); under turnover x' = (1−l)x + l·e shares converge geometrically to e, the Herfindahl index is bounded by (1−l)^t H(x₀) + (1−(1−l)^t) H(e), every contributor holds ≥ l·eᵢ, a zero-start zero-contribution household stays excluded; whole lots exclude wealth below the lot price. |
| Exact three-household, multi-date trace with adverse event, pool, distributions, reinvestment | **proved** (423: 14 clean audits): see §3. |

## 2b. Goal outcomes → stages

| Outcome | Where |
|---|---|
| 1 Unified state | 409 `State`, `Inputs`, `step`, `ofFormation` |
| 2 Integrated equilibrium | 429, 431, 446, 471 (cross-price uniqueness, CES existence for σ ≥ 0, uniqueness for σ > 0); 399–400, 403, 407, 408 (one issue), 414 (several), 415 (secondary), 421 (log uniqueness), 424 (CRRA demand continuity in asset prices), 425 (uniqueness beyond log), 426 (CRRA existence + uniqueness + optimality); 453, 477, 478, 480, 482, 483 (state-contingent issues: log, CRRA, heterogeneous γ and beliefs, overlapping payoffs) |
| 3 Enterprise lifecycle | accepted formation/escrow; 399 hand-off; 401–403 waterfall and reinvestment; 404 |
| 4 Risk, protection, insolvency | 401, 402, 411–413, 416–420 |
| 5 Ownership and governance dynamics | 406, 410, 422; 427 (state-dependent governance rules); 432 (welfare: Pareto, utilitarian bound, rights-vs-welfare trade-off, incentives); 435 (long-run convergence, concentration, entry); 462–464, 467–476, 479, 481, 484, 485, 486 (holdings feedback: equalisation, freezing or concentration by cost curvature, risk aversion and payout rule) |
| 6 Composition over repeated cycles | 433 `integrated_economy` (formation → general run, all modules in one environment); 404 `integrated_cycle`; 409 `run_interface` (equilibrium, ownership carry-forward, exact accounting, shares a distribution, resources > 0 at every date); 427 `every_path`, `closed_interface` (same on every outcome path and under any state-dependent governance rule; `path_nonanticipating`; `expected_accounting`) |
| 7 Evidence/execution boundary | 409 `Inputs`; 404 hypotheses `consent`, `settled`, `hevidence`; 413, 418; 428 (quorum of authorized attesters + settlement evidence gate each transition; append-only record; audit replay; truth only under an honest-majority hypothesis, counterexample otherwise); 447 (413 claims/disputes gate each date of the growing run) |
| 8 Validation | 430 (general end-to-end run: any households, enterprises, dates, shock path, governance rule, evidence pattern); 405, 423 (exact examples); 434 (exact example under uncertainty: two states, pro rata vs equal split, reserve 4 vs 0); 436 (two-date stochastic tree, all paths, three ownership rules); 438 (master theorem on the concrete accepted 405 economy, any shock path, two alternative rules); counterexamples 402, 408, 410, 415, 416, 422, 423, 425, 428 (`certified_not_true`); alternative rules 406, 410, 419, 432, 434 |

## 2c. Stages 490–762 (v2.8)

Every module listed here compiled against the real repository imports with 0 errors, no `sorryAx` and only the three
standard axioms. Statements and limits for each stage are in `docs/stages/`.

| Area | Stages | Status |
|---|---|---|
| Existence with overlapping payoffs under heterogeneous beliefs, with project selection | 490 | **proved** |
| Event-tree equilibrium with incomplete markets for every risk aversion | 574–577 (γ ≥ 1, log and mixed), 579 (γ < 1) | **proved**; with 390 this covers every γ > 0 |
| Uniqueness of the equilibrium path for every issuance level, every horizon, any patience | 573, 578, 580–584, 586 | **proved** (586 `GapBAllN`) |
| Equilibrium data rationalised by monotone, strictly quasi-concave utilities | 606, 637, 647, 648 | **proved**; corrects Stage 372 (see the v2.8 release notes) |
| Same with concave utilities | — | **open** |
| Correlated and joint project failure: clearing prices, wealth splits, different beliefs with complete claims, CRRA | 595–602 | **proved**; a common pricing kernel with incomplete markets is not claimed and is false in general |
| Exact equalisation boundary for power costs under a mixed payout rule | 587–593 | **proved**; for n ≥ 3 the boundary is a one-dimensional infimum, not a closed form |
| Stationary share law: existence, uniqueness, convergence in law from every start | 612–615 | **proved** |
| Recurrence of the knife-edge log ratio: lattice, incommensurate, Chung–Fuchs on the line, Atkinson | 592, 594, 603, 604, 609, 617, 627–636 | **proved** |
| Fisher markets with different beliefs: existence, equal certainty equivalents, unique holdings and prices | 659–675 | **proved** under the stated strict quasi-concavity |
| Productive loop: projects, financing, effort, output, reserves, losses, payouts, votes, reinvestment | 678–762 | **proved** link by link, see below |

**The productive loop.** Each link is determined inside the model:

| Link | Stages | What is still assumed or open |
|---|---|---|
| Available projects | 682, 683 | entry driven by prices; failure probability that responds to effort |
| Which projects households finance | 490, 491, 662, 674, 675 | with redundant issues only state wealth is pinned down (a fact, 666) |
| Capacity and effort | 704, 714, 750, 758 | without aligned favourites the value need not be monotone (758, negative) |
| Output, revenue, operating cost | 491, 507, 690, 699, 720 | permanent scrapping of idle units |
| Protection and reserves; retention chosen by vote | 689, 711–713, 723, 745, 748–755, 757, 759 | value iteration for CRRA γ ≠ 1 on a continuum; the β savings rule fails with lump-sum income (759, negative) |
| Losses, payouts, control votes | 684, 697, 698, 705, 707, 721, 756 | a unique profile needs a selection (697); learning from the bottom reaches the least profile (756); reacting weights can cycle (756, negative) |
| Reinvestment and installed capital | 678, 680, 686, 691, 700, 701, 710, 716, 717, 727, 731, 734, 760, 761 | active lemons resale (g(1 − f) > 1); state-dependent productivity |

With reserve income in place of storage the whole path is unique for any number of issues (751–754), and the
median retention vote is strategy-proof (755, 757). Negishi prices with reserve income: 742–749.

## 2d. Stages 763–794 (v2.9): the integrated funded cycle and the remaining v2.8 items

| Area | Stages | Status |
|---|---|---|
| Reserve fund in the state; reserve income paid from it and replenished by contributions; evidence gating, log, replay | 787 | **proved** |
| Fund owns a production tranche; non-decaying fund floor given a dividend floor `d` | 788 (789 inside it) | **proved**; joint failure gives a zero dividend (proved limit) |
| Dividend floor `d > 0` derived from primitives | 792 | **proved**, assuming every issue yields `r₀ > 0` in every state and an income floor `ι > 0` |
| Dated dispute register: due process, no overpayment, rejected claims never paid | 790 | **proved** |
| Voluntary formation (399) as date 0 of the funded cycle | 791 | **proved** |
| Formation, funded cycle and dispute register in one theorem from primitives | 793 | **proved** |
| Formation and the cycle as one equilibrium, correct expectations at the handoff | 794 | **proved**; the fully forward-looking valuation is proved in v2.10 (795–800, section 2e) |
| Equilibrium data rationalised by concave utilities | 763 (Lipschitz), 783 (any precision δ > 0) | **proved**; the exact non-Lipschitz statement is **open** |
| Incomplete markets, different beliefs and risk aversion | 767 (no common kernel), 784 (what is shared) | **proved** |
| Step uniqueness without the monotone ratio | 765 (fails), 785 (slope bound, sharp) | **proved**; several states with increasing returns is **open** |
| Shocks: 746 on (0, R] for 1 ≤ R < 2; CRRA value iteration and verification; continuous shocks | 766, 768–771, 786 | **proved**; 746 for R ≥ 2 in general is **open** (771 covers undominated rates) |
| Active lemons resale; outside claimants as households; scrapping idle units; household floors; dispute costs; delayed claims; non-CRRA overlap existence | 764, 776, 777, 778, 781, 779, 782, 780 | **proved** |

Proved limits (results, not gaps) are collected in `docs/PROVED_LIMITS.md`.

## 2e. Stages 795–800 (v2.10): forward-looking formation valuation

| Area | Stages | Status |
|---|---|---|
| Forward-looking formation equilibrium: buyers price the whole payout stream (Brouwer fixed point); uniqueness given the value; pro-rata case without a fixed point | 795 | **proved**; needs the cost-demand condition at every value in the box |
| Fund floor without output in every state: recurrence of productive executed dates; least contribution `τ₀*` for the largest guaranteed floor | 796 | **proved**; recurrence is assumed |
| Expected fund floor under any shock law, including i.i.d. joint failure | 798 | **proved**; the probability `p` and integrability are assumed |
| Date-1 per-unit claim derived from 791's seeding (pro-rata fund shares) | 797 | **proved** |
| Later-date claims reduced to continuity of the 788 date map | 799 | **proved** |
| Reduced date equilibrium continuous in (reserve income, savings) and jointly in the primitives | 800 (parts 1–3, 5) | **proved** |
| Whole later-date fund-payout stream priced forward; fixed or state-dependent primitives | 800 (parts 4, 6) | **proved**, given continuous planner rules and coupon |
| One-unit issue claim priced forward; locally constant menu is constant | 800 (part 7) | **proved** |
| State-dependent evidence certificate | 800 (part 7) | **proved limit**: the gated path can jump (`cert_breaks`) |

## 2f. Stages 801–806 (v2.11): an endogenous fund constitution

| Area | Stages | Status |
|---|---|---|
| Payout share chosen: unique steady fund and convergence; feasible shares `[0, ρ*]`; `ρ*` unique payout maximiser; unanimous | 801 | **proved**; reserve target `T` supplied |
| Voluntary participation: pass-through of `S + D`; fair shares give at least the contribution; unfair claim shares make someone lose without a dividend | 802 | **proved**, steady state |
| Tranche bought by contract at a reserve-safe price; both conditions sharp; trade exists iff `v_s ≤ B₀ − T` | 803 | **proved** |
| Productive probability derived from production and evidence error rates; floor in primitives; test trade-off | 804 | **proved**, in expectation |
| Incentive-compatible claims (`v ≥ b/(b + k)`); least covering cap `κ*` | 805 | **proved**; risk-neutral members |
| One constitution meeting 801–805 at once; payout bound `I − E` attained; members and enterprise join | 806 | **proved**; not unique, not welfare-optimal |

## 2g. Stages 807–817 (v2.12): ownership against debt in an energy-to-compute fund

| Area | Stages | Status |
|---|---|---|
| Same shock: equal-value ownership share; worse shock enlarges debt default set and expected (public) shortfall; ownership never defaults | 807 | **proved**; revenue verifiable |
| Risk transfer: single crossing of debt and ownership payoffs; investor carries bad-state risk under ownership | 808 | **proved** |
| Supply-chain contagion iff upstream shortfall exceeds slack; no default anywhere under ownership | 809 | **proved**; acyclic chain |
| Foreign-currency debt: default iff the rate passes `R/Dx`; ownership free of the exchange rate | 810 | **proved**; rate exogenous |
| Collateral gap opens and persists iff `m < δ`; ownership share never has a gap | 811 | **proved**; deterministic obsolescence |
| Least retention `r* = δ̄/y` keeps capacity on every bounded path; debt above net yield exhausts capacity | 812 | **proved** |
| Net foreign exchange: state-by-state difference, equal expectation, least foreign share `β*` | 813 | **proved**; prices exogenous |
| Imported hardware: least share `(c/T)/m`, exact foreign-exchange condition | 814 | **proved**; constant prices |
| Energy allocation: limiting input, optimum exists, shadow-price certificate, exchange argument | 815 | **proved**; linear returns |
| Members choose the optimum unanimously; levered owner may risk-shift | 816 | **proved**; risk-neutral over value (state dominance otherwise) |
| Combined statement for one ownership fund, and the debt contrast | 817 | **proved**; no market clearing across funds |

## 2h. Stages 818–828 (v2.13): the constitution derived from stated primitives

| Area | Stages | Status |
|---|---|---|
| Least reserve `T*` and expected claims `E` from a finite loss law; Chebyshev tail bound | 818 | **proved**; one shock to a steady fund |
| Contributions chosen by households (log utility); fair return; joining beats storage | 819 | **proved**; no other second-date income |
| Dividend from profit maximisation; seller and fund valuations; Nash tranche price | 820 | **proved**; one fund patience, equal bargaining power |
| One evidence test sets verification, false-claim threshold, accepted claims, 804 floor | 821 | **proved**; linear test family |
| Stated welfare objective; the chosen test is best for every member | 822 | **proved**; objective stated, not derived |
| One theorem from primitives connecting 804, 805, 806 and 818–822; consistent `E` | 823 | **proved**; `C`, `T` a derived set; steady state |
| Best test for any continuous evidence technology | 824 | **proved**; no uniqueness |
| Fund valuation = least patient member's; unanimous tranche trade | 825 | **proved** |
| Repeated shocks: paid in full iff every run of excesses ≤ `T`; least reserve = largest run | 826 | **proved**; pathwise, no infinite-horizon probability |
| Other second-date income: self-fulfilling return exists | 827 | **proved**; no uniqueness |
| 817 restated: feasible allocation, `0 ≤ β* ≤ 1`, `0 ≤ r* ≤ 1` | 828 | **proved** |

## 2i. Stages 829–831 (v2.14): the companions and the energy fund inside the constitution

| Area | Stages | Status |
|---|---|---|
| Every claims path in `[0, Lmax]` paid at every date iff `C ≥ Lmax`; best payout at `C = Lmax`, reserve never drawn | 829 | **proved**; every-path criterion stated, not derived |
| 824, 825, 827 and 829 in one theorem with the 806 constitution | 830 | **proved**; `σ*` maximises net inflow, not shown welfare-best with other income; no uniqueness |
| Energy capacity (812 transition) feeds the constitution's dividend date by date; claims paid, capacity kept, no default | 831 | **proved**; `y`, `β`, `S` given; separate from 830 |
| 830 and 831 in one theorem; `y` from the optimal allocation, least foreign share, contributions at the return including the energy dividend | 832 | **proved**; primitives and the every-path criterion stated |

## 2j. Stages 833–837 (v2.16): uniqueness, several funds and the transition

| Area | Stages | Status |
|---|---|---|
| The 832 constitution's numbers (value, yield, foreign share, dividend, inflow, return, contributions) are unique; allocation and test need not be | 833 | **proved**; requires `S(1) > 0` |
| Several funds: explicit optimal split, funds compete for savings, returns fulfilled in every fund at once | 834 | **proved** (Brouwer); interior condition; inflows given; no uniqueness |
| Time-varying claims bound: cumulative-gap coverage, persistent gap fails, phase-in iff `k (L1 − L0) ≤ T`; date-by-date 806 constitution | 835 | **proved**; best phase-in length not derived |
| Step uniqueness with several states and increasing returns when `Σ_h k_h < 1` | 836 | **proved**; sufficient, not shown sharp |
| Forward fixed point unique under monotone strict sub-homogeneity, or (one state) antitonicity | 837 | **proved**; conditions not shown for the 788 cycle |

## 2k. Stages 838–840 (v2.16): a general dynamic economy

| Area | Stages | Status |
|---|---|---|
| Constitution across a change of primitives: new constitution exists (unique numbers), phase-in iff `k (L1 − L0) ≤ T`, ownership share never short, fixed claim short iff revenue below it | 838 | **proved**; phase-in length and switch date given |
| Dated goods (dates or event tree), several enterprises owned through shares, no debt: equilibrium exists and is Pareto efficient; dividends non-negative; energy values, energy prices and the real exchange rate derived; regime change with re-opened markets | 839 | **proved**; one budget per household (forward sales allowed); no uniqueness or stability |
| Budget at every date, ownership the only link between dates, funded capital calls: equilibrium exists with clearing at every date; owners solvent at every date | 840 | **proved**; efficiency not claimed; per-date normalisation a convention; enterprise objective a choice |

## 2l. Stages 841–845 (v2.17): the constitution as an equilibrium

| Area | Stages | Status |
|---|---|---|
| The energy fund as an enterprise of the 840 economy; its allocation is the 815 optimum at equilibrium prices; every enterprise calling capital has `R ≥ 1` and `(R − 1) S = n`; pro-rata funding; non-negative dividends; owners solvent at every date | 841 | **proved**; `S(R)` voluntary schedule, exact `Q`, evidence inflow and reserve not derived; no efficiency |
| Uniqueness under strict gross substitutes; price adjustment: distance non-increasing, excess demand → 0, limit points equilibria | 842 | **proved**; conditions on `z` supplied |
| Infinite horizon, budget at every date, discounted path optimality | 843 | **proved**; no goods carried across periods; no efficiency or uniqueness |
| Fiat money worthless in a finite horizon; cash-in-advance price level and nominal exchange rate unique; neutrality | 844 | **proved**; cash in advance supplied |
| Several-fund returns unique when `n_f L_f < m_f²` | 845 | **proved**; sufficient only |

## 2m. Stages 846–851 (v2.18): integrated ownership economy and resolved mathematical boundaries

| Area | Stages | Status |
|---|---|---|
| Simultaneous Kakutani equilibrium coupling voluntary household contributions to competing funds, enterprise production (including 815 energy fund), fund ownership acquisition, physical claims reserves, IC evidence payouts and date-by-date clearing under one endogenous `(p, v)`; strict-monotone exact clearing; concrete active 2-household CARA witness | 846 | **proved**; primitives, evidence curves and claim baskets supplied; no general uniqueness or efficiency |
| Ownership vs. fixed-claim debt at endogenous equilibrium revenues and equal expected payout (no ownership default, strict debt default under dispersion, opposite risk-aversion rankings); infinite-horizon integrated path with physical storage `Λ` and endogenous fund-ownership inheritance `μ ∈ [0, 1)`; First Welfare under aligned intertemporal shadow prices + concrete counterexample `ineffEconomy` where date-by-date budgets fail Pareto efficiency | 847 | **proved** (efficiency failure is a proved limit); no cross-period perfect foresight in dynamic path |
| Foreign investor required receipt `Q`, least foreign share `β* = Q/M` and `NetFX` at endogenous equilibrium revenues (numeraire and foreign-good units); strictly positive aggregate real spending, unique cash-in-advance price levels and nominal FX, neutrality, finite-horizon fiat worthlessness; exact `PFin` uniqueness under strict gross substitutes and Lyapunov stability | 848 | **proved**; cash-in-advance and gross substitutes supplied |
| Continuous non-Lipschitz Walrasian excess demand `zWave` on `Pε ⊂ Cap` (`Fin 2`) has no exact finite concave rationalisation on any convex consumption domain (`Set.univ` or `ℝ_+²`) | 849 | **proved limit**; closes the concave SMD problem with 763 and 783 |
| Stage 746 unbounded log rewards with random shocks for every finite `R ≥ 1` (including all `R ≥ 2`), fixed-interval `[0, 1]` reparameterisation of undominated rates, strict monotonicity of `VR`, strict Bellman failure of dominated rates, stationary optimal policy beating every well-posed history-dependent policy (`(1 − κ) W < 2`) | 850 | **proved**; `(1 − κ) W ≥ 2` remains ill-posed (762) |
| Sharpness of Stage 836's multi-state slope bound `Σ k_h < 1` for every `γ > 0, k > 1`; multi-state antitone forward fixed-point uniqueness under strict sub-inverse-homogeneity + continuum counterexample `Φ(v₁, v₂) = (1/v₂, 1/v₁)`; non-CRRA `LogPlusOverlap` state-wealth and active-price uniqueness under `RRA ≤ 1` | 851 | **proved** (bound sharpness and antitone boundary are proved limits); `LogPlusOverlap` for `RRA > 1` remains open |

## 2n. Stages 852–857 (v2.19): liquidity, risk sharing, entry, evidence, price of time and scale invariance

| Area | Stages | Status |
|---|---|---|
| Direct non-negative secondary equity trading `s i j ≥ 0` (no shorting, no debt) inside Stage 846; simultaneous equilibrium, individual rationality, strict-monotone exact clearing; endogenous First Welfare under spanning (`lw d > 0`) and interior equity, capitalized Pareto-efficient witness beating autarky for both households | 852 | **proved**; efficiency fails with inalienable future income and with incomplete state span (proved limits); primitives supplied |
| Default-free nonlinear sharing rules `0 ≤ φ d ≤ X d` on endogenous Stage 846 revenues `X d`; unbacked ceiling `min_d X d`; strict Pareto dominance over linear equity for both investor and operator when marginal-rate ratios differ (all heterogeneous CRRA pairs); funded physical-reserve floors to `inf_d (X d + B d)` with exact capacity-shortfall boundary | 853 | **proved** (ceiling and shortfall are proved limits); no removal of aggregate revenue risk |
| Convex decreasing-returns entry/scale technologies inside Stage 846; exact entry threshold `a * C < R`, unique optimal scale, selective-entry witness (one enterprise enters at `ret = 8`, one exits cleanly); discrete fixed-cost threshold | 854 | **proved**; competitive price-taking equilibrium can fail to exist under indivisible fixed costs (proved limit) |
| Stake-slashing and verified challenges (Stages 541–560) at Stage 846 equilibrium prices; derived quadratic verification curves; exact external-briber threshold `L.card * (R + S)`; unified equilibrium simultaneously challenger-profitable, truth-dominant, internal-side-payment-proof and external-bribe-proof | 855 | **proved**; unchallenged unanimous collusion persists for arbitrarily large stake, and bribery breaks attestation when false-claim value exceeds `k * (R_val + S_val)` (proved limits) |
| Theorems A–D: no riba contract and no shorting in Stage 846/852 equilibria (A); intertemporal own-rate `1 / lw d₁` derived from real equity returns with zero exogenous rate (B; Zarqa 1983, Mirakhor 1993, Khan 1986); no unique implied risk-free rate in incomplete equity-only markets, concrete differing household shadow rates (C); prepaid *salam* delivery restoring efficiency on Stage 847's `ineffEconomy`, with exact Arrow–Debreu equivalence for complete salam markets (D; El-Gamal 2006) | 856 | **proved**; an intertemporal price of time remains — it is derived from real returns, not eliminated |
| Stage 846 unit-weighted `val p` proved not invariant to per-date price rescaling; scale-covariant Drèze shareholder-MRS discount factors; exact per-date rescale invariance of Drèze enterprise valuation, fund objective/IC/reserve constraints and full sequential equilibria; Fisher separation under spanning; heterogeneous-MRS incomplete-market witness (Drèze 1974) | 857 | **proved**; shareholder unanimity fails outside spanning (proved limit) |

## 2o. Stages 858–870 (v2.20): certified and game-theoretic engines, and four closed boundaries

Stages 858–866 are Lean 4.35 ports of Apache-2.0 `PaperLib` engines (The PaperLib contributors; provenance in `NOTICE.md`), each with original ownership-equilibrium bridges. Stages 867–870 are original.

| Area | Stages | Status |
|---|---|---|
| Quadratic radii-polynomial contraction in Banach/`ℝⁿ`: certified equilibrium ball `p* ∈ closedBall p̄ r`, exact error bounds, local uniqueness, symmetry preservation, concrete irrational 2-state witness | 858 | **proved**; local to the certified ball only |
| Boyd–Wong `ϕ`-contraction fixed-point uniqueness (incl. non-Lipschitz) and monotone/cooperative orthant box convergence to fixed points from every start in the box | 859 | **proved**; monotone/cooperative structure needed |
| Supermodular competing-fund games: Topkis monotonicity, Knaster–Tarski least/greatest Nash equilibria without concavity, monotone comparative statics, exact potential games, simultaneous/alternating best-response convergence under uniqueness | 860 | **proved**; multiple equilibria form a complete lattice in general |
| Average-reward (`β = 1`) reserve control: span-seminorm contraction under one-step Doeblin minorization, geometric convergence to the average-cost optimality equation | 861 | **proved**; non-minorized oscillation counterexample (proved limit) |
| Rothschild–Stiglitz convex order for all concave utilities; log-optimal Kelly equity-only growth portfolio and supermartingale numeraire with no risk-free bond | 862 | **proved** in the stated adapted simplex setting |
| Cooperative core (nonempty under supermodular diversification), Shapley value, equitable/CBA allocations; 3-player majority empty-core limit | 863 | **proved** (empty core in the majority example is a proved limit) |
| VCG/pivot dominant-strategy project funding; Gale–Shapley stable matching of investors/funds to enterprises | 864 | **proved** for the stated quasilinear allocation settings |
| `α`-fair welfare unification (`α = 0, 1, ∞` endpoints) and envy-free/proportional division applied to ownership issuance | 865 | **proved**; indivisible EF1/MMS separation limits stated |
| Interest-free CFMM/CPMM secondary equity liquidity bounds; Aumann common-knowledge agreement theorem for common-prior attester verification | 866 | **proved**; agreement needs a common prior and common knowledge |
| Several-fund returns `R ≥ 1` unique unconditionally for every `n ≥ 0` and monotone in inflows; witness violating `n_f L_f < m_f²` with a unique equilibrium | 867 | **proved**; Stage 845's bound is sufficient, not necessary |
| Non-CRRA `LogPlusOverlap` with `RRA > 1`: explicit `C¹` ramp bonus, single-household Law of Demand fails (`29/6936 > 0`), symmetric 2-household economy with three distinct equilibria at `(1/2,1/2)`, `(2/3,1/3)`, `(1/3,2/3)` | 868 | **proved limit**; Stage 851's `RRA ≤ 1` boundary is exact |
| Cross-period perfect-foresight equilibrium over arbitrary finite horizons (storage `Λ` + ownership inheritance `μ`), unbounded households/enterprises; storage and equity Euler equations; backward no-bubble dividend valuation; stationary infinite-horizon equilibrium `v* = (β μ /(1 − β μ)) D` globally optimal among non-negative debt-free paths | 869 | **proved**; no general perfect-foresight uniqueness claimed |
| Heterogeneous CES `σ_i ≥ 1`: `Homog`, Walras and strict gross substitutes derived from maximisation, unlocking global `PFin` uniqueness; every `σ < 1` fails gross substitutes; `σ = 1/3` economy with three distinct normalised equilibria | 870 | **proved** (σ < 1 failure is a proved limit); CES scope only |

## 2p. Stages 872–877 (v2.21): produced capital, zero outside endowments and reproduction

All six modules are original. Stage 875 follows the Hawkins–Simon statement of arXiv:2412.13564 with independent proofs (see `NOTICE.md`).

| Area | Stages | Status |
|---|---|---|
| Perfect-foresight equilibrium with a general non-negative input-output matrix `A` (goods made from goods); Stage 869 as `A = diag γ` | 872 | **proved**; positive outside endowments assumed here |
| Pass-through fund (rates `τ i ∈ [0, 1)`, evidence shares `σ`, `∑ σ = 1`) in every date budget; funded wealth identity; balance at every date; existence | 873 | **proved**; no reserves across dates, rates fixed over time |
| Equilibrium with zero outside endowments at every date, under survival (some enterprise can produce every good at every date); `1/(n+1)` perturbation limit with a shrinking argument for household optimality | 874 | **proved**; enterprise capacity `Y` is a primitive; finite horizon |
| Hawkins–Simon equivalence; unique non-negative Leontief quantities and prices; productivity of the transpose | 875 | **proved** |
| Gross output for every non-negative demand; stationary reproduction path from one initial stock; ownership prices with residual return `π`; failure boundary (`q A ≥ q`, `q · c > 0`) | 876 | **proved**; no household optimisation in this module |
| 873–876 stated together for one technology `A` | 877 | **proved**; the equilibrium path is not proved to be the reproduction path (open) |

## 2q. Stages 878–881 (v2.22): stationary equilibrium, growth with a fund, reciprocal rules

| Area | Stages | Status |
|---|---|---|
| Infinite-horizon households (log utility over a basket, fixed labour, ownership shares); with `β (1 + π) = 1` the reproduction path of 876 is an equilibrium; markets clear at every date; stationary plans beat every feasible debt-free path; failure side | 878 | **proved**; no convergence from 874; `π` tied to patience |
| Balanced growth at a positive rate from a productive `A`; exact failure boundary | 879 | **proved**; largest rate not computed |
| Growing equilibrium with labour growth `γ` and `β (1 + π) = 1 + γ`; a fund owns the share `φ` of capital and carries it as a reserve across dates; markets and the reserve balance at every date; growing plans beat every feasible debt-free path | 880 | **proved**; growth rate given; no convergence from 874 |
| Issuance rule as a state that responds to concentration: the reciprocal rule settles within the band and pro rata; no fixed rule does both; exact macro rule iff macro-equal states have macro-equal successors; Herfindahl index not exact when patience differs | 881 | **proved**; one threshold rule; no prices in the issuance step |

## 2r. Stage 882 (v2.23): shares as a distribution, saving from patience, a vote on the rule

| Area | Stages | Status |
|---|---|---|
| Shares on the simplex with `n = card I`; issuance keeps the simplex | 882 | **proved** |
| Saving rate equals patience (optimal log saver); shares move by `β_h s_h / Σ β_k s_k`; less patient shares tend to zero under pro rata compounding; an equal part floors every share | 882 | **proved**; patience and return given; joint path with issuance not solved |
| Pairwise majority vote on the issuance mix: most mixed or pure pro rata wins by weight below versus above the mean; the voted rule never changes (per head or share-weighted); example where the two weightings disagree | 882 | **proved**; myopic voters; no agenda or strategic voting |

## 2s. Stages 883–906 (v2.24): votes ahead, priced issuance, the joint path, transfers and rank

| Area | Stages | Status |
|---|---|---|
| Forward-looking voters pick constant plans; strategic voting today gains nothing under any later rule; share-weighted votes also never change | 883, 890, 891 | **proved**; no coalitions or share transfers outside issuance |
| Priced issuance: unique clearing price, transfers sum to zero, fair-sale neutrality at λ=1; price-taking bidders buy positively only at the no-arbitrage price p*, where holders' loss equals the grant's value | 884, 887 | **proved**; price-taking bidders; no market power or uncertainty |
| Joint saving-and-issuance path with grants as wealth (unconstrained saving step); two households: one resting share reached from every start, geometric rate bound; any number with equal patience: unique resting distribution (equal shares), reached geometrically | 885, 888, 892, 893 | **proved** in the stated cases; unequal patience with ≥3 households open; rate bound not sharp |
| Finite horizons at stationary prices: plans converge, gap exact and geometric in dates remaining, both gaps tend to zero | 886, 889, 902 | **proved** at Stage 878 prices only; no finite-horizon clearing price sequence |
| Limited cash: price min(p*, C/(λγ)); shortfall is an exact zero-sum transfer split by cash shares, linear in cash with exact ceiling; exact interest-free credit B* restores p* | 894, 895, 896, 899, 900 | **proved**; price-taking bidders; credit supply and interest not modelled |
| Rank order and changing rules: weak/strict rank by patience and wealth preserved (also under date-varying rules); varying rules below λ̄<1 converge under equal patience with saving | 897, 898, 901, 905, 906 | **proved**; nothing when the richer household is less patient; unequal-patience convergence under varying rules open |
| No grant vs any grant: λ=1 drives a less patient share to zero at least geometrically; every λ<1 keeps every share above (1−λ)γ/n/(1+γ) from date 1 | 903, 904 | **proved**; where shares settle with unequal patience and ≥3 households not claimed |

## 2t. Stages 907–918 (v2.25): saving with no borrowing, and the ownership it produces

| Area | Stages | Status |
|---|---|---|
| Euler-inequality optimality test with `a_t ≥ 0`; consuming the grant is optimal when grants grow at least at `β R` (or at `γ` with `β R ≤ 1 + γ`); an explicit one-date spend-down plan is optimal | 907, 913, 915 | **proved**; spend-down longer than one date open |
| Stationary state: a capital holder needs `β R = 1`; the most patient household holds all capital, the others consume their grants, each plan optimal; the return set by production `A K^α` with a unique stock `K*` | 908, 916, 917 | **proved**; ties at top patience and convergence from other wealth open; grants given |
| Share path under any saving fractions keeps the floor; with one saver it is constant from date 1, non-savers exactly on the floor; joined with the optimal plans | 909, 910 | **proved**; several savers with different patience open |
| Unconstrained resting point unique for any number and any patience, closed form; equal exactly when patience is equal; strictly ordered by patience | 911, 912 | **proved**; convergence with unequal patience and three or more households open |
| The limit strictly lowers non-savers' shares to the floor; the holder's welfare strictly above a hand-to-mouth household's at the same patience | 914, 918 | **proved** |

## 2u. Stages 919–942 (v2.26): wages, depreciation, the closed loop, ties and convergence

| Area | Stages | Status |
|---|---|---|
| Grants equal to wage shares from `A K^α`; Euler exhaustion; the no-borrowing stationary state holds and resources clear; also with unequal labour | 921, 925 | **proved** at the stationary state; labour supply given |
| Depreciation `δ ≥ 0` (economic reading `δ ≤ 1`): unique stock `K*_δ` with `β R = 1`, falling in `δ`; consumption `= Y - δK` | 922, 923 | **proved** |
| Closed loop: production, wages as grants, optimal plans, ownership path, consumption and exact replacement of worn capital in one statement | 927 | **proved** at the stationary state; accounting off it open |
| Only the most patient hold capital in a stationary state; two holders tie | 924 | **proved** for stationary states |
| Ties: any capital split is stationary; continuum of resting ownership, distinct for distinct splits | 919, 930 | **proved**; link from a capital split to an ownership split not proved |
| Tied savers with equal saving fractions: gap shrinks by `ρ < 1` per date from any start, every tied share tends to the same limit, others on the floor from date one; no convergence when `λ = 1` | 939–942 | **proved** for this class of paths; unequal fractions open |
| Longer spend-down plans optimal, first consumption from the budget; the one-date range in closed form | 920, 926 | **proved**; that the ranges cover all wealth not proved |
| Factor shares, issuance levers, labour-weighted issuance, large-economy limits; patience and productivity raise wages; capital-output ratio; stock below the golden rule; investment rate below `α` | 928, 929, 931–938 | **proved**; golden-rule consumption maximum not proved |

## 2v. Stages 943–962 (v2.27): transition paths, chosen labour, and which tie split

| Area | Stages | Status |
|---|---|---|
| Resources balance at every date from any holdings and saving choices; closed loop with unequal given labour at the stationary state | 943, 944 | **proved**; optimality and consumption sign are the household problem (943); labour given (944) |
| Full-depreciation transition: αβ path converges from any start, Euler + transversality, optimal horizon-by-horizon and in value; decentralised with wages; workers may want to save off the stationary state | 945–950, 959 | **proved** for the planner path and its one-holder decentralisation; several saving households along a transition open |
| Partial depreciation with a fixed saving share: rest stock, monotone convergence from any start; α is the golden saving share; the optimal δ=1 path is the fixed-share αβ path | 951, 952, 959, 960 | **proved** for fixed shares; the optimal δ<1 policy is open |
| Labour chosen: interior optimum, corner at zero, income effect; wage-only hours independent of the wage (given weights derived); stationary holder works less, or not at all at low wages | 953, 954, 957, 958 | **proved** at given wage and non-labour income; joint hours–wages–ownership fixed point open |
| Unequal saving fractions: closed form and takeover by the most frugal under λ=1; two savers with an equal part: steady split exists in [1/2, 1), strict above 1/2 if strictly more frugal, and is unique | 955, 956, 961, 962 | **proved**; convergence to the split from any start and more than two savers open |

## 2w. Stages 963–983 (v2.28): many savers, the joint labour equilibrium, and Ramsey optimality

| Area | Stages | Status |
|---|---|---|
| Two-saver convergence: share map increasing, path monotone in [0,1], reaches the unique split from any start; frugal limit in (1/2, 1) | 963, 964 | **proved**; no convergence rate |
| Many savers at fixed saving fractions: stationary split reduces to F(M)=1, exists, unique; ordered by saving fraction with floor; equal iff saving equal; common-shock invariance; ceiling below 1 and mass bounds | 967–973 | **proved** for the stationary split; convergence from any start for n>2 open; no closed-form split in the fractions alone |
| Chosen labour solved jointly at the stationary state: total-labour fixed point interior/corner, hours responses, CRS scale and exhaustion, joint solution with exact resources accounting, deep-parameter work threshold, uniqueness | 965, 966, 974–978 | **proved** at the stationary state, with wage-only households' total hours `L_w` given; approach to it and the off-stationary loop open |
| Ramsey with partial depreciation: resources concave in capital, Euler+transversality sufficiency, patient stock optimal from its own start, patient stock below golden-rule stock, consumption direction iff vs K* | 979–983 | **proved** sufficiency, stationary optimality and direction; existence/convergence of an optimal path from K0≠k* at δ<1 open |

## 2x. Stages 984–1039 (v2.29): the integrated productive-ownership economy

Labels are those of the stage notes. All 58 modules compile in the release build with 0 errors, 0 warnings
and standard axioms only; their audit logs are in `evidence/axioms/`.

| Area | Stages | Status |
|---|---|---|
| Many-saver map: positive matrix then rescaling, simplex invariant, unique fixed point is the 967–969 split | 984, 985 | **proved** |
| Many savers converge: Lyapunov ratio, local stability, convergence from every start at a geometric rate; rate between `θ` and `θ κ_max/κ_min` | 986–988, 990 | **proved**; exact asymptotic rate open |
| Where it fails: `γ = 0` or `λ = 1` gives several resting splits | 989 | **proved**, boundary B01, B02 |
| Changing saving fractions forget the start; log rule `κ = β` converges, ordered by patience; tied savers go to an equal split; possible = reachable = resting splits | 991–994 | **proved**; convergence of each path with moving fractions, unequal tied fractions open |
| Finite-horizon Ramsey optimum: existence, bounded capital and infinite optimum for bounded utility, interior Euler necessity, uniqueness | 995–998 | **proved**; log utility not covered |
| Monotone policies converge from either side; only interior Euler limit is `K*_δ` | 999 | PARTIAL; optimal policy for `δ < 1` open |
| Comparative statics and speed; limits of `K*_δ`; `δ = 1` reproves 945–950 | 1000, 1001 | 1000: PROVED for `δ = 1`, OPEN for `δ < 1`, `α` effect NEGATIVE without a condition (B04); 1001: PROVED (B05, B06) |
| Decentralisation through ownership, wages and the rent | 1002 | PROVED for one representative household |
| Hours for every type, aggregate supply, factor prices, one clearing labour level for given capital | 1003–1006 | **proved**; existence with no wage-only type open |
| Corners and comparative statics in capital; joint `(K, L)` transition | 1007, 1008 | PROVED (incomes given; constant saving share) |
| Convergence to the 974–978 state exactly when `s = s*`; 978 corner solved | 1009 | PARTIAL; failures B07–B09; moving holder income and optimal saving open |
| Household state; hours and saving sufficiency | 1010, 1011 | 1010 PROVED; 1011 PARTIAL (finite-horizon necessity only) |
| Enterprise investment financed by issuing units at value; `λ = 1` financing is transfer-free, the equal grant is a transfer | 1012, 1013 | PROVED; `δ = 1` breaks financing (B10) |
| Finite-horizon integrated equilibrium; stationary equilibrium | 1014, 1015 | 1014 PARTIAL; 1015 PROVED; constant `s`, given `κ_i`, `m_i` |
| Global convergence of the integrated path, with a moving issuance rate | 1016 | PARTIAL: convergence PROVED for constant `s`, given `κ_i > 0`, `λ < 1`, `0 < δ < 1`, given `m_i`; failures NEGATIVE (B11–B15); optimal saving OPEN |
| Distribution, floor and ceiling; representative welfare | 1017 | PARTIAL; many-household welfare open |
| Derived output in 874; bridge to 876 reproduction iff `s < 1` | 1018, 1019 | 1018 PROVED; 1019 PARTIAL (874 path as reproduction path open) |
| Horizon-`T` equilibria converge (product topology); Bellman value and policy for bounded utility | 1020, 1020 supplement | PROVED; not uniform in `t` (B16) |
| Infinite-horizon equilibrium with endogenous labour; principle of optimality and unique continuous policy | 1021, 1021 supplement | 1021 PARTIAL (optimal saving OPEN); supplement PROVED, PARTIAL for the 1021 goal |
| Balanced growth at the exogenous rate `g`; failure boundaries | 1022, 1023 | 1022 PARTIAL (endogenous growth OPEN, NEGATIVE for this technology, B17); 1023 PROVED, NEGATIVE results (B18–B24) |
| Canonical economy; main existence; decentralisation and welfare | 1024–1026 | 1024 PROVED (definitions); 1025, 1026 PARTIAL |
| Domain atlas: uniqueness, stability, signed comparative statics on `λ < 1` | 1027 | PROVED; boundaries NEGATIVE (B25–B27) |
| End-to-end theorem `productive_ownership` (ten components) | 1028 | PARTIAL: every component PROVED for the economy of 1024 with `λ < 1`; saving share, fractions and incomes given. Core scope frozen |
| Repeated contributions; secondary trading; strategic issuance | 1029–1031 | PROVED; forward-looking contributions OPEN; B28–B31 |
| Interest-free funding against ownership finance; reserves with exit | 1032, 1033 | PROVED; B32–B39 |
| CRRA saving with overlap; Stone-Geary complements; forward valuation | 1034–1036 | PROVED; boundaries NEGATIVE (B40–B47, B52) |
| Fiat money outside OLG; non-stationary equilibria | 1037, 1038 | 1037 NEGATIVE (proved) without frictions, PARTIAL with a supplied service flow (B48–B51); 1038 PROVED (A, C), PARTIAL (B) |
| Boundary atlas B01–B52 | 1039 | PROVED (by import); PARTIAL relative to a complete atlas |

## 2y. Stages 1040–1119 (v2.30): around the core, and the given parts chosen

Labels are those of the stage notes. All 77 modules compile in the release build with 0 errors, 0 warnings
and standard axioms only; their audit logs are in `evidence/axioms/`.

| Area | Stages | Status |
|---|---|---|
| Stochastic economics: kernels, shocks, beliefs, incomplete and contingent markets, risk welfare, boundaries | 1040–1049 | PROVED; 1042, 1046, 1047 PARTIAL (1047 existence closed by 1110) |
| Evidence and trust | 1050–1059 | PROVED; 1059 PARTIAL |
| ESC finance: events, admission, recognition, rights, contracts, claims, finality, the transition theorem | 1060–1069 | PROVED; 1069 PARTIAL for the roadmap goal; recognition is not truth |
| Productive networks | 1070–1079 | PROVED; 1079 PARTIAL (`π`, `w` given) |
| Governance | 1080–1089 | PROVED; 1089 PARTIAL (conjunction) |
| Verification tools and atlas (1095, 1096, 1098 outside Lean) | 1090–1094, 1097, 1099 | PROVED; 1094 NEGATIVE for a single best rule; 1097 two functions only; 1099 atlas of 22 NEGATIVE boundaries |
| ESC in the productive economy | 1100–1105 | PROVED; 1105 PARTIAL (settled amount assumed equal to investment) |
| Saving and dividends in hours at the stationary state; reproduction path at `s*` | 1106, 1107, 1109 | PROVED (stationary state); 1109 PARTIAL |
| Stochastic production; stationary laws; optimal saving under shocks | 1108, 1110, 1118 | 1108 PARTIAL; 1110, 1118 PROVED (`δ = 1`, log) |
| CRRA households | 1111–1115 | PROVED; 1112 PARTIAL, closed by 1114 |
| Owners' saving along the transition; decentralisation with any concave utility | 1116, 1117, 1119 | 1116 PROVED; 1117 PARTIAL with a NEGATIVE part; 1119 PARTIAL |

## 3. Alternative rules and counterexamples

* **Control rules (406).** Share voting can concentrate full control in one household; capped voting bounds each weight; equal voting ignores ownership.

* **Limited vs unlimited liability (402).** Under limited liability the cycle runs for
  every loss. Under unlimited liability there are admissible data where it stops.
* **Reserve size (399/404).** The reserve absorbs the first B of loss. Owner loss is
  `max(L − B, 0)` capped at output, so a larger reserve weakly lowers owner loss.
* **Pool funded vs underfunded (401).** A fully funded pool means zero owner loss.
  Otherwise payment is proportional, and owner loss equals the pool's unmet claims exactly.
* **Exact trace (423).** Three households, two enterprises. Date 1 normal (distributions
  10, 11, 9). Date 2: workshop loss 14 = reserve 4 + pool 6 + owners 4; distributions 10, 9, 7
  (total 26 = units × net). Half is reinvested in a new farm issue (proceeds 13; farm shares
  1/2, 3/10, 1/5 → 5/11, 7/22, 5/22). Date 3: a loss of 30 gives net −1 per unit, the case
  where limited liability (402) is needed.
* **Returns vs turnover (422).** Equal per-unit returns keep shares fixed; differing returns
  concentrate without bound; turnover by a contribution profile bounds concentration.

## 4. What this does **not** show

* It does not show that debt is unnecessary in general, or that risk-free portfolios
  cannot exist. The models use equity-like claims with supplied payoffs. Nothing here
  excludes other contracts from other economies.
* Mathematical consistency gives no legal, Shariah or social legitimacy. Those require
  scholars, courts and the people affected.
* The evidence predicates being true in the world is not proved. The software takes
  them as inputs.
* Who bears a write-off is a real cost to counterparties. The models state it and do
  not make it disappear.

## 5. Still open in the mathematics

* Gross complements across issues (CES with σ < 1): existence proved in 446; uniqueness for every σ > 0 proved in 471, and at σ = 0 (perfect complements) uniqueness fails (471 example). Non-CES complements are not covered.
* State-contingent payoffs inside the multi-issue equilibrium (414): 453 covers one-state-per-issue
  payoffs with log households; 477 CRRA households (exists, unique); 478 heterogeneous γ and beliefs
  (exists; unique when every γ_h ≤ 1); 480 the log household problem with overlapping payoffs.
  Uniqueness for any γ_h > 0 and any σ_h > 0: 482. Overlapping payoffs, log households: prices and
  state wealth unique (483); existence under common beliefs (489) and under heterogeneous beliefs with
  project selection (490). Open: non-log utility with overlap.
* Long-run holdings feedback: under pure pro-rata payout, p > 2 equalises (474), p = 2 freezes (462),
  1 < p < 2 concentrates on the initial leaders (481); risk aversion of any strength v > 0 equalises (473 for v ≤ κ, 484 for all v).
  Any lam > 0 equalises under 476/479 conditions. Power costs with r > 1 in 479's open region
  can fail to equalise (485). The exact equalisation boundary is proved in 587–593. Open: rates beyond 475. Trade responding to own holdings: 486 (bounded and linear rules; rebalancing equalises, strong momentum persists); trade rules derived from optimisation remain open.
* Contributions responding to the distribution rule over many cycles. 442 covers the one-shot
  linear-cost case: the incentive and deconcentration trade-off in `lam`; 452 the convex-cost
  case (continuous under-provision in proportion α); 454 mean-variance risk aversion (pro rata
  can lower contribution when risk aversion is high). Contributions that feed later-period
  ownership: 455 (constant contributions; shares converge to contribution shares). 458 holdings-
  dependent (linear) contributions, where endowments persist. 459 market-priced issuance
  with a given price path. 470 sets issue prices jointly with contributions at value per unit (endowments wash out if existing value does not grow on its own, persist if it does); other price-setting rules and nonlinear dependence remain open. 441 bounds
  convergence under bounded secondary trade; 472 shows exact convergence holds if and only if trade vanishes, and constant trade leaves a permanent offset.
* Welfare effects of distribution rules that change future resources through reinvestment:
  456 gives the one-cycle effect (alignment of shares with reinvestment productivity) and a
  trade-off example; rule-dependent productivities (460, 461) and infinite-horizon welfare with feedback (462, 469) are now proved for the quadratic model.
  451 bounds discounted expected welfare for given resources; 450 is one-date.

* Closed in v2.16: price formation for energy uses and the real exchange rate, and market clearing across several
  enterprises and energy uses (839); budgets at every date (840).
* Closed in v2.17 (in the senses stated in §2l): the 832 constitution inside the 840 equilibrium, in part (841);
  uniqueness, stability and convergence under gross substitutes (842); an infinite horizon with date budgets (843);
  money and nominal exchange rates (844); uniqueness of the several-fund returns under a small-inflow condition (845).
* Closed in v2.18 (in the senses stated in §2m): voluntary contributions, competing funds, physical reserves and evidence payouts inside the sequential equilibrium (846); ownership vs. debt at endogenous revenues, cross-period physical storage + ownership inheritance in an infinite horizon, and the Pareto-efficiency boundary of date-by-date budgets (847); foreign investor receipt `Q`, nominal FX and exact `PFin` gross-substitutes uniqueness inside the integrated economy (848); exact concave SMD for non-Lipschitz demand settled negatively (849); Stage 746 unbounded log rewards for all `R ≥ 1` (850); sharpness of Stage 836's multi-state step bound, multi-state antitone forward uniqueness + boundary counterexample, and non-CRRA `LogPlusOverlap` uniqueness under `RRA ≤ 1` (851).
* Closed in v2.19 (in the senses stated in §2n): secondary ownership liquidity inside the integrated equilibrium with its exact efficiency boundary (852); default-free nonlinear risk sharing on endogenous revenues with reserve floors (853); endogenous entry, exit and scale, with competitive non-existence under fixed costs (854); adversarial evidence and attester collusion at equilibrium prices with the exact bribery threshold (855); the price of time derived from real ownership returns, no unique implied risk-free rate in incomplete equity-only markets, and salam efficiency/equivalence (856); exact per-date rescale invariance under Drèze shareholder-MRS valuation (857).
* Closed in v2.20 (in the senses stated in §2o): certified equilibrium computation in `ℝⁿ` (858); nonlinear-contraction and monotone box convergence (859); supermodular competing funds and potential games (860); undiscounted average-reward reserve control under minorization (861); convex order and Kelly equity-only growth (862); cooperative core/Shapley fund allocations (863); strategy-proof VCG funding and stable matching (864); α-fair distribution (865); interest-free AMM liquidity and attester agreement (866); necessity of Stage 845's condition settled negatively — several-fund uniqueness is unconditional (867); `LogPlusOverlap` uniqueness for `RRA > 1` settled negatively — the `RRA ≤ 1` boundary is sharp with three equilibria beyond it (868); cross-period perfect-foresight dynamics with storage and ownership inheritance (869); gross substitutes derived from heterogeneous CES preferences exactly for `σ ≥ 1`, failing for every `σ < 1` (870).
* Closed in v2.21 (in the senses stated in §2p): produced capital through a general input-output technology (872); a balanced pass-through fund inside every date budget (873); equilibrium with zero outside endowments under survival (874); Hawkins–Simon productivity (875); stationary reproduction with residual ownership prices and its failure boundary (876); the joined statement (877).
* Closed in v2.22 (in the senses stated in §2q): the reproduction path as an infinite-horizon stationary ownership equilibrium (878); balanced growth at a positive rate (879); balanced growth as an equilibrium, with fund reserves carried across dates and fund ownership of enterprises (880); issuance rules that respond to the distribution they create (881).
* Closed in v2.23 (in the senses stated in §2r): shares as a distribution, saving rates derived from patience, and a modelled myopic vote over the issuance rule (882). The vote never switches rules.
* Closed in v2.24 (in the senses stated in §2s): forward-looking and strategic votes (883, 890, 891); priced issuance and the no-arbitrage price (884, 887); the joint saving-and-issuance path with the unconstrained saving step, for two households and for any number with equal patience (885, 888, 892, 893); finite-horizon convergence with exact gaps at stationary prices (886, 889, 902); the cash-shortfall transfer exactly, and the exact interest-free credit that closes it (894–896, 899, 900); rank order under fixed and changing rules (897, 898, 901, 905, 906); and the grant contrast, no grant versus any grant (903, 904).
* Closed in v2.25 (in the senses stated in §2t): saving derived with the no-borrowing limit imposed (907, 913, 915); the stationary state with the most patient household holding all capital, with the return from production (908, 916, 917); the ownership path from these constrained choices and how the limit lowers non-savers' shares (909, 910, 918); uniqueness of the unconstrained resting point for any number of households and any patience (911, 912); welfare in the stationary state (914). "The joint path" in v2.24 refers to the unconstrained saving step.
* Open after v2.25: convergence of the unconstrained joint path with unequal patience and three or more households; under no borrowing, ties at top patience, several savers, spend-down plans longer than one date and convergence from arbitrary wealth; grants as wages from production.
* Closed in v2.26 (in the senses stated in §2u): grants as wages from production (921, 925); depreciation (922, 923); the closed loop at the stationary state (927); several savers in a stationary state must tie, and ties leave a continuum (919, 924, 930); convergence of tied savers' shares when they save the same fraction (939–942); longer spend-down plans (920, 926).
* Closed in v2.27 (in the senses stated in §2v): resource accounting at every date from any holdings (943) and the closed loop with unequal given labour (944); the optimal full-depreciation transition path from any start, decentralised with wages (945–950, 959); fixed-share convergence under partial depreciation and the golden saving share (951, 952, 960); labour chosen by households, with holders working less (953–958); and which tie split is reached under unequal saving fractions, pro-rata takeover and the unique two-saver steady split (955, 956, 961, 962).
* Closed in v2.28 (in the senses stated in §2w): convergence of the two-saver share path to the unique split from any start (963, 964); existence, uniqueness and order of the many-saver stationary split at fixed saving fractions, with common-shock invariance and share/mass bounds (967–973); the joint stationary state with chosen labour solved and unique, with deep-parameter hours thresholds (965, 966, 974–978); and Ramsey optimality with partial depreciation: sufficiency of Euler plus transversality, stationary optimality, below-golden patient stock, and the consumption direction field (979–983).
* Closed in v2.29 (in the senses stated in §2x): convergence of the many-saver share path from any start with rates (984–994); finite-horizon Ramsey optimum, uniqueness and interior Euler necessity, and decentralisation for one household (995–1002); labour at every date and convergence to the joint stationary state for a constant saving share (1003–1009); the integrated economy with issuance financing, a unique stationary equilibrium and global convergence for the stated economy (1010–1017); derived capacity in 874, finite-to-infinite horizon limits and balanced growth at an exogenous rate (1018–1023); the end-to-end theorem (1024–1028, PARTIAL); and the extensions 1029–1039. "Y derived from A and labour inside 874" is closed for a given capital path (1018); positive value of fiat money outside OLG is settled negatively without frictions (1037).
* Closed in v2.30 (in the senses stated in §2y): stationary laws for every finite kernel (1110); saving and dividends in hours at the stationary state (1106, 1107); CRRA tree optimality for `γ ≠ 1` and the CRRA retention loop (1114, 1115); optimal saving under shocks for `δ = 1` and log utility (1118); owners' saving along the transition (1116, 1117, PARTIAL); decentralisation with any concave utility given Euler supergradients (1119, PARTIAL).
* Open after v2.30: one dynamic equilibrium joining ESC claims, production, household choice and governance; the settled amount from market clearing (1105); `κ_i` at the Euler equality; network prices from households' choices (1079); `δ < 1` under shocks (1108); Euler supergradients for the Class B optimum (1119); convergence of the owner path for `δ < 1` (1117).
* Open after v2.29: the fixed point that makes the saving share, the saving fractions and the hours incomes the outcome of households' problems at equilibrium prices; existence of an optimal plan and policy for log utility when `δ < 1`; dividend income in the hours decision; Pareto efficiency or any welfare ranking of the many-household equilibrium; the Stage 874 equilibrium as the reproduction path; endogenous growth (NEGATIVE for this technology); forward-looking contributions; strategic coalitions in issuance beyond captive and price-taking buyers.
* Open after v2.28: the optimal path from `K_0 ≠ K*_δ` when `δ < 1` (existence and convergence; sufficiency 980 and stationary optimality 981 only); convergence of the many-saver stationary path from any start for more than two savers, and convergence rates; the transition with chosen labour to the joint stationary state, and several saving households along a Ramsey transition; convergence of the joint path with unequal patience and three or more households; convergence of the finite-horizon equilibrium (874) to the stationary state at clearing prices; strategic coalitions and market power in priced issuance; interest-bearing credit and who supplies credit; Y derived from A and labour inside 874.
* Open after v2.24: convergence of the finite-horizon produced-capital equilibrium (874) to the stationary state (878) at clearing prices (household plans at stationary prices converge, 886/889/902); uniqueness and convergence of the joint path with unequal patience and three or more households, fixed or changing rule; positive valuation of unbacked fiat money in an infinite horizon outside OLG (Stages 369–385); uniqueness of the forward fixed point (795) outside contraction, monotone sub-homogeneity, and antitone strict sub-inverse-homogeneity; general perfect-foresight uniqueness and non-stationary infinite-horizon existence for arbitrary non-additive preferences; gross substitutes beyond the CES `σ ≥ 1` class; and the multi-cycle holdings/contribution questions noted earlier in this section.
## 6. What is still required to implement and validate in the real world

* **Authority:** an identity and authorization adapter whose correctness is checked
  independently. 428 takes `auth` and signer sets as given.
* **Attesters:** evidence that fewer than `k` authorized attesters are dishonest, for example
  through independence, stake and audit (418). Without it, `certified_not_true` applies.
* **Assets and settlement:** asset existence and settlement must be verified off-chain, by
  custodians, registries and banks. The model only gates on the evidence they supply.
* **Calibration:** real data on output, losses, reserves and pool sizes. The theorems hold
  for any supplied data but say nothing about which data occur.
* **Legitimacy:** legal structuring, Shariah review and consent of the people affected. None
  of these follows from the proofs.
* **Implementation:** a software implementation shown to refine the Lean `step`, `gatedRun`
  and `replay`. The executable database is tested only (§2), not proved to refine the model.
