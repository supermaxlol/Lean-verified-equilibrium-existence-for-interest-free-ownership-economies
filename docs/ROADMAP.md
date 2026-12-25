# Remaining gaps and the claims they would enable

## Current position (25 December 2026; v2.37 released, main ahead of it)

Release v2.37 (main `336f3cfd`, stages to 2040 and the complete core) is tagged,
released and on Zenodo. Main has gone on since, to `49bf9c62` at the time of
writing, with 29 further modules beside the core: named stocks, unlike wear, a
shock to one stock, claim-part prices, firms that enter, leave and fail, idle
compute at yearly numbers, growth, unlike goods, families, newcomers, one economy
joining stocks, growth and families, labour and ballots by place, a lot on the
split, a charter chosen once, one dated rule change, pooled wages, levy and
reserve votes where hours move, an equal grant, an honest reader, who keeps what,
a start out of order, debts too large, missed payments, and a path from debt to
ownership. Each stands alone unless its header says it joins, and each carries
its named limit in `docs/PROGRAMME_STATUS.md`. No further tag, release or publish
is made by this page.

What is still open, in the programme's own counts: `docs/OLDER_GAPS.csv` lists
411 older gaps, 69 settled, 179 in part, 11 joined by later stages, 152 outside
proof (116 not settleable in Lean, 15 conditional on a hardness assumption, 20
mixed engineering, 1 settleable in principle). No partly row was closed by the
post-v2.37 modules; 68 were narrowed and 111 stand unchanged
(`docs/audit/OLDER_GAPS_REAUDIT_2026-12-25.md`). Capstones remain PARTIAL,
residual counts remain 0 closed-conditional, 2 NEGATIVE-bounded, 10 PARTIAL,
stages 1785-2040 keep their PARTIAL labels, and the fix-brief and hollow nine
remain OPEN. The next mathematics is the named limits themselves: a charter
chosen again at a later date, a floor under ownership that is foreseen, trade in
claim parts, fixed costs and a least size for firms, endless arrivals, unlike
age-wear, and the long-run share with wages and real risk.

Everything below this section is the roadmap as it stood on 14 December 2026
(v2.30) and earlier, kept as history. Where it disagrees with the position
above, the position above governs.

Historical roadmap head (v2.30 era), superseded for current status by `docs/PROGRAMME_STATUS.md`.

## Current position (14 December 2026; v2.30 released, Stages 1120–1146 unreleased)

Release v2.30: 961 Lean modules, 6,918 audited declarations, Stages up to 1119, Stage 871 unused.
This branch (`closure-1060`) adds Stages 1120–1146, unreleased: 988 Lean modules and 7,101
audited declarations in total, with 12 PROVED and 15 PARTIAL among the 27 new stages by
their stage notes' own labels. The OWRV library is linked as a pinned dependency (Stage
1139), not copied. Stage 1146, a one-period computational ownership equilibrium, is PARTIAL.
Core completion is Stage 1028, where
the scope of the end-to-end theorem is frozen; Stages 1029–1039 are extensions.
The 6 November roadmap below is kept as written. Since then, Stages 388–1146 have advanced several of its rows
(details and exact limits in `docs/INTEGRATION_STATUS.md` and `docs/stages/`):

| 6 November row | Now | Where |
|---|---|---|
| Multiple simultaneous primary issues | Joint multi-issue equilibrium exists; unique for log, CRRA and CES (σ > 0) households; fails at σ = 0 | 414, 415, 421, 446, 471, 477, 478, 482 |
| Endogenous technology and scale | Production chosen optimally at each date; joint same-date equilibrium with proceeds-funded production; capacity and effort chosen | 407, 408, 704, 714, 750 |
| Voluntary mutual protection | Contribution responses to the payout rule (linear, convex, risk-averse, holdings-dependent), protection pricing under moral hazard; contributions chosen cycle by cycle as best responses to current shares | 411, 417, 442, 452, 454, 458, 1029 |
| Dynamic protection and exit | Reserve fund in the state with income from a production tranche; fund floor pathwise under recurrence and in expectation under any shock law; dated dispute register; least reserve that pays claims and exits at net asset value, and the run below it | 787–798, 1033 |
| Dynamic incomplete markets | Event-tree equilibrium with incomplete markets for every risk aversion | 388, 390, 574–579 |
| Broader uniqueness domains | Path uniqueness for every issuance level and horizon; sharp step uniqueness slope bounds (one state `Σ k_h/(1+γ_h) < 1`, several states `Σ k_h < 1`); forward fixed point unique without a contraction under monotone sub-homogeneity or multi-state antitone strict sub-inverse-homogeneity; non-CRRA `LogPlusOverlap` uniqueness under `RRA ≤ 1` with the exact sharp boundary at `RRA = 1` (three equilibria beyond it); several-fund uniqueness unconditional (Stage 845 bound not necessary); cross-period perfect-foresight path with storage and ownership inheritance; strict gross substitutes derived from heterogeneous CES preferences exactly for `σ ≥ 1` | 573–586, 765, 785, 836, 837, 851, 867–870 |
| Distribution and governance | Welfare of payout rules; long-run ownership convergence or concentration by cost curvature; strategy-proof median retention vote | 432, 435, 462–486, 755, 757 |

The model now runs **formation → funding → production → reserve income → protection claims → distribution →
reinvestment**, and buyers at formation price the whole later payout stream (795–800).

### Ownership against debt in an energy-to-compute fund (807–817, v2.12)

v2.12 compares ownership and debt for the same project, under the four conditions the energy-to-compute setting
raises:

- **The same physical shock (807–810).** Under debt, a pointwise-worse shock enlarges the default set and raises the
  expected shortfall. The shortfall passes down a supply chain, and a currency depreciation alone can cause default.
  An ownership claim never exceeds revenue, so it has no default state under any shock, chain or exchange rate. 808
  states the price of this: the investor carries the risk in bad states.
- **Hardware obsolescence (811–812).** A collateral gap opens and persists exactly when obsolescence outpaces
  amortisation. Retaining `r* = δ̄ / y` of cash flow keeps capacity under every depreciation path below `δ̄`. Fixed
  debt service above the net yield exhausts capacity at a finite date.
- **The foreign-exchange condition (813–814).** Ownership sends out more foreign exchange in good states and less
  in bad ones. At equal expected value the expected contribution is the same. The least foreign share is
  `β* = Q / E[surplus]`, and the exact condition is given for imported hardware on its replacement cycle.
- **Competing energy uses (815–816).** An optimal allocation exists, and a shadow price of energy certifies it.
  Members paid in proportion to value agree on it unanimously. A levered owner can prefer a lower-value risky use.

817 states these results together. It does not add a market-clearing argument across funds.

### Endogenous fund constitution: first version done (801–806, v2.11)

v2.11 proves the steady-state version of the v2.10 target. The table records what is now chosen and what is still
supplied.

| Decision | Before v2.11 | Now (v2.11) | Still supplied or open |
|---|---|---|---|
| Fund contribution `τ` | Supplied rate (796: least contribution for the largest guaranteed floor) | Fair shares `ω = θ = τ/S` make joining voluntary (802) | The contributions `τ_h` themselves |
| Production tranche `g` | Assigned by rule | Bought at a price in `[v_s, B₀ − T]`, feasible iff `v_s ≤ B₀ − T` (803) | Dividend `D` and seller value `v_s` |
| Reserve payout `ρ` | Supplied rate | `ρ*` chosen unanimously under the reserve target (801); `ρ̂` in 806 | Reserve target `T` |
| Claims cap `κ` and loss rule | Specified rules | False claims unprofitable iff `v ≥ b/(b + k)`; least covering cap `κ*` (805); `κ̂` in 806 | Expected honest claims `E`; `v`, `b`, `k`; welfare-optimal loss rule |
| Productive reliability | Recurrence (796) or bound `p` (798) assumed | Expected floor from the production rate and test error rates (804) | The rates `π`, `α`, `β` are bounds |
| Future valuation | Forward equilibrium given the rules (795–800) | Unchanged | Forward equilibrium with the constitution chosen |

These are separate results on shared notation, not one integrated model. 806 imports 803 and 805 but not 804.
`constitution_exists` proves the combined steady-state identities and the participation condition. Incentive
compatibility (805) and enterprise acceptance (803) are companion theorems, and the reliability floor (804) is
proved on its own. No single model yet produces the `D` and `E` used in 806 from the probability in 804 and the
verification in 805.

### The constitution derived from stated primitives (818–828, v2.13)

The v2.12 milestone, in its steady-state form, is done. Each of its four steps is proved, and Stage 823 states them
in one theorem:

1. **`T` and `E` from the loss distribution (818).** `T* = max_ω (L(ω) − C)⁺` is the least reserve that pays every
   state; the expected claims paid are the mean of the accepted-claims law.
2. **Endogenous contributions (819).** Each household chooses `δ_h w_h/(1 + δ_h)`; joining beats storage.
3. **The production tranche (820).** The dividend comes from profit maximisation, the seller's valuation from its
   patience, and the price is the Nash bargaining price within the reserve cap.
4. **One evidence mechanism (821).** One test sets the error rates, verification, the false-claim threshold at the
   claimant's stake, the accepted claims and the 804 reliability floor.

Stage 822 states the welfare objective (utilitarian; the chosen test is also best for every member). Stages 824–827
relax, one at a time, the linear test family, the single fund patience, the one-shock setting and the absence of
other second-date income. Stage 828 tightens the 817 statement.

What remains chosen: `C` and `T` within the derived set (welfare-neutral in the steady state), and the welfare
objective. The main theorem is a steady state with one shock; it is not a dynamic general equilibrium.

### The companions and the energy fund inside the constitution (829–831, v2.14)

The v2.13 milestone is done in part:

- **Capacity and reserve (829).** Under the every-path criterion `C = Lmax` is derived and the reserve is never
  drawn; any smaller capacity needs a stated tolerance for unpaid paths (a primitive).
- **The companions inside one theorem (830).** 824, 825, 827 and 829 hold together with the 806 constitution.
- **The energy fund inside the constitution (831).** The project's capacity is the common state (812 transition);
  its home dividend is the constitution's productive inflow; claims are paid, capacity is kept and the project never
  defaults on every depreciation and claims path.

### One theorem (832, v2.15)

The v2.14 milestone's first three steps are done: Stage 832 derives the cash yield from the optimal energy allocation
and the least foreign share for the investor's required receipt, lets members choose contributions at the return
that includes the energy dividend, and states 830 and 831 as one theorem.

### Uniqueness, several funds and the transition (833–837, v2.16)

- **The constitution's numbers are unique (833).** Two unified constitutions from the same primitives have the same
  energy value, cash yield, foreign share, home dividend, evidence inflow, return and contributions. The energy
  allocation and the test themselves need not be unique (two proved examples); they only split equally good options.
- **Several funds (834).** Households split saving across finitely many funds; the optimal split is explicit, funds
  compete for savings, and returns that every fund pays out exactly at once exist (Brouwer).
- **A transition between steady states (835).** With a time-varying claims bound, capacity may lag the bound only as
  long as the cumulative gap stays within the reserve; a persistent gap defeats every finite reserve; moving from
  bound `L0` to `L1` can be phased in over `k` dates exactly when `k (L1 − L0) ≤ T`.
- **Step uniqueness with several states and increasing returns (836)** when `Σ_h k_h < 1`.
- **Forward fixed point unique without a contraction (837)** under monotonicity and strict sub-homogeneity, or with
  one state under antitonicity.

### A general dynamic economy (838–840, v2.16)

- **The constitution across a change of regime (838).** The new constitution exists with unique numbers; old claims
  are paid through a phase-in exactly when `k (L1 − L0) ≤ T`; an ownership share never falls short, a fixed claim
  does whenever revenue is below it.
- **Every price derived (839).** Arrow–Debreu on dated goods with several enterprises owned through shares, and no
  debt: equilibrium exists, is efficient, and pays every ownership claim. Energy prices, energy values per use, output
  prices and the real exchange rate are equilibrium prices. This closes price formation for energy uses and the
  exchange rate as relative prices (not nominal ones), and market clearing across several enterprises and energy uses.
- **A budget at every date (840).** No forward sales; ownership is the only link between dates; capital calls are
  funded. Equilibrium exists with clearing at every date. Efficiency is not claimed, and the price level of one date
  against another is a convention.

### The constitution as an equilibrium (841–845, v2.17)

- **841.** In the 840 economy with the energy fund as an enterprise, the 832 equation `(R − 1) S = n` and `R ≥ 1`
  are derived from equilibrium, with `S` the capital called and `n` the equilibrium value. The fund's per-unit
  energy values are equilibrium prices. Funding is pro rata, dividends are non-negative and owners are solvent at
  every date. Not derived: the voluntary `S(R)`, the investor's exact `Q`, the evidence inflow and reserve.
- **842.** Uniqueness under strict gross substitutes; convergence of price adjustment in the sense stated.
- **843.** An infinite horizon with date budgets.
- **844.** Money: fiat worthless in a finite horizon; cash-in-advance price levels and nominal exchange rates.
- **845.** Several-fund returns unique when `n_f L_f < m_f²`.

### Integrated ownership economy and mathematical boundaries (846–851, v2.18)

The v2.17 milestone and five of the remaining mathematical frontier items are now closed:

- **846 (`IntegratedOwnershipEconomy`).** Voluntary household contributions to competing funds, enterprise production
  (including the 815 energy fund), fund ownership acquisition, physical claims reserves, IC evidence payouts and
  date-by-date clearing hold in one simultaneous Kakutani equilibrium under `(p, v)`, with exact clearing under
  strict monotonicity and a concrete active 2-household CARA witness.
- **847 (`DynamicIntegratedEconomy`).** Ownership vs. debt at endogenous equilibrium revenues and equal expected
  payout (no ownership default, strict debt default under dispersion, opposite risk-aversion rankings); infinite-horizon
  integrated path carrying both physical storage (`Λ`) and endogenous fund-ownership inheritance (`μ ∈ [0, 1)`); and
  the sharp efficiency boundary (First Welfare under aligned intertemporal shadow prices, concrete counterexample
  `ineffEconomy` where date-by-date budgets fail Pareto efficiency).
- **848 (`IntegratedMonetaryFX`).** Foreign investor required receipt `Q`, least foreign share `β* = Q/M` and `NetFX`
  at endogenous revenues (numeraire and foreign-good units); strictly positive aggregate real spending, unique
  cash-in-advance price levels and nominal FX, neutrality, finite-horizon fiat worthlessness; exact `PFin` uniqueness
  under strict gross substitutes and Lyapunov stability.
- **849 (`ConcaveSMDImpossibility`).** **Resolved negatively (proved limit):** continuous non-Lipschitz Walrasian
  excess demand `zWave` on `Pε` (`Fin 2`) has no exact finite concave rationalisation on any convex consumption domain
  (`Set.univ` or `ℝ_+²`). Closes the concave SMD problem together with 763 and 783.
- **850 (`LogShockUnboundedR`).** **Resolved positively for every `R ≥ 1`:** closes Stage 746 for all `R ≥ 2` and
  both blockers in Stage 771 via `[0, 1]` reparameterisation of undominated rates and direct strict monotonicity of `VR`.
- **851 (`UniquenessBoundaries`).** Sharpness of Stage 836's multi-state bound `Σ k_h < 1` for every `γ > 0, k > 1`;
  multi-state antitone forward uniqueness under strict sub-inverse-homogeneity + continuum counterexample
  `Φ(v₁, v₂) = (1/v₂, 1/v₁)`; non-CRRA `LogPlusOverlap` state-wealth and active-price uniqueness under `RRA ≤ 1`.

### Ownership liquidity, risk sharing, entry, evidence, price of time and scale invariance (852–857, v2.19)

- **852 (`OwnershipLiquidityEfficiency`).** Direct secondary equity trading inside Stage 846: simultaneous
  equilibrium, exact clearing under strict monotonicity, endogenous First Welfare under spanning and
  interior holdings, and sharp proved failures with inalienable income and incomplete span.
- **853 (`RiskSharingContracts`).** Default-free nonlinear sharing on endogenous Stage 846 revenues:
  the `min_d X d` unbacked ceiling, strict Pareto dominance over linear equity for both sides when
  marginal-rate ratios differ, and funded reserve floors with the exact capacity boundary.
- **854 (`EndogenousEntryScale`).** Entry, exit and unique investment scale inside Stage 846 with a
  selective-entry witness; competitive equilibrium can fail to exist under indivisible fixed costs.
- **855 (`AdversarialEvidenceGE`).** Stake-slashing and verified challenges at Stage 846 prices: the exact
  external-briber threshold `L.card * (R + S)` and a unified collusion-proof equilibrium; unchallenged
  collusion and low-stake bribery remain proved limits.
- **856 (`PriceOfTimeAndRiba`).** Theorems A–D: no riba contract in equilibrium; the own-rate of time
  value derived from real equity returns (Zarqa 1983; Mirakhor 1993; Khan 1986); no unique implied
  risk-free rate in incomplete equity-only markets; prepaid *salam* delivery with the El-Gamal (2006)
  Arrow–Debreu equivalence boundary.
- **857 (`DrezeScaleInvariance`).** Stage 846's unit weights proved not rescale-invariant; Drèze
  shareholder-MRS valuation restores exact per-date rescale invariance for valuation, fund objectives
  and full sequential equilibria (Drèze 1974).

### Certified and game-theoretic engines, and four closed boundaries (858–870, v2.20)

Stages 858–866 port Apache-2.0 `PaperLib` engines to Lean 4.35 with ownership-equilibrium bridges
(provenance in `NOTICE.md`): radii-polynomial certified computation (858), Boyd–Wong and monotone box
convergence (859), supermodular fund competition (860), undiscounted average-reward control (861),
convex order and Kelly portfolios (862), cooperative core and Shapley allocations (863), VCG funding
and stable matching (864), `α`-fair distribution (865), and AMM liquidity with attester agreement (866).
Stages 867–870 are original and close the four remaining pure-mathematics rows:

- **867.** Stage 845's several-fund condition `n_f L_f < m_f²` is **not necessary**: several-fund returns
  are unique unconditionally for every `n ≥ 0`.
- **868.** `LogPlusOverlap` uniqueness under `RRA ≤ 1` (851) is **sharp**: for `RRA > 1` the Law of
  Demand fails and a concrete economy has three distinct equilibria.
- **869.** Cross-period perfect foresight combining physical storage and endogenous ownership
  inheritance over arbitrary finite horizons, with exact Euler equations, no-bubble valuation, and a
  stationary infinite-horizon equilibrium.
- **870.** Strict gross substitutes are **derived** from heterogeneous CES preferences exactly when
  every `σ_i ≥ 1`; for every `σ < 1` they fail, with a three-equilibrium `σ = 1/3` witness.

### Produced capital, zero outside endowments and reproduction (872–877, v2.21)

These stages build a self-reproducing ownership economy in four steps:

- **872.** Goods are made from goods through a general non-negative input-output matrix `A`, and a
  perfect-foresight equilibrium exists. Stage 869 is the case `A = diag γ`.
- **873.** A pass-through fund sits in every date budget and balances at every date.
- **874.** Outside endowments may be zero at every date, given survival.
- **875–876.** Productive `A` (Hawkins–Simon) gives a stationary reproduction path from one initial
  stock and ownership prices with a residual return; non-productive `A` gives no reproduction.
- **877.** All of these are stated together for one `A`.

### Stationary equilibrium, growth with a fund, reciprocal rules (878–881, v2.22)

- **878.** Over an infinite horizon, with `β (1 + π) = 1`, the reproduction path of 876 is an
  equilibrium: markets clear at every date and stationary plans beat every feasible debt-free path.
- **879.** A productive technology grows at some positive rate forever; the failure boundary is exact.
- **880.** With labour growing at `γ` and `β (1 + π) = 1 + γ`, an equilibrium grows forever while a
  fund owns part of the capital and carries it across dates as a reserve.
- **881.** An issuance rule that responds to concentration settles within the band and pro rata; no
  fixed rule does both; the concentration index is not an exact macro state when patience differs.

Next in this line: prove that the finite-horizon equilibrium of 874 converges to the stationary state
of 878 and to the growing path of 880.

### Voted ownership (882, v2.23)

- **882.** Shares are a distribution; saving rates come from patience; a myopic majority vote on the
  issuance mix picks the most mixed rule or pure pro rata and never switches.

Next in this line: solve the joint path with optimal saving and issuance at every date; let voters
look ahead; put prices in the issuance step.

### Joint path, priced issuance, transfers and rank (883–906, v2.24)

- **883–894.** Voters who look ahead still pick constant plans; strategic or share-weighted voting
  cannot steer later votes; issuance gets a price with a unique clearing and no-arbitrage price;
  saving and issuance are solved on one joint path (two households: one resting share reached from
  every start; equal patience: equal shares geometrically); finite-horizon gaps are exact.
- **895–900.** A cash shortfall is an exact zero-sum transfer, linear in cash; the exact
  interest-free credit line closes it.
- **897–906.** Rank order by patience and wealth is preserved, strictly when it starts strict,
  under fixed and under every-date-changing rules; without the equal grant a less patient share
  vanishes, with any equal grant nobody does.

Next in this line: uniqueness and convergence with unequal patience for three or more households
(fixed and changing rules); a finite-horizon clearing price sequence converging to the stationary
state; priced issuance with market power or strategic bidding; who supplies credit, at what risk.

### Saving with no borrowing (907–918, v2.25)

The v2.24 joint path used the unconstrained saving step. Here the limit `a_t ≥ 0` is imposed.

- **907, 913, 915.** Saving is derived: an Euler test proves optimality; consuming the grant is
  optimal when grants grow fast enough; extra wealth is spent down by an explicit one-date plan.
- **908, 916, 917.** In the stationary state the most patient household holds all capital, with the
  return and a unique capital stock set by production; the others consume their grants.
- **909, 910, 918.** The share path from these choices is constant from date 1, with non-savers
  exactly on the issuance floor, strictly below their unconstrained resting shares.
- **911, 912, 914.** The unconstrained resting point is unique for any patience (equal exactly
  when patience is equal); the holder's welfare is strictly higher.

Next in this line: convergence with unequal patience for three or more households; under no
borrowing, ties at top patience, several savers, longer spend-down plans and convergence from
arbitrary wealth; grants paid as wages from production.

### Wages, depreciation, the closed loop and ties (919–942, v2.26)

- **921, 925, 922, 923.** Grants are wages paid from production; depreciation is added; resources
  clear with consumption equal to output less replacement.
- **927.** At the stationary state, production, wages, optimal no-borrowing saving, ownership and
  reinvestment hold in one statement.
- **919, 924, 930.** Only the most patient hold capital; under a tie any split is stationary and
  resting ownership is a continuum.
- **939–942.** Tied savers saving the same fraction converge to equal shares from any start; with
  purely pro-rata issuance they do not.

Next in this line, in this order: (1) resource conservation along every path, not only at the
stationary state; (2) transition dynamics from arbitrary starting wealth under no borrowing;
(3) which tie splits are reachable from given starting conditions and issuance rules; (4) labour
supply chosen by households. Further comparative statics wait until these are done.

### Transition paths, chosen labour and the tie split (943–962, v2.27)

- **943, 944.** Resources balance at every date from any holdings; the closed loop holds with
  unequal given labour at the stationary state.
- **945–950, 959.** Full-depreciation transition: the αβ-investment path converges from any start,
  meets Euler and transversality, is optimal against every feasible path, and decentralises with
  wages; off the stationary state workers may want to save.
- **951, 952, 960.** Partial depreciation with a fixed saving share converges from any start;
  saving α maximises rest consumption.
- **953–958.** Labour chosen: corner, income effect, wage-only hours independent of the wage
  (weights derived), and the holder works less.
- **955, 956, 961, 962.** Unequal saving fractions: pro-rata takeover by the most frugal; with an
  equal part, a unique two-saver steady split above half for the more frugal.

Next in this line: the optimal path with partial depreciation; convergence to the two-saver split
from any start and with more than two savers; the joint fixed point where the holder's hours feed
back into output and wages.

### Many savers, joint labour equilibrium and Ramsey optimality (963–983, v2.28)

- **963, 964.** The two-saver share path reaches the unique split from any start.
- **967–973.** Many savers at fixed saving fractions: the stationary split exists, is unique,
  orders shares by saving fraction, is floored and capped, and does not move under a common shock.
- **965, 966, 974–978.** Chosen labour solved jointly at the stationary state: total-labour fixed
  point, hours responses, exact resources accounting, deep-parameter work threshold, uniqueness.
  Wage-only households' total hours `L_w` are taken as given here.
- **979–983.** Ramsey with partial depreciation: concavity, Euler plus transversality suffices,
  the patient stock is optimal from its own start and below the golden-rule stock, and the
  consumption direction field is exact.

Next in this line: convergence of the many-saver path from any start (n > 2) and rates; the
optimal path when δ < 1 from arbitrary starting capital; the transition with chosen labour to the
joint stationary state; several saving households along a Ramsey transition.

### Around the core, and the given parts chosen (1040–1119, v2.30)

The roadmap for 1040–1105 is `STAGE_ROADMAP_1040-1105`; Stages 1106–1119 close gaps it left. Stages
1095, 1096 and 1098 are data and simulation work and were removed from Lean. Labels are the stage
notes' own; the full list is in `docs/RELEASE_NOTES_2026-12-13_v2.30.md`.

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

**Next milestone.** One dynamic equilibrium that joins ESC claims, production, household choice
and governance. Saving along the transition path (1116–1117) and decentralisation with any concave
utility (1119) are the first steps. Still open on the way:

- one dynamic equilibrium joining ESC claims, production, household choice and
  governance; the settled amount derived from market clearing (1105); the holdings `κ_i`, which the
  Euler equality leaves undetermined; network prices from households' choices (1079); optimal saving
  under shocks with `δ < 1`; Euler supergradients for the Class B optimum (1119).

### Unreleased on this branch (1120–1146) and the next block

Stages 1120–1146 are done on this branch and unreleased (12 PROVED, 15 PARTIAL; see
`docs/PROGRAMME_STATUS.md`). In brief: v2.30 gaps partly closed (1120–1124, PARTIAL);
compute ownership opened (1125–1127, PARTIAL); household saving chosen inside the economy,
with the stationary ownership equilibrium and its NEGATIVE ownership-split part (1128–1131,
PROVED); shocks and the compute industry (1132–1137); compute finance, ESC evidence and
ownership distribution (1138–1144, PROVED), including the OWRV upkeep bridge (1139);
governance and the one-period computational ownership equilibrium (1145–1146, PARTIAL).

Next block, planned and not yet claimed:

- **Stage 1147, dynamic computational ownership.** Link dates through compute capital:
  investment, replacement and obsolescence carry the one-period equilibrium of Stage 1146
  across time, so compute capacity at one date is chosen with its effect on later dates in
  view. Partial depreciation and CRRA in the capstone belong here or in a stated follow-on,
  not in Stage 1146.
- **Stage 1148, dynamic ownership emergence.** Start from a given ownership split and
  follow it: household saving, worker income, issuance, dividends, fees and losses move the
  shares date by date. Prove where the split ends up (convergence to a stated limit, a
  floor that survives, or concentration), or prove that it stays stuck where it started.
  This turns Stage 1131's NEGATIVE result (the stationary equilibrium does not determine
  the split) into a dynamics result: equilibrium alone does not choose the owners, but the
  path from a given split might.
- After those: workers under shocks with `δ < 1` (1132), the vote retaken each date with
  unequal patience (1127, 1145), and one dynamic equilibrium joining ESC claims, production,
  household choice and governance. Labels will be the stage notes' own, PROVED or PARTIAL
  as the work earns.

### The productive-ownership economy (984–1039, v2.29)

The roadmap for this release is `STAGE_ROADMAP_984-1039`. Each item ended as below. Labels are the
stage notes' own. Where a note gives no label, its status line is shown. The roadmap's item numbers
are milestones; where the stage proved something other than the item as written, the difference is
stated.

**Part I. Ownership dynamics with many households (984–994).**

| Item | Ended | Note |
|---|---|---|
| 984 Transition map | PROVED | Positive matrix then rescaling; total ownership kept |
| 985 Simplex invariance and bridge to 967–973 | PROVED | Unique fixed point is the split of 967–969 |
| 986 Three-saver dynamics | PROVED | Done for every `n` by a Lyapunov ratio; `n = 3` is a case of 988 |
| 987 Local stability | PROVED | Geometric bound near the split |
| 988 Global convergence | PROVED | From every start, needs `γ > 0`, `λ < 1` |
| 989 Where convergence fails | PROVED | `γ = 0` or `λ = 1`: more than one split |
| 990 Rates | PROVED | Factor between `θ` and `θ κ_max/κ_min`; exact asymptotic rate open |
| 991 Time-varying saving fractions | PROVED | Paths forget their start; convergence of each path open |
| 992 Optimal saving with many households | PROVED | For the log rule `κ = β` only; other utility open |
| 993 Several most-patient households | PROVED | Equal split at one shared fraction; unequal fractions open |
| 994 Possible, reachable, optimal splits | PROVED | Possible = reachable = resting; optimal split not addressed |

**Part II. Optimal capital with partial depreciation (995–1002).**

| Item | Ended | Note |
|---|---|---|
| 995 Finite-horizon optimum | PROVED | Continuous utility; log open |
| 996 Infinite-horizon optimum | PROVED | Bounded utility only |
| 997 Necessary Euler and transversality | PROVED | Euler at interior dates; corners and transversality not stated |
| 998 Uniqueness | PROVED | Finite horizon, strictly concave utility |
| 999 Convergence to `K*_δ` | PARTIAL | Optimal policy for `δ < 1` open |
| 1000 Speed and comparative statics | PROVED (`δ = 1`), OPEN (`δ < 1` rate) | `α` effect NEGATIVE without a condition |
| 1001 Boundary cases | PROVED | Reproves 945–950 at `δ = 1` |
| 1002 Decentralisation | PROVED | One representative household |

**Part III. Labour along the transition (1003–1009).**

| Item | Ended | Note |
|---|---|---|
| 1003 Labour for every type | PROVED | Interior and corner in one form |
| 1004 Aggregate supply | PROVED | Continuous, nondecreasing in the wage |
| 1005 Factor prices off the stationary state | PROVED | Marginal products, exhaustion |
| 1006 Within-period existence | PROVED | Needs one wage-only type |
| 1007 Uniqueness and corners | PROVED | Incomes given |
| 1008 Dynamic transition | PROVED | Constant saving share, incomes fixed |
| 1009 Convergence to 974–978 | PARTIAL | Exactly when `s = s*`; moving holder income open |

**Part IV. Integrated economy (1010–1017).**

| Item | Ended | Note |
|---|---|---|
| 1010 Household state | PROVED | Definitions and bridges |
| 1011 Household optimisation | PARTIAL | Sufficiency; finite-horizon necessity |
| 1012 Enterprise and investment | PROVED | Financed by issuing units at value |
| 1013 Issuance and prices | PROVED | `λ = 1` transfer-free; equal grant is a transfer |
| 1014 Finite-horizon existence | PARTIAL | Constant `s`, given `κ_i`, `m_i` |
| 1015 Stationary equilibrium | PROVED | Unique; patient Ramsey state at `s*` |
| 1016 Dynamic stability | PARTIAL | Global convergence PROVED for the stated economy; failures NEGATIVE |
| 1017 Welfare and distribution | PARTIAL | Welfare in the representative case only |

**Part V. Finite to infinite horizon (1018–1023).**

| Item | Ended | Note |
|---|---|---|
| 1018 Derived output (874 gap) | PROVED | Capital path given or from 1014 |
| 1019 Bridge 874 to 876 | PARTIAL | Equilibrium path equal to reproduction path open |
| 1020 Horizon convergence | PROVED; supplement PROVED | Product topology; not uniform in `t`; values converge for bounded utility |
| 1021 Infinite-horizon equilibrium | PARTIAL; supplement PROVED, PARTIAL for the goal | Optimal saving open |
| 1022 Endogenous balanced growth | PARTIAL | Exogenous growth proved; endogenous OPEN, NEGATIVE for this technology |
| 1023 Failure boundaries | PROVED (NEGATIVE results) | `δ = 0`, `δ = 1`, `λ = 1`, `s ≠ s*`, `δ + g ≤ 0` |

**Part VI. Final integrated economy (1024–1028).**

| Item | Ended | Note |
|---|---|---|
| 1024 Canonical economy | PROVED | Definitions and projections |
| 1025 Main existence | PARTIAL | Saving share, fractions, incomes given |
| 1026 Decentralisation and welfare | PARTIAL | Welfare representative only |
| 1027 Domain atlas | PROVED; boundaries NEGATIVE | `α` not signed |
| 1028 End-to-end theorem | PARTIAL | Every component PROVED; scope frozen |

**Part VII. Extensions (1029–1039).**

| Item | Ended | Note |
|---|---|---|
| 1029 Repeated contributions | PROVED | Forward-looking contributions OPEN |
| 1030 Secondary trading | PROVED | Clears only at value |
| 1031 Strategic issuance | PROVED; two NEGATIVE | No transfer-free price with an equal grant |
| 1032 Funding providers | PROVED | Only ownership finance funds when `min y < I ≤ E y` |
| 1033 Reserves and exit | PROVED; run NEGATIVE | Least reserve `ρ*` |
| 1034 Overlap beyond log | PROVED; NEGATIVE for the log rule | Saving depends on the return |
| 1035 Non-CES complements | PROVED; boundary NEGATIVE | Stone-Geary unique inside capacity |
| 1036 Forward valuation | PROVED; boundaries NEGATIVE | Holdings-independent dividends |
| 1037 Fiat money outside OLG | NEGATIVE (proved); PARTIAL | Positive value only with a supplied service flow |
| 1038 Non-stationary equilibrium | PROVED (A, C); PARTIAL (B) | Optimal class not decentralised |
| 1039 Boundary atlas | PROVED; PARTIAL | B01–B52 index theorem-level boundaries of 984–1038 |

Next in this line, outside the frozen core: the fixed point that makes the saving share, the
saving fractions and the hours incomes the outcome of households' problems at equilibrium prices;
existence of an optimal plan for log utility when `δ < 1`; dividend income in the hours decision;
welfare with several saving households; the Stage 874 equilibrium as the reproduction path.

### Earlier next milestone (v2.17, kept as written)

1. **Voluntary contributions inside the equilibrium**: households choose `S` at the equilibrium return rather than
   paying pro-rata calls, so that 827/834 become equilibrium conditions.
2. **The investor's receipt and the reserve inside the economy**: the evidence inflow and claims reserve as goods and
   enterprises of 840.
3. **Efficiency or its failure** for the sequential equilibrium, and storage across periods in 843.
4. **The debt comparison** at equal expected investor compensation under the same physical and price paths.

### Earlier next milestone (v2.16, kept as written)

1. **The 832 constitution as the equilibrium of the 839/840 economy**, so that the fund's per-unit energy values and
   exchange rate are the derived prices rather than stated inputs to the constitution.
2. **Uniqueness, stability and convergence** for useful classes (gross substitutes), since Stages 233 and 353 show
   none holds in general.
3. **An infinite horizon** with date-by-date budgets.
4. **Money and nominal exchange rates.**
5. **Uniqueness of the several-fund returns (834)**, or a counterexample.
6. **The debt comparison** at equal expected investor compensation under the same physical and price paths.

What stays a stated primitive in any such model: endowments, patiences, technology, the evidence technology, the loss
or claims law, the payment criterion and the welfare objective. A model cannot derive these from nothing.

### Still open in the mathematics

Positive valuation of unbacked fiat money in an infinite horizon outside the OLG class (Stages 369–385);
uniqueness of the forward fixed point (795) outside contraction, monotone strict sub-homogeneity, and antitone
strict sub-inverse-homogeneity; general perfect-foresight uniqueness and non-stationary infinite-horizon existence
for arbitrary non-additive preferences; gross substitutes beyond the CES `σ ≥ 1` class of Stage 870; that the
produced-capital equilibrium path (874) is the reproduction path (876), and an infinite horizon for it; and the
multi-cycle endogenous trade/contribution questions noted in `docs/INTEGRATION_STATUS.md` §5.

Outside the formal model, unchanged: authentication, attester honesty, asset existence, custody, legal title, real
settlement, calibration and Shariah review.

## The 6 November roadmap

### The nearest connected chain is closed to a bounded stopping point

Do not reopen completed targets: actual voluntary single-issue formation,
natural-lot execution, integer-money refinement, executable dispatcher, complete
serialization and the exact two-household persistent demonstration. Stages
211–220 advance beyond the earlier Stage 209 abstract escrow result. Stage 222
also closes the [fixed-supply financeability and safe reserve window](FINANCEABILITY_FRONTIER.md).
Stage 224 closes [strict participation, bounded cashflow stress and an exact
executable reserve certificate](STRICT_PARTICIPATION_AND_RESERVES.md) in one
joint module. Stage 226 closes [integer payout/fee distribution and certified
price bounds](PAYOUTS_AND_PRICE_CERTIFICATES.md). Stages 228–249 close the
production/welfare/frontier extension (endogenous profit-maximizing production,
both welfare theorems, upstream engines, Nash bargaining, firm supply,
expenditure minimization, see
[the frontier note](GE_FRONTIER_2026-11-06.md)). These are completed targets,
not unfinished next steps.

| Link | Current status | Remaining boundary |
|---|---|---|
| Actual voluntary cost-covering formation | Proved for finite independent-income CRRA buyers, one fixed-scale new issue and a price-taking supplier. Formation iff demand at the cost floor covers supply. | Supplied plan, positive background incomes and outside option; no automatic fundraising. |
| Strict participation and cashflow stress | Strict entry iff floor demand strictly exceeds supply; positive subscribers strictly gain. Prefix-loss bounds yield sufficient funded stress reserves. | Specified outside options, aligned stress paths and unchanged terminal contracts; not universal welfare or zero risk. |
| Executable reserve certificate | Minimum affordable integer reserve and earliest negative prefix are proved and compose with strict formation. | Exact minor units; JSON/runtime tested, not formally verified. No forecast or custody truth. |
| Actual choices to formal funding | Reached escrow release proved for natural-lot-compatible actual holdings, retaining consumption and supplier participation. | Exact lots and supplied external evidence; not arbitrary rounding. |
| Formal rules to executable transactions | Integer refinement, dispatcher, versioned API and complete numeric representation proved. | JSON/compiler/OS assumptions; not every language or program. |
| Concrete persistence | SQLite adapter and actual crash/concurrency/retry controls pass, including an exact economic witness. | Tested, not kernel-proved storage or authenticated real custody. |

The positive claim is now:

> Defined productive-ownership economies support actual voluntary cost-covering
> enterprise formation. Exact compatible choices execute through a proved funding
> core, and one risky economic witness runs through the specified tested persistent
> implementation under explicit evidence, runtime and storage assumptions.

This is a good research-prototype stopping point. Freeze/package the evidence
and choose the paper's scope. Production credentials, payment rails and field
deployment should be separate projects, not ever-expanding publication criteria.

### Further gaps and the claims they would add

| Target | What must be established | Claim enabled after completion | Still not implied |
|---|---|---|---|
| Publication synchronization | Main/supplement include the selected later results; still select journal/article scope, synchronize Word and replication files, and review declarations. | A checked submission package matching the selected proofs. | Acceptance, historical priority or completion of all institutions. |
| Independent reproduction | A clean, sufficiently resourced environment rebuilds the pinned source and reruns optional executable controls. | Independent kernel/runtime replication of this release. | Real asset performance or institution-wide correctness. |
| Authentication and historical evidence | Signed/domain-bound requests, replay-resistant credentials, revocation, checked settlement and preserved evidence decisions. | Admitted actions correspond to authenticated authority and the specified evidence history. | An oracle always tells the truth. |
| Freshness and anti-fork | External trusted revision anchor or consensus/attestation bound to ledger identity/checkpoints. | An old valid prefix or conflicting history is detected under that trust model. | Trustless real-world custody or every network failure handled. |
| Stronger storage refinement | A semantics/refinement proof for the chosen adapter/backend model, explicit filesystem/hardware assumptions and relevant failure tests. | The stated persistent implementation inherits formal transaction guarantees within that model. | A proof of every storage device or actual power-loss durability. |
| Actual payments/custody/title | Pending/confirmed/failed transfer reconciliation, segregated custody, verified rights, correction and legal remedies. | Recorded claims have demonstrated backing and enforceable operation in a named setting. | Automatic legal or Shariah approval everywhere. |
| Endogenous technology and scale | Jointly optimize plan, capacity, management/effort, inputs, remuneration and funding-dependent receipts. | New production choices, not supplied plans alone, enter the specified formation economy. | Guaranteed profitability or globally optimal investment. |
| Multiple simultaneous primary issues | Joint household allocation and issuer decisions with interacting prices, resource use and outside options. | A defined multi-enterprise formation economy. | Every project financed or all prices unique. |
| Voluntary mutual protection | Actual contribution demand, pool assets, participant/manager incentives and ownership markets jointly clear. | Funded protection arises from choices, not supplied contributions alone. | Unlimited common-shock coverage. |
| Dynamic protection and exit | Dated correlated claims, reserves, sales, finite support, withdrawals and distress rights. | Named liquidity/solvency guarantees across supplied stress paths. | Loss elimination or guaranteed instant exit. |
| Dynamic incomplete markets | Actual interim optimization, information, strategies, budgets and changing asset span. | A specified sequential incomplete-market economy beyond static terminal pricing. | Arbitrary incomplete markets or trading convergence. |
| Broader uniqueness domains | Control wealth effects/corners around additional references and exclude other equilibria there. | Larger specified classes with uniqueness and sensitivity. | Universal uniqueness: an actual counterexample already disproves it. |
| Redundant payoffs/utility domains | Portfolio-equivalence quotients or selection rules; relaxed assumptions with proofs. | More domains or identified exposures modulo redundant labels. | Unique holdings of identical claims without selection. |
| Certified computation | Executable solver with convergence, error and active-set/multiplicity certificates. | Computed allocations have the stated accuracy. | Actual market prices converge dynamically. |
| Distribution and governance | Model access, initial wealth, control, inheritance, fees, competition and distress; compare matched-resource arrangements. | Particular rules broaden ownership or improve measured welfare/access under stated conditions. | Ownership finance necessarily prevents concentration. |
| Field and causal evidence | Prospective asset/settlement pilot, then a credible outcome comparison where feasible. | Real workflow feasibility and later supported outcome claims. | Synthetic simulations prove national superiority. |

### Not missing proofs

Universal uniqueness, benefits exceeding available resources, exact costless
rounding of every divisible equilibrium, derivatives through every genuine kink,
or truthful telemetry by definition are not valid completion criteria. The
objective is broader specified classes with explicit guarantees.

Classical state-price/general-equilibrium predecessors remain acknowledged.
The contribution is this explicit formal development and its connected results,
not a certified first-ever invention of valuation without a primitive loan.
