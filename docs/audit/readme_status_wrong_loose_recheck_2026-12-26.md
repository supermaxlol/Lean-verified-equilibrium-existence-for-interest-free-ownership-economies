# README and programme status sentences: 16 WRONG rechecked, plus 10 worst LOOSE

Main read: `2a12d6176702963c6cef871265c0d007159d59f6`. Prior base `49bf9c62`.

Read whole / skimmed / guessed: README.md (1,649 lines) and docs/PROGRAMME_STATUS.md (435 lines) at that main were read whole and the diff `49bf9c62..2a12d617` for both files was read whole; every OLD sentence below was located in that text (line numbers at that commit) and every named theorem statement below was read in full at that main (statement only, headers not used as evidence; GrowOK/Lives/Joins/namespace definitions read where the verdict turns on them). The other 49 LOOSE / 8 EXACT units were not re-read theorem-by-theorem in this report; the 10 worst LOOSE were chosen from the prior audit's Why fields by: headline position, false/added hypothesis, attribution to the wrong theorem, given-data read as derived, and unconditional wording. Nothing guessed.

Result: **0 of 16 WRONG fixed on main at `2a12d617`.** The diff since 49bf9c62 changes none of the 16 sentences (only module/declaration counts and inserted new-core bullets, shifting some line numbers: e.g. README certified 822→842, GEOverlap block 1512→1532, CRRA sentence 189→209; PROGRAMME_STATUS firm/growth/no-work 65/75/89→88/94/110). All 16 remain WRONG for the reasons below. Duplicates across the two files (firm, growth, no-work) are listed separately as in the 16.

Lengths: characters / words of OLD (unwrapped, as printed) and NEW; NEW is no longer than OLD in both counts in every item.

## 16 WRONG

### W1 — README.md:118-119 — OLD found verbatim (whitespace-normalised) on main at `2a12d617`: True

- OLD (147 chars, 19 words): A fixed cost, a least size or a better technique kept to one firm breaks it (`fixed_cost_NEGATIVE`, `least_size_NEGATIVE`, `better_firm_NEGATIVE`).

- WHY: Still WRONG, not fixed. `CoreFirmLives.fixed_cost_NEGATIVE` formal/CoreFirmLives.lean:378 assumes a FirmNode and φ>0 and concludes only profit net of φ is <0 on every plan (and =-φ at the firm's plan); `CoreFirmLives.least_size_NEGATIVE` formal/CoreFirmLives.lean:394 concludes only (live.card:ℝ)·κ₀≤stock and κ₀≤stock; `CoreFirmLives.better_firm_NEGATIVE` formal/CoreFirmLives.lean:350, under NetReg, an even-profit plan with positive value and q>1, concludes only ∃ a plan with profit >B for given B. None states no equilibrium / that the firm_loop equilibrium breaks.

- NEW (130 chars, 14 words): φ>0: net profit <0 (`fixed_cost_NEGATIVE`); κ₀ bounds live firms (`least_size_NEGATIVE`); q>1: profit >B (`better_firm_NEGATIVE`).

### W2 — README.md:120-121 — OLD found verbatim (whitespace-normalised) on main at `2a12d617`: True

- OLD (120 chars, 16 words): - **Growth** (`CoreGrowth.growing_loop`): skill and families grow at given steady rates, and capital passes every bound.

- WHY: Still WRONG, not fixed. `CoreGrowth.growing_loop` formal/CoreGrowth.lean:881 assumes GrowOK and VoteBase etc. GrowOK formal/CoreGrowth.lean:197 has up:1≤Γ·H (equality allowed), fixed hours (prod/work fields), patience field; conclusion formal/CoreGrowth.lean:893 is only m0·G^t≤capital≤M·G^t with G=Γ·H. If Γ·H=1 capital is bounded, so 'passes every bound' is false as stated.

- NEW (96 chars, 11 words): - **Growth** (`CoreGrowth.growing_loop`): GrowOK/VoteBase give capital in a (Γ·H)^t band, Γ·H≥1.

### W3 — README.md:136-137 — OLD found verbatim (whitespace-normalised) on main at `2a12d617`: True

- OLD (164 chars, 27 words): Somebody who owns nothing and has no work at the first date can't be in the economy at that date (`CoreByPlace.no_work_yet_NEGATIVE`), but can join later with work.

- WHY: Still WRONG, not fixed. `CoreByPlace.no_work_yet_NEGATIVE` formal/CoreByPlace.lean:152 assumes NodeData, D.x0 j=0, lab j root=0 and concludes ¬∃c z a, placed VoteEq at all (formal/CoreByPlace.lean:155) — stronger/different from 'can't be in at that date'; 'but can join later with work' is not in this theorem.

- NEW (102 chars, 15 words): If D.x0 j=0 and root labour is 0, no placed VoteEq exists at all (`CoreByPlace.no_work_yet_NEGATIVE`).

### W4 — README.md:842-845 — OLD found verbatim (whitespace-normalised) on main at `2a12d617`: True

- OLD (393 chars, 37 words): - **Certified computation and convergence engines (858–859).** Radii-polynomial certification of exact equilibrium prices in `ℝⁿ` with error bounds and local uniqueness (`certified_equilibrium_ball_of_radiiPoly`), and Boyd–Wong nonlinear contractions plus global monotone/cooperative box convergence (`existsUnique_fixedPt_and_tendsto_of_monotoneOn_Icc`) applied to forward ownership dynamics.

- WHY: Still WRONG, not fixed. `certified_equilibrium_ball_of_radiiPoly` formal/RadiiPolynomialCertifiedGE.lean:762 is about an arbitrary map Z:(Fin n→ℝ)→(Fin n→ℝ) under radii bounds, concluding ∃! pStar in closedBall with Z pStar=0 and pStar>0 (lines 777-778); equilibrium only if Z is excess demand, not in statement. `existsUnique_fixedPt_and_tendsto_of_monotoneOn_Icc` formal/MonotoneBoxConvergence.lean:1738 assumes continuity/monotonicity/self-map on Icc a b and assumes uniqueness huniq (lines 1741-1742), concluding iterates converge in that box; no Boyd-Wong contraction, not global, no ownership dynamics in statement.

- NEW (307 chars, 36 words): - **Certified computation and convergence (858–859).** Under radii bounds a map Z has a unique positive zero in a ball (`certified_equilibrium_ball_of_radiiPoly`); a continuous monotone box self-map with unique fixed point attracts iterates in the box (`existsUnique_fixedPt_and_tendsto_of_monotoneOn_Icc`).

### W5 — README.md:1532-1534 — OLD found verbatim (whitespace-normalised) on main at `2a12d617`: True

- OLD (234 chars, 26 words): - **Utility-maximizing households** (`optimizing_economy_equilibrium`): a strictly concave utility induces unique, continuous, budget-feasible demand, and a clearing price exists at which the optimal allocation satisfies every market.

- WHY: Still WRONG, not fixed. `GEOverlap.optimizing_economy_equilibrium` GEOverlap.lean:559: for M≥0, ω>0, ∃p in priceSimplex, cstar∈[0,M], budget ≤, cstar maximises quadratic bliss -∑(y-M)^2 over budget∩box, and cstar≤ω (lines 561-567). One consumption vector; no households plural, no demand function, uniqueness, continuity, or exact clearing (only ≤).

- NEW (171 chars, 18 words): - **Utility-maximizing households** (`optimizing_economy_equilibrium`): for ω>0, some simplex price and cstar∈[0,M] maximise quadratic bliss over budget∩box, with cstar≤ω.

### W6 — README.md:1535-1536 — OLD found verbatim (whitespace-normalised) on main at `2a12d617`: True

- OLD (150 chars, 16 words): - **General preferences** (`general_preferences_equilibrium`): the same, for **any** continuous strictly-concave utility, not just the quadratic case.

- WHY: Still WRONG, not fixed, because 'the same' imports W5's unique/continuous demand and clearing. `GEOverlap.general_preferences_equilibrium` GEOverlap.lean:881: ω>0, U continuous strictly concave, ∃p simplex, cstar∈[0,M] maximising U over budget∩box, cstar≤ω (lines 884-889). No demand function/uniqueness/continuity/exact clearing.

- NEW (139 chars, 14 words): - **General preferences** (`general_preferences_equilibrium`): ω>0, continuous strictly concave U: cstar∈[0,M] maximises U over budget∩box.

### W7 — README.md:1537-1539 — OLD found verbatim (whitespace-normalised) on main at `2a12d617`: True

- OLD (246 chars, 23 words): - **Interest-free asset market** (`interest_free_asset_market_equilibrium`): a competitive equilibrium for an overlapping-payoff asset market with **no risk-free asset**: state-contingent (equity/partnership-like) claims, not fixed-interest debt.

- WHY: Still WRONG, not fixed. `GEOverlap.interest_free_asset_market_equilibrium` GEOverlap.lean:745 assumes endowment>0 and payoff columns injective (hinj lines 748-749); conclusion θstar∈[0,M] maximising quadratic bliss over budget∩box, θstar≤endowment (lines 750-757). No hypothesis excludes a risk-free payoff column; no competitive-equilibrium/clearing conclusion beyond ≤.

- NEW (217 chars, 22 words): - **Interest-free asset market** (`interest_free_asset_market_equilibrium`): with endowment>0 and injective payoff columns, some simplex price and θstar∈[0,M] maximise quadratic bliss over budget∩box, θstar≤endowment.

### W8 — README.md:1540-1542 — OLD found verbatim (whitespace-normalised) on main at `2a12d617`: True

- OLD (210 chars, 25 words): - **Incomplete markets / Radner** (`incomplete_markets_equilibrium_exists`): existence witnessed with strictly incomplete asset span (one asset, two states); the payoff needs full *column* rank, never spanning.

- WHY: Still WRONG, not fixed. `GEOverlap.incomplete_markets_equilibrium_exists` GEOverlap.lean:1000 has no hypotheses and concludes only ∃q simplex on Fin 1, θstar∈[0,1], budget ≤ and θstar≤1 (lines 1001-1004). No states, payoff, span, column rank, optimality or clearing in statement.

- NEW (148 chars, 18 words): - **Incomplete markets / Radner** (`incomplete_markets_equilibrium_exists`): some simplex price on Fin 1 and θstar∈[0,1] satisfy budget and θstar≤1.

### W9 — README.md:1543-1544 — OLD found verbatim (whitespace-normalised) on main at `2a12d617`: True

- OLD (141 chars, 14 words): - **Multi-period / intertemporal** (`intertemporal_equilibrium_exists`): an Arrow–Debreu date-event equilibrium exists over a finite horizon.

- WHY: Still WRONG, not fixed. `GEOverlap.intertemporal_equilibrium_exists` GEOverlap.lean:1024 assumes T>0, M≥0, ω>0 on Fin T×E and concludes only ∃p simplex, cstar∈[0,M], budget ≤, cstar≤ω (lines 1026-1029). No optimality, clearing equality, or equilibrium predicate. (The next README sentences on date-event prices/discount factors were not one of the 16 units; they are also not in this statement.)

- NEW (101 chars, 9 words): - **Multi-period** (`intertemporal_equilibrium_exists`): T>0, ω>0: cstar∈[0,M] meets budget, cstar≤ω.

### W10 — README.md:1548-1551 — OLD found verbatim (whitespace-normalised) on main at `2a12d617`: True

- OLD (340 chars, 44 words): - **Positive time value from impatience** (`positive_time_value_from_impatience`): a one-agent, two-date log-utility economy whose unique competitive equilibrium has **discount factor exactly `β ∈ (0,1)`**: future consumption is strictly discounted, and the discount factor is the equilibrium price ratio `p₁/p₀ = β`, with no interest rate.

- WHY: Still WRONG, not fixed. `GEOverlap.positive_time_value_from_impatience` GEOverlap.lean:1107: for β∈(0,1), ∀x y>0 with x+βy≤1+β, log x+β log y≤log 1+β log 1, and 0<β<1 (lines 1108-1110). No agent, equilibrium, price, uniqueness, or price ratio p₁/p₀ in statement.

- NEW (148 chars, 19 words): - **Positive time value from impatience** (`positive_time_value_from_impatience`): for β∈(0,1), x,y>0, x+βy≤1+β implies log x+β log y≤log 1+β log 1.

### W11 — README.md:1552-1555 — OLD found verbatim (whitespace-normalised) on main at `2a12d617`: True

- OLD (282 chars, 30 words): - **Non-uniqueness** (`equilibrium_not_unique`): an explicit continuous excess demand satisfying Walras' law exactly that clears at **two distinct prices**: the economically-relevant content of Sonnenschein–Mantel–Debreu, witnessed with a non-degenerate (non-autarky) excess demand.

- WHY: Still WRONG, not fixed. `GEOverlap.equilibrium_not_unique` GEOverlap.lean:1054 concludes ∃ continuous z on two-good simplex, Walras ∑p·z p=0 ∀p, and two distinct p₁≠p₂ with z p₁=z p₂=0 (lines 1055-1058). z≡0 satisfies this, so explicit/non-degenerate/non-autarky and SMD content are not proved by this statement.

- NEW (162 chars, 20 words): - **Non-uniqueness** (`equilibrium_not_unique`): some continuous excess demand on the two-good simplex satisfies Walras exactly and clears at two distinct prices.

### W12 — README.md:207-209 — OLD found verbatim (whitespace-normalised) on main at `2a12d617`: True

- OLD (209 chars, 21 words): In a two-date exchange economy with supplied payoffs, a competitive equilibrium exists with positive prices, binding budgets and exact clearing (`CRRAOwnershipLimit.nonnegative_initial_ownership_equilibrium`).

- WHY: Still WRONG, not fixed. No declaration `CRRAOwnershipLimit.nonnegative_initial_ownership_equilibrium` exists: namespace is OwnershipLimit at formal/CRRAOwnershipLimit.lean:15, theorem `OwnershipLimit.nonnegative_initial_ownership_equilibrium` formal/CRRAOwnershipLimit.lean:154 assumes e>0, a0≥0, supply>0, ∑i a0 i j=supply j, arbitrary finite H/J/S in Data, concluding ∃q c a, IsEquilibrium (lines 155-159). 'Two-date' is not in statement; conditions omitted.

- NEW (156 chars, 13 words): For e>0, a0≥0, supply>0, ∑i a0=supply, positive-price IsEquilibrium with exact clearing exists (`OwnershipLimit.nonnegative_initial_ownership_equilibrium`).

### W13 — docs/PROGRAMME_STATUS.md:35-36 — OLD found verbatim (whitespace-normalised) on main at `2a12d617`: True

- OLD (135 chars, 18 words): - The rule on idle compute can't be dropped (`CompleteLoopHoursNoRule.no_rule_NEGATIVE`): one economy has an equilibrium with the rule.

- WHY: Still WRONG, not fixed. Cited `CompleteLoopHoursNoRule.no_rule_NEGATIVE` formal/CompleteLoopHoursNoRule.lean:994 concludes only ¬∃z a, VoteEqI (market noE) … ∧ Paid … . Equilibrium with the rule is not in this theorem (different/unnamed here).

- NEW (107 chars, 12 words): - No VoteEqI with investment paid from rent, without the rule (`CompleteLoopHoursNoRule.no_rule_NEGATIVE`).

### W14 — docs/PROGRAMME_STATUS.md:88-89 — OLD found verbatim (whitespace-normalised) on main at `2a12d617`: True

- OLD (147 chars, 19 words): A fixed cost, a least size or a better technique kept to one firm breaks it (`fixed_cost_NEGATIVE`, `least_size_NEGATIVE`, `better_firm_NEGATIVE`).

- WHY: Still WRONG, not fixed; same three theorems as W1: formal/CoreFirmLives.lean:378 (net profit <0 at a FirmNode), :394 ((live.card)·κ₀≤stock), :350 (∃ plan profit>B at q>1). None states the equilibrium breaks.

- NEW (130 chars, 14 words): φ>0: net profit <0 (`fixed_cost_NEGATIVE`); κ₀ bounds live firms (`least_size_NEGATIVE`); q>1: profit >B (`better_firm_NEGATIVE`).

### W15 — docs/PROGRAMME_STATUS.md:94-95 — OLD found verbatim (whitespace-normalised) on main at `2a12d617`: True

- OLD (120 chars, 16 words): - **Growth** (`CoreGrowth.growing_loop`): skill and families grow at given steady rates, and capital passes every bound.

- WHY: Still WRONG, not fixed; same as W2: `CoreGrowth.growing_loop` formal/CoreGrowth.lean:881, GrowOK formal/CoreGrowth.lean:197 allows Γ·H=1, conclusion capital in m0·G^t..M·G^t band formal/CoreGrowth.lean:893, bounded when Γ·H=1.

- NEW (96 chars, 11 words): - **Growth** (`CoreGrowth.growing_loop`): GrowOK/VoteBase give capital in a (Γ·H)^t band, Γ·H≥1.

### W16 — docs/PROGRAMME_STATUS.md:110-111 — OLD found verbatim (whitespace-normalised) on main at `2a12d617`: True

- OLD (164 chars, 27 words): Somebody who owns nothing and has no work at the first date can't be in the economy at that date (`CoreByPlace.no_work_yet_NEGATIVE`), but can join later with work.

- WHY: Still WRONG, not fixed; same as W3: `CoreByPlace.no_work_yet_NEGATIVE` formal/CoreByPlace.lean:152-155 gives ¬∃ placed VoteEq at all under x0 j=0 and root lab=0; joining later not in theorem.

- NEW (102 chars, 15 words): If D.x0 j=0 and root labour is 0, no placed VoteEq exists at all (`CoreByPlace.no_work_yet_NEGATIVE`).

## 10 worst LOOSE

### L1 (worst: headline, all conditions omitted, hours misattributed) — README.md:24-27 — OLD found verbatim (whitespace-normalised) on main at `2a12d617`: True

- OLD (300 chars, 43 words): With no last date and uncertain shocks, there is an equilibrium in which households plan without borrowing, vote on who pays the institution's levy and on new compute, and every use of output is named at every date (`CompleteLoopVoteTreeJoin.complete_no_last_date`; chosen hours in `complete_hours`).

- WHY: LOOSE still. `CompleteLoopVoteTreeJoin.complete_no_last_date` formal/CompleteLoopVoteTreeJoin.lean:195 assumes VoteBase, hj (work or impatient-with-claims), levy·u≤lbar, closures row≤k, positive summing chances; conclusion ∃ Complete with bands (lines 201-203). `complete_hours` formal/CompleteLoopVoteTreeJoin.lean:235 assumes an already-given Complete (hc line 239) and derives HoursAt; it does not give the equilibrium or chosen hours existence.

- NEW (232 chars, 26 words): Under VoteBase, levy≤lbar, ≤k closures in a row, positive summing chances and hj, a no-last-date Complete equilibrium exists (`CompleteLoopVoteTreeJoin.complete_no_last_date`); `complete_hours` derives HoursAt from a given Complete.

### L2 (given histories read as derived entry/exit; 'many') — README.md:114-115 — OLD found verbatim (whitespace-normalised) on main at `2a12d617`: True

- OLD (117 chars, 18 words): - **Firms that enter, leave and fail** (`CoreFirmLives.firm_loop`): each sector has many firms, and they come and go.

- WHY: LOOSE still. `CoreFirmLives.firm_loop` formal/CoreFirmLives.lean:475: ∀ finite F (one firm/sector allowed), sec, s d q with Lives sec B s d q (line 489) and sector damage =x, FirmLoop holds. Lives formal/CoreFirmLives.lean:452 requires sizes sum to 1/sector, positive size only q=1, damage≤b·size. Histories are given data, not derived entry/exit/failure; NetReg/VoteBase/bounds omitted.

- NEW (90 chars, 10 words): - **Firms** (`CoreFirmLives.firm_loop`): one equilibrium serves every given Lives history.

### L3 ('after any history') — README.md:126-127 — OLD found verbatim (whitespace-normalised) on main at `2a12d617`: True

- OLD (190 chars, 30 words): - **People who join with nothing** (`CoreNewcomers.births_loop`): somebody without a family can join with work and no claims, after any history in which financing is open at the date before.

- WHY: LOOSE still. `CoreNewcomers.births_loop` formal/CoreNewcomers.lean:1587 assumes VoteBase, levy/closure bounds, NodeData and given Joins A lab (line 1593); Joins formal/CoreNewcomers.lean:665 imposes stay/nothing/none_yet/sum/shut/no_cost/no_vote/able on given A/lab. Not any history, and joining pattern is given, not chosen.

- NEW (113 chars, 12 words): - **People who join** (`CoreNewcomers.births_loop`): given Joins A/lab, under VoteBase/NodeData, JoinLoop exists.

### L4 (all joining conditions omitted) — README.md:131-132 — OLD found verbatim (whitespace-normalised) on main at `2a12d617`: True

- OLD (207 chars, 33 words): - **One economy with all three** (`CoreOneEconomy.one_economy`): one equilibrium with no last date has named stocks, steady growth, and people born and dying in families, who own a named part of every stock.

- WHY: LOOSE still. `CoreOneEconomy.one_economy` formal/CoreOneEconomy.lean:480 assumes NetReg, lam>0, VoteBase, thi·lbar<sα, (1-tlo)·lbar<sω, GrowOK, rule weights=claims, hj, levy/closure bounds; conclusion Complete∧GrowEq∧bands∧∀ PeopleOK Q, OneEconomy∧FamilyLoop (lines 490-503).

- NEW (137 chars, 11 words): - **One economy** (`CoreOneEconomy.one_economy`): NetReg/GrowOK/weights=claims/core bounds give Complete, GrowEq, OneEconomy, FamilyLoop.

### L5 (false hypothesis: full column rank) — README.md:382 (table row, first scope sentence as in prior audit) — OLD found verbatim (whitespace-normalised) on main at `2a12d617`: True

- OLD (400 chars, 39 words): | **Uncapped heterogeneous CRRA overlapping-payoff markets (189)** | [`formal/CRRAOwnershipLimit.lean`](formal/CRRAOwnershipLimit.lean): `OwnershipLimit.nonnegative_initial_ownership_equilibrium` | Arbitrary finite households `H`, assets `J`, states `S`, heterogeneous curvatures `γ_i > 0`, nonnegative initial shares `a0 i j ≥ 0` (including initially assetless households), full column-rank payoffs.

- WHY: LOOSE still (borderline WRONG on rank). `OwnershipLimit.nonnegative_initial_ownership_equilibrium` formal/CRRAOwnershipLimit.lean:154 hypotheses are only e>0, a0≥0, supply>0, ∑i a0=supply (lines 155-157); full column-rank payoffs is not a hypothesis. γi>0 etc. sit inside Data/IsEquilibrium, not stated here.

- NEW (185 chars, 22 words): | **Uncapped heterogeneous CRRA markets (189)** | `OwnershipLimit.nonnegative_initial_ownership_equilibrium` | Finite H,J,S; e>0, a0≥0, supply>0, ∑i a0 i j=supply j; no rank hypothesis.

### L6 (prices attributed to reproduction_path) — README.md:380 (table row) — OLD found verbatim (whitespace-normalised) on main at `2a12d617`: True

- OLD (1039 chars, 117 words): | **Produced capital, zero outside endowments and reproduction (872–877)** | [`formal/ClosedProducedPath.lean`](formal/ClosedProducedPath.lean), [`formal/SelfReproduction.lean`](formal/SelfReproduction.lean), [`formal/ReproducibleFundedEconomy.lean`](formal/ReproducibleFundedEconomy.lean): `closed_equilibrium_exists`, `reproduction_path`, `no_reproduction`, `joined_economy` | Finite households, enterprises, goods and horizon; goods made from goods by a non-negative input-output matrix `A`; outside endowments may be zero at every date given survival (some enterprise can produce every good at every date); a pass-through fund in every date budget; productive `A` (Hawkins–Simon) gives a stationary reproduction path from one initial stock, with ownership prices carrying a residual return. | The finite-horizon equilibrium path is not proved to converge to the reproduction path; the reproduction path is an infinite-horizon stationary equilibrium (878) and can grow at a positive rate (879); enterprise capacity `Y` is a primitive. |

- WHY: LOOSE still. `SelfReproduction.reproduction_path` formal/SelfReproduction.lean:133: A≥0 productive, c≥0 ⇒ ∃x≥0 constant stock with input+c=stock (lines 135-142); no prices/ownership/residual return. `closed_equilibrium_exists` formal/ClosedProducedPath.lean:620 needs semistrict quasi-concavity + survival, clearing is ≤. `joined_economy` formal/ReproducibleFundedEconomy.lean:139 is fund equilibrium ∧ Leontief conclusions.

- NEW (300 chars, 34 words): | **Produced capital and reproduction (872–877)** | `closed_equilibrium_exists`, `reproduction_path`, `no_reproduction`, `joined_economy` | Under semistrict quasi-concavity and survival a closed equilibrium exists; productive A≥0, c≥0 gives constant x with Ax+c=x, no prices in `reproduction_path`. |

### L7 (SMD scope overstated) — README.md:385 (table row) — OLD found verbatim (whitespace-normalised) on main at `2a12d617`: True

- OLD (540 chars, 38 words): | **Continuous SMD: strict quasi-concave existence vs. concave impossibility (647–648, 763, 849)** | [`formal/StrictRevealed.lean`](formal/StrictRevealed.lean), [`formal/ConcaveRevealed.lean`](formal/ConcaveRevealed.lean), [`formal/ConcaveSMDImpossibility.lean`](formal/ConcaveSMDImpossibility.lean): `StrictRevealed.rational_strict`, `ConcaveRevealed.decomposition`, `ConcaveSMDImpossibility.non_lipschitz_no_concave_decomp` | Finite goods `S` on price cap interior `Pε`; arbitrary finite consumer count `K` in the impossibility (`Fin 2`).

- WHY: LOOSE still. `StrictRevealed.rational_strict` formal/StrictRevealed.lean:210 is one Flat consumer's strict preference for its trade. `ConcaveRevealed.decomposition` formal/ConcaveRevealed.lean:352 needs Walras, bound M, Lipschitz L and K large (hKA line 354). `ConcaveSMDImpossibility.non_lipschitz_no_concave_decomp` formal/ConcaveSMDImpossibility.lean:787 is the specific zWave on Fin 2, ε<1/2, with side conditions in the negated rationalisation (lines 794-804); not arbitrary K / unconditional.

- NEW (325 chars, 36 words): | **Continuous SMD (647–648, 763, 849)** | `StrictRevealed.rational_strict`, `ConcaveRevealed.decomposition`, `ConcaveSMDImpossibility.non_lipschitz_no_concave_decomp` | One Flat consumer; bounded Lipschitz Walrasian demand on Pε decomposes for K large; specific zWave on Fin 2 has no stated finite concave rationalisation. |

### L8 ('all of this / connects' not in statement) — README.md:1058 — OLD found verbatim (whitespace-normalised) on main at `2a12d617`: True

- OLD (105 chars, 16 words): - `constitution_from_primitives` (823) proves all of this in one statement and connects 804, 805 and 806.

- WHY: LOOSE still. `ProductiveConstitution.constitution_from_primitives` formal/ProductiveConstitution.lean:47 assumes δ,wv>0, g>0, c<A, δs<δf<1, hcap, evidence/welfare hR, hn etc. (lines 48-58) and 0<T, mean<C<I, tstar≤T (line 69), concluding the listed conjunction (lines 71-91+). 'All of this' and 'connects 804, 805 and 806' are not in the statement.

- NEW (90 chars, 10 words): - `constitution_from_primitives` (823) proves its listed conjunction under its hypotheses.

### L9 (budget-set iff read as implementability) — README.md:1556-1559 — OLD found verbatim (whitespace-normalised) on main at `2a12d617`: True

- OLD (303 chars, 35 words): - **Sequential (Radner) trading** (`radner_implements_arrow_debreu`): with Arrow securities, the sequential asset-trading budget set *equals* the Arrow–Debreu date-event budget set, so the intertemporal equilibrium is implementable by one-period asset trading, with no complete date-0 contingent market.

- WHY: LOOSE still. `GEOverlap.radner_implements_arrow_debreu` GEOverlap.lean:1129: q≥0, (∃ unrestricted θ:S→ℝ, c0+∑qθ≤ω0 ∧ c≤ω+θ) ↔ c0+∑qc≤ω0+∑qω. Arrow securities are unrestricted/complete-span; only a budget iff, no equilibrium implementability, and a complete contingent market is exactly what θ is.

- NEW (170 chars, 18 words): - **Sequential (Radner) trading** (`radner_implements_arrow_debreu`): for q≥0, financeability by unrestricted Arrow holdings iff the Arrow–Debreu budget inequality holds.

### L10 (firms/constant returns not in statement) — README.md:1560-1562 — OLD found verbatim (whitespace-normalised) on main at `2a12d617`: True

- OLD (191 chars, 23 words): - **Production** (`production_equilibrium_exists`): adding constant-returns (zero-profit) firms, a clearing price still exists and consumer excess demand is met by production in every market.

- WHY: LOOSE still. `GEOverlap.production_equilibrium_exists` GEOverlap.lean:1155: z,η arbitrary continuous simplex maps with Walras and zero-profit value conditions ⇒ ∃p, z p≤η p ∀s (lines 1156-1159). No firms, production sets, or constant returns in statement; clearing is ≤, not equality/met.

- NEW (163 chars, 23 words): - **Production** (`production_equilibrium_exists`): for continuous z,η on the simplex satisfying Walras and zero-profit values, some p has z p≤η p in every market.
