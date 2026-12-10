# Proved limits: results that look like gaps but are not

Last updated 2026-12-08.

Every entry below is a **proved fact**, mostly a counterexample, and each one is machine-checked in Lean with 0 errors,
no `sorry`, and standard axioms only. Each one says that a stronger statement is **false** in general, or that a model
breaks outside a range. None of them is an open problem. **Do not try to "close" them**; doing so would mean proving
something false.

How to read them: a proved limit marks the boundary of a theorem. A positive result next to it says what *does*
hold, usually under an extra condition. The extra condition is needed, not a weakness of the proof.

| Stage | Lean file (`formal/`) | What is proved false (or breaks) | What holds instead |
|---|---|---|---|
| 542 | `ForeseenCounter` | Stage 534's increasing-differences condition fails in general for stage 524's values, even with common beliefs and log utility. In random 2–7-household economies, about 8% violate it. | A foreseen rate still exists (520). Stage 550 replaces the condition with continuity of favourites. |
| 663 | `FisherPrices` | The allocation in a Fisher market is not unique when households are identical (they can swap holdings). | Prices and each household's certainty equivalent are unique (663–675). |
| 666 | `PortfolioUnique` | With redundant issues (two portfolios with the same payoffs), the holdings themselves are not pinned down. | State wealth (all that matters for payoffs) is unique. Holdings are unique when no issue is redundant (`portfolio_unique`). |
| 697 | `ProfileUnique` | The voted control profile is not unique in general: a self-fulfilling favourite (fav τ = τ) makes every profile foreseen (`not_unique`). | Existence (657). Uniqueness with a selection (707/721). Learning from the bottom reaches the least profile (756). |
| 731 | `ResaleUnique` | Without strictly rising outside supply, the resale clearing set is an interval, not a point. | With strictly rising outside supply, the clearing price is unique. |
| 756 | `LeastFromBottom` | When voting weights react to the profile (against the favourites), learning can cycle for ever even though a foreseen profile exists (`reacting_cycle`). | With fixed weights and monotone favourites, learning from the bottom reaches the least foreseen profile. |
| 758 | `VoteMonotone` | Without aligned favourites the value of the vote need not be monotone. Example: valuation m(1 − m), so val(1/2) = 1/4 > 0 = val(1) (`vote_not_mono`). | With nonnegative, nondecreasing payoffs and aligned favourites the value is monotone (`vval_mono`); Tarski gives least and greatest effort. |
| 759 | `ReserveSaving` | The β savings rule is not optimal when a lump sum y > 0 arrives every period: consumption growth is βR + y/X_t, above the βR that the log Euler equation requires (`lumpsum_not_euler`). | The β-rule is optimal without lump-sum income. With it, 751's rule is a behavioural rule, not an optimum. |
| 765 | `StepMultiple` | Without the monotone ratio of 656 the step is not unique: with one household and one state, `c(A) = γy − (1 + γ)A` makes every `A ∈ (0, γy/(1 + γ))` a step (`continuum`), and voted rates form a continuum too (`rates_continuum`). | With the monotone ratio the step is unique (656). With one state, the slope bound Σ k_h/(1+γ_h) < 1 also gives uniqueness (785). |
| 762 | `ShockRange` | The price-impact shock model is ill-posed when wealth can exceed 2: the admissible rate κ = 1 − 2/W sends next wealth to 0, so the log reward is −∞ (`ill_posed`). This is a limit of the model, not of the proof. | For shocks up to R < 2 the range (0, R] is invariant, and the optimal-policy theorem holds there (762, 766). |
| 788 | `FundedReturn` | Production cannot finance the fund in a joint-failure state: if every listed project pays zero, the fund's dividend is zero (`dividend_zero_of_fail`). | With a per-state yield floor `r₀ > 0` for every issue, the dividend has the positive floor `g₀ r₀ min(k₀, m/Q̄)` (792). |
| 767 | `KernelSplit` | With incomplete markets, households with different beliefs or risk aversion do **not** share one pricing kernel. Two log households, two states, one safe bond: their kernels differ. | Each holder prices by its own kernel (602). Kernels agree on every payoff built from commonly held projects and coincide when payoffs span the states (784). |
| 773 | `HalfWeightTie` | At the half-weight knife edge of 658 the voted rate is not unique: every rate in [1/4, 3/4] is undefeated (`interval_undefeated`). | Off the knife edge the rate is unique. The tie rule of 653 is needed, not removable. |
| 785 (part iv) | `StepSlope` | At the boundary Σ k_h/(1+γ_h) = 1 (increasing returns), the step is not unique: every A ∈ (0, 1) is a step (`continuum`, `continuum_opt`). | Below the boundary (Σ k_h/(1+γ_h) < 1) the step is unique (`step_unique`). |
| 800 (part 7) | `LaterClose` | If the evidence certificate reads the state, the evidence-gated path is not continuous in the initial state, even with a continuous step and a closed certified set (`cert_breaks`: step `p ↦ p + 1`, certificate `p ≥ 0`, jump at 0). | With a certificate that reads only the date's evidence and shock, every date's state is continuous (799 `gpath_cont`) and the whole later-date stream is priced forward (800). |
| 801 (iv, v) | `SustainablePayout` | Every payout share above ρ* = min(1, (I − Tκ)/(T(1 − κ))) takes the steady fund below the reserve target (`feasible_iff`, `best_payout`). | Shares in [0, ρ*] meet the target; ρ* pays the most. |
| 802 (iv) | `FairShares` | With no dividend (D = 0), fair payout shares but unfair claim shares, and claims actually paid, some member receives strictly less than it contributes (`unfair_loses`). | Fair shares ω = θ = τ/S: every member receives at least its contribution (`fair_voluntary`). |
| 803 (iii) | `TrancheContract` | A tranche price above B₀ − T breaches the reserve at once; a new steady fund below T breaches it at some date (`reserve_sharp`). | Price in [v_s, B₀ − T] with steady fund ≥ T keeps the fund above T at every date (`reserve_safe`, `trade_exists`). |
| 805 (i, iv) | `ClaimsIncentive` | With verification v < b/(b + k) every member without a loss files a false claim (`ic_iff`, `dishonest_excess`); honest claims E ≥ (1 − ρ)I cannot be covered by any cap κ < 1 (`kstar_lt_one`). | v ≥ b/(b + k) makes false claims unprofitable; κ ≥ κ* covers E when E < (1 − ρ)I. |
| 806 (ii) | `ConstitutionEquilibrium` | No constitution that covers the honest claims E pays out more than I − E (`payout_bound`); the constitution attaining it is not unique. | (ρ̂, κ̂) = ((I − E)/(I + T), E/(T + E)) attains I − E with steady fund I + T. |
| 811 (ii) | `ObsolescenceGap` | If obsolescence outpaces amortisation (m < δ), a collateral gap opens at some date however small the debt, and persists (`gap_opens`, `gap_persists`). | Amortisation at least the obsolescence rate (δ ≤ m) never has a gap (`gap_never`); an ownership share never has one (`own_no_gap`). |
| 812 (ii, v) | `ObsolescenceReserve` | Retention r with r·y < δ̄ makes capacity fall every period at depreciation δ̄ (`own_sharp`); fixed debt service above the net yield exhausts capacity at a finite date (`debt_exhausts`). | Retention r ≥ δ̄/y keeps capacity on every path bounded by δ̄ (`rstar_protects`). |
| 816 (iv) | `AllocationVote` | A levered owner (stake max(V − D, 0)) prefers a risky use of lower expected value: debt 10, safe use 10, risky use 0 or 18 (`risk_shift_example`). | Members paid in proportion to value rank allocations as value does and choose the optimum unanimously (`same_ranking`, `unanimous_opt`). |
| 818 (ii) | `LossReserve` | A reserve target T < T* = max_ω (L(ω) − C)⁺ leaves some state underpaid (`short_iff`). | T ≥ T* pays every state in full (`full_iff`). |
| 825 (ii) | `UnanimousTranche` | A tranche price above the least patient member's valuation D/(1 − δ_min) makes that member worse off (`unanimous_iff`). | A price at most D/(1 − δ_min) is accepted by every member (`unanimous_trade`). |
| 826 (ii, iii) | `RepeatedShocks` | Under repeated claims, meeting the one-date condition is not enough: a run of consecutive excesses totalling more than T leaves a date underpaid (`all_paid_iff`). | T at least the largest run total pays every date (`least_dynamic_reserve`). |
| 829 (ii) | `ReserveChoice` | A capacity below the largest claim leaves some claims path unpaid at some date, whatever the finite reserve (`covers_iff`, `drains`). | A capacity at least `Lmax` pays every path with any reserve `T ≥ 0` (`covers_any_T`). |
| 833 (iii) | `ConstitutionUnique` | The optimal energy allocation and the best evidence test need not be unique: two energy uses of equal value give two optimal allocations; with `α ≡ 0`, `β ≡ 0` every test gives the same inflow (`alloc_not_unique`, `test_not_unique`). | Every number paid out (value, yield, foreign share, dividend, inflow, return, contributions) is unique (`numbers_unique`). |
| 835 (iii, iv) | `ConstitutionTransition` | Capacity that stays at least `a > 0` below the claims bound from some date on defeats every finite reserve (`persistent_gap_fails`); keeping the old capacity `k` dates after the bound rises from `L0` to `L1` fails when `k (L1 − L0) > T` (`phase_in`). | A phase-in with `k (L1 − L0) ≤ T` covers every claims path (`phase_in`); capacity at the bound always covers (`coversTV_of_le`). |
| 847 (iii) | `DynamicIntegratedEconomy` | Date-by-date budgets without intertemporal credit can fail Pareto efficiency even when physical reserve storage is available inside a fund (`integrated_date_budgets_inefficient`: in `ineffEconomy`, every integrated equilibrium gives utilities `≤ (42, 16)` while a feasible reallocation gives `(45, 27)`). | Whenever households are also optimal on single intertemporal value budgets (aligned intertemporal shadow prices), the integrated equilibrium is Pareto efficient (`integrated_first_welfare`). |
| 849 | `ConcaveSMDImpossibility` | Continuous, non-Lipschitz Walrasian excess demand need not admit an exact finite concave rationalisation (`non_lipschitz_no_concave_decomp`: `zWave` on `Pε ⊂ Cap` for `Fin 2` cannot be decomposed by any finite number of concave, strictly-increasing-in-`1` utilities on any convex domain, including `Set.univ` and `ℝ_+²`). | Every Lipschitz demand on `Pε` has an exact finite concave decomposition (763); every continuous demand is uniformly approximated by finite concave economies (783) and exactly rationalised by strictly monotone, strictly quasi-concave utilities (647–648). |
| 851 (i, ii) | `UniquenessBoundaries` | Across state distributions, Stage 836's multi-state step bound `Σ k_h < 1` cannot be relaxed to `Σ k_h/(1+γ_h) < 1`: for every `γ > 0` and `k > 1` there is a two-state economy with two positive equilibria `A₁ = 1 < 2 = A₂` (`multi_state_bound_sharp`). On `S = Bool`, the antitone map `Φ(v₁, v₂) = (1/v₂, 1/v₁)` has a continuum of positive fixed points `{(t, 1/t)}` (`anti_multi_not_unique`). | Below `Σ k_h < 1` the multi-state step is unique (836); in one state `Σ k_h/(1+γ_h) < 1` is sharp (785). An antitone multi-state map satisfying strict sub-inverse-homogeneity `μ · Φ(μ • V) < Φ V` has a unique positive fixed point (`fixed_unique_anti_multi`, `forward_unique_anti_multi`). |
| 852 | `OwnershipLiquidityEfficiency` | Liquidity-restored Pareto efficiency fails when future income is inalienable (`inalienable_income_inefficient`) or traded shares do not span operating states (`incomplete_span_inefficient`). | Under capitalization, spanning and strictly interior equity holdings, the liquid ownership equilibrium is Pareto efficient (`liquid_ownership_pareto_efficient`), witnessed by `capitalized_liquid_efficient_witness`. |
| 853 | `RiskSharingContracts` | No unbacked default-free contract pays above `min_d X d` in some state (`no_unbacked_safe_payoff_above_min`); a promised floor above `X d + B d` in some state cannot be met from revenue plus reserves (`reserve_floor_capacity_boundary`). | Funded physical reserves raise the zero-default floor to `inf_d (X d + B d)`; nonlinear default-free sharing strictly Pareto-dominates linear equity for both sides when marginal-rate ratios differ. |
| 854 | `EndogenousEntryScale` | Competitive price-taking equilibrium need not exist under indivisible fixed setup costs (`fixed_cost_nonexistence`). | With convex decreasing-returns technologies, entry has the exact threshold `a * C < R` and a unique optimal scale, witnessed by `selective_entry_witness`. |
| 855 | `AdversarialEvidenceGE` | Without an active challenger, unanimous false reporting persists for arbitrarily large stake (`unchallenged_collusion_persists`); external bribery breaks attestation whenever false-claim value exceeds `k * (R_val + S_val)` (`bribery_breaks_under_low_stake`). | With an active challenger there is a unified equilibrium that is challenger-profitable, truth-dominant and bribe-proof (`integrated_collusion_proof_equilibrium`); the bribe threshold is exact (`bribe_proof_iff`). |
| 856 | `PriceOfTimeAndRiba` | Incomplete equity-only markets admit no unique implied risk-free rate (`no_unique_implied_riskfree_rate`): two households can price one risky asset identically yet carry strictly different shadow rates (`household_shadow_rates_strictly_differ`). | In spanning markets the own-rate of time value is derived exactly from real equity returns (`price_of_time_from_ownership_return`, Theorem B); complete prepaid *salam* markets reproduce the Arrow–Debreu lifetime budget set (`salam_arrow_debreu_equivalence`, Theorem D). |
| 857 | `DrezeScaleInvariance` | Stage 846's fixed cross-date unit weights are not invariant to per-date price rescaling: budgets are unchanged while the optimal production plan flips (`stage846_not_rescale_invariant`). | Drèze shareholder-MRS valuation is exactly per-date rescale invariant for valuation, fund objectives and full equilibria (`dreze_sequential_equilibrium_exists`); unanimity still needs spanning (`dreze_heterogeneous_mrs_witness`). |
| 861 | `AverageRewardReserveControl` | Without a one-step minorization, average-reward Bellman iteration need not contract in span seminorm: a two-regime swap system oscillates (`exists_bool_nonminorized_swap_noncontractive`). | Under the Doeblin minorization the span contraction gives geometric convergence to the average-cost optimality equation. |
| 867 | `SeveralFundSharpness` | Stage 845's condition `n_f L_f < m_f²` is not necessary for several-fund uniqueness: an explicit witness violates it (`49/9 < 500/3`) yet has a unique equilibrium (`stage845_bound_not_necessary_witness`). | Several-fund returns are unique unconditionally for every `n ≥ 0` (`returns_unique_unconditional`). |
| 868 | `LogPlusOverlapBoundary` | For non-CRRA `LogPlusOverlap` with `RRA > 1`, equilibrium uniqueness fails inside `GEq`: the explicit `gRamp` economy has three distinct equilibria at `(1/2, 1/2)`, `(2/3, 1/3)`, `(1/3, 2/3)` (`logplus_rra_gt_one_three_equilibria`), and the single-household Law of Demand fails by `29/6936`. | Under `RRA ≤ 1` (`w ↦ w g'(w)` non-decreasing) state wealths and active prices are unique (851, `logplus_le_one_sharp_boundary` package). |
| 870 | `CESGrossSubstitutesBoundary` | CES excess demand with `σ < 1` never satisfies strict gross substitutes on `PFin` (`ces_below_one_fails_grossSub`); at `σ = 1/3` there are three distinct strictly positive normalised equilibria (`ces_below_one_three_equilibria`). | For heterogeneous CES with every `σ_i ≥ 1`, gross substitutes hold and the equilibrium on `PFin` is unique (`cesExcess_grossSub_of_ge_one`, `ces_unique_equilibrium_on_PFin`). |
| 876 | `SelfReproduction` | If some row vector `q` has `q A ≥ q` and `q · c > 0`, no non-negative gross output meets `x = A x + c` (`no_reproduction`); a one-good economy with `A = 1` reproduces no positive consumption (`no_reproduction_one_good`). | If `A` is productive, every non-negative consumption has a reproducing stock (`leontief_solution`, `reproduction_path`); productivity is equivalent to a non-negative inverse of `1 - A` (875, `hawkins_simon`). |

## Why these matter

They are part of the result, not unfinished work. Each one shows that an assumption in a neighbouring theorem cannot be
dropped:
- strict rise of outside supply (731);
- no redundant issues (666);
- a selection or tie rule (697, 773);
- fixed weights (756);
- aligned favourites (758);
- no lump-sum income for the β-rule (759);
- wealth bounded below 2 (762);
- the monotone ratio or a slope bound for a unique step (765);
- a yield floor in every state for a positive dividend (788);
- spanning for a common kernel (767);
- strict slope bound (785);
- a certificate that does not read the state, for forward valuation of later dates (800).
- a payout share at most ρ* (801), fair claim shares without a dividend (802), a tranche price within the reserve slack (803);
- verification at least b/(b + k) and honest claims below (1 − ρ)I (805); payout at most I − E for a covering constitution (806).
- amortisation at least the obsolescence rate (811), retention at least δ̄/y (812), payment in proportion to value (816).
- a reserve at least T* (818), a price at most the least patient member's valuation (825), a reserve at least the largest run of excess claims (826), a capacity at least the largest claim under the every-path criterion (829);
- aligned intertemporal shadow prices for Pareto efficiency of sequential date-by-date equilibria (847);
- Lipschitz regularity (or dropping concavity to strict quasi-concavity / approximation) for exact SMD rationalisation (849);
- `Σ k_h < 1` across state distributions for multi-state step uniqueness, and strict sub-inverse-homogeneity for multi-state antitone forward uniqueness (851);
- spanning and interior equity holdings for liquidity-restored efficiency (852);
- funded capacity `X d + B d` for default-free floors (853);
- convexity (no indivisible fixed costs) for competitive entry equilibrium (854);
- an active challenger and stake above the `k * (R + S)` threshold for attestation (855);
- spanning/complete markets for a unique implied risk-free rate (856);
- shareholder-MRS weights for per-date rescale invariance (857);
- Doeblin minorization for average-reward span contraction (861);
- `RRA ≤ 1` for `LogPlusOverlap` uniqueness, and `σ ≥ 1` for CES gross substitutes (868, 870);
- a productive input-output matrix for reproduction (876).

Together with the positive results, they give the exact boundary of what holds.

## Rule

When a stage note states one of these as "Not claimed", it is listed here and not as an open problem.
