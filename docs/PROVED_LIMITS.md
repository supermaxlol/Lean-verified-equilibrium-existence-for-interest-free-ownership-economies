# Proved limits: results that look like gaps but are not

| 883 | `ForwardVoting` | Voters who expect their own vote to change future votes strategically, and voting weights that change in ways the voter can exploit. | `below_best_plan`: a household below the equal share does best, at every date, under the constant plan `lo`. |
| 884 | `VotedPricedIssuance` | Bids chosen optimally given the price (here bids are a fixed rule of patience and shares), and a price that also clears a secondary market in existing units. | `transfer_sum_zero`: transfers add up to zero. Issuance moves value, it does not create it. |
| 885 | `GrantSaving` | The joint path with the borrowing limit binding (Part C uses the unconstrained patience step), uniqueness of the stationary distribution, and convergence to it. | `grant_total_wealth`: total wealth `X = W + H` moves by `X_{t+1} = R (X_t - c_t)`, with no grant term. |
| 886 | `HorizonConvergence` | That the Stage 874 equilibrium prices, which come from a fixed-point argument with general utilities, converge to the Stage 878 prices. Here prices are held at their stationary values. | `horizon_budget0`, `horizon_budget`: it meets every budget with equality. |
| 887 | `NoArbitrageIssue` | Bidders with market power, borrowing limits on bidders, and uncertainty about the firm's value. | `unitValue_sub`: `v(p) - p = (V₀ - p (1 + (1 - λ) γ)) / (1 + γ)`. |
| 888 | `TwoHouseholdJoint` | Three or more households; the speed of convergence. | `jointStep_two`: this is Stage 885's `jointStep` for `I = Fin 2`. |
| 889 | `HorizonGap` | A price sequence that clears the stock at every finite horizon, and its limit. | `holding_gap`: `a₀ - aH = a₀ (β^d - B) / (1 - B)`. Holdings fall short of `a₀` by this much. |
| 890 | `SincereVoting` | Weights that change with shares (Stage 882's general `wt`); coalitions that transfer shares outside the issuance step. | `rule_frozen`: under every issuance plan with rules in `[0, ∞)`, the vote at every date equals the vote at date 0. Issuance moves every share toward `1/n` but never across it, so nobody changes side. Today's vote cannot change tomorrow's. |
| 891 | `ShareWeightedVoting` | Other share-dependent weights, for example concave or capped votes. | `above_shrinks`, `below_grows`: under any issuance rule in `[0,1]`, the share weight above the equal share does not rise and the weight below does not fall. Issuance moves shares toward `1/n` and nobody crosses it. |
| 892 | `TwoHouseholdRate` | A sharp rate; rates for three or more households with unequal patience. | `g_diff`: `g x - g y = β₁β₂ (x - y) / (D x · D y)`. |
| 893 | `EqualPatienceN` | Unequal patience with three or more households. | `patience_equal`: with equal patience the saving step leaves shares unchanged. |
| 894 | `CashLimitedIssue` | Borrowing to bid; bidders who differ in cash or in value estimates. | `unitValue_sub_unitValue`: the post-sale unit value rises with the price, `v(p*) - v(p) = λγ (p* - p) / (1 + γ)`. |
| 895 | `ZeroSumShortfall` | Any welfare ranking of transfers. The model has no output, so a transfer is all a price can do here. | `holders_loss_eq_buyer_gain`: `(1 + (1 - λ)γ) (p* - v(p)) = λγ (v(p) - p)`. The holders' total loss against the no-arbitrage value equals the buyers' total gain. |
| 896 | `CashShareBidders` | Bidders who differ in value estimates; strategic bidding (bidders here take the price as given). | `total_bidderGain`: the bidders' gains add up to `(C / p)(v(p) - p)`. |
| 897 | `RankPreservation` | Any statement when the richer household is less patient; uniqueness of the resting point with unequal patience. | `issue_mono`: issuance keeps the order of shares. |
| 898 | `VaryingIssueConvergence` | Convergence when `λ_k → 1`; the path then may or may not converge, depending on how fast. | `gap_upper`: the deviation from equal shares is at most `ρ(λ̄)^t` times the first deviation. |
| 899 | `CashTransferFormula` | Any account of where the cash comes from. | `transfer_linear`: when cash is short, the transfer is `D (λγ p* - C) / (1 + γ)`. It falls linearly in `C` and reaches zero exactly where cash stops being short. |
| 900 | `CreditClosesGap` | Credit that charges interest; who supplies the credit and at what risk. | `credit_closes`: if `C + B ≥ λγ p*`, the price is `p*` and nobody gains at holders' expense. |
| 901 | `RankStrict` | Anything when the richer household is less patient. | `issue_strictMono`: issuance keeps strict order. |
| 902 | `HorizonGapLimit` | A finite-horizon clearing price sequence. | `holding_gap_tendsto`: at any date `t`, the holdings gap goes to zero as the remaining horizon `d` grows. The bound `a₀ β^d / (1 - β)` does not depend on `t`, so the speed is the same at every date. |
| 903 | `NoGrantConcentration` | That patience differences are fair or unfair; the model only shows the mechanics. | `jointStep_noGrant`: with `λ = 1` a date is just the saving step. |
| 904 | `GrantKeepsEveryone` | Where the shares settle with unequal patience and three or more households. | `floor_pos`: the Stage 885 floor `(1 - λ)γ / n / (1 + γ)` is strictly positive. |
| 905 | `VaryingJoint` | Convergence with unequal patience. | `jointPathV_simplex`: the path stays a share distribution. |
| 906 | `RankVarying` | Anything when the richer household is less patient. | `jointPathV_rank`: a household at least as patient and at least as rich stays at least as rich. |
| 907 | `ConstrainedEuler` | Existence of an optimum in general, and the case `β R > 1`. | `kkt_bound`: a plan meeting the Euler inequality, with equality where it saves, beats every no-borrowing plan up to the end term. |
| 908 | `StationaryHolder` | Ties at top patience and convergence from other starting wealth. | `stationary_forces_rate`: a household holding positive capital at a stationary point must have `β R = 1`. |
| 909 | `ConstrainedShares` | Several savers with different saving fractions. | `floor_any_saving`: every share is at least the floor from date 1, whatever the saving. |
| 910 | `ConstrainedJointState` | Convergence from other starting wealth; grants as wages. | `constrained_joint_state`: optimal plans and the share path they produce hold together. |
| 911 | `StationaryUniqueN` | Convergence to the resting point with unequal patience. | `fixed_secular`: the resting condition is one equation in `B`, strictly falling, so it has one root. |
| 912 | `RestingEquality` | Convergence under unequal patience. | `resting_equal_iff`: equal shares at rest exactly when patience is equal. |
| 913 | `GrowingGrantHandToMouth` | The case `β R > 1 + γ`. | `growth_widens_hand_to_mouth`: faster grant growth keeps hand-to-mouth households hand-to-mouth. |
| 914 | `ConstrainedWelfare` | Welfare comparisons across different discount factors. | `holder_gap`: at the same `β` the capital holder is strictly better off. |
| 915 | `SpendDownOne` | Spend-down plans longer than one date. | `explicit_saving`: the date-0 Euler equation has the closed-form solution `s = (β R W0 - y) / (R (1 + β))`. |
| 916 | `ModifiedGoldenRule` | Depreciation. | `golden_unique`: only one positive capital stock has `β R(K) = 1`. |
| 917 | `ProductionHolder` | Grants equal to wages from production. | `rstar_others`: every less patient household has `β R* ≤ 1`, so it does not hold capital. |
| 918 | `ConstraintLowersShares` | The size of the gap in closed form. | `unconstrained_above_floor`: without the limit every resting share is strictly above the floor. |
| 919 | `TopTieSplit` | Which split is reached from given starting wealth. | `tie_split_free`: every split `(θK, (1-θ)K)` between two tied households is a stationary state. |
| 920 | `SpendDownGeometric` | Existence of a nonnegative plan for every wealth; the choice of `n`. | `geometric_spend_down`: consumption falling at `β R` for `n` dates, then the grant, beats every no-borrowing plan. |
| 921 | `WageGrant` | Unequal labour (925), depreciation (922). | `resources_clear`: with wage-share grants, total consumption equals output. |
| 922 | `DepreciationGolden` | Wages with depreciation (923); paths. | `golden_unique_d`: one positive stock has `β R(K) = 1` with wear `δ`. |
| 923 | `DepreciationWage` | Paths away from the stationary state. | `resources_d`: consumption equals `A K^α - δ K`. |
| 924 | `OnlyTopHolds` | States that are not stationary. | `holders_are_top`: every holder in a stationary state has `β_i R = 1`. |
| 925 | `UnequalLabour` | Labour supply chosen by households. | `holder_gap_wage`: at equal labour the holder consumes more by exactly `(R* - 1) K*`. |
| 926 | `SpendDownOneExists` | That the ranges for all `n` cover every wealth. | `spend_down_exists`: on a closed-form range of wealth the one-date plan is optimal. |
| 927 | `ClosedLoop` | Accounting and convergence off the stationary state. | `closed_loop`: production, wages, plans, ownership, consumption `Y - δK` and `(1-δ)K + (Y - C) = K` together. |
| 928 | `FactorShares` | Welfare across different patience. | `holder_share`: the holder consumes `α + (1 - α)/n` of output. |
| 929 | `LabourIssuance` | Which weights to choose. | `labour_shares`: non-savers hold `(1 - λ) γ ℓ_i / (1 + γ)`. |
| 930 | `TieContinuum` | Which rest point is reached in general. | `tie_distinct`: distinct splits give distinct rest points. |
| 931 | `LargeEconomy` | Infinitely many households. | `floor_limit`: each floor tends to zero as `n` grows. |
| 932 | `PatienceSpillover` | Welfare ranking for the holder. | `spillover`: a more patient holder raises every non-holder's wage. |
| 933 | `IssuanceLevers` | Which `(λ, γ)` to choose. | `floor_zero_iff`: the floor is zero exactly when `λ = 1` or `γ = 0`. |
| 934 | `LabourAlignment` | Labour supply chosen. | `aligned`: non-savers' ownership stands in the ratio of their wage incomes. |
| 935 | `TFPSpillover` | The transition between technologies. | `return_same`: productivity does not change `R*`. |
| 936 | `CapitalOutput` | Paths. | `capital_output`: `K/Y = αβ/(1 - β(1 - δ))`. |
| 937 | `DynamicEfficiency` | That `K_gold` maximises sustainable consumption. | `below_golden`: `K*_δ < K_gold` for `δ > 0`. |
| 938 | `SavingRate` | Saving rates off the stationary state. | `saving_rate_below_alpha`: the investment rate is below `α`. |
| 939 | `TieEqualStep` | Unequal saving fractions. | `diff_step`: one step scales the gap by `(1+λγ)/(1+γ)` over the savers' total. |
| 940 | `TieConvergence` | Unequal saving fractions; that equal fractions are chosen. | `gap_vanishes`: the gap between tied savers tends to zero when `γ > 0`, `λ < 1`. |
| 941 | `TieLimitShares` | The limit under unequal fractions. | `share_limit`: every tied saver's share tends to `M / k`. |
| 942 | `TieNoMixing` | Unequal saving fractions. | `no_convergence`: with `λ = 1` a date-one gap never closes. |
| 943 | `PathResources` | That the choices are optimal, or that consumption stays non-negative. Those are the household problem, not the accounting. | `income_total`: total household income is `(1 - δ) K + Y`. Production pays out exactly what it makes, and the undepreciated stock comes back to its owners. |
| 944 | `ClosedLoopLabour` | Labour is still given, not chosen. The statement is at the stationary state; the date-by-date accounting off it is Stage 943. | the closed loop with unequal labour |
| 945 | `TransitionPath` | Optimality of the policy is Stage 946 (Euler equation and transversality; sufficiency among all feasible paths is not proved). Depreciation below one and several households with unequal patience are not covered. | `path_pos`: the stock stays positive. |
| 946 | `TransitionEuler` | That these conditions make the path optimal among all feasible paths (sufficiency) is not proved in this stage. Several households, depreciation below one, and wages are not covered. | `resources`: `c_t + K_{t+1} = A K_t^α` at every date. With `δ = 1` nothing is left of the old stock, so output splits into consumption and next-date capital. |
| 947 | `TransitionOptimal` | The limit statement is Stage 948. | `rpow_concave`: `a^α ≤ b^α + α b^(α-1) (a - b)` for `a, b > 0`, `0 ≤ α ≤ 1`. |
| 948 | `TransitionValue` | Depreciation below one, several households, and paths whose utility sums do not converge. | `log_cons`: `log c_t = log ((1 - α β) A) + α log K_t`. |
| 949 | `TransitionWages` | That the other households are right not to save along the path. Stage 950 shows this fails when capital starts low. | `rgross_one`: with `δ = 1`, `R(K)` is the marginal product. |
| 950 | `TransitionWorkersSave` | The equilibrium transition with several saving households. That is open. | `mpk_large`: if `K^(1-α) < b α A`, then `b · α A K^(α-1) > 1`. |
| 951 | `SolowStep` | The saving share `s` is fixed, not chosen. Convergence is Stage 952. | `kss_pos`, `kss_pow`: the rest stock `K_s = (s A / δ)^(1/(1-α))` is positive and `K_s^(1-α) = s A / δ`. |
| 952 | `SolowConverge` | That the fixed share `s` is optimal. With `δ < 1` the optimal policy has no closed form; its convergence is open. With `s = α β` and `δ = 1` this is the optimal path of Stages 945 to 948. | `up`: from below the rest stock, the path rises and stays below it. |
| 953 | `LabourChoice` | Labour supply inside the full economy, where `w` and `m` depend on the capital stock. Stage 954 gives the corner case and how labour responds to non-labour income. | `lstar_mem`: when `φ m ≤ w`, the choice `ℓ* = (w - φ m) / ((1 + φ) w)` lies in `[0, 1)`. |
| 954 | `LabourIncomeEffect` | The joint fixed point of labour choice, wages, saving and ownership. That is open. | `corner`: if non-labour income is large, `w ≤ φ m` with `m > 0`, then not working is optimal: `u(ℓ) ≤ u(0)` for every `ℓ ∈ [0, 1)`. |
| 955 | `UnequalSaveClosed` | Issuance with an equal part (`λ < 1`) and unequal fractions. That is open. | `pos_mass`: if some starting share is positive, `∑ κ_j^t s_{0,j} > 0` at every date. |
| 956 | `UnequalSaveTakeover` | Unequal fractions with an equal part of issuance (`λ < 1`). The issuance floor of Stage 909 still applies there, so no one is driven to zero, but the limit is open. | `bound`: `s_{t,j} ≤ (κ_j / κ_{i0})^t · s_{0,j} / s_{0,i0}`. |
| 957 | `WorkersInelastic` | Households with capital income choose differently (Stages 954 and 958), so for them the weights are not wage-free. | `wage_free`: the chosen hours of a wage-only household are the same at every wage. |
| 958 | `HolderLabour` | The joint fixed point in which the holder's hours feed back into output, wages and the stationary stock. That is open. | `holder_income_pos`: the holder's net capital income is positive. |
| 959 | `SolowBridge` | That a fixed share is optimal when `δ < 1`. It is not, in general. | `step_eq`: with `δ = 1` and `s = αβ`, one step of the fixed-share rule is one step of the optimal path. |
| 960 | `SolowGoldenSaving` | Anything about welfare along the path to the rest stock. | `log_cons`: `log c(s) = log(1 - s) + log A + α/(1-α) · log(s A / δ)`. |
| 961 | `TwoSaverSplit` | Uniqueness of the split (Stage 962) and convergence to it from any start. | `step_fin2`: `g` is exactly the share step of Stage 909 for two households. |
| 962 | `TwoSaverUnique` | Convergence of the share path to this split from any start. That is open. | `fixed_poly`: `g(x) = x` gives `h(x) = (1 + γ) x D(x) - (1 + λγ) κ₁ x - c D(x) = 0`. |
| 963 | `TwoSaverMonotone` | The limit. That is Stage 964. | `ratio_mono`: the saving-weighted share `κ₁ x / (κ₁ x + κ₂ (1 - x))` is increasing on `[0, 1]`. |
| 964 | `TwoSaverConverge` | A rate of convergence, and the case of three or more savers. | `limit_fixed`: if the share path converges, its limit is a fixed point of `g`. |
| 965 | `HolderFixedPoint` | That the wage and `ρ` are themselves set by the same equilibrium. Stage 966 does this at the stationary state only. | `fixed`: `L* = w((1 + φ) L_w + 1) / ((1 + φ) w + φ ρ)` solves it. |
| 966 | `LabourCapitalCRS` | The same loop off the stationary state, along a transition path. | `scale`: `A (k L)^α L^(1-α) = L · A k^α`. Output per unit of labour depends only on `k`. |
| 967 | `ManySaverReduce` | That a solution exists (Stage 968) or is unique (Stage 969). | `mass_pos`: on the simplex, the saving mass `M = ∑ κ_j s_j` is positive. |
| 968 | `ManySaverExist` | Uniqueness is Stage 969. Convergence of the `n`-saver path from any start is not proved for `n > 2`. | `den_mono`: each `den_i(M)` rises with the saving mass `M`. |
| 969 | `ManySaverUnique` | That paths converge to it from every start (proved only for two savers, Stage 964). | `F_anti`: where every `den_i(M)` is positive, `F` strictly falls as the saving mass rises. |
| 970 | `ManySaverOrder` | A formula for the split in terms of the `κ_i` alone. | `order`: a saver who saves a strictly larger fraction holds a strictly larger share. |
| 971 | `ManySaverUnequal` | How large the gap is as a function of the `κ_i`. | `uniform`: if every household saves the same fraction, every share is `1/n`. |
| 972 | `CommonSavingShock` | Anything about shocks that hit households in different proportions. | `saveStep_scale`: the saving step depends on the `κ_i` only through their ratios. |
| 973 | `ManySaverBounds` | That the ceiling is reached. | `ceiling`: every share is at most `(1 + λγ + (1-λ)γ/n) / (1 + γ)`. This does not depend on the saving fractions: however frugal one household is, the equal part of issuance caps its share strictly below `1` when `n ≥ 2` and `λ < 1`. |
| 974 | `HolderHoursResponse` | Responses of the wage or of `ρ` themselves (they are taken as given). | `hours_formula`: the holder's hours are `L* - L_w = (w - φρL_w)/((1+φ)w + φρ)`. |
| 975 | `JointResources` | That consumption equals income out of steady state. | `resources`: holder consumption `ρL + w(L - L_w)`, worker consumption `w L_w` and replacement of worn capital `δ k L` add up exactly to output `A (kL)^α L^(1-α)`. |
| 976 | `HolderIdleThreshold` | Any statement away from the stationary state. | `ratio`: `α w (1 - β) = (1 - α) ρ (1 - β(1-δ))`. The ratio `ρ / w` does not depend on `A`. |
| 977 | `JointUnique` | That the economy reaches this state from any start (the transition with chosen labour is open). | `unique`: suppose `k > 0` satisfies the patient holder's Euler condition `β R(k) = 1`, and `L` satisfies the labour fixed point `L = L_w + ℓ*(w(k), ρ(k) L, φ)` with `ρ(k) = (R(k) - 1) k`. Then `k = k*` and `L = L*`. |
| 978 | `JointHolderHours` | The corner case is not re-solved here: when the condition fails, the formula gives negative hours, and the true choice is zero hours (Stage 965, `idle_if`). | `hours_nonneg_iff`: the holder's stationary hours are non-negative exactly when `φ L_w α (1-β) ≤ (1-α)(1 - β(1-δ))`. |
| 979 | `RamseyConcave` | Existence of an optimal path from an arbitrary start. | `fK_concave`: `f(a) ≤ f(b) + R(b)(a - b)` for `a, b > 0`, where `R(b) = 1 - δ + α A b^(α-1)` is the gross return of Stage 937. So `R` is the slope of `f`, and `f` lies below each tangent. |
| 980 | `RamseySufficient` | That an Euler path with transversality exists from every `K_0`. | `gain_bound`: the discounted utility gain of `k` over `k^p` up to `T` is at most `-β^T (k_{T+1} - k^p_{T+1}) / c^p_T`. |
| 981 | `RamseyStationary` | The optimal path from `K_0 ≠ k*` when `δ < 1` (no closed form is known to us, and existence is not proved here). | `cstar_pos`: `c* > 0`. |
| 982 | `GoldenCompare` | Anything about paths away from the stationary state. | `kgold_pos`, `mpk_kgold`: `k_g > 0` and `α A k_g^(α-1) = δ`. |
| 983 | `EulerDirection` | That an Euler path from a given `K_0` converges to `K*_δ` (the saddle path is not constructed here). | `mpk_anti`: the marginal product `α A K^(α-1)` strictly falls as `K` rises. |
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
| 878 | `StationaryOwnershipEquilibrium` | If some `q` has `q A ≥ q` and `q · cb > 0`, no stock reproduces a positive multiple of the basket, so no stationary equilibrium with positive consumption exists (`no_stationary_equilibrium`). | If `A` and `(1 + π) A` are productive and `β (1 + π) = 1`, the reproduction path is a stationary ownership equilibrium (`stationary_ownership_equilibrium`). |
| 879 | `BalancedGrowth` | If some `q` has `q ≤ (1 + γ) q A` and `q · c > 0`, no stock supports balanced growth at factor `1 + γ` (`no_balanced_growth`). | A productive `A` supports balanced growth at some `γ > 0` with positive stock and consumption (`positive_balanced_growth`). |
| 880 | `GrowingFundedEquilibrium` | Without `β (1 + π) = 1 + γ` the growing plan is not shown optimal; the failure side of 879 applies to the growth hypothesis. | If `(1 + γ) A` is productive, `(1 + π) A` is productive by rows and `β (1 + π) = 1 + γ`, a growing equilibrium with a reserve-carrying fund exists (`growing_funded_equilibrium`). |
| 881 | `ReciprocalOwnership` | If a share starts more than `c` from equal, no fixed issuance rule ends within `c` and pro rata (`no_fixed_rule`); the Herfindahl index has no exact transition rule when saving rates differ (`macro_not_exact`). | The reciprocal rule ends within `c` of equal and pro rata from any start (`reciprocal_settles`). |
| 882 | `VotedOwnership` | Under pro rata compounding with optimal saving, a less patient household's share tends to zero (`impatient_share_vanishes`); a myopic vote never switches rules (`vote_constant_fixed_weights`, `vote_constant_share_weighted`), so it never reaches the 881 goal from outside the band. | An equal part floors every share (`equal_part_positive`); the most mixed rule wins every pairwise vote iff weight below the mean exceeds weight above (`low_beats_iff`). |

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
- a productive input-output matrix for reproduction (876), stationary equilibrium (878) and balanced growth (879), the growing funded equilibrium (880).

Together with the positive results, they give the exact boundary of what holds.

## Rule

When a stage note states one of these as "Not claimed", it is listed here and not as an open problem.
