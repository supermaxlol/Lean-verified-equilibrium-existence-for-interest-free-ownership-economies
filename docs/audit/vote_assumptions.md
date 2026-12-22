# Vote assumptions

Source branch: `closure-core-votes-a2l9wo` at `37f9ded`.

Author: Shehzad Ahmed.

## Exact Lean statements

Context for `vote_equilibrium_exists`:

```lean
variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
variable {E : VoteEcon I κ J} {alo ahi blo bhi : ℝ} (h : VHyp E alo ahi blo bhi)
variable [Nonempty I]
```

Context for `owners_keep_scarce`, `workers_build_full` and `levy_moves_to_capital`:

```lean
variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
variable [DecidableEq J] [Nonempty I] {E : VoteEcon I κ J} {alo ahi blo bhi : ℝ}
  (h : VHyp E alo ahi blo bhi) {z : Path} (hz : IsVoteEq E alo ahi z)
include h hz
```

### `vote_equilibrium_exists`

```lean
theorem vote_equilibrium_exists (hw : ∀ j, Continuous fun x => E.rule.weights x j) :
    ∃ z, IsVoteEq E alo ahi z := by
```

### `votes_change_economy`

```lean
theorem votes_change_economy :
    (∃ z, IsVoteEq shareE (3 / 5) (6 / 7) z) ∧ (∃ z, IsVoteEq headE (3 / 5) (6 / 7) z) ∧
    ∀ zs, IsVoteEq shareE (3 / 5) (6 / 7) zs → ∀ zh, IsVoteEq headE (3 / 5) (6 / 7) zh →
      -- the levy: wages under votes by claims, capital income under equal votes
      (zs 0 1 = 0 ∧ zs 1 1 = 0) ∧ (zh 0 1 = 1 ∧ zh 1 1 = 1) ∧
      (wV shareE zs 0 = 45 / 16 ∧ wV headE zh 0 = 15 / 4) ∧
      -- capital
      (53 / 50 < KV shareE zs 1 ∧ KV headE zh 1 < 43 / 50) ∧
      -- compute: scarce with a rent, or built up to demand with none
      (CV shareE zs 1 < computeAt shareE.P (KV shareE zs 1) ∧ 0 < rnV shareE zs 1) ∧
      (CV headE zh 1 = computeAt headE.P (KV headE zh 1) ∧ rnV headE zh 1 = 0) ∧
      -- output
      (15 < YV shareE zs 1 ∧ YV headE zh 1 < 29 / 2) ∧
      -- ownership: the owner started with two thirds
      (xV shareE zs 0 0 = 2 / 3 ∧ xV headE zh 0 0 = 2 / 3) ∧
      (xV shareE zs 1 0 < 2 / 3 ∧ 2 / 3 < xV headE zh 1 0) := by
```

### `owners_keep_scarce`

```lean
theorem owners_keep_scarce (t : ℕ) (hJ : 0 < useful E z t) {S : Finset I}
    (hS : VotingPower.Decisive (E.rule.weights (xV E z t)) E.rule.quota S)
    (hg : ∀ j ∈ S, E.ℓ j = 0) :
    CV E z (t + 1) < computeAt E.P (KV E z (t + 1)) ∧ 0 < rnV E z (t + 1) := by
```

### `workers_build_full`

```lean
theorem workers_build_full (t : ℕ) (hJ : 0 < useful E z t) {S : Finset I}
    (hS : VotingPower.Decisive (E.rule.weights (xV E z t)) E.rule.quota S)
    (hg : ∀ j ∈ S, xV E z t j * (E.bc * RV E z (t + 1))
      < uc E.P * (E.ℓ j * (1 - E.P.α - E.P.γ - (1 - z (t + 1) 1) * E.lam (t + 1))
        - xV E z (t + 1) j * (1 - E.P.α - E.P.γ + z (t + 1) 1 * E.lam (t + 1)))) :
    z t 2 = 1 := by
```

### `levy_moves_to_capital`

```lean
theorem levy_moves_to_capital (hrule : E.rule = VotingRulesOnMenu.majorityRule) {w : I}
    (hw : E.ℓ w = 1) (hβ : ∀ k, k ≠ w → E.P.β k < E.P.β w) (hone : ∃ k, k ≠ w) (hlm : ∀ t, 0 < E.lam t) :
    ∃ T, ∀ t ≥ T, z t 1 = E.thi := by
```

### `slack_NEGATIVE`

```lean
theorem slack_NEGATIVE : (∃ z, IsVoteEq slackE (3 / 5) (6 / 7) z) ∧
    ∀ z, IsVoteEq slackE (3 / 5) (6 / 7) z →
      rnV slackE z 0 = 0 ∧ (∀ θ j, payI slackE z 0 θ j = payI slackE z 0 (z 0 2) j) ∧
      IV slackE z 0 = 0 ∧ CV slackE z 1 = 304 / 5 := by
```

### `unpayable_split_NEGATIVE`

```lean
theorem unpayable_split_NEGATIVE :
    ¬ (1 - heavyE.tlo) * heavyE.lam 0 < 1 - heavyE.P.α - heavyE.P.γ ∧
    (∀ z : Path, (∀ t, z t 0 ∈ Set.Icc (1 / 10 : ℝ) (9 / 10)) →
      (∀ τ ∈ Set.Ioc (0 : ℝ) 1, Carries heavyE.rule (xV heavyE z 0) (payT heavyE z 0) 0 τ) ∧
      (z 0 1 = 0 → wV heavyE z 0 < 0)) ∧
    ¬ InstitutionalViability
      (successorState canonicalInstitutionalState idleAction Disturbance.budgetCut) := by
```

## Group counts

- Primitives: 42.
- Conditions on size: 36.
- Supplied, not derived: 8.
- Defines the plan being compared: 0.
- The object the theorem is about: 43.
- Bundle, see its fields below: 10.
- Table rows: 139.

## Assumptions

| Group | Assumption | Lean name | Removed by | Theorems that use it |
| --- | --- | --- | --- | --- |
| Primitives | Household index type is given | I | stays: index type defines the economy | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Primitives | Sector index type is given | κ | stays: index type defines the economy | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Primitives | Compute index type is given | J | stays: index type defines the economy | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Primitives | There are finitely many households | Fintype I | stays: index type defines the economy | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Primitives | Equality of household indices can be decided | DecidableEq I | stays: index type defines the economy | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Primitives | There are finitely many sectors | Fintype κ | stays: index type defines the economy | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Primitives | There are finitely many compute units | Fintype J | stays: index type defines the economy | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Primitives | There is at least one household | Nonempty I | stays: index type defines the economy | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Primitives | Equality of compute indices can be decided | DecidableEq J | stays: index type defines the economy | owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Bundle, see its fields below | Voting economy bundle holds, with fields listed below | E | stays: bundle only, fields listed below | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Bundle, see its fields below | Canonical primitives bundle holds, with fields listed below | E.P | stays: bundle only, fields listed below | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Primitives | Patience is given for each household | E.P.β | stays: preferences | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Primitives | Productivity is given | E.P.A | stays: technology | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Primitives | Capital share is given | E.P.α | stays: technology | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Primitives | Compute share is given | E.P.γ | stays: technology | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Primitives | Depreciation rate is given | E.P.δ | stays: technology | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Primitives | Labour supply is given | E.P.Lbar | stays: labour endowment | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Primitives | Starting capital is given | E.P.K0 | stays: starting state | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Primitives | Starting ownership share is given for each household | E.P.x0 | stays: starting shares | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Primitives | Compute price is given for each sector | E.P.q | stays: technology | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Primitives | Compute requirement is given for each sector | E.P.a | stays: technology | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Primitives | Compute capacity is given for each compute unit | E.P.cap | stays: technology | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Supplied, not derived | Canonical levy parameter is supplied | E.P.lam | votes and levy | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Supplied, not derived | Retained earnings rate is supplied | E.P.retainedRate | votes and levy | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Supplied, not derived | Floor rate is supplied | E.P.floorRate | votes and levy | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Supplied, not derived | Upkeep levy share at every date is supplied as one path | E.lam | votes and levy | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Supplied, not derived | Lowest levy split on the menu is supplied | E.tlo | votes and levy | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Supplied, not derived | Highest levy split on the menu is supplied | E.thi | votes and levy | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Primitives | Labour share is given for each household | E.ℓ | stays: labour endowments | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Primitives | Capacity loss rate is given | E.dc | stays: technology | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Primitives | Capacity build cost is given | E.bc | stays: technology | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Bundle, see its fields below | Voting rule bundle holds, with fields listed below | E.rule | stays: bundle only, fields listed below | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Primitives | Voting weights are given for every claim share path and household | E.rule.weights | stays: voting rule defines the economy | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Primitives | Voting quota is given | E.rule.quota | stays: voting rule defines the economy | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Primitives | Voting weights are nonnegative for nonnegative claim shares | E.rule.weights_nonneg | stays: voting rule defines the economy | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Conditions on size | Lower capital income share bound is given | alo | capital range | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Conditions on size | Upper capital income share bound is given | ahi | capital range | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Conditions on size | Lower patience bound is given | blo | capital range | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Conditions on size | Upper patience bound is given | bhi | capital range | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Bundle, see its fields below | Vote conditions bundle holds, with fields listed below | h | stays: bundle only, fields listed below | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Bundle, see its fields below | Regular primitives bundle holds, with fields listed below | h.reg | stays: bundle only, fields listed below | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Primitives | Every patience is positive | Regular.β_pos | stays: preferences, technology or starting state | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Primitives | Productivity is positive | Regular.A_pos | stays: preferences, technology or starting state | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Primitives | Capital share is positive | Regular.α_pos | stays: preferences, technology or starting state | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Primitives | Capital share is below one | Regular.α_lt_one | stays: preferences, technology or starting state | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Primitives | Depreciation is at most one | Regular.δ_le_one | stays: preferences, technology or starting state | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Primitives | Starting capital is positive | Regular.K0_pos | stays: preferences, technology or starting state | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Primitives | Starting ownership shares are positive | Regular.x0_pos | stays: preferences, technology or starting state | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Primitives | Starting ownership shares sum to one | Regular.x0_sum | stays: preferences, technology or starting state | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Primitives | Labour supply is positive | Regular.Lbar_pos | stays: preferences, technology or starting state | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Primitives | Compute share is positive | Regular.γ_pos | stays: preferences, technology or starting state | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Primitives | Compute share is below one | Regular.γ_lt_one | stays: preferences, technology or starting state | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Primitives | Unit compute cost is positive | Regular.unitCost_pos | stays: preferences, technology or starting state | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Primitives | Compute capacities are nonnegative | Regular.cap_nonneg | stays: preferences, technology or starting state | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Primitives | Total compute capacity is positive | Regular.cap_pos | stays: preferences, technology or starting state | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Conditions on size | Capital depreciates fully | VHyp.δ_one | single chain | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Conditions on size | Capital and compute shares sum below one | VHyp.αγ | capital range | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Primitives | Labour shares are nonnegative | VHyp.ℓ_nonneg | stays: labour endowments | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Primitives | Labour shares sum to one | VHyp.ℓ_sum | stays: labour endowments | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Conditions on size | Upkeep levy share is nonnegative at every date | VHyp.lam_nonneg | votes and levy | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Conditions on size | Capacity loss rate is nonnegative | VHyp.dc_nonneg | capital range | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Conditions on size | Capacity loss rate is below one | VHyp.dc_lt_one | capital range | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Conditions on size | Capacity build cost is positive | VHyp.bc_pos | capital range | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Conditions on size | Lowest menu split is nonnegative | VHyp.tlo_nonneg | votes and levy | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Conditions on size | Lowest menu split is at most the highest | VHyp.tlo_le | votes and levy | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Conditions on size | Highest menu split is at most one | VHyp.thi_le_one | votes and levy | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Conditions on size | Lower capital income share bound is positive | VHyp.alo_pos | capital range | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Conditions on size | Lower capital income share bound is at most the upper bound | VHyp.alo_le | capital range | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Conditions on size | Upper capital income share bound is below one | VHyp.ahi_lt_one | capital range | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Conditions on size | Capital income after its largest levy part keeps the share above the lower bound at every date | VHyp.share_lo | votes and levy | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Conditions on size | Capital and compute income after the smallest levy part keeps the share below the upper bound at every date | VHyp.share_hi | votes and levy | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Conditions on size | Wages can pay their largest part of the levy at every date | VHyp.wage_ok | votes and levy | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Conditions on size | Lower patience bound is nonnegative | VHyp.blo_nonneg | capital range | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Conditions on size | Every patience is at least the lower bound | VHyp.β_lo | capital range | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Conditions on size | Every patience is at most the upper bound | VHyp.β_hi | capital range | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Conditions on size | Upper patience bound is below one | VHyp.bhi_lt_one | capital range | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Supplied, not derived | Every household with labour is most patient | VHyp.patient_labour | no-borrowing | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Conditions on size | Every household starts with enough claims for the stated no borrowing bound | VHyp.start_claims | no-borrowing | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Conditions on size | Voting quota is at least one half | VHyp.quota | votes and levy | vote_equilibrium_exists; owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Conditions on size | Voting weights change continuously with claim shares for each household | hw | votes and levy | vote_equilibrium_exists |
| The object the theorem is about | Vote equilibrium path being tested is given | z | stays: object the theorem is about | owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Bundle, see its fields below | Vote equilibrium bundle holds, with fields listed below | hz | stays: bundle only, fields listed below | owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| Bundle, see its fields below | Consistent path bundle holds, with fields listed below | hz.toConsistent | stays: bundle only, fields listed below | owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| The object the theorem is about | Capital income share stays between its bounds at every date | hz.box.1 | stays: equilibrium path definition | owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| The object the theorem is about | Levy split stays on the menu at every date | hz.box.2.1 | stays: equilibrium path definition | owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| The object the theorem is about | Voted investment share stays between zero and one at every date | hz.box.2.2.1 | stays: equilibrium path definition | owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| The object the theorem is about | Invested share of output stays between zero and the compute share at every date | hz.box.2.2.2 | stays: equilibrium path definition | owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| The object the theorem is about | Capital income share is the share the economy produces at every date | hz.share | stays: equilibrium path definition | owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| The object the theorem is about | Invested rent is the voted share of the most useful investment at every date | hz.invest | stays: equilibrium path definition | owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| The object the theorem is about | No menu split beats the split in force at any date | hz.split_unbeaten | stays: equilibrium path definition | owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| The object the theorem is about | No investment share beats the share in force at any date | hz.invest_unbeaten | stays: equilibrium path definition | owners_keep_scarce; workers_build_full; levy_moves_to_capital |
| The object the theorem is about | Date being tested is given | t (owners_keep_scarce) | stays: object the theorem is about | owners_keep_scarce |
| Conditions on size | Most useful investment is positive at the tested date | hJ (owners_keep_scarce) | capital range | owners_keep_scarce |
| The object the theorem is about | Coalition being tested is given | S (owners_keep_scarce) | stays: object the theorem is about | owners_keep_scarce |
| Conditions on size | Coalition is decisive under the voting rule at the tested date | hS (owners_keep_scarce) | votes and levy | owners_keep_scarce |
| The object the theorem is about | Date being tested is given | t (workers_build_full) | stays: object the theorem is about | workers_build_full |
| Conditions on size | Most useful investment is positive at the tested date | hJ (workers_build_full) | capital range | workers_build_full |
| The object the theorem is about | Coalition being tested is given | S (workers_build_full) | stays: object the theorem is about | workers_build_full |
| Conditions on size | Coalition is decisive under the voting rule at the tested date | hS (workers_build_full) | votes and levy | workers_build_full |
| Conditions on size | Every household in the decisive coalition has no labour | hg (owners_keep_scarce) | votes and levy | owners_keep_scarce |
| Conditions on size | For every household in the decisive coalition, the wage gain from full useful investment outweighs the rent and levy loss in the stated inequality | hg (workers_build_full) | votes and levy | workers_build_full |
| Supplied, not derived | Voting rule is majority rule by claim share | hrule | votes and levy | levy_moves_to_capital |
| The object the theorem is about | Working household being tested is given | w | stays: object the theorem is about | levy_moves_to_capital |
| Conditions on size | Working household holds all labour | hw (levy_moves_to_capital) | hours | levy_moves_to_capital |
| Conditions on size | Every other household is less patient than the working household | hβ | no-borrowing | levy_moves_to_capital |
| The object the theorem is about | There is another household besides the working household | hone | stays: object the theorem is about | levy_moves_to_capital |
| Conditions on size | Upkeep levy share is positive at every date | hlm | votes and levy | levy_moves_to_capital |
| The object the theorem is about | Equilibrium path zs being tested is given | zs | stays: object the theorem is about | votes_change_economy |
| Bundle, see its fields below | Vote equilibrium bundle for zs holds, with fields listed below | IsVoteEq (zs) | stays: bundle only, fields listed below | votes_change_economy |
| The object the theorem is about | Capital income share stays between its bounds at every date | zs.box.1 | stays: equilibrium path definition | votes_change_economy |
| The object the theorem is about | Levy split stays on the menu at every date | zs.box.2.1 | stays: equilibrium path definition | votes_change_economy |
| The object the theorem is about | Voted investment share stays between zero and one at every date | zs.box.2.2.1 | stays: equilibrium path definition | votes_change_economy |
| The object the theorem is about | Invested share of output stays between zero and the compute share at every date | zs.box.2.2.2 | stays: equilibrium path definition | votes_change_economy |
| The object the theorem is about | Capital income share is the share the economy produces at every date | zs.share | stays: equilibrium path definition | votes_change_economy |
| The object the theorem is about | Invested rent is the voted share of the most useful investment at every date | zs.invest | stays: equilibrium path definition | votes_change_economy |
| The object the theorem is about | No menu split beats the split in force at any date | zs.split_unbeaten | stays: equilibrium path definition | votes_change_economy |
| The object the theorem is about | No investment share beats the share in force at any date | zs.invest_unbeaten | stays: equilibrium path definition | votes_change_economy |
| The object the theorem is about | Equilibrium path zh being tested is given | zh | stays: object the theorem is about | votes_change_economy |
| Bundle, see its fields below | Vote equilibrium bundle for zh holds, with fields listed below | IsVoteEq (zh) | stays: bundle only, fields listed below | votes_change_economy |
| The object the theorem is about | Capital income share stays between its bounds at every date | zh.box.1 | stays: equilibrium path definition | votes_change_economy |
| The object the theorem is about | Levy split stays on the menu at every date | zh.box.2.1 | stays: equilibrium path definition | votes_change_economy |
| The object the theorem is about | Voted investment share stays between zero and one at every date | zh.box.2.2.1 | stays: equilibrium path definition | votes_change_economy |
| The object the theorem is about | Invested share of output stays between zero and the compute share at every date | zh.box.2.2.2 | stays: equilibrium path definition | votes_change_economy |
| The object the theorem is about | Capital income share is the share the economy produces at every date | zh.share | stays: equilibrium path definition | votes_change_economy |
| The object the theorem is about | Invested rent is the voted share of the most useful investment at every date | zh.invest | stays: equilibrium path definition | votes_change_economy |
| The object the theorem is about | No menu split beats the split in force at any date | zh.split_unbeaten | stays: equilibrium path definition | votes_change_economy |
| The object the theorem is about | No investment share beats the share in force at any date | zh.invest_unbeaten | stays: equilibrium path definition | votes_change_economy |
| The object the theorem is about | Equilibrium path z being tested is given | z | stays: object the theorem is about | slack_NEGATIVE |
| Bundle, see its fields below | Vote equilibrium bundle for z holds, with fields listed below | IsVoteEq (z) | stays: bundle only, fields listed below | slack_NEGATIVE |
| The object the theorem is about | Capital income share stays between its bounds at every date | z.box.1 | stays: equilibrium path definition | slack_NEGATIVE |
| The object the theorem is about | Levy split stays on the menu at every date | z.box.2.1 | stays: equilibrium path definition | slack_NEGATIVE |
| The object the theorem is about | Voted investment share stays between zero and one at every date | z.box.2.2.1 | stays: equilibrium path definition | slack_NEGATIVE |
| The object the theorem is about | Invested share of output stays between zero and the compute share at every date | z.box.2.2.2 | stays: equilibrium path definition | slack_NEGATIVE |
| The object the theorem is about | Capital income share is the share the economy produces at every date | z.share | stays: equilibrium path definition | slack_NEGATIVE |
| The object the theorem is about | Invested rent is the voted share of the most useful investment at every date | z.invest | stays: equilibrium path definition | slack_NEGATIVE |
| The object the theorem is about | No menu split beats the split in force at any date | z.split_unbeaten | stays: equilibrium path definition | slack_NEGATIVE |
| The object the theorem is about | No investment share beats the share in force at any date | z.invest_unbeaten | stays: equilibrium path definition | slack_NEGATIVE |
| The object the theorem is about | Path being tested is given | z (unpayable_split_NEGATIVE) | stays: object the theorem is about | unpayable_split_NEGATIVE |
| Conditions on size | Capital income share stays between one tenth and nine tenths at every date | hz (unpayable_split_NEGATIVE) | capital range | unpayable_split_NEGATIVE |

## Header limits

- `CompleteLoopVoteBallot.lean`: voters take coming returns, wages and votes as given.
- `CompleteLoopVoteBallot.lean`: added capacity counts through next date income only.
- `CompleteLoopVoteBallot.lean`: a voter who foresees later prices and later votes is OPEN.
- `CompleteLoopVoteBallot.lean`: the two questions are voted on one at a time.
- `CompleteLoopVoteChain.lean`: with capacity above demand, rent is zero and nothing is invested.
- `CompleteLoopVoteChain.lean`: dropping wages can pay the levy can leave the institution outside its viable set.
- `CompleteLoopVoteEconomy.lean`: capacity is a state and each date market clears on that date capacity.
- `CompleteLoopVoteEconomy.lean`: consistent paths have household plans optimal among plans with no borrowing.
- `CompleteLoopVoteEffects.lean`: owners keep compute scarce only when claim only households are decisive.
- `CompleteLoopVoteEffects.lean`: workers build full only when the stated wage gain coalition is decisive.
- `CompleteLoopVoteEffects.lean`: levy moves to capital with one working household, the most patient, under votes by claim share.
- `CompleteLoopVoteExistence.lean`: voters take coming returns, wages and votes as given.
- `CompleteLoopVoteExistence.lean`: investment looks one date ahead through next date income only.
- `CompleteLoopVoteExistence.lean`: the two questions are voted on one at a time.
- `CompleteLoopVoteExistence.lean`: utility is logarithmic.
- `CompleteLoopVoteExistence.lean`: capital depreciates fully.
- `CompleteLoopVoteExistence.lean`: upkeep must be payable by both sides and quota must be at least one half.
- `CompleteLoopVoteShares.lean`: capital income share path stays between bounds inside zero and one.
- `CompleteLoopVoteShares.lean`: no borrowing needs labour with the most patient households and enough starting claims.
- `CompleteLoopVoteWitness.lean`: the two cases differ only in the ballot, with the same primitives, upkeep and shocks.
- `CompleteLoopVoteWitness.lean`: voters take coming returns, wages and votes as given and look one date ahead on investment.
