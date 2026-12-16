# Overlap audit — Stages 1776–1781 (residual closure, second half)

Date: 2026-12-17. Audit only: no drafting, integration, or push
authorised by this file.

Sources read: `RESIDUAL_FEASIBILITY_AUDIT.md` and
`ROADMAP_1770_PLUS.md` in this directory; headers, supplied-vs-derived
tables, NEGATIVEs and declaration lists of drafts 1697–1705,
1718–1726 and 1729–1769 in `drafts-1667-closure/`. Theorem names
below are copied from those headers/proofs. Where a name comes from
the feasibility audit rather than a header inspected here, it is
marked *(audit)* and must be re-verified against the integrated base
before drafting. Drafts 1667–1769 do not import each other; after
integration the same declarations should be imported from the formal
library under their integrated module names, never re-proved and
never copied.

## Ground rules for all six stages

1. **One tuple.** Every statement is about the Stage 1770 canonical
   `JointState` / `JointEquilibrium par z` and, where existence is
   needed, the Stage 1771 dated path. A stage that conjoins legs
   about two unidentified tuples is a bridge, not closure, and must
   be labelled PARTIAL.
2. **Field discipline.** Primitives may be supplied: preferences and
   patience, technology, depreciation, endowments, entry costs,
   institutional rule *parameters*, the `κ` normalisation, the shock
   process. Outcomes may not: saving shares, incomes, prices, active
   sets, ballot weights/outcomes, retained/floor paths, ESC balances,
   sector allocations. A new supplied outcome field is the kill
   criterion in every stage below.
3. **Reuse, do not restate.** Each stage imports the exact base and
   1667–1769 theorems named in its reuse table and proves only the
   identification/invariance/existence step that is missing. If the
   missing step turns out to be definitional, the stage shrinks to a
   short identification lemma; that is a success, not a reason to pad.
4. **NEGATIVE + witness.** Each stage carries its boundary NEGATIVE
   restated at the canonical tuple and a non-vacuity witness at that
   tuple. Witnesses from earlier drafts (separate tuples) do not
   discharge this.
5. **Honest label.** "Closed" means derived in-tuple under named
   primitive assumptions, or bounded by a proved NEGATIVE at the
   same tuple. Unconditional closure is proved impossible
   (residuals 2 and 6); no stage below may imply it.

Dependency order: 1776, 1777, 1778 are parallelisable after
1770–1772 (and 1773 for prices in 1777/1778); 1779 only after the
deterministic tuple is closed; 1780 once the tuple is final; 1781
last, on gate evidence only.

---

## Stage 1776 `BallotRetainedContestability` — residuals 7, 8

Class A (ballot) + B (retained/contestability invariance), C
sub-boundary (grant regime). This is two mechanisms sharing one
successor map; keep them as two headline theorems in one module,
not one conjoined claim, so either can fail honestly without
dragging the other.

### Exact reuse

| Draft | Exact theorem(s) | What it already gives | What it does not give |
|---|---|---|---|
| 1721 | `governance_ballot_equilibrium_PARTIAL`, composing `MarkovPerfectGovernanceExistence.admissible_equilibrium_exists`, `equilibrium_value_bound`, `adoption_dichotomy`; weights `OwnershipShareMap.shareSuccessor par con γi x`, admissibility from `OwnershipShareMap.successor_simplex_floor` | Mixed stationary voting equilibrium, invariant law, value bound, adoption dichotomy at vote weights that are derived successor shares | Quotas, proposal, payoff, discount are supplied `GovernanceData` fields; payoff not derived from derived incomes `m_i`; weights constant across constitutions; no identification with the economic tuple |
| 1702 | `institutional_selection_derived_PARTIAL` (same three Stage 1337 theorems at supplied `GovernanceData`/`AdmissibleData`) | Selection derived relative to supplied admissibility | Admissibility itself supplied. **Duplicate warning:** 1702 is strictly weaker than 1721; 1776 imports 1721's route only. Do not restate 1702. |
| 1703 | `governance_p9_coordinates_PARTIAL`, composing `GovernanceProductionFeedback.governed_equilibrium_of_feedback_closure`, `CaptureConcentration.herfindahl_ge`, `herfindahl_le_one` | Governed equilibrium tuple + subgame perfection; Herfindahl bounds | P9 distributions `x w v` supplied, not derived from tuple shares; feedback closure `FeedbackClosure` is a supplied hypothesis |
| 1701 | `retained_earnings_derived_rule_PARTIAL`, composing `OptimalComputeRetentionPayout.optimal_retention_exists`, `FundingPortfolioAndGoodsClosure.retained_distribution_split` | Least-retention target-meeting policy; exact split `D + retained + topUp = surplus`, `retMin ≤ retained` | Target, inflow, surplus, `topUp`, `retMin` supplied; retained coordinate not inside any equilibrium tuple; no successor-map statement |
| 1704 | `contestability_in_tuple_PARTIAL`, composing `Entrenchment.entrenchment_headline`, `Entrenchment.no_floor_fixed_quota_fails` | Absorbing constitution, non-paralysing quota, no single holder decisive, with floor/quota interval `1 - f ≤ q < 1` carried in the conclusion | Floor `f` is a hypothesis `∀ t i, f ≤ x t i` re-assumed at every date; maintenance by the equilibrium successor is not proved — this is the residual, stated in the header |
| 1673 *(audit)* | `IssuanceSettlement.grant_shortfall`, `settled_is_invest` | Grant regime `lam < 1` full financing fails, shortfall quantified | Boundary only; must be restated at the canonical tuple, not re-proved |
| 1324 *(audit)* | `WholeDomainSuccessorClosure.kernel_good`, `kernel_maximal`, `mem_kernel_iff_path` | Viability-kernel invariance machinery | Kernel is relative to supplied bounds/good set; coupling to floor/ownership dynamics is the new work |

NEGATIVEs available for restatement at the tuple:
`ballot_equilibrium_not_unique_NEGATIVE` (1721, from
`negative_equilibrium_not_unique`), `capture_without_floor_NEGATIVE`
(1704), `distribution_above_surplus_no_split_NEGATIVE` (1701),
`version_mismatch_no_governed_step_NEGATIVE` (1703), grant shortfall
(1673, audit).

### Missing mathematics

1. **Menu/payoff generation.** A definition, from rule primitives
   only, of `menuOf par (z t)`, quotas and payoffs as functions of
   tuple state — in particular payoff evaluated at derived incomes
   `m_i` (Stage 1669 lineage) and derived prices (1773), replacing
   the supplied `payoff : G → I → ℝ` field of 1721. Then
   admissibility of that generated data must be *proved* (bounded
   payoff from bounded derived incomes; quota band from rule
   parameters), not assumed as `AdmissibleData`.
2. **Constitution-varying weights.** 1721 fixes weights constant
   across constitutions. The canonical tuple needs
   `ballot (z t) = (z t).x` at each date, with the successor shares
   `(z (t+1)).x` coming from the ownership successor, so the ballot
   game at `t+1` has different weights. The stationary-equilibrium
   machinery of Stage 1337 is stationary; either the tuple statement
   is a dated sequence of one-shot/stationary games parametrised by
   `(z t).x`, or a non-stationary extension is needed. The dated
   sequence version is the feasible one (below); claiming a single
   stationary equilibrium for a moving weight profile would be false
   advertising.
3. **Floor invariance.** The real proof obligation of this stage:
   if `f ≤ (z t).x i` for all `i` and the successor shares are
   produced by the tuple's issuance/ownership rule, then
   `f' ≤ (z (t+1)).x i` where `f'` is the floor coordinate output by
   the rule — i.e. the floor is maintained by the dynamics, using
   the successor floor bound (`successor_simplex_floor` gives an
   equal-part floor of the form `(1 - lamUsed con x) * γi / card I /
   (1 + γi)`, cf. 1724) coupled to derived issuance `γi` from
   derived saving. The contestability floor in the tuple must be
   *defined* as that derived quantity (or proved `≤` it), otherwise
   invariance is unprovable and 1704's re-assumed hypothesis returns.
4. **Retained coordinate as successor output.** `(z (t+1)).retained`
   must equal the 1701 split applied to tuple-derived surplus,
   inflow and target — i.e. surplus/inflow/target themselves defined
   from tuple coordinates (dividends, issuance need, contestability
   top-up), not supplied scalars. Plus the coupling: retained
   earnings feed next-period capital/issuance in the tuple
   equations, so the split is not decorative.
5. **P9 distributions derived.** The three distributions in 1703
   (productive / institutional / constitutional power) must be
   defined from tuple shares and ballot weights, with Herfindahl
   bounds then corollaries. If only one distribution can be derived,
   state one; do not carry supplied `w v`.

### Feasible statements

```lean
theorem ballot_at_derived_shares (h : JointEquilibrium par z) :
    ∀ t, (z t).ballot = (z t).x ∧
      ∃ eq : MarkovGovernance.MixedStationaryVotingEquilibrium
          (fun _ => (z t).x) (quotasOf par (z t))
          (proposalOf par (z t)) (payoffOf par (z t)) par.discount,
        ∃ μ, MarkovStationary.Law μ ∧
          InvariantLaws.Stationary
            (MarkovGovernance.kernelOf (proposalOf par (z t)) eq.p) μ ∧
          (∀ c i, |eq.V c i| ≤ payoffBoundOf par (z t) / (1 - par.discount)) ∧
          adoptionDichotomyAt par (z t) eq

theorem retained_floor_maintained (h : JointEquilibrium par z) :
    ∀ t, (z (t+1)).retained = retainedRule par (z t) ∧
         (z (t+1)).floor = floorRule par (z t) ∧
         (∀ i, (z (t+1)).floor ≤ (z (t+1)).x i) ∧
         contestabilityBand par (z (t+1)) ∧
         kernelMembershipPreserved par z t
```

where `quotasOf/proposalOf/payoffOf/retainedRule/floorRule` are
definitions from primitives and tuple state (Stage 1770 or this
stage), and `payoffOf` is proved to be the derived-income payoff.
Grant boundary as a separate theorem at the tuple:
`lam < 1 → ¬ fullFinancing par z ∧ shortfall = …` restating 1673.

### Scope exclusions

- No uniqueness of ballot outcome or institutional selection
  (proved false, 1721 NEGATIVE); selection among equilibria is
  residual 6 / Stage 1775 territory.
- No derivation of the institutional rule itself (menu/amendment
  rule parameters are primitives); only its instance at tuple state
  is derived.
- No claim that contestability prevents capture under arbitrary
  successor dynamics — only under the tuple's issuance rule with
  `lam < 1`-type equalising content; at `lam = 1` the floor
  argument must be checked and, if it fails, bounded by NEGATIVE
  (cf. pro-rata boundary, Stage 1725).

### Kill criteria

- `govW/govQ/govProp/govPay/govBeta`-style fields, or 1721's
  supplied `quotas proposal payoff discount`, reappear as hypotheses
  rather than definitions from primitives + state ⇒ PARTIAL, stop.
- Floor hypothesis `∀ t i, f ≤ x t i` assumed instead of proved by
  induction through the successor map ⇒ not maintained, PARTIAL.
- Retained split proved at supplied surplus/target with no tuple
  coupling ⇒ restatement of 1701, drop the stage leg.
- Ballot weights proved equal to successor shares of a *different*
  tuple than `z` ⇒ bridge, PARTIAL.

**Verdict: attempt.** Ballot leg is composition once menu/payoff
generation is defined (medium-low); retained/floor invariance is
genuine but bounded proof work (medium-high). Highest-value early
stage in this block because 1781 cannot close residuals 7–8 without
it.

---

## Stage 1777 `HeterogeneityEntryExitESC` — residual 9

Class B, with an A sub-part (ESC account join). **Attempt the core
version**: endogenous active set inside the canonical tuple, not a
scope exclusion. The fallback (finite fixed population exclusion +
extension theorem) is recorded below as the honest retreat if the
active-set fixed point fails, but it is not the plan.

### Exact reuse

| Draft | Exact theorem(s) | What it already gives | What it does not give |
|---|---|---|---|
| 1718 | `heterogeneous_agents_joint_PARTIAL`, composing Stage 356 `HeterogeneousIssuance.B_ge`, `B_le`, `clearing_exists`, `clearing_unique`, `post_sum`, `post_nonneg`, `floor_every_step` | At one heterogeneous tuple `(s, x, A, D, g, σ, c)`: aggregate `B s x` between type bounds, unique units clearing `Q = B s x * D / (1 - B s x)`, post-trade shares a distribution, access floor every step | Saving rates `s` supplied, not derived from patience/utility; dividends `D`, issuance `g σ c`, access set `A` supplied; no prices/wages; no joint fixed point; firm-technology/welfare legs of draft 1661 deliberately not conjoined |
| 1719 | `entry_exit_joint_PARTIAL`, composing `EntryEq.inactive_zero` (field) and `ComputeOperatorEntryExit.zero_profit_boundary`; NEGATIVE `active_set_not_pinned_NEGATIVE` (base `active_set_not_pinned`); witness base `exists_entry_eq_identical` | Boundary characterisation of one supplied `EntryEq`: inactive dispatch zero, active rents cover amortised salvage `S j / T ≤ rent c p x j`, no-entry rent bound at any post-entry clearing price, marginal active (`p = c j`) forces `S j ≤ 0` | Everything is supplied: costs, capacities, entry `F`, salvage `S`, shares, endowment, spending, horizon, **active set `A`, price `p`, quantity, dispatch, and the `EntryEq` hypothesis itself**. No existence for general heterogeneous operators, no free-entry price formation, no firm-mass dynamics, no salvage feeding ownership/issuance |
| 1722 | `esc_canonical_join_PARTIAL`, composing `ESCBookBudgetDynamics.budget_lines_derived`, `cumulative_solvency`, `solvency_preserved`; NEGATIVE `escrow_not_reserve_NEGATIVE` (base `recognition_gap_unfundable`) | ESC book as canonical account system: every budget line its derived clearing bill, reserve inside cash, solvency every horizon, successor cash independent of escrow (no double counting) | Initial stocks `s0`, recognition path `psi`, clearing quantities `q` supplied interface; policy bounds `hpol` supplied hypotheses; no join to tuple settlement/funding/ownership accounts; recognition/enforcement leg (Stage 1241 `ContractGovernanceCorrespondence.fixed_rule_esc_determinate`, audit) not joined |
| 1723 (part) | `UnequalPatienceComputeGE.aggregate_saving_heterogeneous` | Distribution-weighted aggregate patience between type bounds | Aggregate only; individual `κ_i`/`s_i` derivation is 1668/1670 lineage, to be imported, not re-proved |
| 1368 *(audit)* | `HeterogeneousFirmTechnology.active_iff_cutoff` | Active-iff-cutoff characterisation at firm level | Cutoff at supplied prices; coupling to tuple price formation is missing |
| 1181 *(audit)* | `UnequalPatienceComputeGE.aggregate_saving_heterogeneous` | Heterogeneous aggregate saving | See 1723 row |

NEGATIVEs for restatement: `consumption_share_not_wealth_share_NEGATIVE`
(1718, from Stage 356 `consumption_share_iff` — representative-
household link fails under heterogeneity), `active_set_not_pinned_NEGATIVE`
(1719 — entry pins the rent band, not who is active; this bounds
any uniqueness claim for the active set), `escrow_not_reserve_NEGATIVE`
(1722).

### Missing mathematics

1. **Derived heterogeneous saving.** `s_i`/`κ_i` as outputs of
   heterogeneous patience/utility at derived prices and incomes
   (1668–1670 legs restated per-agent in the tuple), so that 1718's
   supplied `s` is replaced by the tuple coordinate and `B s x`
   becomes a derived aggregate. Without this, heterogeneity is a
   supplied profile, not a result.
2. **Active-set fixed point.** Existence of a tuple state in which
   the active set `A (z t)` is *defined* by the profitability
   condition at derived prices (`j` active iff rent/profit at
   `(z t).p` covers amortised entry cost, inactive iff post-entry
   rent does not exceed it — the two inequalities 1719 proves for a
   supplied `EntryEq`), prices clear given that active set, and
   dispatch is optimal. This is a fixed point over a finite set
   coupled to continuous prices: the proof route is the programme's
   correspondence machinery (1707/1708 lineage, audit) or a finite
   enumeration/monotonicity argument over `Finset J` if the rent
   structure is monotone in the active set. Which route works is
   the stage's main risk; it must be settled by a spike before
   committing the stage (see kill criteria).
3. **Entry/exit dynamics and salvage feedback.** Successor active
   set from successor prices; exit salvage and entry cost payments
   entering the tuple's funding/issuance equations and ownership
   successor (who owns an entrant, who is diluted by exit). 1719
   has none of this; it is new modelling inside the tuple
   definitions (1770 must already carry `sector`/active-set
   coordinates, or 1777 extends the tuple — extending the tuple
   after 1771 existence is proved would invalidate downstream
   stages, so the coordinate must be in 1770 from the start).
4. **Free-entry margin.** Zero-profit at the marginal entrant as a
   *conclusion* (rent band collapses at the cutoff under named
   regularity, e.g. a continuum of potential entrants is **not**
   available in finite `J` — in finite `J` the honest statement is
   the rent band of 1719, with `active_set_not_pinned` as the
   boundary). Do not claim exact zero profit in finite `J` unless
   a marginal-firm hypothesis with economic content is named as a
   primitive.
5. **ESC join.** Definitions identifying `stocksPath s0 psi q t`
   with tuple stocks and `q t` with tuple settlement quantities,
   `psi t` with the tuple recognition gate output, and `hpol`
   discharged from tuple equations (reserve policy as rule
   primitive + derived balances). Then 1722's three theorems become
   corollaries about the tuple, and Stage 1241 fixed-rule
   determinacy (audit) joins recognition to the same accounts.
   This sub-part is composition (class A) once the definitions
   exist; the work is definitional discipline in 1770, not proof.

### Feasible statements

```lean
theorem heterogeneous_entry_exit_esc (h : JointEquilibrium par z) :
    (∀ t j, j ∈ activeSet par (z t) ↔
        entryCost par j / par.T ≤ rentAt par (z t) j) ∧
    (∀ t, aggregateSaving par (z t) =
        HeterogeneousIssuance.B (savingRates par (z t)) (z t).x) ∧
    (∀ t, ESCAccountsMatch par (z t)) ∧
    (∀ t, salvageAndEntryFlows par (z t) =
        fundingLeg par (z t) (z (t+1)))

theorem active_set_exists (hpar : par.Valid) :
    ∃ z, JointEquilibrium par z ∧ ∀ t, activeSetCondition par (z t)
  -- or: existence folded into 1771, this stage proves the
  -- characterisation + dynamics for the 1771 path. Prefer the
  -- latter: one existence theorem for the whole programme.
```

`activeSet par (z t)` must be a definition from prices/costs, not a
field. `ESCAccountsMatch` unfolds to the 1722 conclusions at tuple
stocks/quantities.

### Scope exclusions

- Finite firm population `J` with endogenous active subset; no
  continuum of firms, no firm-mass law, no endogenous creation of
  new firm types. (Continuum is 1780 disposition, exclusion.)
- Entry costs, salvage values, capacities, technologies are
  primitives; only the active set and flows are derived.
- No uniqueness of active set (proved false, 1719 NEGATIVE);
  uniqueness, if claimed anywhere, is for prices/aggregates under
  1775 conditions only.
- ESC recognition rule parameters are primitives; Shariah/legal
  validity of the contract form is a process gate (1780), not this
  stage.

### Kill criteria

- Active set, firm population, or `EntryEq` hypothesis supplied as
  a field/hypothesis of the headline ⇒ not closed, PARTIAL (this is
  exactly 1719's state; restating it earns nothing).
- Existence spike fails: no monotone/correspondence route to the
  coupled active-set/price fixed point within the stage budget ⇒
  retreat to the recorded fallback — finite fixed population as a
  named scope exclusion in 1781's headline, entry/exit boundary
  (1719) + ESC join as extension theorem — and say so in the
  capstone. Do not silently keep "entry/exit" in the headline.
- ESC join needs an identification *hypothesis* equating stocks
  rather than definitional equality of tuple coordinates ⇒ bridge,
  PARTIAL.
- Heterogeneous `s` still supplied profile ⇒ heterogeneity leg is
  1718 restated; drop or label PARTIAL.

**Verdict: attempt core, highest risk in this block.** ESC join is
cheap and should land regardless; heterogeneous derived saving is
composition; active-set existence coupled to prices and successor
dynamics is genuinely new mathematics (high-medium). Sequence the
existence spike first, before writing the full stage.

---

## Stage 1778 `MultiSectorPostWageStability` — residual 10

Class A with C sub-boundary (pro-rata non-convergence). Mostly
restatement-as-projection plus one real discharge: ratio
convergence.

### Exact reuse

| Draft | Exact theorem(s) | What it already gives | What it does not give |
|---|---|---|---|
| 1723 | `multi_sector_derived_coordinates_PARTIAL`, composing `MultiSectorProductionNetwork.gross_exists_unique`, `gross_ge_final`, `negative_productive_not_feasible`, `JointGoodsLabourComputeClearing.joint_clearing_consistent`, `PartialDepreciationHouseholdSaving.saveShare`, `UnequalPatienceComputeGE.aggregate_saving_heterogeneous` | Stage 1660 multi-sector bridge restated at derived `sDer`; unique non-negative gross output dominating final demand; scalar clearing identities at substituted coordinates | `JointClearing` hypothesis, network final demand, admissibility supplied; no sector prices; final demand not derived from household choice; `m_i` not in sector tuple; gross output not identified with scalar output |
| 1724 | `post_wage_derived_coordinates_PARTIAL`, composing `OwnershipShareMap.shareSuccessor`, `successor_simplex_floor`, `AutomationOwnership.income_total`, `income_floor`, `assetless_income`, `OwnershipDistribution.pure_capital_consumption` | Stage 1662 post-wage restriction at derived successor shares `θ` and derived floor: income `= θ h * R`, total `= R`, wealth/demand shares | Revenue `R`, profit `π`, prices, wage shares supplied; `lam = 0` imposed, not derived from firm choice; no transfers replacing wages; no joint fixed point |
| 1725 | `share_tendsto_iff_sstar` (Stage 1117 `OwnerSavingPath.share_eq_sstar_iff`), `rent_tendsto_of_ratio` (`rk_mul`, `Ko_pos`, `Yk_pos`), `ownership_converges_geometric` (Stage 435 `ShareConvergence.converges`, `path_dev_bound`), `pro_rata_no_convergence_NEGATIVE` (Stage 435 `pro_rata_fixed`) | `s_t → s*` **iff** `K_t/Y_t → s*/δ` on the 1117 owner path; rent limit under same hypothesis; geometric ownership convergence for `lam < 1`, issuance bounded below | Ratio convergence itself is the hypothesis, not discharged; owner path `Ko` unconditional convergence for `δ < 1` open in base; Stage 1009 `LabourConverge.converge_joint` converges the constant-`s` path `capPath`, a different path; issuance path `γ` in ownership leg not derived from `s_t`; legs not conjoined into tuple stability |
| 1726 | `tatonnement_tendsto_clearing` (Stage 1388 `tatonnement_dynamics`), `compute_price_tatonnement_PARTIAL` (Stage 1320 `EndogenousFactorPriceClearing.clearing_regimes`), NEGATIVEs `calibration_not_derived_NEGATIVE`, `speed_band_sharp_NEGATIVE` | Scalar revision converges to clearing price in full band `0 < speed*(demandSlope+supplySlope) < 2`, including overshooting sub-band | Compute-price application needs supplied calibration `demandIntercept = supplyBase + (demandSlope+supplySlope)*p` encoding the target; nonlinear compute excess demand (Stage 1169 `demand_strictAntiOn_price`) not identified with linear excess; endogenous price discovery not proved |

### Missing mathematics

1. **Projection, not restatement.** Sector allocation `sector (z t)`
   and post-wage coordinates must be *components/projections of the
   canonical tuple* at derived `s/κ/m` and binding price (1773),
   with final demand defined from tuple household demand at sector
   prices and gross output identified with tuple output. Sector
   prices: either derived (dual variables of the network clearing)
   or explicitly excluded — the current state (no sector prices at
   all) cannot be quoted as a multi-sector equilibrium.
2. **Ratio convergence discharged.** The one hard analytic step:
   prove `K_t/Y_t → s*/δ` along the canonical path from path
   dynamics under named stability primitives (contraction/
   monotonicity conditions on technology and patience with economic
   content), instead of assuming it. Note 1725's iff makes this
   *equivalent* to `s_t → s*`, so there is no cheaper route: either
   the dynamics proof exists or stability stays conditional.
   Identifying `capPath` (1009) with `Ko` (1117) is not available —
   they are different paths and 1700's obstruction is precisely
   this kind of mismatch; the discharge must be on the canonical
   path itself.
3. **Joint convergence statement.** `(s_t, x_t, p_t) →` stationary
   tuple, with ownership leg's issuance path `γ_t` derived from
   tuple saving/issuance (closing 1725's supplied-`γ` gap) and
   price leg at the binding price, not only rent. Tâtonnement
   (1726) is *not* part of this unless nonlinear excess-demand
   dynamics on compute demand is proved; otherwise price
   convergence is along the equilibrium path, and price discovery
   is a named exclusion.
4. **Post-wage as regime, honestly.** `lam = 0` either derived
   (firm automation choice at derived prices — new work, overlaps
   1777 active-set machinery) or stated as regime restriction of
   the tuple ("the post-wage restriction of the canonical tuple
   satisfies …"). The restriction version is feasible and honest;
   do not phrase it as derivation.

### Feasible statements

```lean
theorem multisector_postwage_projection (h : JointEquilibrium par z) :
    (∀ t, sectorAllocation par (z t) =
        grossOutputOf (finalDemandOf par (z t))) ∧
    (∀ t, postWageRestriction par (z t) →
        ∀ i, incomeAt par (z t) i = (z t).x i * revenueAt par (z t))

theorem tuple_stability (h : JointEquilibrium par z)
    (hlam : par.lam < 1) (hstab : par.Stable) :
    Filter.Tendsto (fun t => ((z t).s, (z t).x, (z t).p))
      Filter.atTop (nhds (stationaryTuple par)) ∧
    geometricOwnershipBound par z
-- with par.Stable unfolding to named primitive conditions, and
-- ratio convergence proved inside, not hypothesised.
```

### Scope exclusions

- No endogenous price discovery / tâtonnement for the compute
  price unless the nonlinear dynamics is actually proved (1726
  calibration NEGATIVE stands as boundary).
- No convergence at `lam = 1` (pro-rata NEGATIVE, permanent), no
  convergence from arbitrary initial conditions outside the named
  stability basin.
- Post-wage: regime restriction unless automation choice is
  derived; assetless-household zero income (1724 NEGATIVE) bounds
  any welfare reading.
- Sector prices excluded unless dual-price derivation is done;
  say which in the headline.

### Kill criteria

- `par.Stable` is a hypothesis with no primitive content (i.e.
  unfolds to "the ratio converges") ⇒ conditional label, residual
  not closed.
- Ratio convergence imported from `capPath` convergence (1009) via
  an identification hypothesis ⇒ bridge over the 1700 obstruction,
  PARTIAL.
- Multi-sector leg still assumes `JointClearing`/final demand ⇒
  1723 restated, drop leg.
- Ownership convergence at supplied issuance path `γ` ⇒ 1725
  restated, PARTIAL.

**Verdict: attempt.** Projection legs are composition (medium);
ratio-convergence discharge is the stage's real content (medium,
analytic). If the discharge fails, the iff characterisation (1725)
plus conditional convergence is the honest PARTIAL fallback — but
then 1781 must not claim stability as closed.

---

## Stage 1779 `StochasticJointGeneral` — residual 4

Class B, second-hardest item in the programme after residual 1.
**Sequenced strictly after the deterministic core** (1770–1778):
the degenerate-restriction identification needs the closed
deterministic tuple as its target, and a stochastic failure must
not block the deterministic capstone (roadmap gate G3).

### Exact reuse

| Draft | Exact theorem(s) | What it already gives | What it does not give |
|---|---|---|---|
| 1697 | `deterministic_as_degenerate_stochastic_PARTIAL` (Stage 1193 `StochasticWorkerOwnerGEPartialDepreciation.degenerate_and_independent_regression`); NEGATIVE `ownership_does_not_insure_NEGATIVE` (Stage 1193 `ownership_does_not_insure_wage_risk`) | Constant technology + history-independent stocks ⇒ output is deterministic production function at every history/date; independent shocks zero covariance | No identification with deterministic tuple (1321/1656, hence not with 1771 tuple either); output regression only, not state/price/share regression |
| 1698 | `markov1118_joint_PARTIAL` (Stage 1118 `StochasticOptimal.bellman_eq`, `policy_attains`); NEGATIVE `constant_share_not_owner_rule_NEGATIVE` (Stage 1117 `OwnerSavingPath.constant_share_negative`) | Saving `αβ` attains Bellman value at every state/capital; expected utility converges to `V` | Full depreciation and log utility load-bearing; Markov only; representative saving rule, no ownership successor, no clearing |
| 1699 | `partial_depreciation_stochastic_PARTIAL` (Stage 1193 `clearing_every_history`, `saving_share_state_contingent`) | Factor exhaustion at every history; state-contingent share with full-depreciation regression | Supplied `StochGE` economy; paths/shocks/population supplied fields; no tuple identification |
| 1720 | `stochastic_partial_depreciation_general_PARTIAL` (same two Stage 1193 theorems at general `0 < δ < 1`); NEGATIVE `constant_share_false_general_NEGATIVE` | Share `= αβ - (1-β)(1-δ)K/output`, strictly below `αβ` when `β < 1`, at general `δ` | Same supplied-economy limitation; `σ ≠ 1`, heterogeneous patience, history-dependent successors absent. **Duplicate warning:** 1720 supersedes 1699's generality; import 1720's route, do not restate 1699. |
| 1705 | `infinite_viability_stochastic_PARTIAL` (Stage 1324 `WholeDomainSuccessorClosure.mem_kernel_iff_path` + Stage 1193 `clearing_every_history`); NEGATIVE `feasible_not_selected_NEGATIVE` | Infinite derived viability path from kernel membership, joined with factor exhaustion every history | Deterministic viability path and stochastic histories not identified; viability is existence of a feasible path, not equilibrium selection |
| 1742 | `general_shocks_clearing_PARTIAL`, `general_shocks_share_PARTIAL` (Stage 1193 legs); `ownership_does_not_insure_NEGATIVE` | Shocks general in the history sense at supplied structure | Shock law supplied structure, not derived; tuple identification absent. Restatement-level; cite, do not re-prove. |
| 1741 | `general_depreciation_golden_PARTIAL`, `general_depreciation_share_PARTIAL` | Depreciation general at every `δ` in base legs | `δ` supplied parameter (legitimate primitive); endogenous depreciation not claimed and not needed |
| 1682/1683 *(audit)* | CRRA all-`σ` supergradients; log limit | Household optimality legs for `σ ≠ 1` deterministic | Stochastic Euler with CRRA + heterogeneous patience in one fixed point is not in base |

### Missing mathematics

1. **History-contingent tuple.** `z : History par → JointState`
   (history = shock sequence, measurability/adaptedness stated),
   with statewise clearing, Euler equations, ownership successor
   and ballot/retained coordinates history-dependent — i.e. the
   1776–1778 coordinates carried into the stochastic tuple, or
   explicitly scoped out (see exclusions). A stochastic stage that
   only carries prices/shares while the deterministic capstone
   carries governance/retained/ESC would silently narrow scope.
2. **Existence.** Correspondence fixed point over histories:
   compactness/continuity in the history topology, measurable
   selection of successor states. This is the hard core; the base
   has kernel-selected existence (1707/1708, audit) and supplied-
   economy legs (1193), neither of which is existence of a general
   stochastic joint equilibrium from primitives.
3. **General `σ`, heterogeneous patience.** CRRA Euler equations
   per agent with distinct `β_i`, aggregation to state-contingent
   `s_t(h)`, ownership successor driven by heterogeneous saving —
   replacing 1193's representative `αβ`-type share formula, which
   1720 already shows is false as a constant at general `δ`.
4. **Degenerate restriction = deterministic tuple.** When the shock
   process is degenerate, the stochastic tuple must *equal* the
   1771 path coordinatewise (states, prices, shares, retained,
   ballot), not merely produce the same output function (1697's
   regression). This identification is a theorem about the two
   constructions, and it constrains how 1779's existence proof may
   select equilibria (selection must be degenerate-consistent).
5. **Viability statewise.** Kernel membership preserved at every
   history (or almost surely, with the measure named), joining
   1705's two unidentified legs into one statement about `z`.

### Feasible statements

```lean
theorem stochastic_joint_equilibrium_exists (par : Primitives I κ J)
    (hpar : par.Valid) (hδ : 0 < par.δ ∧ par.δ < 1) :
    ∃ z : History par → JointState I κ J,
      StochasticJointEquilibrium par z ∧
      (∀ h t, clearingAt par (z (h, t)) ∧ eulerAt par z h t ∧
              ownershipSuccessorAt par z h t) ∧
      degenerateRestriction z = deterministicPath par ∧
      viabilityEveryHistory par z
```

Staged fallback if full existence fails: (i) characterisation
theorem — any history-contingent tuple satisfying the statewise
conditions has derived coordinates and degenerate restriction
equal to 1771 path; (ii) existence in the Markov case with general
`δ, σ` (extending 1698 beyond log/full-depreciation); each labelled
for exactly what it is. Fallback (ii) alone does not close
residual 4.

### Scope exclusions

- Shock process is a primitive; no derivation of the shock law, no
  endogenous shock distribution, no ambiguity/robustness claim.
- Finite shock support / finite histories-prefix structure as
  needed for the existence argument, stated in the headline if
  used; continuum shock spaces excluded unless proved.
- Governance/ballot and ESC coordinates history-contingent only if
  actually carried; otherwise named exclusion ("stochastic
  extension covers economic coordinates; institutional coordinates
  remain deterministic-core") — and 1781's headline must inherit
  that exclusion if 1779 is folded into the capstone.
- Ownership does not insure wage risk (1697/1742 NEGATIVE):
  no insurance/completeness reading of the stochastic tuple.

### Kill criteria

- Only degenerate, Markov, log, or full-depreciation cases proved
  ⇒ PARTIAL; that is the current state (1697/1698) and earns no
  new label.
- `StochGE`-style supplied paths (`K/Kc/L/C` as fields) in the
  headline ⇒ supplied-economy restatement of 1720, drop.
- Degenerate restriction proved only for output, not tuple
  coordinates ⇒ identification not closed, PARTIAL.
- Existence only kernel-selected with no equilibrium conditions
  verified at the selected path ⇒ PARTIAL (same kill criterion as
  1771).

**Verdict: attempt after deterministic core, with G3 fallback
pre-agreed.** Deterministic capstone (1770–1778 + 1780–1781) must
be publishable without 1779; 1779 then strengthens scope. Do not
let 1779's difficulty delay or contaminate the deterministic label.

---

## Stage 1780 `ScopeProcessReaudit` — residuals 11, 12

Class D. Re-audit, do not re-draft: every scope/generality leg of
1729–1768 and every process item of 1749–1757 gets exactly one
disposition — **(i)** projection/extension of the canonical tuple
(only where a named theorem actually proves it), **(ii)** bounded
by its existing NEGATIVE at the stated scope, or **(iii)** named
scope exclusion carried into 1781's headline. Disposition (i) is
expected to be rare; claiming it without the projection theorem is
the main overclaim risk in this stage.

### Exact reuse and dispositions

Scope legs 1729–1737 (gate: 1738 `scope_gate_NEGATIVE`):

| Draft | Headline / NEGATIVE | Disposition |
|---|---|---|
| 1729 continuum | `invariant_law_refinement_limit`; `escaping_no_tightness_NEGATIVE` | (iii) finite-agent exclusion; (ii) tightness boundary. No continuum equilibrium, no limit-law = tuple distribution. |
| 1730 money/banking | `money_price_return`, `settlement_waterfall_total`; `money_growth_dilutes_NEGATIVE` | (iii) no banking intermediation equilibrium; settlement pool not identified with tuple. See also 1762. |
| 1731 open economy | `overall_balances_mirror`; `surplus_is_counterpart_deficit_NEGATIVE` | (iii) closed-economy exclusion; trade flows/prices not derived. See also 1763. |
| 1732 demographics | `replacement_threshold_bridge`; `below_replacement_shrinks_NEGATIVE` | (iii) fixed population (subject to 1777 active-set scope); fertility not endogenous. See also 1764. |
| 1733 climate | `critical_and_carbon_constraints`; `breach_iff_NEGATIVE` | (iii) emissions/damage not derived from joint production. See also 1767. |
| 1734 autonomous agents | `ai_agent_income_floor`; `below_required_margin_NEGATIVE` | (ii) income-floor boundary at supplied weights; (iii) agent objectives/alignment equilibrium excluded. See also 1765. |
| 1735 calibration | `calibration_bounds_bridge`; `regime_not_identified_NEGATIVE` | (ii) bounds-not-point-identification boundary; empirical identification excluded. See also 1759/1760. |
| 1736 measurement | `coverage_and_reproduction`; `gap_positive_iff_NEGATIVE` | (iii) real-data measurement excluded (stopped scope); record-to-coordinate identification not claimed. |
| 1737 complexity | `certified_bounds_bridge`, `bisection_width_bridge`; `width_positive_NEGATIVE` | (ii) certified approximation boundary; no complexity-class claim. See also 1766. |

Generality legs 1739–1747 (gate: 1748 `generality_gate_PARTIAL` —
generality holds inside each dimension at supplied structure, fails
unconditionally at every dimension):

| Draft | Headline / NEGATIVE | Disposition |
|---|---|---|
| 1739 utility | `general_utility_household_PARTIAL`, `general_utility_planner_PARTIAL`, `crra_and_log_in_general_class`; `convex_utility_no_supergradient_NEGATIVE` | (i) only to the extent 1774's envelope/interiority lands at the tuple; otherwise (ii) arbitrary-`u` decentralisation at supplied supergradient path. |
| 1740 production | `general_production_exhaustion_PARTIAL`; `factor_shares_not_pinned_NEGATIVE` | (ii) exhaustion at supplied technology/ray-derivative; factor shares not pinned — bounds any share claim in 1781. |
| 1741 depreciation | `general_depreciation_golden_PARTIAL`, `general_depreciation_share_PARTIAL`; `fixed_share_suboptimal_NEGATIVE` | (i) general `δ ∈ (0,1)` already in tuple primitives; endogenous depreciation (iii) excluded, not needed. |
| 1742 shocks | `general_shocks_clearing_PARTIAL`, `general_shocks_share_PARTIAL`; `ownership_does_not_insure_NEGATIVE` | Superseded by 1779 if it lands; otherwise (iii) stochastic scope exclusion per G3. Do not count 1742 as stochastic closure. |
| 1743 governance | `general_governance_exists_PARTIAL`, `general_governance_dichotomy_PARTIAL`; `no_pure_ballot_NEGATIVE`, `equilibrium_not_unique_NEGATIVE` | Superseded by 1776 at derived shares/menu; generality-over-supplied-data reading (ii) only. |
| 1744 ownership rights | `general_ownership_rights_PARTIAL`, `general_issuance_rule_PARTIAL`; `pro_rata_no_rights_NEGATIVE` | (ii) rights general over supplied issuance/shares; enforcement-as-separate-object (iii) excluded. |
| 1745 price system | `general_price_exists_PARTIAL`, `general_price_unique_PARTIAL`; `no_clearing_below_cost_NEGATIVE` | Superseded by 1773 binding price in tuple; tâtonnement discovery remains (iii) per 1726. |
| 1746 viability kernel | `general_viability_kernel_PARTIAL`; `feasible_not_viable_NEGATIVE` | (i) only via 1776/1779 kernel-preservation at tuple; kernel relative to supplied bounds must be stated. |
| 1747 regime atlas | `crs_vs_leontief_PARTIAL`, `slack_vs_binding_PARTIAL`; `discontinuous_supply_NEGATIVE` | (ii) leg-by-leg comparison; no cross-regime identification or welfare ranking. |

Process/audit legs 1749–1757 and scope sweep 1759–1768 (gate:
1769 `scope_capstone_PARTIAL`, `not_scopeComplete_NEGATIVE`,
10 scope residuals, none derived):

| Draft | Content | Disposition |
|---|---|---|
| 1749 | `supplied_derived_zero_audit_PARTIAL`; 12 residuals, `isDerived = false` throughout | Replaced by 1781's theorem-backed residual enumeration; the `isDerived`-by-definition pattern must not be reused as evidence (see 1781 gates). |
| 1750 | `duplicate_reuse_zero_audit_PARTIAL`; stage-number list, no duplicates | Process: rerun duplicate/reuse audit over 1770–1781 against integrated base; semantic duplicate-zero is a checklist result, not a theorem. |
| 1751 | `witness_panel_final`; `panel_does_not_pin_NEGATIVE` | Process: witness panel rebuilt at canonical tuple in 1781. |
| 1752 | `negative_atlas_final`; `cycle_no_rank_NEGATIVE` | Process: NEGATIVE atlas updated with 1776–1779 boundaries at tuple. |
| 1753 | `docs_about_sync_PARTIAL`; `about_unsynced_NEGATIVE` | Process gate: docs/About/manifest sync verified at release, not by stage. |
| 1754 | `ci_cache_sequence_PARTIAL`; `lakefile_only_NEGATIVE` | Process gate: workflow/cache fix verified by CI verdicts, not by stage. |
| 1755 | `external_review_package_PARTIAL`; `missing_residuals_NEGATIVE` | Process gate: package assembled; external review itself is external, unbounded time, never a Lean claim. |
| 1756 | `empirical_protocol_gate_PARTIAL`; `stopped_gate_NEGATIVE` | Process gate: empirical execution stopped until resumed; no empirical claim in capstone. |
| 1757 | `release_bridge_final_PARTIAL`; `warning_blocks_NEGATIVE` | Process gate: release bridge arithmetic does not change mathematical label. |
| 1759 estimator | `exact_recovery_at_nonzero_scale`, `weak_identification_rescaling`, `tolerance_widens_fibre`; `no_observable_only_estimator_NEGATIVE` | (ii) non-estimability boundary; (iii) empirical estimation excluded. |
| 1760 measurement error | `bounded_error_interval`, `same_observed_truths_within_two_eps`; `same_observed_distinct_truths_NEGATIVE` | (ii) interval-identification boundary; (iii) data-to-coordinate identification excluded. |
| 1761 continuum limit | `continuum_price_afriat_leg`, `continuum_price_unique_leg`, `finite_grid_refinement_leg`, `finite_agent_concentration_leg`; `stationary_selection_NEGATIVE`, `escaping_no_tightness_NEGATIVE` | (iii) continuum exclusion (with 1729); legs are separate tuples, not a limit theorem for the canonical tuple. |
| 1762 banking re-entry | `settlement_bundle_leg`, `netting_does_not_create_leg`, `price_level_leg`, `escrow_not_cash_leg`, `waterfall_leg`; `money_does_not_create_resources_NEGATIVE` | (ii) intermediary layers do not create resources; (iii) banking coexistence equilibrium excluded (with 1730). |
| 1763 foreign arbitrage | `inflow_offset_by_repatriation`; `inflow_without_offset_NEGATIVE` | (iii) open-economy exclusion (with 1731). |
| 1764 entrant dilution | `issuance_race_threshold`, `issuance_matching_entrants_preserves`, `entrant_dependency_rises`; `fixed_shares_dilute_NEGATIVE` | (ii) dilution threshold boundary; (iii) endogenous entry/fertility into tuple excluded — note interaction with 1777: firm entry is in core, population entry is not; headline must distinguish them. |
| 1765 autonomous-agent misalignment | `control_cap_and_majority`, `collusion_raises_concentration`, `penalty_above_gain_aligns`; `penalty_below_gain_misaligns_NEGATIVE` | (ii) alignment boundary at supplied distribution/penalty; (iii) misalignment equilibrium excluded (with 1734). |
| 1766 computation | `bisection_reaches_epsilon`, `certified_epsilon_pin`, `iterate_certificate_pin`; `finite_precision_not_exact_NEGATIVE` | (ii) certified approximation; (iii) complexity classification excluded (with 1737). |
| 1767 climate stock | `carbon_path_closed_form`, `damage_coupled_to_stock`; `breach_not_self_correcting_NEGATIVE`, `positive_net_emissions_breach_eventually_NEGATIVE` | (iii) sustainability coupling excluded; stock/emissions supplied (with 1733). |
| 1768 zakat levy | `zakat_coordinate`, `zakat_share_floor`, `zakat_funds_grant`; `zakat_does_not_equalise_NEGATIVE` | (ii) levy coordinate at supplied rate/nisab/base; Shariah validation is a non-Lean process gate; incidence on derived `s/κ` not discharged unless 1776/1777 tuple carries it — if not carried, (iii). |

### Missing mathematics

Almost none, by design. The only formal content is one re-audit
theorem enumerating the legs above with disposition tags, each tag
backed by the named theorem or by an explicit exclusion string that
1781's headline reproduces. Any leg upgraded to disposition (i)
needs its projection theorem proved in 1776–1779 or in 1780
itself; budget for zero such upgrades and treat any that lands as
scope strengthening, not as plan.

### Feasible statement

```lean
theorem scope_process_reaudit :
    (∀ leg ∈ scopeLegs1729_1768, disposition leg ∈
        {projection, negativeBounded, excluded}) ∧
    (∀ leg ∈ scopeLegs1729_1768, disposition leg = projection →
        ∃ thmName, projectionTheoremAtTuple leg thmName) ∧
    processChecklistState = recordedState
-- with scopeLegs1729_1768 an explicit list, length checked,
-- and excluded legs' exclusion strings exported for 1781.
```

### Scope exclusions (the output of this stage)

Finite-agent, closed-economy, fixed-population, deterministic-core
(unless 1779 lands), no banking intermediation, no continuum, no
endogenous fertility/climate coupling, no autonomous-agent
objectives, no empirical estimation/measurement claim, no
complexity-class claim, no legal/Shariah operational validation,
no external-review validation. Each must appear in 1781's headline
documentation, not only in release notes (roadmap gate G4).

### Kill criteria

- Any 1729–1768 leg missing from the enumeration, or dispositioned
  (i) without a named projection theorem at the canonical tuple
  ⇒ overclaim; stage fails its purpose.
- Process items (1753–1757) stated as discharged by the stage
  rather than by CI/release evidence ⇒ process overclaim.
- Exclusion strings not exported verbatim to 1781 ⇒ silent scope
  drop downstream; treat as kill criterion for 1781, recorded here.

**Verdict: attempt; low-medium, mostly audit discipline.** Start
the enumeration early (parallel with 1776–1778); finalise
dispositions only after 1776–1779 outcomes are known, since
several dispositions depend on them.

---

## Stage 1781 `ClosedConditionalCapstone` — all residuals

The capstone is a gate, not a drafting exercise. Its content is:
one tuple, every coordinate derived or NEGATIVE-bounded, residual
count 0 by the stated definition, scope exclusions in the
headline. If the gates do not pass, the honest output is a
NEGATIVE atlas of survivors with PARTIAL label, in the pattern of
1716/1758/1769 — pre-commit to that fallback now.

### Exact reuse

- Residual enumeration pattern of 1749/1758 (12 residuals:
  `pathIdentification, kappaLevel, bindingPriceInTuple,
  stochasticGeneralIdentified, envelopeEulerInteriority,
  jointUniquenessMultiplicity, governanceBallotDerived,
  retainedContestabilityInTuple, heterogeneityEntryExitEsc,
  multiSectorPostWageStability, scopeAndGenerality1726_1748,
  processGates`) and 1769 (10 scope residuals) — as *checklists to
  discharge*, not as proof technique. In 1749/1758/1769,
  `isDerived` is defined as `false` and counts are proved by
  `decide`; that honestly certifies PARTIAL. The symmetric trick —
  defining residuals as `[]` or `isDerived` as `true` and proving
  count 0 by `decide` — would certify nothing. 1781 must not use
  it (gate G-1781-1 below).
- Headline legs: 1771 existence, 1772 path identification, 1773
  binding price + `ph` + `κ` modulo scale, 1774 envelope/TVC (or
  named regularity assumptions per roadmap G1), 1775 conditional
  uniqueness + multiplicity exhibit, 1776 ballot/retained/floor,
  1777 heterogeneity/entry-exit/ESC (or recorded fallback), 1778
  projection + stability, 1779 stochastic (or G3 exclusion), 1780
  dispositions.
- NEGATIVE atlas: 1752 pattern, updated with boundaries restated
  at the canonical tuple — `κ` level (1677 lineage), institutional
  multiplicity / ballot non-uniqueness (1721), active set not
  pinned (1719), grant shortfall (1673, audit), corner
  supergradients (1681, audit), pro-rata non-convergence (1725),
  calibration not derived (1726), ownership does not insure wage
  risk (1697), assetless post-wage zero income (1724),
  consumption share ≠ wealth share (1718), escrow ≠ reserve
  (1722), capture without floor (1704).
- Witness panel: 1751 pattern, rebuilt at the canonical tuple —
  one concrete primitive set with a proved equilibrium path
  exhibiting the derived coordinates, not three separate-tuple
  witnesses.

### Missing mathematics

None new. If drafting 1781 discovers missing mathematics, that
discovery belongs to the responsible earlier stage and the
capstone waits. The only new formal objects are the residual
discharge enumeration and the headline statement assembling
1770–1780 conclusions about the single tuple `z`.

### Feasible statement (shape)

```lean
theorem closed_conditional_capstone (par : Primitives I κ J)
    (hpar : par.Valid) (hprim : par.PrimitiveAssumptions) :
    ∃ z : ℕ → JointState I κ J,
      JointEquilibrium par z ∧
      derivedCoordinates par z ∧        -- s κ m p w ph x' ballot
                                        -- retained floor esc sector
      negativeBoundaries par z ∧        -- atlas, at this tuple
      residualDischarge = allResiduals ∧
      scopeExclusions = headlineExclusions
```

Headline documentation must state, in the theorem's own doc
comment: finite-agent, closed-economy, fixed population,
deterministic core (or stochastic extension if 1779 landed, with
its own exclusions), `κ` identified modulo scale under the named
normalisation, uniqueness conditional only, stability under named
primitives and `lam < 1`, post-wage as regime restriction (unless
derived), and the process gates (empirical stopped, external
review, legal/Shariah validation) as outside the theorem.

### Capstone gates — all must pass before the label is earned

- **G-1781-1 (residual zero is theorem-backed).** Each of the 12
  residuals is discharged by a named theorem about the canonical
  tuple, a named NEGATIVE at that tuple, a named scope exclusion
  from 1780, or a named process-gate state. No `decide`-on-empty-
  list, no `isDerived := true` by definition. The discharge table
  is printed in the module header with theorem names.
- **G-1781-2 (one tuple).** Every leg of the headline is about the
  same `z` from 1771 (and, if folded in, the same stochastic `z`
  from 1779 with degenerate restriction to it). A leg about any
  other tuple demotes the capstone to PARTIAL atlas.
- **G-1781-3 (supplied-vs-derived audit).** Field-by-field table
  for `JointState`/`Primitives`: every supplied field is a
  primitive with economic meaning; every outcome coordinate is
  derived in a named stage. Any supplied outcome field ⇒ PARTIAL.
- **G-1781-4 (decision gates recorded).** Roadmap G1 (envelope
  proved vs regularity assumed), G2 (entry/exit core vs fallback
  exclusion), G3 (stochastic in vs extension), G4 (exclusions in
  headline) each recorded with the outcome actually achieved, and
  headline wording matching the weaker outcome wherever a fallback
  was taken.
- **G-1781-5 (NEGATIVE + witness at tuple).** Atlas boundaries and
  non-vacuity witness proved at the canonical tuple, per ground
  rule 4.
- **G-1781-6 (compile/audit gates).** Strict compile-clean 0
  errors / 0 warnings per stage (local + lane verdicts), reuse/
  duplicate audit zero (1750 rerun over 1770–1781), full integrated
  CI 0/0, axiom audit standard axioms only, manifest/docs/About/
  CITATION sync, verify_release + check_build_log PASS, identity
  verified before push. Process evidence cited by run/verdict, not
  asserted.
- **G-1781-7 (label wording).** "Fully closed conditional" only,
  with conditions named. Never "unconditional", never "complete"
  without the scope exclusions in the same sentence/statement.
  Residuals 2 and 6 make the unconditional claim false, permanently.

### Kill criteria

- Any gate G-1781-1…7 fails ⇒ capstone is issued as PARTIAL
  NEGATIVE atlas naming the surviving residuals (1716/1758/1769
  pattern). No partial-credit relabelling, no dropping the failing
  leg from the headline while keeping the label.
- Headline implies empirical, legal/Shariah, or external-review
  validation ⇒ overclaim, reject wording.
- Capstone drafted before 1776–1780 verdicts exist ⇒ premature;
  the stage is assembled from verdicts, not in parallel with them
  (header/checklist preparation in parallel is fine).

**Verdict: attempt last, on evidence.** Feasible exactly to the
extent 1770–1780 land; its difficulty is discipline, not proof.

---

## Summary table

| Stage | Residuals | Class | Reuse verdict | New mathematics | Main risk | Fallback |
|---|---|---|---|---|---|---|
| 1776 ballot/retained | 7, 8 | A+B (C grant) | 1721/1701/1704 compose; 1702 duplicate, drop | Menu/payoff generation; floor invariance; retained coupling | Floor defined so invariance is provable | Ballot-only closure; retained/floor PARTIAL named |
| 1777 heterogeneity/entry-exit/ESC | 9 | B (A ESC) | 1718/1719/1722 characterisations compose | Active-set/price fixed point; salvage feedback; derived `s_i` | Coupled existence | Fixed-population exclusion + extension (G2) |
| 1778 multi-sector/post-wage/stability | 10 | A (C pro-rata) | 1723/1724 projections; 1725 iff + geometric; 1726 boundary | Ratio-convergence discharge; sector prices or exclusion | Analytic discharge on canonical path | Conditional stability, iff characterisation |
| 1779 stochastic | 4 | B | 1697/1698/1720/1705 legs; 1699 superseded by 1720 | History-contingent existence; general `σ`/heterogeneous patience; degenerate identification | Measurable-selection existence | Deterministic-core capstone first (G3); Markov/general-`δσ` extension |
| 1780 scope/process | 11, 12 | D | 1729–1768 legs dispositioned; 1749–1757 process checklist | None (enumeration theorem) | Disposition (i) claimed without projection theorem | Exclusions carried to headline |
| 1781 capstone | all | — | 1749/1758/1769 checklists discharged, not copied as proof | None | Label earned before gates pass | PARTIAL NEGATIVE atlas |

Sequencing reminder: 1776–1778 parallel after 1770–1773, with the
1777 existence spike first; 1779 after deterministic core; 1780
enumeration early, dispositions late; 1781 assembled from verdicts
only.
