# Residual feasibility audit — Stages 1749/1758/1769, residuals 1–12

Date: 2026-12-17. Read-only audit of `drafts-1667-closure/`
(1749, 1758, 1769, `GAP_AUDIT_1717_PLUS.md`,
`GAP_SWEEP2_1759_PLUS.md`, `FINAL_AUDIT_1749_1758.md`, stage
headers 1667–1769). No integration, push, or status write.

## Verdict in one paragraph

Yes, the PARTIAL capstones can be turned into a **fully closed
conditional theorem with proved NEGATIVE boundaries**. No, they
cannot honestly become an **unconditional** joint fixed point with
every coordinate derived from nothing: residuals 2 and 6 are
provably false unconditionally (scale fibre; multiplicity), and
sub-parts of 5, 8, 10 are false at corners / grant regime /
pro-rata issuance. "Fully closed" must therefore mean: one
canonical expanded joint tuple, every coordinate either derived
inside it under named primitive assumptions, or bounded by a
NEGATIVE at that same tuple, residual count 0 **by that
definition**. More bridge stages joining unidentified tuples
will not achieve this; a canonical expanded joint state/tuple
redesign is needed first, then a small number of existence /
identification theorems stated on it.

## Classification summary

| Class | Meaning | Residuals | Count |
|---|---|---|---:|
| A | Closable from existing base by identification/composition once canonical tuple exists | 3, 7, 10 | 3 |
| B | Requires genuinely new mathematics or explicit primitive assumptions | 1, 4, 5, 8, 9 | 5 |
| C | Unconditional claim false; NEGATIVE boundary is the closure | 2, 6 | 2 |
| D | Process/external; partly discharged by 1726–1769 compile-clean + integration | 11, 12 | 2 |

Sub-boundaries class C inside B/A residuals: corner
supergradients (5, Stage 1681), grant-regime `lam < 1` full
financing (8, Stage 1673), pro-rata ownership convergence
(10, Stage 1725), ownership price from dividends alone
(3, Stage 1694).

## The redesign that replaces bridge stages

Define once, in one module, a canonical dated joint state and
equilibrium predicate; every later theorem is about this object
only. Sketch:

```lean
structure JointState (I κ J : Type*) where
  K : ℝ            -- productive capital
  Kc : ℝ           -- compute capital
  x : I → ℝ        -- ownership shares, simplex
  s : ℝ            -- dated aggregate saving share (output, not input)
  κs : I → ℝ       -- dated saving fractions (output)
  m : I → ℝ        -- dated non-labour income (output)
  p : κ → ℝ        -- goods/compute prices incl. binding scarcity price
  w : ℝ            -- wage
  ph : ℝ           -- ownership-claim price
  retained : ℝ     -- retained-earnings coordinate
  floor : ℝ        -- contestability floor
  ballot : I → ℝ   -- vote weights, to be proved = x
  esc : ESCBookBudgetDynamics.EndogenousState I Unit κ
  sector : J → ℝ   -- sector allocations

def JointEquilibrium (par : Primitives I κ J)
    (z : ℕ → JointState I κ J) : Prop :=
  (∀ t, HouseholdOptimal par (z t) (z (t+1))) ∧
  (∀ t, FirmOptimal par (z t)) ∧
  (∀ t, MarketClearing par (z t)) ∧
  (∀ t, IssuanceFinanced par (z t) (z (t+1))) ∧
  (∀ t, OwnershipSuccessor par (z t) = (z (t+1)).x) ∧
  (∀ t, GovernanceBallot par (z t)) ∧
  (∀ t, RetainedContestabilityMaintained par (z t) (z (t+1))) ∧
  (∀ t, ESCAccountsMatch par (z t)) ∧
  ViableForever par z ∧ Transversality par z
```

Primitives (supplied, legitimately): preferences/patience
`β`, technology, depreciation `δ`, endowments, institutional
rule *parameters* (menu/amendment rule as a rule, not its
outcome), normalisation for `κ` level, shock process.
Derived (must be outputs): `s_t, κ_t, m_t, p_t, w_t, ph_t`,
successor shares, ballot weights/outcome, retained split,
contestability floor maintenance, ESC balances, sector
allocations, active firm set.

Kill criterion (unchanged): if closing a residual needs a new
supplied *outcome* field, it is not closed; either restate as
primitive assumption with economic meaning, or prove the
NEGATIVE boundary. Conjoining legs about different tuples is
not closure.

---

## Residual 1 — Dated-share path identification — **B**

Evidence: 1700 obstruction characterised, identification not
closed; 1710/1712 `κ/s` not derived on path; gap audit decisive
gap 1. Paths 1038 (non-stationary), 1117 (owner saving),
1179 (transition labour) never shown one path; constant `e.s`
in 1028 vs dated `s_t` in 1117 is a type-level mismatch, not a
missing lemma.

Missing theorem, plain: there exists a dated path
`z : ℕ → JointState` satisfying `JointEquilibrium`, whose
saving share, labour hours, and capital path coincide with the
1117 owner-saving path, the 1179 labour path, and a 1038
non-stationary equilibrium at the same derived incomes; and
`s_t → s*` under named stability conditions (residual 10).

```lean
theorem dated_joint_equilibrium_exists (par : Primitives I κ J)
    (hpar : par.Valid) :
    ∃ z : ℕ → JointState I κ J, JointEquilibrium par z ∧
      (∀ t, (z t).s = OwnerSavingPath.saving_share par t) ∧
      (∀ t, hours par (z t) = TransitionDividendLabour.hours_path par t)
```

Reuse: `OwnerSavingPath.saving_share`,
`constant_share_negative` (1117);
`NonStationaryEquilibrium.exists_nonstationary` (1038);
`TransitionDividendLabour.labour_transition_exists`,
`hours_path` (1179); `EndToEnd.productive_ownership` (1028,
restated dated); 1670 derived aggregate `s`; 1668–1675
derived `κ/m`/returns/issuance/successor/clearing legs.
Supplied: primitives only. Derived: whole dated path.
New mathematics: existence for the dated correspondence
(compactness/continuity/Kakutani-style argument in the
programme's existing correspondence machinery, 1707/1708
kernel-selected only) — this is the hard core theorem.
Kill criterion: existence only kernel-selected or only with
supplied `s_t` sequence ⇒ PARTIAL, stop.
Difficulty/risk: **high**; the single largest item. Everything
else hangs off this tuple existing.

## Residual 2 — κ level identification — **C**

Evidence: 1677 `level_not_identified_NEGATIVE` — `(1,2)` and
`(2,4)` give identical successor shares; 1678 normalisation
loses level; 1679 identification conditional on one level
condition, load-bearing by NEGATIVE. This is not a gap; it is
a proved impossibility. Successor shares determine patience
only up to common scale, mathematically necessarily.

Missing theorem, plain: none positive. Closure is the
boundary statement inside the capstone: `κ` derived **modulo
scale**, level fixed by an explicit normalisation primitive
(e.g. `∑ κ = 1` or one reference agent), and no theorem
claims more.

```lean
theorem kappa_identified_mod_scale (h : JointEquilibrium par z) :
    ∃ c > 0, ∀ i, (z 0).κs i = c * par.β i   -- ratios derived
theorem kappa_level_not_identified_NEGATIVE : ¬ ∀ κ β x, ...
  -- Stage 1677 exhibit, restated at JointState
```

Reuse: 1677–1679 complete; `ConstrainedShares.saveStep`;
Stage 1318 `kappa_pinned`, `kappa_not_identified_on_path`.
Supplied: normalisation (primitive, named). Derived: ratios.
Kill criterion: any capstone wording implying level derived
from shares alone ⇒ false claim, reject.
Difficulty: **low** — already proved; only capstone wording
and tuple field discipline remain.

## Residual 3 — Binding price in tuple + ownership-price level — **A** (with C sub-boundary)

Evidence: 1687–1693 general clearing price beyond unit-cost
pin proved at clearing-theorem level (1320 compose);
1695/1696 binding price *inside* 1656 tuple not claimed;
1694 yield derived at supplied `ph`, level supplied,
`price_not_pinned_by_dividends_NEGATIVE`.

Missing theorem, plain: in the canonical tuple the price
coordinate equals the 1320 binding/slack clearing price (not
`unitCost par.q par.a`), and `ph` clears the claim market:
value of new claims issued equals derived saving routed to
issuance, with dividend yield as corollary. Dividends alone
do not pin `ph` (proved); market clearing plus transversality
(no bubble, 1272) does.

```lean
theorem binding_price_and_ph_in_tuple (h : JointEquilibrium par z) :
    (∀ t, (z t).p = clearingPrice par (z t)) ∧
    (∀ t, (z t).ph * newClaims par (z t) = derivedSaving par (z t)) ∧
    (∀ t, dividendYield par (z t) = dividends par (z t) / (z t).ph)
```

Reuse: `EndogenousFactorPriceClearing.clearing_regimes`,
`clearing_price_unique`, `endogenous_clearing_exists` (1320);
1688 slack/binding partition; 1689 factor prices; 1692 Walras
at derived incomes; `TransversalityNoBubble.claim_price_fundamental`,
`tvc_derived` (1272); `ComputeEquityIssueClearing.issue_clears_at_pstar`;
1673 issuance fed by derived saving.
Supplied: technology/endowment primitives. Derived: `p, w, ph`.
Kill criterion: `ph` enters as parameter field of the tuple
rather than clearing output ⇒ not closed.
Difficulty: **medium**; composition once residual 1's tuple
exists. No new existence theory beyond 1320 + claim clearing.

## Residual 4 — Stochastic general tuple identified — **B**

Evidence: 1697 degenerate regression, 1698 Markov/full-
depreciation/log (1118), 1699/1720 partial-depreciation legs
joined, 1705 viability + stochastic clearing joined not
identified. General `δ ∈ (0,1)`, `σ ≠ 1`, heterogeneous
patience, history-dependent successor in one stochastic joint
fixed point: absent.

Missing theorem, plain: a history-contingent joint equilibrium
`z : History → JointState` for general depreciation and CRRA
`σ`, statewise clearing and Euler equations, ownership
successor history-dependent, whose degenerate-shock
restriction is exactly the deterministic tuple of residual 1.

```lean
theorem stochastic_joint_equilibrium_exists (par : Primitives I κ J)
    (hpar : par.Valid) (hδ : 0 < par.δ ∧ par.δ < 1) :
    ∃ z : History par → JointState I κ J,
      StochasticJointEquilibrium par z ∧
      degenerateRestriction z = deterministicTuple par
```

Reuse: `StochasticWorkerOwnerGEPartialDepreciation.clearing_every_history`,
`owner_optimal_pathwise`, `worker_euler_statewise`,
`saving_share_state_contingent`,
`degenerate_and_independent_regression` (1193);
`StochasticOptimal.bellman_eq`, `policy_attains` (1118);
1682/1683 CRRA all-`σ` supergradients; 1705 viability join.
Supplied: shock process/primitives. Derived: statewise tuple.
New mathematics: measurable-selection / correspondence
existence over histories; identification of degenerate limit.
Kill criterion: only degenerate, Markov, or full-depreciation
cases ⇒ PARTIAL (that is current state).
Difficulty/risk: **high**, second only to residual 1. Can be
scoped: deterministic-core capstone closed first, stochastic
as named extension theorem, if scope wording is plain.

## Residual 5 — Envelope/Euler growth, Ramsey TVC, Class B interiority — **B** (C at corners)

Evidence: 1680 concave-interior supergradients PROVED;
1681 corner supergradient can fail (NEGATIVE); 1682/1683
CRRA all `σ`; 1684 tuple TVC derived but ≠ Ramsey TVC, not
identified; 1685 supergradient leg of 1119 discharged,
Euler growth + Ramsey TVC supplied, envelope open,
interiority open.

Missing theorem, plain: at an interior optimum of the
canonical tuple, Euler growth follows from optimality
(envelope theorem for the value function), tuple TVC equals
Ramsey TVC, and interiority holds under named Inada-type
primitive conditions; at corners the statement is false and
1681 is the boundary.

```lean
theorem envelope_euler_interior (h : JointEquilibrium par z)
    (hInada : par.Inada) :
    (∀ t, Interior (z t)) ∧ EulerGrowth par z ∧
    TupleTVC par z ↔ RamseyTVC par z
theorem corner_boundary_NEGATIVE : ... -- Stage 1681, at JointState
```

Reuse: 1680–1686; `ConcaveDecentral.planner_is_equilibrium`,
`equilibrium_is_planner` (1119); `RamseyConcave` path objects;
1272 `tvc_derived`.
Supplied: Inada/concavity primitives (explicit, standard).
Derived: interiority, Euler growth, TVC identification.
New mathematics: envelope/differentiability argument in Lean
is genuinely new formalisation work, even though the
economics is textbook.
Kill criterion: Euler growth or TVC remains a hypothesis of
the capstone ⇒ conditional only, label as such.
Difficulty: **medium-high** formalisation risk; low conceptual
risk. Alternative closure: keep Euler/TVC as named primitive
regularity assumptions — honest, weaker, much cheaper. Choice
belongs in roadmap gate, not hidden.

## Residual 6 — Joint uniqueness vs multiplicity — **C**

Evidence: 1709 uniqueness economic/conditional, multiplicity
institutional, joint uniqueness open; 1691 1283 exhibit is
two scalar zeros, not equilibria; 1717 two-candidate
uniqueness inside one tuple PARTIAL; 1727 ranked multiplicity
inside a criterion, `no_criterion_free_ranking_NEGATIVE`.
Unconditional uniqueness is false in this class of economies
(institutional multiplicity already exhibited); demanding it
is demanding a false theorem.

Missing theorem, plain: the exact dichotomy — uniqueness of
the economic coordinates under named contraction/monotonicity
primitives, and a true two-equilibrium exhibit (both full
`JointEquilibrium`, differing institutionally) with welfare
ranking under a named criterion; no criterion-free ranking.

```lean
theorem joint_uniqueness_conditional (hcond : par.Contraction) :
    ∀ z z', JointEquilibrium par z → JointEquilibrium par z' →
      economicCoords z = economicCoords z'
theorem joint_multiplicity_exhibit :
    ∃ z z', JointEquilibrium par z ∧ JointEquilibrium par z' ∧ z ≠ z'
```

Reuse: `EndToEnd.uniqueEquilibrium`, `stationaryUnique`
(1028); `CRRAMultiplicity.multiplicity_exhibit`, `walras_gap`,
`sigma_threshold` (1283, upgraded from zeros to equilibria);
`MarkovPerfectGovernanceExistence.negative_equilibrium_not_unique`;
1717, 1727, 1728 `dominated_equilibrium_persists_NEGATIVE`.
Supplied: contraction conditions / welfare criterion (named).
Derived: conditional uniqueness; multiplicity exhibit.
Kill criterion: capstone claims uniqueness without conditions,
or multiplicity exhibit is scalar zeros not equilibria.
Difficulty: **medium**; exhibit construction is the work.

## Residual 7 — Governance ballot at derived shares — **A**

Evidence: 1702 selection from supplied admissibility; 1703 P9
distributions/feedback supplied; 1721 ballot equilibrium at
derived shares PARTIAL (menu/admissibility still supplied).
Finite-agent ballot existence is standard fixed-point
composition; the missing piece is tuple identification, not
new theory.

Missing theorem, plain: in the canonical tuple, vote weights
equal derived ownership shares, payoffs evaluated at derived
incomes, admissibility/menu generated by the institutional
rule primitive applied to tuple state, and the ballot outcome
is a (mixed) equilibrium of that game, feeding the successor
institutional coordinate.

```lean
theorem ballot_at_derived_shares (h : JointEquilibrium par z) :
    ∀ t, (z t).ballot = (z t).x ∧
      BallotEquilibrium (menuOf par (z t)) (payoffsAt par (z t)) (outcome par (z t))
```

Reuse: `MarkovGovernance.MixedStationaryVotingEquilibrium`
(via 1665/1702); `MarkovPerfectGovernanceExistence.admissible_equilibrium_exists`,
`adoption_dichotomy`; `GovernanceProductionFeedback.governed_equilibrium_of_feedback_closure`;
`CaptureConcentration.herfindahl_ge/le_one`; 1721.
Supplied: institutional rule parameters (primitive).
Derived: weights, menu instance, outcome, successor rule state.
Kill criterion: `govW/govQ/govProp/govPay/govBeta`-style
package fields supplied as outcomes ⇒ not closed.
Difficulty: **medium-low** once canonical tuple exists.

## Residual 8 — Retained/contestability maintained in-tuple — **B** (C grant boundary)

Evidence: 1701 retained split derived, target/inflow/surplus
supplied, not inserted; 1704 contestability at supplied
floor, maintenance not proved; 1673 grant regime `lam < 1`
full financing fails, shortfall NEGATIVE — proved boundary,
not gap.

Missing theorem, plain: retained-earnings rule and
contestability floor are coordinates of the canonical tuple,
maintained by the equilibrium successor map (floor at `t+1`
is output of rule applied at `t`, and viability kernel
membership is preserved), transfers derived from
institutional coordinates; and in grant regime full financing
is impossible, shortfall exactly quantified.

```lean
theorem retained_contestability_maintained (h : JointEquilibrium par z) :
    ∀ t, (z (t+1)).retained = retainedRule par (z t) ∧
         (z (t+1)).floor = floorRule par (z t) ∧
         floorMaintained par (z (t+1))
theorem grant_shortfall_NEGATIVE (hlam : par.lam < 1) : ... -- 1673
```

Reuse: `OptimalComputeRetentionPayout.optimal_retention_exists`;
`FundingPortfolioAndGoodsClosure.retained_distribution_split`;
`Entrenchment.entrenchment_headline`, `no_floor_fixed_quota_fails`;
`IssuanceSettlement.grant_shortfall`, `settled_is_invest`;
1701/1704; kernel machinery 1324
`WholeDomainSuccessorClosure.kernel_good`, `kernel_maximal`.
Supplied: rule parameters. Derived: retained/floor path,
maintenance. New mathematics: invariance of floor under
successor map coupled to ownership dynamics — a real proof
obligation, not composition.
Kill criterion: floor is a hypothesis re-assumed each period
⇒ not maintained, PARTIAL.
Difficulty: **medium-high**.

## Residual 9 — Heterogeneity, entry/exit, ESC join — **B**

Evidence: 1718 heterogeneous clearing/uniqueness PARTIAL
(prices supplied in 1661 lineage); 1719 entry/exit boundary
at one supplied population; 1722 ESC book canonical as
account join PARTIAL. ESC join is composition (A sub-part);
dynamic entry/exit with free-entry condition inside tuple is
absent from base (gap audit scope gap 9).

Missing theorem, plain: heterogeneous agents/firms in the
canonical tuple with endogenous active set: firms active iff
profit covers entry cost at derived prices, exit/salvage
feeds ownership/issuance, free-entry zero-profit at margin;
ESC book accounts equal tuple settlement/funding/ownership
accounts with no double counting.

```lean
theorem heterogeneous_entry_exit_esc (h : JointEquilibrium par z) :
    (∀ t j, Active par (z t) j ↔ entryCost par j ≤ profit par (z t) j) ∧
    (∀ t, ESCAccountsMatch par (z t))
```

Reuse: `HeterogeneousFirmTechnology.active_iff_cutoff` (1368);
`HeterogeneousIssuance.clearing_exists`, `floor_every_step`
(356); `UnequalPatienceComputeGE.aggregate_saving_heterogeneous`
(1181); `ComputeOperatorEntryExit`; `ESCBookBudgetDynamics.budget_lines_derived`,
`solvency_preserved` (1252);
`ContractGovernanceCorrespondence.fixed_rule_esc_determinate`
(1241); 1718/1719/1722.
Supplied: firm technology/entry-cost primitives, agent
heterogeneity primitives. Derived: active set, prices,
ESC balances. New mathematics: active-set fixed point coupled
to price/ownership successor.
Kill criterion: firm population supplied as field ⇒ not closed.
Difficulty: **high-medium**. Scope option: finite fixed
population stated plainly in capstone, entry/exit as extension.

## Residual 10 — Multi-sector/post-wage/stability in closure coordinates — **A** (C sub-boundary)

Evidence: 1723/1724 bridge restatements PARTIAL; 1725
`s_t → s*` iff capital-output ratio convergence, ownership
geometric under equalising rule, `pro_rata_no_convergence_NEGATIVE`
at `lam = 1`; 1726 scalar tâtonnement PARTIAL.

Missing theorem, plain: multi-sector and post-wage legs
restated as restrictions/projections of the canonical tuple
at derived `s/κ/m` and binding price; convergence of
`(s_t, x_t, p_t)` to stationary tuple under named stability
primitives (equalising issuance `lam < 1`, ratio convergence
discharged from owner-path dynamics); pro-rata non-convergence
as boundary.

```lean
theorem multisector_postwage_stability (h : JointEquilibrium par z)
    (hlam : par.lam < 1) (hstab : par.Stable) :
    Tendsto (fun t => ((z t).s, (z t).x, (z t).p)) atTop (𝓝 stationaryTuple par)
```

Reuse: `MultiSectorProductionNetwork`; 1660/1662 joint
multi-sector/post-wage; 1723–1726; `ShareConvergence`;
`IntegratedStability`; Stage 435 `pro_rata_fixed`;
`LabourConverge.sstar`.
Supplied: stability primitives. Derived: sector allocation,
convergence. New work: discharging ratio-convergence
hypothesis of 1725 from path dynamics (medium), restatement
is composition.
Kill criterion: convergence assumed as hypothesis named
"stability" without primitive content ⇒ conditional label.
Difficulty: **medium**.

## Residual 11 — Scope/generality 1726–1748 (+1759–1769) — **D, partly discharged**

At 1749/1758 drafting, verdicts for 1726–1748 were not in
evidence; that evidentiary residual is now largely discharged:
1726–1769 are drafted and compile-clean (103/103 local,
13/13 lanes), and integration is in progress under the single
owner. What remains is not verdict absence but content:
1729–1748 and 1759–1768 are PARTIAL bridges; scope legs
(continuum, banking, open economy, demographics, climate,
AI agents, calibration/measurement, complexity, generality
dimensions) are joined, not identified with the joint tuple,
and 1769 lists 10 scope residuals.

Closure route: **re-audit, do not re-draft.** After canonical
tuple exists, each scope leg either (i) restates as projection/
extension of canonical tuple (composition, cheap), (ii) is
bounded by its existing NEGATIVE, or (iii) is named scope
exclusion in capstone headline. Sweep-2 ranking stands: none
blocks the finite-agent, closed-economy, deterministic-core
capstone as scoped; each blocks only a broader claim.
Missing theorem: one re-audit theorem enumerating scope legs
with disposition (i)/(ii)/(iii) each backed by named theorem.
Kill criterion: scope leg silently dropped from capstone
scope wording ⇒ overclaim.
Difficulty: **low-medium**, mostly audit discipline.

## Residual 12 — Process gates — **D, partly discharged**

Docs/About sync, CI cache sequence, external review, empirical
protocol (stopped), full build/axiom/manifest/release gates.
Integration now in progress discharges docs/manifest/full-CI/
axiom/release items if gates pass; CI cache-sequence fix is
workflow work (1754 specification); external review and
empirical execution are external/stopped and cannot be closed
by Lean stages. Closure route: release checklist + workflow
fix + review package (1755) + empirical gate stays stopped
(1756) until resumed. No stage numbers for these.
Kill criterion: capstone wording implying external/empirical
validation ⇒ overclaim.
Difficulty: **low** formal, external items unbounded time.

## Bottom line

- Fully closed **conditional** capstone: feasible.
  Counts: A 3, B 5, C 2, D 2.
- Fully closed **unconditional** capstone: impossible,
  proved by residuals 2 and 6 NEGATIVEs. Any plan promising
  it is promising false theorems.
- Prerequisite: canonical expanded joint tuple redesign
  (one module), replacing further bridge stages.
- Hard core: residual 1 existence, then 4 stochastic,
  9 entry/exit, 8 invariance, 5 envelope formalisation.
- Cheap wins: 2, 6 wording/boundary (already proved),
  3, 7, 10 composition, 11/12 re-audit/process.
