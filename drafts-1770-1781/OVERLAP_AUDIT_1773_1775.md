# Overlap audit — Stages 1773, 1774, 1775

Date: 2026-12-17. Audit only: no drafting, integration, push, or
status write. Sources read: `RESIDUAL_FEASIBILITY_AUDIT.md` and
`ROADMAP_1770_PLUS.md` in this directory; drafts 1677–1696, 1709,
1717, 1727, 1728 and `OVERLAP_AUDIT_1677_1696.md` in
`~/workspace/drafts-1667-closure/`; exact base modules named below
in the integrated formal library. Integrated module names drop the
stage number (`1677_PatienceScaleInvariance.lean` integrates as
`PatienceScaleInvariance.lean`, namespace unchanged); signatures
below use integrated names.

Scope: 1773 `BindingPriceOwnershipPrice` (residual 3, plus residual
2 wording), 1774 `EnvelopeInteriorityTVC` (residual 5, formalisation
attempted in §3), 1775 `UniquenessMultiplicityDichotomy`
(residual 6). All three are stated on the Stage 1770 canonical
tuple (`JointState`, `Primitives`, `JointEquilibrium`), which does
not exist yet; every feasible statement below is therefore
conditional on 1770's field discipline, and 1773/1775 additionally
on 1771–1772 existence/identification for their exhibits. Names
`JointState`/`JointEquilibrium`/`Primitives` are the roadmap's
placeholders, not existing declarations.

## 0. Corrections and sharpenings to the feasibility audit

Four points where the audit sketch overstates or misnames what the
base gives. Each changes the feasible statement.

1. **Naming.** Stage 1028's theorems are `EndToEnd.uniqueEquilibrium
   (V : e.Valid) : UniqueEquilibrium e` and
   `EndToEnd.stationaryUnique (V : e.Valid) (hl : e.lam < 1) :
   StationaryUnique e` — lowercase theorem names, capitalised
   predicate names. `UniqueEquilibrium e` is already full path
   uniqueness (see §4), stronger than the audit's "uniqueness of the
   economic coordinates under contraction primitives" sketch.
2. **1709's institutional NEGATIVE is not an equilibrium exhibit.**
   `UniquenessMultiplicity.institutional_multiplicity_NEGATIVE :
   ∃ x y : Fin 2 → ℝ, x ≠ y ∧ (∑ i, x i) = 1 ∧ (∑ i, y i) = 1` —
   two simplex points, proved from `![1,0]`, `![0,1]`. Despite the
   import, it does not compose
   `MarkovPerfectGovernanceExistence.negative_equilibrium_not_unique`.
   It must not be cited as institutional multiplicity evidence in
   1775; the real exhibit is the base theorem itself (§4).
3. **1773's claim-clearing equation conflates two regimes.** The
   audit sketch `ph * newClaims = derivedSaving` is the
   cash-constrained regime only. The base clearing price is
   `ComputeEquityIssueClearing.issuePrice e =
   CashLimitedIssue.cashPrice e.V0 e.gi e.lam e.cash`, i.e.
   `min (pstar, cash / (lam * gi))` with
   `NoArbitrageIssue.pstar V0 γ lam = V0 / (1 + (1 - lam) * γ)`.
   When cash is sufficient, price is `pstar` and proceeds are
   strictly below cash in general; when cash binds, proceeds equal
   cash and price is below `pstar` (a discount/transfer). A single
   equation `ph * newClaims = derivedSaving` cannot hold in both
   regimes unless issue size `gi` is itself chosen to absorb the
   saving — a different, additional equilibrium condition that must
   be stated, not assumed. Feasible form in §2.
4. **1774's TVC `↔` is too strong.** Tuple TVC (Stage 1272) and
   Ramsey TVC (Stage 1119) are different statements about different
   objects (constant `par.ph`, simplex-bounded holdings, discount
   `(par.βi i)^t`; versus `β^T * d T * k (T+1) → 0` with
   `d T = deriv u (cons …)`). No unconditional equivalence exists to
   prove; what is feasible is a one-way derivation of Ramsey TVC
   under named boundedness conditions, plus the identification of
   the two under an explicit coordinate identification. See §3.4.
   Relatedly, "envelope theorem" is not the cheapest formalisation
   route: finite-horizon Euler necessity is already proved
   (`RamseyEuler.euler`, Stage 997), and the infinite-horizon
   variational perturbation avoids differentiating a value
   function entirely. §3 attempts that route in detail.

Classification summary: 1773 COMPOSE/BRIDGE (price leg composed,
identification and `ph` regime new); 1774 NEW mathematics with
strong base scaffolding (variational Euler), BRIDGE for TVC and
interiority; 1775 COMPOSE for conditional uniqueness, NEW
construction for a true two-equilibrium exhibit at the canonical
tuple, NEGATIVE boundaries already proved in sub-regimes.

---

## 1. Stage 1773 — binding price, ownership price, κ wording

### 1.1 What already exists, exact signatures

κ leg (residual 2, complete; wording only remains):

- `ConstrainedShares.saveStep (κ s : I → ℝ) : I → ℝ :=
  fun i => κ i * s i / ∑ j, κ j * s j` (Stage 909).
- `PatienceScaleInvariance.saveStep_scale_invariant (w x : I → ℝ)
  {c : ℝ} (hc : c ≠ 0) : saveStep (fun i => c * w i) x =
  saveStep w x`; `level_not_identified_NEGATIVE`: weights `(1,2)`
  and `(2,4)` on `Fin 2` at shares `(1/2,1/2)` give equal
  `saveStep`, weights unequal.
- `NormalisationIdentification.normalised_sum_one`,
  `saveStep_normalised`, `normalised_unique_in_fibre`,
  `normalisation_loses_level_NEGATIVE` (1678): the sum-one
  representative is the unique normalised member of the fibre.
- `KappaIdentificationConditions.kappa_eq_of_saveStep_eq
  {κ β x : I → ℝ} (hx : ∀ i, 0 < x i) (hβ : (∑ j, β j * x j) ≠ 0)
  (h : saveStep κ x = saveStep β x) :
  ∀ i, κ i = ((∑ j, κ j * x j) / (∑ j, β j * x j)) * β i`, and
  `kappa_identified` adding `(hlevel : ∑ i, κ i = ∑ i, β i)
  (hsumβ : (∑ i, β i) ≠ 0) : κ = β`;
  `level_condition_load_bearing_NEGATIVE` (1679).
- Base fibre at a tuple date:
  `HouseholdOptimalityBinding.kappa_not_identified_on_path
  [DecidableEq J] (par) (V) (menu) (b) (T) (eq :
  EndogenousFiniteHorizonExistence.EndogenousEquilibrium (P := P)
  par menu b T) (t) (ht : t < T) : (∃ w, (∀ i, 0 < w i) ∧
  w ≠ par.βi ∧ saveStep w (eq.state t).x = saveStep par.βi
  (eq.state t).x) ∧ ∀ c ≠ 0, saveStep (fun i => c * par.βi i)
  (eq.state t).x = saveStep par.βi (eq.state t).x` (Stage 1318).
- `HouseholdOptimalityBinding.kappa_pinned (par) (V) (menu) (b) (T)
  (eq) (hbK : 0 < b.Kmin) (t) (ht : t < T) (hσ : par.σ = 1)
  (hκ : par.κ = OwnershipShareMap.weightsOf par) (hlam : …) :
  OwnershipShareMap.weightsOf par = par.βi ∧ (∀ i,
  HouseholdBestResponseCorrespondence.savingBR par.σ (par.βi i)
  (goodsReturn par (eq.state t) (eq.sel t).L) = {par.βi i}) ∧ …`
  — note the level here comes from the primitive patience `par.βi`
  and the supplied identification `hκ`, at log curvature only.
  This is the honest template for 1773's κ wording: ratios derived
  from successor shares; level is the patience primitive (or an
  explicit normalisation), never derived from shares.

Price leg (residual 3, clearing level complete):

- `EndogenousFactorPriceClearing.FactorPriceClearing (A α γ K L :
  ℝ) (q a : κ → ℝ) (cap : J → ℝ) (w r p C cons invG Mh : ℝ)
  (x : J → ℝ) : Prop` with fields `goods`, `labour : w =
  ComputeAugmentedProduction.wageC A α γ K L C`, `capital : r =
  rentC …`, `price_pos : 0 < p`, `firm_optimal : C =
  FirmOptimalComputeDemand.Cstar A α γ K L p`, `household :
  p * C = Mh`, `supply_br` (Stage 1320).
- `EndogenousFactorPriceClearing.endogenous_clearing_exists
  (A α γ K L) (q a) (cap) (hA) (hK) (hL) (hγ) (hγ1) (huc : 0 <
  JointComputeFactorChoice.unitCost q a) (hcap : ∀ j, 0 ≤ cap j)
  (hcapPos : 0 < ∑ j, cap j) : ∃ w r p C cons invG Mh, ∃ x,
  FactorPriceClearing … ∧ 0 < C ∧ …`.
- `clearing_regimes … (h : FactorPriceClearing …) :
  (p = unitCost q a ∧ (p - unitCost q a) * C = 0 ∧ C ≤ ∑ j, cap j)
  ∨ (unitCost q a < p ∧ (∀ j, x j = cap j) ∧ C = ∑ j, cap j ∧ …)`;
  `clearing_price_floor : unitCost q a ≤ p`;
  `clearing_identities … (hα) (hαγ : α + γ < 1) … :
  w * L + r * K + p * C = ComputeAugmentedProduction.Y A α γ K L C
  ∧ Mh = γ * Y … ∧ cons + invG = w * L + r * K`;
  `clearing_price_unique` (two clearing tuples at same primitives
  agree on price, under `hγ1`, `huc`);
  `scarcity_price_exists … (hbind : (∑ j, cap j) <
  FirmOptimalComputeDemand.Cstar A α γ K L (unitCost q a)) :
  ∃! p, unitCost q a < p ∧ Cstar A α γ K L p = ∑ j, cap j`;
  `no_clearing_below_cost_or_capacity`.
- Draft compositions: `Scarcity1320Compose.scarcity_clearing_exists`
  (1687, existence from primitives, no tuple supplied),
  `SlackBindingDisjunction.slack_xor_binding`,
  `rent_sign_dichotomy` (1688, partition + rent sign),
  `FactorPricesDerived.factor_prices_derived` (1689, bridges
  Stage 1005 `FactorPrices.wage/rent/euler/prices_pos` to the
  clearing tuple — explicitly not an identification of the two
  economies), `WalrasClearingDerivedIncomes.
  walras_clearing_derived_incomes` (1692),
  `ComputePriceGeneral.compute_price_general`,
  `scarcity_price_unique`, `pin_not_general_NEGATIVE`
  (`unitCost (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1) < 2`, 1693),
  `PriceViabilityJoin.price_viability_join_PARTIAL` (1695: kernel
  good/maximal joined to general price, identification named as
  the residual), `PriceGate.m48_gate_PARTIAL` (1696).
- Scalar discovery is a different market:
  `EndogenousPriceDiscovery.clearing_existence_uniqueness (m :
  PriceMarket) (hb : 0 < m.demandSlope) (hd : 0 < m.supplySlope) :
  excess m (clearingPrice m) = 0 ∧ … ∧ (∀ p, excess m p = 0 →
  p = clearingPrice m) ∧ …` (Stage 1388), composed in
  `PriceDiscoveryFixedPoint.clearing_is_unique_fixed_point`
  (1690). It does not price compute or claims in the tuple and
  must not be cited as doing so.

Ownership-price leg (level supplied; yield/valuation derived):

- `DynamicComputeEquilibriumState.ComputeEquilibriumParams`
  carries `ph : ℝ` as a parameter field, `ParamsValid.hph :
  0 < par.ph`. This field is exactly what 1770 must remove or
  demote: while `ph` is a parameter, no theorem can derive its
  level.
- `TransversalityNoBubble.claimPrice par menu b eq : ℕ → ℝ :=
  fun _ => par.ph` (constant by definition);
  `dividendOf par menu b eq := fun t => (eq.sel t).D`;
  `tvc_derived (par) (V) (menu) (b) (eq :
  FiniteToInfinite.InfiniteEndogenousEquilibrium (P := P)
  par menu b) : (∀ i, HouseholdTVC par menu b eq i) ∧ ∀ i,
  FiatNoBubble.TVC (sdfOf par i) (claimPrice par menu b eq)` with
  `sdfOf par i := fun t => (par.βi i)^t`;
  `claim_price_fundamental (par) (V) (menu) (b) (eq) (i)
  (hprice : FiatNoBubble.Prices (sdfOf par i) (claimPrice …)
  (dividendOf …)) (hdiv : ∀ t, 0 ≤ dividendOf … t) (t) :
  HasSum (fun k => sdfOf par i (t+k+1) * dividendOf … (t+k+1))
  (sdfOf par i t * claimPrice … t)` — the pricing recursion
  `hprice` is a supplied hypothesis, not derived (Stage 1272,
  PARTIAL header says so).
- `OwnershipPriceDividendYield.ownership_price_yield (par) (V)
  (menu) (b) (eq) (t) : claimPrice … t = par.ph ∧
  dividendYield … t * claimPrice … t = dividendOf … t ∧
  (∀ i, HouseholdTVC … i)` (1694);
  `price_not_pinned_by_dividends_NEGATIVE` from
  `TransversalityNoBubble.bubble_without_tvc`.
- Claim-market clearing exists in a different object:
  `ComputeEquityIssueClearing.EquityIssue` with fields
  `V0 gi lam cash : ℝ` (all supplied; `V0` derived only in the
  later Stage 1210 lineage), `issuePrice e =
  CashLimitedIssue.cashPrice e.V0 e.gi e.lam e.cash`,
  `proceeds e = issuePrice e * (e.lam * e.gi)`, and
  `issue_clears_at_pstar (e : EquityIssue) (hgi : 0 < e.gi)
  (hlam : 0 < e.lam) (hlam1 : e.lam ≤ 1)
  (hcash : e.lam * e.gi * NoArbitrageIssue.pstar e.V0 e.gi e.lam
  ≤ e.cash) : issuePrice e = pstar e.V0 e.gi e.lam ∧
  NoArbitrageIssue.unitValue e.V0 e.gi e.lam (issuePrice e) =
  issuePrice e ∧ StrategicIssuance.buyerGain … = 0 ∧
  (e.lam = 1 → issuePrice e = e.V0 ∧ pstar e.V0 e.gi 1 = e.V0)`
  (Stage 1208).
- Derived-saving feed: `IssuanceFedByDerivedSaving.
  issuance_fed_by_derived_saving_PARTIAL` (1673) — settled
  issuance = investment = derived share of output at full sale
  `e.lam = 1`, under supplied identifications `hsid`, `hκid :
  e.κ = par.βi`, `par.σ = 1`; grant regime `lam < 1` shortfall
  NEGATIVE. The identifications are hypotheses there; at the
  canonical tuple they must become field definitions or theorems,
  not hypotheses.

### 1.2 Missing mathematics

1. **Primitive identification map.** Nothing yet says the clearing
   primitives `(A, α, γ, K, L, q, a, cap)` at a date are the
   canonical tuple's `(par.A, par.α, par.γ, (z t).K, hours (z t),
   par.q, par.a, capOf par (z t))`, nor that the clearing outputs
   `(w, r, p, C, cons, invG, Mh, x)` are `(z t).w`, `(z t).p`, …
   1695 names this gap; 1773 closes it only if 1770 defines
   `JointEquilibrium` to *include* `FactorPriceClearing` at the
   tuple's own coordinates (then 1773 is projection + regime
   reading), or 1771's existence proof constructs the tuple from
   clearing tuples (then 1773 is the construction's price leg).
   If neither, 1773 needs a genuine fixed-point argument coupling
   clearing price to successor state — that is 1771's work, not
   composition. This dependency must be decided at the 1770 gate.
2. **`ph` as clearing output.** Requires: (a) 1770 removes `ph`
   from parameters and puts it in `JointState`; (b) a dated issue
   object `e t : EquityIssue` whose fields are derived —
   `V0` from tuple enterprise value, `gi` from issuance rule,
   `lam` from constitution coordinate, `cash` from derived saving
   routed to issuance (1673 leg at the tuple); (c) the regime
   dichotomy of correction 3 stated honestly; (d) derivation of
   the pricing recursion `FiatNoBubble.Prices sdf phPath
   dividendPath` from claim clearing + household Euler, so that
   `claim_price_fundamental` applies without supplied `hprice`.
   (d) is genuinely missing: no base theorem derives the recursion
   at a derived price; 1272 assumes it as a named regime condition.
   Note also `sdfOf` is the stationary-consumption discount
   factor; at a non-stationary canonical path the SDF needs the
   curvature rescaling 1272's header flags as unproved. Either
   1773 scopes the fundamental leg to the stationary SDF regime
   (named), or it owes the rescaled SDF — the latter is new work
   belonging with 1774's Euler leg.
3. **κ wording in-tuple.** Restate 1677–1679 at `JointState`:
   successor shares determine `(z t).κs` up to the explicit scalar
   of `kappa_eq_of_saveStep_eq`; level fixed by primitive patience
   or by `∑ κs = 1` normalisation declared in `Primitives`. No new
   mathematics; field discipline only.

### 1.3 Feasible statement

```lean
theorem binding_price_ownership_price_kappa
    (par : Primitives I κ J) (z : ℕ → JointState I κ J)
    (hz : JointEquilibrium par z) :
    -- price leg: clearing at tuple coordinates, regime partition
    (∀ t, FactorPriceClearing par.A par.α par.γ (z t).K (hours par (z t))
        par.q par.a (capOf par (z t)) (z t).w (z t).r (z t).p (z t).C
        (z t).cons (z t).invG (z t).Mh (z t).xsup) ∧
    (∀ t, (z t).p = unitCost par.q par.a ∧ (z t).C ≤ ∑ j, capOf par (z t) j
        ∨ unitCost par.q par.a < (z t).p ∧ (z t).C = ∑ j, capOf par (z t) j) ∧
    -- ownership price: clearing output, two regimes, yield corollary
    (∀ t, (z t).ph = ComputeEquityIssueClearing.issuePrice (issueOf par z t)) ∧
    (∀ t, derivedSaving par (z t) ≤ (z t).lam * (issueOf par z t).gi
            * NoArbitrageIssue.pstar (issueOf par z t).V0 (issueOf par z t).gi (z t).lam
        → (z t).ph * ((z t).lam * (issueOf par z t).gi) = derivedSaving par (z t)) ∧
    (∀ t, dividendYieldOf par z t * (z t).ph = dividends par (z t)) ∧
    -- kappa: ratios derived, level by named normalisation
    (∀ t, ∃ c > 0, ∀ i, (z t).κs i = c * par.β i) ∧
    (∀ t, ∑ i, (z t).κs i = 1)   -- or the declared normalisation
```

with `issueOf`, `derivedSaving`, `capOf`, `hours` defined in 1770
from tuple fields, not supplied. The fundamental-valuation leg
(`ph` = discounted dividends) is added only if the pricing
recursion is derived (missing item 2d); otherwise it stays a named
regime hypothesis and the stage is PARTIAL by that leg.

### 1.4 NEGATIVE boundaries (already proved; restate at tuple)

- κ level from shares: `level_not_identified_NEGATIVE` (1677),
  `kappa_not_identified_on_path` (1318). Permanent.
- Price below unit cost / non-positive capacity:
  `no_clearing_below_cost_or_capacity` (1320), composed 1687.
- Unit-cost pin is not general: `pin_not_general_NEGATIVE` (1693),
  binding witness price `2 > 1`.
- Dividends alone do not pin `ph`:
  `price_not_pinned_by_dividends_NEGATIVE` (1694) /
  `bubble_without_tvc` (1272). TVC/boundedness is load-bearing.
- Grant regime: derived saving finances investment in full only at
  `lam = 1` (1673 shortfall NEGATIVE); in the cash-binding regime
  the issue price is a discount to `pstar`, a transfer, not
  no-arbitrage clearing. Both must appear in 1773's statement, not
  only its header.

### 1.5 Kill criteria

- `ph` survives as a parameter field (in `Primitives` or inherited
  `ComputeEquilibriumParams.ph`) ⇒ not closed, stop; fix 1770.
- Clearing primitives at date `t` supplied separately from tuple
  fields (the 1695 join restated) ⇒ PARTIAL, not 1773 closure.
- Single equation `ph * newClaims = derivedSaving` stated without
  the regime dichotomy or without issue-size endogeneity ⇒ false
  in the sufficient-cash regime, reject.
- Pricing recursion `hprice` or stationary SDF used without being
  named in the statement ⇒ overclaim.
- Any wording implying κ level derived from successor shares ⇒
  false (1677), reject.

Difficulty: medium, entirely determined by 1770/1771 design.
Composition if `JointEquilibrium` includes `FactorPriceClearing`
at tuple coordinates; hard if it does not.

---

## 2. Stage 1774 — envelope / Euler / interiority / TVC (formalisation attempt)

### 2.1 What already exists, exact signatures

Supergradients (interior complete, corner exact):

- `SupergradientConcaveInterior.concave_interior_supergradient_exists
  {u : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hu : ConcaveOn ℝ (Set.Ici 0) u)
  (hd : DifferentiableAt ℝ u c) : ∃ d, ∀ x, 0 ≤ x →
  u x ≤ u c + d * (x - c)` (1680, via Mathlib
  `ConvexOn.le_slope_of_hasDerivAt` / `slope_le_of_hasDerivAt` on
  `-u`); `crra_regression` at `p ∈ (0,1)`;
  `concavity_load_bearing_NEGATIVE`.
- `BoundarySupergradientNegative.no_supergradient_at_corner_NEGATIVE :
  ¬ ∃ d, 0 ≤ d ∧ ∀ x, 0 ≤ x → Real.sqrt x ≤ Real.sqrt 0 + d * (x - 0)`;
  `log_supergradient_interior (hc : 0 < c) : ∀ x, 0 < x →
  Real.log x ≤ Real.log c + 1 / c * (x - c)`;
  `log_candidate_fails_at_zero_NEGATIVE : ¬ ∀ x, 0 ≤ x →
  Real.log x ≤ Real.log 1 + 1 * (x - 1)` (the `Real.log 0 = 0`
  convention breaks the `x ≥ 0` support Stage 1119 quantifies
  over); `kink_supergradients_interval` (existence without
  uniqueness at a kink) (1681).
- `CrraGeneralSigma.crra_supergradient_general {σ c} (hσ : 0 < σ)
  (hσ1 : σ ≠ 1) (hc : 0 < c) : 0 < c ^ (-σ) ∧ ∀ x, 0 < x →
  crraUtility σ x ≤ crraUtility σ c + c ^ (-σ) * (x - c)`;
  `crra_supergradient_nonneg_domain` only for `σ < 1`;
  `sigma_gt_one_fails_at_zero_NEGATIVE` (1682).
  `LogLimit.crra_tendsto_log`, `supergradient_tendsto` (1683).
  Base: `LucasTransversality.crra_supergradient`,
  `power_sg_nonneg (p c d) (hp0 : 0 < p) (hp1 : p < 1) (hc : 0 ≤ c)
  (hd : 0 < d) : 1/p * c^p ≤ 1/p * d^p + d^(p-1) * (c - d)`,
  `log_sg` (Stage 297).

Decentralisation with supplied Euler/TVC (the gap 1774 fills):

- `ConcaveDecentral.planner_is_equilibrium {α A δ β} (hβ : 0 ≤ β)
  (u) {k d : ℕ → ℝ} (hk : ∀ t, 0 < k t)
  (hsg : ∀ t x, 0 ≤ x → u x ≤ u (RamseySufficient.cons α A δ k t)
  + d t * (x - cons α A δ k t)) (hd : ∀ t, 0 ≤ d t)
  (heu : ∀ t, d t = β * Rp α A δ k (t+1) * d (t+1))
  (htvc : Tendsto (fun T => β^T * d T * k (T+1)) atTop (𝓝 0))
  {a'} … (hU) (hU') : …` and `equilibrium_is_planner` with the
  same `hsg/heu/htvc` (Stage 1119, PARTIAL: "Existence of Euler
  supergradients for the Class B optimum is explicitly open";
  interiority of the Class B optimum open).
- `Decentralisation1119Discharged.decentralisation_derived
  (hα) (hα1) (hA) (hβ : 0 ≤ β) (hu : ConcaveOn ℝ (Set.Ici 0) u)
  {k} (hk : ∀ t, 0 < k t) (hc : ∀ t, 0 < cons α A δ k t)
  (hdiff : ∀ t, DifferentiableAt ℝ u (cons α A δ k t))
  (hdnn : ∀ t, 0 ≤ deriv u (cons α A δ k t))
  (heu : ∀ t, deriv u (cons α A δ k t) =
    β * Rp α A δ k (t+1) * deriv u (cons α A δ k (t+1)))
  (htvc : Tendsto (fun T => β^T * deriv u (cons α A δ k T)
    * k (T+1)) atTop (𝓝 0)) … : U' ≤ U ∧ U'' ≤ U ∧ supergradient
  support` (1685). Supplied there: interiority `hc`,
  differentiability `hdiff`, Euler `heu`, TVC `htvc`, utility-sum
  convergence. Derived: `d t = deriv u (cons …)` and support.
  Note `hu : ConcaveOn ℝ (Set.Ici 0) u` excludes log utility under
  the `Real.log 0 = 0` convention and CRRA `σ ≥ 1` on the closed
  domain (1681/1682 NEGATIVEs): 1685's route cannot serve the
  log/σ ≥ 1 cases at Stage 1119's `x ≥ 0` quantification. Either
  1774 restricts to the concave-on-`[0,∞)` class (named), or it
  proves a domain-restricted variant of 1119 quantifying support
  over `x > 0` with consumption floored — a real, if mechanical,
  restatement of `ConcaveDecentral`'s telescoping argument.
- `EulerSupergradientExistence.crra_planner_is_equilibrium_derived`
  / `crra_equilibrium_is_planner_derived` (Stage 1634, integrated):
  CRRA `p ∈ (0,1)` supergradient `d t = (cons …)^(p-1)` derived,
  Euler/TVC/interiority still supplied. 1685 widens the utility
  class; neither derives `heu`.
- `TransversalityDerived.transversality_derived_on_tuple`,
  `claim_price_fundamental_composed`, `bubble_without_tvc_NEGATIVE`
  (1684): tuple TVC derived, explicitly separated from Ramsey TVC.
- `IdentificationSupergradientGate.m47_gate_PARTIAL`,
  `gate_residuals_NEGATIVE` (1686).

Euler necessity and infinite optimum (the scaffolding the audit
did not cite):

- `RamseyEuler.euler (α A δ β K0 : ℝ) (T : ℕ) (u u' : ℝ → ℝ)
  (hα : 0 ≤ α) (hβ : 0 < β) (k : Fin (T+1) → ℝ)
  (hk : k ∈ feasible α A δ K0 T)
  (hopt : ∀ k' ∈ feasible α A δ K0 T, value α A δ β u T k' ≤
  value α A δ β u T k) (s s' : Fin T) (hss : s.succ = s'.castSucc)
  (hpos : 0 < k s.succ) (hlt : k s.succ < fK α A δ (k s.castSucc))
  (hslack : k s'.succ < fK α A δ (k s.succ))
  (hu1 : HasDerivAt u (u' (fK α A δ (k s.castSucc) - k s.succ)) …)
  (hu2 : …) : u' (fK α A δ (k s.castSucc) - k s.succ) =
  β * u' (fK α A δ (k s'.castSucc) - k s'.succ)
    * rgross α A δ (k s.castSucc)` (Stage 997), with
  `RamseyEuler.pair α A δ β u T k s s' x :=
  β^(s:ℕ) * u (fK α A δ (k s.castSucc) - x) +
  β^(s':ℕ) * u (fK α A δ x - k s'.succ)`,
  `value_update`, `update_feasible`, `fK_hasDerivAt (hK : 0 < K) :
  HasDerivAt (fK α A δ) (rgross α A δ K) K`.
  Finite-horizon Euler necessity at interior dates is therefore
  **already proved**; 1774 does not need an envelope theorem for
  the finite problem at all.
- `HorizonOptimal.Model` (Stage 1020): fields `α A δ β K0`,
  `u : ℝ →ᵇ ℝ` (**bounded** continuous utility), ranges
  `0 ≤ α < 1`, `0 < δ ≤ 1`, `0 ≤ β < 1`. Bounded `u` excludes
  log and CRRA `σ ≥ 1` (and CRRA `p ∈ (0,1)` only after
  truncation): the Class B optimum of Stage 1119 is not an object
  of this model without a utility-class bridge.
- `InfiniteOptimal.exists_optimal_bellman (hβ : 0 < P.β) :
  ∃ p ∈ feasibleInf P.α P.A P.δ P.K0, (∀ q ∈ feasibleInf …,
  valueInf … q ≤ valueInf … p) ∧ valueInf … p = P.V (P.proj P.K0)
  ∧ ∀ t, P.V (P.proj (p t)) = P.u (fK … (p t) - p (t+1)) +
  P.β * P.V (P.proj (p (t+1))) ∧ p (t+1) ∈ P.policy (P.proj (p t))`;
  `bellman_every_date`, `opt_value`, `tail_value`,
  `summable_term`, `valueInf_shift` (Stage 1021). Value function
  `V` is midpoint-concave under strict concavity
  (`V_midConc`), policy unique/continuous there
  (`policy_unique`, `optimal_unique`) — but `V` differentiability
  (the literal envelope statement `V'(K) = u'(c)`) is nowhere
  proved, and midpoint concavity alone gives supergradients only
  after a concavity upgrade on an interval plus Mathlib's
  concave-derivative machinery.
- Sufficiency side: `RamseySufficient.optimal` (Stage 980, log
  utility, Euler + TVC `β^T * kp (T+1) / cons … T → 0` supplied ⇒
  optimal), `RamseyDecentral.equilibrium_euler`,
  `euler_iff_ownership`, `euler_iff_ramsey_return`.
- Interiority scaffolding: `BoundaryInterior.optimum_interior
  (π p x : S → ℝ) (u) (t : S) (hπ) (hp) (ht : 0 < x t) (hx)
  (hlip : ∀ a > 0, ∃ M, ∀ c d, a ≤ d → d ≤ c →
  u c - u d ≤ M * (c - d))
  (hinada : ∀ K, ∃ δ0 > 0, ∀ δ, 0 < δ → δ ≤ δ0 →
  K * δ ≤ u δ - u 0)
  (hopt : ∀ x', (∀ r, 0 ≤ x' r) → ∑ r, p r * x' r ≤ ∑ r, p r * x r
    → ∑ r, π r * u (x' r) ≤ ∑ r, π r * u (x r)) :
  ∀ s, 0 < x s` (Stage 288) — finite-state, static budget. The
  Inada/Lipschitz hypothesis shapes are reusable; the theorem is
  not directly a dynamic interiority result.
  `BoundaryPower.cara_not_inada` and its corner optimum: without
  Inada, corners occur (NEGATIVE template).

### 2.2 Formalisation attempt: variational Euler, not value-function envelope

Recommendation: do **not** formalise `deriv V` envelope. Prove
Euler growth as necessity at an interior infinite optimum by
single-coordinate perturbation, generalising `RamseyEuler.euler`.
This discharges `heu` in 1685 exactly, needs no differentiability
of `V`, and reuses the proved finite argument's structure. Steps,
with the exact new lemmas owed:

1. **Optimality predicate matching 1685.** State optimality in the
   `Tendsto`-of-partial-sums form 1119/1685 already use
   (`hU : Tendsto (fun n => ∑ t ∈ range n, β^t * u (cons α A δ k t))
   atTop (𝓝 U)`), with `k` feasible (`0 ≤ k (t+1) ≤ fK α A δ (k t)`,
   `k 0 = K0`) and optimal: every feasible `q` with convergent
   utility sum has limit `≤ U`. Do not route through
   `HorizonOptimal.Model`/`valueInf` unless the utility class is
   restricted to bounded `u` — that restriction excludes the
   CRRA/log cases 1682–1685 are about. (If 1770's household leg is
   stated via `valueInf`, the bridge between the two optimality
   notions is itself a lemma owed, via `summable_term` /
   `tendsto_partial` shapes.)
2. **Finite-difference lemma (new, mechanical).** For the perturbed
   plan `q = Function.update k (t+1) x`, partial sums of `q` and
   `k` differ, for all `n > t+1`, by the constant
   `β^t * (u (fK α A δ (k t) - x) - u (cons α A δ k t)) +
    β^(t+1) * (u (fK α A δ x - k (t+2)) - u (cons α A δ k (t+1)))`.
   Hence `q`'s utility sum converges iff `k`'s does, with limit
   shifted by that constant. This is the infinite analogue of
   `RamseyEuler.value_update`; proof is `Finset.sum_range` surgery
   at two indices plus `Tendsto` congruence. No summability theory
   beyond eventual constancy of the difference.
3. **Pair maximisation.** Optimality + step 2 gives: the pair
   function `x ↦ β^t * u (fK α A δ (k t) - x) +
   β^(t+1) * u (fK α A δ x - k (t+2))` (i.e. `RamseyEuler.pair`
   shape at dates `t, t+1`) is maximised over feasible `x` at
   `x = k (t+1)`, whenever the perturbed plan is feasible:
   `0 ≤ x ≤ fK α A δ (k t)` and `k (t+2) ≤ fK α A δ x`
   (`RamseyEuler.update_feasible` shape).
4. **Fermat step.** Under interiority `0 < k (t+1)`,
   `k (t+1) < fK α A δ (k t)` (i.e. `0 < cons … t`),
   `k (t+2) < fK α A δ (k (t+1))` (i.e. `0 < cons … (t+1)`), and
   differentiability of `u` at both consumptions, the pair
   function has a local maximum at an interior point; derivative
   zero gives `deriv u (cons … t) = β * rgross α A δ (k (t+1)) *
   deriv u (cons … (t+1))`, using `RamseyEuler.fK_hasDerivAt`.
   Identification `rgross α A δ (k (t+1)) = Rp α A δ k (t+1)`
   must be checked against `ConcaveDecentral.Rp`'s definition —
   if they differ by convention, a bridge lemma is owed; do not
   assume definitional equality.
5. **Feed 1685.** With `heu` now derived, `decentralisation_derived`
   applies with remaining supplied legs: interiority `hc`,
   differentiability `hdiff`, `hdnn`, TVC `htvc`, convergence.
   Steps 2–4 are the whole new formalisation for the Euler leg:
   estimated one module, medium difficulty, low conceptual risk.
   The literal envelope identity `V'(K) = u'(c(K))` remains
   unproved and should not be claimed; Euler necessity is what
   the capstone needs.

Interiority (Class B): dynamic version is genuinely new.
Feasible route: adapt `BoundaryInterior`'s Inada/Lipschitz
hypotheses to the path problem — if `cons … t = 0` while some
later consumption is positive, shift `ε` of resources from date
`t+1` consumption (via lowering `k (t+1)`… careful: lowering
`k (t+1)` raises `cons t` and lowers `fK (k (t+1))`, hence lowers
`cons (t+1)` by approximately `rgross * ε`; the Inada gain at `t`
dominates the Lipschitz loss at `t+1` for small `ε`, provided
`cons (t+1)` is bounded away from zero or a further date funds
the shift). Edge cases owed: all future consumption zero (then
capital is being accumulated forever — excluded by TVC/optimality
arguments or stated as a case), `k (t+1) = 0` boundary (production
slope infinite for `α ∈ (0,1)`; `fK_hasDerivAt` needs `K > 0`),
and `u` defined/concave only on `(0,∞)` for log/σ ≥ 1 (utility
sum at `cons = 0` needs a convention the base's `Real.log 0 = 0`
gets wrong for this purpose — 1681). Honest scoping options, in
increasing strength: (i) interiority as named primitive regularity
(roadmap gate G1 cheap branch); (ii) interiority derived for
CRRA `p ∈ (0,1)` / concave-on-`[0,∞)` class under
`hinada`/`hlip` hypotheses stated as primitives; (iii) full
log/σ ≥ 1 with domain-restricted 1119 variant. Option (ii) is
the recommended 1774 target; (iii) only if 1770's household leg
is log/CRRA-general.

TVC: Ramsey TVC derivation feasible under boundedness: if
`k` is bounded (invariant domain) and `deriv u (cons … T)` is
bounded (e.g. consumption floored, `cons … T ≥ c₀ > 0`, `u'`
continuous), then `β^T * d T * k (T+1) → 0` for `β < 1` by
squeeze. Without a consumption floor it can fail (`d T` exploding
as `cons T → 0` faster than `β^{-T}` decays is not excluded by
Euler alone). Tuple-TVC identification: only under the explicit
identification `βi i = β`, claim holdings ↔ capital, `ph` ↔
`d T * k (T+1)`-type term — state as conditional corollary, never
as `↔` in general (correction 4).

### 2.3 Feasible statement

```lean
theorem envelope_euler_interiority_tvc
    (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hβ : 0 < β) (hβ1 : β < 1)
    (hu : ConcaveOn ℝ (Set.Ici 0) u) (hinada : …) (hlip : …)
    {k : ℕ → ℝ} (hkfeas : FeasiblePath α A δ K0 k)
    (hkopt : OptimalPath α A δ β u K0 k)   -- §2.2 step 1 form
    (hdiff : ∀ t, 0 < cons α A δ k t → DifferentiableAt ℝ u (cons α A δ k t)) :
    (∀ t, 0 < cons α A δ k t) ∧                      -- interiority, option (ii)
    (∀ t, deriv u (cons α A δ k t)
        = β * Rp α A δ k (t+1) * deriv u (cons α A δ k (t+1))) ∧
    (∀ t, 0 < k t) ∧
    (hfloor : ∃ c₀ > 0, ∀ t, c₀ ≤ cons α A δ k t) →
      Tendsto (fun T => β^T * deriv u (cons α A δ k T) * k (T+1))
        atTop (𝓝 0)
```

then composed into `decentralisation_derived` (1685) to discharge
`heu`, and into the canonical tuple once 1770/1772 identify the
tuple's capital/consumption path with `k`/`cons`. If interiority
option (i) is chosen at gate G1, `hc`/`hdiff`/`htvc` remain named
hypotheses and the stage label must say so; Euler derivation
(steps 2–4) should still be done — it is cheap relative to its
value and removes the largest supplied leg.

### 2.4 NEGATIVE boundaries

- Corner supergradient can fail: `no_supergradient_at_corner_NEGATIVE`
  (1681), `corner_blocks_discharge_NEGATIVE` (1685). Interiority
  is load-bearing, permanently.
- Log/σ ≥ 1 support on `x ≥ 0` fails:
  `log_candidate_fails_at_zero_NEGATIVE` (1681),
  `sigma_gt_one_fails_at_zero_NEGATIVE` (1682). Stage 1119's
  quantification cannot be discharged for these utilities without
  a domain change.
- Kink: supergradient exists but is not unique
  (`kink_supergradients_interval`, 1681) — Euler *equality* for a
  chosen `d` needs differentiability; without it only an Euler
  inclusion is available. Do not state equality at kinks.
- No Inada ⇒ corner optimum exists (`BoundaryPower` corner
  exhibit): interiority cannot be derived from concavity alone.
- Bubble without TVC (1272/1684): Euler recursion alone does not
  give transversality; TVC derivation needs boundedness/floor
  hypotheses as in §2.2.
- `β = 0` degeneracy: optimal plan unrestricted after date 1
  (`InfiniteOptimal` header); Euler/TVC statements need `0 < β`.

### 2.5 Kill criteria

- Euler growth or TVC remains a hypothesis of the headline while
  the stage is labelled closed ⇒ conditional only, relabel.
- Envelope claimed as `deriv V` identity without a differentiability
  proof for `V` ⇒ reject; variational Euler is the claim.
- Utility class silently restricted (bounded `u`, concave on
  `[0,∞)`, CRRA `p<1`) while headline reads general ⇒ reject;
  class named in statement.
- Interiority derived using `Real.log 0 = 0` convention or
  `0^(α-1)` values ⇒ reject (1681 boundary).
- TVC `↔` between tuple and Ramsey forms stated unconditionally
  ⇒ false as stated, reject (correction 4).

Difficulty: Euler leg medium (one new module, steps 2–4);
interiority option (ii) medium-high; TVC-under-floor low-medium.
Conceptual risk low throughout; formalisation risk concentrated
in step 2 bookkeeping and interiority edge cases.

---

## 3. Stage 1775 — uniqueness / multiplicity dichotomy

### 3.1 What already exists, exact signatures

Conditional uniqueness (stronger than the audit sketch):

- `EndToEnd.UniqueEquilibrium (e : ProductiveOwnershipEconomy I) :
  Prop := (∃ K L w r γ ℓ x, e.Equilibrium K L w r γ ℓ x ∧
  K 0 = e.K0 ∧ x 0 = e.x0) ∧ ∀ K L w r γ K' L' w' r' γ' ℓ x ℓ' x',
  e.Equilibrium … → K 0 = e.K0 → x 0 = e.x0 →
  e.Equilibrium …' → … → K = K' ∧ L = L' ∧ w = w' ∧ r = r' ∧
  γ = γ' ∧ ℓ = ℓ' ∧ x = x'`; `EndToEnd.uniqueEquilibrium
  (V : e.Valid) : UniqueEquilibrium e` — full path uniqueness at
  fixed economy `e`, no `lam` hypothesis (Stage 1028). Caveat:
  `e` itself carries supplied coordinates (`e.s`, `e.κ`, `e.lam`,
  …); uniqueness is conditional on those primitives, and the
  predicate covers only the coordinates `e.Equilibrium` mentions —
  no ballot, retained, contestability, ESC, or compute-price
  coordinates.
- `EndToEnd.StationaryUnique e` (existence + uniqueness of
  stationary tuple + `K/L = ks e.A e.α e.s e.δ` + share ordering
  by `κ`); `stationaryUnique (V) (hl : e.lam < 1)`.
  `productive_ownership (V) (hl : e.lam < 1)` ten-component form.
- `UniquenessMultiplicity.uniqueness_multiplicity_PARTIAL
  (e) (V : e.Valid) (hl : e.lam < 1) : UniqueEquilibrium e ∧
  StationaryUnique e` (1709); its NEGATIVE is weak (correction 2).
- `JointUnique.unique (α A β δ φ Lw k L) (hα) (hα1) (hA) (hβ)
  (hβ1) (hδ0 : 0 ≤ δ) (hφ : 0 < φ) (hk : 0 < k)
  (hR : β * rgross α A δ k = 1)
  (hL : L = Lw + lstar (wage α A k) ((rgross α A δ k - 1) * k * L) φ)
  : k = kstar_d α A β δ ∧ L = Lstar …` (Stage 977), composed as
  `UniquenessConditionsJoint.joint_uniqueness_conditions_PARTIAL`
  (1717): two candidate pairs `(k,L)`, `(k',L')` at same
  parameters, each satisfying Euler + labour fixed point, satisfy
  `k = k' ∧ L = L'`. Kill criterion correctly applied there: no
  identification with the joint tuple claimed.
- Price uniqueness at fixed primitives:
  `EndogenousFactorPriceClearing.clearing_price_unique` (1320,
  §1.1), `scarcity_price_exists` (`∃! p` binding),
  `EndogenousPriceDiscovery.clearing_existence_uniqueness`
  (scalar market only).
- Planner uniqueness in bounded-utility model:
  `InfiniteOptimal.policy_unique` / `optimal_unique` under
  `StrictConcaveOn ℝ (Set.Icc 0 P.M) P.u`, `MonotoneOn`, `0 < P.β`
  (Stage 1021) — utility-class caveat as in §2.1.

Multiplicity exhibits (true equilibria, but in sub-regimes):

- `CoordinationLockIn.two_equilibria (vA exitCost : ℝ) (vB : ℕ → ℝ)
  [Nonempty I] (hcost : 0 ≤ exitCost) (hlone : vB 1 - exitCost ≤ vA)
  (hfull : vA < vB (Fintype.card I) - exitCost) :
  Equilibrium vA exitCost vB (fun _ => false) ∧
  Equilibrium vA exitCost vB (fun _ => true) ∧
  (∀ i, payoff … (fun _ => false) i < payoff … (fun _ => true) i)
  ∧ vA < vB (Fintype.card I)` (Stage 1305), with
  `no_individual_escape` (dominated equilibrium persists).
- `MarkovPerfectGovernanceExistence.negative_equilibrium_not_unique :
  ∃ eq₀ eq₁ : MarkovGovernance.MixedStationaryVotingEquilibrium
  (fun _ _ => 1) (fun _ => 1/2) (fun c : Fin 2 => 1 - c)
  (fun _ _ => 0) (1/2), PureAdoption … eq₀ ∧ PureAdoption … eq₁ ∧
  (∀ c, eq₀.p c = 0) ∧ (∀ c, eq₁.p c = 1)` — two genuine voting
  equilibria at identical data, differing in adoption outcome.
  This, not 1709's simplex points, is the institutional
  multiplicity exhibit.
- `IntegratedStability.lambda_one_continuum (γ' c : ℝ)
  (hγ : 0 ≤ γ') (hc : 0 < c) (y : I → ℝ) (hy : Simplex y) :
  ConstrainedShares.stepK γ' 1 (fun _ => c) y = y` (Stage 1016):
  at full sale with equal fractions every split is stationary;
  composed as `UniquenessConditionsJoint.
  equal_fractions_full_sale_not_unique_NEGATIVE` (1717).
- Scalar zeros, **not** equilibria:
  `CRRAMultiplicity.multiplicity_exhibit : ∃ p₁ p₂, 0 < p₁ ∧
  0 < p₂ ∧ p₁ ≠ p₂ ∧ exhibitExcess p₁ = 0 ∧ exhibitExcess p₂ = 0
  ∧ statePrices p₁ ≠ statePrices p₂ ∧ …`,
  `walras_gap {p} (hp : 0 < p) (h : exhibitExcess p = 0) :
  goodsExcess p = p/2 ∧ 0 < goodsExcess p`,
  `sigma_threshold`, `selection_not_canonical : ¬ ∃! p, 0 < p ∧
  exhibitExcess p = 0` (Stage 1283), bounded correctly by
  `MultiplicityBoundary1283.multiplicity_boundary`,
  `zeros_not_equilibria_NEGATIVE` (1691).
- Ranking: `WelfareSelectionMultiplicityRanking.
  pareto_ranked_multiplicity` (1727): both coordination equilibria,
  all-leave strictly Pareto-dominates all-stay
  (`WelfareComparison.ParetoDominates c d := (∀ i, d i ≤ c i) ∧
  ∃ i, d i < c i`), utilitarian sum strictly higher;
  `no_criterion_free_ranking_NEGATIVE` from
  `WelfareComparison.no_general_ranking` (Pareto dominance in both
  directions across regimes, Stage 1299);
  `selection_not_canonical_NEGATIVE` (1283).
  `GateNegativeAtlasUpdate.negative_atlas_update`,
  `dominated_equilibrium_persists_NEGATIVE` (1728): ranking does
  not select; no escape dynamics.

### 3.2 Missing mathematics

1. **Projection identification.** Conditional uniqueness at the
   canonical tuple needs: the economic projection of
   `JointEquilibrium par z` *is* an `e.Equilibrium` (for the `e`
   built from `par` with derived `s/κ` — note `e.s`, `e.κ` are
   fields of `e`, so 1770 must either build `e` from derived
   coordinates or restate uniqueness directly on tuple fields),
   plus coordinate-wise uniqueness for legs `e.Equilibrium` does
   not cover: compute price (`clearing_price_unique` at tuple
   primitives, §1), `ph` (issue-price formula at derived issue
   data — uniqueness only as far as `V0/gi/cash` are unique),
   ballot outcome (false in general — multiplicity leg), retained/
   floor (1776's successor rules, uniqueness if rules are
   functions). The honest dichotomy is therefore coordinate-wise:
   economic coordinates unique under named conditions;
   institutional coordinates not unique in general. A single
   `economicCoords z = economicCoords z'` statement is feasible
   only with `economicCoords` defined as exactly the coordinates
   covered by the composed uniqueness theorems — define it in
   1770, audit its field list against §3.1.
2. **True two-equilibrium exhibit at the canonical tuple.** No
   base theorem gives two `JointEquilibrium` paths. Construction
   options: (a) two constitutions/ballot outcomes over one
   economic path — needs 1771 existence parametrised by
   institutional coordinate plus 1776 ballot leg, i.e. the exhibit
   is downstream of 1776, not parallel to it; (b) `lam = 1` equal-
   fractions continuum lifted to tuple paths — needs the tuple's
   ownership successor to be `stepK γ' 1 (fun _ => c)` at those
   primitives and all other legs to hold at two distinct splits,
   again an existence statement; (c) projection-level exhibit:
   if 1770 defines the ballot leg of `JointEquilibrium` as
   `MixedStationaryVotingEquilibrium` at derived weights, then
   `negative_equilibrium_not_unique` restated at the projection
   is a true multiplicity statement about that leg, labelled as
   projection multiplicity, not full-tuple multiplicity. Option
   (c) is feasible in the 1773–1778 wave; (a)/(b) are the closed
   form and must wait. Roadmap gate wording ("exhibit =
   equilibria, not scalar zeros") is satisfied by (c) only if the
   statement says *which* predicate the two objects are equilibria
   of.
3. **Welfare ranking at tuple.** 1727 ranks coordination payoffs
   under Pareto/sum criteria chosen in-stage. Ranking canonical
   equilibria needs a criterion over tuple coordinates (consumption
   paths per type is the natural Pareto object) declared in
   `Primitives` or in the stage statement; deriving the criterion
   is not possible and not needed — naming it is. Selection
   dynamics (which equilibrium obtains) is not implied by ranking
   (1728) and remains open unless 1776/1778 supply dynamics.

### 3.3 Feasible statement

```lean
theorem uniqueness_multiplicity_dichotomy
    (par : Primitives I κ J) (hpar : par.Valid) :
    -- conditional uniqueness of economic projection
    (∀ z z' : ℕ → JointState I κ J,
      JointEquilibrium par z → JointEquilibrium par z' →
      (z 0).K = (z' 0).K → (z 0).x = (z' 0).x →
      economicCoords z = economicCoords z') ∧
    -- institutional multiplicity at the ballot projection (option c),
    -- upgraded to full-tuple exhibit only when 1771+1776 land (option a)
    (∃ eq₀ eq₁ : MarkovGovernance.MixedStationaryVotingEquilibrium
        (weightsOf par) (quotasOf par) (proposalOf par) (payoffOf par)
        (discountOf par), eq₀.p ≠ eq₁.p) ∧
    -- no criterion-free ranking: Stage 1299 exhibits verbatim
    WelfareComparison.ParetoDominates
        WelfareComparison.exhibitR0Consumption
        WelfareComparison.exhibitR1Consumption ∧
    WelfareComparison.ParetoDominates
        WelfareComparison.exhibitDebtConsumption
        WelfareComparison.exhibitNoSubscriptionConsumption
```

Ranking of two tuple equilibria, when claimed, is
`ParetoDominates (consumptionPaths z) (consumptionPaths z')` under
that named criterion — a hypothesis to check per exhibit, not a
theorem that any two equilibria are ranked. Stationary
uniqueness additionally under `par.lam < 1`
(`stationaryUnique`); at `lam = 1` the continuum NEGATIVE
replaces it. Price-coordinate uniqueness via
`clearing_price_unique` included in `economicCoords` only if
1773's identification has landed.

### 3.4 NEGATIVE boundaries

- Unconditional joint uniqueness: false — institutional exhibit
  (`negative_equilibrium_not_unique`), coordination exhibit
  (`two_equilibria`), `lam = 1` continuum
  (`lambda_one_continuum` / 1717 NEGATIVE). Permanent.
- Scalar zeros are not equilibria: `zeros_not_equilibria_NEGATIVE`
  (1691), `walras_gap` (1283). The 1283 exhibit must never be
  presented as equilibrium multiplicity.
- No criterion-free ranking: `no_criterion_free_ranking_NEGATIVE`
  (1727). Ranking does not select:
  `dominated_equilibrium_persists_NEGATIVE` (1728),
  `no_individual_escape` (1305).
- 1709's simplex-points NEGATIVE proves nothing about equilibria
  (correction 2); supersede it, do not cite it.

### 3.5 Kill criteria

- Uniqueness claimed for coordinates not covered by a named
  composed theorem (ballot, retained, ESC, `ph` with non-unique
  `V0`) ⇒ reject; `economicCoords` field list audited.
- Multiplicity exhibit is scalar zeros (1283), simplex points
  (1709), or sub-game equilibria presented as full
  `JointEquilibrium` paths ⇒ reject; predicate named in statement.
- Uniqueness stated without its conditions (`e.Valid` primitives
  incl. supplied `s/κ` lineage, `lam < 1` for stationary,
  same initial `K 0`, `x 0`) ⇒ reject.
- Welfare criterion introduced as supplied field and then ranking
  presented as derived selection ⇒ reject (1727 kill criterion,
  unchanged).

Difficulty: conditional-uniqueness composition low-medium once
1770 defines the projection; projection multiplicity low;
full-tuple two-equilibrium exhibit medium-high and sequenced
after 1776, not in the parallel wave.

---

## 4. Cross-stage dependencies and sequencing

| Stage | Depends on | Class | New mathematics | Main risk |
|---|---|---|---|---|
| 1773 | 1770 field discipline (`ph` out of parameters, clearing inside `JointEquilibrium` or constructed by 1771); 1673 identifications as definitions | COMPOSE/BRIDGE | `ph` regime dichotomy at tuple; pricing-recursion derivation if fundamental leg claimed | Regime conflation (correction 3); supplied-primitive join restated as closure |
| 1774 | 1685 supplied-leg list; utility class decided at 1770 | NEW (Euler variational) + BRIDGE (TVC, interiority) | Infinite pair-perturbation lemma; dynamic Inada interiority | Interiority edge cases; log/σ ≥ 1 domain; `Rp` vs `rgross` convention |
| 1775 | 1770 `economicCoords` definition; 1773 for price coordinate; 1776 for full exhibit | COMPOSE + NEW exhibit | Projection identification; two-equilibrium construction (option a) | Exhibit predicate overstated; uniqueness covering unproved coordinates |

Parallel preparation (overlap audits, statement drafting against
1770 placeholders) can proceed for all three; none can close
before 1770's gate, 1775's full exhibit cannot close before 1776,
and 1774's Euler module (steps 2–4) is independent of the tuple
and can be drafted first — it is stated on Ramsey paths and only
composed into the tuple afterwards. Recommended order inside the
wave: 1774 Euler module → 1773 → 1775 projection form → 1775 full
exhibit after 1776.

## 5. Bottom line

- 1773: price leg already proved at clearing level (1320 +
  1687–1696); closure is identification plus honest `ph` regime
  dichotomy. The audit's single claim-clearing equation is false
  across regimes and must be replaced (§1.3). κ leg is wording
  discipline over completed 1677–1679.
- 1774: formalisable, and cheaper than the roadmap's
  "medium-high envelope" estimate if done variationally:
  finite Euler necessity exists (`RamseyEuler.euler`), infinite
  version needs one finite-difference lemma and a Fermat step.
  Interiority is the expensive leg; TVC identification as `↔`
  is false and must be weakened to conditional derivation.
- 1775: conditional uniqueness already strong (1028 full path
  uniqueness); the work is projection discipline and a true
  exhibit. Existing true exhibits live in sub-regimes
  (coordination, voting); 1709's NEGATIVE and 1283's zeros must
  not be cited as equilibrium multiplicity. Full-tuple exhibit
  sequences after 1776.
