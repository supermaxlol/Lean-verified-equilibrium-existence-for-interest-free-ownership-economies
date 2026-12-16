# Overlap audit — Stages 1771 `DatedJointExistence` and 1772 `PathIdentificationCanonical`

Date: 2026-12-17. Overlap audit only: no drafting, integration, push, or
status write is authorised or performed by this file. Companion to
`RESIDUAL_FEASIBILITY_AUDIT.md` (residual 1, class B) and
`ROADMAP_1770_PLUS.md` (Stages 1770–1772). Sources inspected directly:

- Base (local checkout `lean-local-check/repo/formal/`):
  `EndToEnd.lean` (1028), `NonStationaryEquilibrium.lean` (1038),
  `OwnerSavingPath.lean` (1117), `TransitionDividendLabour.lean` (1179),
  and the predicates they rest on: `InfiniteEquilibrium.lean` (`InfEq`),
  `ProductiveOwnershipEconomy.lean`, `DynamicComputeEquilibriumState.lean`
  (`ComputeEquilibriumParams`, `DynamicState`),
  `DeterministicEndogenousEquilibrium.lean` (`deterministic_exists`,
  `same_tuple_legs`), `ESCBookBudgetDynamics.lean` (`EndogenousState`).
- Drafts (`drafts-1667-closure/`): 1668–1675, 1700, 1707–1712, headline,
  NEGATIVE, and witness declarations with their hypotheses.

Stage 1770 `CanonicalJointTuple` does not exist yet. Every statement below
is therefore stated against the roadmap's proposed `JointState` /
`Primitives` / `JointEquilibrium` names, and is conditional on 1770's field
discipline passing its gate. Where a proposed name is not yet in the base,
it is marked *(1770, proposed)*.

## Verdict in one paragraph

1771 and 1772 are **not** composition stages. The three paths named in
residual 1 cannot literally be one path in general: 1038 is an equilibrium
at constant supplied `s`, `m`, `κ`; 1117 is a capital recursion at
labour `Leq μ m φ A α K` (constant-`m` labour) with one patience `β` and
no shares or issuance; 1179 derives hours from dated dividend income at
supplied wage, return, capital, and share paths. Literal equality of the
three forces coincidence conditions (constant dated saving share, constant
dividend income, equal labour aggregates) that the base itself proves fail
off the stationary state. The honest, feasible closure is therefore:
**1771** proves existence of a dated path for a new dated equilibrium
predicate on the canonical tuple (explicit recursion once a genuinely new
within-period labour/price clearing lemma is proved; kernel-selected
compute/governance lift only as a separately labelled conditional leg);
**1772** proves formula-level identification (the canonical `s_t`, `m_t`,
hours, and successor are exactly the 1117/1179/1668–1675 formulas evaluated
at the canonical tuple), restriction theorems (under the named coincidence
conditions the canonical path *is* a 1038 `InfEq` / the 1117 `Ko` path /
the 1179 hours path), and the NEGATIVE that literal path equality without
those conditions is false. Anything stronger is a false theorem, not a
missing lemma. Difficulty: 1771 **high** (one new fixed-point lemma plus
invariance), 1772 **medium** once 1770/1771 fix the tuple (composition
plus the coincidence-condition algebra), **impossible as literally worded
in the roadmap** ("1038/1117/1179 paths = canonical path") without the
restriction/NEGATIVE restatement below.

## 1. The type-level mismatches, exactly

### 1.1 Stage 1038 / `InfEq`: constant `s`, `m`, `κ` are parameters

`InfiniteEquilibrium.InfEq` is a structure over supplied constants:

```lean
structure InfiniteEquilibrium.InfEq (μ m φ κ : I → ℝ) (A α s δ lam : ℝ)
    (K L w r γ : ℕ → ℝ) (ℓ x : ℕ → I → ℝ) : Prop where
  K_pos : ∀ t, 0 < K t
  L_pos : ∀ t, 0 < L t
  hours_nonneg : ∀ t i, 0 ≤ ℓ t i
  hours : ∀ t i, HouseholdPlan.Intra (w t) (φ i) (m i + w t * ℓ t i) (ℓ t i)
  clear : ∀ t, L t = ∑ i, μ i * ℓ t i
  wage_eq : ∀ t, w t = wage A α (K t) (L t)
  rent_eq : ∀ t, r t = rent A α (K t) (L t)
  accum : ∀ t, K (t + 1) = s * output A α (K t) (L t) + (1 - δ) * K t
  issue : ∀ t, γ t = issueRate δ (K t) (invest δ (K t) (K (t + 1)))
  shares : ∀ t, x (t + 1) = stepK (γ t) lam κ (x t)
  simplex : ∀ t, Simplex (x t)
```

`ProductiveOwnershipEconomy I` carries `μ φ m κ i0 A α δ s lam g K0 x0` as
fields; `e.Equilibrium` is defined as `InfEq e.μ e.m e.φ e.κ e.A e.α e.s
e.δ e.lam …`. There is no dated `s_t`, `m_t`, or `κ_t` anywhere in the
predicate: `accum` multiplies output by the constant `s`, `hours` uses the
constant `m i`, `shares` uses the constant `κ`. A canonical path with
genuinely dated coordinates is therefore **not** an `InfEq`, and no lemma
can make it one. 1770 must define a dated predicate that generalises
`InfEq`; 1772 can then prove `InfEq` is its constant-coordinate
restriction. Reuse direction is restriction, not identification.

Exact 1038 declarations available for reuse
(`NonStationaryEquilibrium`, variables `{μ m φ κ : I → ℝ} {A α s δ lam : ℝ}`
suppressed in the source):

```lean
theorem NonStationaryEquilibrium.exists_nonstationary [Nonempty I]
    (H : Hyp μ m φ A α i0) (hs : 0 < s) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hκ : ∀ i, 0 < κ i)
    {Ks Ls ws rs γs : ℝ} {ℓs xs : I → ℝ}
    (S : IsStationary μ m φ κ A α s δ lam Ks Ls ws rs γs ℓs xs)
    (h0 : 0 < K0) (hne : K0 ≠ Ks) {x0 : I → ℝ} (hx0 : Simplex x0) :
    InfEq μ m φ κ A α s δ lam (Kp … K0) (Lp … K0) (wp … K0) (rp … K0)
        (γp … K0) (ℓp … K0) (xp μ m φ κ A α s δ lam K0 x0)
      ∧ ¬ (∀ t, Kp … K0 t = K0)
      ∧ ∀ K' L' w' r' γ' ℓ' x', InfEq … K' L' w' r' γ' ℓ' x' →
          K' 0 = K0 → x' 0 = x0 → K' = Kp … K0 ∧ …   -- uniqueness legs

theorem NonStationaryEquilibrium.not_constant … (S : IsStationary …)
    (E : InfEq … K L w r γ ℓ x) (hK : K 0 ≠ Ks) : ¬ ∀ t, K t = K 0
theorem NonStationaryEquilibrium.shares_not_constant … (hx : x 0 ≠ xs) :
    ¬ ∀ t, x t = x 0
theorem NonStationaryEquilibrium.stationary_iff_start … (S : IsStationary …)
    (E : InfEq … K L w r γ ℓ x) :
    ((∀ t, K t = K 0) ∧ ∀ t, x t = x 0) ↔ K 0 = Ks ∧ x 0 = xs
-- Class C (dated technology, still constant s/m/κ):
structure NonStationaryEquilibrium.TechEq (μ m φ κ : I → ℝ) (A : ℕ → ℝ)
    (α s δ lam : ℝ) (K L w r γ : ℕ → ℝ) (ℓ x : ℕ → I → ℝ) : Prop
theorem NonStationaryEquilibrium.techPath … : TechEq μ m φ κ At α s δ lam
    (capT …) (labT …) (wT …) (rT …) (γT …) (ℓT …) (xT …)
theorem NonStationaryEquilibrium.techUnique … : K = capT … ∧ L = labT … ∧ …
theorem NonStationaryEquilibrium.const_iff :
    TechEq μ m φ κ (fun _ => A) α s δ lam K L w r γ ℓ x ↔
    InfEq μ m φ κ A α s δ lam K L w r γ ℓ x
theorem NonStationaryEquilibrium.const_path … :
    capT μ m φ (fun _ => A) α s δ K0 = Kp μ m φ A α s δ K0
```

Reuse value for 1771/1772: `exists_nonstationary` supplies the
non-stationarity witness pattern and the uniqueness legs for the
*restriction* theorem; `techPath`/`techUnique`/`const_iff` are the exact
precedent for "dated predicate + constant restriction" and should be
mirrored, not reinvented. None of them proves existence for dated
`s_t/m_t/κ_t`: `capT` recurses with the same constant `s`
(`capT … (t+1) = s * output (A t) α (capT … t) (Leq μ m φ (A t) α …) +
(1 - δ) * capT … t`).

### 1.2 Stage 1117: one `β`, constant-`m` labour, no shares

```lean
def OwnerSavingPath.Yk (μ m φ : I → ℝ) (A α K : ℝ) : ℝ :=
  output A α K (Leq μ m φ A α K)          -- LabourCorners.Leq, constant m
def OwnerSavingPath.rk (μ m φ : I → ℝ) (A α K : ℝ) : ℝ :=
  rent A α K (Leq μ m φ A α K)
def OwnerSavingPath.Ko (μ m φ : I → ℝ) (A α β δ K0 : ℝ) : ℕ → ℝ
  | 0 => K0
  | t + 1 => β * (1 - δ + rk μ m φ A α (Ko … t)) * Ko … t
def OwnerSavingPath.Rk (μ m φ : I → ℝ) (A α β δ K0 : ℝ) (t : ℕ) : ℝ :=
  1 - δ + rk μ m φ A α (Ko μ m φ A α β δ K0 t)

theorem OwnerSavingPath.saving_share (H : Hyp μ m φ A α i0)
    {β δ K0 : ℝ} (hβ : 0 < β) (hδ1 : δ ≤ 1) (h0 : 0 < K0) (t : ℕ) :
    let K := Ko μ m φ A α β δ K0 t; let Y := Yk μ m φ A α K
    Ko μ m φ A α β δ K0 (t + 1) =
      (α * β - (1 - β) * (1 - δ) * K / Y) * Y + (1 - δ) * K
theorem OwnerSavingPath.owner_optimal (H : Hyp μ m φ A α i0)
    {β δ K0 : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hδ1 : δ ≤ 1) (h0 : 0 < K0)
    {W c : ℕ → ℝ} (P : Plan (Rk …) (Rk … 0 * K0) W c) {U U' : ℝ}
    (hU : Tendsto … (𝓝 U)) (hU' : Tendsto … (𝓝 U')) : U' ≤ U
theorem OwnerSavingPath.rule_iff {K Y r s β δ : ℝ} (hY : 0 < Y)
    (hrK : r * K = α * Y) :
    s * Y + (1 - δ) * K = β * (1 - δ + r) * K ↔
    s = α * β - (1 - β) * (1 - δ) * K / Y
theorem OwnerSavingPath.constant_share_negative
    {s β δ K₁ Y₁ r₁ K₂ Y₂ r₂ : ℝ} (hβ1 : β < 1) (hδ1 : δ < 1)
    (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂) (h₁ : r₁ * K₁ = α * Y₁)
    (h₂ : r₂ * K₂ = α * Y₂)
    (e₁ : s * Y₁ + (1 - δ) * K₁ = β * (1 - δ + r₁) * K₁)
    (e₂ : s * Y₂ + (1 - δ) * K₂ = β * (1 - δ + r₂) * K₂) :
    K₁ / Y₁ = K₂ / Y₂
theorem OwnerSavingPath.Ko_pos / rk_pos / Yk_pos / Rk_pos / rk_mul
theorem OwnerSavingPath.full_depreciation … (δ = 1) :
    Ko μ m φ A α β 1 K0 (t + 1) = α * β * Yk μ m φ A α (Ko … t)
theorem OwnerSavingPath.share_eq_sstar_iff … :
    α * β - (1 - β) * (1 - δ) * k = LabourConverge.sstar α β δ ↔
    k = LabourConverge.sstar α β δ / δ
```

The header is explicit about what is not claimed: workers' saving, share
and issuance mechanics along the path, convergence for `δ < 1`, and
"linking the incomes `m_i` to the owners' dividends along the path".
Three mismatches follow. (i) Labour inside `Yk`/`rk` is `Leq μ m φ A α K`,
the constant-`m` labour equilibrium — not 1179 dividend labour. If the
canonical labour aggregate differs from `Leq` at some date, canonical
output and rent differ from `Yk`/`rk` at the same `K`, and the canonical
capital path is not `Ko` from that date on. (ii) One scalar `β`: with
heterogeneous `βi` and moving shares, aggregate patience
`UnequalPatienceComputeGE.aggPatience βi x` is dated, so no constant `β`
makes 1117's formula the aggregate rule at every date unless `βi` is
constant or shares are frozen. (iii) No `x`, `γ`, or issuance: `Ko`
positivity is proved, but investment `Ko (t+1) - (1 - δ) * Ko t` can be
negative (header), so the issuance leg `γ t = issueRate …` and share
successor have no 1117 counterpart to identify with.

Reuse value: `saving_share` + `rule_iff` give the exact dated-share
formula 1770 should adopt as the *definition* of the canonical `s_t`
(homogeneous core) or of `derivedS` (heterogeneous form, Stage 1670);
`owner_optimal` is the optimality leg, but only for the return path
`Rk` generated by `Leq` labour — at canonical dividend labour it must be
re-proved or restated for the canonical return path, not cited as-is;
`constant_share_negative` is the NEGATIVE engine for 1772.

### 1.3 Stage 1179: dated hours at supplied paths

```lean
noncomputable def TransitionDividendLabour.dividend (ρ : ℕ → ℝ)
    (x : ℕ → I → ℝ) (K : ℕ → ℝ) (μ : I → ℝ) (i : I) (t : ℕ) : ℝ :=
  ρ t * (x t i * K t) / μ i
noncomputable def TransitionDividendLabour.hours (w : ℕ → ℝ)
    (m : ℕ → I → ℝ) (φ : I → ℝ) (i : I) (t : ℕ) : ℝ :=
  LabourAllTypes.lopt (w t) (m t i) (φ i)
noncomputable def TransitionDividendLabour.labourAgg (μ : I → ℝ)
    (w : ℕ → ℝ) (m : ℕ → I → ℝ) (φ : I → ℝ) (t : ℕ) : ℝ :=
  ∑ i, μ i * hours w m φ i t

theorem TransitionDividendLabour.hours_path {μ φ : I → ℝ} {w : ℕ → ℝ}
    {m : ℕ → I → ℝ} (hw : ∀ t, 0 < w t) (hm : ∀ t i, 0 ≤ m t i)
    (hφ : ∀ i, 0 < φ i) (hμ : ∀ i, 0 ≤ μ i) (t : ℕ) :
    (∀ i, hours w m φ i t = LabourAllTypes.lopt (w t) (m t i) (φ i)) ∧
    (∀ i, 0 ≤ hours w m φ i t ∧ hours w m φ i t < 1) ∧
    labourAgg μ w m φ t = ∑ i, μ i * hours w m φ i t ∧
    0 ≤ labourAgg μ w m φ t ∧ labourAgg μ w m φ t ≤ ∑ i, μ i
theorem TransitionDividendLabour.labour_transition_exists [Nonempty I]
    {μ φ : I → ℝ} {w : ℕ → ℝ} {θ : ℕ → I → ℝ}
    (hw : ∀ t, 0 < w t) (hμ : ∀ i, 0 < μ i) (hφ : ∀ i, 0 < φ i)
    (hθ : ∀ t i, 0 ≤ θ t i) (t : ℕ) :
    ∃! L : ℝ, 0 < L ∧ DividendHours.supply (w t) μ φ (θ t) L = L
theorem TransitionDividendLabour.dividend_income_effect …
theorem TransitionDividendLabour.stationary_recovers_A1
    (S : IntegratedStationary.IsStationary μ m φ κ A α
        (LabourConverge.sstar α β δ) δ lam K L w r gam ℓ x)
    (hm : ∀ i, m i = (r - δ) * (x i * K) / μ i) … :
    (∀ i t, hours (fun _ => w) (fun _ i => m i) φ i t = ℓ i) ∧
    (∀ t, labourAgg μ (fun _ => w) (fun _ i => m i) φ t = L) ∧ …
theorem TransitionDividendLabour.idle_corner_path …
theorem TransitionDividendLabour.fixed_labour_overstates … -- NEGATIVE
```

Supplied, per the header: wage path `w`, net-return path `ρ`, capital
path `K`, share path `x`. Derived: dividend income, hours, aggregate.
`labour_transition_exists` solves `supply (w t) μ φ (θ t) L = L` for a
supplied coefficient path `θ` at a supplied wage; joint consistency of
the wage with the marginal-product wage at the clearing `L`, and of `θ`
with dated dividends `ρ t * x t i * K t / μ i` where `ρ` itself depends
on `L` through rent, is explicitly not claimed. That within-period
consistency — `L = labourAgg μ w m φ t` with `w = wage A α K L`,
`r = rent A α K L`, `m t i = (r - δ) * x t i * K / μ i` (plus transfers
if retained) — is the genuinely missing fixed point of 1771. It is not
in 1179, and 1669/1671 do not add it (Section 2).

`stationary_recovers_A1` is the template for 1772's restriction theorem:
identification holds at constant paths under the explicit hypothesis
`hm : ∀ i, m i = (r - δ) * (x i * K) / μ i`. Note `hm` is a hypothesis
there, not a conclusion; on a transition it would have to hold at every
date with dated `r, x, K`, which pins dividend income constant — exactly
the coincidence condition that fails in general.

### 1.4 Stage 1028: assembly about supplied `e.s`, `e.κ`, `e.m`

```lean
-- EndToEnd, variable {I : Type*} [Fintype I], e : ProductiveOwnershipEconomy I
theorem EndToEnd.productive_ownership (V : e.Valid) (hl : e.lam < 1) :
    OutputDerived e ∧ UniqueEquilibrium e ∧ IssuanceFinances e ∧
    StationaryUnique e ∧ GlobalConvergence e ∧ ShareFloor e ∧
    PatientRamsey e ∧ BalancedGrowth e ∧ StationaryPlanner e ∧
    RepresentativePlanner e
-- components, each (V : e.Valid) and, where shown, (hl : e.lam < 1):
theorem EndToEnd.outputDerived / uniqueEquilibrium / issuanceFinances /
  stationaryPlanner / representativePlanner (V : e.Valid) : …
theorem EndToEnd.stationaryUnique / globalConvergence / shareFloor /
  patientRamsey / balancedGrowth (V : e.Valid) (hl : e.lam < 1) : …
```

Header status: PARTIAL — "Saving is the constant share `s`, and the
fractions `κ_i` and incomes `m_i` are given numbers in the integrated
economy. The fixed point that makes them the outcome of the households'
intertemporal problems at equilibrium prices is not built." Reuse value
for 1772 is exactly the ten component *propositions* as a checklist for
what a dated restatement must re-earn component by component on the
canonical tuple; none of the ten proofs transfers to dated coordinates
without re-proof, because each is stated about `e` with constant fields.
In particular `PatientRamsey` needs `s = s*`, `GlobalConvergence` is
convergence of the constant-`s` recursion, and `UniqueEquilibrium` is
uniqueness inside `InfEq`. Citing `productive_ownership` as a leg of
1771/1772 without the dated restatement is the bridge-stage error the
roadmap forbids.

## 2. Drafts 1668–1675, 1700, 1707–1712: reuse, supplied hypotheses, duplicates

All fourteen are PARTIAL. The pattern to audit is not the conclusions —
several are exactly the formulas 1770 should adopt — but the identification
hypotheses in the binder lists, which assume the equality 1771/1772 must
prove. A draft leg may be reused in 1771/1772 only after its supplied
identification hypothesis is discharged from the canonical tuple
definition; citing it with the hypothesis intact re-supplies the outcome.

| Stage | Headline declaration | Reuse for 1771/1772 | Supplied identification that must be discharged, not cited |
|---|---|---|---|
| 1668 | `KappaFromEulerBudget.kappa_from_euler_budget_PARTIAL`, `derivedKappa par := OwnershipShareMap.weightsOf par`; also `kappa_crra_up_to_common_factor`, `kappa_level_not_identified_NEGATIVE` | `derivedKappa` formula for canonical `κs` (log case); CRRA common-factor form; scale NEGATIVE | `(hσ : par.σ = 1)`, `(hκ : par.κ = OwnershipShareMap.weightsOf par)`, `(hlam : (eq.sel t).lamUsed = lamUsed (eq.state t).constitution (eq.state t).x)`, finite-horizon `eq : EndogenousEquilibrium par menu b T`, `t < T`. Conclusion includes `par.κ = derivedKappa par` only under `hκ`. |
| 1669 | `MFromDividendsOwnership.m_from_dividends_ownership_PARTIAL`, `derivedM ρ x Kpath μ tr t i := TransitionDividendLabour.dividend ρ x Kpath μ i t + tr t i` | `derivedM` formula for canonical `m`; aggregate identity `∑ i, μ i * derivedM … = ρ t * Kpath t + ∑ i, μ i * tr t i` | Whole paths `w ρ Kpath x tr` supplied with sign hypotheses; separate `par`, `DynamicState s`, `L C` supplied for the rent leg; stationary leg at `sstar` is a second tuple. Transfer path `tr` is supplied — canonical `tr` must be a derived rule output or set to `0` by scope. |
| 1670 | `SAggregateDerived.s_aggregate_derived_PARTIAL`, `derivedS α βi x δ K Y := PartialDepreciationHouseholdSaving.saveShare α (aggPatience βi x) δ K Y`; `derivedS_distribution_dependent_NEGATIVE` | `derivedS` formula for heterogeneous canonical `s_t`; distribution-dependence NEGATIVE (no distribution-free constant `s`) | `L C : ℕ → ℝ` paths supplied, positivity of `policyWealth … (aggPatience βi x) …` at every date assumed `(hK : ∀ t, 0 < policyWealth …)`, stationary tuple `S` supplied for the comparison leg. The wealth path in the conclusion is `policyWealth`, not yet the canonical `K` path. |
| 1671 | `TransitionLabourDividends.transition_labour_dividends_PARTIAL`, same `derivedM` | Dated hours/labourAgg legs at `derivedM`, all `t` — the cleanest 1179-at-derived-`m` leg | Paths `w ρ Kpath x tr` supplied; no wage/rent consistency (`w` free), no clearing `L = labourAgg` fed back into prices. Duplicate: `derivedM` is definitionally identical to 1669's; 1770 adopts one, the other is dropped from the reuse list. |
| 1672 | `ReturnsGeneratedNotSupplied.returns_generated_not_supplied_PARTIAL` | Marginal-product wage/rent/compute-rent positivity and exhaustion `wageC * L + rentC * s.K + rC * C = Y …`; Euler growth leg for `policyCons` | Two tuples in one headline: scalar path `JointHouseholdSaving.Kp A α β K0` at labour `1`, and compute state `(par, s, C, L)` supplied; `βi γ δ a0 Lp Cp` supplied for the Euler leg. No leg equates the two tuples' `K, L, w, r`. |
| 1673 | `IssuanceFedByDerivedSaving.issuance_fed_by_derived_saving_PARTIAL`; `grant_regime_settlement_shortfall_NEGATIVE` | Settlement = investment at `lam = 1`; grant shortfall NEGATIVE for `0 < e.lam < 1` (exact `e.lam * invest` identity) | `(hl : e.lam = 1)` for the positive leg; `(hsid : e.s = saveShare e.α (aggPatience βi xdist) e.δ (policyWealth … t) (Y … t))` — the saving-share identification is a hypothesis at one date `t`; `(hκid : e.κ = par.βi)`, `(hσ : par.σ = 1)`, `(hκpar : par.κ = weightsOf par)`, finite-horizon `eq`, supplied `issue : EquityIssue` with cash hypothesis. This is the clearest example of the pattern 1772 must not repeat. |
| 1674 | `OwnershipSuccessorDerivedKappa.ownership_successor_derived_kappa_PARTIAL`; `successor_does_not_pin_kappa_level_NEGATIVE` | Successor simplex + share floor `(1 - lamUsed c x) * γi / card I / (1 + γi) ≤ shareSuccessor par c γi x i`; levy successor legs; scale invariance | Constitution `c`, issuance `γi`, levy `τ`, `lender`, shares `x`, state `s` all supplied as separate arguments; successor is a function evaluation, not yet `(z (t+1)).x` for a path `z`. |
| 1675 | `ClearingWithDerivedIncomes.clearing_with_derived_incomes_PARTIAL`; `binding_price_not_slack_pin_NEGATIVE` | Slack/binding disjunction and price uniqueness at a clearing tuple; resource identity | Clearing itself is a hypothesis: `(h : FactorPriceClearing par.A par.α par.γ s.K L q a cap w r p C cons invG Mh x)` with `q a cap w r p cons invG Mh x` supplied, plus a supplied `PriceMarket m` with `(hclaimQty : clearingQty m = invG)`. Existence of the clearing tuple at canonical coordinates is not proved here. |
| 1700 | `PathIdentification1650.path_identification1650_PARTIAL`; `constant_share_not_owner_rule_NEGATIVE` | The obstruction statement, verbatim, as 1772's NEGATIVE seed; proof pattern (1038 + 1117 + 1179 legs side by side) | By design: legs are about three different objects (`InfEq` path `Kp/Lp/wp/…`, owner path `Ko`, labour clearing at `wp` with supplied `θ`). Header: "path identification NOT closed — a dated-share equilibrium replacing constant `e.s` is still required." Reuse as NEGATIVE/restriction scaffold only. |
| 1707 | `CommonCorrespondence.common_correspondence_PARTIAL` | Same-tuple legs at one date: `settlementCash par (eq.eq.state t) (eq.eq.sel t) = investmentCash …`, `eq.eq.price t = unitCost par.q par.a`, simplex | `eq : DeterministicEquilibrium par menu b T` is assumed, `t < T`; price leg is the unit-cost pin (1773 replaces it; 1771 must not bake it into `JointEquilibrium`). NEGATIVE `¬ ∀ p : ℝ, p = 1` is a placeholder, not a boundary theorem — do not reuse. |
| 1708 | `JointExistenceKernel.joint_existence_kernel_PARTIAL` = `DeterministicEndogenousEquilibrium.deterministic_exists` at `SuccessorViabilityKernel`; `feasible_not_selected_NEGATIVE` | The only existing joint-existence machinery: finite-horizon equilibria for every `T` plus an infinite `state/sel` path with `DerivedRegime`, `DateConsistency`, `ClearingSelection`, `Step'` at every date | Kernel-selected: `(hs0 : s0 ∈ SuccessorViabilityKernel par menu b)`; supplied `par` still carries `par.s, par.m, par.κ, par.ph` as fields (Section 3); price is `unitCost par.q par.a` throughout; `menu`, bounds `b` supplied. Roadmap gate: kernel-selected only ⇒ PARTIAL stop. |
| 1709 | `UniquenessMultiplicity.uniqueness_multiplicity_PARTIAL` (= `EndToEnd.uniqueEquilibrium` + `stationaryUnique`); `institutional_multiplicity_NEGATIVE` | Nothing for 1771/1772 beyond the 1028 pointers | NEGATIVE is two simplex points `x ≠ y` in `Fin 2 → ℝ`, not two equilibria. Do not cite as multiplicity or as a 1772 boundary. |
| 1710 | `Original1028Instantiation.original1028_instantiation_PARTIAL` (= `EndToEnd.productive_ownership V hl`); `constant_share_not_owner_rule_NEGATIVE` | Checklist of the ten components to restate dated (Section 1.4) | Restatement only; constant-field economy. NEGATIVE duplicates 1700's. |
| 1711 | `Compute1656Strengthened.compute1656_strengthened_PARTIAL`; `version_mismatch_no_governed_step_NEGATIVE` | Governed finite-horizon existence pattern if 1771's lift leg needs it | `(hs0 : s0 ∈ SuccessorViabilityKernel par game.menu b)`, `(hGood : Good ⊆ InvariantStates …)`, `(hs0' : s0 ∈ Good)`, `(hx0 : s0.x = game.shares 0)`, `(hclose : FeedbackClosure par b game Good)` — closure of the good set is assumed. Kernel-selected, finite-horizon governed leg. |
| 1712 | `SuppliedDerivedFinalAudit.supplied_derived_final_audit_PARTIAL`; `constant_share_not_owner_rule_NEGATIVE` | Audit conjunction: κ scale fibre + constant-share obstruction in one statement — template for 1772's boundary package | Audit only, at a supplied finite-horizon `eq`, `t < T`. NEGATIVE duplicates 1700/1710 (third copy); 1772 keeps one copy, stated at the canonical tuple. |

Duplicate discipline for 1771/1772: one `derivedM` (1669 = 1671), one
constant-share NEGATIVE (1700 = 1710 = 1712, all contrapositives of
`OwnerSavingPath.constant_share_negative`), one κ-scale NEGATIVE (1668,
1674, 1712 forms). New copies of any of these in 1771/1772 fail the
duplicate audit; the canonical-tuple restatement is the only new copy
permitted, and it must be proved from the base declaration, not reproved.

## 3. Why 1707/1708/1711 do not already give 1771

`ComputeEquilibriumParams I κinp J` **extends** `ProductiveOwnershipEconomy I`
and adds `γ δw δr δo θ σ uc ph βi q a lo`. So every theorem quantified
over `par : ComputeEquilibriumParams I κ J` with `ParamsValid par` still
has supplied fields `par.s : ℝ`, `par.m : I → ℝ`, `par.κ : I → ℝ`,
`par.ph : ℝ`, `par.uc : ℝ` inside the parameter object, whatever the
headline derives around them. `DynamicState I P` (`K Kc x ℓ budget
constitution access book`) and `EndogenousState I P J` (extends
`DynamicState`, adds `stocks`) contain no `s`, `κs`, `m`, or price fields
— prices are per-date selections, by design. Consequences:

1. 1708's infinite path `(state, sel)` is a path of states/selections
   satisfying `DerivedRegime`/`DateConsistency`/`ClearingSelection`/
   `Step'`, at price `unitCost par.q par.a`. It is not a path
   `z : ℕ → JointState` whose `s/κs/m/p/w/ph` coordinates are outputs,
   because those coordinates do not exist in `DynamicState` and exist as
   supplied constants in `par`.
2. Existence is kernel-selected (`s0 ∈ SuccessorViabilityKernel`) and the
   finite-horizon leg is `∀ T, ∃ eq : DeterministicEquilibrium par menu b T`.
   The roadmap kill criterion for 1771 is exactly this shape. 1771 may
   reuse `deterministic_exists` + `WholeDomainSuccessorClosure.kernel_good`
   for a clearly labelled conditional lift leg; it may not present that
   leg as dated joint existence.
3. 1770's field discipline is therefore load-bearing, not cosmetic. If
   `JointState` carries `s κs m p w ph retained floor ballot` as fields
   (roadmap sketch), `JointEquilibrium` must pin every one of them by an
   equation to a derived formula (`s = derivedS …`, `κs = derivedKappa …`
   modulo scale, `m = derivedM …`, `ballot = x`, price = clearing price,
   and so on). An unpinned field is a supplied outcome with a new name,
   and 1771 existence for such a tuple is vacuous in that coordinate.
   Preferable 1770 design, if the field audit allows it: define the
   dated coordinates as functions of the primitive state `(K, Kc, x, …)`
   rather than as fields, so there is nothing to supply. Either way,
   1771's statement must quantify over primitives and initial state only.

## 4. What is genuinely missing (not in any inspected module)

1. **Within-period labour/price clearing at dividend income.** No
   inspected declaration solves, for given `(K, x)` with `K > 0` and
   `x` in the simplex,
   `L = labourAgg μ (fun _ => wage A α K L)
        (fun _ i => (rent A α K L - δ) * x i * K / μ i + tr i) φ 0`
   (compute-augmented variant with `wageC/rentC/rC` and `C` likewise),
   with existence, positivity `0 < L`, and ideally uniqueness or a named
   selection. 1179 solves the supplied-`θ`, supplied-`w` form; 1669/1671
   evaluate hours at supplied paths; 1675 assumes `FactorPriceClearing`.
   Continuity/monotonicity of `lopt` in wage and income, behaviour at
   idle corners (`idle_corner_path`, 1669/1671 NEGATIVEs), and a lower
   bound keeping `L` away from `0` when some type is interior are the
   ingredients; the fixed-point argument itself is new. **This is the
   hard core of 1771.**
2. **Dated equilibrium predicate and recursion invariance.** No
   `JointEquilibrium`-style predicate over dated `s_t/κ_t/m_t` exists.
   With item 1 solved as a function `L(K, x)`, the successor
   `(K, x) ↦ (K', x')` is explicit: `Y = output A α K L`,
   `s_t = derivedS`-formula, `K' = s_t * Y + (1 - δ) * K`
   (equivalently `βbar * (1 - δ + r) * K` in the homogeneous/aggregate
   form), `γ_t = issueRate δ K (invest δ K K')`,
   `x' = stepK γ_t lam κ_t x` or `shareSuccessor par c γi x`. Missing:
   invariance (`K' > 0`, `x'` simplex — 1674 gives the successor half),
   bounds on `s_t` (the formula can leave `[0, 1]` when `K / Y` is
   large; 1117 only proves `Ko` positivity, and investment can be
   negative), and the domain on which item 1's solution stays interior
   enough for prices to be positive at every date. Existence is then
   recursion, not a correspondence argument — but only for the
   goods/labour/ownership core. Adding compute capital, binding price,
   governance, retained/contestability, and ESC coordinates to the same
   successor map reintroduces the correspondence/kernel problem of
   1708/1711; that lift is a separate, conditional leg.
3. **Optimality at canonical returns.** `owner_optimal` is optimality
   against `Rk`, the `Leq`-labour return path, for one `β`, log utility,
   with utility limits `U U'` supplied as hypotheses. Optimality of the
   canonical path against its own dated return path (dividend labour,
   heterogeneous `βi`, CRRA `σ ≠ 1`) is not in the base; 1668/1672 give
   best-response/Euler legs at supplied tuples. 1771 must either scope
   the optimality leg to the homogeneous log core with the return path
   restated, or label it conditional. (Envelope/Euler generality is
   Stage 1774's residual, not 1771's — do not smuggle it in.)
4. **Identification algebra.** No declaration relates `Leq μ m φ A α K`
   to `labourAgg` at dividend income, or `policyWealth` (1670/1673) to
   `Ko`/canonical `K`, or `aggPatience βi x_t` along a moving share path
   to a constant `β`. These equalities are false in general and true
   only under the coincidence conditions of Section 6; proving the
   conditional forms and the NEGATIVE forms is 1772's new content.
5. **Uniqueness/selection for the dated recursion.** 1038 uniqueness is
   inside `InfEq`; 1709 is 1028 restated. Whether the canonical
   recursion is deterministic given item 1's selection (it is, if item 1
   is a function; it is not, if item 1 is a correspondence with multiple
   clearing `L`) must be settled by 1771's statement, not left implicit.

## 5. Feasible theorem statements — 1771 `DatedJointExistence`

Names `Primitives`, `JointState`, `JointEquilibrium`, `Valid`,
`derivedSAt`, `derivedMAt`, `derivedKappaAt` are *(1770, proposed)*;
all other names are exact base/draft declarations from Sections 1–2.
Scope discipline: homogeneous-`β` log core stated first (the only scope
in which 1117 identification is even formulable), heterogeneous form as
a second theorem with dated aggregate patience and no 1117 equality
claimed. Compute/governance/ESC lift stated third, conditional and
labelled. Conjoining the three into one headline without the labels
fails the kill criteria in Section 7.

```lean
-- 1771, Lemma A (NEW mathematics; the hard core).
-- Within-period clearing at dividend income, goods/labour core.
theorem within_period_clearing_exists
    (par : Primitives I κ J) (hpar : par.Valid)
    {K : ℝ} {x : I → ℝ} (hK : 0 < K) (hx : VotedOwnership.Simplex x)
    (htr : ∀ i, 0 ≤ par.transferRule K x i) :
    ∃ L w r : ℝ, 0 < L ∧
      w = FactorPrices.wage par.A par.α K L ∧
      r = FactorPrices.rent par.A par.α K L ∧
      L = TransitionDividendLabour.labourAgg par.μ (fun _ => w)
            (fun _ i => (r - par.δ) * x i * K / par.μ i
                          + par.transferRule K x i) par.φ 0 ∧
      (∀ i, TransitionDividendLabour.hours (fun _ => w)
              (fun _ i => (r - par.δ) * x i * K / par.μ i
                            + par.transferRule K x i) par.φ i 0
            = LabourAllTypes.lopt w
                ((r - par.δ) * x i * K / par.μ i
                  + par.transferRule K x i) (par.φ i))
-- Reuse: TransitionDividendLabour.hours_path, idle_corner_path,
-- labour_transition_exists (supplied-θ form as the inner step only);
-- 1671 transition_labour_dividends_PARTIAL (hours at derivedM).
-- New: continuity/monotonicity fixed point in L; L > 0 lower bound.
-- Difficulty: HIGH. Kill: θ or w supplied ⇒ not this lemma.

-- 1771, Theorem B (core existence by explicit recursion).
theorem dated_joint_existence_core
    (par : Primitives I κ J) (hpar : par.Valid)
    (hβ : ∀ i, par.βi i = par.β)          -- homogeneous core scope
    {K0 : ℝ} {x0 : I → ℝ} (hK0 : 0 < K0)
    (hx0 : VotedOwnership.Simplex x0) :
    ∃ z : ℕ → JointState I κ J,
      JointEquilibrium par z ∧
      (z 0).K = K0 ∧ (z 0).x = x0 ∧
      ∀ t, (z t).s = par.α * par.β
              - (1 - par.β) * (1 - par.δ) * (z t).K / outputAt par (z t) ∧
           (z t).κs = derivedKappaAt par (z t) ∧        -- modulo scale, §6
           (z t).m = derivedMAt par (z t) ∧
           (z (t + 1)).K = (z t).s * outputAt par (z t)
                             + (1 - par.δ) * (z t).K ∧
           (z (t + 1)).x = ConstrainedShares.stepK
                             (issueRateAt par (z t) (z (t + 1)))
                             par.lam (z t).κs (z t).x
-- Reuse: OwnerSavingPath.saving_share, rule_iff, Ko_pos (positivity
-- pattern); 1668 derivedKappa; 1669/1671 derivedM (one copy);
-- 1674 ownership_successor_derived_kappa_PARTIAL (simplex + floor);
-- 1673 grant_regime_settlement_shortfall_NEGATIVE (financing boundary
-- at lam < 1 must appear in JointEquilibrium's issuance leg, not be
-- assumed away); Lemma A at every date.
-- New: recursion + invariance on the domain where Lemma A applies.
-- Difficulty: MEDIUM-HIGH given Lemma A; HIGH without it.

-- 1771, Theorem C (heterogeneous form; no 1117 equality claimed).
theorem dated_joint_existence_heterogeneous
    (par : Primitives I κ J) (hpar : par.Valid)
    {K0 : ℝ} {x0 : I → ℝ} (hK0 : 0 < K0)
    (hx0 : VotedOwnership.Simplex x0) :
    ∃ z : ℕ → JointState I κ J,
      JointEquilibrium par z ∧ (z 0).K = K0 ∧ (z 0).x = x0 ∧
      ∀ t, (z t).s = SAggregateDerived.derivedS par.α par.βi (z t).x
                       par.δ (z t).K (outputAt par (z t))
-- Reuse: 1670 s_aggregate_derived_PARTIAL formula;
-- derivedS_distribution_dependent_NEGATIVE as the boundary leg.
-- Note: aggPatience βi (z t).x is dated; s_t is an output, and no
-- constant β or constant s represents it in general.
-- Difficulty: MEDIUM-HIGH given Lemma A.

-- 1771, Theorem D (conditional lift; PARTIAL label retained).
theorem dated_joint_existence_kernel_lift_PARTIAL
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J)
    (V : DynamicComputeEquilibriumState.ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (s0 : ESCBookBudgetDynamics.EndogenousState I P J)
    (hs0 : s0 ∈ WholeDomainSuccessorClosure.SuccessorViabilityKernel
             par menu b)
    (hbK : 0 < b.Kmin) (hbKc : 0 ≤ b.Kcmin) :
    ∃ (state : ℕ → ESCBookBudgetDynamics.EndogenousState I P J)
      (sel : ℕ → EndogenousDateConsistency.DerivedSelection J),
      state 0 = s0 ∧ ∀ t,
        EndogenousDateConsistency.DerivedRegime par b (state t) (sel t) ∧
        EndogenousFiniteHorizonExistence.Step' par (sel t)
          (state t) (state (t + 1)) ∧
        VotedOwnership.Simplex (state t).x
-- This is 1708 joint_existence_kernel_PARTIAL /
-- DeterministicEndogenousEquilibrium.deterministic_exists restated.
-- It is NOT dated joint existence: kernel-selected, unit-cost price,
-- par.s/par.m/par.κ/par.ph supplied. Included only so the lift's
-- exact conditional status is on record inside 1771.
-- Difficulty: LOW (composition). Label: PARTIAL, permanently,
-- until 1773/1776/1777 discharge price/governance/ESC coordinates.
```

Non-vacuity witness for 1771: a concrete primitive instance (finite
`I`, e.g. `Fin 2`, interior shares, `K0` off the stationary intensity)
with `JointEquilibrium` exhibited and `(z 0).s ≠ (z 1).s` or
`K0 / Y0 ≠ K1 / Y1`, so the dated coordinates are shown genuinely dated.
Reuse witness patterns: 1668 `witness_concrete`
(`OwnershipShareMap.witnessParamsOf 1`, successor `![3/8, 5/8]`),
1700 `witness_concrete` (1179 clearing at wage `2`). A witness at the
stationary state only is vacuous for datedness and fails the gate.

NEGATIVE for 1771 (at the canonical tuple, proved from base):
constant-share obstruction — if a `JointEquilibrium` path also satisfies
`(z t).s = s` for all `t` with `β < 1`, `δ < 1`, and
`(z 0).K / outputAt par (z 0) ≠ (z 1).K / outputAt par (z 1)`, then
contradiction, by `OwnerSavingPath.constant_share_negative`. Plus the
grant boundary from 1673: at `0 < lam < 1`, settlement equals
`lam * invest`, strictly less than investment; full financing at
`lam < 1` is false inside the tuple, not merely unproved.

## 6. Feasible theorem statements — 1772 `PathIdentificationCanonical`

1772 identifies **formulas and restrictions**, not the three original
paths with each other. Four theorems: formula identification,
restriction to 1038, restriction to 1117/1179, and the literal-equality
NEGATIVE. The coincidence conditions are hypotheses with economic
meaning, named in the statements; discharging them in general is
impossible (Theorem D), so they are scope conditions, not gaps.

```lean
-- 1772, Theorem A (formula identification at the canonical tuple).
theorem path_identification_formulas
    (par : Primitives I κ J) (hpar : par.Valid)
    {z : ℕ → JointState I κ J} (hz : JointEquilibrium par z) :
    (∀ t, (z t).s = SAggregateDerived.derivedS par.α par.βi (z t).x
                      par.δ (z t).K (outputAt par (z t))) ∧
    (∀ t i, (z t).m i
        = TransitionDividendLabour.dividend
            (fun t => rentAt par (z t) - par.δ)
            (fun t => (z t).x) (fun t => (z t).K) par.μ i t
          + transferAt par (z t) i) ∧
    (∀ t i, hoursAt par (z t) i
        = TransitionDividendLabour.hours (fun t => (z t).w)
            (fun t => (z t).m) par.φ i t) ∧
    (∀ t, (z t).L = TransitionDividendLabour.labourAgg par.μ
                      (fun t => (z t).w) (fun t => (z t).m) par.φ t) ∧
    (∀ t, ∃ c > 0, ∀ i, (z t).κs i = c * par.βi i)
    -- κ ratios derived; level fixed only by 1770's normalisation
    -- primitive. Reuse: 1668 kappa_from_euler_budget_PARTIAL +
    -- kappa_crra_up_to_common_factor (discharge hσ/hκ from tuple
    -- definition), kappa_level_not_identified_NEGATIVE.
-- Difficulty: MEDIUM (composition once 1770 pins fields by formula;
-- HIGH/meaningless if 1770 leaves fields unpinned).

-- 1772, Theorem B (restriction to Stage 1038 / InfEq).
theorem canonical_restricts_to_infEq
    (par : Primitives I κ J) (hpar : par.Valid)
    {z : ℕ → JointState I κ J} (hz : JointEquilibrium par z)
    {s : ℝ} {m κ : I → ℝ}
    (hs : ∀ t, (z t).s = s) (hm : ∀ t, (z t).m = m)
    (hκ : ∀ t, (z t).κs = κ) :
    InfiniteEquilibrium.InfEq par.μ m par.φ κ par.A par.α s par.δ
      par.lam (fun t => (z t).K) (fun t => (z t).L) (fun t => (z t).w)
      (fun t => rentAt par (z t)) (fun t => issueRateAt par (z t) (z (t+1)))
      (fun t i => hoursAt par (z t) i) (fun t => (z t).x)
-- Mirror of NonStationaryEquilibrium.const_iff / const_path.
-- Converse direction (every InfEq lifts to a canonical path with
-- constant coordinates) should be stated and proved in the same
-- stage; together they say InfEq = constant-coordinate restriction.
-- Difficulty: MEDIUM-LOW (field-by-field; hours leg needs the
-- Intra/lopt bridge already used in 1179 stationary_recovers_A1).

-- 1772, Theorem C (restriction to Stages 1117 and 1179).
theorem canonical_restricts_to_owner_and_labour_paths
    (par : Primitives I κ J) (hpar : par.Valid)
    (hβ : ∀ i, par.βi i = par.β)
    {z : ℕ → JointState I κ J} (hz : JointEquilibrium par z)
    (hL : ∀ t, (z t).L
            = LabourCorners.Leq par.μ (fun i => (z 0).m i)
                par.φ par.A par.α (z t).K)
    (hm : ∀ t, (z t).m = (z 0).m) :
    (∀ t, (z t).K
        = OwnerSavingPath.Ko par.μ (fun i => (z 0).m i) par.φ
            par.A par.α par.β par.δ (z 0).K t) ∧
    (∀ t i, hoursAt par (z t) i
        = TransitionDividendLabour.hours (fun t => (z t).w)
            (fun t => (z t).m) par.φ i t)
-- hL and hm are the coincidence conditions. Without them the first
-- conjunct is false in general (Theorem D): canonical output uses
-- dividend labour, Yk uses Leq labour. Reuse: OwnerSavingPath.Ko
-- recursion + saving_share; 1179 hours_path.
-- Difficulty: MEDIUM (induction on t for Ko; hours leg is Theorem A).

-- 1772, Theorem D (NEGATIVE: literal path equality is false).
theorem literal_path_identification_NEGATIVE
    (par : Primitives I κ J) (hpar : par.Valid)
    (hβ1 : par.β < 1) (hδ1 : par.δ < 1)
    {z : ℕ → JointState I κ J} (hz : JointEquilibrium par z)
    (hne : (z 0).K / outputAt par (z 0)
             ≠ (z 1).K / outputAt par (z 1)) :
    ¬ ∃ s : ℝ, ∀ t, (z t).s = s ∧
        (z (t + 1)).K = s * outputAt par (z t) + (1 - par.δ) * (z t).K
-- Proof: OwnerSavingPath.constant_share_negative at t = 0, 1, via
-- 1700 constant_share_not_owner_rule_NEGATIVE (one copy, restated).
-- Companion NEGATIVEs in the same stage, same method:
--  (i) κ level: successor shares do not pin κ level
--      (1668 kappa_level_not_identified_NEGATIVE,
--       1674 successor_does_not_pin_kappa_level_NEGATIVE);
--  (ii) distribution-free s: derivedS depends on the share
--      distribution (1670 derivedS_distribution_dependent_NEGATIVE);
--  (iii) idle corner: positive hours for every type at every date
--      is false (1669 high_dividend_type_not_positive_hours_NEGATIVE,
--      1671 idle_corner_on_transition_NEGATIVE,
--      1179 fixed_labour_overstates).
-- Difficulty: LOW-MEDIUM (all engines exist; restatement at z is new).
```

What 1772 must **not** state: `(z t).K = Ko … t` without `hL/hm`;
`(z t).s = e.s` for a supplied economy `e`; `InfEq …` for the dated
path without `hs/hm/hκ`; hours equality with 1179 at a supplied wage
path distinct from `(z t).w`; `κs = par.βi` as a level claim without
the normalisation primitive (ratios only, Theorem A last conjunct).
Each of these is either false or re-supplies an outcome.

Non-vacuity witness for 1772: the 1771 witness path, checked to satisfy
Theorem A with genuinely dated `s_t` and `m_t`, plus a constant-coordinate
instance satisfying Theorems B–C (stationary tuple, reusing
`TransitionDividendLabour.stationary_recovers_A1` hypotheses), so both
the dated and restriction sides are inhabited.

## 7. Kill criteria (1771/1772 gate checklist)

1771 fails / stays PARTIAL if any of the following holds in the drafted
headline:

1. Existence is kernel-selected only (`s0 ∈ SuccessorViabilityKernel`,
   `Good`/`FeedbackClosure` assumed), finite-horizon only
   (`∀ T, ∃ eq : DeterministicEquilibrium … T` with no infinite path),
   or stated over `par : ComputeEquilibriumParams` with `par.s/par.m/
   par.κ/par.ph` still supplied fields doing work in the conclusion.
2. A dated sequence is supplied: `s_t`, `κ_t`, `m_t`, wage path, return
   path, share path, transfer path `tr`, coefficient path `θ`, or
   selection `sel` appears as a hypothesis rather than a conclusion or
   a rule output from primitives. (1673's `hsid`, 1668's `hκ`, 1179's
   `θ` are the shapes to reject.)
3. Within-period clearing is assumed (`FactorPriceClearing` hypothesis,
   1675 shape) instead of proved (Lemma A), or proved only at supplied
   wage / supplied `θ`.
4. Price coordinate is the unit-cost pin `unitCost par.q par.a` baked
   into `JointEquilibrium` (1707/1708 shape); binding price is Stage
   1773, but 1771 must leave the price leg as clearing, not pin it.
5. Homogeneous-`β` scope, log-utility scope, or `lam = 1` financing
   scope is used in proof but absent from the statement; or grant
   regime `lam < 1` is claimed to fully finance investment (1673
   NEGATIVE refutes it).
6. Witness is stationary-only, or NEGATIVE is a placeholder
   (1707 `¬ ∀ p, p = 1` shape) or a duplicate copy (Section 2).

1772 fails / stays PARTIAL if any of the following holds:

1. Literal equality with 1038/1117/1179 paths is claimed without the
   coincidence conditions `hs/hm/hκ` (Theorem B) or `hL/hm/hβ`
   (Theorem C) in the statement. Theorem D refutes the unconditional
   form; drafting it anyway is drafting a false theorem.
2. Identification hypotheses from 1668–1675 are cited intact
   (`hκ : par.κ = weightsOf par`, `hsid : e.s = saveShare …`,
   `hκid : e.κ = par.βi`, `hclaimQty : clearingQty m = invG`, …)
   instead of discharged from the 1770 tuple definition.
3. `κ` level, distribution-free constant `s`, or everywhere-positive
   hours is claimed (refuted by 1668/1674, 1670, 1669/1671 NEGATIVEs).
4. Legs about different tuples are conjoined and labelled
   identification (1700 shape, honestly labelled PARTIAL there;
   relabelling it in 1772 without Theorems A–D is the failure mode).
5. 1028's `productive_ownership` or 1709/1710 restatements are cited
   as dated legs without dated restatement of each component used.

## 8. Difficulty summary and sequencing consequence

| Item | Difficulty | Reason |
|---|---|---|
| 1771 Lemma A (within-period clearing at dividend income) | **High** | Genuinely new fixed-point argument; idle corners; positivity lower bound; compute variant harder |
| 1771 Theorem B/C (recursion existence, homogeneous / heterogeneous) | Medium-high given Lemma A | Explicit successor; invariance and `s_t` domain are the work; successor simplex/floor reused from 1674 |
| 1771 Theorem D (kernel lift) | Low | 1708 composition; PARTIAL label is the point |
| 1772 Theorem A (formula identification) | Medium | Composition, conditional on 1770 pinning fields by formula |
| 1772 Theorems B/C (restrictions) | Medium / medium-low | `const_iff` precedent; `Ko` induction; coincidence conditions explicit |
| 1772 Theorem D + companion NEGATIVEs | Low-medium | Engines exist (`constant_share_negative`, κ scale, `derivedS` distribution, idle corner); canonical restatement is new |
| Literal 1038 = 1117 = 1179 path equality | **Impossible** | Refuted by Theorem D and the `Leq`-vs-dividend-labour mismatch; roadmap wording must be replaced by Theorems A–D |

Sequencing consequence for the roadmap: 1771's Lemma A is on the
critical path for everything downstream (1773 price-in-tuple, 1776
ballot/retained maintenance, 1778 stability all quantify over the
canonical path), and it is a single-lemma bottleneck that parallel
drafting cannot split. Overlap audits for 1773–1778 can proceed in
parallel as planned, but no downstream stage can close before Lemma A
and Theorem B/C land with the kill criteria above enforced. If Lemma A
proves intractable at full generality (compute-augmented, binding
price), the honest fallback is to scope 1771 to the goods/labour/
ownership core exactly as Theorems B/C state, carry compute/governance/
ESC as the labelled conditional lift (Theorem D), and let 1773/1776/
1777 discharge those coordinates — not to weaken Lemma A by supplying
`θ`, `w`, or the clearing tuple.
