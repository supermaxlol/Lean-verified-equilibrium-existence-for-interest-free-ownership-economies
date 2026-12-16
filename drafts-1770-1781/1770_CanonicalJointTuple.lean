/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ConstrainedShares

/-!
# Canonical joint tuple (Stage 1770)

Separate draft in `drafts-1770-residual-closure/`; not integrated
into the formal library, not published, no push. This is the first
stage of the residual-closure plan in `ROADMAP_1770_PLUS.md`,
following `RESIDUAL_FEASIBILITY_AUDIT.md`: define once a canonical
dated joint state, a primitives record, and a joint equilibrium
predicate, so that every later stage (1771--1781) is a theorem
about this one object instead of a bridge joining unidentified
tuples. Kill criterion throughout: if closing a residual needs a
new supplied *outcome* field, it is not closed.

**Field discipline (the point of this stage).** `Primitives`
contains only supplied primitives: patience weights, endowments,
technology, depreciation, institutional rule *parameters*
(issuance mix `lam`, retained share, contestability floor rule),
the `κ` normalisation level, the shock path, entry costs and
sector technology. It contains no saving share, no saving
fractions, no non-labour income, no price, wage, ownership-claim
price, successor share, ballot weight, retained amount, floor
outcome, ESC balance, sector allocation or active set. All of
those are coordinates of `JointState`, constrained -- not
supplied -- by `JointEquilibrium`. The `PrimitiveField` /
`OutcomeField` enumerations and `FIELD_AUDIT_1770.md` record the
audit: 13 primitive fields, 22 outcome fields, each list
exhaustive and duplicate-free, every primitive field classified
supplied and every outcome field classified derived-constrained.
That no outcome field occurs in `Primitives` is a property of the
structure definition itself, checked by inspection against the
enumeration; Lean has no theorem form for "this structure has no
further fields", and none is pretended here.

**What the predicate does and does not do.** `JointEquilibrium`
imposes, at every date, simplex shares, `κ` proportional to
patience at the supplied normalisation level, aggregate saving
share and non-labour income as dated outputs, household budgets,
production, cash-profit split into dividends and retained
earnings at the rule share, goods clearing, ownership-claim
issuance clearing at price `ph`, normalised positive goods
prices, ballot weights equal to ownership shares, the floor
coordinate maintained at the rule level with a contestability
cap on shares, ESC assets equal to capital and ESC balance,
sector allocations summing to capital, and an endogenous active
set by entry cost against claim-price-valued sector technology;
and, between dates, capital accumulation and an ownership
successor mixing the Stage 909 saving step with equalising
issuance at rate `1 - lam`; plus viability (positive capital
forever) and a boundedness transversality condition. It does
**not** yet impose household or firm optimality, Euler equations,
envelope conditions, or existence: deriving `κ`, prices and the
path from optimality is Stages 1771--1774, and until then this
predicate is an accounting/successor/price/ballot/ESC/active-set
constraint system, honestly labelled PARTIAL as economics. In
particular the Stage 1028 ten components are **not** restated
dated on this tuple here; that identification is the obstruction
recorded for 1771--1772, not a claim of this stage.

**Results.** `field_audit`: the field classification counts,
exhaustiveness and duplicate-freedom. `equilibrium_derived_coordinates`:
at any joint equilibrium the dated saving share, non-labour
income, ballot weights, floor, ESC balance and `κ` normalisation
are the constrained outputs stated above, at every date.
`kappa_ratio_derived`: ratios of dated saving fractions equal
ratios of patience weights -- ratios are derived, the level is
the supplied normalisation. `witness_equilibrium`: a one-agent,
one-good, one-sector constant path is a joint equilibrium for
every positive scale, so the predicate is non-vacuous.

**Built on.** Stage 909 `ConstrainedShares.saveStep` (ownership
successor and the scale NEGATIVE). No separate draft is imported;
Stages 1677--1679 (κ scale fibre and normalisation), 1749
(residual list) and 1656 (PARTIAL compute-regime tuple) are the
audit context this definition answers, not dependencies.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Patience, endowments, technology, depreciation, rule parameters (`lam`, retained share, floor rule), `κ` normalisation level, shocks, entry costs, sector technology | Supplied (`Primitives`, 13 fields) |
| Capital, shares, dated `s`/`κ`/`m`, prices, wage, `ph`, retained, floor outcome, ballot, ESC balances, sector allocations, active set, consumption, hours, output, investment, dividends | State coordinates (22 fields), constrained by `JointEquilibrium`; not supplied |
| Ratios of `κ`; ballot = shares; ESC balance; dated `s`/`m` formulas | Derived from the predicate, every date |
| Existence of an equilibrium path for general primitives; optimality/Euler derivation of `κ` and prices; Stage 1028 ten components dated on this tuple | Not claimed; Stages 1771--1774 |
| Uniqueness of the equilibrium path; `κ` level from successor shares | False in general; NEGATIVE below |

**NEGATIVE.** `kappa_level_not_identified_NEGATIVE`: distinct
positive patience profiles `(1, 2)` and `(2, 4)` give the
identical Stage 909 saving step at equal shares, so successor
shares cannot pin the `κ` level -- the normalisation primitive
is load-bearing, permanently. `equilibrium_not_unique_NEGATIVE`:
the same witness primitives admit joint equilibria at two
different capital scales, so no uniqueness claim is available
without further named conditions (Stage 1775).
`predicate_not_vacuous_or_universal`: the predicate has a
witness and also rejects a state whose ballot weights differ
from its shares.

**Non-vacuity.** `witness_concrete`: the scale-one witness path,
with every coordinate computed.

**Status: PARTIAL (definition stage).** The canonical tuple and
its field discipline are defined and audited, the predicate is
non-vacuous and non-universal, and the two NEGATIVE boundaries
are proved at this tuple. Existence for general primitives,
optimality derivation, and identification with the 1028/1038/
1117/1179 paths are not proved and not claimed.
-/

namespace CanonicalJointTuple

/-- Supplied primitives only. No outcome coordinate occurs here:
no saving share or fractions, income, price, wage, claim price,
successor share, ballot, retained amount, floor outcome, ESC
balance, sector allocation or active set. Rule *parameters*
(`lam`, `retainedShare`, `floorRule`) and the `κ` normalisation
level are primitives; their outcomes are state coordinates. -/
structure Primitives (I J : Type*) where
  /-- Patience weights (preferences). -/
  beta : I → ℝ
  /-- Exogenous endowment income. -/
  endowment : I → ℝ
  /-- Productive-capital technology coefficient. -/
  techA : ℝ
  /-- Compute-capital technology coefficient. -/
  techAc : ℝ
  /-- Productive depreciation rate. -/
  delta : ℝ
  /-- Compute depreciation rate. -/
  deltaC : ℝ
  /-- Issuance rule parameter: weight on the saving step in the
  ownership successor; `1 - lam` is the equalising component. -/
  lam : ℝ
  /-- Retained-earnings rule parameter: share of cash profit
  retained rather than paid as dividends. -/
  retainedShare : ℝ
  /-- Contestability floor rule parameter. -/
  floorRule : ℝ
  /-- Normalisation level for dated saving fractions `κ`. The
  level is supplied because successor shares determine `κ` only
  up to scale (NEGATIVE below). -/
  kappaNorm : ℝ
  /-- Dated exogenous productivity shock. -/
  shock : ℕ → ℝ
  /-- Firm entry costs, by sector. -/
  entryCost : J → ℝ
  /-- Sector technology coefficients. -/
  sectorTech : J → ℝ

/-- Validity of primitives: sign and range conditions only. No
equilibrium outcome is assumed here. -/
def Primitives.Valid {I J : Type*} (par : Primitives I J) : Prop :=
  (∀ i, 0 < par.beta i) ∧ (∀ i, 0 ≤ par.endowment i) ∧
    0 ≤ par.techA ∧ 0 ≤ par.techAc ∧
    0 ≤ par.delta ∧ par.delta ≤ 1 ∧
    0 ≤ par.deltaC ∧ par.deltaC ≤ 1 ∧
    0 ≤ par.lam ∧ par.lam ≤ 1 ∧
    0 ≤ par.retainedShare ∧ par.retainedShare ≤ 1 ∧
    0 ≤ par.floorRule ∧ par.floorRule ≤ 1 ∧
    0 < par.kappaNorm ∧ par.kappaNorm ≤ 1 ∧
    (∀ t, 0 < par.shock t) ∧
    (∀ j, 0 ≤ par.entryCost j) ∧ (∀ j, 0 ≤ par.sectorTech j)

/-- Canonical dated joint state. Every field is an outcome
coordinate, constrained by `JointEquilibrium`, never supplied
through `Primitives`. -/
structure JointState (I G J : Type*) where
  /-- Productive capital. -/
  K : ℝ
  /-- Compute capital. -/
  Kc : ℝ
  /-- Ownership shares. -/
  x : I → ℝ
  /-- Dated aggregate saving share (output). -/
  s : ℝ
  /-- Dated saving fractions (output). -/
  kappaS : I → ℝ
  /-- Dated non-labour income (output). -/
  m : I → ℝ
  /-- Goods prices, including any binding scarcity price. -/
  p : G → ℝ
  /-- Wage. -/
  w : ℝ
  /-- Ownership-claim price. -/
  ph : ℝ
  /-- Retained-earnings amount. -/
  retained : ℝ
  /-- Contestability floor outcome. -/
  floor : ℝ
  /-- Governance ballot weights. -/
  ballot : I → ℝ
  /-- ESC book assets. -/
  escAssets : ℝ
  /-- ESC book liabilities. -/
  escLiabilities : ℝ
  /-- Sector capital allocations. -/
  sector : J → ℝ
  /-- Endogenous active set. -/
  active : J → Bool
  /-- Consumption. -/
  c : I → ℝ
  /-- Labour hours. -/
  hours : I → ℝ
  /-- Output. -/
  Y : ℝ
  /-- Gross investment in productive capital. -/
  invK : ℝ
  /-- Gross investment in compute capital. -/
  invC : ℝ
  /-- Dividends paid. -/
  div : ℝ

/-- Date-`t` equilibrium constraints on one state. Accounting,
price, ballot, ESC and active-set discipline; household/firm
optimality is deliberately not imposed at this stage. -/
structure DateEquilibrium {I G J : Type*} [Fintype I] [Fintype G]
    [Fintype J] (par : Primitives I J) (t : ℕ)
    (z : JointState I G J) : Prop where
  K_nonneg : 0 ≤ z.K
  Kc_nonneg : 0 ≤ z.Kc
  x_nonneg : ∀ i, 0 ≤ z.x i
  x_sum : ∑ i, z.x i = 1
  kappa_nonneg : ∀ i, 0 ≤ z.kappaS i
  /-- Dated saving fractions are proportional to patience; the
  proportionality level is fixed only by the normalisation. -/
  kappa_proportional :
    ∃ c : ℝ, 0 < c ∧ ∀ i, z.kappaS i = c * par.beta i
  kappa_sum : ∑ i, z.kappaS i = par.kappaNorm
  /-- Aggregate saving share is a dated output. -/
  s_eq : z.s = ∑ i, z.kappaS i * z.x i
  /-- Non-labour income is a dated output: dividends by share
  plus endowment. -/
  m_eq : ∀ i, z.m i = z.div * z.x i + par.endowment i
  c_eq : ∀ i, z.c i = (1 - z.kappaS i) * (z.m i + z.w * z.hours i)
  hours_mem : ∀ i, 0 ≤ z.hours i ∧ z.hours i ≤ 1
  production : z.Y = par.shock t * (par.techA * z.K + par.techAc * z.Kc)
  /-- Cash profit split: dividends plus retained earnings. -/
  profit_split :
    z.div + z.retained = z.Y - z.w * ∑ i, z.hours i
  retained_eq :
    z.retained
      = par.retainedShare * (z.Y - z.w * ∑ i, z.hours i)
  goods_clearing :
    (∑ i, z.c i) + z.invK + z.invC
      = z.Y + ∑ i, par.endowment i
  /-- Claim-market clearing: value of new claims issued equals
  household saving routed to issuance. `ph` is thereby a
  clearing output, not a parameter. -/
  issuance_clearing :
    z.ph * (z.invK + z.invC)
      = ∑ i, z.kappaS i * (z.m i + z.w * z.hours i)
  price_pos : ∀ g, 0 < z.p g
  price_sum : ∑ g, z.p g = 1
  wage_nonneg : 0 ≤ z.w
  ph_pos : 0 < z.ph
  /-- Ballot weights are the derived ownership shares. -/
  ballot_eq : z.ballot = z.x
  /-- Floor outcome maintained at the rule level. -/
  floor_eq : z.floor = par.floorRule
  contestability : ∀ i, z.x i ≤ 1 - z.floor
  esc_assets_eq : z.escAssets = z.K + z.Kc
  esc_balanced : z.escLiabilities = z.escAssets
  sector_nonneg : ∀ j, 0 ≤ z.sector j
  sector_sum : ∑ j, z.sector j = z.K
  /-- Endogenous active set: active exactly when entry cost is
  covered by claim-price-valued sector technology. -/
  active_iff :
    ∀ j, z.active j = true
      ↔ par.entryCost j ≤ z.ph * par.sectorTech j

/-- Successor constraints between consecutive dated states:
capital accumulation and the ownership successor mixing the
Stage 909 saving step with equalising issuance. -/
structure SuccessorEquilibrium {I G J : Type*} [Fintype I]
    (par : Primitives I J) (z z' : JointState I G J) : Prop where
  K_succ : z'.K = (1 - par.delta) * z.K + z.invK
  Kc_succ : z'.Kc = (1 - par.deltaC) * z.Kc + z.invC
  x_succ :
    z'.x = fun i =>
      par.lam * ConstrainedShares.saveStep z.kappaS z.x i
        + (1 - par.lam) / (Fintype.card I : ℝ)

/-- The canonical joint equilibrium predicate on a dated path.
Existence for general primitives is not asserted here. -/
structure JointEquilibrium {I G J : Type*} [Fintype I] [Fintype G]
    [Fintype J] (par : Primitives I J)
    (z : ℕ → JointState I G J) : Prop where
  valid : par.Valid
  date : ∀ t, DateEquilibrium par t (z t)
  successor : ∀ t, SuccessorEquilibrium par (z t) (z (t + 1))
  viable : ∀ t, 0 < (z t).K ∧ 0 < (z t).Kc
  transversal :
    ∃ B : ℝ, ∀ t, (z t).K ≤ B ∧ (z t).Kc ≤ B

/-! ## Field audit -/

/-- Classification of a field of the canonical tuple. -/
inductive FieldClass where
  | suppliedPrimitive
  | derivedConstrained
deriving DecidableEq, Repr

/-- One constructor per field of `Primitives`, in order. -/
inductive PrimitiveField where
  | beta
  | endowment
  | techA
  | techAc
  | delta
  | deltaC
  | lam
  | retainedShare
  | floorRule
  | kappaNorm
  | shock
  | entryCost
  | sectorTech
deriving DecidableEq, Repr

/-- One constructor per field of `JointState`, in order. -/
inductive OutcomeField where
  | K
  | Kc
  | x
  | s
  | kappaS
  | m
  | p
  | w
  | ph
  | retained
  | floor
  | ballot
  | escAssets
  | escLiabilities
  | sector
  | active
  | c
  | hours
  | Y
  | invK
  | invC
  | div
deriving DecidableEq, Repr

/-- All primitive fields, in structure order. -/
def allPrimitiveFields : List PrimitiveField :=
  [.beta, .endowment, .techA, .techAc, .delta, .deltaC, .lam,
    .retainedShare, .floorRule, .kappaNorm, .shock, .entryCost,
    .sectorTech]

/-- All outcome fields, in structure order. -/
def allOutcomeFields : List OutcomeField :=
  [.K, .Kc, .x, .s, .kappaS, .m, .p, .w, .ph, .retained, .floor,
    .ballot, .escAssets, .escLiabilities, .sector, .active, .c,
    .hours, .Y, .invK, .invC, .div]

/-- Every primitive field is supplied. -/
def classifyPrimitive (_f : PrimitiveField) : FieldClass :=
  .suppliedPrimitive

/-- Every outcome field is a constrained state coordinate. -/
def classifyOutcome (_f : OutcomeField) : FieldClass :=
  .derivedConstrained

/-- **Field audit.** 13 supplied primitive fields and 22 derived
outcome fields; both enumerations exhaustive and duplicate-free;
no outcome field is classified supplied and no primitive field
is classified derived. The absence of outcome fields from the
`Primitives` structure itself is by its definition above,
audited field-by-field in `FIELD_AUDIT_1770.md`. -/
theorem field_audit :
    allPrimitiveFields.length = 13 ∧
      allOutcomeFields.length = 22 ∧
      allPrimitiveFields.Nodup ∧ allOutcomeFields.Nodup ∧
      (∀ f : PrimitiveField, f ∈ allPrimitiveFields) ∧
      (∀ f : OutcomeField, f ∈ allOutcomeFields) ∧
      (∀ f : PrimitiveField,
        classifyPrimitive f = .suppliedPrimitive) ∧
      (∀ f : OutcomeField,
        classifyOutcome f = .derivedConstrained) ∧
      (∀ f : OutcomeField,
        classifyOutcome f ≠ .suppliedPrimitive) := by
  refine ⟨by decide, by decide, by decide, by decide,
    fun f => by cases f <;> decide,
    fun f => by cases f <;> decide,
    fun _ => rfl, fun _ => rfl, fun f => by cases f <;> decide⟩

/-! ## Derived coordinates at an equilibrium -/

/-- **Derived coordinates.** At any joint equilibrium, at every
date: dated `s` and `m` are the stated outputs, ballot weights
equal ownership shares, the floor outcome is maintained at the
rule level, ESC books balance against capital, and `κ` sits at
the supplied normalisation level. -/
theorem equilibrium_derived_coordinates {I G J : Type*}
    [Fintype I] [Fintype G] [Fintype J] {par : Primitives I J}
    {z : ℕ → JointState I G J} (h : JointEquilibrium par z) :
    ∀ t, (z t).s = ∑ i, (z t).kappaS i * (z t).x i ∧
      (∀ i, (z t).m i = (z t).div * (z t).x i + par.endowment i) ∧
      (z t).ballot = (z t).x ∧
      (z t).floor = par.floorRule ∧
      (z t).escLiabilities = (z t).K + (z t).Kc ∧
      ∑ i, (z t).kappaS i = par.kappaNorm := by
  intro t
  have hd := h.date t
  exact ⟨hd.s_eq, hd.m_eq, hd.ballot_eq, hd.floor_eq,
    by rw [hd.esc_balanced, hd.esc_assets_eq], hd.kappa_sum⟩

/-- **Ratios of `κ` are derived.** At any date of a joint
equilibrium, the ratio of two dated saving fractions equals the
ratio of patience weights. Only the common level is supplied,
through `kappaNorm`. -/
theorem kappa_ratio_derived {I G J : Type*} [Fintype I]
    [Fintype G] [Fintype J] {par : Primitives I J}
    {z : ℕ → JointState I G J} (h : JointEquilibrium par z)
    (t : ℕ) {i j : I} (hj : par.beta j ≠ 0) :
    (z t).kappaS i / (z t).kappaS j = par.beta i / par.beta j := by
  obtain ⟨c, hc, hκ⟩ := (h.date t).kappa_proportional
  rw [hκ i, hκ j]
  field_simp

/-! ## Witness: non-vacuity and multiplicity -/

/-- One-agent, one-sector witness primitives. -/
noncomputable def witnessPrimitives : Primitives (Fin 1) (Fin 1) where
  beta := fun _ => 1
  endowment := fun _ => 0
  techA := 2
  techAc := 0
  delta := 1 / 2
  deltaC := 1 / 2
  lam := 1 / 2
  retainedShare := 1 / 3
  floorRule := 0
  kappaNorm := 1 / 3
  shock := fun _ => 1
  entryCost := fun _ => 0
  sectorTech := fun _ => 1

/-- Constant witness state at capital scale `a`. Output `2a`,
wage `a/2`, cash profit `3a/2` split retained `a/2` and
dividends `a`, consumption `a`, gross investment `a/2 + a/2`
exactly replacing depreciation, claim price `1/2`. -/
noncomputable def witnessState (a : ℝ) : JointState (Fin 1) (Fin 1) (Fin 1) where
  K := a
  Kc := a
  x := fun _ => 1
  s := 1 / 3
  kappaS := fun _ => 1 / 3
  m := fun _ => a
  p := fun _ => 1
  w := a / 2
  ph := 1 / 2
  retained := a / 2
  floor := 0
  ballot := fun _ => 1
  escAssets := 2 * a
  escLiabilities := 2 * a
  sector := fun _ => a
  active := fun _ => true
  c := fun _ => a
  hours := fun _ => 1
  Y := 2 * a
  invK := a / 2
  invC := a / 2
  div := a

theorem witnessPrimitives_valid : witnessPrimitives.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [witnessPrimitives] <;> norm_num

theorem witness_date {a : ℝ} (ha : 0 < a) (t : ℕ) :
    DateEquilibrium witnessPrimitives t (witnessState a) := by
  refine ⟨by simp [witnessState, le_of_lt ha],
    by simp [witnessState, le_of_lt ha], ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [witnessState, witnessPrimitives] <;> norm_num <;>
    linarith [ha]

theorem witness_successor (a : ℝ) :
    SuccessorEquilibrium witnessPrimitives (witnessState a)
      (witnessState a) := by
  refine ⟨by simp [witnessState, witnessPrimitives]; ring,
    by simp [witnessState, witnessPrimitives]; ring, ?_⟩
  funext i
  fin_cases i
  simp [witnessState, witnessPrimitives,
    ConstrainedShares.saveStep]

/-- **Non-vacuity.** For every positive scale `a`, the constant
witness path is a joint equilibrium at the witness primitives.
Existence for general primitives is not claimed. -/
theorem witness_equilibrium {a : ℝ} (ha : 0 < a) :
    JointEquilibrium witnessPrimitives
      (fun _ => witnessState a) where
  valid := witnessPrimitives_valid
  date := fun t => witness_date ha t
  successor := fun _ => witness_successor a
  viable := fun _ => ⟨by simp [witnessState, ha],
    by simp [witnessState, ha]⟩
  transversal := ⟨a, fun _ => ⟨by simp [witnessState],
    by simp [witnessState]⟩⟩

/-- **Non-vacuity witness, computed.** Scale one: capital `1`,
output `2`, dated saving share and fraction `1/3`, claim price
`1/2`, ballot equal to the sole share. -/
theorem witness_concrete :
    JointEquilibrium witnessPrimitives
        (fun _ => witnessState 1) ∧
      (witnessState 1).K = 1 ∧ (witnessState 1).Y = 2 ∧
      (witnessState 1).s = 1 / 3 ∧ (witnessState 1).ph = 1 / 2 ∧
      (witnessState 1).ballot = (witnessState 1).x := by
  exact ⟨witness_equilibrium one_pos, rfl, by simp [witnessState], rfl, rfl,
    rfl⟩

/-! ## NEGATIVE boundaries -/

/-- **NEGATIVE: `κ` level not identified by successor shares.**
Distinct positive patience profiles `(1, 2)` and `(2, 4)` give
the identical Stage 909 saving step at equal shares. The
normalisation primitive in `Primitives` is therefore
load-bearing; no later stage may claim the level is derived
from shares alone. -/
theorem kappa_level_not_identified_NEGATIVE :
    (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 2)
        ≠ (fun i : Fin 2 => if i = 0 then 2 else 4) ∧
      ConstrainedShares.saveStep
          (fun i : Fin 2 => if i = 0 then 1 else 2)
          (fun _ => 1 / 2)
        = ConstrainedShares.saveStep
            (fun i : Fin 2 => if i = 0 then 2 else 4)
            (fun _ => 1 / 2) := by
  refine ⟨fun h => by
    have h0 := congrFun h 0
    norm_num at h0, ?_⟩
  funext i
  fin_cases i <;>
    simp [ConstrainedShares.saveStep,
      Finset.sum_fin_eq_sum_range, Finset.sum_range_succ] <;>
    norm_num

/-- **NEGATIVE: equilibrium not unique at fixed primitives.**
The witness primitives admit joint equilibria at capital scales
`1` and `2`. Uniqueness needs further named conditions
(Stage 1775); it is not a property of the tuple. -/
theorem equilibrium_not_unique_NEGATIVE :
    ∃ z z' : ℕ → JointState (Fin 1) (Fin 1) (Fin 1),
      JointEquilibrium witnessPrimitives z ∧
        JointEquilibrium witnessPrimitives z' ∧ z ≠ z' := by
  refine ⟨fun _ => witnessState 1, fun _ => witnessState 2,
    witness_equilibrium one_pos,
    witness_equilibrium (by norm_num), ?_⟩
  intro h
  have hK := congrArg (fun z => (z 0).K) h
  simp [witnessState] at hK

/-- **The predicate is neither vacuous nor universal.** It has
the witness equilibrium, and it rejects the witness state with
ballot weights replaced by zero, since ballot must equal
shares. -/
theorem predicate_not_vacuous_or_universal :
    (∃ z : ℕ → JointState (Fin 1) (Fin 1) (Fin 1),
      JointEquilibrium witnessPrimitives z) ∧
      ¬ DateEquilibrium witnessPrimitives 0
        { witnessState 1 with ballot := fun _ => 0 } := by
  refine ⟨⟨fun _ => witnessState 1, witness_equilibrium one_pos⟩,
    ?_⟩
  intro h
  have hb := congrFun h.ballot_eq 0
  simp [witnessState] at hb

/-- **Headline (PARTIAL, definition stage).** Field audit,
derived coordinates at any equilibrium, a non-vacuous witness,
and the two NEGATIVE boundaries, at the one canonical tuple.
Existence for general primitives and optimality derivation are
not part of this headline. -/
theorem canonical_joint_tuple_PARTIAL :
    (allPrimitiveFields.length = 13 ∧
      allOutcomeFields.length = 22) ∧
      (∀ z : ℕ → JointState (Fin 1) (Fin 1) (Fin 1),
        JointEquilibrium witnessPrimitives z →
          ∀ t, (z t).ballot = (z t).x ∧
            ∑ i, (z t).kappaS i = witnessPrimitives.kappaNorm) ∧
      (∃ z : ℕ → JointState (Fin 1) (Fin 1) (Fin 1),
        JointEquilibrium witnessPrimitives z) ∧
      (∃ z z' : ℕ → JointState (Fin 1) (Fin 1) (Fin 1),
        JointEquilibrium witnessPrimitives z ∧
          JointEquilibrium witnessPrimitives z' ∧ z ≠ z') := by
  refine ⟨⟨field_audit.1, field_audit.2.1⟩, ?_,
    ⟨fun _ => witnessState 1, witness_equilibrium one_pos⟩,
    equilibrium_not_unique_NEGATIVE⟩
  intro z hz t
  have hd := equilibrium_derived_coordinates hz t
  exact ⟨hd.2.2.1, hd.2.2.2.2.2⟩

end CanonicalJointTuple

#print axioms CanonicalJointTuple.field_audit
#print axioms CanonicalJointTuple.equilibrium_derived_coordinates
#print axioms CanonicalJointTuple.kappa_ratio_derived
#print axioms CanonicalJointTuple.witness_equilibrium
#print axioms CanonicalJointTuple.witness_concrete
#print axioms CanonicalJointTuple.kappa_level_not_identified_NEGATIVE
#print axioms CanonicalJointTuple.equilibrium_not_unique_NEGATIVE
#print axioms CanonicalJointTuple.predicate_not_vacuous_or_universal
#print axioms CanonicalJointTuple.canonical_joint_tuple_PARTIAL
