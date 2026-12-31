import Mathlib

/-!
# Common economic ontology

A typed base layer for assets, ownership rights, financial claims, valuation,
resource flows and institutional coordinates. Distinct economic objects are
kept distinct; legacy equilibrium systems are to be recovered by representation
maps proved in subsequent modules.
-/

noncomputable section
open scoped BigOperators

namespace CommonEconomicOntology

/-- Physical stock of each asset class at each dated node. -/
structure AssetStocks (Asset Date : Type*) where
  quantity : Asset → Date → ℝ

/-- Ownership positions are indexed by holder, underlying object, right class
and date. The object may be a productive asset or an issuer. -/
structure OwnershipRegister (Holder Object Right Date : Type*) where
  position : Holder → Object → Right → Date → ℝ

/-- Aggregate registered quantity of one right over one object at one date. -/
def registeredTotal {Holder Object Right Date : Type*}
    [Fintype Holder] (r : OwnershipRegister Holder Object Right Date)
    (o : Object) (k : Right) (t : Date) : ℝ :=
  ∑ h, r.position h o k t

/-- Normalised ownership coordinate. Its denominator is the aggregate
quantity of the same registered right, not a capital or valuation measure. -/
def ownershipShare {Holder Object Right Date : Type*}
    [Fintype Holder] (r : OwnershipRegister Holder Object Right Date)
    (o : Object) (k : Right) (t : Date) (h : Holder) : ℝ :=
  r.position h o k t / registeredTotal r o k t

/-- A financial claim has an issuer, an underlying asset and a specified
underlying right. It is not identified with that asset or right. -/
structure ClaimStructure (Claim Issuer Asset Right : Type*) where
  issuer : Claim → Issuer
  underlyingAsset : Claim → Asset
  underlyingRight : Claim → Right

/-- Outstanding quantity of each claim at each dated node. -/
structure ClaimStocks (Claim Date : Type*) where
  quantity : Claim → Date → ℝ

/-- Unit prices are indexed by claim, numeraire and date. -/
structure ClaimValuation (Claim Numeraire Date : Type*) where
  unitPrice : Claim → Numeraire → Date → ℝ

/-- Market value is derived from claim quantity and unit price.
The quantity and price remain separate coordinates. -/
def claimMarketValue {Claim Numeraire Date : Type*}
    (q : ClaimStocks Claim Date) (p : ClaimValuation Claim Numeraire Date)
    (c : Claim) (u : Numeraire) (t : Date) : ℝ :=
  p.unitPrice c u t * q.quantity c t

/-- A resource-flow account records supply and demand separately for each
market, traded object and dated node. -/
structure ResourceFlows (Market Item Date : Type*) where
  supply : Market → Item → Date → ℝ
  demand : Market → Item → Date → ℝ

/-- Typed market-conservation residual. -/
def conservationResidual {Market Item Date : Type*}
    (f : ResourceFlows Market Item Date)
    (m : Market) (x : Item) (t : Date) : ℝ :=
  f.supply m x t - f.demand m x t

/-- Market clearing is the zero-residual specialisation of conservation. -/
theorem market_clearing_iff_zero_residual
    {Market Item Date : Type*}
    (f : ResourceFlows Market Item Date) (m : Market) (x : Item) (t : Date) :
    f.supply m x t = f.demand m x t ↔
      conservationResidual f m x t = 0 := by
  simp [conservationResidual, sub_eq_zero]

/-- Institutional coordinates are kept independent of economic quantities.
A concrete model supplies its own institution and rule types. -/
structure InstitutionalCoordinates (Institution Date : Type*) where
  state : Institution → Date → ℝ

/-- The canonical ontology state bundles typed coordinates without asserting
that any two of them are numerically equal. -/
structure EconomicState
    (Holder Asset Right Claim Issuer Good Market Numeraire Institution Date : Type*) where
  assets : AssetStocks Asset Date
  ownership : OwnershipRegister Holder Asset Right Date
  claims : ClaimStocks Claim Date
  claimStructure : ClaimStructure Claim Issuer Asset Right
  valuation : ClaimValuation Claim Numeraire Date
  goodsFlows : ResourceFlows Market Good Date
  claimFlows : ResourceFlows Market Claim Date
  institutions : InstitutionalCoordinates Institution Date

/-- If registered ownership totals equal a physical-capital measure, the
common ownership coordinate is exactly the physical-capital share. -/
theorem ownershipShare_physical_projection
    {Holder Object Right Date : Type*} [Fintype Holder]
    (r : OwnershipRegister Holder Object Right Date)
    (o : Object) (k : Right) (t : Date) (h : Holder)
    (K : ℝ) (hTotal : registeredTotal r o k t = K) :
    ownershipShare r o k t h = r.position h o k t / K := by
  simp [ownershipShare, hTotal]

/-- If registered ownership totals equal an independently defined claims
base, the same register projects to that claims-based coordinate. -/
theorem ownershipShare_claims_projection
    {Holder Object Right Date : Type*} [Fintype Holder]
    (r : OwnershipRegister Holder Object Right Date)
    (o : Object) (k : Right) (t : Date) (h : Holder)
    (V : ℝ) (hTotal : registeredTotal r o k t = V) :
    ownershipShare r o k t h = r.position h o k t / V := by
  simp [ownershipShare, hTotal]

/-- Asset quantity is not claim market value: this identity merely exposes
the separate price and quantity coordinates used to compute value. -/
theorem claim_value_factorisation
    {Claim Numeraire Date : Type*}
    (q : ClaimStocks Claim Date) (p : ClaimValuation Claim Numeraire Date)
    (c : Claim) (u : Numeraire) (t : Date) :
    claimMarketValue q p c u t = p.unitPrice c u t * q.quantity c t := rfl


/-! ## Ownership normalisation

The canonical ownership coordinate is a genuine share vector only when the
registered total is strictly positive. Non-negativity and unit aggregation
are therefore stated with their exact hypotheses, rather than built into the
definition or assumed globally.
-/

/-- A non-negative registered position has a non-negative normalised share
whenever the aggregate registered quantity is positive. -/
theorem ownershipShare_nonneg
    {Holder Object Right Date : Type*} [Fintype Holder]
    (r : OwnershipRegister Holder Object Right Date)
    (o : Object) (k : Right) (t : Date) (h : Holder)
    (hPosition : 0 ≤ r.position h o k t)
    (hTotal : 0 < registeredTotal r o k t) :
    0 ≤ ownershipShare r o k t h := by
  exact div_nonneg hPosition (le_of_lt hTotal)

/-- The canonical ownership shares sum to one whenever the registered total
is positive. This is the normalisation theorem underlying both physical and
claims-based projections. -/
theorem ownershipShare_sum_eq_one
    {Holder Object Right Date : Type*} [Fintype Holder]
    (r : OwnershipRegister Holder Object Right Date)
    (o : Object) (k : Right) (t : Date)
    (hTotal : 0 < registeredTotal r o k t) :
    (∑ h, ownershipShare r o k t h) = 1 := by
  calc
    (∑ h, ownershipShare r o k t h)
        = (∑ h, r.position h o k t) / registeredTotal r o k t := by
            simp [ownershipShare]
    _ = 1 := by
      rw [registeredTotal]
      exact div_self (ne_of_gt hTotal)

/-- Physical-capital projection preserves non-negativity when both the
registered positions and the physical-capital denominator are non-negative
and strictly positive, respectively. -/
theorem ownershipShare_physical_nonneg
    {Holder Object Right Date : Type*} [Fintype Holder]
    (r : OwnershipRegister Holder Object Right Date)
    (o : Object) (k : Right) (t : Date) (h : Holder)
    (K : ℝ) (hTotal : registeredTotal r o k t = K)
    (hPosition : 0 ≤ r.position h o k t) (hK : 0 < K) :
    0 ≤ r.position h o k t / K := by
  exact div_nonneg hPosition (le_of_lt hK)

/-- Claims-base projection preserves non-negativity independently of the
physical-capital coordinate. -/
theorem ownershipShare_claims_nonneg
    {Holder Object Right Date : Type*} [Fintype Holder]
    (r : OwnershipRegister Holder Object Right Date)
    (o : Object) (k : Right) (t : Date) (h : Holder)
    (V : ℝ) (hTotal : registeredTotal r o k t = V)
    (hPosition : 0 ≤ r.position h o k t) (hV : 0 < V) :
    0 ≤ r.position h o k t / V := by
  exact div_nonneg hPosition (le_of_lt hV)

end CommonEconomicOntology
