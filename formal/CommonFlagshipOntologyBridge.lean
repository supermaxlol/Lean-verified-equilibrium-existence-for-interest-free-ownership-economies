import CoreUnifiedFlagship
import CommonEconomicOntology

/-!
# Common ontology bridge for the unified productive-ownership flagship

This bridge projects only coordinates explicitly supplied by the flagship
node predicate. Physical stocks, gross investment, claim prices and household
equity values remain distinct. In particular, equity value is not identified
with physical stock quantity.
-/

noncomputable section
open scoped BigOperators

namespace CommonFlagshipOntologyBridge

open CoreUnifiedFlagship
open CoreUnifiedFlagship.LevelClaims

universe u

variable {S : Type u} {G I κ J L : Type*}
variable [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
variable [Fintype κ] [Fintype J]

/-- The explicitly represented flagship coordinates at one history node.
Physical quantities and financial values occupy separate fields. -/
structure FlagshipNodeView (N : CoreSectors.Net G)
    (Q : CoreFamilies.People S I L) (E : CoreGrowth.Grow I κ J)
    (W : CoreOneEconomy.VInf S I κ J) (c : ℝ)
    (z : CoreClaimsTree.Plan (CoreClaimsTree.IHist S))
    (v : CoreClaimsTree.IHist S → ℝ)
    (a : I → CoreClaimsTree.IHist S → ℝ)
    (n : CoreClaimsTree.IHist S) where
  physicalAssets : CommonEconomicOntology.AssetStocks G Unit
  grossInvestment : G → ℝ
  claimUnitPrice : ℝ
  householdEquityValue : L → G → ℝ

/-- Project a flagship node into typed physical, investment and valuation
coordinates without equating physical units with claim values. -/
def projectNode [Fintype S] (N : CoreSectors.Net G)
    (Q : CoreFamilies.People S I L) (E : CoreGrowth.Grow I κ J)
    (W : CoreOneEconomy.VInf S I κ J) (c : ℝ)
    (z : CoreClaimsTree.Plan (CoreClaimsTree.IHist S))
    (v : CoreClaimsTree.IHist S → ℝ)
    (a : I → CoreClaimsTree.IHist S → ℝ)
    (n : CoreClaimsTree.IHist S)
    (h : FlagshipNode N Q E W c z v a n) : FlagshipNodeView N Q E W c z v a n where
  physicalAssets := ⟨fun g _ => stockL N E (levZ E z) n g⟩
  grossInvestment := fun g => newCapL N E (levZ E z) n g
  claimUnitPrice := claimPriceL E z v n
  householdEquityValue := fun person g => carriesValP N Q E a n g person

/-- Projected physical stocks are positive, and their aggregate equals
the flagship's aggregate physical capital. -/
theorem projected_stocks_recover_flagship
    [Fintype S] (N : CoreSectors.Net G) (Q : CoreFamilies.People S I L)
    (E : CoreGrowth.Grow I κ J) (W : CoreOneEconomy.VInf S I κ J)
    (c : ℝ) (z : CoreClaimsTree.Plan (CoreClaimsTree.IHist S))
    (v : CoreClaimsTree.IHist S → ℝ) (a : I → CoreClaimsTree.IHist S → ℝ)
    (n : CoreClaimsTree.IHist S) (h : FlagshipNode N Q E W c z v a n) :
    (∀ g, 0 < (projectNode N Q E W c z v a n h).physicalAssets.quantity g ()) ∧
    (∑ g, (projectNode N Q E W c z v a n h).physicalAssets.quantity g ())
      = KL E (levZ E z) n := by
  exact h.stocks

/-- Projected gross investment is nonnegative sector by sector. -/
theorem projected_investment_nonnegative
    [Fintype S] (N : CoreSectors.Net G) (Q : CoreFamilies.People S I L)
    (E : CoreGrowth.Grow I κ J) (W : CoreOneEconomy.VInf S I κ J)
    (c : ℝ) (z : CoreClaimsTree.Plan (CoreClaimsTree.IHist S))
    (v : CoreClaimsTree.IHist S → ℝ) (a : I → CoreClaimsTree.IHist S → ℝ)
    (n : CoreClaimsTree.IHist S) (h : FlagshipNode N Q E W c z v a n) :
    ∀ g, 0 ≤ (projectNode N Q E W c z v a n h).grossInvestment g := by
  exact h.irreversible

/-- The projected asset coordinate obeys the flagship's exact parent-node
physical accumulation equation. -/
theorem projected_stock_transition
    [Fintype S] (N : CoreSectors.Net G) (Q : CoreFamilies.People S I L)
    (E : CoreGrowth.Grow I κ J) (W : CoreOneEconomy.VInf S I κ J)
    (c : ℝ) (z : CoreClaimsTree.Plan (CoreClaimsTree.IHist S))
    (v : CoreClaimsTree.IHist S → ℝ) (a : I → CoreClaimsTree.IHist S → ℝ)
    (n k : CoreClaimsTree.IHist S)
    (h : FlagshipNode N Q E W c z v a n)
    (hk : CoreClaimsTree.ipar k = some n) :
    ∀ g,
      (projectNode N Q E W c z v a k h).physicalAssets.quantity g ()
        = (1 - E.D.P.δ) *
            (projectNode N Q E W c z v a n h).physicalAssets.quantity g ()
          + (projectNode N Q E W c z v a n h).grossInvestment g := by
  intro g
  exact h.roll k hk g

/-- Claim price is recovered as a distinct valuation coordinate. -/
theorem projected_claim_price_positive
    [Fintype S] (N : CoreSectors.Net G) (Q : CoreFamilies.People S I L)
    (E : CoreGrowth.Grow I κ J) (W : CoreOneEconomy.VInf S I κ J)
    (c : ℝ) (z : CoreClaimsTree.Plan (CoreClaimsTree.IHist S))
    (v : CoreClaimsTree.IHist S → ℝ) (a : I → CoreClaimsTree.IHist S → ℝ)
    (n : CoreClaimsTree.IHist S) (h : FlagshipNode N Q E W c z v a n) :
    0 < (projectNode N Q E W c z v a n h).claimUnitPrice := by
  exact h.price_pos

/-- The projected household equity values aggregate to the flagship's
sector-level equity capitalization. This is a value identity, not a
physical-quantity identity. -/
theorem projected_equity_value_clears
    [Fintype S] (N : CoreSectors.Net G) (Q : CoreFamilies.People S I L)
    (E : CoreGrowth.Grow I κ J) (W : CoreOneEconomy.VInf S I κ J)
    (c : ℝ) (z : CoreClaimsTree.Plan (CoreClaimsTree.IHist S))
    (v : CoreClaimsTree.IHist S → ℝ) (a : I → CoreClaimsTree.IHist S → ℝ)
    (n : CoreClaimsTree.IHist S) (h : FlagshipNode N Q E W c z v a n) :
    ∀ g, ∑ person ∈ Q.alive n,
      (projectNode N Q E W c z v a n h).householdEquityValue person g
        = (projectNode N Q E W c z v a n h).claimUnitPrice *
          (pK N g * levZ E z n 0) := by
  exact h.equity_owned

end CommonFlagshipOntologyBridge

#print axioms CommonFlagshipOntologyBridge.projected_stocks_recover_flagship
#print axioms CommonFlagshipOntologyBridge.projected_investment_nonnegative
#print axioms CommonFlagshipOntologyBridge.projected_stock_transition
#print axioms CommonFlagshipOntologyBridge.projected_claim_price_positive
#print axioms CommonFlagshipOntologyBridge.projected_equity_value_clears
