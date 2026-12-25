/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import EndogenousLoopGaps

/-!
# Fixed compute capacity in the older loop: the exact boundary

Reconciliation at main `49bf9c62`. In the older loop
(`EndogenousLoopClosure`, `EndogenousLoopGaps`) compute capacity is a
fixed record `P.cap`; it does not grow with capital. What is already
proved there, and reused here without reproving:

- The dated price gap is a condition on primitives only:
  `EndogenousLoopGaps.priceSlack_iff_capacity`, under a uniquely most
  patient type.
- Below the knife edge the settlement gap fails from every start when
  the institution draws at least one unit each date:
  `EndogenousLoopGaps.stock_fails_when_shrinking`,
  `active_fails_when_shrinking`.
- The two gaps together force the knife edge exactly:
  `EndogenousLoopGaps.gaps_force_knife_edge`.
- On the knife edge the loop closes from conditions on primitives and
  events only: `EndogenousLoopGaps.loop_closes_on_knife_edge`, with
  witness `knife_edge_witness`.
- With capacity allowed to grow with capital (a named model change,
  not fixed capacity) the loop closes off the knife edge:
  `EndogenousLoopGaps.loop_closes_with_capacity_growth`,
  `grown_witness`; freezing that capacity at its start level breaks
  it: `loop_fails_with_frozen_capacity`.

## PROVED here

- `fixed_compute_boundary`: with a uniquely most patient type and a
  funding floor of one unit, the price gap and the settlement gap of
  the older loop hold together **only** on the knife edge
  `β i * growth P = 1`; and on the knife edge, under the named
  primitive conditions (concentrated start, demand at the start
  fitting the fixed capacity, saving within investment, coverage,
  funding bound), the whole loop conclusion holds. Fixed compute
  capacity therefore closes the older loop exactly on a knife edge of
  the primitives, and the remaining gap `hSettle` of
  `endogenous_loop_closes_active_PARTIAL` is not removable off it.
- `fixed_compute_witnesses` (witnesses, non-vacuity both ways): on
  the knife edge the loop closes with the stock at zero at every date
  (`knife_edge_witness`); off it, with capacity frozen at its start
  level, the loop conclusion fails (`loop_fails_with_frozen_capacity`)
  while the same economy closes when capacity grows (`grown_witness`).

## NEGATIVE

- Drop the knife edge below: `active_fails_when_shrinking` — every
  type with `β g < 1` and a funding floor leaves no settlement and no
  loop conclusion, from any start stock and buffer.
- Drop it above with capacity frozen:
  `loop_fails_with_frozen_capacity`.

## Limits

- This is the older loop, not the core vote tree. It does not claim
  household optimality, the kappa level, or a joint fixed point, as
  `EndogenousLoopGaps` itself states.
- The knife-edge conditions used are sufficient, not necessary.
  Whether weaker primitive conditions close the loop on the knife
  edge is **OPEN**.
- Capacity growth is a model change. Nothing here says fixed capacity
  suffices off the knife edge; the boundary theorem says it does not,
  under the stated funding floor and unique most patient type.
-/

namespace FixedComputeOlderLoop

open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure
  EndogenousLoopGaps

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J] [Nonempty I]

/-- **Fixed compute capacity closes the older loop only on the knife
edge, and there it closes (PROVED).** Necessity reuses
`EndogenousLoopGaps.gaps_force_knife_edge`; sufficiency reuses
`EndogenousLoopGaps.loop_closes_on_knife_edge`. -/
theorem fixed_compute_boundary (P : CanonicalPrimitives I κ J)
    (hP : Regular P) {i : I} (hmax : ∀ j, j ≠ i → P.β j < P.β i)
    {x0 : InstitutionalState} {d : ℕ → Disturbance}
    (hfloor : ∀ t, 1 ≤ fundingPath x0 d t) {R0 : ℝ}
    (hPrice : DatedPriceSlack P) (hSettle : StockSettlement P R0 x0 d)
    {ρ F B : ℝ} (hconc : Concentrated P i ρ)
    (hcap0 : FirmOptimalComputeDemand.Cstar P.A P.α P.γ P.K0 P.Lbar
      (JointComputeFactorChoice.unitCost P.q P.a) ≤ ∑ j, P.cap j)
    (hD : SavingWithinInvestment P) (hcov : Coverage P i ρ F)
    (hx0 : InstitutionalViability x0) (hF : FundingBound x0 d F)
    (hR0 : 0 ≤ R0) (hR0B : R0 ≤ B) :
    P.β i * growth P = 1 ∧ LoopConclusionActive P R0 B x0 d :=
  ⟨gaps_force_knife_edge P hP hmax hfloor hPrice hSettle,
    loop_closes_on_knife_edge P hP hconc
      (gaps_force_knife_edge P hP hmax hfloor hPrice hSettle)
      hcap0 hD hcov hx0 hF hR0 hR0B⟩

/-- **Witnesses both ways (PROVED, non-vacuity).** On the knife edge
the older loop closes and nothing sits idle in the stock; off it,
freezing capacity at its start level breaks the loop conclusion in
an economy that closes when capacity is allowed to grow. Reuses
`EndogenousLoopGaps.knife_edge_witness`,
`loop_fails_with_frozen_capacity` and `grown_witness`. -/
theorem fixed_compute_witnesses :
    (LoopConclusionActive (moveParR (1 / 2)) 0 0
        canonicalInstitutionalState cutEveryDate ∧
      ∀ t, activeStock (moveParR (1 / 2)) 0 0 (econPath (moveParR (1 / 2)))
        (fundingPath canonicalInstitutionalState cutEveryDate) t = 0) ∧
    ¬ LoopConclusionGrown (growParR (1 / 2)) frozenCap 0 0
        canonicalInstitutionalState cutEveryDate ∧
    LoopConclusionGrown (growParR (1 / 2)) (growCapPath (1 / 2)) 0 0
        canonicalInstitutionalState cutEveryDate := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hloop, hzero, -, -⟩ := knife_edge_witness
  obtain ⟨-, -, -, -, -, -, -, -, -, hfail⟩ := loop_fails_with_frozen_capacity
  obtain ⟨-, -, -, -, -, -, -, -, hgrown, -, -, -, -⟩ := grown_witness
  exact ⟨⟨hloop, hzero⟩, hfail, hgrown⟩

/-- **NEGATIVE: drop the knife edge below.** Every type below it,
with a funding floor of one unit, leaves no settlement and no loop
conclusion from any start. Reuses
`EndogenousLoopGaps.active_fails_when_shrinking`. -/
theorem fixed_compute_below_NEGATIVE (P : CanonicalPrimitives I κ J)
    (hP : Regular P) (hshrink : ∀ i, P.β i * growth P < 1)
    {x0 : InstitutionalState} {d : ℕ → Disturbance}
    (hfloor : ∀ t, 1 ≤ fundingPath x0 d t) (R0 B : ℝ) :
    ¬ ActiveSettlement P R0 B x0 d ∧ ¬ LoopConclusionActive P R0 B x0 d :=
  active_fails_when_shrinking P hP hshrink hfloor R0 B

end FixedComputeOlderLoop

#print axioms FixedComputeOlderLoop.fixed_compute_boundary
#print axioms FixedComputeOlderLoop.fixed_compute_witnesses
#print axioms FixedComputeOlderLoop.fixed_compute_below_NEGATIVE
