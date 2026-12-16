# Stage 1559 - SupplierMaintenanceParticipation

# Supplier maintenance participation (Stage 1559)

TEER roadmap 1517--1616, Milestone 35 (1557--1566), endogenous economic coordination, Stage 1559: `SupplierMaintenanceParticipation`.
stage integrated in v2.33 in `workspace/drafts-1517-1616/`; integrated in v2.33 into the
formal library, and neighbouring stages are prose-cited only, not
imported. Roadmap requirement: Derive suppliers' willingness to maintain and replace assets from payment rights, incentives and risk.

Overlap: landed `SupplierFee` and `CapacityReplacement`, and the stage integrated in v2.33 `MachineMaintenanceAndDepreciation`, already treat supplier fees and maintenance; this file is a bridge/interface layer joining a participation threshold to the landed supplier value bound.

**Results.**

* `supplierNet`
* `participates_iff`
* `net_mono_fee`
* `fee_below_cost_NEGATIVE`
* `headline` (proof uses `SupplierFee.fee_exists`)
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above.

**Supplied:** the maintenance fee, maintenance cost, and the supplier state quantities and fee in the headline.
**Derived:** supplier net gain, the participation threshold, fee monotonicity, and the NEGATIVE.

**Built on.** `SupplierFee.fee_exists`, used directly in the `headline` proof; the scalar quantity is linked to the existing quantity by hypothesis, not conjoined as a separate leg.

**Status: PARTIAL.** The stated layer above is complete as stated. Not
yet joined: the full canonical TEER state and transition, derivation of
the supplied quantities from earlier TEER stages, empirical measurement,
and integration with neighbouring stages.

**Not claimed.** No claim that suppliers are risk-neutral, that fees are paid on time, or that maintenance quality is observable. Witness numbers are stated numbers, not measurements.

## Witness and NEGATIVE fix

Witness now applies `headline` to one state with probability one, payoff ten, wealth ten and cost five, giving a break-even fee in range. NEGATIVE unchanged: fee below cost gives negative supplier net. Composition: `headline` uses `SupplierFee.fee_exists`. Hollow test: fee existence at supplied payoff and wealth. OPEN: derivation of supplier payoff, wealth and cost from maintenance technology. Status remains PARTIAL.
