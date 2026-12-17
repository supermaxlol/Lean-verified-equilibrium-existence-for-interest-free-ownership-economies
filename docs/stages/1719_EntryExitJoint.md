# Stage 1719 -- EntryExitJoint

# Entry/exit, joint (Stage 1719)

Integrated in v2.34. Base is v2.33 through Stage 1666.
This file composes named published base theorems in-proof; it
redefines no equilibrium predicate and imports no neighbouring stage.

**Kill criterion applied.** General heterogeneous entry/exit
existence, a firm-mass law, and exit/salvage feeding
ownership/issuance in the Stage 1656 tuple are not in the base;
asserting them would require new supplied fields (entry cost,
salvage and capacity menu are already supplied in the base
`EntryEq`, and a mass/ownership successor would be a further one).
Per the kill criterion those fields are not introduced and no
unidentified tuples are conjoined: the headline characterises one
supplied `EntryEq` tuple, and the label is PARTIAL.

**Headline.** `entry_exit_joint_PARTIAL`: in one active-set
equilibrium, inactive operators dispatch zero, active rents cover
amortised salvage, inactive post-entry rents do not exceed
amortised entry cost at any post-entry clearing price, and a
marginal active operator (`p = c j`) forces `S j ≤ 0`. Composes
the base `EntryEq.inactive_zero` field with
`ComputeOperatorEntryExit.zero_profit_boundary`.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Costs `c`, capacities `cap`, entry `F`, salvage `S`, input shares `a`, endowment `X`, spending `M`, horizon `T`, active set `A`, price `p`, quantity `D`, dispatch `x`, and the `EntryEq` hypothesis itself | Supplied (base structure fields) |
| Inactive-zero, salvage cover, no-entry rent bound, marginal-active salvage sign | Derived in-proof from `zero_profit_boundary` and the `EntryEq` fields |
| Existence of `EntryEq` for general heterogeneous operators; free-entry zero-profit price formation; firm-mass dynamics; salvage feeding ownership/issuance; identification with the Stage 1656 tuple | Not claimed; PARTIAL residual (kill criterion) |

**NEGATIVE.** The active set is not pinned: identical operators
with costless entry allow two different active sets as equilibria
at the same price and aggregate quantity (base
`active_set_not_pinned`).

**Non-vacuity.** Identical-operator equilibrium exists by explicit
witness (base `exists_entry_eq_identical`).

**Strict witness/NEGATIVE.** `headline_witness` applies the headline at the identical-operator equilibrium. `salvage_drop_NEGATIVE` drops the no-exit field at salvage `1`, price equal to cost; the marginal-active leg fails. Hollow legs named: inactive-zero, salvage cover and no-entry legs are `EntryEq` fields projected; only the marginal-active leg is derived in the headline proof.

**Status: PARTIAL (COMPOSE). Entry/exit boundary at one supplied
tuple characterised; general existence and in-tuple salvage
feedback not claimed.**
