# Stage 1617 — JointEquilibriumTuple

# Joint equilibrium tuple (Stage 1617)

Roadmap Joint Endogenous Equilibrium 1617--1666, Milestone 41,
Stage 1617: `JointEquilibriumTuple`. stage integrated in v2.33; integrated in v2.33
into the formal library and integrated in v2.33. Classification: BRIDGE.

This stage names one canonical `(S, a, p)` tuple and nothing more.
The state coordinate `S` is Stage 1317's
`CanonicalEconomicState.State` itself -- capital, compute capacity,
ownership, household hours and budget, dated finance stocks
(cash, reserve, escrow), claims, register, constitution, access
regime and dispute record are its fields, read through its own
accessors. No rival state type is defined. The action coordinate
`a` is Stage 1255's `EndogenousDateConsistency.DerivedSelection`
itself: aggregate labour `L`, the absorbing distribution `D`, the
goods-investment allocation `alloc`, the operator supply fill `x`,
the issuance rate `γi`, the issuance rule used `lamUsed`, and
retained cash `retained`. The price coordinate `p` is the single
compute price carried by Stage 1256's equilibrium object; wage and
rent are not stored coordinates here, because in the base they are
derived factor prices, and storing supplied copies of them would
prejudge the clearing stages 1622/1643. Naming which fields are
state, which are actions and which is price, in the Stage 1024
economy extended by the compute/ESC/governance fields, is the whole
new content.

**Headline.** `joint_tuple_of_endogenous_equilibrium` composes
Stage 1256 `EndogenousFiniteHorizonExistence.equilibrium_from_supplied_good_set`
inside its proof: at every finite horizon the equilibrium it
produces reads off as a path of tuples whose state coordinate
projects back to the equilibrium state, whose capital, ownership,
cash and institutional coordinates are the equilibrium state's own
fields by Stage 1317 `CanonicalEconomicState.accessors_eq_fields`,
whose action coordinate is the equilibrium selection, and whose
price coordinate is pinned at unit cost before the horizon, exactly
as Stage 1256 states. The lift of the equilibrium state to the
canonical state takes a register path and a claims path as supplied
data, because Stage 1317's projection forgets exactly those fields
(and the date, here the tuple's own date); no register or claims
dynamics are invented.

**NEGATIVE.** `tuple_state_not_equilibrium_NEGATIVE` transports
Stage 1237 `DynamicComputeEquilibriumState.state_not_equilibrium`
to tuple form: a tuple can be coherent and step-admissible in its
state coordinate while its price coordinate allows no joint
clearing at all. A tuple is a naming device, not an equilibrium;
clearing is a further condition (Stages 1622--1626).

**Supplied-vs-derived table.**

| Object | Status in this stage | Where settled |
| --- | --- | --- |
| State fields (capital, ownership, hours, budget, book, stocks, constitution, access) | imported, Stage 1317/1252/1237 fields | derived along a path only from Stage 1256 under its named hypotheses |
| Register, claims, date | supplied lift data, named in the headline | dynamics open; Stage 1317 NEGATIVEs |
| Action fields (`L`, `D`, `alloc`, fill, `γi`, `lamUsed`, retained) | imported selection type, Stage 1255 | derived selection existence is Stage 1255's, under its regime conditions |
| Price `p` | coordinate only; unit-cost pin read off Stage 1256 | genuine price formation is Stage 1643, not claimed here |
| Wage, rent | not coordinates; derived factor prices in the base | joint clearing Stage 1643 |
| `s`, `κ_i`, `m_i` of Stage 1024 | parameters inside `par`, untouched | audited at Stage 1618; derived at Stages 1628--1631 |
| Closed good set, menu, domain bounds | supplied hypotheses of Stage 1256, carried verbatim | whole-domain closure open in the base |

**Status: PARTIAL.** The bridge is proved as stated. No joint
equilibrium existence in the Stage 1024 economy, no price formation
beyond the unit-cost pin, and no derivation of `s`, `κ_i` or `m_i`
is claimed; those are Stages 1628--1656. The differentiation from
Stages 1256/1321 is explicit: this file only names the tuple at
which the later stages must prove the common fixed point with
derived household, issuance and price objects.
