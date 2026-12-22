# Stage 600: StorageCycle

Status: PARTIAL. Carrying storage through stage 507 claims and effort up to stage 524 remains OPEN.

File: [`formal/StorageCycle.lean`](../../formal/StorageCycle.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 7 clean audits, no sorryAx; 1 linter warning, not errors).

Removes `hcov` (in every state some project pays) from the stage-491 recurring cycle, the base of stages 507–524.
A storage project is added (index `none` of `Option J`): it pays one in every state, no interest, with unit cost
cs ≥ 0 and capacity parameters θs, Ks > 0 like any project. The risky projects may then all fail together.
`withStorage` builds the stage-491 economy (hcov from storage; hpay for storage in any state);
`storage_path_exists_unique` gives exactly one positive savings path for every sequence of states, joint failure
included; `storage_floor` shows that in a joint-failure state the gross payoff of any holding is its storage holding.

Still OPEN: carrying storage through stage 507's claims and effort (`FullCycle.Setup`, whose hcov is on payoffs net of
claims) up to stage 524. Storage would carry no claims and no effort: a modelling choice, not a new argument.

No-riba condition (added 2026-11-30): storage is owned, not lent, and returns exactly the unit stored. It is supplied
only at a price above unit cost (`supplyC`), so with cs ≥ 1 any storage held was bought above one: the holder pays a
safekeeping fee and never receives a fixed excess (`no_excess`, `no_excess_storage`). With cs < 1 the price could fall
below one, a fixed predetermined gain on money (riba); that case is excluded. Juristic classification of storage as
safekeeping rather than a loan is our reading, pending scholar review.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 601, 703: storage carried through the 507/524 setup.
- Nothing in this note stays OPEN.

## Witness and NEGATIVE

Witness: `storage_path_exists_unique_witness`.
Two states, one risky project paying `![0, 2]` (joint failure in
state `0`), one household, storage `θs = Ks = cs = 1`.
Every hypothesis of `withStorage`/`storage_path_exists_unique` is
checked; `withStorage`, `joint_failure_allowed`,
`storage_path_exists_unique` and `storage_floor` are applied by name.

NEGATIVE: `withStorage_hpay_drop_NEGATIVE`.
Same parameters but the risky project pays `0` in both states,
dropping the named hypothesis `hpay : ∀ j, ∃ s, 0 < R s j`; every
other hypothesis is retained.
No stage-491 economy has storage paying `1` and this project paying
`0` everywhere, since its `hpay` field would require a paying state.

Limits: one risky project, two states, one household; the witness
path is for the constant state sequence `0`. The NEGATIVE is for
the `withStorage` leg; it does not address `no_excess_storage`
(which needs an equilibrium). Label unchanged: PROVED for the
stated results, PARTIAL as programme scope per the module header.
