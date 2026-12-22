# Stage 601: StorageSetup

Status: PARTIAL. Payoff columns including storage are assumed independent (`hinj`), not derived.

File: [`formal/StorageSetup.lean`](../../formal/StorageSetup.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 6 clean audits, no sorryAx; 4 linter warnings, not errors).

Carries stage 600's storage project through stage 507's effort and claims layer (`FullCycle.Setup`) so that stage 524's
full cycle allows every risky project to fail in the same state. Storage has no claims against it (φ = D = 0) and an
effort contract that leaves its payoff unchanged (κ = 1, m = 4, owners' factor m/(4κ) = 1), so it pays its owners
exactly one in every state (`storage_net`); that gives the setup's `hcov`. Risky projects keep their own contracts and
claims (`net_some`, by definition). `storage_xpath`: stage 524's unique positive savings path for every risk aversion
and every sequence of states, joint failure included. `storage_no_excess`: in 524's equilibrium, storage that is held
sells above its unit cost; with unit cost ≥ 1 its price exceeds the one unit it returns, so the holder pays a
safekeeping fee and never gets a fixed gain (no riba).

Assumed: payoff columns including storage are independent (`hinj`), as for any 507 setup.
Closes the remaining part of "failure pricing inside 524" (552/556).
Juristic reading of storage as safekeeping (not a loan) pending scholar review.

## Witness and NEGATIVE

Witness: `storage_xpath_witness` (with `witnessClaims`,
`witnessEconomy`, `net_witnessEconomy`).
Two states, one risky project paying `![0, 2]` (joint failure in
state `0`), one household, zero claims, `κ = 1`, `m = 4`.
Every hypothesis of `storageSetup` is checked, including `hinj`
(net payoff columns `![1, 1]` and `![0, 2]` are independent);
`storageSetup`, `storage_xpath` (at `δ = 0`) and `storage_net` are
applied by name.

NEGATIVE: `storageSetup_hS_drop_NEGATIVE` (with `negativeEconomy`).
Same claims and effort parameters, but storage pays `1/2` in every
state, dropping the named hypothesis `hS : ∀ s, E.R s none = 1`;
`hκ`, `hm`, `hB`, `hγ`, `hpay`, `hnet` are retained (risky project
pays `2` in both states, so the economy still satisfies `hcov`).
Storage pays its owners `1/2`, not `1`: the exact-one leg of the
`storageSetup` argument fails.

Limits: one risky project, two states, one household, zero claims;
path at `δ = 0` and constant state sequence. The NEGATIVE does not
claim no setup exists for that economy by another route, and does
not address `storage_no_excess` (which needs an equilibrium).
`hinj` remains assumed in general. Label unchanged: PROVED for the
stated results, PARTIAL as programme scope per the module header.
