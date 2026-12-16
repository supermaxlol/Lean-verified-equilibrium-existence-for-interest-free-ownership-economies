# Stage 601 — StorageSetup

Status: PROVED

File: [`formal/StorageSetup.lean`](../../formal/StorageSetup.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 4 clean audits, no sorryAx; 4 linter warnings, not errors).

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
