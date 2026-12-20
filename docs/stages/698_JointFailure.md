# Stage 698 — JointFailure

Status: PARTIAL

File: [`formal/JointFailure.lean`](../../formal/JointFailure.lean). Axiom audits: 5 qualified `#print axioms` (`JointFailure.no_eq_joint`, `JointFailure.storage_exists`, `JointFailure.holds_storage`, `JointFailure.storage_exists_witness`, `JointFailure.storage_exists_hKs_drop_NEGATIVE`); `evidence/axioms/JointFailure.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 3, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

Every project failing in the same state (683 open item).

## Results
1. `no_kelly_joint`, `no_eq_joint`: with a joint-failure state there is NO period equilibrium; the covering assumption is necessary.
2. `storage_exists`: adding a storage asset paying 1 in every state gives an equilibrium with no covering assumption.
3. `holds_storage`: every household then holds positive storage.

## Not claimed / OPEN
- Wiring storage into 683's loop (as a non-voted, non-claimed asset) — not done.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 703: storage wiring into the master loop.
- Nothing in this note stays OPEN.

Limits (actual): `storage_exists` assumes `hθ`, `hc0`, `hK` for the projects, storage `hθs : 0 < θs`, `hcs : 0 ≤ cs`, `hKs : 0 < Ks`, positive savings `hS`, beliefs `hπ`/`hπ1`, nonnegative payoffs `hR`, and `hpay` (each project pays in some state); no covering assumption is made. `no_eq_joint` needs a nonempty household type and a joint-failure state. Wiring storage into 683's loop is not re-done here. The file header label is PARTIAL and this note already agreed.

## Witness and NEGATIVE

`storage_exists_witness`: two states, one project/household, project pays `1` in state `0` and `0` in state `1` (joint failure), `π = 1 / 2`, `S = θ = K = θs = Ks = 1`, `c = cs = 0`; `storage_exists` applied by name. `storage_exists_hKs_drop_NEGATIVE`: same economy with `Ks = -1`; every hypothesis except `hKs` retained, `hKs` dropped, and storage clearing would force total holdings `supplyC 1 (-1) 0 q ≤ -1`, contradicting nonnegative holdings.
