# Stage 698 — JointFailure

Status: PARTIAL

File: [`formal/JointFailure.lean`](../../formal/JointFailure.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx).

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
