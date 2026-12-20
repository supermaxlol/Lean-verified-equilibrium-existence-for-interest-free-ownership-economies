# Stage 413: audit attestation and dispute resolution

Status: PROVED

File: [`formal/DisputeAudit.lean`](../../formal/DisputeAudit.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 8 declarations with qualified `#print axioms` lines (6 previously audited, all `[propext, Classical.choice, Quot.sound]`; the 2 witness/NEGATIVE declarations below are single-file checked locally, pending CI)).

## Model
A protection pool holds funds and `n` claims. Each claim moves through these states:

- filed → approved, or filed → rejected;
- approved → paid, or approved → disputed;
- disputed → upheld → paid, or disputed → rejected.

Two facts come from outside the software and enter only as predicates:
- `attests i`: an independent auditor attests the loss.
- `upholds i`: the arbiter rules for the claimant.

The rules can require these facts before a transition. They cannot make them true.

## Results
These hold for every state reachable from the initial one:
- `conservation`: the funds plus the total paid out equal the initial funds, so `paid_le_funds` holds.
- `paid_attested`: every paid claim was attested.
- `paid_disputed_upheld`: a claim that was ever disputed is paid only if the arbiter upheld it.
- `no_pay_while_disputed`: a claim cannot be paid while its dispute is open.
- Examples: a claim that is attested, disputed and upheld gets paid, and the funds go from 10 to 7. When the arbiter rejects a disputed claim, that claim is never paid.

## Scope
These are guarantees about the rules, not about the world. Whether auditors and arbiters are honest, competent or free of collusion is external evidence.

Not modelled: dispute deadlines, appeals, and the incentives of auditors and arbiters.

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `witness_conservation` applies `conservation` to the reachable paid state of `example_upheld_paid` (claim `3`, funds `10 → 7`): `funds + ∑ i : Fin 1, paidAmt s i = 10`, total paid `3`.
* NEGATIVE: `conservation_NEGATIVE` drops `hr : Reachable …` for the same claim amount and initial funds: the state with funds `0` and claim already paid is unreachable and conservation fails there (`0 + 3 ≠ 10`).
* Composition: The witness composes the stage's example path with the invariant theorem; attestation/upholding remain external predicates.
* Hollow test: Conservation at the reached state is derived from reachability, not supplied. Label unchanged: PROVED.
