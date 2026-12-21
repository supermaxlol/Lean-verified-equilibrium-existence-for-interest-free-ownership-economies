# Stage 541: StakeSlash

File: [`formal/StakeSlash.lean`](../../formal/StakeSlash.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 4 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

Paying attesters by stake and slash.

Stage 539 counts reports; it says nothing about why attesters report truthfully. Here each attester reports yes or
no, the event is accepted when at least `k` say yes, and an attester whose report agrees with the outcome is paid
`R`; one whose report disagrees loses stake `S`. Each attester may also gain `g` (of any sign) privately if the event
is accepted.

(i) `acc_update`: with `2 ≤ k ≤ n − 1`, when all other attesters give the same report, one attester cannot change
    the outcome.
(ii) `unanimous_best`: so when all others give the same report, giving that report too is a best response, whatever
     the private gain `g`, as long as `−S ≤ R`.
(iii) `truthful_equilibrium`: everyone reporting the truth is an equilibrium (no single attester gains by deviating).
(iv) `collusive_equilibrium`: everyone reporting the opposite of the truth is also an equilibrium.

Status: PROVED for one-shot reports with a single deviator. Point (iv) is the limit: the payments reward agreement
with the outcome, not truth, since the truth is not observed. Truth is one equilibrium among others. Stopping
coordinated false reports needs something outside this game (an outside check on outcomes, challenge rounds,
independence of attesters). Stage 549 (`ChallengeRound`) adds a challenge round with an outside check; stage 547
(`PivotalAttester`) treats pivotal attesters. Groups of deviators are not covered.

Four tests: `truthful_equilibrium_witness` constructs three attesters, threshold `2`, reward `2`, stake `1`, private gain `5` and truth yes, then applies `truthful_equilibrium`. `truthful_equilibrium_NEGATIVE` drops the named hypothesis `hk2` (`2 ≤ k`): with threshold `1` and truth no, deviating to yes pays `7 > 2`. Composition: OPEN for the headline — the proof uses this module's own `acc_update` and stage 539's `Y` definition, but no earlier stage theorem. Hollow: the equilibrium inequality is derived from outcome invariance, not supplied.
