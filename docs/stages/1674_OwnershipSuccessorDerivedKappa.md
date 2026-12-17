# Stage 1674 -- OwnershipSuccessorDerivedKappa

# Ownership successor at derived kappa (Stage 1674)

Roadmap Closure 1667--1716, Milestone 46, Stage 1674:
`OwnershipSuccessorDerivedKappa`. Integrated in v2.34. Classified BRIDGE by the overlap audit.

Stage 1640 composed the next-distribution map (regime successor
then levy step). This stage reads the ownership successor at the
derived fractions of Stage 1668 (`weightsOf par`, patience
weights): the Stage 1257 successor `shareSuccessor par c γi x` is
the issuance step at the used rule applied to `saveStep` at the
derived fractions, stays on the simplex with its equal-part floor
and conditional strict positivity (`successor_simplex_floor`), the
Stage 1261 levy successor at the derived fractions stays on the
simplex with floor `τ / card I`
(`levySuccessor_simplex_floor`), zero interest recovers the derived-fraction successor
from the regime successor (`zero_interest_recovers`),
and -- the M47 identification input -- rescaling the derived
fractions by any nonzero factor leaves the saving step, hence the
successor shares, unchanged (Stage 1249
`saving_weights_not_identified`).

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters `par`, validity, constitution `c` with bounds, issuance rate, levy rate, shares `x` simplex | Supplied |
| Successor at derived fractions: simplex, equal-part floor, conditional positivity | Derived (Stage 1257) |
| Levy successor at derived fractions: simplex, floor `τ / card I` | Derived (Stage 1261) |
| Zero-interest recovery of levy successor | Derived (Stage 1297) |
| Scale invariance of saving step at derived fractions | Derived (Stage 1249) |
| Level of derived fractions from successor shares | Not derived; NEGATIVE below, M47 |
| Issuance rate / levy rate derived from optimality | Not claimed; M49 |

**NEGATIVE.** `successor_does_not_pin_kappa_level_NEGATIVE`: for
every nonzero rescaling, the saving step at rescaled derived
fractions equals the step at the derived fractions, so successor
shares cannot pin the level of `κ`. At zero issuance the
equal-part floor is not positive either: any unconditional floor
must come from the levy leg, not from issuance that does not
happen.

**Non-vacuity.** `witness_concrete`: Stage 1257
`share_map_witness` successor `(3/8, 5/8)` at equal shares and
Stage 1261 `levy_witness` levy successor `(1/8, 7/8)`.

**Status: PARTIAL (BRIDGE).** The ownership successor at derived
`κ` is characterised with simplex, floors and scale invariance.
Pinning the level of `κ` from observables is M47.

Strict witness: `headline_witness` applies the headline at witness parameters, equal shares and a concrete state. Strict NEGATIVE: `levy_rate_two_drop_NEGATIVE` drops the levy-rate bound and falsifies the levy floor leg.
