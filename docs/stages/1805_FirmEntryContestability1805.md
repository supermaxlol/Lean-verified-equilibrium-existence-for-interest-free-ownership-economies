# Stage 1805 FirmEntryContestability1805

Status: PARTIAL. Counts unchanged 0 / 2 / 10. Firm, entry and contestability on the constructive dated economy of Stage 1803: primitives are rules, state is `K, Kc, x`, and sector allocation, activity, claim price and successor shares are derived functions, never supplied outcomes. Domains are explicit throughout: shares on the simplex where the simplex is used, omega meaningless at zero aggregate saving, positive total capacity where allocation shares are used.

## What is proved

- Sector allocation: cross-multiplied capacity proportionality `sector j * totalCapacity = K * capacity j` and pairwise proportionality; under nonnegative capacities, positive total capacity and nonnegative capital, `0 ≤ sector j ≤ K` and allocations sum to `K` (sum composed from Stage 1803). Exact positivity: `0 < sector j ↔ 0 < K ∧ 0 < capacity j` — entry data do not enter allocation. Zero own capacity gives zero allocation; zero total capacity (nonnegative capacities) gives every capacity zero, every allocation zero and no active sector.
- Firm leg, restricted: the primitive labour-share rule `alpha` as accounting identities — profit `alpha * output`, wage bill `(1 - alpha) * output`, retained plus dividend equals profit, dividend `(1 - retainedShare) * profit` — with bounds under `alpha, retainedShare ∈ [0,1]` and nonnegative output. This is not a marginal-product theorem.
- Entry: `active j = true ↔ 0 < capacity j ∧ entryCost j ≤ claimPrice * sectorTech j`, exactly. Cover restated in the positive regime with the Stage 1803 price `ph = S / (S + R)`; sign conditions: nonpositive entry cost with nonnegative price and technology always covers, positive entry cost with nonpositive technology and nonnegative price never covers.
- Complementary slackness, exact per sector: `0 < sector j ↔ active j = true` holds iff `capacity j ≤ 0` (both sides false) or `0 < K ↔ cover j`. Success: positive capital plus cover at every positive-capacity sector gives CS everywhere. Failure both directions: positive capital/capacity without cover allocates positively to an inactive sector; cover and positive capacity with nonpositive capital gives an active sector with nonpositive allocation.
- Successor shares: sum to one on the simplex domain with nonzero post-issuance base; unchanged at zero saving amounts with nonzero legacy base; at zero aggregate saving omega weights sum to zero, not one, so omega is not an allocation rule there. Mixing bound composed from Stage 1801: nonnegative legacy base, `lam ∈ [0,1)`, nonnegative saving amounts, share at most one, positive aggregate saving, at least two holders give successor share at most `1 - earnedFloor` with `earnedFloor = (1 - lam)(1 - 1/n) S / (legacyBase + S) > 0`.
- Uniform contestability floor: the Stage 1802 uniform condition on `phi, rho` plus issuance intensity `rho * legacyBase ≤ S` gives successor share at most `1 - phi`, at one date and along a path when intensity and the one-step domains hold at every date. Intensity is an added hypothesis, not derived.
- Headline PARTIAL assembles allocation sum and bounds, CS at every sector, successor simplex sum and the earned-floor bound on the explicit domains above.

## Witness and NEGATIVE examples

- Witness, two holders and two sectors: aggregate saving `3/4`, claim price `1/2`, allocations `1/2` each, sector 0 active, sector 1 inactive (entry cost 10 against cover `1/2`), legacy base `7/4`, successor share `9/10`, earned floor `3/40`. The same witness with zero entry costs satisfies every headline hypothesis, and CS plus the earned-floor bound are applied from the headline.
- NEGATIVE entry/capacity both directions on the constructive economy: witness sector 1 has positive allocation `1/2`, is inactive and cover fails; zero-capacity variant sector 0 has cover, zero allocation and is inactive; zero-capital variant sector 0 is active with zero allocation.
- NEGATIVE floor not earned: mixing `lam = 1/2`, two holders, positive saving still leaves successor share `9/10 > 1 - 1/8`; earned floor is only `3/40 < 1/8`.
- NEGATIVE tiny issuance concentration: aggregate saving `1` against legacy base `99`, even with `lam = 0` equal grants, leaves successor share `199/200`, far above `1 - 1/8`. Without a uniform issuance-intensity lower bound there is no uniform contestability floor.

## Four tests

- Witness: exact two-holder/two-sector values above, and the headline applied at the zero-entry-cost variant.
- NEGATIVE: entry/capacity both directions, floor not earned at the witness, tiny-issuance concentration, zero-saving omega.
- Composition: Stage 1803 sector sum and claim-price formula, Stage 1801 post-issuance mixing bound, Stage 1802 uniform contestability condition; all outcomes are the Stage 1803 defined functions.
- Hollow: conclusions are exact values, strict bounds, exact iff conditions or false legs computed from the definitions; cover, intensity and domain conditions are named hypotheses, and no conclusion restates a supplied outcome.

## Honest limits

General firm optimisation is OPEN: no choice of `K, Kc, L`, no marginal-product first-order conditions, no investment complementarity; `alpha` is a primitive share rule and entry is the restricted capacity-plus-cover rule, not derived firm behaviour. Sector allocation is capacity-proportional independently of activity, so CS is conditional, not a property of the allocation rule. The uniform floor is conditional on uniform issuance intensity, which is not derived from primitives and no path realising it is constructed. Viability, discounted-shadow TVC and general Strong existence are not addressed here. Counts 0 / 2 / 10.
