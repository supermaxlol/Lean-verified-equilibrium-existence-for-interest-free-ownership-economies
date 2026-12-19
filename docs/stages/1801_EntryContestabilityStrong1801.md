# Stage 1801 EntryContestabilityStrong1801

Status: PARTIAL. Audit sections 5, 7, 8, 9, 10 at head 379a001, floor restated as the rate. No canonical joint or Strong leg is closed here; the survivors still need the listed statement changes or added restrictions.

## What is proved

- Entry NEGATIVE pair, on the actual `toCanonicalCorrected` active values: capacity-positive witness sector is active although entry cost 10 exceeds `ph * sectorTech = 1`; zero-capacity sector is inactive although entry cost 0 satisfies the rule. Capacity slackness and the entry rule cannot both hold for arbitrary entry data.
- Contestability NEGATIVE at the one-holder witness: share 1, floor rate 1/8, `1 ≤ 7/8` false.
- Positive invariant bound: for `V ≥ 0`, nonnegative saving amounts with total `A > 0`, share at most 1, `lam ∈ [0,1)`, and at least two holders, successor share is at most `(V + lam*A + (1-lam)*A/n) / (V + A)`, and that bound is strictly below 1. Witness application gives at most 2/3. Earning a named floor rate still needs this bound uniformly along the path, with floor no larger than one minus the uniform bound.
- Successor triple mismatch, exact two-agent values: dated form (stock value 1, lam 1, amounts kappa*m) gives 3/4; canonical stock value 2 with amounts kappa*(m+w) gives 25/36 at lam 1 and 49/72 at lam 1/2.
- Transversal NEGATIVE: growth factor `beta-bar*(alpha*A + 1 - delta) = 2` at beta-bar = alpha = 1/2, A = 6, delta = 0; geometric path `2^t` satisfies the factor recursion and is unbounded. Sufficient restriction proved separately: factor `q` with `0 ≤ q ≤ 1` bounds capital by its initial value. That restriction is an added hypothesis.
- Strong obstructions: interior shares (1/2, 1/2) with floor 1/8 have nobody at the cap 7/8, so contestability_binds fails; Euler mismatch at the corrected witness state (consumption 4/3, claim gross return 7/4, beta*return*c = 7/6); issuance quantity sign failure at patience 1/10 (invK = -7/20, invC = 0).

## Four tests

- Witness: Stage 1798 dated witness path composed; bound theorem applied at concrete V, lam, amounts and shares giving 2/3.
- NEGATIVE: entry pair both directions, contestability, successor triple, transversal unboundedness, Strong binding, Euler and issuance quantity, each dropping or violating one named leg.
- Composition: imports CanonicalObstructionAtlas1798; uses `toCanonicalCorrected` and `stateOf` active/share/floor/consumption values, `postIssuanceShares` and `claimGrossReturn` definitions, and the Stage 1798 successor NEGATIVE.
- Hollow: conclusions are exact values, strict bounds or false legs computed from the definitions, not supplied hypotheses restated. The transversal restriction and the uniform floor condition are labelled added hypotheses, not derived.

## Honest limits

The geometric transversal example proves the factor recursion can be unbounded; it does not by itself exhibit a full dated path realising that factor at every date. The Euler example evaluates the claim return at the corrected witness state repeated, not at the successor state of the witness path. Entry, successor and Strong legs remain open as canonical statements until the primitive map and the ph, amounts and lam decisions are made.

Correction (fix brief): Headline is an assembly conjunction. The entry pair and contestability pair are not conjuncts; one contestability-binds failure leg is. Witness does not apply the headline.
