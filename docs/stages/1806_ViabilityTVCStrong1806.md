# Stage 1806 ViabilityTVCStrong1806

Status: PARTIAL. Iterates the constructive dated successor and imports Stage 1803; `successor_eq_1803` identifies primitives, state and successor coordinates with that module. Corrected witness `S = 3/4`, `ph = 1/2`. Under named Restrictions (beta > 0, nonnegative endowment/shock/tech, delta/deltaC/lam/retainedShare/alpha/invShareK in [0,1]) derived outcomes are nonnegative, and a viable state (nonnegative K, Kc, ownership simplex) with positive base legacy + retained + S has a viable successor; strict share positivity when legacy + retained > 0 and incumbent shares > 0. Zero base is NEGATIVE: shares are 0/0 = 0, not a simplex. Path viability by induction given nondegeneracy at every date. Kernel invariant and maximal under time-homogeneous primitives (shock/endowment constant in date).

Boundedness separate from discounted-shadow TVC: neither implies the other (bounded constant capital with patience 1 and unit shadow ratio fails TVC; patience 1/2 unit ratio satisfies TVC while 2^t capital is unbounded, Stage 1801). Each recovered only under named extra restriction: contraction q in [0,1] bounds capital, q < 1 sends capital to 0; beta in [0,1) plus supplied uniform shadow-ratio bound gives TVC. Neither derived from primitives in general.

Restricted Strong legs derived on the constructive path: viability, budget, household log optimum (Stage 1786 composed), goods accounting, ph = S/(S+R) < 1 and clearing in positive regime, sector sum (capacity total nonzero), restricted entry rule iff, successor share < 1 (Stage 1801 postIssuance_bound composed; lam < 1, at least two holders, S > 0). Witness: output 3, S = 3/4, retained 3/4, ph = 1/2, successor K = 5/4, successor and date-one path viable.

Not claimed / OPEN: Euler leg (candidate c' = beta*(1/ph)*c fails at witness, 15/8 vs 3/2), firm MPL optimisation (alpha share-rule wage 3/4, not shock*techA = 2), governance menu/ballot derivation, uniform contestability floor, general Strong existence, derivation of boundedness/TVC or of the nondegeneracy/contraction/shadow bound from primitives. Residual recount unchanged: 0 closed-conditional, 2 NEGATIVE-bounded, 10 PARTIAL (12 survivors). No upgrade.

Connect round deprecation: `claimPrice`, `sector` and
`active` are abbreviations of the Stage 1803 definitions
under `to1803Prim`/`to1803State`; the restated copies are
deleted. Theorem names and statements unchanged. The
`Prim`/`DatedPrimitives` types are not merged. Regression
tests: `EligibilityIdentification`, `Join1806To1810Path`.
Status remains PARTIAL, counts unchanged 0 / 2 / 10.

Correction (fix brief): Residual recount is a bookkeeping count bundled with obstruction legs, not the restricted headline. Witness one holder, does not apply restricted headline. Two-holder witness OPEN.
