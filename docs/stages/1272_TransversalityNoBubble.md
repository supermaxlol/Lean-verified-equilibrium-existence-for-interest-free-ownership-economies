# Stage 1272 — TransversalityNoBubble

**Label: PARTIAL.** Integrated in v2.31, compiled in the library; CI compiles the integrated library.
Manifest, lakefile and axiom-log entries follow CI confirmation.
Stage 1271 (`FiniteToInfinite`) is a draft at writing time; this stage
imports its interface (`InfiniteEndogenousEquilibrium`,
`finite_to_infinite_witness`) and absorbs any landed difference.

## Results

- `sdfOf par i t = (par.βi i)^t` — household discount factor along a
  stationary consumption path. Non-stationary rescaling by the curvature
  term is named, not proved.
- `claimPrice` — constant issuance price `par.ph`. `dividendOf` — the
  date's distribution (shares sum to one, so per-unit). `HouseholdTVC` —
  discounted terminal holding value vanishes.
- `holding_bounded` — domain simplex bounds holdings in `[0, 1]`.
- `tvc_derived` (headline) — every type satisfies `HouseholdTVC` on any
  Stage 1271 infinite equilibrium, terminal term at most
  `(par.βi i)^t * par.ph`; Stage 1037 `FiatNoBubble.TVC` for the claim.
  Derived from bounded positions, not assumed.
- `corner_and_interior_rates` — Stage 1249 marginal saving rate is zero
  exactly at the no-borrowing corner `β * R ≤ 1`, in `(0, 1)` interior.
  Transversality needs neither; Euler equality not claimed at corner.
- `claim_price_fundamental` — under the named pricing regime
  (`FiatNoBubble.Prices`, Stage 1251 equalisation-or-matching-corner in
  pricing form) and non-negative distributions, discounted claim price
  is the discounted dividend sum; bubble term zero. First connection of
  Stage 1037 to an equilibrium path.
- `bubble_without_tvc` (NEGATIVE) — without bounded positions, positive
  zero-dividend Euler path `p0 * β⁻¹^t` clears per-date conditions and
  violates transversality; bubble terms solve the Stage 1036 recursion;
  with transversality the zero-dividend claim is worth zero.
- `tvc_sufficiency_joined` — bounded assets + consumption floor discharge
  the transversality hypothesis of `HouseholdPlan.optimal`; Euler plus
  derived transversality gives optimality in that class.
- `stationary_regression` — constant dividend price
  `β * d / (1 - β) = d / (R - 1)`, `R = 1 / β`.
- `transversality_witness` — Stage 1271 witness equilibrium satisfies
  all hypotheses, transversality holds; numeric interior (`β=1/2, R=3`,
  rate `1/9`) and corner (`β=1/4, R=3`, rate `0`) instances with
  terminal bounds at dates 0, 1, 2.

## Built on

Stage 1271 (infinite equilibrium, witness), Stage 1254 (domain
simplex), Stage 1249 (marginal saving rate), Stage 1183 (corner),
Stage 1251 (attainability regime), Stage 1037 `FiatNoBubble`, Stage
1036 `ForwardValuation`, Stage 297 (bounded-position shape),
`HouseholdPlan.optimal`. Abstract engines cited, not re-proved.

## Supplied vs derived

Supplied: parameters/validity, Stage 1271 path, pricing regime
condition, non-negative distributions, bounded assets/consumption
floor for sufficiency. Derived: holdings bound, transversality,
fundamental value, bubble exclusion, sufficiency discharge.

## Not claimed

Pricing regime at every date of every equilibrium; general
consumption-path discounting; claim-price formation away from
`par.ph`; Euler equality at the corner; general CRRA optimality
(Milestone 6); welfare in general; any real-economy number.

## Risks for CI

- `InvariantStates` conjunction index for the simplex clause
  (`.2.2.2.2.2`), checked against Stage 1254 source.
- Witness destructuring of `finite_to_infinite_witness` (10 components
  after bounds).
- `field_simp` in the sufficiency bound and stationary form;
  `squeeze_zero_norm` shape follows repo usage.
- Unused-import lint: all five imports used by qualified name.

## Stricter audit fix

Identity terminal-bound legs are removed from the witness.
`sdf_claim_evaluated` adds evaluated legs.
Discount factors are evaluated at dates zero, one and two.
Claim price and dividend are evaluated.
A constant dividend price is evaluated at numbers.
Status remains PARTIAL.

## Backfill check (witness + NEGATIVE pair)

Pair already present; no formal addition made. Witness
`transversality_witness` applies the headline `tvc_derived` by
name at the Stage 1271 witness equilibrium, with evaluated
interior/corner saving rates; evaluated discount/claim legs are in
`sdf_claim_evaluated`, not in the witness itself (correcting the
results list above). NEGATIVE `bubble_without_tvc` drops the
single named bounded-position/domain hypothesis: a positive
zero-dividend Euler price path then violates transversality, while
with transversality the same claim is worth zero. Qualified
`#print axioms` lines: 13. General consumption-path discounting,
claim-price formation away from `par.ph` and Euler equality at the
corner remain OPEN. Label unchanged: PARTIAL, no upgrade.
