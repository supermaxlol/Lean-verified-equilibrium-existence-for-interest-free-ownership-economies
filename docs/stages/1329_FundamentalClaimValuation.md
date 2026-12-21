# Stage 1329 — FundamentalClaimValuation

**Label: PARTIAL.** Milestone 3 (infinite horizon), target 1329.
Not compiled in this round; CI compiles the integrated library.
Manifest, lakefile and axiom-log entries follow CI confirmation.
No local verdict is claimed.

## Gap addressed

Stage 1272 proved claim price equals fundamental value under a
named pricing regime (`FiatNoBubble.Prices` as hypothesis) plus
a non-negative-distribution hypothesis. The map gap: derive the
pricing regime per date, and state the bubble boundary in the
canonical economy. Base: Stage 1210 risk-adjusted valuation,
Stage 1272 claim price = fundamental under the named regime,
Stage 1037 no-bubble.

## Route

Canonical claim price is constant `par.ph`, type `i`'s discount
factor is `(par.βi i)^t` (Stage 1272 `claimPrice`/`sdfOf`), so
per-date pricing collapses to one scalar condition:
`(eq.sel (t+1)).D = par.ph * (1 - par.βi i) / par.βi i`,
necessary and sufficient at every date. Distribution
non-negativity is the Stage 1255 regime field `hD`, carried by
the Stage 1271 equilibrium at every date — Stage 1272's `hdiv`
hypothesis discharged. Transversality is Stage 1272 derived.
Stage 1210 `value_fixed_point` identifies the discounted sum of
the constant required stream with `par.ph`.

## Declarations (12, each with qualified `#print axioms`)

- `requiredDividend` — distribution level the constant claim
  price requires at type `i`'s patience.
- `dividend_nonneg_of_regime` — `0 ≤ dividendOf` at every date
  from regime field `hD`; no `hdiv` hypothesis.
- `pricing_iff_required` — Stage 1272 pricing regime for type
  `i` iff distribution from date one on is exactly
  `requiredDividend par i`, per date both directions.
- `requiredDividend_pos` — required distribution strictly
  positive at valid parameters.
- `pricing_unique_patience` — two types both pricing the claim
  have equal patience; at most one patience level prices it.
- `PricedClaim` — supplied package: canonical equilibrium,
  pricing type, per-date distribution condition. Each field own
  line and type.
- `fundamental_claim_valuation` (headline) — pricing, claim and
  household transversality, price = discounted dividend sum at
  every date (bubble term zero), distribution constant at the
  strictly positive required level, Stage 1210 discounted sum
  of the required stream = `par.ph`, no different-patience type
  pricing the same claim.
- `bubble_boundary` — finite form: discounted price = first `n`
  discounted dividends + discounted terminal price (the whole
  bubble); with transversality, fundamental sum; zero-dividend
  plus transversality, price zero everywhere.
- `bubble_boundary_negative` (NEGATIVE) — Stage 1272 bubble
  without transversality retained verbatim; positive constant
  price with zero dividend not priced (Stage 1037); stationary
  witness numbers: required distribution `1`, stationary
  selection distributes `1 / 2`, date-zero pricing equation
  fails — equilibrium alone does not supply pricing.
- `distinct_patience_not_both_priced` (NEGATIVE) —
  contrapositive of `pricing_unique_patience`.
- `fundamental_witness` (non-vacuity) — Stage 1271 witness
  equilibrium with derived transversality and non-negative
  distributions; numeric instance patience `1 / 2`, price `1`,
  constant distribution `1`: pricing, transversality,
  fundamental sum every date, Stage 1210 discounted sum `1`,
  required distribution at stationary parameters `1`. Does not
  assert the canonical distribution equals the required level.
- `pricing_iff_required_witness` — pricing characterisation and
  positive required distribution at the concrete infinite
  equilibrium. This is not a witness for the headline
  `fundamental_claim_valuation`: no concrete `PricedClaim` is
  exhibited, so the headline witness remains OPEN.

## Supplied vs derived

Supplied: Stage 1271 infinite equilibrium, parameter validity,
and the `PricedClaim` per-date distribution condition — the
exact content of the pricing regime. Derived: pricing equation
from that condition and conversely, distribution
non-negativity, transversality, fundamental identity every
date, required-level positivity, patience uniqueness, Stage
1210 discounted-sum value, bubble boundary.

## Not claimed

Distribution condition derived from household/firm choices or
from equilibrium alone (NEGATIVE shows it can fail at witness
numbers) — hence PARTIAL. General consumption-path discounting
beyond Stage 1272 stationary form; claim-price formation away
from `par.ph`; Stage 1210 state-price covariance leg joined to
canonical distribution (no `sel.D` = Stage 1126 owner-claim
identification in base); aggregate fundamental equality at one
date implying per-date pricing; price discovery; welfare
optimality; any number about a real economy.

## Risks for CI

- `hprice t` / `show` unfolding of `sdfOf`/`claimPrice`/
  `dividendOf` in `pricing_iff_required` (definitional, as in
  Stage 1272's own unfoldings).
- `ring_nf at hcancel ⊢` then `linarith` closing
  `D * βi = ph * (1 - βi)` from `ph = βi * (ph + D)`.
- `field_simp` shapes in `pricing_iff_required` reverse leg,
  `pricing_unique_patience` (`mul_div_assoc` rewrites, then
  cross-multiplication), and the headline discounted-sum leg
  (`sub_ne_zero.mpr (ne_of_lt (V.hβi1 F.i))` for `1 - βi ≠ 0`).
- `value_fixed_point` applied with `(0 : ℕ →ᵇ ℝ)` dummy bounded
  sequence and conjunction projection `.2.2.2.1` for the
  discounted-sum leg, in headline and witness.
- `norm_num [stationaryParams]` computing
  `requiredDividend stationaryParams 0 = 1` (projections
  `ph = 1`, `βi 0 = 1 / 2` of the anonymous-constructor
  parameter literal); `stationarySelection.D = 1 / 2` by `rfl`.
- Witness tuple destructuring of `finite_to_infinite_witness`
  copied from Stage 1272's `transversality_witness` pattern.
- `subst hdEq` in `bubble_boundary` zero-dividend leg, with
  `hprice`/`hT` transported along `d = fun _ => 0`.

## Priority 1 and 3 audit

Label before and after: PARTIAL (formal header and this note agree).

Witness. `pricing_iff_required_witness` applies the pricing characterisation at the concrete infinite equilibrium.

NEGATIVE. `bubble_boundary_negative` and `distinct_patience_not_both_priced` are the negatives.

OPEN remainder. OPEN. No concrete `PricedClaim` is exhibited. The supplied dividend condition is not discharged at the witness equilibrium.
