# Stage 1807: ESC successor base, s_eq dependency, restated Strong target

Status: PARTIAL. Counts unchanged 0 closed / 2 NEGATIVE / 10 PARTIAL, no
upgrade. File:
`RestatedStrongTarget1807.lean`, importing `CanonicalBridge1804`
(Stage 1803 constructive dated economy plus Stage 1804 canonical bridge).

Governing semantics, unchanged: one dated economy, beta is patience,
saveRate is the derived log-regime optimum `beta / (1 + beta)`, saving
amount `a_i = saveRate_i * income_i`, aggregate saving `S = sum a_i`,
omega allocation meaningful only for `S > 0`, successor base is
depreciated legacy value plus retained earnings, goods investment
`I = S + R`, claim price `ph = S / (S + R)` in the positive regime,
zero regime separate (explicit nonzero hypotheses).

## Definitions

- `escBase par t z := legacyValue par z + retained par t z`: the ESC
  successor base, incumbent claim base in the Stage 1803 successor
  share rule. Not the canonical esc book stock `K + Kc`.
- `escPost par t z := escBase par t z + aggregateSaving par t z`:
  post-issuance stock, denominator of the successor share rule.
- `RestatedStrongTarget par t z`: conjunction of derived legs only:
  budget for every holder, goods accounting, claim clearing, sector
  sum, ESC stock-flow, successor claim accounting for every holder,
  household log optimum leg. No legacy `s_eq`, no esc book-stock
  identification, no supplied outcome field.

## Theorems

- `esc_stock_flow`: successor `K + Kc = escPost`. Successor capital is
  legacy plus split investment, investment is `S + R`, total is legacy
  plus retained plus `S`.
- `successor_claim_accounting` (hypothesis `escPost ≠ 0`): successor
  share times `escPost` equals `escBase * x_i + lam * a_i +
  (1 - lam) * S / card I`. The successor share rule cleared of its
  denominator.
- `seq_iff_gap`: Stage 1804 `SEqCondition` holds iff
  `S - (sum beta_i x_i) * profit = ((sum beta_i x_i) - 1) * (1 - delta) * K`.
  Dividend plus retained is profit, so legacy `s_eq` is exactly one
  scalar gap equation in derived quantities.
- `homogeneous_aggregateSaving`: if every beta equals `b` and shares
  sum to one, `S = (b / (1 + b)) * (dividend + sum endowment +
  card I * wage)`, the common saving rate times total income.
- `seq_homogeneous_iff`: homogeneous `s_eq` restated purely in
  primitives by composing the two results above.
- `restated_target_PARTIAL` (headline): in the explicit domain
  (shares sum to one, total capacity nonzero, investment nonzero,
  `escPost` nonzero) the restated target holds for every dated state.
- `witness_restated`: headline applied at the Stage 1803 witness, with
  `S = 3/4`, `ph = 1/2`, `escBase = 7/4`, `escPost = 5/2`, successor
  capital total `5/2`.
- `legacy_not_restated`: the same witness satisfies the restated
  target while failing legacy `s_eq`, failing canonical
  `DateEquilibrium`, and having esc book assets `2 ≠ escBase = 7/4`.
- `legacy_base_NEGATIVE`: with two holders (`witnessPar2` /
  `witnessState2` from Stage 1804) the esc book base and successor
  base give different successor shares, so canonical
  `SuccessorEquilibrium` fails; plus witness `s_eq` failure and
  esc assets different from `escBase`.

## Four tests

1. Witness: `witness_restated` applies the headline at concrete
   Stage 1803 primitives and state and checks the concrete values
   `S = 3/4`, `ph = 1/2`, `escBase = 7/4`, `escPost = 5/2`,
   successor capital total `5/2`. Non-vacuous: domain hypotheses are
   discharged by computation, not assumed.
2. NEGATIVE: `legacy_base_NEGATIVE` (two-holder successor shares
   differ under esc book base versus `escBase`; witness `s_eq` fails;
   esc assets `2 ≠ 7/4`) and `legacy_not_restated` show the legacy
   `s_eq` and esc timing identification are real obstructions, so the
   restated target is strictly weaker than the legacy target and the
   gap is exhibited, not hidden.
3. Composition: headline uses Stage 1803 `budget`,
   `goods_accounting`, `claimPrice_clearing`, `sector_sum`,
   `household_optimum`, and `investment_split` (inside
   `esc_stock_flow`); `seq_iff_gap` unfolds Stage 1804
   `SEqCondition`; witness and NEGATIVE compose Stage 1803
   `witness_concrete`, Stage 1804 `witness_concrete` and
   `obstructions_NEGATIVE`. Nothing is rederived.
4. Hollow: every conclusion is a derived identity or inequality about
   defined functions of primitives, date and state. `escBase` and
   `escPost` are definitions, not supplied fields; the target
   predicate contains no hypothesis-shaped leg; `s_eq` is characterised
   exactly (`seq_iff_gap`) rather than assumed, and its failure at the
   witness is proved. General Strong existence is not claimed.

## Compile evidence

`~/workspace/lean-local-check/check.sh RestatedStrongTarget1807.lean`
exit 0, 0 warnings, wall 5s against existing 1803/1804 oleans.
`#print axioms` for `restated_target_PARTIAL`, `seq_iff_gap`,
`witness_restated`, `legacy_not_restated`, `legacy_base_NEGATIVE`:
only `propext`, `Classical.choice`, `Quot.sound`. No sorry, no admit,
no em dash character, header copyright and author Shehzad Ahmed.


Two finish lines: engineering verification is separate from the research target, one minimal heterogeneous productive and compute economy on a single recursively reproducing endogenous path with household and firm optimisation, production, distribution, saving, investment, ownership, prices, clearing, successor, viability and TVC derived. This stage is PARTIAL against that target.

Audit repair: `escBase_eq_legacyBase` identifies the successor base with Stage 1805 `legacyBase`; `zero_investment_NEGATIVE` drops the nonzero-investment hypothesis and claim clearing fails at investment 0, saving 3/2. Domain remains the algebraic nonzero regime.
