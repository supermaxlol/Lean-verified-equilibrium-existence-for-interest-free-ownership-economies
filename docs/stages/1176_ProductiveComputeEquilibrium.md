# Stage 1176: Productive-compute equilibrium (first working model)

Module: `formal/ProductiveComputeEquilibrium.lean`
Namespace: `ProductiveComputeEquilibrium`
Status: **PARTIAL**

Assembly stage. Stages 1171–1175 are joined into one equilibrium
object: resource costs deducted exactly once (1171), household
compute spending derived (1172), investment funded from saving and
retained cash (1173), goods, labour and compute clearing jointly
(1174), and a positive stationary state reproducing both capital
stocks (1175), on Stage 1147's dated compute transition and Stage
1150's replacement accounting. Interest-free throughout.

This is the first working model, explicitly not the Stage 1186
complete endogenous reproducing economy. It inherits log utility,
full goods-capital depreciation, common patience, fixed labour
(`L = 1`), slack operator capacity, and a supplied allocation of
saving between the two capital stocks. Coupled transition convergence
is not claimed (Stage 1175 `legs_converge` covers the inherited legs
separately). The roadmap stages not absorbed by 1171–1175 —
input–output network, endogenous compute productivity, value-added
distribution: are recorded here as post-1176 extensions requiring a
renumbering decision, not silently dropped.

**Supplied:** `A α β γ`, unit cost `uc` with input prices `q a`
pricing it, investment share `lam`, hardware price `ph`, outflow
rates `δw δr δo`. **Derived:** stationary stocks, prices, quantities,
funding, reproduction identities.

## Results

- `ProductiveComputeEq`: stationary equilibrium object: joint
  clearing (1174), funding identity (1173), zero compute replacement
  shortfall (1150), positive stocks.
- `productive_compute_assembly_supplied_allocation` (headline): existence in the
  Stage 1175 parameter region at the closed-form state
  `(KsC, Cs, Kcs)`, clearing every date on the constant path.
  Construction by assembly; no new analysis.
- `reproduction_identities`: Euler exhaustion, factor incomes equal
  net output, household spending is compute's Euler share, investment
  equals saving plus retained cash with no external financing term,
  replacement shortfall zero: each arrow cited to its stage.
- `worked_example`: `A = 4, α = 1/2, γ = 1/4, β = 2/3, uc = 1` gives
  `K* = C* = 1`, `Y* = 4`; `lam = 1/2, ph = 1`, total outflow `1/2`
  gives `Kc* = 1`; consumption `2`, total funding `3/2`. All numbers
  compiler-checked (`norm_num` after unfolding the closed forms).
- `boundaries` (NEGATIVE bundle, by citation): `compute_not_free`
  (1171), `spending_not_quantity` (1172),
  `unfunded_investment_impossible` (1173),
  `clearing_without_funding` (1174), `stationary_not_free` (1175),
  `owners_not_pinned` (1146).
- `regressions`: `γ = 0` recovers Stage 1131's `Ks` (1175
  `zero_gamma_recovers`); `C = 0` with `γ > 0` gives zero output and
  does not recover the two-factor economy (1167 essentiality): the
  exact difference from Stage 1146's undeducted-cost accounting.

## Acceptance against the Stage 1186 target

Met: closed production, joint clearing, positive stationary
reproduction, funding identity, worked example. Partial: households
(log, common patience, fixed labour), firms (capacity allocation
supplied), ownership (split non-unique, accepted), dynamic
consistency (full goods depreciation). Wave 4 (1177–1186) removes
exactly these restrictions. Release gate v2.32 follows this stage:
joint import build, axiom audit, manifest, full-library build.

## Verification

Integrated in v2.31, compiled in the library: Stages 1174–1175 are not in `formal/`,
so integration build / CI compiles the integrated library. No sorry/admit;
`#print axioms` per declaration.

## Batch F hollow audit

PARTIAL assembly. Saving allocation between stocks is supplied, with log utility, full goods depreciation, common patience and fixed labour. Coupled transition convergence is OPEN. Exact construction: savings is set equal to the investment bill and retained is zero. Funding identity holds by construction. Derivation from household and operator budgets is OPEN. Reproduction legs 3 to 5 are field projections.
