# Stage 1192 — Stochastic compute solvency

Module: `formal/StochasticComputeSolvency.lean`
Namespace: `StochasticComputeSolvency`
Status: **PARTIAL**

Wave 5 (stochastic ownership economy, milestone C). Stages 1187–1190
made demand, technology, the joint shock law and the replacement
policy state-contingent; this stage is the solvency leg, and its point
is quantifier discipline. "The project is solvent" has three meanings
under shocks — *pathwise* (every history, every date),
*stationary-law* (on the support of a Stage 1110 law `μ`, equivalently
zero insolvent mass), *in expectation* (expected cash non-negative) —
and this stage proves they are different, with the implication chain
one way and explicit counterexamples the other way. No almost-sure
claim is made anywhere: Wave 5 has no measure on histories, and
almost-sure ruin is named open.

**Supplied:** state-contingent budget flows and net cash flows, the
law `μ`, horizons, the fixed claim `D` where used. Nothing about the
shock law is derived; stationary laws come from Stage 1110.
**Derived:** the implication chain, least reserves for both reserve
concepts, the failure form, the default-mass equivalence, the
separating counterexamples, degenerate regression.

## Results

- `PathwiseSolvent`, `ExpectedSolvent`, `LawSolvent`, `insolventMass`:
  the three quantifiers and the mass on insolvent states, exactly as
  designed. `budgetOf` puts a signed net cash flow path inside Stage
  1149's budget interface (receipts carry the net flow, all other
  lines zero) without changing its cash path.
- `implication_chain` (headline): pathwise ⇒ law-solvent for every
  law ⇒ expected-solvent and zero insolvent mass, under the link
  hypothesis that each state's cash is realised on some history.
  Stationarity is not needed for the implications; it is what makes
  the law the relevant one.
- `expected_solvent_one_step`: expected solvency under a kernel row is
  Stage 1040 `expect` non-negative.
- `reserve_sizing_worst_run`: pathwise solvency to `T` iff opening
  cash covers the largest cumulative prefix deficit over all
  histories (Stage 1149 `solvent_iff_cumulative` history by history) —
  reserve sized from the worst run, not the mean. The Stage 826
  refill reserve (`RepeatedShocks.least_dynamic_reserve`, largest
  window deficit `d`) is characterised separately and implies plain
  solvency via `window_le`.
- `refill_reserve_strict` (NEGATIVE, design correction): the design
  identified the pathwise reserve with the Stage 826 window deficit.
  They differ: net flow `+5` then `-6`, opening cash `1`, is solvent
  at every date (cash `1, 6, 0`) while the window deficit reaches
  `6 > 1`, because early surpluses are not banked above the refill
  target. Both reserves are proved; neither is conflated with the
  other.
- `failure_date_stochastic`: net upkeep (Stage 1156 `netUpkeep`) above
  a floor `s > 0` on a history ⇒ viability fails at some finite
  horizon with the Stage 1156 bound, and `failure_date` names the
  first failing date and binding constraint on that history.
  Pathwise over histories; no almost-sure ruin claim.
- `negative_expectation_positive_mass`: negative expected cash forces
  strictly positive insolvent mass — the finite-horizon, law-level
  form of ruin. Converse false, next NEGATIVE.
- `distributions_state_contingent`: distributions bounded state by
  state (Stage 1149 `distributions_bounded`); a constant rule set at
  expected free cash overdraws by the signed amount `c - F s₀` in
  every below-mean state.
- `distributions_reserve_first_statewise`: Stage B3
  `distributions_only_free` read state by state — owners paid after
  replacement in every state, not on average.
- `ownership_no_default_stochastic`: ownership share `α ≤ 1` of
  realised revenue has zero shortfall at every realisation and empty
  default set (Stage 808 `own_shortfall_zero`, `own_no_default`);
  fixed claim `D` defaults exactly on `{s | R s < D}`, with expected
  shortfall (`public_cost_pos_iff`) and insolvent mass each positive
  iff that set has positive mass. Ownership removes the default
  state; it does not remove the risk.
- `viability_quantifiers`: Stage 1156 `Viable` on every history is
  the pathwise form (`viable_iff_cumulative` and `viable_financeable`
  history by history) and implies law solvency, expected solvency and
  zero insolvent mass of closing cash. Expected viability is strictly
  weaker by the NEGATIVE below.
- `expected_solvent_not_pathwise` (NEGATIVE): two equally likely
  states, cash `3` and `-1`, expected cash `1 > 0`, insolvent mass
  `1 / 2`, neither law- nor pathwise-solvent. Expected solvency
  certifies nothing about survival.
- `law_solvent_not_pathwise` (NEGATIVE): all mass on the good state
  certifies law solvency, expected solvency and zero insolvent mass,
  while the zero-mass bad state is reachable and insolvent.
- `persistent_shortfall_any_quantifier` (retained NEGATIVE): Stage
  1150 `reserve_cannot_fund_persistent_shortfall` on every history —
  no finite reserve funds a permanently negative net cash flow, in
  any quantifier.
- `degenerate_recovers`: constant cash collapses all three
  quantifiers to `0 ≤ c`, insolvent mass `1` iff `c < 0` — the
  stochastic layer contains deterministic solvency.
- `headline_witness` (backfill witness, not compiled in this round,
  no CI verdict in evidence): `implication_chain` applied by name at
  cash `3`/`1` by starting state, `cashS = ![3, 1]`, uniform law on
  `Fin 2`; pathwise solvency gives law and expected solvency and
  zero insolvent mass.
- `hμ_drop_NEGATIVE` (backfill NEGATIVE, not compiled in this round,
  no CI verdict in evidence): same cash and `cashS`, dropping the
  named hypothesis `hμ` (`MarkovStationary.Law μ`) at
  `μ = ![-1, 2]`; pathwise and law solvency hold, expected solvency
  fails. Fifth NEGATIVE in the module, after
  `refill_reserve_strict`, `expected_solvent_not_pathwise`,
  `law_solvent_not_pathwise` and
  `persistent_shortfall_any_quantifier`. Label remains **PARTIAL**,
  aligned with the formal header; manifest/axiom-log counts follow
  CI confirmation.

## Built on

Stage 1149 (`Budget`, `Solvent`, `solvent_iff_cumulative`,
`distributions_bounded`), Stage 1156 (`Viable`, `netUpkeep`,
`viable_iff_cumulative`, `viable_financeable`, `failure_date`,
`finite_reserve_negative_upkeep`), Stage 826 (`RepeatedShocks.d`,
`window_le`, `least_dynamic_reserve`), Stage 1150 (`shortfall`,
`reserve_cannot_fund_persistent_shortfall`), Stage 1040 (`expect`),
Stage 1110 (`MarkovStationary.Law`), Stage 808 (`shortfall`,
`own_shortfall_zero`, `own_no_default`, `public_cost_pos_iff`), Stage
B3 (`distributions_only_free`, via `EscFinancedProject.escBudget`).
All citations with section-implicit parameters supply named arguments.

## Status and limits

PARTIAL: quantifier separation, reserve sizing and default-mass
equivalence for finite shock states and supplied flows. Almost-sure
ruin is explicitly open (needs a measure on histories; Wave 5 does
not construct one). The law `μ` and state-contingent flows are
supplied, not derived from the Stage 1186 economy — that assembly is
Stages 1193–1196. Expected solvency, and solvency under one stationary
law, do not imply survival on any particular history; both gaps are
proved, not just noted. Dividends and reserves are not insurance. No
claim about a real project or a real economy.
