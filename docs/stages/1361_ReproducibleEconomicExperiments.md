# Stage 1361: Reproducible economic experiments

**Status: PARTIAL.** Milestone 9 (robustness and empirical)
closes. The closure map files 1361 as new: 1095/1096/1098 are
a data/simulation side branch only, and the gap is a versioned
experiment harness outside the theorem library. This stage
states the specification such a harness must record and proves
the determinism half inside Lean; the harness itself (runner,
serialised format, revision checking against a real repository)
stays outside the library and is not claimed.

## The specification

`ExperimentSpec`, every field on its own line:

- `modelVersion`: major, minor, patch, revision string.
- `parameters`: growth, depreciation and reserve share, in
  basis points so transition arithmetic is exact integer
  arithmetic.
- `shock`: magnitude, start period, duration.
- `seedInterface`: seed, generator name, interface version —
  the seed alone does not record the draws.
- `horizon`, `initialState` (capital, reserves).

`spec_ext`: all fields equal implies the specifications are
equal, so recording every field records the experiment. The
module imports nothing; statements are over an abstract pure
transition `ExperimentSpec → Nat → EconState → EconState`, so
any stage's transition can be recorded and replayed under them.

## Determinism and replay

- `runExperiment` / `runFrom`: trace over the recorded horizon.
  `trace_length`: `horizon + 1` states. `trace_head`: starts at
  the recorded initial state.
- `spec_eq_trace_eq`: equal specifications, equal traces.
  `step_agree_trace_eq`: transitions agreeing at every period
  and state give equal traces. A pure transition has no hidden
  input; replay is recomputation, with no tolerance.
- `RecordedRun` (specification beside trace) and `replayCheck`
  (recompute and compare exactly).
  `replayCheck_eq_true_iff`: the check passes exactly when the
  recorded trace is the recomputed one.
  `recorded_run_replay_projection`: replaying the recorded specification
  reproduces the recorded trace.
- `economyStep`: concrete transition. Capital grows and
  depreciates in basis points, loses the active shock; reserves
  gain a basis-point share of capital plus the seed draw
  `seed % 100`, so the seed interface is consumed, not merely
  recorded. The model version field is not read.

## Witness

Version 2.3.0, growth 2000 bps, depreciation 1000 bps, reserve
share 1000 bps, shock 1100 at period 1 for one period, seed 42,
horizon 3, initial capital 10000, reserves 1000.
`replay_specification_witness`: trace capital 10000, 11000, 11000, 12100
with reserves 1000, 2042, 3184, 4326. Net growth
adds 1000 in period 0, the shock exactly offsets the net gain
in period 1, the seed draw adds 42 to reserves each period.
The recorded run passes `replayCheck`.

## NEGATIVE

`replay_not_truth`, three legs:

1. Trace equality does not identify the transition:
   `offPathStep` reproduces the witness trace exactly and
   differs from `economyStep` at capital 1. A replay certifies
   the visited states, nothing off the visited path.
2. Simulation is not proof: in the crash variant (shock 20000
   starting period 3, one past the horizon) capital is at or
   above 10000 at every recorded state (10000, 11000, 12100,
   13310) and is 0 one step past the horizon. A property of a
   finite trace is not a property of the economy.
3. The seed alone does not determine the trace (same seed,
   shock removed, different trace); the seed matters where
   consumed (43 against 42, different trace); equal outputs do
   not certify equal versions (version bumped to 2.3.1, trace
   unchanged, because the transition does not read the version
   field — version is provenance metadata).

## Built on / not claimed

Built on the closure map row for 1361, the Stage 1099 boundary
(empirical checking outside "proved") and the Stage 1360
discipline (consistent is not confirmed). Not claimed: any
experiment run on real data; any trace describing a named
economy; a passing replay showing the model true, parameters
real, or the shock occurred; revision-string verification
against any repository; determinism for rounding or
floating-point transitions, which need their own replay
discipline. Seed recording makes draws a pure function of the
specification only where the transition consumes the seed
through the interface.

## Verification

Standalone compile with `lean` (no imports), before the
Priority 1 and 3 appended pair: clean, no errors
or warnings. Axiom audit at that point: every declaration axiom-free except
`spec_ext`, `replayCheck_eq_true_iff` and
`recorded_run_replay_projection`, which depend on `propext` only. No
`sorry`, no lambda character, qualified `#print axioms` after
every declaration.

## Supplied versus derived

Supplied: the experiment specification itself (model version,
parameters, shock, seed interface, horizon, initial state) and
the abstract pure transition the specification is replayed
under. Nothing in the stage derives the specification from an
economy, and no parameter is estimated from data.

Derived: trace length and head, determinism of replay from
equal specifications, agreement of traces under transitions
that agree everywhere, the replay check passing exactly on the
recomputed trace, and the concrete witness trace. The boundary
is the point of the stage: reproducibility of a supplied
specification is proved; truth of the specification is not.

## Priority 1 and 3 audit

`recorded_run_replays_witness` now applies `recorded_run_replay_projection` to the recorded witness run. `wrong_trace_not_replay_NEGATIVE` alters one recorded state in the same specification. The check then fails. The harness itself stays outside Lean. The stage stays PARTIAL. Declaration count is 29, with 29 qualified `#print axioms` lines. The appended pair was not compiled in this backfill round; CI is the compiler verdict, and no simulation number is proved as a claim about a real economy.

## Priority 2 hollow headline audit

Status: PARTIAL. The headline is a supplied, projection, consistency or bridge bundle where the name now says so.
It is not a derivation of the supplied objects.
Deriving those objects at one tuple, or proving the sharp form where a margin form is used, is OPEN.
