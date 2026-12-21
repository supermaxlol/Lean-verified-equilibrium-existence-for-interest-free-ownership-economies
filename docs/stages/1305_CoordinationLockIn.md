# Stage 1305: Coordination lock-in

**Label: PARTIAL, principal NEGATIVE.** Integrated in v2.31, compiled in the library; CI is
the integrated library build.

## What is proved

The alternative arrangement's value depends on how many switch:
a switcher when `m` agents in total switch receives
`vB m - exitCost`; a stayer receives `vA`. The threshold form `vB`
is supplied (network/thickness externality; no such object exists
in the base, and no monotonicity is assumed).

- `all_stay_equilibrium_iff`: all-stay is an equilibrium iff a lone
  switcher does not gain, `vB 1 - exitCost ≤ vA` — exactly Stage
  1303 `Stays` at the lone-switcher value.
- `all_leave_equilibrium_iff`: all-leave is an equilibrium iff
  `vA ≤ vB n - exitCost`.
- `two_equilibria`: both hold with the second strict ⇒ both
  profiles are equilibria and all-leave Pareto-dominates all-stay
  gross and net.
- NEGATIVE `no_individual_escape` (headline): no single agent can
  move the economy to the better equilibrium; a unilateral switch
  earns at most `vA`, strictly below the all-leave payoff, and one
  deviation does not reach the all-leave profile (≥ 2 agents).
- `coalition_escape_iff`: a coalition of `m` switching jointly
  gains iff `vA < vB m - exitCost` (Stage 1303 `Leaves` form).
- `basin_widens_in_cost`: all-stay equilibrium at one exit cost
  persists at any larger cost.
- NEGATIVE `coordination_not_cost`: at zero exit cost the Stage
  1303 band is empty, yet `vB 1 ≤ vA < vB n` still gives both
  equilibria with all-leave strictly better. Coordination and cost
  are distinct mechanisms, kept separate for the 1308 capstone.
- `stable_not_better`: Stage 1267 transport — majority beats
  `cycleB`, `cycleB` unbeaten at quota 3/4, Stage 1229 blocking
  minority vetoes without being decisive. Stability ≠ quality.

## Witness

`Fin 3`, `vA = 10`, `vB m = 8 + 2m`, `exitCost = 1`: lone switcher
nets 9 < 10, all switching nets 13 > 10, both equilibria verified
agent by agent, coalition of two already gains (11 > 10, escaping
threshold is two), zero-cost variant still locks in
(`vB 1 = 10 ≤ 10 < 14 = vB 3`).

## Built on

Stage 1303 (`ExitPrimitive.Stays/Leaves/LockedIn`,
`stays_iff_gain_le`, `lockedIn_iff`), Stage 1229
(`ComputeGovernanceCoalitions.Blocking`, `blocking_minority_veto`
via the 1267 bundle), Stage 1267
(`AmendmentCycles.stability_is_status_quo_bias`). Coalitional
migration is new; Stage 1157 disclaims coalitional entry.

## Supplied vs derived

Status remains **PARTIAL**, principal NEGATIVE: the
two-equilibrium characterisation is proved as stated for the supplied
threshold form; where that form comes from is not derived in this
stage.

| Item | Supplied/Derived | Source/notes |
|---|---|---|
| Population `I`, incumbent value `vA`, scalar exit cost `exitCost` | Supplied | Symmetric form as stated; asymmetric values beyond this form are not covered |
| Threshold/thickness form `vB : ℕ → ℝ` (alternative's value by number of switchers) | Supplied | Network/thickness externality assumed as a function; no such object is derived from the base and no monotonicity is assumed |
| `switchCount`, `payoff`, `Equilibrium` | Derived (defined here) | Definitions of this stage: switcher receives `vB (switchCount s) - exitCost`, stayer receives `vA`; equilibrium is no gain from flipping alone |
| Lone-switcher inequality `vB 1 - exitCost ≤ vA`, full-coordination inequality `vA < vB (card I) - exitCost`, `0 ≤ exitCost`, `2 ≤ card I`, coalition size `m`, cost comparison `exitCost ≤ exitCost'` | Supplied | Hypotheses of `two_equilibria`, `no_individual_escape`, `coalition_escape_iff` and `basin_widens_in_cost` respectively; the zero-cost hypotheses `vB 1 ≤ vA < vB (card I)` are supplied in `coordination_not_cost` |
| All-stay / all-leave equilibrium characterisations, two equilibria with all-leave Pareto-better gross and net, no individual escape, coalition escape threshold, basin widening in cost, coordination lock-in at zero cost | Derived | Proved here from the supplied form and hypotheses above |
| Stage 1303 `Stays`/`Leaves` form and empty lock-in band at zero cost | Derived (cited) | Stage 1303 `stays_iff_gain_le` / `costless_limit`; the all-stay condition is `Stays` at the lone-switcher value, cited not re-derived |
| `stable_not_better` governance facts (majority beats `cycleB`, unbeaten at quota `3/4`, blocking minority vetoes without being decisive) | Derived (cited) | Stage 1267 `stability_is_status_quo_bias` with Stage 1229 blocking form; transported, not re-derived |
| Witness numbers: `Fin 3`, `vA = 10`, `vB m = 8 + 2m`, `exitCost = 1` (and zero-cost variant) | Supplied (exhibit) | Chosen numbers; both equilibria, escaping threshold of two and zero-cost lock-in at those numbers are derived in `coordination_witness` |
| Origin of `vB`, coalition organisation/enforcement, dynamic selection of an equilibrium, welfare after exit-cost incidence is priced, population dynamics | Remainder | Not modelled here; escape being coalitional is proved, organising the coalition is not |

## Not claimed

That all-leave is reached by any dynamic process, that a coalition
can organise or enforce joint switching, asymmetric values beyond
the stated form, or welfare once exit-cost incidence
(destroyed vs transferred, Stage 1303) is priced. Where `vB`
comes from is supplied, not derived. Population dynamics open.

## Risks for CI

`Finset.sum_eq_single` side goals in `switchCount_lone_deviation`;
`simp only` unfolding of `payoff`/`Function.update` in the
equilibrium characterisations; cast normalisation in witness
`norm_num` goals (`8 + 2 * ((3 : ℕ) : ℝ)`); projection indices
into `stability_is_status_quo_bias` (checked against statement:
`.1`, `.2.1`, `.2.2.2.2`); `Classical.arbitrary I` in
`coordination_not_cost` needs the `Nonempty I` instance in scope.

## Backfill audit (routine, additions only)

The thematic witness/NEGATIVE pair was already present
(`coordination_witness`, `no_individual_escape`,
`coordination_not_cost`), but no witness applying the headline
by name together with a same-model NEGATIVE dropping one named
hypothesis was explicit. Added, additions only, no weakening
and no label upgrade (still PARTIAL, principal NEGATIVE):
`two_equilibria_witness_1305` applies `two_equilibria` by name
at the `Fin 3` witness numbers; `negative_drop_hlone_1305`
drops the named hypothesis `hlone` at `vA = 8` (other
hypotheses hold, all-leave still an equilibrium, all-stay not
an equilibrium). Each carries a qualified `#print axioms`.
Not compiled locally; CI is the verdict.
