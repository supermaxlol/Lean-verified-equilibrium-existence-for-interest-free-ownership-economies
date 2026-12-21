# Stage 1290 — FinalCapstone

Label: **PARTIAL** (assembly; headline hypothesis inhabited
at two holders and two states, witness panel for the
boundary regimes). Module:
`formal/FinalCapstone.lean` (draft at
`drafts/1290/FinalCapstone.lean`). Seventh assembly capstone
(1246, 1256, 1263, 1270, 1276, 1284, 1290); what is new is
the join across milestones in one named regime, nothing
else. Milestone 1 is a release checklist and enters the
header only.

## Named regime

Grant/floor regime: constant `γ > 0`, constant `lam` with
`0 ≤ lam < 1`, positive equal-part floor. The concentration
regime (`lam = 1`) is a boundary leg evaluated at the Stage
1263 witness (patient share tends to one); a fixed positive
floor and concentration to one cannot both hold and are
never conjoined about one path.

## Declarations (7 + joint witness)

- `FinalAssumptions` — supplied packages, each field own
  line/type. Milestone 2, 5 and 6 packages are separate
  instantiations; the one stated join is the governed leg
  running at the Milestone 5 parameters and domain bounds.
  No consistency field; no share-consistency field (shares
  realised by definition, Stage 1270).
- `final_capstone` — headline conjunction, one leg-block
  per milestone: M2 successor/floor at `γ` (1263); M4
  governed existence, subgame-perfect at realised shares,
  value-sum identity (1270); M5 infinite path at unit-cost
  price with derived transversality (1276); M6 pathwise
  derived context, infinite equilibrium with uniform
  bounds, invariant grid law (1284); M7 floor never binds
  interior (1285), mixed stationary voting equilibrium
  exists (1287), amendment cycle stationary and never
  settling (1288), entrenchment absorption/non-paralysis
  (1289).
- `acceptance_tests_final` — witness panel in landed form
  (1263, 1270, 1276, 1284, 1285, 1287, 1289), cited not
  re-derived.
- `boundaries_final` — NEGATIVE bundle of components:
  pure fixed point may not exist (1285); governed clearing
  can fail (1270/1253); equilibrium not unique and
  invariant law not equilibrium (1287); no floor, every
  fixed quota fails; no self-entrenchment (1289); no value
  at discount one (1287).
- `worked_example_final` — evaluated numbers: successor
  `![3/8, 5/8]`, floor `12/55`, aggregate patience `3/4`
  gap `1/12`, cycle value `18/7`.
- `final_regressions` — 1285 constant-rule/equal-patience
  forms; 1288 finite cycle not channel-realisable; 1289
  quota-one paralysis, appeal theatre, cap veto player.
- `final_assumptions_witness` / `final_capstone_witness` —
  joint witness at `I = Fin 2`, `S = Fin 2`: duplicated
  stationary economy (shares `![1/2, 1/2]`, unit stocks,
  labour `1/4`), duplicated two-state stochastic agent
  (`B = 5`), governance compatibility at the same
  parameters/bounds with constitution moving (both holders
  decisive together at quota `1/2`), `γ = 1/4`, `lam = 0`,
  Markov discount `1/2`, entrenchment floor `1/4`, quota
  `3/4`. Headline applied; successor `![3/8, 5/8]`, price
  `1`, governance move evaluated.
- `no_complete_economy_claim` — NEGATIVE honesty bundle:
  cycle never settles, no canonical clearing price
  (1283), floor welfare sign ambiguous (1286), pure fixed
  point may not exist (1285).

`#print axioms` on every declaration. No sorry/admit, no
variable named with the Greek lambda letter, structure
fields each own line/type, named arguments on
section-implicit citations (`floorOf (I := …)`,
`self_entrenchment_impossible (I := I)`,
`entrenchment_regressions (I := I)`,
`cycle_is_stationary_equilibrium (β := 1/2)`).

## Joint witness, and witness panel for the boundaries

`final_assumptions_witness` inhabits `FinalAssumptions` at
`I = Fin 2`, `S = Fin 2`, `κ = J = Fin 1`, `P = Unit`,
`SG = Fin 2`, `G = Fin 3`. Construction: duplicate the
singleton stationary holder into two identical holders
(masses/shares `![1/2, 1/2]`, hours `1/4` each; per-type
formulas read masses only through `x i / μ i = 1`, so every
aggregate keeps its singleton value: labour `1/4`, compute
quantity `1`, output `4`, expenditure `7/2`, allocation
`1/2`, funds `1`, unit stocks); duplicate the two-state
stochastic witness agent (`B = 5` rechecked); governance
game at the same parameters/bounds, challenger adopted at
date 0 by the full pair (quota `1/2` unchanged, both
strictly prefer through the distribution channel), resting
thereafter; `γ = 1/4`, `lam = 0`; Markov discount `1/2`,
quota `1/2`; entrenchment equal shares, floor `1/4`, quota
`3/4`, constant constitution. `final_capstone_witness`
applies the headline and evaluates successor
`![3/8, 5/8]`, price `1`, governance move. One correction
against the duplication specification: aggregate saving
share `s = 1/2`, not `0` — validity requires `0 < s`; no
other field reads `s`.

The panel remains for boundary regimes, incompatible by
proved dichotomies: equal vs unequal patience; `lam = 1`
concentration vs `lam < 1` floor; majority cycle vs
supermajority stability vs quota-one paralysis; closure
absorbing vs unsustainable under entry floor. Packages are
separate instantiations at shared types beyond the stated
joins; no single economy at panel numbers is claimed.

## Hypothesis table (item / source / status)

| Item | Source | Status |
|---|---|---|
| Parameters + validity | 1256/1263/1276/1284 packages | supplied |
| Menu, agenda, voting rule, payoff channels | M3 game, 1253/1266 | supplied throughout |
| Domain bounds + positive floors | 1254 via 1276/1284 | supplied |
| Good-set closure | 1256 remnant | open; does not enter (basin path already derived-step) |
| Selection rule | 1271 via 1276 basin | supplied in basin |
| Shares consistency | 1270 realised game | derived (definitional) |
| Compatibility of governance successors with clearing path | 1270 | supplied, named; necessity in form proved |
| `par.κ = weightsOf par` identification | 1249/1257 | supplied modelling choice (M2 package) |
| Regime `γ > 0`, `0 ≤ lam < 1` | 1285 floor regime | named in statement |
| Quotas: menu/amendment/access, Markov `q ≥ 1/2`, entrenchment `q ∈ [1-f, 1)` | 1253/1269/1287/1289 | supplied, three distinct objects |
| Safeguards + menu nonemptiness | 1269 | supplied (boundary legs) |
| Basin monotonicity/crossing | 1274 | supplied in M5 package |
| TVC pricing regime | 1272 | implication antecedent in 1276, not assumed here |
| Kernel, curvature, taste interiority, price floor + adequacy, uniform bounds | 1278/1280 via 1284 | supplied; adequacy implication antecedent in 1284 |
| Grid projection | 1281 via 1284 | supplied modelling choice |
| Floor parameters, smoothing, welfare criterion, saving-share identification | 1285/1286 | supplied, labelled |
| Discount `β < 1`, quotas `≥ 1/2` | 1287 strengthenings | supplied; release-notes list with 1176 `0 < lam` |
| Identity/Sybil, metering/gate truth, fixed population | 1231/1252/1284 | supplied/open; assumed nowhere silently |

## Risks (not compiled; CI compiles the integrated library)

- Conjunction projection indices into cited bundles
  (`hstoch.2.1.2.1`, `.2.2.1`, `.2.2.2.1`; witness
  projections in `worked_example_final` and
  `no_complete_economy_claim`) — checked against landed
  statements, still the main fix-forward spot.
- Restated witness/boundary statements must match landed
  types up to defeq; qualified names supplied throughout
  (`MarkovGovernance.cyclePayG` etc.), matrix literal
  elaboration at `Fin 2`/`Fin 3` as in source modules.
- `obtain ⟨infEq, hstate, hsel, hprice, -, htvc, -⟩` on
  the Stage 1276 headline: trailing pattern takes the
  remaining conjunction.
- Unused-import lint: all ten imports cited by qualified
  name.
- Joint-witness blocks mirror the singleton proofs with
  `Fin.sum_univ_two`; main risks are vector evaluation at
  variable index, defeq transfers (regime at challenger
  state, package defeq across blocks), and `rfl` legs
  through let-bound basin/stationary objects.

## Stricter audit fix

Acceptance panel now spells full concentration leg from Stage 1284.
Acceptance panel now spells headline, `p = 0` exclusion, and moving invariant law from Stage 1287.
Acceptance panel now spells nonconstant absorbing path from Stage 1289.
Boundaries now add no-self-beats and empty decisive negative quota legs.
Boundaries now add safeguarded cycle non-absorption leg.
Final witness now exports pathwise consistency, grid law, Markov equilibrium existence, absorption, and full concentration.
Concentration is a separate panel leg. It is not identified with the joint economy.
Status remains PARTIAL. No complete economy claim. Retained opens stand.

## Backfill audit (witness / NEGATIVE pair)

Check-first: the witness side was already present in strict
form — `final_capstone_witness` applies `final_capstone` by
name at the joint two-holder, two-state witness. The existing
NEGATIVEs (`boundaries_final`, `no_complete_economy_claim`)
are bundles of component boundaries, not a same-model
failure from dropping one named hypothesis, so one NEGATIVE
was added: `entrenchment_without_entQhi_NEGATIVE`. At the
witness entrenchment numbers (equal shares, floor `1 / 4`,
constant constitution) with quota `1` in place of `3 / 4`,
`entSum`, `entFloor`, `entQlo` and the constant-path leg of
`entStep` still hold, the named field `entQhi : entQ < 1`
fails, and the headline's non-paralysis leg fails with it
(strict decisiveness at quota one is `1 < 1`). Additions
only; no label upgrade. Status remains **PARTIAL**, no
complete-economy claim, and tuple identification remains
**OPEN**.
