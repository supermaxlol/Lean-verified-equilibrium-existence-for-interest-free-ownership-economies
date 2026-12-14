# Stage 1290 — FinalCapstone

Label: **PARTIAL** (assembly only). Module:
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

## Declarations (7)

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

## Witness panel, not one economy

Landed witnesses are incompatible by proved dichotomies:
M4/M5 chain at a singleton holder, unit stocks, zero
issuance; ownership at two holders with unequal patience;
majority cycle at three holders, equal shares, abstract
payoff; safeguards at four holders; equal vs unequal
patience; `lam = 1` concentration vs `lam < 1` floor;
majority cycle vs supermajority stability vs quota-one
paralysis; closure absorbing vs unsustainable under entry
floor; stationary constant path vs grant/amendment/luck
movement; degenerate kernel vs two-state shocks; curvature
above one multiplicity vs unit curvature; taste interior vs
full taste; forever-viable vs shock below upkeep. A unified
nondegenerate witness would be its own stage; not attempted
here, per design.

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

## Risks (not compiled; CI is first compiler)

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
- `FinalAssumptions` packages are separate instantiations
  by design (panel honesty); if a single-economy join is
  wanted it is a new stage, not a silent identification
  here.
