# Stage 1303 — Exit primitive

Label: **PARTIAL** (definitions + band characterisation proved as
stated; exit cost and arrangement values supplied primitives).
20 declarations, each with qualified `#print axioms`.
Module: `ExitPrimitive.lean` (integrated; CI compiles the library).

## Question

Lock-in needs an object before a theorem. The base has arrangement
values (1264, selection-dependent), a participation predicate
(1198), and an operator hysteresis band (1157), but no exit cost,
no switching gain, and no statement that an agent stays in a worse
arrangement because leaving costs more than the gain. This stage
supplies the primitive; 1304–1307 build on it.

## Results

- `gain`, `Stays`, `Leaves`, `LockedIn` — gain `vB i - vA i`;
  stays iff `vB i - exitCost i ≤ vA i` (ties stay); locked in iff
  better gross and stays.
- `stays_iff_gain_le`, `leaves_iff_gain_gt` — band characterisation:
  stay iff gain ≤ exit cost; leave iff gain > exit cost.
- `lockedIn_iff` — locked in iff gain in `(0, exitCost i]`, right
  endpoint included.
- `band_nonempty_iff` — some values lock in iff exit cost positive.
- `hysteresis_both_stay` — both incumbents stable iff gain in
  `[-exitCost i, exitCost i]`; history selects.
- `costless_limit` — zero cost recovers free switching by gain sign;
  nobody locked in.
- `stays_participates_form` — Stage 1198 `Participates` form,
  outside option net of exit cost.
- `menu_values_stay_iff` — at Stage 1264 fixed-rule equilibria,
  staying is equilibrium-value gain ≤ exit cost; selection named.
- `band_of_operator_hysteresis` — Stage 1157 `hysteresis_band`
  transported: rent in the wedge is a locked-in exit problem.
- NEGATIVE `value_not_choice` — values 10 vs 11 stay at cost 2,
  leave at cost 1/2; value ranking alone does not determine the
  arrangement (1264 selection-dependence is a second failure).
- NEGATIVE `exit_cost_not_transfer` — destroyed vs transferred cost:
  agent equally well off, totals differ by exactly the cost
  (9 vs 11 at `vB = 11`, cost 2); incidence differs.
- `exit_primitive_witness` — gain 1; locked in at cost 2, stays at
  endpoint cost 1, leaves at 1/2 and at 0; both-direction hysteresis
  at cost 2. All hypotheses discharged with numbers.
- Backfill pair: `band_backfill_witness` applies the headline
  `band_nonempty_iff` by name at exit cost `2`;
  `band_backfill_negative_exit_cost_pos` (NEGATIVE) is the same
  model with the single named hypothesis `0 < exitCost i` dropped
  (exit cost `0`), where no values lock the agent in.

## Supplied vs derived

| Item | Supplied/Derived | Source/notes |
|---|---|---|
| Arrangement values `vA vB` | Supplied |  |
| Per-agent exit cost | Supplied | Nonnegativity needed only for band content, not the equivalences |
| Menu selection in the 1264 leg | Supplied |  |
| Band | Derived |  |
| Hysteresis | Derived |  |
| Costless limit | Derived |  |
| Incidence gap | Derived |  |

## Not claimed

Dynamic optimality (1304), coordination (1305), affordability
(1306), governance protection (1307), any particular exit cost.
Entry/exit of types remains open (1260).

## Risks

Not compiled locally (no toolchain/oleans); CI integrated library build.
Fix-forward spots: `simp` closing `stays_participates_form`
(Unit sum), beta redexes in witness/`value_not_choice` norm_num
goals, section-implicit named args on `hysteresis_band`
(`F S T j` supplied), instance matching in `menu_values_stay_iff`
against 1264's variable binders.
