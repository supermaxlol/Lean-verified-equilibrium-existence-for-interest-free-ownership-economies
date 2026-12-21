# Stage 1308: Lock-in capstone

**Status: PARTIAL** (assembly of Stages 1303–1307, each PARTIAL).
Module: `LockInCapstone.lean`, namespace `LockInCapstone`,
11 theorems, qualified `#print axioms` on each.

## What is proved

Persistence in a worse arrangement has four separate channels,
kept separate throughout — no merged lock-in predicate:

1. **Individual** (`individual_channel`, Stages 1303–1304):
   locked in iff gain positive and at most exit cost; strictly
   inside the band staying is optimal net of cost.
2. **Coordination** (`coordination_channel`, Stage 1305):
   all-stay and all-leave both equilibria under the threshold
   conditions, all-leave strictly better for every agent, lone
   deviation strictly worse than all-leave — no individual
   escape.
3. **Liquidity** (`liquidity_channel`, Stage 1306):
   buffer-locked iff gain exceeds cost and buffer is below it;
   there the agent prefers to leave, does not leave, and is
   not locked in in the Stage 1303 sense.
4. **Governance** (`governance_channel`, Stage 1307): floor,
   quota in `[1 - f, 1)`, a blocker, and gains at most exit
   costs close amendment and exit together, without paralysis.

Plus the Stage 1131 composition (`frozen_split_persists`: the
frozen split remains chosen against a gross-better division
when every gain is below exit cost), acceptance legs at the
stage witnesses (`acceptance_tests_m9`), and a witness panel
(`lockin_capstone_witness`).

## NEGATIVE results

- `channels_distinct`: no channel implies another, exhibited —
  coordination locks at zero cost with nobody individually
  locked in; buffer binds where individual does not; individual
  binds with ample buffer; governance closes both routes at
  quota `3 / 4` with majority gain `1`.
- `boundaries_m9`: costless limit recovers free switching;
  lock-in is not inefficiency of choice (destroyed vs
  transferred incidence differs by exactly the cost);
  coordination is not cost; gain above cost escapes channel 1;
  buffer at cost escapes channel 3.

## Witness panel (all hypotheses discharged)

Individual gain `6` vs ten-percent transfer tax `10` (net `-4`
from moving); coordination payoffs `10` stay / `9` lone
deviation / `13` leave together; liquidity buffer `1 / 2` vs
cost `2`, gain `3`; governance quota `3 / 4`, majority gain
`1`, both channels closed; frozen split at `Ks = 100`, gain
`25` vs cost `30`.

## Supplied vs derived

| Item | Supplied/Derived | Source/notes |
|---|---|---|
| Exit costs | Supplied | As in Stages 1303–1307 |
| Arrangement values | Supplied | As in Stages 1303–1307 |
| Threshold form | Supplied | As in Stages 1303–1307 |
| Buffers | Supplied | As in Stages 1303–1307 |
| Menu and quota data | Supplied | As in Stages 1303–1307 |
| New mechanism | Not claimed | Everything is assembly |
| Population dynamics beyond fixed types (true migration, entry of types) | OPEN | Remain OPEN |
| Stability | Not quality | Stability is not quality |
| Coordination lock-in | Not a cost phenomenon |  |
| Exit financed by borrowing | Debt | Not an assumed escape |

## Release

Release after 1308, Milestone 1 checklist form (roadmap
1291–1316). No hypothesis was strengthened in this stage.

## Backfill audit (routine, additions only)

The thematic witness/NEGATIVE pair was already present
(`lockin_capstone_witness`, `channels_distinct`,
`boundaries_m9`), but no witness applying a channel headline
by name together with a same-model NEGATIVE dropping one
named hypothesis was explicit. Added, additions only, no
weakening and no label upgrade (still PARTIAL):
`coordination_channel_witness_1308` applies
`coordination_channel` by name at the `Fin 3` witness
numbers; `negative_drop_hfull_1308` drops the named
hypothesis `hfull` at `vA = 14` (lone-switcher hypothesis
still holds, all-stay still an equilibrium, all-leave not an
equilibrium). Each carries a qualified `#print axioms`.
Theorem count above corrected from 9 to 11. Not compiled
locally; CI is the verdict.
