# Cold build of v2.8 — 3 December 2026

A from-scratch compilation of the published tree, closing the gap recorded in
`docs/INTEGRATION_STATUS.md` ("not done: a fresh cold `lake build`").

## What was run

| | |
|---|---|
| Commit | `d7f1ede73285fe501e6e1f81073ff399042ac2ee` (`main`, release v2.8) |
| Toolchain | `leanprover/lean4:v4.35.0` (`lean-toolchain`) |
| Command | `lake build` — default targets `GEOverlap` + `ProductiveOwnership`, i.e. all 602 modules |
| Build directory | `repo/.lake/build`, empty at the start |
| Machine | MacBook Air (M1), 8 logical cores, 8 GB RAM, macOS, AC power |
| Started | 2026-12-03 02:08:56 +06 |
| Finished | 2026-12-03 10:54:13 +06 |
| Wall time | 31,517 s (8 h 45 m 17 s) |
| Exit status | 0 |

## Result

```
Build completed successfully (9657 jobs).
lake build exit=0  elapsed=31517s
FULLBUILD OK
```

| Check | Result |
|---|---|
| Modules compiled | 602 / 602 |
| Errors | 0 |
| `sorryAx` | 0 |
| Linter warnings | 722 lines across 167 modules (none are errors) |
| Axiom audit lines | 4,347 |

Every reported axiom set is a subset of `{propext, Classical.choice, Quot.sound}`:

| Declarations | Axioms |
|---|---|
| 4,296 | `[propext, Classical.choice, Quot.sound]` |
| 31 | `[propext, Classical.choice, Quot.sound]` (line-wrapped in the log) |
| 10 | `[propext]` |
| 9 | `[propext, Quot.sound]` |
| 1 | `[Classical.choice, Quot.sound]` |

`scripts/verify_release.py` was then run against the freshly built tree and
printed all six `PASS` lines with exit status 0.

## Scope of "cold"

The 602 library modules and the `fixed-point-theorems` dependency
(`93a3eed3364281a9dbf9652bb52356a8db65057c`) were compiled from source in this
run. Mathlib was **not** rebuilt: it was consumed from an existing local build of
the pinned revision `56a005855ea17e0b0958f73ec801ae140b0a1679`, the revision in
`lake-manifest.json`.

The build reports 722 linter warnings across 167 modules; `lake build` treats
them as warnings, not errors. `evidence/verification-manifest.json` records 711
across 161 modules. The 11-warning difference is confined to six modules from
Stages 234–244, which were not part of the lint pass behind the manifest figure
and carry 0 there: `AggregateSets` (2), `FrontierResults` (1),
`MultiHouseholdEquilibrium` (1), `PriceSeparation` (1), `SecondWelfare` (2),
`SetValuedGND` (4). Every module introduced in v2.8 matches the manifest exactly.

## Log

`fullbuild.log`, 836 KB, SHA-256
`1a93121caf22040b551b5410333d1b6c450375ce64a950ff42e1b2eb79dbc6e5`.
It also contains an earlier attempt started at 02:00 that was terminated
deliberately at 02:03 (`exit=143`); the run reported above began at 02:08:56 and
is the last one in the file.

Not done: the same build on a second, independent machine.
