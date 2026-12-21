# Stage 868 — LogPlusOverlapBoundary (sharp RRA = 1 uniqueness boundary and 3-equilibrium multiplicity for RRA > 1)

Status: NEGATIVE

File: [`formal/LogPlusOverlapBoundary.lean`](../../formal/LogPlusOverlapBoundary.lean) (7 audited declarations; imports UniquenessBoundaries). Status: **not compiled in this backfill round** — no local compile was run and no CI verdict is in evidence here; qualified `#print axioms` lines are present for the audited declarations, but their audit output is not in evidence.

## Why this stage

Resolves the open `RRA > 1` uniqueness question for Stage 780 (`LogPlusOverlap`) in `docs/ROADMAP.md` **negatively (proved sharp boundary)**. Stage 851 (`UniquenessBoundaries.logplus_overlap_unique`) proved global uniqueness whenever `w ↦ w * g_h'(w)` is non-decreasing (`RRA ≤ 1`). Here we prove that `RRA = 1` is the exact sharp threshold: allowing `RRA > 1` breaks both the single-household Law of Demand and global equilibrium uniqueness inside `LogPlusOverlap.GEq`.

## Proved

- **Valid `C¹` `RRA > 1` bonus (`gRamp_bonus`, `gRamp_rra_gt_one`)**: an explicit `C¹` concave non-decreasing ramp bonus `gRamp` (`a = 293/320`, `b = 229/160`, `M = 6`) satisfies every field of `LogPlusOverlap.Bonus gRamp gRamp' 9` while strictly violating `MonotoneOn (fun w => w * gRamp' w) (Ioi 0)`.
- **Single-household Law-of-Demand failure (`logplus_single_household_law_of_demand_fails`)**: even for a single household with `gRamp` and `R = I_2`, two strictly optimal unit-budget portfolios `u = (3/4, 3/2)` and `v = (1/2, 11/8)` satisfy `∑ j, (u j - v j) * (q j - r j) = 29/6936 > 0`.
- **Three distinct `LogPlusOverlap.GEq` equilibria (`logplus_rra_gt_one_three_equilibria`)**: a symmetric 2-household, 2-state, 2-asset economy satisfying every existence hypothesis of `LogPlusOverlap.logplus_exists` admits three strictly distinct equilibria at exact rational prices `q₁ = (1/2, 1/2)`, `q₂ = (2/3, 1/3)`, and `q₃ = (1/3, 2/3)`, with pairwise distinct prices and state-wealth profiles.
- **Sharp boundary theorem (`logplus_rra_le_one_sharp_boundary`)**: packages Stage 851's positive `RRA ≤ 1` uniqueness together with the `RRA > 1` 3-equilibrium counterexample.

## Not claimed

- Multiplicity for homothetic CRRA utilities with `RRA > 1` (already proved unique in Stage 504).

## Witness and NEGATIVE (backfill)

Added in this backfill round: `logplus_rra_le_one_sharp_boundary_witness` applies `logplus_rra_le_one_sharp_boundary` by name (second conjunct, ramp bonus `gRamp`, symmetric Bool economy: `RRA > 1` with three pairwise distinct equilibria); `logplus_rra_le_one_sharp_boundary_NEGATIVE` retains `Bonus gRamp gRamp' 9` and drops the single named hypothesis `hRRA` (monotonicity of `w ↦ w * g' h w`), where price uniqueness fails (two equilibria, distinct prices). Qualified `#print axioms` lines added for both (audited count 5 → 7). No existing statement was weakened or changed. **Label mismatch flagged:** the formal header carries no `Status:` label, so the note label **NEGATIVE** cannot be aligned to a formal-header label; it is left unchanged and not upgraded.
