# Stage 860 — SupermodularFundCompetition (Topkis/Milgrom–Roberts supermodular games and exact potential games)

Status: PROVED

File: [`formal/SupermodularFundCompetition.lean`](../../formal/SupermodularFundCompetition.lean) (10 audited declarations; imports Mathlib; ported and adapted from `PaperLib.GameTheory.Supermodular.{Basic,SupermodularGame,Topkis}` and `PaperLib.GameTheory.PotentialGame`, The PaperLib contributors, Apache 2.0 license, with competing-fund bridges). Status: **not compiled in this backfill round** — no local compile was run and no CI verdict is in evidence here; qualified `#print axioms` lines are present for the audited declarations, but their audit output is not in evidence.

## Why this stage

Provides strategic equilibrium existence, extremal-equilibrium lattice structure, and best-response dynamics for competing mutual-protection and co-investment ownership funds with strategic complementarities.

## Proved

- **Topkis monotonicity and Milgrom–Roberts supermodular game theory** (`IsBestResponseOn.inf_mem_and_sup_mem`, `IsSupermodularGameOn.exists_least_greatest_isNashEquilibriumOn_Icc`, `IsSupermodularGameOn.tendsto_simultaneousBR_of_unique`, `IsSupermodularGameOn.tendsto_alternatingBR_of_unique`).
- **Exact vs. weighted potential games separation** (`exists_nontrivial_isWeightedPotentialOn_not_exists_isExactPotentialOn`).
- **Competing ownership-fund bridges** (`competing_funds_extremal_equilibria`, `competing_funds_unique_br_convergence`, `co_investment_funds_supermodular_and_potential`): prove least and greatest Nash equilibria on strategy boxes, global simultaneous and alternating best-response convergence whenever equilibrium is unique, and simultaneous supermodularity + exact potential structure for symmetric co-investment ownership funds.

## Not claimed

- Uniqueness of Nash equilibrium under strategic complementarities in general (multiple equilibria form a complete lattice bounded by `xLeast ≤ xGreatest`).

## Witness and NEGATIVE (backfill)

Added in this backfill round: `co_investment_funds_witness` applies `co_investment_funds_supermodular_and_potential` by name at the explicit parameters `g i x = x * (1 - x)`, `c = 1`, giving least/greatest Nash equilibria on `[0, 1]²`; `co_investment_funds_NEGATIVE` is the same model dropping the single named hypothesis `hc : 0 ≤ c` (`c = -1`, continuity of `g` retained), where the supermodular-game conclusion fails. Qualified `#print axioms` lines were added for both new declarations (audited count 8 → 10). No existing statement was weakened or changed. **Label mismatch flagged:** the formal header carries no `Status:` label, so the note label **PROVED** cannot be aligned to a formal-header label; it is left unchanged and not upgraded.
