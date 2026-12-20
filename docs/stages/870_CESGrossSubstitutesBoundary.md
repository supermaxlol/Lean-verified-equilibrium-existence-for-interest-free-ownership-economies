# Stage 870 — CESGrossSubstitutesBoundary (endogenous gross substitutes from CES preferences and the sharp σ = 1 boundary)

Status: PROVED

File: [`formal/CESGrossSubstitutesBoundary.lean`](../../formal/CESGrossSubstitutesBoundary.lean) (9 audited declarations; imports IntegratedMonetaryFX). Status: **not compiled in this backfill round** — no local compile was run and no CI verdict is in evidence here; qualified `#print axioms` lines are present for the audited declarations, but their audit output is not in evidence.

## Why this stage

Closes the preference-foundation open item left by Stage 842 (`GrossSubstitutes`) and Stage 848 (`IntegratedMonetaryFX`) in `docs/ROADMAP.md`: both stages assumed `GrossSubstitutes.GrossSub` and `GrossSubstitutes.Homog` directly on an abstract excess-demand map `z` without deriving them from utility maximisation.

## Proved

- **Primitive CES optimality (`cesDemand_optimal`)**: proves for every `σ > 0` (including Cobb–Douglas `σ = 1`) that the unified closed-form demand globally maximises primitive CES utility over all strictly positive affordable bundles.
- **Endogenous homogeneity, Walras' law, and strict gross substitutes (`cesExcess_homog`, `cesExcess_walras`, `cesExcess_grossSub_of_ge_one`)**: derives degree-0 homogeneity, Walras' law, and (whenever `∀ i, 1 ≤ σ i`, even with heterogeneous elasticities across households) `GrossSubstitutes.GrossSub` directly from preferences.
- **Global uniqueness on `PFin` from preferences (`ces_unique_equilibrium_on_PFin`)**: composes directly with Stage 848 (`IntegratedMonetaryFX.integrated_gross_substitutes`) to prove uniqueness of strictly positive equilibria on `PFin D G J d₀`.
- **Exact sharp `σ = 1` boundary (`ces_below_one_fails_grossSub`, `ces_below_one_three_equilibria`)**: proves `GrossSubstitutes.GrossSub` fails for EVERY `σ ∈ (0, 1)`, and constructs an explicit `σ = 1/3` 2-household 2-good CES exchange economy with three distinct strictly positive normalised equilibria `(1/2, 1/2)`, `(1/9, 8/9)`, and `(8/9, 1/9)`.

## Not claimed

- Deriving gross substitutes outside `σ ≥ 1` (proved impossible here for every `σ < 1`).

## Witness and NEGATIVE (backfill)

Added in this backfill round: `cesExcess_grossSub_of_ge_one_witness` applies `cesExcess_grossSub_of_ge_one` by name at `I = Unit`, `S = Bool`, `ω = α = fun _ _ => 1`, `σ = fun _ => 1`; `cesExcess_grossSub_of_ge_one_NEGATIVE` retains `hα` and `hσ`, dropping the single named hypothesis `hω : ∀ i s, 0 < ω i s` (`ω = fun _ _ => -1`), where gross substitutes fails at `p = fun _ => 1`, `q = (1, 2)`, `k = false` (excess demand `0` → `-1/2`). Qualified `#print axioms` lines added for both (audited count 7 → 9). No existing statement was weakened or changed. **Label mismatch flagged:** the formal header carries no `Status:` label, so the note label **PROVED** cannot be aligned to a formal-header label; it is left unchanged and not upgraded.
