# Stage 1777 - HeterogeneityEntryExitESC

# Heterogeneity, entry/exit and ESC match (Stage 1777)

Integrated in v2.34. Residual 9 of
`RESIDUAL_FEASIBILITY_AUDIT.md`, roadmap stage 1777. This file
imports no neighbouring stage; in particular the canonical joint tuple
of Stage 1770 is not available to import, so the discipline below
is stated locally and must be re-stated on that tuple at
integration.

**Canonical discipline.** Primitives (supplied, legitimately): the
firm population `P` of Stage 1368 (productivity, fixed cost,
capacity, entry cost, salvage per firm) and the amortisation
horizon `T`. Derived outcomes (never supplied fields): the active
set, the entry set, aggregate active capacity, aggregate input
requirement, and the ESC clearing quantities built from them.
Prices `p, w` are arguments of the derived maps, not fields of a
supplied population: this stage derives *who is in* at given
prices, and does not claim a clearing price exists.

**Headline (PARTIAL).** `heterogeneity_entry_exit_esc_PARTIAL`:
the entry set is the unique finset of firms whose operating
surplus covers amortised entry cost (free entry on both sides:
non-negative net entry profit inside, strictly negative outside),
it is contained in the active set when entry costs are
non-negative, membership in the active set is the Stage 1368
productivity cutoff, and the ESC quantities constructed from the
derived aggregates match the tuple accounts: price, quantity
(active capacity), wage, labour (input requirement) and input
bill agree, so the Stage 1252 derived budget receipts are
`psi t * p * activeCapacity` and wages are `w * inputRequirement`,
with no escrow/reserve double counting introduced (those lines
are zero in the construction).

**Kill criterion applied.** Existence of a clearing price pair
`(p, w)` at which the entry set also clears goods/labour markets,
exit/salvage feeding ownership and issuance successors, and
identification with the canonical joint tuple would each need
either new existence mathematics (active-set fixed point coupled
to the price/ownership successor) or a supplied identification
field. Per the kill criterion neither is introduced: the label is
PARTIAL, and the residual is exactly that fixed point plus the
salvage-to-ownership successor. Decision gate G2 (dynamic
entry/exit in the core capstone vs finite fixed population scope
exclusion) is not decided by this draft.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Firm population `P` (technology, fixed/entry/salvage costs, capacities), horizon `T` | Supplied primitives |
| Prices `p, w`, recognition path `psi`, opening ESC stocks `s0` | Arguments / supplied interface, as Stages 1368/1252 take them |
| `activeSet`, `entrySet`, `staySet` and their uniqueness | Derived by definition from primitives and prices |
| Free-entry sign conditions, entry ⊆ active ⊆ stay hysteresis inclusions, price monotonicity of the entry set | Derived in-proof |
| `activeCapacity`, `inputRequirement`, `escQuantities` and the ESC budget-line match | Derived by construction; receipts/wages via Stage 1252 `budget_lines_derived` |
| Clearing-price existence; market clearing at the entry set; salvage/exit feeding ownership/issuance; ESC solvency policy; canonical-tuple identification | Not claimed; PARTIAL residual (kill criterion) |

**NEGATIVE.** Productivity alone does not select: two firms of
equal productivity and capacity with different fixed costs are
separated by some price, the low-fixed-cost firm active and the
other not (Stage 1368 `entry_threshold_heterogeneity`, restated
for the derived active set). Any capstone wording with a single
industry productivity cutoff is therefore false.

**Non-vacuity.** Two firms, productivities `2, 1`, unit capacity,
entry cost `5 / 4`, at `p = 2, w = 1, T = 1`: firm `0` enters,
firm `1` does not, active capacity and the ESC quantity are `1`.

**Status: PARTIAL. Endogenous active/entry set core and ESC
account match at given prices proved; clearing-price existence,
salvage feedback and tuple identification not claimed.**


Fix batch 1667 to 1781: Imports Stage 1770 for witness bridge. Headline identification with canonical tuple OPEN. Label PARTIAL.
## Composition update: Stage 1770 imported

`canonical_tuple_active_sector_esc` states the active-set
criterion, sector allocation non-negativity and sum, and ESC
balance at the Stage 1770 tuple, applying
`equilibrium_derived_coordinates`. Identification of the local
firm population and free-entry set with that tuple is OPEN:
Stage 1770 primitives carry entry cost and sector technology
only, with no productivity, fixed cost, capacity or salvage
fields. Label remains PARTIAL.
