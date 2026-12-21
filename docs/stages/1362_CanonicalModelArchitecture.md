# Stage 1362: Canonical model architecture

Status: PARTIAL. Integrated in v2.32. Compiler verification is by CI;
no local compile was available when this draft was written (no Lean
binary and no oleans for the landed modules on this machine), so CI is
the integrated library build and the risks listed below are live until it runs.

## What this stage does

The closure map records Stage 1362 as partial: duplicates audited
(Stages 250–355 copies, 409 duplicate names, 292 orphans), gap
consolidation 1317/1318 completion plus orphan wiring. The measured
audit behind the map counts 292 orphans sorted 196 intended leaves /
23 superseded / 73 should-import, 105 stage modules in Stages 250–355
of which 104 import no local module, and 184 identical one-line
definition bodies shared by two or more modules. Stage 1317
explicitly leaves the copy-equality lemmas for the 250–355 copies to
this stage; Stage 1318 is household binding, not the
consolidation re-route (the closure map absorbs consolidation
1317/1318 into 1317 and this stage, with NEGATIVE non-survivors listed
here). Neither draft is imported; both are prose antecedents only.

This draft proves the part statable inside Lean now: a registry
discipline for modules, orphans, duplicate names, acyclicity and
wiring; a copy-transport criterion with its non-survivor test; and
copy-equality plus re-routed theorems for the clearest duplicated
family the audit names, the Arrow–Debreu toolkit. It does not edit
landed files, so the remaining re-routing is named as the gap.

## Registry discipline and wiring

- `ModuleRecord`: module id, stage, imports, defined fully qualified
  names, declared orphan sort (`OrphanSort`: intended leaf /
  superseded / should-import), each field own line, own type. The sort
  is declared, not derived — deciding it is audit judgement.
- `IsOrphan` / `Wired` / `orphan_iff_not_wired`; `orphanCheck`,
  `orphans`, `countSort`; `orphan_sort_partition`: the three sorts
  partition the orphans, so 196/23/73-style accounting is exhaustive
  and disjoint by construction.
- `DuplicateName` / `CanonicalRegistry` (no name defined by two
  distinct modules), with `canonical_no_duplicate` and
  `duplicate_not_canonical`.
- `Acyclic` (a rank strictly decreasing along imports), `Reaches`,
  `rank_lt_of_reaches`, `reaches_irrefl_of_acyclic`,
  `acyclic_no_self_import`: no import cycle of any length.
- `addImport` wires one edge. Headline `architecture_acceptance`:
  wiring a provider into a distinct consumer of a canonical registry,
  provider ranked below consumer, keeps the registry canonical and
  acyclic, wires and de-orphans the provider, preserves module count,
  and the sorts still partition the orphans. `wired_addImport_of_wired`:
  wiring never unwires.

## Copy transport

- `IdentifiedCopy` packages copy, canonical object and their equality;
  `IdentifiedCopy.transport`: every predicate about the copy is about
  the original. `copies_eq`: two copies of one canonical object agree.
- `non_survivor_of_witness`: one point satisfying the copy's predicate
  and not the canonical one proves copy results do not all survive
  re-routing — the test each re-routed family must pass or be listed.

## Toolkit family: copy-equalities and re-routed theorems

Stage 257 `MaximumTheorem` defines `argmax`, `val`, `supply`,
`simplex`, `budget`, `demand`. Stage 242 `SetValuedGND.priceAdjust`
(inlined in Stage 261) and root `GEOverlap.priceSimplex` /
`GEOverlap.auctioneer` define the same simplex and maximising-price
correspondence under other names. Stage 261 `ArrowDebreuGeneral`
already imports Stage 257 — the re-routed member — but inlines
Stage 242 and adds `ArrowDebreu.budgetW` (wealth form) and
`ArrowDebreu.budgetU` (unboxed form). Stages 260 and 278 inline the
toolkit under the same fully qualified names (`MaximumTheorem.demand`
etc.), so they cannot be imported beside Stage 257 at all; they are
not imported here.

Proved here: `simplex_eq_canonical` (257 `simplex` = root
`priceSimplex`), `budget_eq_budgetW` (257 `budget` = 261 `budgetW` at
endowment wealth; wealth form is the generalisation),
`priceAdjust_eq_auctioneer`, `priceAdjust_eq_argmax`,
`supply_eq_argmax`, `demand_eq_argmax`. Re-routed through them:
simplex convexity/compactness/nonemptiness from the root theorems
(Stage 257 proves none of these), budget compactness and convexity
across the two forms, auctioneer nonemptiness from Stage 242,
`val_pos_canonical` at canonical names. Every cited landed name and
signature was grep-verified in `formal/` (and root `GEOverlap.lean`)
before citation; section-implicit `S` supplied by name throughout.

## NEGATIVE results

- `duplicate_registry_NEGATIVE`: two distinct modules defining
  `MaximumTheorem.demand` (the 257/278 situation) duplicate the name
  and the registry is not canonical. With one fully qualified name for
  both, no equality lemma between copy and original can even be
  stated; deleting or renaming the copy is a precondition of
  re-routing, not a consequence.
- `budgetU_not_boxed_NEGATIVE`, `budgetU_unbounded_NEGATIVE`,
  `budget_not_eq_budgetU_NEGATIVE`: the unboxed budget is a drifted
  copy. Boxed budget is contained in it (`budget_subset_budgetU`), but
  at zero prices bundles of every size lie in `budgetU`, so the box
  bound and compactness argument do not survive. Named non-survivor
  for the budget family.

## Witness

`witness_1362` discharges the headline hypotheses at concrete model
records — toolkit 257, consumer 261 importing it, audit 1247
should-import, capstone 1290 importing 261 in the model, rank = module
id — wires 1247 into 1290 through `architecture_acceptance`, and
evaluates the toolkit at two goods: price `(1, 0)` in the canonical
simplex, value of `(2, 1)` there `2`, bundle `(1, 1)` in the canonical
budget at box `2`, `(1, 0)` price-adjusting for excess demand `(2, 1)`,
with both NEGATIVE legs included. `cleanRegistry_counts`: clean
registry canonical, 2 orphans, sort counts 1 / 0 / 1.

## Supplied versus derived

| Supplied | Derived |
|---|---|
| Registry records, declared sorts, rank, `defines` names | Sort partition, canonical/duplicate equivalence direction |
| Audit counts (292 orphans, 196/23/73, 105 modules, 184 bodies) in prose | Acyclicity consequences, wiring acceptance |
| Landed definitions and theorems (257, 261, 242, root) | Transport criterion and non-survivor test |
| Drafts 1317/1318 as prose antecedents | Copy-equalities, re-routed theorems |
|  | Four NEGATIVE results, numerical witness |

## Built on

Stage 257 `MaximumTheorem` (`argmax`, `val`, `supply`, `simplex`,
`budget`, `demand`, `val_pos`, `budget_compact`); Stage 261
`ArrowDebreuGeneral` (`ArrowDebreu.budgetW`, `budgetW_convex`,
`budgetU`; through it Stage 242 `SetValuedGND.priceAdjust`,
`priceAdjust_nonempty`, and root `GEOverlap.priceSimplex`,
`priceSimplex_convex`, `priceSimplex_compact`, `priceSimplex_nonempty`,
`auctioneer`, `exVal`). Imports are exactly `MaximumTheorem` and
`ArrowDebreuGeneral`. Drafts 1317/1318 not imported; Stages 260/278
not imported (name collision with 257, itself a finding above).

## Gaps

- Remaining Stages 250–355 copies: 104 self-contained modules still
  redefine core objects locally. Re-routing them means editing landed
  files to import canonical modules — outside a draft, and the main
  open item of this stage. Only the toolkit family is identified here;
  the other identical-body sets are unaudited, and some will be
  drifted like `budgetU`, not equal.
- Stages 260/278 inlined copies still carry Stage 257's fully
  qualified names; until deleted or renamed they cannot co-import with
  the original, so no copy-equality for them exists or can be stated.
- Orphan wiring at scale: the 73 should-import orphans are not wired
  and the 23 superseded ones not confirmed against canonical modules.
  `architecture_acceptance` is the per-edge test, not the wiring.
- The four registry records model the import graph; they are not
  extracted from the repository, and audit counts are prose. A
  generated registry checked against the actual import graph is
  Stage 1363 territory.
- Declared sorts are supplied. Nothing here derives that a leaf should
  stay unimported or a superseded module is safe to delete.

## CI risks

No local compile was possible; CI compiles the integrated library. Specific
risks, in rough order: `decide` discharging `cleanRegistry_counts`,
the duplicate-registry memberships and the witness rank/membership
hypotheses (decidable bounded quantification over records with string
lists, kernel reduction); `rfl` copy-equalities relying on definitional
unfolding across modules (`simplex_eq_canonical`, `budget_eq_budgetW`,
`priceAdjust_eq_auctioneer`, `supply_eq_argmax`, `demand_eq_argmax`);
anonymous-constructor and projection notation through set-membership
definitions (`budget_subset_budgetU`, the `budgetU` NEGATIVEs, witness
simplex/budget/priceAdjust membership); `simp [h] at hx` reducing the
structure-update imports in `mem_addImport_exists`;
`filter_sort_partition` simp/omega after `cases` on the declared sort;
`fin_cases` and `Fin.sum_univ_two` normal forms in the witness;
implicit-argument inference where `(S := S)` is supplied to landed
theorems whose section variables may include more than `S`.
Declaration and `#print axioms` counts were checked to match by grep
(62 and 62), as were cited names against the landed files and the
absence of placeholder proofs.

## Not claimed

Not every duplicated definition equals its canonical form — the
unboxed budget is proved not to. No claim that wiring preserves build
time, axiom cleanliness or truth of the wired module's statements, and
no economic claim beyond the toolkit identifications stated.

## Priority 1 and 3 audit

`witness_1362` already applies `architecture_acceptance` to the clean registry. The existing NEGATIVE results use the same registry and budget model. No Lean change was needed. The stage stays PARTIAL. Declaration count is 62, with 62 qualified `#print axioms` lines, as stated above. Nothing was compiled in this backfill round; CI is the compiler verdict.
