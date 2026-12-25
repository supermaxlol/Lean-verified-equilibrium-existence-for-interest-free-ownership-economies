# Key-word meanings census (item 42 remainder)

Base: main `49bf9c62d12fd225103962d1f769b085b3c1f6a1`. Status: PARTIAL, not done.
This is not a complete repository census. Scope is exactly the 7 ontology-registry
entries on main (`docs/roie/ONTOLOGY_REGISTRY.md`, registry v0.1, status sync
2026-12-19 at `a707b8a`, stale against current main) plus 5 words added from the
reuse lists and this lane (rent, control, claim, land, water). Every other key
word in the repository is out of scope and uncounted, so item 42 stays OPEN
until a full census reconciles against the whole tree.

Counts reconcile within scope: 12 key words = 7 registry + 5 added;
54 named meanings in total; 12 of 12 words
have more than one meaning; 0 of 12 have exactly one meaning in scope.
Machine-readable rows: `key_word_meanings_next47.csv` beside this file
(12 data rows, meanings_count sums to 54).

| Key word | Meanings | Conflict | Verdict |
|---|---:|---|---|
| ownership | 5 | UNTRANSLATED COEXISTENCE - DEBT | not one meaning |
| asset / collateral | 5 | UNTRANSLATED COEXISTENCE - DEBT | not one meaning |
| saving | 4 | PARTIALLY TRANSLATED - MIGRATION DEBT | not one meaning |
| viability | 5 | UNTRANSLATED COEXISTENCE - DEBT | not one meaning |
| contestability | 6 | UNTRANSLATED COEXISTENCE - DEBT | not one meaning |
| ESC | 6 | UNTRANSLATED COEXISTENCE - DEBT | not one meaning |
| eligibility / appeal | 7 | UNTRANSLATED COEXISTENCE - DEBT (registry); drift/revision since 1857/1858 | not one meaning |
| rent | 4 | split not pinned by clearing (NEGATIVE) | not one meaning |
| control | 4 | title does not imply control | not one meaning |
| claim | 3 | recognition does not authorise financing; fixed right reintroduces default | not one meaning |
| land | 3 | no fixed land stock/owner/rent in vote core | not one meaning |
| water | 2 | no water supply stock on main; waterfall is not water | not one meaning |

Evidence per row is in the CSV. Read in full: registry debt summary and entry 1,
reuse lists (238 + 135 rows). Skimmed: registry entries 2-7 headings, translation
loss ledger summary. Guessed: none; meaning counts for registry entries are the
registry's own version counts, and added-word counts are the meanings named in
the cited modules only, so both are lower bounds, not totals for the repository.

Honest label: PARTIAL. No word in scope has one meaning. Closing item 42 needs
a census over all of `formal/` and `docs/` at a named head with counts that
reconcile to that tree, which this file does not claim.
