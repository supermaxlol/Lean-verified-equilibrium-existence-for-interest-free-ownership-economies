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

## Which definition the complete core uses

Added 25 December 2026. The complete core is the vote loop with no
last date on main `49bf9c62` (VoteBase, VoteEq and the Core files).
One line per word: the meaning the core theorems actually use.
Where the core has no such object, that is said plainly.

| Word | Meaning in the complete core |
|---|---|
| ownership | A household's share of claims on capital, carried node to node; it pays the household that share of what claims earn. No legal title, no separate rights bundle in the core statement. |
| claim | The share itself: a proportion of capital and of its earnings, not a fixed payment right. A claim cannot promise a fixed amount in the core. |
| asset | Capital stock, aggregate or named by sector. There is no separate asset register, no collateral and no pledge in the core. |
| capital | The stock that production uses and investment rebuilds, less wear; in CoreSectors and CoreOneEconomy, named stocks by sector with their own wear. |
| saving | The part of income a household puts into claims instead of eating, chosen in its plan; in the core it is a plan choice, not a fixed rate. |
| backing | Nothing named backing in the core. Claims are backed only in the plain sense that capital exists and earns; no reserve or collateral condition carries the theorems. |
| viability | The band condition: capital and claims stay inside stated floors and caps at every node, so the loop can continue. Not the OWRV kernel and not a transversality condition. |
| default | Nothing named default in the core. There is no fixed payment to miss; a bad node lowers what claims earn instead. Missed payments live in side files, not the core. |
| loss | A fall in what a stock or a claim is worth, borne by its holders by share. No separate loss account in the core. |
| control | Voting weight in the loop: who can carry a vote on the split, investment, levy and rules. Title to claims and control of the vote are different coordinates. |
| liability | The levy and dues a household owes at a node under the rule in force. No debt liability to a lender in the core. |

## Pairs that are really different things under one name

- Ownership as claim share (core) and ownership as legal title or
  rights bundle (registry, OwnershipRightsBundle): different
  objects. The core proves things about the share only.
- Claim as proportion of earnings (core) and claim as fixed payment
  right (debt files): different objects. The fixed right brings
  back default; the core share cannot default.
- Asset as capital stock (core) and asset as pledgeable collateral
  (CollateralConstraint): different. Nothing in the core is pledged.
- Saving as plan choice (core) and saving as a fixed rate or beta
  (older stages): different. A rate is a parameter; a choice is
  proved best against a menu.
- Viability as band condition (core) and viability as OWRV kernel
  or Full Formula kernel: different objects, not yet identified by
  a theorem joining the repos.
- Control as voting weight (core) and control as legal or residual
  control rights: different. Holding claims does not by itself give
  control of the vote, and carrying a vote is not title.
- Liability as levy dues (core) and liability as debt owed to a
  lender: different. The core has dues under a voted rule, no lender.
- Loss as fall in worth borne by share (core) and loss as an
  accounting write-off (debt files): different. The core has no
  write-off entry.
- Backing as plain existence of earning capital and backing as a
  reserve or collateral rule: different. Only the first is in the
  core, and it is not a separate hypothesis.
- Default in missed-payment files and a bad node in the core:
  different. One is a missed fixed payment; the other is lower
  earnings with nothing missed.

Read whole for this section: the census above and the CSV.
Skimmed: VoteBase location and CoreOneEconomy name only.
Guessed: nothing; rows without a core object say so.
