# Merge decision brief - Stages 1785–1812

> Status sync 2026-12-19: main is at `a707b8a` through Stage 1820
> (main CI run 50444603887 SUCCESS; manifest 1,668 modules / 15,179
> audited declarations / latest_stage 1820; counts 0 closed-conditional /
> 2 NEGATIVE-bounded / 10 PARTIAL; no tag, release or publish). Stages
> 1785-1820 are merged to main; the branch-state and frozen-1813/1814
> statements below are the historical record at preparation time and are
> superseded by this sync. Stages 1821-1880 (Phases B-J, all PARTIAL)
> are merged to main by fast-forward from `closure-phases-b-j`, with
> overlap audits in this directory; no tag, release, publish or Zenodo.

Prepared 2026-12-18 (Asia/Dhaka). Evidence brief only. **No merge, publish,
tag, release, repo edit, or new Lean stage is authorised or performed by this
document.** The decision is Shehzad's.

Evidence base (read for this brief; no new CI was run and no new CI result is
claimed):

- Branch state as recorded: main is v2.35, `aa2755c`, published through stage
  1784. Feature branch `owner-kappa-semantic-1791-1801`, PR #3, holds stages
  1785–1812 at remote head `3d24776`; gate CI 140, run `50132730618`,
  SUCCESS both jobs; manifest 1,646 modules / 14,982 audited declarations /
  latest_stage 1812; `verify_release` and `check_build_log` PASS.
- Residual counts: **0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL.**
  Stages 1810, 1811 and 1812 are PARTIAL (1811 PARTIAL-juxtaposition).
- Stages 1813 (compiles clean standalone) and 1814 (compile failing) remain
  frozen untracked drafts. They are not part of this decision and must not be
  swept into a merge.
- ROIE Workstreams 1–3, all documentation/audit machinery, no repo change:
  `ONTOLOGY_REGISTRY.md` (510 lines, registry v0.1, 7 entries),
  `SEMANTIC_SPEC_PILOT_1810_1812.md` (1,124 lines, three §12 specs, template
  defects D1–D10), `TRANSLATION_LOSS_LEDGER.md` (659 lines, entries
  T-001–T-006), under `ROIE_SPECIFICATION.md` v1 (691 lines) and
  `ROIE_SIX_INVARIANTS.md` (six invariants).

## 1. The decision, stated exactly

Choose one of three:

- **Option A - Merge as PARTIAL with the debt register attached.** Merge
  1785–1812 into main labelled exactly as they are (residual 0/2/10,
  1810–1812 PARTIAL), with the ontology registry, translation/loss ledger and
  semantic-spec pilot attached to the merge record (PR description and, if
  Shehzad approves that repo change, repo docs), so the semantic debt travels
  with the code and cannot be separated from it downstream. Merge is not
  publish: no tag, release or Zenodo step follows automatically.
- **Option B - Hold until registry/specification revision covers the
  definitions.** Keep the branch unmerged until the ROIE specification is
  revised (pilot defects D1–D10), ontology-version tags exist in the Lean
  source, and the registry entries covering these stages' definitions are
  translated or explicitly versioned, then re-audit 1785–1812 against that
  mechanism before merging.
- **Option C - Merge after named small fixes.** Hold only for a short,
  enumerated fix list (Section 5), re-run the gates, then merge as in
  Option A. Anything not on the list is explicitly not a merge blocker.

## 2. What the evidence actually shows

### 2.1 The formal evidence is strong - for the statements as stated

Gate CI 140 succeeded on both jobs at head `3d24776`, with manifest,
`verify_release` and `check_build_log` in agreement (1,646 modules, 14,982
audited declarations, latest_stage 1812). The repair round for 1810–1812
already landed the honesty fixes: Stage 1812 `floorRule_inert_NEGATIVE` plus
disclosure, the fiscal aggregate-loss NEGATIVE and loss audit, the Stage 1811
juxtaposition label, and ROIE boundary notes. The pilot confirms module,
headline and stage note agree on PARTIAL for all three of 1810–1812.

That is real evidence, and it is bounded evidence. In the registry's own
words: "Green CI certifies the statements as stated; it does not certify that
the definitions below are one ontology." Green CI does **not** establish an
unconditional joint equilibrium, and nothing in Workstreams 1–3 upgrades any
label or residual count.

### 2.2 The semantic evidence is a debt register, and it is mostly unpaid

Registry v0.1 has seven entries. **No entry is fully translated.** Six are
labelled UNTRANSLATED COEXISTENCE - DEBT: (1) ownership title vs rights
bundle, (2) asset/collateral, (4) five viability notions, (5) contestability
cap/signature/power, (6) ESC schema appearances, (7) eligibility/appeal.
One, (3) saving beta/saveRate/amount/omega, is PARTIALLY TRANSLATED -
MIGRATION DEBT (canonical split defined; legacy migration incomplete;
common-`c` impossibility proved). Version identifiers (`OWN-1`, `SAV-2`, …)
are retrospective registry assignments; **no module in the repository carries
an ontology-version tag**, so a theorem's ontology version is still whatever
its own definitions say, read in place. There is no formalised Layer VI
revision procedure; definitions are revised by Shehzad's instruction through
the single programme owner and the audit system.

The loss ledger's six entries are per-theorem dispositions, and several are
proofs that the tempting identification is false, not merely unproven:

- **T-001 (1811):** Cobb–Douglas factor prices sit *beside* the Stage 1803
  linear successor economy. Juxtaposition, not translation. Universal
  identification is **false** (zero-compute NEGATIVE); restricted migration
  is open. Conjunction is not composition.
- **T-002 (1812):** the fiscal bridge from Stage 1398 composes one balance
  identity, preserved only under added hypotheses (parameters fixed to make
  it typecheck - fixed values are named loss). Distributional identification
  is **false**: the balance depends only on an aggregate, proved by
  `publicBalance_aggregate_only` and `fiscal_aggregate_loss_NEGATIVE`
  (concentrating transfers changes distribution, not balance). Other 1398
  theorems are open / not claimed. The fiscal bridge is not even a headline
  leg of 1812.
- **T-003 (1812):** `Policy.floorRule` is declared but read by nothing -
  proved inert by `floorRule_inert_NEGATIVE` (replacing it by any value
  changes nothing, by `rfl`). It also collides in name with Stage 1803
  `DatedPrimitives.floorRule`, likewise inert: two inert declarations, one
  suggestive name. An operational-floor claim is false under the current
  version.
- **T-004 (1791):** the kappa semantic split disambiguates a conflated
  field; the old common-`c` form is false in the heterogeneous case and
  preserved only under homogeneity / income-proportionality. Downstream
  re-audit is open.
- **T-005 (1807, used in 1811):** the restated Strong target drops the legacy
  `s_eq` scalar equation; restated ⇒ legacy is false (witness), `s_eq` is
  preserved as an exact gap iff, and derivation of `s_eq` is open.
- **T-006 (1804/1807):** ESC book stock vs successor base identification is
  false universally (witness `2 ≠ 7/4`), preserved only under
  `EscLegacyCondition`; the economic valuation bridge is open.

The pilot adds findings the stage notes alone do not state: import-without-use
in 1810 (imports 1808/1809, never applies them) and 1811 (imports 1810's
headline, uses only its witness definitions); witness statements exhibiting
only subsets of their headlines in all three stages; **1812's headline holds
for sign-flipped policies** - in the pilot's words, it "cannot distinguish a
fiscal system from its sign-flipped parody," because the policy vector is
unbounded and no legitimacy/sign hypothesis constrains it; 1811's saving
content is entirely inherited; 1810's "JointMarket" has no price formation
and 1812's "Government" is a policy vector (title-versus-content gaps the
Phenomenon field forced into the open); and none of 1810–1812 contains a
literal dropped-hypothesis headline NEGATIVE.

The pilot also found the §12 template itself defective in ten ways (D1–D10):
it presupposes a registry that did not exist when the pilot ran (D1), allows
only one ontology per module where 1811 has two (D2), conflates in-model and
research revision governance (D3), assumes one headline contains the results
(D4), describes only one of the four-plus NEGATIVE kinds actually present
(D5), never defines its four definition types (D6), presupposes a behavioural
claim where accounting identities have no falsifier (D7), presupposes context
and prior specs pre-ROIE stages lack (D8), does not catch
import-without-use (D9), and disagrees with the workstream plan's field list
(D10). The pilot's verdict: the template is not theatre - it forced real
findings - but it is "not yet a mechanism"; without registry identifiers,
typed NEGATIVE/results-inventory fields and defined definition types, specs
are prose audits whose quality depends on the auditor. No specification text
was edited; revision under ROIE §9/§11 is a separate act for Shehzad's
decision. This brief does not edit `ROIE_SPECIFICATION.md`.

## 3. Evidence for and against each option

### Option A - Merge as PARTIAL with debt register attached

For:

- The formal gate evidence is complete for what merge certifies: statements
  as stated, honestly labelled PARTIAL, residual 0/2/10, with the repair
  round's disclosures already in the branch. Holding does not make these
  statements truer.
- Most of the registered debt **predates this branch and already lives in
  main** through stage 1784 (ownership versions, viability notions, ESC
  appearances, contestability measures, legacy kappa). Merging 1785–1812
  does not create that coexistence; it adds stages that, unusually, come
  with the coexistence named, bounded by NEGATIVEs, and attached as a
  register. A branch held off main is where debt goes to be forgotten;
  a register attached to main is where it stays enumerable.
- Several ledger entries are proved impossibilities (T-001, T-002
  distributional, T-005, T-006 universal forms). No amount of holding turns
  a false identification true; the honest content *is* the NEGATIVE plus the
  exact restricted form. That content is mergeable now, as PARTIAL.
- Branch drift is a real cost: main and branch diverge, the frozen 1813/1814
  drafts sit untracked beside the branch, and every week held is a week the
  green head `3d24776` describes a tree nobody is building on. The
  programme's own history (checkpoint lag, stale status) shows held work
  decaying in visibility, not improving.

Against:

- Merge normalises. Once on main, downstream citations can quote 1811's
  headline without its juxtaposition label, or 1812's balance without its
  aggregate-loss NEGATIVE, inventing integration the ledger explicitly
  warns against ("legs about different tuples in one headline must carry
  the juxtaposition label in every downstream citation, or the citation
  invents integration"). Attaching the register mitigates but cannot
  mechanically prevent this; there is no version tag in the Lean source to
  enforce it.
- It merges known cosmetic/semantic blemishes into main: unused imports
  (1808/1809 into 1810; 1810 headline into 1811), the `floorRule` name
  collision, sign-flipped policies satisfying 1812's headline. Each is
  disclosed; none is fixed. Main would carry them until a follow-up round.
- If "attached" means adding the registry/ledger/pilot to the repo, that is
  itself a repo change after head `3d24776`, so the merged tree is not the
  tree gate CI 140 certified until gates re-run (Section 6). If "attached"
  means PR description only, the register is one closed tab away from
  invisibility.

### Option B - Hold until registry/specification revision covers the definitions

For:

- It is the only option under which a future reader can mechanically tell
  which ontology a theorem uses: registry identifiers tagged in modules,
  D1–D10 fixed so specs are checkable artefacts rather than prose audits,
  translation objects (explicit map + §6 loss audit) where the registry now
  says UNTRANSLATED COEXISTENCE. ROIE invariant 5 - translation does not
  automatically preserve meaning - is currently enforced by auditor
  vigilance, not mechanism. Holding until mechanism exists is the maximally
  conservative reading of ROIE as methodological constitution.
- It avoids blessing, by merge, definitions the specification's own audit
  (Appendix A) flags: no versioning scheme, no entity-identity persistence,
  no loss-audit format as mechanism, no Layer VI meta-governance, material
  validity unestablished, oracle/input-truth gap open. Workstreams 1–3
  created the first documents toward that mechanism; they did not complete
  it (registry v0.1, retrospective IDs, representative not exhaustive
  dependency lists, `VIA-5` named but not located).

Against:

- The condition is open-ended and partly impossible as stated. "Covers the
  definitions" for six untranslated entries means building translation
  objects several of which the ledger proves cannot exist in universal form
  (T-001, T-002, T-006). The achievable end-state is versioned coexistence
  with exact loss audits - which is largely what the registry and ledger
  already record in prose. Option B risks holding mergeable, honestly
  labelled PARTIAL work hostage to a research programme (Layer III/VI
  mechanism-building) with no named completion test, while the same
  untranslated definitions sit unheld in main through 1784. That asymmetry
  is hard to defend: it punishes the stages that disclosed their debt.
- Specification revision (D1–D10) is a governance act under ROIE §9/§11
  requiring Shehzad's decision on each defect; it does not need the branch
  held to proceed, and holding the branch does not accelerate it.
- Delay has its own semantic risk: the longer 1785–1812 sit off main, the
  more any resumed work builds either on stale main (re-deriving) or on an
  unmerged branch (invisible), both failure modes this programme has
  already paid for.

### Option C - Merge after named small fixes

For:

- It removes the blemishes that are cheap to remove and most likely to
  mislead a casual reader of main, without pretending the deep debt
  (untranslated ontologies, false identifications, open derivations) is a
  fix-list item. It converts "disclosed but present" into "absent" exactly
  where disclosure is weakest protection: names and imports are what
  readers skim.
- It gives the merge a clean, single re-run of the gates on the exact tree
  being merged, including the attached register, rather than merging a
  certified head plus an uncertified attachment.

Against:

- Every fix invalidates head `3d24776`'s certification and costs a full
  gate cycle; a "small" rename (`floorRule`) is formally a semantic
  revision under ROIE §7.2/§11 (old name, new meaning, downstream re-audit)
  and can ripple through notes, manifest and citations. Small fixes have a
  history in this programme of exposing new error layers.
- It can create false comfort: a main with tidy imports and renamed fields
  *looks* semantically integrated while six registry entries remain
  untranslated. Cosmetic cleanliness must not be read as debt payment.
- Scope creep risk: each named fix invites one more (add the missing
  dropped-hypothesis NEGATIVEs? bound 1812's policy signs? connect
  `floorRule`?). Some of those are not small - connecting `floorRule` or
  identifying fiscal distribution changes the mathematics and the labels,
  and is new stage work under a paused expansion.

## 4. Risks, whichever option is chosen

- **Semantic drift.** Same name, new meaning is already documented for
  `alpha` (exponent vs profit share), `wage`/`wageC`, `floorRule` (two inert
  fields), `kappaS` split objects, `escAssets` vs `escBase`. Without
  version tags in source, drift is caught only by audit reading. Merge
  widens the surface; hold does not shrink the surface already in main.
- **Hollow / juxtaposition.** 1811's headline is a tuple of imported results
  about two ontologies with no shared state; its saving content is entirely
  inherited. Cited without the juxtaposition label, it reads as a unified
  production-saving decision economy. It is a decision record plus a
  juxtaposition, labelled PARTIAL. The hollow test passes only because the
  label and ledger say so.
- **Inert `floorRule`.** A field whose name promises a contestability floor
  and which nothing reads, in both 1803 primitives and 1812 policy. Proved
  inert and disclosed; the risk is a future stage (or reader) assuming the
  floor operates. Registry entry 5 lists it inside contestability debt for
  exactly this reason.
- **Fiscal loss.** 1812's bridge preserves one aggregate balance identity
  under fixed parameter values and provably loses distribution. Any
  balance-based fiscal rule built on it inherits that blindness:
  concentration of transfers is invisible to the preserved quantity.
- **Sign-flipped policies.** 1812's headline is satisfied by the sign-flip
  of a policy - taxes as subsidies and vice versa - because no sign or
  legitimacy hypothesis bounds the policy vector. The accounting is correct;
  the headline alone cannot distinguish a fiscal system from its parody.
  Sustainability content lives in the auxiliary NEGATIVE
  (`unfunded_policy_NEGATIVE`), not the headline.
- **Unused imports.** 1810 imports 1808/1809 without applying them; 1811
  imports 1810's headline and uses only witness definitions. Import-graph
  audits therefore overstate dependence (pilot D9); composition claims must
  be checked against proof terms, not import lists. Harmless to truth,
  corrosive to audit-by-graph.
- **Witness subsets.** In all three pilot stages the witness statement
  exhibits a subset of the headline it applies internally. "Witness exists"
  must not be read as "every headline leg is witnessed in the statement."
- **Validity collapse.** The standing ROIE risk: formal/institutional
  validity read as material or normative validity. Material validity for
  the economy is unestablished; the oracle/input-truth gap is open;
  normative commitments are premises. Merge changes none of this, in either
  direction, and must not be narrated as if it does.

## 5. The named small fixes (Option C's list, closed)

If Option C is chosen, the list is exactly this and no more; each item is a
disclosure/name/import fix, none changes a headline's mathematical content
or any label:

1. Remove or explicitly annotate the unused imports (1808/1809 in 1810;
   1810 headline import in 1811), so the import graph stops overstating
   composition - or record imported-but-unused in the stage notes if removal
   disturbs the build cone.
2. Resolve the `floorRule` name collision by rename-with-disclosure in one
   of 1803/1812 (semantic revision recorded old/new per §7.2), or add a
   same-name warning at both declaration sites if rename ripples. Do **not**
   connect the rule; that is new mathematics, not a small fix.
3. Add an explicit sign-flip disclosure sentence to 1812's stage note and
   header if not already present in the merged text (headline holds for
   sign-flipped policies; no legitimacy hypothesis), mirroring the existing
   inertness disclosure. Do not add sign hypotheses; that changes the
   statement and needs its own audit.
4. Attach the debt register to the merge itself: registry, ledger and pilot
   (or their summaries with pointers) in the PR record and, subject to
   Shehzad's approval of that repo change, in repo docs, with the
   juxtaposition and aggregate-loss labels quoted where 1811/1812 are cited
   in release-facing text.
5. Confirm 1813/1814 frozen drafts are excluded from the merge tree and
   remain untracked/frozen, stated in the merge record.

Explicitly **not** small fixes, and not merge blockers under Option C:
translating the six untranslated registry entries; deriving `s_eq`;
identifying ESC book stock with successor base; migrating Cobb–Douglas into
the successor economy; identifying fiscal distribution from balance;
connecting `floorRule`; tagging ontology versions across the repo; revising
the ROIE specification (D1–D10). Each is research or governance work with
its own decision.

## 6. What a merge would and would not claim

A merge under Option A or C **would** claim:

- Stages 1785–1812, as stated, compile and pass the programme gates on main
  (Section 7), with manifest in sync at the merged head.
- Labels exactly as they stand: residual 0 closed-conditional /
  2 NEGATIVE-bounded / 10 PARTIAL; 1810 PARTIAL, 1811 PARTIAL-juxtaposition,
  1812 PARTIAL; the NEGATIVEs (inert `floorRule`, fiscal aggregate loss,
  unfunded policy, zero-compute identification failure, and the rest) are
  part of the result, not footnotes to it.
- The semantic debt in the registry (6 untranslated entries, 1 migration
  debt) and ledger (T-001–T-006 dispositions) is acknowledged programme
  debt carried on main, enumerable and citable.

A merge **would not** claim:

- An unconditional joint equilibrium, closed-conditional status for any
  residual item, or any upgrade of the 0/2/10 counts. Green CI does not
  establish these.
- That the definitions across stages form one ontology, that juxtaposition
  is composition, that aggregate balance identifies fiscal distribution,
  that `floorRule` operates, that 1812's headline distinguishes legitimate
  from sign-flipped policy, or that Cobb–Douglas prices and the successor
  economy are one economy.
- Material validity in the world, representational adequacy, normative
  legitimacy, or contestability of definitions by affected parties. No
  deployed institution exists; appeal/contestation in modules is modelled,
  not a live remedy.
- Anything about stages 1813/1814 (frozen; 1814 failing), or authorisation
  to resume stage-number expansion, tag, release or publish. Merge to main
  and publish remain separate decisions with separate gates.

## 7. Gates that must re-run on main before any merge is called done

Gate CI 140 certified branch head `3d24776`. A merge produces a new tree on
main (and Option C / register attachment changes the tree before that), so
none of the following may be inherited from the branch run; each must be
evidenced on the merged main head:

1. Full CI on main, both jobs success, on the exact merged head.
2. Zero errors and zero formal warnings (compiler/linter/unused/deprecation),
   fixed in source, not suppressed; unique-warning class counts reported.
3. Axiom audit: standard axioms only (propext / Classical.choice /
   Quot.sound), no `sorryAx`, audit count in agreement with declarations.
4. `verify_release` PASS and `check_build_log` PASS on the main build.
5. Manifest sync: module count, audited declaration count and latest_stage
   (1812) regenerated from the merged tree and matching docs/stage notes;
   no stale counts carried from the branch manifest.
6. Identity and provenance: every commit author **and** committer Shehzad
   Ahmed only; no tool attribution anywhere in commit
   messages or repo files; no co-author trailers; checked before pushing
   and verified after; no GitHub web-editor commits.
7. Label audit on the merged tree: PARTIAL/juxtaposition/NEGATIVE labels in
   module, headline and stage note agree for 1810–1812; residual counts
   restated as 0/2/10 from the merged evidence, not copied from this brief.
8. Scope audit: 1813/1814 absent from the merge; no `essays/`, no
   `stage-871-isp`, no secret material; debt register attachment present as
   decided under Option A/C.

Until those pass on main, the correct status sentence is "merged pending
main gates," not "merged and green."

## 8. Layperson summary

Think of the programme as a farm ledger. Each stage is a page of accounts,
and the computer has checked every page's arithmetic: the sums add up, the
rules written on the page are followed, nothing is faked. That checking is
the green CI, and it is genuinely good news.

But arithmetic is not the same as meaning. Several pages use the word
"cow," and they do not all mean the same thing: on one page a cow is the
animal in the field, on another it is the right to its milk, on another a
share certificate with a cow drawn on it. Nobody has yet written the
conversion table between these meanings, and in a few places we have
actually *proved* no exact conversion exists - like proving that knowing a
village's total milk tells you nothing about who got any. One page has a
box labelled "minimum ration rule" that is connected to nothing; turning
its dial changes nothing, and we proved that too. One page's accounts still
balance if you flip every tax into a subsidy, because balancing was all
that page ever promised. And one page puts two different farms' accounts
side by side in a single total; the total is correct, but the farms were
never actually joined.

So the question is not "is the arithmetic right?" - it is. The question is
whether to file these pages into the main ledger now, with a big honest
sticky note listing every place "cow" means different things (Option A);
keep them in a drawer until the conversion tables and naming rules are
finished, which could be a long time and partly cannot be finished because
some conversions provably do not exist (Option B); or tidy the few
misleading labels and unused cross-references first, then file them with
the sticky note (Option C). Filing them does not claim the farms are one
farm, the ration rule works, or the ledger describes a real village. It
claims the pages are correct as written, labelled "partial," with their
known gaps listed where nobody can miss them.

## 9. Recommendation

**Recommend Option A - merge as PARTIAL with the debt register attached -
with Option C's item 4 (register attached to the merge record) treated as
part of Option A, and the remaining Option C items taken as an immediate
follow-up round on main rather than merge blockers.** Decision remains
Shehzad's; this brief authorises nothing.

Reasoning, in order of weight:

1. The merge question and the ROIE-mechanism question are different
   questions. Merge certifies statements-as-stated under honest labels;
   the branch evidence for that is complete (gate CI 140 both jobs,
   manifest/verify/check in agreement, repair-round disclosures landed,
   labels consistent across module/headline/note). Registry versioning,
   D1–D10 specification revision and translation objects are programme
   infrastructure that should proceed on their own decisions; holding the
   branch does not build them and they do not need the branch held.
2. Option B's completion condition is not achievable as stated: several
   translations are proved false in universal form, so "until the registry
   covers the definitions" either means forever or quietly redefines
   itself into versioned coexistence - which the registry and ledger
   already substantially record. Meanwhile the same untranslated
   definitions already sit in main through 1784; holding only the stages
   that disclosed their debt is backwards.
3. Option C's fixes are real but cosmetic relative to the risk they
   address, and each invalidates the certified head and costs a full gate
   cycle with ripple risk (a rename is a semantic revision). The
   disclosures those fixes would polish are already in the branch from the
   repair round. The one Option C item that is not cosmetic - attaching
   the debt register so labels travel with citations - should be a
   condition of merging at all, which is why it is folded into the
   recommendation. Unused imports, the `floorRule` collision warning and
   the sign-flip sentence can land as the first follow-up round on main,
   gated the same way, without holding 28 stages for them.
4. The dominant historical failure mode in this programme is not merging
   honestly-labelled PARTIAL work; it is held work going stale and
   invisible, and compile-clean being *narrated* as more than it is. Option
   A with the register attached and the Section 6 non-claims quoted in the
   merge record guards the narration risk directly, which is where the
   actual danger sits.

If Shehzad prefers the blemishes gone before main carries them, Option C
with the closed list in Section 5 is a defensible second choice, provided
the list stays closed. Option B is recommended against unless Shehzad
intends ROIE mechanism-building to become the programme's critical path, in
which case the hold should be given a named completion test (which registry
entries, which D-items, what tagging scope) rather than an open condition.

## 10. Status block

- Done: evidence read (registry 510 lines / 7 entries, pilot 1,124 lines /
  D1–D10, ledger 659 lines / T-001–T-006, specification headings and
  Appendix A, six invariants); this brief written. No repo file edited, no
  CI run, no stage created, 1813/1814 untouched and frozen.
- Running: nothing. This brief starts no background work.
- Blocked: the merge decision itself, on Shehzad. Specification revision
  (D1–D10) likewise awaits his decision under ROIE §9/§11.
- Next, only on his instruction: execute the chosen option under the
  Section 7 gates on main, single owner, checkpoint on every verdict, and
  restate counts from main evidence - not from this brief.
