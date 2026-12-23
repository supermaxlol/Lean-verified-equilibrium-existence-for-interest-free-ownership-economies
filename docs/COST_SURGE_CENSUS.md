# Cost-surge assumption census (Job3)

Source: `c59e913a`.
Scope: every `theorem`/`lemma` whose statement **assumes** no `Disturbance.costSurge`, or limits how many cost surges occur — as a named binder, as an antecedent inside a `∀ … →` conclusion, or through the defined predicate `FewSurges`. Concrete paths/laws that happen to have 0/1/4 surges, and theorems whose **conclusion** is a no-surge fact, are listed separately at the end and are **not** in the 33.

## Method and counts

- Corpus: 1,955 `.lean` files, 681,386 lines, 23,274 `theorem`/`lemma` declarations.
- Searched variants (case-insensitive, whole corpus): `costSurge` (68 lines, 18 files), `cost surge` (38 lines, 12 files), `surge` (211 lines, 20 files — the 2 extra files are `CompleteLoopVoteCRRAWitness.lean`, comment "No surge at any date" over `quiet`, and `CompleteLoopVoteChain.lean`, via `surge0`), `FewSurges` (10 lines, 1 file), `no_surge` (10 lines, 5 files), `one_surge` (3 lines, 1 file), `surges`, `≠ Disturbance…`, `P h … = 0`, `¬ … costSurge`, `costSurge ∉`, and hypothesis names `hc`/`hd`/`hs` (7,295 / 3,701 / 6,199 lines corpus-wide — far too common to use alone; every `hc`/`hd`/`hs` hit in a file mentioning `Disturbance` was checked against its exact type).
- Each candidate condition line was mapped to its enclosing declaration and read in context; proof-body occurrences (e.g. `have hd : d t ≠ Disturbance.costSurge` inside `adminCost_one_surge`, `CompleteLoopHours.lean:1485`) were excluded.
- Result: **33 theorems** — 31 specific to `costSurge` + 2 generic precursors (group F). By form: A path no-surge 15, B embedding no-surge 7, C law-zero 1, D exactly-one 2, E at-most-four 6, F generic 2. 15+7+1+2+6+2 = 33. All 33 are `theorem`, none `lemma`. Files: 13.

## Definitions / hypotheses structures carrying the condition

- `InstitutionalViabilityPreservation1862.lean:69` `inductive Disturbance` — constructors `none, evidenceCompromised, budgetCut, costSurge, facilityWithdrawn, reviewerCaptured, archiveRewrite, standardDrift`. Effect at `:88`: `Disturbance.costSurge` doubles all four cost fields (`costVerification`, `costAudit`, `costAppeal`, `costMaintenance`).
- `CompleteLoopCapitalRange.lean:2364` `def surges (d : ℕ → Disturbance) (t : ℕ) : ℕ := ((range t).filter fun s => d s = Disturbance.costSurge).card` — number of cost surges before date `t`.
- `CompleteLoopCapitalRange.lean:2405` `def FewSurges (d : ℕ → Disturbance) : Prop := ∀ t, surges d t ≤ 4` — the only defined predicate hiding a surge limit; group E assumes it by name (`hd : FewSurges d`).
- **No structure/class field anywhere assumes no/limited cost surges.** Checked every `structure`/`class` body for `costSurge`/`FewSurges`: none. Nearest is `CompleteLoopVoteTight.lean:247` `structure TightVotes (e : St → Disturbance) …` — its fields (`eq`, `chain`, `stock`, `split`, `last`) contain no surge condition; the condition enters only via `tight_of_chain`/`votes_tight`/`hours_votes_tight` hypotheses. No `variable` line carries a surge condition either.
- Group B's `e` is the shock embedding from `variable` lines: `CompleteLoopRepairLedger.lean:200` `{e : St → Disturbance}`, `CompleteLoopVoteTight.lean:271` `{e : St → Disturbance}` (with `{P : List St → St → ℝ}`); in `hours_tight`/`infinite_tight`/`votes_tight`/`hours_votes_tight` the `St`, `e`, `x0`, `P` are bound inside the conclusion, so the no-surge antecedent is part of what must be supplied to use the result, not a top-level binder.

## Theorems (33)

Line = theorem declaration line; condition line given where it differs.


### A. No surge on a path `d : ℕ → Disturbance`

| File:line | Theorem | Exact condition |
|---|---|---|
| `CompleteLoopChain.lean:136` (condition :137) | `adminCost_instPath_of_no_surge` | `(hd : ∀ t, d t ≠ Disturbance.costSurge)` |
| `CompleteLoopChain.lean:150` | `chain_witness` | `(hd : ∀ t, d t ≠ Disturbance.costSurge)` |
| `CompleteLoopChainCRRA.lean:137` | `crra_chain_witness` | `(hd : ∀ t, d t ≠ Disturbance.costSurge)` |
| `CompleteLoopHours.lean:1464` | `hours_chain_witness` | `(hd : ∀ t, d t ≠ Disturbance.costSurge)` |
| `CompleteLoopOneChain.lean:1866` | `witE_ohyp` | `(hd : ∀ t, d t ≠ Disturbance.costSurge)` |
| `CompleteLoopOneChain.lean:1932` | `one_chain_witness` | `(hd : ∀ t, d t ≠ Disturbance.costSurge)` |
| `CompleteLoopOneChain.lean:2014` | `witQ_ohyp` | `(hd : ∀ t, d t ≠ Disturbance.costSurge)` |
| `CompleteLoopOneChain.lean:2094` | `patient_witness` | `(hd : ∀ t, d t ≠ Disturbance.costSurge)` |
| `CompleteLoopRationed.lean:434` | `rationed_chain_witness` | `(hd : ∀ t, d t ≠ Disturbance.costSurge)` |
| `CompleteLoopSavingWorkers.lean:931` | `witY_lamI` | `(hd : ∀ t, d t ≠ Disturbance.costSurge)` |
| `CompleteLoopSavingWorkers.lean:995` | `saving_witness` | `(hd : ∀ t, d t ≠ Disturbance.costSurge)` |
| `CompleteLoopWitnesses.lean:67` | `witY_funding` | `(hd : ∀ t, d t ≠ Disturbance.costSurge)` |
| `CompleteLoopWitnesses.lean:74` | `witY_income` | `(hd : ∀ t, d t ≠ Disturbance.costSurge)` |
| `CompleteLoopWitnesses.lean:105` | `production_worker_witness` | `(hd : ∀ t, d t ≠ Disturbance.costSurge)` |
| `CompleteLoopWitnesses.lean:136` (condition :137) | `production_worker_saves_NEGATIVE` | `(hd : ∀ t, d t ≠ Disturbance.costSurge)` |

### B. No surge in shock embedding `e : St → Disturbance`

| File:line | Theorem | Exact condition |
|---|---|---|
| `CompleteLoopRepairHours.lean:506` (condition :514) | `hours_tight` | `(∀ s, e s ≠ Disturbance.costSurge) →` (antecedent inside the `∀ St e x0 P, … →` conclusion; no hypothesis name) |
| `CompleteLoopRepairInfinite.lean:440` (condition :446) | `infinite_tight` | `(∀ s, e s ≠ Disturbance.costSurge) →` (antecedent inside the `∀ St e x0 P, … →` conclusion; no hypothesis name) |
| `CompleteLoopRepairLedger.lean:241` (condition :242) | `tight_stock` | `(hs : ∀ s, e s ≠ Disturbance.costSurge)` |
| `CompleteLoopVoteTight.lean:287` (condition :288) | `tight_row` | `(hs : ∀ s, e s ≠ Disturbance.costSurge)` |
| `CompleteLoopVoteTight.lean:300` (condition :302) | `tight_of_chain` | `(hs : ∀ s, e s ≠ Disturbance.costSurge)` |
| `CompleteLoopVoteTight.lean:336` (condition :342) | `votes_tight` | `(∀ s, e s ≠ Disturbance.costSurge) →` (antecedent inside the `∀ St e x0 P T, … →` conclusion; no hypothesis name) |
| `CompleteLoopVoteTight.lean:356` (condition :363) | `hours_votes_tight` | `(∀ s, e s ≠ Disturbance.costSurge) →` (antecedent inside the `∀ St e x0 P T, … →` conclusion; no hypothesis name) |

### C. Law never draws a cost surge

| File:line | Theorem | Exact condition |
|---|---|---|
| `CompleteLoopDisturbanceLaw.lean:108` (condition :110) | `chain_survives_forever` | `(hc : ∀ h, P h Disturbance.costSurge = 0)` |

### D. Exactly one cost surge

| File:line | Theorem | Exact condition |
|---|---|---|
| `CompleteLoopHours.lean:1470` (condition :1471) | `adminCost_one_surge` | `(hs : ∀ t, d t = Disturbance.costSurge ↔ t = s)` |
| `CompleteLoopHours.lean:1503` (condition :1504) | `surge_witness` | `(hs : ∀ t, d t = Disturbance.costSurge ↔ t = s)` |

### E. At most four cost surges (`FewSurges`)

| File:line | Theorem | Exact condition |
|---|---|---|
| `CompleteLoopCapitalRange.lean:2407` | `ord_lam_mem` | `(hd : FewSurges d)`, i.e. `∀ t, surges d t ≤ 4` |
| `CompleteLoopCapitalRange.lean:2442` | `ordE_plain` | `(hd : FewSurges d)`, i.e. `∀ t, surges d t ≤ 4` |
| `CompleteLoopCapitalRange.lean:2539` | `ordinary_worker_borrows_NEGATIVE` | `(hd : FewSurges d)`, i.e. `∀ t, surges d t ≤ 4` |
| `CompleteLoopCapitalRange.lean:2556` | `ordinary_witness` | `(hd : FewSurges d)`, i.e. `∀ t, surges d t ≤ 4` |
| `CompleteLoopCapitalRange.lean:2586` | `evenE_plain` | `(hd : FewSurges d)`, i.e. `∀ t, surges d t ≤ 4` |
| `CompleteLoopCapitalRange.lean:2603` | `no_debt_witness` | `(hd : FewSurges d)`, i.e. `∀ t, surges d t ≤ 4` |

### F. Generic precursor (any disturbance `c`, instantiated at `costSurge` for group C)

| File:line | Theorem | Exact condition |
|---|---|---|
| `CompleteLoopDisturbanceLaw.lean:74` (condition :75) | `evalHist_head_zero` | `(hc : ∀ h, P h c = 0)` with `{c : Disturbance}` |
| `CompleteLoopDisturbanceLaw.lean:86` (condition :87) | `never_drawn` | `(hc : ∀ h, P h c = 0)` with `{c : Disturbance}` |

## Not counted: concrete constructions and conclusions (checked, excluded with reason)

These fix a path/law with a definite surge count, or prove a no-surge fact; they do not *assume* it. Theorems merely about them inherit the count by construction, not by hypothesis, so they are not in the 33 — flagging here so the boundary is visible:

- `CompleteLoopVoteCRRAWitness.lean:63` `def quiet : ℕ → Disturbance := fun _ => Disturbance.none` ("No surge at any date").
- `CompleteLoopVoteWitness.lean:105` `def surge0 : ℕ → Disturbance := fun t => if t = 0 then Disturbance.costSurge else Disturbance.none` — exactly one, at date 0 (used e.g. `CompleteLoopVoteChain.lean:141` `vote_chain_witness`).
- `CompleteLoopCapitalRange.lean:2417` `def surgeD` — surges exactly at `{1, 2, 5, 9}`; `:2421` `surgeD_few : FewSurges surgeD ∧ surges surgeD 10 = 4` and `:2615` `surge_witness` are conclusions about it.
- `CompleteLoopWitnesses.lean:240` `altDraw` (none/budgetCut only), `:244` `altLaw`, `:255` `altLaw_no_surge (h) : altLaw h Disturbance.costSurge = 0` — conclusion; it is what discharges group C's `hc` in `survival_witness` (`:261`).
- `CompleteLoopRepairRisk.lean:1413` `mild` (none/standardDrift only), `:1421` `cutLaw c h d := if d = Disturbance.budgetCut then c else if d = mild h then 1 - c else 0` — zero mass on `costSurge` by construction; `:1457` `mild_ne_surge : mild h ≠ Disturbance.costSurge` is a conclusion.
- `CompleteLoopTreeRangeWitness.lean:114` `def shock (b : Bool) : Disturbance := if b then Disturbance.budgetCut else Disturbance.none` — embedding with no surge by construction (the concrete instance of group B's `hs`).
- Opposite direction, excluded: `CompleteLoopCapitalRange.lean:2458` `fifth_surge_NEGATIVE (hd : 5 ≤ surges d t)` (at least five); always-surge NEGATIVEs `CompleteLoopChain.lean:192` `cost_surge_NEGATIVE`, `CompleteLoopChainCRRA.lean:155` `crra_chain_cost_surge_NEGATIVE`, `CompleteLoopDisturbanceLaw.lean:119` `alwaysSurge` / `:132` `always_surge_NEGATIVE`; `InstitutionalAccessCapstone1864.lean:59` `rotatingDisturbances` (surge every 8 dates, by construction).
- `CompleteLoopRepairRisk.lean:363` `def Reach` and theorems assuming `Reach (cutLaw …) h` restrict histories to the cutLaw support (hence no surge in the history) only transitively through `cutLaw` above; no surge condition is stated, so not counted.

## Anything wrong / caveats

- Nothing in the source looked mislabelled for this census: every no-surge/limited-surge hypothesis found is stated explicitly in the theorem (or in `FewSurges`), none is hidden in a structure field.
- One naming trap: two different `surge_witness` theorems — `CompleteLoopHours.lean:1503` (group D, assumes exactly one) and `CompleteLoopCapitalRange.lean:2615` (conclusion about `surgeD`, excluded). Likewise `witY_lamI`/`witY_funding`/`witY_income` are distinct theorems in two files.
- `production_worker_saves_NEGATIVE` (group A) is a NEGATIVE that still assumes no surge; counted, since the condition is assumed.
- Head `c59e913a` taken as given: `the supplied tree` has no `.git`, so it cannot be verified from the copy alone.
