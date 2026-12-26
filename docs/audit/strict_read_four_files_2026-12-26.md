# Strict read: CoreStartsThatLast, CoreThreeRepos, CoreBackingRule, CoreSharpRule

Commit `b1d8abbe` ("Add the starts that last, the link to the formula
and the rule on backing"), read whole; no build was run for this report.
Note: the branch head has since moved to `d626814a`; at that head only
`CoreBackingRule.lean` differs from `b1d8abbe` (+29/-1, by its message a
non-emptiness example for the one-strike rule). Everything below is
`b1d8abbe` exactly.

Read whole: `formal/CoreStartsThatLast.lean` (871 lines), `formal/CoreThreeRepos.lean` (302),
`formal/CoreBackingRule.lean` (561), `formal/CoreSharpRule.lean` (682), the four `docs/stages/CORE_*.md` pages,
the four `evidence/axioms/*.txt` files, and the definitions the statements rest on, unfolded at the same commit:
`VoteBase`/`Base`, `VoteEq`, `fromStart`/`repair_first`, `row`, `NodeLinks`, the formula file's
`System`/`kernel`/`CorrSystem`/`kernelR`, and the pinned library's `Sys`/`Kern`/`KernN`/`Strat`/`SafeFor`
(lakefile pin `3551b64b93f1af7ba505acd063fc555ca793055b`).

Five questions per file: (1) does the header say what the statement says; (2) unnamed hypotheses, and all
assumptions together; (3) does the witness really apply the theorem / is it non-vacuous; (4) does the NEGATIVE
drop one named hypothesis and is it sharp; (5) who receives the output — is it used anywhere, and does every
named quantity have a receiver.

**Verdict in one line:** no proof is wrong on its face and the axiom files are clean (only `propext`,
`Classical.choice`, `Quot.sound`; all four modules are roots in `lakefile.toml`), but there are real wording
overclaims, worst first below. The mathematics is narrower than several header/README sentences, in three
recurring ways: equilibrium objects are for a re-based or history-indexed economy, not the named one; "the rule
also reads output" is an ex-post consistency predicate, not an economy; and two NEGATIVEs are not pinned to the
case their headers describe.

## Problems, worst first

### 1. `low_standard`: "the rule also asks for output … the loop lasts" — there is no such economy in the statement

Header, `CoreBackingRule.lean:28-29`: "let the rule also ask for output of at least `s`. One `y0 > 0` serves every
rule: for `s ≤ y0` the standard never binds and the loop lasts." Page, `CORE_CoreBackingRule.md:20-21`: "let the
rule also ask for a least output. One level above zero serves every rule: a standard up to there never binds, and
the loop lasts."

What is proved, `CoreBackingRule.lean:270-276`: given `VoteBase D lbar`, `hj`, and a fixed `k`, there are
`y0 m0 M cT > 0` such that for every rule/loss/dues/chances with `Room`, positive chances and row bound `k`, and
every `s ≤ y0`, there are `z a` with `(underRule R loss dues P D).VoteEq cT z a`, capital in `[m0, M]`, and
`AlsoReads R loss s ((underRule R loss dues P D).full cT) z`, where `AlsoReads` (`:262-265`) is only the
predicate `∀ n, V.kap n = 1 ↔ (named R loss (ihl n)).isSome ∧ s ≤ yN V plain z n`.

So the equilibrium is an equilibrium of `underRule`, whose gate `kap` is a function of history alone
(`:101-106`). No `VInf` whose gate is defined from output is constructed — it could not be, since `kap` must be a
function of the node before `z` is chosen; that is exactly the fixed point the Sharp file shows can fail. What is
proved is ex-post consistency: in this equilibrium output is always at least `s`, so the history gate and the
output gate agree at every node. That is a real result, but "the rule also asks … and the loop lasts" claims an
equilibrium *of the output-reading rule*, and households in the proved `VoteEq` face the history gate, not the
announced standard. The mirror image in `CoreSharpRule` (`ReadsOutput`, `:582-584`) is honest because there the
claim is non-existence of a consistent pair; here the positive claim needs the same care. Also `y0` is chosen
after `D`, `lbar`, `k`, `b`, `hj` are fixed (`:270-271`), and `St`, `I`, `κ`, `J` are fixed types from the
section variables; the docstring's "every number of states" (`:267-269`) is not in the quantifiers — only
`Q Kd : Type`, `R`, `loss`, `dues`, `P` are quantified after `y0` (`:272`). "Serves every rule" is true only
inside one fixed economy, one levy bound, one row bound `k`.

### 2. `short_levy_NEGATIVE`: the start that "can last" is not assumed, so the NEGATIVE is not pinned to its case

Docstring, `CoreStartsThatLast.lean:714-716`: "The cap is equal to the cost and the stock is exactly one year of
costs. **The start can last.** A strategy whose first levy is below the cost doesn't, at any floor, whatever it
does later." Header `:54-55` and page `CORE_CoreStartsThatLast.md:35-36` say the same in shorter form.

The statement (`:717-720`) assumes only `VoteBase D (L * u)`, `0 ≤ u`, `InstitutionalViability x0`,
`adminCost s.inst = L`, `s.inst.budget = L`, a strategy `g` with first levy `< L`, and `0 < m`. It does not assume
`CanLast D e x0 L s`, nor any of its parts: `s.kept`, same charter, claims non-negative, capital/capacity above
zero, means, or the shock-list conditions. A start with `s.kept = False` satisfies every hypothesis and the
conclusion `∃ n, ¬ SafeFor …` holds trivially at `n = 0`, since `Safe` requires `s.kept` (`:141-144`) — nothing
about a levy that "can't be made good later" is shown for that start. The proof derives `CanLast` from the
contrary assumption that the strategy is safe at every horizon, which is why the theorem is true; but as a
NEGATIVE it does not isolate the one dropped thing (first levy below cost) from a start that was never going to
last. It is also vacuous when `L = 0` (first levy `< 0` is impossible for `Fin (L+1)`), and if `budgetCut` is on
the list with `L > 0` then `CanLast` is already impossible (`2 * adminCost ≤ L` with `adminCost = L`), so the
intended case silently needs the shock list to contain neither `budgetCut` nor (unless `L = 0`) `costSurge`.
No example in the file applies it. Fix is one hypothesis: add `CanLast D e x0 L s` (which then forces the shock
conditions) or state it for the yearly numbers.

### 3. `lock_out` and `in_turn` headers claim a general rule; the theorems are one rule each, and `in_turn` proves no lasting

Header, `CoreBackingRule.lean:31-34`: "`lock_out`: what a rule stops financing it never sees again. After one bad
reading a kind is out for good, whatever it would have lost later. `in_turn`: a rule that names each kind in turn
reads all of them again and again and never shuts. It needs room for the loss of the worst kind." Page
`CORE_CoreBackingRule.md:22-25` and README (`README.md:155-156` at this commit) repeat the general form.

`lock_out` (`:448-453`) is only about `keepLast 1 tol`: two kinds, the first kind, a history `h` with
`ruleAt … h = 0` and `tol < loss 0 h`, concluding `named … (g ++ s :: h) = some 1`. Nothing is proved about a
general `BackRule`, about other kinds, or about "what a rule stops financing" in general — for a general rule
that sentence is false (a rule can name a kind again; `eachInTurn` in the same file does). The docstring at
`:445-447` is correctly narrow; the header, page and README are not.

`in_turn` (`:472-475`) proves only `named (eachInTurn N) loss h = some ⟨h.length % (N+1), _⟩`. It does not prove
"never shuts" as a row bound (that is `never_shut`, `:383-388`, not cited in the bullet), does not mention `Room`
at all, and proves no equilibrium or lasting. Lasting for `eachInTurn` is proved only in `backing_witness` for
`N = 1` at yearly numbers (`:501`). The bullet's "It needs room for the loss of the worst kind" describes a
theorem that is not stated: `backing_loop` applied to `eachInTurn N` with `Room` — a one-line corollary that
does not exist in the file, so the output has no receiver.

### 4. `core_is_the_formula`: Γ reads the history only, the shock sequence is baked into the system, and the kernel concluded is `kernelR`, not the formula's `kernel`

Header, `CoreThreeRepos.lean:23-24`: "along every sequence of shocks the vote equilibrium with no last date is
`S(t+1) = T(S(t), Γ(S(t)))`, and all its states are in the formula's kernel at one floor." README
(`README.md:150-152`): "the core's vote equilibrium is such a path."

The statement (`:216-230`) is: there are `m cT z a` with a `VoteEq` for `fromStart e x0 s.inst f P (atStart D s) u`,
and for every `ω t`, the `path` of `formulaOf D u e x0 (fun n _ => choiceAtN … z a n) ω` from `(nodeAt ω 0, s)`
has second component `stateAtN … (nodeAt ω t)`, which is in `kernelR (coreCorr D u L e x0) (coreLegs x0 m)`.
Three narrowings the header does not carry:

- The state is `IHist St × LoopState I` and `Γ` is `fun s => g s.1 s.2` with `g = fun n _ => choiceAtN … n`
  (`:202-208`, `:222-224`): the decisions read the node (the whole shock history) and ignore the loop state
  entirely. The Limits section (`:29-31`) discloses that the state holds the past and that a state-only
  equilibrium is OPEN, which is honest; but "Γ reads it" understates it — Γ reads *only* the past, the loop state
  is redundant, and `z a` are a node-indexed plan fixed before any `ω` is chosen.
- `formulaOf` takes `ω` as a parameter and its transition consumes `ω s.1.1` (`:207-208`): for each shock sequence
  there is a different `System`. The same `z a` serve every `ω` (quantifier order `∃ z a, ∀ ω t` is correct and
  strong), but there is no single system `S(t+1) = T(S(t), Γ(S(t)))` that also generates the shocks; the shocks
  are supplied from outside, one system per sequence.
- The kernel in the conclusion is `kernelR`, the correspondence kernel (survives every finite number of dates,
  `EndogenousReproductionFormula.lean:480-489` at this commit), not `kernel`, the deterministic system's kernel
  (`:193-194`: `∀ n, viabilityIter sys v n s`) for `formulaOf`. No statement in the file puts the path states in
  `kernel (formulaOf …) v` for any `v`. The header's "the formula's kernel `kernelR`" (`:13-14`) names it, but
  the title claim "the vote equilibrium is `S(t+1) = T(S(t), Γ(S(t)))`" joins the deterministic formula to the
  correspondence kernel without saying they are two different objects in the formula file.

### 5. `loop_runs_in_kernel` / `core_is_the_formula`: the equilibrium is for a re-based economy `atStart D s`, and the levy rule's row bound is assumed, not given by `rule_of_repairable` as stated

Header, `CoreStartsThatLast.lean:34-36`: "from every start in the set, for every levy rule under the cap whose
failures come at most `k` in a row, there is a vote equilibrium with no last date whose first state is the start.
Its states follow the system's step and are in the kernel at one floor. `rule_of_repairable` gives such a levy
rule."

The `VoteEq` concluded (`:637`) is for `fromStart e x0 s.inst f P (atStart D s) u`, where `atStart` (`:501-505`)
replaces `P.K0` by `stock s`, splits capacity equally as `s.room / card J`, and replaces first shares by
`s.claims j / stock s`. That is the right construction — the start `s` need not be `D`'s own first date — but no
header, page or README sentence says the economy is re-based at `s`; "a vote equilibrium … whose first state is
the start" reads as an equilibrium of `D`. The first-state equality itself (`:638`) is genuine, including the
`kept` field by `propext` from `h.kept` (`:663-668`), and `stateAtN` sets `kept := True` by definition
(`:525-530`), so the equality carries the assumption `s.kept` rather than checking a history (see problem 8).

"Failures come at most `k` in a row" is `hrow : ∀ n, row (itree St) (fromStart …).kap n ≤ k` (`:636`), where
`kap n = if InstitutionalViability (startAt e x0 s.inst f (ihl n)) then 1 else 0`
(`CompleteLoopOutOfOrder.lean:284` at this commit) and `row` counts closures in a row up to and including the
node, resetting at an open node (`CompleteLoopNodeRange.lean:747-754`). So a "failure" is a date that *begins*
with the institution out of order, the first date included — the docstring (`:628-631`) says this, the header
bullet does not. And `rule_of_repairable` (`:467-471`) concludes only `∃ f, (∀ g x, f g x ≤ L) ∧ ∃ T, ∀ g,
T < g.length → InstitutionalViability (startAt e x0 y f g)` — eventual order, not a row bound. The row bound is
recovered inside `kern_of_canLast` via `row_early` (`:693-695`), but no named corollary states "there is a levy
rule under the cap with failures at most `k` in a row", so the header sentence "`rule_of_repairable` gives such a
levy rule" has no receiver as stated. The conclusion also gives no capital or capacity band: only kernel
membership of `stateAtN` (stock and room at least `m`, charter, claims non-negative, `kept = True`) and the step
equation (`:639-642`); the bands from `repair_first` are dropped.

### 6. `backing_iff` / `backing_loop`: "with room" hides `VoteBase`, `hj` and the chances; the band has an upper edge the Limits do not mention; the loss and dues have no receiver

Header, `CoreBackingRule.lean:24-26`: "`backing_iff`: with room, there is an equilibrium with capital in a band
above zero **iff** the dates in a row with nothing recognised have one bound for all histories." Page
`CORE_CoreBackingRule.md:18-19` and README (`README.md:153-155`) the same.

The statement (`:220-225`) also assumes `VoteBase D lbar`, `hj` (a household that never works is impatient
enough), `∀ h s, 0 < P h s`, `∀ h, ∑ s, P h s = 1`, and `[Fintype St] [DecidableEq St] [Nonempty St]
[Nonempty I]`. `backing_loop` (`:160-166`) assumes the same plus the row bound. None of `VoteBase`, `hj`, or the
chances is mentioned anywhere in the file's header or page. `Lasts` (`:152-155`) is existence of one equilibrium
with `m0 ≤ z n 0 ≤ M` at every node — an upper edge `M` as well as a floor. The Limits (`:42-43`) disclose only
"An equilibrium in which capital falls towards zero is not ruled out"; an equilibrium with capital above every
bound, or with a floor but no upper band, is equally not ruled out by the iff, and the forward direction
(`wears_out`, `:187-192`) needs the upper bound `M` to work. The iff is about *band* equilibria, both edges.

Receivers: `underRule` sets `lam n = dues (ihl n) + lost R loss (ihl n)` (`:104`), and `BackNode.goods`
(`:144-147`) names the two terms `dues * yN` and `lost * yN` in the goods balance — but nobody receives either.
There is no institution budget, no mending account, no kind-specific capital stock; contrast `StartNode.settle`
in `CompleteLoopOutOfOrder.lean:320-327`, which names paid admin, next budget and cut loss. Here the loss is
charged as a share of all output at every date the rule names a kind, whether or not anybody adds to claims, and
"that kind is financed" (`:13`) is only `kap = 1`: permission to add to claims in general (`BackNode.shut`,
`:140-142`, is the only gate), with no amount issued against the named kind recorded anywhere. The header does
disclose "The kinds are one good. They differ only by what they lose. The loss is a part of all output" (`:40-41`),
but not that the mending payment leaves the accounts to nobody, nor that financing is permission rather than
issuance. `loss : Kd → List St → ℝ` is unrestricted data indexed by the whole history (`:72-85`): it can encode
the date, past shocks, anything — "how much a kind loses is data" (`:15`) is true and stronger than it sounds.
`Room` (`:111-115`) is also stronger than "room for the loss of every kind the rule may name": it bounds
`dues h + loss k h ≤ lbar` for every state `q` (reachable or not) with `R.names q = some k`, and every history
`h`, and `0 ≤ dues h ≤ lbar` for every `h`.

### 7. `one_strike_NEGATIVE` at this commit: hypotheses never shown jointly satisfiable, and the contrast with the witness is not on the same numbers

Header, `CoreBackingRule.lean:39-40`: "a rule that strikes a kind off for good after one bad loss, when any kind
can show one at any date. On some history all kinds are out, and there is no equilibrium with capital in a band
above zero."

The statement (`:395-400`) assumes `VoteBase D lbar`, `hj`, `Room (oneStrike N tol) loss dues lbar`, positive
chances summing to one, and `hbad : ∀ k h, ∃ s, tol < loss k (s :: h)`. `Room` forces `loss k h ≤ lbar - dues h`
whenever kind `k` is named in some state, so `hbad` and `Room` together need roughly `tol < lbar`; nothing in
the file at `b1d8abbe` exhibits numbers satisfying all of it at once (the branch head `d626814a` adds exactly
that, by its message — outside this read). The NEGATIVE is therefore not shown non-vacuous in-file, and it is
not the same loss/dues/tolerance as `backing_witness`, so "keep-last lasts, one-strike does not" is not a
contrast on one example. Also `N = 0` is allowed: no kinds, `hbad` vacuous, conclusion still `¬ Lasts` — true
but not the described case. And "any kind can show one at any date" is `∃ s` — some next shock, chosen
adversarially; since chances are all positive the history tree contains it, and `¬ Lasts` is an all-histories
statement, not an almost-sure one. The timing is also one date later than the words suggest: the bad loss at
history `s :: h` is read when the rule moves to the next history (`ruleAt`/`seen`, `:72-79`), so the strike
takes effect a date after the loss is shown.

### 8. `CanLast` condition 1, "the limits were kept", is a supplied proposition, not a checked history; patience is removed by changing the people

Header, `CoreStartsThatLast.lean:22-29`, lists as condition 1 "the limits were kept, the charter is that of `x0`,
and no claim is negative", and "Patience is not in the list, nor the size of first capital, claims or capacity."

`LoopState.kept : Prop` (`:92-96`) is an arbitrary proposition carried in the state; `CanLast.kept` (`:165`) is
just `s.kept`. A start with `kept := True` passes condition 1 whatever happened before — there is no history in
the state to check it against, and `stateAtN` sets `kept := True` by definition (`:530`). `Safe` (`:141-144`)
likewise asks `s.kept ∧ SameCharter x0 s.inst ∧ (∀ j, 0 ≤ s.claims j) ∧ m ≤ stock s ∧ m ≤ s.room` — notably
not institutional viability, which genuinely comes out (`back_in_order`, `:297-303`), as the header says
(`:39-40`). But condition 1 should be read as "a token saying the limits were kept", and the page's "The limits
were kept so far" (`CORE_CoreStartsThatLast.md:17`) overstates what is in the state. `SameCharter`
(`CompleteLoopRepairRisk.lean:175-180`) also lets governance, evidence condition, archive, standard, facilities,
budget and all four costs differ from `x0`; "the charter is that of `x0`" is the defined term, fine if read as
such.

"Patience is not in the list" is proved by `kern_of_canLast` (`:684-688`) through `hasty` (`:671-673`), which
replaces every `β j` by `min (β j) (1 / (2 * (1 - δ) ^ (1 - σ j)))` and runs `loop_runs_in_kernel` for the
impatient economy, using `next_same` (`:192-195`) that the system does not read patience. That is correct for
the kernel — what is possible — and the header does separate "what is possible" from "what happens" (`:14-18`).
But any sentence of the form "from a start that passes, the loop can go on for ever" (README `README.md:145-149`)
is about a planner, or about more impatient people, not about the given households choosing; the README sentence
does add the impatience condition for the vote equilibrium, which is the honest part.

### 9. `sharp_rule_NEGATIVE`: the capacity floor `c` is existential and absent from header and page; "knows the rule / expects" has no formal object; `low_standard` is never applied to this example

Header, `CoreSharpRule.lean:12-15`: "at the standard `10.4` there is no equilibrium. With financing held open
there is one, and in every one output at the second date is below `10.4`… With financing held shut there is one,
and in every one output is at least `10.4`." Page `CORE_CoreSharpRule.md:10-13` the same. Neither mentions `c`.

The statement (`:587-594`) is `∃ c > 0, …` where `c` is the capacity floor in `V g c` (`cl := fun _ => c`,
`:186-192`), obtained from `votes_on_every_tree D_base 1` (`:596`) and proved `c ≤ 128` inside the proof
(`:619`) but not in the conclusion. So: there is a (non-explicit) capacity floor at which the example works —
not for every floor, and the floor is part of the economy whose equilibrium is said not to exist. The docstring
(`:585-586`) does say "There is a floor `c > 0` on capacity with which"; the header and page drop it. The gate
values are also restricted: the negation is over `g = 0 ∨ g = 1` with `ReadsOutput (52/5) g c z`
(`g = 1 ↔ 52/5 ≤ yN (V g c) plain z 1`, `:582-584`); output exactly at the standard is covered, as claimed,
since open gives `< 52/5` and shut gives `≥ 52/5` (`:661-672`).

"The household knows the rule" (`:10`, page `:5-6`) and "whoever expects to be shut out tomorrow saves more
today" (`:17`) have no belief or expectation object in the file. What is proved is a comparison across two
different fixed-gate economies: `open_low` (`:475-476`) `a 0 0 < 169/400` in every `VoteEq (V 1 c)`, `shut_high`
(`:529-530`) `169/400 ≤ a 0 0` in every `VoteEq (V 0 c)`, both from the first-order inequality `foc`
(`:414-419`) for the best plan. That is the right mathematics for non-existence of a consistent pair, and
"every" is genuinely meant; the expectation sentence is interpretation, not a statement. Likewise the vote: one
household, `majorityRule`, levy `lam = 0`, so the split vote in `VoteEq` (`CompleteLoopVoteTree.lean:302-314`)
does no work here; `path_eq` (`:286-292`) uses best/clear/build only.

Limits (`:23-25`) say "With a low standard the problem goes away: `CoreBackingRule.low_standard`." No theorem
applies `low_standard` to this example: that theorem is about the infinite tree, a general `D`, and a standard
below an existential `y0` for that economy; this example is three dates, `Fin 1`, standard `52/5`, and `52/5` is
never compared with any `y0`. The cross-reference is a pointer, not a receiver.

### 10. `three_agree` / `iter_iff`: the reading `Reads` is a strong assumption the header does not name, and only the fourth leg is flagged as a choice

Header, `CoreThreeRepos.lean:20-21`: "`iter_iff`: read as a system of the library, the formula's iterates are the
library's `KernN`." Page `CORE_CoreThreeRepos.md:11` the same.

`iter_iff` (`:68-70`) assumes `Reads S c v` (`:53-59`): every disturbance admissible at every state
(`∀ x w, w ∈ S.adm x`), transitions equal, `vstar v x ↔ x ∈ S.K`, and the strong direction
`∀ x ∈ S.K, ∀ a, (∀ w, S.F x a w ∈ S.K) → c.actions x a` — every decision that keeps the safe set is an
admissible action of the correspondence. For the core this is proved (`core_reads`, `:167-175`, needing
`[Nonempty St]`), because a next state in `Safe` carries `Fair` in its `kept` field. But as a general bridge
between the two repos it is not "the iterates are the same"; it is "the iterates are the same for readings in
which admissibility includes every safe-keeping decision". `three_agree` (`:176-182`) is a conjunction of two
iff-with-`CanLast`, under `VoteBase D (L * u)`, `0 ≤ u`, `InstitutionalViability x0`, `[Fintype St]
[Nonempty St] [Nonempty I]` — none named in header or page — and the floor `m` on each side is existential and
need not be the same floor. `coreLegs` (`:156-163`) reads physical as `m ≤ stock ∧ m ≤ room`, financial as
claims non-negative ("nobody owes anything"), institutional as same charter (not viability, no budget), and
coordinational as `kept`. The Limits (`:32`) flag only the fourth leg as "a choice of reading"; the other three
are choices too, in particular institutional = charter rather than the institution being in order.

### 11. Witness details: `starts_witness` labour, the 199 boundary, and no yearly-numbers equilibrium

`starts_witness` docstring, `CoreStartsThatLast.lean:760-762`: "One household holds all claims, the other works
and holds none." In `yearF` both households have `ℓ = 1/2` (`yearD`, `CompleteLoopVoteTreeWitness.lean:67-78`;
`yearF = { yearD with σ := fun _ => 4 }`), and the proof of `means` uses `0 < yearF.ℓ j` for both (`:774`). The
holder works too. The witness itself is genuine: `CanLast yearF reviewer canonicalInstitutionalState 150
(startOf ![64, 0] 0)` is constructed field by field and `lasts_iff` applied with `yearF_cap` (`:775-777`), costs
`100` units at `u = 1/10000` (1% of output), cap `150` (1.5%), no money, reviewer-capture shocks only. But it
witnesses only the kernel side; no yearly-numbers vote equilibrium from that start is exhibited, although the
hypotheses of `loop_runs_in_kernel` are satisfiable there (`ℓ > 0` gives `hj`).

`starts_NEGATIVE` (`:792-800`) is sharp at 99 vs 100 units of money (the positive conjunct at 100 is included,
good), and the no-capital start isolates `stock_pos`. But the money-can-be-taken case is shown failing at cap
`199` with no positive conjunct at cap `200` under `cuts`, so that boundary is not shown tight in-file
(`lasts_iff` would give it from a `CanLast` construction that is not made). `no_means_NEGATIVE` (`:830-835`)
assumes nothing else about the start, so it does not isolate the means condition from other failures, and no
example economy with a household with neither work nor claims and everything else in order is exhibited
(`VoteBase.able` is about `D.x0`, not about `s.claims`, so such a start is possible — just not shown).

`backing_witness` (`:494-501`) is a genuine application: `backing_iff` with `yearF_base` (lbar `1/50`), `hj`
from `ℓ > 0`, `Room` for any rule (dues `1/200`, losses at most `3/200`, sum at most `1/50`), chances `half`,
row bound `0` from `never_shut`. The "for ever" conjunct is `∀ g s, lost … (g ++ [s, true]) = 1/200 ∧
twoLosses 0 (g ++ [s, true]) = 0` — histories in which `true` (the bad first date) is earliest; `named = some 1`
is derivable but not stated, and no equilibrium or `BackNode` is exhibited, only `Lasts`. The numbers in the
docstring (wear `0.08`, patience `0.96`/`0.94`, curvature four) are inherited from `yearF`, not in the statement.

### 12. Smaller items

- `canLast_of_kernN` header (`CoreStartsThatLast.lean:30-31`): "a start that survives every finite number of
  dates is in the set. So a start outside fails by some date, at every floor." The statement (`:349-352`) needs
  `[Nonempty St] [Nonempty I]`, `VoteBase`, `0 ≤ u`, viability of `x0`, a fixed floor `m > 0`, and
  `∀ n, s ∈ KernN … n` — existence of a safe-keeping decision at each node against every shock, not one strategy
  surviving. The second sentence is the contrapositive over all floors and is not stated as a theorem.
- `state_rule_lasts` (`CoreThreeRepos.lean:258-262`) holds for every `m`, including `m ≤ 0`, by classical choice
  from `kern_inv`; `Γ` is arbitrary outside the kernel and has no fairness/vote content of its own (fairness
  follows only because the next state is in `Safe`). Header and Limits are honest that this is possibility, not
  choice; it has no receiver outside the file and does not feed `core_is_the_formula`.
- `kernels_differ_NEGATIVE` (`CoreThreeRepos.lean:106-126`) is a clean, non-vacuous NEGATIVE: `pick`/`pickC`/
  `pickV` satisfy `Reads`, `none ∈ kernelR pickC pickV`, `none ∉ Kern pick`. It isolates exactly the
  finite-horizon vs invariant-set difference. No problem.
- "Word for word" copy of the formula file (`CoreThreeRepos.lean:14-15`, page `:6-7`) and "the other two
  repositories are not changed" (`:36`) cannot be verified from this branch alone in a local read; a copy test
  `tests/formula_copy.py` was added in the same commit. The library pin in `lakefile.toml` does match the
  header's "commit pinned in `lakefile.toml`".
- `back_in_order` (`CoreStartsThatLast.lean:297-303`) has no receiver outside the file; `next_same`,
  `run_of_kernN`, `grow_mono`, `save_le`, `Run.*`, `atStart_base`, `node_step`, `nodes_in_kern`, `next_start`,
  `hasty_base`, `kern_of_canLast` are internal steps, several with header-level claims only via the headlines.

## Assumptions together, headline by headline

`VoteBase D lbar` unfolds to `Base D lbar` (`CompleteLoopVoteTreeRange.lean:234-251`: `Regular D.P`,
`MktReg D.prod`, `TopReg D.prod`, `β j < 1`, `σ j > 1`, `ℓ ≥ 0`, `∑ ℓ = 1`, `0 < δ < 1`, `0 ≤ lbar`,
`0 ≤ tlo ≤ thi ≤ 1`, `thi * lbar < α`, `(1 - tlo) * lbar < ω`) plus (`:478-490`): first shares non-negative and
summing to one, every household has labour or first claims, work cost non-negative with
`∑ work = (1 - α - γ - ω) * Y`, `0 ≤ dc < 1`, `0 < bc`, voting quota at least `1/2`, weights continuous. This
bundle is assumed, usually unnamed in the headers, in every headline below except the Sharp example, where
`D_base : VoteBase D 0` is proved (`CoreSharpRule.lean:102-128`).

| Headline | All assumptions together | Conclusion, exactly |
|---|---|---|
| `lasts_iff` (`CoreStartsThatLast.lean:700-704`) | `[Fintype St] [Nonempty St] [Nonempty I]`, `Fintype I κ J`, `DecidableEq I`; `VoteBase D (L * u)`; `0 ≤ u`; `InstitutionalViability x0` | `(∃ m > 0, s ∈ Kern (loopSys D u L e x0 m)) ↔ CanLast D e x0 L s`, with `CanLast` = kept token, same charter, claims ≥ 0, stock > 0, room > 0, means, `Repairable` (`:162-172`, `:152-160`) |
| `no_rescue` (`:709-712`) | as `lasts_iff`, plus `¬ CanLast`, `0 < m`, any `g : Strat (Choice I L) St` | `∃ n, ¬ SafeFor (loopSys … m) n s g` — planner strategies, all shocks |
| `loop_runs_in_kernel` (`:633-642`) | as `lasts_iff` plus `[DecidableEq St]`; `hj`; `∀ h s, 0 < P h s`; `∑ s, P h s = 1`; `CanLast`; `f` under cap; row bound on institution-out-of-order dates | `∃ m cT z a`, `VoteEq` for `fromStart … (atStart D s)`, first state `= s`, every node state in `Kern … m`, step equation. No band stated |
| `three_agree` (`CoreThreeRepos.lean:176-182`) | as `lasts_iff` | conjunction of two iff with `CanLast`: formula `kernelR` at some floor, library `Kern` at some floor |
| `core_is_the_formula` (`:216-230`) | as `loop_runs_in_kernel` | same `z a` for all `ω`; path in augmented state equals `stateAtN`; states in `kernelR`, one floor |
| `backing_loop` (`CoreBackingRule.lean:160-166`) | `[Fintype St] [DecidableEq St] [Nonempty St] [Nonempty I]`; `VoteBase D lbar`; `hj`; `Room R loss dues lbar`; chances positive, sum one; row bound `k` on nothing-recognised dates | `∃ m0 M cT ch z a`, `VoteEq (underRule …) cT`, capital and capacity bands, `BackNode` at every node |
| `backing_iff` (`:220-225`) | as `backing_loop` without the row bound | `Lasts (underRule …) ↔ ∃ k, ∀ n, row … kap n ≤ k`; `Lasts` = one band equilibrium, both edges (`:152-155`) |
| `low_standard` (`:270-276`) | `VoteBase D lbar`, `hj`, fixed `k`, fixed `St I κ J D lbar`; then ∀ rule/loss/dues/chances with `Room`, chances, row `≤ k`; `s ≤ y0` | equilibrium of `underRule` in a band, plus `AlsoReads` consistency. No output-gated economy |
| `one_strike_NEGATIVE` (`:395-400`) | as `backing_loop` with `R = oneStrike N tol`, plus `hbad`; no row bound | `¬ Lasts (underRule (oneStrike N tol) …)` |
| `sharp_rule_NEGATIVE` (`CoreSharpRule.lean:587-594`) | none — concrete `P`, `D`, `D_base` proved; `c` existential from `votes_on_every_tree` | `∃ c > 0`: equilibria at `g = 1` and `g = 0`, output `< 52/5` in every open one, `≥ 52/5` in every shut one, no consistent `g ∈ {0,1}` pair |

## Receivers

Searched at `b1d8abbe` across `formal/`, `docs/`, `README.md`:

- Used in another formal file: `lasts_iff`, `loop_runs_in_kernel`, `canLast_of_kernN` (all by
  `CoreThreeRepos`); `backing_iff` (by `backing_witness` and `one_strike_NEGATIVE` in its own file). That is
  the whole formal receiver list for these four files' headlines.
- Named only in README / `docs/PROGRAMME_STATUS.md` / stage pages, with no formal receiver:
  `no_rescue`, `three_agree`, `core_is_the_formula`, `state_rule_lasts`, `backing_loop`, `low_standard`,
  `one_strike_NEGATIVE`, `sharp_rule_NEGATIVE`, `starts_witness`, `backing_witness`, `lock_out`, `in_turn`.
  `low_standard` and `sharp_rule_NEGATIVE` name each other in headers/pages only; no theorem joins them.
- Quantities with no receiver inside their own statements: the dues and loss payments in `BackNode.goods`
  (no budget/account receives them); the named kind (no issuance amount against it); the capacity floor `c` in
  `sharp_rule_NEGATIVE`'s header/page (present in the statement, dropped in the prose); the upper band `M` in
  `Lasts` (present in the statement, dropped in the Limits).

## What is sound and should not be weakened

- `lasts_iff` itself: the five conditions are exactly `CanLast` unfolded, including the conjunction in
  `Repairable` (the header's item 5 reads as a dichotomy; formally the third clause
  `adminCost < L ∨ (adminCost = L ∧ adminCost ≤ budget)` holds unconditionally, which given `2 * adminCost ≤ L`
  under a budget cut is equivalent to what the header says, including the `adminCost = L = 0` corner).
- The possible/happens separation in `CoreStartsThatLast` is real: kernel via planner/impatient people,
  equilibrium via `hj` + chances + levy rule. The overclaims are in sentences that blur it, not in the theorems.
- `kernels_differ_NEGATIVE` and the Sharp bounds (`open_low`/`shut_high` for *every* equilibrium, exact threshold
  `169/400`, output `16√K`, standard `52/5`) are exact and non-vacuous; `starts_NEGATIVE` at 99/100 and
  `backing_witness` really apply their iff theorems.
- Axiom files: every audited declaration in the four files depends only on `propext`, `Classical.choice`,
  `Quot.sound` (two in `CoreThreeRepos` on none / fewer). No `sorryAx`. This read did not rebuild; compile
  status is taken from the axiom evidence and root list at `b1d8abbe`, not re-verified locally.
