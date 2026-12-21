# Stage 1265 — VotingRulesOnMenu

**Label: PARTIAL** (rule, payoff function and shares supplied; beat
relation and its rule-dependence derived). 18 declarations
(11 definitions including 4 witness definitions, 7 theorems),
`#print axioms` on each. Not compiled at drafting; CI compiles the integrated library.

## What is proved

- `VotingRule`: weights as a function of shares plus a quota, with
  weight non-negativity at non-negative shares. Instances
  `majorityRule` (share weights, quota 1/2), `supermajorityRule q`,
  `cappedRule κ q` (Stage 1231 capped weights), `patienceRule β q`
  (Stage 1228 patience-weighted shares).
- `Beats rule pay x c' c`: some coalition decisive under the rule
  strictly prefers `c'` to `c` member by member. `Unbeaten` on a
  menu. This is the comparison Stage 1266 backward induction
  consumes at continuation payoffs.
- `beats_irrefl`: no constitution beats itself (quota
  non-negative; see corrections).
- `majority_beats_characterisation`: majority beats iff a
  share-weight coalition above one half strictly prefers; Stage
  1253's successor at vote cap ≥ 1, amendment quota 1/2, simplex
  shares adopts the agenda proposal iff in menu and (status quo or
  beats it at Stage 1253 payoff channels). The hard-wired adoption
  condition is `Beats` at `majorityRule`.
- `supermajority_monotone`: raising quota shrinks `Beats`; at
  quota ≥ 1/2 disjoint coalitions cannot both be decisive
  (Stage 1081 `quota_proper`).
- `capped_rule_bounds`: under Stage 1231 `CapHolds` no singleton
  carries a beat at the capped rule; cap ≥ 1 on the simplex
  recovers majority beats.
- `patience_rule_capture`: along Stage 1228's patience path, once
  the most patient type holds more than half the shares it alone
  is decisive at the patience-weighted rule (quota 1/2) at every
  later date, beating every constitution it strictly prefers;
  equal patience recovers majority beats (common-scale weights)
  and every type is patient (`equal_patience_regression`).
- NEGATIVE `rule_choice_not_chosen`: one menu/payoff/shares, three
  verdicts (majority carries challenger, supermajority neither,
  capped carries status quo); transported Stage 1231 veto player,
  Stage 1229 blocking minority, Stage 1228 patience capture.
  Choosing the rule is not endogenised here.

## Non-vacuity witness

`voting_rules_witness`, computed in full. Holders `Fin 3`, shares
`![3/5, 1/5, 1/5]` (simplex checked), status quo and challenger
differing only in `lo` (0 vs 1), payoff only holder 0 prefers the
challenger. Cap condition at `κ = 1/4`, `q = 1/2` checked
(`1/4 ≤ 1/2 · 13/20`). Majority: challenger beats (`3/5 > 1/2`),
not conversely (≤ `2/5`). Supermajority `3/4`: neither beats
(≤ `3/5`), both unbeaten on the two-item menu. Capped `1/4`:
weights `![1/4, 1/5, 1/5]`, total `13/20`; challenger does not
beat (`1/4 ≤ 13/40`), status quo beats through `{1,2}`
(`2/5 > 13/40`).

## Corrections to the design sketch

1. `weights_nonneg` conditioned on non-negative shares (majority
   weights are the shares themselves); capped/patience weights use
   `max κ 0` / `max (β i) 0` so instances are total, agreeing with
   Stage 1231/1228 forms at non-negative cap/patience.
2. Design witness shares `![1/2, 1/4, 1/4]` do not give the
   claimed verdicts under strict decisiveness (exactly half is
   not decisive; unanimous preference beats at quota 3/4 through
   the whole electorate; capped small holders beat in reverse).
   Witness redesigned as above; capped verdict is reverse-beats,
   not neither — three rules, three verdicts.
3. `beats_irrefl` requires `0 ≤ rule.quota`: at negative quota the
   empty coalition is decisive and vacuously prefers.
4. Declaration count 18 vs design 11–13: four witness definitions
   made explicit so the witness and NEGATIVE cite one instance.
5. Majority-successor join needs status quo in menu (else
   successor equals an out-of-menu agenda item equal to status
   quo, breaking the stated iff).

## Built on / supplied vs derived

Stage 1081 `Decisive`/`weight`/`quota_proper`; Stage 1231
`cappedWeights`/`CapHolds`/`cap_not_decentralisation`; Stage 1228
`PatienceVote`/`eventual_rule_capture`/`equal_patience_regression`/
`patience_captures_rule` over Stage 1227 `votePath`; Stage 1229
`blocking_minority_veto`; Stage 1253 `GovernanceMenu`/
`amendmentPayoff`/`ruleSuccessor`. Supplied: rule, payoff
channels, shares, agenda. Derived: beat relation, rule
comparisons, capture in beats language.

## Not claimed

Any rule is the right rule; menu preference independent of a named
rule; agenda power derived; `Unbeaten` inhabited in general
(cycles, Stage 1267); payoff channels derived.

## Risks for CI

`Iff.rfl` majority characterisation (defeq through `Beats`/
`Decisive`/structure projections); `change` forms for quota
projections; matrix-value `norm_num` in witness weights;
`Finset.sum_pair` side conditions at `{1,2}`; conjunction indices
on transported NEGATIVEs (checked against source, and
`cap_not_decentralisation.2.2.2.2.1` matches Stage 1253 usage);
unused-import lint if any import resolves only transitively (all
six used by qualified name). Manifest/lakefile/axiom-log entries
follow CI confirmation.

## Backfill NEGATIVE

The witness was already present: `voting_rules_witness` applies
`beats_irrefl` by name at quota `3 / 4` on the witness model.
Added `beats_irrefl_hq_drop_NEGATIVE`, same witness payoff,
shares and status quo, dropping only the named hypothesis
`hq : 0 ≤ rule.quota` at quota `-1` (`hx` still holds): the
empty coalition is decisive and the status quo beats itself.
Corrected count: 19 declarations (11 definitions, 8 theorems),
superseding the 18 recorded above. Status remains PARTIAL; no
label upgrade. Not compiled in this round; CI is the verdict.
