# Stage 1266 — AmendmentBackwardInduction

**Status: PARTIAL.** Menu, agenda, voting rule, share path, discount,
horizon and payoff channels are supplied; continuation values,
successor, path and subgame perfection are derived. Existence is by
construction over a finite menu and finite horizon; no fixed-point
theorem and no convexification (Stage 1241 `no_fake_convexity` is
the method boundary, bundled in the NEGATIVE).

## What is proved

- `govValue_equations`: zero remaining dates is zero; at `k + 1`
  the value is the continuation payoff of the backward-induction
  successor. The recursion interface for Stages 1267–1270.
- `adoption_iff_beats_continuation`: successor constitution is the
  agenda proposal exactly when it is in-menu and either is the
  status quo or `Beats` it in continuation payoff (Stage 1265
  `Beats`); non-beating proposals, indifference included, keep the
  status quo. Access component likewise at `AccessBeats` —
  preference-based, repairing Stage 1253's preference-blind access
  step.
- `successor_in_menu`, `pathFrom_succ_shift`, `value_eq_sum`:
  successor of an in-menu rule is in-menu; value equals the
  discounted payoff sum along the constructed path.
- `backward_induction_exists` (principal): from any in-menu initial
  constitution/access regime, the constructed path stays in-menu,
  is `SubgamePerfect` (agenda-bound sense, defined in the module),
  and its discounted payoff sum equals `govValue` at the horizon.
- `myopic_regression`: zero remaining dates recovers the myopic
  test; at the capped rule with non-negative cap it is exactly
  Stage 1253 `ruleSuccessor` adoption (constitution component;
  access differs by the preference repair, named). Singleton menu
  recovers the fixed rule. Stage 1227 `retaken_vote_not_stable`
  transported.
- NEGATIVE `agenda_dependence`: same menu/rule/payoffs, swap vs
  identity agenda — different paths, values `2` vs `0`; Stage 1241
  `no_fake_convexity` bundled. Backward induction selects given
  agenda power, it does not dissolve it.
- NEGATIVE `spe_not_unique_off_path`: identity agenda, doubling the
  never-proposed challenger's channel leaves path and status-quo
  value unchanged, doubles the challenger value (`2` vs `4`).
  No uniqueness claimed.

## Non-vacuity witness (`backward_induction_witness`)

Two holders, majority rule, discount one, horizon two, constitutions
differing only in `lo`, channels reading `lo`.

- Game A (distribution `2 * lo`, swap agenda, equal shares):
  challenger pays `1` per holder, status quo `0`; adopted at date
  zero, kept at date one, value `2`, path subgame-perfect.
- Game B (distribution `4 * (1 - lo)`, access value `(5/2) * lo`,
  agenda always proposes challenger, shares concentrate to
  `![1, 0]`): challenger beats status quo myopically at date zero
  (`5/2` vs `2` per holder) but forward-looking play refuses it —
  tomorrow's decisive holder gets `5/2` under the challenger
  against `4` under the status quo and no return is ever proposed.
  Values `6` (holder 0) and `2` (holder 1). This refusal is what
  distinguishes Stage 1266 from Stage 1253.
- Game C (game B channels, swap agenda, concentrating shares):
  constitution flips `c0 → c1 → c0`.

## Conventions and design forms fixed at drafting

- Timing: an amendment adopted at date `t` determines the date-`t`
  payoff. Continuation payoff of candidate `c'` is today's payoff
  under `c'` plus discounted `govValue` from tomorrow; terminal
  value at zero remaining dates is zero. Constitution and access
  tests are simultaneous, each holding the other component fixed.
- `govValue` takes the date explicitly (`govValue game k t c r i`)
  because shares/payoffs are dated; the design's remaining-dates
  signature would recover the date by subtraction.
- `SubgamePerfect` is agenda-bound: successor equals the
  adoption-test successor of the agenda proposal at every date. It
  does not assert no in-menu constitution beats the status quo;
  that open-menu notion is Stage 1267's `Unbeaten`.
- `adoption_iff_beats_continuation` and the myopic regression carry
  in-menu hypotheses: without them the iff is false when the agenda
  proposes the status quo itself outside the menu (successor equals
  proposal, membership clause false).
- Share path is a named interface (Stage 1257's share map generates
  it in Stage 1270); discount may be one — finite horizon needs no
  contraction.

## Built on

Stage 1265 `VotingRule`/`Beats`/`majorityRule`/`cappedRule`; Stage
1253 `GovernanceMenu`/`amendmentPayoff`/`ruleSuccessor`; Stage 1230
`Constitution`; Stage 1233 `AccessRegime`; Stage 1241
`no_fake_convexity`; Stage 1227 `retaken_vote_not_stable`. All
citations grep-verified in `formal/` (1265 landed there during
drafting). No backward-induction/continuation-value object existed
in the base.

## Not claimed

Agenda/rule/channels are right; uniqueness, stability or
unbeaten-ness of subgame-perfect play; governance equilibrium
implies market clearing; infinite horizons. Manifest/lakefile/
axiom-log entries follow CI confirmation.

Verification: stub-compiled clean (exit 0, no warnings) against
exact-signature stubs of the five imports; all 35 declarations
`#print axioms`, standard axioms except the two theorems citing
stubbed `no_fake_convexity`/`retaken_vote_not_stable` (proved in
the real modules). CI against the real import chain is still the
first full compiler.

## Stricter audit fix

`spe_not_unique_off_path` now carries subgame-perfect legs.
Both identity games are subgame-perfect from the status quo.
Both are subgame-perfect from the challenger.
Off-path values still differ. Status remains PARTIAL.

## Backfill NEGATIVE

The witness was already present: `backward_induction_witness`
applies `backward_induction_exists` by name at witness game A.
Added `backward_induction_hc0_drop_NEGATIVE`, same game and
witness access regime (`hr0` still holds), dropping only the
named hypothesis `hc0 : c0 ∈ game.menu.constitutions` at an
initial constitution with `lo = 2` outside the menu: the path
starts outside the menu, so stays-in-menu fails at date zero.
Corrected count: 36 declarations (19 definitions, 17 theorems),
superseding the 35 recorded above. Status remains PARTIAL; no
label upgrade. Not compiled in this round; CI is the verdict.
