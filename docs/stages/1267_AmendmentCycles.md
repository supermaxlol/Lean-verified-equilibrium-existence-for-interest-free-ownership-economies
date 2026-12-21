# Stage 1267 — AmendmentCycles

**Label: PARTIAL with NEGATIVE principal** (menu, payoffs and shares
supplied; cycle, stability condition and bias price derived; stability
leg proved for the stated rule family). 13 declarations (5 exhibit
definitions, 8 theorems), `#print axioms` on each. Not compiled at
drafting; CI compiles the integrated library. Stage 1265 `VotingRulesOnMenu` is
imported from drafts and must land first.

## Channel check (the design's flagged risk)

The cyclic payoff is **not realisable through Stage 1253's channels**
at equal shares, proved as `cycle_not_channel_realisable`:
`amendmentPayoff menu x c i = x i * distribution c - auditIncidence c +
accessValue c`, so holder variation enters only through the
share-weighted distribution term and audit/access are common. At equal
shares all holders rank constitutions identically. More generally
`channel_single_crossing` proves the channel payoff gain from a
higher-distribution constitution is monotone in the holder's share —
the channels are one-dimensional in the holder. The cycle is therefore
stated directly as `pay` (the design's stated alternative): it is a
property of general continuation payoffs, which Stage 1266 feeds to
`Beats` and which need not be single-crossing, not of the landed
channels. A median-holder unbeaten theorem at general unequal shares
is **not** claimed.

## What is proved

- NEGATIVE `majority_cycle` (principal): Fin 3 equal shares, three
  constitutions differing only in `lo`, cyclic payoff matrix
  (A: ![2,0,1], B: ![1,2,0], C: ![0,1,2]). A beats B via {0,2},
  B beats C via {0,1}, C beats A via {1,2}; no unbeaten constitution
  on the menu. Agenda order selects the pairwise winner.
- `channel_single_crossing`, NEGATIVE `cycle_not_channel_realisable`
  (above).
- `supermajority_stable_choice`: if no coalition missing one holder is
  decisive at quota q (exact condition against strict decisiveness;
  on the simplex q ≥ 1 − min share), every nonempty finite menu has
  an unbeaten constitution at `supermajorityRule q` — payoff-sum
  maximiser; a beating coalition is forced to be the whole electorate
  via Stage 1081 `decisive_mono`, and unanimous strict preference
  contradicts maximality.
- NEGATIVE `quota_one_paralysis`: at quota 1 nothing beats anything,
  even unanimously preferred challengers. Stability by paralysis,
  named as such; stabilising quota must stay below 1.
- `median_restores_stability_1d`: Stage 1253
  `median_policy_equilibrium` transported — single-peaked scalar
  policy has a median carrying ≥ half the weight against every
  alternative. Exact scope boundary of the cycle.
- NEGATIVE `stability_is_status_quo_bias`: on the exhibit at q = 3/4,
  holders {0,2} (strict majority) strictly prefer A to status quo B
  and carry it at majority quota, yet B is unbeaten at 3/4, {0,2} is
  not decisive there, holder 1 blocks; Stage 1229
  `blocking_minority_veto` transported. Exhibited pair only — no
  Arrow theorem claimed (no Arrow object in base).
- `amendment_cycles_witness` (non-vacuity): simplex shares, majority
  cycle/no unbeaten, quota condition of the stability theorem
  verified on the same exhibit at 3/4 (pair weight 2/3, 3/4 < 2/3
  false), unbeaten constitution at 3/4 obtained from the stability
  theorem at verified hypotheses.

## Deviations from design

1. Cyclic payoff stated directly as `pay`, not through channels —
   proved impossible at equal shares (above).
2. Agenda corollary stated as pairwise-elimination dependence, not a
   Stage 1266 subgame-perfect statement (1266 not yet landed); the
   exhibit is the payoff input its agenda-dependence result should
   consume.
3. Median leg transported from Stage 1253 rather than restated in
   `Unbeaten` language, since the scalar-policy median statement is
   the landed form; the channel single-crossing result carries the
   scope boundary for constitutions.

## Citations verified by grep

Stage 1265 draft `VotingRule`/`majorityRule`/`supermajorityRule`/
`Beats`/`Unbeaten` signatures; Stage 1081 `VotingPower.Decisive`/
`weight`/`decisive_mono`; Stage 1253 `GovernanceMenu`/
`amendmentPayoff`/`median_policy_equilibrium` (cited with `(I := Fin 3)`);
Stage 1229 `blocking_minority_veto` (cited `(ι := Fin 3)`, components
.2.1/.2.2.1), `Blocking`; `Constitution` fields; `VotedOwnership.Simplex`
shape. Manifest/lakefile/axiom-log entries follow CI confirmation.

## Risks for CI

- Defeq between `Beats majorityRule …` decisiveness
  (`(majorityRule).weights = id`, quota 1/2) and the stated
  `Decisive cycleShares (1/2) S` form in coalition witnesses and in
  `cycle_not_channel_realisable`'s nonemptiness helper; same for
  `supermajorityRule q` in `supermajority_stable_choice` /
  `quota_one_paralysis` / bias theorem.
- `Finset.sum_const` rewriting both sums in decisive computations,
  then `nsmul` normalisation by `simp`/`norm_num`.
- Matrix evaluation `![2,0,1] i` after `fin_cases i` under
  `norm_num [cyclePay, cycleA, cycleB]` (if-conditions on `lo`).
- `Finset.exists_of_ssubset` / `ssubset_univ_iff` names and the
  `hS ▸ Finset.mem_univ i` transport direction.
- Transitive name resolution: `DesignRule.SinglePeaked/Median`,
  `VotedOwnership.Simplex` (both used the same way in landed/draft
  files); unused-import lint if any import resolves only transitively.

## Backfill NEGATIVE

The witness was already present: `amendment_cycles_witness`
applies `supermajority_stable_choice` by name at quota `3 / 4`
on the cycle exhibit. Added
`supermajority_stable_choice_hcond_drop_NEGATIVE`, same payoff,
equal shares and menu (`hx` and `hmenu` still hold), dropping
only the named hypothesis
`hcond : ∀ i, ¬ Decisive x q (univ \ {i})` at quota `1 / 2`:
the coalition missing holder `1` is decisive there and no menu
constitution is unbeaten — the majority cycle. Corrected count:
14 declarations (5 definitions, 9 theorems), superseding the 13
recorded above. Label remains PARTIAL with NEGATIVE principal;
no label upgrade. Not compiled in this round; CI is the verdict.
