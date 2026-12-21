# Stage 1071: ProductionChains (equilibrium across production chains)

File: [`formal/ProductionChains.lean`](../../formal/ProductionChains.lean) (10 audited declarations; imports Mathlib, `MultiIssueEquilibrium`, `JointProduction`). Evidence status for this backfill round: not compiled, no CI verdict in evidence.

**Results.**

* `tier_total`: a chain of `n` tiers with coefficient `a < 1` needs `y (1 - a ^ n) / (1 - a)` in gross output.
* `chain_bounded`, `chain_tendsto`: the requirement stays below `y / (1 - a)` and tends to it.
* `deep_chain_unbounded` (NEGATIVE): with `a = 1` the requirement is unbounded.

**Built on.** Stage 408 (`joint_408`, `joint_dates_408`), Stage 414 (`multi_issue_414`).

* `chain_bounded_composition` (fix-brief alias round, PARTIAL integration): `chain_bounded` composed with Stage 414's `multi_issue_exists` (`multi_issue_414`), applied in the proof; qualified `#print axioms` lines were also added for the three aliases. The witness is a three-tier chain with coefficient `1 / 2` and final output `2` beside one issue (technology `1`, capacity `10`, price band `[1, 2]`, budget `4`, constant demand `2`); the NEGATIVE drops the named hypothesis `ha` (`a < 1`): coefficient `2`, output `1`, two tiers give total `3` above the bound `-1`. `joint_408` and `joint_dates_408` remain aliases not used in proofs.

Status: the formal header states no PROVED/PARTIAL label (branching chains
and price formation between tiers beyond Stages 408 and 414 not claimed;
the composition is labelled PARTIAL integration in-file). Label mismatch
flagged: this note previously said **PROVED**, which has no counterpart in
the formal header; no label is upgraded or asserted beyond the header.
Witness and NEGATIVE were already in-file
(`chain_bounded_composition_witness`, applying
`chain_bounded_composition` by name at coefficient `1 / 2`, final output
`2`, three tiers, and `chain_bounded_composition_NEGATIVE`, dropping the
named hypothesis `ha` while `0 ≤ a` and `0 ≤ y` still hold; the header's
`deep_chain_unbounded` is a further NEGATIVE at `a = 1`), so this round
changed only this note (label alignment; count verified 10).

## Not claimed

Branching chains, or prices set between tiers beyond Stages 408 and 414.
