# Unified self-governing loop: budget size, tax split, investment, and charter persistence

Module: `formal/CoreSelfGoverningLoop.lean`. Label: **PROVED**. Author: Shehzad Ahmed.

Earlier modules proved endogenous levy-size voting (`CompleteLoopAmendSize`), dynamic class-share persistence (`CoreAboveStays`), and two-date foreseen constitutional stability (`CoreLaterVotes`) on separate equilibrium statements. This module joins all four collective-choice margins at one infinite-horizon equilibrium tuple.

## Main results

- `general_size_ballot_of_bears`: extends node-level levy-size voting from claims-weighted majority rule to any weighted quota rule with `1 / 2 ≤ quota < 1` (including headcount voting) whenever every household bears a positive fraction of the levy.
- `stochastic_self_governing_loop`: on any stochastic shock tree with budget-cut closures and two working/saving classes (`1 / 2 ≤ ∑_{i ∈ G} D.ℓ i`), one infinite-horizon equilibrium tuple `(cT, z, a)` simultaneously satisfies `Complete`, selects the exact minimum viable repair levy on the size ballot, selects the work-incidence split and compute investment on the policy ballots, and preserves `1 / 2 < ∑_{i ∈ G} xN ... n i` so no coalition outside `G` can ever overturn `majorityRule` (`self_governing_yearly_witness`).
- `foreseen_self_governing_charters`: for any levy `0 < lam ≤ 1 / 500` and any second constitutional convention date `T`, both the claims-weighted town and the headcount town admit one equilibrium tuple each where `lam` stands unbeaten on `{l | lam ≤ l}`, voters choose opposite tax splits (`0` vs `1`), and both charters defeat replacement under two-date continuation foresight at dates `0` and `T`.
- `unprotected_zero_levy_defunds_NEGATIVE`: removing the viability floor from a node-myopic budget menu allows `0` to defeat every positive administrative levy.

## Scope boundaries

In the stochastic join, levy-size voters evaluate node-level dues above the quiet-date viability floor, while full general-equilibrium continuation foresight across two charter vote dates is proved for steady small levies `0 < lam ≤ 1 / 500`. Unlimited multi-date charter re-voting under large stochastic shocks remains open.
