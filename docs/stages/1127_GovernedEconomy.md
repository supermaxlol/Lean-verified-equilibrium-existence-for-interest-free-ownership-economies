# Stage 1127: GovernedEconomy (governance sets the issuance rule inside the economy)

File: [`formal/GovernedEconomy.lean`](../../formal/GovernedEconomy.lean) (4 audited declarations; imports `OwnerWeights`, `ShareWeightedVoting`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Status: **PARTIAL**. Equilibrium is assumed where stated. Governance restrictions remain.

**Results.**

* `equal_weights_keep`: with equal saving weights, saving leaves shares unchanged, so the share step is issuance alone.
* `governed_vote_constant`: in an equilibrium of a Stage 1024 economy with equal saving weights (equal patience, Stage 1122) whose rule `λ` is the date-0 share-weighted vote, the vote at every date equals the rule in force. Governance and the economy agree at every date.
* `governed_settlement`: in that economy, if the vote is pro rata (`λ = 1`) the amount settled each date is that date's investment; if the vote is a mixed rule `0 < λ < 1`, the bids settle `λ` times investment and the rest is granted (Stage 1121).
* `saving_flips_vote` (NEGATIVE): with unequal saving weights the vote can change. Three owners with shares `(3/10, 3/10, 2/5)` vote for the mixed rule. If the third saves three times as much per unit held, one date of saving gives `(1/6, 1/6, 2/3)` and the vote becomes pro rata.

**Built on.** Stage 891 (`step_frozen`), Stage 882 (`votedRule`, `issue`, `below`, `above`), Stage 909 (`saveStep`, `stepK`), Stage 1122 (weights are patience), Stage 1121 (`settled_is_invest`, `grant_shortfall`), Stage 1024 (`Equilibrium`).


## Not claimed

A vote retaken each date when patience differs, and the equilibrium it gives. Other governance rules (caps, levies of Stage 1089) inside the economy.
