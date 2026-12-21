# Stage 1127: GovernedEconomy (governance sets the issuance rule inside the economy)

File: [`formal/GovernedEconomy.lean`](../../formal/GovernedEconomy.lean) (5 audited declarations; imports `OwnerWeights`, `ShareWeightedVoting`). Witness and NEGATIVE were already present, so no declaration was added in this round; no CI verdict in evidence in this round.

Status: **PARTIAL**. Equilibrium is assumed where stated. Governance restrictions remain.

**Results.**

* `equal_weights_keep`: with equal saving weights, saving leaves shares unchanged, so the share step is issuance alone.
* `governed_vote_constant`: in an equilibrium of a Stage 1024 economy with equal saving weights (equal patience, Stage 1122) whose rule `λ` is the date-0 share-weighted vote, the vote at every date equals the rule in force. Governance and the economy agree at every date.
* `governed_settlement`: in that economy, if the vote is pro rata (`λ = 1`) the amount settled each date is that date's investment; if the vote is a mixed rule `0 < λ < 1`, the bids settle `λ` times investment and the rest is granted (Stage 1121).
* `saving_flips_vote` (NEGATIVE): with unequal saving weights the vote can change. Three owners with shares `(3/10, 3/10, 2/5)` vote for the mixed rule. If the third saves three times as much per unit held, one date of saving gives `(1/6, 1/6, 2/3)` and the vote becomes pro rata.
* `governed_settlement_witness`: joint-hypothesis witness. Stage 1105's concrete two-type witness economy is valid with equal saving weights (`κ` constantly `1`, so `c = 1`) and equal initial shares, so with `lo = 1 / 2` the date-0 share-weighted vote is pro rata and equals the rule in force (`lam = 1`); its constructed path is an equilibrium (Stage 1024 `Valid.equilibrium`), the headline conclusion holds at date `0`, and the settled amount there equals that date's investment. The witness shows the hypotheses are inhabited; unequal patience and a vote retaken each date remain open, so the status stays PARTIAL.

**Built on.** Stage 891 (`step_frozen`), Stage 882 (`votedRule`, `issue`, `below`, `above`), Stage 909 (`saveStep`, `stepK`), Stage 1122 (weights are patience), Stage 1121 (`settled_is_invest`, `grant_shortfall`), Stage 1024 (`Equilibrium`).


## Not claimed

A vote retaken each date when patience differs, and the equilibrium it gives. Other governance rules (caps, levies of Stage 1089) inside the economy.
