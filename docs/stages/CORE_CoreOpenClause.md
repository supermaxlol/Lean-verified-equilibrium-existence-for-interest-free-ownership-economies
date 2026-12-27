# A clause that claims can't close

Module: `CoreOpenClause.lean`. Label: **PROVED and NEGATIVE**, with the limits named below. Author: Shehzad Ahmed.

A **clause** says how the voting rule may be changed: weights and a quota. It covers itself. `CoreFirstCharter` shows that a rule by claims, changed by claims, never
goes. Here the clause is written apart from the rule.

## PROVED

- `clause_open`: a clause that counts heads, labour or any other weights that claims don't move is **open** for every group above its quota: the group is
  decisive under it at every division of claims. Then the clause stays unless some member of the group agrees to change it, along every history (`clause_stays`).
- `claims_clause_closes`: a clause that counts claims is open for no group but everybody, at any quota.
- `heads_clause_opens`: in the town of `CoreFirstCharter`, run by claims, the workers all gain from the other path at every node with a levy. So a clause by
  heads lets them carry it at every node, while the clause by claims never does (`by_claims`). The clause decides, not the rule.
- `heads_clause_witness`: the same at yearly numbers.

## NEGATIVE

- `no_neutral_clause_NEGATIVE`: no clause is open for two groups that have no member in common. When the weights don't move, whoever is decisive once is decisive for ever.
  So where two groups always disagree, at each division of claims at most one of the two can carry a change.
  If the weights don't move with claims, it is the same one for ever.

## Limits

- A clause is weights and a quota of at least a half. Clauses by lot, by turns or with two chambers are not covered.
- `heads_clause_opens` judges the other path as `CoreRuleKeepsItself` does: prices are given to each voter, and capital stays as it is.
- That people obey the clause is assumed. Law and force are not modelled.
