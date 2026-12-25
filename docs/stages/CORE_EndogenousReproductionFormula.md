# The formula, copied word for word

Module: `EndogenousReproductionFormula.lean`. Label: **PROVED**. Author: Shehzad Ahmed.

This is `Formula.lean` of the repository `supermaxlol/endogenous-reproduction-formula`, not one letter changed. It was last changed
there in commit `d841c00b96fa843f692241318d4295be280512f2`. Its sha256 is
`2cf92e14f260a43b4c6cf77be3c72d813eeb976f64164ee2d85c73e9290fef56`, and `tests/formula_copy.py` checks that. The check is against this
number, not against the other repository, so it does not notice a later change there.

It is here so that `CoreThreeRepos` can speak of the formula's own definitions. It holds `S(t+1) = T(S(t), Γ(S(t)))`, its kernels
`kernel` and `kernelR`, and small examples. The theorems are that repository's, not new results of this one. The examples use small whole
numbers and say nothing about the core.

The 138 audited declarations are that file's own list, definitions among them. Three of its proofs use names that Lean now calls old
(`if_pos`, `if_neg`). They still check. The copy keeps them, and the retained log was made with the notices about old names switched off.
