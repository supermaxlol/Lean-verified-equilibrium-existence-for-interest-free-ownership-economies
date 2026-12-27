# Best plans on cuts converge, when the safe plan differs by cut

Module: `CoreClaimsCatch.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

Status: PROVED.

`CompleteLoopTreeCatch.catch_limit` takes one safe plan for all cuts. An owner who never trades has one too, but what its units are worth depends on
prices, and those differ by cut. Here the safe plan may differ by cut, as long as it converges node by node. What it eats at least is one number per node.

* `catch_moving`: the limit plan keeps the limits, eats a positive amount everywhere, and catches up with every such plan.

`catch_limit` is the case of a plan that is the same on every cut. The proof follows it step by step.
