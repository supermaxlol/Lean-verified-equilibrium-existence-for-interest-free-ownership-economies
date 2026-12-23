# What a finite change in incomes can gain, on the infinite tree

Module: `CompleteLoopTreeGain.lean`. Label: **PROVED**, with a NEGATIVE that marks its condition. Author:
Shehzad Ahmed.

A vote changes incomes at one node and its children. Going from the votes' slope form to "no coalition
gains" on the tree with no last date needs a bound on what a household gains from a finite change in its
incomes, in the catching-up sense.

| Result | Content |
| --- | --- |
| `gain_bound` | `a` feasible, positive consumption, catching up against every feasible plan with positive consumption. Raise income by `g`, zero from depth `N0`, with `κ n ∈ {0, 1}` where `g n > 0`. Every feasible rival with positive consumption is worth, from some depth on, at most `a`'s value plus `Σ π u'(c_a) g` plus any `ε > 0`. Needs only a supergradient, continuous at `a`'s consumption where income changes. No transversality condition. |
| `gain_witness` | The bound applies to an explicit line-tree economy when the root's income falls by `1/10`. |
| `gain_NEGATIVE` | Drop the condition on `κ`: with `κ = 1/2` at the root and the best plan carrying all it may, a rise of `1/10` lets a rival gain `18/11`, above the bound `2/5` plus `1`. |

Gaps. Only incomes change; a vote that moves the return on claims is not covered. Capital and prices are
held fixed. The join to the votes' slopes in the limit is next.
