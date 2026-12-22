# CRRA owners in equilibrium for any resource function

Module: `CompleteLoopCRRAGeneric.lean`. Label: **PROVED**. Author: Shehzad Ahmed.

The finite-horizon (Brouwer) and infinite-horizon (diagonal subsequence, Tannery) CRRA equilibrium
of `CompleteLoopCRRAProduction` and `CompleteLoopCRRAInfinite`, stated for any resource function
`F` that is positive, increasing, continuous on `(0, ∞)` and falls per unit of capital (fields of
`CBase`). The proofs are those two files' with `res P` replaced by `F`. Instances: the production
core's `res P`; rationed output `CompleteLoopRationed.resR P`.
