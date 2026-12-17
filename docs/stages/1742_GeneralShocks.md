# Stage 1742 -- GeneralShocks

# General shocks (Stage 1742)

Integrated in v2.34. Base is v2.33 through Stage 1666
plus the 1667--1738 closure/scope drafts (not imported). This file
composes named published base theorems in-proof; it redefines no
base object and imports no neighbouring stage.

**Headline.** Shocks are general in the base in the history sense:
for an arbitrary finite state space and arbitrary history
`h : ℕ → S`, factor payments exhaust output at every history and
date (`general_shocks_clearing_PARTIAL`, base
`clearing_every_history` exhaustion leg), and the saving share is
state-contingent with the dated formula
`αβ - (1-β)(1-δ) K / Y` at the realised state, regressing to the
constant `αβ` at full depreciation (`general_shocks_share_PARTIAL`,
base `saving_share_state_contingent`). No Markov, i.i.d. or
log-utility restriction is used in either leg; those are the
Stage 1118 special case, not the general claim.

**Kill criterion applied.** The shock process itself -- the
transition law, its stationary distribution, and the identification
of this stochastic tuple with the deterministic/1656 tuple -- is
supplied structure (`StochGE` fields), not derived. Deriving the law
from primitives or identifying tuples would need new supplied
fields; per the kill criterion this stage stops at PARTIAL and does
not conjoin the stochastic legs with the deterministic capstone.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| `StochGE` economy: technology `A s`, paths `K L C`, parameters, shock law fields | Supplied |
| Exhaustion at every history/date; state-contingent saving-share formula; `δ = 1` regression | Derived (base legs composed) |
| Shock law derived; ergodicity; stochastic = deterministic tuple identification | Not claimed; PARTIAL residual |

**NEGATIVE.** `ownership_does_not_insure_NEGATIVE` (base
`ownership_does_not_insure_wage_risk`, transported): an assetless
worker's consumption still moves with the realised shock --
general shocks are not insured away by the ownership structure.

**Non-vacuity.** `witness_concrete`: the state-contingent share
formula at `α = β = δ = 1 / 2`, `K / Y = 1 / 3` is `1 / 6`, and at
`δ = 1` it is the constant `αβ = 1 / 4`, by computation.

**Strict witness/NEGATIVE (fix pass).** `headline_witness` applies both headline legs at the concrete `Fin 1` economy `headlineWitnessEconomy` defined in this file. Strict NEGATIVE is OPEN: dropping the positivity hypotheses does not falsify the clearing identity at the concrete zero-stock variant, where both sides are `0`, and the share leg failure at zero capital rests on division by zero, which does not count. No hollow leg identified in the headline conclusions; the paths and shock objects remain supplied fields of the economy.

**Status: PARTIAL (BRIDGE). History-general clearing/share at
supplied shock structure; law derivation and tuple identification
remain open.**
