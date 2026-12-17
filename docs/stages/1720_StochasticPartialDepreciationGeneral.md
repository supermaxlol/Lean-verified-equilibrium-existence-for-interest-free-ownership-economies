# Stage 1720 -- StochasticPartialDepreciationGeneral

# Stochastic partial depreciation, general (Stage 1720)

Integrated in v2.34. Base is v2.33 through Stage 1666:
Stage 1118 is Markov/full-depreciation, Stage 1193 is stochastic
partial depreciation. This file composes named published base
theorems in-proof; it redefines no equilibrium predicate and
imports no neighbouring stage.

**Kill criterion applied.** A general stochastic joint fixed point
with `σ ≠ 1`, heterogeneous patience and history-dependent
saving/ownership successors, identified with the deterministic /
Stage 1656 tuple, would require new supplied fields the base does
not carry (the `StochGE` paths, shocks and household population are
already supplied fields). Per the kill criterion those fields are
not introduced and no unidentified tuples are conjoined: every
headline leg lives on the one supplied `StochGE` economy `E` at
general `0 < δ < 1`, and the label is PARTIAL.

**Headline.** `stochastic_partial_depreciation_general_PARTIAL`:
factor payments exhaust output at every history/date, and at the
given history/date the state-contingent saving share equals
`α * β - (1 - β) * (1 - δ) * K / output`, strictly below the
full-depreciation constant `α * β` when `β < 1`. Composes Stage
1193 `clearing_every_history` and `saving_share_state_contingent`
at general `δ`, not only the `δ = 1` regression of Stage 1699.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| `StochGE` economy `E` (shocks, parameters incl. `δ`, household population, `K/Kc/L/C` paths), `θ, p`, positivity hypotheses, history `h`, date `t` | Supplied (base structure fields / hypotheses) |
| Factor exhaustion every history/date; general-`δ` share formula and its strict deviation below `α * β` | Derived in-proof from the named Stage 1193 theorems |
| Identification with the deterministic / Stage 1656 tuple; `σ ≠ 1` or heterogeneous-patience stochastic joint fixed point; derivation of the supplied paths | Not claimed; PARTIAL residual (kill criterion) |

**NEGATIVE.** The constant share `α * β` is false at general
partial depreciation: the share is strictly below it whenever
`β < 1` and `δ < 1`.

**Non-vacuity.** Concrete `α = β = δ = 1 / 2` gives deviation
factor `(1 - β) * (1 - δ) = 1 / 4 > 0`.

**Strict witness/NEGATIVE.** `headline_witness` applies the headline at concrete `witnessStochGE`, history `fun _ => 0`, date `0`. `full_depreciation_drop_NEGATIVE` sets `δ = 1`, dropping `δ < 1`; the strict-below-`αβ` leg fails with equality instead. No hollow leg; `θ`, `p` occur only in hypotheses.

**Status: PARTIAL (COMPOSE). General-`δ` stochastic legs at one
supplied economy proved; joint fixed point and tuple identification
not claimed.**
