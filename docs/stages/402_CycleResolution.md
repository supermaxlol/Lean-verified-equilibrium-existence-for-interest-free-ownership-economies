# Stage 402: resolution and two liability rules

Status: PROVED

Lean 4.35 + Mathlib. Status: **proved** (full compile: 0 errors, 0 warnings, 9 declarations with qualified `#print axioms` lines (7 previously audited, all `[propext, Classical.choice, Quot.sound]`; the 2 witness/NEGATIVE declarations below are single-file checked locally, pending CI)). Source: [`formal/CycleResolution.lean`](../../formal/CycleResolution.lean).

## What is proved
Under limited liability, owners bear at most gross output and the rest is written off. `full_accounting`: reserve + pool + owners + write-off = loss. `writeOff_eq_zero_iff`: there is no write-off exactly when stage 401's coverage condition holds. `limited_liability_cycle`: the cycle runs for every loss sequence. `unlimited_liability_can_stop`: a counterexample in which full owner liability makes next-date resources non-positive.
## Limits
The write-off is a real cost to the enterprise's unpaid counterparties. Who bears it is stated, not derived. Restructuring and legal enforceability are not modelled.

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `witness_limited_liability_cycle` applies `limited_liability_cycle` to the same model with loss `100` at every date — past the stage-401 coverage boundary — reserve `1`, output `2`, pool `1`, income `1`.
* NEGATIVE: `limited_liability_cycle_NEGATIVE` drops `hinc : ∀ t i, 0 < inc t i` in the same model with loss `3` (net distribution `3/2`) and income `-100`: date-1 resources sum to `-197`, so the conclusion fails for any data. Limited liability caps loss; it does not replace income.
* Composition: The headline composes the stage-400 cycle with the limited-liability waterfall of stages 401–402; the witness instantiates it past the coverage boundary.
* Hollow test: The cycle path is derived; the write-off bearer remains stated, not modelled, as above. Label unchanged: PROVED.
