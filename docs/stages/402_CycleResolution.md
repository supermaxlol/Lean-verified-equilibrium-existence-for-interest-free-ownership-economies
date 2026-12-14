# Stage 402: resolution and two liability rules

Status: PROVED

Lean 4.35 + Mathlib. Status: **proved** (full compile: 0 errors, 0 warnings, 7 clean audits `[propext, Classical.choice, Quot.sound]`). Source: [`formal/CycleResolution.lean`](../../formal/CycleResolution.lean).

## What is proved
Under limited liability, owners bear at most gross output and the rest is written off. `full_accounting`: reserve + pool + owners + write-off = loss. `writeOff_eq_zero_iff`: there is no write-off exactly when stage 401's coverage condition holds. `limited_liability_cycle`: the cycle runs for every loss sequence. `unlimited_liability_can_stop`: a counterexample in which full owner liability makes next-date resources non-positive.
## Limits
The write-off is a real cost to the enterprise's unpaid counterparties. Who bears it is stated, not derived. Restructuring and legal enforceability are not modelled.
