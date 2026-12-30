# Positive curvature across log with non-working owners, finite and infinite horizon

Module: `formal/CoreBelowLogAble.lean`. Label: **PROVED**. Author: Shehzad Ahmed.

`CoreBelowLog` and `CoreBelowLogForever` extended the productive-ownership core to relative risk aversion below one (`0 < σ < 1`) under an all-working hypothesis (`0 < ℓ j`), while leaving non-working owners and mixed curvature profiles across `1` open. This module removes the all-working restriction below log and establishes infinite-horizon stochastic vote equilibria for heterogeneous households mixing `0 < σ_i < 1` and `1 < σ_k`, including pure owners with `ℓ j = 0` (`docs/roadmap/GENERAL_OWNERSHIP_THEORY.md`, Core Closure 1a).

## Main results

- `lowAble_pos`, `mix_floorA`, `held_ableA`, and `bandsA_able_of_voteBaseA`: constructs a uniform positive consumption floor from `VoteBaseA.able` (`0 < ℓ j ∨ 0 < x0 j`) via an `ε`-labour perturbation limit, proving finite-tree vote equilibria and uniform bands below log when pure owners do not work (`witness_yearly_owner_half`), paired with `no_able_no_floor_NEGATIVE`.
- `patient_automatic_below` and `patient_fails_above_NEGATIVE`: proves that `β j * (1 - δ) ^ (1 - σ j) < 1` holds automatically whenever `0 < σ j < 1` and `β j < 1` (whether household `j` works or not), whereas above log `PatientOrWork` remains a sharp requirement (`CompleteLoopPatientOwner`).
- `held_mixed_able`, `bandsM_of_voteBaseA`, and `loop_mixed`: establishes finite and infinite-horizon complete stochastic productive-ownership equilibria (`CompleteA`) when households simultaneously hold curvatures on both sides of log (`0 < σ_i < 1` and `1 < σ_k`) and non-working owners participate (`witness_mixed_owner`).

## Scope boundaries

Households in `loop_mixed` may mix arbitrary `0 < σ_i < 1` and `1 < σ_k` (with `σ ≠ 1`), while `σ = 1` (`log`) with heterogeneous `σ ≥ 1` is covered separately in `CoreAnyCurvature`. Joining `0 < σ_i < 1`, `σ_j = 1`, and `1 < σ_k` in a single three-branch mixed profile is the only remaining parametric curvature subcase; `GeneralOwnershipEconomy` covers arbitrary concave utilities without parametric form.
