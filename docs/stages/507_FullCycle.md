# Stage 507: FullCycle

Status: PROVED

File: [`formal/FullCycle.lean`](../../formal/FullCycle.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 15 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

One recurring period with all the events of stages 490–502.

Order of events: managers choose effort under the contract owners prefer (495, 499); investors know
the adjudicated claims on each project and buy units at equilibrium prices, with start-up costs,
capacity, overlapping payoffs and different beliefs (490); unit holders vote on control, project by
project (501); the state is drawn; households bear private losses; claimants are paid by projects up to
the whole payoff and no more; a claims pool pays allowed losses, pro rata when it is insolvent (502);
households vote on an income pool (494); they consume and save (493).

(i) `votes_undefeated`: every control vote and the pool vote end at undefeated choices.
(ii) `fstep_exists`, `fstep_pos`, `fstep_unique`, `fpath_exists_unique`: one period and exactly one path.
(iii) `full_accounts`: consumption, next savings, private losses, managers' pay and real costs exhaust
      output under chosen effort and control plus the savings spent, in every state.
(iv) `ftotal_step`: total savings stay bounded.
(v) `fsaving_optimal`: the saving and portfolio chosen are jointly optimal at next period's prices, for
    a household that counts on its payoff alone.

Non-vacuity: `setup_exists`, every economy with independent payoffs supports a setup with positive
claims, losses, a claims pool and an alternative design.

Limits: a project under a partial tilt is treated as two divisions with separate liability, each owing
the claims of its own design up to its own payoff; effort does not change with the design; each
control vote takes the other projects at their issued designs. Households, when they buy and save, foresee the claims on projects but not the control votes,
private losses, founders' surplus, receipts as claimants or either pool (stage 503 treats a foreseen
pool separately); log utility; `m`, claims, adjudication, the claims-pool rate and the alternative
designs are given; managers' effort takes `m` as fixed and managers consume outside the household
sector. Uniqueness is given the rules selecting among undefeated choices and needs holdings to be
recoverable from wealth (`hinj`).

## Witness/NEGATIVE backfill
- `fstep_exists_witness`: concrete `fullWitnessEconomy` (one state/project/household, `θ = K = ![1]`, `c = ![0]`, payoff `![![2]]`, beliefs `![1]`, saving rate `1/2`, pooling `0`); `setup_exists` gives a setup (holdings recovered since state wealth is twice the single holding), savings `![4]`, and `fstep_exists` gives a full-cycle step in state `0`.
- `fstep_exists_NEGATIVE`: same setup, named hypothesis `hS` (positive savings) dropped at `![-4]`; no step exists, since its equilibrium budget would spend `-4` at positive prices on nonnegative holdings.
- Composition: `fstep_exists` composes the stage-490 equilibrium existence (`sel_exists`) on the setup economy `eco P` with the saving rule. Limits above (foresight, given `m`/claims/rates, `hinj` for uniqueness) unchanged.
