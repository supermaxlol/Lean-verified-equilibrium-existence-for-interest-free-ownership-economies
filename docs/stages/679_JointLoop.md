# Stage 679: production, financing, protection and governance jointly determine the next state

Status: PARTIAL

File: [`formal/JointLoop.lean`](../../formal/JointLoop.lean). Axiom audits: 4 qualified `#print axioms` (`JointLoop.jpath_exists_unique`, `JointLoop.jcapacity_law`, `JointLoop.jpath_exists_unique_witness`, `JointLoop.jpath_exists_unique_hd1_drop_NEGATIVE`); `evidence/axioms/JointLoop.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 2, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

Joins 507's full period to 678's installed capital.

**Setting.**
- State: savings and installed holdings.
- The whole setup of the date (technology, effort contract, claims and adjudication rules, alternative designs, patience) is any function of installed capacity.
- The period runs as in 507: effort, financing at the 490 equilibrium, control votes, claims pool, voted income pool.
- Installed units pay their owners under the voted design, so governance governs installed capacity too.
- Next savings come from resources after both pools plus installed output.
- Next holdings are depreciated old units plus new units.

**Results.**
- **(i) `jstep_exists`, `jstep_pos`.** A next state exists, with positive savings and nonnegative holdings.
- **(ii) `jstep_unique`.** The next state is unique, under 507's `hinj` for each setup.
- **(iii) `jpath_exists_unique`.** Exactly one path for every shock sequence.
- **(iv) `jcapacity_law`.** X' = (1−d)(X + new capacity), with new capacity being the equilibrium supply.

After the initial state, nothing in the state is supplied from outside. Only the primitives are given: the setup family indexed by capital, depreciation, and the shock sequence.

**Not claimed:**
- Installed output passing through the pools; it is paid after them.
- The contract value m responding to prices within the period.
- Resale of installed units.
- Forward-looking saving.
- Failure and wind-down of installed capacity.
- Uniqueness without `hinj`.

Limits (actual): `jpath_exists_unique` assumes depreciation `hd1 : ∀ j, d j ≤ 1` and an admissible initial state `hp0` (savings positive, holdings nonnegative); the setup family `P` indexed by installed capacity is supplied, including each setup's `hinj` (holdings recoverable from net wealth), contract value, claims/adjudication rules and alternative designs, and the shock sequence is supplied. Installed output is paid after both pools, there is no resale market and no forward-looking saving. The file header label is PARTIAL; this note previously said PROVED and is aligned to the header.

## Witness and NEGATIVE

`jpath_exists_unique_witness`: one state/project/household, constant family `fun _ => unitSetup` (678's `unitEconomy`, `κ = 1`, contract value `8`, `B = 2`, `γ = 1`, claims as in `setup_exists`), initial savings and holdings `1`, shocks `fun _ => 0`, depreciation `1 / 2`; `jpath_exists_unique` applied by name. `jpath_exists_unique_hd1_drop_NEGATIVE`: same family, initial state and shocks with depreciation `d = fun _ => 2`; `hp0` retained, `hd1` dropped, and any first step forces next holdings `(1 - 2) * (1 + u 0 0) ≤ -1`, contradicting admissibility.
