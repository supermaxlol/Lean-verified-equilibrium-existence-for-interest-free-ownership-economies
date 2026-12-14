# Stage 679: production, financing, protection and governance jointly determine the next state

Status: PROVED

File: [`formal/JointLoop.lean`](../../formal/JointLoop.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 2 clean audits, no sorryAx).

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
