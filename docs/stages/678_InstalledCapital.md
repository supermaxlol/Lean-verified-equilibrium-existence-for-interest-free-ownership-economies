# Stage 678: installed capital carried across periods

Status: PARTIAL

File: [`formal/InstalledCapital.lean`](../../formal/InstalledCapital.lean). Axiom audits: 5 qualified `#print axioms` (`InstalledCapital.lpath_exists_unique`, `InstalledCapital.capacity_law`, `InstalledCapital.installed_output`, `InstalledCapital.lpath_exists_unique_witness`, `InstalledCapital.lpath_exists_unique_hd1_drop_NEGATIVE`); `evidence/axioms/InstalledCapital.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 3, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

**Setting.**
- State: savings S_h > 0 and installed holdings H_hj ≥ 0. Installed capacity is X_j = Σ_h H_hj.
- The date's technology is E(X), any family of 491 economies. Scale, capacity, start-up cost, payoffs and beliefs may all depend on installed capital.
- The 490 equilibrium of E(X) jointly fixes new financing, capacity, prices and ownership.
- Income = 491 income + output of installed units paid to their owners. Pooling and saving work as in 491.
- Depreciation: H' = (1−d)(H + new units).

**Results.**
- **(i) `lstep_exists`, `lstep_pos`:** a next state exists, with savings positive and holdings nonnegative.
- **(ii) `lstep_unique`:** the next state does not depend on which equilibrium is selected (under `hinj`, as in 507).
- **(iii) `lpath_exists_unique`:** exactly one path for every shock sequence.
- **(iv) Accounts:**
  - `capacity_law`: X' = (1−d)(X + new capacity);
  - `new_capacity`: new capacity equals the equilibrium supply;
  - `installed_output`: owners receive exactly the output of installed capacity.

**Not claimed:**
- A resale market for installed units.
- Households foreseeing how capital changes technology (684).
- Effort, control, failure and disputes inside the loop (679–683).
- A lower bound keeping the economy alive (685).

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 691, 700, 701: installed votes; outside claims; resale.
- Nothing in this note stays OPEN.

Limits (actual): `lpath_exists_unique` assumes depreciation `hd1 : ∀ j, d j ≤ 1`, payoffs determining holdings `hinj` for every economy `E X` in the supplied family, and an admissible initial state `hp0` (savings positive, holdings nonnegative); the family `E` indexed by installed capacity and the shock sequence are supplied, uniqueness is only under `hinj`, and there is no resale market, no foresight of how capital changes technology, and no effort/control/failure inside this loop. The file header label is PARTIAL; this note previously said PROVED and is aligned to the header.

## Witness and NEGATIVE

`lpath_exists_unique_witness`: one state/project/household, constant family `fun _ => unitEconomy` (all primitives `1` except `c = 0`, `τ = 0`), initial savings and holdings `1`, shocks `fun _ => 0`, depreciation `1 / 2`; `lpath_exists_unique` applied by name. `lpath_exists_unique_hd1_drop_NEGATIVE`: same family, initial state and shocks with depreciation `d = fun _ => 2`; `hinj` and `hp0` retained, `hd1` dropped, and any first step forces next holdings `(1 - 2) * (1 + u 0 0) ≤ -1`, contradicting admissibility.
