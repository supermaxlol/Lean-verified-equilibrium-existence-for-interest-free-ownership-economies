# Stage 1122: OwnerWeights (owners' choice pins the saving weights)

File: [`formal/OwnerWeights.lean`](../../formal/OwnerWeights.lean) (8 audited declarations; imports `IssuanceSettlement`, `OwnerTransition`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Status: **PARTIAL**. Owners living on returns only. Kappa level is scale free only and is not pinned.

**Results.**

* `owner_carry`: under Stage 1116's optimal rule an owner who starts with wealth `W0` carries `β W0` into the next date, and next-date wealth is the gross return times that.
* `owner_saving_shares`: owners holding shares `x` of wealth `W` carry amounts whose shares are `saveStep β x`.
* `saveStep_smul`: scaling every weight by `c ≠ 0` leaves the saving shares unchanged.
* `kappa_pinned`: if weights `κ > 0` give the owners' saving shares at one point where every owner holds something, then `κ = c β` with `c > 0`. The Stage 1024 weights are the owners' discount factors, up to a scale that does not matter.
* `owner_economy`: in an equilibrium of a Stage 1024 economy with `κ = β`, next period's shares are issuance applied to the owners' chosen saving shares.
* `issue_one`, `interior_stationary_iff`: with every unit sold (`λ = 1`), shares where every owner holds something are stationary exactly when all owners are equally patient.
* `patient_grows` (NEGATIVE for an interior rest point): with `λ = 1`, an owner more patient than the share-weighted average gains share at the next date.

**Built on.** Stage 1116 (`polW`, `polC`, `D`), Stage 909 (`saveStep`, `stepK`), Stage 882 (`issue`), Stage 1024 (`Equilibrium`), Stage 1121 (import chain), Stage 908 (who holds capital at a stationary point).


## Not claimed

Saving out of wages. Saving when grants are income: Stage 885 shows the no-debt limit then binds, so the owners' rule does not apply to households who expect grants. Weights that change over time.
