# Stage 1181: Unequal patience, ownership concentration and governance weights

Module: `formal/UnequalPatienceComputeGE.lean`
Namespace: `UnequalPatienceComputeGE`
Status: **PARTIAL**. Unequal patience concentration result and NEGATIVE are preserved. Worker saving binding from Stage 1180 remains OPEN.

Milestone A1 has a single patience `β`; milestone A2 recorded unequal
patience as an exclusion and left it to this stage. Households `i` now
have heterogeneous patience `β i`, each carrying the share `β i` of its
wealth into the next date (Stage 1177's policy with a type-dependent
Euler factor), so the saving weights are the discount factors (Stage
1122 `kappa_pinned`) and shares follow the saving-then-issuance step
`stepK γ lam β`: differential saving first, then issuance at rate `γ`,
the fraction `lam` pro rata and the rest as an equal grant.

**Supplied:** patience distribution `β i`, issuance rule `(γ, lam)`,
initial shares on the simplex. **Derived:** the share path, its
concentration limit, the stationary characterisation, the
share-weighted vote along the path, and the aggregate saving weight.

## Results

- `sharePath`, `aggPatience`, `share_dynamics`: shares stay on the
  simplex, positive shares stay positive, each step is issuance applied
  to differential saving (Stage 909 `pathK_simplex`).
- `patient_concentration` (headline): with every unit sold (`lam = 1`)
  and a uniquely most patient type, its share is monotone and tends to
  one; every less patient type's share tends to zero, its ratio to the
  most patient type's shrinking by `β j / β i < 1` each date.
- `stationary_distribution`: full sale: interior stationary shares
  exactly when patience is equal (Stage 1122
  `interior_stationary_iff`); equal grant (`lam < 1`, `γ > 0`): every
  one-step image, hence every stationary division, holds every type
  above the positive issuance floor
  `(1 - lam) * γ / card I / (1 + γ)` (Stage 882 `equal_part_floor`).
  The stationary distribution is interior because issuance feeds every
  type, not because saving sustains it.
- `vote_weights_follow`: equal patience plus a rule equal to the
  share-weighted vote gives a vote that never moves along the path
  (Stage 1127 `governed_vote_constant` recovered on the share path,
  via `equal_weights_keep` and `step_frozen`).
- `vote_can_flip`: Stage 1127 `saving_flips_vote` restated: unequal
  patience can flip the vote after one date of differential saving.
- `aggregate_saving_heterogeneous`: aggregate saving weight
  `∑ i, β i * x i` is the share-weighted mean of the type policies,
  trapped between the extreme type weights and equal to `β i` at the
  vertex on `i`; with unequal patience it depends on the distribution,
  so the aggregate law is not distribution-free (contrast Stage 1131
  `distribution_free`, log/common-`β` only). Each type obeys Stage
  1177's `euler_partial` with its own factor `β i`.
- `no_interior_stationary_unequal` (NEGATIVE): full sale with any two
  types of unequal patience admits no interior stationary division;
  above-average patience strictly gains share (milestone A2
  `unequal_patience_excluded`).
- `cap_binds_eventually` (governance corollary): full sale: the most
  patient type's share eventually exceeds any cap `κ < 1`, so a vote
  cap (Stage 1145) binds eventually unless issuance offsets
  concentration; equal grant: every type is held above the issuance
  floor at every date after the first and nobody is driven to zero.

- `patient_concentration_witness`: headline applied by name at two
  types, patience `1 / 2` (`true`) and `1 / 4` (`false`), initial
  shares `1 / 2` each, issuance rate `0`.
- `patient_concentration_NEGATIVE_dropping_hmax` (NEGATIVE): patience
  swapped; every other headline hypothesis is retained and only
  `hmax` fails for `true`, whose share tends to zero, not one.

## Corrections to the design

- Design theorem 2 ("monotone and tends to its issuance-floor-adjusted
  limit") is split by regime, because monotonicity of the most patient
  type's share is false under an equal grant: issuance dilutes a large
  holder toward equal shares. Proved instead: monotone convergence to
  one at `lam = 1`, and the floor bound for `lam < 1`. No single
  floor-adjusted limit is claimed.
- Design theorem 3 ("interior stationary shares exist iff issuance
  floor binds all types") is not proved as an existence statement:
  existence under the grant would need a fixed-point argument. Proved
  instead: the `lam = 1` iff (equal patience) and the floor bound on
  any stationary division under the grant.
- Design theorem 4 ("constancy recovered iff all `β i` equal") is
  weakened to what is true: equal patience (with the rule equal to the
  vote) gives constancy, and unequal patience can flip the vote. It is
  not claimed that unequal patience must move the vote.
- Stage 1180 (worker saving) has integrated but not imported here; binding is OPEN, so its policy is not
  imported; the share step here is the owner dynamics of Stages
  1122/1127 with Stage 1177's type policy. Binding worker saving into
  the same step is left to Stage 1184 integration.

## Not claimed

The issuance rule `(γ, lam)` is supplied, not retaken by vote each date
under unequal patience (open since Stage 1127). Existence of a
stationary division under an equal grant is characterised, not proved.
Prices, labour and the compute stock do not feed back into the share
step here; joint clearing is Stage 1184. Concentration is described,
not endorsed.

## Verification

Integrated in v2.31, compiled in the library: no oleans for the import chain
(`OwnerWeights`, `GovernedEconomy`, `StationaryDividendBoundaries`,
`PartialDepreciationHouseholdSaving`) in the local build tree, so CI is
the integrated library build. Citations were verified by reading the source
files; named arguments are supplied explicitly where parameters are
section-implicit (`interior_stationary_iff`, `unequal_patience_excluded`,
`equal_weights_keep`, `saving_flips_vote`, `share_dynamics`,
`patient_concentration`). Manifest, lakefile and axiom-log entries
follow CI confirmation.

Backfill witness/NEGATIVE added in this pass, not compiled locally; CI is the verdict. Audited `#print axioms` count for this module: 10 → 12. Status remains PARTIAL.
