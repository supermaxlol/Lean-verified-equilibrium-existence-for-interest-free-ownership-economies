# Stage 1809 EulerGovernanceTVC1809

Author: Shehzad Ahmed
Status: PARTIAL. Counts unchanged 0 / 2 / 10, no upgrade.
Integrated on the feature branch; engineering compile does not upgrade the research label.

File: `EulerGovernanceTVC1809.lean`
Imports: `ConstructiveDatedEconomy1803`, `CanonicalBridge1804`.
Stage 1806 is not imported (duplicate primitive types); its
Euler and TVC patterns are reproved in Stage 1803 types.
The Stage 1804 bridge is used only for `ballot = x`.

Compile: `~/workspace/lean-local-check/check.sh
~/workspace/residual-1785/drafts1807/EulerGovernanceTVC1809.lean`
exit 0, 0 warnings, 0 errors. All ten qualified
`#print axioms` lines report only propext, Classical.choice
and Quot.sound. No sorry, no admit, no em dash.

## What is proved

1. Log FOC identity.
   - `consumption_eq`: `consumption = income / (1 + beta)`
     for `beta ≠ -1`.
   - `savingAmount_eq`: `savingAmount = beta * income /
     (1 + beta)` (no hypothesis needed).
   - `saving_eq_beta_mul_consumption`:
     `savingAmount = beta * consumption`.
2. Euler exact condition.
   - `euler_iff_income_growth`: for arbitrary dated states
     `z` at `t`, `z'` at `t + 1`, any gross return `R`,
     `beta ≠ -1`: Euler in consumption iff the same growth
     condition in income. The common factor `1 / (1 + beta)`
     cancels; income growth itself is not derived.
   - `EulerCandidate` (def) and `euler_claimPrice_iff`:
     with `R = 1 / claimPrice`, the candidate at one step is
     exactly the income growth condition
     `income (t+1) = beta * (1 / ph) * income t`.
   - `witnessPath` (def, successor iteration from the 1803
     witness) and `euler_NEGATIVE`: the candidate fails at
     the witness path.
3. Governance.
   - `ballot_weighted_income`: under `∑ x = 1`,
     `∑ i, x i * income i = dividend * ∑ i, x i * x i
     + ∑ i, x i * endowment t i + wage`.
   - `no_dictator_others_share`: cap `x j ≤ 1 - phi`,
     `∑ x = 1`, `0 < phi` give `phi ≤ ∑ j in univ \ {i}, x j`
     and `x i < 1`.
   - `retained_governance`: `dividend + retained = profit`
     and `retained = retainedShare * profit`.
   - `governance_feedback_NEGATIVE`: bridge ballot is
     definitionally `z.x`, and changing `floorRule` changes
     neither successor, income, saving amount, consumption
     nor claim price (all `rfl`).
   - `retained_share_not_ballot_chosen_NEGATIVE`: changing
     only retained share leaves ballot unchanged but changes
     retained earnings when profit is nonzero.
4. TVC under named bounds.
   - `DiscountedShadowTVC` (def, Stage 1803 types):
     `∀ i, Tendsto (fun t => beta i ^ t * ph t / c t i)
     atTop (𝓝 0)` along a dated state sequence.
   - `tvc_of_bounds`: patience in `Ico 0 1`, nonnegative
     aggregate saving and retained earnings, positive
     investment, positive uniform consumption floor `cmin`
     along the sequence. Claim price is then in `[0, 1]`
     (`ph = S / I`, `I = S + R`), the shadow ratio is at
     most `1 / cmin`, and squeeze against
     `beta ^ t * (1 / cmin)` gives TVC.
   - `tvc_beta_one_NEGATIVE`: patience one in the same
     Stage 1803 economy gives discounted term constantly
     `8 / 15` at the constant witness state.
5. Headline and witness.
   - `euler_governance_tvc_PARTIAL`: conjunction of the
     Euler iff, ballot identity, no-dictator bound, retained
     split, floor inertness, and TVC under the named bounds.
   - `headline_witness`: applies the headline itself at two
     equal holders. Its constant TVC sequence is not claimed
     to be a successor path.
   - `witness_values`, `witness_concrete`: concrete numbers
     below.

## Witness numbers (Stage 1803 witness)

`beta = 1 / 2`, output `3`, aggregate saving `3 / 4`,
claim price `1 / 2`, wage `3 / 4`, income `9 / 4`,
consumption `3 / 2`, saving `3 / 4`, so the FOC identity
reads `3 / 4 = (1 / 2) * (3 / 2)`. Ballot weighted income
for the single holder is `9 / 4`. At the successor date
consumption is `15 / 8` while the Euler candidate right
hand side `beta * (1 / ph) * c₀` is `3 / 2`: the candidate
fails, and by the exact iff the income growth condition
fails with it.

## Four tests

1. Witness applying the headline: `headline_witness`
   instantiates every headline hypothesis at two equal
   holders and applies `euler_governance_tvc_PARTIAL`.
   `witness_concrete` and `witness_values` evaluate the
   one-holder successor numbers. The headline states `z`,
   `z'` and `w` as separate named objects, not one successor
   path, so this is non-vacuity, not same-path closure.
2. NEGATIVE dropping one named hypothesis or claim:
   `euler_NEGATIVE` (Euler candidate fails at the witness;
   equivalently income growth fails), `tvc_beta_one_NEGATIVE`
   (dropping patience below one breaks TVC),
   `governance_feedback_NEGATIVE` (ballot and floor have no
   feedback into derived functions).
3. Composition: everything is stated in Stage 1803 types
   and unfolds or composes Stage 1803 definitions
   (`consumption`, `savingAmount`, `income`, `claimPrice`,
   `successor`, witness primitives and state) and the Stage
   1804 `bridgeState` ballot field. Stage 1806 is not
   imported and its duplicate types are not used.
4. Hollow test: the headline conclusions are not supplied
   hypotheses or structure fields. The Euler leg is an iff
   whose right hand side is a named condition on derived
   income, not assumed; the ballot identity is a genuine
   sum manipulation; TVC is proved by squeezing from sign
   and floor bounds, with the ratio bound `1 / cmin`
   derived from `ph ∈ [0, 1]`, not supplied. The retained
   split and ballot identification are definitional and are
   labelled as such; they carry no governance choice claim.

## Open, not claimed

- Derivation of the income growth condition, hence of the
  Euler equation, from primitives or from the saving rule.
  The exact equivalence is proved; the condition itself
  fails at the witness.
- Governance menu choice: ballots selecting retained
  share, floor or policy. In Stage 1803 `retainedShare`
  and `floorRule` are primitive parameters, the ballot is
  the share vector, and neither feeds back. OPEN.
- TVC from primitives alone: without a positive uniform
  consumption floor and the sign bounds, the shadow ratio
  need not be bounded and the squeeze does not apply.
  OPEN.
- Counts stay 0 / 2 / 10. This stage upgrades nothing.

## Deviations from the brief

- `savingAmount_eq` is stated without the `beta ≠ -1`
  hypothesis, since both sides unfold to the same ratio;
  `consumption_eq` and the FOC identity keep it.
- `no_dictator_others_share` and the headline carry an
  explicit `[DecidableEq I]` instance, needed for the
  finset difference `univ \ {i}`.
- `FirmEntryContestability1805` was not imported; nothing
  in this stage needed it.
- The witness Euler failure is stated for `witnessPath`,
  the successor iteration, matching the Stage 1806 pattern
  in Stage 1803 types, with the concrete values proved
  separately in `witness_values`.


Two finish lines: engineering verification is separate from the research target, one minimal heterogeneous productive and compute economy on a single recursively reproducing endogenous path with household and firm optimisation, production, distribution, saving, investment, ownership, prices, clearing, successor, viability and TVC derived. This stage is PARTIAL against that target.
