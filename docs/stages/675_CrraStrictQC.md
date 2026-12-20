# Stage 675: CRRA certainty equivalents are strictly quasi-concave (removes 674's on-paper step)

Status: PARTIAL

File: [`formal/CrraStrictQC.lean`](../../formal/CrraStrictQC.lean). Axiom audits: 5 qualified `#print axioms` (`CrraStrictQC.strictQC_of_ce`, `CrraStrictQC.crra_strictQC`, `CrraStrictQC.crra_prices_unique`, `CrraStrictQC.crra_prices_unique_witness`, `CrraStrictQC.crra_prices_unique_hinj_drop_NEGATIVE`); `evidence/axioms/CrraStrictQC.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first three, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

- **(i) `strictQC_of_ce` (general).** Suppose:
  - payoffs `pay R z` are injective (independent columns);
  - the value is a certainty equivalent, φ_k(M_k z) = U_k(pay R z), with φ_k monotone;
  - U_k is strictly midpoint-concave on a midpoint-closed set of payoff vectors that contains pay R z whenever M_k z > 0.

  Then `StrictQC` (674) holds.
- **(ii) `EU_mid`.** Expected CRRA utility Σ_s π_s ut_δ(a_s), with all π_s > 0 and curvature δ > −1 (relative risk aversion 1 + δ, log at δ = 0), is strictly midpoint-concave on strictly positive payoffs. This follows from 585 `ut_strict`, state by state.
- **(iii) `crra_strictQC`.** CRRA certainty equivalents satisfy `StrictQC`, given positive payoffs in every state wherever the value is positive. That condition is automatic for relative risk aversion ≥ 1.
- **(iv) `crra_prices_unique`.** With 674: CRRA Fisher markets with independent payoffs have unique equilibrium holdings and unique prices.

**Not claimed:**
- Holdings with a zero-payoff state when relative risk aversion is below 1.
- Concavity, homogeneity and differentiability of the CRRA certainty equivalent; these are hypotheses, as in 662/674.


Limits (actual): `crra_strictQC` assumes payoff injectivity (`hinj`), `δ k > -1`, `π k s > 0`, strictly positive payoffs wherever the value is positive (`hpos`), and the certainty-equivalent equation (`hce`); `crra_prices_unique` additionally assumes homogeneity, concavity, positive budgets and coordinate differentiability, for two equilibria. Holdings with a zero-payoff state at relative risk aversion below one are excluded by `hpos`, and concavity/homogeneity/differentiability of the CRRA certainty equivalent are hypotheses here, not proved.

## Witness and NEGATIVE

Added in this round (none was present), for the headline `crra_prices_unique`. `crra_prices_unique_witness`: one household, issue and state (`Fin 1`), `B = R = π = 1`, `δ = 0`, `M k z = z 0`, `Dv = 1`, equilibrium `x = q = 1` checked in the proof; headline applied by name to any two equilibria. `crra_prices_unique_hinj_drop_NEGATIVE`: `B = 1`, `δ = 0` and the certainty-equivalent form kept, expanded to two households, issues and states (`Fin 2`) with `R = 1` in every state, `π = 1 / 2`, `M k z = z 0 + z 1`, `Dv = 1`, because in `Fin 1` clearing and the budget already pin holdings and prices so dropping `hinj` cannot falsify uniqueness there; `hδ`, `hπ`, `hpos`, `hce`, `hhom`, `hconc`, `hB`, `hD`, `he` and `he'` retained, named hypothesis `hinj` dropped (`pay R z` depends only on `z 0 + z 1`), and identity versus swapped holdings are both equilibria at `q = q' = 1` with `x ≠ x'`. The witness is a singleton market: it checks non-vacuity, not competition or a genuinely multi-state CRRA certainty equivalent.
