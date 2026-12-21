# Stage 1170: ComputeFactorSubstitution

**Label: PARTIAL** (Cobb–Douglas + Leontief bounds; CES not claimed).
11 audited declarations, `#print axioms` each, no sorry/admit.

Stages 1167–1169 fix Cobb–Douglas shares. This stage makes substitution
explicit in two regimes, not conflated: Cobb–Douglas (shares constant,
wage level rising as compute gets cheap — complements in levels despite
unit elasticity) and the Leontief bound from Stage 1136 feasibility
(substitution stops at the bottleneck input).

Results: `shares_constant_cd` (payments are exponent shares at the
Stage 1169 optimum, every price), `wageC_strictMonoOn_C`,
`wage_level_rises_cheap_compute`, `shares_not_policy` (NEGATIVE: no
compute-price policy changes factor shares under Cobb–Douglas),
`leontief_bound`, `output_mono_C`, `leontief_bound_binds` (output capped
at bottleneck quantity), `substitution_range` (served compute between
derived demand and cap, as bounds not a CES theorem),
`no_substitution_past_bottleneck` (NEGATIVE: missing complementary
input forces feasible compute and output to zero however cheap compute
is).

Backfill: `shares_constant_cd_witness` applies `shares_constant_cd` by name
at `A = K = L = p = 1`, `α = 1 / 4`, `γ = 1 / 2`;
`shares_constant_cd_NEGATIVE_dropping_hp` (NEGATIVE) is the same model with
`p = -1`, dropping only `hp : 0 < p`: derived demand is `1 / 4`, output is
positive, so `p * Cstar < 0 < γ * Y` and the share identities fail.

Supplied: shares, productivity, fixed factors, price, input
requirements/stocks. Derived: share invariance, wage-level response,
bottleneck cap. Built on Stages 1167, 1169, 1136. Not claimed: CES,
joint factor choice, price clearing, equilibrium.

The witness/NEGATIVE backfill above is not compiled in this round and has
no CI verdict in evidence.
