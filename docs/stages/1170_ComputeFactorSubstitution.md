# Stage 1170: ComputeFactorSubstitution

**Label: PARTIAL** (Cobb–Douglas + Leontief bounds; CES not claimed).
9 audited declarations, `#print axioms` each, no sorry/admit.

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

Supplied: shares, productivity, fixed factors, price, input
requirements/stocks. Derived: share invariance, wage-level response,
bottleneck cap. Built on Stages 1167, 1169, 1136. Not claimed: CES,
joint factor choice, price clearing, equilibrium.

Integrated in v2.31, compiled in the library; CI compiles the integrated library.
