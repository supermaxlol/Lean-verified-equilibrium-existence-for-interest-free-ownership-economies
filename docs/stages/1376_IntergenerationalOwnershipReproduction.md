# Stage 1376: Intergenerational ownership reproduction

**Status: PARTIAL.** Roadmap 1367–1416, Milestone 12:
inheritance, transfers, intergenerational capital
accumulation, wealth distribution. Landed base has pieces in
isolation — `Inheritance.division_vanishes`,
`Inheritance.levy_converges`/`levy_total`/`no_levy_persists`,
`ControlInheritance.estate_split`/`dynasty_converges`/
`majority_dissolves` (all grep-verified in `formal/`, cited
whole with named arguments in `cited_inheritance_legs_beside_headline`).
This stage joins them to the wealth reproduction map itself.
stage integrated in v2.32 only; integrated in v2.32. Neighbouring Milestone
12 stages prose-cited only, not imported.

## Model

`DynastyEconomy`: `grossReturn` R, `savingRate` σ,
`estateTax` τ, `heirCount` k, `wageIncome` y, per-heir
`transfer` T, `entrantDilution` δ, `householdCount` N.
Heir's starting wealth
`nextWealth W = (1−δ)·((1−τ)·σ·(R·W+y)/k) + T = a·W + b`
with persistence `a = (1−δ)(1−τ)σR/k` and intercept
`b = (1−δ)(1−τ)σy/k + T`. Returns/saving raise a; tax,
division, dilution lower it. a vs 1 decides whether
inherited advantage dies, persists or compounds.

## Results

- `affine_reproduction`: affine form; a ≥ 0 under natural
  ranges; monotonicity in inherited wealth (strict if
  a > 0); aggregate heir pool
  `k·nextWealth W = (1−δ)(1−τ)σ(RW+y) + kT` — division
  redistributes the pool, does not shrink it.
- `persistence_threshold`: a < 1 ⟺ (1−δ)(1−τ)σR < k;
  a falls with τ, δ, k and rises with R.
- `accumulation_steady_state`: unique steady wealth
  W* = b/(1−a) for a < 1; deviation contracts by exactly a;
  below W* accumulate, above decumulate; W* > 0 if b > 0.
- `path_closed_form`: Wₙ = W* + aⁿ(W₀−W*); gap = aⁿ ×
  initial gap; convergence to common W* for 0 ≤ a < 1.
- `two_dynasty_distribution`: mean follows same affine map;
  absolute gap ×a exactly; with b > 0 ratio and top share
  strictly compress. Absolute vs relative inequality move
  by different mechanisms.
- `concentration_dynamics`: HerfindahlTwo − 1/2 =
  (W−V)²/(2(W+V)²); index in [1/2, 1]; strictly falls in
  one generation when a > 0, b > 0, W ≠ V.
- `transfer_and_wage_incidence`: ΔT raises next wealth by
  ΔT, steady wealth by ΔT/(1−a); Δy raises steady wealth by
  (1−δ)(1−τ)σΔy/(k(1−a)). Entry point decides survival into
  long-run wealth; same multiplier.
- `estate_tax_with_rebate`: unrebated tax lowers next
  wealth by exactly the rebated-transfer amount; revenue at
  mean wealth rebated equally ⇒ mean next wealth = no-tax
  mean, persistence and absolute gap strictly smaller.
  Pure compression device in this map.
- `ownership_share_reproduction`: share map
  x′ = (1−τ−δ)x + (τ+δ)/N; deviation from 1/N ×(1−τ−δ);
  shares sum to one; closed form geometric; convergence to
  equality for 0 < τ+δ ≤ 1. Levy and dilution perfect
  substitutes in share map.
- `cited_inheritance_legs_beside_headline`: landed division/levy/control
  legs cited whole.

## NEGATIVE

- `division_alone_NEGATIVE`: equal division alone does not
  equalise — with y = T = 0 intercept is zero, all dynasties
  scale by same a, ratio and top share exactly preserved
  however many heirs. Needs common additive term, not common
  divisor.
- `equal_transfers_NEGATIVE`: equal lump-sum transfers do
  not close the absolute gap — next gap = a × current gap at
  any transfer level, while steady wealth strictly rises.
  Levels/ratios move; absolute gap answers only to
  persistence or targeted transfers.
- `persistence_NEGATIVE`: at a ≥ 1 inherited advantage never
  dies — gap after n generations ≥ initial gap, wealth
  nondecreasing when b ≥ 0, and for a > 1, b > 0 the only
  fixed point is negative wealth. Parameters must move.

## Witness (concrete)

R=2, σ=5/6, τ=1/4, k=2, y=4, T=1, δ=1/5, N=4:
a=1/2, b=2, W*=4 (fixed point), 10→7, 2→3, gap 8→4,
ratio 5→7/3, top share 5/6→7/10, Herfindahl 13/18→29/50,
two generations from 12 reach 6, share 1/2→31/80 toward
1/4, rebated transfer at mean 6 is 4/3, transfer 3 gives
steady wealth 8, and with y=T=0 ratio 5 exactly preserved.
`witness_concrete` exhibits all, hypotheses discharged in
the statement.

## Supplied vs derived

| Supplied | Derived |
| --- | --- |
| R, σ, τ, k, y, T, δ, N | Persistence a, threshold, comparative statics |
| Affine map: equal division, lump-sum T, proportional τ, δ | Steady W*, multiplier 1/(1−a), closed-form path |
| Two dynasties for distribution | Gap/ratio/top-share/Herfindahl dynamics |
| Landed division/levy/control legs | Transfer/wage incidence; revenue-neutral tax |
|  | Share map + convergence; three NEGATIVEs |

## Built on / not claimed / honest gaps

Built on `Inheritance`, `ControlInheritance` (landed,
grep-verified), cited as proved there. Not claimed / gaps:
heterogeneous returns/saving across dynasties; stochastic
returns and stationary distribution; endogenous
saving/bequest response to tax; assortative mating;
population growth with changing N; GE feedback from
aggregate capital to R and y; join to landed GE; optimal
tax/transfer/dilution; empirical calibration. Behavioural
responses absent by construction — rebate result and
NEGATIVEs are identities/signs inside the map, not policy
rankings.

CI risk: stage integrated, integrated in v2.32. A local compile
was attempted (Lean 4.35.0, Mathlib oleans present;
`ControlInheritance` built, `Inheritance` still building
under heavy parallel CPU sharing when this note was
finalised) — no compile verdict claimed; integration build
+ axiom harvest are the first full check. Main risks:
`div_le_div_of_nonneg_left`/`div_lt_div_right` argument
order; structure-update projections reducing by `rfl`
(persistence under transfer/wage updates); `field_simp`+
`ring` on affine/share identities; `nlinarith` hints in
persistence comparative statics and Herfindahl fall;
cited-bundle restatements matching sources exactly
(implicit `k`/`τ`/`x` named arguments, `∀ᶠ` majority
statement); witness `norm_num` over structure updates.

Fix note. New `dynasty_headline` joins affine, persistence, steady wealth and share legs. `headline_witness` applies it. `headline_NEGATIVE` drops positive heir count. Status stays PARTIAL. OPEN: dynastic saving choice.
Composition OPEN: `cited_inheritance_legs_beside_headline` states imported legs beside the headline. They are not used in the headline proof. Joining them at shared objects is OPEN. Status remains PARTIAL. Count check (this backfill round, not compiled locally): 31 declarations, 31 qualified `#print axioms`, count-matched; `headline_witness` applies `dynasty_headline` by name and `headline_NEGATIVE` is the same witness model with `heirCount := -2`, dropping `0 < heirCount`.
