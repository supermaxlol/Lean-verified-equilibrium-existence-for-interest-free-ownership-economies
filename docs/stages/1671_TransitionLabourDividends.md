# Stage 1671 -- TransitionLabourDividends

# Transition labour and dividends (Stage 1671)

Roadmap Closure 1667--1716, Milestone 46, Stage 1671:
`TransitionLabourDividends`. Integrated in v2.34. Classified COMPOSE by the overlap audit.

Stages 1628/1641/1650 read dated labour at one date or tuple.
This stage states the transition reading quantified over every
date, with non-labour income derived as in Stage 1669 (dated
dividend on ownership shares plus named transfers, defined here
as `derivedM` in the same form so this file stands alone):
at every date, hours are the Stage 1003 optimum at derived
income, lie in `[0, 1)`, aggregate to mass-weighted labour
between zero and total mass (Stage 1179 `hours_path`), and
aggregate derived income equals the net return on the dated
stock plus aggregate transfers (in-file identity). Labour supply
along the whole transition is therefore a function of derived
dividends, ownership and wages -- no supplied `m_i` path enters.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Masses `μ`, tastes `φ`, wage/return/capital paths, shares path, transfers | Supplied (transfers named) |
| Shares sum to one at every date | Supplied hypothesis |
| Derived income path; hours optimal at it at every date, in `[0,1)` | Derived (Stage 1179) |
| Aggregate labour definition and bounds at every date | Derived (Stage 1179) |
| Aggregate derived income `= ρ t * Kpath t + ∑ μ_i tr t i` at every date | Derived (in-file) |
| Wage/return paths generated; ownership law for shares path | Not here; Stages 1672/1674 |
| Positive hours for every type at every date | Not derived; NEGATIVE below |

**NEGATIVE.** `idle_corner_on_transition_NEGATIVE`: at any date, a
type at or beyond the idle corner on derived income works zero
hours while aggregate labour stays positive when some type is
interior (Stage 1179 `idle_corner_path`). The transition labour
path is not interior type by type.

**Non-vacuity.** `witness_concrete`: unit data, wage `2`, zero
transfers -- derived income `1` at date `0`, hours in `[0, 1)`,
aggregate labour at most total mass.

**Status: PARTIAL (COMPOSE).** Transition labour is derived from
dividends and ownership at every date, modulo named transfers and
supplied wage/return/share paths, whose generation is Stages
1672/1674.

Strict witness: `headline_witness` applies the headline at concrete one-type data. Strict NEGATIVE: `share_sum_drop_NEGATIVE` drops the share-sum hypothesis and falsifies the aggregate income leg.
