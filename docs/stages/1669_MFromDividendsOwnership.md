# Stage 1669 -- MFromDividendsOwnership

# M from dividends and ownership (Stage 1669)

Roadmap Closure 1667--1716, Milestone 46, Stage 1669:
`MFromDividendsOwnership`. Integrated in v2.34. Classified COMPOSE by the overlap audit.

Stage 1656 left `par.m` a supplied field. Stage 1628 bridged three
readings of non-labour income. This stage defines the derived
object once, `derivedM ρ x Kpath μ tr t i` = dated dividend income
`ρ t * (x t i * Kpath t) / μ i` (Stage 1179
`TransitionDividendLabour.dividend`) plus named transfers, and
proves its characterisation: chosen hours are optimal at the
derived income and lie in `[0, 1)`, aggregate labour is bounded by
total mass (Stage 1179 `hours_path`), the aggregate derived income
is exactly the net return on the stock plus aggregate transfers
(proved in-file from the dividend definition), Stage 1248 dividend
income aggregates to the rent bill
(`EndogenousLabourAndHours.dividendIncome_aggregate`), and a
stationary tuple exists at which non-labour income is stationary
dividend income with hours optimal at it (Stage 1107
`DividendHours.dividend_equilibrium`).

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Masses `μ`, tastes `φ`, fractions `κ`, wage/return/capital paths, shares path, transfers `tr` | Supplied (transfers named, not derived) |
| Technology `A, α, δ, lam, β`; parameters `par`, state `s`, `L, C` | Supplied |
| `derivedM` at each date/type; hours optimal at it, in `[0,1)`; aggregate labour bounds | Derived (Stage 1179 in the proof) |
| Aggregate identity `∑ μ_i derivedM = ρK + ∑ μ_i tr_i` | Derived (in-file) |
| Stage 1248 aggregate dividend = rent bill | Derived (Stage 1248) |
| Stationary `ms i = (rs - δ) * (xs i * Ks) / μ i`, hours optimal, Euler | Derived (Stage 1107) |
| Transfers derived from institutions; coincidence of dated/stationary/compute readings at one tuple | Not claimed; M49 |
| Return path `ρ` itself generated | Not here; Stage 1672 |

**NEGATIVE.** `high_dividend_type_not_positive_hours_NEGATIVE`: a
type at or beyond the idle corner on its derived income works zero
hours, not positive hours, while aggregate labour stays positive
(Stage 1179 `idle_corner_path`). Derived `m` does not imply
positive labour supply type by type.

**Non-vacuity.** `witness_concrete`: unit mass/taste/return/share/
capital, wage `2`, zero transfers -- derived income is `1`, hours
in `[0, 1)`, aggregate labour at most total mass.

**Status: PARTIAL (COMPOSE).** `m` is derived from dividends and
ownership plus named transfers; transfers and the return path
remain supplied here, and the three readings are not identified at
one tuple. Quoting derived `m` without the transfer term
overclaims by exactly that term.

Strict witness: `headline_witness` applies the headline at concrete one-type data, parameters and state. Strict NEGATIVE: `share_sum_drop_NEGATIVE` drops the share-sum hypothesis and falsifies the aggregate income leg.
