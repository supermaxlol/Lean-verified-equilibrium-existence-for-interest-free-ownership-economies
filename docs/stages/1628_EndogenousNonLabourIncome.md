# Stage 1628 — EndogenousNonLabourIncome

# Endogenous non-labour income (Stage 1628)

Roadmap Joint Endogenous Equilibrium 1617--1666, Milestone 42,
Stage 1628: `EndogenousNonLabourIncome`. stage integrated in v2.33; not
integrated into the formal library and integrated in v2.33. Classified
BRIDGE by the overlap audit: dated dividend income inside the hours
decision already exists (Stage 1179), mass-weighted dividend income
exhausting the rent bill already exists (Stage 1248), and stationary
dividend income inside the hours decision already exists
(Stage 1107). This file redefines no income, hours or dividend
object. It only identifies the non-labour income fed into the dated
hours decision as the Stage 1179 dated dividend plus explicitly
named transfers, and reads that identification alongside the
Stage 1248 rent-bill aggregate and the Stage 1107 stationary form.
Endogenising the paths `ρ`, `x`, `Kpath` themselves at one joint
tuple is Stage 1636; deriving dividends and wages jointly from one
production/ownership state is Stage 1641.

**Results.** `dated_nonlabour_income_is_dividend_plus_transfers`
composes, inside its proof,
`TransitionDividendLabour.hours_path` (Stage 1179, applied at
non-labour income `dividend ρ x Kpath μ i t + tr t i`, with
non-negativity of that income derived from the sign hypotheses on
the dividend primitives and on transfers, not supplied as a free
income path), `EndogenousLabourAndHours.dividendIncome_aggregate`
(Stage 1248) and `DividendHours.dividend_equilibrium`
(Stage 1107). No identification is supplied or claimed between the
dated paths `ρ`, `x`, `Kpath`, the Stage 1248 state `s` and
parameters `par`, and the Stage 1107 stationary tuple: the three
base models share no common state, so the headline is an
identification of what `m_{i,t}` is in each reading, not a proof
that the three readings coincide at one tuple. That coincidence is
exactly the joint fixed point of Stages 1636 and 1647.

**Built on.** Stage 1179 (`TransitionDividendLabour.dividend`,
`hours`, `labourAgg`, `hours_path`, `idle_corner_path`),
Stage 1248 (`EndogenousLabourAndHours.dividendIncome`,
`dividendIncome_aggregate`), Stage 1107
(`DividendHours.dividend_equilibrium`), Stage 1003
(`LabourAllTypes.lopt`, inside the Stage 1179 hours object).

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Masses `μ`, tastes `φ`, saving fractions `κ` | Supplied |
| Wage path `w`, net-return path `ρ`, ownership shares `x`, capital path `Kpath` | Supplied paths; endogenising them at the joint tuple is Stage 1636 |
| Transfers `tr t i` | Supplied and named explicitly, so no non-dividend income re-enters unnamed; their financing is not derived here |
| Stationary parameters `A`, `α`, `δ`, `lam`, `β` | Supplied, in the Stage 1107 ranges |
| Stage 1248 parameters `par`, state `s`, aggregate labour `L`, compute `C`, simplex shares `s.x` | Supplied |
| Dated non-labour income `dividend ρ x Kpath μ i t + tr t i` and its non-negativity | Derived from the dividend primitives and transfers (Stage 1179 dividend definition) |
| Dated chosen hours at that income, in `[0, 1)`, and aggregate labour between zero and total mass | Derived (Stage 1179 `hours_path`) |
| Mass-weighted Stage 1248 dividend income equals the rent bill `rentC … * s.K` | Derived (Stage 1248 `dividendIncome_aggregate`) |
| Stationary tuple with `m i = (r - δ) * (x i * K) / μ i`, hours optimal at that income, `β * (1 - δ + r) = 1` | Derived (Stage 1107 `dividend_equilibrium`) |
| Coincidence of the dated, Stage 1248 and stationary readings at one tuple; transfer financing; derived `κ` | Not claimed; Stages 1630, 1636, 1641, 1647 |

**NEGATIVE.** `high_dividend_type_not_positive_hours_NEGATIVE`: a
type whose dividend-plus-transfer income is high enough that
`w t ≤ φ i * (dividend … i t + tr t i)` works zero hours, by the
Stage 1179 idle-corner characterisation, while aggregate labour
stays strictly positive if some other type is interior. Positive
hours cannot be asserted for every type once non-labour income is
genuinely dividend income; the idle corner is part of the
identification, not an exception to it.

**Non-vacuity.** `witness_concrete` inhabits the dated leg at
concrete values on `Fin 1`: unit mass, taste, net return, share and
capital, wage `2`, zero transfers, so dated dividend income is `1`,
chosen hours lie in `[0, 1)` and aggregate labour is at most total
mass. The Stage 1248 parameters/state and the Stage 1107 parameter
ranges remain supplied data and are not witnessed here.

**Status: PARTIAL (BRIDGE).** The identification of dated
non-labour income as Stage 1179 dividend income plus named
transfers, read with the Stage 1248 aggregate and the Stage 1107
stationary form, is proved as stated from the three named base
theorems. This is not a derivation of the return, ownership or
capital paths, not a financing rule for transfers, and not the
joint fixed point: those remain supplied or later-stage objects
exactly as tabled above.


## Priority 2 hollow headline audit

Status: PARTIAL. The headline is a supplied, projection, consistency or bridge bundle where the name now says so.
It is not a derivation of the supplied objects.
Deriving those objects at one tuple, or proving the sharp form where a margin form is used, is OPEN.
