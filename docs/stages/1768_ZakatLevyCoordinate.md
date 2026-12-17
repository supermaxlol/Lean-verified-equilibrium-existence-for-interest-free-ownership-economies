# Stage 1768 -- ZakatLevyCoordinate

# Zakat levy coordinate (Stage 1768)

Integrated in v2.34. Scope block 1759--1769 of
`GAP_SWEEP2_1759_PLUS.md` §8/§11: zakat as a derived cash-flow
coordinate in the tuple -- the Lean part only. Whether any contract
or levy so formalised is Shariah-compliant, which assets are
zakatable, the nisab in a given jurisdiction, hawl (holding-period)
rules and eligible recipients are a non-Lean gate (qualified
scholarly/legal review); nothing here mints that validation, and no
compliance claim is made. Composes exact named base theorems
in-proof (`EndogenousFiscalAndLevySystem.progressive_levy_incidence`
at rate `1/40`; `LeviesAndInheritance.levyStep_simplex_floor` and
`levy_funds_grant` at `τ = 1/40`); imports no neighbouring stage.

**Headline.** `zakat_coordinate`: zakat due is the base
exemption-floored levy at rate `1/40` -- zero at or below the nisab
(exemption), exactly `(wealth - nisab) / 40` above it, monotone in
wealth, with post-zakat gaps above the nisab scaled by exactly
`39/40` (incidence on relative wealth, hence on any saving/ownership
share proportional to it). `zakat_share_floor`: as a share
coordinate at `τ = 1/40` the base levy step preserves the ownership
simplex and floors every share at `1 / (40 * card I)`, and the take
funds the equal grant exactly (`zakat_funds_grant`, composing
`levy_funds_grant`). The cash-flow the equilibrium omitted is now a
named coordinate with exact incidence.

**Kill criterion applied.** The rate `1/40`, the nisab, the wealth
base and the recipient rule are supplied normative/institutional
parameters: no equation in the base derives `1/40` from voting,
welfare or equilibrium conditions (base NEGATIVE
`LeviesAndInheritance.levy_not_voted_not_optimal`: distinct rates
satisfy the same simplex/floor conclusions), and identifying the
wealth base with derived ownership wealth in the Stage 1656/1716
joint tuple is not discharged here. Supplied coordinate ⇒ PARTIAL;
the stage stops there. Incidence on derived `s`/`κ` specifically
(rather than on wealth/share gaps) is likewise not claimed.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Rate `1/40`, nisab, wealth base, recipients, hawl/zakatable-asset rules | Supplied (normative/institutional; non-Lean gate for validity) |
| Zero below nisab; `(wealth-nisab)/40` above; monotonicity; `39/40` gap scaling; simplex floor `1/(40·card)`; grant funding identity | Derived in-proof from named base theorems |
| Rate/nisab/base derived in-tuple; incidence on derived `s`/`κ`; Shariah-compliance validation | Not claimed; PARTIAL residual / non-Lean gate |

**NEGATIVE.** `zakat_does_not_equalise_NEGATIVE`: above the nisab a
strict wealth gap survives zakat (scaled, not closed), and wealth at
or below the nisab is untouched -- the levy alone is not an
equalisation theorem.

**Non-vacuity.** `witness_concrete`: nisab `100`, wealth `500` ⇒
due `10`, post-zakat `490`; wealth `80` ⇒ due `0`.

**Strict witness/NEGATIVE (fix pass).** `headline_witness` applies the coordinate headline at nisab `100`, the share floor at shares `![1/2, 1/2]`, and grant funding at value `400`. `simplex_drop_NEGATIVE` drops the simplex hypothesis at shares `![2, 0]`; that hypothesis and the stepped-simplex leg are both false. Hollow leg: `zakatDue` and `postZakat` are the base levy definitions specialised at the supplied rate `1/40` and supplied nisab, so the coordinate is PARTIAL as derivation of the rate or threshold.

**Status: PARTIAL.** Exact levy coordinate and incidence; supplied
parameters and tuple identification not discharged.
