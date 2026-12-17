# Stage 1772 - PathIdentificationCanonical

# Path identification on the canonical tuple (Stage 1772)

Integrated in v2.34. This stage attacks the
second half of residual 1 of `RESIDUAL_FEASIBILITY_AUDIT.md`:
identifying the Stage 1038 non-stationary path, the Stage 1117
owner-saving path and the Stage 1179 transition-labour path with
one dated canonical path. Stage 1770 is being drafted in parallel
and Stage 1771 proves dated existence on this specification, so
this file carries the audit's canonical specification itself, in
its own namespace: `Primitives` supplied only, every outcome
(`s`, `kappa`, `m`, `p`, `w`, `ph`, shares, ballot, retained,
floor, ESC, sector) a `JointState` coordinate constrained by
`JointEquilibrium`, never a primitive field. Identification with
the Stage 1770/1771 modules is an integration step, not claimed.

**Results.** `canonical_coordinates_dated`: on any canonical
equilibrium path the dated coordinates are explicit functions of
the current distribution. `s_t` is the Stage 1117/1177 share form
at aggregate patience `aggPatience par (z t).x`, `kappa_t = β / (1 + β)`,
`m_t` is ownership share times the dividend pool, `ballot_t = x_t`,
and capital accumulation expands to
`K_{t+1} = α * βbar_t * (A * K_t) + βbar_t * (1 - δ) * K_t`.
`owner_path_identification_PARTIAL`: under three named
identification hypotheses. aggregate patience is the constant
`β0` along the path, canonical capital is the Stage 1117 owner
path `Ko` at `β0`, and canonical output `A * K_t` is the owner
path output `Yk`. the canonical dated share is exactly the owner
rule share and canonical successor capital is exactly the owner
path successor, composing Stage 1117 `saving_share` in proof.
`labour_at_canonical_wage`: at the derived canonical wage path,
which is positive from primitives, Stage 1179 labour clearing
holds at every date, composing `labour_transition_exists`.

**Built on.** Stage 1117 `OwnerSavingPath.saving_share` and
`OwnerSavingPath.constant_share_negative`, with
`LabourCorners.Hyp` as in Stage 1670; Stage 1179
`TransitionDividendLabour.labour_transition_exists` as in Stage
1700; Stage 909 `ConstrainedShares.saveStep`; Stage 1670's derived
share form. Stage 1038 `NonStationaryEquilibrium.exists_nonstationary`
is deliberately not composed as an identification: its economy
carries a constant supplied share `e.s`, and the NEGATIVE below is
exactly the obstruction to identifying that path with a dated
share path at varying capital-output ratios (Stage 1700's
characterisation, restated on the canonical tuple).

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| `Primitives` (patience, technology, depreciation, rule parameters, endowments, compute technology/capacity); owner-path data `μ m φ i0`, `β0`; labour data `μ φ θ` | Supplied primitives / comparison-path data |
| Dated `s_t`, `kappa_t`, `m_t`, `ballot_t`, wage positivity, successor capital expansion | Derived from the canonical legs |
| Owner-rule share and successor under the three identification hypotheses | Derived, composing Stage 1117 |
| Labour clearing level at each canonical wage | Derived, composing Stage 1179 |
| The three identification hypotheses themselves (constant aggregate patience, `K_t = Ko t`, `A * K_t = Yk`) | Supplied hypotheses, named; NOT discharged |
| Identification with Stage 1038 constant-share path; convergence `s_t → s*` | Not claimed; NEGATIVE boundary / Stage 1778 |

**NEGATIVE.** `constant_share_NEGATIVE` (Stage 1117): no constant
share satisfies the owner rule at two capital-output ratios, so
the Stage 1038 constant-`e.s` path cannot be identified with the
canonical dated path in general. `s_distribution_dependent_NEGATIVE`:
the canonical dated share itself moves with the distribution
(`0` at patience `1/2`, `1/4` at patience `3/4`, unit capital), so
there is no distribution-free share to identify with either.

**Non-vacuity.** `witness_concrete`: the canonical state legs are
inhabited at concrete primitives with derived share `1/8`, and
Stage 1179 labour clearing holds at concrete wage `2`.

**Status: PARTIAL.** The canonical coordinates are dated and
explicit, and the owner/labour identifications hold exactly under
the named hypotheses. The hard core that remains is discharging
those hypotheses: aggregate patience is constant only under
homogeneous patience or a stationary distribution, canonical
output `A * K` is not yet identified with the owner path's
labour-clearing output `Yk`, and the Stage 1038 path is blocked
by the constant-share NEGATIVE rather than identified. That is
residual 1's remaining content, stated plainly instead of bridged.

**Not claimed.** Unconditional identification of the three paths;
`s_t → s*` convergence; identification with Stage 1770/1771
modules before integration.

**Kill criterion.** If discharging the identification hypotheses
needs a supplied dated `s_t` sequence, a supplied aggregate
patience path, or a new supplied outcome field, the residual
stays PARTIAL; conjoining legs about unidentified tuples is not
closure.


Fix batch 1667 to 1781: Imports Stages 1770 and 1771. Canonical identification OPEN. Label PARTIAL.
## Composition update: Stages 1770 and 1771 imported

Identification with Stage 1771 is now proved by field-by-field
translation: `toDatedPrimitives`, `toDatedState`,
`jointEquilibrium_iff_dated`, and
`dated_existence_on_this_tuple` applying Stage 1771
`dated_joint_existence_PARTIAL`. Identification with the Stage
1770 tuple is OPEN: its primitives and state fields do not
match this tuple field by field, as stated exactly in the file
header. Label remains PARTIAL.

Update stages 1782 to 1784: corrected leg holds on dated path. Original leg obstruction is impossibility, not open existence. Label PARTIAL.
