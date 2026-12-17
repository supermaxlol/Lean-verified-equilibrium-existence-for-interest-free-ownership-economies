# Stage 1771 - DatedJointExistence

# Dated joint existence on the canonical tuple (Stage 1771)

Integrated in v2.34. This stage attacks
residual 1 of `RESIDUAL_FEASIBILITY_AUDIT.md` (dated-share path
identification, class B) at its first half: existence of a dated
path on a canonical joint tuple. Stage 1770
(`CanonicalJointTuple`) is being drafted in parallel, so this file
carries the audit's canonical specification itself, in its own
namespace: `Primitives` contains supplied objects only, and every
outcome coordinate is a field of `JointState` constrained by the
`JointEquilibrium` predicate, never a primitive field. Identification
of this specification with the Stage 1770 module is an integration
step and is not claimed here.

**Results.** `dated_joint_existence_PARTIAL`: from primitives alone
(patience profile, technology, depreciation, issuance and
retained/floor rule parameters, compute technology and capacity,
initial capital and ownership endowment) there exists a dated path
`z : ℕ → JointState` satisfying `JointEquilibrium`, constructed by
iterating the successor map the predicate itself imposes: capital
accumulates at the dated derived saving share `sOf` (the Stage
1117/1177 share form at distribution-weighted aggregate patience),
ownership shares move by the Stage 909 saving step at the derived
fractions `kappa = β / (1 + β)`, and every other coordinate (`s`, `kappa`,
`m`, `p`, `w`, `ph`, `retained`, `floor`, `ballot`, `esc`,
`sector`, `Kc`) is read off the state legs at each date. No dated
sequence `s_t` is supplied, and the initial state is the primitive
endowment, not a kernel-selected state. `equilibrium_path_unique`:
any two equilibrium paths for the same primitives agree in every
coordinate at every date, so the constructed path is the path.

**Built on.** Stage 909 `ConstrainedShares.saveStep` (ownership
successor, in the predicate and the construction); Stage 1117
`OwnerSavingPath.constant_share_negative` (NEGATIVE); the dated
share form `sOf` is the Stage 1117 `saving_share` / Stage 1177
`saveShare` expression at aggregate patience, as isolated in
Stage 1670; `JointComputeFactorChoice.unitCost` (slack price leg,
Stage 1320 object). Stage 1708's kernel-selected existence
(Stage 1321 `deterministic_exists`) is deliberately not composed:
its parameter record carries supplied outcome coordinates and its
initial state is kernel-selected, both of which the audit's kill
criterion excludes from closure.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| `Primitives`: patience `β`, technology `A α γ`, depreciation `δ`, issuance rule `lam`, labour endowment `Lbar`, initial `K0 x0`, compute technology `q a`, capacity `cap`, retained/floor rule rates | Supplied; primitives only, no outcome fields |
| Path `z`, dated `s_t = sOf`, `kappa_t = β / (1 + β)`, `m_t`, `w_t`, `ph_t`, `retained_t`, `floor_t`, `ballot_t = x_t`, `esc_t`, `sector_t`, `Kc_t`, successor shares and capital | Derived in-proof by construction from primitives |
| Slack price leg `p_t = unitCost q a` | Derived as stated; binding scarcity price is Stage 1773, not claimed here |
| Household Euler/envelope optimality, firm compute demand, governance ballot equilibrium, viability-kernel membership, transversality | Not in this predicate; not claimed |
| Identification with Stage 1770 module, with Stage 1038/1117/1179 paths, with compute-augmented output | Not claimed; Stage 1772 and integration |

**NEGATIVE.** `constant_share_NEGATIVE`: one constant saving share
cannot satisfy the owner saving rule at two dates with different
capital-output ratios (Stage 1117 composed). The dated share in
the headline is therefore necessary, not a modelling taste: any
tuple carrying a constant supplied `s` in place of `sOf` fails
exactly here.

**Non-vacuity.** `witness_concrete`: concrete primitives
(`β = 1/2`, `A = 2`, `α = δ = 1/2`, `K0 = 1`, one agent) admit an
equilibrium path with `(z 0).K = 1` and derived `(z 0).s = 1/8`.

**Status: PARTIAL.** Dated existence and uniqueness are proved for
the canonical predicate as stated, from primitives only, with no
supplied `s_t` sequence and no kernel selection, so the audit's
kill criterion for this stage is not triggered. The hard core that
remains is that this predicate is weaker than the full joint
equilibrium: optimality legs (household Euler/envelope, firm
demand at a binding price), governance equilibrium, viability and
transversality are not yet legs of it, output is the reduced form
`A * K` rather than compute-augmented production, and the
specification still has to be identified with Stage 1770's module
at integration. Quoting this as existence of the full joint fixed
point would overclaim by exactly those legs.

**Not claimed.** Full joint fixed point existence; binding price
in tuple (1773); path identification with 1038/1117/1179 (1772);
stochastic, entry/exit, or scope legs.

**Kill criterion.** If closing the remaining legs requires a new
supplied outcome field in `Primitives`, or existence only from a
kernel-selected initial state, or a supplied dated `s_t` sequence,
this stage stays PARTIAL and the residual is restated, not closed.


Fix batch 1667 to 1781: Imports Stage 1770. Translation lands in canonical JointState. StrongSavingLeg obstruction proved. Label PARTIAL.
## Downstream composition update

Stage 1772 now imports this stage, proves its tuple identifies
with this tuple by field-by-field translation
(`jointEquilibrium_iff_dated`), and applies
`dated_joint_existence_PARTIAL` for existence on its tuple.
Stage 1779 applies `dated_joint_existence_PARTIAL` as one of
its deterministic restriction targets. Identification of this
tuple with the Stage 1770 tuple is not proved here or
downstream. No statement in this stage changed.

Update stages 1782 to 1784: dated path satisfies corrected successor leg every date, derived. Original StrongSavingLeg interior-impossible, NEGATIVE only. Label PARTIAL.
