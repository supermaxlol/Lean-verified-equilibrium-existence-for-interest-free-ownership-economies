# Stage 1640 — OwnershipTransitionJoint

# Ownership transition, joint reading (Stage 1640)

Roadmap Joint Endogenous Equilibrium 1617--1666, Milestone 43,
Stage 1640: `OwnershipTransitionJoint`. stage integrated in v2.33; not
integrated into the formal library and integrated in v2.33. Classified
BRIDGE by the overlap audit: the issuance share successor already
exists (Stage 1257), the interest-transfer saving step already
exists (Stage 1297), and the levy/inheritance successor already
exists (Stage 1261). This file defines no new share dynamics. It
names one next-distribution map over the joint tuple as the
composition of those existing steps -- transfer-augmented saving,
then issuance at the used rule, then levy redistribution -- and
reads its simplex and floor properties off the three named base
theorems in one headline. Where the issuance rate comes from is
Stage 1638; that ownership reproduces at a common fixed point is
Stage 1646; neither is claimed here.

**Headline.** `next_distribution_joint` composes, inside its proof,
`OwnershipDynamicsRegimes.transferStep_simplex` (Stage 1297, with
the positive carried-wealth witness derived from simplex shares
and positive patience, not supplied),
`OwnershipShareMap.successor_simplex_floor` (Stage 1257) and
`LeviesAndInheritance.levySuccessor_simplex_floor` (Stage 1261,
at the derived log weights and the used rule). The composed map
`nextDistribution` is `levyStep` after `regimeSuccessor` and
nothing else; at zero interest transfer it is identified, by
Stage 1297 `zero_interest_recovers`, with the Stage 1261
`levySuccessor` at the used rule and derived weights, so the
zero-interest next distribution is the landed successor with a
levy appended, not a second dynamics. The general-interest
simplex and levy floor are read off the transfer step through
issuance and the levy step.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters `par`, validity `V`, constitution `c`, low-rule range `hlo0`, `hlo1` | Supplied (Stage 1257 objects) |
| Issuance rate `γi`, interest transfer `interest`, levy rate `τ`, lender type | Supplied; deriving `γi` from derived saving is Stage 1638, the levy rule is a policy choice, not derived |
| Current shares `x` on the simplex | Supplied |
| Saving weights `weightsOf par` (patience by type) | Derived in Stage 1257; read off here, and their positivity comes from `V.hβi` |
| Used issuance rule `lamUsed c x` and its range in `[0, 1]` | Derived (Stage 1253 rule, Stage 1257 `lamUsed_mem_Icc`) |
| Transfer step on the simplex | Derived (Stage 1297 `transferStep_simplex`) |
| Issuance successor on the simplex, equal-part floor, strict positivity when `γi > 0` and the used rule is not full pro rata | Derived (Stage 1257 `successor_simplex_floor`) |
| Levy successor on the simplex with floor `τ / card I` | Derived (Stage 1261 `levySuccessor_simplex_floor`) |
| Composed next distribution on the simplex with the levy floor, and its zero-interest identification with the levy successor | Derived here by composition only |
| Ownership reproducing at the joint fixed point; issuance supply from derived saving; dilution priced at clearing prices | Not claimed; Stages 1638, 1643, 1646 |

**NEGATIVE.** `zero_issuance_no_equal_part_floor_NEGATIVE`: at
zero issuance the equal-part floor of the Stage 1257 successor is
not positive, by the exact characterisation inside
`successor_simplex_floor`. Issuance alone creates no floor when
nothing is issued; in the composed map any unconditional floor
must come from a positive levy `τ`, and asserting one from the
issuance leg at `γi = 0` is false.

**Non-vacuity.** `witness_concrete` reuses Stage 1257
`share_map_witness` and Stage 1261 `levy_witness`: valid witness
parameters, equal shares on the simplex, successor `(3/8, 5/8)`
at issuance rate `1/4`, and levy successor `(1/8, 7/8)` from
`(0, 1)` at `τ = 1/4`, so the hypotheses and both successor legs
of the headline are inhabited at concrete values.

**Status: PARTIAL (BRIDGE).** The one-map identification is
proved as stated from the three named base theorems. This is not
new ownership dynamics, not a derivation of the issuance rate or
the levy rule, and not the firm/issuance/ownership fixed point:
those remain supplied or later-stage objects exactly as tabled
above.
