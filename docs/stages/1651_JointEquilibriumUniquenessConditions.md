# Stage 1651 — JointEquilibriumUniquenessConditions

# Joint equilibrium uniqueness conditions (Stage 1651)

Roadmap Joint Endogenous Equilibrium 1617--1666, Stage 1651:
`JointEquilibriumUniquenessConditions`. stage integrated in v2.33; integrated in v2.33
into the formal library and integrated in v2.33. Classified BRIDGE by the
overlap audit: contraction/monotonicity uniqueness machinery already
exists, and this file re-proves none of it. It states, in one headline,
the exact conditions under which three existing uniqueness legs hold,
and the exact failure boundary outside one of them. No joint map, no
state type and no equilibrium concept is redefined, and no
identification between the three legs' models is supplied or claimed:
the stationary chosen-labour economy (Stage 977), the no-issuance
heterogeneous-patience path economy (Stage 394) and the abstract
contraction sequence (Stage 1016) share no common tuple in the base,
so uniqueness of a Stage 1647--1650 joint fixed point is not proved
here. That identification is the remaining work, and it is why the
label is PARTIAL.

**Headline.** `joint_uniqueness_conditions` composes, inside its
proof, `JointUnique.unique` (Stage 977: a stationary capital intensity
satisfying the patient holder's Euler condition and a labour total
satisfying the labour fixed point are pinned to the unique stationary
pair), `PathUniquenessSharp.unique_noissuance_sharp` (Stage 394: two
no-issuance equilibria with heterogeneous patience in `[bL, bU]`,
positive returns, and the sharp spread condition
`(γp - 1) * (1 - e) < 1 + e` for `e = sqrt ((bL / bU) ^ N)` coincide
in returns before `N` and in shares up to `N`), and
`IntegratedStability.contract_tendsto` (Stage 1016: a non-negative
sequence contracting by `q < 1` up to a vanishing error tends to
zero). The conditions are sufficient, exactly as in the base; no
necessity is claimed. The two-period heterogeneous band of
`PathUniquenessHetero.unique_two_period_band` is a further sufficient
condition in the same family and is not composed here.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Stationary parameters `α, A, β, δ, φ, Lw` and candidate pair `k, L` with Euler and labour fixed-point equations | Supplied (Stage 977 hypotheses) |
| Path parameters `σ, c, γp, bL, bU`, patience `b`, initial shares `x0`, horizon `N`, both equilibria `x, Q` and `x', Q'`, positive returns, sharp spread condition | Supplied (Stage 394 hypotheses); issuance is fixed at `g = 0` there, so issuance with heterogeneous patience remains open in the base |
| Contraction data `v, d, q` with `0 ≤ q < 1`, vanishing error and one-step bound | Supplied (Stage 1016 hypotheses) |
| `k` and `L` pinned to the unique stationary pair | Derived (Stage 977 `JointUnique.unique`) |
| Return paths equal before `N`, share paths equal up to `N` | Derived (Stage 394 `unique_noissuance_sharp`) |
| `v` tends to zero | Derived (Stage 1016 `contract_tendsto`) |
| Identification of the three models at one joint tuple; uniqueness of the Stage 1647--1650 joint equilibrium; necessity of any condition; uniqueness under issuance with heterogeneous patience | Not claimed; Stages 1647--1656 and open in the base |

**NEGATIVE.** `equal_fractions_full_sale_not_unique_NEGATIVE`: at full
sale (`lam = 1`) with equal saving fractions, every simplex split is
a fixed point of the share step (Stage 1016
`IntegratedStability.lambda_one_continuum`), so two distinct splits
are both stationary and uniqueness fails exactly outside the
`lam < 1` / distinct-fraction regime. The headline's conditions
cannot be dropped in that direction.

**Non-vacuity.** `witness_concrete` exhibits two distinct simplex
splits on `Fin 2`, the equal split and the concentrated split, both
fixed by the full-sale equal-fraction step, so the NEGATIVE regime is
inhabited with numbers.

**Status: PARTIAL (BRIDGE).** The three sufficient-condition legs and
the failure boundary are proved as stated from the named base
theorems. This is not a uniqueness theorem for one joint equilibrium
tuple, because the base contains no identification of the three
models, and none is invented here.


## Priority 2 hollow headline audit

Status: PARTIAL. The headline is a supplied, projection, consistency or bridge bundle where the name now says so.
It is not a derivation of the supplied objects.
Deriving those objects at one tuple, or proving the sharp form where a margin form is used, is OPEN.
