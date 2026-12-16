# Field audit — Stage 1770 `CanonicalJointTuple`

Date: 2026-12-17. Separate draft; no integration, push, or status
write. Companion to `1770_CanonicalJointTuple.lean`, answering the
1770 gate in `ROADMAP_1770_PLUS.md` (field audit: no supplied
outcome fields) against the residual list in
`RESIDUAL_FEASIBILITY_AUDIT.md`.

## Verdict

Gate passed as a definition stage, label **PARTIAL**: the
canonical tuple exists, its field discipline is audited below,
the equilibrium predicate is non-vacuous and non-universal, and
two NEGATIVE boundaries are proved at this tuple. Existence for
general primitives, optimality/Euler derivation, and
identification with the Stage 1028 ten components or the
1038/1117/1179 paths are **not** proved here; they are Stages
1771--1774. Compile: strict 0 errors / 0 warnings via
`lean-local-check/check.sh`; all `#print axioms` standard
(`propext`, `Classical.choice`, `Quot.sound`; `field_audit`
needs only `propext`), no `sorryAx`. Sole import:
`ConstrainedShares` (Stage 909 `saveStep` reuse).

## Supplied fields — `Primitives I J` (13, all supplied)

| # | Field | Economic meaning | Why supplied is legitimate |
|---:|---|---|---|
| 1 | `beta : I → ℝ` | Patience weights | Preference primitive |
| 2 | `endowment : I → ℝ` | Exogenous endowment income | Endowment primitive |
| 3 | `techA : ℝ` | Productive technology coefficient | Technology primitive |
| 4 | `techAc : ℝ` | Compute technology coefficient | Technology primitive |
| 5 | `delta : ℝ` | Productive depreciation | Technology primitive |
| 6 | `deltaC : ℝ` | Compute depreciation | Technology primitive |
| 7 | `lam : ℝ` | Issuance mix: weight on saving step vs equalising issuance | Institutional rule *parameter*, not its outcome |
| 8 | `retainedShare : ℝ` | Share of cash profit retained | Institutional rule *parameter* |
| 9 | `floorRule : ℝ` | Contestability floor rule level | Institutional rule *parameter* |
| 10 | `kappaNorm : ℝ` | Normalisation level for dated `κ` | Load-bearing: `κ` level is not identified by successor shares (NEGATIVE in-file); ratios are derived |
| 11 | `shock : ℕ → ℝ` | Dated productivity shock | Exogenous process primitive |
| 12 | `entryCost : J → ℝ` | Sector entry costs | Firm primitive |
| 13 | `sectorTech : J → ℝ` | Sector technology | Firm primitive |

`Primitives.Valid` imposes only sign/range conditions on these
(positive patience and shocks, rates and rule parameters in
`[0,1]`, `kappaNorm ∈ (0,1]`, nonnegative endowments, entry
costs, sector technology). No equilibrium outcome is assumed.

**Absent from `Primitives`, by construction:** saving share `s`,
saving fractions `κ`, non-labour income `m`, goods prices `p`,
wage `w`, claim price `ph`, ownership shares or successor
shares, ballot weights or outcome, retained amount, floor
outcome, ESC balances, sector allocations, active set,
consumption, hours, output, investment, dividends. Any later
stage needing one of these as an input must either derive it
in-tuple, restate it as a named primitive assumption with
economic meaning, or prove the NEGATIVE boundary — the kill
criterion from the feasibility audit, unchanged.

## Outcome fields — `JointState I G J` (22, all constrained)

| # | Field | Constrained by (`DateEquilibrium` / successor) |
|---:|---|---|
| 1 | `K` | Nonnegative; successor accumulation; viability `> 0`; boundedness |
| 2 | `Kc` | Nonnegative; successor accumulation; viability; boundedness |
| 3 | `x` | Simplex (nonnegative, sums to 1); successor = `lam • saveStep κ x + (1-lam)/card I` |
| 4 | `s` | `s = ∑ i, κ i * x i` — dated output, not input |
| 5 | `kappaS` | Nonnegative, proportional to `beta`, `∑ κ = kappaNorm` |
| 6 | `m` | `m i = div * x i + endowment i` — dated output |
| 7 | `p` | Positive, `∑ g, p g = 1` (normalisation; see obstruction 2) |
| 8 | `w` | Nonnegative; enters budgets, profit split, issuance clearing |
| 9 | `ph` | Positive; claim clearing `ph*(invK+invC) = ∑ κ i*(m i + w*hours i)` |
| 10 | `retained` | `retainedShare` of cash profit; profit split with `div` |
| 11 | `floor` | Equals `floorRule` every date; contestability cap `x i ≤ 1 - floor` |
| 12 | `ballot` | `ballot = x` — vote weights are derived shares |
| 13 | `escAssets` | `= K + Kc` |
| 14 | `escLiabilities` | `= escAssets` (ESC balance) |
| 15 | `sector` | Nonnegative, `∑ j, sector j = K` |
| 16 | `active` | `active j ↔ entryCost j ≤ ph * sectorTech j` — endogenous set |
| 17 | `c` | `c i = (1 - κ i)*(m i + w*hours i)`; goods clearing |
| 18 | `hours` | In `[0,1]`; enters budgets and profit split |
| 19 | `Y` | `Y = shock t * (techA*K + techAc*Kc)` at date `t` |
| 20 | `invK` | Goods clearing, claim clearing, `K` successor |
| 21 | `invC` | Goods clearing, claim clearing, `Kc` successor |
| 22 | `div` | Profit split; feeds `m` |

Formal audit in-file: `PrimitiveField` / `OutcomeField`
enumerations in structure order, `allPrimitiveFields` (13) and
`allOutcomeFields` (22) exhaustive and duplicate-free, every
primitive field classified `suppliedPrimitive`, every outcome
field `derivedConstrained`, none supplied (`field_audit`).
Honest limit: absence of outcome fields from `Primitives` is a
property of the structure definition, checked against this
table by inspection; Lean cannot state "no further fields" as a
theorem and the file does not pretend otherwise.

## Theorems proved at this tuple

- `field_audit` — counts, exhaustiveness, duplicate-freedom,
  classification (above).
- `equilibrium_derived_coordinates` — at any equilibrium, every
  date: dated `s`/`m` formulas, `ballot = x`, floor maintained
  at rule level, ESC liabilities `= K + Kc`, `∑ κ = kappaNorm`.
- `kappa_ratio_derived` — `κ i / κ j = beta i / beta j` at any
  equilibrium date: ratios derived, level supplied.
- `witness_equilibrium` / `witness_concrete` — non-vacuity:
  one agent/good/sector, constant path at any scale `a > 0`
  (output `2a`, wage `a/2`, retained `a/2`, dividends `a`,
  consumption `a`, investment `a/2 + a/2` replacing
  depreciation, `ph = 1/2`, `s = κ = 1/3`).
- `kappa_level_not_identified_NEGATIVE` — `(1,2)` and `(2,4)`
  patience give identical `saveStep` at equal shares; the
  normalisation primitive is permanent, not a gap.
- `equilibrium_not_unique_NEGATIVE` — same witness primitives,
  equilibria at scales 1 and 2; uniqueness needs named
  conditions (1775).
- `predicate_not_vacuous_or_universal` — witness exists; state
  with zero ballot weights is rejected.
- `canonical_joint_tuple_PARTIAL` — headline bundle, PARTIAL.

## Obstructions / what this stage does not do

1. **No optimality.** `κ` proportionality to patience, budgets
   and prices are imposed as constraints, not derived from
   household/firm optimisation or Euler equations. Deriving
   them (or strengthening the predicate with optimality legs
   and re-proving the witness) is 1771/1774 work. If the
   predicate is strengthened, this file must be amended, not
   bypassed with supplied fields.
2. **Prices only normalised.** `p` is positive and sums to 1;
   per-good market clearing and the binding scarcity price
   (residual 3) are not yet in the predicate — goods clearing
   is aggregate. Stage 1773 must add the clearing content or
   prove `p` equals the 1320 clearing price under added legs.
3. **No existence theorem** for general valid primitives, and
   no identification with 1028's ten components dated, or with
   the 1038/1117/1179 paths (residual 1; Stages 1771--1772).
   The witness is a constructed path at special primitives,
   not an existence proof.
4. **Weak transversality/viability:** bounded capital and
   positive capital forever only; Ramsey TVC identification is
   residual 5 / Stage 1774.
5. **ESC is a scalar summary** (`escAssets = K + Kc`, balanced),
   not the full ESC book; the canonical join is residual 9 /
   Stage 1777.
6. **Floor maintenance is by date constraint** (`floor =
   floorRule` each date plus share cap), not yet invariance of
   a floor rule under the successor map coupled to ownership
   dynamics (residual 8 / Stage 1776).
7. **Deterministic, finite-agent, closed economy** as scoped;
   stochastic (1779), scope legs (1780) not addressed.

## Gate checklist for 1771+

- Every theorem states `JointEquilibrium par z` for this tuple;
  no new tuple, no bridge to an unidentified one.
- No new supplied outcome field in `Primitives`; amendments to
  the predicate are made here with witness re-proved.
- Each stage: NEGATIVE + non-vacuity witness + supplied-vs-
  derived table, strict 0/0 compile, standard axioms.
