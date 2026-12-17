# Stage 1800 GoodsIssuanceAccounting1800

Status: PARTIAL. Derived accounting identity for any canonical
`DateEquilibrium`, arbitrary hours, with
`S = aggregateSaving z = ∑ i, kappaS i * (m i + w * hours i)`:

- `∑ i, c i = div + ∑ i, endowment i + w * ∑ i, hours i - S`
  (from `x_sum`, `m_eq`, `c_eq`; the share sum is needed to
  aggregate `m_eq` to `div + ∑ endowment`).
- `invK + invC = S + retained` (adding `profit_split` and
  `goods_clearing`; endowment and the wage bill cancel).
- `ph * (S + retained) = S` (adding `issuance_clearing`), so
  `S > 0` and `retained > 0` force `ph < 1` and the exact
  price `ph = S / (S + retained)`.

This is conditional accounting. It does not close the goods,
issuance or `m` legs for the dated path, and no residual count
change is claimed. Audit basis:
`AUDIT_CANONICAL_LEGS.md` sections 3 and 6, at head `379a001`.

## Four tests

Witness: canonical `witnessState 1` satisfies
`DateEquilibrium` (`witness_date`), with `S = retained = 1/2`
and `ph = 1/2 = S / (S + retained)`, headline applied, so the
hypothesis is not vacuous. The dated witness path itself is
taken from Stage 1798 `witness_concrete`.

NEGATIVE: same-model, on the Stage 1798 dated witness path
with the Stage 1793 corrected translation at date 0
(`K = 1`, `m = 1`, `w = 1`, `kappa = 1/3`, `s = 1/8`,
`ph = 1`, `retained = 1/4`, `c = 4/3`, `invK = 1/4`,
`invC = 0`, `Y = 2`): goods clearing at zero endowment fails,
`4/3 + 1/4 = 19/12 ≠ 2`; issuance clearing fails,
`1 * (1/4 + 0) = 1/4 ≠ 2/3 = S`. At those values
`ph = 1` gives `1 * (2/3 + 1/4) = 11/12 ≠ 2/3`; the derived
clearing price would be `(2/3) / (11/12) = 8/11`. Dropping
`retained > 0` breaks `ph < 1`: `retained = 0`, `S = 2/3`,
`ph = 1` satisfies the value equation. For `m`, composing
`canonical_m_leg_iff` at dates 0 and 1: a constant endowment
would need `e = x * retained = 1/4` at date 0 and
`e = 3/16` at date 1 (`K 1 = 3/4`), impossible. The `m`
statement uses the base translation, the form
`canonical_m_leg_iff` is stated for; its `m`, `div`, `x`
coordinates agree with the corrected translation.

Composition: only the named `DateEquilibrium` legs are used
(`x_sum`, `m_eq`, `c_eq`, `profit_split`, `goods_clearing`,
`issuance_clearing`), plus `witness_date`,
`canonical_m_leg_iff` and the Stage 1798 witness path. No
other leg is assumed and none is re-derived.

Hollow: `S` is a defined aggregate of state coordinates, not
a supplied outcome; `ph` is not defined as the ratio, the
ratio and `ph < 1` are derived under stated positivity. The
identity is not a leg closure for the dated translation,
which fails the very legs the identity assumes, as the
NEGATIVE shows. Label stays PARTIAL until the statement
changes listed in the audit (goods and issuance clearing
definitions, `m` net income) are decided.

## Verification

Local compile against existing oleans
(`~/workspace/lean-local-check/check.sh`, importing
`CanonicalObstructionAtlas1798`): exit 0, no errors, no
warnings after replacing a deprecated tactic. Qualified
`#print axioms` for the headline, witness, price NEGATIVE
and witness-translation NEGATIVE: only `propext`,
`Classical.choice`, `Quot.sound`. No `sorryAx`. CI verdict
still owed; local compile is evidence, not the gate.
