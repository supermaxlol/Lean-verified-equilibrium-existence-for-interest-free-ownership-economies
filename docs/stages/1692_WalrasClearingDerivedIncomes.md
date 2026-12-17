# Stage 1692 -- WalrasClearingDerivedIncomes

# Walras clearing, derived incomes (Stage 1692)

Roadmap closure 1667--1696, Milestone 48, Stage 1692:
`WalrasClearingDerivedIncomes`. Integrated in v2.34. Classified COMPOSE by the overlap audit. Stage 1320
`clearing_identities` already pins household spending and the
split; this stage reads them as Walras clearing with derived
incomes: factor incomes plus scarcity rent exactly fund
consumption plus goods investment, spending is the compute share
of output, and gross output is exhausted -- no income is supplied.

**Results.** `walras_clearing_derived_incomes`: at a clearing
tuple, `cons + invG = w * L + r * K + (p - unitCost) * C`,
`Mh = γ * Y`, `w * L + r * K + p * C = Y`, with positive factor
prices; in slack the rent term vanishes and the split divides
factor incomes alone.

**Built on.** Stage 1320 `clearing_identities` and
`clearing_regimes`; Stage 1283 `CRRAMultiplicity.walras_gap` for
the NEGATIVE, composed in proof.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Primitives and clearing tuple | Supplied |
| Factor incomes, rent, spending level, split identity | Derived |
| Non-labour income `m_i` of Stage 1024 | Not derived here; dividend income is Stages 1248/1636, not this split |
| Walras law for arbitrary price vectors | Not claimed; clearing tuple only |

**NEGATIVE.** `walras_not_automatic_NEGATIVE`: at a Stage 1283
scalar zero, goods excess is `p / 2 > 0`. One market clearing in a
scalar exhibit does not imply the other clears; Walras here is a
theorem at the clearing tuple, not an identity everywhere.

**Non-vacuity.** `witness_concrete`: binding witness numbers --
spending `1 / 2`, output `1`, rent `1 / 4` (Stage 1320).

**Status: PROVED (COMPOSE).** Incomes funding the split are
derived at clearing, rent included. The Stage 1656 supplied-`m`
residual is not closed by this stage and is not claimed to be.

**Not claimed.** Derivation of household non-labour incomes, or a
general Walras law.

Strict witness: `headline_witness` applies the headline at the concrete binding clearing tuple. Strict NEGATIVE: `gamma_two_drop_NEGATIVE` drops `γ < 1` and falsifies the spending leg.
