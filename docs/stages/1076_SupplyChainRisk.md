# Stage 1076: SupplyChainRisk (supply-chain risk sharing and default transmission)

File: [`formal/SupplyChainRisk.lean`](../../formal/SupplyChainRisk.lean) (13 audited declarations; imports Mathlib, `DebtCascade`, `CorrelatedFailure`, `RiskWelfare`). Evidence status for this backfill round: not compiled, no CI verdict in evidence.

**Results.**

* `own_total_le`: ownership payments down the chain never exceed revenue earned upstream.
* `own_reaches`: with positive shares and positive first revenue, every enterprise downstream receives something.
* `debt_cut_off` (NEGATIVE for debt): a shortfall at one link pays the next creditor less than promised.

**Built on.** Stage 809 (`contagion_809`, `default_passes_809`, `own_never_defaults_809`, `own_mono_809`, `debt_mono_809`), Stage 595 (`aggregate_discount_595`), Stage 1048 (`aggregate_risk_1048`).

* `own_reaches_composition` (fix-brief alias round, PARTIAL integration): `own_reaches` composed with Stage 809's `contagion_iff` (`contagion_809`), applied in the proof; qualified `#print axioms` lines were also added for the seven aliases. The witness has revenue `1` and share `1 / 2` at every enterprise with contagion numbers face `5`, receipt `3`, own revenue `1`, downstream debt `10`; the NEGATIVE drops the named hypothesis `hY0` (`0 < Y 0`): all-zero revenue gives a first downstream payment of `0`. `default_passes_809` is applied inside `debt_cut_off` and `own_never_defaults` inside `own_total_le`; `own_mono_809`, `debt_mono_809`, `aggregate_discount_595` and `aggregate_risk_1048` remain aliases not used in proofs.

Status: the formal header states no PROVED/PARTIAL label (one chain, no
cycles of claims and no cost of default claimed; the composition is
labelled PARTIAL integration in-file). Label mismatch flagged: this note
previously said **PROVED**, which has no counterpart in the formal header;
no label is upgraded or asserted beyond the header.
Witness and NEGATIVE were already in-file
(`own_reaches_composition_witness`, applying `own_reaches_composition` by
name at revenue `1` and share `1 / 2` at every enterprise, and
`own_reaches_composition_NEGATIVE`, dropping the named hypothesis `hY0`
while `hY` and `ha` still hold), so this round changed only this note
(label alignment; count verified 13).

## Not claimed

Cycles of claims (cyclic clearing) or costs of default.
