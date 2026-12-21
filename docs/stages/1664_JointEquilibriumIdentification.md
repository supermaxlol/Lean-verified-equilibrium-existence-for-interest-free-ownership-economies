# Stage 1664 — JointEquilibriumIdentification

# Joint equilibrium identification (Stage 1664)

Roadmap Joint Endogenous Equilibrium 1617--1666, Milestone 45,
Stage 1664: `JointEquilibriumIdentification`. stage integrated in v2.33; not
integrated into the formal library and integrated in v2.33. Classified
COMPOSE by the overlap audit: the new content is a pair of conditional income identities, stated against supplied observed incomes, together with the exact non-identification boundaries. Once observed incomes are identified with the joint-equilibrium incomes, the income legs are identities, not an independent falsifiable prediction. Drafts 1462, 1489
and 1610 are names only and are not composed. No observable, regime
economy or calibration system is redefined here; all three are the
published objects of Stages 1407, 1313 and 1408.

**Headline.** `joint_equilibrium_falsifiable_predictions` composes,
inside its proof, Stage 1407
`ObservableImplicationsOfOwnershipEconomies.ownership_income_implication`,
Stage 1313 `IdentificationLimits.observables_pair` and Stage 1408
`StructuralIdentificationAndCalibration.observational_equivalence_boundary`
at one observable system `s` and one calibration system `c`. The
The conditional legs are stated against supplied observed incomes `observedBroad` and `observedTop`: if the observed incomes are the joint-equilibrium incomes
`broadIncome s` and `topIncome s`, with ownership shares summing to
one and non-zero profit, then each observed income share of profit
equals its ownership share and the observed incomes sum to profit.
The contrapositives are in the same statement: an observed broad
income share different from `s.broadShare` refutes the
joint-equilibrium income identity, and observed incomes not
summing to profit refute the pair of identities jointly. A viable
or accounting-consistent path does not by itself satisfy either identity,
as the NEGATIVE exhibits. The same headline carries the two
boundaries that stop the identities being over-read: the Stage 1309
observable vector does not identify the regime (a valid
ownership-only economy and a valid debt economy share it exactly),
and a product moment does not identify its two parameters
separately (rescaling one up and the other down leaves it fixed;
recovery of the second parameter needs the first supplied and
non-zero).

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Observable system `s`: output, absorption, wage bill, profit, broad/top ownership shares, stocks, claims, reserves | Supplied (Stage 1407 `ObservableSystem` fields) |
| Shares summing to one `hshares`; non-zero profit `hprofit` | Supplied hypotheses of the conditional identities |
| Observed incomes `observedBroad`, `observedTop` | Supplied data. Identifying them with the defined incomes is a hypothesis of each leg, so the legs are conditional identities, not an independent falsifiable prediction |
| Identification of observed with joint-equilibrium incomes | Hypothesis of each leg, refuted by the contrapositive legs when the data disagree; not assumed |
| Calibration system `c` with parameters `c.alpha`, `c.beta` | Supplied (Stage 1408 `CalibrationSystem` fields) |
| Observed income shares equal ownership shares; observed incomes sum to profit | Derived (Stage 1407 `ownership_income_implication` in the headline proof) |
| Falsifier contrapositives | Derived in the headline proof from the same Stage 1407 legs |
| Regime non-identification from the observable vector | Derived (Stage 1313 `observables_pair` in the headline proof) |
| Product-moment rescaling invariance; parameter recovery only with the other parameter supplied non-zero | Derived (Stage 1408 `observational_equivalence_boundary` in the headline proof) |
| That any real economy is at a joint equilibrium; measurement of shares, profit or observed incomes; separator data separating the regimes in general; derivation of `s`, household fractions or non-labour incomes in the Stage 1024 economy | Not claimed; empirical measurement and Stages 1630, 1636, 1656 |

**NEGATIVE.** `accounting_viable_not_joint_equilibrium_NEGATIVE`:
at the Stage 1407 witness system the accounting residual is zero,
so the path is accounting-consistent, yet an observed broad income
of `150` is not the joint-equilibrium broad income `180` and its
share of profit `1 / 2` is not the broad ownership share `3 / 5`.
Accounting or viable-path existence therefore does not imply the
joint-equilibrium identity, and the identity is exhibited
failing where accounting holds.

**Non-vacuity.** `witness_concrete` reuses Stage 1407
`witness_concrete` and Stage 1313 `identification_witness`: at the
witness system the identities hold with broad income `180`, top
income `120`, incomes summing to profit `300`, shares summing to
one and broad income share `3 / 5`; and the two regime economies
are valid with the identical observable vector and distinct
separator vectors, so both the identities and their
non-identification boundary are inhabited.

**Status: PARTIAL (COMPOSE).** The conditional income identities, their contrapositives and the two non-identification boundaries are proved as stated. No independent falsifiable prediction is claimed. from the three named base theorems. This is not
an empirical identification result and not evidence that any
observed economy is a joint equilibrium: the shares, profit and
observed incomes are supplied data, regime separation needs the
separator data of Stage 1313 rather than the observable vector
alone, and the Stage 1024 supplied objects remain exactly as
tabled above.


Correction: the stated prediction is a tautology once observed incomes are identified with joint-equilibrium incomes. It is not an independent falsifiable prediction as stated.
