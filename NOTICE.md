# Dependencies and attribution

This development builds on:

- **Lean 4** and **Mathlib** (`v4.35.0`) — the Lean prover and its mathematical
  library. Mathlib is licensed Apache-2.0.
- **harfe/fixed-point-theorems-lean4** — the Brouwer and Kakutani fixed-point
  theorems in Lean 4, licensed MIT (Copyright (c) 2026 harfe). This repository
  imports those theorems (`FixedPointTheorems.brouwer`, `FixedPointTheorems.kakutani`)
  as a dependency; their axiom audit is reproduced as part of this development's
  own audit. See https://github.com/harfe/fixed-point-theorems-lean4

The fixed-point theorems are supplied by the harfe dependency and are not
re-hosted here. The exact dependency revision is pinned. The formalizations
in `GEOverlap.lean` and `formal/` are maintained in this project. They are
available under the MIT License or the Apache License 2.0, at the reader's
choice, except the twelve files credited below, which are under Apache 2.0
only. See LICENSE. Underlying classical mathematics is not claimed as a new invention:
the status documentation names its economic and mathematical predecessors.
The historical foundation seal is retained unchanged; current scope and the
extension inventory are stated in README.md and the release manifest.

## Apache License 2.0 attribution (Stage 634)

`formal/KnifeBirkhoff.lean` is a port of `pointwise-birkhoff`
(https://github.com/lua-vr/pointwise-birkhoff) by Lucas Viana Reis, Oliver Butterley and
Pietro Monticone, licensed under the Apache License, Version 2.0.

Modifications from upstream: ported from Lean 4.20 to 4.35 and placed in the namespace
`KnifeBirkhoff`. Helper lemmas that Mathlib now provides are taken from Mathlib. A witness
was added. The file header lists the changes.

## Apache License 2.0 attribution (Stages 858–866)

Portions of the following nine Lean 4 modules (Stages 858–866) are ported and adapted to
Lean 4.35 from `PaperLib`, Copyright (c) 2026 **The PaperLib contributors**, licensed under
the Apache License, Version 2.0:

| Stage | Module | Upstream `PaperLib` source(s) |
|---|---|---|
| 858 | `formal/RadiiPolynomialCertifiedGE.lean` | `Analysis/FixedPoint/RadiiPolynomial.lean` |
| 859 | `formal/MonotoneBoxConvergence.lean` | `Analysis/FixedPoint/BoydWong.lean`, `Dynamics/FixedPoint/MonotoneMap/OrthantOrder.lean` |
| 860 | `formal/SupermodularFundCompetition.lean` | `Optimization/GameTheory/Basic.lean`, `Optimization/GameTheory/SupermodularGame.lean`, `Optimization/GameTheory/Topkis.lean`, `Optimization/GameTheory/PotentialGame.lean` |
| 861 | `formal/AverageRewardReserveControl.lean` | `Probability/Control/SpanContraction.lean` |
| 862 | `formal/ConvexOrderRiskSharing.lean` | `Probability/ConvexOrder/Basic.lean`, `Probability/Finance/KellyPortfolio/Optimality.lean`, `Probability/Finance/KellyPortfolio/Supermartingale.lean` |
| 863 | `formal/OwnershipFundCore.lean` | `Optimization/GameTheory/CooperativeCore.lean`, `Optimization/GameTheory/ShapleyValue.lean`, `Optimization/GameTheory/EquitableAllocation.lean` |
| 864 | `formal/StrategyProofAllocationVCG.lean` | `Optimization/GameTheory/VickreyClarkeGroves.lean`, `Optimization/GameTheory/QuasilinearVCG.lean`, `Optimization/GameTheory/StableMatching.lean` |
| 865 | `formal/AlphaFairOwnershipDistribution.lean` | `Optimization/AlphaFairness.lean`, `Optimization/GameTheory/FairDivision.lean` |
| 866 | `formal/OwnershipAMMAndConsensus.lean` | `Probability/Finance/MarketMaker.lean`, `Probability/Decision/AumannAgreement.lean` |

Modifications from upstream: each module was adapted from Lean 4.36 module syntax to
Lean 4.35 standard Mathlib imports (zero custom axioms and zero megatheorems, verified
strictly on `[propext, Classical.choice, Quot.sound]`) and extended with original
ownership general-equilibrium bridge theorems stated in each stage note. Stages 867–870
are original to this repository and carry no third-party code.

## Reference (Stage 875)

`formal/HawkinsSimon.lean` proves the Hawkins–Simon equivalence as stated in M. H. Trinh,
N.-M. Le-Phan and H.-S. Ahn, *The networked input-output economic problem* (arXiv:2412.13564),
which is also formalised in `google-deepmind/formal-papers-2024` (`hawkinsSimon_tfae`). The proofs
in this repository are independent, use only Mathlib, and copy no code from that repository.
Stages 872–874 and 876–877 are original to this repository and carry no third-party code.

## Apache License 2.0 attribution (Stages 1020 and 1021)

Parts of two Lean 4 modules are adapted from `LeanEconomics`
(https://github.com/LeanEconomics/LeanEconomics), licensed under the Apache License,
Version 2.0. `LeanEconomics` is not a dependency of this build; no file of it is imported.

| Stage | Module | Upstream `LeanEconomics` source(s) |
|---|---|---|
| 1020 | `formal/HorizonOptimal.lean` | `Topology/Berge.lean`, `Topology/IccCorrespondence.lean`, `DynamicProgramming/Bellman.lean`, `DynamicProgramming/Blackwell.lean` |
| 1021 | `formal/InfiniteOptimal.lean` | the concavity step of `concaveOn_bellman` |

Modifications from upstream: the proofs were restated for Lean 4.35 and this repository's Mathlib,
specialised to the Ramsey problem with bounded utility on the bounded capital interval, and joined
to Stages 995–998. Each file carries an attribution line in its header.

## OpenWorldRecursiveViabilityLib

Stage 1139 (`formal/OWRVUpkeepBridge.lean`) imports `OpenWorldRecursiveViability.Resources.CapacityCost`
from OpenWorldRecursiveViabilityLib (MIT license, by the same author), a Lake dependency pinned to
commit 3551b64b93f1af7ba505acd063fc555ca793055b. Only its proved theorems are used.
