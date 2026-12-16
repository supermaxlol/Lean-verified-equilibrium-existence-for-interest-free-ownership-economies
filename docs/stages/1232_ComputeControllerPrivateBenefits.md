# Stage 1232: ComputeControllerPrivateBenefits: the dated controller

**Status: PARTIAL.** The alignment threshold, extraction
equilibrium at the audit boundary, dated fee incidence, selection
dynamics, perk regression and replacement bound are proved given
supplied selection rule, benefit technology, audit technology and
action menu. Selection bargaining (cf. Stage 1082) and the benefit
technology are supplied, not derived. Integrated in v2.31, compiled in the library; CI
compiles the integrated library.

## What is proved

Stage 1080's wedge is static: stake `s`, benefit `b`, action
`dV`, taken exactly when `b + s * dV > 0`. Stage 1145 read a
platform fee as such a benefit. This stage makes the controller a
dated actor: holder, stake, benefit path, fee rate: chosen
under Stages 1227–1231 vote weights, extracting through budget
lines, facing Stage 1220 audit, Stage 1231 caps and replacement
by a decisive coalition. Private benefit is a transfer with
incidence, never interest.

- `Controller` / `extractionGain` / `feeAt`: fields each on their
  own line; gain is Stage 1080 `gain` at the dated benefit; fee
  is rate times receipts (Stage 1144 form).
- `alignment_threshold`: approval iff `stake * (-dV) < benefit t`;
  for `dV < 0` iff `stake < benefit t / (-dV)`; alignment iff
  `benefit t / (-dV) ≤ stake`: threshold stake exact. Zero
  benefit recovers Stage 1145 `cashflow_aligned`, zero stake
  Stage 1080 `no_stake_follows_benefit`, wedge leg Stage 1145
  `fee_capture` with outside loss `(1 - stake) * (-dV)`.
  `stake ∈ [0, 1]` and `benefit ≥ 0` are explicit hypotheses
  (the base theorems omit them).
- `extraction_equilibrium`: audit market gain at the controller's
  job equal to the date's benefit: extraction at audit
  probability `a` profitable iff `a < requiredAudit` (Stage 1220);
  least-audit characterisation; benefit path deterred at every
  date iff it never exceeds `a t * penalty`; deterrence spend
  exactly `unitCost * (∑ gain) / penalty`, inside budget iff that
  fits (`deterrence_budget_exact`,
  `audit_allocation_equilibrium`); auditor honest iff bribe at
  most audit probability times slash (`auditor_incentives`).
  Equilibrium extraction sits on the boundary, not at zero.
- `fee_incidence_dated`: fee on Stage 1217 `ledgerReceipts`
  booked on the Stage 1149 maintenance line reduces closing cash
  one-for-one (`budget_identity`); outsiders bear `(1 - stake)`
  of the fee; Stage 1144 `fee_wedge` and `dividends_by_share`
  legs; fee-capture condition date-indexed. Stage 1214 waterfall:
  receipts 10, senior fee 6, replacement due 5 paid 4 (paid 5
  without the fee); a senior fee weakly reduces the replacement
  payment in general. Extraction senior to reserve unfunds
  replacement.
- `controller_selection_dynamics`: Stage 1228 capture: uniquely
  most patient type above one half eventually decisive alone at
  every quota `q < 1` (`eventual_rule_capture`, simplex total
  one), so controller under any weight-based selection rule.
  Stage 1231 cap condition implies no singleton decisive (proved
  directly from `CapHolds`: capped weight at most `κ`, cap at
  most quota times capped total); a minimal winning coalition
  then has at least two members (`minimal_winning_exists`).
  `cap_holds_along_path` restated as a leg supplying the
  condition along the retaken-vote path. Turnover exhibited at
  `![3/5, 2/5]` vs `![2/5, 3/5]`, quota `1/2`.
- `perk_choice_regression`: Stage 410 menu: share voting chooses
  the perk capacity, equal voting shutdown, capped voting at cap
  `3/20` shutdown (objective `-1/400 < 0`, computed directly;
  Stage 1084 `capped`, not the Stage 406 share-normalised cap).
  Minority loss `1/10` per date cumulates to `T * (-1/10)`.
  No-benefit unanimity leg (Stage 410 `unanimity`).
- `replacement_deterrence`: extraction `e` against continuation
  loss `Δ` nets `e - Δ` (Stage 1080 gain form); credible
  replacement bounds extraction by `Δ` exactly. Not blocking
  implies a minimal winning replacement coalition excluding the
  controller; blocking iff weight at least `(1 - q)` of total
  (Stage 1229 `blocking_characterisation`), and then the
  complement cannot decide: entrenchment by blocking minority.
- `controller_capture_despite_rules` (NEGATIVE): stake `1/10`,
  benefit `1` every date, destroys `5` every date (gain `1/2`),
  audit exactly on the deterrence boundary (required audit `1/4`
  at penalty `4`, spend equal to budget, net extraction gain
  zero), Stage 1231 cap holds every date with no singleton
  decisive (`cap_not_decentralisation`), share voting chooses
  the perk capacity. Outsiders lose `9/2` per date, cumulating
  without bound. Governance bounds extraction; while a positive
  benefit is available it does not eliminate it.
- `alignment_not_free` (NEGATIVE): below threshold stake `s*`,
  buying alignment transfers `s* - stake` of the shares worth
  `(s* - stake) * V > 0`, taken from outsiders' claim exactly;
  at `s*` the destroying action is no longer approved; benefit
  above value destroyed makes `s* > 1` and even a sole owner
  approves: stake alone cannot align. Grant-funded transfer
  priced by Stage 1145 `grant_vote_transfers`.

## Design corrections / adaptations

1. The appeal leg (Stage 1234) is integrated but not imported here; binding is OPEN and is not cited;
   the NEGATIVE's "rules operate" bundle is vote + cap + audit.
   Slots in when 1234 lands.
2. The cap-regime selection leg is proved directly from the
   `CapHolds` definition rather than only cited through
   `cap_holds_along_path`; the latter is restated as a leg with
   its hypotheses transcribed, supplying the condition along the
   path.
3. `feeAt` named as a definition (11 declarations total: 1
   structure, 2 definitions, 8 theorems).
4. Replacement bound stated in the Stage 1080 gain form at stake
   one (`gain 1 (-Δ) e = e - Δ`); continuation values themselves
   are supplied, as the design's supplied list requires.

## Citations verified

By grep in `formal/`: `ControlRights` (`gain`, `aligned_iff` via
1145, `wedge_destroys`/`outside_loss` via `fee_capture`,
`no_stake_follows_benefit`); `ControlledProduction` (`objective`,
`Chosen`, `unanimity`, `share_voting_chooses_one`,
`equal_voting_chooses_zero`, `menu`, `own`, `perk`;
`CycleProduction.profit`/`Optimal`/`Menu`,
`CycleGovernance.equalVote`); `ComputeGovernance`
(`fee_capture`, `cashflow_aligned`, `grant_vote_transfers`);
`ComputeOwnershipDistribution` (`fee_wedge`,
`dividends_by_share`); `ComputeAuditBudgetEquilibrium`
(`AuditMarket`, `requiredAudit`, `auditSpend`,
`deterrence_budget_exact`, `audit_allocation_equilibrium`,
`auditor_incentives`); `DynamicOwnershipVoteCaps`
(`cappedWeights`, `CapHolds`, `cap_holds_along_path`,
`cap_not_decentralisation`); `UnequalPatienceComputeVoting`
(`PatienceVote`, `toRepeated`, `patience_path`,
`eventual_rule_capture`); `ComputeGovernanceCoalitions`
(`Blocking`, `MinimalWinning`, `blocking_characterisation`,
`minimal_winning_exists`); `ComputeFirmBudgetPath` (`Budget`,
`budget_identity`, section-implicit `b` supplied by name);
`ComputeSupplierOwnerLossPriority` (`Waterfall`,
`payReplacement`, `waterfall_exhausts`);
`ComputeEventRevenueLedger` (`RevenueLedger`, `ledgerReceipts`);
`VotingPower` (`weight`, `Decisive`);
`RepeatedComputeIssuanceVoting` (`RepeatedVote`, `votePath`,
`lamAt`); `UnilateralControl.capped`; `NoArbitrageIssue.pstar`.
Named arguments supplied on section-implicit citations
(`cashflow_aligned`/`fee_capture` `s`/`dV`/`b`/`V`,
`deterrence_budget_exact`/`audit_allocation_equilibrium` `ι`,
`dividends_by_share` `b`/`d`, `budget_identity` `b`,
`blocking_characterisation` `w`/`q`/`S`, `unanimity` `H`).

## Risks

Integrated and compiled in the library the integrated library. Main fix-forward spots:
defeq `show` unfoldings of `extractionGain`/`feeAt`/
`payReplacement` on anonymous constructors; `norm_num` computing
the capped objective on Bool weights and the `Fin 1` audit
exhibit (`Fin.sum_univ_one`); `filter_upwards` with
`gt_mem_nhds` eventually-decisive leg; transcription of the
`cap_holds_along_path` hypothesis list; transitive name
resolution (`ArbiterIncentives`, `FormationLedgerCore`,
`CycleProduction`, `CycleGovernance`, `VotedOwnership`: all
reachable via direct imports, standard in this repo); possible
unused-import lint if any import's names resolve only
transitively (all 15 imports are used by name). Proofs are
otherwise direct citations, `linarith`, and elementary
arithmetic; no statement gaps known. Manifest/lakefile/axiom-log
entries follow CI confirmation.
