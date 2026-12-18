# Capstone witnesses (Stages 260, 703, 711, 754, 832, 1028)

Author: Shehzad Ahmed. Status: PARTIAL. Counts unchanged 0 closed-conditional /
2 NEGATIVE-bounded / 10 PARTIAL; no label upgraded, no publish. Standalone
modules `formal/Witness260.lean`, `formal/Witness703_711_754.lean`,
`formal/Witness832.lean`, `formal/Witness1028.lean`. Honest limits below are
part of the record and are not discharged by these witnesses.

# Lane — Capstone witnesses (260, 832, 1028, 703, 711, 754) + deprecation prep (items 3–5)

Date: 2026-12-18 (Asia/Dhaka). Draft only: no repo files edited, no
commit/push/merge/publish. Residual counts unchanged: **0 closed-conditional /
2 NEGATIVE-bounded / 10 PARTIAL**. No label upgraded — a witness+NEGATIVE pair
shows a headline is non-vacuous and hypothesis-sensitive in one concrete
model; it does not discharge supplied parameters in general.

Context: prior lane (`connect-gaps250-1099/REPORT.md`) found only 34/840
mapped stages in 250–1099 with both witness and NEGATIVE, and deliberately
did not fake the six capstones whose headlines take supplied structures.
This lane constructs the supplied objects concretely for all six.

Compile gate: `connect-capstones/check.sh` (Lean 4.35.0, prebuilt oleans,
lock-serialised), 0 errors / 0 warnings / no sorry, `#print axioms` ⊆
{propext, Classical.choice, Quot.sound} on every witness/NEGATIVE.
Caveat as before: local oleans may predate repo head; headline
names/signatures were read from current `repo-feature` source, and whole-
module source compilation / CI remains the integrating lane's verdict.

## Per-stage verdicts

### Stage 1028 — EndToEnd.productive_ownership — WITNESSED (`Witness1028.lean`, PASS)
- Witness: two-type economy `μ=![1,1], φ=![1,2], m=![0,1], κ=![1,2], i0=0,
  A=2, α=1/2, δ=1/4, s=1/2, lam=1/2, g=0, K0=1, x0=![1/2,1/2]`. Every one
  of the 19 `Valid` fields proved by computation; `lam<1`; non-degeneracy
  (`κ 0<κ 1`, `0<m 1`, `m i0=0`) stated in the existence claim alongside the
  full ten-component conclusion, obtained by applying
  `EndToEnd.productive_ownership`.
- NEGATIVE (drops `hK0`): same economy, `K0=0`, all other `Valid` fields and
  `lam<1` retained (transported from the witness `Valid` proof);
  `UniqueEquilibrium` is false because `InfEq.K_pos` forbids an equilibrium
  starting at `K 0 = 0`.
- Honest limit: this does not endogenise `s`, `κ`, `m` — Stage 1028's own
  PARTIAL scope is untouched.

### Stage 832 — UnifiedConstitution.unified_constitution — WITNESSED (`Witness832.lean`, PASS)
- Witness: `H=Fin 2, δ=![1/2,3/4], wv=![4,4], yo=![1/4,1/4], al=σ/4, be=σ/2,
  πp=1/2, wf=B=k=1, g=1, A=2, c=1, δs=1/4, ι=Fin 2, cp=![1,1], v=![3,2],
  Eg=1, z=![1,0], δb=1, K0=2, Q=2, δt≡1/2, Lmax=T=1`. All ~25 hypotheses
  discharged from the definitions: `S δ wv yo 1 = 7/6 + 11/7` (proved as
  `S_one`), `dmin δ = 1/2` (`dmin_wit`, via `dmin_le`/`dmin_mem`),
  `D 1 2 1 = 1/2`, `val (1/4) (1/2) = 2/3 ≤ S`, `flg … 1 = 0`,
  `value v z = 3 > δb`, `Q = 2 ≤ (3-1)·2`, `Lmax = 1 < S`. Full conclusion
  (optimal allocation, least foreign share, evidence optimum, return fixed
  point, tranche, energy state, constitution, shock shortfall) by applying
  the headline; conclusion restated with the concrete numbers substituted
  through the headline's `let`s.
- NEGATIVE (drops `hQz`): same primitives, `Q=100`. Least-share conclusion
  impossible: feasible allocations have value `y ≤ 3` (capacities 1, budget
  1, values `![3,2]`), so `M=(y-1)·2 ≤ 4`, but `β∈[0,1]`, `β·M=100`
  forces `M ≥ 100`.

### Stage 260 — ArrowDebreu.Economy.equilibrium_exists — WITNESSED (`Witness260.lean`, PASS)
- Witness: two households, two goods; distinct linear tastes
  `U i x = x 0 + (i+1)·x 1` (continuity by `continuity`; quasiconcavity =
  convex upper level sets, proved from linearity), endowments
  `ω i s = i+s+1`, shares `θ=![1/2,1/2]`, production set
  `convexHull ℝ {0, ![1,-1]}` (compact via `Set.Finite.isCompact_convexHull`,
  convex, contains inaction and the conversion plan), `M=4`. Every
  `Economy` field constructed; non-degeneracy (`U 0 ![0,1]=1 ≠ 2=U 1 ![0,1]`,
  `ω 0 0=1`, `ω 1 1=3`, `![1,-1]∈Y`) stated with the full conclusion
  (simplex price, profit-max plan, utility-max bundles in budget sets,
  clearing with free disposal) by applying `equilibrium_exists`.
- NEGATIVE (drops `Y_compact`): same primitives, `Y=Set.univ` (still convex,
  still contains inaction). Conclusion false: some good has positive price
  at any simplex price, profit is unbounded, no plan maximises it.
- Honest limit: consumption box `[0,M]^S` retained, as in the stage doc;
  witness does not remove it.

### Stages 703 / 711 / 754 — master-loop path headlines — WITNESSED (`Witness703_711_754.lean`, PASS)
- Shared data: two states, two households (beliefs `π h s = 2/3` if `h=s`
  else `1/3`, saving rates `β=![1,2]`), singleton project menu (`J=Fin 1`,
  `Av=univ` — stated honestly; states/households/payoffs are not
  degenerate), payoff `R s j = s+1`, failure in state 1, `dS=lr=1/2`,
  pooling `lam=Lam=1/2`, alternating realised states, admissible `p0`
  (savings `h+1`, holdings 1, reserve 1, values 2).
- 703 `MasterLoop.mpath_exists_unique` and 711
  `NetMaster.nmpath_exists_unique`: the supplied `FullCycle.Setup` is
  obtained from `FullCycle.setup_exists` applied to the concrete
  `EndogenousCycle.Economy` (all 17 economy fields constructed;
  injectivity `hinj` proved from state-0 payoff `=1`), so covering, payoff
  and injectivity fields are discharged by that theorem, with its
  specification (`setup703_spec`: `E`, claims identity, `z=1/2`, `τ>0`,
  `B=2R`) recorded. Hypotheses (`hd1, hl0, hl1, hr0, hr1, hp0`) and the
  unique admissible path conclusion stated together.
- 754 `ReserveMaster.rpath_exists_unique`: `RSetup` constructed field by
  field (11 fields); `hAv`, `hy`, `hβ`, `hd1`, `hr0`, `hr1`, `hp0` and the
  unique admissible path conclusion together.
- NEGATIVEs (drop `hp0`): initial savings `-1`, all other hypotheses
  retained; no admissible path can start there (`MOk`/`ROk` require
  positive savings at date 0), so each headline conclusion is false.
- Honest limits: singleton menu means menu-selection/endogenous-availability
  content of 703/711/754 is not exercised by this witness (the headlines'
  `Av` is constant `univ`); a two-project witness would need the
  `↥(Av X)`-subtype injectivity argument in 2×2 form. The supplied-setup
  family `P` is constant in `(X, ξ, m)` — the headlines allow dependence,
  the witness does not exhibit it.

## Compile evidence

| file | stages | result |
|---|---|---|
| `Witness1028.lean` | 1028 | PASS, 0 errors / 0 warnings, axioms standard (log `compile1028.log`) |
| `Witness832.lean` | 832 | PASS, 0 errors / 0 warnings, axioms standard (log `compile832.log`) |
| `Witness260.lean` | 260 | PASS, 0 errors / 0 warnings, axioms standard (log `compile260.log`; relaunch 2026-12-18 after one 900s lock-timeout, fixes: `hc` for linarith, explicit `Set (Fin 2 → ℝ)` / `(𝕜 := ℝ)` annotations, `push_neg` → `push Not`) |
| `Witness703_711_754.lean` | 703/711/754 | PASS, 0 errors / 0 warnings, axioms standard on all six witness/NEGATIVE declarations (log `compile703.log`; relaunch fixes: `(Finset.univ : Finset (Fin 1))` annotations, typed `Lam` binders in 711 statement, removed 3 unused simp args) |

No `sorry`/`admit` in any file; every witness proof term invokes its
headline theorem by name (composition/hollow check), and every NEGATIVE
negates the headline conclusion shape under one named dropped hypothesis.

## Effect if integrated (mechanical recount terms)

These six stages were all in the "neither" class. Landing witness+NEGATIVE
pairs for them (as new declarations in their modules, or a witness module
per stage) moves both-count 34 → 40 of 840 mapped in 250–1099 before the
gaps lane's 28 patches, 62 → 68 after them; neither 758 → 752 (730 → 724
after gaps batch). Integration still needs manifest/axiom-audit
regeneration, stage-doc updates, full build + CI in the integrating lane.
Suggested landing: append each pair inside the stage module's namespace
(260: `ArrowDebreu`, 832: `UnifiedConstitution`, 1028: `EndToEnd`,
703: `MasterLoop`, 711: `NetMaster`, 754: `ReserveMaster`) with the concrete
objects as `private` defs or in a `Witness` section, keeping the
`#print axioms` lines; the 703/711 shared data should land once (703) and be
imported by 711/754 to avoid a new duplicate.

## Deprecation prep (items 3–5)

`DEPRECATION_EXECUTION_PLAN.md` in this directory: exact file/line patch
plan with re-scanned direct/transitive cones and candidate use sites
(`deprecation_scan.py` / `deprecation_scan.json`). Headlines: rename
`PhysicalViabilityCharacterisation.viabilitySlack` (0/0 cone) and scalar
`ESCIntegratedSettlementEquilibrium.claimOf` (2/2, no importer use sites)
first; `FiniteHorizonEndogenousExistence.ViableForever → KernelViableForever`
(11/11, 3 files); `ForwardFormation.Admits → FormationAdmits` (3/8);
`Claim`×4/`settle`×6 qualify-don't-rename (341–520 cones); recognition
instantiation is additive-only (no concrete `adm` call site exists — only
universally quantified `adm` in `ComputeSettlementReplayConsistency` and an
alias in `EvidenceSafety`); `Settlement := Obligation` abbrev is 1-file
source-compatible (0 `Settlement.(mk|payer|…)` hits corpus-wide), bundle
with next EscPrimitives-cone (16/527) re-harvest. Plan only — integration
lane owns repo edits, authorisation and gates as usual.

Sanity-check on relaunch (2026-12-18, vs `connect-duplicates` §4 items 3–5):
plan covers every item-3 rename (V2/V3/R2/S4 `Claim`+`claimOf`, plus `settle`×6),
item 4 (no concrete `adm` call site exists; additive bridge + forward rule) and
item 5 (`Settlement` abbrev, 0 `Settlement.(mk|payer|…)` hits re-verified).
Caveat: candidate use sites were counted only among *direct* importers, but Lean
names are usable via transitive imports — re-grep found extra qualified use
sites the patch file-counts miss: `ForwardFormation.Admits` in `LaterAssembly`,
`LaterClose`, `LaterJoint` (not ≤2 files), and
`ComputeEquilibriumViability.viabilitySlack` in `Entrenchment` (3b list). Any
rename patch must re-scan all mentioning files (qualified + opened) before
claiming its file count, or deprecated-alias warnings will break the
0-warnings gate at those sites. Also 3b is marked optional in the plan, so
following the suggested order does not by itself give both `viabilitySlack`s
distinct names. Definition line numbers and cones for items 3–5 re-verified
against current `repo-feature` source; counts unchanged 0/2/10.
