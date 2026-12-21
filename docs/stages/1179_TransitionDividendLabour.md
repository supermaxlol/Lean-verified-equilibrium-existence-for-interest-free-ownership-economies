# Stage 1179 — Chosen labour along the transition

Module: `formal/TransitionDividendLabour.lean`
Namespace: `TransitionDividendLabour`
Status: **PARTIAL**

Stage 1107 put dividend income inside the hours decision only at the
stationary state, and Stages 1174–1176 cleared with labour fixed at
`L = 1`. This stage dates the hours decision: dividend income
`m i t = ρ t * (x t i * K t) / μ i` from the dated share of the dated
capital stock at the dated net return, hours
`ℓ i t = lopt (w t) (m i t) (φ i)`, aggregate labour the mass-weighted
sum. Labour is a derived path, not a constant.

**Supplied:** wage path `w`, net-return path `ρ`, capital path `K`,
share path `x` (Stages 1181–1182 endogenise it), masses `μ`, leisure
weights `φ`. **Derived:** dividend income, hours by type and date,
aggregate labour path, dated clearing labour level.

## Results

- `dividend`, `hours`, `labourAgg`: dated dividend income from shares,
  dated chosen hours, aggregate labour.
- `hours_path`: hours are chosen hours on dividend income at every date,
  lie in `[0, 1)`, aggregate clears as the weighted sum, between zero
  and total mass.
- `labour_transition_exists`: at every date, dividend income in Stage
  1107's coefficient form `θ i t * L` admits exactly one positive
  clearing labour level (Stage 1107 `labour_fixed` dated, named
  arguments supplied). The wage is the dated price; requiring
  `w t = wageC … (L t) …` at the clearing level date by date is the
  joint fixed point of Stage 1184, not claimed here.
- `dividend_income_effect`: dividend income rises in the ownership
  share; hours fall weakly in dividend income at the same wage (Stage
  1003 `lopt_antitone_income` dated). Owners work less at the same wage.
- `stationary_recovers_A1`: constant paths recover the stationary
  tuple's hours and aggregate labour and Stage A1's resource identity
  `∑ μ (m + wℓ) + δK = output A α K L`; with compute present the factor
  split net of the compute bill is the share `1 - γ` of
  compute-augmented output (Stage 1167 `factor_shares`). Note Stage A1's
  identity itself has no compute share — its output is the
  two-factor `output` — so the `γ` split is stated as the separate
  compute-augmented conjunct rather than inserted into A1's identity.
- `idle_corner_path`: Stage A2's idle condition dated —
  `ℓ i t = 0 ↔ w t ≤ φ i * m i t` — with aggregate labour strictly
  positive while some type is interior.
- `compute_raises_wage_path`: deeper compute raises the dated wage at
  given capital and labour (Stage 1174 `compute_raises_wage`).
- `fixed_labour_overstates` (NEGATIVE): if every type is at the idle
  corner, chosen aggregate labour and output at chosen labour are zero,
  while fixed `L = 1` reports labour one and strictly positive output.
  The overstatement is the full unit of labour and the whole
  fixed-labour output; clearing at fixed `L` need not be
  household-optimal.
- `labour_transition_exists_witness`: the dated clearing result
  applied by name for a single type (`Fin 1`), unit mass and leisure
  weight, constant unit wage, zero dividend coefficient, date `0`.
  (No theorem in this stage is tagged headline in the header or this
  note; `labour_transition_exists` is the existence result witnessed.)
- `labour_transition_exists_negative_zero_mass` (NEGATIVE): dropping
  `hμ : ∀ i, 0 < μ i` to zero mass (other hypotheses retained) makes
  supplied labour identically zero, so no positive clearing level
  exists.

## Verification

The witness/NEGATIVE pair above was added in a backfill round that
did not compile locally; CI is the verdict for it. The module carries
12 qualified `#print axioms` lines (3 definitions and 7 pre-existing
theorems plus the added pair); manifest and axiom-log entries follow
CI confirmation.

## Built on

Stage 1107 (`supply`, `labour_fixed`), Stage 1106 (`hoursAt`,
`constant_plan_optimal`), Stage A1 (`hoursAt_eq`,
`equilibrium_exists_unique`, `household_optimal`, `resources`), Stage A2
(`idle_type_possible`, `no_wage_only_type`), Stage 1174 (`JointClearing`,
`compute_raises_wage`), Stage 1167 (`Y`, `wageC`, `rentC`,
`factor_shares`, `output_pos`), Stage 1003 (`lopt`, `lopt_mem`,
`lopt_corner`, `lopt_antitone_income`, `works_iff`). All citations with
section-implicit parameters supply named arguments explicitly.

## Not claimed

Joint solution of the wage, return, capital and share paths; wage
consistency `w t = wageC` at clearing labour date by date (Stage 1184);
endogenous shares (Stages 1181–1182); worker saving feedback (Stage
1180). Any number about a real economy.
