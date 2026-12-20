# Stage 846 — IntegratedOwnershipEconomy (simultaneous equilibrium of voluntary contributions, funds, reserves, and evidence)

Status: PROVED (the formal header carries no explicit status label — mismatch flagged; the label is retained as the header makes no PARTIAL/OPEN claim, and no label is upgraded).

File: [`formal/IntegratedOwnershipEconomy.lean`](../../formal/IntegratedOwnershipEconomy.lean) (7 audited declarations; imports ProductiveOwnershipGE, ClaimsIncentive). Status: **not compiled in this backfill round** — no local compile was run and no CI verdict is in evidence here; qualified `#print axioms` lines are present for the audited declarations, but their audit output is not in evidence.

## Why this stage

Stages 840 and 841 placed enterprises and the energy fund inside a sequential economy with date-by-date budgets,
but ownership shares were fixed, capital calls were funded pro rata rather than voluntarily, and neither physical
claims reserves nor evidence-determined payouts were part of the equilibrium. Here one simultaneous Kakutani
fixed-point equilibrium couples all six mechanisms under a single endogenous price system `(p, v)`, where `p (d, g)`
is the spot price of good `g` at date-event `d` and `v j` is the date-`d₀` acquisition price of enterprise `j`'s
ownership.

## Proved

- **`OwnershipEconomy.integrated_bounded`, `OwnershipEconomy.integrated_ownership_equilibrium`**: under a single
  endogenous `(p, v) ∈ PFin D G J E.d₀`, there exist household consumption paths `x i ≥ 0`, voluntary fund
  subscriptions `h i ≥ 0`, enterprise plans `y j ∈ Y j`, and fund choices `u f = (α f, r f, σ f)` such that:
  1. every household maximises `U i` jointly over unbounded consumption `x i` and voluntary fund holdings `h i`
     subject to a separate budget at every date `d ∈ D` (no borrowing, no forward sales, no fixed-interest claims);
  2. every enterprise maximises total value `val p (y j)` at `p`, with non-negative operating-date revenues
     `vd p d (y j) ≥ 0` at every `d ≠ d₀` under operating-date shutdown (`Y_op`), and satisfies the Stage 832/841
     return equation `(R_j − 1) S_j = n_j` with `R_j ≥ 1` whenever it calls capital;
  3. every fund chooses unit enterprise-ownership shares `α f`, physical claims reserves `r f`, and evidence test
     strictness `σ f ∈ [0, 1]`, financing total acquisition `A f j = H f * α f j` and reserves `R f d g = H f * r f d g`
     with exact equality from total voluntary household contributions `B f = ∑ i, b i f`;
  4. physical reserves purchased at `d₀` and released at `d ≠ d₀` clear in the goods markets and cover all
     evidence-certified honest claims and false-claim leakage at `p`, keeping owner dividends non-negative;
  5. false claims are unprofitable (`ClaimsIncentive.gain ≤ 0`) at `p`, accepted honest claims enter claimants'
     date-`d` budgets, and residual dividends enter contributors' date-`d` budgets pro rata;
  6. all date-`d₀` goods, enterprise ownership shares (`∑ f, A f j ≤ 1`), and later-date goods clear simultaneously,
     and every household is strictly solvent at every date.
- **`fundSet_Y_op`, `integrated_energy_ownership_equilibrium`**: instantiates an enterprise as the Stage 815
  energy-to-compute fund (`fundSet`), deriving its optimal energy allocation at equilibrium prices jointly with
  households, competing funds, reserves, and evidence.
- **`strict_monotone_clearing`**: under strictly monotone utility, every goods price is strictly positive, every
  household exhausts every date budget, date-`d₀` goods clear with exact equality, enterprise ownership satisfies
  complementary slackness `v j * (1 − ∑ f, A f j) = 0`, and later-date goods clear with exact equality whenever
  enterprise ownership clears and false-claim leakage is zero.
- **`active_economy_witness`**: a concrete 2-household, 2-date CARA economy proved to have strictly positive
  voluntary contributions (`H = 2/3`, `B > 0`), 100% enterprise ownership acquired at `v > 0`, a strictly positive
  physical reserve (`R = 1/3`), strictly positive certified honest claims (`1/6`), strict incentive compatibility
  against false claims (`gain < 0`), and exact clearing in every goods and ownership market.

## Not derived

- Household preferences `U`, endowments `ω`, initial founding shares `θ₀`, technologies `Y`, fund unit scale `K`,
  evidence error curves `αe, βe`, real claim/stake baskets `Lhon, Lfal, Kstk`, claim incidence `γ`, and
  enterprise/fund objectives are supplied primitives.
- Uniqueness, stability, convergence of price adjustment, Pareto efficiency of the sequential equilibrium, and
  an infinite horizon are not claimed here (see Stages 847–848 for their boundaries and extensions).

## Witness and NEGATIVE (backfill)

A concrete witness was already present in the formal file (`active_economy_witness`, above) and there is no separate `Witness846` module, but no NEGATIVE was present, so the missing NEGATIVE was added. `strict_monotone_clearing_NEGATIVE` drops the single named hypothesis `hmono` (strict monotonicity of utility) of `strict_monotone_clearing`: in `constUtilityWitnessEconomy` (the witness economy with constant utility, so `hmono` fails) at prices `zeroSpotPricePv` (zero date-`false` goods price, unit date-`true` and ownership prices), with zero consumption, holdings, production and fund plan, every remaining hypothesis (`hpv`, `_hy_op`, `hx`, `hc0G`, `hc0J`, `hcD`) holds, but strict positivity of every goods price fails at `(false, ())`.
