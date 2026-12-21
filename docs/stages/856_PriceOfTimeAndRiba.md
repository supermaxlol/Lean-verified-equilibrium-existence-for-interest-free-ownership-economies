# Stage 856 — PriceOfTimeAndRiba (price of time without ribā: Theorems A–D and incomplete equity-only markets)

Status: **PARTIAL**. Theorem A is largely definitional. Theorem B is an identity at supplied shadow weights and one later date. Salam efficiency is one concrete economy. The Arrow Debreu equivalence is a budget identity at supplied prices.

File: [`formal/PriceOfTimeAndRiba.lean`](../../formal/PriceOfTimeAndRiba.lean) (9 audited declarations; imports OwnershipLiquidityEfficiency, RiskSharingContracts, CRRAOwnershipLimit, PriceSeparation). Status: **not compiled in this backfill round** — no local compile was run and no CI verdict is in evidence here; qualified `#print axioms` lines are present for the audited declarations, but their audit output is not in evidence.

## Why this stage

A classical objection to interest-free general-equilibrium models (Fisher 1930; Sraffa 1932; Keynes 1936; Arrow–Debreu 1954; El-Gamal 2006) holds that every multi-date economy contains an intertemporal price of time. At the same time, Islamic jurisprudence explicitly permits a time differential in trade of real goods (IIFA Res. 51 (2/6) 1990 and Res. 64 (2/7) 1992) while prohibiting *ribā* — predetermined, state-independent increments of money over money — and the Islamic-economics literature (Zarqa 1983; Khan 1986; Mirakhor 1993) proposed grounding intertemporal valuation in real ownership returns rather than an exogenous lending rate.

Stage 856 formalises all four core mathematical propositions (Theorems A–D) inside the machine-checked general-equilibrium chain, and explicitly closes the no-bond / no-short-sale scope on `CRRAOwnershipLimit`.

## Proved

- **Theorem A — No *ribā* contract in equilibrium (`no_riba_contract_in_equilibrium`)**:
  Defines `IsRiba q pay` formally as a claim priced at `q` promising a fixed, state-independent monetary payout `F > q` across all realised revenue profiles `X`, and `IsUnbackedRiba s q pay` as an unbacked default-free claim promising fixed `F > q` on every operating date `d ∈ s`. Proves that:
  1. no proportional equity share `X ↦ s * X d` (`0 ≤ q`) is a *ribā* contract;
  2. no active fund dividend rule `rev ↦ h * (∑ j, α j * rev j + netRes)` (`0 < h`, `0 < α j₀`) is state-independent *ribā*;
  3. no unbacked default-free risk-sharing contract (`IsDefaultFree`) on any nonempty operating-date set can be *ribā*; and
  4. every Stage 852 liquid integrated ownership equilibrium (and hence every Stage 846 equilibrium with `s = 0`) holds zero short/debt positions (`h ≥ 0`, `s ≥ 0`) and zero *ribā* equity contracts.
- **Theorem B — The price of time equals real ownership return (`price_of_time_from_ownership_return`)**:
  Formalises Zarqa (1983) / Mirakhor (1993): in any spanning liquid ownership equilibrium (`E.laterDates = {d₁}`, `v j = lw d₁ * vd p d₁ (y j) > 0`), the gross equity return `vd p d₁ (y j) / v j` equals `1 / lw d₁` (net own-rate `1 / lw d₁ - 1`), and every active enterprise calling capital satisfies `(ret - 1) * callV = val p (y j)` with `1 ≤ ret`, with zero exogenous interest-rate parameter in `OwnershipEconomy`. Instantiated explicitly on `liquidEffEconomy`, where `lw true = 1/9` and equity return equals `9 = 1 / (1/9)`.
- **Theorem C — No unique implied risk-free rate in incomplete equity-only markets**:
  1. *General incomplete-market open interval (`no_unique_implied_riskfree_rate`):* given any finite-state asset market `(R : S → J → ℝ)` priced by a strictly positive state-price vector `π₀ > 0` (`∀ j, ∑ s, π₀ s * R s j = p j`) in which the constant riskless payoff `1` lies outside the marketed span (`¬ ∃ w, ∀ s, ∑ j, w j * R s j = 1`), Hahn–Banach separation constructs a strictly positive perturbation band producing a **non-degenerate open interval** `(1 / (D₀ + δ) - 1, 1 / (D₀ - δ) - 1)` of equilibrium-consistent implied risk-free rates.
  2. *Explicit no-bond, no-short-sale CRRA equilibrium (`no_bond_no_short_crra_equilibrium`):* wraps Stage 189 (`CRRAOwnershipLimit`) with explicit hypotheses `¬ ∃ w, ∀ s, ∑ j, w j * R s j = 1` (no riskless bond and no synthetic riskless payoff) and exact non-negative holdings `∀ i j, 0 ≤ a i j` (no shorting), proving existence of an uncapped exact-clearing equilibrium whose interior holders induce a non-degenerate open interval of equilibrium-consistent implied riskless rates.
  3. *Concrete disagreeing-shadow-rate CRRA witness (`household_shadow_rates_strictly_differ`):* constructs an explicit 2-household, 2-state, 1-risky-asset (`R = (1, 2)`, `1 ∉ span{R}`, `a ≥ 0`) global CRRA equilibrium `(q = 1, c = 1, a = 1)` in which both households price the risky asset identically (`q = 1`) yet hold strictly distinct personal shadow risk-free rates (`1/5 = 20%` vs `1/2 = 50%`).
- **Theorem D — Prepaid physical-goods forward delivery (*salam*) restores efficiency, with explicit El-Gamal (2006) equivalence boundary**:
  1. *Efficiency restoration (`salam_restores_efficiency`):* adding physically backed prepaid *salam* delivery contracts (100% delivery-backed `0 ≤ ω i (true, ()) + qSal i`, zero money-for-money loan) to Stage 847's exact inefficient economy `ineffEconomy` yields a globally Pareto-efficient equilibrium achieving aggregate welfare `72`, strictly exceeding the `< 72` bound proved for every date-by-date equilibrium of `ineffEconomy`.
  2. *El-Gamal (2006) equivalence boundary (`salam_arrow_debreu_equivalence`):* proves that complete *salam* forward-delivery markets across all goods and later dates at prepaid prices `p_sal d g = lw d * p (d, g)` generate the **exact same** budget set as the single Arrow–Debreu lifetime budget `∑ d, lw d * vd p d x ≤ ∑ d, lw d * vd p d ω`.

## Not claimed

- That intertemporal ownership economies lack an intertemporal price of time: Theorem B explicitly derives the own-rate of time value from real production and patience, and Theorem D proves that complete *salam* markets reproduce the exact Arrow–Debreu lifetime budget set (differing in contractual form — goods-backed delivery vs. money-for-money loan — not by eliminating discounting).
- That formal mathematical theorems substitute for independent legal, regulatory, or Shariah review.

## Witness and NEGATIVE (backfill)

No concrete witness/NEGATIVE backfill pair and no separate `Witness856` module were present, so both were added; the PARTIAL label above is aligned with the formal header and is not upgraded. `salam_arrow_debreu_equivalence_witness` applies `salam_arrow_debreu_equivalence` by name with `D = Bool`, `G = Unit`, `d₀ = false`, unit prices, discount weights `lw false = 1`, `lw true = 1 / 2`, endowment `ω = 2` at both dates and consumption `x = (3, 0)`, exporting the full *salam*/Arrow–Debreu budget equivalence for that plan. `salam_arrow_debreu_equivalence_negative_drop_hlw0` is the same two-date model with the named hypothesis `hlw0 : lw d₀ = 1` dropped (`lw false = 2`, all weights still positive): the *salam* side holds with delivery `q_sal = -2` but the lifetime budget side reads `6 ≤ 5`, so the equivalence fails without `hlw0`.
