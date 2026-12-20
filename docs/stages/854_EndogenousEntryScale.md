# Stage 854 — EndogenousEntryScale (endogenous enterprise entry, exit, scale, and the non-convex fixed-cost boundary)

Status: PROVED (the formal header carries no explicit status label — mismatch flagged; the label is retained as the header makes no PARTIAL/OPEN claim, and no label is upgraded)

File: [`formal/EndogenousEntryScale.lean`](../../formal/EndogenousEntryScale.lean) (10 audited declarations; imports DynamicIntegratedEconomy). Status: **not compiled in this backfill round** — no local compile was run and no CI verdict is in evidence here; qualified `#print axioms` lines are present for the audited declarations, but their audit output is not in evidence.

## Why this stage

Stage 846 (`IntegratedOwnershipEconomy`) allows arbitrary compact convex production sets `Y j` with `0 ∈ Y j`,
but did not characterise endogenous entry/exit thresholds, interior optimal investment scale, selective entry
among competing projects in equilibrium, or the non-convex fixed-cost boundary. Here we embed decreasing-returns
entry-and-scale technologies directly into Stage 846 and establish both the positive convex scale-entry theory
and the exact non-convex fixed-cost non-existence limit.

## Proved

- **Convex decreasing-returns scale technology inside Stage 846 (`scaleTech_compact`, `scaleTech_convex`,
  `scaleTech_zero`, `scaleTech_Y_op`)**:
  an enterprise chooses investment scale `t ∈ [0, T]` and date-`d₀` capital input `c ≥ a t + (b / 2) t²`
  (`a, b, T > 0`), consuming `c • kIn` at date `d₀` and delivering `t • qOut d` at each later date `d ≠ d₀`.
  `scaleTech` satisfies every Stage 846 `OwnershipEconomy` production axiom (`Y_compact`, `Y_convex`,
  `Y_zero`, `Y_call₀`, `Y_op`).
- **Exact endogenous entry/exit threshold and unique optimal scale (`scaleTech_entry_exit_opt`)**:
  at any non-negative prices `p` with positive input cost `C = ∑ g, p (d₀, g) * kIn g > 0` and operating
  revenue `R = ∑_{d ≠ d₀} ∑ g, p (d, g) * qOut d g`:
  - the enterprise **exits cleanly (`y = 0`, zero capital called, zero loss)** whenever `R ≤ a * C`;
  - the enterprise **enters at strictly positive unique optimal scale** `t* = min T ((R − a * C) / (b * C)) > 0`
    if and only if `a * C < R`, earning strictly positive net value and gross return `ret > 1` with
    `(ret − 1) * callV = val p y* > 0`.
- **Active selective-entry equilibrium witness (`selective_entry_witness`)**:
  a concrete 2-enterprise, 2-household, 2-date Stage 846 `OwnershipEconomy` (`J = Bool`) proving a full
  integrated equilibrium at one endogenous price vector `(p₀ = 1/2, v true = 1/2, v false = 0, p₁ = 1)` where:
  - enterprise `true` (viable) enters at positive scale (`y true = (-1, 4)`), attracts 100% fund ownership at
    `v true = 1/2 > 0`, and achieves gross return `ret = 8 > 1`;
  - enterprise `false` (unviable) exits cleanly (`y false = 0`, `v false = 0`, zero ownership acquired,
    zero capital called, zero default);
  - voluntary contributions (`H = 4/7`), physical reserve (`R = 1/7`), strict IC evidence, and exact clearing
    hold simultaneously.
- **Non-convex fixed-cost boundary (`fixed_cost_entry_iff`, `fixed_cost_nonexistence`)**:
  - for a discrete fixed setup cost `F > 0`, positive-scale entry strictly beats exit iff variable margin
    strictly covers the fixed cost (`F * C < (R − a * C) * T`);
  - **proved limit (`fixed_cost_nonexistence`):** in a concrete 1-household, 1-enterprise, 2-date economy
    with indivisible fixed setup cost `Y = {0, (-2, 2)}`, endowment `(4, 1)`, and smooth strictly concave
    utility `uLogE x₀ + uLogE x₁`, **no** price-taking competitive equilibrium exists at any positive prices
    `(p₀, p₁)`.

## Not claimed

- Existence of a pure price-taking competitive equilibrium under non-convex indivisible fixed setup costs
  (disproved directly by `fixed_cost_nonexistence`).

## Witness and NEGATIVE (backfill)

No concrete witness/NEGATIVE backfill pair and no separate `Witness854` module were present (`selective_entry_witness` and `fixed_cost_nonexistence` are headline results, not a backfill pair applying a headline theorem with a hypothesis-dropping NEGATIVE), so both were added. `scaleTech_entry_exit_opt_witness` applies `scaleTech_entry_exit_opt` by name with `D = Bool`, `G = Unit`, `d₀ = false`, unit input, later-date output `4`, `a = b = T = 1` and unit prices (input cost `C = 1`, operating revenue `R = 4`, optimal scale `tstar = 1`, optimal input `cstar = 3 / 2`), exporting feasibility, value maximality, the entry equivalence, the exit leg and the positive value/call/return leg. `scaleTech_entry_exit_opt_negative_drop_hT` is the same entry model (`a = b = C = 1`, `R = 4`) with the named hypothesis `hT : 0 < T` dropped (`T = -1`): the formula scale is `-1`, so the entry equivalence `0 < tstar ↔ a * C < R` fails without `hT`.
