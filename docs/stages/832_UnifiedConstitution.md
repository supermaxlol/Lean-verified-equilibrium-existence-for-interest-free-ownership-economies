# Stage 832 — UnifiedConstitution (830 and 831 in one theorem, with the cash yield and the foreign share derived)

Status: PROVED

File: [`formal/UnifiedConstitution.lean`](../../formal/UnifiedConstitution.lean) (1 theorem; imports JointConstitution, EnergyConstitution). Status: **compiled** (fresh build of the release in CI: 0 errors, 0 warnings, 1 audited declaration using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx)

## Setting

831 took the energy project's cash yield `y`, the foreign share `β` and the members' contributions `S` as given, and
830 did not contain the energy project. Here they are one model.

## Proved

**`unified_constitution`.** From the primitives listed below there is an energy allocation `x`, a test `σ*` and a
return `R*` such that:

1. `x` is feasible and no feasible allocation is worth more (815); the cash yield per unit of capacity is its value
   `y = value(x)`;
2. the foreign share `β* = Q/M`, with `M = (y − δ̄)K₀` the guaranteed payout, lies in `[0, 1]`, gives the investor
   exactly `Q`, and is the least share that gives at least `Q` (813);
3. false claims do not pay at `σ*`, and `σ*` gives the largest evidence inflow among such tests (824);
4. the return solves `(R* − 1) S(R*) = n` with `n` the evidence inflow plus the guaranteed home energy dividend
   `D_f = (1 − β*) M`, and each member's contribution is optimal at `R*` (827);
5. the tranche price lies between the seller's valuation and `S(R*)`, and every member gains from the purchase (825);
6. on every depreciation path below `δ̄`, capacity never falls below `K₀` and the home dividend never below `D_f`
   (812, 831);
7. the constitution has fund `I + T` and capacity `Lmax`, pays every claims path in `[0, Lmax]` in full at every
   date, no covering capacity pays more, members receive at least `I − Lmax` at every date, and the investor's claim
   never exceeds revenue (806, 829, 831).

## Primitives (stated, not derived)

Endowments, patiences and other income of households; production `g, A, c` and the seller's patience; the evidence
technology and the claim parameters; the capacities and per-unit values of the energy uses and the energy budget;
the depreciation bound `δ̄` and starting capacity `K₀`; the investor's required receipt `Q`; the claims bound `Lmax`,
a reserve `T > 0`, the every-path payment criterion (829).

## Not claimed

- Uniqueness of `x`, `σ*` or `R*`; welfare optimality of `σ*` when members have other income (830).
- Per-unit values of energy uses are given (no price formation); no market clearing across funds; no transition
  between steady states.
- No model derives its primitives; nothing here shows that the arrangement works as a real institution.

Capstone witness/NEGATIVE pair: `formal/Witness832.lean`; see `docs/connect-bridges/CAPSTONE_WITNESSES.md`. PARTIAL; counts unchanged 0 / 2 / 10; no label upgraded.
