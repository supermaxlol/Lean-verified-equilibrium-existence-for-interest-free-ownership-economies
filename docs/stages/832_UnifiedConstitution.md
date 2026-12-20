# Stage 832 — UnifiedConstitution (830 and 831 in one theorem, with the cash yield and the foreign share derived)

Status: PROVED (the formal header carries no explicit status label — mismatch flagged; the label is retained as the header makes no PARTIAL/OPEN claim, and no label is upgraded. The separate capstone witness module referenced below is labelled PARTIAL; that mismatch is flagged, not resolved by upgrading either label)

File: [`formal/UnifiedConstitution.lean`](../../formal/UnifiedConstitution.lean) (3 theorems; imports JointConstitution, EnergyConstitution). Status: **not compiled in this backfill round** — no local compile was run and no CI verdict is in evidence here; qualified `#print axioms` lines are present for all declarations, but their audit output is not in evidence.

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

## Witness and NEGATIVE (backfill)

The formal file itself carried no witness/NEGATIVE pair (the pair above lives in the separate `formal/Witness832.lean` module), so an in-file pair was added at the same concrete primitives. `unified_constitution_witness` applies `unified_constitution` by name at two households (patiences `![1 / 2, 3 / 4]`, wealth `![4, 4]`, other income `![1 / 4, 1 / 4]`), evidence functions `σ / 4` and `σ / 2`, production `g = 1`, `A = 2`, `c = 1`, seller patience `1 / 4`, energy capacities `![1, 1]`, values `![3, 2]`, budget `1`, reference allocation `![1, 0]`, `δb = 1`, `K0 = 2`, `Q = 2`, depreciation path constantly `1 / 2`, `Lmax = 1`, `T = 1`, discharging every named hypothesis and exporting the full headline conclusion. `unified_constitution_NEGATIVE` keeps the same primitives with `Q = 100`, dropping the single named hypothesis `hQz` (`Q ≤ (value v z - δb) * K0`); optimal energy value `y ≤ 3` forces `M = (y - 1) * 2 ≤ 4`, so no share `β ∈ [0, 1]` can satisfy `β * M = 100` and the least-share leg is false.
