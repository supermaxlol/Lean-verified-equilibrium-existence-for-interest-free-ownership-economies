# Stage 795 — ForwardFormation (forward-looking formation (infinite-horizon fixed point))

Status: PARTIAL

File: [`formal/ForwardFormation.lean`](../../formal/ForwardFormation.lean) (11). Status: **compiled** (fresh build of the release in CI: 0 errors, 11 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx).

## What it closes

794 left one item open: buyers at formation price only the cycle's date-1 savings, not later reserve income and
dividends. Here a formation unit also carries the claim to every later per-unit payout of the cycle. Its value at
date 1 in state `s` is `V s`, the discounted sum of those payouts. Buyers value a unit by date-1 output plus
`V s`. Their holdings in turn determine the cycle that follows, and so the payouts that `V` prices. That map is
`C : holdings → continuation value`.

A forward-looking equilibrium (`Forward`) is `(V, q, a)` such that:
- `(q, a)` is 399's voluntary formation equilibrium when a unit pays `output + V`;
- `C a = V`: the value buyers priced is the value the cycle pays, given the holdings they chose.

## Proved

- **(i) Continuity.** `demand_jcont`: CRRA demand is jointly continuous in the continuation value and the price.
  `price_cont`: the clearing price is continuous in the continuation value. `hold_cont`: every buyer's holdings
  are continuous in the continuation value.
- **(ii) Existence.** `forward_exists`: a forward-looking equilibrium exists when three conditions hold.
  - Every continuation value in the box `[0, M]^S` admits formation (399's cost-demand condition, `FormationAdmits`).
  - `C` is continuous.
  - `C` maps nonnegative holdings into the box.

  The proof applies Brouwer (the accepted `FixedPointTheorems.brouwer`) to `V ↦ C(holdings(V))`.
- **(iii) Infinite horizon.**
  - Suppose the cycle pays per unit `d t a s ∈ [0, D]` at date `t`, and each date's payout is continuous in
    holdings. Then the present value `pv = Σ_t βᵗ d t a s` (`0 ≤ β < 1`) lies in `[0, D/(1 − β)]` (`pv_mem`) and
    is continuous in holdings (`pv_continuous`, via uniform convergence).
  - So `forward_exists_stream` holds: buyers price the whole discounted stream, and an equilibrium exists with no
    other assumption on `C`.
- **(iv) Uniqueness.**
  - `forward_formation_unique`: given `V`, price and holdings are unique.
  - `forward_value_fixed`: every forward-looking equilibrium is the fixed point `V = C(holdings(V))` with 399's
    price and holdings.
  - `forward_unique`: if `V ↦ C(holdings(V))` is a contraction, the whole equilibrium is unique.
- **(v) Pro-rata claims.** `forward_prorata`: suppose the per-unit payout depends on holdings only through their
  total (`C a = c(Σ a)`). Then:
  - `V` is pinned at `c(supply)`;
  - an equilibrium exists iff 399's cost-demand condition holds at that value;
  - it is unique.

  No fixed-point theorem is needed.
- `lift_future`: in the forward economy a buyer's planned date-1 wealth is `income + a · (output + V)`.

## Not claimed here

- Here the map `C`, or the stream `d`, is a supplied primitive with stated properties. It is derived from the 788
  step later: the first date in 797, every later date in 799–800 (`LaterJoint.later_joint` for the fund-payout
  stream, `LaterClose.unit_forward` for a one-unit issue claim).
- Existence needs cost-demand at every `V` in the box, not only at `V = 0`. CRRA demand need not rise with the
  payoff when `γ > 1`, so the condition at `V = 0` does not imply it at other values.
- Uniqueness of the full equilibrium needs the contraction hypothesis. Without it only existence is proved.

## Backfill witness and NEGATIVE

- `witness_795`: `pv_mem` by name at discount `1/2` with unit payout stream, and the
  existence-iff component of headline `forward_prorata` by name on a concrete plan (capacity
  `10`, cost/buffer/outside `1`) and one-buyer, one-state economy (income/output `1`), box
  bound `1`, constant pro-rata claim `1/2`.
- `negative_795_drop_payout_bound`: same discount/bound/holdings, payout stream constantly
  `2`, dropping `pv_mem`'s named hypothesis `hd` (bound `d t a s ≤ D = 1`); present value
  `4` lies outside the box bound `2`.
- Qualified `#print axioms` lines for both declarations were added.
- Label alignment: **mismatch flagged** — this note says PARTIAL, but the formal header carries
  no Status label to align it to, so the note label is retained only as flagged, not as
  header-confirmed.
- Verification honesty: these backfill additions are **not compiled** (no local build run for
  them) and their axiom audits are **not in evidence**; the compiled/audited counts above
  predate the additions and do not cover them. CI is the verdict.
