# Stage 647: StrictRevealed

Status: PARTIAL

File: [`formal/StrictRevealed.lean`](../../formal/StrictRevealed.lean). Axiom audits: 7 qualified `#print axioms` (`StrictRevealed.U_trade`, `StrictRevealed.rational_strict`, `StrictRevealed.strict_qc`, `StrictRevealed.strict_mono`, `StrictRevealed.continuous`, `StrictRevealed.strict_mono_witness`, `StrictRevealed.strict_mono_hsl_drop_NEGATIVE`); `evidence/axioms/StrictRevealed.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 5, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

**Question (Gap D):** Stage 637 rationalised each Debreu consumer `x_k(p) = w(p)(e_k − p_k p)` with a utility that is continuous, monotone and quasi-concave. Can that utility be made STRICTLY quasi-concave, so that each choice is unique?

**Construction:** Take a flattening `h` that is
- continuous and strictly convex,
- zero at 0 and positive everywhere else,
- of slope below one,
- and compatible with the trades (★): `∑_s q_s h(x_s(p) − x_s(q)) ≤ ε²(1 − q·p)` on `P`.

Then set

`U(y) = inf_{q∈P} [ −q_k + ψ(∑_s q_s φ(y_s − x_s(q))) ]`

where `φ(t) = t − h(t)` and `ψ` is the kink with slope `1/ε` for gains and `1/W` for losses.

**Results:**
- `U_trade`: `U(x(p)) = −p_k`.
- `rational_strict`: every other bundle in the budget is strictly worse, so the choice is unique.
- `strict_qc`: `U` is strictly quasi-concave. The infimum is attained on the compact set `P`, and the score is strictly concave.
- `strict_mono`: `U` is strictly monotone.
- `continuous`: `U` is continuous.

**Not claimed:** concave utilities. The concave Afriat route can fail for infinite data.

**Overlap:** This extends 637, which gives the weak (non-strict) version, and 372 (`ContinuousMantel`). It does not duplicate either.

Limits (actual): every result assumes a `Flat` package: `ε > 0`, `W > 0`, `P ⊆ Cap` with coordinates at least `ε`, `P` compact and nonempty, `w` continuous on `P` with `ε ≤ w ≤ W`, and `h` continuous, `h 0 = 0`, positive off `0`, strictly convex, of slope below one (`hsl`), and compatible with the trades (★). Existence of such an `h` for a given continuous `w` is stage 648, not this stage; concave utilities are not claimed.

## Witness and NEGATIVE

`strict_mono_witness`: one good (`Fin 1`), `P = {![1]}`, `ε = W = 1`, `w = 1`, flattening `h t = (sqrt (1 + t^2) - 1) / 2` (all `Flat` fields checked in the proof, compatibility being `0 ≤ 0` on the singleton); `strict_mono` applied by name to `0 ≤ 1`. `strict_mono_hsl_drop_NEGATIVE`: same `P`, `ε`, `W`, `k`, `w` with `h t = t^2`, retaining every other `Flat` field but dropping `hsl` (failing at `a = 0`, `b = 2`); strict monotonicity fails since `U 0 = -1` and `U (fun _ => 2) = -3`. The singleton price set does not exhibit compatibility across distinct prices, which remains as assumed in `Flat` itself.
