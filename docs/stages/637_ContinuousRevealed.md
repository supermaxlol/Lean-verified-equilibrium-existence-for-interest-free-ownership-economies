# Stage 637 — ContinuousRevealed

Status: PARTIAL (aligned to the `formal/ContinuousRevealed.lean` file header; this note previously said PROVED — label mismatch flagged)

File: [`formal/ContinuousRevealed.lean`](../../formal/ContinuousRevealed.lean). Axiom audits: 6 qualified `#print axioms` (`ContinuousRevealed.V_trade`, `ContinuousRevealed.continuous`, `ContinuousRevealed.quasiconcave`, `ContinuousRevealed.decomposition`, `ContinuousRevealed.decomposition_witness`, `ContinuousRevealed.decomposition_hW_drop_NEGATIVE`); `evidence/axioms/ContinuousRevealed.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 4, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

**Claim.** On the ε-interior P of the price simplex, every Walras excess demand z bounded by M is the sum of n budget-exhausting Debreu trades x_k(p) = w_k(p)(e_k − p_k p), and each x_k(p) maximises a CONTINUOUS (Lipschitz, constant |S|/ε), monotone, quasi-concave utility
V_k(y) = −sup_{q∈P} [q_k − (1/ε)·max(q·y, 0)] on the budget p·y ≤ 0. No continuity of z needed.
**Proof.** q·x_k(p) = w(p)(q_k − p_k(q·p)) and q·p ≤ 1 ⇒ q_k − p_k ≤ q·x_k(p)/w(p) ≤ (1/ε)max(q·x_k(p),0), using w ≥ ε (the 606 weights (M/ε+1)q_k + z_k ≥ ε). So V_k(x_k(p)) = −p_k, while any y affordable at p scores p_k at q = p. Upper level sets are intersections of half-spaces (quasi-concavity); each score is Lipschitz in y uniformly in q (continuity).
**Gap D.** Continuity CLOSED. The uniform bound comes from the explicit Debreu weights (w ≥ ε), not from Afriat multipliers. Still OPEN: strict convexity (V_k is flat along the ray s·x_k(p), s ≥ ε/w(p)), and concavity.

Limits (actual): `decomposition` assumes `ε > 0` (`hε`), `M ≥ 0` (`hM`), the `ε`-interior price set `P` nonempty (`hne`), Walras' law `dot p (z p) = 0` on `P` (`hW`) and the bound `|z q k| ≤ M` on `P` (`hz`). Strict convexity and concavity of `V_k` remain OPEN (Gap D above); continuity, monotonicity and quasi-concavity are what is proved.

## Witness and NEGATIVE

`decomposition_witness`: two goods, `ε = 1/2` (so `![3/5, 4/5] ∈ P`), `z = 0`, `M = 0`; `decomposition` applied by name. `decomposition_hW_drop_NEGATIVE`: same `ε` and `P` with `z = fun _ _ => 1`, `M = 1`; `hne` and `hz` retained, `hW` dropped (`dot p (z p) = 7/5` at `p = ![3/5, 4/5]`), and the decomposition already fails there at `s = 0`, where the trades sum to `4/25 ≠ 1`. The witness has `z = 0`, so it does not exhibit a nonzero excess demand.
