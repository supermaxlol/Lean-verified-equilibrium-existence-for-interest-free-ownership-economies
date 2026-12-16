# Stage 637 — ContinuousRevealed

Status: PROVED

File: [`formal/ContinuousRevealed.lean`](../../formal/ContinuousRevealed.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 4 clean audits, no sorryAx; 4 linter warnings, not errors).

**Claim.** On the ε-interior P of the price simplex, every Walras excess demand z bounded by M is the sum of n budget-exhausting Debreu trades x_k(p) = w_k(p)(e_k − p_k p), and each x_k(p) maximises a CONTINUOUS (Lipschitz, constant |S|/ε), monotone, quasi-concave utility
V_k(y) = −sup_{q∈P} [q_k − (1/ε)·max(q·y, 0)] on the budget p·y ≤ 0. No continuity of z needed.
**Proof.** q·x_k(p) = w(p)(q_k − p_k(q·p)) and q·p ≤ 1 ⇒ q_k − p_k ≤ q·x_k(p)/w(p) ≤ (1/ε)max(q·x_k(p),0), using w ≥ ε (the 606 weights (M/ε+1)q_k + z_k ≥ ε). So V_k(x_k(p)) = −p_k, while any y affordable at p scores p_k at q = p. Upper level sets are intersections of half-spaces (quasi-concavity); each score is Lipschitz in y uniformly in q (continuity).
**Gap D.** Continuity CLOSED. The uniform bound comes from the explicit Debreu weights (w ≥ ε), not from Afriat multipliers. Still OPEN: strict convexity (V_k is flat along the ray s·x_k(p), s ≥ ε/w(p)), and concavity.
