# Stage 568: IssuanceReduction

File: [`formal/IssuanceReduction.lean`](../../formal/IssuanceReduction.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 4 clean audits, no sorryAx; 1 linter warning, not errors).

Label: **proved**, under the assumptions below.

The stage-364 equilibrium with issuance in cohort form .

Stage 389 (`eq_to_fix`) reduces the stage-364 equilibrium to a fixed-point system when there is no issuance (`g = 0`).
Here the same reduction is done for **any** `g` (with `1 + g ≠ 0`). Write `ρ = rho (rr γ Q)` for the return path,
`P t = ∏_{j<t} B_j` for the product of aggregate savings, `T_h(t) = ∑_{t ≤ k ≤ N} b_h^k ρ_k` for the tails, and

  `v h t = x t h · P t / T_h(t)`,  `a = amp g σ / (1 + g)`,  `e = g σ c / (1 + g)`.

`eq_to_forward`: every equilibrium with positive returns and patience `b_h > 0` satisfies, for `t < N`,
  (i)   `v h 0 = x0 h / T_h(0)`,
  (ii)  `P (t+1) = ∑_h v h t · T_h(t+1)`,
  (iii) `v h (t+1) = a · v h t + e · P (t+1) / T_h(t+1)`,
  (iv)  `ρ t = P t ^ ((γ−1)/γ)` for `t ≤ N`.
This is the forward cohort form (`z = v`, `ρ^p = P`). Before this it was only checked numerically.

`T_step` (the key identity): the savings rate is the ratio of tails, `T_h(t+1) = s_t(h) · T_h(t)`.

Status: PROVED. The remaining algebra (forward form → normal form, which is stage 565's `IsFix`) is stage
569.

Witness/NEGATIVE backfill: `eq_to_forward_witness` applies the headline to the concrete equilibrium of `witness_unique_noissuance` (`g = 0`, `σ = 2`, `c = 6 / 7`, `γ = 5 / 4`, patience `![1, 2]`, horizon `1`, return `32`). `T_step_NEGATIVE` drops positive patience (`hb`) with patience `![-2, 2]`: the annuity factor vanishes, savings rate is `0` by convention, and the tail identity fails (`-1 ≠ 0`). The witness is the `g = 0` instance (the headline itself is for any `g` with `1 + g ≠ 0`); the NEGATIVE is for the key identity `T_step`, at the same `γ`, horizon and return path with patience changed to break `hb`. Label unchanged: PROVED reduction; normal form stage 569.
