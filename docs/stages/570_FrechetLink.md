# Stage 570: FrechetLink


Batch H status line: Status: PROVED for the stated conditional result only. Any warning count in the original note is a historical compile record, not a current verdict.
File: [`formal/FrechetLink.lean`](../../formal/FrechetLink.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx; 6 linter warnings, not errors).

Label: **proved**, under the assumptions below.

The linearisation of stage 566 is the Fréchet derivative, and it is bounded below.

The cohort system in class form (patience classes `j < m`, `B` strictly increasing, initial weights `π`,
multiplicities `w`) is written as a map on the finite space `E = ℝ^{N+1}` (the path `ρ_0..ρ_N`) times the issuance
level `e`:

  `Φ (x, e)_0 = x_0 − 1`,
  `Φ (x, e)_t = x_t^p − ∑_j π_j T_j(x,t)/T_j(x,0) − e ∑_{1≤l<t} x_l^p ∑_j w_j T_j(x,t)/T_j(x,l)`  (`1 ≤ t ≤ N`),

with `T_j(x,t) = ∑_{t≤k≤N} B_j^k x_k`. Its zeros with `e = 0` are exactly stage 566's `hfix` solutions with `ρ_0 = 1`.

`frechet_link`: at any zero `(ρ, 0)` with `ρ > 0` there is `Φ'` with `HasStrictFDerivAt Φ Φ' (ρ, 0)` and some `c > 0`
with `c ‖v‖ ≤ ‖Φ' (v, 0)‖` for all `v`. Proof: `Φ` is `C¹` near positive paths (rpow at positive points, linear
tails, quotients with positive denominators), so the strict derivative is `fderiv`. Along each line `ρ + s v` the
components have explicit one-variable derivatives, which equal stage 566's linear formula (`deriv_formula`). So
`Φ' (v, 0) = 0` forces `v_0 = 0` and `hlin`, and stage 566 gives `v = 0`. Injective linear maps on finite-dimensional
spaces are antilipschitz, which is the bound.

`local_unique_model`: plugging this into stage 564 (i): near `(ρ, 0)`, two paths solving the system with the same
(small) issuance level coincide.

Status: PROVED. Not done here: the merge of households with equal patience into classes (bookkeeping), and global
continuity of `Φ` as stage 564 (ii) asks (Lean's `x/0 = 0` makes `Φ` discontinuous where a tail vanishes; the
box of stages 565/569 keeps solutions away from there, but the compactness step must be restated on that region).

Witness/NEGATIVE backfill: `frechet_link_witness` applies the headline at horizon `1`, one class, patience `1`, weight `2`, multiplicity `1`, `p = 2`, zero `![1, 1]`. `frechet_link_NEGATIVE` drops `1 < p` (`hp`) with `p = 1 / 2`: `![1, 1]` is still a zero, but the derivative in direction `![0, 1]` vanishes, so no lower bound holds. Label unchanged: PROVED conditional result as above; class merge/global continuity PARTIAL/OPEN where stated.
