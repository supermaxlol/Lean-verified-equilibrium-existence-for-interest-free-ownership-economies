# Stage 729 — EqContinuity

Status: PARTIAL

File: [`formal/EqContinuity.lean`](../../formal/EqContinuity.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 1 clean audit, no sorryAx).

This is the B3 wiring. `eq_continuous`: under 724's uniform primitive bounds and continuous beliefs, payoffs and
savings, a unique period equilibrium moves continuously in the parameters. The proof chains 724 (floor ε and a
compact box), 722 (closed floored graph) and 651 `cont_of_unique`.

A unique period equilibrium `f τ` at every parameter is supplied by hypothesis `hU`; this stage proves its continuity under 724's bounds. Existence and uniqueness are not proved here, and B3 is not closed by this stage alone. The bounds hold for every 507 setup that has 698's storage asset.

## Witness / NEGATIVE backfill (check-first)

Label already matches the file header: PARTIAL (no mismatch, no label upgrade).
`eq_continuous_witness` applies `eq_continuous` by name to one state/project/household (`Fin 1`), parameter `τ : ℝ`, constant all-ones primitives except `c = 0`, bounds `Rb = Smin = πmin = r0 = Sb = θ0 = K0 = 1`, `cm = 0`; budget `q * u = 1` and clearing `u = min q 1` force the unique equilibrium `q = u = 1`, so `hU` holds for the constant selection and it is continuous.
`eq_continuous_without_unique_NEGATIVE` drops the named hypothesis `hU` in the same constant-primitive model with the selection jumping from price `1` (`τ < 0`) to price `2` (`τ ≥ 0`); `hU` fails at `τ = 0` and the selection is discontinuous there.
Added this round; no CI compile or axiom-audit output for these new declarations is in evidence yet (the qualified `#print axioms` audits for both are in the file, their output is not yet in evidence).
