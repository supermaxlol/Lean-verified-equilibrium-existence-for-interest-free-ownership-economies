# Stage 321: Moral hazard under limited liability, debt versus profit sharing

Status: PARTIAL

Lean 4.35 + Mathlib. 12 declarations with qualified `#print axioms` lines (10 previously audited, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings; the 2 witness/NEGATIVE declarations below are drafted and pending CI verification).
File: `formal/MoralHazardLL.lean`. Extends stage 309.

## Results
* `rent_lower`, `pledgeable_bound`: under limited liability, any incentive-compatible contract leaves the borrower an expected rent of at least κ. So no contract finances a project unless I ≤ E_H[y] − κ.
* `share_ic_iff`, `share_breakeven`: the profit share θ = I/E_H[y] breaks even and keeps the borrower working iff κ ≤ (1 − θ) Σ(πH − πL)y.
* Binary output (`tt_ic_iff`, `tt_feasible_iff`, `tt_min_rent`, `tt_share_equiv`):
  - financing exists iff I ≤ pH(Y − κ/(pH − pL));
  - the minimum agency rent is pH κ/(pH − pL);
  - every limited-liability debt contract pays exactly what a profit share pays.
  So with two outcomes, banning debt costs nothing.
* `debt_beats_share`: a three-outcome example with an increasing likelihood ratio, where debt (face 1) and the profit share 3/7 both give the lender 9/10. At effort cost 1/2, debt keeps the borrower working and the profit share does not.

## Honest reading
The example runs against the interest-free position. With more than two outcomes, moral hazard can make debt strictly better (Innes 1990). Stage 309's equivalence depends on binary output.

## Honest limits
Risk neutrality and one effort level. The optimal contract for general finite outcomes (Innes's live-or-die result) is not derived. Only the general bound and the counterexample are proved.

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `stage321_witness_tt_feasible` applies the headline `tt_feasible_iff` at `pH = 1/2`, `pL = 1/4`, `Y = 4`, `κ = 1/2`, `I = 1`, on the boundary `pH (Y - κ / (pH - pL)) = 1`, and concludes existence of a limited-liability repayment that is incentive compatible and breaks even.
* NEGATIVE: `stage321_negative_drop_hLL` drops the named hypothesis `hLL : ∀ s, R s ≤ y s` of `pledgeable_bound` in the same finite-outcome model with two outcomes, `πH = ![0, 1]`, `πL = ![1, 0]`, `y = ![0, 10]`, `R = ![10, 10]`, `κ = 1`, `I = 10`: the retained hypotheses hold (nonnegative `πL`, incentive compatibility, `I ≤ Ex πH R = 10`), limited liability fails at state 0, and the conclusion `10 ≤ Ex πH y - κ = 9` fails.
* Hollow test: the witness conclusion is existence of the repayment with its incentive and break-even properties at the stated values, not a supplied hypothesis; the NEGATIVE computes the retained hypotheses and the failed conclusion at the stated values.
* Composition: OPEN. Neither declaration composes the binary-output feasibility result or the pledgeable bound with a general-finite-outcome optimal-contract (Innes live-or-die) result. Label unchanged: PARTIAL, with the honest limits above.
