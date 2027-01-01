# Common-witness constructive boundary

## Scope

This note records the constructive boundary between the complete-loop
representation and the secondary-claims representation. It complements
`formal/CoreCommonWitnessAccounting.lean`.

The two representations are not globally interchangeable. Their shared
allocation and household plans force the secondary-market claim price to be
one. A parameter region that excludes unit price therefore excludes a common
witness. The converse is conditional: the core equilibrium can be lifted when
financing is open, carried capital survives, and the additional uniform
certificates required by the claims-market structure are available.

## Formal results

- `complete_stands_force_unit_price`: a common witness forces
  `claimPriceL E z v n = 1` at every history.
- `complete_stands_incompatible_NEGATIVE`: the existing flagship parameter
  restriction excluding unit price yields a genuine incompatibility region.
- `lift_core_to_stands`: given an always-open-financing core equilibrium,
  the capital-survival inequality, `InfOK`, positive lower bounds, a uniform
  `VHypT` certificate and the `ZBox` certificate, construct a
  `Stands` witness with the same `z` and `a`, and with
  `v n = z n 0`.
- `lift_core_price_one`: the lifted witness has unit claim price at every
  history.
- `complete_to_stands`: specialize the lift to a complete-loop witness.
- `core_lift_requires_capital_survival`: the capital-survival inequality is
  necessary for a same-plan core lift under always-open financing.
- `core_lift_impossible_below_survival`: failure of that inequality at one
  history rules out the same-plan unit-value lift.

## Exact boundary

The core-level equivalence is already expressed by
`CoreClaimsPrice.core_is_one`:

```text
VoteEqF W c z (fun n => z n 0) a
  ↔ W.VoteEq c z a ∧
      ∀ n, (1 - W.P.δ) * kN (W.full c) plain z n ≤ z n 0
```

This is an exact equivalence for the core equilibrium equations, not a
standalone existence theorem. The lift to `Stands` additionally requires the
uniform certificate bundle. In particular, `complete_no_last_date` returns
the complete-loop equilibrium and capital/capacity bands, but does not expose
the full `VHypT` and `ZBox` certificates as outputs. The present lift does
not silently manufacture those certificates.

## Remaining proof obligation

The next genuine existence step is to strengthen the complete-loop existence
interface, or prove a separate certificate-extraction theorem, returning
`VHypT` and `ZBox` for the same equilibrium witness. Only then can the
conditional lift be composed with the general complete-loop existence theorem
to obtain an unconditional constructive common-witness theorem on a specified
admissible region.

No claim is made here that this final certificate-extraction step is complete.
