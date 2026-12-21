# Stage 316: The Mantel utility is upper semicontinuous

Status: PROVED

Lean 4.35 + Mathlib. 22 declarations with qualified `#print axioms` lines (20 previously audited, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings; the 2 witness/NEGATIVE declarations below are drafted and pending CI verification).
File: `formal/MantelUSC.lean`. It contains all of stage 307 plus the new results.

## New results
* `wsimp_compact`: the weight simplex on `Fin n` is compact.
* `hull_compact`: **the convex hull of a compact set in a finite-dimensional real normed space is compact.**
  Proof by Carathéodory (`eq_pos_convex_span_of_mem_convexHull`, `card_le_finrank_succ`): pad to
  `finrank + 1` points by `Function.extend`, then the hull is the continuous image of
  simplex × sⁿ. Mathlib only had this for finite sets.
* `Aset_compact`, `K_closed`: the upper-contour sets `K σ` (hull plus free disposal) are closed when `P`
  is compact and the coefficient `a` is continuous on `P`.
* `lev_iff`: `sInf lev ≤ τ  ⟺  ∀ δ > 0, τ + δ ∈ lev`.
* `lev_closed`, then **`uu_usc`**: the constructed utility `uu` is upper semicontinuous.
* **`mantel_usc`**: the utilities in the Mantel construction of stages 306/307 are upper semicontinuous.

## Honest limits
This proves **upper** semicontinuity only, not full continuity. Lower semicontinuity needs `K σ` to vary
continuously (lower hemicontinuously) in the level `σ`. That can fail at the levels where the
`q k ≤ σ` cut jumps, and it is **not** proved. So item 8 is partly closed: the utilities are monotone,
quasiconcave and USC, which is enough for maxima to exist on compact budget sets, but this is not
the full continuous-preferences Debreu–Mantel statement.

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `stage316_witness_mantel_usc` applies the headline `mantel_usc` to a concrete one-good instance (zero excess demand, singleton price set containing the constant price 1, `A = 0`, consumer 0) and concludes upper semicontinuity of the constructed utility.
* NEGATIVE: `stage316_negative_drop_hull_isCompact` drops the named hypothesis `hs : IsCompact s` of `hull_compact` in the same convex-hull model over ℝ: for `s = Set.univ`, neither `s` nor its convex hull (all of ℝ) is compact, so that conclusion fails without compactness.
* Hollow test: the witness conclusion is upper semicontinuity of `uu (alpha Z A k) k P` at the stated values, not a supplied hypothesis, structure field, or unfolded definition; the NEGATIVE conclusion is a genuine non-compactness statement, not a restated assumption.
* Composition: OPEN. The witness does not compose `mantel_usc` with `mantel_debreu` on `Seps ε` into a single statement carrying both the aggregate decomposition and upper semicontinuity of the same utilities, and the NEGATIVE does not show compactness of `P` or continuity of the coefficient is necessary for `uu_usc` itself. Label unchanged: PROVED for the stated USC results, with the honest limits above.
