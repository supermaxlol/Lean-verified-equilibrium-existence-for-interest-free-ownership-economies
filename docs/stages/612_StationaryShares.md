# Stage 612 — StationaryShares

Status: PARTIAL

File: [`formal/StationaryShares.lean`](../../formal/StationaryShares.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 4 clean audits, no sorryAx; 6 linter warnings, not errors). Witness/NEGATIVE backfill below adds 2 further `#print axioms` lines (6 in source); those two audits and any new linter warnings are pending CI verification, not yet clean.

It imports 610, 611.
Letac backward iteration for the all-contribute share chain. States a ∈ A with 0 ≤ g ≤ G, e ≥ ε > 0, ∑g+∑e ≤ D.

* `floor`, `Rb_floor`: one step lands above φ = ε/D; such shares are within ratio 1/φ².
* `Z_contract`, `Z_close`: backward compositions contract, |Z n ω x − Z n ω y| ≤ θ̄ⁿ(1/φ² − 1).
* `Z_cauchy`, `Z_tendsto`: the backward iterates converge geometrically on EVERY state path.
* `Zlim_indep`: the limit does not depend on the start. `Zlim_simplex`: it is a share vector above φ.
* `Zlim_fixed`: Zlim ω = F(ω 0)(Zlim (shift ω)).
* `Zlim_measurable`, `law_shift`: with a shift-invariant state law, law(Zlim) = law(Zlim ∘ shift).

The final sentence, that law(Zlim) is
invariant under one share step, uses independence of ω 0 from shift ω (product measure); that step is PROVED ON
PAPER only. Uniqueness of the stationary law and convergence in law from every start: PROVED ON PAPER from Z_close.
This replaces the appeal to Diaconis–Freedman by an explicit construction, except for the product-measure line.

## Witness and NEGATIVE (backfill)

* `Zlim_indep_witness`: one state (`A = Unit`), two households, `g a = e a = ![1, 1]`, `G = ε = 1`,
  `D = 4` (floor `φ = 1/4`), starts `![1/2, 1/2]` and `![3/4, 1/4]`. `Bounds` is checked directly and
  `Zlim_indep`, `Zlim_fixed` and `Z_cauchy` are all applied by name.
* `Zlim_indep_he_drop_NEGATIVE`: same `g`, bounds and starts with `e a = ![0, 0]`, dropping the
  `Bounds` field `he : ∀ a h, ε ≤ e a h` (the other fields and the floor/unit-sum hypotheses retained
  in the statement). Every backward iterate is the start itself, so the two `Zlim` values are the two
  distinct starts: start-independence fails without contributions.

Limits: the witness is a single-state model, so it does not witness measurability, `law_shift`, the
product-measure invariance step, uniqueness, or convergence in law; those remain as described above
(the invariance sentence is still PROVED ON PAPER only in this stage). Label stays PARTIAL.
Audit count in source: 6 `#print axioms` lines (4 previously clean, 2 new pending CI).
