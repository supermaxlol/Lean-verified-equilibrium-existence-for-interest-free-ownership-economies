# Stage 523: ScaleLaw

Status: PROVED

File: [`formal/ScaleLaw.lean`](../../formal/ScaleLaw.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 10 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

Growth when productive scale is a state of its own.

Stages 498, 505, 511, 515 and 522 set scale equal to total savings. Here the state is savings `S` and a scale `k`
that multiplies marginal supply `θ_j` and capacity `K_j`. Scale depreciates and is added to by the activity financed:
`k' = (1 − dep) k + ι A`, where `A` is total savings.

(i) `kstep_exists`, `kstep_good`, `kstep_unique`, `kpath_exists_unique`: exactly one path.
(ii) `kstep_homogeneous`: multiplying savings and scale by a factor multiplies the next state by it.
(iii) `bounded_scale`, `no_addition`: while scale is bounded, total savings are bounded; in particular without
      additions (`ι = 0`, household saving rates below one) there is no unbounded growth. So growth needs a growing scale.
(iv) `financed`, `total_lower`: some project is financed on the scale `ℓ_j min(A, k)`.
(v) `both_grow`: if `g > 1`, `g ≤ β₀ lo` and `g ≤ 1 − dep + ι`, total savings and scale both grow without bound.
(vi) `both_shrink`: if weights satisfy `b + w ι ≤ ρ` and `b M + w (1 − dep) ≤ ρ w` with `ρ < 1`, both vanish.

Limits: additions to scale follow activity and use no resources (learning by doing); the law of motion is assumed
rather than chosen by firms; (v) and (vi) are sufficient conditions, with a gap between them.

Witness/NEGATIVE (fix pass): `kpath_exists_unique_witness` (`growthWitnessEconomy`, initial state `(![4], 1)`,
`dep = 0`, `ι = 1`, state `0` repeated) applies `kpath_exists_unique` by name; `kstep_good_hι_drop_NEGATIVE`
drops `hι` at `ι = 0`, `dep = 1` (`hdep` retained) in the same model — the next scale is `0`, so `Good` fails.
Axiom audits for both added (8 → 10). Limit: the witness is the path statement (i) only and does not exhibit the
growth conclusion (v); label unchanged.
