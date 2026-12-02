# Stage 554: FavouriteContinuity

File: [`formal/FavouriteContinuity.lean`](../../formal/FavouriteContinuity.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

Favourites move continuously, so a foreseen median rate exists.

Stage 550 needs each household's favourite rate to be continuous in the anticipated rate. Here this is derived from
values that are jointly continuous and strictly concave in the household's own choice (Berge's maximum theorem, unique
maximiser case; the argument is that of `ConsumptionFloor.argmax_continuousAt`, repeated here to keep imports light).

(i) `argmax_continuousAt`: a unique maximiser on a fixed compact set moves continuously with the parameter.
(ii) `strict_unique`: a strictly concave function on `[0, 1]` has at most one maximiser.
(iii) `favourite_continuous`: continuous, strictly concave values give one favourite per anticipated rate, continuous
      in that rate.
(iv) `foreseen_median`: with such values, some anticipated rate `τ` is the weighted median of the favourites at `τ`.

Status: PROVED for values continuous on `ℝ × ℝ` and strictly concave on `[0, 1]` in the household's own rate. Stage
524's `VC` is shown concave (not strictly) in the rate and continuous on `[0, 1]`; showing strict concavity and joint
continuity in the anticipated rate there is OPEN, so this applies to stage 524 only once that is shown; stage 561 (`StrictPoolValue`) shows it for log utility.
