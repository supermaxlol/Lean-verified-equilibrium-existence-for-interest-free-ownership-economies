# Stage 591: ManyThreshold

Status: NEGATIVE

File: [`formal/ManyThreshold.lean`](../../formal/ManyThreshold.lean). Status: previously **compiled** (full compile against the repository imports: 0 errors, no sorryAx); with the witness and NEGATIVE below there are now 14 `#print axioms` audits, pending a compile verdict for the two new declarations in this round.

Label: **NEGATIVE**, under the assumptions below.

**For n ≥ 3 a lead persists strictly below the local value, at an explicit threshold.** With m = n − 1,

  `rstar(lam, m) = log m / log( m(1 + lam) / (1 + (2m − 1) lam) )`.

(i) `hfun_strict`: at the local value `r0 = (1 + m lam)/(1 − lam)`, the trap function
    `h(z) = r0 (log(z + lam m) − log(1 + lam(m − 1) + lam z)) − log z` has derivative
    `lam (z − 1)(m + lam m(m − 1) − z) / (z (z + lam m)(1 + lam(m − 1) + lam z))` (identity checked symbolically),
    positive on (1, m) when m > 1.
(ii) `rstar_lt`: so h(m) > h(1) = 0, i.e. rstar < r0.
(iii) `trap_of_rstar_le`: for r ≥ rstar, ρ = m is a trap ratio for stage 590.
(iv) `power_bracket_sharp`: for n ≥ 3, every start equalises when r(1 − lam) ≤ 1 + lam; some start keeps a
     lead forever when r ≥ rstar; and rstar < (1 + (n − 1) lam)/(1 − lam).

Values (r): n = 3, lam = 0.3: pair line 1.857, rstar 2.210, local 2.286. n = 10, lam = 0.5: 3.0, 6.25, 11.0.
rstar is within 0.3% of the best one-leader trap threshold found numerically for n = 3.

So the local value is not the global boundary for n ≥ 3. Not claimed: the exact boundary in
[1 + lam, rstar(1 − lam)], which is still OPEN.

## Witness and NEGATIVE

Witness: `power_not_equalise_rstar_witness`.
Four households, `b = 1`, `lam = 1 / 2`, `r = 9 / 2`, leader `0`;
`rstar (1 / 2) (mm (Fin 4)) = log 3 / log (9 / 7) ≤ 9 / 2` since
`9 ≤ (9 / 7) ^ 9`, and `9 / 2` is strictly below the local value `5`.
Every headline hypothesis (`hb`, `hl0`, `hl1`, `hn`, `hr`) is checked,
and `power_not_equalise_rstar` is applied by name: some positive start
keeps household `0`'s share away from `1 / 4` forever.

NEGATIVE: `power_not_equalise_rstar_hr_drop_NEGATIVE`.
The same model with `r = 0`, dropping the named hypothesis
`hr : rstar lam (mm H) ≤ r` (which indeed fails, by `rstar_pos`);
`hb`, `hl0`, `hl1` and `hn` are retained.
At `r = 0` every share equalises (stage 589), so no positive start
keeps household `0` away from `1 / 4`.

Limits: the witness exercises the below-local-value region at one
parameter point, with the failing start supplied by the headline; the
NEGATIVE is at `r = 0`, far below `rstar`, so it does not show
sharpness of the threshold or locate the exact boundary.
