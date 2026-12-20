# Stage 340: Debreu's decomposition overshoots the necessary floor

Status: NEGATIVE

Lean 4.35 + Mathlib. 9 audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings.

## Result
- `overshoot`: take two goods, the two prices `(3/5, 4/5)` and `(4/5, 3/5)`, and `Z ≡ 0`. The decomposition of stage 337 has `mx 0 1 0 = 36/125` and `mx 1 0 0 = −48/125`. Every endowment profile meeting the stage-337 floors `e_i ≥ −mx_i(p_k)` then has `e_0 0 + e_1 0 ≥ 12/125`, while the necessary aggregate floor is `−Z = 0`.

## Meaning
The consumer-specific floors of stage 337 are strictly stronger than necessary, already for `n = 2` and two prices. The excess comes from taking `max_k` consumer by consumer (`∑_i max_k`) instead of on the aggregate (`max_k ∑_i`). Random searches show this overshoot is generic, not a corner case.

## Limits
- This is a counterexample to the *sharpness of one decomposition*. It does not show that the necessary floor cannot be reached by some other decomposition across several prices. At a single price it can (stage 338).

Four tests: `overshoot_witness` constructs the constant endowment profile `e i s = 1`, which meets the stage-337 floor at both prices (every `-mx p2 Z0 i k s` is at most `48/125`), then applies `overshoot`. `overshoot_NEGATIVE` drops the named floor hypothesis `he` with the zero profile `e i s = 0`: the floor fails at `i = 1, k = 0, s = 0`, where `-mx p2 Z0 1 0 0 = 48/125 > 0`, and the conclusion fails since the aggregate of good `0` is `0 < 12/125`. Composition: the module imports only Mathlib and restates the stage-337 definitions verbatim, so composition with earlier stages remains OPEN; inside the module `overshoot` uses `mx_00` and `mx_10`. Hollow: the endowment profile is concrete and the floor is checked entry by entry, not supplied. No statement changed.
