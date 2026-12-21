# Stage 706 — NegRhoLoop

Status: PARTIAL

File: [`formal/NegRhoLoop.lean`](../../formal/NegRhoLoop.lean). Axiom audits: 5 qualified `#print axioms` (`NegRhoLoop.loop_unique_neg`, `NegRhoLoop.wired_exists`, `NegRhoLoop.wired_unique`, `NegRhoLoop.loop_unique_neg_witness`, `NegRhoLoop.loop_unique_neg_hpos_drop_NEGATIVE`); `evidence/axioms/NegRhoLoop.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 3, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

Closes 696's two open items in part: uniqueness for EIS below one (ρ<0) and wiring the return to the period equilibrium.

## Results
1. `kap_split`: κ = γ^{1/(1−ρ)} m^{ρ/(1−ρ)}; for ρ<0 the exponent lies in (−1,0).
2. `kap_cross`, `sr_cross`: if total return m(S)·S does not fall with S, the savings rate grows strictly slower than saving.
3. `loop_unique_neg`: ρ<0 and S ↦ m(S)·S nondecreasing (return elasticity ≥ −1) ⇒ the saving fixed point is unique.
4. `wired_exists`: m(S) = V(x(S)) read off a unique period equilibrium (closed graph, compact range) is continuous, so a saving fixed point exists.
5. `wired_unique`: unique on either side of ρ=0 under the matching condition.

## Not claimed / OPEN
- ρ<0 with total return FALLING in saving (elasticity < −1): uniqueness OPEN, no counterexample built.
- Instance check of uniqueness + closed graph + compact range for every 507 setup: PROVED ON PAPER only.

Limits (actual): `loop_unique_neg` assumes `hρ0 : ρ < 0`, `hγ`, `hW`, `hWp : 0 < ∑ h, W h`, `hpos` (return positive on `[0, ΣW]`) and `hel` (`S ↦ m S * S` nondecreasing there); the return map `m` is supplied reduced form. `wired_exists` additionally supplies the period-equilibrium uniqueness `hU`, closed graph `hE`, compact range `hK`/`hxK` and continuous value `hV`; `wired_unique` supplies the two-sided case split `hcase`. Uniqueness for `ρ < 0` with total return falling, and the instance check for every 507 setup, stay OPEN as above; the file header label is PARTIAL and this note already said PARTIAL.

## Witness and NEGATIVE

`loop_unique_neg_witness`: one household, `ρ = -1`, `γ = W = m = 1`; `loop_unique_neg` applied by name. `loop_unique_neg_hpos_drop_NEGATIVE`: same `ρ`, `γ`, `W` with `m S = if S = 0 then 0 else 1`; `hρ0`, `hγ`, `hW`, `hWp`, `hel` retained, `hpos` dropped (fails at `S = 0`), and both `S = 0` and `S = 1 / 2` are fixed points, so uniqueness fails.
