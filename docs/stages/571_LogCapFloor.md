# Stage 571: LogCapFloor

Status: PROVED

File: [`formal/LogCapFloor.lean`](../../formal/LogCapFloor.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 7 clean audits, no sorryAx; 1 linter warning, not errors).

Label: **proved**, under the assumptions below.

A price-free consumption floor for log utility (first module of the stage-390 redesign for
Gap C at `γ = 1`).

Stage 390 (`ConsumptionFloor.lean`) proves sequential existence for `γ > 1`. Its only use of `γ > 1` is that utility
is bounded above, which gives a consumption floor that does not depend on prices (`floor`), hence a price bound
(`price_bound`), hence a fixed compact price box. For log utility this fails: the floor obtained from levels needs an
upper bound on consumption, and that bound depended on the price box (circular).

The redesign breaks the circle with a **utility cap fixed by the data**. With `Ē > 0` (later `Ē = 2 · aggregate
endowment`), each household maximises

  `ũ(c) = log c − (max (c − Ē) 0)^2`,

which equals `log` on `(0, Ē]`, is strictly concave on `(0, ∞)`, and is bounded above by `log Ē + 1/(4 Ē^2)`. So the
stage-390 mechanism runs with `ũ` in place of `u γ`:

* `ut_eq`: `ũ = log` on `(0, Ē]`; `ut_le`: the upper bound `Λ = log Ē + 1/(4Ē^2)`;
* `ut_strict`: `ũ` is strictly concave on `(0, ∞)` (uniqueness of truncated demand, as `U_mid_lt`);
* `floor_log` (**no prices appear**): if `∑ π_k ũ(c_k) ≥ ∑ π_k log e_k` with `0 < e ≤ Ē`, then
  `c n ≥ δ n = min (Ē n) (exp ((∑_k π_k log e_k − ∑_{k≠n} π_k Λ_k)/π_n))`;
* `ut_deriv`: below the cap `ũ` has derivative `1/c`, and with the floor `1/c ≤ 1/δ` (the analogue of `marg_le`).

Correction (Stage 574): the cap used in this file, `log c − (max (c − E) 0)²`, is not monotone above `E`. Its derivative goes negative there, so the argument in the next paragraph does not go through with it. Stage 574 replaces it with `logCap`, which is increasing and strictly concave.

Why the cap is harmless (to be assembled in the next modules, not proved here): in `clear_at_cap` the descent down
the tree gives `∑_i c_i m ≤ E m < Ē m` at each node before the price bound is used. So every household is strictly
below the cap at `m`, where `ũ = log` locally and the first-order condition `foc_sell` is the log one; the resulting
price cap `Q` depends only on `Ē`, `π`, `e`, `d` (no circularity). At the final fixed point every market clears, so
`c_i ≤ E < Ē` everywhere, and concavity along segments (as in `U_comb`) lifts `ũ`-optimality to log-optimality among
all positive plans.

Status: the four utility-level lemmas are PROVED here. The assembly (re-running stage 390's 1500 lines with a
utility interface instead of `u γ`) is NOT done, so Gap C at `γ = 1` stays OPEN in Lean; this file only removes the
specific circularity. `γ < 1` is not covered: `ũ(0+)` is finite there, so no level floor exists
(stage 567, `level_floor_fails`).

Witness/NEGATIVE backfill: `floor_log_witness` applies `floor_log`/`marg_le_log` to two nodes, weights `![1 / 2, 1 / 2]`, endowment `![1, 1]`, cap `![2, 2]`, consumption `![1, 1]`. `floor_log_NEGATIVE` drops positive weights (`hpr`) with weights `![0, 1 / 2]`, consumption `![1 / 2, 1]`: participation holds but the floor at node `0` is `1`, above consumption there. Limits: the witness has consumption equal to endowment below the cap, so it does not exercise the above-cap branch; the NEGATIVE drops only `hpr`. Label unchanged: PROVED utility-level lemmas only; the Gap C assembly is not in this file and this cap is superseded by stage 574's `logCap` (closure is stages 574–576).
