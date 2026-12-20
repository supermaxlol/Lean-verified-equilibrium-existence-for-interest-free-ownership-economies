# Stage 574: UtilFloor

Status: PROVED

File: [`formal/UtilFloor.lean`](../../formal/UtilFloor.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 6 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

The utility interface behind stage 390, step 1 of the Gap C redesign.

Stage 390 (`ConsumptionFloor`) proves equilibrium existence for CRRA utility with `γ > 1`. Its proof
uses only a few facts about `u`. This file collects those facts in a structure `Util`:

* `u` is differentiable on `c > 0` with derivative `d c`, which is positive and strictly
  decreasing (strict concavity);
* `u ≤ Λ` on `c > 0` (bounded above);
* a level map `lowb` with `L ≤ u c → lowb L ≤ c` and `lowb L > 0` (the floor).

Contents:
* `crra γ hγ`: stage 390's CRRA utility as an instance (`Λ = 0`, `d c = c^{−γ}`).
* `logCap E hE`: an instance for log utility capped above `E`. It equals `log c` for `c ≤ E`
  and `log E + 1 − E / c` for `c > E`. It is C¹ with slope `1/E` at `E`, strictly concave,
  increasing, and bounded above by `log E + 1`. This replaces stage 571's
  `log c − (max (c − E) 0)²`, which is not monotone above `E`: its derivative goes negative,
  and `q_pos`/`foc_buy` need `u' > 0`.
* The generic floor block, copied from stage 390 with `u γ` replaced by `V.u`: `U`, the floor
  `δ`, `floor`, `δ_pos`, `marg_le`, `tan_lt`, `tan`, `comb`, `mid_lt`, `U_comb`, `U_mid_lt`, the
  tangent continuation `uh` with `uh_eq`, `uh_le`, `u_le_uh`, `uh_cont`, and `exists_eps`.

Gap C (`γ = 1`) stays
OPEN. Still to do: the event-tree half of stage 390 (`foc_sell` through `equilibrium_exists`)
generalised to `V`, the price cap stated with `d` in place of `E^{−γ}`, and the final lift
(equilibrium consumption ≤ aggregate endowment `< E`, so `ũ = log` along the equilibrium).

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 575, 576: event-tree half of stage 390 (Gap C at γ = 1).
- Nothing in this note stays OPEN.

Witness/NEGATIVE backfill: `floor_witness` applies `floor` to capped log utility `logCap 2`, weights `![1 / 2, 1 / 2]`, endowment and consumption `![1, 1]`. `floor_NEGATIVE` drops positive weights (`hπ`) with weights `![0, 1 / 2]`, consumption `![1 / 2, 1]`: participation holds but the floor at node `0` is `1`, above consumption there. Limits: the witness uses only `logCap 2` with consumption equal to endowment at node `0`; the `crra` instance and the tangent/combination/`uh`/`exists_eps` block are not witnessed here. Label unchanged: PROVED interface step; Gap C closure is by stages 575–576, not this file alone (see update above).
