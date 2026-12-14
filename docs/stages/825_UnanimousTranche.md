# Stage 825 — UnanimousTranche (the fund's valuation from its members, without a representative patience)

Status: PROVED

File: [`formal/UnanimousTranche.lean`](../../formal/UnanimousTranche.lean) (6 theorems; imports TrancheFromProduction). Status: **compiled** (fresh build of the release in CI: 0 errors, 0 warnings, 6 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx)

## Setting

820 valued the dividend stream at one fund patience `δ_f`. Here each member has its own patience `δ_h ∈ [0, 1)` and
fund share `s_h ≥ 0`. Buying at price `P` costs member `h` the share `s_h P` and gives it `s_h D` per date.

## Proved

- **`dmin_le`, `dmin_mem`.** The least patience `δ_min` is attained by some member.
- **(i) `member_gain`, `val_mono`.** Member `h` gains exactly when `P ≤ D/(1 − δ_h)`; valuations rise with patience.
- **(ii) `unanimous_iff`.** Every member gains exactly when `P ≤ D/(1 − δ_min)`. The fund's valuation is that of its
  least patient member: derived from the members, not supplied.
- **(iii) `unanimous_trade`.** With the seller less patient than every member, the 820 Nash price computed at this
  valuation is accepted by the seller and by every member.

## Not claimed

- A majority rule (it would value at the median member and leave a minority worse off).
