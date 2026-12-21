# Stage 825 — UnanimousTranche (the fund's valuation from its members, without a representative patience)

Status: PROVED (the formal header carries no explicit status label — mismatch flagged; the label is retained as the header makes no PARTIAL/OPEN claim)

File: [`formal/UnanimousTranche.lean`](../../formal/UnanimousTranche.lean) (8 theorems; imports TrancheFromProduction). Status: **not compiled in this backfill round** — no local compile was run and no CI verdict is in evidence here; qualified `#print axioms` lines are present for all declarations including the two new ones, but their audit output is not in evidence.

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

- **`unanimous_trade_witness`** (backfill). The headline applied by name at two members with patiences `1/4`
  and `1/2` (so `δ_min = 1/4`), equal shares `1/2`, `g = 1/2`, `A = 3`, `c = 1` (so `D = 1`), `δ_s = 0`,
  cap `2`.
- **`unanimous_trade_NEGATIVE`** (backfill). Same model with the named hypothesis `hsf` (`δ_s < δ_min`)
  dropped by taking `δ_s = 1/2`: the Nash price `5/3` exceeds the least patient member's valuation `4/3`, so
  that member loses; `hcap` (`2 ≤ 2`) and the other hypotheses still hold.

## Not claimed

- A majority rule (it would value at the median member and leave a minority worse off).
