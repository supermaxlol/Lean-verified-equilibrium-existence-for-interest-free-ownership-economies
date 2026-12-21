# Stage 880 — GrowingFundedEquilibrium (a growing equilibrium with a fund that owns enterprises)

Status: **PARTIAL** (relabelled from PROVED: the headline leans on a supplied input listed in this line). Fixed basket and linear technology. Labour growth is given. The return is tied to patience and growth by an assumed equation. Convergence from finite horizon equilibrium is not proved.

File: [`formal/GrowingFundedEquilibrium.lean`](../../formal/GrowingFundedEquilibrium.lean) (6 audited declarations; imports Stages 876, 878 and 879). This backfill edit was not compiled and no CI verdict for it is in evidence; qualified `#print axioms` lines are present for the audited declarations, but their audit output is not in evidence.

## Why this stage

Stage 878 made the stationary path an equilibrium. Stage 879 showed the technology can grow. This stage joins them. It also gives the fund a reserve that it carries from date to date and a stake in the enterprises.

## The economy

- Labour grows at rate `γ ≥ 0`. Inputs advanced at date `t` produce output at date `t + 1`.
- One unit of capital advanced earns `1 + π` one date later, as a residual after wages.
- The fund owns the share `φ` of the capital at every date. It keeps enough of its return to hold that share of the next, larger advance. It pays the rest to households by evidence shares `σ`.
- Households own the other `1 − φ` of the capital in shares `θ`.
- There is no loan, bond or forward contract.

## Proved

- **`growth_dominance`**: with `β R = 1 + γ`, a growing plan that meets the budget with equality beats every feasible debt-free path.
- **`growing_funded_equilibrium`**: suppose `(1 + γ) A` is productive, `(1 + π) A` is productive by rows, and `β (1 + π) = 1 + γ`. Then an equilibrium grows at rate `γ` forever. In it:
  - the stock follows a balanced path;
  - labour, goods and ownership clear at every date;
  - the fund's reserve balances at every date, and it pays out `(π − γ) φ K` per unit of scale;
  - every household's plan beats every feasible debt-free path.
- `φ = 0` gives an economy with no fund. `γ = 0` gives Stage 878.
- **`growth_productive`**: every productive `A` allows some positive `γ`.

## Not claimed

- The labour growth rate is given, not chosen.
- Tastes are one fixed basket.
- `π` is tied to patience and growth by `β (1 + π) = 1 + γ`.
- Convergence of the finite-horizon equilibrium of Stage 874 to this path is not proved.

## Witness and NEGATIVE (backfill)

- `growing_funded_equilibrium_witness` applies `growing_funded_equilibrium` by name at one good and one household (`Unit`), input coefficient `1 / 2`, `γ = 1 / 4`, `π = 1 / 2`, `β = 5 / 6` (so `β (1 + π) = 1 + γ`), fund share `φ = 1 / 2`, wage `1`, and unit labour coefficient, basket, labour supply, ownership share and evidence share, proving productivity `hP` and row productivity `hPπ` inline.
- `growing_funded_equilibrium_NEGATIVE` drops the single named hypothesis `hcb1` (`0 < ∑ g, cb g`): the same model with the zero basket. The conclusion is false, since it requires `0 < P` with `P = ∑ g, p g * cb g = 0`.
- Qualified `#print axioms` lines added for both (audited count 4 → 6). No existing statement was weakened or changed. **Label mismatch flagged:** the formal header lists the results under "**Proved.**" and carries no explicit `Status:` label, while this note keeps **PARTIAL** because the headline leans on the supplied equation `β (1 + π) = 1 + γ` and the other supplied inputs listed above. The label is not upgraded.
