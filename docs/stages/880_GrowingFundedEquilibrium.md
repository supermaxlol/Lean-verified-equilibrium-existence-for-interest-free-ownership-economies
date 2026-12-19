# Stage 880 — GrowingFundedEquilibrium (a growing equilibrium with a fund that owns enterprises)

Status: **PARTIAL** (relabelled from PROVED: the headline leans on a supplied input listed in this line). Fixed basket and linear technology. Labour growth is given. The return is tied to patience and growth by an assumed equation. Convergence from finite horizon equilibrium is not proved.

File: [`formal/GrowingFundedEquilibrium.lean`](../../formal/GrowingFundedEquilibrium.lean) (4 audited declarations; imports Stages 876, 878 and 879). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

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
