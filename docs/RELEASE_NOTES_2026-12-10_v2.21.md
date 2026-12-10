# Release notes — 10 December 2026 (v2.21)

Extends v2.20 (714 modules, 4,976 audited declarations) with Stages 872–877 (6 modules, 28 audited
declarations). No earlier module is changed. Stage 871 is not used in this release.

- Modules: 720 (was 714). Audited declarations: 5,004 (was 4,976).
- Every new module builds with 0 errors and 0 warnings, no `sorryAx`, and every audited declaration
  depends only on `propext`, `Classical.choice` and `Quot.sound`.
- Third-party reference: Stage 875 follows the statement of the Hawkins–Simon equivalence in
  arXiv:2412.13564 and its formalisation in `google-deepmind/formal-papers-2024`. The proofs are
  independent and no code is copied (see `NOTICE.md`).

## What is new: a produced-capital economy that can reproduce itself

The aim of these stages is an economy where goods are made from goods, outside supplies can be zero,
a fund runs inside every budget, and the technology can reproduce its own inputs. There is no loan,
bond or forward contract anywhere.

| Step | What is proved | Stage |
|---|---|---|
| A. Produced capital | Perfect-foresight equilibrium with a general non-negative input-output matrix `A` in place of one-good storage; Stage 869 is the case `A = diag γ` (`produced_capital_equilibrium_exists`, `diag_case`) | 872 |
| B. A fund in every budget | A pass-through fund with contribution rates `τ` and evidence shares `σ`; the funded wealth identity, balance at every date, and existence (`fund_budget`, `fund_balanced`, `funded_equilibrium_exists`) | 873 |
| C. No outside endowments | Equilibrium exists with zero outside endowments at every date, given survival: at every date some enterprise can produce a strictly positive amount of every good (`closed_equilibrium_exists`, by a `1/(n+1)` limit) | 874 |
| Productive technology | `A` is productive if and only if `1 - A` has a non-negative inverse; unique non-negative quantities and prices (`hawkins_simon`, `leontief_unique`, `price_unique`) | 875 |
| D. Reproduction | One initial stock reproduces itself forever; ownership prices with a residual return `π`; the exact failure boundary (`reproduction_path`, `ownership_prices`, `no_reproduction`) | 876 |
| Join | Steps B, C and D stated together for one technology `A` (`joined_economy`) | 877 |

## Not claimed

- That the equilibrium path of Stage 874 is the reproduction path of Stage 876. This is the main open item.
- Any infinite-horizon result for the produced-capital economy, balanced growth at a positive rate,
  or uniqueness.
- Reserves carried across dates by the fund, or fund ownership of enterprises.
- The economy does not start from nothing: enterprise capacity `Y` is a primitive.
