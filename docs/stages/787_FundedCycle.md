# Stage 787 — FundedCycle: the funded, evidence-gated productive cycle

Status: PROVED

File: [`formal/FundedCycle.lean`](../../formal/FundedCycle.lean). Status: **compiled** (fresh build of the release in CI: 0 errors, 18 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx).

## What changes

Stages 751–754b ran the productive loop on reserve income `y > 0`, but `y` was a fixed input that nothing in the
model paid for. Here the reserve is a fund `B` carried in the state, and every flow in and out of it is in the model:

| Flow | Rule |
|---|---|
| reserve income to household h | `ω_h · ρ · B` (fund shares ω, Σω = 1; payout rate ρ ∈ (0,1)) |
| claims paid | admitted claims (attested, not under open dispute), pro rata up to the cap `κ(1−ρ)B`, κ < 1 |
| contributions | share τ ∈ [0,1) of each household's resources (net income + reserve income + claims) |
| next fund | `(1−ρ)B − claims + contributions` |

The rest of the date is 754b: menu from installed capacity, shock, A3 equilibrium at the fund-paid income, net income
by any limited-liability / vote rule, retention Λ, failure write-offs, learned contract values. A date is executed
only when its evidence certifies it (`cert`); otherwise the state is held, and every executed date goes to a log.

## Proved

1. **One period:** `fstep_exists`, `fstep_pos` and `fstep_unique`. The next state exists, is admissible
   (savings > 0, capacity ≥ 0, contract values > 0, fund > 0) and is unique for any number of issues. No condition on
   payoffs is needed, so every project may pay zero (joint failure).
2. **Nothing is created:** `funded_accounts` and `fstep_accounts`. Savings + consumption + next fund = net income +
   fund. Reserve income and claims are paid out of the fund's own balance.
3. **The fund itself:**
   - `fund_lower`: the fund keeps at least (1−ρ)(1−κ) of its balance.
   - `fund_change`: next fund − fund = τ·income − (1−τ)(ρB + claims).
   - `fund_grows_iff`: the fund does not fall exactly when contributions cover payout and claims.
4. **Claims:** `claims_capped`, `paid_le_admitted` and `paid_attested`. Claims paid are at most the admitted amounts
   and in total at most the cap, and a claim is paid only if it was attested.
5. **The whole path:**
   - `gpath_exists_unique`: with gating, there is exactly one path for every sequence of shocks and states, and every
     state on it is admissible.
   - `fund_floor` and `reserve_income_lower`: at every date t, each household's reserve income is at least
     `ω_h ρ ((1−ρ)(1−κ))ᵗ B₀ > 0`. This is derived from the fund, not assumed.
6. **Audit trail:** `executed_certified`, `logs_certified`, `logs_prefix` and `replay`. Every executed date was
   certified, the log only grows, and an auditor holding only the initial state and the log recomputes the current
   state exactly.

## Not claimed

- The fund holds interest-free cash and does not invest in the projects. Reserve income is a drawdown of real capital
  that contributions replenish, not a return on that capital.
- Under repeated joint failure the fund shrinks geometrically. It stays positive but does not stay large.
- No long-run fund level is proved.
- The rates ρ, κ, τ and Λ are rules, possibly voted, not optima (759: the β-rule is not optimal with lump-sum income).
- The evidence is not shown to be true in the world (532).

## Backfill witness and NEGATIVE

- `witness_787`: concrete one-household rules (`ρ = κ = 1/2`, `τ = 0`) and state with fund `2`;
  applies `fund_lower` and `funded_accounts` by name.
- `negative_787_drop_fund_pos`: same model with fund `-2`, dropping `fund_lower`'s named
  hypothesis `hB : 0 < p.2`; the conclusion would be `-1/2 ≤ -1`.
- Qualified `#print axioms` lines for both declarations were added.
- Label alignment: **mismatch flagged** — this note says PROVED, but the formal header carries
  no Status label to align it to, so the note label is retained only as flagged, not as
  header-confirmed.
- Verification honesty: these backfill additions are **not compiled** (no local build run for
  them) and their axiom audits are **not in evidence**; the compiled/audited counts above
  predate the additions and do not cover them. CI is the verdict.
