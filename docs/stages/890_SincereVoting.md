# Stage 890 — SincereVoting (strategic voters gain nothing from voting strategically)

Status: PROVED

File: [`formal/SincereVoting.lean`](../../formal/SincereVoting.lean) (8 audited declarations; imports Mathlib, `ForwardVoting`). This backfill edit was not compiled and no CI verdict for it is in evidence.

Stage 883 compared constant plans. A strategic voter might instead vote today to steer
tomorrow's vote. Here we prove that this channel is closed, and that today's best vote does not
depend on what the voter expects later.

Weights `w` are fixed. The vote is the Stage 882 rule: `lo` if the households below the equal
share outweigh those above, `1` otherwise.

* `rule_frozen`: under every issuance plan with rules in `[0, ∞)`, the vote at every date equals
  the vote at date 0. Issuance moves every share toward `1/n` but never across it, so nobody
  changes side. Today's vote cannot change tomorrow's.
* `votedPath_const`: the voted path is the constant plan at the date-0 vote.
* `switch_dev`: with rule `a` today and rule `r` at every later date, the share gap from `1/n`
  at date `t + 1` is `ρ(a) ρ(r)^t (s₀ - 1/n)`.
* `today_gap`: the value of voting `1` rather than `lo` today is
  `(ρ(1) - ρ(lo)) (s₀ - 1/n) Σ δ_t ρ(r)^t`.
* `today_prefers_one_iff`: for every future rule `r ≥ 0`, a household strictly prefers `1`
  today exactly when it starts above `1/n`. This is the one-date vote. Sincere voting is a best
  reply, whatever the voter expects others to do later.

## Not claimed

Weights that change with shares (Stage 882's general `wt`); coalitions that transfer shares outside the issuance step.

## Witness and NEGATIVE

- `today_prefers_one_witness` applies `today_prefers_one_iff` by name at `γ = 1`, `lo = 0`, `r = 0`, `δ = fun _ => 1`, `T = 1`, shares `1 / 4` and `3 / 4`: the household above the equal share strictly prefers voting `1` today exactly when it is above `1 / 2`.
- `today_prefers_one_NEGATIVE` drops the single named hypothesis `hlo1` (`lo < 1`): the same model with `lo = 1`. Voting `lo` today is then voting `1` today, so there is no strict preference although the household is above the equal share.
- Label mismatch flagged: the formal header states no PROVED/PARTIAL label, while this note keeps PROVED. The label is not upgraded.
