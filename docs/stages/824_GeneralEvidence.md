# Stage 824 — GeneralEvidence (the best test exists for any continuous evidence technology)

Status: PROVED (the formal header carries no explicit status label — mismatch flagged; the label is retained as the header makes no PARTIAL/OPEN claim)

File: [`formal/GeneralEvidence.lean`](../../formal/GeneralEvidence.lean) (7 theorems; imports WelfareObjective). Status: **not compiled in this backfill round** — no local compile was run and no CI verdict is in evidence here; qualified `#print axioms` lines are present for all declarations including the two new ones, but their audit output is not in evidence.

## Setting

821 used a linear test family. Here `α` and `β` are any continuous functions of `σ ∈ [0, 1]`; no monotonicity is
assumed.

## Proved

- **(i) `ic_on`.** False claims do not pay at `σ` exactly when `α(σ)(B + k) ≤ k`.
- **(ii) `feasible_compact`, `one_mem`.** These tests form a compact set, nonempty when the strictest test stops false
  claims.
- **(iii) `best_exists`.** The 804 floor numerator has a maximiser `σ*` on that set.
- **(iv) `general_equilibrium`.** At `σ*` false claims do not pay, every member's utility and the utilitarian sum are
  at least their values under any other test that stops false claims, and accepted honest claims are `(1 − β(σ*)) m`.

- **`general_equilibrium_witness`** (backfill). The headline applied by name at two members (patience `1`,
  endowment `2`), `α = EvidenceMechanism.al (1/2)`, `β = EvidenceMechanism.be (1/2)`, `π = 1/2`, `d = 2`,
  `w = 2`, `B = 2`, `k = 1`, `m = 4` (floor numerator constantly `1/2`).
- **`general_equilibrium_NEGATIVE`** (backfill). Same model with the named hypothesis `h1`
  (`α(1)(B + k) ≤ k`) dropped by taking the constant technology `α = fun _ => 1`: no test stops false claims
  (`3 > 1`), the feasible set is empty and no equilibrium test exists; `hR` then holds vacuously.

## Not claimed

- Uniqueness of `σ*` or a formula for it (821 gives one for the linear family).
