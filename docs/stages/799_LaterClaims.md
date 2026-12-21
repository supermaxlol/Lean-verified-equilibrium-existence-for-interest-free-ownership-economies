# Stage 799 — LaterClaims (later-date claims, part 1 (path, bounds, assembly))

Status: PARTIAL

File: [`formal/LaterClaims.lean`](../../formal/LaterClaims.lean) (5). Status: **compiled** (fresh build of the release in CI: 0 errors, 5 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx).

## Proved 

- **(i) `gpath_cont`.** If the evidence certificate reads only the date's evidence and shock (not the state), and the
  date map is continuous on an invariant set, then every date's state is continuous in the initial state.
- **(ii) `fund_upper`.** Next fund before the tranche dividend ≤ `(1 − (1 − τ) ρ) B + τ Σ Inc`.
- **(iii) `div_le`.** Tranche dividend ≤ `|J| g̅ R̅ K̅` (holdings capped by capacity).
- **(iv) `fund_path_upper`.** Along every gated path the fund stays ≤ `max(B₀, B̅)`,
  `B̅ = (τ |H| I̅ + |J| g̅ R̅ K̅) / ((1 − τ) ρ)`, uniformly in the date.
- **(v) `later_forward`.** If 788's date map is continuous on admissible states (G1–G2) and the certificate is
  state-independent, then with a continuous formation map into admissible date-1 states (funds ≤ `B̅₀`), a
  forward-looking formation equilibrium pricing the whole stream `d_t = ρ B_t / supply` exists (795 (iii)), given
  795's admissibility condition at the explicit bound `ρ max(B̅₀, B̅) / (supply (1 − β))`.
  `ρ B_t / supply` is each unit's pro-rata share of the fund payout at any formation outcome, where holdings sum to
  supply.

## Hypotheses discharged in 800

- G1, continuity of the reduced date equilibrium: proved, `ReducedBox.reduced_cont` (800 parts 1–3), for fixed date
  primitives.
- G2, primitives and rules continuous in the state: proved for a fixed date technology (`LaterAssembly.later_fixed`,
  800 part 4) and for primitives depending on installed capacity and beliefs (`LaterJoint.later_joint`, 800 parts
  5–6), with continuity of the planner rules `Lam`, `Inc`, `adm` and the coupon `g` as hypotheses. A menu locally
  constant in installed capacity is constant (`LaterClose.menu_const`), so the fixed menu covers it.
- State-dependent certificates: continuity genuinely fails (counterexample `LaterClose.cert_breaks`). The
  restriction in (i) is necessary.

## Backfill witness and NEGATIVE

- `witness_799`: state `ℝ`, evidence/shock `Unit`, date step `p' = p + 1`,
  always-true state-independent certificate, invariant set `Set.univ`; applies headline
  component `gpath_cont` (i) by name at date `2`. The assembly headline
  `later_forward` (v) is not instantiated.
- `negative_799_drop_hT`: same model with date step
  `p' = if 0 ≤ p then p + 1 else p`, dropping `gpath_cont`'s named hypothesis `hT`
  (continuity of the date map); the gated state at date `1` jumps at `0` and is not
  continuous on `Set.univ`.
- Qualified `#print axioms` lines for both declarations were added.
- Label alignment: this note says PARTIAL and the formal header states the core
  G1–G2 continuity input is still OPEN, which is consistent with PARTIAL; **mismatch
  flagged** only in that the header carries no explicit Status label, so the note label
  is not header-confirmed word for word.
- Verification honesty: these backfill additions are **not compiled** (no local build run
  for them) and their axiom audits are **not in evidence**; the compiled/audited counts
  above predate the additions and do not cover them. CI is the verdict.
