# Stage 748 — NegishiCommon: the A3 equilibrium with reserve income exists (common beliefs)

Status: PROVED

File: [`formal/NegishiCommon.lean`](../../formal/NegishiCommon.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 1 clean audit, no sorryAx; 3 linter warnings, not errors).

The fixed point is Brouwer's, from harfe/fixed-point-theorems-lean4 (MIT).

## Statement (`a3_common`)
Setting:
- Finitely many households, issues and states.
- Common beliefs π₀(s) > 0 with Σ π₀ = 1.
- Payoffs R ≥ 0, each issue paying in at least one state.
- Savings S_h > 0 and reserve income y_h > 0.
- Supply `supplyC` with θ, K > 0.

Then there exist weights w, prices q > 0 and holdings u such that:
- u is feasible;
- the first-order conditions hold (reservation price ≤ price, with equality on held issues);
- every issue clears;
- every household's budget holds exactly: Σ_j q_j u_hj = S_h.

A state where **every** issue pays zero is allowed. So this is 713's open item: the reserve replaces storage under joint failure, at the equilibrium level.

## Proof idea
742 reduced D1 to a floor on spending shares, and 747 weakened that floor to a top-face condition. 748 derives the face condition with
w̄_h = T·y_h. Fix an issue j₀, and let h be at its top weight. Then h's reservation price is T·Σ π₀R·y_h/(W_h+y_h) ≤ q_{j₀}. Two cases:
- j₀ is below capacity. Then q_{j₀} ≤ |c|+K/θ.
- j₀ is at capacity. By pigeonhole some household holds ≥ K/n of it, and that household prices it, so q_{j₀} ≤ T·m with m < E[R_{j₀}].

In both cases Σ π₀R·W_h/(W_h+y_h) ≥ E[R] − max(E[R]/2, m) > 0. So Φ_h ≥ φ₀ > 0, where φ₀ does not depend on T or on the other weights. For large T this gives w̄_h Φ_h ≥ S_h.

## Not claimed / OPEN
- **Heterogeneous beliefs.** The comparison between h and the marginal holder then involves the belief ratio, and
  the bound can fail.
- **Uniqueness** of the equilibrium (490 had uniqueness without income; not redone here).
- **Integration into the loops.** Replacing storage by the reserve inside 703/711 is not done (the period equilibrium is now
  available for common beliefs).

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Partly closed by 749: heterogeneous beliefs (749); uniqueness OPEN (single issue: 752).
- Whatever the list does not cover stays OPEN.

## Witness / NEGATIVE backfill

`a3_common_witness` applies `a3_common` by name in the one-household, one-issue, one-state model (`θ = K = 1`, `c = 0`, `π₀ = R = y = S = 1`). `a3_common_without_payoff_NEGATIVE` drops the named hypothesis `hpay` in the same model with `R = 0`: the reservation price is `0`, positive prices force holdings to `0` via the first-order equality, and the budget `q * u = 1` cannot hold. Qualified `#print axioms` lines for both are in the formal file. Note label PROVED already matched the formal header. This backfill was not compiled in this round (no local compile run) and the axiom-audit output is not in evidence here; the compiled status above refers to the pre-existing stage content.
