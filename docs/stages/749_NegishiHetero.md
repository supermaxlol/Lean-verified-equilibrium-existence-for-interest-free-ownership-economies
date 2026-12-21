# Stage 749 — NegishiHetero: the A3 equilibrium with reserve income exists (heterogeneous beliefs)

Status: PROVED

File: [`formal/NegishiHetero.lean`](../../formal/NegishiHetero.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 1 clean audit, no sorryAx; 1 linter warning, not errors).

The fixed point is Brouwer's, from harfe/fixed-point-theorems-lean4 (MIT).

## Statement (`a3_hetero`)
Same model as 748, with the difference that each household has its own beliefs π_h > 0 (Σ_s π_h = 1).

The assumptions are:
- finitely many households, issues and states;
- payoffs R ≥ 0, with each issue paying in some state;
- savings S_h > 0;
- reserve income y_h > 0;
- supply `supplyC` with θ, K > 0.

Under these assumptions there exist weights, prices q > 0 and holdings u such that:
- the holdings are feasible;
- the first-order conditions hold, with equality on every issue a household holds;
- every issue clears;
- every household's budget Σ_j q_j u_hj = S_h holds.

Joint failure is allowed: there can be a state in which every issue pays zero. This result generalises 748 and removes 748's restriction to common beliefs.

## Proof idea
Fix an issue j₀. Let E_h = Σ_s π_h R_{sj₀}. Scale each household's top weight by its own valuation: w̄_h = T·y_h/E_h. With this scaling, every household's reservation price at zero holdings is exactly T.

Now take a household h at its top weight, with B_h = Σ π_h R·y_h/(W_h+y_h). Its reservation price satisfies T·B_h/E_h ≤ q_{j₀}. The price q_{j₀} is bounded above in two cases:
- **Below capacity:** q_{j₀} ≤ |c|+K/θ ≤ T/2.
- **At capacity:** by pigeonhole (748 `big_holder`), some household k holds at least K/n. That household prices the issue at no more than T·m_k/E_k ≤ T·ρ, where ρ = max_k m_k/E_k < 1.

So B_h ≤ M·E_h with M = max(1/2, ρ) < 1. It follows that Φ_h ≥ (1−M)E_h/R̄ > 0. This bound does not depend on T or on the other households' weights, so for T large enough 747's face condition holds.

## Not claimed / OPEN
- **Uniqueness** of the equilibrium.
- **Loop integration:** replacing storage with the reserve inside the 703/711 loops is not done.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Partly closed by 752: uniqueness for one issue (752); two or more issues OPEN.
- Whatever the list does not cover stays OPEN.

## Update 2026-12-02 (stage 753)
The uniqueness item with two or more issues and reserve income is closed by 753 `MultiIssueUnique` (compiled): state wealth, weights, prices of held issues, volumes and the 751 savings path are unique.

## Update 2026-12-02 (stage 754)
Loop integration is closed by 754 `ReserveMaster` and 754b `ReserveNetMaster` (compiled): the reserve replaces storage in the 703/711 loops. With 752/753 (uniqueness) every OPEN item of this note is now settled.

## Witness / NEGATIVE backfill

`a3_hetero_witness` applies `a3_hetero` by name in the one-household, one-issue, one-state model (`θ = K = 1`, `c = 0`, `π = R = y = S = 1`). `a3_hetero_without_payoff_NEGATIVE` drops the named hypothesis `hpay` in the same model with `R = 0`: the reservation price is `0`, positive prices force holdings to `0` via the first-order equality, and the budget `q * u = 1` cannot hold. Qualified `#print axioms` lines for both are in the formal file. Note label PROVED already matched the formal header. This backfill was not compiled in this round (no local compile run) and the axiom-audit output is not in evidence here; the compiled status above refers to the pre-existing stage content.
