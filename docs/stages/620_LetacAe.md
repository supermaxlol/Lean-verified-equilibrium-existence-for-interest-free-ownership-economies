# Stage 620 — LetacAe

Status: PROVED

File: [`formal/LetacAe.lean`](../../formal/LetacAe.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 4 clean audits, no sorryAx; 6 linter warnings, not errors).

An almost-sure Letac principle. Stage 618 required backward compositions to merge at a uniform geometric rate on
every path. Here they need only be Cauchy and merge on a measurable, shift-closed set of paths of full measure.

- `AeContracting T K Ω₀`: K closed, T maps K to itself and is continuous on it; Ω₀ is shift-closed; on Ω₀ the
  backward compositions are Cauchy and any two starts merge.
- `Zl`: the backward limit on Ω₀ (a fixed point elsewhere). `Zl_fixed`: Zl ω = T (ω 0) (Zl (shift ω)).
- `stationary`, `unique` (among laws on K), `converge` (forward chain converges in law from every start in K).
