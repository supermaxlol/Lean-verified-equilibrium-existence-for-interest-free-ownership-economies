# Stage 762 — ShockRange

Status: PARTIAL

File: [`formal/ShockRange.lean`](../../formal/ShockRange.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 6 clean audits, no sorryAx).

746's open item: shocks with ρ > 1, where wealth leaves (0,1].

## Results
1. `g_le_one`, `g_pos`: `g = z(2 − z) ≤ 1` always, and `> 0` for `0 < z < 2`.
2. `range_invariant`: for a shock bound `R < 2`, the range `(0, R]` is invariant under every `κ ∈ (0,1)` and every
   shock `0 < ρ ≤ R`.
3. `log_split`, `factor_bounds`: on `(0, R]`, `log g` splits as in 740, and the extra factor `log(2 − (1 − κ)W)` lies in
   `[log(2 − R), log 2]`. These are the two facts 740/746 use to cancel the log-wealth terms and bound the transformed reward.
4. NEGATIVE `ill_posed`: for wealth `W > 2`, the admissible rate `κ = 1 − 2/W` gives next wealth 0 (log reward −∞).
   `reach`: from `W > 1`, `κ = 1 − 1/W` gives `g = 1`, so a shock `ρ > 2` takes wealth above 2.

Meaning: shocks with `1 < ρ ≤ R < 2` keep the model well posed, and the ingredients of 746 hold. With `R ≥ 2` the linear
price-impact law itself fails (wealth can be driven to zero), so this is a limit of the model, not a gap in the proof.

## Not claimed / OPEN
- The full 746 optimality theorem restated on `(0, R]`, `1 < R < 2`, in Lean. The 736 machinery would have to be
  re-instantiated on `(0, R]`; the two facts above are the only places where the bound 1 was used. On paper only.
- Continuous (non-finite) shock distributions (needs expectation over a measure instead of a finite sum).
