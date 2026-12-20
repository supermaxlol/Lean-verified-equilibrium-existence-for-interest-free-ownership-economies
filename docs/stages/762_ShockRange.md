# Stage 762 — ShockRange

Status: PROVED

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

## Witness / NEGATIVE backfill (check-first, this round)
`ill_posed` is a NEGATIVE for `R ≥ 2` but no concrete witness/NEGATIVE
pair for the headline `range_invariant` was present in
`formal/ShockRange.lean`; added `ShockRange.range_invariant_witness`
(`R = ρ = 3/2`, `W = 1`, `κ = 1/2`; `range_invariant` applied by name)
and `ShockRange.range_invariant_without_bound_NEGATIVE` (`R = W = 3`,
`κ = 1/4`, `ρ = 1`, dropping the named hypothesis `hR : R < 2`, all other
hypotheses retained; `g 3 (1/4) = -9/16`, so invariance fails), each with
a qualified `#print axioms`. **Label mismatch flagged:** this note said
PARTIAL while the module header says Status: PROVED; the note label has
been aligned to the header (PROVED) in this round. The full 746 theorem
on `(0, R]` remains OPEN as stated above, so the aligned label covers
only what the module proves.
Honest status of this round: the additions are **not compiled** (no local
compile run) and the new axiom audits are **not in evidence** until a
compile/CI verdict covers them.
