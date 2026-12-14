# Stage 648: FlatExists. Closes Gap D (strictly quasi-concave version)

Status: PROVED

File: [`formal/FlatExists.lean`](../../formal/FlatExists.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 4 clean audits, no sorryAx; 14 linter warnings, not errors).

**Construction of the flattening `h`:**
- `h = ∑_n a_n T_{2^{-n}}`.
- Each bump is `T_ρ(σ) = K(σ−ρ) + K(−σ−ρ)`, where `K(u) = H(max(u,0))` and `H(u) = u − log(1+u)`.
- The coefficients satisfy `0 < a_n ≤ 2^{-(n+2)}`.

**Properties of `h` (`flat_props` lemmas):**
- `flat_cont`: ½-Lipschitz, hence continuous.
- `flat_slope`: slope below one.
- `flat_zero` / `flat_pos`: zero at 0 and positive elsewhere.
- `flat_strict`: strictly convex, because some bump always reaches beyond any pair of points (`T_strict`).

**Compatibility (`flat_exists`):**
- By Heine–Cantor, `x = trade w k` is uniformly continuous on the compact set `P`.
- Choose `a_n = 2^{-(n+2)} min(1, c δ'_n² / (B+1))`, where `δ'` is the running minimum of the uniform-continuity moduli, `c = ε²/|S|`, and `B` is a bound on the size of the trades.
- With these coefficients, every vanishing bump is skipped and the remaining bumps sum to at most `c (1 − q·p)`.
- This step uses `1 − q·p ≥ dist(p,q)²/2`.

**Assembly (`E_compact`, `strict_debreu`):**
- `E_compact`: the ε-interior of the unit price set is compact.
- `strict_debreu`: take a Walras excess demand that is continuous and bounded on the ε-interior. It is the sum of budget-exhausting trades. Each trade is the UNIQUE choice of a consumer whose utility is continuous, strictly monotone and strictly quasi-concave (stage 647).
- No Lipschitz or Hölder assumption is needed.

**Status of Gap D:**
- CLOSED for strictly quasi-concave preferences.
- OPEN for concave utilities. This variant is not claimed.
