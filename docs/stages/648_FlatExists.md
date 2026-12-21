# Stage 648: FlatExists. Closes Gap D (strictly quasi-concave version)

Status: PARTIAL (aligned to the `formal/FlatExists.lean` file header; this note previously said PROVED — label mismatch flagged)

File: [`formal/FlatExists.lean`](../../formal/FlatExists.lean). Axiom audits: 6 qualified `#print axioms` (`FlatExists.flat_strict`, `FlatExists.flat_exists`, `FlatExists.E_compact`, `FlatExists.strict_debreu`, `FlatExists.strict_debreu_witness`, `FlatExists.strict_debreu_hW_drop_NEGATIVE`); `evidence/axioms/FlatExists.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 4, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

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

Limits (actual): `strict_debreu` assumes `ε > 0` (`hε`), `M ≥ 0` (`hM`), the `ε`-interior `E ε` nonempty (`hne`), Walras' law on `E ε` (`hW`), the bound `|z q k| ≤ M` on `E ε` (`hz`) and continuity of each `z · k` on `E ε` (`hzc`) — continuity of `z` is essential here, unlike stage 637. Gap D is closed for strictly quasi-concave utilities only; concave utilities remain OPEN and are not claimed.

## Witness and NEGATIVE

`strict_debreu_witness`: one good (`Fin 1`), `ε = 1` (so `![1] ∈ E 1`), `z = 0`, `M = 0`; `strict_debreu` applied by name. `strict_debreu_hW_drop_NEGATIVE`: same `ε` and `E 1` with `z = fun _ _ => 1`, `M = 1`; `hne`, `hz`, `hzc` retained, `hW` dropped (`dot ![1] (z ![1]) = 1`), and the decomposition already fails at `p = ![1]`, `s = 0`, where the single trade is `0 ≠ 1`. The witness has `z = 0`, so it does not exhibit a nonzero excess demand.
