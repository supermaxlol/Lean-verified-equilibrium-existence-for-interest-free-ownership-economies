# Stage 631 — KnifeSum

Status: PARTIAL (aligned to the `formal/KnifeSum.lean` file header; this note previously said PROVED — label mismatch flagged)

File: [`formal/KnifeSum.lean`](../../formal/KnifeSum.lean). Axiom audits: 4 qualified `#print axioms` (`KnifeSum.shift_law`, `KnifeSum.io_of_sum`, `KnifeSum.io_of_sum_witness`, `KnifeSum.io_of_sum_hsum_drop_NEGATIVE`); `evidence/axioms/KnifeSum.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first two, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

**Claim.** Any i.i.d. real moves: if ∑ₙ P(|S_n| < ε) = ∞ then a.s. |S_n| < 2ε infinitely often.
**Proof.** Shifted move sequence has the product law (Mathlib `iIndepFun.map_fun_eq_infinitePi_map`) and is future-measurable (617).
A_m = {|S_m|<ε, |S_n| ≥ ε ∀ n ≥ m+k}: each path in at most k of them, so ∑ P(A_m) ≤ k; A_m ⊇ independent product
{|S_m|<ε} ∩ {|S_{m+j}−S_m| ≥ 2ε ∀ j ≥ k}, so P(|S_j| ≥ 2ε ∀ j ≥ k) · ∞ ≤ k, hence 0. Fixed times only.

Limits (actual): `io_of_sum` assumes i.i.d. moves (`hXm`, `hX : iIndepFun`, `hid` identical distribution) on a probability space and the visit-sum hypothesis `hsum : ∑' n, μ {|S_n| < ε} = ∞` as a hypothesis — it is not derived in this stage (that is 633, via 632). No boundedness or moment assumption, but also no conclusion when the visit sum is finite; the conclusion is `|S_n| < 2ε` infinitely often a.s., with the factor `2` as stated, not `|S_n| < ε`.

## Witness and NEGATIVE

Added in this round (none was present). `io_of_sum_witness`: one-point space, Dirac measure, constant zero moves, `ε = 1` (`hsum` checked: every visit probability is `1`); `io_of_sum` applied by name gives `|S n| < 2` infinitely often a.s. `io_of_sum_hsum_drop_NEGATIVE`: same space and `ε = 1`, constant unit moves; `hXm`, `hX`, `hid` retained, named hypothesis `hsum` dropped (visit sum is `1`, since `S n = n`), and the conclusion fails for `n ≥ 2`. The witness/NEGATIVE are degenerate constant-move models: they check non-vacuity and the necessity of `hsum`, not genuine randomness, shift-law content or the factor `2`.
