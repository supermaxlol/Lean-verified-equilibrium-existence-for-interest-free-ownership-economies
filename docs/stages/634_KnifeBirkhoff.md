# Stage 634 — KnifeBirkhoff

Status: PARTIAL (aligned to the `formal/KnifeBirkhoff.lean` file header, whose status line claims only that this port is compiled in the library on the pinned toolchain; this note previously said PROVED — label mismatch flagged)

File: [`formal/KnifeBirkhoff.lean`](../../formal/KnifeBirkhoff.lean). Axiom audits: 3 qualified `#print axioms` (`KnifeBirkhoff.birkhoffErgodicTheorem'`, `KnifeBirkhoff.birkhoffErgodicTheorem'_witness`, `KnifeBirkhoff.birkhoffErgodicTheorem'_hf_drop_NEGATIVE`); `evidence/axioms/KnifeBirkhoff.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

**Claim.** Birkhoff pointwise ergodic theorem: f measure-preserving on a probability space, φ integrable ⇒ (1/n)∑_{k<n} φ∘f^k → E[φ | invariant σ-algebra] a.e.
**Provenance.** Port of the sorry-free Lean 4 proof `pointwise-birkhoff` (Lucas Viana Reis, Oliver Butterley, Pietro Monticone; Apache-2.0; https://github.com/lua-vr/pointwise-birkhoff) from Lean v4.20 to the pinned toolchain. Mathematics theirs; license + NOTICE in `third_party/`.

Limits (actual): `birkhoffErgodicTheorem'` assumes `hf : MeasurePreserving f μ μ` on a probability space and `hΦ : Integrable Φ μ`; the limit is `invCondexp μ f Φ = μ[Φ | invariants f]`, not a constant — constancy needs ergodicity (635). The mathematics is the ported upstream proof (see Provenance), not an original contribution of this programme; non-measure-preserving `f`, non-integrable `Φ` and infinite measure spaces are not covered.

## Witness and NEGATIVE

Added in this round (none was present). `birkhoffErgodicTheorem'_witness`: `Bool` with Dirac measure at `true`, `f = id`, `φ = fun b => if b then 0 else 1` (`hf`, `hΦ` checked in the proof); headline applied by name. `birkhoffErgodicTheorem'_hf_drop_NEGATIVE`: same space, measure and `φ`, but `f = fun _ => false`; `hΦ` retained, named hypothesis `hf` dropped (`f` sends the Dirac mass at `true` to `false`), and the conclusion fails at `true`: averages are `(n-1)/n ≥ 1/2` for `n ≥ 2` while `invCondexp` at `true` is `0` (invariant σ-algebra of a constant map is `⊥`). The models are two-point/Dirac: they check non-vacuity and the necessity of measure preservation, not the maximal-inequality argument.
