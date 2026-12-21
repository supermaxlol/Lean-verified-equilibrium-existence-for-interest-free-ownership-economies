# Stage 609 — KnifeLevy

Status: PARTIAL

File: [`formal/KnifeLevy.lean`](../../formal/KnifeLevy.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 4 clean audits, no sorryAx; 11 linter warnings, not errors). Witness/NEGATIVE backfill below adds 2 further `#print axioms` lines (6 in source); those two audits and any new linter warnings are pending CI verification, not yet clean.

It imports stage 604 `KnifeLattice` and
Mathlib's martingale Borel–Cantelli.

Closes step (c) of stage 604 in Lean **without the strong Markov property**. Fixed times suffice.

* `residue`: if `P n` holds infinitely often then, for some residue `r`, `P (kL + r)` holds for infinitely many `k`.
* `levy_io`: let `V t` be adapted, and let `E t` be measurable at time `t + L`, independent of the past at `t`, and
  of probability exactly `p > 0`. Then almost surely, `V` infinitely often implies `V ∩ E` infinitely often.
  Proof: along times `kL + r`, `P(V ∩ E next | present) = p · 1_V`. Then Lévy's conditional Borel–Cantelli
  (Mathlib `ae_mem_limsup_atTop_iff`) applies, together with `Set.limsup_eq_tendsto_sum_indicator_atTop`.
* `word_prob`: for i.i.d. integer moves, "the next `L` moves spell `w`" has probability `∏ P(X = w_i)` at every
  time, and is independent of the past (`future_indep`, via `indep_iSup_of_disjoint`).
* `lattice_return`: suppose the integer moves are i.i.d., a positive and a negative move each have positive
  probability, and every integer is a sum of positive-probability moves (`hreach`; measure in units of the gcd of
  the support, by 604 `closure_eq`). Suppose also the walk a.s. visits some point infinitely often (`hio`, from
  594 + 604 `visited_io`). Then the walk hits `0` infinitely often, almost surely.

Lean scope: 594's window recurrence enters as the hypothesis `hio`. Linking 594 + 604(a) to `hio` (via the
real-valued ratio `S n · h`), and deriving `hreach` from the gcd normalisation, are routine glue that is not written.

Still OPEN: Chung–Fuchs (arbitrarily small windows, incommensurate moves; Durrett's elementary proof planned as its
own stage).

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 617, 633: Chung–Fuchs / incommensurate windows.
- Nothing in this note stays OPEN.

## Witness and NEGATIVE (backfill)

* `lattice_return_witness`: the fair-coin product model of stage 563 (`KnifeSpread.witnessμ`), moves
  `witnessX i x = ![-1, 1] (x i)`, i.i.d. `±1` steps. `hpa`/`hpb` hold with probability `1/2` each,
  `hreach` holds since `±1` generate `ℤ`, and `hio` is supplied for this model by stage 594
  (`KnifeReturn.ae_returns_witness`, `|S n| ≤ 1` at arbitrarily late dates a.s.) with stage 604
  (`KnifeLattice.visited_io`). `lattice_return` applied by name: return to `0` at arbitrarily late
  dates, almost surely.
* `lattice_return_hX_drop_NEGATIVE`: same measure and same one-period `±1` law, but `corrX` reads
  coordinate `0` at every date with signs `+, +, -, +, -, …`, dropping `hX : iIndepFun X μ`
  (`hXm`, `hid`, `ha`, `hb`, `hpa`, `hpb`, `hio`, `hreach` retained in the statement; `¬ iIndepFun`
  is proved via `word_prob`). The walk alternates between `v` and `2v`, visits `v` at every odd date,
  and never returns to `0` after date `0`: the conclusion fails without independence.

Limits: the witness discharges `hio` and `hreach` only for the concrete `±1` walk, using 594+604. The
general glue noted above (linking 594 + 604(a) to `hio` for a general lattice walk, and deriving
`hreach` from the gcd normalisation) is still not written in this stage. Label stays PARTIAL.
Audit count in source: 6 `#print axioms` lines (4 previously clean, 2 new pending CI).
