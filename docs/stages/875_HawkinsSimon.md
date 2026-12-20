# Stage 875 — HawkinsSimon (productive input-output matrices)

Status: PROVED

File: [`formal/HawkinsSimon.lean`](../../formal/HawkinsSimon.lean) (8 audited declarations; imports Mathlib only). This backfill edit was not compiled and no CI verdict for it is in evidence.

## Why this stage

Stage 876 needs to know when a technology `A` can meet every final demand. The classic answer is the Hawkins–Simon condition. It is proved here directly on Mathlib with a min-ratio argument. No Perron–Frobenius theory is used.

## Proved

- **Sign lemma (`nonneg_of_net_nonneg`)**: if `A` is productive and `A x ≤ x`, then `x ≥ 0`.
- **Equivalence (`hawkins_simon`)**: `A` is productive if and only if `1 - A` is invertible with an entrywise non-negative inverse.
- **Quantities (`leontief_unique`)**: for productive `A`, every non-negative final demand has exactly one non-negative gross output `x = A x + c`.
- **Prices (`productive_transpose`, `price_unique`)**: productivity passes to the transpose, so every non-negative value-added vector has exactly one non-negative price vector `p = p A + v`.
- **Test (`productive_iff_solution`)**: `A` is productive if and only if some strictly positive demand can be met.

## Reference

The equivalence follows the statement in Trinh, Le-Phan and Ahn, *The networked input-output economic problem* (arXiv:2412.13564), formalised in `google-deepmind/formal-papers-2024` (`hawkinsSimon_tfae`). The proofs here are independent; no code is copied. See `NOTICE.md`.

## Not claimed

- The other items of the cited equivalence list (spectral radius, leading principal minors).

## Batch H 600 to 899

productive_witness_composition applies leontief_unique and price_unique at the one-good coefficient 1 / 2 matrix. unit_coefficient_not_productive_NEGATIVE drops productivity at coefficient 1 in the same model.
