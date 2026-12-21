# Stage 1085: AccessFinance (access to assets and finance)

File: [`formal/AccessFinance.lean`](../../formal/AccessFinance.lean) (7 audited declarations; imports Mathlib, `IssuanceLevers`, `GrantKeepsEveryone`). Evidence status for this backfill round: not compiled, no CI verdict in evidence.

**Results.**

* `whole_unit_excludes` (NEGATIVE): with whole units only, wealth below the price buys nothing.
* `fractional_access`, `fractional_proportional`: fractional units give every positive wealth a positive holding, in proportion to what it put in.
* `pooled_access`: a pooled fund's shares sum to one.

* `fractional_floor_composition`: `fractional_access` composed with Stage 933's `floor_mono_933`, applied in the proof; witness at `P = 4`, `m = 1`, `n = 2`, `lam = 1/2`; NEGATIVE drops `lam < 1` (`lam = 2`) and floor monotonicity fails. `floor_pos_904` and `floor_zero_933` remain aliases not used in proofs.

**Built on.** Stages 904 (`floor_pos_904`), 933 (`floor_mono_933`, `floor_zero_933`).

Status: the formal header states no PROVED/PARTIAL label (transaction costs of fractional ownership and credit for whole units are not claimed there; `whole_unit_excludes` is labelled NEGATIVE there). Label mismatch flagged: this note previously said **PROVED**, which has no counterpart in the formal header; no label is upgraded or asserted beyond the header. Witness and NEGATIVE were already in-file (`fractional_floor_composition_witness`, applying `fractional_floor_composition` by name at `P = 4`, `m = 1`, `n = 2`, `g1 = 0`, `g2 = 1`, `lam = 1 / 2`, and `fractional_floor_composition_NEGATIVE`, dropping the named hypothesis `hl` (`lam < 1`) at `lam = 2` while the other hypotheses still hold), so this round changed only this note (label alignment; count verified 7).

## Not claimed

Transaction costs, or credit for buying whole units.
