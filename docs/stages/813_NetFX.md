# Stage 813 — NetFX (net foreign-exchange contribution under ownership and under debt)

Status: PROVED

File: [`formal/NetFX.lean`](../../formal/NetFX.lean) (13 theorems; imports `ShockIncidence`). Status: **compiled** for the pre-backfill release version only (fresh build of the release in CI: 0 errors, 0 warnings, 11 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx); the backfill declarations below were not compiled in this round and their axiom-audit output is not in evidence.

## Setting

All amounts are in foreign units, per state `s` with probability `π s`:

- export receipts `FXR s`;
- imported running inputs `FXI s`;
- the foreign earnings given up by not using the same resources another way, `FXO s ≥ 0`. This is zero for energy that
  genuinely has no other outlet.

The project's gross foreign surplus is `G s = FXR s − FXI s`. The net contribution is `NFX = FXR − FXI − FXF − FXO`, where
`FXF` is what the foreign financier takes out:

- with a foreign ownership share `β ∈ [0, 1]`, `FXF s = β · max (G s) 0`;
- with foreign debt service `F ≥ 0`, `FXF s = F` in every state.

## Proved

- **(i) `nfx_own_eq`, `nfx_own_nonneg_iff`.** In states with `G ≥ 0`, `NFX_own = (1 − β) G − FXO`. This is nonnegative
  exactly when the forgone earnings are at most the surplus kept at home.
- **(ii) `stranded_own`, `stranded_debt_neg_iff`.** With energy that has no other outlet (`FXO = 0`), ownership never
  drains foreign exchange in a state with `G ≥ 0`. Debt drains it exactly in the states with `G < F`.
- **(iii) `own_minus_debt`, `low_state_better`, `high_state_worse`.** `NFX_own − NFX_debt = F − β max G 0`. So ownership
  adds more foreign exchange exactly in the states where `β max G 0 < F`, which are the bad states, and less in the good
  ones.
- **(iv) `equal_expected`.** If the foreign financier is paid the same in expectation, `β E[max G 0] = F`, the expected
  contribution is the same under both contracts. What differs is which states carry the outflow.
- **(v) `min_share`, `min_share_least`, `retention`.** A foreign investor who requires expected receipts `Q` joins with
  the least share `β* = Q / E[max G 0]`. This is feasible exactly when `Q ≤ E[max G 0]`, and the expected surplus kept at
  home is `E[max G 0] − Q`.

## Not claimed

- The exchange rate and foreign prices are given. Stage 810 also takes `e` as exogenous.
- `FXO` must be measured against a stated alternative use.
- No claim is made about economy-wide welfare.

## Backfill

`netfx_witness` applies `nfx_own_eq`, `nfx_own_nonneg_iff`, `stranded_own`, `low_state_better`, `min_share` and `retention` by name at `β = 1 / 4`, `G = 8`, `O = 2`, `F = 3`, `Q = 2`, `M = 8`. `nfx_own_eq_without_nonneg_surplus_NEGATIVE` drops the named hypothesis `hG : 0 ≤ G` of `nfx_own_eq` in the same model (`β = 1 / 4`, `G = -4`, `O = 2`). Qualified `#print axioms` lines for both are in the source; they were not compiled in this round and audit output is not in evidence. Label check: the formal header carries no explicit PROVED/PARTIAL label, so the note's Status: PROVED has no header label to align to — mismatch flagged, label retained for the proved headlines.
