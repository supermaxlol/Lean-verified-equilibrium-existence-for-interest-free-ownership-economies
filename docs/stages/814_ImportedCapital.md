# Stage 814 — ImportedCapital (imported hardware replaced as it becomes obsolete, and the foreign-exchange balance)

Status: PROVED

File: [`formal/ImportedCapital.lean`](../../formal/ImportedCapital.lean) (9 theorems; imports Mathlib only). Status: **compiled** for the pre-backfill release version only (fresh build of the release in CI: 0 errors, 0 warnings, 7 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx); the backfill declarations below were not compiled in this round and their axiom-audit output is not in evidence.

## Setting

All amounts are per unit of installed capacity and per period, in foreign units:

- export receipts `p`;
- imported running inputs `o`;
- hardware bought abroad at cost `c > 0` per unit and replaced at the obsolescence rate `δ ∈ [0, 1]`, so replacement
  costs `δ c` per period (812);
- forgone foreign earnings `f ≥ 0`.

A foreign investor pays for the hardware. It is repaid out of a share `β` of the surplus `m = p − o − δ c` and requires
the cost back over `T > 0` periods, with no interest: `c / T` per period per unit.

## Proved

- **(i) `surplus_anti`.** The sustainable surplus `m` falls as obsolescence rises and as the hardware price rises.
- **(ii) `share_star`, `share_least`, `share_mono_delta`.** The least foreign share that repays the hardware is
  `β* = (c / T) / m`, for `m > 0`. It is feasible exactly when `c / T ≤ m`, and it rises with `δ`.
- **(iii) `home_retained`.** At `β*` the surplus kept at home is `m − c / T` per unit.
- **(iv) `nfx_pos_iff`.** The project adds foreign exchange, after the hardware cycle, the investor and the forgone
  alternative, exactly when `p − o − δ c − c / T > f`.
- **(v) `example_site`.** Take receipts 1, running inputs 0.2, and hardware costing 1.5, replaced at 30% a period and
  repaid over 5 periods. The surplus is 0.35, the foreign share is 6/7 (about 0.857), and the site keeps 0.05 per unit.
  At 40% obsolescence the surplus falls to 0.2, which cannot repay the hardware within 5 periods.

## Not claimed

- Prices are constant over the cycle.
- `T` stands for the investor's required payback period. It is a time preference, not an interest rate on a loan.

## Batch H 600 to 899

site_witness_composition ties the site example to share_star, share_least, home_retained and nfx_pos_iff. no_repaying_share_without_surplus_NEGATIVE drops positive surplus in the same model.

## Backfill

Check-first: the witness/NEGATIVE pair (`site_witness_composition`, `no_repaying_share_without_surplus_NEGATIVE`, described under Batch H above) was already present in the source, so this round changed the note only — theorem count 7 to 9. Qualified `#print axioms` lines for both are in the source; they were not compiled in this round and audit output is not in evidence. Label check: the formal header carries no explicit PROVED/PARTIAL label, so the note's Status: PROVED has no header label to align to — mismatch flagged, label retained for the proved headlines.
