# Stage 809 — DebtCascade (a shock passes down a debt chain; ownership carries no default downstream)

Status: PROVED

File: [`formal/DebtCascade.lean`](../../formal/DebtCascade.lean) (8 theorems; imports `ShockIncidence`). Status: **compiled** for the pre-backfill release version only (fresh build of the release in CI: 0 errors, 0 warnings, 6 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx); the backfill declarations below were not compiled in this round and their axiom-audit output is not in evidence.

## Setting

Enterprises `0, 1, 2, …` form a supply chain. Enterprise `k` has its own revenue `Y k ≥ 0` and receives `p k` from
enterprise `k − 1`, with `p 0 = 0`.

- **Debt.** Enterprise `k` owes `k + 1` the face `P k` and pays `min (P k) (Y k + p k)`.
- **Ownership.** Enterprise `k + 1` holds a share `a k ∈ [0, 1]` of `k`'s total receipts and is paid that share.

## Proved

- **(i) `contagion_iff`.** Take one link. The downstream enterprise owes `D2` and has its own revenue `Y2`. It defaults
  exactly when the upstream shortfall `max (P − R1) 0` exceeds its slack `Y2 + P − D2`, however healthy its own output.
- **(ii) `debt_mono`.** A shock that lowers any enterprise's own revenue lowers every payment further down the chain
  (weakly).
- **(iii) `default_passes`.** If `k` defaults, `k + 1` receives strictly less than its face.
- **(iv) `own_nonneg`, `own_never_defaults`.** Under ownership every obligation is at most the payer's receipts. This
  holds at every enterprise and for every revenue profile, so no enterprise in the chain defaults.
- **(v) `own_mono`.** Ownership payments also fall after the shock. The loss still travels down the chain, as smaller
  receipts rather than as defaults.

## Not claimed

- The model has a single chain with no cycles of claims. Cyclic clearing (Eisenberg–Noe) is not proved here.
- Default has no extra deadweight cost in the model. With such costs, debt cascades would be worse still.

## Backfill

`debt_cascade_witness` applies `contagion_iff` by name at `P = 10`, `R1 = 4`, `Y2 = 1`, `D2 = 8`, and `own_never_defaults` by name on the constant chain with revenue `1` and share `1 / 2` at `k = 0`. `own_never_defaults_without_share_le_one_NEGATIVE` drops the named hypothesis `ha1 : ∀ k, a k ≤ 1` of `own_never_defaults` in the same chain (revenue `1`, share `2`). Qualified `#print axioms` lines for both are in the source; they were not compiled in this round and audit output is not in evidence. Label check: the formal header carries no explicit PROVED/PARTIAL label, so the note's Status: PROVED has no header label to align to — mismatch flagged, label retained for the proved headlines.
