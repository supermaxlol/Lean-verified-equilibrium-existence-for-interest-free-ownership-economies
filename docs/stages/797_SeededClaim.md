# Stage 797 — SeededClaim (the first-date continuation claim, derived from the seeding mechanism)

Status: PROVED

File: [`formal/SeededClaim.lean`](../../formal/SeededClaim.lean) (5). Status: **compiled** (fresh build of the release in CI: 0 errors, 5 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx).

## What it closes

795 priced a supplied continuation map `C`. 797 derives the first-date part of `C` from 791's actual seeding rule,
so for date 1 nothing is assumed about the claim.

## Proved

- **(i) `seed_total`.** Buyers' resources sum to total income plus total holdings times net output per unit:
  `Σ_i res_i = Σ_i y_i + (Σ_i a_i)(x − ℓ)`.
- **(ii) `prorata_income`.** With pro-rata fund shares `ω_i = a_i / Σ a`, buyer `i`'s date-1 reserve income
  `ω_i ρ B₁` equals `a_i · claim(Σ a)`, where
  `claim A s = ρ (max(B − L s, 0) + τ₀ (Σ_i y_i(s) + A (x(s) − ℓ(s)))) / A`.
  So the per-unit claim depends on holdings only through their total.
- **(iii) `claim_nonneg`, `claim_mem`.** Under 791's loss bound, the claim at `supply` is nonnegative in every
  state and lies in the box `[0, M]`, with explicit `M = Σ_s claim(supply) s`.
- **(iv) `seeded_forward`.** By 795 (v), a forward-looking formation equilibrium in which buyers price this derived
  claim exists if and only if 399's cost-demand condition holds when a unit pays `output + claim(supply)`. It is
  unique. No continuity or fixed-point assumption is used.

## Not claimed here

- Claims from date 2 on are not covered here. They are priced in 799–800: the multi-issue date equilibrium is
  continuous in incomes and primitives (800), and with a state-independent certificate the whole stream is priced
  by 795 (iii). With a certificate that reads the state, continuity can fail (`LaterClose.cert_breaks`).
- Pro-rata fund shares are a design choice. With fixed shares `ω` (787's default) the claim is not per-unit and
  795 (v) does not apply.

## Backfill witness and NEGATIVE

- `witness_797`: concrete plan (capacity `10`, cost/buffer/outside `1`) and one-buyer,
  one-state economy (income/output `1`), loss rule constantly `2`, payout share and seed
  contribution each `1/2`; applies `claim_nonneg` and the existence-iff component of headline
  `seeded_forward` by name.
- `negative_797_drop_loss_bound`: same model with loss rule constantly `100`, dropping
  `claim_nonneg`'s named hypothesis `hL` (791's loss bound); per-unit loss `99/10` exceeds
  output `1`, so the derived claim at `supply` is negative.
- Qualified `#print axioms` lines for both declarations were added.
- Label alignment: **mismatch flagged** — this note says PROVED, but the formal header carries
  no Status label to align it to, so the note label is retained only as flagged, not as
  header-confirmed.
- Verification honesty: these backfill additions are **not compiled** (no local build run for
  them) and their axiom audits are **not in evidence**; the compiled/audited counts above
  predate the additions and do not cover them. CI is the verdict.
