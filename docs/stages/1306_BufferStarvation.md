# Stage 1306 — Buffer starvation

Label: **PARTIAL** (funding threshold and transports proved as
stated; buffer, values and exit cost supplied primitives, no
buffer accumulation dynamics derived).
18 declarations, each with qualified `#print axioms`.
Module: `BufferStarvation.lean` (integrated; CI compiles the library).

## Question

Stage 1303 priced leaving (leave in preference iff gain exceeds
exit cost); 1304 is optimality, 1305 coordination. This stage
is the third channel: funding. Savings/liquid buffer below the
exit cost means the agent cannot leave even when the gain
strictly exceeds the cost — wants to, cannot pay. Liquidity
lock-in is kept distinct from the other channels throughout.

## Results

- `CanFund`, `ActuallyLeaves`, `BufferLocked` — funding is
  `exitCost i ≤ buffer i`; actually leaving is Stage 1303
  `Leaves` plus funding; buffer-locked is preference without
  funding (distinct from 1303 `LockedIn`, where staying is
  preferred).
- `actuallyLeaves_iff`, `buffer_locked_iff` — exact thresholds:
  gain above cost and buffer at least cost (endpoint included);
  gain above cost and buffer below cost.
- `actuallyLeaves_mono_buffer` — larger buffer never loses a
  funded exit.
- `exit_payment_cannot_exceed_buffer` — Stage 1211
  `call_cannot_extract_beyond_liquid` transported to a
  one-agent call (need = exit cost, liquid = buffer): no
  payment schedule bounded by the buffer meets a cost above it.
- NEGATIVE `wanting_not_leaving` — strict gain, strict desire,
  no move, and not `LockedIn` either: affordability binds, not
  optimality.
- NEGATIVE `observed_stay_not_contentment` — same incumbent
  10, cost 2, buffer 1/2: alternative 13 wants-and-cannot,
  alternative 11 locked in by preference; identical observed
  stay, opposite reasons.
- `zero_capital_buffer_locked` — Stage 1129
  `no_capital_stays` + `share_frozen`: zero capital stays zero
  every date, buffer zero, any positive cost locks in by
  construction whatever the gain.
- `zero_share_buffer_locked` — Stage 1260
  `zero_absorbing_no_grant`: zero share at full pro rata stays
  zero, holdings zero every date, same conclusion on the
  joined path.
- `grant_floor_funds_exit` — Stage 1260 `grant_exit_shares`
  floor: holdings at least
  `(1 - lam) * γi / card I / (1 + γi) * Kcap`; when that covers
  the exit cost (floor size needed, as the covering
  inequality) the exit is funded without a prior buffer.
  Incidence is incumbent dilution (1260), stated.
- NEGATIVE `credit_for_exit_reintroduces_debt` — borrowing the
  shortfall at gross rate above one is a fixed obligation
  above the amount borrowed; at gain 3, cost 2, buffer 1/2,
  rate 3, debt-financed net gain is −2 against unfunded net
  gain 1. Borrowed exit is Milestone 8 R1 debt; incidence is
  1296's subject, named not assumed away.
- `buffer_starvation_witness` — incumbent 10, alternative 13,
  gain 3, cost 2: buffer 1/2 cannot leave, buffer 2 (endpoint)
  leaves; zero-capital worker at Stage 1260 numbers (holdings
  0, buffer-locked; one grant date holdings exactly 1 via
  `zero_exit_witness`, funding cost 1). All hypotheses
  discharged with numbers.

## Supplied vs derived

| Item | Supplied/Derived | Source/notes |
|---|---|---|
| Arrangement values | Supplied |  |
| Exit cost | Supplied |  |
| Buffer | Supplied | No accumulation dynamics |
| Grant regime parameters | Supplied |  |
| Gross rate in the credit leg | Supplied |  |
| Funding threshold | Derived |  |
| Monotonicity | Derived |  |
| Zero-capital/zero-share lock-in at every date | Derived |  |
| Floor covering condition | Derived |  |
| Shortfall premium arithmetic | Derived |  |

## Not claimed

Dynamic optimality (1304), coordination (1305), governance
protection (1307), credit availability or equilibrium pricing
(Milestone 8), entry/exit of types (open, per 1260), any real
economy number.

## Risks

Not compiled locally (no oleans for the import chain); CI first
compiler. Fix-forward spots: `let`-bound `CapitalCall` unfolding
in `exit_payment_cannot_exceed_buffer` (`simp [c]` on share sum
and liquid sum, `show` defeq on `c.liquid`), anonymous-
constructor flattening in `wanting_not_leaving` /
`grant_floor_funds_exit`, beta redexes in witness `norm_num`
goals, named args on section-implicit citations
(`zero_absorbing_no_grant (I := I)`, `grant_exit_shares (I := I)`,
`call_cannot_extract_beyond_liquid (ι := Fin 1)`,
`no_capital_stays`/`share_frozen` with `α β Y K` supplied),
`zero_exit_witness.2.1` projection index for the holdings
leg.

## Backfill audit (routine, additions only)

The thematic witness/NEGATIVE pair was already present
(`buffer_starvation_witness`, `wanting_not_leaving`,
`observed_stay_not_contentment`), but no witness applying the
headline by name together with a same-model NEGATIVE dropping
one named hypothesis was explicit. Added, additions only, no
weakening and no label upgrade (still PARTIAL):
`wanting_not_leaving_witness_1306` applies
`wanting_not_leaving` by name at incumbent `10`, alternative
`13`, cost `2`, buffer `1 / 2`; `negative_drop_hbuf_1306`
drops the named hypothesis `hbuf` at buffer `2` (gain
hypothesis still holds, agent actually leaves, not
buffer-locked). Each carries a qualified `#print axioms`.
Declaration count above corrected from 16 to 18. Not compiled
locally; CI is the verdict.
