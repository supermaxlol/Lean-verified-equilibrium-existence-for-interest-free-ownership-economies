# Stage 521: DesignCycle

Status: NEGATIVE

File: [`formal/DesignCycle.lean`](../../formal/DesignCycle.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 7 clean audits, no sorryAx).

Label: **NEGATIVE**, under the assumptions below.

Majority votes on designs when beliefs differ.

With common beliefs owners agree (stage 514). Here three owners with equal holdings and log utility have different
beliefs over three states. Design `t` pays 2 in state `t` and 1 in the others. A mixture `a` of the designs pays
`1 + a_s` in state `s`.

(i) `two_designs`: between any two designs one is weakly preferred by at least half of the owners.
(ii) `pure_cycle`: the three designs form a majority cycle: each is beaten by another two to one.
(iii) `no_design`: no design, pure or mixed, is undefeated. Against every mixture some mixture is strictly preferred
      by two of the three owners.

So the unanimity of stage 514 does not extend to different beliefs, and neither does majority rule: a control rule
must restrict the options (two designs at a time, one dimension as in stage 501) or use something other than
majority voting.

Limits: one example, not a characterisation; it shows that no general existence theorem holds.

## Witness/NEGATIVE backfill
- `no_design_witness`: equal mixture `a = ![1/3, 1/3, 1/3]`; every hypothesis checked and `no_design` applied — some admissible mixture is strictly preferred by two owners.
- `no_design_NEGATIVE`: named hypothesis `hs` (weights sum to one) dropped at `a = ![10, 10, 10]` (sum `30`); nonnegativity holds and the conclusion fails — every state pays `40` under `a` (value `log 40 > 2` each), while any admissible mixture has value at most `1/2`.
- Composition: `no_design` composes `always_beaten` (via `beaten_up`/`beaten_down`/`beaten_zero`/`rotate`, resting on `move_gain`/`common_step`) with `eum`. One example, not a characterisation; label stays NEGATIVE, as above.
