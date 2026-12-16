# Stage 521: DesignCycle

Status: NEGATIVE

File: [`formal/DesignCycle.lean`](../../formal/DesignCycle.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 5 clean audits, no sorryAx).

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
