# Stage 526: DesignRule

Status: PROVED

File: [`formal/DesignRule.lean`](../../formal/DesignRule.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 4 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

When majority voting over three or more designs has a winner.

Stage 521 shows that, with different beliefs, every mixture of three designs can be beaten by a two-thirds
majority. Here the designs are ordered on a line (for example by the share paid to outside claimants) and each
voter's preference is single-peaked: it rises up to the voter's favourite design and falls after it.

(i) `low_median`, `median_exists`: the lower weighted median of the favourites is a weighted median;
    `low_mono`: it rises weakly when every favourite rises.
(ii) `median_undefeated`: the weighted median is beaten by no design, by any majority of weight.
(iii) `beats_iff`: no design strictly beats the median.

Limits: single-peakedness is an assumption about preferences; stage 521's preferences are not single-peaked. Ties
are counted for the median. Designs are finite and ordered.
