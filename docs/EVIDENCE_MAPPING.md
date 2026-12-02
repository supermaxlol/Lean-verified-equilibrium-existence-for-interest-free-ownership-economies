# Evidence mapping (stage 532)

What the proofs cover and what they do not.

| Real-world fact | Enters the model as | Who supplies it | What the proofs say | What they do NOT say |
|---|---|---|---|---|
| A project's condition was met (escrow release, stage 530) | `cond : Bool` | Attesters, by the `k`-of-`n` rule (532) | Settlement follows the attested value; conservation holds either way | That the condition was really met |
| An adverse event occurred (claims, 508/524) | Filed claim `f`, settled by the vote | Claimants, checked by attesters | Exaggeration never raises the final payment (HonestClaims) | That a loss occurred or was sized correctly |
| Revenue `r` arrived (530) | Real number `r ≥ 0` | Firm accounts, audited | Total rises by exactly `r` | That the accounts are accurate |
| Firm assets on failure (529) | `A ≥ 0` | Liquidator or auditor | Payout order, pro rata, conservation | That `A` is the true value |
| State of nature `s` each period | `ω t` | Attested data feed | Paths exist and are unique given `ω` | That `ω` was reported truthfully |

Rules:
1. Every outside fact enters as an input. No theorem proves a real event happened.
2. Correct settlement requires honest attesters: at least `k` truthful when the event happened, fewer than `k`
   false when it did not (532 iii–iv). That is an assumption about people and institutions.
3. Mathematical consistency does not establish legal, Shariah or social legitimacy. Those need review by the
   relevant authorities.
