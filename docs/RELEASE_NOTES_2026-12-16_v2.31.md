# Release v2.31 — 2026-12-16

Stages up to 1316 integrated. 1,162 Lean modules, 9,323 audited
declarations. Fresh CI build of the whole library: 0 errors,
0 warnings in formal modules, no sorryAx, standard axioms only.
Stages 1317 onwards remain separate drafts, not in this release.

## Changed, widened and weakened statements

Sourced items only, from the fix-round changelog and programme
records. Three unsourced items from preparation are excluded.

1. Stage 1176 issuance rate strengthened to `0 < lam`.
2. Stage 1155 price regimes restated in product form; weaker at
   the boundary, true there. Stage 1164 matched.
3. Stage 1178 expenditure share sign corrected.
4. Stage 1183 constrained saving direction corrected.
5. Stage 1199 identification claim withdrawn, counterexample kept.
6. Stage 1228 capture trigger corrected to crossing one half.
7. Stage 1244 principal theorem vacuous as landed, claim
   withdrawn; Stages 1248-1256 replace assumed consistency with
   derived conditions.
8. Stages 1248-1251 named strengthenings in the repair.
9. Stage 1253 access superseded by Stage 1268.
10. Stage 1266 explicit in-menu hypotheses.
11. Stage 1277 closedGraph_sum compact containment named.
12. Stage 1277 FirstCountableTopology hypothesis added.
13. Stage 1285 floor characterisation corrected.
14. Stage 1287 beta and adoption hypotheses; supplied
    randomisation device, not a ballot game.
15. Stages 1280/1282 module names.
16. Stage 1290 witness panel instead of a single witness.
17. Stage 1174 iff parenthesisation restored.
18. FundingPortfolio non-negative distribution added.
19. MarkovGovernance adoption probabilities in [0,1] added.
20. Three MarkovGovernance statements pinned to finite holders.
21. Acceptance and boundaries parenthesisation restored.
22. Entrenchment widened to paths visiting finitely many
    constitutions.
23. ZeroCapitalExit witness annotated to Nat.
24. IssuanceFloorFixedPoint floorOf marked noncomputable.
25. Stage 1260 vacuous as landed; repaired.
26. Stage 1283 false as stated; repaired.
27. Stage 1212 miss leg restated.
28. Stage 1205 reserve refill gross/net restated.
29. ESC worked example restated to one done event preserving
    5 + 3 = 8.

Erratum. Changed statement: `gammaI_ctxOf` in `OwnershipShareMap.lean` now requires `[Nonempty J]`. The old form had no such instance hypothesis. The new form adds it.
