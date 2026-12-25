# Strict read of newest 8 files, 2026-12-25

Summary saved from the reading round. Full file/line report text was
not saved to a workspace file; this is the worst-first summary only,
marked as such. Read whole: headers, definitions, statements,
NEGATIVEs, witnesses. Proofs skimmed, imports spot-unfolded.
Guessed: nothing.

Files: CompleteLoopRulePath, CompleteLoopPool, CoreFirmLives,
CoreIdleYearly, CorePartPrices on main 49bf9c62;
CompleteLoopPathVote, CompleteLoopBorrowLimit,
CompleteLoopLoansUsed on claude/rules-people-choose-efxbpb ccdbe097.

Worst findings:
- CoreFirmLives witness gives loss at most, not strictly less.
- CorePartPrices has no market-clearing theorem.
- CompleteLoopPool covers full pooling only.
- CoreIdleYearly drops the labour condition and restricts to no closures.
- CompleteLoopRulePath all_plans_stand assumes outcomes.
- CompleteLoopPathVote lender NEGATIVE only at quota 1/2;
  alone-decides unstated.
- CompleteLoopBorrowLimit room_helps lacks best/feasible assumptions.
- CompleteLoopLoansUsed NEGATIVE is allocation-scoped only.

No false formal statement found. Risks are header and doc glosses.
