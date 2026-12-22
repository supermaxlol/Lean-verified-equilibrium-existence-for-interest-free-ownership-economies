# Patient workers who save: the joint fixed point (reversal 5, second part)

Module: `CompleteLoopHouseholds.lean`. Label: **PROVED** when labour sits with the most patient
households; the mixed constrained case is not built. Author: Shehzad Ahmed.

Households have patience `β_j`, labour share `ℓ_j` and starting claims `x0_j K0`. They are log
savers who value their future net wages (human wealth). Human wealth depends on the capital path,
which depends on everyone's saving: a joint fixed point.

| Result | Content |
| --- | --- |
| `humanWealth_fixed_point` | Gate D for this economy: the value of the capital path solves `s = ∑ (g x0_j K0 + ℓ_j ω s)/den_j` uniquely. |
| `household_optimal` | Each household's plan beats every no-borrowing plan up to `β^T/(1-β)` at every horizon. |
| `patient_labour_no_borrowing` | If every household with labour is a most patient household, claims are never negative. |
| `households_close` | Capital from `K0`, positive, at most `K0`; claims clear; budgets; saving equals investment; goods balance with the levy; price clears; institution in K_I; consumption positive; optimality; no borrowing under `PatientLabour`. |
| `household_witness` | Worker with patience `9/10` and all the labour: claims rise from 1000 to `40500/19`. |
| `fails_without_patient_labour` | Patiences swapped: the worker borrows (claims `-3650` at date 1). |
