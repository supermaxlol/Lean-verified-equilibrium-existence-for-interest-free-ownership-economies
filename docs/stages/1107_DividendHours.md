# Stage 1107: DividendHours (dividend income inside the hours decision)

File: [`formal/DividendHours.lean`](../../formal/DividendHours.lean) (7 audited declarations; imports `HouseholdSaving`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Status: **PROVED**. Stationary state, positive masses, partial depreciation and grant share below one. Hours equal the stated rule at dividend income. Household optimality beyond that is not concluded.

**Results.**

* `supply_continuous`, `supply_antitone`: labour supplied when each type earns dividends `θ_i L` is continuous and falls as `L` rises.
* `labour_fixed`: with positive masses there is exactly one positive `L` at which labour supplied on those dividends equals `L`.
* `dividend_equilibrium`: at `s*`, the economy has a stationary equilibrium in the sense of Stage 1015 in which every type's non-labour income is its own net dividend `(r - δ) x_i K / μ_i`, hours are optimal given that income, and `β (1 - δ + r) = 1`.

* `no_labour_without_mass_NEGATIVE` (NEGATIVE): without positive masses, `labour_fixed` can fail. Zero mass supplies zero labour at every positive `L`.

**Built on.** Stage 1003 (`lopt`, `lopt_mem`, `lopt_antitone_income`), Stage 1005 (`homogeneous` through `prices_per_worker`), Stage 1008 (`ks_identity`), Stage 1009 (`ks_sstar`), Stage 937 (`golden_rule_d`), Stage 985 (`exists_unique_fixed`, assembling Stages 968-969), Stage 1011 (`lopt_intra`), Stage 1015 (`gamma_star`), Stage 1106.


## Not claimed

Dividends in the hours decision along the transition. The wage-only type of Stage 1006 is dropped: with `λ < 1` every type holds a positive share. All masses are assumed positive. Uniqueness of the whole equilibrium is not claimed; labour is unique given the share split.
