# Stage 1107: DividendHours (dividend income inside the hours decision)

File: [`formal/DividendHours.lean`](../../formal/DividendHours.lean) (9 audited declarations; imports `HouseholdSaving`). Not compiled in this backfill round; no CI verdict in evidence. Label **PROVED** aligned to the formal header; no mismatch, no upgrade.

Status: **PROVED**. Stationary state, positive masses, partial depreciation and grant share below one. Hours equal the stated rule at dividend income. Household optimality beyond that is not concluded.

**Results.**

* `supply_continuous`, `supply_antitone`: labour supplied when each type earns dividends `θ_i L` is continuous and falls as `L` rises.
* `labour_fixed`: with positive masses there is exactly one positive `L` at which labour supplied on those dividends equals `L`.
* `dividend_equilibrium`: at `s*`, the economy has a stationary equilibrium in the sense of Stage 1015 in which every type's non-labour income is its own net dividend `(r - δ) x_i K / μ_i`, hours are optimal given that income, and `β (1 - δ + r) = 1`.

* `no_labour_without_mass_NEGATIVE` (NEGATIVE): without positive masses, `labour_fixed` can fail. Zero mass supplies zero labour at every positive `L`.
* `witness_dividend_equilibrium`: witness applying `dividend_equilibrium` by name at one type with mass, leisure weight and saving fraction `1`, `A = 1`, `α = δ = β = 1 / 2`, `lam = 0`, so `sstar = 1 / 6`; `dividend_equilibrium_NEGATIVE` drops the single named hypothesis `hμ` (positive masses) in the same model with mass `0`, where clearing forces `L = 0` against `L_pos`.

**Built on.** Stage 1003 (`lopt`, `lopt_mem`, `lopt_antitone_income`), Stage 1005 (`homogeneous` through `prices_per_worker`), Stage 1008 (`ks_identity`), Stage 1009 (`ks_sstar`), Stage 937 (`golden_rule_d`), Stage 985 (`exists_unique_fixed`, assembling Stages 968-969), Stage 1011 (`lopt_intra`), Stage 1015 (`gamma_star`), Stage 1106.


## Not claimed

Dividends in the hours decision along the transition. The wage-only type of Stage 1006 is dropped: with `λ < 1` every type holds a positive share. All masses are assumed positive. Uniqueness of the whole equilibrium is not claimed; labour is unique given the share split.
