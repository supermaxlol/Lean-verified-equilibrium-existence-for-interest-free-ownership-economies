# Stage 1778 - MultiSectorPostWageStability

# Multi-sector, post-wage and stability (Stage 1778)

Integrated in v2.34. Residual 10 of
`RESIDUAL_FEASIBILITY_AUDIT.md`, roadmap stage 1778. This file
imports no neighbouring stage; in particular the canonical joint tuple
of Stage 1770 is not available to import, so the projection
discipline below is stated locally and must be re-stated as a
projection of that tuple at integration. Legs proved in draft
Stages 1723--1725 are recomposed here from the published base,
not imported.

**Canonical discipline.** Primitives (supplied, legitimately): the
sector network `N` with admissibility, household ownership shares
`θ` and wage shares `wsh` as distributions, revenue `R`, the
Stage 1006/1117 hypotheses with patience `β` and depreciation
`δ`, initial capital `K0`, and the issuance rule parameters
`γ, lam, n`. Derived outcomes (never supplied fields): the sector
allocation (the unique gross output serving final demand), the
post-wage income profile at labour share `0`, the dated saving
share, rent and ownership path, and their limits. The stability
hypothesis `hratio` (capital-output ratio convergence on the
owner path) is a named hypothesis of the conditional theorem, not
a supplied field and not discharged here.

**Headline (PARTIAL, conditional).**
`multi_sector_post_wage_stability_PARTIAL`: (i) sector projection
-- the derived allocation is non-negative, serves final demand,
dominates it sectorwise, and is the unique such vector
(Stage 1347 `gross_exists_unique`, `gross_ge_final`); (ii)
post-wage projection -- at labour share `0` income is the
ownership share of revenue and totals revenue
(Stage 251 `AutomationOwnership.income`, `income_total`);
(iii) conditional joint stability -- under ratio convergence
`K_t / Y_t → s* / δ` and equalising issuance `lam < 1` with
issuance bounded below, the triple (dated saving share, ownership
share, rent) converges jointly to `(s*, 1 / n, α / (s* / δ))`,
composing Stage 1117 `share_eq_sstar_iff`, `rk_mul`, `Ko_pos`,
`Yk_pos` and Stage 435 `ShareConvergence.converges`.

**Kill criterion applied.** Roadmap gate for this stage requires
ratio convergence discharged from owner-path dynamics, not
assumed. Unconditional convergence of the owner path `Ko` for
`δ < 1` is not in the base (Stage 1117 states it as not claimed;
Stage 1009 converges the different constant-share path), and
identifying those paths or adding a supplied contraction field
would be a new supplied identification. Per the kill criterion
the convergence leg stays explicitly conditional and the label
is PARTIAL. Sector prices, final demand derived from household
choices, derivation of labour share `0` from firm choice, and
identification of sector gross output with scalar output are
likewise not claimed.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Network `N`, admissibility, final demand inside `N` | Supplied primitives |
| Shares `θ, wsh` summing to `1`, revenue `R` | Supplied distributions / scalar |
| Labour share `0` | Imposed regime restriction, not derived |
| Hypotheses `H`, `β, δ, K0`, issuance `γ, lam, n, x0` | Supplied (base hypotheses) |
| Ratio convergence `hratio` | Named stability hypothesis; conditional, not discharged |
| Sector allocation and uniqueness/domination | Derived (`sectorAllocation`, Stage 1347) |
| Post-wage income `= θ h * R`, total `= R` | Derived in-proof (Stage 251) |
| Joint convergence of (share, ownership, rent) | Derived conditional on `hratio` and `lam < 1` |
| Discharging `hratio`; sector prices; derived final demand; deriving labour share `0`; tuple identification | Not claimed; PARTIAL residual (kill criterion) |

**NEGATIVE.** Pure pro-rata issuance (`lam = 1`) freezes ownership
shares (Stage 435 `pro_rata_fixed`), so from `x0 ≠ 1 / n` there is
no convergence to the equal share: stability is a property of the
equalising rule, not of issuance as such. A second boundary is
retained in the base: productivity is not feasibility
(Stage 1347 `negative_productive_not_feasible`).

**Non-vacuity.** At `α = β = δ = 1 / 2`, `s* = 1 / 6`, the
stationary ratio is `1 / 3` and the dated share at that ratio
equals `s*`; the two-sector witness network is admissible with a
unique serving gross output; post-wage shares `(3 / 8, 5 / 8)` at
revenue `8` give incomes `3` and `5`.

**Status: PARTIAL (conditional). Sector and post-wage legs as
derived projections and joint convergence under named stability
hypotheses proved; discharging ratio convergence and tuple
identification not claimed.**


Fix batch 1667 to 1781: Imports Stage 1770 for witness bridge. Headline identification with canonical tuple OPEN. Label PARTIAL.
## Composition update: Stage 1770 imported

`canonical_tuple_sector_income` states sector allocation,
non-labour income and saving share conclusions at the Stage
1770 tuple, applying `equilibrium_derived_coordinates`.
Identification of the local network, post-wage and stability
legs with that tuple, and convergence of canonical coordinates,
remain OPEN for the mismatches stated in the header. Label
remains PARTIAL.

Update stages 1782 to 1784: canonical sector income leg carries corrected successor saving leg. Label PARTIAL.
