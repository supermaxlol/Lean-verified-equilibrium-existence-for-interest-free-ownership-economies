# Stage 1624 — JointDomainCompactConvex

# Joint domain compact convex (Stage 1624)

Roadmap Joint Endogenous Equilibrium 1617--1666, Milestone 41,
Stage 1624: `JointDomainCompactConvex`. This is a stage integrated in v2.33 in
`drafts-1617-1666/`; it is integrated into the formal library in v2.33 and
integrated in v2.33. Stage 1625 is dropped as a duplicate of the landed
correspondence regularity stage and is not created here.

**Question.** Earned compactness and convexity of the joint
state-action-price domain, with supplied truncation cap `b.Kmax`, not disguised as
economics.

**Results.** The headline theorem `joint_domain_compact_convex_PARTIAL`
composes four landed results in one statement, at one parameter
object, one governance menu, one set of domain bounds, one canonical
state and one endogenous state:

* `ViabilityAndDomainBounds.stock_path_bounds` (Stage 1323), through
  `stock_mem_earnedCap`: a depreciating stock with non-negative dated
  investment whose cumulative investment to every date is at most a
  stated budget `B` lies at every date in `Set.Icc 0 (x 0 + B)`. The
  cap `earnedCap (x 0) B` is therefore earned from the opening stock
  and the cumulative investment budget; it is not an assumed
  truncation number. The headline requires the two domain caps to be
  exactly these earned caps for the goods and compute stock paths.
* `ComputeFeasibleStateInvariant.feasible_nonempty_compact_convex`
  (Stage 1238): at the truncation read off the domain bounds, the
  stock/share/price projection `jointDomain` is nonempty, compact
  and convex.
* `EconomicallyAdmissibleDomain.inDomain_iff_admissible_and_caps`
  (Stage 1322): admissibility at the floors read off the bounds,
  plus the two cap clauses, is exactly invariant-domain membership
  together with cumulative solvency and hours in the endowment. The
  caps are thereby isolated as the only truncation artefacts; every
  other clause is an economic or institutional constraint.
* `InvariantDomainAndTruncation.truncation_derived` (Stage 1254):
  a domain state is feasible at the derived truncation and the price
  box is the singleton at unit cost, so the price coordinate of the
  joint domain is pinned, boxed using supplied caps including `b.Kmax`.

The NEGATIVE `unbounded_investment_no_cap_NEGATIVE` shows the
cumulative investment budget hypothesis cannot be removed: with zero
depreciation and unit investment at every date the stock path is the
date itself and leaves every stated cap, although it satisfies the
stock recursion and non-negativity that `stock_path_bounds` assumes.
Compactness is therefore earned only relative to a cumulative
investment budget; admissibility alone, which carries floors and no
caps, does not bound either stock above. The concrete witness
`witness_concrete` checks the earned-cap lemma at stated numbers.

**Supplied-vs-derived table.**

| Quantity | Status in this stage |
|---|---|
| Parameters `par`, validity, governance menu | Supplied; composed, not derived |
| Domain bounds `b` (floors and caps) | Supplied as an object; caps must equal the earned caps below |
| Opening stocks `x 0`, `y 0` | Supplied initial state |
| Cumulative investment budgets `budgetX`, `budgetY` | Supplied hypotheses; this is the remaining supplied bound |
| Earned caps `earnedCap (x 0) budgetX`, `earnedCap (y 0) budgetY` | Derived from opening stock plus budget by `stock_path_bounds` |
| Compactness, convexity, nonemptiness of `jointDomain` | Derived by composition with Stage 1238 |
| Admissibility versus caps separation | Derived by composition with Stage 1322 |
| Price coordinate | Derived singleton at unit cost by Stage 1254; positivity of unit cost supplied |
| Saving share `s`, fractions, non-labour incomes | Not present; nothing here derives them |

**Status: PARTIAL.** The joint domain is compact and convex at caps
earned from opening stocks and cumulative investment budgets, and the
price coordinate is the derived unit-cost singleton. What is not
earned is the budget itself: no result here derives a cumulative
investment bound from reproduction, viability or household saving in
the Stage 1024 economy, and the NEGATIVE shows some such bound is
necessary. Until a later stage derives the budget from the joint
system, calling these caps fully endogenous would overclaim.

**Not claimed.** No fixed point, no equilibrium existence, no
upper hemicontinuity (Stage 1325, folded into Stage 1647), no
compactness or convexity of budget, book, governance or claims
components, no derivation of the cumulative investment budgets, and
no claim that the caps are non-binding at a solution.
