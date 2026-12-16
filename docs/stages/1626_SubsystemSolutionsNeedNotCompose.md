# Stage 1626 — SubsystemSolutionsNeedNotCompose

# Subsystem solutions need not compose (Stage 1626)

Roadmap Joint Endogenous Equilibrium 1617--1666, Milestone 41,
Stage 1626: `SubsystemSolutionsNeedNotCompose`. This is a separate
draft in `drafts-1617-1666/`; it is integrated in v2.33 into the formal
library and integrated in v2.33. It is the NEGATIVE capstone of Gate A:
household, firm and issuance solutions can each exist, uniquely, for
every supplied input, and pairwise, with no common fixed point.
Stage 1625 is dropped as a duplicate and is not created here.

**The concrete economy.** Three two-regime coordinates, each `Bool`
(`false` is the low regime, `true` the high regime):

* `a`, the household ownership action: uptake of newly issued
  ownership units;
* `p`, the price regime at which units are offered;
* `q`, the issuance regime: the regime in which new units are in
  fact issued to finance investment.

The three subsystem consistency conditions are

* household: `a = householdAction p`, where
  `householdAction p = !p` -- the household takes up units exactly
  in the opposite regime from the offer price, buying only when the
  price regime is low;
* firm: `p = firmPrice q`, where `firmPrice q = q` -- the firm
  offers units at the price regime set by the issuance terms under
  which its investment is financed;
* issuance: `q = issuanceUnits a`, where `issuanceUnits a = a` --
  issuance in fact occurs in the regime of household uptake, since
  issued units finance investment only when households take them up.

A common fixed point is a triple `(a, p, q)` satisfying all three
conditions at once: the same action, price and issuance regime
clearing the household, firm and issuance subsystems simultaneously.
This is the finite form of the joint consistency the later
milestones must prove; it is not a scalar feasibility gap, since
each condition is a subsystem solution condition and the failure is
exactly that the three solution conditions have no common point.

**Results.**

* `household_solvable`, `firm_solvable`, `issuance_solvable`: each
  subsystem has a unique solution for every supplied input. Solved
  separately, at supplied prices, supplied issuance terms or
  supplied uptake, every subsystem is perfectly well behaved.
* `pairwise_compatible`: any two of the three conditions are jointly
  satisfiable, at explicit triples. The obstruction is genuinely
  three-way, not a pairwise inconsistency that a subsystem audit
  would catch.
* `no_common_fixed_point_NEGATIVE`: no triple satisfies all three
  conditions, since together they force `a = !a`.
* `subsystem_solutions_need_not_compose_NEGATIVE`, the headline:
  subsystem existence and uniqueness for every supplied input,
  pairwise compatibility, and no common fixed point, composed in
  one statement with the landed ancestor
  `JointFailure.no_eq_joint` (Stage 698): in the concrete
  joint-failure economy below, where the single project's payoff is
  zero in the single state, there is no period equilibrium at any
  prices and holdings. The ancestor is the same phenomenon in the
  landed base -- a joint condition failing although the subsystem
  objects are all defined -- and the headline derives that leg from
  it rather than restating it.
* `stationary_share_obstruction_concrete`: the numeric instance of
  the same boundary in the Stage 1024 economy's parameters. At
  `α = β = δ = 1 / 2` the stationary saving share pinned by
  household choice is `LabourConverge.sstar (1 / 2) (1 / 2) (1 / 2)
  = 1 / 6`, while stationary capital replacement at capital-output
  ratio `1` requires saving share `δ * 1 = 1 / 2`. The stationary ratio in the pin is `1 / 3`. This check uses `K / Y = 1`. It shows only that the two stated share requirements differ at that checked ratio, although each
  subsystem trajectory exists on its own. This is stated as a
  numeric obstruction only; the stationary pinning theorem itself
  is Stage 1106 and is not re-derived here.

**Supplied-vs-derived table.**

| Quantity | Status in this stage |
|---|---|
| Household, firm, issuance subsystem maps | Supplied as the concrete economy's rules |
| Subsystem solution at each supplied input | Derived: existence and uniqueness proved |
| Pairwise joint solutions | Derived: explicit triples |
| Common fixed point `(a, p, q)` | Derived NEGATIVE: none exists |
| Joint-failure payoff table (zero payoff) | Supplied concrete instance |
| No period equilibrium in that instance | Derived from `JointFailure.no_eq_joint` |
| Parameters `α = β = δ = 1 / 2`, ratio `K / Y = 1` | Supplied stated numbers |
| Stationary share `1 / 6` versus replacement share `1 / 2` | Derived arithmetic from `LabourConverge.sstar` |
| Saving share, fractions, incomes in a joint equilibrium | Not derived; the point is that no joint object exists here to derive them at |

**Status: NEGATIVE, proved as stated.** The claim proved is the
negative one: subsystem solvability, even with uniqueness and
pairwise compatibility, does not imply a common fixed point, so
composition is a fixed-point theorem and not a conjunction of
subsystem theorems. Nothing here shows the joint equilibrium of
the later milestones fails under their stated hypotheses; the
example has no continuity, convexity or contraction structure for
a fixed-point theorem to use, and naming that missing structure
is the content of Gate A.

**Not claimed.** No failure of equilibrium in the Stage 1024
economy under the hypotheses of Stages 1627--1656, no re-derivation
of Stage 1106 stationary pinning, no claim about measured economies,
and no uniqueness or existence statement for any subsystem beyond
the concrete rules above.

Status: NEGATIVE (TOY). Concrete-economy form OPEN. The Boolean model is a toy, not a concrete economy.
