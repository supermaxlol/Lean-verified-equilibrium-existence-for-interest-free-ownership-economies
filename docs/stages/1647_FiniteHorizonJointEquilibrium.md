# Stage 1647 - FiniteHorizonJointEquilibrium

# Finite-horizon joint equilibrium (Stage 1647)

Roadmap Joint Endogenous Equilibrium 1617--1666, Stage 1647:
`FiniteHorizonJointEquilibrium`. stage integrated in v2.33; integrated in v2.33 into
the formal library and integrated in v2.33. Classified COMPOSE by the
overlap audit, with the highest duplicate risk in the programme:
finite-horizon endogenous existence at a same-legs tuple is already
proved in the compute regime (Stages 1256, 1321, 1326), and
correspondence regularity with its Kakutani readiness is already
assembled (Stage 1325, folded from dropped Stage 1625). This file
therefore does not restate existence. Its headline joins, in one
statement, what those stages hold separately: a deterministic
equilibrium family at every finite horizon from one initial state,
with the Stage 1318 household binding package and derived aggregate
saving, funding, settlement-equals-investment, unit-cost clearing,
simplex shares and both accumulation legs at every date before
every horizon; the same existence reached through the characterised
viability kernel of Stage 1326, so the supplied good set is shown
inside a canonical set; the infinite path Stage 1256 constructs
alongside; a Kakutani fixed point of the Stage 1325 economic
best-response correspondence; and, on the Stage 1024 side at full
sale, settled bids equal to investment, to `e.s` times output, and
reproducing next shares, joined to the tuple's investment cash at
every date by one named identification family. No state, selection,
saving concept, successor map, correspondence or settlement amount
is redefined.

**What is derived, and what is not.** Aggregate saving at every
date of every horizon is derived, not supplied: `savingsAt` is the
mass-weighted sum of type saving, each type saving its marginal
rate at its own patience and the tuple's goods return times its
derived income (Stage 1318). That derived saving plus retained
cash funds the allocation and settlement with no external term,
settlement cash equals investment cash, the price is the unit-cost
pin with a clearing selection at that price, shares are on the
simplex and reproduce by the saving-then-issuance step alongside
both capital legs (Stage 1321). The initial state lies in the
characterised `KernelViableForever` kernel and finite equilibria exist
from kernel membership alone (Stage 1326). The Kakutani choice is
a best response to its own identified signal (Stage 1325). What
remains supplied is exactly the boundary the audit names: the good
set whose closure Stage 1256 assumes (its whole-domain form is
open), the identification family joining Stage 1024 settled bids
to tuple settlement cash at every horizon and date, the supplied
share `e.s` inside the settled amount, the retained-earnings and
distribution coordinates, and every Kakutani input Stage 1325
names as supplied -- the compact convex container, the continuous
choice-to-signal identification landing in the truncated domain,
and containment of best-response values. Price formation beyond
the unit-cost pin, derivation of `e.s`, `e.κ`, `e.m` in the
Stage 1024 economy, and governance inside the fixed point are not
claimed; the NEGATIVE shows the headline economic
correspondence itself is empty when the regularity taste
clause is dropped. Governance inside the fixed point remains
OPEN: the Stage 1325 empty-menu governed product is a
governance remark, not the NEGATIVE of this stage.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters `par` (including fields `par.s`, `par.κ`, `par.m`, `par.βi`, `par.μ`), validity `V`, menu, domain bounds `b`, floors `hbK`, `hbKc` | Supplied |
| Good set `Good`, its closure `hGood`, initial state `s0 ∈ Good` | Supplied hypothesis (Stage 1256); whole-domain closure open, kernel maximality derived below |
| Stage 1024 economy `e` (including supplied `e.s`, `e.κ`, `e.m`), validity `Ve`, equilibrium paths, full sale `e.lam = 1` | Supplied; grant regime excluded, its shortfall is Stage 1646's NEGATIVE |
| Identification family `hid`: at every horizon, tuple from `s0` and date, Stage 1024 settled bids equal tuple settlement cash | Supplied hypothesis; this is the join, and it is not derived |
| Kakutani data `cpar`, `trunc`, `hreg`, container `K` with convexity, compactness, nonemptiness, identification `signalOf` with continuity, domain landing and value containment | Supplied, exactly as Stage 1325 names them |
| Retained earnings, distribution, issuance rate and used rule coordinates of each selection | Supplied selection coordinates; retention choice is Stage 1645 |
| Equilibrium family at every finite horizon from `s0`, per-date binding package, derived aggregate saving and its non-negativity, funding, settlement equals investment, unit-cost price with clearing selection, spending identity at positive output, simplex, successor shares, both accumulations | Derived (Stages 1321, 1318) |
| `s0 ∈ KernelViableForever`; finite equilibria at every horizon from kernel membership | Derived (Stage 1326 `good_subset_viableForever`, `finite_existence_from_kernel`) |
| Infinite path from `s0` with per-date domain, regime, consistency, clearing at unit cost and derived steps | Derived (Stage 1256 `endogenous_equilibrium_exists`); limit preservation is Stage 1648 |
| Kakutani choice `x ∈ K` with `x.1 ∈ economicBR cpar (signalOf x.1)` | Derived (Stage 1325 `kakutani_ready_of_supplied_identification`, folded Stage 1625) |
| Settled bids equal Stage 1024 investment, issue price times issuance rate, and `e.s` times output, positive; priced issue gives next shares; settled bids equal tuple investment cash at every date | Derived (Stage 1121, conditional on `hid` for the last); `e.s` inside it remains supplied |
| Derivation of `hid`, of `e.s`, `e.κ`, `e.m`, of the good-set closure, of the Kakutani container, identification and containment; price formation beyond the pin; governance in the fixed point | Not claimed; Stages 1630, 1634, 1656, 1657; governance in the fixed point OPEN |

**NEGATIVE.** `full_taste_no_kakutani_choice_NEGATIVE`: in the
same Stage 1325 economic correspondence as the headline
Kakutani leg, with the same container, signal identification
landing in the truncated domain and positive price floor,
dropping the supplied regularity clause
`householdTheta < 1` for full taste `householdTheta = 1`
empties `economicBR` at every identified signal (Stage 1325
`economicBR_empty_of_household_full_taste`), so no Kakutani
choice exists. The taste clause inside `hreg` is therefore
load-bearing for the headline fixed-point leg.

**Non-vacuity.** `witness_concrete` reuses Stage 1321
`deterministic_witness`: an equilibrium tuple exists at concrete
coordinates (labour `1 / 4`, compute quantity `1`, output `4`,
capitals `1`) with settlement, simplex and unit-cost price legs.
The good set, the Stage 1024 economy, full sale, the
identification family and the Kakutani data are not witnessed
there and remain supplied.

**Status: PARTIAL (COMPOSE).** Finite-horizon joint equilibrium
is proved in the conditional form tabled above: existence at
every horizon with derived household saving, funding, settlement,
clearing and ownership reproduction at every date, kernel-sourced
existence, the Stage 1256 infinite path, a Kakutani best-response
fixed point, and Stage 1024 settlement joined to investment cash
under the named identification. This is not an unconditional
joint fixed point in the Stage 1024 economy, and it is
differentiated from Stages 1256/1321 only by the derived-saving,
kernel, Kakutani and Stage 1024 legs joined here; the supplied
objects above keep the label PARTIAL.


## Priority 2 hollow headline audit

Status: PARTIAL. The headline is a supplied, projection, consistency or bridge bundle where the name now says so.
It is not a derivation of the supplied objects.
Deriving those objects at one tuple, or proving the sharp form where a margin form is used, is OPEN.
