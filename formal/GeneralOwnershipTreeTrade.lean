/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import GeneralOwnershipClaimTrade

set_option linter.unusedSectionVars false

/-!
# Depth-two dated-commodity strip trade with definitional production dividends, sector best response, and joint same-price round

Status: headline PROVED as stated, PARTIAL as general Module 1.
The headline does not assert that holdings differ from initial
holdings or that any trade occurs. It is vacuous as a trade
statement when the sector set `K` is empty or a singleton with
the single holding forced by clearing, and in general the
equilibrium holdings may equal `theta`. The witness below is a
specialisation in which the chosen root holdings do differ; that
difference is a witness fact, not a headline conclusion.

The tree has a root node, intermediate shock nodes `d`, and leaf
nodes `(d, e)`. Households choose root consumption, intermediate
consumption at every `d`, root holdings `alpha0 i k`, and
contingent intermediate holdings `alpha1 i d k` jointly in one
root budget. `alpha0` and `alpha1` are unlinked dividend strips
chosen at the root: `alpha0` pays only the intermediate dividend
and `alpha1 d` pays only the leaf dividend below `d`. There is no
resale, no rebalancing trade after `d` is known, no link forcing
`alpha1` to be bought out of `alpha0`, no separate
intermediate-node budget, no borrowing constraint at `d`, and no
Euler equation. Root claim prices `q0 k` and contingent
intermediate claim prices `q1 d k` are existential Arrow prices
for root-traded strips, derived by composing
`ArrowDebreu.Economy.competitive_equilibrium` by name on the
extended commodity space. They are not spot prices, are not
asserted to equal `GeneralOwnershipSequential.claimValue`, and no
resale receiver is claimed. Leaf goods are unpriced: leaf
consumption is leaf endowment plus leaf dividends in kind, and
the leaf endowment carries no budget charge. There is no
terminal stock value and no root dividend.

Dividends are definitional from a primitive stock path, not
chosen production. Sector `k` has primitive stocks `stockRoot`,
`stockMid d`, `stockLeaf d e`, an operator `Δ`, and a function
`F`. The dividend at an intermediate node is defined as
`divMid k d g = F k (stockMid k d) g`, and at a leaf as
`divLeaf k d e g = F k (stockLeaf k d e) g`. `F` is unrestricted
except nonnegativity on nonnegative stock and positivity
somewhere at the primitive stocks; a constant `F` is allowed, so
dividends need not respond to stock at all. No production input
is deducted anywhere, so double counting is permitted: the same
stock can pay a dividend at the intermediate node and again at
the leaf with no input charged at either node. `Δ` is arbitrary
with no hypotheses at all in `TreeEconomy`; depreciation is a
label only, and `Δ` can create stock, since nothing bounds
`Δ k s` by `s`. The required investment `reqRoot` and `reqMid`
is the componentwise minimum formal leg sustaining the primitive
stock path: one shared maximum over all branches below the node,
so investment is sized for the worst branch and any excess stock
on other branches is free disposal, not a chosen quantity.
Initial owners pay this leg through reduced root and
intermediate goods endowments in proportion to `theta`, under
per-good per-household affordability hypotheses stronger than a
value affordability condition. There is no sector agent and no
sector budget in the headline: firms are `Empty` in `toArrow`,
the investment receiver as an agent is NOWHERE, and sector
profit is NOWHERE in the headline.

Strong hypotheses, named. `theta_pos` says every household owns
every sector initially. Dividend positivity somewhere at every
sector and node is load-bearing for positive claim prices `q0`
and `q1`. Affordability is per good and per household, stronger
than value affordability. Root and intermediate endowments are
positive for every household and good. Utility is continuous,
concave and strictly monotone over the whole plan space. There
are no probabilities on shocks: nodes are dated commodities, not
states weighted by a measure.

Closing claim of the headline, exactly: joint choice of
consumption and both dividend strips in one root budget, exact
clearing of root goods, intermediate goods and both strips,
positive Arrow prices, budget exhaustion, and aggregate
intermediate and leaf consumption naming the whole definitional
dividend bundles. It is not sequential resale, not sector
choice, and not a spot market at intermediate or leaf nodes.

Sector choice round (R2), separate from the headline.
`SectorTech` mirrors `GeneralOwnership.ProdEconomy` technology
on the depth-two tree: `Δ` continuous, monotone, nonnegative,
below stock and concave; set-valued output map `Φ` with
nonnegative outputs, zero output feasible, zero stock allowing
only zero output, convex closed graph through
`GeneralOwnership.productionGraph`, output bound and investment
cap. `treeFeasible` chooses intermediate and leaf stocks, root
and intermediate investment, and intermediate and leaf outputs
in `Φ k stock 0`. `sector_best_response` is PROVED as stated and
PARTIAL as sector choice: at supplied node state prices with
positive root and intermediate prices and nonnegative leaf
prices, a capped feasible tuple maximises `sectorProfit`, profit
is nonnegative, and investment equals the `reqRoot` and `reqMid`
minima for the chosen stocks, reusing `reqRoot_le_of_feasible`,
`stockMid_le_reqRoot`, `reqMid_le_of_feasible` and
`stockLeaf_le_reqMid` by name. Prices are supplied, not derived
from household equilibrium; there is no household equilibrium
and no alpha trade in R2. Investment is stock-building only with
no current production input, output is `Φ k stock 0`, the bound
and cap are primitives, and no monotonicity of `Φ` in stock is
assumed. The sector witness has nonzero required investment at
both legs and profit `7` at unit prices. The cap NEGATIVE shows
only that dropping the cap destroys compactness of the feasible
set in the witness technology; it does not show a maximiser
fails to exist.

Joint same-price round (R3), PARTIAL.
`joint_household_sector_same_prices` composes
`TreeEconomy.tree_trade_equilibrium_exists` and
`sector_best_response` by name. Households jointly choose
consumption and both alpha strips optimally and clear root
goods, intermediate goods and both strips at positive Arrow
prices, and at the same endogenous root and intermediate
prices every sector tuple is capped feasible, maximises
`sectorProfit`, has nonnegative profit and invests exactly the
required minima for its chosen stocks. Compatibility of the
depreciation operator and root stock is a named hypothesis.
Leaf prices are supplied nonnegative, not derived, because
leaf goods are unpriced in the headline. Sector choice does
not feed back into dividends, stocks or clearing, so this is
not a firm equilibrium: chosen stocks and outputs need not
equal the primitive stock path and definitional dividends.
`sectorProfit_eq_dividend_value_add_gaps` splits profit into
dividend value less household-paid required investment value,
counted once, plus exact output-less-dividend and
sector-investment-less-paid-investment gap terms. Only under
the assumed stock and output match in the final conditional
conjunct do the gaps vanish, sector investment equal the
household-paid leg and profit equal dividend value less paid
investment. The match is assumed there, not derived. A fixed
point in which sector output is the dividend bundle while
alpha holdings multiply it, a bilinear term, remains OPEN,
as do a firm equilibrium with sector choice inside the
household economy, endogenous leaf prices, resale and
rebalancing. `joint_witness` applies the R3 theorem by name
to `witnessEconomy` and the compatible `jointWitnessTech`.
`joint_consistency_NEGATIVE` drops compatibility and the
match in the same witness types: sector best response at unit
prices invests `1` and earns profit `7`, while household-paid
required root investment is `0` and dividend value less paid
investment at unit prices is `6`, so separate optima do not
derive consistency and counting both without the match would
double count.

Leak table, headline.
* Root and contingent intermediate strip purchases: PAID by
  buyers to selling households through the root budget; aggregate
  net purchases are zero by exact strip clearing with initial
  holdings summing to one.
* Intermediate and leaf dividends: created in kind by the
  definition `F k stock` and PAID in kind to strip holders;
  production cost is NOWHERE, no input is deducted, and double
  counting across nodes is permitted.
* Required investment: PAID as a deduction from initial owners
  goods endowments in proportion to `theta`; the receiver as an
  agent is NOWHERE, and sector profit is NOWHERE.
* Leaf endowment budget charge: NOWHERE. Initial stock payment,
  terminal stock value and root dividend: NOWHERE. Excess stock
  above the shared branch maximum, depreciation loss and
  production input: NOWHERE.
* Resale proceeds, capital gains, issuance proceeds and leaf
  spot purchases: NOWHERE, and none is claimed.

Leak table, R2 sector choice.
* Sector output value in `sectorProfit`: output buyer NOWHERE.
* Investment cost in `sectorProfit`: investment supplier
  NOWHERE. Stock slack value, initial stock payment, terminal
  stock value and profit receiver: NOWHERE.

Leak table, R3 joint same-price round.
* Alpha strip purchases and household-paid required
  investment: PAID as in the headline, receiver as an agent
  NOWHERE. Dividends: PAID in kind to strip holders by
  definition, production cost NOWHERE.
* Sector output value and investment cost in `sectorProfit`:
  output buyer NOWHERE, investment supplier NOWHERE, profit
  receiver NOWHERE. The gap terms in
  `sectorProfit_eq_dividend_value_add_gaps` are CANCELS only
  under the assumed stock and output match; without it they
  are unpaid differences, not payments.
* Leaf price value, stock slack value, initial stock payment
  and terminal stock value: NOWHERE. No quantity is counted
  twice in the identity: profit is dividend value less paid
  investment plus gaps, and the gaps are exactly the part
  with no payer or receiver.

Witness. Two households, one sector, shocks `Bool` at both
levels, one good, initial holdings one half each, unit
endowments, unit stock at every node, identity `Δ` and constant
unit `F`, so required investment is zero and every dividend is
one by definition. This witness is a strip specialisation only:
production and investment are vacuous in it, since constant `F`
does not respond to stock and `req` is zero. Applying the
headline by name and joint optimality forces chosen root
holdings `(1, 0)` for the intermediate strip and `(0, 1)` for
each leaf strip. Both strips are chosen at the root; there is
no resale at the intermediate node. No unique price is claimed.

NEGATIVE. A standalone scalar accounting analogue, not the same
model: unit endowments, zero investment, initial holdings one
quarter each summing to one half. Exact goods clearing, exact
strip clearing, budget exhaustion and positive strip prices
cannot hold together, since aggregate budgets leave half the
strip value unpaid. Optimality is not assumed in the NEGATIVE.
The headline cannot drop the holdings sum hypothesis because
`theta_sum` is a structure field of `TreeEconomy`, not a
hypothesis of the headline theorem; the scalar analogue is the
available check that the accounting is load-bearing.

Excess demand assembly round (R5), PARTIAL.
`joint_excess_demand_equilibrium_exists` assembles the R4
ingredients by name on the merged `JointEconomy` structure:
sector investment is charged once to initial owners through
joint wealth, sector output is paid in kind once through
alpha holdings multiplying sector output, excess demand and
the exact Walras identity are proved, and a Kakutani fixed
point gives boxed household optimality, sector profit
maximality at simplex prices and supplied leaf prices, and
free disposal clearing. Prices may be zero, the household
box may bind, budget exhaustion and exact clearing are not
claimed, leaf prices are supplied, cap affordability is a
strong named hypothesis, and sector profit receiver is
NOWHERE. Full statement, leak table, witness and cap
affordability NEGATIVE are in the R5 section at the end of
the file.

Box nonbinding round (R6), PARTIAL.
`joint_boxLarge_equilibrium_exists` upgrades the R5 tuple
under `jointBoxLarge`: the box bound exceeds total root
endowment, total intermediate endowment at every node, and
strip supply one. Then the box is strictly nonbinding at
the equilibrium allocation, root and intermediate goods
prices are positive, budget exhaustion and unboxed
household optimality hold, root and intermediate goods and
positive price strips clear exactly, and sector investment
equals the required minima for the chosen stocks. Strip
prices are not positive unconditionally: each strip price
is positive or the corresponding sector output is
identically zero, and exact clearing of every extended
commodity holds after labelled reallocation of zero price
strips to initial holdings, with plan and value unchanged.
Leaf prices are supplied, the sector cap may bind, cap
affordability and `jointBoxLarge` are strong named
hypotheses, and sector profit receiver is NOWHERE. Full
statement, leak table, witness and box largeness NEGATIVE
are in the R6 section at the end of the file.

Cap large round (R7), PARTIAL.
`sector_capLarge_best_response` removes the sector cap
where it is large at the prices in question: under
`sectorCapLarge`, the cap value at root prices and at
every intermediate price exceeds the value of the output
bound at intermediate and leaf prices, a capped profit
maximiser from `sector_best_response` by name is strictly
below the cap at both investment legs and maximises
profit over every uncapped feasible tuple, so removing
the cap changes neither maximiser nor maximum. The joint
form `joint_boxLarge_capSlack_uncapped` composes
`joint_boxLarge_equilibrium_exists` by name and gives
uncapped sector optimality conditional on strict cap
slack at the equilibrium tuples; slack there is not
derived, and cap affordability points against cap
largeness at equilibrium prices. Leaf prices remain
supplied: leaf goods are not in the extended commodity
space and leaf consumption has no choice or budget
charge, so no household leaf demand exists from which to
derive them, and endogenous leaf prices remain OPEN.
Full statement, leak table, witness and cap largeness
NEGATIVE are in the R7 section at the end of the file.

Leaf goods market round (R8), PARTIAL.
`leaf_market_equilibrium_exists` makes the model change left
OPEN in R7: leaf goods are root-traded dated commodities
mirroring intermediate goods, households choose leaf goods
jointly with root and intermediate goods and both strips in
one root budget, leaf consumption is chosen leaf goods plus
the leaf dividend in kind, and the leaf endowment is charged
in wealth at the derived leaf price under the named
hypothesis `hendowLeaf_pos`. Leaf prices are positive derived
Arrow prices jointly normalised with all other prices, exact
leaf clearing holds against aggregate leaf endowment, and
the leaf strip price is at most leaf dividend value by
replication, with equality OPEN.
`leaf_market_sector_same_prices` composes the headline with
`sector_best_response` by name at the derived prices and
retains the conditional uncapped conclusion from
`sector_capLarge_best_response` by name. Sector choice does
not feed back into dividends or clearing, joining the leaf
commodity to the Kakutani fixed point of R5 to R7 remains
OPEN, and sector profit receiver is NOWHERE. Full statement,
leak table, witness and leaf endowment positivity NEGATIVE
are in the R8 section at the end of the file.

Kakutani leaf join round (R9), PARTIAL.
`jointLeaf_boxLarge_equilibrium_exists` joins the leaf
commodity to the joint Kakutani fixed point: leaf goods
are commodity coordinates on the enlarged simplex, leaf
prices are endogenous, sector output feeds dividends and
clearing at the same fixed point, investment is charged
once to initial owners, output is paid in kind once on
top of chosen goods, leaf endowment is charged in wealth
at derived leaf prices, the Walras identity is exact, the
box is nonbinding under `jointLeafBoxLarge`, root,
intermediate and leaf goods prices are positive, root,
intermediate and leaf goods and reallocated strips clear
exactly, strip prices obey the dichotomy and are at most
dividend value by replication with equality OPEN, and
conditional uncapped sector choice holds under
`sectorCapLarge` at derived prices or strict cap slack.
Resale, rebalancing, intermediate budgets and Euler
equations remain OPEN, and sector profit receiver, output
buyer and investment supplier are NOWHERE. Full statement,
leak table, witness and box largeness NEGATIVE are in the
R9 section at the end of the file.

Strip equality, resale and rebalancing round (R10), PARTIAL.
`jointLeaf_interior_strip_equality` composes
`jointLeaf_boxLarge_equilibrium_exists` by name and closes
strip price equality under named scaled interiority of
chosen goods at any one household: reverse replication
gives dividend value at most strip price, and the headline
replication bound gives the reverse. Explicit rebalancing
and resale bundle trades keep the plan unchanged, change
value by exactly trade size times strip price less dividend
value, are value neutral at equality in both directions,
and zero-sum resale across households preserves every
aggregate coordinate and each plan. Interiority is not
derived, and sequential spot resale, intermediate node
budgets and Euler equations remain OPEN. Sector profit
receiver, output buyer and investment supplier are
NOWHERE. Full statement, leak table, witness, standalone
equality witness and interiority NEGATIVE are in the R10
section at the end of the file.

Sharp dichotomy, node accounting and profit incidence
round (R11), PARTIAL.
`jointLeaf_sharp_dichotomy_node_budget_profit` composes
`jointLeaf_boxLarge_equilibrium_exists` by name and
retains sector maximality: partial dividend value on
each household held support at most strip price at most
full dividend value for both strips, the sharp price
dichotomy with strict discount only at a corner and gap
at most missed value, interiority implying equality,
exact root and intermediate node leg accounting with no
per-node budget balance asserted, strip holdings
financing plan dividends up to exact gap terms, and
sector profit incidence into theta net strip proceeds
plus dividend gaps, with theta profit in wealth only
under strip equality. The strict corner example shows
a strict strip discount and a per-node budget deficit
under exact clearing, so interiority and per-node
budget balance are not derivable from current
primitives. Sequential spot resale, a per-node split of
the root strip price and a differentiable Euler
equation remain OPEN. Full statement, leak table,
witness and NEGATIVE are in the R11 section at the end
of the file.

Sequential node spot budget disaggregation round (R12),
PARTIAL.
`jointLeaf_sequential_spot_equivalence` composes
`jointLeaf_boxLarge_equilibrium_exists` by name on the
reallocated exact clearing allocation and disaggregates
the Arrow equilibrium into a root spot budget and one
spot budget below each intermediate node. Spot prices
are derived from Arrow prices under the supplied
normalisation that node goods prices sum to one in spot
units, leaf goods are traded forward at the intermediate
node, contingent strips are bought at the root and
resold or marked to market at the node, and supplied
zero-sum node transfers, unrestricted in sign with no
borrowing constraint and no issuer in the model, make
every spot budget an equality. Sequential budgets imply
the Arrow budget with transfers and contingent
purchases cancelling, and optimality over the
sequential feasible projection holds. This is not
genuine sequential equilibrium existence, not sequential
price formation, and not per-node budgets derived
without the supplied transfers: the corner NEGATIVE
shows the false node budget fails at transfer zero for
every admissible contingent holding. The root strip
has no per-node price split, dividends are paid in kind
once and are not cash budget entries, investment is
theta deducted once in spot resources, sector profit
reaches initial owners through theta net strip proceeds
with theta profit only under strip equality, and resale
neutrality holds only at equality with post-trade
nonnegativity. Full statement, leak table, witness and
NEGATIVEs are in the R12 section at the end of the
file.

-/

noncomputable section

open scoped BigOperators

namespace GeneralOwnershipTreeTrade

open GeneralOwnershipClaimTrade (rootValue claimPortfolioValue)

variable {I K D L G : Type*} [Fintype I] [Fintype K] [Fintype D]
  [Fintype L] [Fintype G] [Nonempty I] [Nonempty D] [Nonempty L]
  [Nonempty G] [DecidableEq D] [DecidableEq G] [DecidableEq K]

/-- Nodes of the depth-two tree: root, intermediate shock `d`, and
leaf `(d, e)`. -/
abbrev Node (D E : Type*) := Unit ⊕ D ⊕ (D × E)

/-- Extended root-traded commodities: root goods, intermediate
goods, root claims, and contingent intermediate claims. -/
abbrev Commodity (G D K : Type*) :=
  G ⊕ ((D × G) ⊕ (K ⊕ (D × K)))

/-- Componentwise minimum formal investment leg sustaining every
intermediate stock from the root stock under the arbitrary
operator `Δ`: one shared maximum over all intermediate branches,
so branches below the maximum carry excess stock by free
disposal. `Δ` has no hypotheses here and can create stock. -/
def reqRoot (Δ : K -> (G -> ℝ) -> G -> ℝ) (stockRoot : K -> G -> ℝ)
    (stockMid : K -> D -> G -> ℝ) (k : K) (g : G) : ℝ :=
  max 0 ((Finset.univ.image
    fun d => stockMid k d g - Δ k (stockRoot k) g).max'
    (Finset.image_nonempty.mpr
      ⟨Classical.arbitrary D, Finset.mem_univ _⟩))

/-- Componentwise minimum formal investment leg at node `d`
sustaining every leaf stock below `d`: one shared maximum over
all leaf branches, excess stock on other branches by free
disposal. `Δ` is unconstrained and can create stock. -/
def reqMid (Δ : K -> (G -> ℝ) -> G -> ℝ)
    (stockMid : K -> D -> G -> ℝ)
    (stockLeaf : K -> D -> L -> G -> ℝ) (k : K) (d : D) (g : G) : ℝ :=
  max 0 ((Finset.univ.image
    fun e => stockLeaf k d e g - Δ k (stockMid k d) g).max'
    (Finset.image_nonempty.mpr
      ⟨Classical.arbitrary L, Finset.mem_univ _⟩))

theorem reqRoot_nonneg (Δ : K -> (G -> ℝ) -> G -> ℝ)
    (stockRoot : K -> G -> ℝ) (stockMid : K -> D -> G -> ℝ)
    (k : K) (g : G) : 0 ≤ reqRoot Δ stockRoot stockMid k g :=
  le_max_left _ _

theorem reqMid_nonneg (Δ : K -> (G -> ℝ) -> G -> ℝ)
    (stockMid : K -> D -> G -> ℝ)
    (stockLeaf : K -> D -> L -> G -> ℝ) (k : K) (d : D) (g : G) :
    0 ≤ reqMid Δ stockMid stockLeaf k d g :=
  le_max_left _ _

theorem stockMid_le_reqRoot (Δ : K -> (G -> ℝ) -> G -> ℝ)
    (stockRoot : K -> G -> ℝ) (stockMid : K -> D -> G -> ℝ)
    (k : K) (d : D) (g : G) :
    stockMid k d g
      ≤ Δ k (stockRoot k) g + reqRoot Δ stockRoot stockMid k g := by
  have h : stockMid k d g - Δ k (stockRoot k) g
      ≤ reqRoot Δ stockRoot stockMid k g := by
    refine le_max_of_le_right ?_
    exact Finset.le_max' _ _
      (Finset.mem_image.mpr ⟨d, Finset.mem_univ d, rfl⟩ :
        stockMid k d g - Δ k (stockRoot k) g
          ∈ Finset.univ.image
            (fun d => stockMid k d g - Δ k (stockRoot k) g))
  linarith

theorem stockLeaf_le_reqMid (Δ : K -> (G -> ℝ) -> G -> ℝ)
    (stockMid : K -> D -> G -> ℝ)
    (stockLeaf : K -> D -> L -> G -> ℝ)
    (k : K) (d : D) (e : L) (g : G) :
    stockLeaf k d e g
      ≤ Δ k (stockMid k d) g
        + reqMid Δ stockMid stockLeaf k d g := by
  have h : stockLeaf k d e g - Δ k (stockMid k d) g
      ≤ reqMid Δ stockMid stockLeaf k d g := by
    refine le_max_of_le_right ?_
    exact Finset.le_max' _ _
      (Finset.mem_image.mpr ⟨e, Finset.mem_univ e, rfl⟩ :
        stockLeaf k d e g - Δ k (stockMid k d) g
          ∈ Finset.univ.image
            (fun e => stockLeaf k d e g
              - Δ k (stockMid k d) g))
  linarith

theorem reqRoot_le_of_feasible (Δ : K -> (G -> ℝ) -> G -> ℝ)
    (stockRoot : K -> G -> ℝ) (stockMid : K -> D -> G -> ℝ)
    (k : K) (g : G) {inv : ℝ} (hinv : 0 ≤ inv)
    (hfeas : ∀ d, stockMid k d g ≤ Δ k (stockRoot k) g + inv) :
    reqRoot Δ stockRoot stockMid k g ≤ inv := by
  refine max_le hinv ?_
  refine Finset.max'_le _ _ _ ?_
  intro y hy
  obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hy
  have h := hfeas d
  linarith

theorem reqMid_le_of_feasible (Δ : K -> (G -> ℝ) -> G -> ℝ)
    (stockMid : K -> D -> G -> ℝ)
    (stockLeaf : K -> D -> L -> G -> ℝ)
    (k : K) (d : D) (g : G) {inv : ℝ} (hinv : 0 ≤ inv)
    (hfeas : ∀ e, stockLeaf k d e g
      ≤ Δ k (stockMid k d) g + inv) :
    reqMid Δ stockMid stockLeaf k d g ≤ inv := by
  refine max_le hinv ?_
  refine Finset.max'_le _ _ _ ?_
  intro y hy
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hy
  have h := hfeas e
  linarith

/-- Depth-two tree economy. Utilities are over consumption plans
on tree nodes, continuous, concave and strictly monotone.
Dividends are definitional: `F` applied to the primitive stock
path, with `F` unrestricted except nonnegativity and positivity
somewhere, constant `F` allowed, no input deducted. `Δ` is
arbitrary with no hypotheses. Required investment is the
componentwise minimum formal leg, deducted from initial owners
endowments; there is no sector agent. `theta_pos` gives every
household a positive initial holding in every sector, and
affordability is per good and per household. -/
structure TreeEconomy (I K D L G : Type*) [Fintype I] [Fintype K]
    [Fintype D] [Fintype L] [Fintype G] [Nonempty D] [Nonempty L]
    where
  U : I -> (Node D L -> G -> ℝ) -> ℝ
  U_cont : ∀ i, Continuous (U i)
  U_concave : ∀ i, ConcaveOn ℝ Set.univ (U i)
  U_mono : ∀ i (c c' : Node D L -> G -> ℝ),
    (∀ n g, c n g ≤ c' n g) -> (∃ n g, c n g < c' n g) ->
    U i c < U i c'
  omegaRoot : I -> G -> ℝ
  omegaRoot_pos : ∀ i g, 0 < omegaRoot i g
  omegaMid : I -> D -> G -> ℝ
  omegaMid_pos : ∀ i d g, 0 < omegaMid i d g
  endowLeaf : I -> D -> L -> G -> ℝ
  endowLeaf_nonneg : ∀ i d e g, 0 ≤ endowLeaf i d e g
  theta : I -> K -> ℝ
  theta_pos : ∀ i k, 0 < theta i k
  theta_sum : ∀ k, ∑ i, theta i k = 1
  Δ : K -> (G -> ℝ) -> G -> ℝ
  stockRoot : K -> G -> ℝ
  stockRoot_nonneg : ∀ k g, 0 ≤ stockRoot k g
  stockMid : K -> D -> G -> ℝ
  stockMid_nonneg : ∀ k d g, 0 ≤ stockMid k d g
  stockLeaf : K -> D -> L -> G -> ℝ
  stockLeaf_nonneg : ∀ k d e g, 0 ≤ stockLeaf k d e g
  F : K -> (G -> ℝ) -> G -> ℝ
  F_nonneg : ∀ k (s : G -> ℝ), (∀ g, 0 ≤ s g) -> ∀ g, 0 ≤ F k s g
  divMid_pos_somewhere : ∀ k, ∃ d g, 0 < F k (stockMid k d) g
  divLeaf_pos_somewhere : ∀ k d, ∃ e g, 0 < F k (stockLeaf k d e) g
  affordRoot : ∀ i g,
    (∑ k, theta i k * reqRoot Δ stockRoot stockMid k g)
      < omegaRoot i g
  affordMid : ∀ i d g,
    (∑ k, theta i k * reqMid Δ stockMid stockLeaf k d g)
      < omegaMid i d g

namespace TreeEconomy

variable (E : TreeEconomy I K D L G)

/-- Definitional dividend bundle at an intermediate node: `F`
applied to the primitive intermediate stock, no input deducted. -/
def divMid (k : K) (d : D) (g : G) : ℝ :=
  E.F k (E.stockMid k d) g

/-- Definitional dividend bundle at a leaf node: `F` applied to
the primitive leaf stock, no input deducted. -/
def divLeaf (k : K) (d : D) (e : L) (g : G) : ℝ :=
  E.F k (E.stockLeaf k d e) g

theorem divMid_nonneg (k : K) (d : D) (g : G) :
    0 ≤ E.divMid k d g :=
  E.F_nonneg k _ (fun g' => E.stockMid_nonneg k d g') g

theorem divLeaf_nonneg (k : K) (d : D) (e : L) (g : G) :
    0 ≤ E.divLeaf k d e g :=
  E.F_nonneg k _ (fun g' => E.stockLeaf_nonneg k d e g') g

/-- Root goods endowment after deducting the initial-owner share
of required root investment. The deduction is PAID by initial
owners; the receiver as an agent is NOWHERE. -/
def endowRoot (i : I) (g : G) : ℝ :=
  E.omegaRoot i g
    - ∑ k, E.theta i k
        * reqRoot E.Δ E.stockRoot E.stockMid k g

/-- Intermediate goods endowment after deducting the
initial-owner share of required intermediate investment. The
receiver as an agent is NOWHERE. -/
def endowMid (i : I) (d : D) (g : G) : ℝ :=
  E.omegaMid i d g
    - ∑ k, E.theta i k
        * reqMid E.Δ E.stockMid E.stockLeaf k d g

theorem endowRoot_pos (i : I) (g : G) : 0 < E.endowRoot i g := by
  unfold endowRoot
  have h := E.affordRoot i g
  linarith

theorem endowMid_pos (i : I) (d : D) (g : G) :
    0 < E.endowMid i d g := by
  unfold endowMid
  have h := E.affordMid i d g
  linarith

/-- Consumption plan on the depth-two tree. The unlinked root
strip `alpha0` pays the intermediate dividend and the unlinked
contingent strip `alpha1 d` pays the leaf dividend below `d`;
both are chosen at the root, with no resale between them. Leaf
consumption adds the leaf endowment, which is unpriced and
carries no budget charge. -/
def plan (i : I) (xRoot : G -> ℝ) (xMid : D -> G -> ℝ)
    (alpha0 : K -> ℝ) (alpha1 : D -> K -> ℝ) :
    Node D L -> G -> ℝ :=
  fun n g => match n with
    | Sum.inl _ => xRoot g
    | Sum.inr (Sum.inl d) =>
        xMid d g + ∑ k, alpha0 k * E.divMid k d g
    | Sum.inr (Sum.inr (d, e)) =>
        E.endowLeaf i d e g + ∑ k, alpha1 d k * E.divLeaf k d e g

/-- Utility as a function of the extended root bundle. -/
def utilityOf (i : I) (z : Commodity G D K -> ℝ) : ℝ :=
  E.U i (E.plan i (fun g => z (Sum.inl g))
    (fun d g => z (Sum.inr (Sum.inl (d, g))))
    (fun k => z (Sum.inr (Sum.inr (Sum.inl k))))
    (fun d k => z (Sum.inr (Sum.inr (Sum.inr (d, k))))))

/-- Extended endowment: root and intermediate goods after the
investment deduction, together with initial holdings of both
dividend strips. The leaf endowment is not in the extended
endowment and is never charged in the budget. -/
def endowment (i : I) : Commodity G D K -> ℝ :=
  fun s => match s with
    | Sum.inl g => E.endowRoot i g
    | Sum.inr (Sum.inl (d, g)) => E.endowMid i d g
    | Sum.inr (Sum.inr (Sum.inl k)) => E.theta i k
    | Sum.inr (Sum.inr (Sum.inr (_d, k))) => E.theta i k

theorem plan_root (i : I) (xRoot : G -> ℝ) (xMid : D -> G -> ℝ)
    (alpha0 : K -> ℝ) (alpha1 : D -> K -> ℝ) (g : G) :
    E.plan i xRoot xMid alpha0 alpha1 (Sum.inl ()) g = xRoot g := rfl

theorem plan_mid (i : I) (xRoot : G -> ℝ) (xMid : D -> G -> ℝ)
    (alpha0 : K -> ℝ) (alpha1 : D -> K -> ℝ) (d : D) (g : G) :
    E.plan i xRoot xMid alpha0 alpha1 (Sum.inr (Sum.inl d)) g
      = xMid d g + ∑ k, alpha0 k * E.divMid k d g := rfl

theorem plan_leaf (i : I) (xRoot : G -> ℝ) (xMid : D -> G -> ℝ)
    (alpha0 : K -> ℝ) (alpha1 : D -> K -> ℝ) (d : D) (e : L)
    (g : G) :
    E.plan i xRoot xMid alpha0 alpha1 (Sum.inr (Sum.inr (d, e))) g
      = E.endowLeaf i d e g
        + ∑ k, alpha1 d k * E.divLeaf k d e g := rfl


theorem plan_affine (i : I) (z w : Commodity G D K -> ℝ)
    (a b : ℝ) (hab : a + b = 1) :
    E.plan i (fun g => (a • z + b • w) (Sum.inl g))
        (fun d g => (a • z + b • w) (Sum.inr (Sum.inl (d, g))))
        (fun k => (a • z + b • w) (Sum.inr (Sum.inr (Sum.inl k))))
        (fun d k =>
          (a • z + b • w) (Sum.inr (Sum.inr (Sum.inr (d, k)))))
      = a • E.plan i (fun g => z (Sum.inl g))
            (fun d g => z (Sum.inr (Sum.inl (d, g))))
            (fun k => z (Sum.inr (Sum.inr (Sum.inl k))))
            (fun d k => z (Sum.inr (Sum.inr (Sum.inr (d, k)))))
        + b • E.plan i (fun g => w (Sum.inl g))
            (fun d g => w (Sum.inr (Sum.inl (d, g))))
            (fun k => w (Sum.inr (Sum.inr (Sum.inl k))))
            (fun d k => w (Sum.inr (Sum.inr (Sum.inr (d, k))))) := by
  funext n g
  have hsum : ∀ (u v : K -> ℝ) (div : K -> ℝ),
      (∑ k, (a * u k + b * v k) * div k)
        = a * (∑ k, u k * div k) + b * (∑ k, v k * div k) := by
    intro u v div
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  cases n with
  | inl _ =>
      simp [plan, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  | inr n =>
      cases n with
      | inl d =>
          simp only [plan, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [hsum]
          ring
      | inr de =>
          obtain ⟨d, e⟩ := de
          simp only [plan, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [hsum]
          have he : a * E.endowLeaf i d e g
              + b * E.endowLeaf i d e g = E.endowLeaf i d e g := by
            rw [← add_mul, hab, one_mul]
          linarith [he]

theorem utilityOf_continuous (i : I) :
    Continuous (E.utilityOf i) := by
  unfold utilityOf
  apply (E.U_cont i).comp
  apply continuous_pi
  intro n
  apply continuous_pi
  intro g
  cases n with
  | inl _ => exact continuous_apply (Sum.inl g)
  | inr n =>
      cases n with
      | inl d =>
          simp only [plan]
          exact (continuous_apply (Sum.inr (Sum.inl (d, g)))).add
            (continuous_finsetSum _ fun k _ =>
              (continuous_apply
                (Sum.inr (Sum.inr (Sum.inl k)))).mul
                continuous_const)
      | inr de =>
          obtain ⟨d, e⟩ := de
          simp only [plan]
          exact continuous_const.add
            (continuous_finsetSum _ fun k _ =>
              (continuous_apply
                (Sum.inr (Sum.inr (Sum.inr (d, k))))).mul
                continuous_const)

theorem utilityOf_concave (i : I) :
    ConcaveOn ℝ Set.univ (E.utilityOf i) := by
  refine ⟨convex_univ, ?_⟩
  intro z _ w _ a b ha hb hab
  have h := (E.U_concave i).2
    (x := E.plan i (fun g => z (Sum.inl g))
      (fun d g => z (Sum.inr (Sum.inl (d, g))))
      (fun k => z (Sum.inr (Sum.inr (Sum.inl k))))
      (fun d k => z (Sum.inr (Sum.inr (Sum.inr (d, k))))))
    (y := E.plan i (fun g => w (Sum.inl g))
      (fun d g => w (Sum.inr (Sum.inl (d, g))))
      (fun k => w (Sum.inr (Sum.inr (Sum.inl k))))
      (fun d k => w (Sum.inr (Sum.inr (Sum.inr (d, k))))))
    (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  rw [← E.plan_affine i z w a b hab] at h
  exact h

theorem utilityOf_semistrict (i : I) :
    ∀ z z' : Commodity G D K -> ℝ,
      E.utilityOf i z < E.utilityOf i z' ->
      ∀ t : ℝ, 0 < t -> t < 1 ->
        E.utilityOf i z
          < E.utilityOf i ((1 - t) • z + t • z') :=
  ArrowDebreu.semistrict_of_concave _ (E.utilityOf_concave i)

theorem utilityOf_nonsatiation (i : I) :
    ∀ z : Commodity G D K -> ℝ, (∀ s, 0 ≤ z s) ->
      ∃ z' : Commodity G D K -> ℝ, (∀ s, 0 ≤ z' s) ∧
        E.utilityOf i z < E.utilityOf i z' := by
  intro z hz
  obtain ⟨g0⟩ := ‹Nonempty G›
  refine ⟨z + fun s => match s with
      | Sum.inl g => if g = g0 then 1 else 0
      | Sum.inr _ => 0, fun s => ?_, ?_⟩
  · cases s with
    | inl g =>
        simp only [Pi.add_apply]
        split_ifs <;> linarith [hz (Sum.inl g)]
    | inr s =>
        simp [hz (Sum.inr s)]
  · apply E.U_mono i
    · intro n g
      cases n with
      | inl _ =>
          simp only [plan, Pi.add_apply]
          split_ifs <;> linarith
      | inr n =>
          cases n with
          | inl d => simp [plan]
          | inr de =>
              obtain ⟨d, e⟩ := de
              simp [plan]
    · exact ⟨Sum.inl (), g0, by simp [plan]⟩

/-- The extended-commodity Arrow-Debreu economy underneath `E`.
Firms are `Empty`: there is no sector agent, no sector budget
and no sector profit. Required investment is a deduction from
goods endowments with receiver NOWHERE as an agent, and the two
dividend strips are root-traded commodities. -/
def toArrow : ArrowDebreu.Economy I Empty (Commodity G D K) where
  U := E.utilityOf
  U_cont := E.utilityOf_continuous
  U_qc := fun i => (E.utilityOf_concave i).quasiconcaveOn
  ω := E.endowment
  ω_pos := by
    intro i s
    cases s with
    | inl g => exact E.endowRoot_pos i g
    | inr s =>
        cases s with
        | inl dg =>
            obtain ⟨d, g⟩ := dg
            exact E.endowMid_pos i d g
        | inr s =>
            cases s with
            | inl k => exact E.theta_pos i k
            | inr dk =>
                obtain ⟨d, k⟩ := dk
                exact E.theta_pos i k
  θ := fun _ j => Empty.elim j
  θ_nonneg := fun _ j => Empty.elim j
  θ_sum := fun j => Empty.elim j
  Y := fun j => Empty.elim j
  Y_compact := fun j => Empty.elim j
  Y_convex := fun j => Empty.elim j
  Y_zero := fun j => Empty.elim j
  M := 0
  M_nonneg := le_rfl

end TreeEconomy

/-- Value of intermediate consumption at intermediate prices. -/
def midValue (pMid : D -> G -> ℝ) (xMid : D -> G -> ℝ) : ℝ :=
  ∑ d, ∑ g, pMid d g * xMid d g

/-- Value of a root bundle: root goods, intermediate goods, root
claims and contingent intermediate claims. -/
def valueOf (pRoot : G -> ℝ) (pMid : D -> G -> ℝ)
    (q0 : K -> ℝ) (q1 : D -> K -> ℝ)
    (xRoot : G -> ℝ) (xMid : D -> G -> ℝ)
    (alpha0 : K -> ℝ) (alpha1 : D -> K -> ℝ) : ℝ :=
  rootValue pRoot xRoot + midValue pMid xMid
    + claimPortfolioValue q0 alpha0
    + ∑ d, claimPortfolioValue (q1 d) (alpha1 d)

/-- Household wealth in the root budget: root and intermediate
endowment value and initial strip value, less the initial-owner
share of required investment cost at Arrow prices. Leaf
endowment value, terminal stock value and any root dividend are
NOWHERE in wealth. -/
def wealthOf (E : TreeEconomy I K D L G) (pRoot : G -> ℝ)
    (pMid : D -> G -> ℝ) (q0 : K -> ℝ) (q1 : D -> K -> ℝ)
    (i : I) : ℝ :=
  valueOf pRoot pMid q0 q1 (E.omegaRoot i) (E.omegaMid i)
      (E.theta i) (fun _ => E.theta i)
    - ∑ k, E.theta i k
        * (rootValue pRoot
            (reqRoot E.Δ E.stockRoot E.stockMid k)
          + midValue pMid
            (fun d g => reqMid E.Δ E.stockMid E.stockLeaf k d g))

theorem val_extended (P z : Commodity G D K -> ℝ) :
    MaximumTheorem.val P z
      = valueOf (fun g => P (Sum.inl g))
          (fun d g => P (Sum.inr (Sum.inl (d, g))))
          (fun k => P (Sum.inr (Sum.inr (Sum.inl k))))
          (fun d k => P (Sum.inr (Sum.inr (Sum.inr (d, k)))))
          (fun g => z (Sum.inl g))
          (fun d g => z (Sum.inr (Sum.inl (d, g))))
          (fun k => z (Sum.inr (Sum.inr (Sum.inl k))))
          (fun d k => z (Sum.inr (Sum.inr (Sum.inr (d, k))))) := by
  unfold MaximumTheorem.val valueOf midValue rootValue
    claimPortfolioValue
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  ring

theorem midValue_indicator (pMid xMid : D -> G -> ℝ)
    (d0 : D) (g0 : G) (t : ℝ) :
    midValue pMid
        (fun d g => xMid d g + if d = d0 ∧ g = g0 then t else 0)
      = midValue pMid xMid + pMid d0 g0 * t := by
  unfold midValue
  have hterm : ∀ d g, pMid d g
        * (xMid d g + if d = d0 ∧ g = g0 then t else 0)
      = pMid d g * xMid d g
        + if d = d0 ∧ g = g0 then pMid d0 g0 * t else 0 := by
    intro d g
    by_cases h : d = d0 ∧ g = g0
    · obtain ⟨rfl, rfl⟩ := h
      simp
      ring
    · simp [h]
  rw [Finset.sum_congr rfl (fun d _ =>
    Finset.sum_congr rfl (fun g _ => hterm d g))]
  rw [Finset.sum_congr rfl (fun d _ => Finset.sum_add_distrib),
    Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single d0]
  · rw [Finset.sum_eq_single g0]
    · simp
    · intro g _ hg
      simp [hg]
    · simp
  · intro d _ hd
    apply Finset.sum_eq_zero
    intro g _
    simp [hd]
  · simp

theorem claimSum_indicator (q1 : D -> K -> ℝ)
    (alpha1 : D -> K -> ℝ) (d0 : D) (k0 : K) (t : ℝ) :
    (∑ d, claimPortfolioValue (q1 d)
        (fun k => alpha1 d k
          + if d = d0 ∧ k = k0 then t else 0))
      = (∑ d, claimPortfolioValue (q1 d) (alpha1 d))
        + q1 d0 k0 * t := by
  have hterm : ∀ d, claimPortfolioValue (q1 d)
        (fun k => alpha1 d k
          + if d = d0 ∧ k = k0 then t else 0)
      = claimPortfolioValue (q1 d) (alpha1 d)
        + if d = d0 then q1 d0 k0 * t else 0 := by
    intro d
    by_cases hd : d = d0
    · rw [hd]
      simp only [true_and, ite_true]
      exact GeneralOwnershipClaimTrade.claimPortfolioValue_indicator
        (q1 d0) (alpha1 d0) k0 t
    · simp [hd]
  rw [Finset.sum_congr rfl (fun d _ => hterm d),
    Finset.sum_add_distrib]
  congr 1
  simp

theorem rootValue_sub_theta_req (E : TreeEconomy I K D L G)
    (pRoot : G -> ℝ) (i : I) :
    rootValue pRoot (E.endowRoot i)
      = rootValue pRoot (E.omegaRoot i)
        - ∑ k, E.theta i k
            * rootValue pRoot
                (reqRoot E.Δ E.stockRoot E.stockMid k) := by
  unfold rootValue TreeEconomy.endowRoot
  rw [Finset.sum_congr rfl (fun g _ => mul_sub (pRoot g) _ _),
    Finset.sum_sub_distrib]
  congr 1
  have hterm : ∀ g, pRoot g
        * (∑ k, E.theta i k
            * reqRoot E.Δ E.stockRoot E.stockMid k g)
      = ∑ k, E.theta i k
          * (pRoot g
            * reqRoot E.Δ E.stockRoot E.stockMid k g) := by
    intro g
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [Finset.sum_congr rfl (fun g _ => hterm g), Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]

theorem midValue_sub_theta_req (E : TreeEconomy I K D L G)
    (pMid : D -> G -> ℝ) (i : I) :
    midValue pMid (E.endowMid i)
      = midValue pMid (E.omegaMid i)
        - ∑ k, E.theta i k
            * midValue pMid
                (fun d g =>
                  reqMid E.Δ E.stockMid E.stockLeaf k d g) := by
  unfold midValue TreeEconomy.endowMid
  have hterm : ∀ d g, pMid d g
        * (E.omegaMid i d g
          - ∑ k, E.theta i k
              * reqMid E.Δ E.stockMid E.stockLeaf k d g)
      = pMid d g * E.omegaMid i d g
        - ∑ k, E.theta i k
            * (pMid d g
              * reqMid E.Δ E.stockMid E.stockLeaf k d g) := by
    intro d g
    rw [mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [Finset.sum_congr rfl (fun d _ =>
    Finset.sum_congr rfl (fun g _ => hterm d g))]
  simp only [Finset.sum_sub_distrib]
  congr 1
  show (∑ d, ∑ g, ∑ k, E.theta i k
        * (pMid d g
          * reqMid E.Δ E.stockMid E.stockLeaf k d g))
      = ∑ k, E.theta i k * ∑ d, ∑ g, pMid d g
          * reqMid E.Δ E.stockMid E.stockLeaf k d g
  rw [Finset.sum_congr rfl (fun d _ => Finset.sum_comm),
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum]

theorem valueOf_endowment (E : TreeEconomy I K D L G)
    (pRoot : G -> ℝ) (pMid : D -> G -> ℝ)
    (q0 : K -> ℝ) (q1 : D -> K -> ℝ) (i : I) :
    valueOf pRoot pMid q0 q1 (E.endowRoot i) (E.endowMid i)
        (E.theta i) (fun _ => E.theta i)
      = wealthOf E pRoot pMid q0 q1 i := by
  unfold wealthOf valueOf
  rw [rootValue_sub_theta_req E pRoot i,
    midValue_sub_theta_req E pMid i]
  rw [Finset.sum_congr rfl (fun k _ =>
    mul_add (E.theta i k) _ _), Finset.sum_add_distrib]
  ring

namespace TreeEconomy

variable (E : TreeEconomy I K D L G)

/-- **Depth-two dated-commodity strip trade with definitional
production dividends.** Root and intermediate Arrow prices and
both strip prices are positive and jointly normalised; these are
root budget Arrow prices, not spot prices. Both unlinked strips
are chosen jointly with consumption at the root and clear
exactly; there is no resale and no sector choice. The statement
does not assert holdings differ from `theta` or that trade
occurs, and is vacuous as a trade statement for empty or
singleton `K`. Goods clear exactly after the investment
deduction; budgets bind; optimality is joint; aggregate
intermediate and leaf consumption name the whole definitional
dividend bundles; the formal investment legs are componentwise
minimal for the primitive stock path. -/
theorem tree_trade_equilibrium_exists :
    ∃ (pRoot : G -> ℝ) (pMid : D -> G -> ℝ)
      (q0 : K -> ℝ) (q1 : D -> K -> ℝ)
      (xRoot : I -> G -> ℝ) (xMid : I -> D -> G -> ℝ)
      (alpha0 : I -> K -> ℝ) (alpha1 : I -> D -> K -> ℝ),
      (∀ g, 0 < pRoot g) ∧ (∀ d g, 0 < pMid d g) ∧
      (∀ k, 0 < q0 k) ∧ (∀ d k, 0 < q1 d k) ∧
      (∑ g, pRoot g) + (∑ d, ∑ g, pMid d g)
        + (∑ k, q0 k) + (∑ d, ∑ k, q1 d k) = 1 ∧
      (∀ i g, 0 ≤ xRoot i g) ∧ (∀ i d g, 0 ≤ xMid i d g) ∧
      (∀ i k, 0 ≤ alpha0 i k) ∧ (∀ i d k, 0 ≤ alpha1 i d k) ∧
      (∀ i, valueOf pRoot pMid q0 q1 (xRoot i) (xMid i)
          (alpha0 i) (alpha1 i)
        = wealthOf E pRoot pMid q0 q1 i) ∧
      (∀ i (xRoot' : G -> ℝ) (xMid' : D -> G -> ℝ)
          (alpha0' : K -> ℝ) (alpha1' : D -> K -> ℝ),
        (∀ g, 0 ≤ xRoot' g) -> (∀ d g, 0 ≤ xMid' d g) ->
        (∀ k, 0 ≤ alpha0' k) -> (∀ d k, 0 ≤ alpha1' d k) ->
        valueOf pRoot pMid q0 q1 xRoot' xMid' alpha0' alpha1'
          ≤ wealthOf E pRoot pMid q0 q1 i ->
        E.U i (E.plan i xRoot' xMid' alpha0' alpha1')
          ≤ E.U i (E.plan i (xRoot i) (xMid i)
              (alpha0 i) (alpha1 i))) ∧
      (∀ g, ∑ i, xRoot i g
        = (∑ i, E.omegaRoot i g)
          - ∑ k, reqRoot E.Δ E.stockRoot E.stockMid k g) ∧
      (∀ d g, ∑ i, xMid i d g
        = (∑ i, E.omegaMid i d g)
          - ∑ k, reqMid E.Δ E.stockMid E.stockLeaf k d g) ∧
      (∀ k, ∑ i, alpha0 i k = 1) ∧
      (∀ d k, ∑ i, alpha1 i d k = 1) ∧
      (∀ d g, ∑ i, E.plan i (xRoot i) (xMid i) (alpha0 i)
            (alpha1 i) (Sum.inr (Sum.inl d)) g
        = ((∑ i, E.omegaMid i d g)
            - ∑ k, reqMid E.Δ E.stockMid E.stockLeaf k d g)
          + ∑ k, E.divMid k d g) ∧
      (∀ d e g, ∑ i, E.plan i (xRoot i) (xMid i) (alpha0 i)
            (alpha1 i) (Sum.inr (Sum.inr (d, e))) g
        = (∑ i, E.endowLeaf i d e g)
          + ∑ k, E.divLeaf k d e g) ∧
      (∀ k d g, E.divMid k d g = E.F k (E.stockMid k d) g) ∧
      (∀ k d e g, E.divLeaf k d e g
        = E.F k (E.stockLeaf k d e) g) ∧
      (∀ k d g, E.stockMid k d g
        ≤ E.Δ k (E.stockRoot k) g
          + reqRoot E.Δ E.stockRoot E.stockMid k g) ∧
      (∀ k d e g, E.stockLeaf k d e g
        ≤ E.Δ k (E.stockMid k d) g
          + reqMid E.Δ E.stockMid E.stockLeaf k d g) ∧
      (∀ k g (inv : ℝ), 0 ≤ inv ->
        (∀ d, E.stockMid k d g
          ≤ E.Δ k (E.stockRoot k) g + inv) ->
        reqRoot E.Δ E.stockRoot E.stockMid k g ≤ inv) ∧
      (∀ k d g (inv : ℝ), 0 ≤ inv ->
        (∀ e, E.stockLeaf k d e g
          ≤ E.Δ k (E.stockMid k d) g + inv) ->
        reqMid E.Δ E.stockMid E.stockLeaf k d g ≤ inv) ∧
      (∑ i, ((claimPortfolioValue q0 (alpha0 i)
            + ∑ d, claimPortfolioValue (q1 d) (alpha1 i d))
          - (claimPortfolioValue q0 (E.theta i)
            + ∑ d, claimPortfolioValue (q1 d) (E.theta i)))) = 0 := by
  obtain ⟨P, hP, z, y, _hy, hz, hclear, hcs⟩ :=
    E.toArrow.competitive_equilibrium
      (fun i => E.utilityOf_semistrict i)
      (fun i => E.utilityOf_nonsatiation i)
  set pRoot : G -> ℝ := fun g => P (Sum.inl g) with hpRoot_def
  set pMid : D -> G -> ℝ :=
    fun d g => P (Sum.inr (Sum.inl (d, g))) with hpMid_def
  set q0 : K -> ℝ :=
    fun k => P (Sum.inr (Sum.inr (Sum.inl k))) with hq0_def
  set q1 : D -> K -> ℝ :=
    fun d k => P (Sum.inr (Sum.inr (Sum.inr (d, k)))) with hq1_def
  set xRoot : I -> G -> ℝ :=
    fun i g => z i (Sum.inl g) with hxRoot_def
  set xMid : I -> D -> G -> ℝ :=
    fun i d g => z i (Sum.inr (Sum.inl (d, g))) with hxMid_def
  set alpha0 : I -> K -> ℝ :=
    fun i k => z i (Sum.inr (Sum.inr (Sum.inl k))) with ha0_def
  set alpha1 : I -> D -> K -> ℝ :=
    fun i d k => z i (Sum.inr (Sum.inr (Sum.inr (d, k))))
    with ha1_def
  have hP_nonneg : ∀ s, 0 ≤ P s := hP.1
  have hP_sum : (∑ g, pRoot g) + (∑ d, ∑ g, pMid d g)
      + (∑ k, q0 k) + (∑ d, ∑ k, q1 d k) = 1 := by
    have h := hP.2
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fintype.sum_prod_type] at h
    linarith [h]
  have hxRoot_nonneg : ∀ i g, 0 ≤ xRoot i g :=
    fun i g => (hz i).1.1 (Sum.inl g)
  have hxMid_nonneg : ∀ i d g, 0 ≤ xMid i d g :=
    fun i d g => (hz i).1.1 (Sum.inr (Sum.inl (d, g)))
  have ha0_nonneg : ∀ i k, 0 ≤ alpha0 i k :=
    fun i k => (hz i).1.1 (Sum.inr (Sum.inr (Sum.inl k)))
  have ha1_nonneg : ∀ i d k, 0 ≤ alpha1 i d k :=
    fun i d k => (hz i).1.1 (Sum.inr (Sum.inr (Sum.inr (d, k))))
  have hwealth : ∀ i, MaximumTheorem.val P (E.toArrow.ω i)
      + ∑ j : Empty, E.toArrow.θ i j
          * MaximumTheorem.val P (y j)
      = wealthOf E pRoot pMid q0 q1 i := by
    intro i
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rw [val_extended P (E.toArrow.ω i)]
    show valueOf pRoot pMid q0 q1 (E.endowRoot i) (E.endowMid i)
        (E.theta i) (fun _ => E.theta i)
      = wealthOf E pRoot pMid q0 q1 i
    exact valueOf_endowment E pRoot pMid q0 q1 i
  have hvalue_z : ∀ i, MaximumTheorem.val P (z i)
      = valueOf pRoot pMid q0 q1 (xRoot i) (xMid i)
          (alpha0 i) (alpha1 i) := fun i => val_extended P (z i)
  have hbudget_le : ∀ i, valueOf pRoot pMid q0 q1 (xRoot i)
        (xMid i) (alpha0 i) (alpha1 i)
      ≤ wealthOf E pRoot pMid q0 q1 i := by
    intro i
    have h := (hz i).1.2
    rw [hwealth i, hvalue_z i] at h
    exact h
  have hopt : ∀ i (xRoot' : G -> ℝ) (xMid' : D -> G -> ℝ)
        (alpha0' : K -> ℝ) (alpha1' : D -> K -> ℝ),
      (∀ g, 0 ≤ xRoot' g) -> (∀ d g, 0 ≤ xMid' d g) ->
      (∀ k, 0 ≤ alpha0' k) -> (∀ d k, 0 ≤ alpha1' d k) ->
      valueOf pRoot pMid q0 q1 xRoot' xMid' alpha0' alpha1'
        ≤ wealthOf E pRoot pMid q0 q1 i ->
      E.U i (E.plan i xRoot' xMid' alpha0' alpha1')
        ≤ E.U i (E.plan i (xRoot i) (xMid i)
            (alpha0 i) (alpha1 i)) := by
    intro i xRoot' xMid' alpha0' alpha1' hxR hxM ha0 ha1 hbud
    have hmem : (fun s => match s with
          | Sum.inl g => xRoot' g
          | Sum.inr (Sum.inl (d, g)) => xMid' d g
          | Sum.inr (Sum.inr (Sum.inl k)) => alpha0' k
          | Sum.inr (Sum.inr (Sum.inr (d, k))) => alpha1' d k)
        ∈ ArrowDebreu.budgetU P
          (MaximumTheorem.val P (E.toArrow.ω i)
            + ∑ j : Empty, E.toArrow.θ i j
                * MaximumTheorem.val P (y j)) := by
      refine ⟨fun s => ?_, ?_⟩
      · cases s with
        | inl g => exact hxR g
        | inr s =>
            cases s with
            | inl dg =>
                obtain ⟨d, g⟩ := dg
                exact hxM d g
            | inr s =>
                cases s with
                | inl k => exact ha0 k
                | inr dk =>
                    obtain ⟨d, k⟩ := dk
                    exact ha1 d k
      · rw [hwealth i, val_extended]
        exact hbud
    have h := (hz i).2 _ hmem
    exact h
  -- Positive prices from joint optimality.
  have hpRoot_pos : ∀ g, 0 < pRoot g := by
    intro g0
    refine lt_of_le_of_ne (hP_nonneg (Sum.inl g0)) ?_
    intro hzero
    obtain ⟨i⟩ := ‹Nonempty I›
    have hle := hopt i
      (fun g => xRoot i g + if g = g0 then 1 else 0)
      (xMid i) (alpha0 i) (alpha1 i)
      (fun g => by
        split_ifs <;> linarith [hxRoot_nonneg i g])
      (hxMid_nonneg i) (ha0_nonneg i) (ha1_nonneg i)
      (by
        have hval : valueOf pRoot pMid q0 q1
              (fun g => xRoot i g + if g = g0 then 1 else 0)
              (xMid i) (alpha0 i) (alpha1 i)
            = valueOf pRoot pMid q0 q1 (xRoot i) (xMid i)
                (alpha0 i) (alpha1 i) + pRoot g0 := by
          unfold valueOf
          rw [GeneralOwnershipClaimTrade.rootValue_indicator]
          ring
        have hpg : pRoot g0 = 0 := hzero.symm
        rw [hval, hpg, add_zero]
        exact hbudget_le i)
    have hgt : E.U i (E.plan i (xRoot i) (xMid i)
          (alpha0 i) (alpha1 i))
        < E.U i (E.plan i
            (fun g => xRoot i g + if g = g0 then 1 else 0)
            (xMid i) (alpha0 i) (alpha1 i)) := by
      apply E.U_mono i
      · intro n g
        cases n with
        | inl _ =>
            simp only [plan]
            split_ifs <;> linarith
        | inr n =>
            cases n with
            | inl d => simp [plan]
            | inr de =>
                obtain ⟨d, e⟩ := de
                simp [plan]
      · exact ⟨Sum.inl (), g0, by simp [plan]⟩
    linarith
  have hpMid_pos : ∀ d g, 0 < pMid d g := by
    intro d0 g0
    refine lt_of_le_of_ne
      (hP_nonneg (Sum.inr (Sum.inl (d0, g0)))) ?_
    intro hzero
    obtain ⟨i⟩ := ‹Nonempty I›
    have hle := hopt i (xRoot i)
      (fun d g => xMid i d g
        + if d = d0 ∧ g = g0 then 1 else 0)
      (alpha0 i) (alpha1 i)
      (hxRoot_nonneg i)
      (fun d g => by
        split_ifs <;> linarith [hxMid_nonneg i d g])
      (ha0_nonneg i) (ha1_nonneg i)
      (by
        have hval : valueOf pRoot pMid q0 q1 (xRoot i)
              (fun d g => xMid i d g
                + if d = d0 ∧ g = g0 then 1 else 0)
              (alpha0 i) (alpha1 i)
            = valueOf pRoot pMid q0 q1 (xRoot i) (xMid i)
                (alpha0 i) (alpha1 i) + pMid d0 g0 := by
          unfold valueOf
          rw [midValue_indicator]
          ring
        have hpg : pMid d0 g0 = 0 := hzero.symm
        rw [hval, hpg, add_zero]
        exact hbudget_le i)
    have hgt : E.U i (E.plan i (xRoot i) (xMid i)
          (alpha0 i) (alpha1 i))
        < E.U i (E.plan i (xRoot i)
            (fun d g => xMid i d g
              + if d = d0 ∧ g = g0 then 1 else 0)
            (alpha0 i) (alpha1 i)) := by
      apply E.U_mono i
      · intro n g
        cases n with
        | inl _ => simp [plan]
        | inr n =>
            cases n with
            | inl d =>
                simp only [plan]
                split_ifs <;> linarith
            | inr de =>
                obtain ⟨d, e⟩ := de
                simp [plan]
      · exact ⟨Sum.inr (Sum.inl d0), g0, by simp [plan]⟩
    linarith
  have hq0_pos : ∀ k, 0 < q0 k := by
    intro k0
    refine lt_of_le_of_ne
      (hP_nonneg (Sum.inr (Sum.inr (Sum.inl k0)))) ?_
    intro hzero
    obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨d0, g0, hdiv⟩ := E.divMid_pos_somewhere k0
    have hle := hopt i (xRoot i) (xMid i)
      (fun k => alpha0 i k + if k = k0 then 1 else 0)
      (alpha1 i)
      (hxRoot_nonneg i) (hxMid_nonneg i)
      (fun k => by
        split_ifs <;> linarith [ha0_nonneg i k])
      (ha1_nonneg i)
      (by
        have hval : valueOf pRoot pMid q0 q1 (xRoot i) (xMid i)
              (fun k => alpha0 i k + if k = k0 then 1 else 0)
              (alpha1 i)
            = valueOf pRoot pMid q0 q1 (xRoot i) (xMid i)
                (alpha0 i) (alpha1 i) + q0 k0 := by
          unfold valueOf
          rw [GeneralOwnershipClaimTrade.claimPortfolioValue_indicator]
          ring
        have hqk : q0 k0 = 0 := hzero.symm
        rw [hval, hqk, add_zero]
        exact hbudget_le i)
    have hsum_eq : ∀ d g,
        (∑ k, (alpha0 i k + if k = k0 then (1 : ℝ) else 0)
            * E.divMid k d g)
          = (∑ k, alpha0 i k * E.divMid k d g)
            + E.divMid k0 d g := by
      intro d g
      calc (∑ k, (alpha0 i k + if k = k0 then (1 : ℝ) else 0)
              * E.divMid k d g)
          = ∑ k, (alpha0 i k * E.divMid k d g
              + if k = k0 then E.divMid k0 d g else 0) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            by_cases h : k = k0
            · subst h
              simp
              ring
            · simp [h]
        _ = (∑ k, alpha0 i k * E.divMid k d g)
            + ∑ k, (if k = k0 then E.divMid k0 d g else 0) :=
            Finset.sum_add_distrib
        _ = (∑ k, alpha0 i k * E.divMid k d g)
            + E.divMid k0 d g := by simp
    have hgt : E.U i (E.plan i (xRoot i) (xMid i)
          (alpha0 i) (alpha1 i))
        < E.U i (E.plan i (xRoot i) (xMid i)
            (fun k => alpha0 i k + if k = k0 then 1 else 0)
            (alpha1 i)) := by
      apply E.U_mono i
      · intro n g
        cases n with
        | inl _ => simp [plan]
        | inr n =>
            cases n with
            | inl d =>
                simp only [plan]
                rw [hsum_eq d g]
                have hdivnn := E.divMid_nonneg k0 d g
                linarith
            | inr de =>
                obtain ⟨d, e⟩ := de
                simp [plan]
      · refine ⟨Sum.inr (Sum.inl d0), g0, ?_⟩
        simp only [plan]
        rw [hsum_eq d0 g0]
        have hdiv' : 0 < E.divMid k0 d0 g0 := hdiv
        linarith
    linarith
  have hq1_pos : ∀ d k, 0 < q1 d k := by
    intro d0 k0
    refine lt_of_le_of_ne
      (hP_nonneg (Sum.inr (Sum.inr (Sum.inr (d0, k0))))) ?_
    intro hzero
    obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨e0, g0, hdiv⟩ := E.divLeaf_pos_somewhere k0 d0
    have hle := hopt i (xRoot i) (xMid i) (alpha0 i)
      (fun d k => alpha1 i d k
        + if d = d0 ∧ k = k0 then 1 else 0)
      (hxRoot_nonneg i) (hxMid_nonneg i) (ha0_nonneg i)
      (fun d k => by
        split_ifs <;> linarith [ha1_nonneg i d k])
      (by
        have hval : valueOf pRoot pMid q0 q1 (xRoot i) (xMid i)
              (alpha0 i)
              (fun d k => alpha1 i d k
                + if d = d0 ∧ k = k0 then 1 else 0)
            = valueOf pRoot pMid q0 q1 (xRoot i) (xMid i)
                (alpha0 i) (alpha1 i) + q1 d0 k0 := by
          unfold valueOf
          rw [claimSum_indicator]
          ring
        have hqk : q1 d0 k0 = 0 := hzero.symm
        rw [hval, hqk, add_zero]
        exact hbudget_le i)
    have hsum_eq : ∀ d e g,
        (∑ k, (alpha1 i d k
              + if d = d0 ∧ k = k0 then (1 : ℝ) else 0)
            * E.divLeaf k d e g)
          = (∑ k, alpha1 i d k * E.divLeaf k d e g)
            + if d = d0 then E.divLeaf k0 d e g else 0 := by
      intro d e g
      by_cases hd : d = d0
      · rw [hd]
        simp only [true_and, ite_true]
        calc (∑ k, (alpha1 i d0 k
                + if k = k0 then (1 : ℝ) else 0)
              * E.divLeaf k d0 e g)
            = ∑ k, (alpha1 i d0 k * E.divLeaf k d0 e g
                + if k = k0 then E.divLeaf k0 d0 e g else 0) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              by_cases h : k = k0
              · subst h
                simp
                ring
              · simp [h]
          _ = (∑ k, alpha1 i d0 k * E.divLeaf k d0 e g)
              + ∑ k, (if k = k0 then E.divLeaf k0 d0 e g
                  else 0) := Finset.sum_add_distrib
          _ = (∑ k, alpha1 i d0 k * E.divLeaf k d0 e g)
              + E.divLeaf k0 d0 e g := by simp
      · simp [hd]
    have hgt : E.U i (E.plan i (xRoot i) (xMid i)
          (alpha0 i) (alpha1 i))
        < E.U i (E.plan i (xRoot i) (xMid i) (alpha0 i)
            (fun d k => alpha1 i d k
              + if d = d0 ∧ k = k0 then 1 else 0)) := by
      apply E.U_mono i
      · intro n g
        cases n with
        | inl _ => simp [plan]
        | inr n =>
            cases n with
            | inl d => simp [plan]
            | inr de =>
                obtain ⟨d, e⟩ := de
                simp only [plan]
                rw [hsum_eq d e g]
                split_ifs with hd
                · have hdivnn := E.divLeaf_nonneg k0 d e g
                  linarith
                · linarith
      · refine ⟨Sum.inr (Sum.inr (d0, e0)), g0, ?_⟩
        simp only [plan, true_and]
        have hsum0 := hsum_eq d0 e0 g0
        simp only [true_and, ite_true] at hsum0
        rw [hsum0]
        have hdiv' : 0 < E.divLeaf k0 d0 e0 g0 := hdiv
        linarith
    linarith
  -- Budget exhaustion.
  have hbudget_eq : ∀ i, valueOf pRoot pMid q0 q1 (xRoot i)
        (xMid i) (alpha0 i) (alpha1 i)
      = wealthOf E pRoot pMid q0 q1 i := by
    intro i
    have h := ArrowDebreu.budget_binds (E.utilityOf i)
      (E.utilityOf_semistrict i) (E.utilityOf_nonsatiation i) P
      (MaximumTheorem.val P (E.toArrow.ω i)
        + ∑ j : Empty, E.toArrow.θ i j
            * MaximumTheorem.val P (y j))
      (z i) (hz i).1 (hz i).2
    rw [hwealth i, hvalue_z i] at h
    exact h
  -- Exact clearing from complementary slackness and positive prices.
  have hPpos : ∀ s, 0 < P s := by
    intro s
    cases s with
    | inl g => exact hpRoot_pos g
    | inr s =>
        cases s with
        | inl dg =>
            obtain ⟨d, g⟩ := dg
            exact hpMid_pos d g
        | inr s =>
            cases s with
            | inl k => exact hq0_pos k
            | inr dk =>
                obtain ⟨d, k⟩ := dk
                exact hq1_pos d k
  have hclear_exact : ∀ s, ∑ i, z i s = ∑ i, E.endowment i s := by
    intro s
    have h := hcs s
    simp only [Finset.univ_eq_empty, Finset.sum_empty,
      add_zero] at h
    have hdiff : (∑ i, E.endowment i s) - ∑ i, z i s = 0 :=
      (mul_eq_zero.mp h).resolve_left (hPpos s).ne'
    linarith
  have hroot_clear : ∀ g, ∑ i, xRoot i g
      = (∑ i, E.omegaRoot i g)
        - ∑ k, reqRoot E.Δ E.stockRoot E.stockMid k g := by
    intro g
    have h := hclear_exact (Sum.inl g)
    have hsum : (∑ i, E.endowment i (Sum.inl g))
        = (∑ i, E.omegaRoot i g)
          - ∑ k, reqRoot E.Δ E.stockRoot E.stockMid k g := by
      show (∑ i, E.endowRoot i g) = _
      unfold endowRoot
      rw [Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_mul, E.theta_sum k, one_mul]
    rw [hsum] at h
    exact h
  have hmid_clear : ∀ d g, ∑ i, xMid i d g
      = (∑ i, E.omegaMid i d g)
        - ∑ k, reqMid E.Δ E.stockMid E.stockLeaf k d g := by
    intro d g
    have h := hclear_exact (Sum.inr (Sum.inl (d, g)))
    have hsum : (∑ i, E.endowment i (Sum.inr (Sum.inl (d, g))))
        = (∑ i, E.omegaMid i d g)
          - ∑ k, reqMid E.Δ E.stockMid E.stockLeaf k d g := by
      show (∑ i, E.endowMid i d g) = _
      unfold endowMid
      rw [Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_mul, E.theta_sum k, one_mul]
    rw [hsum] at h
    exact h
  have ha0_clear : ∀ k, ∑ i, alpha0 i k = 1 := by
    intro k
    have h := hclear_exact (Sum.inr (Sum.inr (Sum.inl k)))
    show (∑ i, alpha0 i k) = 1
    have hsum : (∑ i, E.endowment i
          (Sum.inr (Sum.inr (Sum.inl k))))
        = ∑ i, E.theta i k := rfl
    rw [hsum, E.theta_sum k] at h
    exact h
  have ha1_clear : ∀ d k, ∑ i, alpha1 i d k = 1 := by
    intro d k
    have h := hclear_exact (Sum.inr (Sum.inr (Sum.inr (d, k))))
    have hsum : (∑ i, E.endowment i
          (Sum.inr (Sum.inr (Sum.inr (d, k)))))
        = ∑ i, E.theta i k := rfl
    rw [hsum, E.theta_sum k] at h
    exact h
  have hmid_agg : ∀ d g, ∑ i, E.plan i (xRoot i) (xMid i)
        (alpha0 i) (alpha1 i) (Sum.inr (Sum.inl d)) g
      = ((∑ i, E.omegaMid i d g)
          - ∑ k, reqMid E.Δ E.stockMid E.stockLeaf k d g)
        + ∑ k, E.divMid k d g := by
    intro d g
    simp only [plan, Finset.sum_add_distrib]
    rw [hmid_clear d g]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_mul, ha0_clear k, one_mul]
  have hleaf_agg : ∀ d e g, ∑ i, E.plan i (xRoot i) (xMid i)
        (alpha0 i) (alpha1 i) (Sum.inr (Sum.inr (d, e))) g
      = (∑ i, E.endowLeaf i d e g)
        + ∑ k, E.divLeaf k d e g := by
    intro d e g
    simp only [plan, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_mul, ha1_clear d k, one_mul]
  have hnet_agg : (∑ i, ((claimPortfolioValue q0 (alpha0 i)
          + ∑ d, claimPortfolioValue (q1 d) (alpha1 i d))
        - (claimPortfolioValue q0 (E.theta i)
          + ∑ d, claimPortfolioValue (q1 d) (E.theta i)))) = 0 := by
    have hclaim_sum : ∀ (q : K -> ℝ) (a : I -> K -> ℝ),
        (∀ k, ∑ i, a i k = 1) ->
        ∑ i, claimPortfolioValue q (a i) = ∑ k, q k := by
      intro q a ha
      unfold claimPortfolioValue
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum, ha k, mul_one]
    have h1 : ∑ i, (claimPortfolioValue q0 (alpha0 i)
          + ∑ d, claimPortfolioValue (q1 d) (alpha1 i d))
        = (∑ k, q0 k) + ∑ d, ∑ k, q1 d k := by
      rw [Finset.sum_add_distrib, hclaim_sum q0 alpha0 ha0_clear]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      exact hclaim_sum (q1 d) (fun i => alpha1 i d)
        (fun k => ha1_clear d k)
    have h2 : ∑ i, (claimPortfolioValue q0 (E.theta i)
          + ∑ d, claimPortfolioValue (q1 d) (E.theta i))
        = (∑ k, q0 k) + ∑ d, ∑ k, q1 d k := by
      rw [Finset.sum_add_distrib,
        hclaim_sum q0 E.theta E.theta_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      exact hclaim_sum (q1 d) E.theta E.theta_sum
    rw [Finset.sum_sub_distrib, h1, h2, sub_self]
  exact ⟨pRoot, pMid, q0, q1, xRoot, xMid, alpha0, alpha1,
    hpRoot_pos, hpMid_pos, hq0_pos, hq1_pos, hP_sum,
    hxRoot_nonneg, hxMid_nonneg, ha0_nonneg, ha1_nonneg,
    hbudget_eq, hopt, hroot_clear, hmid_clear, ha0_clear,
    ha1_clear, hmid_agg, hleaf_agg,
    fun k d g => rfl, fun k d e g => rfl,
    fun k d g => stockMid_le_reqRoot E.Δ E.stockRoot E.stockMid
      k d g,
    fun k d e g => stockLeaf_le_reqMid E.Δ E.stockMid E.stockLeaf
      k d e g,
    fun k g inv hinv hfeas =>
      reqRoot_le_of_feasible E.Δ E.stockRoot E.stockMid k g
        hinv hfeas,
    fun k d g inv hinv hfeas =>
      reqMid_le_of_feasible E.Δ E.stockMid E.stockLeaf k d g
        hinv hfeas,
    hnet_agg⟩

end TreeEconomy

/-! ### Witness: chosen root strips differ, no resale -/

/-- Two households, one sector, intermediate and leaf shocks
`Bool`, one good. Household zero weights intermediate consumption
heavily; household one weights leaf consumption heavily. Stock is
unit at every node, `Δ` is identity, and `F` is constant unit,
so dividends are one by definition and required investment is
zero: production and investment are vacuous in this witness. -/
def witnessEconomy : TreeEconomy (Fin 2) Unit Bool Bool Unit where
  U := fun i c => if i = 0 then
      4 * c (Sum.inl ()) ()
        + 2 * (c (Sum.inr (Sum.inl false)) ()
            + c (Sum.inr (Sum.inl true)) ())
        + (1 / 4) * (c (Sum.inr (Sum.inr (false, false))) ()
            + c (Sum.inr (Sum.inr (false, true))) ()
            + c (Sum.inr (Sum.inr (true, false))) ()
            + c (Sum.inr (Sum.inr (true, true))) ())
    else
      4 * c (Sum.inl ()) ()
        + (1 / 2) * (c (Sum.inr (Sum.inl false)) ()
            + c (Sum.inr (Sum.inl true)) ())
        + (c (Sum.inr (Sum.inr (false, false))) ()
            + c (Sum.inr (Sum.inr (false, true))) ()
            + c (Sum.inr (Sum.inr (true, false))) ()
            + c (Sum.inr (Sum.inr (true, true))) ())
  U_cont := by
    intro i
    by_cases h : i = 0 <;> simp only [h, ite_true, ite_false] <;>
      continuity
  U_concave := by
    intro i
    refine ⟨convex_univ, ?_⟩
    intro c _ c' _ a b _ _ _
    by_cases h : i = 0 <;>
      simp only [h, ite_true, ite_false, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul] <;>
      apply le_of_eq <;> ring
  U_mono := by
    intro i c c' hle hlt
    obtain ⟨n, g, hn⟩ := hlt
    have hroot := hle (Sum.inl ()) ()
    have hmidF := hle (Sum.inr (Sum.inl false)) ()
    have hmidT := hle (Sum.inr (Sum.inl true)) ()
    have hleafFF := hle (Sum.inr (Sum.inr (false, false))) ()
    have hleafFT := hle (Sum.inr (Sum.inr (false, true))) ()
    have hleafTF := hle (Sum.inr (Sum.inr (true, false))) ()
    have hleafTT := hle (Sum.inr (Sum.inr (true, true))) ()
    have hstrict : c (Sum.inl ()) () < c' (Sum.inl ()) ()
        ∨ c (Sum.inr (Sum.inl false)) ()
            < c' (Sum.inr (Sum.inl false)) ()
        ∨ c (Sum.inr (Sum.inl true)) ()
            < c' (Sum.inr (Sum.inl true)) ()
        ∨ c (Sum.inr (Sum.inr (false, false))) ()
            < c' (Sum.inr (Sum.inr (false, false))) ()
        ∨ c (Sum.inr (Sum.inr (false, true))) ()
            < c' (Sum.inr (Sum.inr (false, true))) ()
        ∨ c (Sum.inr (Sum.inr (true, false))) ()
            < c' (Sum.inr (Sum.inr (true, false))) ()
        ∨ c (Sum.inr (Sum.inr (true, true))) ()
            < c' (Sum.inr (Sum.inr (true, true))) () := by
      cases g
      cases n with
      | inl u =>
          cases u
          exact Or.inl hn
      | inr n =>
          cases n with
          | inl d =>
              cases d with
              | false => exact Or.inr (Or.inl hn)
              | true => exact Or.inr (Or.inr (Or.inl hn))
          | inr de =>
              obtain ⟨d, e⟩ := de
              cases d with
              | false =>
                  cases e with
                  | false =>
                      exact Or.inr (Or.inr (Or.inr (Or.inl hn)))
                  | true =>
                      exact Or.inr (Or.inr (Or.inr
                        (Or.inr (Or.inl hn))))
              | true =>
                  cases e with
                  | false =>
                      exact Or.inr (Or.inr (Or.inr
                        (Or.inr (Or.inr (Or.inl hn)))))
                  | true =>
                      exact Or.inr (Or.inr (Or.inr
                        (Or.inr (Or.inr (Or.inr hn)))))
    by_cases h : i = 0 <;> simp only [h, ite_true, ite_false] <;>
      rcases hstrict with hs | hs | hs | hs | hs | hs | hs <;>
      linarith
  omegaRoot := fun _ _ => 1
  omegaRoot_pos := fun _ _ => one_pos
  omegaMid := fun _ _ _ => 1
  omegaMid_pos := fun _ _ _ => one_pos
  endowLeaf := fun _ _ _ _ => 0
  endowLeaf_nonneg := fun _ _ _ _ => le_rfl
  theta := fun _ _ => 1 / 2
  theta_pos := fun _ _ => by norm_num
  theta_sum := by
    intro k
    norm_num [Fin.sum_univ_two]
  Δ := fun _ s => s
  stockRoot := fun _ _ => 1
  stockRoot_nonneg := fun _ _ => zero_le_one
  stockMid := fun _ _ _ => 1
  stockMid_nonneg := fun _ _ _ => zero_le_one
  stockLeaf := fun _ _ _ _ => 1
  stockLeaf_nonneg := fun _ _ _ _ => zero_le_one
  F := fun _ _ _ => 1
  F_nonneg := fun _ _ _ _ => zero_le_one
  divMid_pos_somewhere := fun _ => ⟨false, (), one_pos⟩
  divLeaf_pos_somewhere := fun _ _ => ⟨false, (), one_pos⟩
  affordRoot := by
    intro i g
    have hreq : reqRoot
        ((fun _ s => s) : Unit -> (Unit -> ℝ) -> Unit -> ℝ)
        ((fun _ _ => 1) : Unit -> Unit -> ℝ)
        ((fun _ _ _ => 1) : Unit -> Bool -> Unit -> ℝ) () g = 0 := by
      simp [reqRoot]
    simp [hreq]
  affordMid := by
    intro i d g
    have hreq : reqMid
        ((fun _ s => s) : Unit -> (Unit -> ℝ) -> Unit -> ℝ)
        ((fun _ _ _ => 1) : Unit -> Bool -> Unit -> ℝ)
        ((fun _ _ _ _ => 1) :
          Unit -> Bool -> Bool -> Unit -> ℝ) () d g = 0 := by
      simp [reqMid]
    simp [hreq]

theorem witness_reqRoot (k g : Unit) :
    reqRoot witnessEconomy.Δ witnessEconomy.stockRoot
        witnessEconomy.stockMid k g = 0 := by
  cases k
  cases g
  simp [reqRoot, witnessEconomy]

theorem witness_reqMid (k : Unit) (d : Bool) (g : Unit) :
    reqMid witnessEconomy.Δ witnessEconomy.stockMid
        witnessEconomy.stockLeaf k d g = 0 := by
  cases k
  cases g
  simp [reqMid, witnessEconomy]

theorem witness_divMid (k : Unit) (d : Bool) (g : Unit) :
    witnessEconomy.divMid k d g = 1 := rfl

theorem witness_divLeaf (k : Unit) (d e : Bool) (g : Unit) :
    witnessEconomy.divLeaf k d e g = 1 := rfl

/-- Applying the headline to the witness economy forces the
chosen root strips to `(1, 0)` for the intermediate dividend and
`(0, 1)` for every leaf dividend strip. Both strips are chosen
at the root in one budget; there is no resale at the
intermediate node and no sequential holding period. Dividends
are one by definition from constant `F` and required investment
is zero, so production and investment are vacuous here. No
unique price is claimed. -/
theorem witness_tree_trade :
    ∃ (pRoot : Unit -> ℝ) (pMid : Bool -> Unit -> ℝ)
      (q0 : Unit -> ℝ) (q1 : Bool -> Unit -> ℝ)
      (_xRoot : Fin 2 -> Unit -> ℝ)
      (_xMid : Fin 2 -> Bool -> Unit -> ℝ)
      (alpha0 : Fin 2 -> Unit -> ℝ)
      (alpha1 : Fin 2 -> Bool -> Unit -> ℝ),
      (∀ g, 0 < pRoot g) ∧ (∀ d g, 0 < pMid d g) ∧
      (∀ k, 0 < q0 k) ∧ (∀ d k, 0 < q1 d k) ∧
      alpha0 0 () = 1 ∧ alpha0 1 () = 0 ∧
      (∀ d, alpha1 0 d () = 0) ∧ (∀ d, alpha1 1 d () = 1) ∧
      (∀ d, alpha1 0 d () ≠ alpha0 0 ()) ∧
      alpha0 ≠ witnessEconomy.theta ∧
      (∀ k, ∑ i, alpha0 i k = 1) ∧
      (∀ d k, ∑ i, alpha1 i d k = 1) ∧
      (∀ k d g, witnessEconomy.divMid k d g = 1) ∧
      (∀ k d e g, witnessEconomy.divLeaf k d e g = 1) ∧
      (∀ k g, reqRoot witnessEconomy.Δ witnessEconomy.stockRoot
          witnessEconomy.stockMid k g = 0) ∧
      (∀ k d g, reqMid witnessEconomy.Δ witnessEconomy.stockMid
          witnessEconomy.stockLeaf k d g = 0) := by
  obtain ⟨pRoot, pMid, q0, q1, xRoot, xMid, alpha0, alpha1,
    hpR, hpM, hq0, hq1, _hsum, hxR0, hxM0, ha00, ha10,
    hbudget, hopt, hrootclear, hmidclear, ha0clear, ha1clear,
    _hmidagg, _hleafagg, _hdivM, _hdivL, _hstockM, _hstockL,
    _hreqM, _hreqL, _hnet⟩ :=
    witnessEconomy.tree_trade_equilibrium_exists
  have hpR' : 0 < pRoot () := hpR ()
  have hq0' : 0 < q0 () := hq0 ()
  have hq1' : ∀ d, 0 < q1 d () := fun d => hq1 d ()
  have hpM' : ∀ d, 0 < pMid d () := fun d => hpM d ()
  have hroot2 : xRoot 0 () + xRoot 1 () = 2 := by
    have h := hrootclear ()
    rw [Fin.sum_univ_two] at h
    simp only [Finset.univ_unique, Finset.sum_singleton,
      witness_reqRoot, sub_zero] at h
    have homega : (∑ i, witnessEconomy.omegaRoot i ()) = 2 := by
      simp [witnessEconomy]
    rw [homega] at h
    exact h
  have hmid2 : ∀ d, xMid 0 d () + xMid 1 d () = 2 := by
    intro d
    have h := hmidclear d ()
    rw [Fin.sum_univ_two] at h
    simp only [Finset.univ_unique, Finset.sum_singleton,
      witness_reqMid, sub_zero] at h
    have homega : (∑ i, witnessEconomy.omegaMid i d ()) = 2 := by
      simp [witnessEconomy]
    rw [homega] at h
    exact h
  have ha0sum : alpha0 0 () + alpha0 1 () = 1 := by
    have h := ha0clear ()
    rwa [Fin.sum_univ_two] at h
  have ha1sum : ∀ d, alpha1 0 d () + alpha1 1 d () = 1 := by
    intro d
    have h := ha1clear d ()
    rwa [Fin.sum_univ_two] at h
  have hbud : ∀ i, pRoot () * xRoot i ()
        + pMid false () * xMid i false ()
        + pMid true () * xMid i true ()
        + q0 () * alpha0 i ()
        + q1 false () * alpha1 i false ()
        + q1 true () * alpha1 i true ()
      = pRoot () + pMid false () + pMid true ()
        + (q0 () + q1 false () + q1 true ()) / 2 := by
    intro i
    have h := hbudget i
    simp only [valueOf, wealthOf, rootValue, midValue,
      claimPortfolioValue, Finset.univ_unique, Finset.sum_singleton,
      Fintype.sum_bool, witness_reqRoot, witness_reqMid] at h
    simp only [witnessEconomy] at h
    linarith only [h]
  have hutil : ∀ (i : Fin 2) (xR : Unit -> ℝ)
        (xM : Bool -> Unit -> ℝ) (a0 : Unit -> ℝ)
        (a1 : Bool -> Unit -> ℝ),
      witnessEconomy.U i (witnessEconomy.plan i xR xM a0 a1)
        = if i = 0 then
            4 * xR () + 2 * xM false () + 2 * xM true ()
              + 4 * a0 () + (1 / 2) * a1 false ()
              + (1 / 2) * a1 true ()
          else
            4 * xR () + (1 / 2) * xM false ()
              + (1 / 2) * xM true ()
              + a0 () + 2 * a1 false () + 2 * a1 true () := by
    intro i xR xM a0 a1
    by_cases h : i = 0 <;>
      simp [witnessEconomy, TreeEconomy.plan, TreeEconomy.divMid,
        TreeEconomy.divLeaf, h] <;> ring
  -- One perturbation principle for the witness: a budget-feasible
  -- change in root goods, intermediate goods and holdings cannot
  -- raise linear utility.
  have hperturb : ∀ (i : Fin 2) (dxR dxMF dxMT da0 da1F da1T : ℝ),
      0 ≤ xRoot i () + dxR ->
      0 ≤ xMid i false () + dxMF ->
      0 ≤ xMid i true () + dxMT ->
      0 ≤ alpha0 i () + da0 ->
      0 ≤ alpha1 i false () + da1F ->
      0 ≤ alpha1 i true () + da1T ->
      pRoot () * dxR + pMid false () * dxMF
          + pMid true () * dxMT + q0 () * da0
          + q1 false () * da1F + q1 true () * da1T ≤ 0 ->
      (if i = 0 then
          4 * dxR + 2 * dxMF + 2 * dxMT + 4 * da0
            + (1 / 2) * da1F + (1 / 2) * da1T
        else
          4 * dxR + (1 / 2) * dxMF + (1 / 2) * dxMT + da0
            + 2 * da1F + 2 * da1T) ≤ 0 := by
    intro i dxR dxMF dxMT da0 da1F da1T h1 h2 h3 h4 h5 h6 hchange
    have hle := hopt i
      (fun _ => xRoot i () + dxR)
      (fun d _ => xMid i d ()
        + match d with | false => dxMF | true => dxMT)
      (fun _ => alpha0 i () + da0)
      (fun d _ => alpha1 i d ()
        + match d with | false => da1F | true => da1T)
      (fun g => by cases g; exact h1)
      (fun d g => by
        cases g
        cases d with
        | false => simpa using h2
        | true => simpa using h3)
      (fun k => by cases k; exact h4)
      (fun d k => by
        cases k
        cases d with
        | false => simpa using h5
        | true => simpa using h6)
      (by
        have hval : valueOf pRoot pMid q0 q1
              (fun _ => xRoot i () + dxR)
              (fun d _ => xMid i d ()
                + match d with | false => dxMF | true => dxMT)
              (fun _ => alpha0 i () + da0)
              (fun d _ => alpha1 i d ()
                + match d with | false => da1F | true => da1T)
            = valueOf pRoot pMid q0 q1 (xRoot i) (xMid i)
                (alpha0 i) (alpha1 i)
              + (pRoot () * dxR + pMid false () * dxMF
                + pMid true () * dxMT + q0 () * da0
                + q1 false () * da1F + q1 true () * da1T) := by
          simp only [valueOf, rootValue, midValue,
            claimPortfolioValue, Finset.univ_unique,
            Finset.sum_singleton, Fintype.sum_bool]
          simp
          ring
        rw [hval, hbudget i]
        linarith only [hchange])
    rw [hutil i, hutil i] at hle
    by_cases hi : i = 0 <;> simp only [hi, ite_true, ite_false]
      at hle ⊢ <;> linarith only [hle]
  have hpRne : pRoot () ≠ 0 := hpR'.ne'
  have hq0ne : q0 () ≠ 0 := hq0'.ne'
  have hq1F : 0 < q1 false () := hq1' false
  have hq1T : 0 < q1 true () := hq1' true
  -- Price bounds from selling a held claim for root goods, and
  -- from buying a claim with root goods.
  have hq0_le_of_alpha01_pos : 0 < alpha0 1 () ->
      q0 () ≤ pRoot () / 4 := by
    intro ha
    have hchange := hperturb 1
      (q0 () * (alpha0 1 () / 2) / pRoot ()) 0 0
      (-(alpha0 1 () / 2)) 0 0
      (add_nonneg (hxR0 1 ())
        (div_nonneg (mul_nonneg hq0'.le (by linarith))
          hpR'.le))
      (by simp [hxM0 1 false ()])
      (by simp [hxM0 1 true ()])
      (by linarith only [ha00 1 ()])
      (by simp [ha10 1 false ()])
      (by simp [ha10 1 true ()])
      (by field_simp [hpRne, hq0ne, hq1F.ne', hq1T.ne']; linarith only [ha])
    norm_num at hchange
    have hmul := mul_le_mul_of_nonneg_right hchange hpR'.le
    field_simp [hpRne, hq0ne, hq1F.ne', hq1T.ne'] at hmul
    nlinarith only [hmul, ha, hpR', hq0']
  have hq0_ge_of_xRoot0_pos : 0 < xRoot 0 () ->
      pRoot () ≤ q0 () := by
    intro hx
    have hchange := hperturb 0 (-(xRoot 0 () / 2)) 0 0
      (pRoot () * xRoot 0 () / (2 * q0 ())) 0 0
      (by linarith only [hxR0 0 ()])
      (by simp [hxM0 0 false ()])
      (by simp [hxM0 0 true ()])
      (add_nonneg (ha00 0 ())
        (div_nonneg (mul_nonneg hpR'.le hx.le)
          (by positivity)))
      (by simp [ha10 0 false ()])
      (by simp [ha10 0 true ()])
      (by field_simp [hpRne, hq0ne, hq1F.ne', hq1T.ne']; linarith only [hx])
    norm_num at hchange
    have hmul := mul_le_mul_of_nonneg_right hchange hq0'.le
    field_simp [hpRne, hq0ne, hq1F.ne', hq1T.ne'] at hmul
    nlinarith only [hmul, hx, hpR', hq0']
  have hq1_le_of_alpha10_pos : ∀ d, 0 < alpha1 0 d () ->
      q1 d () ≤ pRoot () / 8 := by
    intro d ha
    have hchange := hperturb 0
      (q1 d () * (alpha1 0 d () / 2) / pRoot ()) 0 0 0
      (if d = false then -(alpha1 0 d () / 2) else 0)
      (if d = false then 0 else -(alpha1 0 d () / 2))
      (add_nonneg (hxR0 0 ())
        (div_nonneg (mul_nonneg (hq1' d).le (by linarith))
          hpR'.le))
      (by simp [hxM0 0 false ()])
      (by simp [hxM0 0 true ()])
      (by simp [ha00 0 ()])
      (by cases d <;> simp <;> linarith only [ha10 0 false (), ha])
      (by cases d <;> simp <;> linarith only [ha10 0 true (), ha])
      (by cases d <;> simp <;> field_simp [hpRne, hq0ne, hq1F.ne', hq1T.ne'] <;> linarith only [ha])
    cases d <;> norm_num at hchange
    · have hmul := mul_le_mul_of_nonneg_right hchange hpR'.le
      field_simp [hpRne, hq0ne, hq1F.ne', hq1T.ne'] at hmul
      nlinarith only [hmul, ha, hpR', hq1F]
    · have hmul := mul_le_mul_of_nonneg_right hchange hpR'.le
      field_simp [hpRne, hq0ne, hq1F.ne', hq1T.ne'] at hmul
      nlinarith only [hmul, ha, hpR', hq1T]
  have hq1_ge_of_xRoot1_pos : ∀ d, 0 < xRoot 1 () ->
      pRoot () / 2 ≤ q1 d () := by
    intro d hx
    have hchange := hperturb 1 (-(xRoot 1 () / 2)) 0 0 0
      (if d = false
        then pRoot () * xRoot 1 () / (2 * q1 d ()) else 0)
      (if d = false then 0
        else pRoot () * xRoot 1 () / (2 * q1 d ()))
      (by linarith only [hxR0 1 ()])
      (by simp [hxM0 1 false ()])
      (by simp [hxM0 1 true ()])
      (by simp [ha00 1 ()])
      (by
        cases d <;> simp
        · exact add_nonneg (ha10 1 false ())
            (div_nonneg (mul_nonneg hpR'.le hx.le)
              (by positivity))
        · exact ha10 1 false ())
      (by
        cases d <;> simp
        · exact ha10 1 true ()
        · exact add_nonneg (ha10 1 true ())
            (div_nonneg (mul_nonneg hpR'.le hx.le)
              (by positivity)))
      (by cases d <;> simp <;> field_simp [hpRne, hq0ne, hq1F.ne', hq1T.ne'] <;> linarith only [hx])
    cases d <;> norm_num at hchange
    · have hmul := mul_le_mul_of_nonneg_right hchange hq1F.le
      field_simp [hpRne, hq0ne, hq1F.ne', hq1T.ne'] at hmul
      nlinarith only [hmul, hx, hpR', hq1F]
    · have hmul := mul_le_mul_of_nonneg_right hchange hq1T.le
      field_simp [hpRne, hq0ne, hq1F.ne', hq1T.ne'] at hmul
      nlinarith only [hmul, hx, hpR', hq1T]
  have hclaim1_bound : ∀ d,
      q1 d () * alpha1 1 d () ≤ pRoot () / 2 := by
    intro d
    by_cases ha : alpha1 1 d () = 0
    · simp only [ha, mul_zero]
      linarith only [hpR']
    · have hapos : 0 < alpha1 1 d () :=
        lt_of_le_of_ne (ha10 1 d ()) (Ne.symm ha)
      have hchange := hperturb 1
        (q1 d () * (alpha1 1 d () / 2) / pRoot ()) 0 0 0
        (if d = false then -(alpha1 1 d () / 2) else 0)
        (if d = false then 0 else -(alpha1 1 d () / 2))
        (add_nonneg (hxR0 1 ())
          (div_nonneg (mul_nonneg (hq1' d).le (by linarith))
            hpR'.le))
        (by simp [hxM0 1 false ()])
        (by simp [hxM0 1 true ()])
        (by simp [ha00 1 ()])
        (by cases d <;> simp <;>
          linarith only [ha10 1 false (), hapos])
        (by cases d <;> simp <;>
          linarith only [ha10 1 true (), hapos])
        (by cases d <;> simp <;> field_simp [hpRne, hq0ne, hq1F.ne', hq1T.ne'] <;>
          linarith only [hapos])
      have hq1le : q1 d () ≤ pRoot () / 2 := by
        cases d <;> norm_num at hchange
        · have hmul :=
            mul_le_mul_of_nonneg_right hchange hpR'.le
          field_simp [hpRne, hq0ne, hq1F.ne', hq1T.ne'] at hmul
          nlinarith only [hmul, hapos, hpR', hq1F]
        · have hmul :=
            mul_le_mul_of_nonneg_right hchange hpR'.le
          field_simp [hpRne, hq0ne, hq1F.ne', hq1T.ne'] at hmul
          nlinarith only [hmul, hapos, hpR', hq1T]
      have hale : alpha1 1 d () ≤ 1 := by
        have h := ha1sum d
        linarith only [ha10 0 d (), h]
      nlinarith only [hq1le, hale, hapos, hpR', hq1' d,
        mul_le_mul hq1le hale hapos.le (by linarith only [hpR'])]
  -- Root holdings are forced to household zero.
  have ha01 : alpha0 1 () = 0 := by
    by_contra hne
    have ha01pos : 0 < alpha0 1 () :=
      lt_of_le_of_ne (ha00 1 ()) (Ne.symm hne)
    have hq0le : q0 () ≤ pRoot () / 4 :=
      hq0_le_of_alpha01_pos ha01pos
    by_cases hx0 : xRoot 0 () = 0
    · have hx1 : xRoot 1 () = 2 := by linarith only [hroot2, hx0]
      have hq1ge : ∀ d, pRoot () / 2 ≤ q1 d () :=
        fun d => hq1_ge_of_xRoot1_pos d (by linarith only [hx1])
      have ha10zero : ∀ d, alpha1 0 d () = 0 := by
        intro d
        by_contra hne1
        have hapos : 0 < alpha1 0 d () :=
          lt_of_le_of_ne (ha10 0 d ()) (Ne.symm hne1)
        have hchange := hperturb 0 0 0 0
          (q1 d () * (alpha1 0 d () / 2) / q0 ())
          (if d = false then -(alpha1 0 d () / 2) else 0)
          (if d = false then 0 else -(alpha1 0 d () / 2))
          (by simp [hxR0 0 ()])
          (by simp [hxM0 0 false ()])
          (by simp [hxM0 0 true ()])
          (add_nonneg (ha00 0 ())
            (div_nonneg
              (mul_nonneg (hq1' d).le (by linarith)) hq0'.le))
          (by cases d <;> simp <;>
            linarith only [ha10 0 false (), hapos])
          (by cases d <;> simp <;>
            linarith only [ha10 0 true (), hapos])
          (by cases d <;> simp <;> field_simp [hpRne, hq0ne, hq1F.ne', hq1T.ne'] <;>
            linarith only [hapos])
        have hq1le : q1 d () ≤ q0 () / 8 := by
          cases d <;> norm_num at hchange
          · have hmul :=
              mul_le_mul_of_nonneg_right hchange hq0'.le
            field_simp [hpRne, hq0ne, hq1F.ne', hq1T.ne'] at hmul
            nlinarith only [hmul, hapos, hq0', hq1F]
          · have hmul :=
              mul_le_mul_of_nonneg_right hchange hq0'.le
            field_simp [hpRne, hq0ne, hq1F.ne', hq1T.ne'] at hmul
            nlinarith only [hmul, hapos, hq0', hq1T]
        have h1 := hq1ge d
        linarith only [hq1le, hq0le, h1, hpR']
      have hmidbound : ∀ d,
          pMid d () * xMid 0 d () ≤ pRoot () / 4 := by
        intro d
        by_cases hx : xMid 0 d () = 0
        · simp only [hx, mul_zero]
          linarith only [hpR']
        · have hxpos : 0 < xMid 0 d () :=
            lt_of_le_of_ne (hxM0 0 d ()) (Ne.symm hx)
          have hchange := hperturb 0 0
            (if d = false then -(xMid 0 d () / 2) else 0)
            (if d = false then 0 else -(xMid 0 d () / 2))
            (pMid d () * (xMid 0 d () / 2) / q0 ()) 0 0
            (by simp [hxR0 0 ()])
            (by cases d <;> simp <;>
              linarith only [hxM0 0 false (), hxpos])
            (by cases d <;> simp <;>
              linarith only [hxM0 0 true (), hxpos])
            (add_nonneg (ha00 0 ())
              (div_nonneg
                (mul_nonneg (hpM' d).le (by linarith)) hq0'.le))
            (by simp [ha10 0 false ()])
            (by simp [ha10 0 true ()])
            (by cases d <;> simp <;> field_simp [hpRne, hq0ne, hq1F.ne', hq1T.ne'] <;>
              linarith only [hxpos])
          have hple : pMid d () ≤ q0 () / 2 := by
            cases d <;> norm_num at hchange
            · have hmul :=
                mul_le_mul_of_nonneg_right hchange hq0'.le
              field_simp [hpRne, hq0ne, hq1F.ne', hq1T.ne'] at hmul
              nlinarith only [hmul, hxpos, hq0', hpM' false]
            · have hmul :=
                mul_le_mul_of_nonneg_right hchange hq0'.le
              field_simp [hpRne, hq0ne, hq1F.ne', hq1T.ne'] at hmul
              nlinarith only [hmul, hxpos, hq0', hpM' true]
          have hxle : xMid 0 d () ≤ 2 := by
            have h := hmid2 d
            linarith only [hxM0 1 d (), h]
          have hprod := mul_le_mul hple hxle hxpos.le
            (by linarith only [hq0'])
          nlinarith only [hprod, hq0le, hpR']
      have ha00le : alpha0 0 () ≤ 1 := by
        linarith only [ha0sum, ha00 1 ()]
      have hbud0 := hbud 0
      rw [hx0, ha10zero false, ha10zero true] at hbud0
      have hbF := hmidbound false
      have hbT := hmidbound true
      have hq1Fge := hq1ge false
      have hq1Tge := hq1ge true
      nlinarith only [hbud0, hbF, hbT, hq0le, ha00le, hpR', hq0',
        hpM' false, hpM' true, hq1Fge, hq1Tge,
        mul_le_mul_of_nonneg_left ha00le hq0'.le]
    · have hx0pos : 0 < xRoot 0 () :=
        lt_of_le_of_ne (hxR0 0 ()) (Ne.symm hx0)
      have hq0ge := hq0_ge_of_xRoot0_pos hx0pos
      linarith only [hq0le, hq0ge, hpR']
  have ha00eq : alpha0 0 () = 1 := by linarith only [ha0sum, ha01]
  -- Intermediate holdings are forced to household one.
  have ha10zero : ∀ d, alpha1 0 d () = 0 := by
    intro d
    by_contra hne
    have hapos : 0 < alpha1 0 d () :=
      lt_of_le_of_ne (ha10 0 d ()) (Ne.symm hne)
    have hq1le : q1 d () ≤ pRoot () / 8 :=
      hq1_le_of_alpha10_pos d hapos
    by_cases hx1 : xRoot 1 () = 0
    · have hx0 : xRoot 0 () = 2 := by linarith only [hroot2, hx1]
      have hq0ge : pRoot () ≤ q0 () :=
        hq0_ge_of_xRoot0_pos (by linarith only [hx0])
      have ha01zero : alpha0 1 () = 0 := ha01
      have hmidbound : ∀ d',
          pMid d' () * xMid 1 d' () ≤ pRoot () / 16 := by
        intro d'
        by_cases hx : xMid 1 d' () = 0
        · simp only [hx, mul_zero]
          linarith only [hpR']
        · have hxpos : 0 < xMid 1 d' () :=
            lt_of_le_of_ne (hxM0 1 d' ()) (Ne.symm hx)
          have hchange := hperturb 1 0
            (if d' = false then -(xMid 1 d' () / 2) else 0)
            (if d' = false then 0 else -(xMid 1 d' () / 2)) 0
            (if d = false
              then pMid d' () * (xMid 1 d' () / 2) / q1 d ()
              else 0)
            (if d = false then 0
              else pMid d' () * (xMid 1 d' () / 2) / q1 d ())
            (by simp [hxR0 1 ()])
            (by cases d' <;> simp <;>
              linarith only [hxM0 1 false (), hxpos])
            (by cases d' <;> simp <;>
              linarith only [hxM0 1 true (), hxpos])
            (by simp [ha00 1 ()])
            (by
              cases d <;> simp
              · exact add_nonneg (ha10 1 false ())
                  (div_nonneg
                    (mul_nonneg (hpM' d').le (by linarith only [hxpos]))
                    hq1F.le)
              · exact ha10 1 false ())
            (by
              cases d <;> simp
              · exact ha10 1 true ()
              · exact add_nonneg (ha10 1 true ())
                  (div_nonneg
                    (mul_nonneg (hpM' d').le (by linarith only [hxpos]))
                    hq1T.le))
            (by cases d <;> cases d' <;> simp <;> field_simp [hpRne, hq0ne, hq1F.ne', hq1T.ne'] <;>
              linarith only [hxpos])
          have hchange2 : -(xMid 1 d' () / 4)
              + 2 * (pMid d' () * (xMid 1 d' () / 2)
                  / q1 d ()) ≤ 0 := by
            cases d <;> cases d' <;> norm_num at hchange ⊢ <;>
              linarith only [hchange]
          have hple : pMid d' () ≤ q1 d () / 4 := by
            have heq : 2 * (pMid d' () * (xMid 1 d' () / 2)
                  / q1 d ())
                = pMid d' () * xMid 1 d' () / q1 d () := by
              field_simp [hpRne, hq0ne, hq1F.ne', hq1T.ne']
            rw [heq] at hchange2
            have hdiv : pMid d' () * xMid 1 d' () / q1 d ()
                ≤ xMid 1 d' () / 4 := by
              linarith only [hchange2]
            have hmul := (div_le_iff₀ (hq1' d)).mp hdiv
            have hmul2 : pMid d' () * xMid 1 d' ()
                ≤ (q1 d () / 4) * xMid 1 d' () := by
              linarith only [hmul]
            exact le_of_mul_le_mul_right hmul2 hxpos
          have hxle : xMid 1 d' () ≤ 2 := by
            have h := hmid2 d'
            linarith only [hxM0 0 d' (), h]
          have hprod := mul_le_mul hple hxle hxpos.le
            (by linarith only [hq1' d])
          nlinarith only [hprod, hq1le, hpR']
      have hbud1 := hbud 1
      rw [hx1, ha01zero] at hbud1
      have hbF := hmidbound false
      have hbT := hmidbound true
      have hcF := hclaim1_bound false
      have hcT := hclaim1_bound true
      have hcd : q1 d () * alpha1 1 d () ≤ pRoot () / 8 := by
        have hale : alpha1 1 d () ≤ 1 := by
          have h := ha1sum d
          linarith only [ha10 0 d (), h]
        nlinarith only [hq1le, hale, ha10 1 d (), hpR', hq1' d,
          mul_le_mul hq1le hale (ha10 1 d ()) (by linarith)]
      have hcsum : q1 false () * alpha1 1 false ()
          + q1 true () * alpha1 1 true ()
          ≤ 5 * pRoot () / 8 := by
        cases d
        · linarith only [hcd, hcT]
        · linarith only [hcd, hcF]
      nlinarith only [hbud1, hbF, hbT, hcsum, hq0ge, hpR', hq0',
        hpM' false, hpM' true, hq1F, hq1T]
    · have hx1pos : 0 < xRoot 1 () :=
        lt_of_le_of_ne (hxR0 1 ()) (Ne.symm hx1)
      have hq1ge := hq1_ge_of_xRoot1_pos d hx1pos
      linarith only [hq1le, hq1ge, hpR']
  have ha11 : ∀ d, alpha1 1 d () = 1 := by
    intro d
    have h := ha1sum d
    rw [ha10zero d] at h
    linarith only [h]
  refine ⟨pRoot, pMid, q0, q1, xRoot, xMid, alpha0, alpha1,
    hpR, hpM, hq0, hq1, ha00eq, ha01, ha10zero, ha11,
    fun d => by rw [ha10zero d, ha00eq]; norm_num,
    ?_, ha0clear, ha1clear,
    fun k d g => witness_divMid k d g,
    fun k d e g => witness_divLeaf k d e g,
    fun k g => witness_reqRoot k g,
    fun k d g => witness_reqMid k d g⟩
  intro hEq
  have h := congrFun (congrFun hEq 0) ()
  rw [ha00eq] at h
  have htheta : witnessEconomy.theta 0 () = 1 / 2 := rfl
  rw [htheta] at h
  norm_num at h

/-- NEGATIVE: standalone scalar analogue, not the same model.
Unit endowments, zero investment, initial holdings one quarter
each summing to one half cannot support exact goods clearing,
exact strip clearing, budget exhaustion and positive strip
prices; half the strip value is unpaid. Optimality is not
assumed. `theta_sum` is a structure field, so the headline
itself cannot drop it; this analogue checks the accounting. -/
theorem theta_sum_NEGATIVE :
    ¬ ∃ (pR pM q0 q1 xR0 xR1 xM0 xM1 a00 a01 a10 a11 : ℝ),
      0 < q0 ∧ 0 < q1 ∧
      pR * xR0 + pM * xM0 + q0 * a00 + q1 * a10
        = pR + pM + (q0 + q1) / 4 ∧
      pR * xR1 + pM * xM1 + q0 * a01 + q1 * a11
        = pR + pM + (q0 + q1) / 4 ∧
      xR0 + xR1 = 2 ∧ xM0 + xM1 = 2 ∧
      a00 + a01 = 1 ∧ a10 + a11 = 1 := by
  rintro ⟨pR, pM, q0, q1, xR0, xR1, xM0, xM1, a00, a01, a10,
    a11, hq0, hq1, hb0, hb1, hroot, hmid, ha0, ha1⟩
  have hsum : pR * (xR0 + xR1) + pM * (xM0 + xM1)
        + q0 * (a00 + a01) + q1 * (a10 + a11)
      = 2 * pR + 2 * pM + (q0 + q1) / 2 := by
    linarith only [hb0, hb1]
  rw [hroot, hmid, ha0, ha1] at hsum
  linarith only [hsum, hq0, hq1]

/-! ### Sector choice on the depth-two tree (R2) -/

/-- Sector technology on the depth-two tree, mirroring
`GeneralOwnership.ProdEconomy`: depreciation operator with
continuity, monotonicity, nonnegativity, below-stock and
concavity; primitive root stock; set-valued output map `Φ` with
nonnegative outputs, zero output feasible, zero stock allowing
only zero output, convex closed graph, output bound and
investment cap. Output in `treeFeasible` is `Φ k stock 0`:
investment builds stock only and is not a current input. -/
structure SectorTech (K D L G : Type*) [Fintype K] [Fintype D]
    [Fintype L] [Fintype G] [Nonempty D] [Nonempty L] where
  Δ : K -> (G -> ℝ) -> G -> ℝ
  Δ_cont : ∀ k, Continuous (Δ k)
  Δ_mono : ∀ k (s s' : G -> ℝ), (∀ g, s g ≤ s' g) ->
    ∀ g, Δ k s g ≤ Δ k s' g
  Δ_nonneg : ∀ k (s : G -> ℝ), (∀ g, 0 ≤ s g) ->
    ∀ g, 0 ≤ Δ k s g
  Δ_le : ∀ k (s : G -> ℝ), (∀ g, 0 ≤ s g) -> ∀ g, Δ k s g ≤ s g
  Δ_concave : ∀ k (s s' : G -> ℝ) (a b : ℝ), 0 ≤ a -> 0 ≤ b ->
    a + b = 1 -> ∀ g,
      a * Δ k s g + b * Δ k s' g ≤ Δ k (a • s + b • s') g
  stockRoot : K -> G -> ℝ
  stockRoot_nonneg : ∀ k g, 0 ≤ stockRoot k g
  Φ : K -> (G -> ℝ) -> (G -> ℝ) -> Set (G -> ℝ)
  Φ_nonneg : ∀ k (s inv out : G -> ℝ), out ∈ Φ k s inv ->
    ∀ g, 0 ≤ out g
  Φ_zero : ∀ k (s : G -> ℝ), (∀ g, 0 ≤ s g) -> (0 : G -> ℝ) ∈ Φ k s 0
  Φ_zero_stock : ∀ k (inv out : G -> ℝ), out ∈ Φ k 0 inv ->
    ∀ g, out g = 0
  Φ_graph_convex : ∀ k,
    Convex ℝ (GeneralOwnership.productionGraph (Φ k))
  Φ_graph_closed : ∀ k,
    IsClosed (GeneralOwnership.productionGraph (Φ k))
  bound : K -> G -> ℝ
  Φ_bound : ∀ k (s inv out : G -> ℝ), out ∈ Φ k s inv ->
    ∀ g, out g ≤ bound k g
  cap : K -> G -> ℝ
  cap_nonneg : ∀ k g, 0 ≤ cap k g

/-- Sector tuple on the tree: intermediate stock, leaf stock,
root investment, intermediate investment, intermediate output,
leaf output. -/
abbrev TreeTuple (D L G : Type*) :=
  (D -> G -> ℝ) × (D -> L -> G -> ℝ) × (G -> ℝ) ×
    (D -> G -> ℝ) × (D -> G -> ℝ) × (D -> L -> G -> ℝ)

/-- Feasible sector tuple for sector `k`: nonnegative stocks and
investment, outputs in `Φ k stock 0`, and stock recursion at
both legs. No cap here; the cap is in `treeTupleSet`. -/
def treeFeasible (S : SectorTech K D L G) (k : K)
    (z : TreeTuple D L G) : Prop :=
  (∀ d g, 0 ≤ z.1 d g) ∧ (∀ d e g, 0 ≤ z.2.1 d e g) ∧
  (∀ g, 0 ≤ z.2.2.1 g) ∧ (∀ d g, 0 ≤ z.2.2.2.1 d g) ∧
  (∀ d, z.2.2.2.2.1 d ∈ S.Φ k (z.1 d) 0) ∧
  (∀ d e, z.2.2.2.2.2 d e ∈ S.Φ k (z.2.1 d e) 0) ∧
  (∀ d g, z.1 d g ≤ S.Δ k (S.stockRoot k) g + z.2.2.1 g) ∧
  (∀ d e g, z.2.1 d e g ≤ S.Δ k (z.1 d) g + z.2.2.2.1 d g)

/-- Capped feasible sector tuples, written as an intersection so
closedness is factor by factor, as in `ProdEconomy.pathTupleSet`.
Use `mem_treeTupleSet` for the feasible-plus-cap form. -/
def treeTupleSet (S : SectorTech K D L G) (k : K) :
    Set (TreeTuple D L G) :=
  (⋂ d, ⋂ g, {z | 0 ≤ z.1 d g}) ∩
  ((⋂ d, ⋂ e, ⋂ g, {z | 0 ≤ z.2.1 d e g}) ∩
  ((⋂ g, {z | 0 ≤ z.2.2.1 g}) ∩
  ((⋂ d, ⋂ g, {z | 0 ≤ z.2.2.2.1 d g}) ∩
  ((⋂ d, {z | (z.1 d, (0 : G -> ℝ), z.2.2.2.2.1 d) ∈
      GeneralOwnership.productionGraph (S.Φ k)}) ∩
  ((⋂ d, ⋂ e, {z | (z.2.1 d e, (0 : G -> ℝ), z.2.2.2.2.2 d e) ∈
      GeneralOwnership.productionGraph (S.Φ k)}) ∩
  ((⋂ d, ⋂ g, {z | z.1 d g
      ≤ S.Δ k (S.stockRoot k) g + z.2.2.1 g}) ∩
  ((⋂ d, ⋂ e, ⋂ g, {z | z.2.1 d e g
      ≤ S.Δ k (z.1 d) g + z.2.2.2.1 d g}) ∩
  ((⋂ g, {z | z.2.2.1 g ≤ S.cap k g}) ∩
  (⋂ d, ⋂ g, {z | z.2.2.2.1 d g ≤ S.cap k g})))))))))

theorem mem_treeTupleSet {S : SectorTech K D L G} {k : K}
    {z : TreeTuple D L G} :
    z ∈ treeTupleSet S k ↔ treeFeasible S k z ∧
      (∀ g, z.2.2.1 g ≤ S.cap k g) ∧
      (∀ d g, z.2.2.2.1 d g ≤ S.cap k g) := by
  constructor
  · intro hz
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hz
    refine ⟨⟨fun d g => Set.mem_iInter.mp (Set.mem_iInter.mp h1 d) g,
      fun d e g => Set.mem_iInter.mp
        (Set.mem_iInter.mp (Set.mem_iInter.mp h2 d) e) g,
      fun g => Set.mem_iInter.mp h3 g,
      fun d g => Set.mem_iInter.mp (Set.mem_iInter.mp h4 d) g,
      fun d => (Set.mem_iInter.mp h5 d).2.2,
      fun d e => (Set.mem_iInter.mp
        (Set.mem_iInter.mp h6 d) e).2.2,
      fun d g => Set.mem_iInter.mp (Set.mem_iInter.mp h7 d) g,
      fun d e g => Set.mem_iInter.mp
        (Set.mem_iInter.mp (Set.mem_iInter.mp h8 d) e) g⟩,
      fun g => Set.mem_iInter.mp h9 g,
      fun d g => Set.mem_iInter.mp (Set.mem_iInter.mp h10 d) g⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, h9, h10⟩
    refine ⟨Set.mem_iInter.mpr fun d => Set.mem_iInter.mpr
        fun g => h1 d g,
      Set.mem_iInter.mpr fun d => Set.mem_iInter.mpr fun e =>
        Set.mem_iInter.mpr fun g => h2 d e g,
      Set.mem_iInter.mpr fun g => h3 g,
      Set.mem_iInter.mpr fun d => Set.mem_iInter.mpr
        fun g => h4 d g,
      Set.mem_iInter.mpr fun d =>
        ⟨h1 d, fun g => by simp, h5 d⟩,
      Set.mem_iInter.mpr fun d => Set.mem_iInter.mpr fun e =>
        ⟨h2 d e, fun g => by simp, h6 d e⟩,
      Set.mem_iInter.mpr fun d => Set.mem_iInter.mpr
        fun g => h7 d g,
      Set.mem_iInter.mpr fun d => Set.mem_iInter.mpr fun e =>
        Set.mem_iInter.mpr fun g => h8 d e g,
      Set.mem_iInter.mpr fun g => h9 g,
      Set.mem_iInter.mpr fun d => Set.mem_iInter.mpr
        fun g => h10 d g⟩

/-- Sector profit at node state prices: intermediate and leaf
output value less root and intermediate investment value.
Output buyer NOWHERE, investment supplier NOWHERE, profit
receiver NOWHERE. -/
def sectorProfit (pRoot : G -> ℝ) (pMid : D -> G -> ℝ)
    (pLeaf : D -> L -> G -> ℝ) (z : TreeTuple D L G) : ℝ :=
  (∑ d, ∑ g, pMid d g * z.2.2.2.2.1 d g)
    + (∑ d, ∑ e, ∑ g, pLeaf d e g * z.2.2.2.2.2 d e g)
    - (∑ g, pRoot g * z.2.2.1 g)
    - (∑ d, ∑ g, pMid d g * z.2.2.2.1 d g)

theorem treeTupleSet_zero_mem (S : SectorTech K D L G) (k : K) :
    ((fun _ _ => 0), (fun _ _ _ => 0), (fun _ => 0),
      (fun _ _ => 0), (fun _ _ => 0), (fun _ _ _ => 0)) ∈
      treeTupleSet S k := by
  rw [mem_treeTupleSet]
  refine ⟨⟨fun d g => le_refl 0, fun d e g => le_refl 0,
    fun g => le_refl 0, fun d g => le_refl 0,
    fun d => S.Φ_zero k 0 (fun g => by simp),
    fun d e => S.Φ_zero k 0 (fun g => by simp),
    fun d g => ?_, fun d e g => ?_⟩,
    fun g => S.cap_nonneg k g, fun d g => S.cap_nonneg k g⟩
  · have h := S.Δ_nonneg k (S.stockRoot k)
      (fun g' => S.stockRoot_nonneg k g') g
    linarith
  · have h := S.Δ_nonneg k (fun _ => 0) (fun g' => le_refl 0) g
    linarith

theorem treeTupleSet_nonempty (S : SectorTech K D L G) (k : K) :
    (treeTupleSet S k).Nonempty :=
  ⟨_, treeTupleSet_zero_mem S k⟩

/-- `treeTupleSet` is convex: graph convexity mixes outputs and
`Δ_concave` makes the leaf stock recursion survive mixing. -/
theorem treeTupleSet_convex (S : SectorTech K D L G) (k : K) :
    Convex ℝ (treeTupleSet S k) := by
  intro z hz z' hz' a b ha hb hab
  rw [mem_treeTupleSet] at hz hz' ⊢
  obtain ⟨⟨hsM, hsL, hiR, hiM, hoM, hoL, hrecM, hrecL⟩,
    hcapR, hcapM⟩ := hz
  obtain ⟨⟨hsM', hsL', hiR', hiM', hoM', hoL', hrecM', hrecL'⟩,
    hcapR', hcapM'⟩ := hz'
  refine ⟨⟨fun d g => ?_, fun d e g => ?_, fun g => ?_,
    fun d g => ?_, fun d => ?_, fun d e => ?_,
    fun d g => ?_, fun d e g => ?_⟩,
    fun g => ?_, fun d g => ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hsM d g))
      (mul_nonneg hb (hsM' d g))
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add,
      Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hsL d e g))
      (mul_nonneg hb (hsL' d e g))
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add,
      Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hiR g))
      (mul_nonneg hb (hiR' g))
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add,
      Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hiM d g))
      (mul_nonneg hb (hiM' d g))
  · have hgraph := S.Φ_graph_convex k
      (x := (z.1 d, (0 : G -> ℝ), z.2.2.2.2.1 d))
      (y := (z'.1 d, (0 : G -> ℝ), z'.2.2.2.2.1 d))
      ⟨hsM d, fun g => by simp, hoM d⟩
      ⟨hsM' d, fun g => by simp, hoM' d⟩ ha hb hab
    have hout := hgraph.2.2
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_zero, add_zero] at hout
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, Pi.add_apply, Pi.smul_apply]
    exact hout
  · have hgraph := S.Φ_graph_convex k
      (x := (z.2.1 d e, (0 : G -> ℝ), z.2.2.2.2.2 d e))
      (y := (z'.2.1 d e, (0 : G -> ℝ), z'.2.2.2.2.2 d e))
      ⟨hsL d e, fun g => by simp, hoL d e⟩
      ⟨hsL' d e, fun g => by simp, hoL' d e⟩ ha hb hab
    have hout := hgraph.2.2
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_zero, add_zero] at hout
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, Pi.add_apply, Pi.smul_apply]
    exact hout
  · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (hrecM d g) ha
    have h2 := mul_le_mul_of_nonneg_left (hrecM' d g) hb
    have hΔ : a * S.Δ k (S.stockRoot k) g
        + b * S.Δ k (S.stockRoot k) g
        = S.Δ k (S.stockRoot k) g := by
      rw [← add_mul, hab, one_mul]
    linarith
  · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hconc := S.Δ_concave k (z.1 d) (z'.1 d) a b ha hb hab g
    have h1 := mul_le_mul_of_nonneg_left (hrecL d e g) ha
    have h2 := mul_le_mul_of_nonneg_left (hrecL' d e g) hb
    linarith
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add,
      Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (hcapR g) ha
    have h2 := mul_le_mul_of_nonneg_left (hcapR' g) hb
    have h3 : a * S.cap k g + b * S.cap k g = S.cap k g := by
      rw [← add_mul, hab, one_mul]
    linarith
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add,
      Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (hcapM d g) ha
    have h2 := mul_le_mul_of_nonneg_left (hcapM' d g) hb
    have h3 : a * S.cap k g + b * S.cap k g = S.cap k g := by
      rw [← add_mul, hab, one_mul]
    linarith

/-- `treeTupleSet` is closed: every factor is closed, using the
closed production graph and continuity of `Δ`. -/
theorem treeTupleSet_closed (S : SectorTech K D L G) (k : K) :
    IsClosed (treeTupleSet S k) := by
  have hc1 : ∀ d g, Continuous
      fun z : TreeTuple D L G => z.1 d g :=
    fun d g => (continuous_apply g).comp
      ((continuous_apply d).comp continuous_fst)
  have hc2 : ∀ d e g, Continuous
      fun z : TreeTuple D L G => z.2.1 d e g :=
    fun d e g => (continuous_apply g).comp
      ((continuous_apply e).comp
        ((continuous_apply d).comp
          (continuous_fst.comp continuous_snd)))
  have hc3 : ∀ g, Continuous
      fun z : TreeTuple D L G => z.2.2.1 g :=
    fun g => (continuous_apply g).comp
      (continuous_fst.comp
        (continuous_snd.comp continuous_snd))
  have hc4 : ∀ d g, Continuous
      fun z : TreeTuple D L G => z.2.2.2.1 d g :=
    fun d g => (continuous_apply g).comp
      ((continuous_apply d).comp
        (continuous_fst.comp
          (continuous_snd.comp
            (continuous_snd.comp continuous_snd))))
  unfold treeTupleSet
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_
    (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_
    (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_
    ?_))))))))
  · exact isClosed_iInter fun d => isClosed_iInter fun g =>
      isClosed_le continuous_const (hc1 d g)
  · exact isClosed_iInter fun d => isClosed_iInter fun e =>
      isClosed_iInter fun g =>
        isClosed_le continuous_const (hc2 d e g)
  · exact isClosed_iInter fun g =>
      isClosed_le continuous_const (hc3 g)
  · exact isClosed_iInter fun d => isClosed_iInter fun g =>
      isClosed_le continuous_const (hc4 d g)
  · exact isClosed_iInter fun d =>
      (S.Φ_graph_closed k).preimage
        (((continuous_apply d).comp continuous_fst).prodMk
          (continuous_const.prodMk
            ((continuous_apply d).comp
              (continuous_fst.comp
                (continuous_snd.comp
                  (continuous_snd.comp
                    (continuous_snd.comp continuous_snd)))))))
  · exact isClosed_iInter fun d => isClosed_iInter fun e =>
      (S.Φ_graph_closed k).preimage
        (((continuous_apply e).comp
            ((continuous_apply d).comp
              (continuous_fst.comp continuous_snd))).prodMk
          (continuous_const.prodMk
            ((continuous_apply e).comp
              ((continuous_apply d).comp
                (continuous_snd.comp
                  (continuous_snd.comp
                    (continuous_snd.comp
                      (continuous_snd.comp continuous_snd))))))))
  · exact isClosed_iInter fun d => isClosed_iInter fun g =>
      isClosed_le (hc1 d g) (continuous_const.add (hc3 g))
  · exact isClosed_iInter fun d => isClosed_iInter fun e =>
      isClosed_iInter fun g =>
        isClosed_le (hc2 d e g)
          (((continuous_apply g).comp
              ((S.Δ_cont k).comp
                ((continuous_apply d).comp
                  continuous_fst))).add (hc4 d g))
  · exact isClosed_iInter fun g =>
      isClosed_le (hc3 g) continuous_const
  · exact isClosed_iInter fun d => isClosed_iInter fun g =>
      isClosed_le (hc4 d g) continuous_const

/-- `treeTupleSet` is compact: closed and inside the box from
the investment cap, the output bound and the stock bounds
`stockRoot + cap` and `stockRoot + 2 * cap` from `Δ_le`. -/
theorem treeTupleSet_compact (S : SectorTech K D L G) (k : K) :
    IsCompact (treeTupleSet S k) := by
  have hbox : IsCompact
      ((Set.univ.pi fun _ : D => Set.univ.pi fun g =>
          Set.Icc 0 (S.stockRoot k g + S.cap k g)) ×ˢ
        (Set.univ.pi fun _ : D => Set.univ.pi fun _ : L =>
          Set.univ.pi fun g =>
            Set.Icc 0 (S.stockRoot k g + 2 * S.cap k g)) ×ˢ
        (Set.univ.pi fun g => Set.Icc 0 (S.cap k g)) ×ˢ
        (Set.univ.pi fun _ : D => Set.univ.pi fun g =>
          Set.Icc 0 (S.cap k g)) ×ˢ
        (Set.univ.pi fun _ : D => Set.univ.pi fun g =>
          Set.Icc 0 (S.bound k g)) ×ˢ
        (Set.univ.pi fun _ : D => Set.univ.pi fun _ : L =>
          Set.univ.pi fun g => Set.Icc 0 (S.bound k g))) :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
        isCompact_Icc).prod
      ((isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
          isCompact_univ_pi fun _ => isCompact_Icc).prod
        ((isCompact_univ_pi fun _ => isCompact_Icc).prod
          ((isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
              isCompact_Icc).prod
            ((isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
                isCompact_Icc).prod
              (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
                isCompact_univ_pi fun _ => isCompact_Icc)))))
  refine hbox.of_isClosed_subset (treeTupleSet_closed S k) ?_
  intro z hz
  rw [mem_treeTupleSet] at hz
  obtain ⟨⟨hsM, hsL, hiR, hiM, hoM, hoL, hrecM, hrecL⟩,
    hcapR, hcapM⟩ := hz
  have hstockM : ∀ d g,
      z.1 d g ≤ S.stockRoot k g + S.cap k g := by
    intro d g
    have h1 := hrecM d g
    have h2 := S.Δ_le k (S.stockRoot k)
      (fun g' => S.stockRoot_nonneg k g') g
    have h3 := hcapR g
    linarith
  refine ⟨Set.mem_univ_pi.mpr fun d => Set.mem_univ_pi.mpr
      fun g => ⟨hsM d g, hstockM d g⟩,
    Set.mem_univ_pi.mpr fun d => Set.mem_univ_pi.mpr fun e =>
      Set.mem_univ_pi.mpr fun g => ⟨hsL d e g, ?_⟩,
    Set.mem_univ_pi.mpr fun g => ⟨hiR g, hcapR g⟩,
    Set.mem_univ_pi.mpr fun d => Set.mem_univ_pi.mpr
      fun g => ⟨hiM d g, hcapM d g⟩,
    Set.mem_univ_pi.mpr fun d => Set.mem_univ_pi.mpr fun g =>
      ⟨S.Φ_nonneg k _ _ _ (hoM d) g, S.Φ_bound k _ _ _ (hoM d) g⟩,
    Set.mem_univ_pi.mpr fun d => Set.mem_univ_pi.mpr fun e =>
      Set.mem_univ_pi.mpr fun g =>
        ⟨S.Φ_nonneg k _ _ _ (hoL d e) g,
          S.Φ_bound k _ _ _ (hoL d e) g⟩⟩
  have h1 := hrecL d e g
  have h2 := S.Δ_le k (z.1 d) (fun g' => hsM d g') g
  have h3 := hstockM d g
  have h4 := hcapM d g
  linarith

theorem sectorProfit_continuous (pRoot : G -> ℝ)
    (pMid : D -> G -> ℝ) (pLeaf : D -> L -> G -> ℝ) :
    Continuous (sectorProfit pRoot pMid pLeaf) := by
  have hcR : ∀ g, Continuous
      fun z : TreeTuple D L G => z.2.2.1 g :=
    fun g => (continuous_apply g).comp
      (continuous_fst.comp
        (continuous_snd.comp continuous_snd))
  have hcM : ∀ d g, Continuous
      fun z : TreeTuple D L G => z.2.2.2.1 d g :=
    fun d g => (continuous_apply g).comp
      ((continuous_apply d).comp
        (continuous_fst.comp
          (continuous_snd.comp
            (continuous_snd.comp continuous_snd))))
  have hcOM : ∀ d g, Continuous
      fun z : TreeTuple D L G => z.2.2.2.2.1 d g :=
    fun d g => (continuous_apply g).comp
      ((continuous_apply d).comp
        (continuous_fst.comp
          (continuous_snd.comp
            (continuous_snd.comp
              (continuous_snd.comp continuous_snd)))))
  have hcOL : ∀ d e g, Continuous
      fun z : TreeTuple D L G => z.2.2.2.2.2 d e g :=
    fun d e g => (continuous_apply g).comp
      ((continuous_apply e).comp
        ((continuous_apply d).comp
          (continuous_snd.comp
            (continuous_snd.comp
              (continuous_snd.comp
                (continuous_snd.comp continuous_snd))))))
  unfold sectorProfit
  refine Continuous.sub (Continuous.sub (Continuous.add ?_ ?_) ?_) ?_
  · exact continuous_finsetSum _ fun d _ =>
      continuous_finsetSum _ fun g _ =>
        continuous_const.mul (hcOM d g)
  · exact continuous_finsetSum _ fun d _ =>
      continuous_finsetSum _ fun e _ =>
        continuous_finsetSum _ fun g _ =>
          continuous_const.mul (hcOL d e g)
  · exact continuous_finsetSum _ fun g _ =>
      continuous_const.mul (hcR g)
  · exact continuous_finsetSum _ fun d _ =>
      continuous_finsetSum _ fun g _ =>
        continuous_const.mul (hcM d g)

/-- **Sector best response at supplied node state prices.**
PROVED as stated, PARTIAL as sector choice: a capped feasible
tuple maximises `sectorProfit`, profit is nonnegative, and
investment equals the `reqRoot` and `reqMid` minima for the
chosen stocks. Prices are supplied; there is no household
equilibrium and no alpha trade here. Investment is
stock-building only, output is `Φ k stock 0`, bound and cap are
primitives, and no monotonicity of `Φ` in stock is assumed.
Output buyer NOWHERE, investment supplier NOWHERE, slack,
initial and terminal stock value and profit receiver NOWHERE. -/
theorem sector_best_response (S : SectorTech K D L G) (k : K)
    (pRoot : G -> ℝ) (pMid : D -> G -> ℝ)
    (pLeaf : D -> L -> G -> ℝ)
    (hpRoot : ∀ g, 0 < pRoot g) (hpMid : ∀ d g, 0 < pMid d g)
    (_hpLeaf : ∀ d e g, 0 ≤ pLeaf d e g) :
    ∃ z : TreeTuple D L G, z ∈ treeTupleSet S k ∧
      (∀ z' : TreeTuple D L G, z' ∈ treeTupleSet S k ->
        sectorProfit pRoot pMid pLeaf z'
          ≤ sectorProfit pRoot pMid pLeaf z) ∧
      0 ≤ sectorProfit pRoot pMid pLeaf z ∧
      (∀ g, z.2.2.1 g
        = reqRoot S.Δ (fun _ => S.stockRoot k) (fun _ => z.1) k g) ∧
      (∀ d g, z.2.2.2.1 d g
        = reqMid S.Δ (fun _ => z.1) (fun _ => z.2.1) k d g) := by
  obtain ⟨z, hz, hmax⟩ :=
    (treeTupleSet_compact S k).exists_isMaxOn
      (treeTupleSet_nonempty S k)
      (sectorProfit_continuous pRoot pMid pLeaf).continuousOn
  rw [mem_treeTupleSet] at hz
  obtain ⟨⟨hsM, hsL, hiR, hiM, hoM, hoL, hrecM, hrecL⟩,
    hcapR, hcapM⟩ := hz
  have hz_mem : z ∈ treeTupleSet S k := by
    rw [mem_treeTupleSet]
    exact ⟨⟨hsM, hsL, hiR, hiM, hoM, hoL, hrecM, hrecL⟩,
      hcapR, hcapM⟩
  have hreqR_le : ∀ g,
      reqRoot S.Δ (fun _ => S.stockRoot k) (fun _ => z.1) k g
        ≤ z.2.2.1 g :=
    fun g => reqRoot_le_of_feasible S.Δ
      (fun _ => S.stockRoot k) (fun _ => z.1) k g (hiR g)
      (fun d => hrecM d g)
  have hreqM_le : ∀ d g,
      reqMid S.Δ (fun _ => z.1) (fun _ => z.2.1) k d g
        ≤ z.2.2.2.1 d g :=
    fun d g => reqMid_le_of_feasible S.Δ
      (fun _ => z.1) (fun _ => z.2.1) k d g (hiM d g)
      (fun e => hrecL d e g)
  have hcomp_mem : (z.1, z.2.1,
      (fun g => reqRoot S.Δ (fun _ => S.stockRoot k)
        (fun _ => z.1) k g),
      (fun d g => reqMid S.Δ (fun _ => z.1) (fun _ => z.2.1)
        k d g),
      z.2.2.2.2.1, z.2.2.2.2.2) ∈ treeTupleSet S k := by
    rw [mem_treeTupleSet]
    refine ⟨⟨hsM, hsL,
      fun g => reqRoot_nonneg S.Δ (fun _ => S.stockRoot k)
        (fun _ => z.1) k g,
      fun d g => reqMid_nonneg S.Δ (fun _ => z.1)
        (fun _ => z.2.1) k d g,
      hoM, hoL,
      fun d g => stockMid_le_reqRoot S.Δ
        (fun _ => S.stockRoot k) (fun _ => z.1) k d g,
      fun d e g => stockLeaf_le_reqMid S.Δ
        (fun _ => z.1) (fun _ => z.2.1) k d e g⟩,
      fun g => le_trans (hreqR_le g) (hcapR g),
      fun d g => le_trans (hreqM_le d g) (hcapM d g)⟩
  have hsumR : (∑ g, pRoot g
        * reqRoot S.Δ (fun _ => S.stockRoot k) (fun _ => z.1)
            k g)
      = (∑ g, pRoot g * z.2.2.1 g)
        - ∑ g, pRoot g * (z.2.2.1 g
            - reqRoot S.Δ (fun _ => S.stockRoot k)
                (fun _ => z.1) k g) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun g _ => by ring
  have hsumM : (∑ d, ∑ g, pMid d g
        * reqMid S.Δ (fun _ => z.1) (fun _ => z.2.1) k d g)
      = (∑ d, ∑ g, pMid d g * z.2.2.2.1 d g)
        - ∑ d, ∑ g, pMid d g * (z.2.2.2.1 d g
            - reqMid S.Δ (fun _ => z.1) (fun _ => z.2.1)
                k d g) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun g _ => by ring
  have hprofit_comp : sectorProfit pRoot pMid pLeaf
        (z.1, z.2.1,
          (fun g => reqRoot S.Δ (fun _ => S.stockRoot k)
            (fun _ => z.1) k g),
          (fun d g => reqMid S.Δ (fun _ => z.1)
            (fun _ => z.2.1) k d g),
          z.2.2.2.2.1, z.2.2.2.2.2)
      = sectorProfit pRoot pMid pLeaf z
        + (∑ g, pRoot g * (z.2.2.1 g
            - reqRoot S.Δ (fun _ => S.stockRoot k)
                (fun _ => z.1) k g))
        + (∑ d, ∑ g, pMid d g * (z.2.2.2.1 d g
            - reqMid S.Δ (fun _ => z.1) (fun _ => z.2.1)
                k d g)) := by
    unfold sectorProfit
    rw [hsumR, hsumM]
    ring
  have hnonnegR : 0 ≤ ∑ g, pRoot g * (z.2.2.1 g
      - reqRoot S.Δ (fun _ => S.stockRoot k) (fun _ => z.1)
          k g) :=
    Finset.sum_nonneg fun g _ =>
      mul_nonneg (hpRoot g).le (sub_nonneg.mpr (hreqR_le g))
  have hnonnegM : 0 ≤ ∑ d, ∑ g, pMid d g * (z.2.2.2.1 d g
      - reqMid S.Δ (fun _ => z.1) (fun _ => z.2.1) k d g) :=
    Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun g _ =>
      mul_nonneg (hpMid d g).le (sub_nonneg.mpr (hreqM_le d g))
  have hle_comp : sectorProfit pRoot pMid pLeaf
        (z.1, z.2.1,
          (fun g => reqRoot S.Δ (fun _ => S.stockRoot k)
            (fun _ => z.1) k g),
          (fun d g => reqMid S.Δ (fun _ => z.1)
            (fun _ => z.2.1) k d g),
          z.2.2.2.2.1, z.2.2.2.2.2)
      ≤ sectorProfit pRoot pMid pLeaf z := hmax hcomp_mem
  rw [hprofit_comp] at hle_comp
  have hsumR_zero : (∑ g, pRoot g * (z.2.2.1 g
      - reqRoot S.Δ (fun _ => S.stockRoot k) (fun _ => z.1)
          k g)) = 0 := by linarith
  have hsumM_zero : (∑ d, ∑ g, pMid d g * (z.2.2.2.1 d g
      - reqMid S.Δ (fun _ => z.1) (fun _ => z.2.1) k d g))
      = 0 := by linarith
  have htermR : ∀ g, pRoot g * (z.2.2.1 g
      - reqRoot S.Δ (fun _ => S.stockRoot k) (fun _ => z.1)
          k g) = 0 :=
    fun g => (Finset.sum_eq_zero_iff_of_nonneg
      (fun g _ => mul_nonneg (hpRoot g).le
        (sub_nonneg.mpr (hreqR_le g)))).mp hsumR_zero g
      (Finset.mem_univ g)
  have htermM : ∀ d g, pMid d g * (z.2.2.2.1 d g
      - reqMid S.Δ (fun _ => z.1) (fun _ => z.2.1) k d g)
      = 0 := by
    intro d g
    have hinner : (∑ g, pMid d g * (z.2.2.2.1 d g
        - reqMid S.Δ (fun _ => z.1) (fun _ => z.2.1) k d g))
        = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun d _ => Finset.sum_nonneg fun g _ =>
          mul_nonneg (hpMid d g).le
            (sub_nonneg.mpr (hreqM_le d g)))).mp hsumM_zero d
        (Finset.mem_univ d)
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun g _ => mul_nonneg (hpMid d g).le
        (sub_nonneg.mpr (hreqM_le d g)))).mp hinner g
      (Finset.mem_univ g)
  have hprofit_nonneg : 0 ≤ sectorProfit pRoot pMid pLeaf z := by
    have hzero_le : sectorProfit pRoot pMid pLeaf
          ((fun _ _ => 0), (fun _ _ _ => 0), (fun _ => 0),
            (fun _ _ => 0), (fun _ _ => 0), (fun _ _ _ => 0))
        ≤ sectorProfit pRoot pMid pLeaf z :=
      hmax (treeTupleSet_zero_mem S k)
    have hzero_profit : sectorProfit pRoot pMid pLeaf
        ((fun _ _ => 0), (fun _ _ _ => 0), (fun _ => 0),
          (fun _ _ => 0), (fun _ _ => 0), (fun _ _ _ => 0))
        = 0 := by
      simp [sectorProfit]
    rw [hzero_profit] at hzero_le
    exact hzero_le
  refine ⟨z, hz_mem, fun z' hz' => hmax hz', hprofit_nonneg,
    fun g => ?_, fun d g => ?_⟩
  · have h := htermR g
    rcases mul_eq_zero.mp h with hp | hdiff
    · exact absurd hp (hpRoot g).ne'
    · linarith [sub_eq_zero.mp hdiff]
  · have h := htermM d g
    rcases mul_eq_zero.mp h with hp | hdiff
    · exact absurd hp (hpMid d g).ne'
    · linarith [sub_eq_zero.mp hdiff]

/-- Sector witness technology: one sector, shocks `Bool` at both
levels, one good, depreciation halving stock, unit root stock,
output nonnegative, at most stock and at most `10`, cap `1`. -/
def sectorWitnessTech : SectorTech Unit Bool Bool Unit where
  Δ := fun _ s g => s g / 2
  Δ_cont := by
    intro k
    continuity
  Δ_mono := by
    intro k s s' h g
    have h1 := h g
    show s g / 2 ≤ s' g / 2
    linarith
  Δ_nonneg := by
    intro k s hs g
    have h1 := hs g
    show 0 ≤ s g / 2
    linarith
  Δ_le := by
    intro k s hs g
    have h1 := hs g
    show s g / 2 ≤ s g
    linarith
  Δ_concave := by
    intro k s s' a b _ha _hb _hab g
    show a * (s g / 2) + b * (s' g / 2)
      ≤ (a • s + b • s') g / 2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    apply le_of_eq
    ring
  stockRoot := fun _ _ => 1
  stockRoot_nonneg := fun _ _ => zero_le_one
  Φ := fun _ s _inv => {out | ∀ g, 0 ≤ out g ∧ out g ≤ s g ∧
    out g ≤ 10}
  Φ_nonneg := by
    intro k s inv out hout g
    have h : ∀ g, 0 ≤ out g ∧ out g ≤ s g ∧ out g ≤ 10 := hout
    exact (h g).1
  Φ_zero := by
    intro k s hs g
    refine ⟨by simp, by simpa using hs g, by simp⟩
  Φ_zero_stock := by
    intro k inv out hout g
    have h : 0 ≤ out g ∧ out g ≤ (0 : Unit -> ℝ) g ∧
        out g ≤ 10 := hout g
    simp only [Pi.zero_apply] at h
    linarith [h.1, h.2.1]
  Φ_graph_convex := by
    intro k w hw w' hw' a b ha hb hab
    obtain ⟨hw1, hw2, hw3⟩ := hw
    obtain ⟨hw1', hw2', hw3'⟩ := hw'
    refine ⟨fun g => ?_, fun g => ?_, ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hw1 g))
        (mul_nonneg hb (hw1' g))
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add,
        Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hw2 g))
        (mul_nonneg hb (hw2' g))
    · intro g
      refine ⟨?_, ?_, ?_⟩ <;>
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst,
          Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]
      · exact add_nonneg (mul_nonneg ha (hw3 g).1)
          (mul_nonneg hb (hw3' g).1)
      · have h1 := mul_le_mul_of_nonneg_left (hw3 g).2.1 ha
        have h2 := mul_le_mul_of_nonneg_left (hw3' g).2.1 hb
        linarith
      · have h1 := mul_le_mul_of_nonneg_left (hw3 g).2.2 ha
        have h2 := mul_le_mul_of_nonneg_left (hw3' g).2.2 hb
        have h3 : a * (10 : ℝ) + b * 10 = 10 := by
          rw [← add_mul, hab, one_mul]
        linarith
  Φ_graph_closed := by
    intro k
    have hcFst : ∀ g, Continuous
        fun w : (Unit -> ℝ) × (Unit -> ℝ) × (Unit -> ℝ) =>
          w.1 g :=
      fun g => (continuous_apply g).comp continuous_fst
    have hcMid : ∀ g, Continuous
        fun w : (Unit -> ℝ) × (Unit -> ℝ) × (Unit -> ℝ) =>
          w.2.1 g :=
      fun g => (continuous_apply g).comp
        (continuous_fst.comp continuous_snd)
    have hcOut : ∀ g, Continuous
        fun w : (Unit -> ℝ) × (Unit -> ℝ) × (Unit -> ℝ) =>
          w.2.2 g :=
      fun g => (continuous_apply g).comp
        (continuous_snd.comp continuous_snd)
    show IsClosed (GeneralOwnership.productionGraph
      (fun s _inv => {out : Unit -> ℝ | ∀ g, 0 ≤ out g ∧
        out g ≤ s g ∧ out g ≤ 10}))
    have hset : GeneralOwnership.productionGraph
          (fun s _inv => {out : Unit -> ℝ | ∀ g, 0 ≤ out g ∧
            out g ≤ s g ∧ out g ≤ 10})
        = (⋂ g, {w : (Unit -> ℝ) × (Unit -> ℝ) × (Unit -> ℝ) |
              0 ≤ w.1 g}) ∩
          ((⋂ g, {w : (Unit -> ℝ) × (Unit -> ℝ) × (Unit -> ℝ) |
              0 ≤ w.2.1 g}) ∩
          (⋂ g, {w : (Unit -> ℝ) × (Unit -> ℝ) × (Unit -> ℝ) |
              0 ≤ w.2.2 g} ∩
            ({w : (Unit -> ℝ) × (Unit -> ℝ) × (Unit -> ℝ) |
                w.2.2 g ≤ w.1 g} ∩
              {w : (Unit -> ℝ) × (Unit -> ℝ) × (Unit -> ℝ) |
                w.2.2 g ≤ 10}))) := by
      ext w
      simp only [GeneralOwnership.productionGraph,
        Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [hset]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
    · exact isClosed_iInter fun g =>
        isClosed_le continuous_const (hcFst g)
    · exact isClosed_iInter fun g =>
        isClosed_le continuous_const (hcMid g)
    · exact isClosed_iInter fun g =>
        IsClosed.inter
          (isClosed_le continuous_const (hcOut g))
          (IsClosed.inter
            (isClosed_le (hcOut g) (hcFst g))
            (isClosed_le (hcOut g) continuous_const))
  bound := fun _ _ => 10
  Φ_bound := by
    intro k s inv out hout g
    have h : ∀ g, 0 ≤ out g ∧ out g ≤ s g ∧ out g ≤ 10 := hout
    exact (h g).2.2
  cap := fun _ _ => 1
  cap_nonneg := fun _ _ => zero_le_one

/-- Profit upper bound in the sector witness at unit prices,
keeping the investment terms so equality forces full
investment. -/
theorem sectorWitness_profit_le {z : TreeTuple Bool Bool Unit}
    (hz : z ∈ treeTupleSet sectorWitnessTech ()) :
    sectorProfit (fun _ => 1) (fun _ _ => 1) (fun _ _ _ => 1) z
      ≤ 2 + 3 * z.2.2.1 ()
        + (z.2.2.2.1 false () + z.2.2.2.1 true ()) ∧
    sectorProfit (fun _ => 1) (fun _ _ => 1) (fun _ _ _ => 1) z
      ≤ 7 := by
  rw [mem_treeTupleSet] at hz
  obtain ⟨⟨_hsM, _hsL, _hiR, _hiM, hoM, hoL, hrecM, hrecL⟩,
    hcapR, hcapM⟩ := hz
  have houtM : ∀ d, z.2.2.2.2.1 d () ≤ z.1 d () := by
    intro d
    have h : ∀ g, 0 ≤ z.2.2.2.2.1 d g ∧
        z.2.2.2.2.1 d g ≤ z.1 d g ∧ z.2.2.2.2.1 d g ≤ 10 :=
      hoM d
    exact (h ()).2.1
  have houtL : ∀ d e, z.2.2.2.2.2 d e () ≤ z.2.1 d e () := by
    intro d e
    have h : ∀ g, 0 ≤ z.2.2.2.2.2 d e g ∧
        z.2.2.2.2.2 d e g ≤ z.2.1 d e g ∧
        z.2.2.2.2.2 d e g ≤ 10 := hoL d e
    exact (h ()).2.1
  have hrecM' : ∀ d, z.1 d () ≤ 1 / 2 + z.2.2.1 () :=
    fun d => hrecM d ()
  have hrecL' : ∀ d e,
      z.2.1 d e () ≤ z.1 d () / 2 + z.2.2.2.1 d () :=
    fun d e => hrecL d e ()
  have hcapR' : z.2.2.1 () ≤ 1 := hcapR ()
  have hcapM' : ∀ d, z.2.2.2.1 d () ≤ 1 := fun d => hcapM d ()
  have hprofit : sectorProfit (fun _ => 1) (fun _ _ => 1)
        (fun _ _ _ => 1) z
      = (z.2.2.2.2.1 false () + z.2.2.2.2.1 true ())
        + (z.2.2.2.2.2 false false ()
          + z.2.2.2.2.2 false true ()
          + z.2.2.2.2.2 true false ()
          + z.2.2.2.2.2 true true ())
        - z.2.2.1 ()
        - (z.2.2.2.1 false () + z.2.2.2.1 true ()) := by
    simp [sectorProfit]
    ring
  rw [hprofit]
  constructor <;>
    linarith [houtM false, houtM true,
      houtL false false, houtL false true,
      houtL true false, houtL true true,
      hrecM' false, hrecM' true,
      hrecL' false false, hrecL' false true,
      hrecL' true false, hrecL' true true,
      hcapR', hcapM' false, hcapM' true]

/-- Sector witness: applying `sector_best_response` by name at
unit prices, the comparator tuple with stocks `3 / 2` and
`7 / 4`, full investment and output equal to stock has profit
`7`, the upper bound forces profit `7` and full investment at
both legs, and required investment is `1`, hence nonzero, at
both legs. Zero stock allows only zero output. -/
theorem sectorWitness_best_response :
    ∃ z : TreeTuple Bool Bool Unit,
      z ∈ treeTupleSet sectorWitnessTech () ∧
      sectorProfit (fun _ => 1) (fun _ _ => 1) (fun _ _ _ => 1) z
        = 7 ∧
      z.2.2.1 () = 1 ∧ (∀ d, z.2.2.2.1 d () = 1) ∧
      reqRoot sectorWitnessTech.Δ
          (fun _ => sectorWitnessTech.stockRoot ()) (fun _ => z.1)
          () () = 1 ∧
      (∀ d, reqMid sectorWitnessTech.Δ (fun _ => z.1)
          (fun _ => z.2.1) () d () = 1) ∧
      (∀ (inv out : Unit -> ℝ),
        out ∈ sectorWitnessTech.Φ () 0 inv -> ∀ g, out g = 0) := by
  obtain ⟨z, hz, hmax, _hprofit_nonneg, hreqR, hreqM⟩ :=
    sector_best_response sectorWitnessTech ()
      (fun _ => 1) (fun _ _ => 1) (fun _ _ _ => 1)
      (fun _ => one_pos) (fun _ _ => one_pos)
      (fun _ _ _ => zero_le_one)
  have hcomp_mem : ((fun _ _ => 3 / 2), (fun _ _ _ => 7 / 4),
      (fun _ => 1), (fun _ _ => 1), (fun _ _ => 3 / 2),
      (fun _ _ _ => 7 / 4)) ∈
      treeTupleSet sectorWitnessTech () := by
    rw [mem_treeTupleSet]
    refine ⟨⟨fun d g => by norm_num, fun d e g => by norm_num,
      fun g => zero_le_one, fun d g => zero_le_one,
      fun d => by
        intro g
        exact ⟨by norm_num, le_refl _, by norm_num⟩,
      fun d e => by
        intro g
        exact ⟨by norm_num, le_refl _, by norm_num⟩,
      fun d g => ?_, fun d e g => ?_⟩,
      fun g => le_refl 1, fun d g => le_refl 1⟩
    · show (3 / 2 : ℝ) ≤ 1 / 2 + 1
      norm_num
    · show (7 / 4 : ℝ) ≤ (3 / 2) / 2 + 1
      norm_num
  have hcomp_profit : sectorProfit (fun _ : Unit => (1 : ℝ))
        (fun _ : Bool => fun _ : Unit => (1 : ℝ))
        (fun _ : Bool => fun _ : Bool => fun _ : Unit => (1 : ℝ))
        (((fun _ _ => 3 / 2), (fun _ _ _ => 7 / 4),
          (fun _ => 1), (fun _ _ => 1), (fun _ _ => 3 / 2),
          (fun _ _ _ => 7 / 4)) : TreeTuple Bool Bool Unit)
        = 7 := by
    simp [sectorProfit]
    norm_num
  have hge : (7 : ℝ) ≤ sectorProfit (fun _ => 1) (fun _ _ => 1)
      (fun _ _ _ => 1) z := by
    have h : sectorProfit (fun _ : Unit => (1 : ℝ))
          (fun _ : Bool => fun _ : Unit => (1 : ℝ))
          (fun _ : Bool => fun _ : Bool => fun _ : Unit => (1 : ℝ))
          (((fun _ _ => 3 / 2), (fun _ _ _ => 7 / 4),
            (fun _ => 1), (fun _ _ => 1), (fun _ _ => 3 / 2),
            (fun _ _ _ => 7 / 4)) : TreeTuple Bool Bool Unit)
        ≤ sectorProfit (fun _ => 1) (fun _ _ => 1)
          (fun _ _ _ => 1) z := hmax _ hcomp_mem
    rw [hcomp_profit] at h
    exact h
  obtain ⟨hupper, hle7⟩ := sectorWitness_profit_le hz
  have hprofit_eq : sectorProfit (fun _ => 1) (fun _ _ => 1)
      (fun _ _ _ => 1) z = 7 := le_antisymm hle7 hge
  rw [mem_treeTupleSet] at hz
  obtain ⟨_hfeas, hcapR, hcapM⟩ := hz
  have hcapR' : z.2.2.1 () ≤ 1 := hcapR ()
  have hcapMF : z.2.2.2.1 false () ≤ 1 := hcapM false ()
  have hcapMT : z.2.2.2.1 true () ≤ 1 := hcapM true ()
  have hinvR : z.2.2.1 () = 1 := by
    rw [hprofit_eq] at hupper
    linarith
  have hinvM : ∀ d, z.2.2.2.1 d () = 1 := by
    intro d
    rw [hprofit_eq] at hupper
    cases d <;> linarith
  have hz_mem : z ∈ treeTupleSet sectorWitnessTech () := by
    rw [mem_treeTupleSet]
    exact ⟨_hfeas, hcapR, hcapM⟩
  refine ⟨z, hz_mem, hprofit_eq, hinvR, hinvM, ?_, ?_,
    fun inv out hout g =>
      sectorWitnessTech.Φ_zero_stock () inv out hout g⟩
  · have h := hreqR ()
    rw [hinvR] at h
    exact h.symm
  · intro d
    have h := hreqM d ()
    rw [hinvM d] at h
    exact h.symm

/-- NEGATIVE, cap dropped: in the witness technology the
uncapped feasible set is not compact, since root investment is
unbounded above. Scope: this is about compactness and the
maximisation route only; it does not show that a profit
maximiser fails to exist without the cap. -/
theorem sector_cap_NEGATIVE :
    ¬ IsCompact {z : TreeTuple Bool Bool Unit |
      treeFeasible sectorWitnessTech () z} := by
  intro hcomp
  have hzero_feas : treeFeasible sectorWitnessTech ()
      ((fun _ _ => 0), (fun _ _ _ => 0), (fun _ => 0),
        (fun _ _ => 0), (fun _ _ => 0), (fun _ _ _ => 0)) :=
    ((mem_treeTupleSet.mp
      (treeTupleSet_zero_mem sectorWitnessTech ())).1)
  obtain ⟨z0, hz0, hmax⟩ := hcomp.exists_isMaxOn
    ⟨_, hzero_feas⟩
    (((continuous_apply ()).comp
      (continuous_fst.comp
        (continuous_snd.comp continuous_snd)) :
      Continuous fun z : TreeTuple Bool Bool Unit =>
        z.2.2.1 ()).continuousOn)
  have hiR0 : 0 ≤ z0.2.2.1 () := hz0.2.2.1 ()
  have ht_feas : treeFeasible sectorWitnessTech ()
      ((fun _ _ => 0), (fun _ _ _ => 0),
        (fun _ => z0.2.2.1 () + 1), (fun _ _ => 0),
        (fun _ _ => 0), (fun _ _ _ => 0)) := by
    refine ⟨fun d g => le_refl 0, fun d e g => le_refl 0,
      fun g => by linarith, fun d g => le_refl 0,
      fun d => sectorWitnessTech.Φ_zero () 0 (fun g => by simp),
      fun d e =>
        sectorWitnessTech.Φ_zero () 0 (fun g => by simp),
      fun d g => ?_, fun d e g => ?_⟩
    · show (0 : ℝ) ≤ 1 / 2 + (z0.2.2.1 () + 1)
      linarith
    · show (0 : ℝ) ≤ (0 : ℝ) / 2 + 0
      norm_num
  have hle : z0.2.2.1 () + 1 ≤ z0.2.2.1 () := hmax ht_feas
  linarith


/-- R3 accounting identity, pure algebra. Sector profit at node
prices splits into the dividend value less the household-paid
required investment value, counted once, plus four gap terms:
output less dividend at intermediate and leaf nodes, and sector
investment less household-paid required investment at root and
intermediate nodes. The identity itself pays nobody: output
buyer, investment supplier and profit receiver remain NOWHERE
until the gap terms are zero and the dividend and investment
legs are the household legs. -/
theorem sectorProfit_eq_dividend_value_add_gaps
    (E : TreeEconomy I K D L G) (k : K)
    (pRoot : G -> ℝ) (pMid : D -> G -> ℝ)
    (pLeaf : D -> L -> G -> ℝ) (z : TreeTuple D L G) :
    sectorProfit pRoot pMid pLeaf z
      = ((∑ d, ∑ g, pMid d g * E.divMid k d g)
          + (∑ d, ∑ e, ∑ g, pLeaf d e g * E.divLeaf k d e g)
          - (∑ g, pRoot g
              * reqRoot E.Δ E.stockRoot E.stockMid k g)
          - (∑ d, ∑ g, pMid d g
              * reqMid E.Δ E.stockMid E.stockLeaf k d g))
        + ((∑ d, ∑ g, pMid d g
              * (z.2.2.2.2.1 d g - E.divMid k d g))
          + (∑ d, ∑ e, ∑ g, pLeaf d e g
              * (z.2.2.2.2.2 d e g - E.divLeaf k d e g))
          - (∑ g, pRoot g * (z.2.2.1 g
              - reqRoot E.Δ E.stockRoot E.stockMid k g))
          - (∑ d, ∑ g, pMid d g * (z.2.2.2.1 d g
              - reqMid E.Δ E.stockMid E.stockLeaf k d g))) := by
  unfold sectorProfit
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

/-- R3 joint same-price round. PROVED as stated, PARTIAL as a
joint alpha and sector equilibrium. Composing
`TreeEconomy.tree_trade_equilibrium_exists` and
`sector_best_response` by name: households jointly choose
consumption and both alpha strips optimally and clear root
goods, intermediate goods and both strips at positive Arrow
prices, and at the same endogenous root and intermediate
prices every sector tuple is capped feasible, maximises
`sectorProfit`, has nonnegative profit and invests exactly the
required minima for its chosen stocks. Compatibility of the
depreciation operator and root stock between the household
economy and the sector technology is a named hypothesis and is
used to state sector investment with the household operator.
Leaf prices are supplied nonnegative, not derived, because
leaf goods are unpriced in the household headline. Sector
choice does not feed back into dividends, stocks or clearing:
the chosen stocks and outputs need not equal the primitive
stock path and definitional dividends, and the profit identity
names the resulting output and investment gaps exactly. The
final conditional conjunct is the consistency payoff only: if
chosen stocks and outputs do match the primitive path and
dividends, then sector investment equals the household-paid
required investment and profit equals dividend value less
paid investment value, counted once. That match is assumed in
the conditional, not derived. A fixed point in which sector
output is the dividend bundle multiplying alpha holdings, a
bilinear term, remains OPEN. -/
theorem joint_household_sector_same_prices
    (E : TreeEconomy I K D L G) (S : SectorTech K D L G)
    (pLeaf : D -> L -> G -> ℝ)
    (hpLeaf : ∀ d e g, 0 ≤ pLeaf d e g)
    (hΔ : S.Δ = E.Δ) (hstock : S.stockRoot = E.stockRoot) :
    ∃ (pRoot : G -> ℝ) (pMid : D -> G -> ℝ)
      (q0 : K -> ℝ) (q1 : D -> K -> ℝ)
      (xRoot : I -> G -> ℝ) (xMid : I -> D -> G -> ℝ)
      (alpha0 : I -> K -> ℝ) (alpha1 : I -> D -> K -> ℝ)
      (z : K -> TreeTuple D L G),
      (∀ g, 0 < pRoot g) ∧ (∀ d g, 0 < pMid d g) ∧
      (∀ k, 0 < q0 k) ∧ (∀ d k, 0 < q1 d k) ∧
      (∀ i, valueOf pRoot pMid q0 q1 (xRoot i) (xMid i)
          (alpha0 i) (alpha1 i)
        = wealthOf E pRoot pMid q0 q1 i) ∧
      (∀ i (xRoot' : G -> ℝ) (xMid' : D -> G -> ℝ)
          (alpha0' : K -> ℝ) (alpha1' : D -> K -> ℝ),
        (∀ g, 0 ≤ xRoot' g) -> (∀ d g, 0 ≤ xMid' d g) ->
        (∀ k, 0 ≤ alpha0' k) -> (∀ d k, 0 ≤ alpha1' d k) ->
        valueOf pRoot pMid q0 q1 xRoot' xMid' alpha0' alpha1'
          ≤ wealthOf E pRoot pMid q0 q1 i ->
        E.U i (E.plan i xRoot' xMid' alpha0' alpha1')
          ≤ E.U i (E.plan i (xRoot i) (xMid i)
              (alpha0 i) (alpha1 i))) ∧
      (∀ g, ∑ i, xRoot i g
        = (∑ i, E.omegaRoot i g)
          - ∑ k, reqRoot E.Δ E.stockRoot E.stockMid k g) ∧
      (∀ d g, ∑ i, xMid i d g
        = (∑ i, E.omegaMid i d g)
          - ∑ k, reqMid E.Δ E.stockMid E.stockLeaf k d g) ∧
      (∀ k, ∑ i, alpha0 i k = 1) ∧
      (∀ d k, ∑ i, alpha1 i d k = 1) ∧
      (∀ d g, ∑ i, E.plan i (xRoot i) (xMid i) (alpha0 i)
            (alpha1 i) (Sum.inr (Sum.inl d)) g
        = ((∑ i, E.omegaMid i d g)
            - ∑ k, reqMid E.Δ E.stockMid E.stockLeaf k d g)
          + ∑ k, E.divMid k d g) ∧
      (∀ d e g, ∑ i, E.plan i (xRoot i) (xMid i) (alpha0 i)
            (alpha1 i) (Sum.inr (Sum.inr (d, e))) g
        = (∑ i, E.endowLeaf i d e g)
          + ∑ k, E.divLeaf k d e g) ∧
      (∀ k, z k ∈ treeTupleSet S k) ∧
      (∀ k (z' : TreeTuple D L G), z' ∈ treeTupleSet S k ->
        sectorProfit pRoot pMid pLeaf z'
          ≤ sectorProfit pRoot pMid pLeaf (z k)) ∧
      (∀ k, 0 ≤ sectorProfit pRoot pMid pLeaf (z k)) ∧
      (∀ k g, (z k).2.2.1 g
        = reqRoot E.Δ (fun _ => E.stockRoot k)
            (fun _ => (z k).1) k g) ∧
      (∀ k d g, (z k).2.2.2.1 d g
        = reqMid E.Δ (fun _ => (z k).1)
            (fun _ => (z k).2.1) k d g) ∧
      (∀ k, sectorProfit pRoot pMid pLeaf (z k)
        = ((∑ d, ∑ g, pMid d g * E.divMid k d g)
            + (∑ d, ∑ e, ∑ g, pLeaf d e g * E.divLeaf k d e g)
            - (∑ g, pRoot g
                * reqRoot E.Δ E.stockRoot E.stockMid k g)
            - (∑ d, ∑ g, pMid d g
                * reqMid E.Δ E.stockMid E.stockLeaf k d g))
          + ((∑ d, ∑ g, pMid d g
                * ((z k).2.2.2.2.1 d g - E.divMid k d g))
            + (∑ d, ∑ e, ∑ g, pLeaf d e g
                * ((z k).2.2.2.2.2 d e g - E.divLeaf k d e g))
            - (∑ g, pRoot g * ((z k).2.2.1 g
                - reqRoot E.Δ E.stockRoot E.stockMid k g))
            - (∑ d, ∑ g, pMid d g * ((z k).2.2.2.1 d g
                - reqMid E.Δ E.stockMid E.stockLeaf k d g)))) ∧
      (∀ k, (∀ d g, (z k).1 d g = E.stockMid k d g) ->
        (∀ d e g, (z k).2.1 d e g = E.stockLeaf k d e g) ->
        (∀ d g, (z k).2.2.2.2.1 d g = E.divMid k d g) ->
        (∀ d e g, (z k).2.2.2.2.2 d e g = E.divLeaf k d e g) ->
        (∀ g, (z k).2.2.1 g
          = reqRoot E.Δ E.stockRoot E.stockMid k g) ∧
        (∀ d g, (z k).2.2.2.1 d g
          = reqMid E.Δ E.stockMid E.stockLeaf k d g) ∧
        sectorProfit pRoot pMid pLeaf (z k)
          = (∑ d, ∑ g, pMid d g * E.divMid k d g)
            + (∑ d, ∑ e, ∑ g, pLeaf d e g * E.divLeaf k d e g)
            - (∑ g, pRoot g
                * reqRoot E.Δ E.stockRoot E.stockMid k g)
            - (∑ d, ∑ g, pMid d g
                * reqMid E.Δ E.stockMid E.stockLeaf k d g)) := by
  obtain ⟨pRoot, pMid, q0, q1, xRoot, xMid, alpha0, alpha1,
    hpRoot, hpMid, hq0, hq1, _hsum, _hxRoot, _hxMid, _ha0, _ha1,
    hbudget, hopt, hclearRoot, hclearMid, hclearA0, hclearA1,
    haggMid, haggLeaf, _hdivMid, _hdivLeaf, _hstockMidLe,
    _hstockLeafLe, _hreqRootMin, _hreqMidMin, _hclaimNet⟩ :=
    E.tree_trade_equilibrium_exists
  have hsector : ∀ k, ∃ z : TreeTuple D L G,
      z ∈ treeTupleSet S k ∧
      (∀ z' : TreeTuple D L G, z' ∈ treeTupleSet S k ->
        sectorProfit pRoot pMid pLeaf z'
          ≤ sectorProfit pRoot pMid pLeaf z) ∧
      0 ≤ sectorProfit pRoot pMid pLeaf z ∧
      (∀ g, z.2.2.1 g
        = reqRoot S.Δ (fun _ => S.stockRoot k)
            (fun _ => z.1) k g) ∧
      (∀ d g, z.2.2.2.1 d g
        = reqMid S.Δ (fun _ => z.1) (fun _ => z.2.1) k d g) :=
    fun k => sector_best_response S k pRoot pMid pLeaf
      hpRoot hpMid hpLeaf
  choose z hzmem hzmax hzprofit hzreqR hzreqM using hsector
  have hzreqR' : ∀ k g, (z k).2.2.1 g
      = reqRoot E.Δ (fun _ => E.stockRoot k)
          (fun _ => (z k).1) k g := by
    intro k g
    have h := hzreqR k g
    rwa [hΔ, hstock] at h
  have hzreqM' : ∀ k d g, (z k).2.2.2.1 d g
      = reqMid E.Δ (fun _ => (z k).1)
          (fun _ => (z k).2.1) k d g := by
    intro k d g
    have h := hzreqM k d g
    rwa [hΔ] at h
  refine ⟨pRoot, pMid, q0, q1, xRoot, xMid, alpha0, alpha1, z,
    hpRoot, hpMid, hq0, hq1, hbudget, hopt, hclearRoot,
    hclearMid, hclearA0, hclearA1, haggMid, haggLeaf, hzmem,
    hzmax, hzprofit, hzreqR', hzreqM',
    fun k => sectorProfit_eq_dividend_value_add_gaps E k
      pRoot pMid pLeaf (z k), ?_⟩
  intro k hmatchMid hmatchLeaf houtMid houtLeaf
  have hinvR : ∀ g, (z k).2.2.1 g
      = reqRoot E.Δ E.stockRoot E.stockMid k g := by
    intro g
    rw [hzreqR' k g]
    apply le_antisymm
    · refine reqRoot_le_of_feasible E.Δ (fun _ => E.stockRoot k)
        (fun _ => (z k).1) k g
        (reqRoot_nonneg E.Δ E.stockRoot E.stockMid k g) ?_
      intro d
      show (z k).1 d g
        ≤ E.Δ k (E.stockRoot k) g
          + reqRoot E.Δ E.stockRoot E.stockMid k g
      rw [hmatchMid d g]
      exact stockMid_le_reqRoot E.Δ E.stockRoot E.stockMid k d g
    · refine reqRoot_le_of_feasible E.Δ E.stockRoot E.stockMid
        k g
        (reqRoot_nonneg E.Δ (fun _ => E.stockRoot k)
          (fun _ => (z k).1) k g) ?_
      intro d
      show E.stockMid k d g
        ≤ E.Δ k (E.stockRoot k) g
          + reqRoot E.Δ (fun _ => E.stockRoot k)
              (fun _ => (z k).1) k g
      rw [← hmatchMid d g]
      exact stockMid_le_reqRoot E.Δ (fun _ => E.stockRoot k)
        (fun _ => (z k).1) k d g
  have hinvM : ∀ d g, (z k).2.2.2.1 d g
      = reqMid E.Δ E.stockMid E.stockLeaf k d g := by
    intro d g
    rw [hzreqM' k d g]
    have hstockMidEq : (z k).1 d = E.stockMid k d :=
      funext fun g' => hmatchMid d g'
    apply le_antisymm
    · refine reqMid_le_of_feasible E.Δ (fun _ => (z k).1)
        (fun _ => (z k).2.1) k d g
        (reqMid_nonneg E.Δ E.stockMid E.stockLeaf k d g) ?_
      intro e
      show (z k).2.1 d e g
        ≤ E.Δ k ((z k).1 d) g
          + reqMid E.Δ E.stockMid E.stockLeaf k d g
      rw [hmatchLeaf d e g, hstockMidEq]
      exact stockLeaf_le_reqMid E.Δ E.stockMid E.stockLeaf
        k d e g
    · refine reqMid_le_of_feasible E.Δ E.stockMid E.stockLeaf
        k d g
        (reqMid_nonneg E.Δ (fun _ => (z k).1)
          (fun _ => (z k).2.1) k d g) ?_
      intro e
      show E.stockLeaf k d e g
        ≤ E.Δ k (E.stockMid k d) g
          + reqMid E.Δ (fun _ => (z k).1)
              (fun _ => (z k).2.1) k d g
      rw [← hmatchLeaf d e g, ← hstockMidEq]
      exact stockLeaf_le_reqMid E.Δ (fun _ => (z k).1)
        (fun _ => (z k).2.1) k d e g
  refine ⟨hinvR, hinvM, ?_⟩
  rw [sectorProfit_eq_dividend_value_add_gaps E k pRoot pMid
    pLeaf (z k)]
  simp only [houtMid, houtLeaf, hinvR, hinvM, sub_self, mul_zero,
    Finset.sum_const_zero, add_zero]

/-- Sector technology compatible with `witnessEconomy`: identity
depreciation and unit root stock, with the output set, bound
and cap of `sectorWitnessTech`. -/
def jointWitnessTech : SectorTech Unit Bool Bool Unit :=
  { sectorWitnessTech with
    Δ := fun _ s => s
    Δ_cont := fun _ => continuous_id
    Δ_mono := fun _ _s _s' h g => h g
    Δ_nonneg := fun _ _s hs g => hs g
    Δ_le := fun _ _s _hs _g => le_refl _
    Δ_concave := by
      intro _k s s' a b _ha _hb _hab g
      show a * s g + b * s' g ≤ (a • s + b • s') g
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact le_refl _ }

/-- R3 witness: applying `joint_household_sector_same_prices`
by name to `witnessEconomy` and `jointWitnessTech`, whose
depreciation and root stock match the witness economy by
definition, at supplied unit leaf prices. Households clear
both alpha strips at positive prices and the sector tuple is
capped feasible and profit maximising at the same endogenous
root and intermediate prices, with investment equal to the
required minimum for its chosen stocks. Dividends are one by
definition and household-paid required investment is zero in
the witness economy, so the consistency match is not asserted
here. -/
theorem joint_witness :
    ∃ (pRoot : Unit -> ℝ) (pMid : Bool -> Unit -> ℝ)
      (q0 : Unit -> ℝ) (q1 : Bool -> Unit -> ℝ)
      (alpha0 : Fin 2 -> Unit -> ℝ)
      (alpha1 : Fin 2 -> Bool -> Unit -> ℝ)
      (z : TreeTuple Bool Bool Unit),
      (∀ g, 0 < pRoot g) ∧ (∀ d g, 0 < pMid d g) ∧
      (∀ k, 0 < q0 k) ∧ (∀ d k, 0 < q1 d k) ∧
      (∀ k, ∑ i, alpha0 i k = 1) ∧
      (∀ d k, ∑ i, alpha1 i d k = 1) ∧
      z ∈ treeTupleSet jointWitnessTech () ∧
      (∀ z' : TreeTuple Bool Bool Unit,
        z' ∈ treeTupleSet jointWitnessTech () ->
        sectorProfit pRoot pMid (fun _ _ _ => 1) z'
          ≤ sectorProfit pRoot pMid (fun _ _ _ => 1) z) ∧
      0 ≤ sectorProfit pRoot pMid (fun _ _ _ => 1) z ∧
      (∀ g, z.2.2.1 g
        = reqRoot witnessEconomy.Δ
            (fun _ => witnessEconomy.stockRoot ())
            (fun _ => z.1) () g) ∧
      (∀ d, witnessEconomy.divMid () d () = 1) := by
  obtain ⟨pRoot, pMid, q0, q1, _xRoot, _xMid, alpha0, alpha1, z,
    hpRoot, hpMid, hq0, hq1, _hbudget, _hopt, _hclearRoot,
    _hclearMid, hclearA0, hclearA1, _haggMid, _haggLeaf, hzmem,
    hzmax, hzprofit, hzreqR, _hzreqM, _hidentity, _hcond⟩ :=
    joint_household_sector_same_prices witnessEconomy
      jointWitnessTech (fun _ _ _ => 1)
      (fun _ _ _ => zero_le_one) rfl rfl
  exact ⟨pRoot, pMid, q0, q1, alpha0, alpha1, z (), hpRoot,
    hpMid, hq0, hq1, hclearA0, hclearA1, hzmem (), hzmax (),
    hzprofit (), hzreqR (), fun d => witness_divMid () d ()⟩

/-- NEGATIVE, compatibility and stock-output match dropped.
In the same witness types, the sector best response of
`sectorWitnessTech` at unit prices invests `1` at the root
and earns profit `7`, while the household economy
`witnessEconomy` pays required root investment `0` and its
dividend value less paid investment value at unit prices is
`6`. Separate household and sector optima therefore do not
derive the consistency match: sector investment need not
equal household-paid investment and sector profit need not
equal dividend value less paid investment. Counting both
without the match would double count. -/
theorem joint_consistency_NEGATIVE :
    ∃ z : TreeTuple Bool Bool Unit,
      z ∈ treeTupleSet sectorWitnessTech () ∧
      sectorProfit (fun _ => 1) (fun _ _ => 1)
          (fun _ _ _ => 1) z = 7 ∧
      z.2.2.1 () = 1 ∧
      reqRoot witnessEconomy.Δ witnessEconomy.stockRoot
          witnessEconomy.stockMid () () = 0 ∧
      z.2.2.1 ()
        ≠ reqRoot witnessEconomy.Δ witnessEconomy.stockRoot
            witnessEconomy.stockMid () () ∧
      sectorProfit (fun _ => 1) (fun _ _ => 1)
          (fun _ _ _ => 1) z
        ≠ ((∑ d, ∑ g, (1 : ℝ) * witnessEconomy.divMid () d g)
          + (∑ d, ∑ e, ∑ g,
              (1 : ℝ) * witnessEconomy.divLeaf () d e g)
          - (∑ g, (1 : ℝ)
              * reqRoot witnessEconomy.Δ
                  witnessEconomy.stockRoot
                  witnessEconomy.stockMid () g)
          - (∑ d, ∑ g, (1 : ℝ)
              * reqMid witnessEconomy.Δ
                  witnessEconomy.stockMid
                  witnessEconomy.stockLeaf () d g)) := by
  obtain ⟨z, hz, hprofit, hinvR, _hinvM, _hreqR, _hreqM,
    _hzero⟩ := sectorWitness_best_response
  have hvalue : ((∑ d, ∑ g, (1 : ℝ)
        * witnessEconomy.divMid () d g)
      + (∑ d, ∑ e, ∑ g,
          (1 : ℝ) * witnessEconomy.divLeaf () d e g)
      - (∑ g, (1 : ℝ)
          * reqRoot witnessEconomy.Δ witnessEconomy.stockRoot
              witnessEconomy.stockMid () g)
      - (∑ d, ∑ g, (1 : ℝ)
          * reqMid witnessEconomy.Δ witnessEconomy.stockMid
              witnessEconomy.stockLeaf () d g)) = 6 := by
    simp only [witness_divMid, witness_divLeaf, witness_reqRoot,
      witness_reqMid, mul_one, mul_zero, Finset.sum_const_zero,
      sub_zero]
    norm_num [Finset.sum_const, Finset.card_univ]
  refine ⟨z, hz, hprofit, hinvR, witness_reqRoot () (), ?_, ?_⟩
  · rw [hinvR, witness_reqRoot]
    norm_num
  · rw [hprofit, hvalue]
    norm_num


/-! ### R4: strong witness, match NEGATIVE, Kakutani ingredients

Status: PARTIAL. This round strengthens the R3 witness so that
budget exhaustion, joint household optimality, goods clearing,
strip clearing, aggregate consumption, sector feasibility,
sector maximality, the profit identity and the conditional
match payoff are all retained together with concrete witness
numbers. It then gives a NEGATIVE in which exactly one named
item is dropped, the stock and output match, while
compatibility, supplied leaf price nonnegativity, sector
maximality, price normalisation, chosen bundle nonnegativity,
budget exhaustion, joint optimality and every clearing
equation are retained at endogenous normalised household
prices. The consistency equalities fail there, so the match
is load bearing and is not derived from separate household
and sector optima at the same prices. The match is the
antecedent of the conditional conjunct of
`joint_household_sector_same_prices`, not a hypothesis of
that theorem; the NEGATIVE is labelled accordingly.

For the full joint fixed point this round proves Kakutani
ingredients only: the sector best response correspondence in
root and intermediate prices at supplied leaf prices, with
nonempty convex compact values and closed graph jointly in
prices and tuples; household demand parametric in the
dividend bundles, prices and wealth, with nonempty convex
compact values and closed graph jointly in all parameters
and the chosen bundle; and a joint price and sector tuple
domain that is compact, convex and nonempty. No excess
demand correspondence is assembled, no Walras identity for
the joint economy is proved, no fixed point is claimed, and
sector output does not yet feed back into household
dividends in any existence theorem. OPEN: assembling excess
demand from these correspondences with wealth charged once
to initial owners for sector investment, output paid in
kind once through alpha holdings multiplying sector output,
a box bound that does not bind at the fixed point, exact
clearing from free disposal, strip prices positive or the
corresponding output zero, endogenous leaf prices, resale
and rebalancing, and receivers for sector profit, sector
output buyers and investment suppliers.

Leak table, R4. The strong witness and the NEGATIVE inherit
the R3 leak table unchanged: alpha purchases and household
paid required investment are PAID through the household
budget with receiver as an agent NOWHERE, dividends are
PAID in kind by definition, and sector output value,
investment cost and profit in `sectorProfit` have output
buyer, investment supplier and profit receiver NOWHERE. In
the NEGATIVE the gap between sector profit and dividend
value less paid investment is an unpaid difference with no
payer and no receiver, not a payment. The correspondence
ingredients move no quantity and pay nobody: they are
regularity statements about argmax sets, and every receiver
named OPEN above remains NOWHERE in this round. -/

/-- R4 strong witness. Applying
`joint_household_sector_same_prices` by name to
`witnessEconomy` and `jointWitnessTech` at supplied unit
leaf prices, retaining the full conclusion together: positive
prices, budget exhaustion for every household, joint
optimality over root goods, intermediate goods and both
alpha strips, exact root and intermediate goods clearing,
exact clearing of both strips, aggregate intermediate and
leaf consumption naming the dividend bundles, sector
feasibility, sector profit maximality at the same endogenous
root and intermediate prices, nonnegative sector profit,
sector investment equal to the required minima for the
chosen stocks, the profit identity with gap terms, and the
conditional match payoff. Concrete witness numbers are
retained beside them: dividends are `1`, household paid
required investment is `0`, aggregate root and intermediate
goods consumption are `2`, aggregate intermediate plan
consumption is `3`, aggregate leaf plan consumption is `1`,
and each household budget expands with unit endowments and
initial holdings one half. Price normalisation and chosen
bundle nonnegativity are not conclusions of the R3 theorem
and are not claimed here; they are retained in
`joint_match_NEGATIVE`, which composes the household
headline directly. The consistency match is not asserted. -/
theorem joint_witness_strong :
    ∃ (pRoot : Unit -> ℝ) (pMid : Bool -> Unit -> ℝ)
      (q0 : Unit -> ℝ) (q1 : Bool -> Unit -> ℝ)
      (xRoot : Fin 2 -> Unit -> ℝ)
      (xMid : Fin 2 -> Bool -> Unit -> ℝ)
      (alpha0 : Fin 2 -> Unit -> ℝ)
      (alpha1 : Fin 2 -> Bool -> Unit -> ℝ)
      (z : Unit -> TreeTuple Bool Bool Unit),
      (∀ g, 0 < pRoot g) ∧ (∀ d g, 0 < pMid d g) ∧
      (∀ k, 0 < q0 k) ∧ (∀ d k, 0 < q1 d k) ∧
      (∀ i, valueOf pRoot pMid q0 q1 (xRoot i) (xMid i)
          (alpha0 i) (alpha1 i)
        = wealthOf witnessEconomy pRoot pMid q0 q1 i) ∧
      (∀ i (xRoot' : Unit -> ℝ) (xMid' : Bool -> Unit -> ℝ)
          (alpha0' : Unit -> ℝ) (alpha1' : Bool -> Unit -> ℝ),
        (∀ g, 0 ≤ xRoot' g) -> (∀ d g, 0 ≤ xMid' d g) ->
        (∀ k, 0 ≤ alpha0' k) -> (∀ d k, 0 ≤ alpha1' d k) ->
        valueOf pRoot pMid q0 q1 xRoot' xMid' alpha0' alpha1'
          ≤ wealthOf witnessEconomy pRoot pMid q0 q1 i ->
        witnessEconomy.U i
            (witnessEconomy.plan i xRoot' xMid' alpha0' alpha1')
          ≤ witnessEconomy.U i
            (witnessEconomy.plan i (xRoot i) (xMid i)
              (alpha0 i) (alpha1 i))) ∧
      (∀ g, ∑ i, xRoot i g
        = (∑ i, witnessEconomy.omegaRoot i g)
          - ∑ k, reqRoot witnessEconomy.Δ
              witnessEconomy.stockRoot witnessEconomy.stockMid
              k g) ∧
      (∀ d g, ∑ i, xMid i d g
        = (∑ i, witnessEconomy.omegaMid i d g)
          - ∑ k, reqMid witnessEconomy.Δ
              witnessEconomy.stockMid witnessEconomy.stockLeaf
              k d g) ∧
      (∀ k, ∑ i, alpha0 i k = 1) ∧
      (∀ d k, ∑ i, alpha1 i d k = 1) ∧
      (∀ d g, ∑ i, witnessEconomy.plan i (xRoot i) (xMid i)
            (alpha0 i) (alpha1 i) (Sum.inr (Sum.inl d)) g
        = ((∑ i, witnessEconomy.omegaMid i d g)
            - ∑ k, reqMid witnessEconomy.Δ
                witnessEconomy.stockMid
                witnessEconomy.stockLeaf k d g)
          + ∑ k, witnessEconomy.divMid k d g) ∧
      (∀ d e g, ∑ i, witnessEconomy.plan i (xRoot i) (xMid i)
            (alpha0 i) (alpha1 i) (Sum.inr (Sum.inr (d, e))) g
        = (∑ i, witnessEconomy.endowLeaf i d e g)
          + ∑ k, witnessEconomy.divLeaf k d e g) ∧
      (∀ k, z k ∈ treeTupleSet jointWitnessTech k) ∧
      (∀ k (z' : TreeTuple Bool Bool Unit),
        z' ∈ treeTupleSet jointWitnessTech k ->
        sectorProfit pRoot pMid (fun _ _ _ => 1) z'
          ≤ sectorProfit pRoot pMid (fun _ _ _ => 1) (z k)) ∧
      (∀ k, 0 ≤ sectorProfit pRoot pMid (fun _ _ _ => 1)
        (z k)) ∧
      (∀ k g, (z k).2.2.1 g
        = reqRoot witnessEconomy.Δ
            (fun _ => witnessEconomy.stockRoot k)
            (fun _ => (z k).1) k g) ∧
      (∀ k d g, (z k).2.2.2.1 d g
        = reqMid witnessEconomy.Δ (fun _ => (z k).1)
            (fun _ => (z k).2.1) k d g) ∧
      (∀ k, sectorProfit pRoot pMid (fun _ _ _ => 1) (z k)
        = ((∑ d, ∑ g, pMid d g * witnessEconomy.divMid k d g)
            + (∑ d, ∑ e, ∑ g,
                (1 : ℝ) * witnessEconomy.divLeaf k d e g)
            - (∑ g, pRoot g
                * reqRoot witnessEconomy.Δ
                    witnessEconomy.stockRoot
                    witnessEconomy.stockMid k g)
            - (∑ d, ∑ g, pMid d g
                * reqMid witnessEconomy.Δ
                    witnessEconomy.stockMid
                    witnessEconomy.stockLeaf k d g))
          + ((∑ d, ∑ g, pMid d g
                * ((z k).2.2.2.2.1 d g
                  - witnessEconomy.divMid k d g))
            + (∑ d, ∑ e, ∑ g, (1 : ℝ)
                * ((z k).2.2.2.2.2 d e g
                  - witnessEconomy.divLeaf k d e g))
            - (∑ g, pRoot g * ((z k).2.2.1 g
                - reqRoot witnessEconomy.Δ
                    witnessEconomy.stockRoot
                    witnessEconomy.stockMid k g))
            - (∑ d, ∑ g, pMid d g * ((z k).2.2.2.1 d g
                - reqMid witnessEconomy.Δ
                    witnessEconomy.stockMid
                    witnessEconomy.stockLeaf k d g)))) ∧
      (∀ k, (∀ d g, (z k).1 d g
            = witnessEconomy.stockMid k d g) ->
        (∀ d e g, (z k).2.1 d e g
            = witnessEconomy.stockLeaf k d e g) ->
        (∀ d g, (z k).2.2.2.2.1 d g
            = witnessEconomy.divMid k d g) ->
        (∀ d e g, (z k).2.2.2.2.2 d e g
            = witnessEconomy.divLeaf k d e g) ->
        (∀ g, (z k).2.2.1 g
          = reqRoot witnessEconomy.Δ witnessEconomy.stockRoot
              witnessEconomy.stockMid k g) ∧
        (∀ d g, (z k).2.2.2.1 d g
          = reqMid witnessEconomy.Δ witnessEconomy.stockMid
              witnessEconomy.stockLeaf k d g) ∧
        sectorProfit pRoot pMid (fun _ _ _ => 1) (z k)
          = (∑ d, ∑ g, pMid d g * witnessEconomy.divMid k d g)
            + (∑ d, ∑ e, ∑ g,
                (1 : ℝ) * witnessEconomy.divLeaf k d e g)
            - (∑ g, pRoot g
                * reqRoot witnessEconomy.Δ
                    witnessEconomy.stockRoot
                    witnessEconomy.stockMid k g)
            - (∑ d, ∑ g, pMid d g
                * reqMid witnessEconomy.Δ
                    witnessEconomy.stockMid
                    witnessEconomy.stockLeaf k d g)) ∧
      (∀ d g, witnessEconomy.divMid () d g = 1) ∧
      (∀ d e g, witnessEconomy.divLeaf () d e g = 1) ∧
      (∀ g, reqRoot witnessEconomy.Δ witnessEconomy.stockRoot
          witnessEconomy.stockMid () g = 0) ∧
      (∀ d g, reqMid witnessEconomy.Δ witnessEconomy.stockMid
          witnessEconomy.stockLeaf () d g = 0) ∧
      (∀ g, ∑ i, xRoot i g = 2) ∧
      (∀ d g, ∑ i, xMid i d g = 2) ∧
      (∀ d g, ∑ i, witnessEconomy.plan i (xRoot i) (xMid i)
          (alpha0 i) (alpha1 i) (Sum.inr (Sum.inl d)) g = 3) ∧
      (∀ d e g, ∑ i, witnessEconomy.plan i (xRoot i) (xMid i)
          (alpha0 i) (alpha1 i) (Sum.inr (Sum.inr (d, e))) g
        = 1) ∧
      (∀ i, pRoot () * xRoot i ()
          + pMid false () * xMid i false ()
          + pMid true () * xMid i true ()
          + q0 () * alpha0 i ()
          + q1 false () * alpha1 i false ()
          + q1 true () * alpha1 i true ()
        = pRoot () + pMid false () + pMid true ()
          + (q0 () + q1 false () + q1 true ()) / 2) := by
  obtain ⟨pRoot, pMid, q0, q1, xRoot, xMid, alpha0, alpha1, z,
    hpRoot, hpMid, hq0, hq1, hbudget, hopt, hclearRoot,
    hclearMid, hclearA0, hclearA1, haggMid, haggLeaf, hzmem,
    hzmax, hzprofit, hzreqR, hzreqM, hidentity, hcond⟩ :=
    joint_household_sector_same_prices witnessEconomy
      jointWitnessTech (fun _ _ _ => 1)
      (fun _ _ _ => zero_le_one) rfl rfl
  refine ⟨pRoot, pMid, q0, q1, xRoot, xMid, alpha0, alpha1, z,
    hpRoot, hpMid, hq0, hq1, hbudget, hopt, hclearRoot,
    hclearMid, hclearA0, hclearA1, haggMid, haggLeaf, hzmem,
    hzmax, hzprofit, hzreqR, hzreqM, hidentity, hcond,
    fun d g => witness_divMid () d g,
    fun d e g => witness_divLeaf () d e g,
    fun g => witness_reqRoot () g,
    fun d g => witness_reqMid () d g, ?_, ?_, ?_, ?_, ?_⟩
  · intro g
    have h := hclearRoot g
    have homega : (∑ i, witnessEconomy.omegaRoot i g) = 2 := by
      simp [witnessEconomy]
    rw [homega] at h
    simp only [Finset.univ_unique, Finset.sum_singleton,
      witness_reqRoot, sub_zero] at h
    exact h
  · intro d g
    have h := hclearMid d g
    have homega : (∑ i, witnessEconomy.omegaMid i d g) = 2 := by
      simp [witnessEconomy]
    rw [homega] at h
    simp only [Finset.univ_unique, Finset.sum_singleton,
      witness_reqMid, sub_zero] at h
    exact h
  · intro d g
    have h := haggMid d g
    have homega : (∑ i, witnessEconomy.omegaMid i d g) = 2 := by
      simp [witnessEconomy]
    rw [homega] at h
    simp only [Finset.univ_unique, Finset.sum_singleton,
      witness_reqMid, witness_divMid, sub_zero] at h
    linarith
  · intro d e g
    have h := haggLeaf d e g
    have hendow : (∑ i, witnessEconomy.endowLeaf i d e g)
        = 0 := by
      simp [witnessEconomy]
    rw [hendow] at h
    simp only [Finset.univ_unique, Finset.sum_singleton,
      witness_divLeaf, zero_add] at h
    exact h
  · intro i
    have h := hbudget i
    simp only [valueOf, wealthOf, rootValue, midValue,
      claimPortfolioValue, Finset.univ_unique, Finset.sum_singleton,
      Fintype.sum_bool, witness_reqRoot, witness_reqMid] at h
    simp only [witnessEconomy] at h
    linarith only [h]

/-- NEGATIVE, exactly one named item dropped: the stock and
output match. Everything else is retained in the same
witness types. Compatibility holds by definition
(`jointWitnessTech.Δ = witnessEconomy.Δ` and equal root
stocks), supplied leaf prices are unit and nonnegative,
household prices are endogenous and jointly normalised with
chosen bundles nonnegative, budgets bind, joint optimality
holds, root goods, intermediate goods and both strips clear
exactly, aggregate consumption names the dividend bundles,
and the sector tuple is capped feasible and profit
maximising at the same endogenous root and intermediate
prices with nonnegative profit and investment equal to the
required minima for its chosen stocks. Composing
`TreeEconomy.tree_trade_equilibrium_exists` and
`sector_best_response` by name. The comparator tuple with
intermediate stock and output `2`, leaf stock and output
`3` and full investment `1` at both legs earns profit
`pMid false () + pMid true () + 12 - pRoot ()`, while
dividend value less household paid investment value is
`pMid false () + pMid true () + 4`, since dividends are `1`
and household paid required investment is `0`. Normalisation
bounds `pRoot ()` by `1`, so the maximiser earns strictly
more than dividend value less paid investment, its root
investment is strictly positive and therefore differs from
household paid required root investment `0`, and the stock
and output match fails. Separate optima at the same
endogenous prices do not derive consistency: counting sector
profit and dividend value less paid investment as the same
quantity without the match would double count, and the gap
has no payer and no receiver. -/
theorem joint_match_NEGATIVE :
    ∃ (pRoot : Unit -> ℝ) (pMid : Bool -> Unit -> ℝ)
      (q0 : Unit -> ℝ) (q1 : Bool -> Unit -> ℝ)
      (xRoot : Fin 2 -> Unit -> ℝ)
      (xMid : Fin 2 -> Bool -> Unit -> ℝ)
      (alpha0 : Fin 2 -> Unit -> ℝ)
      (alpha1 : Fin 2 -> Bool -> Unit -> ℝ)
      (z : TreeTuple Bool Bool Unit),
      jointWitnessTech.Δ = witnessEconomy.Δ ∧
      jointWitnessTech.stockRoot = witnessEconomy.stockRoot ∧
      (∀ (_ : Bool) (_ : Bool) (_ : Unit), 0 ≤ (1 : ℝ)) ∧
      (∀ g, 0 < pRoot g) ∧ (∀ d g, 0 < pMid d g) ∧
      (∀ k, 0 < q0 k) ∧ (∀ d k, 0 < q1 d k) ∧
      (∑ g, pRoot g) + (∑ d, ∑ g, pMid d g)
        + (∑ k, q0 k) + (∑ d, ∑ k, q1 d k) = 1 ∧
      (∀ i g, 0 ≤ xRoot i g) ∧ (∀ i d g, 0 ≤ xMid i d g) ∧
      (∀ i k, 0 ≤ alpha0 i k) ∧
      (∀ i d k, 0 ≤ alpha1 i d k) ∧
      (∀ i, valueOf pRoot pMid q0 q1 (xRoot i) (xMid i)
          (alpha0 i) (alpha1 i)
        = wealthOf witnessEconomy pRoot pMid q0 q1 i) ∧
      (∀ i (xRoot' : Unit -> ℝ) (xMid' : Bool -> Unit -> ℝ)
          (alpha0' : Unit -> ℝ) (alpha1' : Bool -> Unit -> ℝ),
        (∀ g, 0 ≤ xRoot' g) -> (∀ d g, 0 ≤ xMid' d g) ->
        (∀ k, 0 ≤ alpha0' k) -> (∀ d k, 0 ≤ alpha1' d k) ->
        valueOf pRoot pMid q0 q1 xRoot' xMid' alpha0' alpha1'
          ≤ wealthOf witnessEconomy pRoot pMid q0 q1 i ->
        witnessEconomy.U i
            (witnessEconomy.plan i xRoot' xMid' alpha0' alpha1')
          ≤ witnessEconomy.U i
            (witnessEconomy.plan i (xRoot i) (xMid i)
              (alpha0 i) (alpha1 i))) ∧
      (∀ g, ∑ i, xRoot i g
        = (∑ i, witnessEconomy.omegaRoot i g)
          - ∑ k, reqRoot witnessEconomy.Δ
              witnessEconomy.stockRoot witnessEconomy.stockMid
              k g) ∧
      (∀ d g, ∑ i, xMid i d g
        = (∑ i, witnessEconomy.omegaMid i d g)
          - ∑ k, reqMid witnessEconomy.Δ
              witnessEconomy.stockMid witnessEconomy.stockLeaf
              k d g) ∧
      (∀ k, ∑ i, alpha0 i k = 1) ∧
      (∀ d k, ∑ i, alpha1 i d k = 1) ∧
      (∀ d g, ∑ i, witnessEconomy.plan i (xRoot i) (xMid i)
            (alpha0 i) (alpha1 i) (Sum.inr (Sum.inl d)) g
        = ((∑ i, witnessEconomy.omegaMid i d g)
            - ∑ k, reqMid witnessEconomy.Δ
                witnessEconomy.stockMid
                witnessEconomy.stockLeaf k d g)
          + ∑ k, witnessEconomy.divMid k d g) ∧
      (∀ d e g, ∑ i, witnessEconomy.plan i (xRoot i) (xMid i)
            (alpha0 i) (alpha1 i) (Sum.inr (Sum.inr (d, e))) g
        = (∑ i, witnessEconomy.endowLeaf i d e g)
          + ∑ k, witnessEconomy.divLeaf k d e g) ∧
      z ∈ treeTupleSet jointWitnessTech () ∧
      (∀ z' : TreeTuple Bool Bool Unit,
        z' ∈ treeTupleSet jointWitnessTech () ->
        sectorProfit pRoot pMid (fun _ _ _ => 1) z'
          ≤ sectorProfit pRoot pMid (fun _ _ _ => 1) z) ∧
      0 ≤ sectorProfit pRoot pMid (fun _ _ _ => 1) z ∧
      (∀ g, z.2.2.1 g
        = reqRoot witnessEconomy.Δ
            (fun _ => witnessEconomy.stockRoot ())
            (fun _ => z.1) () g) ∧
      (∀ d g, z.2.2.2.1 d g
        = reqMid witnessEconomy.Δ (fun _ => z.1)
            (fun _ => z.2.1) () d g) ∧
      ¬ ((∀ d g, z.1 d g = witnessEconomy.stockMid () d g) ∧
        (∀ d e g, z.2.1 d e g
          = witnessEconomy.stockLeaf () d e g) ∧
        (∀ d g, z.2.2.2.2.1 d g
          = witnessEconomy.divMid () d g) ∧
        (∀ d e g, z.2.2.2.2.2 d e g
          = witnessEconomy.divLeaf () d e g)) ∧
      0 < z.2.2.1 () ∧
      z.2.2.1 ()
        ≠ reqRoot witnessEconomy.Δ witnessEconomy.stockRoot
            witnessEconomy.stockMid () () ∧
      ((∑ d, ∑ g, pMid d g * witnessEconomy.divMid () d g)
          + (∑ d, ∑ e, ∑ g,
              (1 : ℝ) * witnessEconomy.divLeaf () d e g)
          - (∑ g, pRoot g
              * reqRoot witnessEconomy.Δ
                  witnessEconomy.stockRoot
                  witnessEconomy.stockMid () g)
          - (∑ d, ∑ g, pMid d g
              * reqMid witnessEconomy.Δ
                  witnessEconomy.stockMid
                  witnessEconomy.stockLeaf () d g))
        < sectorProfit pRoot pMid (fun _ _ _ => 1) z ∧
      sectorProfit pRoot pMid (fun _ _ _ => 1) z
        ≠ ((∑ d, ∑ g, pMid d g * witnessEconomy.divMid () d g)
          + (∑ d, ∑ e, ∑ g,
              (1 : ℝ) * witnessEconomy.divLeaf () d e g)
          - (∑ g, pRoot g
              * reqRoot witnessEconomy.Δ
                  witnessEconomy.stockRoot
                  witnessEconomy.stockMid () g)
          - (∑ d, ∑ g, pMid d g
              * reqMid witnessEconomy.Δ
                  witnessEconomy.stockMid
                  witnessEconomy.stockLeaf () d g)) := by
  obtain ⟨pRoot, pMid, q0, q1, xRoot, xMid, alpha0, alpha1,
    hpRoot, hpMid, hq0, hq1, hnorm, hxRoot, hxMid, ha0, ha1,
    hbudget, hopt, hclearRoot, hclearMid, hclearA0, hclearA1,
    haggMid, haggLeaf, _hdivMid, _hdivLeaf, _hstockMidLe,
    _hstockLeafLe, _hreqRootMin, _hreqMidMin, _hclaimNet⟩ :=
    witnessEconomy.tree_trade_equilibrium_exists
  obtain ⟨z, hzmem, hzmax, hzprofit, hzreqR, hzreqM⟩ :=
    sector_best_response jointWitnessTech () pRoot pMid
      (fun _ _ _ => 1) hpRoot hpMid (fun _ _ _ => zero_le_one)
  have hnorm' : pRoot () + (pMid false () + pMid true ())
      + q0 () + (q1 false () + q1 true ()) = 1 := by
    have h := hnorm
    simp only [Finset.univ_unique, Finset.sum_singleton,
      Fintype.sum_bool] at h
    linarith only [h]
  have hpRoot_le : pRoot () ≤ 1 := by
    linarith [hnorm', hpMid false (), hpMid true (), hq0 (),
      hq1 false (), hq1 true ()]
  have hcomp_mem : ((fun _ _ => 2), (fun _ _ _ => 3),
      (fun _ => 1), (fun _ _ => 1), (fun _ _ => 2),
      (fun _ _ _ => 3)) ∈ treeTupleSet jointWitnessTech () := by
    rw [mem_treeTupleSet]
    refine ⟨⟨fun d g => by norm_num, fun d e g => by norm_num,
      fun g => zero_le_one, fun d g => zero_le_one,
      fun d g => ⟨by norm_num, le_refl _, by norm_num⟩,
      fun d e g => ⟨by norm_num, le_refl _, by norm_num⟩,
      fun d g => by
        show (2 : ℝ) ≤ 1 + 1
        norm_num,
      fun d e g => by
        show (3 : ℝ) ≤ 2 + 1
        norm_num⟩,
      fun g => le_refl 1, fun d g => le_refl 1⟩
  have hcomp_profit : sectorProfit pRoot pMid (fun _ _ _ => 1)
        (((fun _ _ => 2), (fun _ _ _ => 3), (fun _ => 1),
          (fun _ _ => 1), (fun _ _ => 2),
          (fun _ _ _ => 3)) : TreeTuple Bool Bool Unit)
      = pMid false () + pMid true () + 12 - pRoot () := by
    simp only [sectorProfit, Finset.univ_unique,
      Finset.sum_singleton, Fintype.sum_bool]
    ring
  have hprofit_ge : pMid false () + pMid true () + 12 - pRoot ()
      ≤ sectorProfit pRoot pMid (fun _ _ _ => 1) z := by
    have h := hzmax _ hcomp_mem
    rwa [hcomp_profit] at h
  have hdiv_value : ((∑ d, ∑ g, pMid d g
        * witnessEconomy.divMid () d g)
      + (∑ d, ∑ e, ∑ g,
          (1 : ℝ) * witnessEconomy.divLeaf () d e g)
      - (∑ g, pRoot g
          * reqRoot witnessEconomy.Δ witnessEconomy.stockRoot
              witnessEconomy.stockMid () g)
      - (∑ d, ∑ g, pMid d g
          * reqMid witnessEconomy.Δ witnessEconomy.stockMid
              witnessEconomy.stockLeaf () d g))
      = pMid false () + pMid true () + 4 := by
    simp only [Finset.univ_unique, Finset.sum_singleton,
      Fintype.sum_bool, witness_divMid, witness_divLeaf,
      witness_reqRoot, witness_reqMid, mul_one, mul_zero,
      add_zero, sub_zero]
    ring
  have hdiv_lt : ((∑ d, ∑ g, pMid d g
        * witnessEconomy.divMid () d g)
      + (∑ d, ∑ e, ∑ g,
          (1 : ℝ) * witnessEconomy.divLeaf () d e g)
      - (∑ g, pRoot g
          * reqRoot witnessEconomy.Δ witnessEconomy.stockRoot
              witnessEconomy.stockMid () g)
      - (∑ d, ∑ g, pMid d g
          * reqMid witnessEconomy.Δ witnessEconomy.stockMid
              witnessEconomy.stockLeaf () d g))
      < sectorProfit pRoot pMid (fun _ _ _ => 1) z := by
    rw [hdiv_value]
    linarith [hprofit_ge, hpRoot_le]
  -- Upper bound on maximiser profit in terms of root
  -- investment, from output at most stock and the stock
  -- recursion with identity depreciation and unit root stock.
  have hzfeas := (mem_treeTupleSet.mp hzmem).1
  obtain ⟨_hsM, _hsL, hiR, hiM, hoM, hoL, hrecM, hrecL⟩ :=
    hzfeas
  have hcapM : ∀ d, z.2.2.2.1 d () ≤ 1 :=
    fun d => (mem_treeTupleSet.mp hzmem).2.2 d ()
  have houtM : ∀ d, z.2.2.2.2.1 d () ≤ 1 + z.2.2.1 () := by
    intro d
    have h1 : z.2.2.2.2.1 d () ≤ z.1 d () := (hoM d ()).2.1
    have h2 : z.1 d () ≤ 1 + z.2.2.1 () := hrecM d ()
    linarith
  have houtL : ∀ d e, z.2.2.2.2.2 d e ()
      ≤ 2 + z.2.2.1 () := by
    intro d e
    have h1 : z.2.2.2.2.2 d e () ≤ z.2.1 d e () :=
      (hoL d e ()).2.1
    have h2 : z.2.1 d e () ≤ z.1 d () + z.2.2.2.1 d () :=
      hrecL d e ()
    have h3 : z.1 d () ≤ 1 + z.2.2.1 () := hrecM d ()
    have h4 := hcapM d
    linarith
  have hprofit_le : sectorProfit pRoot pMid (fun _ _ _ => 1) z
      ≤ pMid false () + pMid true () + 8
        + z.2.2.1 () * (pMid false () + pMid true () + 4) := by
    have hexp : sectorProfit pRoot pMid (fun _ _ _ => 1) z
        = pMid false () * z.2.2.2.2.1 false ()
          + pMid true () * z.2.2.2.2.1 true ()
          + (z.2.2.2.2.2 false false ()
            + z.2.2.2.2.2 false true ()
            + z.2.2.2.2.2 true false ()
            + z.2.2.2.2.2 true true ())
          - pRoot () * z.2.2.1 ()
          - (pMid false () * z.2.2.2.1 false ()
            + pMid true () * z.2.2.2.1 true ()) := by
      simp only [sectorProfit, Finset.univ_unique,
        Finset.sum_singleton, Fintype.sum_bool, one_mul]
      ring
    have hmF : pMid false () * z.2.2.2.2.1 false ()
        ≤ pMid false () * (1 + z.2.2.1 ()) :=
      mul_le_mul_of_nonneg_left (houtM false) (hpMid false ()).le
    have hmT : pMid true () * z.2.2.2.2.1 true ()
        ≤ pMid true () * (1 + z.2.2.1 ()) :=
      mul_le_mul_of_nonneg_left (houtM true) (hpMid true ()).le
    have hroot_nonneg : 0 ≤ pRoot () * z.2.2.1 () :=
      mul_nonneg (hpRoot ()).le (hiR ())
    have hmid_nonneg : 0 ≤ pMid false () * z.2.2.2.1 false ()
        + pMid true () * z.2.2.2.1 true () :=
      add_nonneg
        (mul_nonneg (hpMid false ()).le (hiM false ()))
        (mul_nonneg (hpMid true ()).le (hiM true ()))
    rw [hexp]
    nlinarith [hmF, hmT, houtL false false, houtL false true,
      houtL true false, houtL true true, hroot_nonneg,
      hmid_nonneg]
  have hinv_pos : 0 < z.2.2.1 () := by
    by_contra h
    have hinv_eq : z.2.2.1 () = 0 :=
      le_antisymm (le_of_not_gt h) (hiR ())
    rw [hinv_eq] at hprofit_le
    simp only [zero_mul, add_zero] at hprofit_le
    linarith [hprofit_ge, hprofit_le, hpRoot_le]
  have hmatch_fail : ¬ ((∀ d g, z.1 d g
        = witnessEconomy.stockMid () d g) ∧
      (∀ d e g, z.2.1 d e g
        = witnessEconomy.stockLeaf () d e g) ∧
      (∀ d g, z.2.2.2.2.1 d g
        = witnessEconomy.divMid () d g) ∧
      (∀ d e g, z.2.2.2.2.2 d e g
        = witnessEconomy.divLeaf () d e g)) := by
    rintro ⟨hmatchMid, -, -, -⟩
    have hstock1 : ∀ d, z.1 d () = 1 := fun d => hmatchMid d ()
    have hreq_zero : reqRoot witnessEconomy.Δ
          (fun _ => witnessEconomy.stockRoot ())
          (fun _ => z.1) () () = 0 := by
      simp [reqRoot, witnessEconomy, hstock1]
    have hinv_eq : z.2.2.1 () = 0 := by
      rw [hzreqR ()]
      exact hreq_zero
    linarith [hinv_pos, hinv_eq]
  refine ⟨pRoot, pMid, q0, q1, xRoot, xMid, alpha0, alpha1, z,
    rfl, rfl, fun _ _ _ => zero_le_one, hpRoot, hpMid, hq0,
    hq1, hnorm, hxRoot, hxMid, ha0, ha1, hbudget, hopt,
    hclearRoot, hclearMid, hclearA0, hclearA1, haggMid,
    haggLeaf, hzmem, hzmax, hzprofit, hzreqR, hzreqM,
    hmatch_fail, hinv_pos, ?_, hdiv_lt, ne_of_gt hdiv_lt⟩
  rw [witness_reqRoot]
  exact ne_of_gt hinv_pos

/-- Sector best response correspondence at supplied leaf
prices: profit maximising capped feasible tuples as a
function of root and intermediate prices, defined by
composing `MaximumTheorem.argmax` by name over the constant
constraint set `treeTupleSet S k`. Leaf prices are a fixed
parameter here, not derived; deriving them is OPEN. -/
def sectorBestResponseSet (S : SectorTech K D L G) (k : K)
    (pLeaf : D -> L -> G -> ℝ)
    (prices : (G -> ℝ) × (D -> G -> ℝ)) :
    Set (TreeTuple D L G) :=
  MaximumTheorem.argmax
    (fun pr : ((G -> ℝ) × (D -> G -> ℝ))
        × TreeTuple D L G =>
      sectorProfit pr.1.1 pr.1.2 pLeaf pr.2)
    (fun _ => treeTupleSet S k) prices

theorem mem_sectorBestResponseSet (S : SectorTech K D L G)
    (k : K) (pLeaf : D -> L -> G -> ℝ)
    (prices : (G -> ℝ) × (D -> G -> ℝ))
    (z : TreeTuple D L G) :
    z ∈ sectorBestResponseSet S k pLeaf prices ↔
      z ∈ treeTupleSet S k ∧
      ∀ z' : TreeTuple D L G, z' ∈ treeTupleSet S k ->
        sectorProfit prices.1 prices.2 pLeaf z'
          ≤ sectorProfit prices.1 prices.2 pLeaf z :=
  Iff.rfl

/-- Sector profit is jointly continuous in root prices,
intermediate prices and the sector tuple, at fixed supplied
leaf prices. This is the joint continuity the closed graph
of the sector correspondence needs; continuity in the tuple
alone at fixed prices is `sectorProfit_continuous`. -/
theorem sectorProfit_continuous_pair
    (pLeaf : D -> L -> G -> ℝ) :
    Continuous
      (fun pr : ((G -> ℝ) × (D -> G -> ℝ))
          × TreeTuple D L G =>
        sectorProfit pr.1.1 pr.1.2 pLeaf pr.2) := by
  have hpR : ∀ g, Continuous
      fun pr : ((G -> ℝ) × (D -> G -> ℝ))
          × TreeTuple D L G => pr.1.1 g :=
    fun g => (continuous_apply g).comp
      (continuous_fst.comp continuous_fst)
  have hpM : ∀ d g, Continuous
      fun pr : ((G -> ℝ) × (D -> G -> ℝ))
          × TreeTuple D L G => pr.1.2 d g :=
    fun d g => (continuous_apply g).comp
      ((continuous_apply d).comp
        (continuous_snd.comp continuous_fst))
  have hcR : ∀ g, Continuous
      fun pr : ((G -> ℝ) × (D -> G -> ℝ))
          × TreeTuple D L G => pr.2.2.2.1 g :=
    fun g => (continuous_apply g).comp
      (continuous_fst.comp
        (continuous_snd.comp
          (continuous_snd.comp continuous_snd)))
  have hcM : ∀ d g, Continuous
      fun pr : ((G -> ℝ) × (D -> G -> ℝ))
          × TreeTuple D L G => pr.2.2.2.2.1 d g :=
    fun d g => (continuous_apply g).comp
      ((continuous_apply d).comp
        (continuous_fst.comp
          (continuous_snd.comp
            (continuous_snd.comp
              (continuous_snd.comp continuous_snd)))))
  have hcOM : ∀ d g, Continuous
      fun pr : ((G -> ℝ) × (D -> G -> ℝ))
          × TreeTuple D L G => pr.2.2.2.2.2.1 d g :=
    fun d g => (continuous_apply g).comp
      ((continuous_apply d).comp
        (continuous_fst.comp
          (continuous_snd.comp
            (continuous_snd.comp
              (continuous_snd.comp
                (continuous_snd.comp continuous_snd))))))
  have hcOL : ∀ d e g, Continuous
      fun pr : ((G -> ℝ) × (D -> G -> ℝ))
          × TreeTuple D L G => pr.2.2.2.2.2.2 d e g :=
    fun d e g => (continuous_apply g).comp
      ((continuous_apply e).comp
        ((continuous_apply d).comp
          (continuous_snd.comp
            (continuous_snd.comp
              (continuous_snd.comp
                (continuous_snd.comp
                  (continuous_snd.comp continuous_snd)))))))
  unfold sectorProfit
  refine Continuous.sub (Continuous.sub
    (Continuous.add ?_ ?_) ?_) ?_
  · exact continuous_finsetSum _ fun d _ =>
      continuous_finsetSum _ fun g _ =>
        (hpM d g).mul (hcOM d g)
  · exact continuous_finsetSum _ fun d _ =>
      continuous_finsetSum _ fun e _ =>
        continuous_finsetSum _ fun g _ =>
          continuous_const.mul (hcOL d e g)
  · exact continuous_finsetSum _ fun g _ =>
      (hpR g).mul (hcR g)
  · exact continuous_finsetSum _ fun d _ =>
      continuous_finsetSum _ fun g _ =>
        (hpM d g).mul (hcM d g)

/-- Sector profit is linear in the tuple: mixing tuples mixes
profit with the same weights. No price sign is needed. -/
theorem sectorProfit_mix (pRoot : G -> ℝ)
    (pMid : D -> G -> ℝ) (pLeaf : D -> L -> G -> ℝ)
    (z w : TreeTuple D L G) (a b : ℝ) :
    sectorProfit pRoot pMid pLeaf (a • z + b • w)
      = a * sectorProfit pRoot pMid pLeaf z
        + b * sectorProfit pRoot pMid pLeaf w := by
  have hsumG : ∀ (p u v : G -> ℝ),
      (∑ g, p g * (a * u g + b * v g))
        = a * (∑ g, p g * u g) + b * (∑ g, p g * v g) := by
    intro p u v
    rw [Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun g _ => by ring
  have hsumDG : ∀ (p : D -> G -> ℝ) (u v : D -> G -> ℝ),
      (∑ d, ∑ g, p d g * (a * u d g + b * v d g))
        = a * (∑ d, ∑ g, p d g * u d g)
          + b * (∑ d, ∑ g, p d g * v d g) := by
    intro p u v
    calc (∑ d, ∑ g, p d g * (a * u d g + b * v d g))
        = ∑ d, (a * (∑ g, p d g * u d g)
            + b * (∑ g, p d g * v d g)) :=
          Finset.sum_congr rfl fun d _ =>
            hsumG (p d) (u d) (v d)
      _ = a * (∑ d, ∑ g, p d g * u d g)
            + b * (∑ d, ∑ g, p d g * v d g) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum]
  have hsumLG : ∀ (p : L -> G -> ℝ) (u v : L -> G -> ℝ),
      (∑ e, ∑ g, p e g * (a * u e g + b * v e g))
        = a * (∑ e, ∑ g, p e g * u e g)
          + b * (∑ e, ∑ g, p e g * v e g) := by
    intro p u v
    calc (∑ e, ∑ g, p e g * (a * u e g + b * v e g))
        = ∑ e, (a * (∑ g, p e g * u e g)
            + b * (∑ g, p e g * v e g)) :=
          Finset.sum_congr rfl fun e _ =>
            hsumG (p e) (u e) (v e)
      _ = a * (∑ e, ∑ g, p e g * u e g)
            + b * (∑ e, ∑ g, p e g * v e g) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum]
  have hsum3 : ∀ (p : D -> L -> G -> ℝ)
      (u v : D -> L -> G -> ℝ),
      (∑ d, ∑ e, ∑ g, p d e g * (a * u d e g + b * v d e g))
        = a * (∑ d, ∑ e, ∑ g, p d e g * u d e g)
          + b * (∑ d, ∑ e, ∑ g, p d e g * v d e g) := by
    intro p u v
    calc (∑ d, ∑ e, ∑ g, p d e g * (a * u d e g + b * v d e g))
        = ∑ d, (a * (∑ e, ∑ g, p d e g * u d e g)
            + b * (∑ e, ∑ g, p d e g * v d e g)) :=
          Finset.sum_congr rfl fun d _ =>
            hsumLG (p d) (u d) (v d)
      _ = a * (∑ d, ∑ e, ∑ g, p d e g * u d e g)
            + b * (∑ d, ∑ e, ∑ g, p d e g * v d e g) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum]
  unfold sectorProfit
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hsumDG, hsum3, hsumG, hsumDG]
  ring

theorem sectorBestResponseSet_nonempty
    (S : SectorTech K D L G) (k : K)
    (pLeaf : D -> L -> G -> ℝ)
    (prices : (G -> ℝ) × (D -> G -> ℝ)) :
    (sectorBestResponseSet S k pLeaf prices).Nonempty :=
  MaximumTheorem.argmax_nonempty _ _ prices
    (treeTupleSet_compact S k) (treeTupleSet_nonempty S k)
    (sectorProfit_continuous prices.1 prices.2 pLeaf)

theorem sectorBestResponseSet_convex
    (S : SectorTech K D L G) (k : K)
    (pLeaf : D -> L -> G -> ℝ)
    (prices : (G -> ℝ) × (D -> G -> ℝ)) :
    Convex ℝ (sectorBestResponseSet S k pLeaf prices) := by
  intro z hz w hw a b ha hb hab
  rw [mem_sectorBestResponseSet] at hz hw ⊢
  refine ⟨treeTupleSet_convex S k hz.1 hw.1 ha hb hab,
    fun z' hz' => ?_⟩
  rw [sectorProfit_mix]
  have h1 := mul_le_mul_of_nonneg_left (hz.2 z' hz') ha
  have h2 := mul_le_mul_of_nonneg_left (hw.2 z' hz') hb
  have h3 : a * sectorProfit prices.1 prices.2 pLeaf z'
      + b * sectorProfit prices.1 prices.2 pLeaf z'
      = sectorProfit prices.1 prices.2 pLeaf z' := by
    rw [← add_mul, hab, one_mul]
  linarith

/-- Closed graph of the sector best response correspondence
jointly in root prices, intermediate prices and tuples, at
fixed supplied leaf prices, composing
`MaximumTheorem.argmax_closedGraph` by name. The constraint
set does not depend on prices, so lower hemicontinuity is
the constant sequence. No price positivity or normalisation
is needed for this regularity statement, and none is
claimed: at zero or negative prices the argmax set is still
nonempty, convex, compact and closed graph, but investment
need not equal the required minima there. -/
theorem sectorBestResponseSet_closedGraph
    (S : SectorTech K D L G) (k : K)
    (pLeaf : D -> L -> G -> ℝ) :
    IsClosed {pr : ((G -> ℝ) × (D -> G -> ℝ))
        × TreeTuple D L G |
      pr.2 ∈ sectorBestResponseSet S k pLeaf pr.1} :=
  MaximumTheorem.argmax_closedGraph _
    (sectorProfit_continuous_pair pLeaf) _
    ((treeTupleSet_closed S k).preimage continuous_snd)
    (fun _ y hy _ _ =>
      ⟨fun _ => y, fun _ => hy, tendsto_const_nhds⟩)

theorem sectorBestResponseSet_compact
    (S : SectorTech K D L G) (k : K)
    (pLeaf : D -> L -> G -> ℝ)
    (prices : (G -> ℝ) × (D -> G -> ℝ)) :
    IsCompact (sectorBestResponseSet S k pLeaf prices) := by
  have hclosed : IsClosed
      (sectorBestResponseSet S k pLeaf prices) := by
    have h := (sectorBestResponseSet_closedGraph S k pLeaf).preimage
      (continuous_const.prodMk continuous_id :
        Continuous fun z : TreeTuple D L G => (prices, z))
    exact h
  exact (treeTupleSet_compact S k).of_isClosed_subset hclosed
    (fun z hz => ((mem_sectorBestResponseSet S k pLeaf prices
      z).mp hz).1)

/-- Witness for the sector correspondence, composing
`sectorWitness_best_response` by name: at unit prices the
sector witness best response tuple, with profit `7`, lies in
the correspondence value, which is nonempty, convex and
compact there. -/
theorem sectorBestResponseSet_witness :
    ∃ z : TreeTuple Bool Bool Unit,
      z ∈ sectorBestResponseSet sectorWitnessTech ()
          (fun _ _ _ => 1) ((fun _ => 1), (fun _ _ => 1)) ∧
      sectorProfit (fun _ => 1) (fun _ _ => 1)
          (fun _ _ _ => 1) z = 7 ∧
      Convex ℝ (sectorBestResponseSet sectorWitnessTech ()
        (fun _ _ _ => 1) ((fun _ => 1), (fun _ _ => 1))) ∧
      IsCompact (sectorBestResponseSet sectorWitnessTech ()
        (fun _ _ _ => 1) ((fun _ => 1), (fun _ _ => 1))) := by
  obtain ⟨z, hz, hprofit, -, -, -, -, -⟩ :=
    sectorWitness_best_response
  obtain ⟨z', hz'mem, hz'max, -, -, -⟩ :=
    sector_best_response sectorWitnessTech () (fun _ => 1)
      (fun _ _ => 1) (fun _ _ _ => 1) (fun _ => one_pos)
      (fun _ _ => one_pos) (fun _ _ _ => zero_le_one)
  have hz'mem' : z' ∈ sectorBestResponseSet sectorWitnessTech ()
        (fun _ _ _ => 1) ((fun _ => 1), (fun _ _ => 1)) :=
    (mem_sectorBestResponseSet sectorWitnessTech ()
      (fun _ _ _ => 1) ((fun _ => 1), (fun _ _ => 1)) z').mpr
      ⟨hz'mem, hz'max⟩
  have hprofit' : sectorProfit (fun _ => 1) (fun _ _ => 1)
        (fun _ _ _ => 1) z' = 7 :=
    le_antisymm ((sectorWitness_profit_le hz'mem).2)
      (by
        have h := hz'max z hz
        rwa [hprofit] at h)
  exact ⟨z', hz'mem', hprofit',
    sectorBestResponseSet_convex sectorWitnessTech ()
      (fun _ _ _ => 1) ((fun _ => 1), (fun _ _ => 1)),
    sectorBestResponseSet_compact sectorWitnessTech ()
      (fun _ _ _ => 1) ((fun _ => 1), (fun _ _ => 1))⟩

/-- Consumption plan with dividend bundles as parameters
instead of the definitional dividends of `E`: the root strip
holdings in the extended bundle `z` multiply the parameter
intermediate dividend bundle and the contingent strip
holdings multiply the parameter leaf dividend bundle. This
is the bilinear term of the full joint fixed point, here as
a parameter of household demand. Leaf endowment is still
unpriced and carries no budget charge. -/
def planWithDividends (E : TreeEconomy I K D L G) (i : I)
    (divMidParam : K -> D -> G -> ℝ)
    (divLeafParam : K -> D -> L -> G -> ℝ)
    (z : Commodity G D K -> ℝ) : Node D L -> G -> ℝ :=
  fun n g => match n with
    | Sum.inl _ => z (Sum.inl g)
    | Sum.inr (Sum.inl d) =>
        z (Sum.inr (Sum.inl (d, g)))
          + ∑ k, z (Sum.inr (Sum.inr (Sum.inl k)))
              * divMidParam k d g
    | Sum.inr (Sum.inr (d, e)) =>
        E.endowLeaf i d e g
          + ∑ k, z (Sum.inr (Sum.inr (Sum.inr (d, k))))
              * divLeafParam k d e g

theorem planWithDividends_affine (E : TreeEconomy I K D L G)
    (i : I) (divMidParam : K -> D -> G -> ℝ)
    (divLeafParam : K -> D -> L -> G -> ℝ)
    (z w : Commodity G D K -> ℝ) (a b : ℝ) (hab : a + b = 1) :
    planWithDividends E i divMidParam divLeafParam
        (a • z + b • w)
      = a • planWithDividends E i divMidParam divLeafParam z
        + b • planWithDividends E i divMidParam divLeafParam w := by
  have hsum : ∀ (u v div : K -> ℝ),
      (∑ k, (a * u k + b * v k) * div k)
        = a * (∑ k, u k * div k) + b * (∑ k, v k * div k) := by
    intro u v div
    rw [Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  funext n g
  cases n with
  | inl _ =>
      simp [planWithDividends, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
  | inr n =>
      cases n with
      | inl d =>
          simp only [planWithDividends, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul]
          rw [hsum (fun k => z (Sum.inr (Sum.inr (Sum.inl k))))
            (fun k => w (Sum.inr (Sum.inr (Sum.inl k))))
            (fun k => divMidParam k d g)]
          ring
      | inr de =>
          obtain ⟨d, e⟩ := de
          simp only [planWithDividends, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul]
          rw [hsum
            (fun k => z (Sum.inr (Sum.inr (Sum.inr (d, k)))))
            (fun k => w (Sum.inr (Sum.inr (Sum.inr (d, k)))))
            (fun k => divLeafParam k d e g)]
          have he : a * E.endowLeaf i d e g
              + b * E.endowLeaf i d e g
              = E.endowLeaf i d e g := by
            rw [← add_mul, hab, one_mul]
          linarith [he]

theorem utilityWithDividends_concave
    (E : TreeEconomy I K D L G) (i : I)
    (divMidParam : K -> D -> G -> ℝ)
    (divLeafParam : K -> D -> L -> G -> ℝ) :
    ConcaveOn ℝ Set.univ
      (fun z : Commodity G D K -> ℝ =>
        E.U i (planWithDividends E i divMidParam
          divLeafParam z)) := by
  refine ⟨convex_univ, ?_⟩
  intro z _ w _ a b ha hb hab
  have h := (E.U_concave i).2
    (x := planWithDividends E i divMidParam divLeafParam z)
    (y := planWithDividends E i divMidParam divLeafParam w)
    (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  rw [← planWithDividends_affine E i divMidParam divLeafParam
    z w a b hab] at h
  exact h

/-- Household budget set in the extended commodity space at
parameter prices and parameter wealth, inside the box
`[0, M]`. Wealth is a parameter here: in the full joint
economy it must be derived from endowments, initial
holdings and investment charged once to initial owners, and
that derivation is OPEN. -/
def budgetWithDividends (M : ℝ)
    (price : Commodity G D K -> ℝ) (wealth : ℝ) :
    Set (Commodity G D K -> ℝ) :=
  {z | (∀ s, 0 ≤ z s ∧ z s ≤ M)
    ∧ MaximumTheorem.val price z ≤ wealth}

theorem budgetWithDividends_convex (M : ℝ)
    (price : Commodity G D K -> ℝ) (wealth : ℝ) :
    Convex ℝ (budgetWithDividends M price wealth) := by
  intro z hz w hw a b ha hb hab
  refine ⟨fun s => ⟨?_, ?_⟩, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hz.1 s).1)
      (mul_nonneg hb (hw.1 s).1)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (hz.1 s).2 ha
    have h2 := mul_le_mul_of_nonneg_left (hw.1 s).2 hb
    have h3 : a * M + b * M = M := by
      rw [← add_mul, hab, one_mul]
    linarith
  · rw [MaximumTheorem.val_lin]
    have h1 := mul_le_mul_of_nonneg_left hz.2 ha
    have h2 := mul_le_mul_of_nonneg_left hw.2 hb
    have h3 : a * wealth + b * wealth = wealth := by
      rw [← add_mul, hab, one_mul]
    linarith

theorem budgetWithDividends_compact (M : ℝ)
    (price : Commodity G D K -> ℝ) (wealth : ℝ) :
    IsCompact (budgetWithDividends M price wealth) := by
  have hclosed : IsClosed (budgetWithDividends M price wealth) := by
    show IsClosed ({z : Commodity G D K -> ℝ |
          ∀ s, 0 ≤ z s ∧ z s ≤ M}
        ∩ {z : Commodity G D K -> ℝ |
          MaximumTheorem.val price z ≤ wealth})
    refine IsClosed.inter ?_
      (isClosed_le (MaximumTheorem.val_continuous_right price)
        continuous_const)
    simp only [Set.ofPred_forall, Set.ofPred_and]
    exact isClosed_iInter fun s =>
      (isClosed_le continuous_const (continuous_apply s)).inter
        (isClosed_le (continuous_apply s) continuous_const)
  have hsub : budgetWithDividends M price wealth
      ⊆ Set.pi Set.univ (fun _ : Commodity G D K =>
          Set.Icc (0 : ℝ) M) :=
    fun z hz s _ => hz.1 s
  exact (isCompact_univ_pi fun _ =>
    isCompact_Icc).of_isClosed_subset hclosed hsub

theorem budgetWithDividends_nonempty (M wealth : ℝ)
    (hM : 0 ≤ M) (hwealth : 0 ≤ wealth)
    (price : Commodity G D K -> ℝ) :
    (budgetWithDividends M price wealth).Nonempty := by
  refine ⟨0, fun s => ⟨le_refl 0, ?_⟩, ?_⟩
  · show (0 : Commodity G D K -> ℝ) s ≤ M
    simp only [Pi.zero_apply]
    exact hM
  · simp only [MaximumTheorem.val, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero]
    exact hwealth

/-- Household demand parametric in prices, dividend bundles
and wealth, composing `MaximumTheorem.argmax` by name.
Wealth is restricted to be strictly positive in the
parameter subtype: that positivity is what the lower
hemicontinuity scaling argument uses, and
`budgetWithDividends_NEGATIVE` shows the budget can be
empty without it. The box bound `M` is a parameter: that it
does not bind at a joint fixed point is OPEN. -/
def demandWithDividends (E : TreeEconomy I K D L G) (i : I)
    (M : ℝ)
    (pr : {q : (Commodity G D K -> ℝ) × (K -> D -> G -> ℝ)
        × (K -> D -> L -> G -> ℝ) × ℝ // 0 < q.2.2.2}) :
    Set (Commodity G D K -> ℝ) :=
  MaximumTheorem.argmax
    (fun q : {q : (Commodity G D K -> ℝ) × (K -> D -> G -> ℝ)
          × (K -> D -> L -> G -> ℝ) × ℝ // 0 < q.2.2.2}
        × (Commodity G D K -> ℝ) =>
      E.U i (planWithDividends E i q.1.1.2.1 q.1.1.2.2.1 q.2))
    (fun q => budgetWithDividends M q.1.1 q.1.2.2.2) pr

theorem mem_demandWithDividends (E : TreeEconomy I K D L G)
    (i : I) (M : ℝ)
    (pr : {q : (Commodity G D K -> ℝ) × (K -> D -> G -> ℝ)
        × (K -> D -> L -> G -> ℝ) × ℝ // 0 < q.2.2.2})
    (z : Commodity G D K -> ℝ) :
    z ∈ demandWithDividends E i M pr ↔
      z ∈ budgetWithDividends M pr.1.1 pr.1.2.2.2 ∧
      ∀ z' : Commodity G D K -> ℝ,
        z' ∈ budgetWithDividends M pr.1.1 pr.1.2.2.2 ->
        E.U i (planWithDividends E i pr.1.2.1 pr.1.2.2.1 z')
          ≤ E.U i (planWithDividends E i pr.1.2.1 pr.1.2.2.1
              z) :=
  Iff.rfl

/-- The demand objective is jointly continuous in prices,
dividend bundles, wealth and the chosen bundle. The
dividend bundle coordinates enter through the bilinear
terms holdings times dividend bundle in
`planWithDividends`; this joint continuity is the part the
black box household equilibrium theorem does not supply. -/
theorem demandObjective_continuous (E : TreeEconomy I K D L G)
    (i : I) :
    Continuous
      (fun q : {q : (Commodity G D K -> ℝ)
            × (K -> D -> G -> ℝ) × (K -> D -> L -> G -> ℝ)
            × ℝ // 0 < q.2.2.2}
          × (Commodity G D K -> ℝ) =>
        E.U i (planWithDividends E i q.1.1.2.1 q.1.1.2.2.1
          q.2)) := by
  have hchoice : ∀ s : Commodity G D K, Continuous
      (fun q : {q : (Commodity G D K -> ℝ)
            × (K -> D -> G -> ℝ) × (K -> D -> L -> G -> ℝ)
            × ℝ // 0 < q.2.2.2}
          × (Commodity G D K -> ℝ) => q.2 s) :=
    fun s => (continuous_apply s).comp continuous_snd
  have hdivMid : ∀ k d g, Continuous
      (fun q : {q : (Commodity G D K -> ℝ)
            × (K -> D -> G -> ℝ) × (K -> D -> L -> G -> ℝ)
            × ℝ // 0 < q.2.2.2}
          × (Commodity G D K -> ℝ) => q.1.1.2.1 k d g) :=
    fun k d g => (continuous_apply g).comp
      ((continuous_apply d).comp
        ((continuous_apply k).comp
          (continuous_fst.comp
            (continuous_snd.comp
              (continuous_subtype_val.comp
                continuous_fst)))))
  have hdivLeaf : ∀ k d e g, Continuous
      (fun q : {q : (Commodity G D K -> ℝ)
            × (K -> D -> G -> ℝ) × (K -> D -> L -> G -> ℝ)
            × ℝ // 0 < q.2.2.2}
          × (Commodity G D K -> ℝ) => q.1.1.2.2.1 k d e g) :=
    fun k d e g => (continuous_apply g).comp
      ((continuous_apply e).comp
        ((continuous_apply d).comp
          ((continuous_apply k).comp
            (continuous_fst.comp
              (continuous_snd.comp
                (continuous_snd.comp
                  (continuous_subtype_val.comp
                    continuous_fst)))))))
  apply (E.U_cont i).comp
  apply continuous_pi
  intro n
  apply continuous_pi
  intro g
  cases n with
  | inl _ =>
      show Continuous
        (fun q : {q : (Commodity G D K -> ℝ)
              × (K -> D -> G -> ℝ) × (K -> D -> L -> G -> ℝ)
              × ℝ // 0 < q.2.2.2}
            × (Commodity G D K -> ℝ) =>
          q.2 (Sum.inl g))
      exact hchoice (Sum.inl g)
  | inr n =>
      cases n with
      | inl d =>
          show Continuous
            (fun q : {q : (Commodity G D K -> ℝ)
                  × (K -> D -> G -> ℝ)
                  × (K -> D -> L -> G -> ℝ) × ℝ
                  // 0 < q.2.2.2}
                × (Commodity G D K -> ℝ) =>
              q.2 (Sum.inr (Sum.inl (d, g)))
                + ∑ k, q.2 (Sum.inr (Sum.inr (Sum.inl k)))
                    * q.1.1.2.1 k d g)
          exact (hchoice (Sum.inr (Sum.inl (d, g)))).add
            (continuous_finsetSum _ fun k _ =>
              (hchoice (Sum.inr (Sum.inr (Sum.inl k)))).mul
                (hdivMid k d g))
      | inr de =>
          obtain ⟨d, e⟩ := de
          show Continuous
            (fun q : {q : (Commodity G D K -> ℝ)
                  × (K -> D -> G -> ℝ)
                  × (K -> D -> L -> G -> ℝ) × ℝ
                  // 0 < q.2.2.2}
                × (Commodity G D K -> ℝ) =>
              E.endowLeaf i d e g
                + ∑ k, q.2 (Sum.inr (Sum.inr (Sum.inr (d, k))))
                    * q.1.1.2.2.1 k d e g)
          exact continuous_const.add
            (continuous_finsetSum _ fun k _ =>
              (hchoice (Sum.inr (Sum.inr (Sum.inr (d, k))))).mul
                (hdivLeaf k d e g))

theorem budgetWithDividends_closedGraph (M : ℝ) :
    IsClosed {q : {q : (Commodity G D K -> ℝ)
          × (K -> D -> G -> ℝ) × (K -> D -> L -> G -> ℝ)
          × ℝ // 0 < q.2.2.2}
        × (Commodity G D K -> ℝ) |
      q.2 ∈ budgetWithDividends M q.1.1.1 q.1.1.2.2.2} := by
  have hprice : Continuous
      (fun q : {q : (Commodity G D K -> ℝ)
            × (K -> D -> G -> ℝ) × (K -> D -> L -> G -> ℝ)
            × ℝ // 0 < q.2.2.2}
          × (Commodity G D K -> ℝ) => q.1.1.1) :=
    continuous_fst.comp
      (continuous_subtype_val.comp continuous_fst)
  have hwealth : Continuous
      (fun q : {q : (Commodity G D K -> ℝ)
            × (K -> D -> G -> ℝ) × (K -> D -> L -> G -> ℝ)
            × ℝ // 0 < q.2.2.2}
          × (Commodity G D K -> ℝ) => q.1.1.2.2.2) :=
    continuous_snd.comp
      (continuous_snd.comp
        (continuous_snd.comp
          (continuous_subtype_val.comp continuous_fst)))
  have hval : Continuous
      (fun q : {q : (Commodity G D K -> ℝ)
            × (K -> D -> G -> ℝ) × (K -> D -> L -> G -> ℝ)
            × ℝ // 0 < q.2.2.2}
          × (Commodity G D K -> ℝ) =>
        MaximumTheorem.val q.1.1.1 q.2) :=
    MaximumTheorem.val_continuous_pair.comp
      (hprice.prodMk continuous_snd)
  show IsClosed ({q : {q : (Commodity G D K -> ℝ)
          × (K -> D -> G -> ℝ) × (K -> D -> L -> G -> ℝ)
          × ℝ // 0 < q.2.2.2}
        × (Commodity G D K -> ℝ) |
        ∀ s, 0 ≤ q.2 s ∧ q.2 s ≤ M}
      ∩ {q : {q : (Commodity G D K -> ℝ)
          × (K -> D -> G -> ℝ) × (K -> D -> L -> G -> ℝ)
          × ℝ // 0 < q.2.2.2}
        × (Commodity G D K -> ℝ) |
        MaximumTheorem.val q.1.1.1 q.2 ≤ q.1.1.2.2.2})
  refine IsClosed.inter ?_ (isClosed_le hval hwealth)
  simp only [Set.ofPred_forall, Set.ofPred_and]
  exact isClosed_iInter fun s =>
    (isClosed_le continuous_const
      ((continuous_apply s).comp continuous_snd)).inter
        (isClosed_le ((continuous_apply s).comp continuous_snd)
          continuous_const)

/-- Lower hemicontinuity of the parameter budget
correspondence, by the scaling argument: a budget bundle at
the limit parameter scaled by wealth over the maximum of
its value and wealth is a budget bundle at each nearby
parameter and converges back, using strictly positive
wealth at the limit. Dividend bundles do not enter the
budget, so only prices and wealth move here; dividend
bundles move the objective, handled by
`demandObjective_continuous`. -/
theorem budgetWithDividends_lhc (M : ℝ)
    (p : {q : (Commodity G D K -> ℝ) × (K -> D -> G -> ℝ)
        × (K -> D -> L -> G -> ℝ) × ℝ // 0 < q.2.2.2})
    (y : Commodity G D K -> ℝ)
    (hy : y ∈ budgetWithDividends M p.1.1 p.1.2.2.2)
    (qseq : ℕ -> {q : (Commodity G D K -> ℝ)
        × (K -> D -> G -> ℝ) × (K -> D -> L -> G -> ℝ)
        × ℝ // 0 < q.2.2.2})
    (hq : Filter.Tendsto qseq Filter.atTop (nhds p)) :
    ∃ w : ℕ -> Commodity G D K -> ℝ,
      (∀ n, w n ∈ budgetWithDividends M (qseq n).1.1
        (qseq n).1.2.2.2) ∧
      Filter.Tendsto w Filter.atTop (nhds y) := by
  have hscale_nonneg : ∀ n, 0 ≤ (qseq n).1.2.2.2
      / max (MaximumTheorem.val (qseq n).1.1 y)
          (qseq n).1.2.2.2 :=
    fun n => div_nonneg (qseq n).2.le
      (lt_max_of_lt_right (qseq n).2).le
  have hscale_le_one : ∀ n, (qseq n).1.2.2.2
        / max (MaximumTheorem.val (qseq n).1.1 y)
            (qseq n).1.2.2.2 ≤ 1 :=
    fun n => (div_le_one
      (lt_max_of_lt_right (qseq n).2)).2 (le_max_right _ _)
  refine ⟨fun n s => ((qseq n).1.2.2.2
        / max (MaximumTheorem.val (qseq n).1.1 y)
            (qseq n).1.2.2.2) * y s, fun n => ⟨fun s => ⟨?_, ?_⟩,
      ?_⟩, ?_⟩
  · exact mul_nonneg (hscale_nonneg n) (hy.1 s).1
  · calc ((qseq n).1.2.2.2
          / max (MaximumTheorem.val (qseq n).1.1 y)
              (qseq n).1.2.2.2) * y s
        ≤ 1 * y s :=
          mul_le_mul_of_nonneg_right (hscale_le_one n)
            (hy.1 s).1
      _ = y s := one_mul _
      _ ≤ M := (hy.1 s).2
  · have hval_eq : MaximumTheorem.val (qseq n).1.1
          (fun s => ((qseq n).1.2.2.2
            / max (MaximumTheorem.val (qseq n).1.1 y)
                (qseq n).1.2.2.2) * y s)
        = ((qseq n).1.2.2.2
            / max (MaximumTheorem.val (qseq n).1.1 y)
                (qseq n).1.2.2.2)
          * MaximumTheorem.val (qseq n).1.1 y := by
      unfold MaximumTheorem.val
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [hval_eq]
    have h1 : ((qseq n).1.2.2.2
          / max (MaximumTheorem.val (qseq n).1.1 y)
              (qseq n).1.2.2.2)
        * MaximumTheorem.val (qseq n).1.1 y
        ≤ ((qseq n).1.2.2.2
          / max (MaximumTheorem.val (qseq n).1.1 y)
              (qseq n).1.2.2.2)
          * max (MaximumTheorem.val (qseq n).1.1 y)
              (qseq n).1.2.2.2 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _)
        (hscale_nonneg n)
    have h2 : ((qseq n).1.2.2.2
          / max (MaximumTheorem.val (qseq n).1.1 y)
              (qseq n).1.2.2.2)
        * max (MaximumTheorem.val (qseq n).1.1 y)
            (qseq n).1.2.2.2
        = (qseq n).1.2.2.2 :=
      div_mul_cancel₀ _
        (lt_max_of_lt_right (qseq n).2).ne'
    linarith
  · have hwealth_tendsto : Filter.Tendsto
        (fun n => (qseq n).1.2.2.2) Filter.atTop
        (nhds p.1.2.2.2) :=
      ((continuous_snd.comp
        (continuous_snd.comp
          (continuous_snd.comp
            continuous_subtype_val))).tendsto p).comp hq
    have hprice_tendsto : Filter.Tendsto
        (fun n => (qseq n).1.1) Filter.atTop (nhds p.1.1) :=
      ((continuous_fst.comp
        continuous_subtype_val).tendsto p).comp hq
    have hval_tendsto : Filter.Tendsto
        (fun n => MaximumTheorem.val (qseq n).1.1 y)
        Filter.atTop (nhds (MaximumTheorem.val p.1.1 y)) :=
      ((MaximumTheorem.val_continuous y).tendsto p.1.1).comp
        hprice_tendsto
    have hmax_eq : max (MaximumTheorem.val p.1.1 y) p.1.2.2.2
        = p.1.2.2.2 :=
      max_eq_right hy.2
    have hscale_tendsto : Filter.Tendsto
        (fun n => (qseq n).1.2.2.2
          / max (MaximumTheorem.val (qseq n).1.1 y)
              (qseq n).1.2.2.2)
        Filter.atTop (nhds 1) := by
      have h := hwealth_tendsto.div
        (hval_tendsto.max hwealth_tendsto)
        (by rw [hmax_eq]; exact p.2.ne')
      rw [hmax_eq, div_self p.2.ne'] at h
      exact h
    rw [tendsto_pi_nhds]
    intro s
    have h := hscale_tendsto.mul_const (y s)
    simpa using h

/-- Closed graph of household demand jointly in prices,
dividend bundles, wealth and the chosen bundle, composing
`MaximumTheorem.argmax_closedGraph` by name with
`demandObjective_continuous`, `budgetWithDividends_closedGraph`
and `budgetWithDividends_lhc`. This is the parametric
closed graph in the dividend bundle that the black box
household equilibrium theorem does not supply. It is a
regularity statement only: no clearing, no feedback from
sector output to the dividend bundle parameters, and no
fixed point is claimed here. -/
theorem demandWithDividends_closedGraph
    (E : TreeEconomy I K D L G) (i : I) (M : ℝ) :
    IsClosed {q : {q : (Commodity G D K -> ℝ)
          × (K -> D -> G -> ℝ) × (K -> D -> L -> G -> ℝ)
          × ℝ // 0 < q.2.2.2}
        × (Commodity G D K -> ℝ) |
      q.2 ∈ demandWithDividends E i M q.1} :=
  MaximumTheorem.argmax_closedGraph _
    (demandObjective_continuous E i) _
    (budgetWithDividends_closedGraph M)
    (budgetWithDividends_lhc M)

theorem demandWithDividends_nonempty
    (E : TreeEconomy I K D L G) (i : I) (M : ℝ) (hM : 0 ≤ M)
    (pr : {q : (Commodity G D K -> ℝ) × (K -> D -> G -> ℝ)
        × (K -> D -> L -> G -> ℝ) × ℝ // 0 < q.2.2.2}) :
    (demandWithDividends E i M pr).Nonempty :=
  MaximumTheorem.argmax_nonempty _ _ pr
    (budgetWithDividends_compact M pr.1.1 pr.1.2.2.2)
    (budgetWithDividends_nonempty M pr.1.2.2.2 hM pr.2.le
      pr.1.1)
    ((demandObjective_continuous E i).comp
      (continuous_const.prodMk continuous_id))

theorem demandWithDividends_convex
    (E : TreeEconomy I K D L G) (i : I) (M : ℝ)
    (pr : {q : (Commodity G D K -> ℝ) × (K -> D -> G -> ℝ)
        × (K -> D -> L -> G -> ℝ) × ℝ // 0 < q.2.2.2}) :
    Convex ℝ (demandWithDividends E i M pr) := by
  apply MaximumTheorem.argmax_convex
  intro r z hz w hw a b ha hb hab
  refine ⟨budgetWithDividends_convex M pr.1.1 pr.1.2.2.2
      hz.1 hw.1 ha hb hab, ?_⟩
  have hquasi := (utilityWithDividends_concave E i pr.1.2.1
    pr.1.2.2.1).quasiconcaveOn
  exact (hquasi r ⟨Set.mem_univ z, hz.2⟩
    ⟨Set.mem_univ w, hw.2⟩ ha hb hab).2

theorem demandWithDividends_compact
    (E : TreeEconomy I K D L G) (i : I) (M : ℝ)
    (pr : {q : (Commodity G D K -> ℝ) × (K -> D -> G -> ℝ)
        × (K -> D -> L -> G -> ℝ) × ℝ // 0 < q.2.2.2}) :
    IsCompact (demandWithDividends E i M pr) := by
  have hclosed : IsClosed (demandWithDividends E i M pr) := by
    have h := (demandWithDividends_closedGraph E i M).preimage
      (continuous_const.prodMk continuous_id :
        Continuous fun z : Commodity G D K -> ℝ => (pr, z))
    exact h
  exact (budgetWithDividends_compact M pr.1.1
    pr.1.2.2.2).of_isClosed_subset hclosed
    (fun z hz => ((mem_demandWithDividends E i M pr z).mp hz).1)

/-- Witness for parametric demand: at unit prices, unit
dividend bundles, unit wealth and box bound `1`, household
zero of the witness economy has a demand bundle in the
budget set, optimal against every budget bundle for the
parameter plan, and the demand value is convex and compact.
The dividend bundles here are parameters equal to `1`, not
sector output; that identification is the OPEN feedback. -/
theorem demandWithDividends_witness :
    ∃ z : Commodity Unit Bool Unit -> ℝ,
      z ∈ demandWithDividends witnessEconomy 0 1
        ⟨((fun _ => 1), (fun _ _ _ => 1), (fun _ _ _ _ => 1),
          (1 : ℝ)), one_pos⟩ ∧
      z ∈ budgetWithDividends 1
        (fun _ : Commodity Unit Bool Unit => (1 : ℝ)) 1 ∧
      (∀ z' : Commodity Unit Bool Unit -> ℝ,
        z' ∈ budgetWithDividends 1
            (fun _ : Commodity Unit Bool Unit => (1 : ℝ)) 1 ->
        witnessEconomy.U 0
            (planWithDividends witnessEconomy 0
              (fun _ _ _ => 1) (fun _ _ _ _ => 1) z')
          ≤ witnessEconomy.U 0
            (planWithDividends witnessEconomy 0
              (fun _ _ _ => 1) (fun _ _ _ _ => 1) z)) ∧
      Convex ℝ (demandWithDividends witnessEconomy 0 1
        ⟨((fun _ => 1), (fun _ _ _ => 1), (fun _ _ _ _ => 1),
          (1 : ℝ)), one_pos⟩) ∧
      IsCompact (demandWithDividends witnessEconomy 0 1
        ⟨((fun _ => 1), (fun _ _ _ => 1), (fun _ _ _ _ => 1),
          (1 : ℝ)), one_pos⟩) := by
  obtain ⟨z, hz⟩ := demandWithDividends_nonempty witnessEconomy
    0 1 zero_le_one
    ⟨((fun _ => 1), (fun _ _ _ => 1), (fun _ _ _ _ => 1),
      (1 : ℝ)), one_pos⟩
  have hmem := (mem_demandWithDividends witnessEconomy 0 1
    ⟨((fun _ => 1), (fun _ _ _ => 1), (fun _ _ _ _ => 1),
      (1 : ℝ)), one_pos⟩ z).mp hz
  exact ⟨z, hz, hmem.1, hmem.2,
    demandWithDividends_convex witnessEconomy 0 1 _,
    demandWithDividends_compact witnessEconomy 0 1 _⟩

/-- NEGATIVE, wealth positivity dropped: at unit prices and
wealth `-1` the parameter budget set is empty, since every
box bundle has nonnegative value at unit prices. Wealth
positivity in the demand parameter subtype is therefore
load bearing for nonempty demand and for the scaling lower
hemicontinuity argument. -/
theorem budgetWithDividends_NEGATIVE :
    ¬ (budgetWithDividends 1
      (fun _ : Commodity Unit Bool Unit => (1 : ℝ))
      (-1)).Nonempty := by
  rintro ⟨z, hz⟩
  have hval : 0 ≤ MaximumTheorem.val
      (fun _ : Commodity Unit Bool Unit => (1 : ℝ)) z := by
    unfold MaximumTheorem.val
    simp only [one_mul]
    exact Finset.sum_nonneg fun s _ => (hz.1 s).1
  linarith [hz.2, hval]

/-- Joint Kakutani domain for the excess demand route:
extended commodity prices on the simplex together with a
capped feasible sector tuple for every sector. Household
bundles are not in this domain; they are values of
`demandWithDividends`. Leaf prices are not in this domain
either, because leaf goods are unpriced in the household
economy; deriving leaf prices, or valuing leaf output
through contingent strip prices, is OPEN. -/
def jointKakutaniDomain (S : SectorTech K D L G) :
    Set ((Commodity G D K -> ℝ) × (K -> TreeTuple D L G)) :=
  GEOverlap.priceSimplex (Commodity G D K)
    ×ˢ Set.pi Set.univ (fun k => treeTupleSet S k)

/-- The joint domain is compact, convex and nonempty,
composing `GEOverlap.priceSimplex_compact`,
`GEOverlap.priceSimplex_convex`,
`GEOverlap.priceSimplex_nonempty`, `treeTupleSet_compact`,
`treeTupleSet_convex` and `treeTupleSet_zero_mem` by name.
This is a domain for a future fixed point argument only:
no correspondence on it is assembled here, no excess demand
or Walras identity is proved, and no fixed point, clearing
or feedback from sector output to household dividends is
claimed. -/
theorem jointKakutaniDomain_compact_convex_nonempty
    (S : SectorTech K D L G) :
    IsCompact (jointKakutaniDomain S) ∧
    Convex ℝ (jointKakutaniDomain S) ∧
    (jointKakutaniDomain S).Nonempty := by
  refine ⟨?_, ?_, ?_⟩
  · exact GEOverlap.priceSimplex_compact.prod
      (isCompact_univ_pi fun k => treeTupleSet_compact S k)
  · exact GEOverlap.priceSimplex_convex.prod
      (convex_pi fun k _ => treeTupleSet_convex S k)
  · exact GEOverlap.priceSimplex_nonempty.prod
      ⟨fun k => ((fun _ _ => 0), (fun _ _ _ => 0), (fun _ => 0),
          (fun _ _ => 0), (fun _ _ => 0), (fun _ _ _ => 0)),
        fun k _ => treeTupleSet_zero_mem S k⟩

/-! R4 closing limits. Proved in this round: the strong
witness with budget, optimality, clearing and sector
maximality retained together; the match NEGATIVE with
exactly the match dropped and compatibility, maximality,
normalisation, nonnegativity, budget, optimality and
clearing retained at endogenous prices; sector best
response correspondence regularity jointly in prices and
tuples at supplied leaf prices; household demand regularity
jointly in prices, dividend bundles, wealth and chosen
bundle at positive wealth inside a box; and compactness,
convexity and nonemptiness of the joint price and sector
tuple domain. PARTIAL as a joint equilibrium and OPEN as a
full joint fixed point: excess demand assembly, wealth
derived with investment charged once to initial owners and
shown positive and continuous in prices and sector tuples,
output paid in kind once through alpha holdings multiplying
sector output at the fixed point, the box bound shown not
to bind, exact clearing from free disposal, strip prices
positive or corresponding output zero, endogenous leaf
prices, resale and rebalancing, and receivers for profit,
output and investment all remain to be proved or supplied.
No quantity in this round is paid twice, and the receivers
just named remain NOWHERE until that work is done. -/


/-! ### R5: excess demand assembly and boxed joint fixed point

Status: PROVED as stated, PARTIAL as a full joint equilibrium.
This round assembles the R4 ingredients by name into one
excess demand correspondence and one Kakutani fixed point.
The merged structure `JointEconomy` carries the household
economy, the sector technology, supplied nonnegative leaf
prices, a household box bound `M`, and one cap affordability
hypothesis: the initial owner share of the sector investment
cap is below goods endowments at both legs. Compatibility of
the depreciation operators is not assumed and not used here,
because sector investment itself, not the required investment
for the primitive stock path, is charged to initial owners,
and sector output itself, not the definitional dividend
`F k stock`, is paid in kind through the alpha strips. The
primitive stock path, `F`, `reqRoot` and `reqMid` of the
household economy play no role in this round.

At a price vector on the extended commodity simplex and a
capped feasible sector tuple for every sector, household
wealth is the value of the joint endowment: root and
intermediate goods endowments less the initial owner share
`theta i k` of sector investment at the corresponding leg,
plus initial holdings `theta i k` of both strips. Investment
is therefore charged once, to initial owners, in proportion
to initial holdings. Household demand is
`demandWithDividends` with dividend bundles equal to sector
intermediate and leaf output, so output is paid in kind once
through alpha holdings multiplying sector output, the
bilinear term of the earlier rounds. Sector choice is
`sectorBestResponseSet` at the root and intermediate prices
extracted from the simplex price and at the supplied leaf
prices. Excess demand is aggregate household demand less
aggregate joint endowment, componentwise root goods demand
plus sector root investment less root endowment, intermediate
goods demand plus sector intermediate investment less
intermediate endowment, and strip demand less one. The
Walras identity `jointExcess_walras` is exact: priced excess
demand equals aggregate household spending less aggregate
wealth, hence is nonpositive at budget feasible demand. The
correspondence on `jointDomain`, price adjustment toward
excess demand times sector best response times household
demand, has nonempty convex values inside the compact convex
nonempty domain and closed graph, composing
`SetValuedGND.priceAdjust_nonempty`,
`SetValuedGND.priceAdjust_convex`,
`sectorBestResponseSet_nonempty`,
`sectorBestResponseSet_convex`,
`sectorBestResponseSet_closedGraph`,
`demandWithDividends_nonempty`, `demandWithDividends_convex`
and `demandWithDividends_closedGraph` by name, and
`kakutani_fixed_point` gives the fixed point. Price
adjustment maximality with the Walras inequality then gives
excess demand nonpositive in every extended commodity: free
disposal clearing at both goods legs and both strips.

Limits, exactly. Household optimality is inside the box
`[0, M]` and the budget set only: that the box does not bind
is not proved, so optimality against unboxed budget bundles
is OPEN. Prices are on the simplex and may be zero: positive
root, intermediate and strip prices are not proved, budget
exhaustion is not proved, and exact clearing is not proved,
only free disposal inequalities. At zero root or intermediate
prices sector investment need not equal the required minima
for the chosen stocks, and that equality is not claimed.
Leaf prices are supplied, not derived, and leaf goods carry
no budget charge. There is no resale, no rebalancing, no
intermediate node budget and no Euler equation. Sector profit
is an accounting value at root, intermediate and supplied
leaf prices; its receiver is NOWHERE, and it is not paid to
households on top of output in kind, since that would double
count output. Cap affordability is a strong hypothesis on
the cap relative to endowments, stronger than affordability
of the required investment for a primitive stock path.

Leak table, R5.
* Sector root and intermediate investment: PAID once by
  initial owners through the wealth deduction in proportion
  to `theta`, and counted once in goods excess demand as a
  use of root and intermediate goods. The investment supplier
  as an agent is NOWHERE. The investment cost term inside
  `sectorProfit` is accounting only and is not a second
  charge: CANCELS against nothing, it is simply not paid
  again.
* Sector intermediate and leaf output: PAID in kind once to
  strip holders through alpha holdings multiplying sector
  output in `planWithDividends`. The output value terms
  inside `sectorProfit` are accounting only, output buyer
  NOWHERE, and are not also paid in goods or wealth.
* Strip purchases: PAID by buyers to selling households
  through the household budget, with initial holdings in
  wealth and aggregate strip demand at most one by free
  disposal clearing. Any unsold strip share and any free
  disposal goods slack have receiver NOWHERE.
* Sector profit receiver, leaf endowment budget charge,
  initial stock payment, terminal stock value, stock slack
  value, resale proceeds and issuance proceeds: NOWHERE, and
  none is claimed. No quantity is counted twice: wealth
  charges investment once, output is received in kind once,
  and profit is never added to wealth. -/

/-- Merged joint economy for the excess demand assembly:
household economy, sector technology, supplied nonnegative
leaf prices, household box bound, and cap affordability.
Cap affordability says the initial owner share of the sector
investment cap is below goods endowments at both legs; it is
what makes joint endowment strictly positive in every
extended commodity and wealth strictly positive at every
simplex price and capped feasible sector tuple. -/
structure JointEconomy (I K D L G : Type*) [Fintype I]
    [Fintype K] [Fintype D] [Fintype L] [Fintype G]
    [Nonempty D] [Nonempty L] where
  E : TreeEconomy I K D L G
  S : SectorTech K D L G
  pLeaf : D -> L -> G -> ℝ
  pLeaf_nonneg : ∀ d e g, 0 ≤ pLeaf d e g
  M : ℝ
  M_pos : 0 < M
  affordCap :
    (∀ i g, (∑ k, E.theta i k * S.cap k g)
        < E.omegaRoot i g)
      ∧ ∀ i d g, (∑ k, E.theta i k * S.cap k g)
          < E.omegaMid i d g

/-- Root goods prices extracted from an extended commodity
price vector. -/
def rootPrices (p : Commodity G D K -> ℝ) : G -> ℝ :=
  fun g => p (Sum.inl g)

/-- Intermediate goods prices extracted from an extended
commodity price vector. -/
def midPrices (p : Commodity G D K -> ℝ) : D -> G -> ℝ :=
  fun d g => p (Sum.inr (Sum.inl (d, g)))

/-- Sector intermediate output as the dividend bundle paid in
kind to root strip holders. -/
def sectorOutMid (z : K -> TreeTuple D L G) :
    K -> D -> G -> ℝ :=
  fun k d g => (z k).2.2.2.2.1 d g

/-- Sector leaf output as the dividend bundle paid in kind to
contingent strip holders. -/
def sectorOutLeaf (z : K -> TreeTuple D L G) :
    K -> D -> L -> G -> ℝ :=
  fun k d e g => (z k).2.2.2.2.2 d e g

/-- Joint endowment of a household economy at sector tuples
`z`: goods endowments less the initial owner share of sector
investment at the corresponding leg, plus initial holdings
of both strips. Investment is charged once here, to initial
owners. Stated for a bare household economy so the cap
affordability NEGATIVE can evaluate it where cap
affordability fails and no `JointEconomy` exists. -/
def jointEndowmentOf (E : TreeEconomy I K D L G)
    (z : K -> TreeTuple D L G) (i : I) :
    Commodity G D K -> ℝ :=
  fun s => match s with
    | Sum.inl g => E.omegaRoot i g
        - ∑ k, E.theta i k * (z k).2.2.1 g
    | Sum.inr (Sum.inl (d, g)) => E.omegaMid i d g
        - ∑ k, E.theta i k * (z k).2.2.2.1 d g
    | Sum.inr (Sum.inr (Sum.inl k)) => E.theta i k
    | Sum.inr (Sum.inr (Sum.inr (_d, k))) => E.theta i k

/-- Joint endowment in a merged joint economy. -/
def jointEndowment (J : JointEconomy I K D L G)
    (z : K -> TreeTuple D L G) (i : I) :
    Commodity G D K -> ℝ :=
  jointEndowmentOf J.E z i

/-- Household wealth at simplex prices and sector tuples: the
value of the joint endowment. No sector profit is added to
wealth, since output is already paid in kind through the
strips and adding profit would double count it. -/
def jointWealth (J : JointEconomy I K D L G)
    (p : Commodity G D K -> ℝ) (z : K -> TreeTuple D L G)
    (i : I) : ℝ :=
  MaximumTheorem.val p (jointEndowment J z i)

/-- Aggregate excess demand: aggregate household demand less
aggregate joint endowment. Component formulas are
`jointExcess_root`, `jointExcess_mid`, `jointExcess_strip0`
and `jointExcess_strip1`. -/
def jointExcess (J : JointEconomy I K D L G)
    (x : I -> Commodity G D K -> ℝ)
    (z : K -> TreeTuple D L G) : Commodity G D K -> ℝ :=
  (∑ i, x i) - ∑ i, jointEndowment J z i

theorem jointEndowment_pos (J : JointEconomy I K D L G)
    {z : K -> TreeTuple D L G}
    (hz : ∀ k, z k ∈ treeTupleSet J.S k) (i : I)
    (s : Commodity G D K) : 0 < jointEndowment J z i s := by
  cases s with
  | inl g =>
      show 0 < J.E.omegaRoot i g
        - ∑ k, J.E.theta i k * (z k).2.2.1 g
      have hsum : (∑ k, J.E.theta i k * (z k).2.2.1 g)
          ≤ ∑ k, J.E.theta i k * J.S.cap k g :=
        Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left
            ((mem_treeTupleSet.mp (hz k)).2.1 g)
            (J.E.theta_pos i k).le
      have h := J.affordCap.1 i g
      linarith
  | inr s =>
      cases s with
      | inl dg =>
          obtain ⟨d, g⟩ := dg
          show 0 < J.E.omegaMid i d g
            - ∑ k, J.E.theta i k * (z k).2.2.2.1 d g
          have hsum :
              (∑ k, J.E.theta i k * (z k).2.2.2.1 d g)
                ≤ ∑ k, J.E.theta i k * J.S.cap k g :=
            Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_left
                ((mem_treeTupleSet.mp (hz k)).2.2 d g)
                (J.E.theta_pos i k).le
          have h := J.affordCap.2 i d g
          linarith
      | inr s =>
          cases s with
          | inl k => exact J.E.theta_pos i k
          | inr dk =>
              obtain ⟨_d, k⟩ := dk
              exact J.E.theta_pos i k

theorem jointWealth_pos (J : JointEconomy I K D L G)
    {p : Commodity G D K -> ℝ}
    (hp : p ∈ GEOverlap.priceSimplex (Commodity G D K))
    {z : K -> TreeTuple D L G}
    (hz : ∀ k, z k ∈ treeTupleSet J.S k) (i : I) :
    0 < jointWealth J p z i := by
  obtain ⟨s0, hs0⟩ : ∃ s, 0 < p s := by
    by_contra h
    push Not at h
    have hsum : (∑ s, p s) ≤ 0 :=
      Finset.sum_nonpos fun s _ => h s
    rw [hp.2] at hsum
    norm_num at hsum
  unfold jointWealth MaximumTheorem.val
  refine Finset.sum_pos' (fun s _ =>
    mul_nonneg (hp.1 s) (jointEndowment_pos J hz i s).le)
    ⟨s0, Finset.mem_univ s0, ?_⟩
  exact mul_pos hs0 (jointEndowment_pos J hz i s0)

theorem jointExcess_root (J : JointEconomy I K D L G)
    (x : I -> Commodity G D K -> ℝ)
    (z : K -> TreeTuple D L G) (g : G) :
    jointExcess J x z (Sum.inl g)
      = (∑ i, x i (Sum.inl g))
        + (∑ k, (z k).2.2.1 g)
        - ∑ i, J.E.omegaRoot i g := by
  have hswap : (∑ i, ∑ k, J.E.theta i k * (z k).2.2.1 g)
      = ∑ k, (z k).2.2.1 g := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_mul, J.E.theta_sum k, one_mul]
  simp only [jointExcess, jointEndowment, jointEndowmentOf, Pi.sub_apply,
    Finset.sum_apply, Finset.sum_sub_distrib]
  rw [hswap]
  ring

theorem jointExcess_mid (J : JointEconomy I K D L G)
    (x : I -> Commodity G D K -> ℝ)
    (z : K -> TreeTuple D L G) (d : D) (g : G) :
    jointExcess J x z (Sum.inr (Sum.inl (d, g)))
      = (∑ i, x i (Sum.inr (Sum.inl (d, g))))
        + (∑ k, (z k).2.2.2.1 d g)
        - ∑ i, J.E.omegaMid i d g := by
  have hswap :
      (∑ i, ∑ k, J.E.theta i k * (z k).2.2.2.1 d g)
        = ∑ k, (z k).2.2.2.1 d g := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_mul, J.E.theta_sum k, one_mul]
  simp only [jointExcess, jointEndowment, jointEndowmentOf, Pi.sub_apply,
    Finset.sum_apply, Finset.sum_sub_distrib]
  rw [hswap]
  ring

theorem jointExcess_strip0 (J : JointEconomy I K D L G)
    (x : I -> Commodity G D K -> ℝ)
    (z : K -> TreeTuple D L G) (k : K) :
    jointExcess J x z (Sum.inr (Sum.inr (Sum.inl k)))
      = (∑ i, x i (Sum.inr (Sum.inr (Sum.inl k)))) - 1 := by
  simp only [jointExcess, jointEndowment, jointEndowmentOf, Pi.sub_apply,
    Finset.sum_apply]
  rw [J.E.theta_sum k]

theorem jointExcess_strip1 (J : JointEconomy I K D L G)
    (x : I -> Commodity G D K -> ℝ)
    (z : K -> TreeTuple D L G) (d : D) (k : K) :
    jointExcess J x z (Sum.inr (Sum.inr (Sum.inr (d, k))))
      = (∑ i, x i (Sum.inr (Sum.inr (Sum.inr (d, k))))) - 1 := by
  simp only [jointExcess, jointEndowment, jointEndowmentOf, Pi.sub_apply,
    Finset.sum_apply]
  rw [J.E.theta_sum k]

/-- Exact Walras identity for the assembled excess demand:
priced excess demand equals aggregate household spending less
aggregate wealth. Investment charged once through wealth and
counted once as a use of goods is what makes the identity
exact with no residual term. -/
theorem jointExcess_walras (J : JointEconomy I K D L G)
    (p : Commodity G D K -> ℝ)
    (x : I -> Commodity G D K -> ℝ)
    (z : K -> TreeTuple D L G) :
    (∑ s, p s * jointExcess J x z s)
      = ∑ i, (MaximumTheorem.val p (x i)
          - jointWealth J p z i) := by
  have hval : ∀ y : I -> Commodity G D K -> ℝ,
      (∑ s, p s * (∑ i, y i s))
        = ∑ i, MaximumTheorem.val p (y i) := by
    intro y
    unfold MaximumTheorem.val
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
  simp only [jointExcess, Pi.sub_apply, Finset.sum_apply,
    mul_sub, Finset.sum_sub_distrib]
  rw [hval x, hval (jointEndowment J z)]
  simp only [jointWealth]

/-- Joint Kakutani domain with household bundles included:
simplex prices, capped feasible sector tuples, and boxed
household bundles. This extends `jointKakutaniDomain` by the
household factor that demand values live in. -/
abbrev jointDomain (J : JointEconomy I K D L G) :
    Set ((Commodity G D K -> ℝ) × (K -> TreeTuple D L G)
      × (I -> Commodity G D K -> ℝ)) :=
  GEOverlap.priceSimplex (Commodity G D K)
    ×ˢ (Set.pi Set.univ fun k => treeTupleSet J.S k)
    ×ˢ (Set.pi Set.univ fun _i =>
      Set.pi Set.univ fun _s => Set.Icc (0 : ℝ) J.M)

theorem jointDomain_compact_convex_nonempty
    (J : JointEconomy I K D L G) :
    IsCompact (jointDomain J) ∧ Convex ℝ (jointDomain J)
      ∧ (jointDomain J).Nonempty := by
  refine ⟨?_, ?_, ?_⟩
  · exact GEOverlap.priceSimplex_compact.prod
      ((isCompact_univ_pi fun k =>
        treeTupleSet_compact J.S k).prod
        (isCompact_univ_pi fun _i =>
          isCompact_univ_pi fun _s => isCompact_Icc))
  · exact GEOverlap.priceSimplex_convex.prod
      ((convex_pi fun k _ =>
        treeTupleSet_convex J.S k).prod
        (convex_pi fun _i _ =>
          convex_pi fun _s _ => convex_Icc (0 : ℝ) J.M))
  · exact Set.Nonempty.prod GEOverlap.priceSimplex_nonempty
      (Set.Nonempty.prod
        ⟨fun k => ((fun _ _ => 0), (fun _ _ _ => 0),
            (fun _ => 0), (fun _ _ => 0), (fun _ _ => 0),
            (fun _ _ _ => 0)),
          fun k _ => treeTupleSet_zero_mem J.S k⟩
        ⟨fun _i _s => 0, fun _i _ _s _ =>
          ⟨le_refl 0, J.M_pos.le⟩⟩)

/-- Household demand parameter at a joint domain point:
prices, sector output as dividend bundles, and joint wealth,
with wealth positivity from `jointWealth_pos`. -/
def jointDemandParam (J : JointEconomy I K D L G)
    (w : jointDomain J) (i : I) :
    {q : (Commodity G D K -> ℝ) × (K -> D -> G -> ℝ)
        × (K -> D -> L -> G -> ℝ) × ℝ // 0 < q.2.2.2} :=
  ⟨(w.1.1, sectorOutMid w.1.2.1, sectorOutLeaf w.1.2.1,
      jointWealth J w.1.1 w.1.2.1 i),
    jointWealth_pos J w.2.1
      (fun k => w.2.2.1 k (Set.mem_univ k)) i⟩

/-- Assembled joint correspondence: price adjustment toward
excess demand, sector best response at extracted root and
intermediate prices and supplied leaf prices, and household
demand with sector output as dividend bundles and joint
wealth. -/
abbrev jointCorrespondence (J : JointEconomy I K D L G)
    (w : jointDomain J) :
    Set ((Commodity G D K -> ℝ) × (K -> TreeTuple D L G)
      × (I -> Commodity G D K -> ℝ)) :=
  SetValuedGND.priceAdjust
      (jointExcess J w.1.2.2 w.1.2.1)
    ×ˢ (Set.pi Set.univ fun k =>
      sectorBestResponseSet J.S k J.pLeaf
        (rootPrices w.1.1, midPrices w.1.1))
    ×ˢ (Set.pi Set.univ fun i =>
      demandWithDividends J.E i J.M (jointDemandParam J w i))

theorem jointCorrespondence_values
    (J : JointEconomy I K D L G) (w : jointDomain J) :
    jointCorrespondence J w ⊆ jointDomain J
      ∧ Convex ℝ (jointCorrespondence J w)
      ∧ (jointCorrespondence J w).Nonempty := by
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    refine ⟨hy.1.1, fun k _ => ?_, fun i _ s _ => ?_⟩
    · exact ((mem_sectorBestResponseSet J.S k J.pLeaf
        (rootPrices w.1.1, midPrices w.1.1) (y.2.1 k)).mp
        (hy.2.1 k (Set.mem_univ k))).1
    · have hmem := (mem_demandWithDividends J.E i J.M
        (jointDemandParam J w i) (y.2.2 i)).mp
        (hy.2.2 i (Set.mem_univ i))
      exact hmem.1.1 s
  · exact (SetValuedGND.priceAdjust_convex _).prod
      ((convex_pi fun k _ =>
        sectorBestResponseSet_convex J.S k J.pLeaf _).prod
        (convex_pi fun i _ =>
          demandWithDividends_convex J.E i J.M _))
  · exact (SetValuedGND.priceAdjust_nonempty _).prod
      ((Set.univ_pi_nonempty_iff.mpr fun k =>
        sectorBestResponseSet_nonempty J.S k J.pLeaf _).prod
        (Set.univ_pi_nonempty_iff.mpr fun i =>
          demandWithDividends_nonempty J.E i J.M J.M_pos.le _))

theorem jointEndowment_continuous (J : JointEconomy I K D L G)
    (i : I) :
    Continuous fun z : K -> TreeTuple D L G =>
      jointEndowment J z i := by
  apply continuous_pi
  intro s
  cases s with
  | inl g =>
      show Continuous fun z : K -> TreeTuple D L G =>
        J.E.omegaRoot i g
          - ∑ k, J.E.theta i k * (z k).2.2.1 g
      exact continuous_const.sub
        (continuous_finsetSum _ fun k _ =>
          continuous_const.mul
            ((continuous_apply g).comp
              ((continuous_fst.comp
                (continuous_snd.comp continuous_snd)).comp
                (continuous_apply k))))
  | inr s =>
      cases s with
      | inl dg =>
          obtain ⟨d, g⟩ := dg
          show Continuous fun z : K -> TreeTuple D L G =>
            J.E.omegaMid i d g
              - ∑ k, J.E.theta i k * (z k).2.2.2.1 d g
          exact continuous_const.sub
            (continuous_finsetSum _ fun k _ =>
              continuous_const.mul
                ((continuous_apply g).comp
                  ((continuous_apply d).comp
                    ((continuous_fst.comp
                      (continuous_snd.comp
                        (continuous_snd.comp
                          continuous_snd))).comp
                      (continuous_apply k)))))
      | inr s =>
          cases s with
          | inl k => exact continuous_const
          | inr dk =>
              obtain ⟨_d, k⟩ := dk
              exact continuous_const

theorem jointWealth_continuous (J : JointEconomy I K D L G)
    (i : I) :
    Continuous
      fun pr : (Commodity G D K -> ℝ)
          × (K -> TreeTuple D L G) =>
        jointWealth J pr.1 pr.2 i :=
  MaximumTheorem.val_continuous_pair.comp
    (continuous_fst.prodMk
      ((jointEndowment_continuous J i).comp continuous_snd))

theorem jointExcess_continuous (J : JointEconomy I K D L G) :
    Continuous
      fun pr : (I -> Commodity G D K -> ℝ)
          × (K -> TreeTuple D L G) =>
        jointExcess J pr.1 pr.2 := by
  apply continuous_pi
  intro s
  show Continuous
    fun pr : (I -> Commodity G D K -> ℝ)
        × (K -> TreeTuple D L G) =>
      jointExcess J pr.1 pr.2 s
  simp only [jointExcess, Pi.sub_apply, Finset.sum_apply]
  exact (continuous_finsetSum _ fun i _ =>
      (continuous_apply s).comp
        ((continuous_apply i).comp continuous_fst)).sub
    (continuous_finsetSum _ fun i _ =>
      (continuous_apply s).comp
        ((jointEndowment_continuous J i).comp continuous_snd))

instance : TopologicalSpace (Commodity G D K -> ℝ) :=
  Pi.topologicalSpace

instance : TopologicalSpace (TreeTuple D L G) :=
  instTopologicalSpaceProd

instance : TopologicalSpace (K -> TreeTuple D L G) :=
  Pi.topologicalSpace

instance : TopologicalSpace (I -> Commodity G D K -> ℝ) :=
  Pi.topologicalSpace

instance : TopologicalSpace
    ((Commodity G D K -> ℝ) × (K -> TreeTuple D L G)
      × (I -> Commodity G D K -> ℝ)) :=
  instTopologicalSpaceProd

instance (J : JointEconomy I K D L G) :
    TopologicalSpace (jointDomain J) :=
  instTopologicalSpaceSubtype

instance (J : JointEconomy I K D L G) :
    TopologicalSpace (jointDomain J
      × ((Commodity G D K -> ℝ) × (K -> TreeTuple D L G)
        × (I -> Commodity G D K -> ℝ))) :=
  instTopologicalSpaceProd

set_option maxHeartbeats 800000 in
theorem jointCorrespondence_closedGraph
    (J : JointEconomy I K D L G) :
    closedGraph (jointCorrespondence J) := by
  have hp : Continuous
      fun w : jointDomain J
          × ((Commodity G D K -> ℝ)
            × (K -> TreeTuple D L G)
            × (I -> Commodity G D K -> ℝ)) => w.1.1.1 :=
    continuous_fst.comp
      (continuous_subtype_val.comp continuous_fst)
  have hz : Continuous
      fun w : jointDomain J
          × ((Commodity G D K -> ℝ)
            × (K -> TreeTuple D L G)
            × (I -> Commodity G D K -> ℝ)) => w.1.1.2.1 :=
    continuous_fst.comp
      (continuous_snd.comp
        (continuous_subtype_val.comp continuous_fst))
  have hx : Continuous
      fun w : jointDomain J
          × ((Commodity G D K -> ℝ)
            × (K -> TreeTuple D L G)
            × (I -> Commodity G D K -> ℝ)) => w.1.1.2.2 :=
    continuous_snd.comp
      (continuous_snd.comp
        (continuous_subtype_val.comp continuous_fst))
  have hp' : Continuous
      fun w : jointDomain J
          × ((Commodity G D K -> ℝ)
            × (K -> TreeTuple D L G)
            × (I -> Commodity G D K -> ℝ)) => w.2.1 :=
    continuous_fst.comp continuous_snd
  have hexcess : Continuous
      fun w : jointDomain J
          × ((Commodity G D K -> ℝ)
            × (K -> TreeTuple D L G)
            × (I -> Commodity G D K -> ℝ)) =>
        jointExcess J w.1.1.2.2 w.1.1.2.1 :=
    (jointExcess_continuous J).comp (hx.prodMk hz)
  have hprice : IsClosed
      {w : jointDomain J
          × ((Commodity G D K -> ℝ)
            × (K -> TreeTuple D L G)
            × (I -> Commodity G D K -> ℝ)) |
        w.2.1 ∈ SetValuedGND.priceAdjust
          (jointExcess J w.1.1.2.2 w.1.1.2.1)} := by
    have heq : {w : jointDomain J
            × ((Commodity G D K -> ℝ)
              × (K -> TreeTuple D L G)
              × (I -> Commodity G D K -> ℝ)) |
          w.2.1 ∈ SetValuedGND.priceAdjust
            (jointExcess J w.1.1.2.2 w.1.1.2.1)}
        = {w : jointDomain J
              × ((Commodity G D K -> ℝ)
                × (K -> TreeTuple D L G)
                × (I -> Commodity G D K -> ℝ)) |
            w.2.1 ∈ GEOverlap.priceSimplex
              (Commodity G D K)}
          ∩ {w : jointDomain J
                × ((Commodity G D K -> ℝ)
                  × (K -> TreeTuple D L G)
                  × (I -> Commodity G D K -> ℝ)) |
              ∀ q' ∈ GEOverlap.priceSimplex
                  (Commodity G D K),
                (∑ s, q' s
                    * jointExcess J w.1.1.2.2 w.1.1.2.1 s)
                  ≤ ∑ s, w.2.1 s
                      * jointExcess J w.1.1.2.2
                          w.1.1.2.1 s} := by
      ext w
      exact Iff.rfl
    rw [heq]
    refine IsClosed.inter
      (GEOverlap.priceSimplex_compact.isClosed.preimage hp')
      ?_
    have hrw : {w : jointDomain J
            × ((Commodity G D K -> ℝ)
              × (K -> TreeTuple D L G)
              × (I -> Commodity G D K -> ℝ)) |
          ∀ q' ∈ GEOverlap.priceSimplex (Commodity G D K),
            (∑ s, q' s
                * jointExcess J w.1.1.2.2 w.1.1.2.1 s)
              ≤ ∑ s, w.2.1 s
                  * jointExcess J w.1.1.2.2 w.1.1.2.1 s}
        = ⋂ q', ⋂ (_ : q' ∈ GEOverlap.priceSimplex
              (Commodity G D K)),
            {w : jointDomain J
                × ((Commodity G D K -> ℝ)
                  × (K -> TreeTuple D L G)
                  × (I -> Commodity G D K -> ℝ)) |
              (∑ s, q' s
                  * jointExcess J w.1.1.2.2 w.1.1.2.1 s)
                ≤ ∑ s, w.2.1 s
                    * jointExcess J w.1.1.2.2 w.1.1.2.1 s} := by
      ext w
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rw [hrw]
    refine isClosed_iInter fun q' =>
      isClosed_iInter fun _ => isClosed_le ?_ ?_
    · exact continuous_finsetSum _ fun s _ =>
        continuous_const.mul
          ((continuous_apply s).comp hexcess)
    · exact continuous_finsetSum _ fun s _ =>
        ((continuous_apply s).comp hp').mul
          ((continuous_apply s).comp hexcess)
  have hsector : ∀ k, IsClosed
      {w : jointDomain J
          × ((Commodity G D K -> ℝ)
            × (K -> TreeTuple D L G)
            × (I -> Commodity G D K -> ℝ)) |
        w.2.2.1 k ∈ sectorBestResponseSet J.S k J.pLeaf
          (rootPrices w.1.1.1, midPrices w.1.1.1)} := by
    intro k
    have hroot : Continuous
        fun w : jointDomain J
            × ((Commodity G D K -> ℝ)
              × (K -> TreeTuple D L G)
              × (I -> Commodity G D K -> ℝ)) =>
          rootPrices w.1.1.1 :=
      continuous_pi fun g =>
        (continuous_apply (Sum.inl g)).comp hp
    have hmid : Continuous
        fun w : jointDomain J
            × ((Commodity G D K -> ℝ)
              × (K -> TreeTuple D L G)
              × (I -> Commodity G D K -> ℝ)) =>
          midPrices w.1.1.1 :=
      continuous_pi fun d => continuous_pi fun g =>
        (continuous_apply (Sum.inr (Sum.inl (d, g)))).comp hp
    have hz' : Continuous
        fun w : jointDomain J
            × ((Commodity G D K -> ℝ)
              × (K -> TreeTuple D L G)
              × (I -> Commodity G D K -> ℝ)) =>
          w.2.2.1 k :=
      (continuous_apply k).comp
        (continuous_fst.comp
          (continuous_snd.comp continuous_snd))
    exact (sectorBestResponseSet_closedGraph J.S k
      J.pLeaf).preimage
      ((hroot.prodMk hmid).prodMk hz')
  have hdemand : ∀ i, IsClosed
      {w : jointDomain J
          × ((Commodity G D K -> ℝ)
            × (K -> TreeTuple D L G)
            × (I -> Commodity G D K -> ℝ)) |
        w.2.2.2 i ∈ demandWithDividends J.E i J.M
          (jointDemandParam J w.1 i)} := by
    intro i
    have houtMid : Continuous
        fun w : jointDomain J
            × ((Commodity G D K -> ℝ)
              × (K -> TreeTuple D L G)
              × (I -> Commodity G D K -> ℝ)) =>
          sectorOutMid w.1.1.2.1 := by
      apply continuous_pi
      intro k
      apply continuous_pi
      intro d
      apply continuous_pi
      intro g
      show Continuous
        fun w : jointDomain J
            × ((Commodity G D K -> ℝ)
              × (K -> TreeTuple D L G)
              × (I -> Commodity G D K -> ℝ)) =>
          (w.1.1.2.1 k).2.2.2.2.1 d g
      exact (continuous_apply g).comp
        ((continuous_apply d).comp
          ((continuous_fst.comp
            (continuous_snd.comp
              (continuous_snd.comp
                (continuous_snd.comp
                  continuous_snd)))).comp
            ((continuous_apply k).comp hz)))
    have houtLeaf : Continuous
        fun w : jointDomain J
            × ((Commodity G D K -> ℝ)
              × (K -> TreeTuple D L G)
              × (I -> Commodity G D K -> ℝ)) =>
          sectorOutLeaf w.1.1.2.1 := by
      apply continuous_pi
      intro k
      apply continuous_pi
      intro d
      apply continuous_pi
      intro e
      apply continuous_pi
      intro g
      show Continuous
        fun w : jointDomain J
            × ((Commodity G D K -> ℝ)
              × (K -> TreeTuple D L G)
              × (I -> Commodity G D K -> ℝ)) =>
          (w.1.1.2.1 k).2.2.2.2.2 d e g
      exact (continuous_apply g).comp
        ((continuous_apply e).comp
          ((continuous_apply d).comp
            ((continuous_snd.comp
              (continuous_snd.comp
                (continuous_snd.comp
                  (continuous_snd.comp
                    continuous_snd)))).comp
              ((continuous_apply k).comp hz))))
    have hwealth : Continuous
        fun w : jointDomain J
            × ((Commodity G D K -> ℝ)
              × (K -> TreeTuple D L G)
              × (I -> Commodity G D K -> ℝ)) =>
          jointWealth J w.1.1.1 w.1.1.2.1 i :=
      (jointWealth_continuous J i).comp (hp.prodMk hz)
    have hparam : Continuous
        fun w : jointDomain J
            × ((Commodity G D K -> ℝ)
              × (K -> TreeTuple D L G)
              × (I -> Commodity G D K -> ℝ)) =>
          jointDemandParam J w.1 i := by
      show Continuous
        fun w : jointDomain J
            × ((Commodity G D K -> ℝ)
              × (K -> TreeTuple D L G)
              × (I -> Commodity G D K -> ℝ)) =>
          (⟨(w.1.1.1, sectorOutMid w.1.1.2.1,
              sectorOutLeaf w.1.1.2.1,
              jointWealth J w.1.1.1 w.1.1.2.1 i),
            jointWealth_pos J w.1.2.1
              (fun k => w.1.2.2.1 k (Set.mem_univ k)) i⟩ :
            {q : (Commodity G D K -> ℝ)
                × (K -> D -> G -> ℝ)
                × (K -> D -> L -> G -> ℝ) × ℝ //
              0 < q.2.2.2})
      exact Continuous.subtype_mk
        (hp.prodMk (houtMid.prodMk
          (houtLeaf.prodMk hwealth)))
        (fun w => jointWealth_pos J w.1.2.1
          (fun k => w.1.2.2.1 k (Set.mem_univ k)) i)
    have hx' : Continuous
        fun w : jointDomain J
            × ((Commodity G D K -> ℝ)
              × (K -> TreeTuple D L G)
              × (I -> Commodity G D K -> ℝ)) =>
          w.2.2.2 i :=
      (continuous_apply i).comp
        (continuous_snd.comp
          (continuous_snd.comp continuous_snd))
    exact (demandWithDividends_closedGraph J.E i
      J.M).preimage (hparam.prodMk hx')
  show IsClosed
    {w : jointDomain J
        × ((Commodity G D K -> ℝ)
          × (K -> TreeTuple D L G)
          × (I -> Commodity G D K -> ℝ)) |
      w.2 ∈ jointCorrespondence J w.1}
  have heq : {w : jointDomain J
          × ((Commodity G D K -> ℝ)
            × (K -> TreeTuple D L G)
            × (I -> Commodity G D K -> ℝ)) |
        w.2 ∈ jointCorrespondence J w.1}
      = {w : jointDomain J
            × ((Commodity G D K -> ℝ)
              × (K -> TreeTuple D L G)
              × (I -> Commodity G D K -> ℝ)) |
          w.2.1 ∈ SetValuedGND.priceAdjust
            (jointExcess J w.1.1.2.2 w.1.1.2.1)}
        ∩ ((⋂ k, {w : jointDomain J
              × ((Commodity G D K -> ℝ)
                × (K -> TreeTuple D L G)
                × (I -> Commodity G D K -> ℝ)) |
            w.2.2.1 k ∈ sectorBestResponseSet J.S k J.pLeaf
              (rootPrices w.1.1.1, midPrices w.1.1.1)})
          ∩ ⋂ i, {w : jointDomain J
              × ((Commodity G D K -> ℝ)
                × (K -> TreeTuple D L G)
                × (I -> Commodity G D K -> ℝ)) |
            w.2.2.2 i ∈ demandWithDividends J.E i J.M
              (jointDemandParam J w.1 i)}) := by
    ext w
    simp only [jointCorrespondence, Set.mem_prod, Set.mem_pi,
      Set.mem_univ, forall_true_left, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  exact hprice.inter
    ((isClosed_iInter hsector).inter
      (isClosed_iInter hdemand))

instance : NormedAddCommGroup (Commodity G D K -> ℝ) :=
  Pi.normedAddCommGroup

instance : NormedSpace ℝ (Commodity G D K -> ℝ) :=
  Pi.normedSpace

instance : NormedAddCommGroup (TreeTuple D L G) :=
  Prod.normedAddCommGroup

instance : NormedSpace ℝ (TreeTuple D L G) :=
  Prod.normedSpace

instance : NormedAddCommGroup (K -> TreeTuple D L G) :=
  Pi.normedAddCommGroup

instance : NormedSpace ℝ (K -> TreeTuple D L G) :=
  Pi.normedSpace

instance : NormedAddCommGroup
    (I -> Commodity G D K -> ℝ) :=
  Pi.normedAddCommGroup

instance : NormedSpace ℝ (I -> Commodity G D K -> ℝ) :=
  Pi.normedSpace

instance : NormedAddCommGroup
    ((Commodity G D K -> ℝ) × (K -> TreeTuple D L G)
      × (I -> Commodity G D K -> ℝ)) :=
  Prod.normedAddCommGroup

instance : NormedSpace ℝ
    ((Commodity G D K -> ℝ) × (K -> TreeTuple D L G)
      × (I -> Commodity G D K -> ℝ)) :=
  Prod.normedSpace

set_option synthInstance.maxHeartbeats 400000 in
instance : Module.Finite ℝ (Commodity G D K -> ℝ) :=
  inferInstance

set_option synthInstance.maxHeartbeats 400000 in
instance : Module.Finite ℝ (TreeTuple D L G) :=
  inferInstance

set_option synthInstance.maxHeartbeats 400000 in
instance : Module.Finite ℝ (K -> TreeTuple D L G) :=
  inferInstance

set_option synthInstance.maxHeartbeats 400000 in
instance : Module.Finite ℝ (I -> Commodity G D K -> ℝ) :=
  inferInstance

set_option synthInstance.maxHeartbeats 400000 in
instance : FiniteDimensional ℝ
    ((Commodity G D K -> ℝ) × (K -> TreeTuple D L G)
      × (I -> Commodity G D K -> ℝ)) :=
  inferInstance

/-- Fixed point of the assembled joint correspondence,
composing `kakutani_fixed_point` by name with
`jointDomain_compact_convex_nonempty`,
`jointCorrespondence_closedGraph` and
`jointCorrespondence_values`. -/
theorem jointCorrespondence_fixed_point
    (J : JointEconomy I K D L G) :
    ∃ w : jointDomain J,
      w.1 ∈ jointCorrespondence J w := by
  obtain ⟨hcompact, hconvex, hnonempty⟩ :=
    jointDomain_compact_convex_nonempty J
  exact kakutani_fixed_point (jointDomain J)
    hconvex hcompact hnonempty (jointCorrespondence J)
    (jointCorrespondence_closedGraph J)
    (jointCorrespondence_values J)

set_option maxHeartbeats 800000 in
/-- R5 headline, PROVED as stated and PARTIAL as a full joint
equilibrium. There are simplex prices, capped feasible sector
tuples and boxed household bundles such that every sector
tuple maximises sector profit at the extracted root and
intermediate prices and supplied leaf prices with nonnegative
profit, every household bundle is optimal in its box and
budget set for the plan with sector output paid in kind
through the strips at joint wealth with investment charged
once to initial owners, wealth is strictly positive, the
exact Walras identity holds with priced excess demand
nonpositive, excess demand is nonpositive in every extended
commodity, root and intermediate goods clear with free
disposal after sector investment, both strips clear with
free disposal, and aggregate intermediate and leaf plan
consumption are at most goods available after investment
plus sector output, respectively leaf endowment plus sector
leaf output. Prices may be zero, the box may bind, budget
exhaustion and exact clearing are not claimed, leaf prices
are supplied, and sector profit receiver is NOWHERE. -/
theorem joint_excess_demand_equilibrium_exists
    (J : JointEconomy I K D L G) :
    ∃ (p : Commodity G D K -> ℝ)
      (z : K -> TreeTuple D L G)
      (x : I -> Commodity G D K -> ℝ),
      p ∈ GEOverlap.priceSimplex (Commodity G D K) ∧
      (∀ k, z k ∈ treeTupleSet J.S k ∧
        (∀ z' : TreeTuple D L G,
          z' ∈ treeTupleSet J.S k ->
          sectorProfit (rootPrices p) (midPrices p) J.pLeaf z'
            ≤ sectorProfit (rootPrices p) (midPrices p)
                J.pLeaf (z k)) ∧
        0 ≤ sectorProfit (rootPrices p) (midPrices p)
            J.pLeaf (z k)) ∧
      (∀ i, 0 < jointWealth J p z i ∧
        x i ∈ budgetWithDividends J.M p
            (jointWealth J p z i) ∧
        ∀ x' : Commodity G D K -> ℝ,
          x' ∈ budgetWithDividends J.M p
              (jointWealth J p z i) ->
          J.E.U i (planWithDividends J.E i
              (sectorOutMid z) (sectorOutLeaf z) x')
            ≤ J.E.U i (planWithDividends J.E i
                (sectorOutMid z) (sectorOutLeaf z) (x i))) ∧
      (∀ s, jointExcess J x z s ≤ 0) ∧
      ((∑ s, p s * jointExcess J x z s)
          = ∑ i, (MaximumTheorem.val p (x i)
              - jointWealth J p z i)
        ∧ (∑ s, p s * jointExcess J x z s) ≤ 0) ∧
      (∀ g, (∑ i, x i (Sum.inl g))
          + ∑ k, (z k).2.2.1 g
        ≤ ∑ i, J.E.omegaRoot i g) ∧
      (∀ d g, (∑ i, x i (Sum.inr (Sum.inl (d, g))))
          + ∑ k, (z k).2.2.2.1 d g
        ≤ ∑ i, J.E.omegaMid i d g) ∧
      (∀ k, (∑ i, x i (Sum.inr (Sum.inr (Sum.inl k))))
        ≤ 1) ∧
      (∀ d k, (∑ i, x i
          (Sum.inr (Sum.inr (Sum.inr (d, k))))) ≤ 1) ∧
      (∀ d g, (∑ i, planWithDividends J.E i
            (sectorOutMid z) (sectorOutLeaf z) (x i)
            (Sum.inr (Sum.inl d)) g)
        ≤ ((∑ i, J.E.omegaMid i d g)
            - ∑ k, (z k).2.2.2.1 d g)
          + ∑ k, sectorOutMid z k d g) ∧
      (∀ d e g, (∑ i, planWithDividends J.E i
            (sectorOutMid z) (sectorOutLeaf z) (x i)
            (Sum.inr (Sum.inr (d, e))) g)
        ≤ (∑ i, J.E.endowLeaf i d e g)
          + ∑ k, sectorOutLeaf z k d e g) := by
  obtain ⟨w, hw⟩ := jointCorrespondence_fixed_point J
  have hsector : ∀ k, w.1.2.1 k ∈ treeTupleSet J.S k ∧
      (∀ z' : TreeTuple D L G,
        z' ∈ treeTupleSet J.S k ->
        sectorProfit (rootPrices w.1.1) (midPrices w.1.1)
            J.pLeaf z'
          ≤ sectorProfit (rootPrices w.1.1)
              (midPrices w.1.1) J.pLeaf (w.1.2.1 k)) ∧
      0 ≤ sectorProfit (rootPrices w.1.1) (midPrices w.1.1)
          J.pLeaf (w.1.2.1 k) := by
    intro k
    have hmem := (mem_sectorBestResponseSet J.S k J.pLeaf
      (rootPrices w.1.1, midPrices w.1.1) (w.1.2.1 k)).mp
      (hw.2.1 k (Set.mem_univ k))
    refine ⟨hmem.1, hmem.2, ?_⟩
    have hzero := hmem.2
      ((fun _ _ => 0), (fun _ _ _ => 0), (fun _ => 0),
        (fun _ _ => 0), (fun _ _ => 0), (fun _ _ _ => 0))
      (treeTupleSet_zero_mem J.S k)
    have hprofit0 : sectorProfit (rootPrices w.1.1)
        (midPrices w.1.1) J.pLeaf
        (((fun _ _ => 0), (fun _ _ _ => 0), (fun _ => 0),
          (fun _ _ => 0), (fun _ _ => 0),
          (fun _ _ _ => 0)) : TreeTuple D L G) = 0 := by
      simp [sectorProfit]
    rw [hprofit0] at hzero
    exact hzero
  have hhouse : ∀ i, 0 < jointWealth J w.1.1 w.1.2.1 i ∧
      w.1.2.2 i ∈ budgetWithDividends J.M w.1.1
          (jointWealth J w.1.1 w.1.2.1 i) ∧
      ∀ x' : Commodity G D K -> ℝ,
        x' ∈ budgetWithDividends J.M w.1.1
            (jointWealth J w.1.1 w.1.2.1 i) ->
        J.E.U i (planWithDividends J.E i
            (sectorOutMid w.1.2.1) (sectorOutLeaf w.1.2.1) x')
          ≤ J.E.U i (planWithDividends J.E i
              (sectorOutMid w.1.2.1) (sectorOutLeaf w.1.2.1)
              (w.1.2.2 i)) := by
    intro i
    have hmem := (mem_demandWithDividends J.E i J.M
      (jointDemandParam J w i) (w.1.2.2 i)).mp
      (hw.2.2 i (Set.mem_univ i))
    exact ⟨jointWealth_pos J w.2.1
      (fun k => w.2.2.1 k (Set.mem_univ k)) i, hmem.1,
      hmem.2⟩
  have hwal : (∑ s, w.1.1 s
      * jointExcess J w.1.2.2 w.1.2.1 s) ≤ 0 := by
    rw [jointExcess_walras]
    refine Finset.sum_nonpos fun i _ => ?_
    have h := (hhouse i).2.1.2
    linarith
  have hexcess : ∀ s, jointExcess J w.1.2.2 w.1.2.1 s
      ≤ 0 := by
    intro t
    classical
    set et : Commodity G D K -> ℝ :=
      fun s => if s = t then 1 else 0 with het_def
    have het : et ∈ GEOverlap.priceSimplex
        (Commodity G D K) := by
      refine ⟨fun s => ?_, ?_⟩
      · by_cases h : s = t <;> simp [het_def, h]
      · simp [het_def, Finset.sum_ite_eq']
    have hb := hw.1.2 et het
    have hetval : (∑ s, et s
        * jointExcess J w.1.2.2 w.1.2.1 s)
        = jointExcess J w.1.2.2 w.1.2.1 t := by
      simp only [het_def, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq']
      simp
    rw [hetval] at hb
    linarith
  have hstrip0 : ∀ k, (∑ i, w.1.2.2 i
      (Sum.inr (Sum.inr (Sum.inl k)))) ≤ 1 := by
    intro k
    have h := hexcess (Sum.inr (Sum.inr (Sum.inl k)))
    rw [jointExcess_strip0] at h
    linarith
  have hstrip1 : ∀ d k, (∑ i, w.1.2.2 i
      (Sum.inr (Sum.inr (Sum.inr (d, k))))) ≤ 1 := by
    intro d k
    have h := hexcess (Sum.inr (Sum.inr (Sum.inr (d, k))))
    rw [jointExcess_strip1] at h
    linarith
  refine ⟨w.1.1, w.1.2.1, w.1.2.2, w.2.1, hsector, hhouse,
    hexcess,
    ⟨jointExcess_walras J w.1.1 w.1.2.2 w.1.2.1, hwal⟩,
    ?_, ?_, hstrip0, hstrip1, ?_, ?_⟩
  · intro g
    have h := hexcess (Sum.inl g)
    rw [jointExcess_root] at h
    linarith
  · intro d g
    have h := hexcess (Sum.inr (Sum.inl (d, g)))
    rw [jointExcess_mid] at h
    linarith
  · intro d g
    have hplan : (∑ i, planWithDividends J.E i
          (sectorOutMid w.1.2.1) (sectorOutLeaf w.1.2.1)
          (w.1.2.2 i) (Sum.inr (Sum.inl d)) g)
        = (∑ i, w.1.2.2 i (Sum.inr (Sum.inl (d, g))))
          + ∑ k, (∑ i, w.1.2.2 i
              (Sum.inr (Sum.inr (Sum.inl k))))
            * sectorOutMid w.1.2.1 k d g := by
      have h0 : (∑ i, planWithDividends J.E i
            (sectorOutMid w.1.2.1) (sectorOutLeaf w.1.2.1)
            (w.1.2.2 i) (Sum.inr (Sum.inl d)) g)
          = ∑ i, (w.1.2.2 i (Sum.inr (Sum.inl (d, g)))
              + ∑ k, w.1.2.2 i
                  (Sum.inr (Sum.inr (Sum.inl k)))
                * sectorOutMid w.1.2.1 k d g) :=
        Finset.sum_congr rfl fun i _ => rfl
      rw [h0, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact (Finset.sum_mul _ _ _).symm
    have hout : ∀ k, 0 ≤ sectorOutMid w.1.2.1 k d g := by
      intro k
      have hfeas := (mem_treeTupleSet.mp
        (hsector k).1).1
      exact J.S.Φ_nonneg k _ _ _ (hfeas.2.2.2.2.1 d) g
    have hbound : (∑ k, (∑ i, w.1.2.2 i
          (Sum.inr (Sum.inr (Sum.inl k))))
        * sectorOutMid w.1.2.1 k d g)
        ≤ ∑ k, sectorOutMid w.1.2.1 k d g :=
      Finset.sum_le_sum fun k _ =>
        mul_le_of_le_one_left (hout k) (hstrip0 k)
    have hgoods := hexcess (Sum.inr (Sum.inl (d, g)))
    rw [jointExcess_mid] at hgoods
    rw [hplan]
    linarith
  · intro d e g
    have hplan : (∑ i, planWithDividends J.E i
          (sectorOutMid w.1.2.1) (sectorOutLeaf w.1.2.1)
          (w.1.2.2 i) (Sum.inr (Sum.inr (d, e))) g)
        = (∑ i, J.E.endowLeaf i d e g)
          + ∑ k, (∑ i, w.1.2.2 i
              (Sum.inr (Sum.inr (Sum.inr (d, k)))))
            * sectorOutLeaf w.1.2.1 k d e g := by
      have h0 : (∑ i, planWithDividends J.E i
            (sectorOutMid w.1.2.1) (sectorOutLeaf w.1.2.1)
            (w.1.2.2 i) (Sum.inr (Sum.inr (d, e))) g)
          = ∑ i, (J.E.endowLeaf i d e g
              + ∑ k, w.1.2.2 i
                  (Sum.inr (Sum.inr (Sum.inr (d, k))))
                * sectorOutLeaf w.1.2.1 k d e g) :=
        Finset.sum_congr rfl fun i _ => rfl
      rw [h0, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact (Finset.sum_mul _ _ _).symm
    have hout : ∀ k, 0 ≤ sectorOutLeaf w.1.2.1 k d e g := by
      intro k
      have hfeas := (mem_treeTupleSet.mp
        (hsector k).1).1
      exact J.S.Φ_nonneg k _ _ _ (hfeas.2.2.2.2.2.1 d e) g
    have hbound : (∑ k, (∑ i, w.1.2.2 i
          (Sum.inr (Sum.inr (Sum.inr (d, k)))))
        * sectorOutLeaf w.1.2.1 k d e g)
        ≤ ∑ k, sectorOutLeaf w.1.2.1 k d e g :=
      Finset.sum_le_sum fun k _ =>
        mul_le_of_le_one_left (hout k) (hstrip1 d k)
    rw [hplan]
    linarith

/-- Witness merged joint economy: `witnessEconomy` and
`jointWitnessTech`, unit supplied leaf prices, box bound
`10`, and cap affordability since initial holdings are one
half, the cap is one and goods endowments are one. -/
def jointWitnessEconomy :
    JointEconomy (Fin 2) Unit Bool Bool Unit where
  E := witnessEconomy
  S := jointWitnessTech
  pLeaf := fun _ _ _ => 1
  pLeaf_nonneg := fun _ _ _ => zero_le_one
  M := 10
  M_pos := by norm_num
  affordCap := by
    constructor
    · intro i g
      norm_num [witnessEconomy, jointWitnessTech,
        sectorWitnessTech]
    · intro i d g
      norm_num [witnessEconomy, jointWitnessTech,
        sectorWitnessTech]

/-- R5 witness, applying
`joint_excess_demand_equilibrium_exists` by name to
`jointWitnessEconomy` and retaining the conclusions with
witness numbers: simplex prices, sector feasibility and
profit maximality at unit supplied leaf prices, strictly
positive wealth, boxed budget optimality with sector output
paid in kind, excess demand nonpositive, root and
intermediate goods clearing with free disposal against
aggregate endowment `2`, strip clearing against one, box
bound `10`, cap `1`, initial holdings one half and unit
goods endowments. No price positivity, exact clearing or
box nonbinding is claimed in the witness. -/
theorem joint_witness_excess :
    ∃ (p : Commodity Unit Bool Unit -> ℝ)
      (z : Unit -> TreeTuple Bool Bool Unit)
      (x : Fin 2 -> Commodity Unit Bool Unit -> ℝ),
      p ∈ GEOverlap.priceSimplex (Commodity Unit Bool Unit) ∧
      (∀ k, z k ∈ treeTupleSet jointWitnessTech k ∧
        ∀ z' : TreeTuple Bool Bool Unit,
          z' ∈ treeTupleSet jointWitnessTech k ->
          sectorProfit (rootPrices p) (midPrices p)
              (fun _ _ _ => 1) z'
            ≤ sectorProfit (rootPrices p) (midPrices p)
                (fun _ _ _ => 1) (z k)) ∧
      (∀ i, 0 < jointWealth jointWitnessEconomy p z i ∧
        x i ∈ budgetWithDividends 10 p
            (jointWealth jointWitnessEconomy p z i) ∧
        ∀ x' : Commodity Unit Bool Unit -> ℝ,
          x' ∈ budgetWithDividends 10 p
              (jointWealth jointWitnessEconomy p z i) ->
          witnessEconomy.U i (planWithDividends
              witnessEconomy i (sectorOutMid z)
              (sectorOutLeaf z) x')
            ≤ witnessEconomy.U i (planWithDividends
                witnessEconomy i (sectorOutMid z)
                (sectorOutLeaf z) (x i))) ∧
      (∀ s, jointExcess jointWitnessEconomy x z s ≤ 0) ∧
      (∀ g, (∑ i, x i (Sum.inl g))
          + ∑ k, (z k).2.2.1 g ≤ 2) ∧
      (∀ d g, (∑ i, x i (Sum.inr (Sum.inl (d, g))))
          + ∑ k, (z k).2.2.2.1 d g ≤ 2) ∧
      (∀ k, (∑ i, x i (Sum.inr (Sum.inr (Sum.inl k))))
        ≤ 1) ∧
      jointWitnessEconomy.M = 10 ∧
      (∀ k g, jointWitnessTech.cap k g = 1) ∧
      (∀ i k, witnessEconomy.theta i k = 1 / 2) ∧
      (∀ i g, witnessEconomy.omegaRoot i g = 1) := by
  obtain ⟨p, z, x, hp, hsector, hhouse, hexcess, _hwal,
    hroot, hmid, hstrip0, _hstrip1, _haggMid,
    _haggLeaf⟩ :=
    joint_excess_demand_equilibrium_exists
      jointWitnessEconomy
  refine ⟨p, z, x, hp,
    fun k => ⟨(hsector k).1, (hsector k).2.1⟩, hhouse,
    hexcess, ?_, ?_, hstrip0, rfl, fun k g => rfl,
    fun i k => rfl, fun i g => rfl⟩
  · intro g
    have h := hroot g
    simpa [jointWitnessEconomy, witnessEconomy] using h
  · intro d g
    have h := hmid d g
    simpa [jointWitnessEconomy, witnessEconomy] using h

/-- Sector technology for the cap affordability NEGATIVE:
`jointWitnessTech` with cap raised from one to four, every
other field unchanged. -/
def jointCapNegativeTech : SectorTech Unit Bool Bool Unit :=
  { jointWitnessTech with
    cap := fun _ _ => 4
    cap_nonneg := fun _ _ => by norm_num }

/-- NEGATIVE, exactly one named hypothesis dropped: cap
affordability. The household economy, supplied unit leaf
prices and box bound `10` are retained, the sector
technology differs from `jointWitnessTech` only in cap
four in place of one, and the tuple with zero stocks, zero
outputs and investment four at both legs is capped feasible.
Cap affordability fails, since initial holdings one half
times cap four is two, above unit root endowment, and the
joint endowment root component is `-1`, so the endowment
positivity conclusion of `jointEndowment_pos`, and with it
wealth positivity at every simplex price and the demand
parameter subtype, cannot be derived without cap
affordability. Scope: this does not show that no joint
equilibrium exists without cap affordability, only that
this assembly route breaks there. -/
theorem joint_affordCap_NEGATIVE :
    ∃ z : TreeTuple Bool Bool Unit,
      z ∈ treeTupleSet jointCapNegativeTech () ∧
      (∀ (_d : Bool) (_e : Bool) (_g : Unit),
        0 ≤ (1 : ℝ)) ∧ (0 : ℝ) < 10 ∧
      z.2.2.1 () = 4 ∧ (∀ d, z.2.2.2.1 d () = 4) ∧
      ¬ ((∑ k, witnessEconomy.theta 0 k
            * jointCapNegativeTech.cap k ())
          < witnessEconomy.omegaRoot 0 ()) ∧
      jointEndowmentOf witnessEconomy (fun _ => z) 0
          (Sum.inl ()) = -1 ∧
      jointEndowmentOf witnessEconomy (fun _ => z) 0
          (Sum.inl ()) < 0 := by
  refine ⟨((fun _ _ => 0), (fun _ _ _ => 0), (fun _ => 4),
      (fun _ _ => 4), (fun _ _ => 0), (fun _ _ _ => 0)),
    ?_, fun _ _ _ => zero_le_one, by norm_num, rfl,
    fun _ => rfl, ?_, ?_, ?_⟩
  · rw [mem_treeTupleSet]
    refine ⟨⟨fun d g => le_refl 0, fun d e g => le_refl 0,
      fun g => by norm_num, fun d g => by norm_num,
      fun d => jointCapNegativeTech.Φ_zero () 0
        (fun g => le_refl 0),
      fun d e => jointCapNegativeTech.Φ_zero () 0
        (fun g => le_refl 0),
      fun d g => ?_, fun d e g => ?_⟩,
      fun g => le_refl 4, fun d g => le_refl 4⟩
    · show (0 : ℝ) ≤ jointCapNegativeTech.Δ ()
          (jointCapNegativeTech.stockRoot ()) g + 4
      norm_num [jointCapNegativeTech, jointWitnessTech,
        sectorWitnessTech]
    · show (0 : ℝ) ≤ jointCapNegativeTech.Δ ()
          ((fun _ _ => (0 : ℝ)) d) g + 4
      norm_num [jointCapNegativeTech, jointWitnessTech]
  · norm_num [witnessEconomy, jointCapNegativeTech]
  · norm_num [jointEndowmentOf, witnessEconomy]
  · norm_num [jointEndowmentOf, witnessEconomy]

/-! R5 closing limits. Proved in this round: the merged
structure with cap affordability, joint endowment with
investment charged once to initial owners, joint wealth
with no profit added, excess demand with component formulas
and the exact Walras identity, the joint domain with
household bundles, the assembled correspondence with
nonempty convex values and closed graph composing the R4
regularity theorems and price adjustment by name, the boxed
joint fixed point with free disposal clearing and aggregate
plan consumption bounds, the witness applying the headline
by name, and the cap affordability NEGATIVE with exactly
that hypothesis dropped. PARTIAL as a full joint equilibrium
and OPEN: box bound shown not to bind and unboxed household
optimality, positive prices, budget exhaustion, exact
clearing in place of free disposal, sector investment equal
to required minima at possibly zero prices, endogenous leaf
prices, resale and rebalancing with intermediate node
budgets and Euler equations, and receivers for sector
profit, output buyers and investment suppliers. No quantity
is paid twice in this round: investment is charged once in
wealth, output is paid in kind once through the strips, and
sector profit is accounting only with receiver NOWHERE. -/


/-! ### R6: box nonbinding, positive goods prices, exact clearing

Status: PROVED as stated under the named box hypothesis
`jointBoxLarge`, PARTIAL as a full joint equilibrium. This
round upgrades any tuple satisfying the R5 conclusions, and
therefore the tuple from
`joint_excess_demand_equilibrium_exists` by name, under one
extra economically meaningful hypothesis: the household box
bound `J.M` exceeds total root goods endowment, total
intermediate goods endowment at every node, and total strip
supply one. This is the standard truncation condition that
the box is larger than the whole economy supply of every
extended commodity. It is a strong hypothesis on `J.M`
relative to endowments, in the same way cap affordability is
strong, and neither is derived here.

Under that hypothesis the box is strictly nonbinding at the
equilibrium allocation: aggregate free disposal clearing and
nonnegative bundles bound every household coordinate by total
supply, hence below `J.M`. Root and intermediate goods
prices are strictly positive, by a small bump in that goods
coordinate using strict monotonicity of utility in the plan.
Strip prices are not claimed positive unconditionally, and
that claim is false in general: the proved dichotomy is
that each root strip price is positive or the corresponding
sector intermediate output is identically zero, and each
contingent strip price is positive or the corresponding
sector leaf output is identically zero. A zero price strip
therefore pays a zero dividend bundle in kind. Budget
exhaustion holds for every household, again by a small root
goods bump inside the strictly nonbinding box. The exact
Walras identity then forces priced excess demand to vanish
commodity by commodity at every positive price, so root
goods, intermediate goods and positive price strips clear
exactly for the original allocation. For zero price strips
the allocation is reallocated to initial holdings `theta`
by `jointReallocate`: worthless strips are returned to
initial holders. The reallocated allocation has the same
plan, the same value at prices, the same budget exhaustion
and the same unboxed optimality, is strictly inside the
box, and clears every extended commodity exactly, with
aggregate intermediate and leaf plan consumption equal to
goods available after investment plus sector output,
respectively leaf endowment plus sector leaf output.
Unboxed optimality is proved by the segment argument: a
small convex combination toward any nonnegative budget
bundle stays in the box because the equilibrium bundle is
strictly inside it, boxed optimality bounds the combination,
and concavity of utility in the bundle, composing
`utilityWithDividends_concave` by name, bounds the target
bundle. Sector investment equals the `reqRoot` and
`reqMid` minima for the chosen stocks, because root and
intermediate prices are now positive and the given sector
tuple is a profit maximiser: the comparison tuple with
required investment is feasible and maximality at positive
prices forces every investment gap to vanish. This adapts
the comparison inside `sector_best_response` to a given
maximiser; it does not compose that existence theorem,
which would only give some other maximiser.

Limits, exactly. Leaf prices are supplied, not derived, and
leaf goods carry no budget charge. The sector investment
cap may bind: capped feasibility is retained and no
uncapped sector choice is claimed. Cap affordability and
`jointBoxLarge` are strong named hypotheses. Original
allocation strip clearing is exact only at positive strip
prices; at zero strip prices exact strip clearing holds
for the reallocated allocation, labelled as such, not for
the original allocation. There is no resale, no
rebalancing, no intermediate node budget and no Euler
equation. Sector profit is accounting only.

Leak table, R6. No new quantity is introduced and no
quantity changes payer or receiver in this round.
* Sector root and intermediate investment: PAID once by
  initial owners through the wealth deduction in proportion
  to `theta`, counted once in goods excess demand, and now
  equal to the required minima for the chosen stocks. The
  investment supplier as an agent is NOWHERE. The
  investment cost term inside `sectorProfit` is accounting
  only: CANCELS against nothing, it is not paid again.
* Sector intermediate and leaf output: PAID in kind once
  to strip holders through alpha holdings multiplying
  sector output. Output value inside `sectorProfit` is
  accounting only, output buyer NOWHERE, and is not also
  paid in goods or wealth. At a zero strip price the
  corresponding output bundle is identically zero, so the
  reallocation to `theta` pays no extra dividend: the
  dividend term is zero before and after, CANCELS exactly.
* Strip purchases: PAID by buyers to selling households
  through the household budget. Reallocated zero price
  strips have value zero at prices before and after, so no
  payment is created or destroyed: CANCELS exactly. Any
  unsold strip share in the original allocation at a zero
  price has receiver NOWHERE until the labelled
  reallocation returns it to initial holders.
* Sector profit receiver, leaf endowment budget charge,
  initial stock payment, terminal stock value, stock slack
  value, resale proceeds and issuance proceeds: NOWHERE,
  and none is claimed. Budget exhaustion is exact, so no
  unspent wealth remains with a missing receiver. -/

/-- Box bound larger than total supply of every extended
commodity: total root endowment, total intermediate
endowment at every node, and total strip supply one. -/
def jointBoxLarge (J : JointEconomy I K D L G) : Prop :=
  (∀ g, (∑ i, J.E.omegaRoot i g) < J.M)
    ∧ (∀ d g, (∑ i, J.E.omegaMid i d g) < J.M)
    ∧ 1 < J.M

/-- Small bump in one extended commodity coordinate strictly
raises utility when dividend bundles are nonnegative and,
for strip coordinates, the corresponding dividend bundle is
positive somewhere. Goods coordinates need no positivity
hypothesis because goods enter the plan directly. -/
theorem planWithDividends_bump_utility_strict
    (E : TreeEconomy I K D L G) (i : I)
    {dm : K -> D -> G -> ℝ} {dl : K -> D -> L -> G -> ℝ}
    (hdm : ∀ k d g, 0 ≤ dm k d g)
    (hdl : ∀ k d e g, 0 ≤ dl k d e g)
    (z : Commodity G D K -> ℝ) (s : Commodity G D K)
    {δ : ℝ} (hδ : 0 < δ)
    (hpos :
      (∀ k, s = Sum.inr (Sum.inr (Sum.inl k)) ->
        ∃ d g, 0 < dm k d g)
        ∧ ∀ d k, s = Sum.inr (Sum.inr (Sum.inr (d, k))) ->
          ∃ e g, 0 < dl k d e g) :
    E.U i (planWithDividends E i dm dl z)
      < E.U i (planWithDividends E i dm dl
          ((z + fun t => if t = s then δ else 0) : Commodity G D K -> ℝ)) := by
  apply E.U_mono i
  · intro n g
    have hind : ∀ t : Commodity G D K,
        0 ≤ (if t = s then δ else 0) := by
      intro t
      split_ifs
      · exact hδ.le
      · exact le_refl 0
    cases n with
    | inl _u =>
        show z (Sum.inl g)
          ≤ ((z + fun t => if t = s then δ else 0) : Commodity G D K -> ℝ)
              (Sum.inl g)
        simp only [Pi.add_apply]
        have h := hind (Sum.inl g)
        linarith
    | inr n =>
        cases n with
        | inl d =>
            show z (Sum.inr (Sum.inl (d, g)))
                + ∑ k, z (Sum.inr (Sum.inr (Sum.inl k)))
                    * dm k d g
              ≤ ((z + fun t => if t = s then δ else 0) : Commodity G D K -> ℝ)
                    (Sum.inr (Sum.inl (d, g)))
                + ∑ k, ((z + fun t => if t = s then δ else 0) : Commodity G D K -> ℝ)
                    (Sum.inr (Sum.inr (Sum.inl k)))
                    * dm k d g
            refine add_le_add ?_ ?_
            · simp only [Pi.add_apply]
              have h := hind (Sum.inr (Sum.inl (d, g)))
              linarith
            · refine Finset.sum_le_sum fun k _ => ?_
              simp only [Pi.add_apply]
              exact mul_le_mul_of_nonneg_right
                (by have h := hind
                      (Sum.inr (Sum.inr (Sum.inl k)))
                    linarith) (hdm k d g)
        | inr de =>
            obtain ⟨d, e⟩ := de
            show E.endowLeaf i d e g
                + ∑ k, z (Sum.inr (Sum.inr (Sum.inr (d, k))))
                    * dl k d e g
              ≤ E.endowLeaf i d e g
                + ∑ k, ((z + fun t => if t = s then δ else 0) : Commodity G D K -> ℝ)
                    (Sum.inr (Sum.inr (Sum.inr (d, k))))
                    * dl k d e g
            refine add_le_add le_rfl ?_
            refine Finset.sum_le_sum fun k _ => ?_
            simp only [Pi.add_apply]
            exact mul_le_mul_of_nonneg_right
              (by have h := hind
                    (Sum.inr (Sum.inr (Sum.inr (d, k))))
                  linarith) (hdl k d e g)
  · cases s with
    | inl g0 =>
        refine ⟨Sum.inl (), g0, ?_⟩
        show z (Sum.inl g0)
          < ((z + fun t => if t = Sum.inl g0 then δ else 0) : Commodity G D K -> ℝ)
              (Sum.inl g0)
        simp only [Pi.add_apply, ↓reduceIte]
        linarith
    | inr s =>
        cases s with
        | inl dg =>
            obtain ⟨d0, g0⟩ := dg
            refine ⟨Sum.inr (Sum.inl d0), g0, ?_⟩
            show z (Sum.inr (Sum.inl (d0, g0)))
                + ∑ k, z (Sum.inr (Sum.inr (Sum.inl k)))
                    * dm k d0 g0
              < ((z + fun t =>
                    if t = Sum.inr (Sum.inl (d0, g0))
                    then δ else 0) : Commodity G D K -> ℝ)
                    (Sum.inr (Sum.inl (d0, g0)))
                + ∑ k, ((z + fun t =>
                    if t = Sum.inr (Sum.inl (d0, g0))
                    then δ else 0) : Commodity G D K -> ℝ)
                    (Sum.inr (Sum.inr (Sum.inl k)))
                    * dm k d0 g0
            have hsum : (∑ k, ((z + fun t =>
                    if t = Sum.inr (Sum.inl (d0, g0))
                    then δ else 0) : Commodity G D K -> ℝ)
                    (Sum.inr (Sum.inr (Sum.inl k)))
                    * dm k d0 g0)
                = ∑ k, z (Sum.inr (Sum.inr (Sum.inl k)))
                    * dm k d0 g0 := by
              refine Finset.sum_congr rfl fun k _ => ?_
              simp only [Pi.add_apply]
              rw [ite_eq_right (by simp)]
              ring
            rw [hsum]
            simp only [Pi.add_apply, ↓reduceIte]
            linarith
        | inr s =>
            cases s with
            | inl k0 =>
                obtain ⟨d, g, hg⟩ := hpos.1 k0 rfl
                refine ⟨Sum.inr (Sum.inl d), g, ?_⟩
                show z (Sum.inr (Sum.inl (d, g)))
                    + ∑ k, z (Sum.inr (Sum.inr (Sum.inl k)))
                        * dm k d g
                  < ((z + fun t =>
                        if t = Sum.inr (Sum.inr (Sum.inl k0))
                        then δ else 0) : Commodity G D K -> ℝ)
                        (Sum.inr (Sum.inl (d, g)))
                    + ∑ k, ((z + fun t =>
                        if t = Sum.inr (Sum.inr (Sum.inl k0))
                        then δ else 0) : Commodity G D K -> ℝ)
                        (Sum.inr (Sum.inr (Sum.inl k)))
                        * dm k d g
                have hsum : (∑ k, ((z + fun t =>
                        if t = Sum.inr (Sum.inr (Sum.inl k0))
                        then δ else 0) : Commodity G D K -> ℝ)
                        (Sum.inr (Sum.inr (Sum.inl k)))
                        * dm k d g)
                    = (∑ k, z (Sum.inr (Sum.inr (Sum.inl k)))
                        * dm k d g) + δ * dm k0 d g := by
                  have hterm : ∀ k,
                      ((z + fun t =>
                          if t = Sum.inr (Sum.inr (Sum.inl k0))
                          then δ else 0) : Commodity G D K -> ℝ)
                          (Sum.inr (Sum.inr (Sum.inl k)))
                          * dm k d g
                        = z (Sum.inr (Sum.inr (Sum.inl k)))
                            * dm k d g
                          + (if k = k0 then δ * dm k0 d g
                              else 0) := by
                    intro k
                    by_cases hk : k = k0
                    · subst hk
                      simp only [Pi.add_apply, ↓reduceIte]
                      ring
                    · have hne :
                          (Sum.inr (Sum.inr (Sum.inl k))
                            : Commodity G D K)
                            ≠ (Sum.inr (Sum.inr (Sum.inl k0))
                              : Commodity G D K) := by
                        intro h
                        apply hk
                        injection h with h1
                        injection h1 with h2
                        injection h2 with h3
                      simp only [Pi.add_apply, ite_eq_right hne,
                        ite_eq_right hk]
                      ring
                  rw [Finset.sum_congr rfl
                    (fun k _ => hterm k),
                    Finset.sum_add_distrib]
                  congr 1
                  simp [Finset.sum_ite_eq']
                rw [hsum]
                have hmid : ((z + fun t =>
                      if t = Sum.inr (Sum.inr (Sum.inl k0))
                      then δ else 0) : Commodity G D K -> ℝ)
                      (Sum.inr (Sum.inl (d, g)))
                    = z (Sum.inr (Sum.inl (d, g))) := by
                  simp only [Pi.add_apply]
                  rw [ite_eq_right (by simp)]
                  ring
                rw [hmid]
                have hprod : 0 < δ * dm k0 d g :=
                  mul_pos hδ hg
                linarith
            | inr dk =>
                obtain ⟨d0, k0⟩ := dk
                obtain ⟨e, g, hg⟩ := hpos.2 d0 k0 rfl
                refine ⟨Sum.inr (Sum.inr (d0, e)), g, ?_⟩
                show E.endowLeaf i d0 e g
                    + ∑ k, z (Sum.inr (Sum.inr (Sum.inr (d0, k))))
                        * dl k d0 e g
                  < E.endowLeaf i d0 e g
                    + ∑ k, ((z + fun t =>
                        if t = Sum.inr (Sum.inr
                            (Sum.inr (d0, k0)))
                        then δ else 0) : Commodity G D K -> ℝ)
                        (Sum.inr (Sum.inr (Sum.inr (d0, k))))
                        * dl k d0 e g
                have hsum : (∑ k, ((z + fun t =>
                        if t = Sum.inr (Sum.inr
                            (Sum.inr (d0, k0)))
                        then δ else 0) : Commodity G D K -> ℝ)
                        (Sum.inr (Sum.inr (Sum.inr (d0, k))))
                        * dl k d0 e g)
                    = (∑ k, z (Sum.inr (Sum.inr
                          (Sum.inr (d0, k)))) * dl k d0 e g)
                      + δ * dl k0 d0 e g := by
                  have hterm : ∀ k,
                      ((z + fun t =>
                          if t = Sum.inr (Sum.inr
                              (Sum.inr (d0, k0)))
                          then δ else 0) : Commodity G D K -> ℝ)
                          (Sum.inr (Sum.inr (Sum.inr (d0, k))))
                          * dl k d0 e g
                        = z (Sum.inr (Sum.inr (Sum.inr (d0, k))))
                            * dl k d0 e g
                          + (if k = k0 then δ * dl k0 d0 e g
                              else 0) := by
                    intro k
                    by_cases hk : k = k0
                    · subst hk
                      simp only [Pi.add_apply, ↓reduceIte]
                      ring
                    · have hne :
                          (Sum.inr (Sum.inr (Sum.inr (d0, k)))
                            : Commodity G D K)
                            ≠ (Sum.inr (Sum.inr
                                (Sum.inr (d0, k0)))
                              : Commodity G D K) := by
                        intro h
                        apply hk
                        injection h with h1
                        injection h1 with h2
                        injection h2 with h3
                        exact congrArg Prod.snd h3
                      simp only [Pi.add_apply, ite_eq_right hne,
                        ite_eq_right hk]
                      ring
                  rw [Finset.sum_congr rfl
                    (fun k _ => hterm k),
                    Finset.sum_add_distrib]
                  congr 1
                  simp [Finset.sum_ite_eq']
                rw [hsum]
                have hprod : 0 < δ * dl k0 d0 e g :=
                  mul_pos hδ hg
                linarith

/-- Value of a bumped bundle: value rises by price times
bump size, exactly. -/
theorem val_bump (p z : Commodity G D K -> ℝ)
    (s : Commodity G D K) (δ : ℝ) :
    MaximumTheorem.val p
        ((z + fun t => if t = s then δ else 0) : Commodity G D K -> ℝ)
      = MaximumTheorem.val p z + p s * δ := by
  unfold MaximumTheorem.val
  have hterm : ∀ t : Commodity G D K,
      p t * ((z + fun u => if u = s then δ else 0) : Commodity G D K -> ℝ) t
        = p t * z t + (if t = s then p s * δ else 0) := by
    intro t
    by_cases ht : t = s
    · subst ht
      simp only [Pi.add_apply, ↓reduceIte]
      ring
    · simp only [Pi.add_apply, ite_eq_right ht]
      ring
  rw [Finset.sum_congr rfl (fun t _ => hterm t),
    Finset.sum_add_distrib]
  congr 1
  simp [Finset.sum_ite_eq']

/-- A given sector profit maximiser at positive root and
intermediate prices invests exactly the required minima for
its chosen stocks. The comparison tuple replaces investment
by `reqRoot` and `reqMid`, reusing `reqRoot_le_of_feasible`,
`reqMid_le_of_feasible`, `stockMid_le_reqRoot` and
`stockLeaf_le_reqMid` by name. -/
theorem joint_sector_investment_eq_req
    (S : SectorTech K D L G) (k : K)
    (pRoot : G -> ℝ) (pMid : D -> G -> ℝ)
    (pLeaf : D -> L -> G -> ℝ)
    {z : TreeTuple D L G} (hz : z ∈ treeTupleSet S k)
    (hmax : ∀ z' : TreeTuple D L G,
      z' ∈ treeTupleSet S k ->
      sectorProfit pRoot pMid pLeaf z'
        ≤ sectorProfit pRoot pMid pLeaf z)
    (hpRoot : ∀ g, 0 < pRoot g)
    (hpMid : ∀ d g, 0 < pMid d g) :
    (∀ g, z.2.2.1 g
      = reqRoot S.Δ (fun _ => S.stockRoot k) (fun _ => z.1)
          k g)
      ∧ ∀ d g, z.2.2.2.1 d g
          = reqMid S.Δ (fun _ => z.1) (fun _ => z.2.1)
              k d g := by
  rw [mem_treeTupleSet] at hz
  obtain ⟨⟨hsM, hsL, hiR, hiM, hoM, hoL, hrecM, hrecL⟩,
    hcapR, hcapM⟩ := hz
  have hreqR_le : ∀ g,
      reqRoot S.Δ (fun _ => S.stockRoot k) (fun _ => z.1) k g
        ≤ z.2.2.1 g :=
    fun g => reqRoot_le_of_feasible S.Δ
      (fun _ => S.stockRoot k) (fun _ => z.1) k g (hiR g)
      (fun d => hrecM d g)
  have hreqM_le : ∀ d g,
      reqMid S.Δ (fun _ => z.1) (fun _ => z.2.1) k d g
        ≤ z.2.2.2.1 d g :=
    fun d g => reqMid_le_of_feasible S.Δ
      (fun _ => z.1) (fun _ => z.2.1) k d g (hiM d g)
      (fun e => hrecL d e g)
  have hcomp_mem : (z.1, z.2.1,
      (fun g => reqRoot S.Δ (fun _ => S.stockRoot k)
        (fun _ => z.1) k g),
      (fun d g => reqMid S.Δ (fun _ => z.1) (fun _ => z.2.1)
        k d g),
      z.2.2.2.2.1, z.2.2.2.2.2) ∈ treeTupleSet S k := by
    rw [mem_treeTupleSet]
    refine ⟨⟨hsM, hsL,
      fun g => reqRoot_nonneg S.Δ (fun _ => S.stockRoot k)
        (fun _ => z.1) k g,
      fun d g => reqMid_nonneg S.Δ (fun _ => z.1)
        (fun _ => z.2.1) k d g,
      hoM, hoL,
      fun d g => stockMid_le_reqRoot S.Δ
        (fun _ => S.stockRoot k) (fun _ => z.1) k d g,
      fun d e g => stockLeaf_le_reqMid S.Δ
        (fun _ => z.1) (fun _ => z.2.1) k d e g⟩,
      fun g => le_trans (hreqR_le g) (hcapR g),
      fun d g => le_trans (hreqM_le d g) (hcapM d g)⟩
  have hsumR : (∑ g, pRoot g
        * reqRoot S.Δ (fun _ => S.stockRoot k) (fun _ => z.1)
            k g)
      = (∑ g, pRoot g * z.2.2.1 g)
        - ∑ g, pRoot g * (z.2.2.1 g
            - reqRoot S.Δ (fun _ => S.stockRoot k)
                (fun _ => z.1) k g) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun g _ => by ring
  have hsumM : (∑ d, ∑ g, pMid d g
        * reqMid S.Δ (fun _ => z.1) (fun _ => z.2.1) k d g)
      = (∑ d, ∑ g, pMid d g * z.2.2.2.1 d g)
        - ∑ d, ∑ g, pMid d g * (z.2.2.2.1 d g
            - reqMid S.Δ (fun _ => z.1) (fun _ => z.2.1)
                k d g) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun g _ => by ring
  have hprofit_comp : sectorProfit pRoot pMid pLeaf
        (z.1, z.2.1,
          (fun g => reqRoot S.Δ (fun _ => S.stockRoot k)
            (fun _ => z.1) k g),
          (fun d g => reqMid S.Δ (fun _ => z.1)
            (fun _ => z.2.1) k d g),
          z.2.2.2.2.1, z.2.2.2.2.2)
      = sectorProfit pRoot pMid pLeaf z
        + (∑ g, pRoot g * (z.2.2.1 g
            - reqRoot S.Δ (fun _ => S.stockRoot k)
                (fun _ => z.1) k g))
        + (∑ d, ∑ g, pMid d g * (z.2.2.2.1 d g
            - reqMid S.Δ (fun _ => z.1) (fun _ => z.2.1)
                k d g)) := by
    unfold sectorProfit
    rw [hsumR, hsumM]
    ring
  have hnonnegR : 0 ≤ ∑ g, pRoot g * (z.2.2.1 g
      - reqRoot S.Δ (fun _ => S.stockRoot k) (fun _ => z.1)
          k g) :=
    Finset.sum_nonneg fun g _ =>
      mul_nonneg (hpRoot g).le (sub_nonneg.mpr (hreqR_le g))
  have hnonnegM : 0 ≤ ∑ d, ∑ g, pMid d g * (z.2.2.2.1 d g
      - reqMid S.Δ (fun _ => z.1) (fun _ => z.2.1) k d g) :=
    Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun g _ =>
      mul_nonneg (hpMid d g).le (sub_nonneg.mpr (hreqM_le d g))
  have hle_comp := hmax _ hcomp_mem
  rw [hprofit_comp] at hle_comp
  have hsumR_zero : (∑ g, pRoot g * (z.2.2.1 g
      - reqRoot S.Δ (fun _ => S.stockRoot k) (fun _ => z.1)
          k g)) = 0 := by linarith
  have hsumM_zero : (∑ d, ∑ g, pMid d g * (z.2.2.2.1 d g
      - reqMid S.Δ (fun _ => z.1) (fun _ => z.2.1) k d g))
      = 0 := by linarith
  have htermR : ∀ g, pRoot g * (z.2.2.1 g
      - reqRoot S.Δ (fun _ => S.stockRoot k) (fun _ => z.1)
          k g) = 0 :=
    fun g => (Finset.sum_eq_zero_iff_of_nonneg
      (fun g _ => mul_nonneg (hpRoot g).le
        (sub_nonneg.mpr (hreqR_le g)))).mp hsumR_zero g
      (Finset.mem_univ g)
  have htermM : ∀ d g, pMid d g * (z.2.2.2.1 d g
      - reqMid S.Δ (fun _ => z.1) (fun _ => z.2.1) k d g)
      = 0 := by
    intro d g
    have hinner : (∑ g, pMid d g * (z.2.2.2.1 d g
        - reqMid S.Δ (fun _ => z.1) (fun _ => z.2.1) k d g))
        = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun d _ => Finset.sum_nonneg fun g _ =>
          mul_nonneg (hpMid d g).le
            (sub_nonneg.mpr (hreqM_le d g)))).mp hsumM_zero d
        (Finset.mem_univ d)
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun g _ => mul_nonneg (hpMid d g).le
        (sub_nonneg.mpr (hreqM_le d g)))).mp hinner g
      (Finset.mem_univ g)
  refine ⟨fun g => ?_, fun d g => ?_⟩
  · have h := htermR g
    rcases mul_eq_zero.mp h with hp | hdiff
    · exact absurd hp (hpRoot g).ne'
    · linarith [sub_eq_zero.mp hdiff]
  · have h := htermM d g
    rcases mul_eq_zero.mp h with hp | hdiff
    · exact absurd hp (hpMid d g).ne'
    · linarith [sub_eq_zero.mp hdiff]

/-- Reallocation of zero price strips to initial holdings.
Goods coordinates and positive price strip coordinates are
unchanged. At a zero strip price the household holding is
reset to `theta i k`, so aggregate holding is one. -/
def jointReallocate (J : JointEconomy I K D L G)
    (p : Commodity G D K -> ℝ)
    (x : I -> Commodity G D K -> ℝ) (i : I) :
    Commodity G D K -> ℝ :=
  fun s => match s with
    | Sum.inl g => x i (Sum.inl g)
    | Sum.inr (Sum.inl (d, g)) =>
        x i (Sum.inr (Sum.inl (d, g)))
    | Sum.inr (Sum.inr (Sum.inl k)) =>
        if p (Sum.inr (Sum.inr (Sum.inl k))) = 0
        then J.E.theta i k
        else x i (Sum.inr (Sum.inr (Sum.inl k)))
    | Sum.inr (Sum.inr (Sum.inr (d, k))) =>
        if p (Sum.inr (Sum.inr (Sum.inr (d, k)))) = 0
        then J.E.theta i k
        else x i (Sum.inr (Sum.inr (Sum.inr (d, k))))


/-- R6 upgrade, PROVED as stated and PARTIAL as a full joint
equilibrium. Any tuple satisfying the R5 sector, household
and free disposal conclusions, under `jointBoxLarge`, has
strictly nonbinding box, positive root and intermediate
goods prices, the strip price dichotomy, budget exhaustion,
unboxed household optimality, exact root and intermediate
goods clearing, exact clearing at positive price strips,
and sector investment equal to required minima. The
reallocated allocation `jointReallocate J p x` is strictly
inside the box, has the same plan and value, exhausts the
budget, is unboxed optimal, and clears every extended
commodity exactly with exact aggregate plan consumption.
Strip prices may be zero only where sector output is
identically zero. Leaf prices are supplied, the sector cap
may bind, and sector profit receiver is NOWHERE. -/
theorem joint_upgrade_of_boxLarge
    (J : JointEconomy I K D L G) (hM : jointBoxLarge J)
    {p : Commodity G D K -> ℝ}
    {z : K -> TreeTuple D L G}
    {x : I -> Commodity G D K -> ℝ}
    (hp : p ∈ GEOverlap.priceSimplex (Commodity G D K))
    (hsector : ∀ k, z k ∈ treeTupleSet J.S k ∧
      (∀ z' : TreeTuple D L G,
        z' ∈ treeTupleSet J.S k ->
        sectorProfit (rootPrices p) (midPrices p) J.pLeaf z'
          ≤ sectorProfit (rootPrices p) (midPrices p)
              J.pLeaf (z k)) ∧
      0 ≤ sectorProfit (rootPrices p) (midPrices p)
          J.pLeaf (z k))
    (hhouse : ∀ i, 0 < jointWealth J p z i ∧
      x i ∈ budgetWithDividends J.M p (jointWealth J p z i) ∧
      ∀ x' : Commodity G D K -> ℝ,
        x' ∈ budgetWithDividends J.M p
            (jointWealth J p z i) ->
        J.E.U i (planWithDividends J.E i
            (sectorOutMid z) (sectorOutLeaf z) x')
          ≤ J.E.U i (planWithDividends J.E i
              (sectorOutMid z) (sectorOutLeaf z) (x i)))
    (hexcess : ∀ s, jointExcess J x z s ≤ 0) :
    (∀ i s, x i s < J.M) ∧
    (∀ g, 0 < p (Sum.inl g)) ∧
    (∀ d g, 0 < p (Sum.inr (Sum.inl (d, g)))) ∧
    (∀ k, 0 < p (Sum.inr (Sum.inr (Sum.inl k)))
      ∨ ∀ d g, sectorOutMid z k d g = 0) ∧
    (∀ d k, 0 < p (Sum.inr (Sum.inr (Sum.inr (d, k))))
      ∨ ∀ e g, sectorOutLeaf z k d e g = 0) ∧
    (∀ i, MaximumTheorem.val p (x i)
      = jointWealth J p z i) ∧
    (∀ i (x' : Commodity G D K -> ℝ),
      (∀ s, 0 ≤ x' s) ->
      MaximumTheorem.val p x' ≤ jointWealth J p z i ->
      J.E.U i (planWithDividends J.E i
          (sectorOutMid z) (sectorOutLeaf z) x')
        ≤ J.E.U i (planWithDividends J.E i
            (sectorOutMid z) (sectorOutLeaf z) (x i))) ∧
    (∀ g, (∑ i, x i (Sum.inl g)) + ∑ k, (z k).2.2.1 g
      = ∑ i, J.E.omegaRoot i g) ∧
    (∀ d g, (∑ i, x i (Sum.inr (Sum.inl (d, g))))
        + ∑ k, (z k).2.2.2.1 d g
      = ∑ i, J.E.omegaMid i d g) ∧
    (∀ k, 0 < p (Sum.inr (Sum.inr (Sum.inl k))) ->
      (∑ i, x i (Sum.inr (Sum.inr (Sum.inl k)))) = 1) ∧
    (∀ d k, 0 < p (Sum.inr (Sum.inr (Sum.inr (d, k)))) ->
      (∑ i, x i (Sum.inr (Sum.inr (Sum.inr (d, k))))) = 1) ∧
    (∀ i s, jointReallocate J p x i s < J.M) ∧
    (∀ i, MaximumTheorem.val p (jointReallocate J p x i)
      = jointWealth J p z i) ∧
    (∀ i, planWithDividends J.E i
        (sectorOutMid z) (sectorOutLeaf z)
        (jointReallocate J p x i)
      = planWithDividends J.E i
          (sectorOutMid z) (sectorOutLeaf z) (x i)) ∧
    (∀ i (x' : Commodity G D K -> ℝ),
      (∀ s, 0 ≤ x' s) ->
      MaximumTheorem.val p x' ≤ jointWealth J p z i ->
      J.E.U i (planWithDividends J.E i
          (sectorOutMid z) (sectorOutLeaf z) x')
        ≤ J.E.U i (planWithDividends J.E i
            (sectorOutMid z) (sectorOutLeaf z)
            (jointReallocate J p x i))) ∧
    (∀ s, jointExcess J (jointReallocate J p x) z s = 0) ∧
    (∀ d g, (∑ i, planWithDividends J.E i
          (sectorOutMid z) (sectorOutLeaf z)
          (jointReallocate J p x i)
          (Sum.inr (Sum.inl d)) g)
      = ((∑ i, J.E.omegaMid i d g)
          - ∑ k, (z k).2.2.2.1 d g)
        + ∑ k, sectorOutMid z k d g) ∧
    (∀ d e g, (∑ i, planWithDividends J.E i
          (sectorOutMid z) (sectorOutLeaf z)
          (jointReallocate J p x i)
          (Sum.inr (Sum.inr (d, e))) g)
      = (∑ i, J.E.endowLeaf i d e g)
        + ∑ k, sectorOutLeaf z k d e g) ∧
    (∀ k, (∀ g, (z k).2.2.1 g
        = reqRoot J.S.Δ (fun _ => J.S.stockRoot k)
            (fun _ => (z k).1) k g)
      ∧ ∀ d g, (z k).2.2.2.1 d g
          = reqMid J.S.Δ (fun _ => (z k).1)
              (fun _ => (z k).2.1) k d g) := by
  have hx_nonneg : ∀ i s, 0 ≤ x i s :=
    fun i s => ((hhouse i).2.1.1 s).1
  have hx_val_le : ∀ i,
      MaximumTheorem.val p (x i) ≤ jointWealth J p z i :=
    fun i => (hhouse i).2.1.2
  have houtMid : ∀ k d g, 0 ≤ sectorOutMid z k d g := by
    intro k d g
    have hfeas := (mem_treeTupleSet.mp (hsector k).1).1
    exact J.S.Φ_nonneg k _ _ _ (hfeas.2.2.2.2.1 d) g
  have houtLeaf : ∀ k d e g, 0 ≤ sectorOutLeaf z k d e g := by
    intro k d e g
    have hfeas := (mem_treeTupleSet.mp (hsector k).1).1
    exact J.S.Φ_nonneg k _ _ _ (hfeas.2.2.2.2.2.1 d e) g
  have hinvRoot_nonneg : ∀ k g, 0 ≤ (z k).2.2.1 g :=
    fun k g => ((mem_treeTupleSet.mp (hsector k).1).1).2.2.1 g
  have hinvMid_nonneg : ∀ k d g, 0 ≤ (z k).2.2.2.1 d g :=
    fun k d g =>
      ((mem_treeTupleSet.mp (hsector k).1).1).2.2.2.1 d g
  have hagg_le : ∀ i s, x i s ≤ ∑ j, x j s :=
    fun i s => Finset.single_le_sum
      (f := fun j => x j s)
      (fun j _ => hx_nonneg j s) (Finset.mem_univ i)
  have hx_lt : ∀ i s, x i s < J.M := by
    intro i s
    cases s with
    | inl g =>
        have h := hexcess (Sum.inl g)
        rw [jointExcess_root] at h
        have hinv : 0 ≤ ∑ k, (z k).2.2.1 g :=
          Finset.sum_nonneg fun k _ => hinvRoot_nonneg k g
        have h1 := hagg_le i (Sum.inl g)
        have h2 := hM.1 g
        linarith
    | inr s =>
        cases s with
        | inl dg =>
            obtain ⟨d, g⟩ := dg
            have h := hexcess (Sum.inr (Sum.inl (d, g)))
            rw [jointExcess_mid] at h
            have hinv : 0 ≤ ∑ k, (z k).2.2.2.1 d g :=
              Finset.sum_nonneg fun k _ =>
                hinvMid_nonneg k d g
            have h1 := hagg_le i (Sum.inr (Sum.inl (d, g)))
            have h2 := hM.2.1 d g
            linarith
        | inr s =>
            cases s with
            | inl k =>
                have h := hexcess
                  (Sum.inr (Sum.inr (Sum.inl k)))
                rw [jointExcess_strip0] at h
                have h1 := hagg_le i
                  (Sum.inr (Sum.inr (Sum.inl k)))
                have h2 := hM.2.2
                linarith
            | inr dk =>
                obtain ⟨d, k⟩ := dk
                have h := hexcess
                  (Sum.inr (Sum.inr (Sum.inr (d, k))))
                rw [jointExcess_strip1] at h
                have h1 := hagg_le i
                  (Sum.inr (Sum.inr (Sum.inr (d, k))))
                have h2 := hM.2.2
                linarith
  have hbump_contra : ∀ (i : I) (s : Commodity G D K)
      {δ : ℝ}, 0 < δ -> x i s + δ ≤ J.M ->
      MaximumTheorem.val p (x i) + p s * δ
        ≤ jointWealth J p z i ->
      (∀ k, s = Sum.inr (Sum.inr (Sum.inl k)) ->
        ∃ d g, 0 < sectorOutMid z k d g) ->
      (∀ d k, s = Sum.inr (Sum.inr (Sum.inr (d, k))) ->
        ∃ e g, 0 < sectorOutLeaf z k d e g) -> False := by
    intro i s δ hδ hxδ hvalδ hpos0 hpos1
    have hbump_mem :
        (x i + fun t => if t = s then δ else 0)
          ∈ budgetWithDividends J.M p
              (jointWealth J p z i) := by
      refine ⟨fun t => ⟨?_, ?_⟩, ?_⟩
      · simp only [Pi.add_apply]
        have hind : 0 ≤ (if t = s then δ else 0) := by
          split_ifs
          · exact hδ.le
          · exact le_refl 0
        have h := hx_nonneg i t
        linarith
      · simp only [Pi.add_apply]
        by_cases ht : t = s
        · subst ht
          rw [ite_eq_left rfl]
          exact hxδ
        · rw [ite_eq_right ht]
          have h := hx_lt i t
          linarith
      · rw [val_bump]
        exact hvalδ
    have hopt := (hhouse i).2.2 _ hbump_mem
    have hstrict := planWithDividends_bump_utility_strict
      J.E i houtMid houtLeaf (x i) s hδ ⟨hpos0, hpos1⟩
    linarith
  obtain ⟨i0⟩ := ‹Nonempty I›
  have hprice_root : ∀ g, 0 < p (Sum.inl g) := by
    intro g
    by_contra hnot
    have hp0 : p (Sum.inl g) = 0 :=
      le_antisymm (le_of_not_gt hnot) (hp.1 _)
    refine hbump_contra i0 (Sum.inl g)
      (δ := (J.M - x i0 (Sum.inl g)) / 2)
      (by have h := hx_lt i0 (Sum.inl g); linarith)
      (by have h := hx_lt i0 (Sum.inl g); linarith)
      (by rw [hp0]; simp [hx_val_le i0])
      (fun k h => by simp at h)
      (fun d k h => by simp at h)
  have hprice_mid : ∀ d g,
      0 < p (Sum.inr (Sum.inl (d, g))) := by
    intro d g
    by_contra hnot
    have hp0 : p (Sum.inr (Sum.inl (d, g))) = 0 :=
      le_antisymm (le_of_not_gt hnot) (hp.1 _)
    refine hbump_contra i0 (Sum.inr (Sum.inl (d, g)))
      (δ := (J.M - x i0 (Sum.inr (Sum.inl (d, g)))) / 2)
      (by have h := hx_lt i0 (Sum.inr (Sum.inl (d, g)))
          linarith)
      (by have h := hx_lt i0 (Sum.inr (Sum.inl (d, g)))
          linarith)
      (by rw [hp0]; simp [hx_val_le i0])
      (fun k h => by simp at h)
      (fun d' k h => by simp at h)
  have hdich0 : ∀ k,
      0 < p (Sum.inr (Sum.inr (Sum.inl k)))
        ∨ ∀ d g, sectorOutMid z k d g = 0 := by
    intro k
    by_cases hp0 : p (Sum.inr (Sum.inr (Sum.inl k))) = 0
    · refine Or.inr fun d g => ?_
      by_contra hne
      have hg : 0 < sectorOutMid z k d g :=
        lt_of_le_of_ne (houtMid k d g) (Ne.symm hne)
      refine hbump_contra i0 (Sum.inr (Sum.inr (Sum.inl k)))
        (δ := (J.M - x i0 (Sum.inr (Sum.inr (Sum.inl k))))
          / 2)
        (by have h := hx_lt i0 (Sum.inr (Sum.inr (Sum.inl k)))
            linarith)
        (by have h := hx_lt i0 (Sum.inr (Sum.inr (Sum.inl k)))
            linarith)
        (by rw [hp0]; simp [hx_val_le i0])
        (fun k' h => ?_)
        (fun d' k' h => by simp at h)
      have hk : k' = k := by
        injection h with h1
        injection h1 with h2
        injection h2 with h3
        exact h3.symm
      subst hk
      exact ⟨d, g, hg⟩
    · exact Or.inl (lt_of_le_of_ne (hp.1 _) (Ne.symm hp0))
  have hdich1 : ∀ d k,
      0 < p (Sum.inr (Sum.inr (Sum.inr (d, k))))
        ∨ ∀ e g, sectorOutLeaf z k d e g = 0 := by
    intro d k
    by_cases hp0 : p (Sum.inr (Sum.inr (Sum.inr (d, k)))) = 0
    · refine Or.inr fun e g => ?_
      by_contra hne
      have hg : 0 < sectorOutLeaf z k d e g :=
        lt_of_le_of_ne (houtLeaf k d e g) (Ne.symm hne)
      refine hbump_contra i0
        (Sum.inr (Sum.inr (Sum.inr (d, k))))
        (δ := (J.M - x i0
          (Sum.inr (Sum.inr (Sum.inr (d, k))))) / 2)
        (by have h := hx_lt i0
              (Sum.inr (Sum.inr (Sum.inr (d, k))))
            linarith)
        (by have h := hx_lt i0
              (Sum.inr (Sum.inr (Sum.inr (d, k))))
            linarith)
        (by rw [hp0]; simp [hx_val_le i0])
        (fun k' h => by simp at h)
        (fun d' k' h => ?_)
      have hdk : d' = d ∧ k' = k := by
        injection h with h1
        injection h1 with h2
        injection h2 with h3
        exact ⟨(congrArg Prod.fst h3).symm, (congrArg Prod.snd h3).symm⟩
      obtain ⟨rfl, rfl⟩ := hdk
      exact ⟨e, g, hg⟩
    · exact Or.inl (lt_of_le_of_ne (hp.1 _) (Ne.symm hp0))
  obtain ⟨g0⟩ := ‹Nonempty G›
  have hexhaust : ∀ i, MaximumTheorem.val p (x i)
      = jointWealth J p z i := by
    intro i
    by_contra hne
    have hlt : MaximumTheorem.val p (x i)
        < jointWealth J p z i :=
      lt_of_le_of_ne (hx_val_le i) hne
    set δ := min ((J.M - x i (Sum.inl g0)) / 2)
      ((jointWealth J p z i - MaximumTheorem.val p (x i))
        / (p (Sum.inl g0) + 1)) with hδ_def
    have hδ : 0 < δ := by
      refine lt_min ?_ ?_
      · have h := hx_lt i (Sum.inl g0)
        linarith
      · refine div_pos (by linarith) ?_
        have h := hp.1 (Sum.inl g0)
        linarith
    have hxδ : x i (Sum.inl g0) + δ ≤ J.M := by
      have h1 : δ ≤ (J.M - x i (Sum.inl g0)) / 2 :=
        min_le_left _ _
      have h2 := hx_lt i (Sum.inl g0)
      linarith
    have hvalδ : MaximumTheorem.val p (x i)
        + p (Sum.inl g0) * δ ≤ jointWealth J p z i := by
      have h1 : δ ≤ (jointWealth J p z i
            - MaximumTheorem.val p (x i))
          / (p (Sum.inl g0) + 1) := min_le_right _ _
      have hp_nonneg := hp.1 (Sum.inl g0)
      have hden : (0 : ℝ) < p (Sum.inl g0) + 1 := by linarith
      have h2 : p (Sum.inl g0) * δ
          ≤ p (Sum.inl g0)
            * ((jointWealth J p z i
                - MaximumTheorem.val p (x i))
              / (p (Sum.inl g0) + 1)) :=
        mul_le_mul_of_nonneg_left h1 hp_nonneg
      have h3 : p (Sum.inl g0)
            * ((jointWealth J p z i
                - MaximumTheorem.val p (x i))
              / (p (Sum.inl g0) + 1))
          ≤ jointWealth J p z i
            - MaximumTheorem.val p (x i) := by
        rw [← mul_div_assoc, div_le_iff₀ hden]
        nlinarith [hlt, hp_nonneg]
      linarith
    exact hbump_contra i (Sum.inl g0) hδ hxδ hvalδ
      (fun k h => by simp at h)
      (fun d k h => by simp at h)
  have hterm_zero : ∀ s, p s * jointExcess J x z s = 0 := by
    have hsum : (∑ s, p s * jointExcess J x z s) = 0 := by
      rw [jointExcess_walras]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hexhaust i]
      ring
    intro s
    exact (Finset.sum_eq_zero_iff_of_nonpos
      (fun s _ => mul_nonpos_of_nonneg_of_nonpos
        (hp.1 s) (hexcess s))).mp hsum s (Finset.mem_univ s)
  have hexcess_zero_of_pos : ∀ s, 0 < p s ->
      jointExcess J x z s = 0 := by
    intro s hs
    have h := hterm_zero s
    rcases mul_eq_zero.mp h with hp0 | he
    · exact absurd hp0 hs.ne'
    · exact he
  have hroot_exact : ∀ g,
      (∑ i, x i (Sum.inl g)) + ∑ k, (z k).2.2.1 g
        = ∑ i, J.E.omegaRoot i g := by
    intro g
    have h := hexcess_zero_of_pos (Sum.inl g) (hprice_root g)
    rw [jointExcess_root] at h
    linarith
  have hmid_exact : ∀ d g,
      (∑ i, x i (Sum.inr (Sum.inl (d, g))))
        + ∑ k, (z k).2.2.2.1 d g
        = ∑ i, J.E.omegaMid i d g := by
    intro d g
    have h := hexcess_zero_of_pos (Sum.inr (Sum.inl (d, g)))
      (hprice_mid d g)
    rw [jointExcess_mid] at h
    linarith
  have hstrip0_exact_of_pos : ∀ k,
      0 < p (Sum.inr (Sum.inr (Sum.inl k))) ->
      (∑ i, x i (Sum.inr (Sum.inr (Sum.inl k)))) = 1 := by
    intro k hk
    have h := hexcess_zero_of_pos
      (Sum.inr (Sum.inr (Sum.inl k))) hk
    rw [jointExcess_strip0] at h
    linarith
  have hstrip1_exact_of_pos : ∀ d k,
      0 < p (Sum.inr (Sum.inr (Sum.inr (d, k)))) ->
      (∑ i, x i (Sum.inr (Sum.inr (Sum.inr (d, k))))) = 1 := by
    intro d k hk
    have h := hexcess_zero_of_pos
      (Sum.inr (Sum.inr (Sum.inr (d, k)))) hk
    rw [jointExcess_strip1] at h
    linarith
  have hunboxed : ∀ i (x' : Commodity G D K -> ℝ),
      (∀ s, 0 ≤ x' s) ->
      MaximumTheorem.val p x' ≤ jointWealth J p z i ->
      J.E.U i (planWithDividends J.E i
          (sectorOutMid z) (sectorOutLeaf z) x')
        ≤ J.E.U i (planWithDividends J.E i
            (sectorOutMid z) (sectorOutLeaf z) (x i)) := by
    intro i x' hx'_nonneg hx'_val
    by_contra hnot
    have hbetter : J.E.U i (planWithDividends J.E i
          (sectorOutMid z) (sectorOutLeaf z) (x i))
        < J.E.U i (planWithDividends J.E i
            (sectorOutMid z) (sectorOutLeaf z) x') :=
      lt_of_not_ge hnot
    set m := Finset.min'
      (Finset.univ.image fun s => J.M - x i s)
      (by
        refine Finset.Nonempty.image ?_ _
        exact ⟨Classical.arbitrary (Commodity G D K),
          Finset.mem_univ _⟩) with hm_def
    have hm_pos : 0 < m := by
      have hmem := Finset.min'_mem
        (Finset.univ.image fun s => J.M - x i s)
        (by
          refine Finset.Nonempty.image ?_ _
          exact ⟨Classical.arbitrary (Commodity G D K),
            Finset.mem_univ _⟩)
      rw [← hm_def] at hmem
      obtain ⟨s, _hs, hms⟩ := Finset.mem_image.mp hmem
      rw [← hms]
      have h := hx_lt i s
      linarith
    have hm_le : ∀ s, m ≤ J.M - x i s := by
      intro s
      refine Finset.min'_le _ _ ?_
      exact Finset.mem_image_of_mem _ (Finset.mem_univ s)
    set Dd := ∑ s, |x' s - x i s| with hDd_def
    have hDd_nonneg : 0 ≤ Dd :=
      Finset.sum_nonneg fun s _ => abs_nonneg _
    set t := min (1 / 2) (m / (Dd + 1)) with ht_def
    have ht_pos : 0 < t :=
      lt_min (by norm_num)
        (div_pos hm_pos (by linarith))
    have ht_lt_one : t < 1 := by
      have h : t ≤ 1 / 2 := min_le_left _ _
      linarith
    have hsegment_le : ∀ s,
        (1 - t) * x i s + t * x' s ≤ J.M := by
      intro s
      have hdiff_le : |x' s - x i s| ≤ Dd :=
        Finset.single_le_sum
          (f := fun s => |x' s - x i s|)
          (fun s _ => abs_nonneg _) (Finset.mem_univ s)
      have ht_le : t ≤ m / (Dd + 1) := min_le_right _ _
      have hprod : t * (x' s - x i s) ≤ m := by
        have h1 : t * (x' s - x i s)
            ≤ t * |x' s - x i s| :=
          mul_le_mul_of_nonneg_left (le_abs_self _)
            ht_pos.le
        have h2 : t * |x' s - x i s|
            ≤ (m / (Dd + 1)) * Dd :=
          mul_le_mul ht_le hdiff_le (abs_nonneg _)
            (by
              refine div_nonneg hm_pos.le ?_
              linarith)
        have h3 : (m / (Dd + 1)) * Dd ≤ m := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith :
            (0 : ℝ) < Dd + 1)]
          nlinarith [hm_pos, hDd_nonneg]
        linarith
      have hgap := hm_le s
      have heq : (1 - t) * x i s + t * x' s
          = x i s + t * (x' s - x i s) := by ring
      rw [heq]
      linarith
    have hsegment_mem :
        ((1 - t) • x i + t • x')
          ∈ budgetWithDividends J.M p
              (jointWealth J p z i) := by
      refine ⟨fun s => ⟨?_, ?_⟩, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg
          (mul_nonneg (by linarith) (hx_nonneg i s))
          (mul_nonneg ht_pos.le (hx'_nonneg s))
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact hsegment_le s
      · rw [MaximumTheorem.val_lin]
        have h1 := mul_le_mul_of_nonneg_left (hx_val_le i)
          (by linarith : (0 : ℝ) ≤ 1 - t)
        have h2 := mul_le_mul_of_nonneg_left hx'_val
          ht_pos.le
        linarith
    have hopt := (hhouse i).2.2 _ hsegment_mem
    have hconcave := (utilityWithDividends_concave J.E i
      (sectorOutMid z) (sectorOutLeaf z)).2
      (x := x i) (y := x') (Set.mem_univ _) (Set.mem_univ _)
      (by linarith : (0 : ℝ) ≤ 1 - t) ht_pos.le (by ring)
    simp only [smul_eq_mul] at hconcave
    have hgain : 0 < t * (J.E.U i (planWithDividends J.E i
          (sectorOutMid z) (sectorOutLeaf z) x')
        - J.E.U i (planWithDividends J.E i
            (sectorOutMid z) (sectorOutLeaf z) (x i))) :=
      mul_pos ht_pos (sub_pos.mpr hbetter)
    linarith
  have htheta_le_one : ∀ i k, J.E.theta i k ≤ 1 := by
    intro i k
    have h := Finset.single_le_sum
      (f := fun j => J.E.theta j k)
      (fun j _ => (J.E.theta_pos j k).le) (Finset.mem_univ i)
    rw [J.E.theta_sum k] at h
    exact h
  have hrealloc_lt : ∀ i s, jointReallocate J p x i s < J.M := by
    intro i s
    cases s with
    | inl g => exact hx_lt i (Sum.inl g)
    | inr s =>
        cases s with
        | inl dg =>
            obtain ⟨d, g⟩ := dg
            exact hx_lt i (Sum.inr (Sum.inl (d, g)))
        | inr s =>
            cases s with
            | inl k =>
                show (if p (Sum.inr (Sum.inr (Sum.inl k))) = 0
                    then J.E.theta i k
                    else x i (Sum.inr (Sum.inr (Sum.inl k))))
                  < J.M
                split_ifs
                · have h1 := htheta_le_one i k
                  have h2 := hM.2.2
                  linarith
                · exact hx_lt i (Sum.inr (Sum.inr (Sum.inl k)))
            | inr dk =>
                obtain ⟨d, k⟩ := dk
                show (if p (Sum.inr (Sum.inr
                        (Sum.inr (d, k)))) = 0
                    then J.E.theta i k
                    else x i (Sum.inr (Sum.inr
                        (Sum.inr (d, k))))) < J.M
                split_ifs
                · have h1 := htheta_le_one i k
                  have h2 := hM.2.2
                  linarith
                · exact hx_lt i
                    (Sum.inr (Sum.inr (Sum.inr (d, k))))
  have hrealloc_val : ∀ i,
      MaximumTheorem.val p (jointReallocate J p x i)
        = jointWealth J p z i := by
    intro i
    have hval_eq : MaximumTheorem.val p
          (jointReallocate J p x i)
        = MaximumTheorem.val p (x i) := by
      unfold MaximumTheorem.val
      refine Finset.sum_congr rfl fun s _ => ?_
      cases s with
      | inl g => rfl
      | inr s =>
          cases s with
          | inl dg =>
              obtain ⟨d, g⟩ := dg
              rfl
          | inr s =>
              cases s with
              | inl k =>
                  show p (Sum.inr (Sum.inr (Sum.inl k)))
                      * (if p (Sum.inr (Sum.inr (Sum.inl k)))
                          = 0 then J.E.theta i k
                        else x i (Sum.inr (Sum.inr (Sum.inl k))))
                    = p (Sum.inr (Sum.inr (Sum.inl k)))
                      * x i (Sum.inr (Sum.inr (Sum.inl k)))
                  split_ifs with h
                  · rw [h]
                    ring
                  · rfl
              | inr dk =>
                  obtain ⟨d, k⟩ := dk
                  show p (Sum.inr (Sum.inr (Sum.inr (d, k))))
                      * (if p (Sum.inr (Sum.inr
                              (Sum.inr (d, k)))) = 0
                          then J.E.theta i k
                        else x i (Sum.inr (Sum.inr
                              (Sum.inr (d, k)))))
                    = p (Sum.inr (Sum.inr (Sum.inr (d, k))))
                      * x i (Sum.inr (Sum.inr (Sum.inr (d, k))))
                  split_ifs with h
                  · rw [h]
                    ring
                  · rfl
    rw [hval_eq]
    exact hexhaust i
  have hrealloc_plan : ∀ i,
      planWithDividends J.E i (sectorOutMid z)
          (sectorOutLeaf z) (jointReallocate J p x i)
        = planWithDividends J.E i (sectorOutMid z)
            (sectorOutLeaf z) (x i) := by
    intro i
    funext n g
    cases n with
    | inl _u => rfl
    | inr n =>
        cases n with
        | inl d =>
            show jointReallocate J p x i
                  (Sum.inr (Sum.inl (d, g)))
                + ∑ k, jointReallocate J p x i
                    (Sum.inr (Sum.inr (Sum.inl k)))
                    * sectorOutMid z k d g
              = x i (Sum.inr (Sum.inl (d, g)))
                + ∑ k, x i (Sum.inr (Sum.inr (Sum.inl k)))
                    * sectorOutMid z k d g
            congr 1
            refine Finset.sum_congr rfl fun k _ => ?_
            show (if p (Sum.inr (Sum.inr (Sum.inl k))) = 0
                  then J.E.theta i k
                  else x i (Sum.inr (Sum.inr (Sum.inl k))))
                * sectorOutMid z k d g
              = x i (Sum.inr (Sum.inr (Sum.inl k)))
                * sectorOutMid z k d g
            split_ifs with h
            · have hout : sectorOutMid z k d g = 0 := by
                rcases hdich0 k with hpos | hzero
                · rw [h] at hpos
                  exact absurd hpos (lt_irrefl 0)
                · exact hzero d g
              rw [hout]
              ring
            · rfl
        | inr de =>
            obtain ⟨d, e⟩ := de
            show J.E.endowLeaf i d e g
                + ∑ k, jointReallocate J p x i
                    (Sum.inr (Sum.inr (Sum.inr (d, k))))
                    * sectorOutLeaf z k d e g
              = J.E.endowLeaf i d e g
                + ∑ k, x i (Sum.inr (Sum.inr (Sum.inr (d, k))))
                    * sectorOutLeaf z k d e g
            congr 1
            refine Finset.sum_congr rfl fun k _ => ?_
            show (if p (Sum.inr (Sum.inr (Sum.inr (d, k))))
                  = 0 then J.E.theta i k
                  else x i (Sum.inr (Sum.inr (Sum.inr (d, k)))))
                * sectorOutLeaf z k d e g
              = x i (Sum.inr (Sum.inr (Sum.inr (d, k))))
                * sectorOutLeaf z k d e g
            split_ifs with h
            · have hout : sectorOutLeaf z k d e g = 0 := by
                rcases hdich1 d k with hpos | hzero
                · rw [h] at hpos
                  exact absurd hpos (lt_irrefl 0)
                · exact hzero e g
              rw [hout]
              ring
            · rfl
  have hrealloc_unboxed : ∀ i
      (x' : Commodity G D K -> ℝ),
      (∀ s, 0 ≤ x' s) ->
      MaximumTheorem.val p x' ≤ jointWealth J p z i ->
      J.E.U i (planWithDividends J.E i
          (sectorOutMid z) (sectorOutLeaf z) x')
        ≤ J.E.U i (planWithDividends J.E i
            (sectorOutMid z) (sectorOutLeaf z)
            (jointReallocate J p x i)) := by
    intro i x' hx'_nonneg hx'_val
    rw [hrealloc_plan i]
    exact hunboxed i x' hx'_nonneg hx'_val
  have hrealloc_strip0 : ∀ k,
      (∑ i, jointReallocate J p x i
        (Sum.inr (Sum.inr (Sum.inl k)))) = 1 := by
    intro k
    by_cases hp0 : p (Sum.inr (Sum.inr (Sum.inl k))) = 0
    · have hterm : ∀ i, jointReallocate J p x i
          (Sum.inr (Sum.inr (Sum.inl k))) = J.E.theta i k := by
        intro i
        show (if p (Sum.inr (Sum.inr (Sum.inl k))) = 0
            then J.E.theta i k
            else x i (Sum.inr (Sum.inr (Sum.inl k))))
          = J.E.theta i k
        rw [ite_eq_left hp0]
      rw [Finset.sum_congr rfl (fun i _ => hterm i)]
      exact J.E.theta_sum k
    · have hterm : ∀ i, jointReallocate J p x i
          (Sum.inr (Sum.inr (Sum.inl k)))
          = x i (Sum.inr (Sum.inr (Sum.inl k))) := by
        intro i
        show (if p (Sum.inr (Sum.inr (Sum.inl k))) = 0
            then J.E.theta i k
            else x i (Sum.inr (Sum.inr (Sum.inl k))))
          = x i (Sum.inr (Sum.inr (Sum.inl k)))
        rw [ite_eq_right hp0]
      rw [Finset.sum_congr rfl (fun i _ => hterm i)]
      exact hstrip0_exact_of_pos k
        (lt_of_le_of_ne (hp.1 _) (Ne.symm hp0))
  have hrealloc_strip1 : ∀ d k,
      (∑ i, jointReallocate J p x i
        (Sum.inr (Sum.inr (Sum.inr (d, k))))) = 1 := by
    intro d k
    by_cases hp0 : p (Sum.inr (Sum.inr (Sum.inr (d, k)))) = 0
    · have hterm : ∀ i, jointReallocate J p x i
          (Sum.inr (Sum.inr (Sum.inr (d, k))))
          = J.E.theta i k := by
        intro i
        show (if p (Sum.inr (Sum.inr (Sum.inr (d, k)))) = 0
            then J.E.theta i k
            else x i (Sum.inr (Sum.inr (Sum.inr (d, k)))))
          = J.E.theta i k
        rw [ite_eq_left hp0]
      rw [Finset.sum_congr rfl (fun i _ => hterm i)]
      exact J.E.theta_sum k
    · have hterm : ∀ i, jointReallocate J p x i
          (Sum.inr (Sum.inr (Sum.inr (d, k))))
          = x i (Sum.inr (Sum.inr (Sum.inr (d, k)))) := by
        intro i
        show (if p (Sum.inr (Sum.inr (Sum.inr (d, k)))) = 0
            then J.E.theta i k
            else x i (Sum.inr (Sum.inr (Sum.inr (d, k)))))
          = x i (Sum.inr (Sum.inr (Sum.inr (d, k))))
        rw [ite_eq_right hp0]
      rw [Finset.sum_congr rfl (fun i _ => hterm i)]
      exact hstrip1_exact_of_pos d k
        (lt_of_le_of_ne (hp.1 _) (Ne.symm hp0))
  have hrealloc_excess_zero : ∀ s,
      jointExcess J (jointReallocate J p x) z s = 0 := by
    intro s
    cases s with
    | inl g =>
        rw [jointExcess_root]
        have hagg : (∑ i, jointReallocate J p x i
              (Sum.inl g)) = ∑ i, x i (Sum.inl g) :=
          Finset.sum_congr rfl fun i _ => rfl
        rw [hagg]
        have h := hroot_exact g
        linarith
    | inr s =>
        cases s with
        | inl dg =>
            obtain ⟨d, g⟩ := dg
            rw [jointExcess_mid]
            have hagg : (∑ i, jointReallocate J p x i
                  (Sum.inr (Sum.inl (d, g))))
                = ∑ i, x i (Sum.inr (Sum.inl (d, g))) :=
              Finset.sum_congr rfl fun i _ => rfl
            rw [hagg]
            have h := hmid_exact d g
            linarith
        | inr s =>
            cases s with
            | inl k =>
                rw [jointExcess_strip0, hrealloc_strip0 k]
                ring
            | inr dk =>
                obtain ⟨d, k⟩ := dk
                rw [jointExcess_strip1, hrealloc_strip1 d k]
                ring
  have hrealloc_agg_mid : ∀ d g,
      (∑ i, planWithDividends J.E i
          (sectorOutMid z) (sectorOutLeaf z)
          (jointReallocate J p x i)
          (Sum.inr (Sum.inl d)) g)
        = ((∑ i, J.E.omegaMid i d g)
            - ∑ k, (z k).2.2.2.1 d g)
          + ∑ k, sectorOutMid z k d g := by
    intro d g
    have hplan : (∑ i, planWithDividends J.E i
          (sectorOutMid z) (sectorOutLeaf z)
          (jointReallocate J p x i)
          (Sum.inr (Sum.inl d)) g)
        = (∑ i, jointReallocate J p x i
              (Sum.inr (Sum.inl (d, g))))
          + ∑ k, (∑ i, jointReallocate J p x i
              (Sum.inr (Sum.inr (Sum.inl k))))
            * sectorOutMid z k d g := by
      have h0 : (∑ i, planWithDividends J.E i
            (sectorOutMid z) (sectorOutLeaf z)
            (jointReallocate J p x i)
            (Sum.inr (Sum.inl d)) g)
          = ∑ i, (jointReallocate J p x i
                (Sum.inr (Sum.inl (d, g)))
              + ∑ k, jointReallocate J p x i
                  (Sum.inr (Sum.inr (Sum.inl k)))
                * sectorOutMid z k d g) :=
        Finset.sum_congr rfl fun i _ => rfl
      rw [h0, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact (Finset.sum_mul _ _ _).symm
    rw [hplan]
    have hagg : (∑ i, jointReallocate J p x i
          (Sum.inr (Sum.inl (d, g))))
        = ∑ i, x i (Sum.inr (Sum.inl (d, g))) :=
      Finset.sum_congr rfl fun i _ => rfl
    rw [hagg]
    have hstrip : (∑ k, (∑ i, jointReallocate J p x i
          (Sum.inr (Sum.inr (Sum.inl k))))
        * sectorOutMid z k d g)
        = ∑ k, sectorOutMid z k d g := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hrealloc_strip0 k]
      ring
    rw [hstrip]
    have h := hmid_exact d g
    linarith
  have hrealloc_agg_leaf : ∀ d e g,
      (∑ i, planWithDividends J.E i
          (sectorOutMid z) (sectorOutLeaf z)
          (jointReallocate J p x i)
          (Sum.inr (Sum.inr (d, e))) g)
        = (∑ i, J.E.endowLeaf i d e g)
          + ∑ k, sectorOutLeaf z k d e g := by
    intro d e g
    have hplan : (∑ i, planWithDividends J.E i
          (sectorOutMid z) (sectorOutLeaf z)
          (jointReallocate J p x i)
          (Sum.inr (Sum.inr (d, e))) g)
        = (∑ i, J.E.endowLeaf i d e g)
          + ∑ k, (∑ i, jointReallocate J p x i
              (Sum.inr (Sum.inr (Sum.inr (d, k)))))
            * sectorOutLeaf z k d e g := by
      have h0 : (∑ i, planWithDividends J.E i
            (sectorOutMid z) (sectorOutLeaf z)
            (jointReallocate J p x i)
            (Sum.inr (Sum.inr (d, e))) g)
          = ∑ i, (J.E.endowLeaf i d e g
              + ∑ k, jointReallocate J p x i
                  (Sum.inr (Sum.inr (Sum.inr (d, k))))
                * sectorOutLeaf z k d e g) :=
        Finset.sum_congr rfl fun i _ => rfl
      rw [h0, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact (Finset.sum_mul _ _ _).symm
    rw [hplan]
    have hstrip : (∑ k, (∑ i, jointReallocate J p x i
          (Sum.inr (Sum.inr (Sum.inr (d, k)))))
        * sectorOutLeaf z k d e g)
        = ∑ k, sectorOutLeaf z k d e g := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hrealloc_strip1 d k]
      ring
    rw [hstrip]
  have hinvestment_req : ∀ k,
      (∀ g, (z k).2.2.1 g
        = reqRoot J.S.Δ (fun _ => J.S.stockRoot k)
            (fun _ => (z k).1) k g)
      ∧ ∀ d g, (z k).2.2.2.1 d g
          = reqMid J.S.Δ (fun _ => (z k).1)
              (fun _ => (z k).2.1) k d g := by
    intro k
    exact joint_sector_investment_eq_req J.S k
      (rootPrices p) (midPrices p) J.pLeaf
      (hsector k).1 (hsector k).2.1
      (fun g => hprice_root g) (fun d g => hprice_mid d g)
  exact ⟨hx_lt, hprice_root, hprice_mid, hdich0, hdich1,
    hexhaust, hunboxed, hroot_exact, hmid_exact,
    hstrip0_exact_of_pos, hstrip1_exact_of_pos,
    hrealloc_lt, hrealloc_val, hrealloc_plan,
    hrealloc_unboxed, hrealloc_excess_zero,
    hrealloc_agg_mid, hrealloc_agg_leaf, hinvestment_req⟩


/-- R6 headline, PROVED as stated under `jointBoxLarge` and
PARTIAL as a full joint equilibrium. Composing
`joint_excess_demand_equilibrium_exists` and
`joint_upgrade_of_boxLarge` by name: there are simplex
prices, capped feasible sector tuples maximising sector
profit at extracted root and intermediate prices and
supplied leaf prices with nonnegative profit and investment
equal to required minima, and boxed household bundles with
strictly positive wealth, strictly nonbinding box, budget
exhaustion and unboxed optimality, such that root and
intermediate goods prices are positive, strip prices obey
the dichotomy, root and intermediate goods and positive
price strips clear exactly, and the reallocated allocation
is strictly inside the box, has the same plan and value,
exhausts budgets, is unboxed optimal, and clears every
extended commodity exactly with exact aggregate plan
consumption. Leaf prices are supplied, the sector cap may
bind, cap affordability and `jointBoxLarge` are strong
named hypotheses, and sector profit receiver is NOWHERE. -/
theorem joint_boxLarge_equilibrium_exists
    (J : JointEconomy I K D L G) (hM : jointBoxLarge J) :
    ∃ (p : Commodity G D K -> ℝ)
      (z : K -> TreeTuple D L G)
      (x : I -> Commodity G D K -> ℝ),
      p ∈ GEOverlap.priceSimplex (Commodity G D K) ∧
      (∀ k, z k ∈ treeTupleSet J.S k ∧
        (∀ z' : TreeTuple D L G,
          z' ∈ treeTupleSet J.S k ->
          sectorProfit (rootPrices p) (midPrices p) J.pLeaf z'
            ≤ sectorProfit (rootPrices p) (midPrices p)
                J.pLeaf (z k)) ∧
        0 ≤ sectorProfit (rootPrices p) (midPrices p)
            J.pLeaf (z k)) ∧
      (∀ i, 0 < jointWealth J p z i ∧
        x i ∈ budgetWithDividends J.M p
            (jointWealth J p z i) ∧
        ∀ x' : Commodity G D K -> ℝ,
          x' ∈ budgetWithDividends J.M p
              (jointWealth J p z i) ->
          J.E.U i (planWithDividends J.E i
              (sectorOutMid z) (sectorOutLeaf z) x')
            ≤ J.E.U i (planWithDividends J.E i
                (sectorOutMid z) (sectorOutLeaf z) (x i))) ∧
      (∀ s, jointExcess J x z s ≤ 0) ∧
      (∀ i s, x i s < J.M) ∧
      (∀ g, 0 < p (Sum.inl g)) ∧
      (∀ d g, 0 < p (Sum.inr (Sum.inl (d, g)))) ∧
      (∀ k, 0 < p (Sum.inr (Sum.inr (Sum.inl k)))
        ∨ ∀ d g, sectorOutMid z k d g = 0) ∧
      (∀ d k, 0 < p (Sum.inr (Sum.inr (Sum.inr (d, k))))
        ∨ ∀ e g, sectorOutLeaf z k d e g = 0) ∧
      (∀ i, MaximumTheorem.val p (x i)
        = jointWealth J p z i) ∧
      (∀ i (x' : Commodity G D K -> ℝ),
        (∀ s, 0 ≤ x' s) ->
        MaximumTheorem.val p x' ≤ jointWealth J p z i ->
        J.E.U i (planWithDividends J.E i
            (sectorOutMid z) (sectorOutLeaf z) x')
          ≤ J.E.U i (planWithDividends J.E i
              (sectorOutMid z) (sectorOutLeaf z) (x i))) ∧
      (∀ g, (∑ i, x i (Sum.inl g)) + ∑ k, (z k).2.2.1 g
        = ∑ i, J.E.omegaRoot i g) ∧
      (∀ d g, (∑ i, x i (Sum.inr (Sum.inl (d, g))))
          + ∑ k, (z k).2.2.2.1 d g
        = ∑ i, J.E.omegaMid i d g) ∧
      (∀ i s, jointReallocate J p x i s < J.M) ∧
      (∀ i, MaximumTheorem.val p (jointReallocate J p x i)
        = jointWealth J p z i) ∧
      (∀ i, planWithDividends J.E i
          (sectorOutMid z) (sectorOutLeaf z)
          (jointReallocate J p x i)
        = planWithDividends J.E i
            (sectorOutMid z) (sectorOutLeaf z) (x i)) ∧
      (∀ s, jointExcess J (jointReallocate J p x) z s = 0) ∧
      (∀ d g, (∑ i, planWithDividends J.E i
            (sectorOutMid z) (sectorOutLeaf z)
            (jointReallocate J p x i)
            (Sum.inr (Sum.inl d)) g)
        = ((∑ i, J.E.omegaMid i d g)
            - ∑ k, (z k).2.2.2.1 d g)
          + ∑ k, sectorOutMid z k d g) ∧
      (∀ d e g, (∑ i, planWithDividends J.E i
            (sectorOutMid z) (sectorOutLeaf z)
            (jointReallocate J p x i)
            (Sum.inr (Sum.inr (d, e))) g)
        = (∑ i, J.E.endowLeaf i d e g)
          + ∑ k, sectorOutLeaf z k d e g) ∧
      (∀ k, (∀ g, (z k).2.2.1 g
          = reqRoot J.S.Δ (fun _ => J.S.stockRoot k)
              (fun _ => (z k).1) k g)
        ∧ ∀ d g, (z k).2.2.2.1 d g
            = reqMid J.S.Δ (fun _ => (z k).1)
                (fun _ => (z k).2.1) k d g) := by
  obtain ⟨p, z, x, hp, hsector, hhouse, hexcess, _hwal,
    _hroot, _hmid, _hstrip0, _hstrip1, _haggMid,
    _haggLeaf⟩ :=
    joint_excess_demand_equilibrium_exists J
  obtain ⟨hx_lt, hprice_root, hprice_mid, hdich0, hdich1,
    hexhaust, hunboxed, hroot_exact, hmid_exact,
    _hstrip0_pos, _hstrip1_pos, hrealloc_lt, hrealloc_val,
    hrealloc_plan, _hrealloc_unboxed, hrealloc_excess,
    hrealloc_agg_mid, hrealloc_agg_leaf,
    hinvestment_req⟩ :=
    joint_upgrade_of_boxLarge J hM hp hsector hhouse hexcess
  exact ⟨p, z, x, hp, hsector, hhouse, hexcess, hx_lt,
    hprice_root, hprice_mid, hdich0, hdich1, hexhaust,
    hunboxed, hroot_exact, hmid_exact, hrealloc_lt,
    hrealloc_val, hrealloc_plan, hrealloc_excess,
    hrealloc_agg_mid, hrealloc_agg_leaf, hinvestment_req⟩

/-- The witness economy satisfies `jointBoxLarge`: box bound
`10` exceeds total root endowment `2`, total intermediate
endowment `2` at every node, and strip supply one. -/
theorem jointWitness_boxLarge :
    jointBoxLarge jointWitnessEconomy := by
  refine ⟨fun g => ?_, fun d g => ?_, by norm_num
    [jointWitnessEconomy]⟩
  · norm_num [jointWitnessEconomy, witnessEconomy,
      Fin.sum_univ_two]
  · norm_num [jointWitnessEconomy, witnessEconomy,
      Fin.sum_univ_two]

/-- R6 witness, applying `joint_boxLarge_equilibrium_exists`
by name to `jointWitnessEconomy` with
`jointWitness_boxLarge` and retaining the conclusions with
witness numbers: simplex prices with positive root and
intermediate goods prices, strip price dichotomy with no
unconditional strip price positivity claimed, sector
feasibility and profit maximality at unit supplied leaf
prices with investment equal to required minima, strictly
positive wealth, strictly nonbinding box bound `10`, budget
exhaustion, unboxed optimality, exact root and intermediate
goods clearing against aggregate endowment `2`, and exact
clearing of every extended commodity after reallocation of
zero price strips to initial holdings one half. -/
theorem joint_witness_boxLarge :
    ∃ (p : Commodity Unit Bool Unit -> ℝ)
      (z : Unit -> TreeTuple Bool Bool Unit)
      (x : Fin 2 -> Commodity Unit Bool Unit -> ℝ),
      p ∈ GEOverlap.priceSimplex (Commodity Unit Bool Unit) ∧
      (∀ g, 0 < p (Sum.inl g)) ∧
      (∀ d g, 0 < p (Sum.inr (Sum.inl (d, g)))) ∧
      (∀ k, 0 < p (Sum.inr (Sum.inr (Sum.inl k)))
        ∨ ∀ d g, sectorOutMid z k d g = 0) ∧
      (∀ d k, 0 < p (Sum.inr (Sum.inr (Sum.inr (d, k))))
        ∨ ∀ e g, sectorOutLeaf z k d e g = 0) ∧
      (∀ k, z k ∈ treeTupleSet jointWitnessTech k ∧
        (∀ z' : TreeTuple Bool Bool Unit,
          z' ∈ treeTupleSet jointWitnessTech k ->
          sectorProfit (rootPrices p) (midPrices p)
              (fun _ _ _ => 1) z'
            ≤ sectorProfit (rootPrices p) (midPrices p)
                (fun _ _ _ => 1) (z k)) ∧
        (∀ g, (z k).2.2.1 g
          = reqRoot jointWitnessTech.Δ
              (fun _ => jointWitnessTech.stockRoot k)
              (fun _ => (z k).1) k g)) ∧
      (∀ i, 0 < jointWealth jointWitnessEconomy p z i ∧
        (∀ s, x i s < 10) ∧
        MaximumTheorem.val p (x i)
          = jointWealth jointWitnessEconomy p z i ∧
        ∀ x' : Commodity Unit Bool Unit -> ℝ,
          (∀ s, 0 ≤ x' s) ->
          MaximumTheorem.val p x'
            ≤ jointWealth jointWitnessEconomy p z i ->
          witnessEconomy.U i (planWithDividends
              witnessEconomy i (sectorOutMid z)
              (sectorOutLeaf z) x')
            ≤ witnessEconomy.U i (planWithDividends
                witnessEconomy i (sectorOutMid z)
                (sectorOutLeaf z) (x i))) ∧
      (∀ g, (∑ i, x i (Sum.inl g)) + ∑ k, (z k).2.2.1 g
        = 2) ∧
      (∀ d g, (∑ i, x i (Sum.inr (Sum.inl (d, g))))
          + ∑ k, (z k).2.2.2.1 d g = 2) ∧
      (∀ s, jointExcess jointWitnessEconomy
          (jointReallocate jointWitnessEconomy p x) z s
        = 0) ∧
      jointWitnessEconomy.M = 10 ∧
      (∀ k g, jointWitnessTech.cap k g = 1) ∧
      (∀ i k, witnessEconomy.theta i k = 1 / 2) ∧
      (∀ i g, witnessEconomy.omegaRoot i g = 1) := by
  obtain ⟨p, z, x, hp, hsector, hhouse, _hexcess, hx_lt,
    hprice_root, hprice_mid, hdich0, hdich1, hexhaust,
    hunboxed, hroot_exact, hmid_exact, _hrealloc_lt,
    _hrealloc_val, _hrealloc_plan, hrealloc_excess,
    _hrealloc_agg_mid, _hrealloc_agg_leaf,
    hinvestment_req⟩ :=
    joint_boxLarge_equilibrium_exists jointWitnessEconomy
      jointWitness_boxLarge
  refine ⟨p, z, x, hp, hprice_root, hprice_mid, hdich0,
    hdich1, fun k => ⟨(hsector k).1, (hsector k).2.1,
      (hinvestment_req k).1⟩,
    fun i => ⟨(hhouse i).1, fun s => hx_lt i s,
      hexhaust i, hunboxed i⟩,
    ?_, ?_, hrealloc_excess, rfl, fun k g => rfl,
    fun i k => rfl, fun i g => rfl⟩
  · intro g
    have h := hroot_exact g
    simpa [jointWitnessEconomy, witnessEconomy,
      Fin.sum_univ_two] using h
  · intro d g
    have h := hmid_exact d g
    simpa [jointWitnessEconomy, witnessEconomy,
      Fin.sum_univ_two] using h

/-- NEGATIVE, exactly one named hypothesis dropped:
`jointBoxLarge`, in its strip part `1 < J.M`. With box bound
`1 / 4` and two households, every boxed allocation has
aggregate root strip holding at most `1 / 2`, so exact
strip clearing against supply one is impossible regardless
of prices, optimality or sector choice. The box bound and
strip supply one are retained; only the box largeness
hypothesis fails, since `1 < 1 / 4` is false. Scope: this
shows the strip part of `jointBoxLarge` is load-bearing
for exact strip clearing inside the box, not that no
equilibrium notion with a smaller box could be defined. -/
theorem joint_boxLarge_NEGATIVE :
    ¬ (1 : ℝ) < 1 / 4 ∧
    ∀ x : Fin 2 -> Commodity Unit Bool Unit -> ℝ,
      (∀ i s, x i s ≤ 1 / 4) ->
      (∑ i, x i (Sum.inr (Sum.inr (Sum.inl ()))))
          ≤ 1 / 2 ∧
        ¬ (∑ i, x i (Sum.inr (Sum.inr (Sum.inl ())))) = 1 := by
  refine ⟨by norm_num, fun x hx => ⟨?_, ?_⟩⟩
  · rw [Fin.sum_univ_two]
    have h0 := hx 0 (Sum.inr (Sum.inr (Sum.inl ())))
    have h1 := hx 1 (Sum.inr (Sum.inr (Sum.inl ())))
    linarith
  · intro h
    rw [Fin.sum_univ_two] at h
    have h0 := hx 0 (Sum.inr (Sum.inr (Sum.inl ())))
    have h1 := hx 1 (Sum.inr (Sum.inr (Sum.inl ())))
    linarith

/-! R6 closing limits. Proved in this round under
`jointBoxLarge`: strictly nonbinding box at the equilibrium
allocation, positive root and intermediate goods prices,
strip price dichotomy with zero price only at identically
zero sector output, budget exhaustion, unboxed household
optimality by segment and concavity, exact root and
intermediate goods clearing, exact clearing at positive
price strips, exact clearing of every extended commodity
after labelled reallocation of zero price strips to initial
holdings with plan and value unchanged, exact aggregate
plan consumption, sector investment equal to required
minima at the given profit maximiser, the witness applying
the headline by name, and the box largeness NEGATIVE with
exactly that hypothesis dropped. PARTIAL as a full joint
equilibrium and OPEN: endogenous leaf prices, uncapped
sector choice where the cap may bind, deriving cap
affordability or `jointBoxLarge` from primitives, positive
strip prices without a positive output hypothesis, exact
strip clearing for the original allocation at zero strip
prices, resale and rebalancing with intermediate node
budgets and Euler equations, and receivers for sector
profit, output buyers and investment suppliers. No quantity
is paid twice in this round: investment is charged once in
wealth, output is paid in kind once through the strips,
reallocated zero price strips change neither plan nor
value, and sector profit is accounting only with receiver
NOWHERE. -/

/-! ### R7: cap large nonbinding, uncapped sector choice

Status: PROVED as stated under the named cap hypothesis
`sectorCapLarge`, PARTIAL as a full joint equilibrium. This
round removes the sector investment cap where the cap is
large relative to the value of the output bound at the
prices in question. It does not derive endogenous leaf
prices: leaf goods are not in the extended commodity space,
leaf consumption in the plan is leaf endowment plus strip
holdings times sector leaf output with no leaf consumption
choice and no leaf budget charge, so there is no household
leaf demand from which a leaf price could be derived in
this model. Leaf prices remain supplied nonnegative
primitives entering `sectorProfit` only. Deriving them
needs a leaf goods market, which is a different model and
remains OPEN.

The argument has three steps, each composing an existing
result by name. First, `treeFeasible_mix` is convexity of
the uncapped feasible set, obtained from
`treeTupleSet_convex` by name at an enlarged cap that
contains both tuples; the cap is the only difference
between the two sets. Second,
`sectorProfit_add_investment_le` bounds profit plus both
investment cost terms by `sectorOutputValueBound`, the
value of the primitive output bound at intermediate and
leaf prices, using `Φ_bound` coordinate by coordinate.
Hence a profit nonnegative tuple at positive root and
intermediate prices invests strictly below any cap whose
value at those prices exceeds the output bound value:
investment at or above such a cap would cost more than
the whole output value bound and force profit negative.
Third, `sector_uncapped_of_capSlack` is the segment
argument: a capped profit maximiser strictly below the
cap at both legs also maximises over every uncapped
feasible tuple, because a small convex combination toward
any uncapped tuple stays capped feasible by strict slack,
its profit is the same combination by `sectorProfit_mix`
by name, and capped maximality then bounds the target.
`sector_capLarge_best_response` composes
`sector_best_response` by name with the second and third
steps: under `sectorCapLarge` there is a capped feasible
tuple with nonnegative profit and required minimum
investment which is strictly below the cap at both legs
and maximises profit over all uncapped feasible tuples.
The cap is nonbinding there in the exact sense that
removing it does not change the maximiser or the maximum.

Joint form. `joint_sector_uncapped_of_capSlack` applies
the segment step sector by sector at the extracted root
and intermediate prices and the supplied leaf prices.
`joint_boxLarge_capSlack_uncapped` composes
`joint_boxLarge_equilibrium_exists` by name and retains
simplex prices, capped sector maximality, positive root
and intermediate goods prices and exact root and
intermediate goods clearing, together with the conditional
conclusion that if the equilibrium sector investment is
strictly below the cap at both legs then every sector
tuple maximises profit over all uncapped feasible tuples
at those prices. Slack at the joint equilibrium is not
derived: cap affordability bounds the holdings weighted
cap below goods endowments, so a cap large in the
`sectorCapLarge` sense at equilibrium prices is not
available from the joint primitives, and whether the cap
binds at the joint equilibrium remains OPEN. The sector
theorem is where cap largeness is proved to make the cap
nonbinding; the joint theorem is exactly the conditional
upgrade and no more.

Leak table, R7. No new quantity is introduced.
* Sector output value inside `sectorProfit` and inside
  `sectorOutputValueBound`: accounting bound only, output
  buyer NOWHERE. The bound value is not paid to anyone.
* Sector investment cost inside `sectorProfit`:
  accounting only, investment supplier NOWHERE, and in
  the joint form investment is still PAID once by initial
  owners through the wealth deduction, not again here.
* Sector profit: receiver NOWHERE. Leaf price value,
  stock slack value, initial stock payment and terminal
  stock value: NOWHERE. Removing the cap in the
  conclusion creates no payment: the maximiser and the
  maximum are unchanged, so every quantity CANCELS
  between the capped and uncapped statements. -/

/-- Convexity of the uncapped feasible set, composing
`treeTupleSet_convex` by name at an enlarged cap containing
both tuples. The enlarged cap is a proof device only; no
cap hypothesis is imposed on the conclusion. -/
theorem treeFeasible_mix (S : SectorTech K D L G) (k : K)
    {z w : TreeTuple D L G} (hz : treeFeasible S k z)
    (hw : treeFeasible S k w) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) :
    treeFeasible S k (a • z + b • w) := by
  have hzR : ∀ g, 0 ≤ z.2.2.1 g := hz.2.2.1
  have hwR : ∀ g, 0 ≤ w.2.2.1 g := hw.2.2.1
  have hzM : ∀ d g, 0 ≤ z.2.2.2.1 d g := hz.2.2.2.1
  have hwM : ∀ d g, 0 ≤ w.2.2.2.1 d g := hw.2.2.2.1
  set C : G -> ℝ := fun g => z.2.2.1 g + w.2.2.1 g
    + ∑ d, (z.2.2.2.1 d g + w.2.2.2.1 d g) with hC
  have hCnn : ∀ g, 0 ≤ C g := by
    intro g
    refine add_nonneg (add_nonneg (hzR g) (hwR g)) ?_
    exact Finset.sum_nonneg fun d _ =>
      add_nonneg (hzM d g) (hwM d g)
  let S' : SectorTech K D L G :=
    { S with
      cap := fun _ g => C g
      cap_nonneg := fun _ g => hCnn g }
  have hsum_nn : ∀ g,
      0 ≤ ∑ d, (z.2.2.2.1 d g + w.2.2.2.1 d g) :=
    fun g => Finset.sum_nonneg fun d _ =>
      add_nonneg (hzM d g) (hwM d g)
  have hz_mem : z ∈ treeTupleSet S' k := by
    rw [mem_treeTupleSet]
    refine ⟨hz, fun g => ?_, fun d g => ?_⟩
    · show z.2.2.1 g ≤ C g
      have h := hsum_nn g
      have h2 := hwR g
      simp only [hC]
      linarith
    · show z.2.2.2.1 d g ≤ C g
      have hsingle : z.2.2.2.1 d g + w.2.2.2.1 d g
          ≤ ∑ d', (z.2.2.2.1 d' g + w.2.2.2.1 d' g) :=
        Finset.single_le_sum
          (fun d' _ => add_nonneg (hzM d' g) (hwM d' g))
          (Finset.mem_univ d)
      have h2 := hwM d g
      have h3 := add_nonneg (hzR g) (hwR g)
      simp only [hC]
      linarith
  have hw_mem : w ∈ treeTupleSet S' k := by
    rw [mem_treeTupleSet]
    refine ⟨hw, fun g => ?_, fun d g => ?_⟩
    · show w.2.2.1 g ≤ C g
      have h := hsum_nn g
      have h2 := hzR g
      simp only [hC]
      linarith
    · show w.2.2.2.1 d g ≤ C g
      have hsingle : z.2.2.2.1 d g + w.2.2.2.1 d g
          ≤ ∑ d', (z.2.2.2.1 d' g + w.2.2.2.1 d' g) :=
        Finset.single_le_sum
          (fun d' _ => add_nonneg (hzM d' g) (hwM d' g))
          (Finset.mem_univ d)
      have h2 := hzM d g
      have h3 := add_nonneg (hzR g) (hwR g)
      simp only [hC]
      linarith
  have hmix := treeTupleSet_convex S' k hz_mem hw_mem ha hb hab
  exact (mem_treeTupleSet.mp hmix).1

/-- Value of the primitive output bound at intermediate and
leaf prices. Accounting bound only: output buyer NOWHERE,
and this value is paid to no one. -/
def sectorOutputValueBound (S : SectorTech K D L G) (k : K)
    (pMid : D -> G -> ℝ) (pLeaf : D -> L -> G -> ℝ) : ℝ :=
  (∑ d, ∑ g, pMid d g * S.bound k g)
    + ∑ d, ∑ e, ∑ g, pLeaf d e g * S.bound k g

/-- Cap large at given prices: the cap value at root prices
and at every intermediate price exceeds the whole output
bound value. Strong named hypothesis on the cap relative
to prices and the output bound; not derived from sector
primitives, and in the joint economy it is not asserted at
equilibrium prices. -/
def sectorCapLarge (S : SectorTech K D L G) (k : K)
    (pRoot : G -> ℝ) (pMid : D -> G -> ℝ)
    (pLeaf : D -> L -> G -> ℝ) : Prop :=
  (∀ g, sectorOutputValueBound S k pMid pLeaf
      < pRoot g * S.cap k g)
    ∧ ∀ d g, sectorOutputValueBound S k pMid pLeaf
      < pMid d g * S.cap k g

/-- Profit plus both investment cost terms is at most the
output bound value, for every uncapped feasible tuple at
nonnegative intermediate and leaf prices. Root prices are
unrestricted here because the root investment term is
carried on the left. -/
theorem sectorProfit_add_investment_le (S : SectorTech K D L G)
    (k : K) {z : TreeTuple D L G} (hz : treeFeasible S k z)
    (pRoot : G -> ℝ) {pMid : D -> G -> ℝ}
    {pLeaf : D -> L -> G -> ℝ}
    (hpMid : ∀ d g, 0 ≤ pMid d g)
    (hpLeaf : ∀ d e g, 0 ≤ pLeaf d e g) :
    sectorProfit pRoot pMid pLeaf z
        + (∑ g, pRoot g * z.2.2.1 g)
        + (∑ d, ∑ g, pMid d g * z.2.2.2.1 d g)
      ≤ sectorOutputValueBound S k pMid pLeaf := by
  have hmid : (∑ d, ∑ g, pMid d g * z.2.2.2.2.1 d g)
      ≤ ∑ d, ∑ g, pMid d g * S.bound k g :=
    Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun g _ =>
      mul_le_mul_of_nonneg_left
        (S.Φ_bound k (z.1 d) 0 _ (hz.2.2.2.2.1 d) g)
        (hpMid d g)
  have hleaf : (∑ d, ∑ e, ∑ g, pLeaf d e g * z.2.2.2.2.2 d e g)
      ≤ ∑ d, ∑ e, ∑ g, pLeaf d e g * S.bound k g :=
    Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun e _ =>
      Finset.sum_le_sum fun g _ =>
        mul_le_mul_of_nonneg_left
          (S.Φ_bound k (z.2.1 d e) 0 _
            (hz.2.2.2.2.2.1 d e) g)
          (hpLeaf d e g)
  unfold sectorProfit sectorOutputValueBound
  linarith

/-- Profit is at most the output bound value less one root
investment coordinate cost, at nonnegative prices. -/
theorem sectorProfit_le_bound_sub_root (S : SectorTech K D L G)
    (k : K) {z : TreeTuple D L G} (hz : treeFeasible S k z)
    {pRoot : G -> ℝ} {pMid : D -> G -> ℝ}
    {pLeaf : D -> L -> G -> ℝ}
    (hpRoot : ∀ g, 0 ≤ pRoot g) (hpMid : ∀ d g, 0 ≤ pMid d g)
    (hpLeaf : ∀ d e g, 0 ≤ pLeaf d e g) (g : G) :
    sectorProfit pRoot pMid pLeaf z
      ≤ sectorOutputValueBound S k pMid pLeaf
        - pRoot g * z.2.2.1 g := by
  have hmain := sectorProfit_add_investment_le S k hz pRoot
    hpMid hpLeaf
  have hsingle : pRoot g * z.2.2.1 g
      ≤ ∑ g', pRoot g' * z.2.2.1 g' :=
    Finset.single_le_sum
      (fun g' _ => mul_nonneg (hpRoot g') (hz.2.2.1 g'))
      (Finset.mem_univ g)
  have hmid_nn : 0 ≤ ∑ d, ∑ g', pMid d g' * z.2.2.2.1 d g' :=
    Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun g' _ =>
      mul_nonneg (hpMid d g') (hz.2.2.2.1 d g')
  linarith

/-- Profit is at most the output bound value less one
intermediate investment coordinate cost, at nonnegative
prices. -/
theorem sectorProfit_le_bound_sub_mid (S : SectorTech K D L G)
    (k : K) {z : TreeTuple D L G} (hz : treeFeasible S k z)
    {pRoot : G -> ℝ} {pMid : D -> G -> ℝ}
    {pLeaf : D -> L -> G -> ℝ}
    (hpRoot : ∀ g, 0 ≤ pRoot g) (hpMid : ∀ d g, 0 ≤ pMid d g)
    (hpLeaf : ∀ d e g, 0 ≤ pLeaf d e g) (d : D) (g : G) :
    sectorProfit pRoot pMid pLeaf z
      ≤ sectorOutputValueBound S k pMid pLeaf
        - pMid d g * z.2.2.2.1 d g := by
  have hmain := sectorProfit_add_investment_le S k hz pRoot
    hpMid hpLeaf
  have hsingle_g : pMid d g * z.2.2.2.1 d g
      ≤ ∑ g', pMid d g' * z.2.2.2.1 d g' :=
    Finset.single_le_sum
      (fun g' _ => mul_nonneg (hpMid d g') (hz.2.2.2.1 d g'))
      (Finset.mem_univ g)
  have hsingle_d : (∑ g', pMid d g' * z.2.2.2.1 d g')
      ≤ ∑ d', ∑ g', pMid d' g' * z.2.2.2.1 d' g' :=
    Finset.single_le_sum
      (fun d' _ => Finset.sum_nonneg fun g' _ =>
        mul_nonneg (hpMid d' g') (hz.2.2.2.1 d' g'))
      (Finset.mem_univ d)
  have hroot_nn : 0 ≤ ∑ g', pRoot g' * z.2.2.1 g' :=
    Finset.sum_nonneg fun g' _ =>
      mul_nonneg (hpRoot g') (hz.2.2.1 g')
  linarith

/-- Segment step: a capped profit maximiser strictly below
the cap at both investment legs maximises profit over
every uncapped feasible tuple. No price sign hypothesis is
needed; strict slack and convexity of the uncapped feasible
set, composing `treeFeasible_mix` and `sectorProfit_mix`
by name, are the whole argument. -/
theorem sector_uncapped_of_capSlack (S : SectorTech K D L G)
    (k : K) (pRoot : G -> ℝ) (pMid : D -> G -> ℝ)
    (pLeaf : D -> L -> G -> ℝ) {z : TreeTuple D L G}
    (hz : z ∈ treeTupleSet S k)
    (hmax : ∀ z' : TreeTuple D L G, z' ∈ treeTupleSet S k ->
      sectorProfit pRoot pMid pLeaf z'
        ≤ sectorProfit pRoot pMid pLeaf z)
    (hslackR : ∀ g, z.2.2.1 g < S.cap k g)
    (hslackM : ∀ d g, z.2.2.2.1 d g < S.cap k g)
    {w : TreeTuple D L G} (hw : treeFeasible S k w) :
    sectorProfit pRoot pMid pLeaf w
      ≤ sectorProfit pRoot pMid pLeaf z := by
  by_contra hlt
  push Not at hlt
  have hz_feas : treeFeasible S k z :=
    (mem_treeTupleSet.mp hz).1
  set ratioR : G -> ℝ := fun g =>
    w.2.2.1 g / (S.cap k g - z.2.2.1 g) with hratioR
  set ratioM : D -> G -> ℝ := fun d g =>
    w.2.2.2.1 d g / (S.cap k g - z.2.2.2.1 d g) with hratioM
  set Dden : ℝ := 1 + (∑ g, ratioR g)
    + ∑ d, ∑ g, ratioM d g with hDden
  have hratioR_nn : ∀ g, 0 ≤ ratioR g :=
    fun g => div_nonneg (hw.2.2.1 g)
      (sub_pos.mpr (hslackR g)).le
  have hratioM_nn : ∀ d g, 0 ≤ ratioM d g :=
    fun d g => div_nonneg (hw.2.2.2.1 d g)
      (sub_pos.mpr (hslackM d g)).le
  have hsumR_nn : 0 ≤ ∑ g, ratioR g :=
    Finset.sum_nonneg fun g _ => hratioR_nn g
  have hsumM_nn : 0 ≤ ∑ d, ∑ g, ratioM d g :=
    Finset.sum_nonneg fun d _ =>
      Finset.sum_nonneg fun g _ => hratioM_nn d g
  have hDden_pos : 0 < Dden := by
    simp only [hDden]
    linarith
  have hDden_ge_one : 1 ≤ Dden := by
    simp only [hDden]
    linarith
  set t : ℝ := 1 / Dden with ht
  have ht_pos : 0 < t := by
    rw [ht]
    exact one_div_pos.mpr hDden_pos
  have ht_le_one : t ≤ 1 := by
    rw [ht]
    exact div_le_one_of_le₀ hDden_ge_one hDden_pos.le
  have ht_ratioR : ∀ g, t * ratioR g ≤ 1 := by
    intro g
    have hle : ratioR g ≤ Dden := by
      have hsingle : ratioR g ≤ ∑ g', ratioR g' :=
        Finset.single_le_sum (fun g' _ => hratioR_nn g')
          (Finset.mem_univ g)
      simp only [hDden]
      linarith
    have heq : t * ratioR g = ratioR g / Dden := by
      rw [ht]
      ring
    rw [heq]
    exact div_le_one_of_le₀ hle hDden_pos.le
  have ht_ratioM : ∀ d g, t * ratioM d g ≤ 1 := by
    intro d g
    have hle : ratioM d g ≤ Dden := by
      have hsingle_g : ratioM d g ≤ ∑ g', ratioM d g' :=
        Finset.single_le_sum (fun g' _ => hratioM_nn d g')
          (Finset.mem_univ g)
      have hsingle_d : (∑ g', ratioM d g')
          ≤ ∑ d', ∑ g', ratioM d' g' :=
        Finset.single_le_sum
          (fun d' _ => Finset.sum_nonneg fun g' _ =>
            hratioM_nn d' g')
          (Finset.mem_univ d)
      simp only [hDden]
      linarith
    have heq : t * ratioM d g = ratioM d g / Dden := by
      rw [ht]
      ring
    rw [heq]
    exact div_le_one_of_le₀ hle hDden_pos.le
  have hcapR_mix : ∀ g,
      ((1 - t) • z + t • w).2.2.1 g ≤ S.cap k g := by
    intro g
    have hcoord : ((1 - t) • z + t • w).2.2.1 g
        = (1 - t) * z.2.2.1 g + t * w.2.2.1 g := by
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
    rw [hcoord]
    have hslack_pos : 0 < S.cap k g - z.2.2.1 g :=
      sub_pos.mpr (hslackR g)
    have htw : t * w.2.2.1 g
        = (t * ratioR g) * (S.cap k g - z.2.2.1 g) := by
      have hslack_ne : S.cap k g - z.2.2.1 g ≠ 0 :=
        ne_of_gt hslack_pos
      simp only [hratioR]
      field_simp
    have htw_le : t * w.2.2.1 g
        ≤ S.cap k g - z.2.2.1 g := by
      rw [htw]
      exact mul_le_of_le_one_left hslack_pos.le
        (ht_ratioR g)
    have hz_le : (1 - t) * z.2.2.1 g ≤ z.2.2.1 g :=
      mul_le_of_le_one_left (hz_feas.2.2.1 g)
        (by linarith : 1 - t ≤ 1)
    linarith
  have hcapM_mix : ∀ d g,
      ((1 - t) • z + t • w).2.2.2.1 d g ≤ S.cap k g := by
    intro d g
    have hcoord : ((1 - t) • z + t • w).2.2.2.1 d g
        = (1 - t) * z.2.2.2.1 d g + t * w.2.2.2.1 d g := by
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
    rw [hcoord]
    have hslack_pos : 0 < S.cap k g - z.2.2.2.1 d g :=
      sub_pos.mpr (hslackM d g)
    have htw : t * w.2.2.2.1 d g
        = (t * ratioM d g) * (S.cap k g - z.2.2.2.1 d g) := by
      have hslack_ne : S.cap k g - z.2.2.2.1 d g ≠ 0 :=
        ne_of_gt hslack_pos
      simp only [hratioM]
      field_simp
    have htw_le : t * w.2.2.2.1 d g
        ≤ S.cap k g - z.2.2.2.1 d g := by
      rw [htw]
      exact mul_le_of_le_one_left hslack_pos.le
        (ht_ratioM d g)
    have hz_le : (1 - t) * z.2.2.2.1 d g ≤ z.2.2.2.1 d g :=
      mul_le_of_le_one_left (hz_feas.2.2.2.1 d g)
        (by linarith : 1 - t ≤ 1)
    linarith
  have hmix_mem : (1 - t) • z + t • w ∈ treeTupleSet S k := by
    rw [mem_treeTupleSet]
    refine ⟨treeFeasible_mix S k hz_feas hw
      (by linarith : 0 ≤ 1 - t) ht_pos.le (by ring),
      hcapR_mix, hcapM_mix⟩
  have hmix_le := hmax _ hmix_mem
  rw [sectorProfit_mix] at hmix_le
  have hgain : 0 < t * (sectorProfit pRoot pMid pLeaf w
      - sectorProfit pRoot pMid pLeaf z) :=
    mul_pos ht_pos (sub_pos.mpr hlt)
  linarith

/-- **Cap large sector best response, cap nonbinding.**
PROVED as stated under `sectorCapLarge`, PARTIAL as sector
choice in the joint economy. Composing
`sector_best_response` by name: the capped maximiser has
nonnegative profit, invests exactly the required minima,
is strictly below the cap at both legs, and maximises
profit over every uncapped feasible tuple, so removing
the cap changes neither the maximiser nor the maximum.
Prices are supplied, leaf prices included; output buyer,
investment supplier and profit receiver are NOWHERE. -/
theorem sector_capLarge_best_response (S : SectorTech K D L G)
    (k : K) (pRoot : G -> ℝ) (pMid : D -> G -> ℝ)
    (pLeaf : D -> L -> G -> ℝ)
    (hpRoot : ∀ g, 0 < pRoot g) (hpMid : ∀ d g, 0 < pMid d g)
    (hpLeaf : ∀ d e g, 0 ≤ pLeaf d e g)
    (hcap : sectorCapLarge S k pRoot pMid pLeaf) :
    ∃ z : TreeTuple D L G, z ∈ treeTupleSet S k ∧
      (∀ w : TreeTuple D L G, treeFeasible S k w ->
        sectorProfit pRoot pMid pLeaf w
          ≤ sectorProfit pRoot pMid pLeaf z) ∧
      0 ≤ sectorProfit pRoot pMid pLeaf z ∧
      (∀ g, z.2.2.1 g < S.cap k g) ∧
      (∀ d g, z.2.2.2.1 d g < S.cap k g) ∧
      (∀ g, z.2.2.1 g
        = reqRoot S.Δ (fun _ => S.stockRoot k) (fun _ => z.1)
            k g) ∧
      ∀ d g, z.2.2.2.1 d g
        = reqMid S.Δ (fun _ => z.1) (fun _ => z.2.1) k d g := by
  obtain ⟨z, hz, hmax, hprofit, hreqR, hreqM⟩ :=
    sector_best_response S k pRoot pMid pLeaf hpRoot hpMid
      hpLeaf
  have hz_feas : treeFeasible S k z :=
    (mem_treeTupleSet.mp hz).1
  have hslackR : ∀ g, z.2.2.1 g < S.cap k g := by
    intro g
    have hle := sectorProfit_le_bound_sub_root S k hz_feas
      (fun g' => (hpRoot g').le) (fun d g' => (hpMid d g').le)
      hpLeaf g
    have hlt : pRoot g * z.2.2.1 g < pRoot g * S.cap k g := by
      have hcap_g := hcap.1 g
      linarith
    exact lt_of_mul_lt_mul_left hlt (hpRoot g).le
  have hslackM : ∀ d g, z.2.2.2.1 d g < S.cap k g := by
    intro d g
    have hle := sectorProfit_le_bound_sub_mid S k hz_feas
      (fun g' => (hpRoot g').le) (fun d' g' => (hpMid d' g').le)
      hpLeaf d g
    have hlt : pMid d g * z.2.2.2.1 d g
        < pMid d g * S.cap k g := by
      have hcap_dg := hcap.2 d g
      linarith
    exact lt_of_mul_lt_mul_left hlt (hpMid d g).le
  refine ⟨z, hz, fun w hw =>
    sector_uncapped_of_capSlack S k pRoot pMid pLeaf hz hmax
      hslackR hslackM hw, hprofit, hslackR, hslackM, hreqR,
    hreqM⟩

/-- Witness technology for the cap large round:
`sectorWitnessTech` with cap raised from one to `100`,
every other field unchanged, so the output bound is still
`10` and the output bound value at unit prices is `60`,
below cap value `100`. -/
def sectorCapLargeWitnessTech : SectorTech Unit Bool Bool Unit :=
  { sectorWitnessTech with
    cap := fun _ _ => 100
    cap_nonneg := fun _ _ => by norm_num }

/-- The witness technology satisfies `sectorCapLarge` at
unit prices: output bound value `60` is below cap value
`100` at the root and at every intermediate node. -/
theorem sectorCapLargeWitness_capLarge :
    sectorCapLarge sectorCapLargeWitnessTech ()
      (fun _ => 1) (fun _ _ => 1) (fun _ _ _ => 1) := by
  constructor
  · intro g
    simp only [sectorOutputValueBound, Finset.univ_unique,
      Finset.sum_singleton, Fintype.sum_bool]
    norm_num [sectorCapLargeWitnessTech, sectorWitnessTech]
  · intro d g
    simp only [sectorOutputValueBound, Finset.univ_unique,
      Finset.sum_singleton, Fintype.sum_bool]
    norm_num [sectorCapLargeWitnessTech, sectorWitnessTech]

/-- R7 witness, applying `sector_capLarge_best_response`
by name to `sectorCapLargeWitnessTech` at unit prices with
`sectorCapLargeWitness_capLarge`: the maximiser is capped
feasible with cap `100`, strictly below the cap at both
legs, invests the required minima, and maximises profit
over every uncapped feasible tuple. Profit is at least
`7`, since the comparator tuple with stocks `3 / 2` and
`7 / 4`, unit investment at both legs and output equal to
stock is uncapped feasible with profit `7`, the same
comparator as in `sectorWitness_best_response`. -/
theorem sector_capLarge_witness :
    ∃ z : TreeTuple Bool Bool Unit,
      z ∈ treeTupleSet sectorCapLargeWitnessTech () ∧
      (∀ w : TreeTuple Bool Bool Unit,
        treeFeasible sectorCapLargeWitnessTech () w ->
        sectorProfit (fun _ => 1) (fun _ _ => 1)
            (fun _ _ _ => 1) w
          ≤ sectorProfit (fun _ => 1) (fun _ _ => 1)
              (fun _ _ _ => 1) z) ∧
      7 ≤ sectorProfit (fun _ => 1) (fun _ _ => 1)
          (fun _ _ _ => 1) z ∧
      (∀ g, z.2.2.1 g < 100) ∧
      (∀ d g, z.2.2.2.1 d g < 100) ∧
      ∀ k g, sectorCapLargeWitnessTech.cap k g = 100 := by
  obtain ⟨z, hz, huncapped, _hprofit, hslackR, hslackM,
    _hreqR, _hreqM⟩ :=
    sector_capLarge_best_response sectorCapLargeWitnessTech ()
      (fun _ => 1) (fun _ _ => 1) (fun _ _ _ => 1)
      (fun _ => one_pos) (fun _ _ => one_pos)
      (fun _ _ _ => zero_le_one)
      sectorCapLargeWitness_capLarge
  have hcomp_feas : treeFeasible sectorCapLargeWitnessTech ()
      ((fun _ _ => 3 / 2), (fun _ _ _ => 7 / 4), (fun _ => 1),
        (fun _ _ => 1), (fun _ _ => 3 / 2),
        (fun _ _ _ => 7 / 4)) := by
    refine ⟨fun d g => by norm_num, fun d e g => by norm_num,
      fun g => zero_le_one, fun d g => zero_le_one,
      fun d => ?_, fun d e => ?_, fun d g => ?_,
      fun d e g => ?_⟩
    · intro g
      exact ⟨by norm_num, le_refl _, by norm_num⟩
    · intro g
      exact ⟨by norm_num, le_refl _, by norm_num⟩
    · show (3 / 2 : ℝ) ≤ 1 / 2 + 1
      norm_num
    · show (7 / 4 : ℝ) ≤ 3 / 2 / 2 + 1
      norm_num
  have hcomp_profit : sectorProfit (fun _ : Unit => (1 : ℝ))
        (fun _ : Bool => fun _ : Unit => (1 : ℝ))
        (fun _ : Bool => fun _ : Bool => fun _ : Unit => (1 : ℝ))
        (((fun _ _ => 3 / 2), (fun _ _ _ => 7 / 4), (fun _ => 1),
          (fun _ _ => 1), (fun _ _ => 3 / 2),
          (fun _ _ _ => 7 / 4)) : TreeTuple Bool Bool Unit)
        = 7 := by
    simp only [sectorProfit, Finset.univ_unique,
      Finset.sum_singleton, Fintype.sum_bool]
    norm_num
  refine ⟨z, hz, huncapped, ?_, hslackR, hslackM,
    fun k g => rfl⟩
  rw [← hcomp_profit]
  exact huncapped _ hcomp_feas

/-- NEGATIVE, exactly one named hypothesis dropped:
`sectorCapLarge`. Prices are unit and positive and leaf
prices are unit and nonnegative, as in the witness, but
the technology is `sectorWitnessTech` with cap one, where
the output bound value `60` is not below cap value one.
Every capped feasible tuple has profit at most `7`,
composing `sectorWitness_profit_le` by name, while the
uncapped feasible tuple with intermediate stock `3 / 2`,
leaf stock `11 / 4`, root investment one, intermediate
investment two at every node and output equal to stock
has profit `9` and is not capped feasible. So the capped
maximum is not the uncapped maximum there: cap largeness,
or strict slack at the maximiser, is load-bearing for
uncapped sector choice. Scope: this does not show the cap
binds at every joint equilibrium, only that uncapped
optimality cannot be derived without a cap hypothesis. -/
theorem sector_capLarge_NEGATIVE :
    ¬ sectorCapLarge sectorWitnessTech ()
        (fun _ => 1) (fun _ _ => 1) (fun _ _ _ => 1) ∧
    (∀ z : TreeTuple Bool Bool Unit,
      z ∈ treeTupleSet sectorWitnessTech () ->
      sectorProfit (fun _ => 1) (fun _ _ => 1)
          (fun _ _ _ => 1) z ≤ 7) ∧
    ∃ w : TreeTuple Bool Bool Unit,
      treeFeasible sectorWitnessTech () w ∧
      sectorProfit (fun _ => 1) (fun _ _ => 1)
          (fun _ _ _ => 1) w = 9 ∧
      w ∉ treeTupleSet sectorWitnessTech () ∧
      w.2.2.1 () = 1 ∧ ∀ d, w.2.2.2.1 d () = 2 := by
  refine ⟨?_, fun z hz => (sectorWitness_profit_le hz).2,
    ((fun _ _ => 3 / 2), (fun _ _ _ => 11 / 4), (fun _ => 1),
      (fun _ _ => 2), (fun _ _ => 3 / 2),
      (fun _ _ _ => 11 / 4)), ?_, ?_, ?_, rfl, fun d => rfl⟩
  · intro hcap
    have h := hcap.1 ()
    simp only [sectorOutputValueBound, Finset.univ_unique,
      Finset.sum_singleton, Fintype.sum_bool] at h
    norm_num [sectorWitnessTech] at h
  · refine ⟨fun d g => by norm_num, fun d e g => by norm_num,
      fun g => zero_le_one, fun d g => by norm_num,
      fun d => ?_, fun d e => ?_, fun d g => ?_,
      fun d e g => ?_⟩
    · intro g
      exact ⟨by norm_num, le_refl _, by norm_num⟩
    · intro g
      exact ⟨by norm_num, le_refl _, by norm_num⟩
    · show (3 / 2 : ℝ) ≤ 1 / 2 + 1
      norm_num
    · show (11 / 4 : ℝ) ≤ 3 / 2 / 2 + 2
      norm_num
  · simp only [sectorProfit, Finset.univ_unique,
      Finset.sum_singleton, Fintype.sum_bool]
    norm_num
  · intro hmem
    have hcapM := (mem_treeTupleSet.mp hmem).2.2
    have h := hcapM false ()
    have h' : (2 : ℝ) ≤ 1 := h
    norm_num at h'

/-- Joint sector upgrade: if sector tuples maximise profit
over capped feasible tuples at extracted root and
intermediate prices and supplied leaf prices, and
investment is strictly below the cap at both legs, then
every sector tuple maximises profit over all uncapped
feasible tuples at those prices, composing
`sector_uncapped_of_capSlack` by name sector by sector.
Slack is a hypothesis here, not derived. -/
theorem joint_sector_uncapped_of_capSlack
    (J : JointEconomy I K D L G)
    (p : Commodity G D K -> ℝ) {z : K -> TreeTuple D L G}
    (hz : ∀ k, z k ∈ treeTupleSet J.S k)
    (hmax : ∀ k, ∀ z' : TreeTuple D L G,
      z' ∈ treeTupleSet J.S k ->
      sectorProfit (rootPrices p) (midPrices p) J.pLeaf z'
        ≤ sectorProfit (rootPrices p) (midPrices p)
            J.pLeaf (z k))
    (hslackR : ∀ k g, (z k).2.2.1 g < J.S.cap k g)
    (hslackM : ∀ k d g, (z k).2.2.2.1 d g < J.S.cap k g) :
    ∀ k, ∀ w : TreeTuple D L G, treeFeasible J.S k w ->
      sectorProfit (rootPrices p) (midPrices p) J.pLeaf w
        ≤ sectorProfit (rootPrices p) (midPrices p)
            J.pLeaf (z k) :=
  fun k _w hw => sector_uncapped_of_capSlack J.S k
    (rootPrices p) (midPrices p) J.pLeaf (hz k) (hmax k)
    (hslackR k) (hslackM k) hw

/-- Joint cap slack form, PROVED as stated under
`jointBoxLarge` and PARTIAL as a full joint equilibrium.
Composing `joint_boxLarge_equilibrium_exists` by name:
simplex prices, capped sector profit maximality at
extracted root and intermediate prices and supplied leaf
prices, positive root and intermediate goods prices, and
exact root and intermediate goods clearing, together with
the conditional uncapped sector conclusion under strict
cap slack at the equilibrium tuples, composing
`joint_sector_uncapped_of_capSlack` by name. Slack at the
equilibrium is not derived and cap largeness at
equilibrium prices is not asserted; leaf prices are
supplied and sector profit receiver is NOWHERE. -/
theorem joint_boxLarge_capSlack_uncapped
    (J : JointEconomy I K D L G) (hM : jointBoxLarge J) :
    ∃ (p : Commodity G D K -> ℝ)
      (z : K -> TreeTuple D L G)
      (x : I -> Commodity G D K -> ℝ),
      p ∈ GEOverlap.priceSimplex (Commodity G D K) ∧
      (∀ k, z k ∈ treeTupleSet J.S k ∧
        ∀ z' : TreeTuple D L G, z' ∈ treeTupleSet J.S k ->
          sectorProfit (rootPrices p) (midPrices p) J.pLeaf z'
            ≤ sectorProfit (rootPrices p) (midPrices p)
                J.pLeaf (z k)) ∧
      (∀ g, 0 < p (Sum.inl g)) ∧
      (∀ d g, 0 < p (Sum.inr (Sum.inl (d, g)))) ∧
      (∀ g, (∑ i, x i (Sum.inl g)) + ∑ k, (z k).2.2.1 g
        = ∑ i, J.E.omegaRoot i g) ∧
      (∀ d g, (∑ i, x i (Sum.inr (Sum.inl (d, g))))
          + ∑ k, (z k).2.2.2.1 d g
        = ∑ i, J.E.omegaMid i d g) ∧
      ((∀ k g, (z k).2.2.1 g < J.S.cap k g) ∧
        (∀ k d g, (z k).2.2.2.1 d g < J.S.cap k g) ->
        ∀ k, ∀ w : TreeTuple D L G, treeFeasible J.S k w ->
          sectorProfit (rootPrices p) (midPrices p) J.pLeaf w
            ≤ sectorProfit (rootPrices p) (midPrices p)
                J.pLeaf (z k)) := by
  obtain ⟨p, z, x, hp, hsector, _hhouse, _hexcess, _hx_lt,
    hprice_root, hprice_mid, _hdich0, _hdich1, _hexhaust,
    _hunboxed, hroot_exact, hmid_exact, _hrealloc_lt,
    _hrealloc_val, _hrealloc_plan, _hrealloc_excess,
    _hrealloc_agg_mid, _hrealloc_agg_leaf,
    _hinvestment_req⟩ :=
    joint_boxLarge_equilibrium_exists J hM
  refine ⟨p, z, x, hp,
    fun k => ⟨(hsector k).1, (hsector k).2.1⟩,
    hprice_root, hprice_mid, hroot_exact, hmid_exact,
    fun hslack => joint_sector_uncapped_of_capSlack J p
      (fun k => (hsector k).1) (fun k => (hsector k).2.1)
      hslack.1 hslack.2⟩

/-- R7 joint witness, applying
`joint_boxLarge_capSlack_uncapped` by name to
`jointWitnessEconomy` with `jointWitness_boxLarge`:
simplex prices with positive root and intermediate goods
prices, exact root goods clearing against aggregate
endowment `2`, cap one, and the conditional uncapped
sector conclusion at unit supplied leaf prices under
strict cap slack. Slack itself is not asserted in the
witness, since cap one may bind there. -/
theorem joint_witness_capSlack :
    ∃ (p : Commodity Unit Bool Unit -> ℝ)
      (z : Unit -> TreeTuple Bool Bool Unit)
      (x : Fin 2 -> Commodity Unit Bool Unit -> ℝ),
      p ∈ GEOverlap.priceSimplex (Commodity Unit Bool Unit) ∧
      (∀ g, 0 < p (Sum.inl g)) ∧
      (∀ d g, 0 < p (Sum.inr (Sum.inl (d, g)))) ∧
      (∀ g, (∑ i, x i (Sum.inl g)) + ∑ k, (z k).2.2.1 g
        = 2) ∧
      (∀ k g, jointWitnessTech.cap k g = 1) ∧
      ((∀ k g, (z k).2.2.1 g < jointWitnessTech.cap k g) ∧
        (∀ k d g, (z k).2.2.2.1 d g
          < jointWitnessTech.cap k g) ->
        ∀ k, ∀ w : TreeTuple Bool Bool Unit,
          treeFeasible jointWitnessTech k w ->
          sectorProfit (rootPrices p) (midPrices p)
              (fun _ _ _ => 1) w
            ≤ sectorProfit (rootPrices p) (midPrices p)
                (fun _ _ _ => 1) (z k)) := by
  obtain ⟨p, z, x, hp, _hsector, hprice_root, hprice_mid,
    hroot_exact, _hmid_exact, hcond⟩ :=
    joint_boxLarge_capSlack_uncapped jointWitnessEconomy
      jointWitness_boxLarge
  refine ⟨p, z, x, hp, hprice_root, hprice_mid, ?_,
    fun k g => rfl, hcond⟩
  intro g
  have h := hroot_exact g
  simpa [jointWitnessEconomy, witnessEconomy,
    Fin.sum_univ_two] using h

/-! R7 closing limits. Proved in this round: convexity of
the uncapped feasible set from `treeTupleSet_convex` by
name, the output bound value bound on profit plus
investment cost, strict cap slack at a profit nonnegative
capped maximiser under `sectorCapLarge`, uncapped sector
optimality from strict slack by the segment argument, the
cap large sector headline composing `sector_best_response`
by name, the cap `100` witness with profit at least `7`
applying the headline by name, the NEGATIVE dropping
exactly `sectorCapLarge` with capped maximum `7` below
uncapped feasible profit `9`, and the joint conditional
upgrade composing `joint_boxLarge_equilibrium_exists` by
name with its witness. PARTIAL as a full joint equilibrium
and OPEN: endogenous leaf prices, which need a leaf goods
market since leaf consumption is currently endowment plus
strip holdings times sector leaf output with no leaf
choice or budget charge; whether the cap binds or is
slack at the joint equilibrium, and deriving
`sectorCapLarge` or slack at equilibrium prices from
joint primitives, where cap affordability points the other
way; deriving cap affordability or `jointBoxLarge` from
primitives; resale and rebalancing with intermediate node
budgets and Euler equations; and receivers for sector
profit, output buyers and investment suppliers. No
quantity is paid twice in this round: output value and
investment cost inside `sectorProfit` are accounting only
with buyer, supplier and profit receiver NOWHERE, joint
investment remains PAID once through wealth, and removing
the cap under the proved hypotheses changes neither the
maximiser nor the maximum, so the capped and uncapped
statements CANCELS exactly against each other. -/

/-! ### Leaf goods market round (R8): endogenous leaf prices

Status: headline PROVED as stated, PARTIAL as a full joint
equilibrium. This round makes the model change left OPEN in
R5 to R7. Leaf goods are now root-traded dated commodities,
mirroring intermediate goods: households choose leaf goods
`xLeaf d e g` jointly with root goods, intermediate goods and
both dividend strips in one root budget, leaf consumption is
chosen leaf goods plus the leaf dividend in kind, and the leaf
endowment is a priced endowment coordinate charged in wealth
at the derived leaf price. The named hypothesis
`hendowLeaf_pos` strengthens the structure field
`endowLeaf_nonneg` to strict positivity for every household,
leaf node and good, exactly as root and intermediate
endowments are positive in `TreeEconomy`. Leaf prices are
existential Arrow prices on the enlarged commodity space,
derived by composing
`ArrowDebreu.Economy.competitive_equilibrium` by name, jointly
normalised with every other price, and proved strictly
positive from joint optimality and strict monotonicity, not
supplied and not scale free. Exact leaf clearing holds:
aggregate chosen leaf goods equal aggregate leaf endowment at
every leaf node and good, and aggregate leaf plan consumption
is aggregate leaf endowment plus the whole leaf dividend
bundle. Budget exhaustion and joint optimality include the
leaf goods charge on both sides of the budget.

Strip price against dividend value. The replication
perturbation is proved for the leaf strip: `q1 d k` is at
most the leaf dividend value at `pLeaf`. A holder of a
positive strip quantity can sell a small strip quantity, buy
the dividend bundle as leaf goods, keep the same plan, and
spend the saving on root goods, so a strip price above
dividend value contradicts optimality. Equality is OPEN: the
reverse perturbation needs a household whose chosen leaf
goods holdings dominate a small multiple of the dividend
bundle componentwise, which exact clearing and positive
aggregate endowment do not give for one household, so no
equality, no Euler equation and no resale price is claimed.

Sector form. `leaf_market_sector_same_prices` composes the
headline by name with `sector_best_response` by name at the
derived root, intermediate and leaf prices, and retains the
conditional uncapped conclusion from
`sector_capLarge_best_response` by name under
`sectorCapLarge` at those derived prices. Cap largeness at
derived prices is not derived. Sector choice still does not
feed back into dividends, stocks or clearing: chosen sector
leaf output need not equal `divLeaf`, leaf clearing is
against leaf endowment with the dividend paid in kind on
top, and this is not a firm equilibrium. The Kakutani joint
economy of R5 to R7 is unchanged:
`joint_boxLarge_equilibrium_exists` still has supplied leaf
prices there, and joining the leaf commodity to that fixed
point with sector output feeding household dividends remains
OPEN, as do resale, rebalancing, intermediate node budgets
and receivers for sector profit.

Leak table, R8.
* Leaf goods purchases: PAID by buyers to selling households
  through the root budget at derived `pLeaf`; aggregate net
  purchases are zero by exact leaf clearing. The leaf
  endowment budget charge is PAID in wealth at `pLeaf`, and
  its value is strictly positive for every household.
* Leaf dividends: created in kind by the definition
  `F k stockLeaf` and PAID in kind to strip holders on top of
  chosen leaf goods; production cost is NOWHERE and no input
  is deducted, as in the headline.
* Strip purchases and required investment: PAID as in the
  headline, receiver as an agent NOWHERE. The gap between
  the leaf strip price and its dividend value is not paid to
  anyone: the proved inequality leaves that difference
  NOWHERE, and equality is OPEN.
* Sector output value and investment cost in `sectorProfit`
  at derived prices: output buyer NOWHERE, investment
  supplier NOWHERE, profit receiver NOWHERE. No quantity is
  counted twice: leaf goods clearing counts endowment goods
  once, the dividend in kind is a separate definitional
  bundle, and sector leaf output value is accounting only
  unless a stock and output match is assumed, which it is
  not here.

Witness. `leafWitnessEconomy` is `witnessEconomy` with unit
leaf endowment at every leaf node, so `hendowLeaf_pos`
holds. `leaf_witness` applies the headline by name and
retains positive derived leaf prices, exact leaf clearing
against aggregate endowment `2`, aggregate leaf plan
consumption `3`, positive leaf endowment value in wealth,
and the strip price inequality. `leaf_sector_witness`
applies the sector form by name with `sectorWitnessTech`.

NEGATIVE. Dropping `hendowLeaf_pos` in the same model:
`witnessEconomy` has zero leaf endowment, and
`leaf_endowment_pos_NEGATIVE` shows exact leaf clearing with
nonnegative chosen leaf goods then forces every chosen leaf
goods quantity to zero and leaf endowment value to zero, so
the leaf goods market is empty and the positive leaf
endowment value conclusion fails. Positivity of the leaf
endowment is load-bearing for a nonvacuous leaf market. -/

/-- Enlarged root-traded commodities with leaf goods: root
goods, intermediate goods, leaf goods, root claims, and
contingent intermediate claims. -/
abbrev CommodityLeaf (G D L K : Type*) :=
  G ⊕ ((D × G) ⊕ (((D × L) × G) ⊕ (K ⊕ (D × K))))

/-- Consumption plan with chosen leaf goods. Leaf consumption
is chosen leaf goods plus the leaf dividend in kind; the leaf
endowment is not added here, because it is a priced endowment
coordinate that households trade at the root. -/
def planLeafGoods (E : TreeEconomy I K D L G)
    (xRoot : G -> ℝ) (xMid : D -> G -> ℝ)
    (xLeaf : D -> L -> G -> ℝ) (alpha0 : K -> ℝ)
    (alpha1 : D -> K -> ℝ) : Node D L -> G -> ℝ :=
  fun n g => match n with
    | Sum.inl _ => xRoot g
    | Sum.inr (Sum.inl d) =>
        xMid d g + ∑ k, alpha0 k * E.divMid k d g
    | Sum.inr (Sum.inr (d, e)) =>
        xLeaf d e g + ∑ k, alpha1 d k * E.divLeaf k d e g

theorem planLeafGoods_leaf (E : TreeEconomy I K D L G)
    (xRoot : G -> ℝ) (xMid : D -> G -> ℝ)
    (xLeaf : D -> L -> G -> ℝ) (alpha0 : K -> ℝ)
    (alpha1 : D -> K -> ℝ) (d : D) (e : L) (g : G) :
    planLeafGoods E xRoot xMid xLeaf alpha0 alpha1
        (Sum.inr (Sum.inr (d, e))) g
      = xLeaf d e g
        + ∑ k, alpha1 d k * E.divLeaf k d e g := rfl

/-- Utility as a function of the enlarged root bundle with
leaf goods. -/
def utilityLeafGoods (E : TreeEconomy I K D L G) (i : I)
    (z : CommodityLeaf G D L K -> ℝ) : ℝ :=
  E.U i (planLeafGoods E (fun g => z (Sum.inl g))
    (fun d g => z (Sum.inr (Sum.inl (d, g))))
    (fun d e g => z (Sum.inr (Sum.inr (Sum.inl ((d, e), g)))))
    (fun k => z (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))
    (fun d k =>
      z (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))))

/-- Enlarged endowment: root and intermediate goods after the
investment deduction, leaf endowment, and initial holdings of
both dividend strips. The leaf endowment coordinate is charged
in the budget at the derived leaf price. -/
def endowmentLeafGoods (E : TreeEconomy I K D L G) (i : I) :
    CommodityLeaf G D L K -> ℝ :=
  fun s => match s with
    | Sum.inl g => E.endowRoot i g
    | Sum.inr (Sum.inl (d, g)) => E.endowMid i d g
    | Sum.inr (Sum.inr (Sum.inl ((d, e), g))) =>
        E.endowLeaf i d e g
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) => E.theta i k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (_d, k)))) =>
        E.theta i k

/-- Value of leaf goods at leaf prices. -/
def leafValue (pLeaf : D -> L -> G -> ℝ)
    (xLeaf : D -> L -> G -> ℝ) : ℝ :=
  ∑ d, ∑ e, ∑ g, pLeaf d e g * xLeaf d e g

/-- Value of an enlarged root bundle: the headline value plus
leaf goods value at derived leaf prices. -/
def valueLeafGoods (pRoot : G -> ℝ) (pMid : D -> G -> ℝ)
    (pLeaf : D -> L -> G -> ℝ) (q0 : K -> ℝ)
    (q1 : D -> K -> ℝ) (xRoot : G -> ℝ)
    (xMid : D -> G -> ℝ) (xLeaf : D -> L -> G -> ℝ)
    (alpha0 : K -> ℝ) (alpha1 : D -> K -> ℝ) : ℝ :=
  valueOf pRoot pMid q0 q1 xRoot xMid alpha0 alpha1
    + leafValue pLeaf xLeaf

/-- Household wealth with the leaf endowment charge: headline
wealth plus leaf endowment value at derived leaf prices. -/
def wealthLeafGoods (E : TreeEconomy I K D L G)
    (pRoot : G -> ℝ) (pMid : D -> G -> ℝ)
    (pLeaf : D -> L -> G -> ℝ) (q0 : K -> ℝ)
    (q1 : D -> K -> ℝ) (i : I) : ℝ :=
  wealthOf E pRoot pMid q0 q1 i
    + leafValue pLeaf (E.endowLeaf i)

theorem planLeafGoods_affine (E : TreeEconomy I K D L G)
    (z w : CommodityLeaf G D L K -> ℝ) (a b : ℝ)
    (_hab : a + b = 1) :
    planLeafGoods E (fun g => (a • z + b • w) (Sum.inl g))
        (fun d g => (a • z + b • w) (Sum.inr (Sum.inl (d, g))))
        (fun d e g =>
          (a • z + b • w) (Sum.inr (Sum.inr (Sum.inl ((d, e), g)))))
        (fun k =>
          (a • z + b • w) (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))
        (fun d k =>
          (a • z + b • w)
            (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k))))))
      = a • planLeafGoods E (fun g => z (Sum.inl g))
            (fun d g => z (Sum.inr (Sum.inl (d, g))))
            (fun d e g =>
              z (Sum.inr (Sum.inr (Sum.inl ((d, e), g)))))
            (fun k => z (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))
            (fun d k =>
              z (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k))))))
        + b • planLeafGoods E (fun g => w (Sum.inl g))
            (fun d g => w (Sum.inr (Sum.inl (d, g))))
            (fun d e g =>
              w (Sum.inr (Sum.inr (Sum.inl ((d, e), g)))))
            (fun k => w (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))
            (fun d k =>
              w (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))) := by
  funext n g
  have hsum : ∀ (u v : K -> ℝ) (div : K -> ℝ),
      (∑ k, (a * u k + b * v k) * div k)
        = a * (∑ k, u k * div k) + b * (∑ k, v k * div k) := by
    intro u v div
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  cases n with
  | inl _ =>
      simp [planLeafGoods, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
  | inr n =>
      cases n with
      | inl d =>
          simp only [planLeafGoods, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul]
          rw [hsum]
          ring
      | inr de =>
          obtain ⟨d, e⟩ := de
          simp only [planLeafGoods, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul]
          rw [hsum]
          ring

theorem utilityLeafGoods_continuous (E : TreeEconomy I K D L G)
    (i : I) : Continuous (utilityLeafGoods E i) := by
  unfold utilityLeafGoods
  apply (E.U_cont i).comp
  apply continuous_pi
  intro n
  apply continuous_pi
  intro g
  cases n with
  | inl _ => exact continuous_apply (Sum.inl g)
  | inr n =>
      cases n with
      | inl d =>
          simp only [planLeafGoods]
          exact (continuous_apply (Sum.inr (Sum.inl (d, g)))).add
            (continuous_finsetSum _ fun k _ =>
              (continuous_apply
                (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))).mul
                continuous_const)
      | inr de =>
          obtain ⟨d, e⟩ := de
          simp only [planLeafGoods]
          exact (continuous_apply
              (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))).add
            (continuous_finsetSum _ fun k _ =>
              (continuous_apply
                (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))).mul
                continuous_const)

theorem utilityLeafGoods_concave (E : TreeEconomy I K D L G)
    (i : I) :
    ConcaveOn ℝ Set.univ (utilityLeafGoods E i) := by
  refine ⟨convex_univ, ?_⟩
  intro z _ w _ a b ha hb hab
  have h := (E.U_concave i).2
    (x := planLeafGoods E (fun g => z (Sum.inl g))
      (fun d g => z (Sum.inr (Sum.inl (d, g))))
      (fun d e g => z (Sum.inr (Sum.inr (Sum.inl ((d, e), g)))))
      (fun k => z (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))
      (fun d k =>
        z (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))))
    (y := planLeafGoods E (fun g => w (Sum.inl g))
      (fun d g => w (Sum.inr (Sum.inl (d, g))))
      (fun d e g => w (Sum.inr (Sum.inr (Sum.inl ((d, e), g)))))
      (fun k => w (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))
      (fun d k =>
        w (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))))
    (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  rw [← planLeafGoods_affine E z w a b hab] at h
  exact h

theorem utilityLeafGoods_semistrict (E : TreeEconomy I K D L G)
    (i : I) :
    ∀ z z' : CommodityLeaf G D L K -> ℝ,
      utilityLeafGoods E i z < utilityLeafGoods E i z' ->
      ∀ t : ℝ, 0 < t -> t < 1 ->
        utilityLeafGoods E i z
          < utilityLeafGoods E i ((1 - t) • z + t • z') :=
  ArrowDebreu.semistrict_of_concave _
    (utilityLeafGoods_concave E i)

theorem utilityLeafGoods_nonsatiation
    (E : TreeEconomy I K D L G) (i : I) :
    ∀ z : CommodityLeaf G D L K -> ℝ, (∀ s, 0 ≤ z s) ->
      ∃ z' : CommodityLeaf G D L K -> ℝ, (∀ s, 0 ≤ z' s) ∧
        utilityLeafGoods E i z < utilityLeafGoods E i z' := by
  intro z hz
  obtain ⟨g0⟩ := ‹Nonempty G›
  refine ⟨z + fun s => match s with
      | Sum.inl g => if g = g0 then 1 else 0
      | Sum.inr _ => 0, fun s => ?_, ?_⟩
  · cases s with
    | inl g =>
        simp only [Pi.add_apply]
        split_ifs <;> linarith [hz (Sum.inl g)]
    | inr s =>
        simp [hz (Sum.inr s)]
  · apply E.U_mono i
    · intro n g
      cases n with
      | inl _ =>
          simp only [planLeafGoods, Pi.add_apply]
          split_ifs <;> linarith
      | inr n =>
          cases n with
          | inl d => simp [planLeafGoods]
          | inr de =>
              obtain ⟨d, e⟩ := de
              simp [planLeafGoods]
    · exact ⟨Sum.inl (), g0, by simp [planLeafGoods]⟩

/-- The enlarged Arrow economy with leaf goods. Firms are
`Empty`: there is no sector agent in the headline. Leaf
endowment positivity is the named hypothesis
`hendowLeaf_pos`, strengthening `endowLeaf_nonneg`. -/
def toArrowLeafGoods (E : TreeEconomy I K D L G)
    (hendowLeaf_pos : ∀ i d e g, 0 < E.endowLeaf i d e g) :
    ArrowDebreu.Economy I Empty (CommodityLeaf G D L K) where
  U := utilityLeafGoods E
  U_cont := utilityLeafGoods_continuous E
  U_qc := fun i => (utilityLeafGoods_concave E i).quasiconcaveOn
  ω := endowmentLeafGoods E
  ω_pos := by
    intro i s
    cases s with
    | inl g => exact E.endowRoot_pos i g
    | inr s =>
        cases s with
        | inl dg =>
            obtain ⟨d, g⟩ := dg
            exact E.endowMid_pos i d g
        | inr s =>
            cases s with
            | inl deg =>
                obtain ⟨⟨d, e⟩, g⟩ := deg
                exact hendowLeaf_pos i d e g
            | inr s =>
                cases s with
                | inl k => exact E.theta_pos i k
                | inr dk =>
                    obtain ⟨d, k⟩ := dk
                    exact E.theta_pos i k
  θ := fun _ j => Empty.elim j
  θ_nonneg := fun _ j => Empty.elim j
  θ_sum := fun j => Empty.elim j
  Y := fun j => Empty.elim j
  Y_compact := fun j => Empty.elim j
  Y_convex := fun j => Empty.elim j
  Y_zero := fun j => Empty.elim j
  M := 0
  M_nonneg := le_rfl

theorem val_extendedLeafGoods
    (P z : CommodityLeaf G D L K -> ℝ) :
    MaximumTheorem.val P z
      = valueLeafGoods (fun g => P (Sum.inl g))
          (fun d g => P (Sum.inr (Sum.inl (d, g))))
          (fun d e g =>
            P (Sum.inr (Sum.inr (Sum.inl ((d, e), g)))))
          (fun k => P (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))
          (fun d k =>
            P (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k))))))
          (fun g => z (Sum.inl g))
          (fun d g => z (Sum.inr (Sum.inl (d, g))))
          (fun d e g =>
            z (Sum.inr (Sum.inr (Sum.inl ((d, e), g)))))
          (fun k => z (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))
          (fun d k =>
            z (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))) := by
  unfold MaximumTheorem.val valueLeafGoods leafValue valueOf
    midValue rootValue claimPortfolioValue
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  ring

theorem valueLeafGoods_endowment (E : TreeEconomy I K D L G)
    (pRoot : G -> ℝ) (pMid : D -> G -> ℝ)
    (pLeaf : D -> L -> G -> ℝ) (q0 : K -> ℝ)
    (q1 : D -> K -> ℝ) (i : I) :
    valueLeafGoods pRoot pMid pLeaf q0 q1 (E.endowRoot i)
        (E.endowMid i) (E.endowLeaf i) (E.theta i)
        (fun _ => E.theta i)
      = wealthLeafGoods E pRoot pMid pLeaf q0 q1 i := by
  unfold valueLeafGoods wealthLeafGoods
  rw [valueOf_endowment E pRoot pMid q0 q1 i]

theorem leafValue_pos_of_pos (pLeaf : D -> L -> G -> ℝ)
    (xLeaf : D -> L -> G -> ℝ)
    (hp : ∀ d e g, 0 < pLeaf d e g)
    (hx : ∀ d e g, 0 < xLeaf d e g) :
    0 < leafValue pLeaf xLeaf := by
  unfold leafValue
  apply Finset.sum_pos
  · intro d _
    apply Finset.sum_pos
    · intro e _
      exact Finset.sum_pos
        (fun g _ => mul_pos (hp d e g) (hx d e g))
        Finset.univ_nonempty
    · exact Finset.univ_nonempty
  · exact Finset.univ_nonempty

theorem leafValue_add_div (pLeaf : D -> L -> G -> ℝ)
    (xLeaf : D -> L -> G -> ℝ) (div : D -> L -> G -> ℝ)
    (d0 : D) (ε : ℝ) :
    leafValue pLeaf
        (fun d e g => xLeaf d e g
          + if d = d0 then ε * div d e g else 0)
      = leafValue pLeaf xLeaf
        + ε * ∑ e, ∑ g, pLeaf d0 e g * div d0 e g := by
  unfold leafValue
  have hterm : ∀ d e g, pLeaf d e g
        * (xLeaf d e g + if d = d0 then ε * div d e g else 0)
      = pLeaf d e g * xLeaf d e g
        + if d = d0 then ε * (pLeaf d e g * div d e g) else 0 := by
    intro d e g
    by_cases h : d = d0
    · simp [h]
      ring
    · simp [h]
  rw [Finset.sum_congr rfl (fun d _ =>
    Finset.sum_congr rfl (fun e _ =>
      Finset.sum_congr rfl (fun g _ => hterm d e g)))]
  simp only [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single d0]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp
  · intro d _ hd
    apply Finset.sum_eq_zero
    intro e _
    apply Finset.sum_eq_zero
    intro g _
    simp [hd]
  · simp

theorem val_bump_leafGoods [DecidableEq L]
    (p z : CommodityLeaf G D L K -> ℝ)
    (s : CommodityLeaf G D L K) (δ : ℝ) :
    MaximumTheorem.val p
        ((z + fun t => if t = s then δ else 0) :
          CommodityLeaf G D L K -> ℝ)
      = MaximumTheorem.val p z + p s * δ := by
  unfold MaximumTheorem.val
  have hterm : ∀ t : CommodityLeaf G D L K,
      p t * ((z + fun u => if u = s then δ else 0) :
          CommodityLeaf G D L K -> ℝ) t
        = p t * z t + (if t = s then p s * δ else 0) := by
    intro t
    by_cases ht : t = s
    · subst ht
      simp only [Pi.add_apply, ↓reduceIte]
      ring
    · simp only [Pi.add_apply, ite_eq_right ht]
      ring
  rw [Finset.sum_congr rfl (fun t _ => hterm t),
    Finset.sum_add_distrib]
  congr 1
  simp [Finset.sum_ite_eq']

/-- Bumping any enlarged commodity coordinate by a positive
amount strictly raises utility: goods coordinates raise plan
consumption at their node, and strip coordinates raise plan
consumption where the dividend is positive somewhere. -/
theorem utilityLeafGoods_bump_strict [DecidableEq L]
    (E : TreeEconomy I K D L G) (i : I)
    (z : CommodityLeaf G D L K -> ℝ)
    (s : CommodityLeaf G D L K) {δ : ℝ} (hδ : 0 < δ) :
    utilityLeafGoods E i z
      < utilityLeafGoods E i
          ((z + fun t => if t = s then δ else 0) :
            CommodityLeaf G D L K -> ℝ) := by
  have hind : ∀ t : CommodityLeaf G D L K,
      0 ≤ (if t = s then δ else 0) := by
    intro t
    split_ifs
    · exact hδ.le
    · exact le_refl 0
  have hcoord : ∀ t : CommodityLeaf G D L K,
      z t ≤ ((z + fun u => if u = s then δ else 0) :
        CommodityLeaf G D L K -> ℝ) t := by
    intro t
    simp only [Pi.add_apply]
    have h := hind t
    linarith
  have hsum_le : ∀ (a b : K -> ℝ) (div : K -> ℝ),
      (∀ k, a k ≤ b k) -> (∀ k, 0 ≤ div k) ->
      (∑ k, a k * div k) ≤ ∑ k, b k * div k :=
    fun a b div hab hdiv =>
      Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_right (hab k) (hdiv k)
  apply E.U_mono i
  · intro n g
    cases n with
    | inl _ =>
        show (fun g => z (Sum.inl g)) g
          ≤ (fun g => ((z + fun t => if t = s then δ else 0) :
              CommodityLeaf G D L K -> ℝ) (Sum.inl g)) g
        exact hcoord (Sum.inl g)
    | inr n =>
        cases n with
        | inl d =>
            simp only [planLeafGoods]
            have h1 := hcoord (Sum.inr (Sum.inl (d, g)))
            have h2 := hsum_le
              (fun k => z (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))
              (fun k => ((z + fun t => if t = s then δ else 0) :
                CommodityLeaf G D L K -> ℝ)
                (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))
              (fun k => E.divMid k d g)
              (fun k => hcoord _)
              (fun k => E.divMid_nonneg k d g)
            linarith
        | inr de =>
            obtain ⟨d, e⟩ := de
            simp only [planLeafGoods]
            have h1 := hcoord
              (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))
            have h2 := hsum_le
              (fun k =>
                z (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k))))))
              (fun k => ((z + fun t => if t = s then δ else 0) :
                CommodityLeaf G D L K -> ℝ)
                (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k))))))
              (fun k => E.divLeaf k d e g)
              (fun k => hcoord _)
              (fun k => E.divLeaf_nonneg k d e g)
            linarith
  · cases s with
    | inl g0 =>
        refine ⟨Sum.inl (), g0, ?_⟩
        simp only [planLeafGoods]
        have h1 : ((z + fun t => if t = Sum.inl g0 then δ else 0) :
            CommodityLeaf G D L K -> ℝ) (Sum.inl g0)
          = z (Sum.inl g0) + δ := by simp
        rw [h1]
        linarith
    | inr s =>
        cases s with
        | inl dg =>
            obtain ⟨d0, g0⟩ := dg
            refine ⟨Sum.inr (Sum.inl d0), g0, ?_⟩
            simp only [planLeafGoods]
            have h1 : ((z + fun t => if t =
                  Sum.inr (Sum.inl (d0, g0)) then δ else 0) :
                CommodityLeaf G D L K -> ℝ)
                (Sum.inr (Sum.inl (d0, g0)))
              = z (Sum.inr (Sum.inl (d0, g0))) + δ := by simp
            have h2 := hsum_le
              (fun k => z (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))
              (fun k => ((z + fun t => if t =
                  Sum.inr (Sum.inl (d0, g0)) then δ else 0) :
                CommodityLeaf G D L K -> ℝ)
                (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))
              (fun k => E.divMid k d0 g0)
              (fun k => hcoord _)
              (fun k => E.divMid_nonneg k d0 g0)
            rw [h1]
            linarith
        | inr s =>
            cases s with
            | inl deg =>
                obtain ⟨⟨d0, e0⟩, g0⟩ := deg
                refine ⟨Sum.inr (Sum.inr (d0, e0)), g0, ?_⟩
                simp only [planLeafGoods]
                have h1 : ((z + fun t => if t =
                      Sum.inr (Sum.inr (Sum.inl ((d0, e0), g0)))
                      then δ else 0) :
                    CommodityLeaf G D L K -> ℝ)
                    (Sum.inr (Sum.inr (Sum.inl ((d0, e0), g0))))
                  = z (Sum.inr (Sum.inr (Sum.inl ((d0, e0), g0))))
                    + δ := by simp
                have h2 := hsum_le
                  (fun k => z (Sum.inr (Sum.inr
                    (Sum.inr (Sum.inr (d0, k))))))
                  (fun k => ((z + fun t => if t =
                      Sum.inr (Sum.inr (Sum.inl ((d0, e0), g0)))
                      then δ else 0) :
                    CommodityLeaf G D L K -> ℝ)
                    (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inr (d0, k))))))
                  (fun k => E.divLeaf k d0 e0 g0)
                  (fun k => hcoord _)
                  (fun k => E.divLeaf_nonneg k d0 e0 g0)
                rw [h1]
                linarith
            | inr s =>
                cases s with
                | inl k0 =>
                    obtain ⟨d0, g0, hdiv⟩ :=
                      E.divMid_pos_somewhere k0
                    refine ⟨Sum.inr (Sum.inl d0), g0, ?_⟩
                    simp only [planLeafGoods]
                    have h1 := hcoord (Sum.inr (Sum.inl (d0, g0)))
                    have hsum_eq :
                        (∑ k, ((z + fun t => if t =
                            Sum.inr (Sum.inr (Sum.inr (Sum.inl k0)))
                            then δ else 0) :
                          CommodityLeaf G D L K -> ℝ)
                          (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
                            * E.divMid k d0 g0)
                        = (∑ k, z (Sum.inr (Sum.inr
                              (Sum.inr (Sum.inl k))))
                            * E.divMid k d0 g0)
                          + δ * E.divMid k0 d0 g0 := by
                      calc (∑ k, ((z + fun t => if t =
                              Sum.inr (Sum.inr (Sum.inr (Sum.inl k0)))
                              then δ else 0) :
                            CommodityLeaf G D L K -> ℝ)
                            (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
                              * E.divMid k d0 g0)
                          = ∑ k, (z (Sum.inr (Sum.inr
                                (Sum.inr (Sum.inl k))))
                              * E.divMid k d0 g0
                            + if k = k0 then δ * E.divMid k0 d0 g0
                              else 0) := by
                            refine Finset.sum_congr rfl fun k _ => ?_
                            by_cases hk : k = k0
                            · subst hk
                              simp only [Pi.add_apply, ↓reduceIte]
                              ring
                            · simp [Pi.add_apply, hk]
                        _ = (∑ k, z (Sum.inr (Sum.inr
                                (Sum.inr (Sum.inl k))))
                              * E.divMid k d0 g0)
                            + ∑ k, (if k = k0
                                then δ * E.divMid k0 d0 g0 else 0) :=
                            Finset.sum_add_distrib
                        _ = (∑ k, z (Sum.inr (Sum.inr
                                (Sum.inr (Sum.inl k))))
                              * E.divMid k d0 g0)
                            + δ * E.divMid k0 d0 g0 := by simp
                    rw [hsum_eq]
                    have hpos : 0 < δ * E.divMid k0 d0 g0 :=
                      mul_pos hδ hdiv
                    linarith
                | inr dk =>
                    obtain ⟨d0, k0⟩ := dk
                    obtain ⟨e0, g0, hdiv⟩ :=
                      E.divLeaf_pos_somewhere k0 d0
                    refine ⟨Sum.inr (Sum.inr (d0, e0)), g0, ?_⟩
                    simp only [planLeafGoods]
                    have h1 := hcoord
                      (Sum.inr (Sum.inr (Sum.inl ((d0, e0), g0))))
                    have hsum_eq :
                        (∑ k, ((z + fun t => if t =
                            Sum.inr (Sum.inr (Sum.inr
                              (Sum.inr (d0, k0))))
                            then δ else 0) :
                          CommodityLeaf G D L K -> ℝ)
                          (Sum.inr (Sum.inr (Sum.inr
                            (Sum.inr (d0, k)))))
                            * E.divLeaf k d0 e0 g0)
                        = (∑ k, z (Sum.inr (Sum.inr (Sum.inr
                              (Sum.inr (d0, k)))))
                            * E.divLeaf k d0 e0 g0)
                          + δ * E.divLeaf k0 d0 e0 g0 := by
                      calc (∑ k, ((z + fun t => if t =
                              Sum.inr (Sum.inr (Sum.inr
                                (Sum.inr (d0, k0))))
                              then δ else 0) :
                            CommodityLeaf G D L K -> ℝ)
                            (Sum.inr (Sum.inr (Sum.inr
                              (Sum.inr (d0, k)))))
                              * E.divLeaf k d0 e0 g0)
                          = ∑ k, (z (Sum.inr (Sum.inr (Sum.inr
                                (Sum.inr (d0, k)))))
                              * E.divLeaf k d0 e0 g0
                            + if k = k0
                                then δ * E.divLeaf k0 d0 e0 g0
                              else 0) := by
                            refine Finset.sum_congr rfl fun k _ => ?_
                            by_cases hk : k = k0
                            · subst hk
                              simp only [Pi.add_apply, ↓reduceIte]
                              ring
                            · simp [Pi.add_apply, hk]
                        _ = (∑ k, z (Sum.inr (Sum.inr (Sum.inr
                                (Sum.inr (d0, k)))))
                              * E.divLeaf k d0 e0 g0)
                            + ∑ k, (if k = k0
                                then δ * E.divLeaf k0 d0 e0 g0
                                else 0) :=
                            Finset.sum_add_distrib
                        _ = (∑ k, z (Sum.inr (Sum.inr (Sum.inr
                                (Sum.inr (d0, k)))))
                              * E.divLeaf k d0 e0 g0)
                            + δ * E.divLeaf k0 d0 e0 g0 := by simp
                    rw [hsum_eq]
                    have hpos : 0 < δ * E.divLeaf k0 d0 e0 g0 :=
                      mul_pos hδ hdiv
                    linarith

/-- Leaf market equilibrium conclusions at derived prices:
positive jointly normalised root, intermediate, leaf and
strip prices, nonnegative choices, budget exhaustion with the
leaf goods charge, joint optimality over root, intermediate
and leaf goods and both strips, exact clearing of root,
intermediate and leaf goods and both strips, aggregate plan
consumption naming the dividend bundles, positive leaf
endowment value, and the leaf strip price at most leaf
dividend value. Equality of strip price and dividend value
is not included and remains OPEN. -/
abbrev LeafMarketEquilibrium (E : TreeEconomy I K D L G)
    (pRoot : G -> ℝ) (pMid : D -> G -> ℝ)
    (pLeaf : D -> L -> G -> ℝ) (q0 : K -> ℝ)
    (q1 : D -> K -> ℝ) (xRoot : I -> G -> ℝ)
    (xMid : I -> D -> G -> ℝ) (xLeaf : I -> D -> L -> G -> ℝ)
    (alpha0 : I -> K -> ℝ) (alpha1 : I -> D -> K -> ℝ) :
    Prop :=
  (∀ g, 0 < pRoot g) ∧ (∀ d g, 0 < pMid d g) ∧
  (∀ d e g, 0 < pLeaf d e g) ∧
  (∀ k, 0 < q0 k) ∧ (∀ d k, 0 < q1 d k) ∧
  (∑ g, pRoot g) + (∑ d, ∑ g, pMid d g)
    + (∑ d, ∑ e, ∑ g, pLeaf d e g)
    + (∑ k, q0 k) + (∑ d, ∑ k, q1 d k) = 1 ∧
  (∀ i g, 0 ≤ xRoot i g) ∧ (∀ i d g, 0 ≤ xMid i d g) ∧
  (∀ i d e g, 0 ≤ xLeaf i d e g) ∧
  (∀ i k, 0 ≤ alpha0 i k) ∧ (∀ i d k, 0 ≤ alpha1 i d k) ∧
  (∀ i, valueLeafGoods pRoot pMid pLeaf q0 q1 (xRoot i)
      (xMid i) (xLeaf i) (alpha0 i) (alpha1 i)
    = wealthLeafGoods E pRoot pMid pLeaf q0 q1 i) ∧
  (∀ i (xRoot' : G -> ℝ) (xMid' : D -> G -> ℝ)
      (xLeaf' : D -> L -> G -> ℝ) (alpha0' : K -> ℝ)
      (alpha1' : D -> K -> ℝ),
    (∀ g, 0 ≤ xRoot' g) -> (∀ d g, 0 ≤ xMid' d g) ->
    (∀ d e g, 0 ≤ xLeaf' d e g) ->
    (∀ k, 0 ≤ alpha0' k) -> (∀ d k, 0 ≤ alpha1' d k) ->
    valueLeafGoods pRoot pMid pLeaf q0 q1 xRoot' xMid'
        xLeaf' alpha0' alpha1'
      ≤ wealthLeafGoods E pRoot pMid pLeaf q0 q1 i ->
    E.U i (planLeafGoods E xRoot' xMid' xLeaf' alpha0' alpha1')
      ≤ E.U i (planLeafGoods E (xRoot i) (xMid i) (xLeaf i)
          (alpha0 i) (alpha1 i))) ∧
  (∀ g, ∑ i, xRoot i g
    = (∑ i, E.omegaRoot i g)
      - ∑ k, reqRoot E.Δ E.stockRoot E.stockMid k g) ∧
  (∀ d g, ∑ i, xMid i d g
    = (∑ i, E.omegaMid i d g)
      - ∑ k, reqMid E.Δ E.stockMid E.stockLeaf k d g) ∧
  (∀ d e g, ∑ i, xLeaf i d e g
    = ∑ i, E.endowLeaf i d e g) ∧
  (∀ k, ∑ i, alpha0 i k = 1) ∧
  (∀ d k, ∑ i, alpha1 i d k = 1) ∧
  (∀ d g, ∑ i, planLeafGoods E (xRoot i) (xMid i) (xLeaf i)
        (alpha0 i) (alpha1 i) (Sum.inr (Sum.inl d)) g
    = ((∑ i, E.omegaMid i d g)
        - ∑ k, reqMid E.Δ E.stockMid E.stockLeaf k d g)
      + ∑ k, E.divMid k d g) ∧
  (∀ d e g, ∑ i, planLeafGoods E (xRoot i) (xMid i)
        (xLeaf i) (alpha0 i) (alpha1 i)
        (Sum.inr (Sum.inr (d, e))) g
    = (∑ i, E.endowLeaf i d e g)
      + ∑ k, E.divLeaf k d e g) ∧
  (∀ i, 0 < leafValue pLeaf (E.endowLeaf i)) ∧
  (∀ d k, q1 d k
    ≤ ∑ e, ∑ g, pLeaf d e g * E.divLeaf k d e g)

/-- **Leaf goods market equilibrium with endogenous leaf
prices.** PROVED as stated, PARTIAL as a full joint
equilibrium. Leaf goods are root-traded dated commodities
chosen jointly with root and intermediate goods and both
strips in one budget; leaf prices are positive derived Arrow
prices jointly normalised with all other prices; leaf goods
clear exactly against leaf endowment; the leaf endowment is
charged in wealth and has positive value. The leaf strip
price is at most leaf dividend value by replication;
equality is OPEN. Sector choice does not feed back here; the
sector form is `leaf_market_sector_same_prices`. -/
theorem leaf_market_equilibrium_exists [DecidableEq L]
    (E : TreeEconomy I K D L G)
    (hendowLeaf_pos : ∀ i d e g, 0 < E.endowLeaf i d e g) :
    ∃ (pRoot : G -> ℝ) (pMid : D -> G -> ℝ)
      (pLeaf : D -> L -> G -> ℝ) (q0 : K -> ℝ)
      (q1 : D -> K -> ℝ) (xRoot : I -> G -> ℝ)
      (xMid : I -> D -> G -> ℝ)
      (xLeaf : I -> D -> L -> G -> ℝ)
      (alpha0 : I -> K -> ℝ) (alpha1 : I -> D -> K -> ℝ),
      LeafMarketEquilibrium E pRoot pMid pLeaf q0 q1 xRoot
        xMid xLeaf alpha0 alpha1 := by
  obtain ⟨P, hP, z, y, _hy, hz, _hclear, hcs⟩ :=
    (toArrowLeafGoods E hendowLeaf_pos).competitive_equilibrium
      (fun i => utilityLeafGoods_semistrict E i)
      (fun i => utilityLeafGoods_nonsatiation E i)
  set pRoot : G -> ℝ := fun g => P (Sum.inl g) with hpRoot_def
  set pMid : D -> G -> ℝ :=
    fun d g => P (Sum.inr (Sum.inl (d, g))) with hpMid_def
  set pLeaf : D -> L -> G -> ℝ :=
    fun d e g => P (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))
    with hpLeaf_def
  set q0 : K -> ℝ :=
    fun k => P (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
    with hq0_def
  set q1 : D -> K -> ℝ :=
    fun d k => P (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
    with hq1_def
  set xRoot : I -> G -> ℝ :=
    fun i g => z i (Sum.inl g) with hxRoot_def
  set xMid : I -> D -> G -> ℝ :=
    fun i d g => z i (Sum.inr (Sum.inl (d, g))) with hxMid_def
  set xLeaf : I -> D -> L -> G -> ℝ :=
    fun i d e g =>
      z i (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))
    with hxLeaf_def
  set alpha0 : I -> K -> ℝ :=
    fun i k => z i (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
    with ha0_def
  set alpha1 : I -> D -> K -> ℝ :=
    fun i d k =>
      z i (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
    with ha1_def
  have hP_sum : (∑ g, pRoot g) + (∑ d, ∑ g, pMid d g)
      + (∑ d, ∑ e, ∑ g, pLeaf d e g)
      + (∑ k, q0 k) + (∑ d, ∑ k, q1 d k) = 1 := by
    have h := hP.2
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Fintype.sum_prod_type,
      Fintype.sum_prod_type, Fintype.sum_prod_type] at h
    linarith [h]
  have hxRoot_nonneg : ∀ i g, 0 ≤ xRoot i g :=
    fun i g => (hz i).1.1 (Sum.inl g)
  have hxMid_nonneg : ∀ i d g, 0 ≤ xMid i d g :=
    fun i d g => (hz i).1.1 (Sum.inr (Sum.inl (d, g)))
  have hxLeaf_nonneg : ∀ i d e g, 0 ≤ xLeaf i d e g :=
    fun i d e g =>
      (hz i).1.1 (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))
  have ha0_nonneg : ∀ i k, 0 ≤ alpha0 i k :=
    fun i k =>
      (hz i).1.1 (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
  have ha1_nonneg : ∀ i d k, 0 ≤ alpha1 i d k :=
    fun i d k =>
      (hz i).1.1 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
  have hwealth : ∀ i,
      MaximumTheorem.val P ((toArrowLeafGoods E
          hendowLeaf_pos).ω i)
        + ∑ j : Empty, (toArrowLeafGoods E hendowLeaf_pos).θ i j
            * MaximumTheorem.val P (y j)
      = wealthLeafGoods E pRoot pMid pLeaf q0 q1 i := by
    intro i
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rw [val_extendedLeafGoods P
      ((toArrowLeafGoods E hendowLeaf_pos).ω i)]
    show valueLeafGoods pRoot pMid pLeaf q0 q1 (E.endowRoot i)
        (E.endowMid i) (E.endowLeaf i) (E.theta i)
        (fun _ => E.theta i)
      = wealthLeafGoods E pRoot pMid pLeaf q0 q1 i
    exact valueLeafGoods_endowment E pRoot pMid pLeaf q0 q1 i
  have hvalue_z : ∀ i, MaximumTheorem.val P (z i)
      = valueLeafGoods pRoot pMid pLeaf q0 q1 (xRoot i)
          (xMid i) (xLeaf i) (alpha0 i) (alpha1 i) :=
    fun i => val_extendedLeafGoods P (z i)
  have hopt : ∀ i (xRoot' : G -> ℝ) (xMid' : D -> G -> ℝ)
        (xLeaf' : D -> L -> G -> ℝ) (alpha0' : K -> ℝ)
        (alpha1' : D -> K -> ℝ),
      (∀ g, 0 ≤ xRoot' g) -> (∀ d g, 0 ≤ xMid' d g) ->
      (∀ d e g, 0 ≤ xLeaf' d e g) ->
      (∀ k, 0 ≤ alpha0' k) -> (∀ d k, 0 ≤ alpha1' d k) ->
      valueLeafGoods pRoot pMid pLeaf q0 q1 xRoot' xMid'
          xLeaf' alpha0' alpha1'
        ≤ wealthLeafGoods E pRoot pMid pLeaf q0 q1 i ->
      E.U i (planLeafGoods E xRoot' xMid' xLeaf' alpha0' alpha1')
        ≤ E.U i (planLeafGoods E (xRoot i) (xMid i) (xLeaf i)
            (alpha0 i) (alpha1 i)) := by
    intro i xRoot' xMid' xLeaf' alpha0' alpha1'
      hxR hxM hxL ha0 ha1 hbud
    have hmem : (fun s => match s with
          | Sum.inl g => xRoot' g
          | Sum.inr (Sum.inl (d, g)) => xMid' d g
          | Sum.inr (Sum.inr (Sum.inl ((d, e), g))) =>
              xLeaf' d e g
          | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) =>
              alpha0' k
          | Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))) =>
              alpha1' d k)
        ∈ ArrowDebreu.budgetU P
          (MaximumTheorem.val P
            ((toArrowLeafGoods E hendowLeaf_pos).ω i)
            + ∑ j : Empty,
                (toArrowLeafGoods E hendowLeaf_pos).θ i j
                  * MaximumTheorem.val P (y j)) := by
      refine ⟨fun s => ?_, ?_⟩
      · cases s with
        | inl g => exact hxR g
        | inr s =>
            cases s with
            | inl dg =>
                obtain ⟨d, g⟩ := dg
                exact hxM d g
            | inr s =>
                cases s with
                | inl deg =>
                    obtain ⟨⟨d, e⟩, g⟩ := deg
                    exact hxL d e g
                | inr s =>
                    cases s with
                    | inl k => exact ha0 k
                    | inr dk =>
                        obtain ⟨d, k⟩ := dk
                        exact ha1 d k
      · rw [hwealth i, val_extendedLeafGoods]
        exact hbud
    have h := (hz i).2 _ hmem
    exact h
  have hPpos : ∀ s, 0 < P s := by
    intro s
    refine lt_of_le_of_ne (hP.1 s) ?_
    intro hzero
    obtain ⟨i⟩ := ‹Nonempty I›
    have hmem : ((z i + fun t => if t = s then (1 : ℝ) else 0) :
          CommodityLeaf G D L K -> ℝ)
        ∈ ArrowDebreu.budgetU P
          (MaximumTheorem.val P
            ((toArrowLeafGoods E hendowLeaf_pos).ω i)
            + ∑ j : Empty,
                (toArrowLeafGoods E hendowLeaf_pos).θ i j
                  * MaximumTheorem.val P (y j)) := by
      refine ⟨fun t => ?_, ?_⟩
      · simp only [Pi.add_apply]
        split_ifs
        · linarith [(hz i).1.1 t]
        · simpa using (hz i).1.1 t
      · rw [val_bump_leafGoods]
        have hPs : P s = 0 := hzero.symm
        rw [hPs, zero_mul, add_zero]
        exact (hz i).1.2
    have hle := (hz i).2 _ hmem
    have hgt := utilityLeafGoods_bump_strict E i (z i) s one_pos
    exact absurd hle (not_le.mpr hgt)
  have hpRoot_pos : ∀ g, 0 < pRoot g :=
    fun g => hPpos (Sum.inl g)
  have hpMid_pos : ∀ d g, 0 < pMid d g :=
    fun d g => hPpos (Sum.inr (Sum.inl (d, g)))
  have hpLeaf_pos : ∀ d e g, 0 < pLeaf d e g :=
    fun d e g =>
      hPpos (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))
  have hq0_pos : ∀ k, 0 < q0 k :=
    fun k => hPpos (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
  have hq1_pos : ∀ d k, 0 < q1 d k :=
    fun d k =>
      hPpos (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
  have hbudget_eq : ∀ i,
      valueLeafGoods pRoot pMid pLeaf q0 q1 (xRoot i)
          (xMid i) (xLeaf i) (alpha0 i) (alpha1 i)
        = wealthLeafGoods E pRoot pMid pLeaf q0 q1 i := by
    intro i
    have h := ArrowDebreu.budget_binds (utilityLeafGoods E i)
      (utilityLeafGoods_semistrict E i)
      (utilityLeafGoods_nonsatiation E i) P
      (MaximumTheorem.val P
        ((toArrowLeafGoods E hendowLeaf_pos).ω i)
        + ∑ j : Empty, (toArrowLeafGoods E hendowLeaf_pos).θ i j
            * MaximumTheorem.val P (y j))
      (z i) (hz i).1 (hz i).2
    rw [hwealth i, hvalue_z i] at h
    exact h
  have hclear_exact : ∀ s, ∑ i, z i s
      = ∑ i, endowmentLeafGoods E i s := by
    intro s
    have h := hcs s
    simp only [Finset.univ_eq_empty, Finset.sum_empty,
      add_zero] at h
    have hdiff : (∑ i, endowmentLeafGoods E i s)
        - ∑ i, z i s = 0 :=
      (mul_eq_zero.mp h).resolve_left (hPpos s).ne'
    linarith
  have hroot_clear : ∀ g, ∑ i, xRoot i g
      = (∑ i, E.omegaRoot i g)
        - ∑ k, reqRoot E.Δ E.stockRoot E.stockMid k g := by
    intro g
    have h := hclear_exact (Sum.inl g)
    have hsum : (∑ i, endowmentLeafGoods E i (Sum.inl g))
        = (∑ i, E.omegaRoot i g)
          - ∑ k, reqRoot E.Δ E.stockRoot E.stockMid k g := by
      show (∑ i, E.endowRoot i g) = _
      unfold TreeEconomy.endowRoot
      rw [Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_mul, E.theta_sum k, one_mul]
    rw [hsum] at h
    exact h
  have hmid_clear : ∀ d g, ∑ i, xMid i d g
      = (∑ i, E.omegaMid i d g)
        - ∑ k, reqMid E.Δ E.stockMid E.stockLeaf k d g := by
    intro d g
    have h := hclear_exact (Sum.inr (Sum.inl (d, g)))
    have hsum :
        (∑ i, endowmentLeafGoods E i (Sum.inr (Sum.inl (d, g))))
        = (∑ i, E.omegaMid i d g)
          - ∑ k, reqMid E.Δ E.stockMid E.stockLeaf k d g := by
      show (∑ i, E.endowMid i d g) = _
      unfold TreeEconomy.endowMid
      rw [Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_mul, E.theta_sum k, one_mul]
    rw [hsum] at h
    exact h
  have hleaf_clear : ∀ d e g, ∑ i, xLeaf i d e g
      = ∑ i, E.endowLeaf i d e g := by
    intro d e g
    have h := hclear_exact
      (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))
    exact h
  have ha0_clear : ∀ k, ∑ i, alpha0 i k = 1 := by
    intro k
    have h := hclear_exact (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
    have hsum : (∑ i, endowmentLeafGoods E i
          (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))
        = ∑ i, E.theta i k := rfl
    rw [hsum, E.theta_sum k] at h
    exact h
  have ha1_clear : ∀ d k, ∑ i, alpha1 i d k = 1 := by
    intro d k
    have h := hclear_exact
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
    have hsum : (∑ i, endowmentLeafGoods E i
          (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k))))))
        = ∑ i, E.theta i k := rfl
    rw [hsum, E.theta_sum k] at h
    exact h
  have hmid_agg : ∀ d g,
      ∑ i, planLeafGoods E (xRoot i) (xMid i) (xLeaf i)
          (alpha0 i) (alpha1 i) (Sum.inr (Sum.inl d)) g
      = ((∑ i, E.omegaMid i d g)
          - ∑ k, reqMid E.Δ E.stockMid E.stockLeaf k d g)
        + ∑ k, E.divMid k d g := by
    intro d g
    simp only [planLeafGoods, Finset.sum_add_distrib]
    rw [hmid_clear d g]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_mul, ha0_clear k, one_mul]
  have hleaf_agg : ∀ d e g,
      ∑ i, planLeafGoods E (xRoot i) (xMid i) (xLeaf i)
          (alpha0 i) (alpha1 i) (Sum.inr (Sum.inr (d, e))) g
      = (∑ i, E.endowLeaf i d e g)
        + ∑ k, E.divLeaf k d e g := by
    intro d e g
    simp only [planLeafGoods, Finset.sum_add_distrib]
    rw [hleaf_clear d e g]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_mul, ha1_clear d k, one_mul]
  have hleaf_value_pos : ∀ i,
      0 < leafValue pLeaf (E.endowLeaf i) :=
    fun i => leafValue_pos_of_pos pLeaf (E.endowLeaf i)
      hpLeaf_pos (fun d e g => hendowLeaf_pos i d e g)
  have hq1_le : ∀ d k, q1 d k
      ≤ ∑ e, ∑ g, pLeaf d e g * E.divLeaf k d e g := by
    intro d0 k0
    by_contra hcon
    push Not at hcon
    have hex : ∃ i, 0 < alpha1 i d0 k0 := by
      by_contra hnone
      push Not at hnone
      have hsum_le : (∑ i, alpha1 i d0 k0) ≤ 0 :=
        Finset.sum_nonpos fun i _ => hnone i
      rw [ha1_clear d0 k0] at hsum_le
      linarith
    obtain ⟨i, hi⟩ := hex
    obtain ⟨g0⟩ := ‹Nonempty G›
    set ε : ℝ := alpha1 i d0 k0 / 2 with hε_def
    have hε : 0 < ε := by linarith
    set t : ℝ := ε * (q1 d0 k0
      - ∑ e, ∑ g, pLeaf d0 e g * E.divLeaf k0 d0 e g)
      / (2 * pRoot g0) with ht_def
    have ht : 0 < t := by
      apply div_pos _ (by linarith [hpRoot_pos g0])
      exact mul_pos hε (sub_pos.mpr hcon)
    have hval_alt :
        valueLeafGoods pRoot pMid pLeaf q0 q1
            (fun g => xRoot i g + if g = g0 then t else 0)
            (xMid i)
            (fun d e g => xLeaf i d e g
              + if d = d0 then ε * E.divLeaf k0 d e g else 0)
            (alpha0 i)
            (fun d k => alpha1 i d k
              + if d = d0 ∧ k = k0 then -ε else 0)
          = valueLeafGoods pRoot pMid pLeaf q0 q1 (xRoot i)
              (xMid i) (xLeaf i) (alpha0 i) (alpha1 i)
            + pRoot g0 * t
            + ε * (∑ e, ∑ g, pLeaf d0 e g
                * E.divLeaf k0 d0 e g)
            - ε * q1 d0 k0 := by
      unfold valueLeafGoods valueOf
      rw [GeneralOwnershipClaimTrade.rootValue_indicator,
        leafValue_add_div, claimSum_indicator]
      ring
    have hbud_alt :
        valueLeafGoods pRoot pMid pLeaf q0 q1
            (fun g => xRoot i g + if g = g0 then t else 0)
            (xMid i)
            (fun d e g => xLeaf i d e g
              + if d = d0 then ε * E.divLeaf k0 d e g else 0)
            (alpha0 i)
            (fun d k => alpha1 i d k
              + if d = d0 ∧ k = k0 then -ε else 0)
          ≤ wealthLeafGoods E pRoot pMid pLeaf q0 q1 i := by
      rw [hval_alt, hbudget_eq i]
      have hpt : pRoot g0 * t
          = ε * (q1 d0 k0
            - ∑ e, ∑ g, pLeaf d0 e g * E.divLeaf k0 d0 e g)
            / 2 := by
        rw [ht_def]
        field_simp [(hpRoot_pos g0).ne']
      rw [hpt]
      have hgap : 0 < ε * (q1 d0 k0
          - ∑ e, ∑ g, pLeaf d0 e g * E.divLeaf k0 d0 e g) :=
        mul_pos hε (sub_pos.mpr hcon)
      linarith
    have hle := hopt i
      (fun g => xRoot i g + if g = g0 then t else 0)
      (xMid i)
      (fun d e g => xLeaf i d e g
        + if d = d0 then ε * E.divLeaf k0 d e g else 0)
      (alpha0 i)
      (fun d k => alpha1 i d k
        + if d = d0 ∧ k = k0 then -ε else 0)
      (fun g => by
        split_ifs <;> linarith [hxRoot_nonneg i g, ht.le])
      (hxMid_nonneg i)
      (fun d e g => by
        split_ifs with hd
        · have hdiv := E.divLeaf_nonneg k0 d e g
          have hprod : 0 ≤ ε * E.divLeaf k0 d e g :=
            mul_nonneg hε.le hdiv
          linarith [hxLeaf_nonneg i d e g]
        · simpa using hxLeaf_nonneg i d e g)
      (ha0_nonneg i)
      (fun d k => by
        by_cases h : d = d0 ∧ k = k0
        · obtain ⟨rfl, rfl⟩ := h
          simp only [true_and, ite_true]
          linarith [hi, hε]
        · simp [h, ha1_nonneg i d k])
      hbud_alt
    have hgt : E.U i (planLeafGoods E (xRoot i) (xMid i)
          (xLeaf i) (alpha0 i) (alpha1 i))
        < E.U i (planLeafGoods E
            (fun g => xRoot i g + if g = g0 then t else 0)
            (xMid i)
            (fun d e g => xLeaf i d e g
              + if d = d0 then ε * E.divLeaf k0 d e g else 0)
            (alpha0 i)
            (fun d k => alpha1 i d k
              + if d = d0 ∧ k = k0 then -ε else 0)) := by
      apply E.U_mono i
      · intro n g
        cases n with
        | inl _ =>
            simp only [planLeafGoods]
            split_ifs <;> linarith [ht.le]
        | inr n =>
            cases n with
            | inl d => simp [planLeafGoods]
            | inr de =>
                obtain ⟨d, e⟩ := de
                simp only [planLeafGoods]
                by_cases hd : d = d0
                · have hsum_eq :
                      (∑ k, (alpha1 i d k
                          + if d = d0 ∧ k = k0 then -ε else 0)
                        * E.divLeaf k d e g)
                      = (∑ k, alpha1 i d k
                            * E.divLeaf k d e g)
                        - ε * E.divLeaf k0 d e g := by
                    calc (∑ k, (alpha1 i d k
                            + if d = d0 ∧ k = k0 then -ε else 0)
                          * E.divLeaf k d e g)
                        = ∑ k, (alpha1 i d k * E.divLeaf k d e g
                            + if k = k0
                                then -ε * E.divLeaf k0 d e g
                              else 0) := by
                          refine Finset.sum_congr rfl fun k _ => ?_
                          by_cases hk : k = k0
                          · subst hk
                            simp [hd]
                            ring
                          · simp [hk]
                      _ = (∑ k, alpha1 i d k * E.divLeaf k d e g)
                          + ∑ k, (if k = k0
                              then -ε * E.divLeaf k0 d e g
                              else 0) :=
                          Finset.sum_add_distrib
                      _ = (∑ k, alpha1 i d k * E.divLeaf k d e g)
                          - ε * E.divLeaf k0 d e g := by
                        simp
                        ring
                  rw [ite_eq_left hd, hsum_eq]
                  linarith
                · simp [hd]
      · refine ⟨Sum.inl (), g0, ?_⟩
        simp [planLeafGoods, ht]
    linarith
  exact ⟨pRoot, pMid, pLeaf, q0, q1, xRoot, xMid, xLeaf,
    alpha0, alpha1, hpRoot_pos, hpMid_pos, hpLeaf_pos,
    hq0_pos, hq1_pos, hP_sum, hxRoot_nonneg, hxMid_nonneg,
    hxLeaf_nonneg, ha0_nonneg, ha1_nonneg, hbudget_eq, hopt,
    hroot_clear, hmid_clear, hleaf_clear, ha0_clear, ha1_clear,
    hmid_agg, hleaf_agg, hleaf_value_pos, hq1_le⟩

/-- Sector form at derived leaf prices, PROVED as stated and
PARTIAL as a full joint equilibrium. Composing
`leaf_market_equilibrium_exists` by name with
`sector_best_response` by name at the derived root,
intermediate and leaf prices: every sector tuple is capped
feasible, maximises `sectorProfit` at those prices, has
nonnegative profit and invests exactly the required minima.
The final conditional conjunct composes
`sector_capLarge_best_response` by name: under
`sectorCapLarge` at the derived prices, an uncapped
maximiser exists strictly below the cap. Cap largeness at
derived prices is not derived, sector choice does not feed
back into dividends or clearing, chosen sector leaf output
need not equal `divLeaf`, and sector profit receiver is
NOWHERE. -/
theorem leaf_market_sector_same_prices [DecidableEq L]
    (E : TreeEconomy I K D L G)
    (hendowLeaf_pos : ∀ i d e g, 0 < E.endowLeaf i d e g)
    (S : SectorTech K D L G) :
    ∃ (pRoot : G -> ℝ) (pMid : D -> G -> ℝ)
      (pLeaf : D -> L -> G -> ℝ) (q0 : K -> ℝ)
      (q1 : D -> K -> ℝ) (xRoot : I -> G -> ℝ)
      (xMid : I -> D -> G -> ℝ)
      (xLeaf : I -> D -> L -> G -> ℝ)
      (alpha0 : I -> K -> ℝ) (alpha1 : I -> D -> K -> ℝ)
      (z : K -> TreeTuple D L G),
      LeafMarketEquilibrium E pRoot pMid pLeaf q0 q1 xRoot
          xMid xLeaf alpha0 alpha1 ∧
      (∀ k, z k ∈ treeTupleSet S k ∧
        (∀ z' : TreeTuple D L G, z' ∈ treeTupleSet S k ->
          sectorProfit pRoot pMid pLeaf z'
            ≤ sectorProfit pRoot pMid pLeaf (z k)) ∧
        0 ≤ sectorProfit pRoot pMid pLeaf (z k) ∧
        (∀ g, (z k).2.2.1 g
          = reqRoot S.Δ (fun _ => S.stockRoot k)
              (fun _ => (z k).1) k g) ∧
        (∀ d g, (z k).2.2.2.1 d g
          = reqMid S.Δ (fun _ => (z k).1)
              (fun _ => (z k).2.1) k d g)) ∧
      ((∀ k, sectorCapLarge S k pRoot pMid pLeaf) ->
        ∀ k, ∃ w : TreeTuple D L G, w ∈ treeTupleSet S k ∧
          (∀ w' : TreeTuple D L G, treeFeasible S k w' ->
            sectorProfit pRoot pMid pLeaf w'
              ≤ sectorProfit pRoot pMid pLeaf w) ∧
          0 ≤ sectorProfit pRoot pMid pLeaf w ∧
          (∀ g, w.2.2.1 g < S.cap k g) ∧
          (∀ d g, w.2.2.2.1 d g < S.cap k g)) := by
  obtain ⟨pRoot, pMid, pLeaf, q0, q1, xRoot, xMid, xLeaf,
    alpha0, alpha1, hleaf⟩ :=
    leaf_market_equilibrium_exists E hendowLeaf_pos
  have hpRoot : ∀ g, 0 < pRoot g := hleaf.1
  have hpMid : ∀ d g, 0 < pMid d g := hleaf.2.1
  have hpLeaf : ∀ d e g, 0 < pLeaf d e g := hleaf.2.2.1
  have hchoice : ∀ k, ∃ z : TreeTuple D L G,
      z ∈ treeTupleSet S k ∧
      (∀ z' : TreeTuple D L G, z' ∈ treeTupleSet S k ->
        sectorProfit pRoot pMid pLeaf z'
          ≤ sectorProfit pRoot pMid pLeaf z) ∧
      0 ≤ sectorProfit pRoot pMid pLeaf z ∧
      (∀ g, z.2.2.1 g
        = reqRoot S.Δ (fun _ => S.stockRoot k) (fun _ => z.1)
            k g) ∧
      (∀ d g, z.2.2.2.1 d g
        = reqMid S.Δ (fun _ => z.1) (fun _ => z.2.1) k d g) :=
    fun k => sector_best_response S k pRoot pMid pLeaf hpRoot
      hpMid (fun d e g => (hpLeaf d e g).le)
  choose z hz using hchoice
  refine ⟨pRoot, pMid, pLeaf, q0, q1, xRoot, xMid, xLeaf,
    alpha0, alpha1, z, hleaf, hz, fun hcap k => ?_⟩
  obtain ⟨w, hw, huncapped, hprofit, hslackR, hslackM,
    _hreqR, _hreqM⟩ :=
    sector_capLarge_best_response S k pRoot pMid pLeaf hpRoot
      hpMid (fun d e g => (hpLeaf d e g).le) (hcap k)
  exact ⟨w, hw, huncapped, hprofit, hslackR, hslackM⟩

/-- Leaf witness economy: `witnessEconomy` with unit leaf
endowment at every leaf node, every other field unchanged,
so leaf endowment positivity holds. -/
def leafWitnessEconomy :
    TreeEconomy (Fin 2) Unit Bool Bool Unit :=
  { witnessEconomy with
    endowLeaf := fun _ _ _ _ => 1
    endowLeaf_nonneg := fun _ _ _ _ => zero_le_one }

theorem leafWitness_endowLeaf_pos :
    ∀ i d e g, 0 < leafWitnessEconomy.endowLeaf i d e g :=
  fun _ _ _ _ => one_pos

theorem leafWitness_endowLeaf (i : Fin 2) (d e : Bool)
    (g : Unit) : leafWitnessEconomy.endowLeaf i d e g = 1 :=
  rfl

theorem leafWitness_divLeaf (k : Unit) (d e : Bool) (g : Unit) :
    leafWitnessEconomy.divLeaf k d e g = 1 := rfl

/-- R8 witness, applying `leaf_market_equilibrium_exists` by
name to `leafWitnessEconomy` with
`leafWitness_endowLeaf_pos`: positive derived leaf prices,
exact leaf clearing against aggregate endowment `2`,
aggregate leaf plan consumption `3`, positive leaf endowment
value, budget exhaustion with the leaf charge, and the strip
price at most leaf dividend value. No unique price and no
strip price equality is claimed. -/
theorem leaf_witness :
    ∃ (pRoot : Unit -> ℝ) (pMid : Bool -> Unit -> ℝ)
      (pLeaf : Bool -> Bool -> Unit -> ℝ) (q0 : Unit -> ℝ)
      (q1 : Bool -> Unit -> ℝ) (xRoot : Fin 2 -> Unit -> ℝ)
      (xMid : Fin 2 -> Bool -> Unit -> ℝ)
      (xLeaf : Fin 2 -> Bool -> Bool -> Unit -> ℝ)
      (alpha0 : Fin 2 -> Unit -> ℝ)
      (alpha1 : Fin 2 -> Bool -> Unit -> ℝ),
      (∀ d e g, 0 < pLeaf d e g) ∧
      (∀ d e g, ∑ i, xLeaf i d e g = 2) ∧
      (∀ d e g, ∑ i, planLeafGoods leafWitnessEconomy
          (xRoot i) (xMid i) (xLeaf i) (alpha0 i) (alpha1 i)
          (Sum.inr (Sum.inr (d, e))) g = 3) ∧
      (∀ i, 0 < leafValue pLeaf
          (leafWitnessEconomy.endowLeaf i)) ∧
      (∀ i, valueLeafGoods pRoot pMid pLeaf q0 q1 (xRoot i)
          (xMid i) (xLeaf i) (alpha0 i) (alpha1 i)
        = wealthLeafGoods leafWitnessEconomy pRoot pMid pLeaf
            q0 q1 i) ∧
      (∀ d k, q1 d k
        ≤ ∑ e, ∑ g, pLeaf d e g
            * leafWitnessEconomy.divLeaf k d e g) ∧
      (∑ g, pRoot g) + (∑ d, ∑ g, pMid d g)
        + (∑ d, ∑ e, ∑ g, pLeaf d e g)
        + (∑ k, q0 k) + (∑ d, ∑ k, q1 d k) = 1 := by
  obtain ⟨pRoot, pMid, pLeaf, q0, q1, xRoot, xMid, xLeaf,
    alpha0, alpha1, _hpR, _hpM, hpLeaf, _hq0, _hq1, hsum,
    _hxR, _hxM, _hxL, _ha0, _ha1, hbudget, _hopt,
    _hrootclear, _hmidclear, hleafclear, _ha0clear, _ha1clear,
    _hmidagg, hleafagg, hleafval, hq1le⟩ :=
    leaf_market_equilibrium_exists leafWitnessEconomy
      leafWitness_endowLeaf_pos
  refine ⟨pRoot, pMid, pLeaf, q0, q1, xRoot, xMid, xLeaf,
    alpha0, alpha1, hpLeaf, fun d e g => ?_,
    fun d e g => ?_, hleafval, hbudget, hq1le, hsum⟩
  · have h := hleafclear d e g
    rw [h]
    simp only [leafWitness_endowLeaf, Fin.sum_univ_two]
    norm_num
  · have h := hleafagg d e g
    rw [h]
    simp only [leafWitness_endowLeaf, leafWitness_divLeaf,
      Fin.sum_univ_two, Finset.univ_unique, Finset.sum_singleton]
    norm_num

/-- R8 sector witness, applying
`leaf_market_sector_same_prices` by name to
`leafWitnessEconomy` and `sectorWitnessTech`: positive
derived leaf prices, exact leaf clearing against aggregate
endowment `2`, and a capped feasible sector tuple maximising
`sectorProfit` at the derived prices with nonnegative
profit. -/
theorem leaf_sector_witness :
    ∃ (pRoot : Unit -> ℝ) (pMid : Bool -> Unit -> ℝ)
      (pLeaf : Bool -> Bool -> Unit -> ℝ)
      (xLeaf : Fin 2 -> Bool -> Bool -> Unit -> ℝ)
      (z : Unit -> TreeTuple Bool Bool Unit),
      (∀ d e g, 0 < pLeaf d e g) ∧
      (∀ d e g, ∑ i, xLeaf i d e g = 2) ∧
      (∀ k, z k ∈ treeTupleSet sectorWitnessTech k ∧
        (∀ z' : TreeTuple Bool Bool Unit,
          z' ∈ treeTupleSet sectorWitnessTech k ->
          sectorProfit pRoot pMid pLeaf z'
            ≤ sectorProfit pRoot pMid pLeaf (z k)) ∧
        0 ≤ sectorProfit pRoot pMid pLeaf (z k)) := by
  obtain ⟨pRoot, pMid, pLeaf, _q0, _q1, _xRoot, _xMid, xLeaf,
    _alpha0, _alpha1, z, hleaf, hsector, _hcap⟩ :=
    leaf_market_sector_same_prices leafWitnessEconomy
      leafWitness_endowLeaf_pos sectorWitnessTech
  obtain ⟨_hpR, _hpM, hpLeaf, _hq0, _hq1, _hsum, _hxR, _hxM,
    _hxL, _ha0, _ha1, _hbudget, _hopt, _hrootclear,
    _hmidclear, hleafclear, _ha0clear, _ha1clear, _hmidagg,
    _hleafagg, _hleafval, _hq1le⟩ := hleaf
  refine ⟨pRoot, pMid, pLeaf, xLeaf, z, hpLeaf,
    fun d e g => ?_, fun k => ?_⟩
  · have h := hleafclear d e g
    rw [h]
    simp only [leafWitness_endowLeaf, Fin.sum_univ_two]
    norm_num
  · obtain ⟨hz, hmax, hprofit, _hreqR, _hreqM⟩ := hsector k
    exact ⟨hz, hmax, hprofit⟩

/-- NEGATIVE dropping `hendowLeaf_pos` in the same model:
`witnessEconomy` has zero leaf endowment, so exact leaf
clearing with nonnegative chosen leaf goods forces every
chosen leaf goods quantity to zero and leaf endowment value
to zero at any leaf prices. The leaf goods market is empty
without leaf endowment positivity, and the positive leaf
endowment value conclusion of the headline fails. -/
theorem leaf_endowment_pos_NEGATIVE
    (pLeaf : Bool -> Bool -> Unit -> ℝ)
    (xLeaf : Fin 2 -> Bool -> Bool -> Unit -> ℝ)
    (hxLeaf : ∀ i d e g, 0 ≤ xLeaf i d e g)
    (hclear : ∀ d e g, ∑ i, xLeaf i d e g
      = ∑ i, witnessEconomy.endowLeaf i d e g) :
    (∀ i d e g, xLeaf i d e g = 0) ∧
    ∀ i, leafValue pLeaf (witnessEconomy.endowLeaf i) = 0 := by
  constructor
  · intro i d e g
    have h := hclear d e g
    have hzero : (∑ j, xLeaf j d e g) = 0 := by
      rw [h]
      simp [witnessEconomy]
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => hxLeaf j d e g)).mp hzero i (Finset.mem_univ i)
  · intro i
    unfold leafValue
    simp [witnessEconomy]

/-! R8 closing limits. Proved in this round: leaf goods as
root-traded dated commodities with chosen leaf goods in the
plan, leaf endowment positivity as a named hypothesis, the
leaf endowment budget charge in wealth, positive derived
leaf prices jointly normalised with all other prices, exact
leaf clearing, aggregate leaf plan consumption, budget
exhaustion and joint optimality including leaf goods, the
leaf strip price at most leaf dividend value by replication,
sector best response at the derived prices composing
`sector_best_response` by name, and the conditional uncapped
sector conclusion composing `sector_capLarge_best_response`
by name under cap largeness at derived prices. PARTIAL as a
full joint equilibrium and OPEN: strip price equality with
dividend value, since the reverse replication needs one
household goods holdings dominating the dividend bundle;
sector output feeding back into dividends and clearing, so
chosen sector leaf output need not equal `divLeaf` and this
is not a firm equilibrium; joining the leaf commodity to the
Kakutani fixed point of R5 to R7, where
`joint_boxLarge_equilibrium_exists` still has supplied leaf
prices and cap largeness or slack at equilibrium prices is
not derived; resale, rebalancing, intermediate node budgets
and Euler equations; and receivers for sector profit, output
buyers and investment suppliers. No quantity is paid twice:
leaf goods purchases are PAID through the budget with net
zero by exact clearing, leaf dividends are PAID in kind by
definition with production cost NOWHERE, the strip price gap
below dividend value is NOWHERE, and sector output value in
`sectorProfit` remains accounting only with buyer, supplier
and profit receiver NOWHERE. -/


/-! ### Kakutani leaf join round (R9): leaf goods inside the
joint fixed point

Status: headline PROVED as stated under the named box
hypothesis `jointLeafBoxLarge`, PARTIAL as a full joint
equilibrium. This round joins the leaf commodity of R8 to
the Kakutani fixed point of R5 to R7. Leaf goods are
commodity coordinates inside the fixed point: the price
vector lives on the enlarged simplex over `CommodityLeaf`,
so the leaf price `leafPrices p` is endogenous, extracted
from the fixed point price, not supplied. Sector choice is
the argmax correspondence jointly in root, intermediate
and leaf prices, household demand is over root,
intermediate and leaf goods and both strips with sector
intermediate and leaf output as the dividend bundles, so
sector output feeds dividends and clearing at the same
fixed point. Investment is charged once to initial owners
through joint wealth and counted once as a use of root and
intermediate goods in excess demand; output is paid in
kind once through strip holdings multiplying sector
output, on top of chosen intermediate and leaf goods;
leaf goods clear against aggregate leaf endowment, which
is charged in wealth at the derived leaf price under
`hendowLeaf_pos` in `JointLeafEconomy`. The exact Walras
identity holds, the box is strictly nonbinding under
`jointLeafBoxLarge`, root, intermediate and leaf goods
prices are positive, root, intermediate and leaf goods
clear exactly, positive price strips clear exactly, zero
price strips are reallocated to initial holdings with
plan and value unchanged and then every enlarged
commodity clears exactly, budget exhaustion and unboxed
household optimality hold, and sector investment equals
the required minima for the chosen stocks. Each strip
price is positive or the corresponding sector output is
identically zero, and each strip price is at most the
value of its sector output dividend bundle at derived
goods prices, by replication. Equality of strip price
and dividend value is OPEN, as in R8: the reverse
replication needs one household goods holdings dominating
the dividend bundle. Conditional uncapped sector choice
holds under `sectorCapLarge` at the derived prices or
under strict cap slack at the equilibrium tuples; cap
largeness and slack at equilibrium prices are not
derived, and cap affordability points against them.
Resale, rebalancing, intermediate node budgets and Euler
equations remain OPEN. Sector profit is accounting only:
profit receiver, output buyer and investment supplier are
NOWHERE. The supplied leaf price theorem
`joint_boxLarge_equilibrium_exists` is not composed for
the headline, because its commodity space has no leaf
coordinate and its leaf prices are supplied; it is
composed by name only in the labelled supplied price
comparison `jointLeaf_suppliedLeaf_comparison`. The leaf
market machinery of R8 is reused through `CommodityLeaf`,
`planLeafGoods`, `leafValue` and the replication form;
`sector_best_response` is reused through
`sector_capLarge_best_response` in the conditional
uncapped conclusion, and the Kakutani ingredients are the
sector argmax closed graph and household demand closed
graph, here jointly in derived leaf prices.

Leak table, R9.
* Sector root and intermediate investment: PAID once by
  initial owners through the wealth deduction in
  proportion to `theta`, counted once in root and
  intermediate goods excess demand, and equal to the
  required minima at the headline. Investment supplier
  as an agent NOWHERE. The investment cost term inside
  `sectorProfit` is accounting only and is not a second
  charge.
* Sector intermediate and leaf output: PAID in kind once
  to strip holders through holdings multiplying sector
  output in `planLeafWithDividends`, on top of chosen
  goods. Output value inside `sectorProfit` is accounting
  only, output buyer NOWHERE, and is not also paid in
  goods or wealth.
* Leaf goods purchases: PAID by buyers to selling
  households through the root budget at derived leaf
  prices; aggregate net purchases are zero by exact leaf
  clearing. Leaf endowment value is PAID in wealth at
  derived leaf prices and is strictly positive.
* Strip purchases: PAID by buyers to selling households
  through the household budget, with initial holdings in
  wealth. Reallocated zero price strips have value zero
  before and after and pay zero dividend, CANCELS
  exactly. The gap between a strip price and its
  dividend value is paid to no one: NOWHERE, and equality
  is OPEN.
* Sector profit receiver, initial stock payment,
  terminal stock value, stock slack value, resale
  proceeds and issuance proceeds: NOWHERE, and none is
  claimed. No quantity is counted twice: investment is
  charged once, output is received in kind once, leaf
  endowment goods are counted once in clearing, and
  profit is never added to wealth.

Witness. `jointLeafWitnessEconomy` is `leafWitnessEconomy`
with `jointWitnessTech` and box bound `10`.
`jointLeaf_witness` applies the headline by name and
retains positive derived leaf prices, exact leaf clearing
against aggregate leaf endowment `2`, exact root and
intermediate clearing against `2` after sector investment,
strip dichotomy and strip price inequalities, budget
exhaustion, unboxed optimality and exact clearing of
every enlarged commodity after reallocation. No unique
price and no strip price equality is claimed.

NEGATIVE. Dropping exactly `jointLeafBoxLarge` in its
strip part: with box bound `1 / 4` and two households,
every boxed allocation has aggregate root strip holding
at most `1 / 2`, so exact strip clearing against supply
one inside the box is impossible. -/

/-- Root goods prices extracted from an enlarged commodity
price vector with leaf goods. -/
def rootPricesLeaf (p : CommodityLeaf G D L K -> ℝ) :
    G -> ℝ :=
  fun g => p (Sum.inl g)

/-- Intermediate goods prices extracted from an enlarged
commodity price vector with leaf goods. -/
def midPricesLeaf (p : CommodityLeaf G D L K -> ℝ) :
    D -> G -> ℝ :=
  fun d g => p (Sum.inr (Sum.inl (d, g)))

/-- Leaf goods prices extracted from an enlarged commodity
price vector. At the R9 fixed point these prices are
endogenous coordinates of the simplex price, not supplied. -/
def leafPrices (p : CommodityLeaf G D L K -> ℝ) :
    D -> L -> G -> ℝ :=
  fun d e g => p (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))

/-- Sector best response correspondence jointly in root,
intermediate and leaf prices, composing
`MaximumTheorem.argmax` by name over the constant
constraint set `treeTupleSet S k`. Unlike
`sectorBestResponseSet`, leaf prices are a variable of
the correspondence here, so the closed graph is joint in
derived leaf prices. -/
def sectorBestResponseSetLeaf (S : SectorTech K D L G)
    (k : K)
    (prices : (G -> ℝ) × (D -> G -> ℝ)
      × (D -> L -> G -> ℝ)) :
    Set (TreeTuple D L G) :=
  MaximumTheorem.argmax
    (fun pr : ((G -> ℝ) × (D -> G -> ℝ)
        × (D -> L -> G -> ℝ)) × TreeTuple D L G =>
      sectorProfit pr.1.1 pr.1.2.1 pr.1.2.2 pr.2)
    (fun _ => treeTupleSet S k) prices

theorem mem_sectorBestResponseSetLeaf
    (S : SectorTech K D L G) (k : K)
    (prices : (G -> ℝ) × (D -> G -> ℝ)
      × (D -> L -> G -> ℝ))
    (z : TreeTuple D L G) :
    z ∈ sectorBestResponseSetLeaf S k prices ↔
      z ∈ treeTupleSet S k ∧
      ∀ z' : TreeTuple D L G, z' ∈ treeTupleSet S k ->
        sectorProfit prices.1 prices.2.1 prices.2.2 z'
          ≤ sectorProfit prices.1 prices.2.1 prices.2.2 z :=
  Iff.rfl

/-- Sector profit is jointly continuous in root,
intermediate and leaf prices and the sector tuple. The
leaf term is now a product of leaf price and leaf output,
both variables. -/
theorem sectorProfit_continuous_triple :
    Continuous
      (fun pr : ((G -> ℝ) × (D -> G -> ℝ)
          × (D -> L -> G -> ℝ)) × TreeTuple D L G =>
        sectorProfit pr.1.1 pr.1.2.1 pr.1.2.2 pr.2) := by
  have hpR : ∀ g, Continuous
      fun pr : ((G -> ℝ) × (D -> G -> ℝ)
          × (D -> L -> G -> ℝ)) × TreeTuple D L G =>
        pr.1.1 g :=
    fun g => (continuous_apply g).comp
      (continuous_fst.comp continuous_fst)
  have hpM : ∀ d g, Continuous
      fun pr : ((G -> ℝ) × (D -> G -> ℝ)
          × (D -> L -> G -> ℝ)) × TreeTuple D L G =>
        pr.1.2.1 d g :=
    fun d g => (continuous_apply g).comp
      ((continuous_apply d).comp
        (continuous_fst.comp
          (continuous_snd.comp continuous_fst)))
  have hpL : ∀ d e g, Continuous
      fun pr : ((G -> ℝ) × (D -> G -> ℝ)
          × (D -> L -> G -> ℝ)) × TreeTuple D L G =>
        pr.1.2.2 d e g :=
    fun d e g => (continuous_apply g).comp
      ((continuous_apply e).comp
        ((continuous_apply d).comp
          (continuous_snd.comp
            (continuous_snd.comp continuous_fst))))
  have hcR : ∀ g, Continuous
      fun pr : ((G -> ℝ) × (D -> G -> ℝ)
          × (D -> L -> G -> ℝ)) × TreeTuple D L G =>
        pr.2.2.2.1 g :=
    fun g => (continuous_apply g).comp
      (continuous_fst.comp
        (continuous_snd.comp
          (continuous_snd.comp continuous_snd)))
  have hcM : ∀ d g, Continuous
      fun pr : ((G -> ℝ) × (D -> G -> ℝ)
          × (D -> L -> G -> ℝ)) × TreeTuple D L G =>
        pr.2.2.2.2.1 d g :=
    fun d g => (continuous_apply g).comp
      ((continuous_apply d).comp
        (continuous_fst.comp
          (continuous_snd.comp
            (continuous_snd.comp
              (continuous_snd.comp continuous_snd)))))
  have hcOM : ∀ d g, Continuous
      fun pr : ((G -> ℝ) × (D -> G -> ℝ)
          × (D -> L -> G -> ℝ)) × TreeTuple D L G =>
        pr.2.2.2.2.2.1 d g :=
    fun d g => (continuous_apply g).comp
      ((continuous_apply d).comp
        (continuous_fst.comp
          (continuous_snd.comp
            (continuous_snd.comp
              (continuous_snd.comp
                (continuous_snd.comp continuous_snd))))))
  have hcOL : ∀ d e g, Continuous
      fun pr : ((G -> ℝ) × (D -> G -> ℝ)
          × (D -> L -> G -> ℝ)) × TreeTuple D L G =>
        pr.2.2.2.2.2.2 d e g :=
    fun d e g => (continuous_apply g).comp
      ((continuous_apply e).comp
        ((continuous_apply d).comp
          (continuous_snd.comp
            (continuous_snd.comp
              (continuous_snd.comp
                (continuous_snd.comp
                  (continuous_snd.comp continuous_snd)))))))
  unfold sectorProfit
  refine Continuous.sub (Continuous.sub
    (Continuous.add ?_ ?_) ?_) ?_
  · exact continuous_finsetSum _ fun d _ =>
      continuous_finsetSum _ fun g _ =>
        (hpM d g).mul (hcOM d g)
  · exact continuous_finsetSum _ fun d _ =>
      continuous_finsetSum _ fun e _ =>
        continuous_finsetSum _ fun g _ =>
          (hpL d e g).mul (hcOL d e g)
  · exact continuous_finsetSum _ fun g _ =>
      (hpR g).mul (hcR g)
  · exact continuous_finsetSum _ fun d _ =>
      continuous_finsetSum _ fun g _ =>
        (hpM d g).mul (hcM d g)

theorem sectorBestResponseSetLeaf_nonempty
    (S : SectorTech K D L G) (k : K)
    (prices : (G -> ℝ) × (D -> G -> ℝ)
      × (D -> L -> G -> ℝ)) :
    (sectorBestResponseSetLeaf S k prices).Nonempty :=
  MaximumTheorem.argmax_nonempty _ _ prices
    (treeTupleSet_compact S k) (treeTupleSet_nonempty S k)
    (sectorProfit_continuous prices.1 prices.2.1 prices.2.2)

theorem sectorBestResponseSetLeaf_convex
    (S : SectorTech K D L G) (k : K)
    (prices : (G -> ℝ) × (D -> G -> ℝ)
      × (D -> L -> G -> ℝ)) :
    Convex ℝ (sectorBestResponseSetLeaf S k prices) := by
  intro z hz w hw a b ha hb hab
  rw [mem_sectorBestResponseSetLeaf] at hz hw ⊢
  refine ⟨treeTupleSet_convex S k hz.1 hw.1 ha hb hab,
    fun z' hz' => ?_⟩
  rw [sectorProfit_mix]
  have h1 := mul_le_mul_of_nonneg_left (hz.2 z' hz') ha
  have h2 := mul_le_mul_of_nonneg_left (hw.2 z' hz') hb
  have h3 : a * sectorProfit prices.1 prices.2.1 prices.2.2 z'
      + b * sectorProfit prices.1 prices.2.1 prices.2.2 z'
      = sectorProfit prices.1 prices.2.1 prices.2.2 z' := by
    rw [← add_mul, hab, one_mul]
  linarith

/-- Closed graph of the sector best response correspondence
jointly in root, intermediate and leaf prices and tuples,
composing `MaximumTheorem.argmax_closedGraph` by name with
`sectorProfit_continuous_triple`. -/
theorem sectorBestResponseSetLeaf_closedGraph
    (S : SectorTech K D L G) (k : K) :
    IsClosed {pr : ((G -> ℝ) × (D -> G -> ℝ)
        × (D -> L -> G -> ℝ)) × TreeTuple D L G |
      pr.2 ∈ sectorBestResponseSetLeaf S k pr.1} :=
  MaximumTheorem.argmax_closedGraph _
    sectorProfit_continuous_triple _
    ((treeTupleSet_closed S k).preimage continuous_snd)
    (fun _ y hy _ _ =>
      ⟨fun _ => y, fun _ => hy, tendsto_const_nhds⟩)

theorem sectorBestResponseSetLeaf_compact
    (S : SectorTech K D L G) (k : K)
    (prices : (G -> ℝ) × (D -> G -> ℝ)
      × (D -> L -> G -> ℝ)) :
    IsCompact (sectorBestResponseSetLeaf S k prices) := by
  have hclosed : IsClosed
      (sectorBestResponseSetLeaf S k prices) := by
    have h := (sectorBestResponseSetLeaf_closedGraph S k).preimage
      (continuous_const.prodMk continuous_id :
        Continuous fun z : TreeTuple D L G => (prices, z))
    exact h
  exact (treeTupleSet_compact S k).of_isClosed_subset hclosed
    (fun z hz => ((mem_sectorBestResponseSetLeaf S k prices
      z).mp hz).1)

/-- Consumption plan over the enlarged bundle with dividend
bundles as parameters: chosen root goods, chosen
intermediate goods plus root strip holdings times the
parameter intermediate dividend bundle, and chosen leaf
goods plus contingent strip holdings times the parameter
leaf dividend bundle. The leaf endowment is not added,
because it is a priced endowment coordinate traded at the
root, as in `planLeafGoods`. At the definitional dividend
bundles this is `planLeafGoods`, by
`planLeafWithDividends_eq_planLeafGoods`. -/
def planLeafWithDividends
    (divMidParam : K -> D -> G -> ℝ)
    (divLeafParam : K -> D -> L -> G -> ℝ)
    (z : CommodityLeaf G D L K -> ℝ) : Node D L -> G -> ℝ :=
  fun n g => match n with
    | Sum.inl _ => z (Sum.inl g)
    | Sum.inr (Sum.inl d) =>
        z (Sum.inr (Sum.inl (d, g)))
          + ∑ k, z (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
              * divMidParam k d g
    | Sum.inr (Sum.inr (d, e)) =>
        z (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))
          + ∑ k, z (Sum.inr (Sum.inr
                (Sum.inr (Sum.inr (d, k)))))
              * divLeafParam k d e g

theorem planLeafWithDividends_eq_planLeafGoods
    (E : TreeEconomy I K D L G)
    (z : CommodityLeaf G D L K -> ℝ) :
    planLeafWithDividends E.divMid E.divLeaf z
      = planLeafGoods E (fun g => z (Sum.inl g))
          (fun d g => z (Sum.inr (Sum.inl (d, g))))
          (fun d e g =>
            z (Sum.inr (Sum.inr (Sum.inl ((d, e), g)))))
          (fun k =>
            z (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))
          (fun d k =>
            z (Sum.inr (Sum.inr
              (Sum.inr (Sum.inr (d, k)))))) := rfl

theorem planLeafWithDividends_affine
    (divMidParam : K -> D -> G -> ℝ)
    (divLeafParam : K -> D -> L -> G -> ℝ)
    (z w : CommodityLeaf G D L K -> ℝ) (a b : ℝ)
    (_hab : a + b = 1) :
    planLeafWithDividends divMidParam divLeafParam
        (a • z + b • w)
      = a • planLeafWithDividends divMidParam divLeafParam z
        + b • planLeafWithDividends divMidParam divLeafParam w := by
  have hsum : ∀ (u v div : K -> ℝ),
      (∑ k, (a * u k + b * v k) * div k)
        = a * (∑ k, u k * div k) + b * (∑ k, v k * div k) := by
    intro u v div
    rw [Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  funext n g
  cases n with
  | inl _ =>
      simp [planLeafWithDividends, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
  | inr n =>
      cases n with
      | inl d =>
          simp only [planLeafWithDividends, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul]
          rw [hsum]
          ring
      | inr de =>
          obtain ⟨d, e⟩ := de
          simp only [planLeafWithDividends, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul]
          rw [hsum]
          ring

theorem utilityLeafWithDividends_concave
    (E : TreeEconomy I K D L G) (i : I)
    (divMidParam : K -> D -> G -> ℝ)
    (divLeafParam : K -> D -> L -> G -> ℝ) :
    ConcaveOn ℝ Set.univ
      (fun z : CommodityLeaf G D L K -> ℝ =>
        E.U i (planLeafWithDividends divMidParam
          divLeafParam z)) := by
  refine ⟨convex_univ, ?_⟩
  intro z _ w _ a b ha hb hab
  have h := (E.U_concave i).2
    (x := planLeafWithDividends divMidParam divLeafParam z)
    (y := planLeafWithDividends divMidParam divLeafParam w)
    (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  rw [← planLeafWithDividends_affine divMidParam divLeafParam
    z w a b hab] at h
  exact h

/-- Household budget set in the enlarged commodity space at
parameter prices and parameter wealth, inside the box
`[0, M]`. -/
def budgetLeafBox (M : ℝ)
    (price : CommodityLeaf G D L K -> ℝ) (wealth : ℝ) :
    Set (CommodityLeaf G D L K -> ℝ) :=
  {z | (∀ s, 0 ≤ z s ∧ z s ≤ M)
    ∧ MaximumTheorem.val price z ≤ wealth}

theorem budgetLeafBox_convex (M : ℝ)
    (price : CommodityLeaf G D L K -> ℝ) (wealth : ℝ) :
    Convex ℝ (budgetLeafBox M price wealth) := by
  intro z hz w hw a b ha hb hab
  refine ⟨fun s => ⟨?_, ?_⟩, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hz.1 s).1)
      (mul_nonneg hb (hw.1 s).1)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (hz.1 s).2 ha
    have h2 := mul_le_mul_of_nonneg_left (hw.1 s).2 hb
    have h3 : a * M + b * M = M := by
      rw [← add_mul, hab, one_mul]
    linarith
  · rw [MaximumTheorem.val_lin]
    have h1 := mul_le_mul_of_nonneg_left hz.2 ha
    have h2 := mul_le_mul_of_nonneg_left hw.2 hb
    have h3 : a * wealth + b * wealth = wealth := by
      rw [← add_mul, hab, one_mul]
    linarith

theorem budgetLeafBox_compact (M : ℝ)
    (price : CommodityLeaf G D L K -> ℝ) (wealth : ℝ) :
    IsCompact (budgetLeafBox M price wealth) := by
  have hclosed : IsClosed (budgetLeafBox M price wealth) := by
    show IsClosed ({z : CommodityLeaf G D L K -> ℝ |
          ∀ s, 0 ≤ z s ∧ z s ≤ M}
        ∩ {z : CommodityLeaf G D L K -> ℝ |
          MaximumTheorem.val price z ≤ wealth})
    refine IsClosed.inter ?_
      (isClosed_le (MaximumTheorem.val_continuous_right price)
        continuous_const)
    simp only [Set.ofPred_forall, Set.ofPred_and]
    exact isClosed_iInter fun s =>
      (isClosed_le continuous_const (continuous_apply s)).inter
        (isClosed_le (continuous_apply s) continuous_const)
  have hsub : budgetLeafBox M price wealth
      ⊆ Set.pi Set.univ (fun _ : CommodityLeaf G D L K =>
          Set.Icc (0 : ℝ) M) :=
    fun z hz s _ => hz.1 s
  exact (isCompact_univ_pi fun _ =>
    isCompact_Icc).of_isClosed_subset hclosed hsub

theorem budgetLeafBox_nonempty (M wealth : ℝ)
    (hM : 0 ≤ M) (hwealth : 0 ≤ wealth)
    (price : CommodityLeaf G D L K -> ℝ) :
    (budgetLeafBox M price wealth).Nonempty := by
  refine ⟨0, fun s => ⟨le_refl 0, ?_⟩, ?_⟩
  · show (0 : CommodityLeaf G D L K -> ℝ) s ≤ M
    simp only [Pi.zero_apply]
    exact hM
  · simp only [MaximumTheorem.val, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero]
    exact hwealth

/-- Household demand over the enlarged bundle, parametric in
prices, dividend bundles and wealth, composing
`MaximumTheorem.argmax` by name. Wealth is strictly
positive in the parameter subtype, as in
`demandWithDividends`. -/
def demandLeafWithDividends (E : TreeEconomy I K D L G)
    (i : I) (M : ℝ)
    (pr : {q : (CommodityLeaf G D L K -> ℝ)
        × (K -> D -> G -> ℝ) × (K -> D -> L -> G -> ℝ)
        × ℝ // 0 < q.2.2.2}) :
    Set (CommodityLeaf G D L K -> ℝ) :=
  MaximumTheorem.argmax
    (fun q : {q : (CommodityLeaf G D L K -> ℝ)
          × (K -> D -> G -> ℝ) × (K -> D -> L -> G -> ℝ)
          × ℝ // 0 < q.2.2.2}
        × (CommodityLeaf G D L K -> ℝ) =>
      E.U i (planLeafWithDividends q.1.1.2.1 q.1.1.2.2.1
        q.2))
    (fun q => budgetLeafBox M q.1.1 q.1.2.2.2) pr

theorem mem_demandLeafWithDividends
    (E : TreeEconomy I K D L G) (i : I) (M : ℝ)
    (pr : {q : (CommodityLeaf G D L K -> ℝ)
        × (K -> D -> G -> ℝ) × (K -> D -> L -> G -> ℝ)
        × ℝ // 0 < q.2.2.2})
    (z : CommodityLeaf G D L K -> ℝ) :
    z ∈ demandLeafWithDividends E i M pr ↔
      z ∈ budgetLeafBox M pr.1.1 pr.1.2.2.2 ∧
      ∀ z' : CommodityLeaf G D L K -> ℝ,
        z' ∈ budgetLeafBox M pr.1.1 pr.1.2.2.2 ->
        E.U i (planLeafWithDividends pr.1.2.1 pr.1.2.2.1 z')
          ≤ E.U i (planLeafWithDividends pr.1.2.1
              pr.1.2.2.1 z) :=
  Iff.rfl

/-- The enlarged demand objective is jointly continuous in
prices, dividend bundles, wealth and the chosen bundle,
including chosen leaf goods and the bilinear strip terms. -/
theorem demandLeafObjective_continuous
    (E : TreeEconomy I K D L G) (i : I) :
    Continuous
      (fun q : {q : (CommodityLeaf G D L K -> ℝ)
            × (K -> D -> G -> ℝ) × (K -> D -> L -> G -> ℝ)
            × ℝ // 0 < q.2.2.2}
          × (CommodityLeaf G D L K -> ℝ) =>
        E.U i (planLeafWithDividends q.1.1.2.1 q.1.1.2.2.1
          q.2)) := by
  have hchoice : ∀ s : CommodityLeaf G D L K, Continuous
      (fun q : {q : (CommodityLeaf G D L K -> ℝ)
            × (K -> D -> G -> ℝ) × (K -> D -> L -> G -> ℝ)
            × ℝ // 0 < q.2.2.2}
          × (CommodityLeaf G D L K -> ℝ) => q.2 s) :=
    fun s => (continuous_apply s).comp continuous_snd
  have hdivMid : ∀ k d g, Continuous
      (fun q : {q : (CommodityLeaf G D L K -> ℝ)
            × (K -> D -> G -> ℝ) × (K -> D -> L -> G -> ℝ)
            × ℝ // 0 < q.2.2.2}
          × (CommodityLeaf G D L K -> ℝ) =>
        q.1.1.2.1 k d g) :=
    fun k d g => (continuous_apply g).comp
      ((continuous_apply d).comp
        ((continuous_apply k).comp
          (continuous_fst.comp
            (continuous_snd.comp
              (continuous_subtype_val.comp
                continuous_fst)))))
  have hdivLeaf : ∀ k d e g, Continuous
      (fun q : {q : (CommodityLeaf G D L K -> ℝ)
            × (K -> D -> G -> ℝ) × (K -> D -> L -> G -> ℝ)
            × ℝ // 0 < q.2.2.2}
          × (CommodityLeaf G D L K -> ℝ) =>
        q.1.1.2.2.1 k d e g) :=
    fun k d e g => (continuous_apply g).comp
      ((continuous_apply e).comp
        ((continuous_apply d).comp
          ((continuous_apply k).comp
            (continuous_fst.comp
              (continuous_snd.comp
                (continuous_snd.comp
                  (continuous_subtype_val.comp
                    continuous_fst)))))))
  apply (E.U_cont i).comp
  apply continuous_pi
  intro n
  apply continuous_pi
  intro g
  cases n with
  | inl _ =>
      show Continuous
        (fun q : {q : (CommodityLeaf G D L K -> ℝ)
              × (K -> D -> G -> ℝ)
              × (K -> D -> L -> G -> ℝ) × ℝ
              // 0 < q.2.2.2}
            × (CommodityLeaf G D L K -> ℝ) =>
          q.2 (Sum.inl g))
      exact hchoice (Sum.inl g)
  | inr n =>
      cases n with
      | inl d =>
          show Continuous
            (fun q : {q : (CommodityLeaf G D L K -> ℝ)
                  × (K -> D -> G -> ℝ)
                  × (K -> D -> L -> G -> ℝ) × ℝ
                  // 0 < q.2.2.2}
                × (CommodityLeaf G D L K -> ℝ) =>
              q.2 (Sum.inr (Sum.inl (d, g)))
                + ∑ k, q.2 (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inl k))))
                    * q.1.1.2.1 k d g)
          exact (hchoice (Sum.inr (Sum.inl (d, g)))).add
            (continuous_finsetSum _ fun k _ =>
              (hchoice (Sum.inr (Sum.inr
                (Sum.inr (Sum.inl k))))).mul
                (hdivMid k d g))
      | inr de =>
          obtain ⟨d, e⟩ := de
          show Continuous
            (fun q : {q : (CommodityLeaf G D L K -> ℝ)
                  × (K -> D -> G -> ℝ)
                  × (K -> D -> L -> G -> ℝ) × ℝ
                  // 0 < q.2.2.2}
                × (CommodityLeaf G D L K -> ℝ) =>
              q.2 (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))
                + ∑ k, q.2 (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inr (d, k)))))
                    * q.1.1.2.2.1 k d e g)
          exact (hchoice (Sum.inr (Sum.inr
              (Sum.inl ((d, e), g))))).add
            (continuous_finsetSum _ fun k _ =>
              (hchoice (Sum.inr (Sum.inr
                (Sum.inr (Sum.inr (d, k)))))).mul
                (hdivLeaf k d e g))

theorem budgetLeafBox_closedGraph (M : ℝ) :
    IsClosed {q : {q : (CommodityLeaf G D L K -> ℝ)
          × (K -> D -> G -> ℝ) × (K -> D -> L -> G -> ℝ)
          × ℝ // 0 < q.2.2.2}
        × (CommodityLeaf G D L K -> ℝ) |
      q.2 ∈ budgetLeafBox M q.1.1.1 q.1.1.2.2.2} := by
  have hprice : Continuous
      (fun q : {q : (CommodityLeaf G D L K -> ℝ)
            × (K -> D -> G -> ℝ) × (K -> D -> L -> G -> ℝ)
            × ℝ // 0 < q.2.2.2}
          × (CommodityLeaf G D L K -> ℝ) => q.1.1.1) :=
    continuous_fst.comp
      (continuous_subtype_val.comp continuous_fst)
  have hwealth : Continuous
      (fun q : {q : (CommodityLeaf G D L K -> ℝ)
            × (K -> D -> G -> ℝ) × (K -> D -> L -> G -> ℝ)
            × ℝ // 0 < q.2.2.2}
          × (CommodityLeaf G D L K -> ℝ) => q.1.1.2.2.2) :=
    continuous_snd.comp
      (continuous_snd.comp
        (continuous_snd.comp
          (continuous_subtype_val.comp continuous_fst)))
  have hval : Continuous
      (fun q : {q : (CommodityLeaf G D L K -> ℝ)
            × (K -> D -> G -> ℝ) × (K -> D -> L -> G -> ℝ)
            × ℝ // 0 < q.2.2.2}
          × (CommodityLeaf G D L K -> ℝ) =>
        MaximumTheorem.val q.1.1.1 q.2) :=
    MaximumTheorem.val_continuous_pair.comp
      (hprice.prodMk continuous_snd)
  show IsClosed ({q : {q : (CommodityLeaf G D L K -> ℝ)
          × (K -> D -> G -> ℝ) × (K -> D -> L -> G -> ℝ)
          × ℝ // 0 < q.2.2.2}
        × (CommodityLeaf G D L K -> ℝ) |
        ∀ s, 0 ≤ q.2 s ∧ q.2 s ≤ M}
      ∩ {q : {q : (CommodityLeaf G D L K -> ℝ)
          × (K -> D -> G -> ℝ) × (K -> D -> L -> G -> ℝ)
          × ℝ // 0 < q.2.2.2}
        × (CommodityLeaf G D L K -> ℝ) |
        MaximumTheorem.val q.1.1.1 q.2 ≤ q.1.1.2.2.2})
  refine IsClosed.inter ?_ (isClosed_le hval hwealth)
  simp only [Set.ofPred_forall, Set.ofPred_and]
  exact isClosed_iInter fun s =>
    (isClosed_le continuous_const
      ((continuous_apply s).comp continuous_snd)).inter
        (isClosed_le ((continuous_apply s).comp continuous_snd)
          continuous_const)

/-- Lower hemicontinuity of the enlarged parameter budget
correspondence, by the same scaling argument as
`budgetWithDividends_lhc`, using strictly positive wealth
at the limit. -/
theorem budgetLeafBox_lhc (M : ℝ)
    (p : {q : (CommodityLeaf G D L K -> ℝ)
        × (K -> D -> G -> ℝ) × (K -> D -> L -> G -> ℝ)
        × ℝ // 0 < q.2.2.2})
    (y : CommodityLeaf G D L K -> ℝ)
    (hy : y ∈ budgetLeafBox M p.1.1 p.1.2.2.2)
    (qseq : ℕ -> {q : (CommodityLeaf G D L K -> ℝ)
        × (K -> D -> G -> ℝ) × (K -> D -> L -> G -> ℝ)
        × ℝ // 0 < q.2.2.2})
    (hq : Filter.Tendsto qseq Filter.atTop (nhds p)) :
    ∃ w : ℕ -> CommodityLeaf G D L K -> ℝ,
      (∀ n, w n ∈ budgetLeafBox M (qseq n).1.1
        (qseq n).1.2.2.2) ∧
      Filter.Tendsto w Filter.atTop (nhds y) := by
  have hscale_nonneg : ∀ n, 0 ≤ (qseq n).1.2.2.2
      / max (MaximumTheorem.val (qseq n).1.1 y)
          (qseq n).1.2.2.2 :=
    fun n => div_nonneg (qseq n).2.le
      (lt_max_of_lt_right (qseq n).2).le
  have hscale_le_one : ∀ n, (qseq n).1.2.2.2
        / max (MaximumTheorem.val (qseq n).1.1 y)
            (qseq n).1.2.2.2 ≤ 1 :=
    fun n => (div_le_one
      (lt_max_of_lt_right (qseq n).2)).2 (le_max_right _ _)
  refine ⟨fun n s => ((qseq n).1.2.2.2
        / max (MaximumTheorem.val (qseq n).1.1 y)
            (qseq n).1.2.2.2) * y s, fun n => ⟨fun s => ⟨?_, ?_⟩,
      ?_⟩, ?_⟩
  · exact mul_nonneg (hscale_nonneg n) (hy.1 s).1
  · calc ((qseq n).1.2.2.2
          / max (MaximumTheorem.val (qseq n).1.1 y)
              (qseq n).1.2.2.2) * y s
        ≤ 1 * y s :=
          mul_le_mul_of_nonneg_right (hscale_le_one n)
            (hy.1 s).1
      _ = y s := one_mul _
      _ ≤ M := (hy.1 s).2
  · have hval_eq : MaximumTheorem.val (qseq n).1.1
          (fun s => ((qseq n).1.2.2.2
            / max (MaximumTheorem.val (qseq n).1.1 y)
                (qseq n).1.2.2.2) * y s)
        = ((qseq n).1.2.2.2
            / max (MaximumTheorem.val (qseq n).1.1 y)
                (qseq n).1.2.2.2)
          * MaximumTheorem.val (qseq n).1.1 y := by
      unfold MaximumTheorem.val
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [hval_eq]
    have h1 : ((qseq n).1.2.2.2
          / max (MaximumTheorem.val (qseq n).1.1 y)
              (qseq n).1.2.2.2)
        * MaximumTheorem.val (qseq n).1.1 y
        ≤ ((qseq n).1.2.2.2
          / max (MaximumTheorem.val (qseq n).1.1 y)
              (qseq n).1.2.2.2)
          * max (MaximumTheorem.val (qseq n).1.1 y)
              (qseq n).1.2.2.2 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _)
        (hscale_nonneg n)
    have h2 : ((qseq n).1.2.2.2
          / max (MaximumTheorem.val (qseq n).1.1 y)
              (qseq n).1.2.2.2)
        * max (MaximumTheorem.val (qseq n).1.1 y)
            (qseq n).1.2.2.2
        = (qseq n).1.2.2.2 :=
      div_mul_cancel₀ _
        (lt_max_of_lt_right (qseq n).2).ne'
    linarith
  · have hwealth_tendsto : Filter.Tendsto
        (fun n => (qseq n).1.2.2.2) Filter.atTop
        (nhds p.1.2.2.2) :=
      ((continuous_snd.comp
        (continuous_snd.comp
          (continuous_snd.comp
            continuous_subtype_val))).tendsto p).comp hq
    have hprice_tendsto : Filter.Tendsto
        (fun n => (qseq n).1.1) Filter.atTop (nhds p.1.1) :=
      ((continuous_fst.comp
        continuous_subtype_val).tendsto p).comp hq
    have hval_tendsto : Filter.Tendsto
        (fun n => MaximumTheorem.val (qseq n).1.1 y)
        Filter.atTop (nhds (MaximumTheorem.val p.1.1 y)) :=
      ((MaximumTheorem.val_continuous y).tendsto p.1.1).comp
        hprice_tendsto
    have hmax_eq : max (MaximumTheorem.val p.1.1 y) p.1.2.2.2
        = p.1.2.2.2 :=
      max_eq_right hy.2
    have hscale_tendsto : Filter.Tendsto
        (fun n => (qseq n).1.2.2.2
          / max (MaximumTheorem.val (qseq n).1.1 y)
              (qseq n).1.2.2.2)
        Filter.atTop (nhds 1) := by
      have h := hwealth_tendsto.div
        (hval_tendsto.max hwealth_tendsto)
        (by rw [hmax_eq]; exact p.2.ne')
      rw [hmax_eq, div_self p.2.ne'] at h
      exact h
    rw [tendsto_pi_nhds]
    intro s
    have h := hscale_tendsto.mul_const (y s)
    simpa using h

/-- Closed graph of enlarged household demand jointly in
prices, dividend bundles, wealth and the chosen bundle,
composing `MaximumTheorem.argmax_closedGraph` by name with
`demandLeafObjective_continuous`,
`budgetLeafBox_closedGraph` and `budgetLeafBox_lhc`. -/
theorem demandLeafWithDividends_closedGraph
    (E : TreeEconomy I K D L G) (i : I) (M : ℝ) :
    IsClosed {q : {q : (CommodityLeaf G D L K -> ℝ)
          × (K -> D -> G -> ℝ) × (K -> D -> L -> G -> ℝ)
          × ℝ // 0 < q.2.2.2}
        × (CommodityLeaf G D L K -> ℝ) |
      q.2 ∈ demandLeafWithDividends E i M q.1} :=
  MaximumTheorem.argmax_closedGraph _
    (demandLeafObjective_continuous E i) _
    (budgetLeafBox_closedGraph M)
    (budgetLeafBox_lhc M)

theorem demandLeafWithDividends_nonempty
    (E : TreeEconomy I K D L G) (i : I) (M : ℝ)
    (hM : 0 ≤ M)
    (pr : {q : (CommodityLeaf G D L K -> ℝ)
        × (K -> D -> G -> ℝ) × (K -> D -> L -> G -> ℝ)
        × ℝ // 0 < q.2.2.2}) :
    (demandLeafWithDividends E i M pr).Nonempty :=
  MaximumTheorem.argmax_nonempty _ _ pr
    (budgetLeafBox_compact M pr.1.1 pr.1.2.2.2)
    (budgetLeafBox_nonempty M pr.1.2.2.2 hM pr.2.le pr.1.1)
    ((demandLeafObjective_continuous E i).comp
      (continuous_const.prodMk continuous_id))

theorem demandLeafWithDividends_convex
    (E : TreeEconomy I K D L G) (i : I) (M : ℝ)
    (pr : {q : (CommodityLeaf G D L K -> ℝ)
        × (K -> D -> G -> ℝ) × (K -> D -> L -> G -> ℝ)
        × ℝ // 0 < q.2.2.2}) :
    Convex ℝ (demandLeafWithDividends E i M pr) := by
  apply MaximumTheorem.argmax_convex
  intro r z hz w hw a b ha hb hab
  refine ⟨budgetLeafBox_convex M pr.1.1 pr.1.2.2.2
      hz.1 hw.1 ha hb hab, ?_⟩
  have hquasi := (utilityLeafWithDividends_concave E i
    pr.1.2.1 pr.1.2.2.1).quasiconcaveOn
  exact (hquasi r ⟨Set.mem_univ z, hz.2⟩
    ⟨Set.mem_univ w, hw.2⟩ ha hb hab).2

theorem demandLeafWithDividends_compact
    (E : TreeEconomy I K D L G) (i : I) (M : ℝ)
    (pr : {q : (CommodityLeaf G D L K -> ℝ)
        × (K -> D -> G -> ℝ) × (K -> D -> L -> G -> ℝ)
        × ℝ // 0 < q.2.2.2}) :
    IsCompact (demandLeafWithDividends E i M pr) := by
  have hclosed : IsClosed (demandLeafWithDividends E i M pr) := by
    have h := (demandLeafWithDividends_closedGraph E i
      M).preimage
      (continuous_const.prodMk continuous_id :
        Continuous fun z : CommodityLeaf G D L K -> ℝ =>
          (pr, z))
    exact h
  exact (budgetLeafBox_compact M pr.1.1
    pr.1.2.2.2).of_isClosed_subset hclosed
    (fun z hz => ((mem_demandLeafWithDividends E i M pr
      z).mp hz).1)

/-- Strip holdings perturbation sum: bumping one holding by
`δ` bumps the dividend sum by `δ` times that dividend. -/
theorem sum_strip_bump (a div : K -> ℝ) (k0 : K) (δ : ℝ) :
    (∑ k, (a k + if k = k0 then δ else 0) * div k)
      = (∑ k, a k * div k) + δ * div k0 := by
  have hterm : ∀ k, (a k + if k = k0 then δ else 0) * div k
      = a k * div k + (if k = k0 then δ * div k0 else 0) := by
    intro k
    by_cases hk : k = k0
    · subst hk
      simp
      ring
    · simp [hk]
  rw [Finset.sum_congr rfl (fun k _ => hterm k),
    Finset.sum_add_distrib]
  congr 1
  simp

/-- Decidable equality on the enlarged commodity space,
from decidable equality on each coordinate type. -/
instance jointLeafDecidableEq [DecidableEq L] :
    DecidableEq (CommodityLeaf G D L K) :=
  instDecidableEqSum

/-- Value of a bumped bundle over any finite commodity
space: value rises by price times bump size, exactly.
Generalises `val_bump` to the enlarged commodity space. -/
theorem val_bump_gen {C : Type*} [Fintype C] [DecidableEq C]
    (p z : C -> ℝ) (s : C) (δ : ℝ) :
    MaximumTheorem.val p
        ((z + fun t => if t = s then δ else 0) : C -> ℝ)
      = MaximumTheorem.val p z + p s * δ := by
  unfold MaximumTheorem.val
  have hterm : ∀ t : C,
      p t * ((z + fun u => if u = s then δ else 0) : C -> ℝ) t
        = p t * z t + (if t = s then p s * δ else 0) := by
    intro t
    by_cases ht : t = s
    · subst ht
      simp only [Pi.add_apply, ↓reduceIte]
      ring
    · simp only [Pi.add_apply, ite_eq_right ht]
      ring
  rw [Finset.sum_congr rfl (fun t _ => hterm t),
    Finset.sum_add_distrib]
  congr 1
  simp [Finset.sum_ite_eq']

/-- Small bump in one enlarged commodity coordinate strictly
raises utility when dividend bundles are nonnegative and,
for strip coordinates, the corresponding dividend bundle
is positive somewhere. Root, intermediate and leaf goods
coordinates need no positivity hypothesis because goods
enter the plan directly. -/
theorem planLeafWithDividends_bump_utility_strict [DecidableEq L]
    (E : TreeEconomy I K D L G) (i : I)
    {dm : K -> D -> G -> ℝ} {dl : K -> D -> L -> G -> ℝ}
    (hdm : ∀ k d g, 0 ≤ dm k d g)
    (hdl : ∀ k d e g, 0 ≤ dl k d e g)
    (z : CommodityLeaf G D L K -> ℝ)
    (s : CommodityLeaf G D L K)
    {δ : ℝ} (hδ : 0 < δ)
    (hpos :
      (∀ k, s = Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) ->
        ∃ d g, 0 < dm k d g)
        ∧ ∀ d k, s = Sum.inr (Sum.inr
            (Sum.inr (Sum.inr (d, k)))) ->
          ∃ e g, 0 < dl k d e g) :
    E.U i (planLeafWithDividends dm dl z)
      < E.U i (planLeafWithDividends dm dl
          ((z + fun t => if t = s then δ else 0) :
            CommodityLeaf G D L K -> ℝ)) := by
  have hind : ∀ t : CommodityLeaf G D L K,
      0 ≤ (if t = s then δ else 0) := by
    intro t
    split_ifs
    · exact hδ.le
    · exact le_refl 0
  have hcoord : ∀ t : CommodityLeaf G D L K,
      z t ≤ ((z + fun u => if u = s then δ else 0) :
        CommodityLeaf G D L K -> ℝ) t := by
    intro t
    simp only [Pi.add_apply]
    have h := hind t
    linarith
  apply E.U_mono i
  · intro n g
    cases n with
    | inl _u => exact hcoord (Sum.inl g)
    | inr n =>
        cases n with
        | inl d =>
            show z (Sum.inr (Sum.inl (d, g)))
                + ∑ k, z (Sum.inr (Sum.inr
                    (Sum.inr (Sum.inl k)))) * dm k d g
              ≤ ((z + fun t => if t = s then δ else 0) :
                    CommodityLeaf G D L K -> ℝ)
                  (Sum.inr (Sum.inl (d, g)))
                + ∑ k, ((z + fun t => if t = s then δ else 0) :
                      CommodityLeaf G D L K -> ℝ)
                    (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
                    * dm k d g
            refine add_le_add (hcoord _) ?_
            refine Finset.sum_le_sum fun k _ => ?_
            exact mul_le_mul_of_nonneg_right
              (hcoord _) (hdm k d g)
        | inr de =>
            obtain ⟨d, e⟩ := de
            show z (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))
                + ∑ k, z (Sum.inr (Sum.inr
                    (Sum.inr (Sum.inr (d, k)))))
                    * dl k d e g
              ≤ ((z + fun t => if t = s then δ else 0) :
                    CommodityLeaf G D L K -> ℝ)
                  (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))
                + ∑ k, ((z + fun t => if t = s then δ else 0) :
                      CommodityLeaf G D L K -> ℝ)
                    (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inr (d, k)))))
                    * dl k d e g
            refine add_le_add (hcoord _) ?_
            refine Finset.sum_le_sum fun k _ => ?_
            exact mul_le_mul_of_nonneg_right
              (hcoord _) (hdl k d e g)
  · cases s with
    | inl g0 =>
        refine ⟨Sum.inl (), g0, ?_⟩
        show z (Sum.inl g0)
          < ((z + fun t => if t = Sum.inl g0 then δ else 0) :
              CommodityLeaf G D L K -> ℝ) (Sum.inl g0)
        simp only [Pi.add_apply, ↓reduceIte]
        linarith
    | inr s =>
        cases s with
        | inl dg =>
            obtain ⟨d0, g0⟩ := dg
            refine ⟨Sum.inr (Sum.inl d0), g0, ?_⟩
            show z (Sum.inr (Sum.inl (d0, g0)))
                + ∑ k, z (Sum.inr (Sum.inr
                    (Sum.inr (Sum.inl k)))) * dm k d0 g0
              < ((z + fun t => if t = Sum.inr
                    (Sum.inl (d0, g0)) then δ else 0) :
                    CommodityLeaf G D L K -> ℝ)
                  (Sum.inr (Sum.inl (d0, g0)))
                + ∑ k, ((z + fun t => if t = Sum.inr
                      (Sum.inl (d0, g0)) then δ else 0) :
                      CommodityLeaf G D L K -> ℝ)
                    (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
                    * dm k d0 g0
            have hsum : (∑ k, ((z + fun t => if t = Sum.inr
                    (Sum.inl (d0, g0)) then δ else 0) :
                    CommodityLeaf G D L K -> ℝ)
                    (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
                    * dm k d0 g0)
                = ∑ k, z (Sum.inr (Sum.inr
                    (Sum.inr (Sum.inl k)))) * dm k d0 g0 := by
              refine Finset.sum_congr rfl fun k _ => ?_
              simp only [Pi.add_apply]
              rw [ite_eq_right (by simp)]
              ring
            rw [hsum]
            simp only [Pi.add_apply, ↓reduceIte]
            linarith
        | inr s =>
            cases s with
            | inl deg =>
                obtain ⟨⟨d0, e0⟩, g0⟩ := deg
                refine ⟨Sum.inr (Sum.inr (d0, e0)), g0, ?_⟩
                show z (Sum.inr (Sum.inr
                      (Sum.inl ((d0, e0), g0))))
                    + ∑ k, z (Sum.inr (Sum.inr
                        (Sum.inr (Sum.inr (d0, k)))))
                        * dl k d0 e0 g0
                  < ((z + fun t => if t = Sum.inr (Sum.inr
                        (Sum.inl ((d0, e0), g0)))
                        then δ else 0) :
                        CommodityLeaf G D L K -> ℝ)
                      (Sum.inr (Sum.inr
                        (Sum.inl ((d0, e0), g0))))
                    + ∑ k, ((z + fun t => if t = Sum.inr
                          (Sum.inr (Sum.inl ((d0, e0), g0)))
                          then δ else 0) :
                          CommodityLeaf G D L K -> ℝ)
                        (Sum.inr (Sum.inr
                          (Sum.inr (Sum.inr (d0, k)))))
                        * dl k d0 e0 g0
                have hsum : (∑ k, ((z + fun t => if t = Sum.inr
                        (Sum.inr (Sum.inl ((d0, e0), g0)))
                        then δ else 0) :
                        CommodityLeaf G D L K -> ℝ)
                        (Sum.inr (Sum.inr
                          (Sum.inr (Sum.inr (d0, k)))))
                        * dl k d0 e0 g0)
                    = ∑ k, z (Sum.inr (Sum.inr
                        (Sum.inr (Sum.inr (d0, k)))))
                        * dl k d0 e0 g0 := by
                  refine Finset.sum_congr rfl fun k _ => ?_
                  simp only [Pi.add_apply]
                  rw [ite_eq_right (by simp)]
                  ring
                rw [hsum]
                simp only [Pi.add_apply, ↓reduceIte]
                linarith
            | inr s =>
                cases s with
                | inl k0 =>
                    obtain ⟨d, g, hg⟩ := hpos.1 k0 rfl
                    refine ⟨Sum.inr (Sum.inl d), g, ?_⟩
                    show z (Sum.inr (Sum.inl (d, g)))
                        + ∑ k, z (Sum.inr (Sum.inr
                            (Sum.inr (Sum.inl k))))
                            * dm k d g
                      < ((z + fun t => if t = Sum.inr (Sum.inr
                            (Sum.inr (Sum.inl k0)))
                            then δ else 0) :
                            CommodityLeaf G D L K -> ℝ)
                          (Sum.inr (Sum.inl (d, g)))
                        + ∑ k, ((z + fun t => if t = Sum.inr
                              (Sum.inr (Sum.inr (Sum.inl k0)))
                              then δ else 0) :
                              CommodityLeaf G D L K -> ℝ)
                            (Sum.inr (Sum.inr
                              (Sum.inr (Sum.inl k))))
                            * dm k d g
                    have hterm : ∀ k,
                        ((z + fun t => if t = Sum.inr (Sum.inr
                              (Sum.inr (Sum.inl k0)))
                              then δ else 0) :
                              CommodityLeaf G D L K -> ℝ)
                            (Sum.inr (Sum.inr
                              (Sum.inr (Sum.inl k))))
                          = z (Sum.inr (Sum.inr
                              (Sum.inr (Sum.inl k))))
                            + (if k = k0 then δ else 0) := by
                      intro k
                      by_cases hk : k = k0
                      · subst hk
                        simp
                      · have hne : (Sum.inr (Sum.inr
                              (Sum.inr (Sum.inl k))) :
                              CommodityLeaf G D L K)
                            ≠ Sum.inr (Sum.inr
                              (Sum.inr (Sum.inl k0))) := by
                          intro h
                          apply hk
                          injection h with h1
                          injection h1 with h2
                          injection h2 with h3
                          injection h3 with h4
                        simp only [Pi.add_apply,
                          ite_eq_right hne, ite_eq_right hk]
                    have hsum : (∑ k, ((z + fun t =>
                            if t = Sum.inr (Sum.inr
                              (Sum.inr (Sum.inl k0)))
                              then δ else 0) :
                              CommodityLeaf G D L K -> ℝ)
                            (Sum.inr (Sum.inr
                              (Sum.inr (Sum.inl k))))
                            * dm k d g)
                        = (∑ k, z (Sum.inr (Sum.inr
                              (Sum.inr (Sum.inl k))))
                              * dm k d g)
                          + δ * dm k0 d g := by
                      rw [Finset.sum_congr rfl
                        (fun k _ => by rw [hterm k])]
                      exact sum_strip_bump _ _ k0 δ
                    have hmid : ((z + fun t => if t = Sum.inr
                            (Sum.inr (Sum.inr (Sum.inl k0)))
                            then δ else 0) :
                            CommodityLeaf G D L K -> ℝ)
                          (Sum.inr (Sum.inl (d, g)))
                        = z (Sum.inr (Sum.inl (d, g))) := by
                      simp only [Pi.add_apply]
                      rw [ite_eq_right (by simp)]
                      ring
                    rw [hsum, hmid]
                    have hprod : 0 < δ * dm k0 d g :=
                      mul_pos hδ hg
                    linarith
                | inr dk =>
                    obtain ⟨d0, k0⟩ := dk
                    obtain ⟨e, g, hg⟩ := hpos.2 d0 k0 rfl
                    refine ⟨Sum.inr (Sum.inr (d0, e)), g, ?_⟩
                    show z (Sum.inr (Sum.inr
                          (Sum.inl ((d0, e), g))))
                        + ∑ k, z (Sum.inr (Sum.inr
                            (Sum.inr (Sum.inr (d0, k)))))
                            * dl k d0 e g
                      < ((z + fun t => if t = Sum.inr (Sum.inr
                            (Sum.inr (Sum.inr (d0, k0))))
                            then δ else 0) :
                            CommodityLeaf G D L K -> ℝ)
                          (Sum.inr (Sum.inr
                            (Sum.inl ((d0, e), g))))
                        + ∑ k, ((z + fun t => if t = Sum.inr
                              (Sum.inr (Sum.inr
                                (Sum.inr (d0, k0))))
                              then δ else 0) :
                              CommodityLeaf G D L K -> ℝ)
                            (Sum.inr (Sum.inr
                              (Sum.inr (Sum.inr (d0, k)))))
                            * dl k d0 e g
                    have hterm : ∀ k,
                        ((z + fun t => if t = Sum.inr (Sum.inr
                              (Sum.inr (Sum.inr (d0, k0))))
                              then δ else 0) :
                              CommodityLeaf G D L K -> ℝ)
                            (Sum.inr (Sum.inr
                              (Sum.inr (Sum.inr (d0, k)))))
                          = z (Sum.inr (Sum.inr
                              (Sum.inr (Sum.inr (d0, k)))))
                            + (if k = k0 then δ else 0) := by
                      intro k
                      by_cases hk : k = k0
                      · subst hk
                        simp
                      · have hne : (Sum.inr (Sum.inr
                              (Sum.inr (Sum.inr (d0, k)))) :
                              CommodityLeaf G D L K)
                            ≠ Sum.inr (Sum.inr
                              (Sum.inr (Sum.inr (d0, k0)))) := by
                          intro h
                          apply hk
                          injection h with h1
                          injection h1 with h2
                          injection h2 with h3
                          injection h3 with h4
                          exact congrArg Prod.snd h4
                        simp only [Pi.add_apply,
                          ite_eq_right hne, ite_eq_right hk]
                    have hsum : (∑ k, ((z + fun t =>
                            if t = Sum.inr (Sum.inr
                              (Sum.inr (Sum.inr (d0, k0))))
                              then δ else 0) :
                              CommodityLeaf G D L K -> ℝ)
                            (Sum.inr (Sum.inr
                              (Sum.inr (Sum.inr (d0, k)))))
                            * dl k d0 e g)
                        = (∑ k, z (Sum.inr (Sum.inr
                              (Sum.inr (Sum.inr (d0, k)))))
                              * dl k d0 e g)
                          + δ * dl k0 d0 e g := by
                      rw [Finset.sum_congr rfl
                        (fun k _ => by rw [hterm k])]
                      exact sum_strip_bump _ _ k0 δ
                    have hleaf : ((z + fun t => if t = Sum.inr
                            (Sum.inr (Sum.inr
                              (Sum.inr (d0, k0))))
                            then δ else 0) :
                            CommodityLeaf G D L K -> ℝ)
                          (Sum.inr (Sum.inr
                            (Sum.inl ((d0, e), g))))
                        = z (Sum.inr (Sum.inr
                            (Sum.inl ((d0, e), g)))) := by
                      simp only [Pi.add_apply]
                      rw [ite_eq_right (by simp)]
                      ring
                    rw [hsum, hleaf]
                    have hprod : 0 < δ * dl k0 d0 e g :=
                      mul_pos hδ hg
                    linarith

/-- Merged joint economy with leaf goods inside the fixed
point: household economy, sector technology, household box
bound, cap affordability, and leaf endowment positivity.
There is no leaf price field: leaf prices are coordinates
of the fixed point price vector. Cap affordability makes
joint endowment strictly positive at root and intermediate
goods, leaf endowment positivity at leaf goods, and
`theta_pos` at both strips. -/
structure JointLeafEconomy (I K D L G : Type*) [Fintype I]
    [Fintype K] [Fintype D] [Fintype L] [Fintype G]
    [Nonempty D] [Nonempty L] where
  E : TreeEconomy I K D L G
  S : SectorTech K D L G
  M : ℝ
  M_pos : 0 < M
  affordCap :
    (∀ i g, (∑ k, E.theta i k * S.cap k g)
        < E.omegaRoot i g)
      ∧ ∀ i d g, (∑ k, E.theta i k * S.cap k g)
          < E.omegaMid i d g
  hendowLeaf_pos : ∀ i d e g, 0 < E.endowLeaf i d e g

/-- Joint leaf endowment of a household economy at sector
tuples `z`: root and intermediate goods endowments less
the initial owner share of sector investment at the
corresponding leg, leaf endowment, and initial holdings
of both strips. Investment is charged once here, to
initial owners, and leaf endowment is charged in wealth
at the derived leaf price. -/
def jointLeafEndowmentOf (E : TreeEconomy I K D L G)
    (z : K -> TreeTuple D L G) (i : I) :
    CommodityLeaf G D L K -> ℝ :=
  fun s => match s with
    | Sum.inl g => E.omegaRoot i g
        - ∑ k, E.theta i k * (z k).2.2.1 g
    | Sum.inr (Sum.inl (d, g)) => E.omegaMid i d g
        - ∑ k, E.theta i k * (z k).2.2.2.1 d g
    | Sum.inr (Sum.inr (Sum.inl ((d, e), g))) =>
        E.endowLeaf i d e g
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) => E.theta i k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (_d, k)))) =>
        E.theta i k

/-- Joint leaf endowment in a merged joint leaf economy. -/
def jointLeafEndowment (J : JointLeafEconomy I K D L G)
    (z : K -> TreeTuple D L G) (i : I) :
    CommodityLeaf G D L K -> ℝ :=
  jointLeafEndowmentOf J.E z i

/-- Household wealth at enlarged simplex prices and sector
tuples: the value of the joint leaf endowment, including
leaf endowment value at derived leaf prices. No sector
profit is added to wealth, since output is already paid
in kind through the strips. -/
def jointLeafWealth (J : JointLeafEconomy I K D L G)
    (p : CommodityLeaf G D L K -> ℝ)
    (z : K -> TreeTuple D L G) (i : I) : ℝ :=
  MaximumTheorem.val p (jointLeafEndowment J z i)

/-- Aggregate excess demand on the enlarged commodity
space: aggregate household demand less aggregate joint
leaf endowment. -/
def jointLeafExcess (J : JointLeafEconomy I K D L G)
    (x : I -> CommodityLeaf G D L K -> ℝ)
    (z : K -> TreeTuple D L G) :
    CommodityLeaf G D L K -> ℝ :=
  (∑ i, x i) - ∑ i, jointLeafEndowment J z i

theorem jointLeafEndowment_pos
    (J : JointLeafEconomy I K D L G)
    {z : K -> TreeTuple D L G}
    (hz : ∀ k, z k ∈ treeTupleSet J.S k) (i : I)
    (s : CommodityLeaf G D L K) :
    0 < jointLeafEndowment J z i s := by
  cases s with
  | inl g =>
      show 0 < J.E.omegaRoot i g
        - ∑ k, J.E.theta i k * (z k).2.2.1 g
      have hsum : (∑ k, J.E.theta i k * (z k).2.2.1 g)
          ≤ ∑ k, J.E.theta i k * J.S.cap k g :=
        Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left
            ((mem_treeTupleSet.mp (hz k)).2.1 g)
            (J.E.theta_pos i k).le
      have h := J.affordCap.1 i g
      linarith
  | inr s =>
      cases s with
      | inl dg =>
          obtain ⟨d, g⟩ := dg
          show 0 < J.E.omegaMid i d g
            - ∑ k, J.E.theta i k * (z k).2.2.2.1 d g
          have hsum :
              (∑ k, J.E.theta i k * (z k).2.2.2.1 d g)
                ≤ ∑ k, J.E.theta i k * J.S.cap k g :=
            Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_left
                ((mem_treeTupleSet.mp (hz k)).2.2 d g)
                (J.E.theta_pos i k).le
          have h := J.affordCap.2 i d g
          linarith
      | inr s =>
          cases s with
          | inl deg =>
              obtain ⟨⟨d, e⟩, g⟩ := deg
              exact J.hendowLeaf_pos i d e g
          | inr s =>
              cases s with
              | inl k => exact J.E.theta_pos i k
              | inr dk =>
                  obtain ⟨_d, k⟩ := dk
                  exact J.E.theta_pos i k

theorem jointLeafWealth_pos (J : JointLeafEconomy I K D L G)
    {p : CommodityLeaf G D L K -> ℝ}
    (hp : p ∈ GEOverlap.priceSimplex (CommodityLeaf G D L K))
    {z : K -> TreeTuple D L G}
    (hz : ∀ k, z k ∈ treeTupleSet J.S k) (i : I) :
    0 < jointLeafWealth J p z i := by
  obtain ⟨s0, hs0⟩ : ∃ s, 0 < p s := by
    by_contra h
    push Not at h
    have hsum : (∑ s, p s) ≤ 0 :=
      Finset.sum_nonpos fun s _ => h s
    rw [hp.2] at hsum
    norm_num at hsum
  unfold jointLeafWealth MaximumTheorem.val
  refine Finset.sum_pos' (fun s _ =>
    mul_nonneg (hp.1 s)
      (jointLeafEndowment_pos J hz i s).le)
    ⟨s0, Finset.mem_univ s0, ?_⟩
  exact mul_pos hs0 (jointLeafEndowment_pos J hz i s0)

theorem jointLeafExcess_root (J : JointLeafEconomy I K D L G)
    (x : I -> CommodityLeaf G D L K -> ℝ)
    (z : K -> TreeTuple D L G) (g : G) :
    jointLeafExcess J x z (Sum.inl g)
      = (∑ i, x i (Sum.inl g))
        + (∑ k, (z k).2.2.1 g)
        - ∑ i, J.E.omegaRoot i g := by
  have hswap : (∑ i, ∑ k, J.E.theta i k * (z k).2.2.1 g)
      = ∑ k, (z k).2.2.1 g := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_mul, J.E.theta_sum k, one_mul]
  simp only [jointLeafExcess, jointLeafEndowment,
    jointLeafEndowmentOf, Pi.sub_apply,
    Finset.sum_apply, Finset.sum_sub_distrib]
  rw [hswap]
  ring

theorem jointLeafExcess_mid (J : JointLeafEconomy I K D L G)
    (x : I -> CommodityLeaf G D L K -> ℝ)
    (z : K -> TreeTuple D L G) (d : D) (g : G) :
    jointLeafExcess J x z (Sum.inr (Sum.inl (d, g)))
      = (∑ i, x i (Sum.inr (Sum.inl (d, g))))
        + (∑ k, (z k).2.2.2.1 d g)
        - ∑ i, J.E.omegaMid i d g := by
  have hswap :
      (∑ i, ∑ k, J.E.theta i k * (z k).2.2.2.1 d g)
        = ∑ k, (z k).2.2.2.1 d g := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_mul, J.E.theta_sum k, one_mul]
  simp only [jointLeafExcess, jointLeafEndowment,
    jointLeafEndowmentOf, Pi.sub_apply,
    Finset.sum_apply, Finset.sum_sub_distrib]
  rw [hswap]
  ring

theorem jointLeafExcess_leaf (J : JointLeafEconomy I K D L G)
    (x : I -> CommodityLeaf G D L K -> ℝ)
    (z : K -> TreeTuple D L G) (d : D) (e : L) (g : G) :
    jointLeafExcess J x z
        (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))
      = (∑ i, x i (Sum.inr (Sum.inr (Sum.inl ((d, e), g)))))
        - ∑ i, J.E.endowLeaf i d e g := by
  simp only [jointLeafExcess, jointLeafEndowment,
    jointLeafEndowmentOf, Pi.sub_apply, Finset.sum_apply]

theorem jointLeafExcess_strip0
    (J : JointLeafEconomy I K D L G)
    (x : I -> CommodityLeaf G D L K -> ℝ)
    (z : K -> TreeTuple D L G) (k : K) :
    jointLeafExcess J x z
        (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
      = (∑ i, x i (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))
        - 1 := by
  simp only [jointLeafExcess, jointLeafEndowment,
    jointLeafEndowmentOf, Pi.sub_apply, Finset.sum_apply]
  rw [J.E.theta_sum k]

theorem jointLeafExcess_strip1
    (J : JointLeafEconomy I K D L G)
    (x : I -> CommodityLeaf G D L K -> ℝ)
    (z : K -> TreeTuple D L G) (d : D) (k : K) :
    jointLeafExcess J x z
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
      = (∑ i, x i (Sum.inr (Sum.inr
            (Sum.inr (Sum.inr (d, k)))))) - 1 := by
  simp only [jointLeafExcess, jointLeafEndowment,
    jointLeafEndowmentOf, Pi.sub_apply, Finset.sum_apply]
  rw [J.E.theta_sum k]

/-- Exact Walras identity for the enlarged excess demand:
priced excess demand equals aggregate household spending
less aggregate joint leaf wealth, with leaf goods priced
at derived leaf prices and no residual term. -/
theorem jointLeafExcess_walras
    (J : JointLeafEconomy I K D L G)
    (p : CommodityLeaf G D L K -> ℝ)
    (x : I -> CommodityLeaf G D L K -> ℝ)
    (z : K -> TreeTuple D L G) :
    (∑ s, p s * jointLeafExcess J x z s)
      = ∑ i, (MaximumTheorem.val p (x i)
          - jointLeafWealth J p z i) := by
  have hval : ∀ y : I -> CommodityLeaf G D L K -> ℝ,
      (∑ s, p s * (∑ i, y i s))
        = ∑ i, MaximumTheorem.val p (y i) := by
    intro y
    unfold MaximumTheorem.val
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
  simp only [jointLeafExcess, Pi.sub_apply, Finset.sum_apply,
    mul_sub, Finset.sum_sub_distrib]
  rw [hval x, hval (jointLeafEndowment J z)]
  simp only [jointLeafWealth]

/-- Joint leaf Kakutani domain: enlarged simplex prices
with leaf coordinates, capped feasible sector tuples, and
boxed household bundles over the enlarged commodity
space. -/
abbrev jointLeafDomain (J : JointLeafEconomy I K D L G) :
    Set ((CommodityLeaf G D L K -> ℝ)
      × (K -> TreeTuple D L G)
      × (I -> CommodityLeaf G D L K -> ℝ)) :=
  GEOverlap.priceSimplex (CommodityLeaf G D L K)
    ×ˢ (Set.pi Set.univ fun k => treeTupleSet J.S k)
    ×ˢ (Set.pi Set.univ fun _i =>
      Set.pi Set.univ fun _s => Set.Icc (0 : ℝ) J.M)

theorem jointLeafDomain_compact_convex_nonempty
    (J : JointLeafEconomy I K D L G) :
    IsCompact (jointLeafDomain J)
      ∧ Convex ℝ (jointLeafDomain J)
      ∧ (jointLeafDomain J).Nonempty := by
  refine ⟨?_, ?_, ?_⟩
  · exact GEOverlap.priceSimplex_compact.prod
      ((isCompact_univ_pi fun k =>
        treeTupleSet_compact J.S k).prod
        (isCompact_univ_pi fun _i =>
          isCompact_univ_pi fun _s => isCompact_Icc))
  · exact GEOverlap.priceSimplex_convex.prod
      ((convex_pi fun k _ =>
        treeTupleSet_convex J.S k).prod
        (convex_pi fun _i _ =>
          convex_pi fun _s _ => convex_Icc (0 : ℝ) J.M))
  · exact Set.Nonempty.prod GEOverlap.priceSimplex_nonempty
      (Set.Nonempty.prod
        ⟨fun k => ((fun _ _ => 0), (fun _ _ _ => 0),
            (fun _ => 0), (fun _ _ => 0), (fun _ _ => 0),
            (fun _ _ _ => 0)),
          fun k _ => treeTupleSet_zero_mem J.S k⟩
        ⟨fun _i _s => 0, fun _i _ _s _ =>
          ⟨le_refl 0, J.M_pos.le⟩⟩)

/-- Household demand parameter at a joint leaf domain
point: enlarged prices, sector output as dividend
bundles, and joint leaf wealth, with wealth positivity
from `jointLeafWealth_pos`. -/
def jointLeafDemandParam (J : JointLeafEconomy I K D L G)
    (w : jointLeafDomain J) (i : I) :
    {q : (CommodityLeaf G D L K -> ℝ) × (K -> D -> G -> ℝ)
        × (K -> D -> L -> G -> ℝ) × ℝ // 0 < q.2.2.2} :=
  ⟨(w.1.1, sectorOutMid w.1.2.1, sectorOutLeaf w.1.2.1,
      jointLeafWealth J w.1.1 w.1.2.1 i),
    jointLeafWealth_pos J w.2.1
      (fun k => w.2.2.1 k (Set.mem_univ k)) i⟩

/-- Assembled joint leaf correspondence: price adjustment
toward enlarged excess demand, sector best response at
extracted root, intermediate and leaf prices, and
household demand with sector output as dividend bundles
and joint leaf wealth. Leaf prices move inside the
correspondence through the price coordinate. -/
abbrev jointLeafCorrespondence
    (J : JointLeafEconomy I K D L G)
    (w : jointLeafDomain J) :
    Set ((CommodityLeaf G D L K -> ℝ)
      × (K -> TreeTuple D L G)
      × (I -> CommodityLeaf G D L K -> ℝ)) :=
  SetValuedGND.priceAdjust
      (jointLeafExcess J w.1.2.2 w.1.2.1)
    ×ˢ (Set.pi Set.univ fun k =>
      sectorBestResponseSetLeaf J.S k
        (rootPricesLeaf w.1.1, midPricesLeaf w.1.1,
          leafPrices w.1.1))
    ×ˢ (Set.pi Set.univ fun i =>
      demandLeafWithDividends J.E i J.M
        (jointLeafDemandParam J w i))

theorem jointLeafCorrespondence_values
    (J : JointLeafEconomy I K D L G) (w : jointLeafDomain J) :
    jointLeafCorrespondence J w ⊆ jointLeafDomain J
      ∧ Convex ℝ (jointLeafCorrespondence J w)
      ∧ (jointLeafCorrespondence J w).Nonempty := by
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    refine ⟨hy.1.1, fun k _ => ?_, fun i _ s _ => ?_⟩
    · exact ((mem_sectorBestResponseSetLeaf J.S k
        (rootPricesLeaf w.1.1, midPricesLeaf w.1.1,
          leafPrices w.1.1) (y.2.1 k)).mp
        (hy.2.1 k (Set.mem_univ k))).1
    · have hmem := (mem_demandLeafWithDividends J.E i J.M
        (jointLeafDemandParam J w i) (y.2.2 i)).mp
        (hy.2.2 i (Set.mem_univ i))
      exact hmem.1.1 s
  · exact (SetValuedGND.priceAdjust_convex _).prod
      ((convex_pi fun k _ =>
        sectorBestResponseSetLeaf_convex J.S k _).prod
        (convex_pi fun i _ =>
          demandLeafWithDividends_convex J.E i J.M _))
  · exact (SetValuedGND.priceAdjust_nonempty _).prod
      ((Set.univ_pi_nonempty_iff.mpr fun k =>
        sectorBestResponseSetLeaf_nonempty J.S k _).prod
        (Set.univ_pi_nonempty_iff.mpr fun i =>
          demandLeafWithDividends_nonempty J.E i J.M
            J.M_pos.le _))

theorem jointLeafEndowment_continuous
    (J : JointLeafEconomy I K D L G) (i : I) :
    Continuous fun z : K -> TreeTuple D L G =>
      jointLeafEndowment J z i := by
  apply continuous_pi
  intro s
  cases s with
  | inl g =>
      show Continuous fun z : K -> TreeTuple D L G =>
        J.E.omegaRoot i g
          - ∑ k, J.E.theta i k * (z k).2.2.1 g
      exact continuous_const.sub
        (continuous_finsetSum _ fun k _ =>
          continuous_const.mul
            ((continuous_apply g).comp
              ((continuous_fst.comp
                (continuous_snd.comp continuous_snd)).comp
                (continuous_apply k))))
  | inr s =>
      cases s with
      | inl dg =>
          obtain ⟨d, g⟩ := dg
          show Continuous fun z : K -> TreeTuple D L G =>
            J.E.omegaMid i d g
              - ∑ k, J.E.theta i k * (z k).2.2.2.1 d g
          exact continuous_const.sub
            (continuous_finsetSum _ fun k _ =>
              continuous_const.mul
                ((continuous_apply g).comp
                  ((continuous_apply d).comp
                    ((continuous_fst.comp
                      (continuous_snd.comp
                        (continuous_snd.comp
                          continuous_snd))).comp
                      (continuous_apply k)))))
      | inr s =>
          cases s with
          | inl deg =>
              obtain ⟨⟨_d, _e⟩, _g⟩ := deg
              exact continuous_const
          | inr s =>
              cases s with
              | inl k => exact continuous_const
              | inr dk =>
                  obtain ⟨_d, k⟩ := dk
                  exact continuous_const

theorem jointLeafWealth_continuous
    (J : JointLeafEconomy I K D L G) (i : I) :
    Continuous
      fun pr : (CommodityLeaf G D L K -> ℝ)
          × (K -> TreeTuple D L G) =>
        jointLeafWealth J pr.1 pr.2 i :=
  MaximumTheorem.val_continuous_pair.comp
    (continuous_fst.prodMk
      ((jointLeafEndowment_continuous J i).comp
        continuous_snd))

theorem jointLeafExcess_continuous
    (J : JointLeafEconomy I K D L G) :
    Continuous
      fun pr : (I -> CommodityLeaf G D L K -> ℝ)
          × (K -> TreeTuple D L G) =>
        jointLeafExcess J pr.1 pr.2 := by
  apply continuous_pi
  intro s
  show Continuous
    fun pr : (I -> CommodityLeaf G D L K -> ℝ)
        × (K -> TreeTuple D L G) =>
      jointLeafExcess J pr.1 pr.2 s
  simp only [jointLeafExcess, Pi.sub_apply, Finset.sum_apply]
  exact (continuous_finsetSum _ fun i _ =>
      (continuous_apply s).comp
        ((continuous_apply i).comp continuous_fst)).sub
    (continuous_finsetSum _ fun i _ =>
      (continuous_apply s).comp
        ((jointLeafEndowment_continuous J i).comp
          continuous_snd))

instance : TopologicalSpace (CommodityLeaf G D L K -> ℝ) :=
  Pi.topologicalSpace

instance : TopologicalSpace
    (I -> CommodityLeaf G D L K -> ℝ) :=
  Pi.topologicalSpace

instance : TopologicalSpace
    ((CommodityLeaf G D L K -> ℝ) × (K -> TreeTuple D L G)
      × (I -> CommodityLeaf G D L K -> ℝ)) :=
  instTopologicalSpaceProd

instance (J : JointLeafEconomy I K D L G) :
    TopologicalSpace (jointLeafDomain J) :=
  instTopologicalSpaceSubtype

instance (J : JointLeafEconomy I K D L G) :
    TopologicalSpace (jointLeafDomain J
      × ((CommodityLeaf G D L K -> ℝ)
        × (K -> TreeTuple D L G)
        × (I -> CommodityLeaf G D L K -> ℝ))) :=
  instTopologicalSpaceProd

set_option maxHeartbeats 800000 in
theorem jointLeafCorrespondence_closedGraph
    (J : JointLeafEconomy I K D L G) :
    closedGraph (jointLeafCorrespondence J) := by
  have hp : Continuous
      fun w : jointLeafDomain J
          × ((CommodityLeaf G D L K -> ℝ)
            × (K -> TreeTuple D L G)
            × (I -> CommodityLeaf G D L K -> ℝ)) =>
        w.1.1.1 :=
    continuous_fst.comp
      (continuous_subtype_val.comp continuous_fst)
  have hz : Continuous
      fun w : jointLeafDomain J
          × ((CommodityLeaf G D L K -> ℝ)
            × (K -> TreeTuple D L G)
            × (I -> CommodityLeaf G D L K -> ℝ)) =>
        w.1.1.2.1 :=
    continuous_fst.comp
      (continuous_snd.comp
        (continuous_subtype_val.comp continuous_fst))
  have hx : Continuous
      fun w : jointLeafDomain J
          × ((CommodityLeaf G D L K -> ℝ)
            × (K -> TreeTuple D L G)
            × (I -> CommodityLeaf G D L K -> ℝ)) =>
        w.1.1.2.2 :=
    continuous_snd.comp
      (continuous_snd.comp
        (continuous_subtype_val.comp continuous_fst))
  have hp' : Continuous
      fun w : jointLeafDomain J
          × ((CommodityLeaf G D L K -> ℝ)
            × (K -> TreeTuple D L G)
            × (I -> CommodityLeaf G D L K -> ℝ)) =>
        w.2.1 :=
    continuous_fst.comp continuous_snd
  have hexcess : Continuous
      fun w : jointLeafDomain J
          × ((CommodityLeaf G D L K -> ℝ)
            × (K -> TreeTuple D L G)
            × (I -> CommodityLeaf G D L K -> ℝ)) =>
        jointLeafExcess J w.1.1.2.2 w.1.1.2.1 :=
    (jointLeafExcess_continuous J).comp (hx.prodMk hz)
  have hprice : IsClosed
      {w : jointLeafDomain J
          × ((CommodityLeaf G D L K -> ℝ)
            × (K -> TreeTuple D L G)
            × (I -> CommodityLeaf G D L K -> ℝ)) |
        w.2.1 ∈ SetValuedGND.priceAdjust
          (jointLeafExcess J w.1.1.2.2 w.1.1.2.1)} := by
    have heq : {w : jointLeafDomain J
            × ((CommodityLeaf G D L K -> ℝ)
              × (K -> TreeTuple D L G)
              × (I -> CommodityLeaf G D L K -> ℝ)) |
          w.2.1 ∈ SetValuedGND.priceAdjust
            (jointLeafExcess J w.1.1.2.2 w.1.1.2.1)}
        = {w : jointLeafDomain J
              × ((CommodityLeaf G D L K -> ℝ)
                × (K -> TreeTuple D L G)
                × (I -> CommodityLeaf G D L K -> ℝ)) |
            w.2.1 ∈ GEOverlap.priceSimplex
              (CommodityLeaf G D L K)}
          ∩ {w : jointLeafDomain J
                × ((CommodityLeaf G D L K -> ℝ)
                  × (K -> TreeTuple D L G)
                  × (I -> CommodityLeaf G D L K -> ℝ)) |
              ∀ q' ∈ GEOverlap.priceSimplex
                  (CommodityLeaf G D L K),
                (∑ s, q' s
                    * jointLeafExcess J w.1.1.2.2
                        w.1.1.2.1 s)
                  ≤ ∑ s, w.2.1 s
                      * jointLeafExcess J w.1.1.2.2
                          w.1.1.2.1 s} := by
      ext w
      exact Iff.rfl
    rw [heq]
    refine IsClosed.inter
      (GEOverlap.priceSimplex_compact.isClosed.preimage hp')
      ?_
    have hrw : {w : jointLeafDomain J
            × ((CommodityLeaf G D L K -> ℝ)
              × (K -> TreeTuple D L G)
              × (I -> CommodityLeaf G D L K -> ℝ)) |
          ∀ q' ∈ GEOverlap.priceSimplex
              (CommodityLeaf G D L K),
            (∑ s, q' s
                * jointLeafExcess J w.1.1.2.2 w.1.1.2.1 s)
              ≤ ∑ s, w.2.1 s
                  * jointLeafExcess J w.1.1.2.2
                      w.1.1.2.1 s}
        = ⋂ q', ⋂ (_ : q' ∈ GEOverlap.priceSimplex
              (CommodityLeaf G D L K)),
            {w : jointLeafDomain J
                × ((CommodityLeaf G D L K -> ℝ)
                  × (K -> TreeTuple D L G)
                  × (I -> CommodityLeaf G D L K -> ℝ)) |
              (∑ s, q' s
                  * jointLeafExcess J w.1.1.2.2 w.1.1.2.1 s)
                ≤ ∑ s, w.2.1 s
                    * jointLeafExcess J w.1.1.2.2
                        w.1.1.2.1 s} := by
      ext w
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rw [hrw]
    refine isClosed_iInter fun q' =>
      isClosed_iInter fun _ => isClosed_le ?_ ?_
    · exact continuous_finsetSum _ fun s _ =>
        continuous_const.mul
          ((continuous_apply s).comp hexcess)
    · exact continuous_finsetSum _ fun s _ =>
        ((continuous_apply s).comp hp').mul
          ((continuous_apply s).comp hexcess)
  have hsector : ∀ k, IsClosed
      {w : jointLeafDomain J
          × ((CommodityLeaf G D L K -> ℝ)
            × (K -> TreeTuple D L G)
            × (I -> CommodityLeaf G D L K -> ℝ)) |
        w.2.2.1 k ∈ sectorBestResponseSetLeaf J.S k
          (rootPricesLeaf w.1.1.1, midPricesLeaf w.1.1.1,
            leafPrices w.1.1.1)} := by
    intro k
    have hroot : Continuous
        fun w : jointLeafDomain J
            × ((CommodityLeaf G D L K -> ℝ)
              × (K -> TreeTuple D L G)
              × (I -> CommodityLeaf G D L K -> ℝ)) =>
          rootPricesLeaf w.1.1.1 :=
      continuous_pi fun g =>
        (continuous_apply (Sum.inl g)).comp hp
    have hmid : Continuous
        fun w : jointLeafDomain J
            × ((CommodityLeaf G D L K -> ℝ)
              × (K -> TreeTuple D L G)
              × (I -> CommodityLeaf G D L K -> ℝ)) =>
          midPricesLeaf w.1.1.1 :=
      continuous_pi fun d => continuous_pi fun g =>
        (continuous_apply (Sum.inr (Sum.inl (d, g)))).comp hp
    have hleaf : Continuous
        fun w : jointLeafDomain J
            × ((CommodityLeaf G D L K -> ℝ)
              × (K -> TreeTuple D L G)
              × (I -> CommodityLeaf G D L K -> ℝ)) =>
          leafPrices w.1.1.1 :=
      continuous_pi fun d => continuous_pi fun e =>
        continuous_pi fun g =>
          (continuous_apply
            (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))).comp hp
    have hz' : Continuous
        fun w : jointLeafDomain J
            × ((CommodityLeaf G D L K -> ℝ)
              × (K -> TreeTuple D L G)
              × (I -> CommodityLeaf G D L K -> ℝ)) =>
          w.2.2.1 k :=
      (continuous_apply k).comp
        (continuous_fst.comp
          (continuous_snd.comp continuous_snd))
    exact (sectorBestResponseSetLeaf_closedGraph J.S
      k).preimage
      ((hroot.prodMk (hmid.prodMk hleaf)).prodMk hz')
  have hdemand : ∀ i, IsClosed
      {w : jointLeafDomain J
          × ((CommodityLeaf G D L K -> ℝ)
            × (K -> TreeTuple D L G)
            × (I -> CommodityLeaf G D L K -> ℝ)) |
        w.2.2.2 i ∈ demandLeafWithDividends J.E i J.M
          (jointLeafDemandParam J w.1 i)} := by
    intro i
    have houtMid : Continuous
        fun w : jointLeafDomain J
            × ((CommodityLeaf G D L K -> ℝ)
              × (K -> TreeTuple D L G)
              × (I -> CommodityLeaf G D L K -> ℝ)) =>
          sectorOutMid w.1.1.2.1 := by
      apply continuous_pi
      intro k
      apply continuous_pi
      intro d
      apply continuous_pi
      intro g
      show Continuous
        fun w : jointLeafDomain J
            × ((CommodityLeaf G D L K -> ℝ)
              × (K -> TreeTuple D L G)
              × (I -> CommodityLeaf G D L K -> ℝ)) =>
          (w.1.1.2.1 k).2.2.2.2.1 d g
      exact (continuous_apply g).comp
        ((continuous_apply d).comp
          ((continuous_fst.comp
            (continuous_snd.comp
              (continuous_snd.comp
                (continuous_snd.comp
                  continuous_snd)))).comp
            ((continuous_apply k).comp hz)))
    have houtLeaf : Continuous
        fun w : jointLeafDomain J
            × ((CommodityLeaf G D L K -> ℝ)
              × (K -> TreeTuple D L G)
              × (I -> CommodityLeaf G D L K -> ℝ)) =>
          sectorOutLeaf w.1.1.2.1 := by
      apply continuous_pi
      intro k
      apply continuous_pi
      intro d
      apply continuous_pi
      intro e
      apply continuous_pi
      intro g
      show Continuous
        fun w : jointLeafDomain J
            × ((CommodityLeaf G D L K -> ℝ)
              × (K -> TreeTuple D L G)
              × (I -> CommodityLeaf G D L K -> ℝ)) =>
          (w.1.1.2.1 k).2.2.2.2.2 d e g
      exact (continuous_apply g).comp
        ((continuous_apply e).comp
          ((continuous_apply d).comp
            ((continuous_snd.comp
              (continuous_snd.comp
                (continuous_snd.comp
                  (continuous_snd.comp
                    continuous_snd)))).comp
              ((continuous_apply k).comp hz))))
    have hwealth : Continuous
        fun w : jointLeafDomain J
            × ((CommodityLeaf G D L K -> ℝ)
              × (K -> TreeTuple D L G)
              × (I -> CommodityLeaf G D L K -> ℝ)) =>
          jointLeafWealth J w.1.1.1 w.1.1.2.1 i :=
      (jointLeafWealth_continuous J i).comp (hp.prodMk hz)
    have hparam : Continuous
        fun w : jointLeafDomain J
            × ((CommodityLeaf G D L K -> ℝ)
              × (K -> TreeTuple D L G)
              × (I -> CommodityLeaf G D L K -> ℝ)) =>
          jointLeafDemandParam J w.1 i := by
      show Continuous
        fun w : jointLeafDomain J
            × ((CommodityLeaf G D L K -> ℝ)
              × (K -> TreeTuple D L G)
              × (I -> CommodityLeaf G D L K -> ℝ)) =>
          (⟨(w.1.1.1, sectorOutMid w.1.1.2.1,
              sectorOutLeaf w.1.1.2.1,
              jointLeafWealth J w.1.1.1 w.1.1.2.1 i),
            jointLeafWealth_pos J w.1.2.1
              (fun k => w.1.2.2.1 k (Set.mem_univ k)) i⟩ :
            {q : (CommodityLeaf G D L K -> ℝ)
                × (K -> D -> G -> ℝ)
                × (K -> D -> L -> G -> ℝ) × ℝ //
              0 < q.2.2.2})
      exact Continuous.subtype_mk
        (hp.prodMk (houtMid.prodMk
          (houtLeaf.prodMk hwealth)))
        (fun w => jointLeafWealth_pos J w.1.2.1
          (fun k => w.1.2.2.1 k (Set.mem_univ k)) i)
    have hx' : Continuous
        fun w : jointLeafDomain J
            × ((CommodityLeaf G D L K -> ℝ)
              × (K -> TreeTuple D L G)
              × (I -> CommodityLeaf G D L K -> ℝ)) =>
          w.2.2.2 i :=
      (continuous_apply i).comp
        (continuous_snd.comp
          (continuous_snd.comp continuous_snd))
    exact (demandLeafWithDividends_closedGraph J.E i
      J.M).preimage (hparam.prodMk hx')
  show IsClosed
    {w : jointLeafDomain J
        × ((CommodityLeaf G D L K -> ℝ)
          × (K -> TreeTuple D L G)
          × (I -> CommodityLeaf G D L K -> ℝ)) |
      w.2 ∈ jointLeafCorrespondence J w.1}
  have heq : {w : jointLeafDomain J
          × ((CommodityLeaf G D L K -> ℝ)
            × (K -> TreeTuple D L G)
            × (I -> CommodityLeaf G D L K -> ℝ)) |
        w.2 ∈ jointLeafCorrespondence J w.1}
      = {w : jointLeafDomain J
            × ((CommodityLeaf G D L K -> ℝ)
              × (K -> TreeTuple D L G)
              × (I -> CommodityLeaf G D L K -> ℝ)) |
          w.2.1 ∈ SetValuedGND.priceAdjust
            (jointLeafExcess J w.1.1.2.2 w.1.1.2.1)}
        ∩ ((⋂ k, {w : jointLeafDomain J
              × ((CommodityLeaf G D L K -> ℝ)
                × (K -> TreeTuple D L G)
                × (I -> CommodityLeaf G D L K -> ℝ)) |
            w.2.2.1 k ∈ sectorBestResponseSetLeaf J.S k
              (rootPricesLeaf w.1.1.1,
                midPricesLeaf w.1.1.1,
                leafPrices w.1.1.1)})
          ∩ ⋂ i, {w : jointLeafDomain J
              × ((CommodityLeaf G D L K -> ℝ)
                × (K -> TreeTuple D L G)
                × (I -> CommodityLeaf G D L K -> ℝ)) |
            w.2.2.2 i ∈ demandLeafWithDividends J.E i J.M
              (jointLeafDemandParam J w.1 i)}) := by
    ext w
    simp only [jointLeafCorrespondence, Set.mem_prod,
      Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  exact hprice.inter
    ((isClosed_iInter hsector).inter
      (isClosed_iInter hdemand))

instance : NormedAddCommGroup
    (CommodityLeaf G D L K -> ℝ) :=
  Pi.normedAddCommGroup

instance : NormedSpace ℝ (CommodityLeaf G D L K -> ℝ) :=
  Pi.normedSpace

instance : NormedAddCommGroup
    (I -> CommodityLeaf G D L K -> ℝ) :=
  Pi.normedAddCommGroup

instance : NormedSpace ℝ
    (I -> CommodityLeaf G D L K -> ℝ) :=
  Pi.normedSpace

instance : NormedAddCommGroup
    ((CommodityLeaf G D L K -> ℝ) × (K -> TreeTuple D L G)
      × (I -> CommodityLeaf G D L K -> ℝ)) :=
  Prod.normedAddCommGroup

instance : NormedSpace ℝ
    ((CommodityLeaf G D L K -> ℝ) × (K -> TreeTuple D L G)
      × (I -> CommodityLeaf G D L K -> ℝ)) :=
  Prod.normedSpace

set_option synthInstance.maxHeartbeats 400000 in
instance : Module.Finite ℝ (CommodityLeaf G D L K -> ℝ) :=
  inferInstance

set_option synthInstance.maxHeartbeats 400000 in
instance : Module.Finite ℝ
    (I -> CommodityLeaf G D L K -> ℝ) :=
  inferInstance

set_option synthInstance.maxHeartbeats 400000 in
instance : FiniteDimensional ℝ
    ((CommodityLeaf G D L K -> ℝ) × (K -> TreeTuple D L G)
      × (I -> CommodityLeaf G D L K -> ℝ)) :=
  inferInstance

/-- Fixed point of the assembled joint leaf correspondence,
composing `kakutani_fixed_point` by name with
`jointLeafDomain_compact_convex_nonempty`,
`jointLeafCorrespondence_closedGraph` and
`jointLeafCorrespondence_values`. Leaf prices are
coordinates of the fixed point price. -/
theorem jointLeafCorrespondence_fixed_point
    (J : JointLeafEconomy I K D L G) :
    ∃ w : jointLeafDomain J,
      w.1 ∈ jointLeafCorrespondence J w := by
  obtain ⟨hcompact, hconvex, hnonempty⟩ :=
    jointLeafDomain_compact_convex_nonempty J
  exact kakutani_fixed_point (jointLeafDomain J)
    hconvex hcompact hnonempty (jointLeafCorrespondence J)
    (jointLeafCorrespondence_closedGraph J)
    (jointLeafCorrespondence_values J)

set_option maxHeartbeats 800000 in
/-- Boxed joint leaf fixed point, PROVED as stated and
PARTIAL as a full joint equilibrium. There are enlarged
simplex prices with endogenous leaf price coordinates,
capped feasible sector tuples and boxed household bundles
such that every sector tuple maximises sector profit at
the extracted root, intermediate and leaf prices with
nonnegative profit, every household bundle is optimal in
its box and budget set for the plan with sector output
paid in kind through the strips on top of chosen goods
at joint leaf wealth with investment charged once to
initial owners and leaf endowment charged at derived
leaf prices, wealth is strictly positive, the exact
Walras identity holds with priced excess demand
nonpositive, excess demand is nonpositive in every
enlarged commodity, root, intermediate and leaf goods
and both strips clear with free disposal, and aggregate
intermediate and leaf plan consumption are at most goods
available after investment plus sector output,
respectively leaf endowment plus sector leaf output.
Prices may be zero at this stage, the box may bind, and
budget exhaustion and exact clearing are not claimed
here; those are the box large upgrade. Sector profit
receiver is NOWHERE. -/
theorem jointLeaf_excess_demand_equilibrium_exists
    (J : JointLeafEconomy I K D L G) :
    ∃ (p : CommodityLeaf G D L K -> ℝ)
      (z : K -> TreeTuple D L G)
      (x : I -> CommodityLeaf G D L K -> ℝ),
      p ∈ GEOverlap.priceSimplex (CommodityLeaf G D L K) ∧
      (∀ k, z k ∈ treeTupleSet J.S k ∧
        (∀ z' : TreeTuple D L G,
          z' ∈ treeTupleSet J.S k ->
          sectorProfit (rootPricesLeaf p) (midPricesLeaf p)
              (leafPrices p) z'
            ≤ sectorProfit (rootPricesLeaf p)
                (midPricesLeaf p) (leafPrices p) (z k)) ∧
        0 ≤ sectorProfit (rootPricesLeaf p) (midPricesLeaf p)
            (leafPrices p) (z k)) ∧
      (∀ i, 0 < jointLeafWealth J p z i ∧
        x i ∈ budgetLeafBox J.M p (jointLeafWealth J p z i) ∧
        ∀ x' : CommodityLeaf G D L K -> ℝ,
          x' ∈ budgetLeafBox J.M p
              (jointLeafWealth J p z i) ->
          J.E.U i (planLeafWithDividends
              (sectorOutMid z) (sectorOutLeaf z) x')
            ≤ J.E.U i (planLeafWithDividends
                (sectorOutMid z) (sectorOutLeaf z)
                (x i))) ∧
      (∀ s, jointLeafExcess J x z s ≤ 0) ∧
      ((∑ s, p s * jointLeafExcess J x z s)
          = ∑ i, (MaximumTheorem.val p (x i)
              - jointLeafWealth J p z i)
        ∧ (∑ s, p s * jointLeafExcess J x z s) ≤ 0) ∧
      (∀ g, (∑ i, x i (Sum.inl g))
          + ∑ k, (z k).2.2.1 g
        ≤ ∑ i, J.E.omegaRoot i g) ∧
      (∀ d g, (∑ i, x i (Sum.inr (Sum.inl (d, g))))
          + ∑ k, (z k).2.2.2.1 d g
        ≤ ∑ i, J.E.omegaMid i d g) ∧
      (∀ d e g, (∑ i, x i
            (Sum.inr (Sum.inr (Sum.inl ((d, e), g)))))
        ≤ ∑ i, J.E.endowLeaf i d e g) ∧
      (∀ k, (∑ i, x i
          (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))) ≤ 1) ∧
      (∀ d k, (∑ i, x i
          (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k))))))
        ≤ 1) ∧
      (∀ d g, (∑ i, planLeafWithDividends
            (sectorOutMid z) (sectorOutLeaf z) (x i)
            (Sum.inr (Sum.inl d)) g)
        ≤ ((∑ i, J.E.omegaMid i d g)
            - ∑ k, (z k).2.2.2.1 d g)
          + ∑ k, sectorOutMid z k d g) ∧
      (∀ d e g, (∑ i, planLeafWithDividends
            (sectorOutMid z) (sectorOutLeaf z) (x i)
            (Sum.inr (Sum.inr (d, e))) g)
        ≤ (∑ i, J.E.endowLeaf i d e g)
          + ∑ k, sectorOutLeaf z k d e g) := by
  obtain ⟨w, hw⟩ := jointLeafCorrespondence_fixed_point J
  have hsector : ∀ k, w.1.2.1 k ∈ treeTupleSet J.S k ∧
      (∀ z' : TreeTuple D L G,
        z' ∈ treeTupleSet J.S k ->
        sectorProfit (rootPricesLeaf w.1.1)
            (midPricesLeaf w.1.1) (leafPrices w.1.1) z'
          ≤ sectorProfit (rootPricesLeaf w.1.1)
              (midPricesLeaf w.1.1) (leafPrices w.1.1)
              (w.1.2.1 k)) ∧
      0 ≤ sectorProfit (rootPricesLeaf w.1.1)
          (midPricesLeaf w.1.1) (leafPrices w.1.1)
          (w.1.2.1 k) := by
    intro k
    have hmem := (mem_sectorBestResponseSetLeaf J.S k
      (rootPricesLeaf w.1.1, midPricesLeaf w.1.1,
        leafPrices w.1.1) (w.1.2.1 k)).mp
      (hw.2.1 k (Set.mem_univ k))
    refine ⟨hmem.1, hmem.2, ?_⟩
    have hzero := hmem.2
      ((fun _ _ => 0), (fun _ _ _ => 0), (fun _ => 0),
        (fun _ _ => 0), (fun _ _ => 0), (fun _ _ _ => 0))
      (treeTupleSet_zero_mem J.S k)
    have hprofit0 : sectorProfit (rootPricesLeaf w.1.1)
        (midPricesLeaf w.1.1) (leafPrices w.1.1)
        (((fun _ _ => 0), (fun _ _ _ => 0), (fun _ => 0),
          (fun _ _ => 0), (fun _ _ => 0),
          (fun _ _ _ => 0)) : TreeTuple D L G) = 0 := by
      simp [sectorProfit]
    rw [hprofit0] at hzero
    exact hzero
  have hhouse : ∀ i, 0 < jointLeafWealth J w.1.1 w.1.2.1 i ∧
      w.1.2.2 i ∈ budgetLeafBox J.M w.1.1
          (jointLeafWealth J w.1.1 w.1.2.1 i) ∧
      ∀ x' : CommodityLeaf G D L K -> ℝ,
        x' ∈ budgetLeafBox J.M w.1.1
            (jointLeafWealth J w.1.1 w.1.2.1 i) ->
        J.E.U i (planLeafWithDividends
            (sectorOutMid w.1.2.1) (sectorOutLeaf w.1.2.1) x')
          ≤ J.E.U i (planLeafWithDividends
              (sectorOutMid w.1.2.1) (sectorOutLeaf w.1.2.1)
              (w.1.2.2 i)) := by
    intro i
    have hmem := (mem_demandLeafWithDividends J.E i J.M
      (jointLeafDemandParam J w i) (w.1.2.2 i)).mp
      (hw.2.2 i (Set.mem_univ i))
    exact ⟨jointLeafWealth_pos J w.2.1
      (fun k => w.2.2.1 k (Set.mem_univ k)) i, hmem.1,
      hmem.2⟩
  have hwal : (∑ s, w.1.1 s
      * jointLeafExcess J w.1.2.2 w.1.2.1 s) ≤ 0 := by
    rw [jointLeafExcess_walras]
    refine Finset.sum_nonpos fun i _ => ?_
    have h := (hhouse i).2.1.2
    linarith
  have hexcess : ∀ s, jointLeafExcess J w.1.2.2 w.1.2.1 s
      ≤ 0 := by
    intro t
    classical
    set et : CommodityLeaf G D L K -> ℝ :=
      fun s => if s = t then 1 else 0 with het_def
    have het : et ∈ GEOverlap.priceSimplex
        (CommodityLeaf G D L K) := by
      refine ⟨fun s => ?_, ?_⟩
      · by_cases h : s = t <;> simp [het_def, h]
      · rw [Finset.sum_eq_single t]
        · simp [het_def]
        · intro s _ hs
          simp [het_def, hs]
        · simp
    have hb := hw.1.2 et het
    have hetval : (∑ s, et s
        * jointLeafExcess J w.1.2.2 w.1.2.1 s)
        = jointLeafExcess J w.1.2.2 w.1.2.1 t := by
      simp only [het_def, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single t]
      · simp
      · intro s _ hs
        simp [hs]
      · simp
    rw [hetval] at hb
    linarith
  have hstrip0 : ∀ k, (∑ i, w.1.2.2 i
      (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))) ≤ 1 := by
    intro k
    have h := hexcess (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
    rw [jointLeafExcess_strip0] at h
    linarith
  have hstrip1 : ∀ d k, (∑ i, w.1.2.2 i
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))) ≤ 1 := by
    intro d k
    have h := hexcess
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
    rw [jointLeafExcess_strip1] at h
    linarith
  refine ⟨w.1.1, w.1.2.1, w.1.2.2, w.2.1, hsector, hhouse,
    hexcess,
    ⟨jointLeafExcess_walras J w.1.1 w.1.2.2 w.1.2.1, hwal⟩,
    ?_, ?_, ?_, hstrip0, hstrip1, ?_, ?_⟩
  · intro g
    have h := hexcess (Sum.inl g)
    rw [jointLeafExcess_root] at h
    linarith
  · intro d g
    have h := hexcess (Sum.inr (Sum.inl (d, g)))
    rw [jointLeafExcess_mid] at h
    linarith
  · intro d e g
    have h := hexcess (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))
    rw [jointLeafExcess_leaf] at h
    linarith
  · intro d g
    have hplan : (∑ i, planLeafWithDividends
          (sectorOutMid w.1.2.1) (sectorOutLeaf w.1.2.1)
          (w.1.2.2 i) (Sum.inr (Sum.inl d)) g)
        = (∑ i, w.1.2.2 i (Sum.inr (Sum.inl (d, g))))
          + ∑ k, (∑ i, w.1.2.2 i
              (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))
            * sectorOutMid w.1.2.1 k d g := by
      have h0 : (∑ i, planLeafWithDividends
            (sectorOutMid w.1.2.1) (sectorOutLeaf w.1.2.1)
            (w.1.2.2 i) (Sum.inr (Sum.inl d)) g)
          = ∑ i, (w.1.2.2 i (Sum.inr (Sum.inl (d, g)))
              + ∑ k, w.1.2.2 i
                  (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
                * sectorOutMid w.1.2.1 k d g) :=
        Finset.sum_congr rfl fun i _ => rfl
      rw [h0, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact (Finset.sum_mul _ _ _).symm
    have hout : ∀ k, 0 ≤ sectorOutMid w.1.2.1 k d g := by
      intro k
      have hfeas := (mem_treeTupleSet.mp
        (hsector k).1).1
      exact J.S.Φ_nonneg k _ _ _ (hfeas.2.2.2.2.1 d) g
    have hbound : (∑ k, (∑ i, w.1.2.2 i
          (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))
        * sectorOutMid w.1.2.1 k d g)
        ≤ ∑ k, sectorOutMid w.1.2.1 k d g :=
      Finset.sum_le_sum fun k _ =>
        mul_le_of_le_one_left (hout k) (hstrip0 k)
    have hgoods := hexcess (Sum.inr (Sum.inl (d, g)))
    rw [jointLeafExcess_mid] at hgoods
    rw [hplan]
    linarith
  · intro d e g
    have hplan : (∑ i, planLeafWithDividends
          (sectorOutMid w.1.2.1) (sectorOutLeaf w.1.2.1)
          (w.1.2.2 i) (Sum.inr (Sum.inr (d, e))) g)
        = (∑ i, w.1.2.2 i
              (Sum.inr (Sum.inr (Sum.inl ((d, e), g)))))
          + ∑ k, (∑ i, w.1.2.2 i
              (Sum.inr (Sum.inr
                (Sum.inr (Sum.inr (d, k))))))
            * sectorOutLeaf w.1.2.1 k d e g := by
      have h0 : (∑ i, planLeafWithDividends
            (sectorOutMid w.1.2.1) (sectorOutLeaf w.1.2.1)
            (w.1.2.2 i) (Sum.inr (Sum.inr (d, e))) g)
          = ∑ i, (w.1.2.2 i
                (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))
              + ∑ k, w.1.2.2 i
                  (Sum.inr (Sum.inr
                    (Sum.inr (Sum.inr (d, k)))))
                * sectorOutLeaf w.1.2.1 k d e g) :=
        Finset.sum_congr rfl fun i _ => rfl
      rw [h0, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact (Finset.sum_mul _ _ _).symm
    have hout : ∀ k, 0 ≤ sectorOutLeaf w.1.2.1 k d e g := by
      intro k
      have hfeas := (mem_treeTupleSet.mp
        (hsector k).1).1
      exact J.S.Φ_nonneg k _ _ _ (hfeas.2.2.2.2.2.1 d e) g
    have hbound : (∑ k, (∑ i, w.1.2.2 i
          (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k))))))
        * sectorOutLeaf w.1.2.1 k d e g)
        ≤ ∑ k, sectorOutLeaf w.1.2.1 k d e g :=
      Finset.sum_le_sum fun k _ =>
        mul_le_of_le_one_left (hout k) (hstrip1 d k)
    have hgoods := hexcess
      (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))
    rw [jointLeafExcess_leaf] at hgoods
    rw [hplan]
    linarith

/-- Box bound larger than total supply of every enlarged
commodity: total root endowment, total intermediate
endowment at every node, total leaf endowment at every
leaf node, and total strip supply one. -/
def jointLeafBoxLarge (J : JointLeafEconomy I K D L G) :
    Prop :=
  (∀ g, (∑ i, J.E.omegaRoot i g) < J.M)
    ∧ (∀ d g, (∑ i, J.E.omegaMid i d g) < J.M)
    ∧ (∀ d e g, (∑ i, J.E.endowLeaf i d e g) < J.M)
    ∧ 1 < J.M

/-- Reallocation of zero price strips to initial holdings
on the enlarged commodity space. Goods coordinates,
leaf goods included, and positive price strip coordinates
are unchanged. -/
def jointLeafReallocate (J : JointLeafEconomy I K D L G)
    (p : CommodityLeaf G D L K -> ℝ)
    (x : I -> CommodityLeaf G D L K -> ℝ) (i : I) :
    CommodityLeaf G D L K -> ℝ :=
  fun s => match s with
    | Sum.inl g => x i (Sum.inl g)
    | Sum.inr (Sum.inl (d, g)) =>
        x i (Sum.inr (Sum.inl (d, g)))
    | Sum.inr (Sum.inr (Sum.inl ((d, e), g))) =>
        x i (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) =>
        if p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))) = 0
        then J.E.theta i k
        else x i (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))) =>
        if p (Sum.inr (Sum.inr
              (Sum.inr (Sum.inr (d, k))))) = 0
        then J.E.theta i k
        else x i (Sum.inr (Sum.inr
              (Sum.inr (Sum.inr (d, k)))))

/-- Replication bound for the root strip: a household with
a positive root strip holding, unboxed optimal at positive
root prices, faces a root strip price at most the
intermediate dividend value at derived intermediate
prices. Selling a small strip quantity, buying the
dividend bundle as intermediate goods, keeping the same
plan and spending the saving on root goods contradicts
optimality above dividend value. Equality is OPEN. -/
theorem strip0_price_le_dividend_value
    (E : TreeEconomy I K D L G) (i : I)
    (p : CommodityLeaf G D L K -> ℝ)
    (x : CommodityLeaf G D L K -> ℝ)
    (dm : K -> D -> G -> ℝ) (dl : K -> D -> L -> G -> ℝ)
    (hdm : ∀ k d g, 0 ≤ dm k d g)
    (hx_nonneg : ∀ s, 0 ≤ x s)
    (hopt : ∀ x' : CommodityLeaf G D L K -> ℝ,
      (∀ s, 0 ≤ x' s) ->
      MaximumTheorem.val p x' ≤ MaximumTheorem.val p x ->
      E.U i (planLeafWithDividends dm dl x')
        ≤ E.U i (planLeafWithDividends dm dl x))
    (hpRoot : ∀ g, 0 < p (Sum.inl g))
    (k0 : K)
    (hhold : 0 < x (Sum.inr (Sum.inr (Sum.inr (Sum.inl k0))))) :
    p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k0))))
      ≤ ∑ d, ∑ g, midPricesLeaf p d g * dm k0 d g := by
  by_contra hcon
  push Not at hcon
  obtain ⟨g0⟩ := ‹Nonempty G›
  set ε : ℝ :=
    x (Sum.inr (Sum.inr (Sum.inr (Sum.inl k0)))) / 2 with hε_def
  have hε : 0 < ε := by linarith
  set divval : ℝ :=
    ∑ d, ∑ g, midPricesLeaf p d g * dm k0 d g with hdivval_def
  set t : ℝ := ε * (p (Sum.inr (Sum.inr
        (Sum.inr (Sum.inl k0)))) - divval)
      / (2 * p (Sum.inl g0)) with ht_def
  have ht : 0 < t := by
    apply div_pos _ (by linarith [hpRoot g0])
    exact mul_pos hε (sub_pos.mpr hcon)
  set bump : CommodityLeaf G D L K -> ℝ := fun s => match s with
    | Sum.inl g => if g = g0 then t else 0
    | Sum.inr (Sum.inl (d, g)) => ε * dm k0 d g
    | Sum.inr (Sum.inr (Sum.inl _)) => 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) =>
        if k = k0 then -ε else 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => 0 with hbump_def
  set alt : CommodityLeaf G D L K -> ℝ :=
    fun s => x s + bump s with halt_def
  have halt_root : ∀ g, alt (Sum.inl g)
      = x (Sum.inl g) + (if g = g0 then t else 0) :=
    fun g => rfl
  have halt_mid : ∀ d g, alt (Sum.inr (Sum.inl (d, g)))
      = x (Sum.inr (Sum.inl (d, g))) + ε * dm k0 d g :=
    fun d g => rfl
  have halt_leaf : ∀ d e g,
      alt (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))
        = x (Sum.inr (Sum.inr (Sum.inl ((d, e), g)))) :=
    fun d e g => by simp [halt_def, hbump_def]
  have halt_strip0 : ∀ k,
      alt (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
        = x (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
          + (if k = k0 then -ε else 0) :=
    fun k => rfl
  have halt_strip1 : ∀ d k,
      alt (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
        = x (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k))))) :=
    fun d k => by simp [halt_def, hbump_def]
  have halt_nonneg : ∀ s, 0 ≤ alt s := by
    intro s
    cases s with
    | inl g =>
        rw [halt_root g]
        split_ifs <;> linarith [hx_nonneg (Sum.inl g), ht.le]
    | inr s =>
        cases s with
        | inl dg =>
            obtain ⟨d, g⟩ := dg
            rw [halt_mid d g]
            have hprod : 0 ≤ ε * dm k0 d g :=
              mul_nonneg hε.le (hdm k0 d g)
            linarith [hx_nonneg (Sum.inr (Sum.inl (d, g)))]
        | inr s =>
            cases s with
            | inl deg =>
                obtain ⟨⟨d, e⟩, g⟩ := deg
                rw [halt_leaf d e g]
                exact hx_nonneg _
            | inr s =>
                cases s with
                | inl k =>
                    rw [halt_strip0 k]
                    by_cases hk : k = k0
                    · subst hk
                      simp only [↓reduceIte]
                      linarith [hhold, hε]
                    · simp only [ite_eq_right hk, add_zero]
                      exact hx_nonneg _
                | inr dk =>
                    obtain ⟨d, k⟩ := dk
                    rw [halt_strip1 d k]
                    exact hx_nonneg _
  have hval_bump : MaximumTheorem.val p bump
      = p (Sum.inl g0) * t + ε * divval
        - ε * p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k0)))) := by
    rw [val_extendedLeafGoods]
    show valueLeafGoods (rootPricesLeaf p) (midPricesLeaf p)
          (leafPrices p)
          (fun k => p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))
          (fun d k => p (Sum.inr (Sum.inr
            (Sum.inr (Sum.inr (d, k))))))
          (fun g => if g = g0 then t else 0)
          (fun d g => ε * dm k0 d g)
          (fun _d _e _g => 0)
          (fun k => if k = k0 then -ε else 0)
          (fun _d _k => 0)
        = p (Sum.inl g0) * t + ε * divval
          - ε * p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k0))))
    unfold valueLeafGoods valueOf midValue leafValue
    have hroot : rootValue (rootPricesLeaf p)
          (fun g => if g = g0 then t else 0)
        = p (Sum.inl g0) * t := by
      unfold rootValue rootPricesLeaf
      rw [Finset.sum_eq_single g0]
      · simp
      · intro g _ hg
        simp [hg]
      · simp
    have hmid : (∑ d, ∑ g, midPricesLeaf p d g
          * (ε * dm k0 d g)) = ε * divval := by
      rw [hdivval_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun g _ => by ring
    have hclaim0 : claimPortfolioValue
          (fun k => p (Sum.inr (Sum.inr
            (Sum.inr (Sum.inl k)))))
          (fun k => if k = k0 then -ε else 0)
        = -ε * p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k0)))) := by
      unfold claimPortfolioValue
      rw [Finset.sum_eq_single k0]
      · simp
        ring
      · intro k _ hk
        simp [hk]
      · simp
    rw [hroot, hmid, hclaim0]
    simp [claimPortfolioValue]
    ring
  have hval_alt : MaximumTheorem.val p alt
      ≤ MaximumTheorem.val p x := by
    have hsplit : MaximumTheorem.val p alt
        = MaximumTheorem.val p x + MaximumTheorem.val p bump := by
      unfold MaximumTheorem.val
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by
        show p s * (x s + bump s) = p s * x s + p s * bump s
        ring
    have hpt : p (Sum.inl g0) * t
        = ε * (p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k0))))
            - divval) / 2 := by
      rw [ht_def]
      field_simp [(hpRoot g0).ne']
    have hgap : 0 < ε * (p (Sum.inr (Sum.inr
          (Sum.inr (Sum.inl k0)))) - divval) :=
      mul_pos hε (sub_pos.mpr hcon)
    rw [hsplit, hval_bump, hpt]
    linarith
  have hle := hopt alt halt_nonneg hval_alt
  have hgt : E.U i (planLeafWithDividends dm dl x)
      < E.U i (planLeafWithDividends dm dl alt) := by
    apply E.U_mono i
    · intro n g
      cases n with
      | inl _u =>
          show x (Sum.inl g) ≤ alt (Sum.inl g)
          rw [halt_root g]
          split_ifs <;> linarith [ht.le]
      | inr n =>
          cases n with
          | inl d =>
              show x (Sum.inr (Sum.inl (d, g)))
                  + ∑ k, x (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inl k)))) * dm k d g
                ≤ alt (Sum.inr (Sum.inl (d, g)))
                  + ∑ k, alt (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inl k)))) * dm k d g
              have hsum : (∑ k, alt (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inl k)))) * dm k d g)
                  = (∑ k, x (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inl k)))) * dm k d g)
                    - ε * dm k0 d g := by
                rw [Finset.sum_congr rfl
                  (fun k _ => by rw [halt_strip0 k])]
                have h := sum_strip_bump
                  (fun k => x (Sum.inr (Sum.inr
                    (Sum.inr (Sum.inl k)))))
                  (fun k => dm k d g) k0 (-ε)
                rw [h]
                ring
              rw [halt_mid d g, hsum]
              linarith
          | inr de =>
              obtain ⟨d, e⟩ := de
              show x (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))
                  + ∑ k, x (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inr (d, k)))))
                      * dl k d e g
                ≤ alt (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))
                  + ∑ k, alt (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inr (d, k)))))
                      * dl k d e g
              rw [halt_leaf d e g]
              refine add_le_add le_rfl ?_
              exact Finset.sum_le_sum fun k _ => by
                rw [halt_strip1 d k]
    · refine ⟨Sum.inl (), g0, ?_⟩
      show x (Sum.inl g0) < alt (Sum.inl g0)
      rw [halt_root g0]
      simp [ht]
  linarith

/-- Replication bound for the contingent strip: a household
with a positive contingent strip holding below `d0`,
unboxed optimal at positive root prices, faces a strip
price at most the leaf dividend value at derived leaf
prices. Equality is OPEN. -/
theorem strip1_price_le_dividend_value
    (E : TreeEconomy I K D L G) (i : I)
    (p : CommodityLeaf G D L K -> ℝ)
    (x : CommodityLeaf G D L K -> ℝ)
    (dm : K -> D -> G -> ℝ) (dl : K -> D -> L -> G -> ℝ)
    (hdl : ∀ k d e g, 0 ≤ dl k d e g)
    (hx_nonneg : ∀ s, 0 ≤ x s)
    (hopt : ∀ x' : CommodityLeaf G D L K -> ℝ,
      (∀ s, 0 ≤ x' s) ->
      MaximumTheorem.val p x' ≤ MaximumTheorem.val p x ->
      E.U i (planLeafWithDividends dm dl x')
        ≤ E.U i (planLeafWithDividends dm dl x))
    (hpRoot : ∀ g, 0 < p (Sum.inl g))
    (d0 : D) (k0 : K)
    (hhold : 0 < x (Sum.inr (Sum.inr
      (Sum.inr (Sum.inr (d0, k0)))))) :
    p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d0, k0)))))
      ≤ ∑ e, ∑ g, leafPrices p d0 e g * dl k0 d0 e g := by
  by_contra hcon
  push Not at hcon
  obtain ⟨g0⟩ := ‹Nonempty G›
  set ε : ℝ := x (Sum.inr (Sum.inr
      (Sum.inr (Sum.inr (d0, k0))))) / 2 with hε_def
  have hε : 0 < ε := by linarith
  set divval : ℝ :=
    ∑ e, ∑ g, leafPrices p d0 e g * dl k0 d0 e g
    with hdivval_def
  set t : ℝ := ε * (p (Sum.inr (Sum.inr
        (Sum.inr (Sum.inr (d0, k0))))) - divval)
      / (2 * p (Sum.inl g0)) with ht_def
  have ht : 0 < t := by
    apply div_pos _ (by linarith [hpRoot g0])
    exact mul_pos hε (sub_pos.mpr hcon)
  set bump : CommodityLeaf G D L K -> ℝ := fun s => match s with
    | Sum.inl g => if g = g0 then t else 0
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr (Sum.inl ((d, e), g))) =>
        if d = d0 then ε * dl k0 d e g else 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))) =>
        if d = d0 ∧ k = k0 then -ε else 0 with hbump_def
  set alt : CommodityLeaf G D L K -> ℝ :=
    fun s => x s + bump s with halt_def
  have halt_root : ∀ g, alt (Sum.inl g)
      = x (Sum.inl g) + (if g = g0 then t else 0) :=
    fun g => rfl
  have halt_mid : ∀ d g, alt (Sum.inr (Sum.inl (d, g)))
      = x (Sum.inr (Sum.inl (d, g))) :=
    fun d g => by simp [halt_def, hbump_def]
  have halt_leaf : ∀ d e g,
      alt (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))
        = x (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))
          + (if d = d0 then ε * dl k0 d e g else 0) :=
    fun d e g => rfl
  have halt_strip0 : ∀ k,
      alt (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
        = x (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))) :=
    fun k => by simp [halt_def, hbump_def]
  have halt_strip1 : ∀ d k,
      alt (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
        = x (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
          + (if d = d0 ∧ k = k0 then -ε else 0) :=
    fun d k => rfl
  have halt_nonneg : ∀ s, 0 ≤ alt s := by
    intro s
    cases s with
    | inl g =>
        rw [halt_root g]
        split_ifs <;> linarith [hx_nonneg (Sum.inl g), ht.le]
    | inr s =>
        cases s with
        | inl dg =>
            obtain ⟨d, g⟩ := dg
            rw [halt_mid d g]
            exact hx_nonneg _
        | inr s =>
            cases s with
            | inl deg =>
                obtain ⟨⟨d, e⟩, g⟩ := deg
                rw [halt_leaf d e g]
                split_ifs with hd
                · have hprod : 0 ≤ ε * dl k0 d e g :=
                    mul_nonneg hε.le (hdl k0 d e g)
                  linarith [hx_nonneg
                    (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))]
                · simp only [add_zero]
                  exact hx_nonneg _
            | inr s =>
                cases s with
                | inl k =>
                    rw [halt_strip0 k]
                    exact hx_nonneg _
                | inr dk =>
                    obtain ⟨d, k⟩ := dk
                    rw [halt_strip1 d k]
                    by_cases h : d = d0 ∧ k = k0
                    · obtain ⟨rfl, rfl⟩ := h
                      simp only [true_and, ite_true]
                      linarith [hhold, hε]
                    · simp only [ite_eq_right h, add_zero]
                      exact hx_nonneg _
  have hval_bump : MaximumTheorem.val p bump
      = p (Sum.inl g0) * t + ε * divval
        - ε * p (Sum.inr (Sum.inr
            (Sum.inr (Sum.inr (d0, k0))))) := by
    rw [val_extendedLeafGoods]
    show valueLeafGoods (rootPricesLeaf p) (midPricesLeaf p)
          (leafPrices p)
          (fun k => p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))
          (fun d k => p (Sum.inr (Sum.inr
            (Sum.inr (Sum.inr (d, k))))))
          (fun g => if g = g0 then t else 0)
          (fun _d _g => 0)
          (fun d e g => if d = d0 then ε * dl k0 d e g else 0)
          (fun _k => 0)
          (fun d k => if d = d0 ∧ k = k0 then -ε else 0)
        = p (Sum.inl g0) * t + ε * divval
          - ε * p (Sum.inr (Sum.inr
              (Sum.inr (Sum.inr (d0, k0)))))
    unfold valueLeafGoods valueOf midValue
    have hroot : rootValue (rootPricesLeaf p)
          (fun g => if g = g0 then t else 0)
        = p (Sum.inl g0) * t := by
      unfold rootValue rootPricesLeaf
      rw [Finset.sum_eq_single g0]
      · simp
      · intro g _ hg
        simp [hg]
      · simp
    have hleaf : leafValue (leafPrices p)
          (fun d e g => if d = d0 then ε * dl k0 d e g else 0)
        = ε * divval := by
      have h := leafValue_add_div (leafPrices p)
        (fun _d _e _g => 0) (fun d e g => dl k0 d e g) d0 ε
      simp only [zero_add] at h
      rw [h]
      simp [leafValue, hdivval_def]
    have hclaim1 : (∑ d, claimPortfolioValue
          (fun k => p (Sum.inr (Sum.inr
            (Sum.inr (Sum.inr (d, k))))))
          (fun k => if d = d0 ∧ k = k0 then -ε else 0))
        = -ε * p (Sum.inr (Sum.inr
            (Sum.inr (Sum.inr (d0, k0))))) := by
      rw [Finset.sum_eq_single d0]
      · unfold claimPortfolioValue
        rw [Finset.sum_eq_single k0]
        · simp
          ring
        · intro k _ hk
          simp [hk]
        · simp
      · intro d _ hd
        unfold claimPortfolioValue
        apply Finset.sum_eq_zero
        intro k _
        simp [hd]
      · simp
    rw [hroot, hleaf, hclaim1]
    simp [claimPortfolioValue]
    ring
  have hval_alt : MaximumTheorem.val p alt
      ≤ MaximumTheorem.val p x := by
    have hsplit : MaximumTheorem.val p alt
        = MaximumTheorem.val p x + MaximumTheorem.val p bump := by
      unfold MaximumTheorem.val
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by
        show p s * (x s + bump s) = p s * x s + p s * bump s
        ring
    have hpt : p (Sum.inl g0) * t
        = ε * (p (Sum.inr (Sum.inr
              (Sum.inr (Sum.inr (d0, k0))))) - divval) / 2 := by
      rw [ht_def]
      field_simp [(hpRoot g0).ne']
    have hgap : 0 < ε * (p (Sum.inr (Sum.inr
          (Sum.inr (Sum.inr (d0, k0))))) - divval) :=
      mul_pos hε (sub_pos.mpr hcon)
    rw [hsplit, hval_bump, hpt]
    linarith
  have hle := hopt alt halt_nonneg hval_alt
  have hgt : E.U i (planLeafWithDividends dm dl x)
      < E.U i (planLeafWithDividends dm dl alt) := by
    apply E.U_mono i
    · intro n g
      cases n with
      | inl _u =>
          show x (Sum.inl g) ≤ alt (Sum.inl g)
          rw [halt_root g]
          split_ifs <;> linarith [ht.le]
      | inr n =>
          cases n with
          | inl d =>
              show x (Sum.inr (Sum.inl (d, g)))
                  + ∑ k, x (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inl k)))) * dm k d g
                ≤ alt (Sum.inr (Sum.inl (d, g)))
                  + ∑ k, alt (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inl k)))) * dm k d g
              rw [halt_mid d g]
              refine add_le_add le_rfl ?_
              exact Finset.sum_le_sum fun k _ => by
                rw [halt_strip0 k]
          | inr de =>
              obtain ⟨d, e⟩ := de
              show x (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))
                  + ∑ k, x (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inr (d, k)))))
                      * dl k d e g
                ≤ alt (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))
                  + ∑ k, alt (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inr (d, k)))))
                      * dl k d e g
              by_cases hd : d = d0
              · obtain rfl : d = d0 := hd
                have hsum : (∑ k, alt (Sum.inr (Sum.inr
                        (Sum.inr (Sum.inr (d, k)))))
                        * dl k d e g)
                    = (∑ k, x (Sum.inr (Sum.inr
                        (Sum.inr (Sum.inr (d, k)))))
                        * dl k d e g)
                      - ε * dl k0 d e g := by
                  have hterm : ∀ k, alt (Sum.inr (Sum.inr
                        (Sum.inr (Sum.inr (d, k)))))
                      = x (Sum.inr (Sum.inr
                          (Sum.inr (Sum.inr (d, k)))))
                        + (if k = k0 then -ε else 0) := by
                    intro k
                    rw [halt_strip1 d k]
                    by_cases hk : k = k0
                    · subst hk
                      simp
                    · simp [hk]
                  rw [Finset.sum_congr rfl
                    (fun k _ => by rw [hterm k])]
                  have h := sum_strip_bump
                    (fun k => x (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inr (d, k))))))
                    (fun k => dl k d e g) k0 (-ε)
                  rw [h]
                  ring
                rw [halt_leaf d e g, hsum]
                simp only [↓reduceIte]
                linarith
              · have hsum : (∑ k, alt (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inr (d, k)))))
                      * dl k d e g)
                  = ∑ k, x (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inr (d, k)))))
                      * dl k d e g := by
                  refine Finset.sum_congr rfl fun k _ => ?_
                  rw [halt_strip1 d k]
                  simp [hd]
                rw [halt_leaf d e g, hsum]
                simp [hd]
    · refine ⟨Sum.inl (), g0, ?_⟩
      show x (Sum.inl g0) < alt (Sum.inl g0)
      rw [halt_root g0]
      simp [ht]
  linarith
/-- Joint leaf upgrade, PROVED as stated and PARTIAL as a
full joint equilibrium. Any tuple satisfying the boxed
joint leaf sector, household and free disposal conclusions,
under `jointLeafBoxLarge`, has strictly nonbinding box,
positive root, intermediate and leaf goods prices, the
strip price dichotomy, strip prices at most dividend value
by replication, budget exhaustion, unboxed household
optimality, exact root, intermediate and leaf goods
clearing, exact clearing at positive price strips,
positive leaf endowment value at derived leaf prices, and
sector investment equal to required minima. The
reallocated allocation `jointLeafReallocate J p x` is
strictly inside the box, has the same plan and value,
exhausts the budget, is unboxed optimal, and clears every
enlarged commodity exactly with exact aggregate plan
consumption. Strip prices may be zero only where sector
output is identically zero, and strip price equality with
dividend value is OPEN. The sector cap may bind and sector
profit receiver is NOWHERE. -/
theorem jointLeaf_upgrade_of_boxLarge [DecidableEq L]
    (J : JointLeafEconomy I K D L G) (hM : jointLeafBoxLarge J)
    {p : CommodityLeaf G D L K -> ℝ}
    {z : K -> TreeTuple D L G}
    {x : I -> CommodityLeaf G D L K -> ℝ}
    (hp : p ∈ GEOverlap.priceSimplex (CommodityLeaf G D L K))
    (hsector : ∀ k, z k ∈ treeTupleSet J.S k ∧
      (∀ z' : TreeTuple D L G,
        z' ∈ treeTupleSet J.S k ->
        sectorProfit (rootPricesLeaf p) (midPricesLeaf p) (leafPrices p) z'
          ≤ sectorProfit (rootPricesLeaf p) (midPricesLeaf p)
              (leafPrices p) (z k)) ∧
      0 ≤ sectorProfit (rootPricesLeaf p) (midPricesLeaf p)
          (leafPrices p) (z k))
    (hhouse : ∀ i, 0 < jointLeafWealth J p z i ∧
      x i ∈ budgetLeafBox J.M p (jointLeafWealth J p z i) ∧
      ∀ x' : CommodityLeaf G D L K -> ℝ,
        x' ∈ budgetLeafBox J.M p
            (jointLeafWealth J p z i) ->
        J.E.U i (planLeafWithDividends
            (sectorOutMid z) (sectorOutLeaf z) x')
          ≤ J.E.U i (planLeafWithDividends
              (sectorOutMid z) (sectorOutLeaf z) (x i)))
    (hexcess : ∀ s, jointLeafExcess J x z s ≤ 0) :
    (∀ i s, x i s < J.M) ∧
    (∀ g, 0 < p (Sum.inl g)) ∧
    (∀ d g, 0 < p (Sum.inr (Sum.inl (d, g)))) ∧
    (∀ d e g, 0 < p (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))) ∧
    (∀ k, 0 < p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
      ∨ ∀ d g, sectorOutMid z k d g = 0) ∧
    (∀ d k, 0 < p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
      ∨ ∀ e g, sectorOutLeaf z k d e g = 0) ∧
    (∀ k, p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
      ≤ ∑ d, ∑ g, midPricesLeaf p d g
          * sectorOutMid z k d g) ∧
    (∀ d k, p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
      ≤ ∑ e, ∑ g, (leafPrices p) d e g
          * sectorOutLeaf z k d e g) ∧
    (∀ i, MaximumTheorem.val p (x i)
      = jointLeafWealth J p z i) ∧
    (∀ i (x' : CommodityLeaf G D L K -> ℝ),
      (∀ s, 0 ≤ x' s) ->
      MaximumTheorem.val p x' ≤ jointLeafWealth J p z i ->
      J.E.U i (planLeafWithDividends
          (sectorOutMid z) (sectorOutLeaf z) x')
        ≤ J.E.U i (planLeafWithDividends
            (sectorOutMid z) (sectorOutLeaf z) (x i))) ∧
    (∀ g, (∑ i, x i (Sum.inl g)) + ∑ k, (z k).2.2.1 g
      = ∑ i, J.E.omegaRoot i g) ∧
    (∀ d g, (∑ i, x i (Sum.inr (Sum.inl (d, g))))
        + ∑ k, (z k).2.2.2.1 d g
      = ∑ i, J.E.omegaMid i d g) ∧
    (∀ d e g, (∑ i, x i
          (Sum.inr (Sum.inr (Sum.inl ((d, e), g)))))
      = ∑ i, J.E.endowLeaf i d e g) ∧
    (∀ i, 0 < leafValue (leafPrices p) (J.E.endowLeaf i)) ∧
    (∀ k, 0 < p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))) ->
      (∑ i, x i (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))) = 1) ∧
    (∀ d k, 0 < p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k))))) ->
      (∑ i, x i (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))) = 1) ∧
    (∀ i s, jointLeafReallocate J p x i s < J.M) ∧
    (∀ i, MaximumTheorem.val p (jointLeafReallocate J p x i)
      = jointLeafWealth J p z i) ∧
    (∀ i, planLeafWithDividends
        (sectorOutMid z) (sectorOutLeaf z)
        (jointLeafReallocate J p x i)
      = planLeafWithDividends
          (sectorOutMid z) (sectorOutLeaf z) (x i)) ∧
    (∀ i (x' : CommodityLeaf G D L K -> ℝ),
      (∀ s, 0 ≤ x' s) ->
      MaximumTheorem.val p x' ≤ jointLeafWealth J p z i ->
      J.E.U i (planLeafWithDividends
          (sectorOutMid z) (sectorOutLeaf z) x')
        ≤ J.E.U i (planLeafWithDividends
            (sectorOutMid z) (sectorOutLeaf z)
            (jointLeafReallocate J p x i))) ∧
    (∀ s, jointLeafExcess J (jointLeafReallocate J p x) z s = 0) ∧
    (∀ d g, (∑ i, planLeafWithDividends
          (sectorOutMid z) (sectorOutLeaf z)
          (jointLeafReallocate J p x i)
          (Sum.inr (Sum.inl d)) g)
      = ((∑ i, J.E.omegaMid i d g)
          - ∑ k, (z k).2.2.2.1 d g)
        + ∑ k, sectorOutMid z k d g) ∧
    (∀ d e g, (∑ i, planLeafWithDividends
          (sectorOutMid z) (sectorOutLeaf z)
          (jointLeafReallocate J p x i)
          (Sum.inr (Sum.inr (d, e))) g)
      = (∑ i, J.E.endowLeaf i d e g)
        + ∑ k, sectorOutLeaf z k d e g) ∧
    (∀ k, (∀ g, (z k).2.2.1 g
        = reqRoot J.S.Δ (fun _ => J.S.stockRoot k)
            (fun _ => (z k).1) k g)
      ∧ ∀ d g, (z k).2.2.2.1 d g
          = reqMid J.S.Δ (fun _ => (z k).1)
              (fun _ => (z k).2.1) k d g) := by
  have hx_nonneg : ∀ i s, 0 ≤ x i s :=
    fun i s => ((hhouse i).2.1.1 s).1
  have hx_val_le : ∀ i,
      MaximumTheorem.val p (x i) ≤ jointLeafWealth J p z i :=
    fun i => (hhouse i).2.1.2
  have houtMid : ∀ k d g, 0 ≤ sectorOutMid z k d g := by
    intro k d g
    have hfeas := (mem_treeTupleSet.mp (hsector k).1).1
    exact J.S.Φ_nonneg k _ _ _ (hfeas.2.2.2.2.1 d) g
  have houtLeaf : ∀ k d e g, 0 ≤ sectorOutLeaf z k d e g := by
    intro k d e g
    have hfeas := (mem_treeTupleSet.mp (hsector k).1).1
    exact J.S.Φ_nonneg k _ _ _ (hfeas.2.2.2.2.2.1 d e) g
  have hinvRoot_nonneg : ∀ k g, 0 ≤ (z k).2.2.1 g :=
    fun k g => ((mem_treeTupleSet.mp (hsector k).1).1).2.2.1 g
  have hinvMid_nonneg : ∀ k d g, 0 ≤ (z k).2.2.2.1 d g :=
    fun k d g =>
      ((mem_treeTupleSet.mp (hsector k).1).1).2.2.2.1 d g
  have hagg_le : ∀ i s, x i s ≤ ∑ j, x j s :=
    fun i s => Finset.single_le_sum
      (f := fun j => x j s)
      (fun j _ => hx_nonneg j s) (Finset.mem_univ i)
  have hx_lt : ∀ i s, x i s < J.M := by
    intro i s
    cases s with
    | inl g =>
        have h := hexcess (Sum.inl g)
        rw [jointLeafExcess_root] at h
        have hinv : 0 ≤ ∑ k, (z k).2.2.1 g :=
          Finset.sum_nonneg fun k _ => hinvRoot_nonneg k g
        have h1 := hagg_le i (Sum.inl g)
        have h2 := hM.1 g
        linarith
    | inr s =>
        cases s with
        | inl dg =>
            obtain ⟨d, g⟩ := dg
            have h := hexcess (Sum.inr (Sum.inl (d, g)))
            rw [jointLeafExcess_mid] at h
            have hinv : 0 ≤ ∑ k, (z k).2.2.2.1 d g :=
              Finset.sum_nonneg fun k _ =>
                hinvMid_nonneg k d g
            have h1 := hagg_le i (Sum.inr (Sum.inl (d, g)))
            have h2 := hM.2.1 d g
            linarith
        | inr s =>
            cases s with
            | inl deg =>
                obtain ⟨⟨d, e⟩, g⟩ := deg
                have h := hexcess
                  (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))
                rw [jointLeafExcess_leaf] at h
                have h1 := hagg_le i
                  (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))
                have h2 := hM.2.2.1 d e g
                linarith
            | inr s =>
                cases s with
                | inl k =>
                    have h := hexcess
                      (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
                    rw [jointLeafExcess_strip0] at h
                    have h1 := hagg_le i
                      (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
                    have h2 := hM.2.2.2
                    linarith
                | inr dk =>
                    obtain ⟨d, k⟩ := dk
                    have h := hexcess
                      (Sum.inr (Sum.inr
                        (Sum.inr (Sum.inr (d, k)))))
                    rw [jointLeafExcess_strip1] at h
                    have h1 := hagg_le i
                      (Sum.inr (Sum.inr
                        (Sum.inr (Sum.inr (d, k)))))
                    have h2 := hM.2.2.2
                    linarith
  have hbump_contra : ∀ (i : I) (s : CommodityLeaf G D L K)
      {δ : ℝ}, 0 < δ -> x i s + δ ≤ J.M ->
      MaximumTheorem.val p (x i) + p s * δ
        ≤ jointLeafWealth J p z i ->
      (∀ k, s = Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) ->
        ∃ d g, 0 < sectorOutMid z k d g) ->
      (∀ d k, s = Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))) ->
        ∃ e g, 0 < sectorOutLeaf z k d e g) -> False := by
    intro i s δ hδ hxδ hvalδ hpos0 hpos1
    have hbump_mem :
        (x i + fun t => if t = s then δ else 0)
          ∈ budgetLeafBox J.M p
              (jointLeafWealth J p z i) := by
      refine ⟨fun t => ⟨?_, ?_⟩, ?_⟩
      · simp only [Pi.add_apply]
        have hind : 0 ≤ (if t = s then δ else 0) := by
          split_ifs
          · exact hδ.le
          · exact le_refl 0
        have h := hx_nonneg i t
        linarith
      · simp only [Pi.add_apply]
        by_cases ht : t = s
        · subst ht
          rw [ite_eq_left rfl]
          exact hxδ
        · rw [ite_eq_right ht]
          have h := hx_lt i t
          linarith
      · rw [val_bump_gen p (x i) s δ]
        exact hvalδ
    have hopt := (hhouse i).2.2 _ hbump_mem
    have hstrict := planLeafWithDividends_bump_utility_strict
      J.E i houtMid houtLeaf (x i) s hδ ⟨hpos0, hpos1⟩
    exact absurd hstrict (not_lt.mpr hopt)
  obtain ⟨i0⟩ := ‹Nonempty I›
  have hprice_root : ∀ g, 0 < p (Sum.inl g) := by
    intro g
    by_contra hnot
    have hp0 : p (Sum.inl g) = 0 :=
      le_antisymm (le_of_not_gt hnot) (hp.1 _)
    refine hbump_contra i0 (Sum.inl g)
      (δ := (J.M - x i0 (Sum.inl g)) / 2)
      (by have h := hx_lt i0 (Sum.inl g); linarith)
      (by have h := hx_lt i0 (Sum.inl g); linarith)
      (by rw [hp0]; simp [hx_val_le i0])
      (fun k h => by simp at h)
      (fun d k h => by simp at h)
  have hprice_mid : ∀ d g,
      0 < p (Sum.inr (Sum.inl (d, g))) := by
    intro d g
    by_contra hnot
    have hp0 : p (Sum.inr (Sum.inl (d, g))) = 0 :=
      le_antisymm (le_of_not_gt hnot) (hp.1 _)
    refine hbump_contra i0 (Sum.inr (Sum.inl (d, g)))
      (δ := (J.M - x i0 (Sum.inr (Sum.inl (d, g)))) / 2)
      (by have h := hx_lt i0 (Sum.inr (Sum.inl (d, g)))
          linarith)
      (by have h := hx_lt i0 (Sum.inr (Sum.inl (d, g)))
          linarith)
      (by rw [hp0]; simp [hx_val_le i0])
      (fun k h => by simp at h)
      (fun d' k h => by simp at h)
  have hprice_leaf : ∀ d e g,
      0 < p (Sum.inr (Sum.inr (Sum.inl ((d, e), g)))) := by
    intro d e g
    by_contra hnot
    have hp0 : p (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))
        = 0 :=
      le_antisymm (le_of_not_gt hnot) (hp.1 _)
    refine hbump_contra i0
      (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))
      (δ := (J.M
        - x i0 (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))) / 2)
      (by have h := hx_lt i0
            (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))
          linarith)
      (by have h := hx_lt i0
            (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))
          linarith)
      (by rw [hp0]; simp [hx_val_le i0])
      (fun k h => by simp at h)
      (fun d' k h => by simp at h)
  have hdich0 : ∀ k,
      0 < p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
        ∨ ∀ d g, sectorOutMid z k d g = 0 := by
    intro k
    by_cases hp0 : p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))) = 0
    · refine Or.inr fun d g => ?_
      by_contra hne
      have hg : 0 < sectorOutMid z k d g :=
        lt_of_le_of_ne (houtMid k d g) (Ne.symm hne)
      refine hbump_contra i0 (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
        (δ := (J.M - x i0 (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))
          / 2)
        (by have h := hx_lt i0 (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
            linarith)
        (by have h := hx_lt i0 (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
            linarith)
        (by rw [hp0]; simp [hx_val_le i0])
        (fun k' h => ?_)
        (fun d' k' h => by simp at h)
      have hk : k' = k := by
        injection h with h1
        injection h1 with h2
        injection h2 with h3
        injection h3 with h4
        exact h4.symm
      subst hk
      exact ⟨d, g, hg⟩
    · exact Or.inl (lt_of_le_of_ne (hp.1 _) (Ne.symm hp0))
  have hdich1 : ∀ d k,
      0 < p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
        ∨ ∀ e g, sectorOutLeaf z k d e g = 0 := by
    intro d k
    by_cases hp0 : p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k))))) = 0
    · refine Or.inr fun e g => ?_
      by_contra hne
      have hg : 0 < sectorOutLeaf z k d e g :=
        lt_of_le_of_ne (houtLeaf k d e g) (Ne.symm hne)
      refine hbump_contra i0
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
        (δ := (J.M - x i0
          (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))) / 2)
        (by have h := hx_lt i0
              (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
            linarith)
        (by have h := hx_lt i0
              (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
            linarith)
        (by rw [hp0]; simp [hx_val_le i0])
        (fun k' h => by simp at h)
        (fun d' k' h => ?_)
      have hdk : d' = d ∧ k' = k := by
        injection h with h1
        injection h1 with h2
        injection h2 with h3
        injection h3 with h4
        exact ⟨(congrArg Prod.fst h4).symm,
          (congrArg Prod.snd h4).symm⟩
      obtain ⟨rfl, rfl⟩ := hdk
      exact ⟨e, g, hg⟩
    · exact Or.inl (lt_of_le_of_ne (hp.1 _) (Ne.symm hp0))
  obtain ⟨g0⟩ := ‹Nonempty G›
  have hexhaust : ∀ i, MaximumTheorem.val p (x i)
      = jointLeafWealth J p z i := by
    intro i
    by_contra hne
    have hlt : MaximumTheorem.val p (x i)
        < jointLeafWealth J p z i :=
      lt_of_le_of_ne (hx_val_le i) hne
    set δ := min ((J.M - x i (Sum.inl g0)) / 2)
      ((jointLeafWealth J p z i - MaximumTheorem.val p (x i))
        / (p (Sum.inl g0) + 1)) with hδ_def
    have hδ : 0 < δ := by
      refine lt_min ?_ ?_
      · have h := hx_lt i (Sum.inl g0)
        linarith
      · refine div_pos (by linarith) ?_
        have h := hp.1 (Sum.inl g0)
        linarith
    have hxδ : x i (Sum.inl g0) + δ ≤ J.M := by
      have h1 : δ ≤ (J.M - x i (Sum.inl g0)) / 2 :=
        min_le_left _ _
      have h2 := hx_lt i (Sum.inl g0)
      linarith
    have hvalδ : MaximumTheorem.val p (x i)
        + p (Sum.inl g0) * δ ≤ jointLeafWealth J p z i := by
      have h1 : δ ≤ (jointLeafWealth J p z i
            - MaximumTheorem.val p (x i))
          / (p (Sum.inl g0) + 1) := min_le_right _ _
      have hp_nonneg := hp.1 (Sum.inl g0)
      have hden : (0 : ℝ) < p (Sum.inl g0) + 1 := by linarith
      have h2 : p (Sum.inl g0) * δ
          ≤ p (Sum.inl g0)
            * ((jointLeafWealth J p z i
                - MaximumTheorem.val p (x i))
              / (p (Sum.inl g0) + 1)) :=
        mul_le_mul_of_nonneg_left h1 hp_nonneg
      have h3 : p (Sum.inl g0)
            * ((jointLeafWealth J p z i
                - MaximumTheorem.val p (x i))
              / (p (Sum.inl g0) + 1))
          ≤ jointLeafWealth J p z i
            - MaximumTheorem.val p (x i) := by
        rw [← mul_div_assoc, div_le_iff₀ hden]
        nlinarith [hlt, hp_nonneg]
      linarith
    exact hbump_contra i (Sum.inl g0) hδ hxδ hvalδ
      (fun k h => by simp at h)
      (fun d k h => by simp at h)
  have hterm_zero : ∀ s, p s * jointLeafExcess J x z s = 0 := by
    have hsum : (∑ s, p s * jointLeafExcess J x z s) = 0 := by
      rw [jointLeafExcess_walras]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hexhaust i]
      ring
    intro s
    exact (Finset.sum_eq_zero_iff_of_nonpos
      (fun s _ => mul_nonpos_of_nonneg_of_nonpos
        (hp.1 s) (hexcess s))).mp hsum s (Finset.mem_univ s)
  have hexcess_zero_of_pos : ∀ s, 0 < p s ->
      jointLeafExcess J x z s = 0 := by
    intro s hs
    have h := hterm_zero s
    rcases mul_eq_zero.mp h with hp0 | he
    · exact absurd hp0 hs.ne'
    · exact he
  have hroot_exact : ∀ g,
      (∑ i, x i (Sum.inl g)) + ∑ k, (z k).2.2.1 g
        = ∑ i, J.E.omegaRoot i g := by
    intro g
    have h := hexcess_zero_of_pos (Sum.inl g) (hprice_root g)
    rw [jointLeafExcess_root] at h
    linarith
  have hmid_exact : ∀ d g,
      (∑ i, x i (Sum.inr (Sum.inl (d, g))))
        + ∑ k, (z k).2.2.2.1 d g
        = ∑ i, J.E.omegaMid i d g := by
    intro d g
    have h := hexcess_zero_of_pos (Sum.inr (Sum.inl (d, g)))
      (hprice_mid d g)
    rw [jointLeafExcess_mid] at h
    linarith
  have hleaf_exact : ∀ d e g,
      (∑ i, x i (Sum.inr (Sum.inr (Sum.inl ((d, e), g)))))
        = ∑ i, J.E.endowLeaf i d e g := by
    intro d e g
    have h := hexcess_zero_of_pos
      (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))
      (hprice_leaf d e g)
    rw [jointLeafExcess_leaf] at h
    linarith
  have hleaf_value_pos : ∀ i,
      0 < leafValue (leafPrices p) (J.E.endowLeaf i) :=
    fun i => leafValue_pos_of_pos (leafPrices p)
      (J.E.endowLeaf i)
      (fun d e g => hprice_leaf d e g)
      (fun d e g => J.hendowLeaf_pos i d e g)
  have hstrip0_exact_of_pos : ∀ k,
      0 < p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))) ->
      (∑ i, x i (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))) = 1 := by
    intro k hk
    have h := hexcess_zero_of_pos
      (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))) hk
    rw [jointLeafExcess_strip0] at h
    linarith
  have hstrip1_exact_of_pos : ∀ d k,
      0 < p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k))))) ->
      (∑ i, x i (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))) = 1 := by
    intro d k hk
    have h := hexcess_zero_of_pos
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k))))) hk
    rw [jointLeafExcess_strip1] at h
    linarith
  have hunboxed : ∀ i (x' : CommodityLeaf G D L K -> ℝ),
      (∀ s, 0 ≤ x' s) ->
      MaximumTheorem.val p x' ≤ jointLeafWealth J p z i ->
      J.E.U i (planLeafWithDividends
          (sectorOutMid z) (sectorOutLeaf z) x')
        ≤ J.E.U i (planLeafWithDividends
            (sectorOutMid z) (sectorOutLeaf z) (x i)) := by
    intro i x' hx'_nonneg hx'_val
    by_contra hnot
    have hbetter : J.E.U i (planLeafWithDividends
          (sectorOutMid z) (sectorOutLeaf z) (x i))
        < J.E.U i (planLeafWithDividends
            (sectorOutMid z) (sectorOutLeaf z) x') :=
      lt_of_not_ge hnot
    set m := Finset.min'
      (Finset.univ.image fun s => J.M - x i s)
      (by
        refine Finset.Nonempty.image ?_ _
        exact ⟨Classical.arbitrary (CommodityLeaf G D L K),
          Finset.mem_univ _⟩) with hm_def
    have hm_pos : 0 < m := by
      have hmem := Finset.min'_mem
        (Finset.univ.image fun s => J.M - x i s)
        (by
          refine Finset.Nonempty.image ?_ _
          exact ⟨Classical.arbitrary (CommodityLeaf G D L K),
            Finset.mem_univ _⟩)
      rw [← hm_def] at hmem
      obtain ⟨s, _hs, hms⟩ := Finset.mem_image.mp hmem
      rw [← hms]
      have h := hx_lt i s
      linarith
    have hm_le : ∀ s, m ≤ J.M - x i s := by
      intro s
      refine Finset.min'_le _ _ ?_
      exact Finset.mem_image_of_mem _ (Finset.mem_univ s)
    set Dd := ∑ s, |x' s - x i s| with hDd_def
    have hDd_nonneg : 0 ≤ Dd :=
      Finset.sum_nonneg fun s _ => abs_nonneg _
    set t := min (1 / 2) (m / (Dd + 1)) with ht_def
    have ht_pos : 0 < t :=
      lt_min (by norm_num)
        (div_pos hm_pos (by linarith))
    have ht_lt_one : t < 1 := by
      have h : t ≤ 1 / 2 := min_le_left _ _
      linarith
    have hsegment_le : ∀ s,
        (1 - t) * x i s + t * x' s ≤ J.M := by
      intro s
      have hdiff_le : |x' s - x i s| ≤ Dd :=
        Finset.single_le_sum
          (f := fun s => |x' s - x i s|)
          (fun s _ => abs_nonneg _) (Finset.mem_univ s)
      have ht_le : t ≤ m / (Dd + 1) := min_le_right _ _
      have hprod : t * (x' s - x i s) ≤ m := by
        have h1 : t * (x' s - x i s)
            ≤ t * |x' s - x i s| :=
          mul_le_mul_of_nonneg_left (le_abs_self _)
            ht_pos.le
        have h2 : t * |x' s - x i s|
            ≤ (m / (Dd + 1)) * Dd :=
          mul_le_mul ht_le hdiff_le (abs_nonneg _)
            (by
              refine div_nonneg hm_pos.le ?_
              linarith)
        have h3 : (m / (Dd + 1)) * Dd ≤ m := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith :
            (0 : ℝ) < Dd + 1)]
          nlinarith [hm_pos, hDd_nonneg]
        linarith
      have hgap := hm_le s
      have heq : (1 - t) * x i s + t * x' s
          = x i s + t * (x' s - x i s) := by ring
      rw [heq]
      linarith
    have hsegment_mem :
        ((1 - t) • x i + t • x')
          ∈ budgetLeafBox J.M p
              (jointLeafWealth J p z i) := by
      refine ⟨fun s => ⟨?_, ?_⟩, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg
          (mul_nonneg (by linarith) (hx_nonneg i s))
          (mul_nonneg ht_pos.le (hx'_nonneg s))
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact hsegment_le s
      · rw [MaximumTheorem.val_lin]
        have h1 := mul_le_mul_of_nonneg_left (hx_val_le i)
          (by linarith : (0 : ℝ) ≤ 1 - t)
        have h2 := mul_le_mul_of_nonneg_left hx'_val
          ht_pos.le
        linarith
    have hopt := (hhouse i).2.2 _ hsegment_mem
    have hconcave := (utilityLeafWithDividends_concave J.E i
      (sectorOutMid z) (sectorOutLeaf z)).2
      (x := x i) (y := x') (Set.mem_univ _) (Set.mem_univ _)
      (by linarith : (0 : ℝ) ≤ 1 - t) ht_pos.le (by ring)
    simp only [smul_eq_mul] at hconcave
    have hgain : 0 < t * (J.E.U i (planLeafWithDividends
          (sectorOutMid z) (sectorOutLeaf z) x')
        - J.E.U i (planLeafWithDividends
            (sectorOutMid z) (sectorOutLeaf z) (x i))) :=
      mul_pos ht_pos (sub_pos.mpr hbetter)
    linarith
  have hstrip0_le : ∀ k,
      p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
        ≤ ∑ d, ∑ g, midPricesLeaf p d g
            * sectorOutMid z k d g := by
    intro k
    by_cases hp0 :
        p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))) = 0
    · rw [hp0]
      exact Finset.sum_nonneg fun d _ =>
        Finset.sum_nonneg fun g _ =>
          mul_nonneg (hprice_mid d g).le (houtMid k d g)
    · have hppos :
          0 < p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))) :=
        lt_of_le_of_ne (hp.1 _) (Ne.symm hp0)
      have hagg := hstrip0_exact_of_pos k hppos
      have hex : ∃ i,
          0 < x i (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))) := by
        by_contra hnone
        push Not at hnone
        have hsum_le : (∑ i, x i
            (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))) ≤ 0 :=
          Finset.sum_nonpos fun i _ => hnone i
        rw [hagg] at hsum_le
        linarith
      obtain ⟨i, hi⟩ := hex
      exact strip0_price_le_dividend_value J.E i p (x i)
        (sectorOutMid z) (sectorOutLeaf z) houtMid
        (hx_nonneg i)
        (fun x' hx' hval => hunboxed i x' hx'
          (by rw [hexhaust i] at hval; exact hval))
        hprice_root k hi
  have hstrip1_le : ∀ d k,
      p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
        ≤ ∑ e, ∑ g, (leafPrices p) d e g
            * sectorOutLeaf z k d e g := by
    intro d k
    by_cases hp0 :
        p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k))))) = 0
    · rw [hp0]
      exact Finset.sum_nonneg fun e _ =>
        Finset.sum_nonneg fun g _ =>
          mul_nonneg (hprice_leaf d e g).le (houtLeaf k d e g)
    · have hppos :
          0 < p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k))))) :=
        lt_of_le_of_ne (hp.1 _) (Ne.symm hp0)
      have hagg := hstrip1_exact_of_pos d k hppos
      have hex : ∃ i, 0 < x i
          (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k))))) := by
        by_contra hnone
        push Not at hnone
        have hsum_le : (∑ i, x i
            (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k))))))
            ≤ 0 :=
          Finset.sum_nonpos fun i _ => hnone i
        rw [hagg] at hsum_le
        linarith
      obtain ⟨i, hi⟩ := hex
      exact strip1_price_le_dividend_value J.E i p (x i)
        (sectorOutMid z) (sectorOutLeaf z) houtLeaf
        (hx_nonneg i)
        (fun x' hx' hval => hunboxed i x' hx'
          (by rw [hexhaust i] at hval; exact hval))
        hprice_root d k hi
  have htheta_le_one : ∀ i k, J.E.theta i k ≤ 1 := by
    intro i k
    have h := Finset.single_le_sum
      (f := fun j => J.E.theta j k)
      (fun j _ => (J.E.theta_pos j k).le) (Finset.mem_univ i)
    rw [J.E.theta_sum k] at h
    exact h
  have hrealloc_lt : ∀ i s, jointLeafReallocate J p x i s < J.M := by
    intro i s
    cases s with
    | inl g => exact hx_lt i (Sum.inl g)
    | inr s =>
        cases s with
        | inl dg =>
            obtain ⟨d, g⟩ := dg
            exact hx_lt i (Sum.inr (Sum.inl (d, g)))
        | inr s =>
            cases s with
            | inl deg =>
                obtain ⟨⟨d, e⟩, g⟩ := deg
                exact hx_lt i
                  (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))
            | inr s =>
                cases s with
                | inl k =>
                    show (if p (Sum.inr (Sum.inr
                            (Sum.inr (Sum.inl k)))) = 0
                        then J.E.theta i k
                        else x i (Sum.inr (Sum.inr
                            (Sum.inr (Sum.inl k))))) < J.M
                    split_ifs
                    · have h1 := htheta_le_one i k
                      have h2 := hM.2.2.2
                      linarith
                    · exact hx_lt i
                        (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
                | inr dk =>
                    obtain ⟨d, k⟩ := dk
                    show (if p (Sum.inr (Sum.inr
                            (Sum.inr (Sum.inr (d, k))))) = 0
                        then J.E.theta i k
                        else x i (Sum.inr (Sum.inr
                            (Sum.inr (Sum.inr (d, k)))))) < J.M
                    split_ifs
                    · have h1 := htheta_le_one i k
                      have h2 := hM.2.2.2
                      linarith
                    · exact hx_lt i
                        (Sum.inr (Sum.inr
                          (Sum.inr (Sum.inr (d, k)))))
  have hrealloc_val : ∀ i,
      MaximumTheorem.val p (jointLeafReallocate J p x i)
        = jointLeafWealth J p z i := by
    intro i
    have hval_eq : MaximumTheorem.val p
          (jointLeafReallocate J p x i)
        = MaximumTheorem.val p (x i) := by
      unfold MaximumTheorem.val
      refine Finset.sum_congr rfl fun s _ => ?_
      cases s with
      | inl g => rfl
      | inr s =>
          cases s with
          | inl dg =>
              obtain ⟨d, g⟩ := dg
              rfl
          | inr s =>
              cases s with
              | inl deg =>
                  obtain ⟨⟨d, e⟩, g⟩ := deg
                  rfl
              | inr s =>
                  cases s with
                  | inl k =>
                      show p (Sum.inr (Sum.inr
                            (Sum.inr (Sum.inl k))))
                          * (if p (Sum.inr (Sum.inr
                                (Sum.inr (Sum.inl k)))) = 0
                              then J.E.theta i k
                              else x i (Sum.inr (Sum.inr
                                (Sum.inr (Sum.inl k)))))
                        = p (Sum.inr (Sum.inr
                            (Sum.inr (Sum.inl k))))
                          * x i (Sum.inr (Sum.inr
                              (Sum.inr (Sum.inl k))))
                      split_ifs with h
                      · rw [h]
                        ring
                      · rfl
                  | inr dk =>
                      obtain ⟨d, k⟩ := dk
                      show p (Sum.inr (Sum.inr
                            (Sum.inr (Sum.inr (d, k)))))
                          * (if p (Sum.inr (Sum.inr
                                (Sum.inr (Sum.inr (d, k))))) = 0
                              then J.E.theta i k
                              else x i (Sum.inr (Sum.inr
                                (Sum.inr (Sum.inr (d, k))))))
                        = p (Sum.inr (Sum.inr
                            (Sum.inr (Sum.inr (d, k)))))
                          * x i (Sum.inr (Sum.inr
                              (Sum.inr (Sum.inr (d, k)))))
                      split_ifs with h
                      · rw [h]
                        ring
                      · rfl
    rw [hval_eq]
    exact hexhaust i
  have hrealloc_plan : ∀ i,
      planLeafWithDividends (sectorOutMid z)
          (sectorOutLeaf z) (jointLeafReallocate J p x i)
        = planLeafWithDividends (sectorOutMid z)
            (sectorOutLeaf z) (x i) := by
    intro i
    funext n g
    cases n with
    | inl _u => rfl
    | inr n =>
        cases n with
        | inl d =>
            show jointLeafReallocate J p x i
                  (Sum.inr (Sum.inl (d, g)))
                + ∑ k, jointLeafReallocate J p x i
                    (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
                    * sectorOutMid z k d g
              = x i (Sum.inr (Sum.inl (d, g)))
                + ∑ k, x i (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
                    * sectorOutMid z k d g
            congr 1
            refine Finset.sum_congr rfl fun k _ => ?_
            show (if p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))) = 0
                  then J.E.theta i k
                  else x i (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))
                * sectorOutMid z k d g
              = x i (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
                * sectorOutMid z k d g
            split_ifs with h
            · have hout : sectorOutMid z k d g = 0 := by
                rcases hdich0 k with hpos | hzero
                · rw [h] at hpos
                  exact absurd hpos (lt_irrefl 0)
                · exact hzero d g
              rw [hout]
              ring
            · rfl
        | inr de =>
            obtain ⟨d, e⟩ := de
            show jointLeafReallocate J p x i
                  (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))
                + ∑ k, jointLeafReallocate J p x i
                    (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
                    * sectorOutLeaf z k d e g
              = x i (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))
                + ∑ k, x i (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
                    * sectorOutLeaf z k d e g
            congr 1
            refine Finset.sum_congr rfl fun k _ => ?_
            show (if p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
                  = 0 then J.E.theta i k
                  else x i (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k))))))
                * sectorOutLeaf z k d e g
              = x i (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
                * sectorOutLeaf z k d e g
            split_ifs with h
            · have hout : sectorOutLeaf z k d e g = 0 := by
                rcases hdich1 d k with hpos | hzero
                · rw [h] at hpos
                  exact absurd hpos (lt_irrefl 0)
                · exact hzero e g
              rw [hout]
              ring
            · rfl
  have hrealloc_unboxed : ∀ i
      (x' : CommodityLeaf G D L K -> ℝ),
      (∀ s, 0 ≤ x' s) ->
      MaximumTheorem.val p x' ≤ jointLeafWealth J p z i ->
      J.E.U i (planLeafWithDividends
          (sectorOutMid z) (sectorOutLeaf z) x')
        ≤ J.E.U i (planLeafWithDividends
            (sectorOutMid z) (sectorOutLeaf z)
            (jointLeafReallocate J p x i)) := by
    intro i x' hx'_nonneg hx'_val
    rw [hrealloc_plan i]
    exact hunboxed i x' hx'_nonneg hx'_val
  have hrealloc_strip0 : ∀ k,
      (∑ i, jointLeafReallocate J p x i
        (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))) = 1 := by
    intro k
    by_cases hp0 : p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))) = 0
    · have hterm : ∀ i, jointLeafReallocate J p x i
          (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))) = J.E.theta i k := by
        intro i
        show (if p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))) = 0
            then J.E.theta i k
            else x i (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))
          = J.E.theta i k
        rw [ite_eq_left hp0]
      rw [Finset.sum_congr rfl (fun i _ => hterm i)]
      exact J.E.theta_sum k
    · have hterm : ∀ i, jointLeafReallocate J p x i
          (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
          = x i (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))) := by
        intro i
        show (if p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))) = 0
            then J.E.theta i k
            else x i (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))
          = x i (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
        rw [ite_eq_right hp0]
      rw [Finset.sum_congr rfl (fun i _ => hterm i)]
      exact hstrip0_exact_of_pos k
        (lt_of_le_of_ne (hp.1 _) (Ne.symm hp0))
  have hrealloc_strip1 : ∀ d k,
      (∑ i, jointLeafReallocate J p x i
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))) = 1 := by
    intro d k
    by_cases hp0 : p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k))))) = 0
    · have hterm : ∀ i, jointLeafReallocate J p x i
          (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
          = J.E.theta i k := by
        intro i
        show (if p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k))))) = 0
            then J.E.theta i k
            else x i (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k))))))
          = J.E.theta i k
        rw [ite_eq_left hp0]
      rw [Finset.sum_congr rfl (fun i _ => hterm i)]
      exact J.E.theta_sum k
    · have hterm : ∀ i, jointLeafReallocate J p x i
          (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
          = x i (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k))))) := by
        intro i
        show (if p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k))))) = 0
            then J.E.theta i k
            else x i (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k))))))
          = x i (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
        rw [ite_eq_right hp0]
      rw [Finset.sum_congr rfl (fun i _ => hterm i)]
      exact hstrip1_exact_of_pos d k
        (lt_of_le_of_ne (hp.1 _) (Ne.symm hp0))
  have hrealloc_excess_zero : ∀ s,
      jointLeafExcess J (jointLeafReallocate J p x) z s = 0 := by
    intro s
    cases s with
    | inl g =>
        rw [jointLeafExcess_root]
        have hagg : (∑ i, jointLeafReallocate J p x i
              (Sum.inl g)) = ∑ i, x i (Sum.inl g) :=
          Finset.sum_congr rfl fun i _ => rfl
        rw [hagg]
        have h := hroot_exact g
        linarith
    | inr s =>
        cases s with
        | inl dg =>
            obtain ⟨d, g⟩ := dg
            rw [jointLeafExcess_mid]
            have hagg : (∑ i, jointLeafReallocate J p x i
                  (Sum.inr (Sum.inl (d, g))))
                = ∑ i, x i (Sum.inr (Sum.inl (d, g))) :=
              Finset.sum_congr rfl fun i _ => rfl
            rw [hagg]
            have h := hmid_exact d g
            linarith
        | inr s =>
            cases s with
            | inl deg =>
                obtain ⟨⟨d, e⟩, g⟩ := deg
                rw [jointLeafExcess_leaf]
                have hagg : (∑ i, jointLeafReallocate J p x i
                      (Sum.inr (Sum.inr (Sum.inl ((d, e), g)))))
                    = ∑ i, x i
                      (Sum.inr (Sum.inr (Sum.inl ((d, e), g)))) :=
                  Finset.sum_congr rfl fun i _ => rfl
                rw [hagg]
                have h := hleaf_exact d e g
                linarith
            | inr s =>
                cases s with
                | inl k =>
                    rw [jointLeafExcess_strip0,
                      hrealloc_strip0 k]
                    ring
                | inr dk =>
                    obtain ⟨d, k⟩ := dk
                    rw [jointLeafExcess_strip1,
                      hrealloc_strip1 d k]
                    ring
  have hrealloc_agg_mid : ∀ d g,
      (∑ i, planLeafWithDividends
          (sectorOutMid z) (sectorOutLeaf z)
          (jointLeafReallocate J p x i)
          (Sum.inr (Sum.inl d)) g)
        = ((∑ i, J.E.omegaMid i d g)
            - ∑ k, (z k).2.2.2.1 d g)
          + ∑ k, sectorOutMid z k d g := by
    intro d g
    have hplan : (∑ i, planLeafWithDividends
          (sectorOutMid z) (sectorOutLeaf z)
          (jointLeafReallocate J p x i)
          (Sum.inr (Sum.inl d)) g)
        = (∑ i, jointLeafReallocate J p x i
              (Sum.inr (Sum.inl (d, g))))
          + ∑ k, (∑ i, jointLeafReallocate J p x i
              (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))
            * sectorOutMid z k d g := by
      have h0 : (∑ i, planLeafWithDividends
            (sectorOutMid z) (sectorOutLeaf z)
            (jointLeafReallocate J p x i)
            (Sum.inr (Sum.inl d)) g)
          = ∑ i, (jointLeafReallocate J p x i
                (Sum.inr (Sum.inl (d, g)))
              + ∑ k, jointLeafReallocate J p x i
                  (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
                * sectorOutMid z k d g) :=
        Finset.sum_congr rfl fun i _ => rfl
      rw [h0, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact (Finset.sum_mul _ _ _).symm
    rw [hplan]
    have hagg : (∑ i, jointLeafReallocate J p x i
          (Sum.inr (Sum.inl (d, g))))
        = ∑ i, x i (Sum.inr (Sum.inl (d, g))) :=
      Finset.sum_congr rfl fun i _ => rfl
    rw [hagg]
    have hstrip : (∑ k, (∑ i, jointLeafReallocate J p x i
          (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))
        * sectorOutMid z k d g)
        = ∑ k, sectorOutMid z k d g := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hrealloc_strip0 k]
      ring
    rw [hstrip]
    have h := hmid_exact d g
    linarith
  have hrealloc_agg_leaf : ∀ d e g,
      (∑ i, planLeafWithDividends
          (sectorOutMid z) (sectorOutLeaf z)
          (jointLeafReallocate J p x i)
          (Sum.inr (Sum.inr (d, e))) g)
        = (∑ i, J.E.endowLeaf i d e g)
          + ∑ k, sectorOutLeaf z k d e g := by
    intro d e g
    have hplan : (∑ i, planLeafWithDividends
          (sectorOutMid z) (sectorOutLeaf z)
          (jointLeafReallocate J p x i)
          (Sum.inr (Sum.inr (d, e))) g)
        = (∑ i, jointLeafReallocate J p x i
              (Sum.inr (Sum.inr (Sum.inl ((d, e), g)))))
          + ∑ k, (∑ i, jointLeafReallocate J p x i
              (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k))))))
            * sectorOutLeaf z k d e g := by
      have h0 : (∑ i, planLeafWithDividends
            (sectorOutMid z) (sectorOutLeaf z)
            (jointLeafReallocate J p x i)
            (Sum.inr (Sum.inr (d, e))) g)
          = ∑ i, (jointLeafReallocate J p x i
                (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))
              + ∑ k, jointLeafReallocate J p x i
                  (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
                * sectorOutLeaf z k d e g) :=
        Finset.sum_congr rfl fun i _ => rfl
      rw [h0, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact (Finset.sum_mul _ _ _).symm
    rw [hplan]
    have hstrip : (∑ k, (∑ i, jointLeafReallocate J p x i
          (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k))))))
        * sectorOutLeaf z k d e g)
        = ∑ k, sectorOutLeaf z k d e g := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hrealloc_strip1 d k]
      ring
    rw [hstrip]
    have hleafsum : (∑ i, jointLeafReallocate J p x i
          (Sum.inr (Sum.inr (Sum.inl ((d, e), g)))))
        = ∑ i, J.E.endowLeaf i d e g := hleaf_exact d e g
    rw [hleafsum]
  have hinvestment_req : ∀ k,
      (∀ g, (z k).2.2.1 g
        = reqRoot J.S.Δ (fun _ => J.S.stockRoot k)
            (fun _ => (z k).1) k g)
      ∧ ∀ d g, (z k).2.2.2.1 d g
          = reqMid J.S.Δ (fun _ => (z k).1)
              (fun _ => (z k).2.1) k d g := by
    intro k
    exact joint_sector_investment_eq_req J.S k
      (rootPricesLeaf p) (midPricesLeaf p) (leafPrices p)
      (hsector k).1 (hsector k).2.1
      (fun g => hprice_root g) (fun d g => hprice_mid d g)
  exact ⟨hx_lt, hprice_root, hprice_mid, hprice_leaf,
    hdich0, hdich1, hstrip0_le, hstrip1_le,
    hexhaust, hunboxed, hroot_exact, hmid_exact,
    hleaf_exact, hleaf_value_pos,
    hstrip0_exact_of_pos, hstrip1_exact_of_pos,
    hrealloc_lt, hrealloc_val, hrealloc_plan,
    hrealloc_unboxed, hrealloc_excess_zero,
    hrealloc_agg_mid, hrealloc_agg_leaf, hinvestment_req⟩



/-- R9 headline, PROVED as stated under `jointLeafBoxLarge`
and PARTIAL as a full joint equilibrium. Composing
`jointLeaf_excess_demand_equilibrium_exists` and
`jointLeaf_upgrade_of_boxLarge` by name: enlarged simplex
prices with endogenous leaf price coordinates, capped
feasible sector tuples maximising sector profit at
extracted root, intermediate and leaf prices with
nonnegative profit and investment equal to required
minima, boxed household bundles with strictly positive
joint leaf wealth, strictly nonbinding box, budget
exhaustion and unboxed optimality, exact Walras identity,
free disposal excess demand, positive root, intermediate
and leaf goods prices, strip dichotomy, strip prices at
most dividend value, exact root, intermediate and leaf
goods clearing, positive leaf endowment value, and the
reallocated allocation strictly inside the box with same
plan and value, budget exhaustion, unboxed optimality,
exact clearing of every enlarged commodity and exact
aggregate plan consumption. Sector output feeds dividends
and clearing at the same fixed point, investment is
charged once to initial owners, output is paid in kind
once, and leaf endowment is charged once in wealth at
derived leaf prices. Cap affordability and
`jointLeafBoxLarge` are strong named hypotheses, the
sector cap may bind, strip price equality is OPEN, and
sector profit receiver is NOWHERE. -/
theorem jointLeaf_boxLarge_equilibrium_exists [DecidableEq L]
    (J : JointLeafEconomy I K D L G)
    (hM : jointLeafBoxLarge J) :
    ∃ (p : CommodityLeaf G D L K -> ℝ)
      (z : K -> TreeTuple D L G)
      (x : I -> CommodityLeaf G D L K -> ℝ),
      p ∈ GEOverlap.priceSimplex (CommodityLeaf G D L K) ∧
      (∀ k, z k ∈ treeTupleSet J.S k ∧
        (∀ z' : TreeTuple D L G,
          z' ∈ treeTupleSet J.S k ->
          sectorProfit (rootPricesLeaf p) (midPricesLeaf p)
              (leafPrices p) z'
            ≤ sectorProfit (rootPricesLeaf p)
                (midPricesLeaf p) (leafPrices p) (z k)) ∧
        0 ≤ sectorProfit (rootPricesLeaf p) (midPricesLeaf p)
            (leafPrices p) (z k)) ∧
      (∀ i, 0 < jointLeafWealth J p z i ∧
        x i ∈ budgetLeafBox J.M p (jointLeafWealth J p z i) ∧
        ∀ x' : CommodityLeaf G D L K -> ℝ,
          x' ∈ budgetLeafBox J.M p
              (jointLeafWealth J p z i) ->
          J.E.U i (planLeafWithDividends
              (sectorOutMid z) (sectorOutLeaf z) x')
            ≤ J.E.U i (planLeafWithDividends
                (sectorOutMid z) (sectorOutLeaf z)
                (x i))) ∧
      (∀ s, jointLeafExcess J x z s ≤ 0) ∧
      ((∑ s, p s * jointLeafExcess J x z s)
          = ∑ i, (MaximumTheorem.val p (x i)
              - jointLeafWealth J p z i)
        ∧ (∑ s, p s * jointLeafExcess J x z s) ≤ 0) ∧
      (∀ i s, x i s < J.M) ∧
      (∀ g, 0 < p (Sum.inl g)) ∧
      (∀ d g, 0 < p (Sum.inr (Sum.inl (d, g)))) ∧
      (∀ d e g,
        0 < p (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))) ∧
      (∀ k, 0 < p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
        ∨ ∀ d g, sectorOutMid z k d g = 0) ∧
      (∀ d k,
        0 < p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
        ∨ ∀ e g, sectorOutLeaf z k d e g = 0) ∧
      (∀ k, p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
        ≤ ∑ d, ∑ g, midPricesLeaf p d g
            * sectorOutMid z k d g) ∧
      (∀ d k, p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
        ≤ ∑ e, ∑ g, (leafPrices p) d e g
            * sectorOutLeaf z k d e g) ∧
      (∀ i, MaximumTheorem.val p (x i)
        = jointLeafWealth J p z i) ∧
      (∀ i (x' : CommodityLeaf G D L K -> ℝ),
        (∀ s, 0 ≤ x' s) ->
        MaximumTheorem.val p x' ≤ jointLeafWealth J p z i ->
        J.E.U i (planLeafWithDividends
            (sectorOutMid z) (sectorOutLeaf z) x')
          ≤ J.E.U i (planLeafWithDividends
              (sectorOutMid z) (sectorOutLeaf z) (x i))) ∧
      (∀ g, (∑ i, x i (Sum.inl g)) + ∑ k, (z k).2.2.1 g
        = ∑ i, J.E.omegaRoot i g) ∧
      (∀ d g, (∑ i, x i (Sum.inr (Sum.inl (d, g))))
          + ∑ k, (z k).2.2.2.1 d g
        = ∑ i, J.E.omegaMid i d g) ∧
      (∀ d e g, (∑ i, x i
            (Sum.inr (Sum.inr (Sum.inl ((d, e), g)))))
        = ∑ i, J.E.endowLeaf i d e g) ∧
      (∀ i, 0 < leafValue (leafPrices p) (J.E.endowLeaf i)) ∧
      (∀ i s, jointLeafReallocate J p x i s < J.M) ∧
      (∀ i, MaximumTheorem.val p (jointLeafReallocate J p x i)
        = jointLeafWealth J p z i) ∧
      (∀ i, planLeafWithDividends
          (sectorOutMid z) (sectorOutLeaf z)
          (jointLeafReallocate J p x i)
        = planLeafWithDividends
            (sectorOutMid z) (sectorOutLeaf z) (x i)) ∧
      (∀ s, jointLeafExcess J (jointLeafReallocate J p x) z s
        = 0) ∧
      (∀ d g, (∑ i, planLeafWithDividends
            (sectorOutMid z) (sectorOutLeaf z)
            (jointLeafReallocate J p x i)
            (Sum.inr (Sum.inl d)) g)
        = ((∑ i, J.E.omegaMid i d g)
            - ∑ k, (z k).2.2.2.1 d g)
          + ∑ k, sectorOutMid z k d g) ∧
      (∀ d e g, (∑ i, planLeafWithDividends
            (sectorOutMid z) (sectorOutLeaf z)
            (jointLeafReallocate J p x i)
            (Sum.inr (Sum.inr (d, e))) g)
        = (∑ i, J.E.endowLeaf i d e g)
          + ∑ k, sectorOutLeaf z k d e g) ∧
      (∀ k, (∀ g, (z k).2.2.1 g
          = reqRoot J.S.Δ (fun _ => J.S.stockRoot k)
              (fun _ => (z k).1) k g)
        ∧ ∀ d g, (z k).2.2.2.1 d g
            = reqMid J.S.Δ (fun _ => (z k).1)
                (fun _ => (z k).2.1) k d g) := by
  obtain ⟨p, z, x, hp, hsector, hhouse, hexcess, hwal,
    _hroot, _hmid, _hleaf, _hstrip0, _hstrip1,
    _haggMid, _haggLeaf⟩ :=
    jointLeaf_excess_demand_equilibrium_exists J
  obtain ⟨hx_lt, hprice_root, hprice_mid, hprice_leaf,
    hdich0, hdich1, hstrip0_le, hstrip1_le,
    hexhaust, hunboxed, hroot_exact, hmid_exact,
    hleaf_exact, hleaf_value_pos,
    _hstrip0_pos, _hstrip1_pos, hrealloc_lt, hrealloc_val,
    hrealloc_plan, _hrealloc_unboxed, hrealloc_excess,
    hrealloc_agg_mid, hrealloc_agg_leaf,
    hinvestment_req⟩ :=
    jointLeaf_upgrade_of_boxLarge J hM hp hsector hhouse
      hexcess
  exact ⟨p, z, x, hp, hsector, hhouse, hexcess, hwal,
    hx_lt, hprice_root, hprice_mid, hprice_leaf,
    hdich0, hdich1, hstrip0_le, hstrip1_le,
    hexhaust, hunboxed, hroot_exact, hmid_exact,
    hleaf_exact, hleaf_value_pos, hrealloc_lt,
    hrealloc_val, hrealloc_plan, hrealloc_excess,
    hrealloc_agg_mid, hrealloc_agg_leaf, hinvestment_req⟩

/-- Conditional uncapped sector choice at the joint leaf
equilibrium, PROVED as stated under `jointLeafBoxLarge`
and PARTIAL as a full joint equilibrium. Composing
`jointLeaf_boxLarge_equilibrium_exists` by name: under
`sectorCapLarge` at the derived root, intermediate and
leaf prices, the equilibrium sector tuple itself is
strictly below the cap and maximises profit over every
uncapped feasible tuple, composing
`sectorProfit_le_bound_sub_root`,
`sectorProfit_le_bound_sub_mid` and
`sector_uncapped_of_capSlack` by name, and an uncapped
maximiser strictly below the cap exists composing
`sector_capLarge_best_response` by name, which composes
`sector_best_response`. Under strict cap slack at the
equilibrium tuples alone, the same uncapped conclusion
for the equilibrium tuple holds. Cap largeness and slack
at equilibrium prices are not derived. -/
theorem jointLeaf_boxLarge_capLarge_uncapped [DecidableEq L]
    (J : JointLeafEconomy I K D L G)
    (hM : jointLeafBoxLarge J) :
    ∃ (p : CommodityLeaf G D L K -> ℝ)
      (z : K -> TreeTuple D L G)
      (x : I -> CommodityLeaf G D L K -> ℝ),
      p ∈ GEOverlap.priceSimplex (CommodityLeaf G D L K) ∧
      (∀ k, z k ∈ treeTupleSet J.S k ∧
        ∀ z' : TreeTuple D L G,
          z' ∈ treeTupleSet J.S k ->
          sectorProfit (rootPricesLeaf p) (midPricesLeaf p)
              (leafPrices p) z'
            ≤ sectorProfit (rootPricesLeaf p)
                (midPricesLeaf p) (leafPrices p) (z k)) ∧
      (∀ g, 0 < p (Sum.inl g)) ∧
      (∀ d g, 0 < p (Sum.inr (Sum.inl (d, g)))) ∧
      (∀ d e g,
        0 < p (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))) ∧
      (∀ g, (∑ i, x i (Sum.inl g)) + ∑ k, (z k).2.2.1 g
        = ∑ i, J.E.omegaRoot i g) ∧
      (∀ d g, (∑ i, x i (Sum.inr (Sum.inl (d, g))))
          + ∑ k, (z k).2.2.2.1 d g
        = ∑ i, J.E.omegaMid i d g) ∧
      (∀ d e g, (∑ i, x i
            (Sum.inr (Sum.inr (Sum.inl ((d, e), g)))))
        = ∑ i, J.E.endowLeaf i d e g) ∧
      ((∀ k, sectorCapLarge J.S k (rootPricesLeaf p)
            (midPricesLeaf p) (leafPrices p)) ->
        (∀ k, (∀ g, (z k).2.2.1 g < J.S.cap k g)
            ∧ (∀ d g, (z k).2.2.2.1 d g < J.S.cap k g)
            ∧ ∀ w : TreeTuple D L G, treeFeasible J.S k w ->
              sectorProfit (rootPricesLeaf p)
                  (midPricesLeaf p) (leafPrices p) w
                ≤ sectorProfit (rootPricesLeaf p)
                    (midPricesLeaf p) (leafPrices p) (z k))
        ∧ ∀ k, ∃ w : TreeTuple D L G,
            w ∈ treeTupleSet J.S k ∧
            (∀ w' : TreeTuple D L G, treeFeasible J.S k w' ->
              sectorProfit (rootPricesLeaf p)
                  (midPricesLeaf p) (leafPrices p) w'
                ≤ sectorProfit (rootPricesLeaf p)
                    (midPricesLeaf p) (leafPrices p) w) ∧
            0 ≤ sectorProfit (rootPricesLeaf p)
                (midPricesLeaf p) (leafPrices p) w ∧
            (∀ g, w.2.2.1 g < J.S.cap k g) ∧
            (∀ d g, w.2.2.2.1 d g < J.S.cap k g)) ∧
      (((∀ k g, (z k).2.2.1 g < J.S.cap k g)
          ∧ (∀ k d g, (z k).2.2.2.1 d g < J.S.cap k g)) ->
        ∀ k, ∀ w : TreeTuple D L G, treeFeasible J.S k w ->
          sectorProfit (rootPricesLeaf p) (midPricesLeaf p)
              (leafPrices p) w
            ≤ sectorProfit (rootPricesLeaf p)
                (midPricesLeaf p) (leafPrices p) (z k)) := by
  obtain ⟨p, z, x, hp, hsector, _hhouse, _hexcess, _hwal,
    _hx_lt, hprice_root, hprice_mid, hprice_leaf,
    _hdich0, _hdich1, _hstrip0_le, _hstrip1_le,
    _hexhaust, _hunboxed, hroot_exact, hmid_exact,
    hleaf_exact, _hleaf_value_pos, _hrealloc_lt,
    _hrealloc_val, _hrealloc_plan, _hrealloc_excess,
    _hrealloc_agg_mid, _hrealloc_agg_leaf,
    _hinvestment_req⟩ :=
    jointLeaf_boxLarge_equilibrium_exists J hM
  have hpRoot : ∀ g, 0 < rootPricesLeaf p g := hprice_root
  have hpMid : ∀ d g, 0 < midPricesLeaf p d g := hprice_mid
  have hpLeaf : ∀ d e g, 0 < (leafPrices p) d e g :=
    hprice_leaf
  refine ⟨p, z, x, hp,
    fun k => ⟨(hsector k).1, (hsector k).2.1⟩,
    hprice_root, hprice_mid, hprice_leaf,
    hroot_exact, hmid_exact, hleaf_exact, ?_, ?_⟩
  · intro hcap
    constructor
    · intro k
      have hz_feas : treeFeasible J.S k (z k) :=
        (mem_treeTupleSet.mp (hsector k).1).1
      have hslackR : ∀ g, (z k).2.2.1 g < J.S.cap k g := by
        intro g
        have hle := sectorProfit_le_bound_sub_root J.S k
          hz_feas (fun g' => (hpRoot g').le)
          (fun d g' => (hpMid d g').le)
          (fun d e g' => (hpLeaf d e g').le) g
        have hlt : rootPricesLeaf p g * (z k).2.2.1 g
            < rootPricesLeaf p g * J.S.cap k g := by
          have hcap_g := (hcap k).1 g
          have hprofit := (hsector k).2.2
          linarith
        exact lt_of_mul_lt_mul_left hlt (hpRoot g).le
      have hslackM : ∀ d g, (z k).2.2.2.1 d g
          < J.S.cap k g := by
        intro d g
        have hle := sectorProfit_le_bound_sub_mid J.S k
          hz_feas (fun g' => (hpRoot g').le)
          (fun d' g' => (hpMid d' g').le)
          (fun d' e g' => (hpLeaf d' e g').le) d g
        have hlt : midPricesLeaf p d g * (z k).2.2.2.1 d g
            < midPricesLeaf p d g * J.S.cap k g := by
          have hcap_dg := (hcap k).2 d g
          have hprofit := (hsector k).2.2
          linarith
        exact lt_of_mul_lt_mul_left hlt (hpMid d g).le
      exact ⟨hslackR, hslackM, fun w hw =>
        sector_uncapped_of_capSlack J.S k
          (rootPricesLeaf p) (midPricesLeaf p) (leafPrices p)
          (hsector k).1 (hsector k).2.1 hslackR hslackM hw⟩
    · intro k
      obtain ⟨w, hw, huncapped, hprofit, hslackR, hslackM,
        _hreqR, _hreqM⟩ :=
        sector_capLarge_best_response J.S k
          (rootPricesLeaf p) (midPricesLeaf p) (leafPrices p)
          hpRoot hpMid (fun d e g => (hpLeaf d e g).le)
          (hcap k)
      exact ⟨w, hw, huncapped, hprofit, hslackR, hslackM⟩
  · intro hslack k w hw
    exact sector_uncapped_of_capSlack J.S k
      (rootPricesLeaf p) (midPricesLeaf p) (leafPrices p)
      (hsector k).1 (hsector k).2.1 (hslack.1 k)
      (hslack.2 k) hw

/-- Supplied leaf price comparison, labelled as such and
not used for the R9 headline. From a joint leaf economy
and supplied nonnegative leaf prices, the supplied price
joint economy of R5 to R7 exists and
`joint_boxLarge_equilibrium_exists` applies by name under
the corresponding box hypothesis, which follows from
`jointLeafBoxLarge`. This is the old supplied leaf price
equilibrium beside the new endogenous leaf price
equilibrium; no equality of the two price vectors is
claimed. -/
theorem jointLeaf_suppliedLeaf_comparison
    (J : JointLeafEconomy I K D L G)
    (hM : jointLeafBoxLarge J)
    (pLeaf : D -> L -> G -> ℝ)
    (hpLeaf : ∀ d e g, 0 ≤ pLeaf d e g) :
    ∃ (p : Commodity G D K -> ℝ)
      (z : K -> TreeTuple D L G)
      (x : I -> Commodity G D K -> ℝ),
      p ∈ GEOverlap.priceSimplex (Commodity G D K) ∧
      (∀ g, 0 < p (Sum.inl g)) ∧
      (∀ d g, 0 < p (Sum.inr (Sum.inl (d, g)))) ∧
      (∀ g, (∑ i, x i (Sum.inl g)) + ∑ k, (z k).2.2.1 g
        = ∑ i, J.E.omegaRoot i g) ∧
      (∀ d g, (∑ i, x i (Sum.inr (Sum.inl (d, g))))
          + ∑ k, (z k).2.2.2.1 d g
        = ∑ i, J.E.omegaMid i d g) ∧
      (∀ k, z k ∈ treeTupleSet J.S k ∧
        ∀ z' : TreeTuple D L G,
          z' ∈ treeTupleSet J.S k ->
          sectorProfit (rootPrices p) (midPrices p) pLeaf z'
            ≤ sectorProfit (rootPrices p) (midPrices p)
                pLeaf (z k)) := by
  let J' : JointEconomy I K D L G :=
    { E := J.E
      S := J.S
      pLeaf := pLeaf
      pLeaf_nonneg := hpLeaf
      M := J.M
      M_pos := J.M_pos
      affordCap := J.affordCap }
  have hM' : jointBoxLarge J' :=
    ⟨hM.1, hM.2.1, hM.2.2.2⟩
  obtain ⟨p, z, x, hp, hsector, _hhouse, _hexcess,
    _hx_lt, hprice_root, hprice_mid, _hdich0, _hdich1,
    _hexhaust, _hunboxed, hroot_exact, hmid_exact,
    _hrealloc_lt, _hrealloc_val, _hrealloc_plan,
    _hrealloc_excess, _hrealloc_agg_mid,
    _hrealloc_agg_leaf, _hinvestment_req⟩ :=
    joint_boxLarge_equilibrium_exists J' hM'
  exact ⟨p, z, x, hp, hprice_root, hprice_mid,
    hroot_exact, hmid_exact,
    fun k => ⟨(hsector k).1, (hsector k).2.1⟩⟩

/-- Witness joint leaf economy: `leafWitnessEconomy` with
unit leaf endowment, `jointWitnessTech` with cap one, box
bound `10`, cap affordability since initial holdings are
one half and goods endowments are one, and leaf endowment
positivity. -/
def jointLeafWitnessEconomy :
    JointLeafEconomy (Fin 2) Unit Bool Bool Unit where
  E := leafWitnessEconomy
  S := jointWitnessTech
  M := 10
  M_pos := by norm_num
  affordCap := by
    constructor
    · intro i g
      norm_num [leafWitnessEconomy, witnessEconomy,
        jointWitnessTech, sectorWitnessTech]
    · intro i d g
      norm_num [leafWitnessEconomy, witnessEconomy,
        jointWitnessTech, sectorWitnessTech]
  hendowLeaf_pos := leafWitness_endowLeaf_pos

theorem jointLeafWitness_boxLarge :
    jointLeafBoxLarge jointLeafWitnessEconomy := by
  refine ⟨fun g => ?_, fun d g => ?_, fun d e g => ?_,
    by norm_num [jointLeafWitnessEconomy]⟩
  · norm_num [jointLeafWitnessEconomy, leafWitnessEconomy,
      witnessEconomy, Fin.sum_univ_two]
  · norm_num [jointLeafWitnessEconomy, leafWitnessEconomy,
      witnessEconomy, Fin.sum_univ_two]
  · norm_num [jointLeafWitnessEconomy, leafWitnessEconomy,
      Fin.sum_univ_two]

/-- R9 witness, applying
`jointLeaf_boxLarge_equilibrium_exists` by name to
`jointLeafWitnessEconomy` with
`jointLeafWitness_boxLarge` and retaining the conclusions
with witness numbers: enlarged simplex prices with
positive root, intermediate and derived leaf goods prices,
strip dichotomy and strip price at most dividend value,
sector feasibility and profit maximality at derived
prices with investment equal to required minima, strictly
positive joint leaf wealth, strictly nonbinding box bound
`10`, budget exhaustion, unboxed optimality, exact root
and intermediate goods clearing against aggregate
endowment `2` after sector investment, exact leaf goods
clearing against aggregate leaf endowment `2`, positive
leaf endowment value, exact clearing of every enlarged
commodity after reallocation, and aggregate leaf plan
consumption equal to leaf endowment `2` plus sector leaf
output. Cap one, initial holdings one half, unit goods
and leaf endowments. No unique price and no strip price
equality is claimed. -/
theorem jointLeaf_witness :
    ∃ (p : CommodityLeaf Unit Bool Bool Unit -> ℝ)
      (z : Unit -> TreeTuple Bool Bool Unit)
      (x : Fin 2 -> CommodityLeaf Unit Bool Bool Unit -> ℝ),
      p ∈ GEOverlap.priceSimplex
          (CommodityLeaf Unit Bool Bool Unit) ∧
      (∀ g, 0 < p (Sum.inl g)) ∧
      (∀ d g, 0 < p (Sum.inr (Sum.inl (d, g)))) ∧
      (∀ d e g,
        0 < p (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))) ∧
      (∀ k, 0 < p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
        ∨ ∀ d g, sectorOutMid z k d g = 0) ∧
      (∀ d k,
        0 < p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
        ∨ ∀ e g, sectorOutLeaf z k d e g = 0) ∧
      (∀ k, p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
        ≤ ∑ d, ∑ g, midPricesLeaf p d g
            * sectorOutMid z k d g) ∧
      (∀ d k, p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
        ≤ ∑ e, ∑ g, (leafPrices p) d e g
            * sectorOutLeaf z k d e g) ∧
      (∀ k, z k ∈ treeTupleSet jointWitnessTech k ∧
        (∀ z' : TreeTuple Bool Bool Unit,
          z' ∈ treeTupleSet jointWitnessTech k ->
          sectorProfit (rootPricesLeaf p) (midPricesLeaf p)
              (leafPrices p) z'
            ≤ sectorProfit (rootPricesLeaf p)
                (midPricesLeaf p) (leafPrices p) (z k)) ∧
        (∀ g, (z k).2.2.1 g
          = reqRoot jointWitnessTech.Δ
              (fun _ => jointWitnessTech.stockRoot k)
              (fun _ => (z k).1) k g)) ∧
      (∀ i, 0 < jointLeafWealth jointLeafWitnessEconomy
            p z i ∧
        (∀ s, x i s < 10) ∧
        MaximumTheorem.val p (x i)
          = jointLeafWealth jointLeafWitnessEconomy p z i ∧
        ∀ x' : CommodityLeaf Unit Bool Bool Unit -> ℝ,
          (∀ s, 0 ≤ x' s) ->
          MaximumTheorem.val p x'
            ≤ jointLeafWealth jointLeafWitnessEconomy p z i ->
          leafWitnessEconomy.U i (planLeafWithDividends
              (sectorOutMid z) (sectorOutLeaf z) x')
            ≤ leafWitnessEconomy.U i (planLeafWithDividends
                (sectorOutMid z) (sectorOutLeaf z)
                (x i))) ∧
      (∀ g, (∑ i, x i (Sum.inl g)) + ∑ k, (z k).2.2.1 g
        = 2) ∧
      (∀ d g, (∑ i, x i (Sum.inr (Sum.inl (d, g))))
          + ∑ k, (z k).2.2.2.1 d g = 2) ∧
      (∀ d e g, (∑ i, x i
            (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))) = 2) ∧
      (∀ i, 0 < leafValue (leafPrices p)
          (leafWitnessEconomy.endowLeaf i)) ∧
      (∀ s, jointLeafExcess jointLeafWitnessEconomy
          (jointLeafReallocate jointLeafWitnessEconomy p x)
          z s = 0) ∧
      (∀ d e g, (∑ i, planLeafWithDividends
            (sectorOutMid z) (sectorOutLeaf z)
            (jointLeafReallocate jointLeafWitnessEconomy
              p x i)
            (Sum.inr (Sum.inr (d, e))) g)
        = 2 + ∑ k, sectorOutLeaf z k d e g) ∧
      jointLeafWitnessEconomy.M = 10 ∧
      (∀ k g, jointWitnessTech.cap k g = 1) ∧
      (∀ i k, leafWitnessEconomy.theta i k = 1 / 2) ∧
      (∀ i d e g, leafWitnessEconomy.endowLeaf i d e g = 1) := by
  obtain ⟨p, z, x, hp, hsector, hhouse, _hexcess, _hwal,
    hx_lt, hprice_root, hprice_mid, hprice_leaf,
    hdich0, hdich1, hstrip0_le, hstrip1_le,
    hexhaust, hunboxed, hroot_exact, hmid_exact,
    hleaf_exact, hleaf_value_pos, _hrealloc_lt,
    _hrealloc_val, _hrealloc_plan, hrealloc_excess,
    _hrealloc_agg_mid, hrealloc_agg_leaf,
    hinvestment_req⟩ :=
    jointLeaf_boxLarge_equilibrium_exists
      jointLeafWitnessEconomy jointLeafWitness_boxLarge
  refine ⟨p, z, x, hp, hprice_root, hprice_mid,
    hprice_leaf, hdich0, hdich1, hstrip0_le, hstrip1_le,
    fun k => ⟨(hsector k).1, (hsector k).2.1,
      (hinvestment_req k).1⟩,
    fun i => ⟨(hhouse i).1, fun s => hx_lt i s,
      hexhaust i, hunboxed i⟩,
    ?_, ?_, ?_, hleaf_value_pos, hrealloc_excess, ?_,
    rfl, fun k g => rfl, fun i k => rfl,
    fun i d e g => rfl⟩
  · intro g
    have h := hroot_exact g
    simpa [jointLeafWitnessEconomy, leafWitnessEconomy,
      witnessEconomy, Fin.sum_univ_two] using h
  · intro d g
    have h := hmid_exact d g
    simpa [jointLeafWitnessEconomy, leafWitnessEconomy,
      witnessEconomy, Fin.sum_univ_two] using h
  · intro d e g
    have h := hleaf_exact d e g
    simpa [jointLeafWitnessEconomy, leafWitnessEconomy,
      Fin.sum_univ_two] using h
  · intro d e g
    have h := hrealloc_agg_leaf d e g
    simpa [jointLeafWitnessEconomy, leafWitnessEconomy,
      Fin.sum_univ_two] using h

/-- NEGATIVE, exactly one named hypothesis dropped:
`jointLeafBoxLarge`, in its strip part `1 < J.M`. With box
bound `1 / 4` and two households, every boxed allocation
has aggregate root strip holding at most `1 / 2`, so exact
strip clearing against supply one is impossible regardless
of prices, optimality or sector choice. Scope: this shows
the strip part of `jointLeafBoxLarge` is load-bearing for
exact strip clearing inside the box, not that no
equilibrium notion with a smaller box could be defined. -/
theorem jointLeaf_boxLarge_NEGATIVE :
    ¬ (1 : ℝ) < 1 / 4 ∧
    ∀ x : Fin 2 -> CommodityLeaf Unit Bool Bool Unit -> ℝ,
      (∀ i s, x i s ≤ 1 / 4) ->
      (∑ i, x i (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))
          ≤ 1 / 2 ∧
        ¬ (∑ i, x i
            (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))) = 1 := by
  refine ⟨by norm_num, fun x hx => ⟨?_, ?_⟩⟩
  · rw [Fin.sum_univ_two]
    have h0 := hx 0 (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))
    have h1 := hx 1 (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))
    linarith
  · intro h
    rw [Fin.sum_univ_two] at h
    have h0 := hx 0 (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))
    have h1 := hx 1 (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))
    linarith

/-! R9 closing limits. Proved in this round: leaf goods as
commodity coordinates inside the joint Kakutani fixed
point with endogenous leaf prices, sector best response
closed graph jointly in derived leaf prices, household
demand closed graph over the enlarged bundle with sector
output as dividend bundles, joint leaf endowment with
investment charged once to initial owners and leaf
endowment charged at derived leaf prices, exact Walras
identity, boxed fixed point with free disposal clearing,
box nonbinding under `jointLeafBoxLarge`, positive root,
intermediate and leaf goods prices, strip dichotomy,
strip prices at most dividend value by replication,
budget exhaustion, unboxed optimality, exact root,
intermediate and leaf goods clearing, exact clearing of
every enlarged commodity after reallocation of zero price
strips, exact aggregate plan consumption, sector
investment equal to required minima, conditional uncapped
sector choice under `sectorCapLarge` at derived prices or
strict cap slack, the supplied leaf price comparison
composing `joint_boxLarge_equilibrium_exists` by name,
the witness applying the headline by name, and the box
largeness NEGATIVE with exactly that hypothesis dropped.
PARTIAL as a full joint equilibrium and OPEN: strip price
equality with dividend value, since the reverse
replication needs one household goods holdings dominating
the dividend bundle; deriving cap affordability,
`jointLeafBoxLarge`, cap largeness or cap slack at
equilibrium prices from primitives, where cap
affordability points against cap largeness; resale and
rebalancing with intermediate node budgets and Euler
equations; and receivers for sector profit, output buyers
and investment suppliers. No quantity is paid twice:
investment is PAID once through wealth, output is PAID in
kind once through the strips on top of chosen goods, leaf
goods purchases are PAID through the budget with net zero
by exact leaf clearing, leaf endowment value is PAID in
wealth at derived leaf prices, the strip price gap below
dividend value is NOWHERE, and sector profit remains
accounting only with profit receiver, output buyer and
investment supplier NOWHERE. -/


/-! ### Strip equality, resale and rebalancing round (R10)

Status: PROVED as stated, PARTIAL as resale and rebalancing.
This round closes the strip price equality left OPEN in R8
and R9 under a named interiority hypothesis, and formalises
resale and rebalancing trades as explicit bundle changes.
It does not prove a sequential resale market: there is still
no spot price at an intermediate node, no intermediate node
budget, no borrowing constraint after a shock is known, and
no Euler equation. Those remain OPEN.

Interiority, named exactly. For the root strip of sector
`k0`, interiority at a household bundle `x` is a positive
scale `ε` with `ε * dm k0 d g ≤ x` at every intermediate
goods coordinate: chosen intermediate goods dominate a
positive multiple of the dividend bundle. For the contingent
strip below `d0`, chosen leaf goods below `d0` dominate a
positive multiple of the leaf dividend bundle. This is the
hypothesis the R9 header named for the reverse replication.
Under it, buying a small strip quantity financed by selling
the replicated dividend goods keeps the consumption plan
unchanged, and optimality at positive root prices forces
dividend value at most strip price
(`strip0_dividend_value_le_price_of_interior` and
`strip1_dividend_value_le_price_of_interior`). With a
positive strip holding, the R9 replication bounds
`strip0_price_le_dividend_value` and
`strip1_price_le_dividend_value` by name give the reverse
inequality, hence equality. In the joint leaf equilibrium
from `jointLeaf_boxLarge_equilibrium_exists` by name, the
replication bound is already a headline conclusion, so
interiority at any one household alone gives equality for
that strip (`jointLeaf_interior_strip_equality`).
Interiority is not derived from primitives and is not
claimed at the equilibrium allocation unconditionally.

Resale and rebalancing, formalised as bundle trades.
`rebalanceStrip0 L dm k0 ε` buys `ε` of the root strip
financed by selling `ε` times the intermediate dividend
bundle as intermediate goods; negative `ε` is resale of the
strip financed into intermediate goods. `rebalanceStrip1`
is the contingent form below `d0`, financed in leaf goods.
Both trades keep `planLeafWithDividends` exactly unchanged
and change bundle value by exactly
`ε * (strip price - dividend value)`. Feasibility is named:
the purchase direction needs interior goods, the resale
direction needs a strip holding at least the quantity sold,
and the two feasibility lemmas state both bounds in one
form. At strip price equality every such trade, purchase or
resale, has zero value change and unchanged plan, so resale
proceeds exactly buy the dividend bundle and no gain or
loss is left unpaid. A zero-sum family of rebalancing
trades across households preserves every aggregate
coordinate, hence preserves exact clearing, and preserves
each household plan (`resaleStrip0_zero_sum` and
`resaleStrip1_zero_sum`): the buyer pays the seller, strip
and goods aggregates cancel exactly, CANCELS. This is
resale at the root Arrow prices of the headline, not a
sequential spot resale market after `d` is known.

Leak table, R10.
* Rebalancing purchase: strip PAID by the buying household
  through the root budget, dividend goods sold by the same
  household through the root budget; at equality the two
  legs cancel exactly, CANCELS, and the plan is unchanged.
* Resale: strip sold by the holding household, proceeds
  PAID by the buying household in a zero-sum family, goods
  leg PAID through the same budget; aggregates cancel
  exactly, CANCELS. In a single household deviation the
  counterparty is NOWHERE, as in the replication lemmas;
  the zero-sum family is the form with a receiver.
* The gap between strip price and dividend value, where
  interiority fails: NOWHERE, paid to no one, as in R9.
  Under interiority the gap is zero, proved, not assumed.
* Sequential resale proceeds at a spot price, intermediate
  node budget transfers, capital gains between root and
  intermediate nodes, and issuance proceeds: NOWHERE, and
  none is claimed. Sector profit receiver, output buyer and
  investment supplier remain NOWHERE, as in R9.

Witness. `jointLeaf_interior_witness` applies
`jointLeaf_interior_strip_equality` by name to
`jointLeafWitnessEconomy`, retaining positive goods prices,
exact clearing against aggregate endowment `2`, the
conditional interiority to equality implications, and
resale neutrality at equality. Interiority at the witness
allocation is not asserted. The standalone equality witness
`strip0_interiority_witness_and_NEGATIVE` is nonvacuous for
the equality lemma itself: unit dividends, root price `4`,
intermediate and leaf prices `1`, strip price `2` equal to
dividend value `2`, chosen intermediate goods `1` at both
nodes, strip holding `1`, unboxed optimal.

NEGATIVE. Dropping exactly interiority, in the same
standalone form: root, intermediate and leaf prices `1`,
strip price `1` below dividend value `2`, chosen
intermediate goods `0`, strip holding `1`, unboxed optimal,
positive holding, and equality fails. Interiority is
load-bearing for strip price equality; without chosen
goods dominating a positive multiple of the dividend
bundle, the reverse replication trade is infeasible and a
strict gap is consistent with optimality. -/

/-- Rebalancing trade in the root strip: buy `ε` of the
root strip of sector `k0` financed by selling `ε` times
the intermediate dividend bundle as intermediate goods.
Negative `ε` is resale of the strip into intermediate
goods. All other coordinates are unchanged. -/
def rebalanceStrip0 (L : Type*) (dm : K -> D -> G -> ℝ) (k0 : K)
    (ε : ℝ) : CommodityLeaf G D L K -> ℝ :=
  fun s => match s with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl (d, g)) => -(ε * dm k0 d g)
    | Sum.inr (Sum.inr (Sum.inl _)) => 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) =>
        if k = k0 then ε else 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => 0

/-- Rebalancing trade in the contingent strip below `d0`:
buy `ε` of the contingent strip of sector `k0` below `d0`
financed by selling `ε` times the leaf dividend bundle as
leaf goods below `d0`. Negative `ε` is resale. -/
def rebalanceStrip1 (dl : K -> D -> L -> G -> ℝ)
    (d0 : D) (k0 : K) (ε : ℝ) :
    CommodityLeaf G D L K -> ℝ :=
  fun s => match s with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr (Sum.inl ((d, e), g))) =>
        if d = d0 then -(ε * dl k0 d e g) else 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))) =>
        if d = d0 ∧ k = k0 then ε else 0

theorem rebalanceStrip0_root (dm : K -> D -> G -> ℝ)
    (k0 : K) (ε : ℝ) (g : G) :
    rebalanceStrip0 L dm k0 ε (Sum.inl g) = 0 := rfl

theorem rebalanceStrip0_mid (dm : K -> D -> G -> ℝ)
    (k0 : K) (ε : ℝ) (d : D) (g : G) :
    rebalanceStrip0 L dm k0 ε (Sum.inr (Sum.inl (d, g)))
      = -(ε * dm k0 d g) := rfl

theorem rebalanceStrip0_leaf (dm : K -> D -> G -> ℝ)
    (k0 : K) (ε : ℝ) (d : D) (e : L) (g : G) :
    rebalanceStrip0 L dm k0 ε
        (Sum.inr (Sum.inr (Sum.inl ((d, e), g)))) = 0 := rfl

theorem rebalanceStrip0_strip0 (dm : K -> D -> G -> ℝ)
    (k0 : K) (ε : ℝ) (k : K) :
    rebalanceStrip0 L dm k0 ε
        (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
      = if k = k0 then ε else 0 := rfl

theorem rebalanceStrip0_strip1 (dm : K -> D -> G -> ℝ)
    (k0 : K) (ε : ℝ) (d : D) (k : K) :
    rebalanceStrip0 L dm k0 ε
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k))))) = 0 :=
  rfl

theorem rebalanceStrip1_root
    (dl : K -> D -> L -> G -> ℝ) (d0 : D) (k0 : K)
    (ε : ℝ) (g : G) :
    rebalanceStrip1 dl d0 k0 ε (Sum.inl g) = 0 := rfl

theorem rebalanceStrip1_mid
    (dl : K -> D -> L -> G -> ℝ) (d0 : D) (k0 : K)
    (ε : ℝ) (d : D) (g : G) :
    rebalanceStrip1 dl d0 k0 ε (Sum.inr (Sum.inl (d, g)))
      = 0 := rfl

theorem rebalanceStrip1_leaf
    (dl : K -> D -> L -> G -> ℝ) (d0 : D) (k0 : K)
    (ε : ℝ) (d : D) (e : L) (g : G) :
    rebalanceStrip1 dl d0 k0 ε
        (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))
      = if d = d0 then -(ε * dl k0 d e g) else 0 := rfl

theorem rebalanceStrip1_strip0
    (dl : K -> D -> L -> G -> ℝ) (d0 : D) (k0 : K)
    (ε : ℝ) (k : K) :
    rebalanceStrip1 dl d0 k0 ε
        (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))) = 0 := rfl

theorem rebalanceStrip1_strip1
    (dl : K -> D -> L -> G -> ℝ) (d0 : D) (k0 : K)
    (ε : ℝ) (d : D) (k : K) :
    rebalanceStrip1 dl d0 k0 ε
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
      = if d = d0 ∧ k = k0 then ε else 0 := rfl

/-- Value of a sum of bundles is the sum of values. -/
theorem val_add_bundle (p x y : CommodityLeaf G D L K -> ℝ) :
    MaximumTheorem.val p (x + y)
      = MaximumTheorem.val p x + MaximumTheorem.val p y := by
  unfold MaximumTheorem.val
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by
    simp only [Pi.add_apply]
    ring

/-- A root strip rebalancing trade keeps the consumption
plan exactly unchanged, for every trade size, purchase or
resale: intermediate goods sold are replaced in kind by
the dividend on the strip bought. -/
theorem plan_add_rebalanceStrip0
    (dm : K -> D -> G -> ℝ) (dl : K -> D -> L -> G -> ℝ)
    (x : CommodityLeaf G D L K -> ℝ) (k0 : K) (ε : ℝ) :
    planLeafWithDividends dm dl (x + rebalanceStrip0 L dm k0 ε)
      = planLeafWithDividends dm dl x := by
  funext n g
  cases n with
  | inl _u =>
      show (x + rebalanceStrip0 L dm k0 ε) (Sum.inl g)
          = x (Sum.inl g)
      simp [rebalanceStrip0_root]
  | inr n =>
      cases n with
      | inl d =>
          show (x + rebalanceStrip0 L dm k0 ε)
                (Sum.inr (Sum.inl (d, g)))
              + ∑ k, (x + rebalanceStrip0 L dm k0 ε)
                  (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
                  * dm k d g
            = x (Sum.inr (Sum.inl (d, g)))
              + ∑ k, x (Sum.inr (Sum.inr
                  (Sum.inr (Sum.inl k)))) * dm k d g
          have hsum : (∑ k, (x + rebalanceStrip0 L dm k0 ε)
                (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
                * dm k d g)
              = (∑ k, x (Sum.inr (Sum.inr
                    (Sum.inr (Sum.inl k)))) * dm k d g)
                + ε * dm k0 d g := by
            have hterm : ∀ k, (x + rebalanceStrip0 L dm k0 ε)
                  (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
                = x (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
                  + (if k = k0 then ε else 0) := by
              intro k
              simp [rebalanceStrip0_strip0]
            rw [Finset.sum_congr rfl
              (fun k _ => by rw [hterm k])]
            exact sum_strip_bump _ _ k0 ε
          rw [hsum]
          simp only [Pi.add_apply, rebalanceStrip0_mid]
          ring
      | inr de =>
          obtain ⟨d, e⟩ := de
          show (x + rebalanceStrip0 L dm k0 ε)
                (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))
              + ∑ k, (x + rebalanceStrip0 L dm k0 ε)
                  (Sum.inr (Sum.inr
                    (Sum.inr (Sum.inr (d, k))))) * dl k d e g
            = x (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))
              + ∑ k, x (Sum.inr (Sum.inr
                  (Sum.inr (Sum.inr (d, k))))) * dl k d e g
          simp [rebalanceStrip0_leaf, rebalanceStrip0_strip1]

/-- A contingent strip rebalancing trade below `d0` keeps
the consumption plan exactly unchanged, for every trade
size, purchase or resale. -/
theorem plan_add_rebalanceStrip1
    (dm : K -> D -> G -> ℝ) (dl : K -> D -> L -> G -> ℝ)
    (x : CommodityLeaf G D L K -> ℝ) (d0 : D) (k0 : K)
    (ε : ℝ) :
    planLeafWithDividends dm dl
        (x + rebalanceStrip1 dl d0 k0 ε)
      = planLeafWithDividends dm dl x := by
  funext n g
  cases n with
  | inl _u =>
      show (x + rebalanceStrip1 dl d0 k0 ε) (Sum.inl g)
          = x (Sum.inl g)
      simp [rebalanceStrip1_root]
  | inr n =>
      cases n with
      | inl d =>
          show (x + rebalanceStrip1 dl d0 k0 ε)
                (Sum.inr (Sum.inl (d, g)))
              + ∑ k, (x + rebalanceStrip1 dl d0 k0 ε)
                  (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
                  * dm k d g
            = x (Sum.inr (Sum.inl (d, g)))
              + ∑ k, x (Sum.inr (Sum.inr
                  (Sum.inr (Sum.inl k)))) * dm k d g
          simp [rebalanceStrip1_mid, rebalanceStrip1_strip0]
      | inr de =>
          obtain ⟨d, e⟩ := de
          show (x + rebalanceStrip1 dl d0 k0 ε)
                (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))
              + ∑ k, (x + rebalanceStrip1 dl d0 k0 ε)
                  (Sum.inr (Sum.inr
                    (Sum.inr (Sum.inr (d, k))))) * dl k d e g
            = x (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))
              + ∑ k, x (Sum.inr (Sum.inr
                  (Sum.inr (Sum.inr (d, k))))) * dl k d e g
          by_cases hd : d = d0
          · obtain rfl : d = d0 := hd
            have hsum : (∑ k, (x + rebalanceStrip1 dl d k0 ε)
                  (Sum.inr (Sum.inr
                    (Sum.inr (Sum.inr (d, k))))) * dl k d e g)
                = (∑ k, x (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inr (d, k))))) * dl k d e g)
                  + ε * dl k0 d e g := by
              have hterm : ∀ k,
                  (x + rebalanceStrip1 dl d k0 ε)
                      (Sum.inr (Sum.inr
                        (Sum.inr (Sum.inr (d, k)))))
                    = x (Sum.inr (Sum.inr
                        (Sum.inr (Sum.inr (d, k)))))
                      + (if k = k0 then ε else 0) := by
                intro k
                simp only [Pi.add_apply,
                  rebalanceStrip1_strip1]
                by_cases hk : k = k0
                · subst hk
                  simp
                · simp [hk]
              rw [Finset.sum_congr rfl
                (fun k _ => by rw [hterm k])]
              exact sum_strip_bump _ _ k0 ε
            rw [hsum]
            simp only [Pi.add_apply, rebalanceStrip1_leaf,
              ↓reduceIte]
            ring
          · simp [rebalanceStrip1_leaf, rebalanceStrip1_strip1,
              hd]

/-- Value of a root strip rebalancing trade is exactly the
trade size times the gap between strip price and dividend
value. At equality the trade is value neutral; below
dividend value the purchase direction frees value; above
dividend value resale frees value. -/
theorem val_rebalanceStrip0
    (p : CommodityLeaf G D L K -> ℝ)
    (dm : K -> D -> G -> ℝ) (k0 : K) (ε : ℝ) :
    MaximumTheorem.val p (rebalanceStrip0 L dm k0 ε)
      = ε * (p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k0))))
          - ∑ d, ∑ g, midPricesLeaf p d g * dm k0 d g) := by
  rw [val_extendedLeafGoods]
  show valueLeafGoods (rootPricesLeaf p) (midPricesLeaf p)
        (leafPrices p)
        (fun k => p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))
        (fun d k => p (Sum.inr (Sum.inr
          (Sum.inr (Sum.inr (d, k))))))
        (fun _g => 0)
        (fun d g => -(ε * dm k0 d g))
        (fun _d _e _g => 0)
        (fun k => if k = k0 then ε else 0)
        (fun _d _k => 0)
      = ε * (p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k0))))
          - ∑ d, ∑ g, midPricesLeaf p d g * dm k0 d g)
  unfold valueLeafGoods valueOf midValue leafValue
  have hmid : (∑ d, ∑ g, midPricesLeaf p d g
        * -(ε * dm k0 d g))
      = -ε * ∑ d, ∑ g, midPricesLeaf p d g * dm k0 d g := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ => by ring
  have hclaim0 : claimPortfolioValue
        (fun k => p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))
        (fun k => if k = k0 then ε else 0)
      = ε * p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k0)))) := by
    unfold claimPortfolioValue
    rw [Finset.sum_eq_single k0]
    · simp
      ring
    · intro k _ hk
      simp [hk]
    · simp
  rw [hmid, hclaim0]
  simp [rootValue, claimPortfolioValue]
  ring

/-- Value of a contingent strip rebalancing trade is
exactly the trade size times the gap between strip price
and leaf dividend value below `d0`. -/
theorem val_rebalanceStrip1
    (p : CommodityLeaf G D L K -> ℝ)
    (dl : K -> D -> L -> G -> ℝ) (d0 : D) (k0 : K)
    (ε : ℝ) :
    MaximumTheorem.val p (rebalanceStrip1 dl d0 k0 ε)
      = ε * (p (Sum.inr (Sum.inr
            (Sum.inr (Sum.inr (d0, k0)))))
          - ∑ e, ∑ g, leafPrices p d0 e g * dl k0 d0 e g) := by
  rw [val_extendedLeafGoods]
  show valueLeafGoods (rootPricesLeaf p) (midPricesLeaf p)
        (leafPrices p)
        (fun k => p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))
        (fun d k => p (Sum.inr (Sum.inr
          (Sum.inr (Sum.inr (d, k))))))
        (fun _g => 0)
        (fun _d _g => 0)
        (fun d e g =>
          if d = d0 then -(ε * dl k0 d e g) else 0)
        (fun _k => 0)
        (fun d k => if d = d0 ∧ k = k0 then ε else 0)
      = ε * (p (Sum.inr (Sum.inr
            (Sum.inr (Sum.inr (d0, k0)))))
          - ∑ e, ∑ g, leafPrices p d0 e g * dl k0 d0 e g)
  unfold valueLeafGoods valueOf midValue
  have hleaf : leafValue (leafPrices p)
        (fun d e g =>
          if d = d0 then -(ε * dl k0 d e g) else 0)
      = -ε * ∑ e, ∑ g, leafPrices p d0 e g
          * dl k0 d0 e g := by
    have h := leafValue_add_div (leafPrices p)
      (fun _d _e _g => 0) (fun d e g => dl k0 d e g) d0 (-ε)
    simp only [zero_add] at h
    rw [show (fun d e g =>
          if d = d0 then -(ε * dl k0 d e g) else 0)
        = (fun d e g =>
          if d = d0 then (-ε) * dl k0 d e g else 0) from
      funext fun d => funext fun e => funext fun g => by
        by_cases hd : d = d0 <;> simp [hd]]
    rw [h]
    simp [leafValue]
  have hclaim1 : (∑ d, claimPortfolioValue
        (fun k => p (Sum.inr (Sum.inr
          (Sum.inr (Sum.inr (d, k))))))
        (fun k => if d = d0 ∧ k = k0 then ε else 0))
      = ε * p (Sum.inr (Sum.inr
          (Sum.inr (Sum.inr (d0, k0))))) := by
    rw [Finset.sum_eq_single d0]
    · unfold claimPortfolioValue
      rw [Finset.sum_eq_single k0]
      · simp
        ring
      · intro k _ hk
        simp [hk]
      · simp
    · intro d _ hd
      unfold claimPortfolioValue
      apply Finset.sum_eq_zero
      intro k _
      simp [hd]
    · simp
  rw [hleaf, hclaim1]
  simp [rootValue, claimPortfolioValue]
  ring

/-- Feasibility of a root strip rebalancing trade. The
purchase direction needs interior intermediate goods, the
resale direction needs a strip holding at least the
quantity sold; both bounds are stated, and for resale with
nonnegative dividends the goods bound is automatic. -/
theorem rebalanceStrip0_nonneg
    (dm : K -> D -> G -> ℝ)
    (x : CommodityLeaf G D L K -> ℝ) (k0 : K) (ε : ℝ)
    (hx_nonneg : ∀ s, 0 ≤ x s)
    (hgoods : ∀ d g, ε * dm k0 d g
      ≤ x (Sum.inr (Sum.inl (d, g))))
    (hhold : 0 ≤ x (Sum.inr (Sum.inr
        (Sum.inr (Sum.inl k0)))) + ε) :
    ∀ s, 0 ≤ (x + rebalanceStrip0 L dm k0 ε) s := by
  intro s
  cases s with
  | inl g =>
      simp [rebalanceStrip0_root, hx_nonneg]
  | inr s =>
      cases s with
      | inl dg =>
          obtain ⟨d, g⟩ := dg
          simp only [Pi.add_apply, rebalanceStrip0_mid]
          have h := hgoods d g
          linarith
      | inr s =>
          cases s with
          | inl deg =>
              obtain ⟨⟨d, e⟩, g⟩ := deg
              simp [rebalanceStrip0_leaf, hx_nonneg]
          | inr s =>
              cases s with
              | inl k =>
                  simp only [Pi.add_apply,
                    rebalanceStrip0_strip0]
                  by_cases hk : k = k0
                  · subst hk
                    simp only [↓reduceIte]
                    exact hhold
                  · simp only [ite_eq_right hk, add_zero]
                    exact hx_nonneg _
              | inr dk =>
                  obtain ⟨d, k⟩ := dk
                  simp [rebalanceStrip0_strip1, hx_nonneg]

/-- Feasibility of a contingent strip rebalancing trade:
interior leaf goods below `d0` for the purchase direction,
strip holding at least the quantity sold for resale. -/
theorem rebalanceStrip1_nonneg
    (dl : K -> D -> L -> G -> ℝ)
    (x : CommodityLeaf G D L K -> ℝ) (d0 : D) (k0 : K)
    (ε : ℝ)
    (hx_nonneg : ∀ s, 0 ≤ x s)
    (hgoods : ∀ e g, ε * dl k0 d0 e g
      ≤ x (Sum.inr (Sum.inr (Sum.inl ((d0, e), g)))))
    (hhold : 0 ≤ x (Sum.inr (Sum.inr
        (Sum.inr (Sum.inr (d0, k0))))) + ε) :
    ∀ s, 0 ≤ (x + rebalanceStrip1 dl d0 k0 ε) s := by
  intro s
  cases s with
  | inl g =>
      simp [rebalanceStrip1_root, hx_nonneg]
  | inr s =>
      cases s with
      | inl dg =>
          obtain ⟨d, g⟩ := dg
          simp [rebalanceStrip1_mid, hx_nonneg]
      | inr s =>
          cases s with
          | inl deg =>
              obtain ⟨⟨d, e⟩, g⟩ := deg
              simp only [Pi.add_apply, rebalanceStrip1_leaf]
              by_cases hd : d = d0
              · obtain rfl : d = d0 := hd
                simp only [↓reduceIte]
                have h := hgoods e g
                linarith
              · simp only [ite_eq_right hd, add_zero]
                exact hx_nonneg _
          | inr s =>
              cases s with
              | inl k =>
                  simp [rebalanceStrip1_strip0, hx_nonneg]
              | inr dk =>
                  obtain ⟨d, k⟩ := dk
                  simp only [Pi.add_apply,
                    rebalanceStrip1_strip1]
                  by_cases h : d = d0 ∧ k = k0
                  · obtain ⟨rfl, rfl⟩ := h
                    simp only [true_and, ite_true]
                    exact hhold
                  · simp only [ite_eq_right h, add_zero]
                    exact hx_nonneg _

/-- Reverse replication for the root strip under
interiority: a household unboxed optimal at positive root
prices, whose chosen intermediate goods dominate a
positive multiple of the dividend bundle, faces dividend
value at most strip price. Buying the strip financed by
selling replicated dividend goods keeps the plan unchanged
and, below dividend value, frees value spent on root
goods, contradicting optimality. -/
theorem strip0_dividend_value_le_price_of_interior [DecidableEq L]
    (E : TreeEconomy I K D L G) (i : I)
    (p : CommodityLeaf G D L K -> ℝ)
    (x : CommodityLeaf G D L K -> ℝ)
    (dm : K -> D -> G -> ℝ) (dl : K -> D -> L -> G -> ℝ)
    (hx_nonneg : ∀ s, 0 ≤ x s)
    (hopt : ∀ x' : CommodityLeaf G D L K -> ℝ,
      (∀ s, 0 ≤ x' s) ->
      MaximumTheorem.val p x' ≤ MaximumTheorem.val p x ->
      E.U i (planLeafWithDividends dm dl x')
        ≤ E.U i (planLeafWithDividends dm dl x))
    (hpRoot : ∀ g, 0 < p (Sum.inl g))
    (k0 : K)
    (hinterior : ∃ ε : ℝ, 0 < ε ∧ ∀ d g,
      ε * dm k0 d g ≤ x (Sum.inr (Sum.inl (d, g)))) :
    (∑ d, ∑ g, midPricesLeaf p d g * dm k0 d g)
      ≤ p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k0)))) := by
  obtain ⟨ε, hε, hgoods⟩ := hinterior
  by_contra hcon
  push Not at hcon
  obtain ⟨g0⟩ := ‹Nonempty G›
  set divval : ℝ :=
    ∑ d, ∑ g, midPricesLeaf p d g * dm k0 d g with hdivval_def
  set t : ℝ := ε * (divval
        - p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k0)))))
      / (2 * p (Sum.inl g0)) with ht_def
  have ht : 0 < t := by
    apply div_pos _ (by linarith [hpRoot g0])
    exact mul_pos hε (sub_pos.mpr hcon)
  set alt : CommodityLeaf G D L K -> ℝ :=
    (x + rebalanceStrip0 L dm k0 ε)
      + (fun s => if s = Sum.inl g0 then t else 0) with halt_def
  have halt_nonneg : ∀ s, 0 ≤ alt s := by
    intro s
    have hbase := rebalanceStrip0_nonneg dm x k0 ε hx_nonneg
      hgoods (by
        have h := hx_nonneg
          (Sum.inr (Sum.inr (Sum.inr (Sum.inl k0))))
        linarith [hε.le])
    have hbase' : 0 ≤ x s + rebalanceStrip0 L dm k0 ε s :=
      hbase s
    simp only [halt_def, Pi.add_apply]
    split_ifs <;> linarith [hbase', ht.le]
  have hval_alt : MaximumTheorem.val p alt
      ≤ MaximumTheorem.val p x := by
    have hsplit : MaximumTheorem.val p alt
        = MaximumTheorem.val p x
          + ε * (p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k0))))
              - divval)
          + p (Sum.inl g0) * t := by
      rw [halt_def, val_add_bundle, val_add_bundle,
        val_rebalanceStrip0]
      have hbump : MaximumTheorem.val p
            (fun s => if s = Sum.inl g0 then t else 0)
          = p (Sum.inl g0) * t := by
        unfold MaximumTheorem.val
        rw [Finset.sum_eq_single (Sum.inl g0)]
        · simp
        · intro s _ hs
          simp [hs]
        · simp
      rw [hbump, hdivval_def]
    have hpt : p (Sum.inl g0) * t
        = ε * (divval
            - p (Sum.inr (Sum.inr
                (Sum.inr (Sum.inl k0))))) / 2 := by
      rw [ht_def]
      field_simp [(hpRoot g0).ne']
    have hgap : 0 < ε * (divval
        - p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k0))))) :=
      mul_pos hε (sub_pos.mpr hcon)
    rw [hsplit, hpt]
    linarith
  have hle := hopt alt halt_nonneg hval_alt
  have hgt : E.U i (planLeafWithDividends dm dl x)
      < E.U i (planLeafWithDividends dm dl alt) := by
    apply E.U_mono i
    · intro n g
      cases n with
      | inl _u =>
          show x (Sum.inl g) ≤ alt (Sum.inl g)
          simp only [halt_def, Pi.add_apply,
            rebalanceStrip0_root, add_zero]
          split_ifs <;> linarith [ht.le]
      | inr n =>
          cases n with
          | inl d =>
              have hplan := plan_add_rebalanceStrip0 dm dl x
                k0 ε
              have hcoord : planLeafWithDividends dm dl alt
                    (Sum.inr (Sum.inl d)) g
                  = planLeafWithDividends dm dl x
                    (Sum.inr (Sum.inl d)) g := by
                show alt (Sum.inr (Sum.inl (d, g)))
                    + ∑ k, alt (Sum.inr (Sum.inr
                        (Sum.inr (Sum.inl k)))) * dm k d g
                  = x (Sum.inr (Sum.inl (d, g)))
                    + ∑ k, x (Sum.inr (Sum.inr
                        (Sum.inr (Sum.inl k)))) * dm k d g
                have h1 : alt (Sum.inr (Sum.inl (d, g)))
                    = (x + rebalanceStrip0 L dm k0 ε)
                      (Sum.inr (Sum.inl (d, g))) := by
                  simp [halt_def]
                have h2 : ∀ k, alt (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inl k))))
                    = (x + rebalanceStrip0 L dm k0 ε)
                      (Sum.inr (Sum.inr
                        (Sum.inr (Sum.inl k)))) := by
                  intro k
                  simp [halt_def]
                rw [h1, Finset.sum_congr rfl
                  (fun k _ => by rw [h2 k])]
                have h := congrFun (congrFun hplan
                  (Sum.inr (Sum.inl d))) g
                exact h
              rw [hcoord]
          | inr de =>
              obtain ⟨d, e⟩ := de
              have hplan := plan_add_rebalanceStrip0 dm dl x
                k0 ε
              have hcoord : planLeafWithDividends dm dl alt
                    (Sum.inr (Sum.inr (d, e))) g
                  = planLeafWithDividends dm dl x
                    (Sum.inr (Sum.inr (d, e))) g := by
                show alt (Sum.inr (Sum.inr
                      (Sum.inl ((d, e), g))))
                    + ∑ k, alt (Sum.inr (Sum.inr
                        (Sum.inr (Sum.inr (d, k)))))
                        * dl k d e g
                  = x (Sum.inr (Sum.inr
                      (Sum.inl ((d, e), g))))
                    + ∑ k, x (Sum.inr (Sum.inr
                        (Sum.inr (Sum.inr (d, k)))))
                        * dl k d e g
                have h1 : alt (Sum.inr (Sum.inr
                      (Sum.inl ((d, e), g))))
                    = (x + rebalanceStrip0 L dm k0 ε)
                      (Sum.inr (Sum.inr
                        (Sum.inl ((d, e), g)))) := by
                  simp [halt_def]
                have h2 : ∀ k, alt (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inr (d, k)))))
                    = (x + rebalanceStrip0 L dm k0 ε)
                      (Sum.inr (Sum.inr
                        (Sum.inr (Sum.inr (d, k))))) := by
                  intro k
                  simp [halt_def]
                rw [h1, Finset.sum_congr rfl
                  (fun k _ => by rw [h2 k])]
                have h := congrFun (congrFun hplan
                  (Sum.inr (Sum.inr (d, e)))) g
                exact h
              rw [hcoord]
    · refine ⟨Sum.inl (), g0, ?_⟩
      show x (Sum.inl g0) < alt (Sum.inl g0)
      simp only [halt_def, Pi.add_apply,
        rebalanceStrip0_root, add_zero]
      simp [ht]
  linarith

/-- Reverse replication for the contingent strip under
interiority below `d0`: leaf dividend value at most strip
price for an unboxed optimal household whose chosen leaf
goods below `d0` dominate a positive multiple of the leaf
dividend bundle. -/
theorem strip1_dividend_value_le_price_of_interior [DecidableEq L]
    (E : TreeEconomy I K D L G) (i : I)
    (p : CommodityLeaf G D L K -> ℝ)
    (x : CommodityLeaf G D L K -> ℝ)
    (dm : K -> D -> G -> ℝ) (dl : K -> D -> L -> G -> ℝ)
    (hx_nonneg : ∀ s, 0 ≤ x s)
    (hopt : ∀ x' : CommodityLeaf G D L K -> ℝ,
      (∀ s, 0 ≤ x' s) ->
      MaximumTheorem.val p x' ≤ MaximumTheorem.val p x ->
      E.U i (planLeafWithDividends dm dl x')
        ≤ E.U i (planLeafWithDividends dm dl x))
    (hpRoot : ∀ g, 0 < p (Sum.inl g))
    (d0 : D) (k0 : K)
    (hinterior : ∃ ε : ℝ, 0 < ε ∧ ∀ e g,
      ε * dl k0 d0 e g
        ≤ x (Sum.inr (Sum.inr (Sum.inl ((d0, e), g))))) :
    (∑ e, ∑ g, leafPrices p d0 e g * dl k0 d0 e g)
      ≤ p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d0, k0))))) := by
  obtain ⟨ε, hε, hgoods⟩ := hinterior
  by_contra hcon
  push Not at hcon
  obtain ⟨g0⟩ := ‹Nonempty G›
  set divval : ℝ :=
    ∑ e, ∑ g, leafPrices p d0 e g * dl k0 d0 e g
    with hdivval_def
  set t : ℝ := ε * (divval
        - p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d0, k0))))))
      / (2 * p (Sum.inl g0)) with ht_def
  have ht : 0 < t := by
    apply div_pos _ (by linarith [hpRoot g0])
    exact mul_pos hε (sub_pos.mpr hcon)
  set alt : CommodityLeaf G D L K -> ℝ :=
    (x + rebalanceStrip1 dl d0 k0 ε)
      + (fun s => if s = Sum.inl g0 then t else 0) with halt_def
  have halt_nonneg : ∀ s, 0 ≤ alt s := by
    intro s
    have hbase := rebalanceStrip1_nonneg dl x d0 k0 ε
      hx_nonneg hgoods (by
        have h := hx_nonneg (Sum.inr (Sum.inr
          (Sum.inr (Sum.inr (d0, k0)))))
        linarith [hε.le])
    have hbase' : 0 ≤ x s + rebalanceStrip1 dl d0 k0 ε s :=
      hbase s
    simp only [halt_def, Pi.add_apply]
    split_ifs <;> linarith [hbase', ht.le]
  have hval_alt : MaximumTheorem.val p alt
      ≤ MaximumTheorem.val p x := by
    have hsplit : MaximumTheorem.val p alt
        = MaximumTheorem.val p x
          + ε * (p (Sum.inr (Sum.inr
                (Sum.inr (Sum.inr (d0, k0))))) - divval)
          + p (Sum.inl g0) * t := by
      rw [halt_def, val_add_bundle, val_add_bundle,
        val_rebalanceStrip1]
      have hbump : MaximumTheorem.val p
            (fun s => if s = Sum.inl g0 then t else 0)
          = p (Sum.inl g0) * t := by
        unfold MaximumTheorem.val
        rw [Finset.sum_eq_single (Sum.inl g0)]
        · simp
        · intro s _ hs
          simp [hs]
        · simp
      rw [hbump, hdivval_def]
    have hpt : p (Sum.inl g0) * t
        = ε * (divval
            - p (Sum.inr (Sum.inr
                (Sum.inr (Sum.inr (d0, k0)))))) / 2 := by
      rw [ht_def]
      field_simp [(hpRoot g0).ne']
    have hgap : 0 < ε * (divval
        - p (Sum.inr (Sum.inr
            (Sum.inr (Sum.inr (d0, k0)))))) :=
      mul_pos hε (sub_pos.mpr hcon)
    rw [hsplit, hpt]
    linarith
  have hle := hopt alt halt_nonneg hval_alt
  have hgt : E.U i (planLeafWithDividends dm dl x)
      < E.U i (planLeafWithDividends dm dl alt) := by
    apply E.U_mono i
    · intro n g
      cases n with
      | inl _u =>
          show x (Sum.inl g) ≤ alt (Sum.inl g)
          simp only [halt_def, Pi.add_apply,
            rebalanceStrip1_root, add_zero]
          split_ifs <;> linarith [ht.le]
      | inr n =>
          cases n with
          | inl d =>
              have hplan := plan_add_rebalanceStrip1 dm dl x
                d0 k0 ε
              have hcoord : planLeafWithDividends dm dl alt
                    (Sum.inr (Sum.inl d)) g
                  = planLeafWithDividends dm dl x
                    (Sum.inr (Sum.inl d)) g := by
                show alt (Sum.inr (Sum.inl (d, g)))
                    + ∑ k, alt (Sum.inr (Sum.inr
                        (Sum.inr (Sum.inl k)))) * dm k d g
                  = x (Sum.inr (Sum.inl (d, g)))
                    + ∑ k, x (Sum.inr (Sum.inr
                        (Sum.inr (Sum.inl k)))) * dm k d g
                have h1 : alt (Sum.inr (Sum.inl (d, g)))
                    = (x + rebalanceStrip1 dl d0 k0 ε)
                      (Sum.inr (Sum.inl (d, g))) := by
                  simp [halt_def]
                have h2 : ∀ k, alt (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inl k))))
                    = (x + rebalanceStrip1 dl d0 k0 ε)
                      (Sum.inr (Sum.inr
                        (Sum.inr (Sum.inl k)))) := by
                  intro k
                  simp [halt_def]
                rw [h1, Finset.sum_congr rfl
                  (fun k _ => by rw [h2 k])]
                have h := congrFun (congrFun hplan
                  (Sum.inr (Sum.inl d))) g
                exact h
              rw [hcoord]
          | inr de =>
              obtain ⟨d, e⟩ := de
              have hplan := plan_add_rebalanceStrip1 dm dl x
                d0 k0 ε
              have hcoord : planLeafWithDividends dm dl alt
                    (Sum.inr (Sum.inr (d, e))) g
                  = planLeafWithDividends dm dl x
                    (Sum.inr (Sum.inr (d, e))) g := by
                show alt (Sum.inr (Sum.inr
                      (Sum.inl ((d, e), g))))
                    + ∑ k, alt (Sum.inr (Sum.inr
                        (Sum.inr (Sum.inr (d, k)))))
                        * dl k d e g
                  = x (Sum.inr (Sum.inr
                      (Sum.inl ((d, e), g))))
                    + ∑ k, x (Sum.inr (Sum.inr
                        (Sum.inr (Sum.inr (d, k)))))
                        * dl k d e g
                have h1 : alt (Sum.inr (Sum.inr
                      (Sum.inl ((d, e), g))))
                    = (x + rebalanceStrip1 dl d0 k0 ε)
                      (Sum.inr (Sum.inr
                        (Sum.inl ((d, e), g)))) := by
                  simp [halt_def]
                have h2 : ∀ k, alt (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inr (d, k)))))
                    = (x + rebalanceStrip1 dl d0 k0 ε)
                      (Sum.inr (Sum.inr
                        (Sum.inr (Sum.inr (d, k))))) := by
                  intro k
                  simp [halt_def]
                rw [h1, Finset.sum_congr rfl
                  (fun k _ => by rw [h2 k])]
                have h := congrFun (congrFun hplan
                  (Sum.inr (Sum.inr (d, e)))) g
                exact h
              rw [hcoord]
    · refine ⟨Sum.inl (), g0, ?_⟩
      show x (Sum.inl g0) < alt (Sum.inl g0)
      simp only [halt_def, Pi.add_apply,
        rebalanceStrip1_root, add_zero]
      simp [ht]
  linarith

/-- Root strip price equality under interiority and a
positive holding, composing the R9 replication bound
`strip0_price_le_dividend_value` by name with the reverse
replication above. -/
theorem strip0_price_eq_dividend_value_of_interior [DecidableEq L]
    (E : TreeEconomy I K D L G) (i : I)
    (p : CommodityLeaf G D L K -> ℝ)
    (x : CommodityLeaf G D L K -> ℝ)
    (dm : K -> D -> G -> ℝ) (dl : K -> D -> L -> G -> ℝ)
    (hdm : ∀ k d g, 0 ≤ dm k d g)
    (hx_nonneg : ∀ s, 0 ≤ x s)
    (hopt : ∀ x' : CommodityLeaf G D L K -> ℝ,
      (∀ s, 0 ≤ x' s) ->
      MaximumTheorem.val p x' ≤ MaximumTheorem.val p x ->
      E.U i (planLeafWithDividends dm dl x')
        ≤ E.U i (planLeafWithDividends dm dl x))
    (hpRoot : ∀ g, 0 < p (Sum.inl g))
    (k0 : K)
    (hhold : 0 < x (Sum.inr (Sum.inr
      (Sum.inr (Sum.inl k0)))))
    (hinterior : ∃ ε : ℝ, 0 < ε ∧ ∀ d g,
      ε * dm k0 d g ≤ x (Sum.inr (Sum.inl (d, g)))) :
    p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k0))))
      = ∑ d, ∑ g, midPricesLeaf p d g * dm k0 d g :=
  le_antisymm
    (strip0_price_le_dividend_value E i p x dm dl hdm
      hx_nonneg hopt hpRoot k0 hhold)
    (strip0_dividend_value_le_price_of_interior E i p x dm dl
      hx_nonneg hopt hpRoot k0 hinterior)

/-- Contingent strip price equality under interiority
below `d0` and a positive holding, composing
`strip1_price_le_dividend_value` by name with the reverse
replication above. -/
theorem strip1_price_eq_dividend_value_of_interior [DecidableEq L]
    (E : TreeEconomy I K D L G) (i : I)
    (p : CommodityLeaf G D L K -> ℝ)
    (x : CommodityLeaf G D L K -> ℝ)
    (dm : K -> D -> G -> ℝ) (dl : K -> D -> L -> G -> ℝ)
    (hdl : ∀ k d e g, 0 ≤ dl k d e g)
    (hx_nonneg : ∀ s, 0 ≤ x s)
    (hopt : ∀ x' : CommodityLeaf G D L K -> ℝ,
      (∀ s, 0 ≤ x' s) ->
      MaximumTheorem.val p x' ≤ MaximumTheorem.val p x ->
      E.U i (planLeafWithDividends dm dl x')
        ≤ E.U i (planLeafWithDividends dm dl x))
    (hpRoot : ∀ g, 0 < p (Sum.inl g))
    (d0 : D) (k0 : K)
    (hhold : 0 < x (Sum.inr (Sum.inr
      (Sum.inr (Sum.inr (d0, k0))))))
    (hinterior : ∃ ε : ℝ, 0 < ε ∧ ∀ e g,
      ε * dl k0 d0 e g
        ≤ x (Sum.inr (Sum.inr (Sum.inl ((d0, e), g))))) :
    p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d0, k0)))))
      = ∑ e, ∑ g, leafPrices p d0 e g * dl k0 d0 e g :=
  le_antisymm
    (strip1_price_le_dividend_value E i p x dm dl hdl
      hx_nonneg hopt hpRoot d0 k0 hhold)
    (strip1_dividend_value_le_price_of_interior E i p x dm dl
      hx_nonneg hopt hpRoot d0 k0 hinterior)

/-- At root strip price equality, every rebalancing trade,
purchase or resale, is value neutral with unchanged plan:
resale proceeds exactly buy the dividend bundle. -/
theorem resaleStrip0_neutral_of_price_eq
    (p : CommodityLeaf G D L K -> ℝ)
    (dm : K -> D -> G -> ℝ) (dl : K -> D -> L -> G -> ℝ)
    (x : CommodityLeaf G D L K -> ℝ) (k0 : K) (ε : ℝ)
    (heq : p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k0))))
      = ∑ d, ∑ g, midPricesLeaf p d g * dm k0 d g) :
    MaximumTheorem.val p (x + rebalanceStrip0 L dm k0 ε)
        = MaximumTheorem.val p x
      ∧ planLeafWithDividends dm dl
            (x + rebalanceStrip0 L dm k0 ε)
          = planLeafWithDividends dm dl x := by
  refine ⟨?_, plan_add_rebalanceStrip0 dm dl x k0 ε⟩
  rw [val_add_bundle, val_rebalanceStrip0, heq]
  simp

/-- At contingent strip price equality, every rebalancing
trade below `d0`, purchase or resale, is value neutral
with unchanged plan. -/
theorem resaleStrip1_neutral_of_price_eq
    (p : CommodityLeaf G D L K -> ℝ)
    (dm : K -> D -> G -> ℝ) (dl : K -> D -> L -> G -> ℝ)
    (x : CommodityLeaf G D L K -> ℝ) (d0 : D) (k0 : K)
    (ε : ℝ)
    (heq : p (Sum.inr (Sum.inr
          (Sum.inr (Sum.inr (d0, k0)))))
        = ∑ e, ∑ g, leafPrices p d0 e g * dl k0 d0 e g) :
    MaximumTheorem.val p (x + rebalanceStrip1 dl d0 k0 ε)
        = MaximumTheorem.val p x
      ∧ planLeafWithDividends dm dl
            (x + rebalanceStrip1 dl d0 k0 ε)
          = planLeafWithDividends dm dl x := by
  refine ⟨?_, plan_add_rebalanceStrip1 dm dl x d0 k0 ε⟩
  rw [val_add_bundle, val_rebalanceStrip1, heq]
  simp

/-- Zero-sum root strip resale across households preserves
every aggregate coordinate, hence exact clearing, and
preserves each household plan. Buyers pay sellers; strip
and intermediate goods aggregates cancel exactly. -/
theorem resaleStrip0_zero_sum
    (dm : K -> D -> G -> ℝ) (dl : K -> D -> L -> G -> ℝ)
    (x : I -> CommodityLeaf G D L K -> ℝ) (k0 : K)
    (ε : I -> ℝ) (hsum : ∑ i, ε i = 0) :
    (∀ s, (∑ i, (x i + rebalanceStrip0 L dm k0 (ε i)) s)
        = ∑ i, x i s)
      ∧ ∀ i, planLeafWithDividends dm dl
            (x i + rebalanceStrip0 L dm k0 (ε i))
          = planLeafWithDividends dm dl (x i) := by
  refine ⟨fun s => ?_,
    fun i => plan_add_rebalanceStrip0 dm dl (x i) k0 (ε i)⟩
  have hreb : (∑ i, rebalanceStrip0 L dm k0 (ε i) s) = 0 := by
    cases s with
    | inl g =>
        simp [rebalanceStrip0_root]
    | inr s =>
        cases s with
        | inl dg =>
            obtain ⟨d, g⟩ := dg
            simp only [rebalanceStrip0_mid]
            have h : (∑ i, -(ε i * dm k0 d g))
                = -(∑ i, ε i) * dm k0 d g := by
              rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
              ring
            rw [h, hsum]
            simp
        | inr s =>
            cases s with
            | inl deg =>
                obtain ⟨⟨d, e⟩, g⟩ := deg
                simp [rebalanceStrip0_leaf]
            | inr s =>
                cases s with
                | inl k =>
                    simp only [rebalanceStrip0_strip0]
                    by_cases hk : k = k0
                    · subst hk
                      simp only [↓reduceIte]
                      exact hsum
                    · simp [hk]
                | inr dk =>
                    obtain ⟨d, k⟩ := dk
                    simp [rebalanceStrip0_strip1]
  have hsplit : (∑ i, (x i + rebalanceStrip0 L dm k0 (ε i)) s)
      = (∑ i, x i s)
        + ∑ i, rebalanceStrip0 L dm k0 (ε i) s := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      simp [Pi.add_apply]
  rw [hsplit, hreb, add_zero]

/-- Zero-sum contingent strip resale below `d0` across
households preserves every aggregate coordinate, hence
exact clearing, and preserves each household plan. -/
theorem resaleStrip1_zero_sum
    (dm : K -> D -> G -> ℝ) (dl : K -> D -> L -> G -> ℝ)
    (x : I -> CommodityLeaf G D L K -> ℝ) (d0 : D) (k0 : K)
    (ε : I -> ℝ) (hsum : ∑ i, ε i = 0) :
    (∀ s, (∑ i, (x i + rebalanceStrip1 dl d0 k0 (ε i)) s)
        = ∑ i, x i s)
      ∧ ∀ i, planLeafWithDividends dm dl
            (x i + rebalanceStrip1 dl d0 k0 (ε i))
          = planLeafWithDividends dm dl (x i) := by
  refine ⟨fun s => ?_,
    fun i => plan_add_rebalanceStrip1 dm dl (x i) d0 k0
      (ε i)⟩
  have hreb : (∑ i, rebalanceStrip1 dl d0 k0 (ε i) s)
      = 0 := by
    cases s with
    | inl g =>
        simp [rebalanceStrip1_root]
    | inr s =>
        cases s with
        | inl dg =>
            obtain ⟨d, g⟩ := dg
            simp [rebalanceStrip1_mid]
        | inr s =>
            cases s with
            | inl deg =>
                obtain ⟨⟨d, e⟩, g⟩ := deg
                simp only [rebalanceStrip1_leaf]
                by_cases hd : d = d0
                · obtain rfl : d = d0 := hd
                  simp only [↓reduceIte]
                  have h : (∑ i, -(ε i * dl k0 d e g))
                      = -(∑ i, ε i) * dl k0 d e g := by
                    rw [Finset.sum_neg_distrib,
                      ← Finset.sum_mul]
                    ring
                  rw [h, hsum]
                  simp
                · simp [hd]
            | inr s =>
                cases s with
                | inl k =>
                    simp [rebalanceStrip1_strip0]
                | inr dk =>
                    obtain ⟨d, k⟩ := dk
                    simp only [rebalanceStrip1_strip1]
                    by_cases h : d = d0 ∧ k = k0
                    · obtain ⟨rfl, rfl⟩ := h
                      simp only [true_and, ite_true]
                      exact hsum
                    · simp [h]
  have hsplit : (∑ i,
        (x i + rebalanceStrip1 dl d0 k0 (ε i)) s)
      = (∑ i, x i s)
        + ∑ i, rebalanceStrip1 dl d0 k0 (ε i) s := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      simp [Pi.add_apply]
  rw [hsplit, hreb, add_zero]

/-- R10 headline, PROVED as stated under `jointLeafBoxLarge`
and PARTIAL as resale and rebalancing. Composing
`jointLeaf_boxLarge_equilibrium_exists` by name: the joint
leaf equilibrium tuple with positive root, intermediate and
leaf goods prices, strip prices at most dividend value,
budget exhaustion, unboxed optimality, exact root,
intermediate and leaf goods clearing, exact clearing of
every enlarged commodity after reallocation, and sector
investment equal to required minima; and, conditional on
interiority at any one household for a strip, strip price
equality with dividend value for that strip, with resale
and rebalancing neutrality at equality and zero-sum resale
preserving aggregates and plans. Interiority is a named
conditional hypothesis inside the conclusion, not derived
and not asserted at the equilibrium allocation. Sequential
spot resale, intermediate node budgets and Euler equations
remain OPEN, and sector profit receiver, output buyer and
investment supplier are NOWHERE. -/
theorem jointLeaf_interior_strip_equality [DecidableEq L]
    (J : JointLeafEconomy I K D L G)
    (hM : jointLeafBoxLarge J) :
    ∃ (p : CommodityLeaf G D L K -> ℝ)
      (z : K -> TreeTuple D L G)
      (x : I -> CommodityLeaf G D L K -> ℝ),
      p ∈ GEOverlap.priceSimplex (CommodityLeaf G D L K) ∧
      (∀ g, 0 < p (Sum.inl g)) ∧
      (∀ d g, 0 < p (Sum.inr (Sum.inl (d, g)))) ∧
      (∀ d e g,
        0 < p (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))) ∧
      (∀ k, p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
        ≤ ∑ d, ∑ g, midPricesLeaf p d g
            * sectorOutMid z k d g) ∧
      (∀ d k, p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
        ≤ ∑ e, ∑ g, (leafPrices p) d e g
            * sectorOutLeaf z k d e g) ∧
      (∀ i, MaximumTheorem.val p (x i)
        = jointLeafWealth J p z i) ∧
      (∀ i (x' : CommodityLeaf G D L K -> ℝ),
        (∀ s, 0 ≤ x' s) ->
        MaximumTheorem.val p x' ≤ jointLeafWealth J p z i ->
        J.E.U i (planLeafWithDividends
            (sectorOutMid z) (sectorOutLeaf z) x')
          ≤ J.E.U i (planLeafWithDividends
              (sectorOutMid z) (sectorOutLeaf z) (x i))) ∧
      (∀ g, (∑ i, x i (Sum.inl g)) + ∑ k, (z k).2.2.1 g
        = ∑ i, J.E.omegaRoot i g) ∧
      (∀ d g, (∑ i, x i (Sum.inr (Sum.inl (d, g))))
          + ∑ k, (z k).2.2.2.1 d g
        = ∑ i, J.E.omegaMid i d g) ∧
      (∀ d e g, (∑ i, x i
            (Sum.inr (Sum.inr (Sum.inl ((d, e), g)))))
        = ∑ i, J.E.endowLeaf i d e g) ∧
      (∀ s, jointLeafExcess J (jointLeafReallocate J p x) z s
        = 0) ∧
      (∀ k, (∀ g, (z k).2.2.1 g
          = reqRoot J.S.Δ (fun _ => J.S.stockRoot k)
              (fun _ => (z k).1) k g)
        ∧ ∀ d g, (z k).2.2.2.1 d g
            = reqMid J.S.Δ (fun _ => (z k).1)
                (fun _ => (z k).2.1) k d g) ∧
      (∀ k, (∃ i ε, 0 < ε ∧ ∀ d g,
          ε * sectorOutMid z k d g
            ≤ x i (Sum.inr (Sum.inl (d, g)))) ->
        p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
          = ∑ d, ∑ g, midPricesLeaf p d g
              * sectorOutMid z k d g) ∧
      (∀ d k, (∃ i ε, 0 < ε ∧ ∀ e g,
          ε * sectorOutLeaf z k d e g
            ≤ x i (Sum.inr (Sum.inr
                (Sum.inl ((d, e), g))))) ->
        p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
          = ∑ e, ∑ g, (leafPrices p) d e g
              * sectorOutLeaf z k d e g) ∧
      (∀ k, p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
            = ∑ d, ∑ g, midPricesLeaf p d g
                * sectorOutMid z k d g ->
          ∀ i ε, MaximumTheorem.val p
                (x i + rebalanceStrip0 L (sectorOutMid z) k ε)
              = MaximumTheorem.val p (x i)
            ∧ planLeafWithDividends (sectorOutMid z)
                  (sectorOutLeaf z)
                  (x i + rebalanceStrip0 L (sectorOutMid z) k ε)
                = planLeafWithDividends (sectorOutMid z)
                    (sectorOutLeaf z) (x i)) ∧
      (∀ d k, p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
            = ∑ e, ∑ g, (leafPrices p) d e g
                * sectorOutLeaf z k d e g ->
          ∀ i ε, MaximumTheorem.val p
                (x i + rebalanceStrip1 (sectorOutLeaf z)
                  d k ε)
              = MaximumTheorem.val p (x i)
            ∧ planLeafWithDividends (sectorOutMid z)
                  (sectorOutLeaf z)
                  (x i + rebalanceStrip1 (sectorOutLeaf z)
                    d k ε)
                = planLeafWithDividends (sectorOutMid z)
                    (sectorOutLeaf z) (x i)) ∧
      (∀ k (ε : I -> ℝ), (∑ i, ε i) = 0 ->
        (∀ s, (∑ i, (x i
              + rebalanceStrip0 L (sectorOutMid z) k (ε i)) s)
            = ∑ i, x i s)
          ∧ ∀ i, planLeafWithDividends (sectorOutMid z)
                (sectorOutLeaf z)
                (x i + rebalanceStrip0 L (sectorOutMid z) k
                  (ε i))
              = planLeafWithDividends (sectorOutMid z)
                  (sectorOutLeaf z) (x i)) ∧
      (∀ d k (ε : I -> ℝ), (∑ i, ε i) = 0 ->
        (∀ s, (∑ i, (x i
              + rebalanceStrip1 (sectorOutLeaf z) d k
                (ε i)) s)
            = ∑ i, x i s)
          ∧ ∀ i, planLeafWithDividends (sectorOutMid z)
                (sectorOutLeaf z)
                (x i + rebalanceStrip1 (sectorOutLeaf z) d k
                  (ε i))
              = planLeafWithDividends (sectorOutMid z)
                  (sectorOutLeaf z) (x i)) := by
  obtain ⟨p, z, x, hp, _hsector, hhouse, _hexcess, _hwal,
    _hx_lt, hprice_root, hprice_mid, hprice_leaf,
    _hdich0, _hdich1, hstrip0_le, hstrip1_le,
    hexhaust, hunboxed, hroot_exact, hmid_exact,
    hleaf_exact, _hleaf_value_pos, _hrealloc_lt,
    _hrealloc_val, _hrealloc_plan, hrealloc_excess,
    _hrealloc_agg_mid, _hrealloc_agg_leaf,
    hinvestment_req⟩ :=
    jointLeaf_boxLarge_equilibrium_exists J hM
  refine ⟨p, z, x, hp, hprice_root, hprice_mid,
    hprice_leaf, hstrip0_le, hstrip1_le, hexhaust, hunboxed,
    hroot_exact, hmid_exact, hleaf_exact, hrealloc_excess,
    hinvestment_req, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hinterior
    obtain ⟨i, ε, hε, hgoods⟩ := hinterior
    refine le_antisymm (hstrip0_le k) ?_
    exact strip0_dividend_value_le_price_of_interior J.E i p
      (x i) (sectorOutMid z) (sectorOutLeaf z)
      (fun s => ((hhouse i).2.1.1 s).1)
      (fun x' hx' hval => hunboxed i x' hx'
        (by rw [← hexhaust i]; exact hval))
      hprice_root k ⟨ε, hε, hgoods⟩
  · intro d k hinterior
    obtain ⟨i, ε, hε, hgoods⟩ := hinterior
    refine le_antisymm (hstrip1_le d k) ?_
    exact strip1_dividend_value_le_price_of_interior J.E i p
      (x i) (sectorOutMid z) (sectorOutLeaf z)
      (fun s => ((hhouse i).2.1.1 s).1)
      (fun x' hx' hval => hunboxed i x' hx'
        (by rw [← hexhaust i]; exact hval))
      hprice_root d k ⟨ε, hε, hgoods⟩
  · intro k heq i ε
    exact resaleStrip0_neutral_of_price_eq p
      (sectorOutMid z) (sectorOutLeaf z) (x i) k ε heq
  · intro d k heq i ε
    exact resaleStrip1_neutral_of_price_eq p
      (sectorOutMid z) (sectorOutLeaf z) (x i) d k ε heq
  · intro k ε hsum
    exact resaleStrip0_zero_sum (sectorOutMid z)
      (sectorOutLeaf z) x k ε hsum
  · intro d k ε hsum
    exact resaleStrip1_zero_sum (sectorOutMid z)
      (sectorOutLeaf z) x d k ε hsum

/-- R10 witness, applying
`jointLeaf_interior_strip_equality` by name to
`jointLeafWitnessEconomy` with
`jointLeafWitness_boxLarge` and retaining positive goods
prices, exact clearing against aggregate endowment `2`,
strip prices at most dividend value, the conditional
interiority to strip
equality implications, resale neutrality at equality, and
zero-sum resale preserving aggregates and plans.
Interiority at the witness allocation is not asserted, and
no unique price is claimed. -/
theorem jointLeaf_interior_witness :
    ∃ (p : CommodityLeaf Unit Bool Bool Unit -> ℝ)
      (z : Unit -> TreeTuple Bool Bool Unit)
      (x : Fin 2 -> CommodityLeaf Unit Bool Bool Unit -> ℝ),
      p ∈ GEOverlap.priceSimplex
          (CommodityLeaf Unit Bool Bool Unit) ∧
      (∀ g, 0 < p (Sum.inl g)) ∧
      (∀ d g, 0 < p (Sum.inr (Sum.inl (d, g)))) ∧
      (∀ d e g,
        0 < p (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))) ∧
      (∀ k, p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
        ≤ ∑ d, ∑ g, midPricesLeaf p d g
            * sectorOutMid z k d g) ∧
      (∀ d k, p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
        ≤ ∑ e, ∑ g, (leafPrices p) d e g
            * sectorOutLeaf z k d e g) ∧
      (∀ g, (∑ i, x i (Sum.inl g)) + ∑ k, (z k).2.2.1 g
        = 2) ∧
      (∀ d g, (∑ i, x i (Sum.inr (Sum.inl (d, g))))
          + ∑ k, (z k).2.2.2.1 d g = 2) ∧
      (∀ d e g, (∑ i, x i
            (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))) = 2) ∧
      (∀ k, (∃ i ε, 0 < ε ∧ ∀ d g,
          ε * sectorOutMid z k d g
            ≤ x i (Sum.inr (Sum.inl (d, g)))) ->
        p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
          = ∑ d, ∑ g, midPricesLeaf p d g
              * sectorOutMid z k d g) ∧
      (∀ d k, (∃ i ε, 0 < ε ∧ ∀ e g,
          ε * sectorOutLeaf z k d e g
            ≤ x i (Sum.inr (Sum.inr
                (Sum.inl ((d, e), g))))) ->
        p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
          = ∑ e, ∑ g, (leafPrices p) d e g
              * sectorOutLeaf z k d e g) ∧
      (∀ k (ε : Fin 2 -> ℝ), (∑ i, ε i) = 0 ->
        (∀ s, (∑ i, (x i
              + rebalanceStrip0 Bool (sectorOutMid z) k (ε i)) s)
            = ∑ i, x i s)
          ∧ ∀ i, planLeafWithDividends (sectorOutMid z)
                (sectorOutLeaf z)
                (x i + rebalanceStrip0 Bool (sectorOutMid z) k
                  (ε i))
              = planLeafWithDividends (sectorOutMid z)
                  (sectorOutLeaf z) (x i)) ∧
      jointLeafWitnessEconomy.M = 10 ∧
      (∀ i k, leafWitnessEconomy.theta i k = 1 / 2) := by
  obtain ⟨p, z, x, hp, hprice_root, hprice_mid,
    hprice_leaf, hstrip0_le, hstrip1_le, _hexhaust,
    _hunboxed, hroot_exact, hmid_exact, hleaf_exact,
    _hrealloc_excess, _hinvestment_req, heq0, heq1,
    _hneutral0, _hneutral1, hzero0, _hzero1⟩ :=
    jointLeaf_interior_strip_equality
      jointLeafWitnessEconomy jointLeafWitness_boxLarge
  refine ⟨p, z, x, hp, hprice_root, hprice_mid,
    hprice_leaf, hstrip0_le, hstrip1_le, ?_, ?_, ?_,
    heq0, heq1, hzero0, rfl, fun i k => rfl⟩
  · intro g
    have h := hroot_exact g
    simpa [jointLeafWitnessEconomy, leafWitnessEconomy,
      witnessEconomy, Fin.sum_univ_two] using h
  · intro d g
    have h := hmid_exact d g
    simpa [jointLeafWitnessEconomy, leafWitnessEconomy,
      witnessEconomy, Fin.sum_univ_two] using h
  · intro d e g
    have h := hleaf_exact d e g
    simpa [jointLeafWitnessEconomy, leafWitnessEconomy,
      Fin.sum_univ_two] using h

/-- Standalone equality witness and NEGATIVE, exactly one
named hypothesis dropped between them: interiority.
Witness form: unit dividends, root price `4`, intermediate
and leaf prices `1`, root strip price `2` equal to dividend
value `2`, chosen intermediate goods `1` at both nodes,
strip holding `1`, unboxed optimal, interiority at scale
`1 / 2`. NEGATIVE form: root, intermediate and leaf prices
`1`, root strip price `1` strictly below dividend value
`2`, chosen intermediate goods `0`, strip holding `1`,
unboxed optimal with positive holding, interiority fails
at every positive scale, and equality fails. Scope: this
shows interiority is load-bearing for the reverse
replication, not that equality can never hold without it. -/
theorem strip0_interiority_witness_and_NEGATIVE :
    (∃ (p x : CommodityLeaf Unit Bool Bool Unit -> ℝ),
      (∀ s, 0 ≤ x s) ∧
      (∀ x' : CommodityLeaf Unit Bool Bool Unit -> ℝ,
        (∀ s, 0 ≤ x' s) ->
        MaximumTheorem.val p x' ≤ MaximumTheorem.val p x ->
        witnessEconomy.U 0 (planLeafWithDividends
            (fun _ _ _ => 1) (fun _ _ _ _ => 1) x')
          ≤ witnessEconomy.U 0 (planLeafWithDividends
              (fun _ _ _ => 1) (fun _ _ _ _ => 1) x)) ∧
      (∀ g, 0 < p (Sum.inl g)) ∧
      0 < x (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ d g,
        ε * (1 : ℝ) ≤ x (Sum.inr (Sum.inl (d, g)))) ∧
      p (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))) = 2 ∧
      p (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))
        = ∑ d, ∑ g, midPricesLeaf p d g * 1) ∧
    (∃ (p x : CommodityLeaf Unit Bool Bool Unit -> ℝ),
      (∀ s, 0 ≤ x s) ∧
      (∀ x' : CommodityLeaf Unit Bool Bool Unit -> ℝ,
        (∀ s, 0 ≤ x' s) ->
        MaximumTheorem.val p x' ≤ MaximumTheorem.val p x ->
        witnessEconomy.U 0 (planLeafWithDividends
            (fun _ _ _ => 1) (fun _ _ _ _ => 1) x')
          ≤ witnessEconomy.U 0 (planLeafWithDividends
              (fun _ _ _ => 1) (fun _ _ _ _ => 1) x)) ∧
      (∀ g, 0 < p (Sum.inl g)) ∧
      0 < x (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))) ∧
      ¬ (∃ ε : ℝ, 0 < ε ∧ ∀ d g,
        ε * (1 : ℝ) ≤ x (Sum.inr (Sum.inl (d, g)))) ∧
      p (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))) = 1 ∧
      (∑ d, ∑ g, midPricesLeaf p d g * 1) = 2 ∧
      p (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))
        ≠ ∑ d, ∑ g, midPricesLeaf p d g * 1) := by
  constructor
  · refine ⟨fun s => match s with
        | Sum.inl _ => 4
        | Sum.inr (Sum.inl _) => 1
        | Sum.inr (Sum.inr (Sum.inl _)) => 1
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 2
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => 1,
      fun s => match s with
        | Sum.inl _ => 0
        | Sum.inr (Sum.inl _) => 1
        | Sum.inr (Sum.inr (Sum.inl _)) => 0
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 1
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => 0,
      ?_, ?_, fun g => by norm_num, by norm_num,
      ⟨1 / 2, by norm_num, fun d g => by norm_num⟩,
      rfl, ?_⟩
    · intro s
      cases s with
      | inl g => norm_num
      | inr s =>
          cases s with
          | inl dg => norm_num
          | inr s =>
              cases s with
              | inl deg => norm_num
              | inr s =>
                  cases s with
                  | inl k => norm_num
                  | inr dk => norm_num
    · intro x' hx' hval
      have hval' : 4 * x' (Sum.inl ())
          + x' (Sum.inr (Sum.inl (false, ())))
          + x' (Sum.inr (Sum.inl (true, ())))
          + x' (Sum.inr (Sum.inr (Sum.inl ((false, false), ()))))
          + x' (Sum.inr (Sum.inr (Sum.inl ((false, true), ()))))
          + x' (Sum.inr (Sum.inr (Sum.inl ((true, false), ()))))
          + x' (Sum.inr (Sum.inr (Sum.inl ((true, true), ()))))
          + 2 * x' (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))
          + x' (Sum.inr (Sum.inr
              (Sum.inr (Sum.inr (false, ())))))
          + x' (Sum.inr (Sum.inr
              (Sum.inr (Sum.inr (true, ())))))
          ≤ 4 := by
        have h := hval
        rw [val_extendedLeafGoods, val_extendedLeafGoods] at h
        simp [valueLeafGoods, valueOf, midValue, leafValue,
          rootValue, claimPortfolioValue] at h
        linarith
      have hU : witnessEconomy.U 0 (planLeafWithDividends
            (fun _ _ _ => (1 : ℝ)) (fun _ _ _ _ => 1) x')
          = 4 * x' (Sum.inl ())
            + 2 * (x' (Sum.inr (Sum.inl (false, ())))
                + x' (Sum.inr (Sum.inr
                    (Sum.inr (Sum.inl ())))))
            + 2 * (x' (Sum.inr (Sum.inl (true, ())))
                + x' (Sum.inr (Sum.inr
                    (Sum.inr (Sum.inl ())))))
            + (1 / 4)
              * (x' (Sum.inr (Sum.inr
                    (Sum.inl ((false, false), ()))))
                  + x' (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inr (false, ())))))
                + (x' (Sum.inr (Sum.inr
                      (Sum.inl ((false, true), ()))))
                    + x' (Sum.inr (Sum.inr
                        (Sum.inr (Sum.inr (false, ()))))))
                + (x' (Sum.inr (Sum.inr
                      (Sum.inl ((true, false), ()))))
                    + x' (Sum.inr (Sum.inr
                        (Sum.inr (Sum.inr (true, ()))))))
                + (x' (Sum.inr (Sum.inr
                      (Sum.inl ((true, true), ()))))
                    + x' (Sum.inr (Sum.inr
                        (Sum.inr (Sum.inr (true, ()))))))) := by
        simp [witnessEconomy, planLeafWithDividends]
        ring
      have hUx : witnessEconomy.U 0 (planLeafWithDividends
            (fun _ _ _ => (1 : ℝ)) (fun _ _ _ _ => 1)
            (fun s : CommodityLeaf Unit Bool Bool Unit =>
              match s with
              | Sum.inl _ => (0 : ℝ)
              | Sum.inr (Sum.inl _) => 1
              | Sum.inr (Sum.inr (Sum.inl _)) => 0
              | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 1
              | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => 0))
          = 8 := by
        simp [witnessEconomy, planLeafWithDividends]
        norm_num
      rw [hU, hUx]
      have h0 := hx' (Sum.inl ())
      have h1 := hx' (Sum.inr (Sum.inl (false, ())))
      have h2 := hx' (Sum.inr (Sum.inl (true, ())))
      have h3 := hx' (Sum.inr (Sum.inr
        (Sum.inl ((false, false), ()))))
      have h4 := hx' (Sum.inr (Sum.inr
        (Sum.inl ((false, true), ()))))
      have h5 := hx' (Sum.inr (Sum.inr
        (Sum.inl ((true, false), ()))))
      have h6 := hx' (Sum.inr (Sum.inr
        (Sum.inl ((true, true), ()))))
      have h7 := hx' (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))
      have h8 := hx' (Sum.inr (Sum.inr
        (Sum.inr (Sum.inr (false, ())))))
      have h9 := hx' (Sum.inr (Sum.inr
        (Sum.inr (Sum.inr (true, ())))))
      linarith
    · simp only [midPricesLeaf]
      norm_num
  · refine ⟨fun s => match s with
        | Sum.inl _ => 1
        | Sum.inr (Sum.inl _) => 1
        | Sum.inr (Sum.inr (Sum.inl _)) => 1
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 1
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => 1,
      fun s => match s with
        | Sum.inl _ => 0
        | Sum.inr (Sum.inl _) => 0
        | Sum.inr (Sum.inr (Sum.inl _)) => 0
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 1
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => 0,
      ?_, ?_, fun g => by norm_num, by norm_num, ?_,
      rfl, by simp only [midPricesLeaf]; norm_num,
      by simp only [midPricesLeaf]; norm_num⟩
    · intro s
      cases s with
      | inl g => norm_num
      | inr s =>
          cases s with
          | inl dg => norm_num
          | inr s =>
              cases s with
              | inl deg => norm_num
              | inr s =>
                  cases s with
                  | inl k => norm_num
                  | inr dk => norm_num
    · intro x' hx' hval
      have hval' : x' (Sum.inl ())
          + x' (Sum.inr (Sum.inl (false, ())))
          + x' (Sum.inr (Sum.inl (true, ())))
          + x' (Sum.inr (Sum.inr (Sum.inl ((false, false), ()))))
          + x' (Sum.inr (Sum.inr (Sum.inl ((false, true), ()))))
          + x' (Sum.inr (Sum.inr (Sum.inl ((true, false), ()))))
          + x' (Sum.inr (Sum.inr (Sum.inl ((true, true), ()))))
          + x' (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))
          + x' (Sum.inr (Sum.inr
              (Sum.inr (Sum.inr (false, ())))))
          + x' (Sum.inr (Sum.inr
              (Sum.inr (Sum.inr (true, ())))))
          ≤ 1 := by
        have h := hval
        rw [val_extendedLeafGoods, val_extendedLeafGoods] at h
        simp [valueLeafGoods, valueOf, midValue, leafValue,
          rootValue, claimPortfolioValue] at h
        linarith
      have hU : witnessEconomy.U 0 (planLeafWithDividends
            (fun _ _ _ => (1 : ℝ)) (fun _ _ _ _ => 1) x')
          = 4 * x' (Sum.inl ())
            + 2 * (x' (Sum.inr (Sum.inl (false, ())))
                + x' (Sum.inr (Sum.inr
                    (Sum.inr (Sum.inl ())))))
            + 2 * (x' (Sum.inr (Sum.inl (true, ())))
                + x' (Sum.inr (Sum.inr
                    (Sum.inr (Sum.inl ())))))
            + (1 / 4)
              * (x' (Sum.inr (Sum.inr
                    (Sum.inl ((false, false), ()))))
                  + x' (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inr (false, ())))))
                + (x' (Sum.inr (Sum.inr
                      (Sum.inl ((false, true), ()))))
                    + x' (Sum.inr (Sum.inr
                        (Sum.inr (Sum.inr (false, ()))))))
                + (x' (Sum.inr (Sum.inr
                      (Sum.inl ((true, false), ()))))
                    + x' (Sum.inr (Sum.inr
                        (Sum.inr (Sum.inr (true, ()))))))
                + (x' (Sum.inr (Sum.inr
                      (Sum.inl ((true, true), ()))))
                    + x' (Sum.inr (Sum.inr
                        (Sum.inr (Sum.inr (true, ()))))))) := by
        simp [witnessEconomy, planLeafWithDividends]
        ring
      have hUx : witnessEconomy.U 0 (planLeafWithDividends
            (fun _ _ _ => (1 : ℝ)) (fun _ _ _ _ => 1)
            (fun s : CommodityLeaf Unit Bool Bool Unit =>
              match s with
              | Sum.inl _ => (0 : ℝ)
              | Sum.inr (Sum.inl _) => 0
              | Sum.inr (Sum.inr (Sum.inl _)) => 0
              | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 1
              | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => 0))
          = 4 := by
        simp [witnessEconomy, planLeafWithDividends]
        norm_num
      rw [hU, hUx]
      have h0 := hx' (Sum.inl ())
      have h1 := hx' (Sum.inr (Sum.inl (false, ())))
      have h2 := hx' (Sum.inr (Sum.inl (true, ())))
      have h3 := hx' (Sum.inr (Sum.inr
        (Sum.inl ((false, false), ()))))
      have h4 := hx' (Sum.inr (Sum.inr
        (Sum.inl ((false, true), ()))))
      have h5 := hx' (Sum.inr (Sum.inr
        (Sum.inl ((true, false), ()))))
      have h6 := hx' (Sum.inr (Sum.inr
        (Sum.inl ((true, true), ()))))
      have h7 := hx' (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))
      have h8 := hx' (Sum.inr (Sum.inr
        (Sum.inr (Sum.inr (false, ())))))
      have h9 := hx' (Sum.inr (Sum.inr
        (Sum.inr (Sum.inr (true, ())))))
      linarith
    · rintro ⟨ε, hε, hgoods⟩
      have h := hgoods false ()
      norm_num at h
      linarith

/-! R10 closing limits. Proved in this round: reverse
replication for both strips under named scaled interiority
of chosen goods, strip price equality under interiority
with a positive holding standalone and under interiority
alone at the joint leaf equilibrium composing
`jointLeaf_boxLarge_equilibrium_exists` by name, explicit
rebalancing and resale bundle trades with plan unchanged
and value exactly trade size times price less dividend
value, feasibility bounds for purchase and resale
directions, value neutrality and unchanged plan at
equality, zero-sum resale across households preserving
every aggregate coordinate and each plan, the witness
applying the headline by name, the standalone equality
witness, and the interiority NEGATIVE with exactly that
hypothesis dropped. PARTIAL as resale and rebalancing and
OPEN: deriving interiority at the equilibrium allocation
from primitives, sequential spot resale after a shock is
known with intermediate node budgets, borrowing constraints
and Euler equations, resale price formation at intermediate
nodes, and receivers for sector profit, output buyers and
investment suppliers. No quantity is paid twice: at
equality resale proceeds exactly buy the dividend bundle
and cancel, zero-sum resale aggregates cancel exactly, the
strip price gap where interiority fails remains NOWHERE,
and sector profit remains accounting only with profit
receiver, output buyer and investment supplier NOWHERE. -/

/-! ### Sharp dichotomy, intermediate node accounting and
profit incidence round (R11)

Status: PROVED as stated, PARTIAL as sequential resale, as
intermediate node budgets and as a firm equilibrium. This
round does not derive interiority from the current
primitives and does not add an essentiality or Inada
primitive. Aggregate clearing does not imply that one
household holds a positive multiple of the dividend bundle
in intermediate or leaf goods: households can specialise
across nodes, each at a corner in a different node, while
every aggregate coordinate clears exactly. The strict
example below proves that a strict strip discount can
occur under exact clearing, unboxed optimality, sector
profit maximality and budget exhaustion in this model.
Whether interiority should be imposed by a new primitive
is a modelling decision, not a theorem of the current
primitives, and no such primitive is smuggled in here.

Sharp dichotomy. The new variational step is partial
replication on the held support. If a household holds
positive intermediate goods on a finite set `A` of
intermediate coordinates, selling a small multiple of the
dividend bundle only on `A` and buying the root strip
keeps the plan unchanged on `A`, raises it off `A`, and
therefore optimality forces the value of the dividend
bundle on `A` to be at most the strip price
(`strip0_partial_replication_le_price`, and the contingent
form `strip1_partial_replication_le_price`). Taking `A` to
be the household support gives, at the joint leaf
equilibrium, partial dividend value at most strip price
at most full dividend value for every household. Hence
for every strip exactly one price case holds: equality
with full dividend value, or a strict discount in which
every household is at a corner in at least one coordinate
with positive sector output, and the discount gap is at
most the missed dividend value on that household corner
coordinates. The corner conclusion is asserted only in
the strict branch: equality is not asserted to imply
interiority, and the standalone
`strip0_equality_with_corner_witness` shows equality with
a corner is consistent with unboxed optimality, so the
dichotomy is a price dichotomy, not a claim that corners
occur only under a strict discount. Interiority still
implies equality, composing
`strip0_dividend_value_le_price_of_interior` and
`strip1_dividend_value_le_price_of_interior` by name.

Overlap audit, exact names reused. The headline composes
`jointLeaf_boxLarge_equilibrium_exists` by name and
retains its sector feasibility, sector profit maximality
and nonnegative profit conjuncts, which the R10 headline
statement dropped. It reuses `sectorOutMid`,
`sectorOutLeaf`, `midPricesLeaf`, `leafPrices`,
`rootPricesLeaf`, `planLeafWithDividends`,
`jointLeafWealth`, `jointLeafExcess`,
`jointLeafReallocate`, `sectorProfit`, `treeTupleSet`,
`mem_treeTupleSet`, `val_extendedLeafGoods`,
`rebalanceStrip0`, `rebalanceStrip1`,
`resaleStrip0_neutral_of_price_eq`,
`resaleStrip1_neutral_of_price_eq`,
`resaleStrip0_zero_sum`, `resaleStrip1_zero_sum` and the
two interiority lemmas above, all by name. The witness
applies the R11 headline by name to
`jointLeafWitnessEconomy` with `jointLeafWitness_boxLarge`.

Intermediate node accounting, not a sequential budget.
`rootNodeSpend` and `midNodeSpend` split root Arrow
spending into a root leg and one leg below each
intermediate node; `rootNodeResources` and
`midNodeResources` split joint leaf wealth the same way.
The two decomposition identities and budget exhaustion
give one accounting identity: root leg net spending plus
the sum over intermediate nodes of node leg net spending
is zero. No per-node budget inequality or equality is
implied: in the strict example household zero spends
more below the false node than its node leg resources,
financed by a surplus below the true node through the
single root Arrow budget. There is no spot price at an
intermediate node, no borrowing constraint after a shock
is known, and no resale market after the shock in the
model, so a sequential node budget would be an added
constraint, not a derived one. The root strip price is a
price for the whole dividend bundle across nodes; the
primitives give no per-node split of that price, so a
per-node Euler equation for the root strip is not even
statable without an added price split. Utility is only
continuous, concave and strictly monotone, with no
differentiability primitive, so a differentiable Euler
equation with marginal utilities is likewise not
statable from the current primitives. What is proved is
the variational Euler form: partial dividend value on
the held support at most strip price at most full
dividend value, with equality under interiority.
Strip holdings finance plan dividends in value terms by
exact identities: leaf plan value below a node is leaf
goods spending plus contingent strip spending plus the
holdings-weighted dividend gap, so at strip equality the
contingent strip holdings value exactly finances the
dividend part of the leaf plan, and below equality the
gap term is the unpaid part. The aggregate intermediate
form is the same for the root strip.

Profit incidence. Sector profit splits exactly into net
strip proceeds plus dividend gaps:
profit equals root and contingent strip prices less
investment value, plus the root strip dividend gap and
the contingent strip dividend gaps
(`sectorProfit_eq_net_strip_proceeds_add_gaps`). The net
strip proceeds leg is the leg already in household
wealth: wealth is goods endowment value plus, sector by
sector, the initial holding `theta` times net strip
proceeds (`jointLeafWealth_eq_goods_add_theta_net_strip`),
and initial holdings sum to one, so the theta shares of
net strip proceeds sum to the whole leg. Under strip
equality at both strips the gaps vanish and wealth is
goods endowment value plus the theta share of sector
profit, so initial owners are the named profit receivers
in wealth exactly in that case. Below equality the gap
leg is received by no one as cash: strip holders receive
sector output in kind whose market value exceeds the
strip price paid, and counting both the in-kind output
value and a cash profit payment to initial owners would
double count the same output. Output buyer as a cash
counterparty of the sector is NOWHERE, since output is
paid in kind to strip holders; investment supplier as a
cash counterparty is NOWHERE, since investment goods are
deducted from initial owner endowments and enter goods
clearing as a quantity use; profit receiver as a cash
payment is NOWHERE except through the theta net strip
proceeds leg already in wealth.

Leak table, R11.
* Partial replication trade: intermediate or leaf goods
  sold on the held support PAID through the root budget,
  strip bought PAID through the root budget, root goods
  bought with half the saving PAID through the root
  budget; the plan gain off the support is dividend in
  kind from the strip bought, paid once.
* Node leg accounting: every spending and resource leg
  is a decomposition of the root Arrow budget, CANCELS
  in aggregate across root and intermediate legs; a
  per-node deficit is financed by a per-node surplus
  through the root budget, with no spot transfer price
  and no sequential receiver, NOWHERE as a sequential
  payment.
* Strip finance of plan dividends: at equality strip
  spending CANCELS against dividend plan value; below
  equality the holdings-weighted gap is NOWHERE as cash
  and is captured in kind by strip holders.
* Sector profit: net strip proceeds PAID to initial
  owners in proportion to `theta` through wealth;
  dividend gaps NOWHERE as cash; output PAID in kind to
  strip holders once; investment PAID as an endowment
  deduction by initial owners, receiver as an agent
  NOWHERE; output buyer and investment supplier as cash
  counterparties NOWHERE.
* Resale at equality with a feasible rebalanced bundle:
  value, plan, utility and budget exhaustion are
  preserved, CANCELS; zero-sum resale with feasible
  bundles preserves aggregates and each household value,
  plan and utility. Sequential spot resale proceeds,
  capital gains between nodes and issuance proceeds:
  NOWHERE, and none is claimed.

Witness and NEGATIVE. `jointLeaf_sharp_dichotomy_witness`
applies the headline by name and retains sector
maximality, positive prices, exact clearing, the
dichotomy, node accounting and profit incidence at the
witness numbers. The NEGATIVE is a same-model strict
example, `strict_strip_gap_equilibrium_NEGATIVE`: two
specialised households, each at a corner in one
intermediate node, exact clearing of every commodity,
unboxed optimality, sector profit maximality, budget
exhaustion, root strip price `4 / 25` strictly below
dividend value `6 / 25`, contingent strip equality,
partial dividend value `3 / 25` at most strip price for
each household, gap `2 / 25` at most missed value
`3 / 25`, a per-node budget deficit below the false node
for household zero, and a positive profit gap leg. It
drops exactly interiority, which is not a primitive of
the model, and shows interiority and per-node budget
balance cannot be derived from the current primitives
plus exact clearing. -/

/-- Partial replication bound for the root strip: selling
a small multiple of the dividend bundle only on a finite
set `A` of intermediate coordinates where the household
holds positive intermediate goods, and buying the root
strip, keeps the plan unchanged on `A` and raises it off
`A`. Optimality therefore forces the dividend value on
`A` to be at most the root strip price. This is the
variational Euler inequality on the held support. -/
theorem strip0_partial_replication_le_price
    (E : TreeEconomy I K D L G) (i : I)
    (p : CommodityLeaf G D L K -> ℝ)
    (x : CommodityLeaf G D L K -> ℝ)
    (dm : K -> D -> G -> ℝ) (dl : K -> D -> L -> G -> ℝ)
    (hdm : ∀ k d g, 0 ≤ dm k d g)
    (hx_nonneg : ∀ s, 0 ≤ x s)
    (hopt : ∀ x' : CommodityLeaf G D L K -> ℝ,
      (∀ s, 0 ≤ x' s) ->
      MaximumTheorem.val p x' ≤ MaximumTheorem.val p x ->
      E.U i (planLeafWithDividends dm dl x')
        ≤ E.U i (planLeafWithDividends dm dl x))
    (hpRoot : ∀ g, 0 < p (Sum.inl g))
    (k0 : K) (A : Finset (D × G))
    (hA : ∀ dg ∈ A,
      0 < x (Sum.inr (Sum.inl dg))) :
    (∑ dg ∈ A, midPricesLeaf p dg.1 dg.2 * dm k0 dg.1 dg.2)
      ≤ p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k0)))) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨g0⟩ := ‹Nonempty G›
  have hexists : ∃ ε : ℝ, 0 < ε ∧ ∀ dg ∈ A,
      ε * dm k0 dg.1 dg.2 ≤ x (Sum.inr (Sum.inl dg)) := by
    by_cases hAempty : A = ∅
    · refine ⟨1, one_pos, fun dg hdg => ?_⟩
      rw [hAempty] at hdg
      exact absurd hdg (Finset.notMem_empty dg)
    · obtain ⟨a0, ha0, hmin⟩ := Finset.exists_min_image A
        (fun dg => x (Sum.inr (Sum.inl dg))
          / (dm k0 dg.1 dg.2 + 1))
        (Finset.nonempty_iff_ne_empty.mpr hAempty)
      refine ⟨(x (Sum.inr (Sum.inl a0))
          / (dm k0 a0.1 a0.2 + 1)) / 2, ?_, ?_⟩
      · apply div_pos _ two_pos
        exact div_pos (hA a0 ha0)
          (by linarith [hdm k0 a0.1 a0.2])
      · intro dg hdg
        have hratio := hmin dg hdg
        have hdm1 : (0:ℝ) < dm k0 dg.1 dg.2 + 1 := by
          linarith [hdm k0 dg.1 dg.2]
        have hle : (x (Sum.inr (Sum.inl a0))
              / (dm k0 a0.1 a0.2 + 1)) / 2
            ≤ x (Sum.inr (Sum.inl dg))
              / (dm k0 dg.1 dg.2 + 1) := by
          linarith [hratio, div_pos (hA dg hdg) hdm1]
        have hmul := (le_div_iff₀ hdm1).mp hle
        have hεpos : (0:ℝ) < (x (Sum.inr (Sum.inl a0))
            / (dm k0 a0.1 a0.2 + 1)) / 2 :=
          div_pos (div_pos (hA a0 ha0)
            (by linarith [hdm k0 a0.1 a0.2])) two_pos
        nlinarith [hmul, hεpos, hdm k0 dg.1 dg.2]
  obtain ⟨ε, hε, hεA⟩ := hexists
  set partialVal : ℝ := ∑ dg ∈ A,
    midPricesLeaf p dg.1 dg.2 * dm k0 dg.1 dg.2 with hpartial_def
  set t : ℝ := ε * (partialVal
      - p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k0)))))
      / (2 * p (Sum.inl g0)) with ht_def
  have ht : 0 < t := by
    apply div_pos _ (by linarith [hpRoot g0])
    exact mul_pos hε (sub_pos.mpr hcon)
  set bump : CommodityLeaf G D L K -> ℝ := fun s => match s with
    | Sum.inl g => if g = g0 then t else 0
    | Sum.inr (Sum.inl dg) =>
        if dg ∈ A then -(ε * dm k0 dg.1 dg.2) else 0
    | Sum.inr (Sum.inr (Sum.inl _)) => 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) =>
        if k = k0 then ε else 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => 0 with hbump_def
  set alt : CommodityLeaf G D L K -> ℝ :=
    fun s => x s + bump s with halt_def
  have halt_root : ∀ g, alt (Sum.inl g)
      = x (Sum.inl g) + (if g = g0 then t else 0) :=
    fun g => rfl
  have halt_mid : ∀ dg, alt (Sum.inr (Sum.inl dg))
      = x (Sum.inr (Sum.inl dg))
        + (if dg ∈ A then -(ε * dm k0 dg.1 dg.2) else 0) :=
    fun dg => rfl
  have halt_leaf : ∀ d e g,
      alt (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))
        = x (Sum.inr (Sum.inr (Sum.inl ((d, e), g)))) :=
    fun d e g => by simp [halt_def, hbump_def]
  have halt_strip0 : ∀ k,
      alt (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
        = x (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
          + (if k = k0 then ε else 0) :=
    fun k => rfl
  have halt_strip1 : ∀ d k,
      alt (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
        = x (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k))))) :=
    fun d k => by simp [halt_def, hbump_def]
  have halt_nonneg : ∀ s, 0 ≤ alt s := by
    intro s
    cases s with
    | inl g =>
        rw [halt_root g]
        split_ifs <;> linarith [hx_nonneg (Sum.inl g), ht.le]
    | inr s =>
        cases s with
        | inl dg =>
            rw [halt_mid dg]
            by_cases hdg : dg ∈ A
            · rw [ite_eq_left hdg]
              have h := hεA dg hdg
              linarith
            · rw [ite_eq_right hdg, add_zero]
              exact hx_nonneg _
        | inr s =>
            cases s with
            | inl deg =>
                obtain ⟨⟨d, e⟩, g⟩ := deg
                rw [halt_leaf d e g]
                exact hx_nonneg _
            | inr s =>
                cases s with
                | inl k =>
                    rw [halt_strip0 k]
                    split_ifs
                    · linarith [hx_nonneg
                        (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))),
                        hε.le]
                    · rw [add_zero]
                      exact hx_nonneg _
                | inr dk =>
                    obtain ⟨d, k⟩ := dk
                    rw [halt_strip1 d k]
                    exact hx_nonneg _
  have hval_bump : MaximumTheorem.val p bump
      = p (Sum.inl g0) * t - ε * partialVal
        + ε * p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k0)))) := by
    rw [val_extendedLeafGoods]
    show valueLeafGoods (rootPricesLeaf p) (midPricesLeaf p)
          (leafPrices p)
          (fun k => p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))
          (fun d k => p (Sum.inr (Sum.inr
            (Sum.inr (Sum.inr (d, k))))))
          (fun g => if g = g0 then t else 0)
          (fun d g => if (d, g) ∈ A
            then -(ε * dm k0 d g) else 0)
          (fun _d _e _g => 0)
          (fun k => if k = k0 then ε else 0)
          (fun _d _k => 0)
        = p (Sum.inl g0) * t - ε * partialVal
          + ε * p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k0))))
    unfold valueLeafGoods valueOf midValue leafValue
    have hroot : rootValue (rootPricesLeaf p)
          (fun g => if g = g0 then t else 0)
        = p (Sum.inl g0) * t := by
      unfold rootValue rootPricesLeaf
      rw [Finset.sum_eq_single g0]
      · simp
      · intro g _ hg
        simp [hg]
      · simp
    have hmid : (∑ d, ∑ g, midPricesLeaf p d g
          * (if (d, g) ∈ A then -(ε * dm k0 d g) else 0))
        = -ε * partialVal := by
      have hprod : (∑ dg : D × G, midPricesLeaf p dg.1 dg.2
            * (if dg ∈ A then -(ε * dm k0 dg.1 dg.2) else 0))
          = ∑ dg ∈ A, -(ε * (midPricesLeaf p dg.1 dg.2
              * dm k0 dg.1 dg.2)) := by
        rw [Finset.sum_congr rfl (fun dg _ =>
          show midPricesLeaf p dg.1 dg.2
                * (if dg ∈ A then -(ε * dm k0 dg.1 dg.2)
                    else 0)
              = if dg ∈ A
                  then -(ε * (midPricesLeaf p dg.1 dg.2
                    * dm k0 dg.1 dg.2)) else 0 from by
            by_cases hdg : dg ∈ A <;> simp [hdg] ; ring),
          Finset.sum_ite_mem, Finset.univ_inter]
      have hsplit : (∑ d, ∑ g, midPricesLeaf p d g
            * (if (d, g) ∈ A then -(ε * dm k0 d g) else 0))
          = ∑ dg : D × G, midPricesLeaf p dg.1 dg.2
              * (if dg ∈ A then -(ε * dm k0 dg.1 dg.2)
                  else 0) := by
        rw [← Finset.sum_product', Finset.univ_product_univ]
      rw [hsplit, hprod, hpartial_def, Finset.mul_sum,
        Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun dg _ => by ring
    have hclaim0 : claimPortfolioValue
          (fun k => p (Sum.inr (Sum.inr
            (Sum.inr (Sum.inl k)))))
          (fun k => if k = k0 then ε else 0)
        = ε * p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k0)))) := by
      unfold claimPortfolioValue
      rw [Finset.sum_eq_single k0]
      · simp
        ring
      · intro k _ hk
        simp [hk]
      · simp
    rw [hroot, hmid, hclaim0]
    simp [claimPortfolioValue]
    ring
  have hval_alt : MaximumTheorem.val p alt
      ≤ MaximumTheorem.val p x := by
    have hsplit : MaximumTheorem.val p alt
        = MaximumTheorem.val p x
          + MaximumTheorem.val p bump := by
      unfold MaximumTheorem.val
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by
        show p s * (x s + bump s) = p s * x s + p s * bump s
        ring
    have hpt : p (Sum.inl g0) * t
        = ε * (partialVal
            - p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k0)))))
          / 2 := by
      rw [ht_def]
      field_simp [(hpRoot g0).ne']
    have hgap : 0 < ε * (partialVal
        - p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k0))))) :=
      mul_pos hε (sub_pos.mpr hcon)
    rw [hsplit, hval_bump, hpt]
    linarith
  have hle := hopt alt halt_nonneg hval_alt
  have hgt : E.U i (planLeafWithDividends dm dl x)
      < E.U i (planLeafWithDividends dm dl alt) := by
    apply E.U_mono i
    · intro n g
      cases n with
      | inl _u =>
          show x (Sum.inl g) ≤ alt (Sum.inl g)
          rw [halt_root g]
          split_ifs <;> linarith [ht.le]
      | inr n =>
          cases n with
          | inl d =>
              show x (Sum.inr (Sum.inl (d, g)))
                  + ∑ k, x (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inl k)))) * dm k d g
                ≤ alt (Sum.inr (Sum.inl (d, g)))
                  + ∑ k, alt (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inl k)))) * dm k d g
              have hsum : (∑ k, alt (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inl k)))) * dm k d g)
                  = (∑ k, x (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inl k)))) * dm k d g)
                    + ε * dm k0 d g := by
                rw [Finset.sum_congr rfl
                  (fun k _ => by rw [halt_strip0 k])]
                have h := sum_strip_bump
                  (fun k => x (Sum.inr (Sum.inr
                    (Sum.inr (Sum.inl k)))))
                  (fun k => dm k d g) k0 ε
                rw [h]
              rw [halt_mid (d, g), hsum]
              by_cases hdg : (d, g) ∈ A
              · rw [ite_eq_left hdg]
                linarith
              · rw [ite_eq_right hdg]
                have hprod : 0 ≤ ε * dm k0 d g :=
                  mul_nonneg hε.le (hdm k0 d g)
                linarith
          | inr de =>
              obtain ⟨d, e⟩ := de
              show x (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))
                  + ∑ k, x (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inr (d, k)))) )
                      * dl k d e g
                ≤ alt (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))
                  + ∑ k, alt (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inr (d, k)))) )
                      * dl k d e g
              rw [halt_leaf d e g]
              refine add_le_add le_rfl ?_
              exact Finset.sum_le_sum fun k _ => by
                rw [halt_strip1 d k]
    · refine ⟨Sum.inl (), g0, ?_⟩
      show x (Sum.inl g0) < alt (Sum.inl g0)
      rw [halt_root g0]
      simp [ht]
  linarith

/-- Partial replication bound for the contingent strip
below `d0`: selling a small multiple of the leaf dividend
bundle only on a finite set `A` of leaf coordinates below
`d0` where the household holds positive leaf goods, and
buying the contingent strip, keeps the leaf plan
unchanged on `A` and raises it off `A`. Optimality
forces the leaf dividend value on `A` to be at most the
contingent strip price. -/
theorem strip1_partial_replication_le_price [DecidableEq L]
    (E : TreeEconomy I K D L G) (i : I)
    (p : CommodityLeaf G D L K -> ℝ)
    (x : CommodityLeaf G D L K -> ℝ)
    (dm : K -> D -> G -> ℝ) (dl : K -> D -> L -> G -> ℝ)
    (hdl : ∀ k d e g, 0 ≤ dl k d e g)
    (hx_nonneg : ∀ s, 0 ≤ x s)
    (hopt : ∀ x' : CommodityLeaf G D L K -> ℝ,
      (∀ s, 0 ≤ x' s) ->
      MaximumTheorem.val p x' ≤ MaximumTheorem.val p x ->
      E.U i (planLeafWithDividends dm dl x')
        ≤ E.U i (planLeafWithDividends dm dl x))
    (hpRoot : ∀ g, 0 < p (Sum.inl g))
    (d0 : D) (k0 : K) (A : Finset (L × G))
    (hA : ∀ eg ∈ A,
      0 < x (Sum.inr (Sum.inr (Sum.inl ((d0, eg.1), eg.2))))) :
    (∑ eg ∈ A, (leafPrices p) d0 eg.1 eg.2
        * dl k0 d0 eg.1 eg.2)
      ≤ p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d0, k0))))) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨g0⟩ := ‹Nonempty G›
  have hexists : ∃ ε : ℝ, 0 < ε ∧ ∀ eg ∈ A,
      ε * dl k0 d0 eg.1 eg.2
        ≤ x (Sum.inr (Sum.inr (Sum.inl ((d0, eg.1), eg.2)))) := by
    by_cases hAempty : A = ∅
    · refine ⟨1, one_pos, fun eg heg => ?_⟩
      rw [hAempty] at heg
      exact absurd heg (Finset.notMem_empty eg)
    · obtain ⟨a0, ha0, hmin⟩ := Finset.exists_min_image A
        (fun eg => x (Sum.inr (Sum.inr
            (Sum.inl ((d0, eg.1), eg.2))))
          / (dl k0 d0 eg.1 eg.2 + 1))
        (Finset.nonempty_iff_ne_empty.mpr hAempty)
      refine ⟨(x (Sum.inr (Sum.inr
            (Sum.inl ((d0, a0.1), a0.2))))
          / (dl k0 d0 a0.1 a0.2 + 1)) / 2, ?_, ?_⟩
      · apply div_pos _ two_pos
        exact div_pos (hA a0 ha0)
          (by linarith [hdl k0 d0 a0.1 a0.2])
      · intro eg heg
        have hratio := hmin eg heg
        have hdl1 : (0:ℝ) < dl k0 d0 eg.1 eg.2 + 1 := by
          linarith [hdl k0 d0 eg.1 eg.2]
        have hle : (x (Sum.inr (Sum.inr
              (Sum.inl ((d0, a0.1), a0.2))))
              / (dl k0 d0 a0.1 a0.2 + 1)) / 2
            ≤ x (Sum.inr (Sum.inr
                (Sum.inl ((d0, eg.1), eg.2))))
              / (dl k0 d0 eg.1 eg.2 + 1) := by
          linarith [hratio, div_pos (hA eg heg) hdl1]
        have hmul := (le_div_iff₀ hdl1).mp hle
        have hεpos : (0:ℝ) < (x (Sum.inr (Sum.inr
              (Sum.inl ((d0, a0.1), a0.2))))
            / (dl k0 d0 a0.1 a0.2 + 1)) / 2 :=
          div_pos (div_pos (hA a0 ha0)
            (by linarith [hdl k0 d0 a0.1 a0.2])) two_pos
        nlinarith [hmul, hεpos, hdl k0 d0 eg.1 eg.2]
  obtain ⟨ε, hε, hεA⟩ := hexists
  set partialVal : ℝ := ∑ eg ∈ A,
    (leafPrices p) d0 eg.1 eg.2 * dl k0 d0 eg.1 eg.2
    with hpartial_def
  set t : ℝ := ε * (partialVal
      - p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d0, k0))))))
      / (2 * p (Sum.inl g0)) with ht_def
  have ht : 0 < t := by
    apply div_pos _ (by linarith [hpRoot g0])
    exact mul_pos hε (sub_pos.mpr hcon)
  set bump : CommodityLeaf G D L K -> ℝ := fun s => match s with
    | Sum.inl g => if g = g0 then t else 0
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr (Sum.inl ((d, e), g))) =>
        if d = d0 ∧ (e, g) ∈ A
          then -(ε * dl k0 d e g) else 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))) =>
        if d = d0 ∧ k = k0 then ε else 0 with hbump_def
  set alt : CommodityLeaf G D L K -> ℝ :=
    fun s => x s + bump s with halt_def
  have halt_root : ∀ g, alt (Sum.inl g)
      = x (Sum.inl g) + (if g = g0 then t else 0) :=
    fun g => rfl
  have halt_mid : ∀ d g, alt (Sum.inr (Sum.inl (d, g)))
      = x (Sum.inr (Sum.inl (d, g))) :=
    fun d g => by simp [halt_def, hbump_def]
  have halt_leaf : ∀ d e g,
      alt (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))
        = x (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))
          + (if d = d0 ∧ (e, g) ∈ A
              then -(ε * dl k0 d e g) else 0) :=
    fun d e g => rfl
  have halt_strip0 : ∀ k,
      alt (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
        = x (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))) :=
    fun k => by simp [halt_def, hbump_def]
  have halt_strip1 : ∀ d k,
      alt (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
        = x (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
          + (if d = d0 ∧ k = k0 then ε else 0) :=
    fun d k => rfl
  have halt_nonneg : ∀ s, 0 ≤ alt s := by
    intro s
    cases s with
    | inl g =>
        rw [halt_root g]
        split_ifs <;> linarith [hx_nonneg (Sum.inl g), ht.le]
    | inr s =>
        cases s with
        | inl dg =>
            obtain ⟨d, g⟩ := dg
            rw [halt_mid d g]
            exact hx_nonneg _
        | inr s =>
            cases s with
            | inl deg =>
                obtain ⟨⟨d, e⟩, g⟩ := deg
                rw [halt_leaf d e g]
                by_cases hcond : d = d0 ∧ (e, g) ∈ A
                · rw [ite_eq_left hcond]
                  obtain ⟨rfl, heg⟩ := hcond
                  have h := hεA (e, g) heg
                  simp only at h
                  linarith
                · rw [ite_eq_right hcond, add_zero]
                  exact hx_nonneg _
            | inr s =>
                cases s with
                | inl k =>
                    rw [halt_strip0 k]
                    exact hx_nonneg _
                | inr dk =>
                    obtain ⟨d, k⟩ := dk
                    rw [halt_strip1 d k]
                    split_ifs
                    · linarith [hx_nonneg
                        (Sum.inr (Sum.inr
                          (Sum.inr (Sum.inr (d, k))))), hε.le]
                    · rw [add_zero]
                      exact hx_nonneg _
  have hval_bump : MaximumTheorem.val p bump
      = p (Sum.inl g0) * t - ε * partialVal
        + ε * p (Sum.inr (Sum.inr
            (Sum.inr (Sum.inr (d0, k0))))) := by
    rw [val_extendedLeafGoods]
    show valueLeafGoods (rootPricesLeaf p) (midPricesLeaf p)
          (leafPrices p)
          (fun k => p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))
          (fun d k => p (Sum.inr (Sum.inr
            (Sum.inr (Sum.inr (d, k))))))
          (fun g => if g = g0 then t else 0)
          (fun _d _g => 0)
          (fun d e g => if d = d0 ∧ (e, g) ∈ A
            then -(ε * dl k0 d e g) else 0)
          (fun _k => 0)
          (fun d k => if d = d0 ∧ k = k0 then ε else 0)
        = p (Sum.inl g0) * t - ε * partialVal
          + ε * p (Sum.inr (Sum.inr
              (Sum.inr (Sum.inr (d0, k0)))))
    unfold valueLeafGoods valueOf midValue leafValue
    have hroot : rootValue (rootPricesLeaf p)
          (fun g => if g = g0 then t else 0)
        = p (Sum.inl g0) * t := by
      unfold rootValue rootPricesLeaf
      rw [Finset.sum_eq_single g0]
      · simp
      · intro g _ hg
        simp [hg]
      · simp
    have hleaf : (∑ d, ∑ e, ∑ g, (leafPrices p) d e g
          * (if d = d0 ∧ (e, g) ∈ A
              then -(ε * dl k0 d e g) else 0))
        = -ε * partialVal := by
      have hterm : ∀ d e g, (leafPrices p) d e g
            * (if d = d0 ∧ (e, g) ∈ A
                then -(ε * dl k0 d e g) else 0)
          = if d = d0 then
              (if (e, g) ∈ A
                then -(ε * ((leafPrices p) d0 e g
                  * dl k0 d0 e g)) else 0)
            else 0 := by
        intro d e g
        by_cases hd : d = d0
        · subst hd
          by_cases heg : (e, g) ∈ A
          · simp [heg]
            ring
          · simp [heg]
        · simp [hd]
      rw [Finset.sum_congr rfl (fun d _ =>
        Finset.sum_congr rfl (fun e _ =>
          Finset.sum_congr rfl (fun g _ => hterm d e g)))]
      rw [Finset.sum_eq_single d0
        (fun d _ hd => by simp [hd])
        (fun h => absurd (Finset.mem_univ d0) h)]
      simp only [ite_true]
      have hprod : (∑ e, ∑ g, if (e, g) ∈ A
            then -(ε * ((leafPrices p) d0 e g
              * dl k0 d0 e g)) else 0)
          = ∑ eg ∈ A, -(ε * ((leafPrices p) d0 eg.1 eg.2
              * dl k0 d0 eg.1 eg.2)) := by
        have h1 : (∑ eg : L × G, if eg ∈ A
              then -(ε * ((leafPrices p) d0 eg.1 eg.2
                * dl k0 d0 eg.1 eg.2)) else 0)
            = ∑ eg ∈ A, -(ε * ((leafPrices p) d0 eg.1 eg.2
                * dl k0 d0 eg.1 eg.2)) := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
        rw [← h1, ← Finset.sum_product',
          Finset.univ_product_univ]
      rw [hprod, hpartial_def, Finset.mul_sum,
        Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun eg _ => by ring
    have hclaim1 : (∑ d, claimPortfolioValue
          (fun k => p (Sum.inr (Sum.inr
            (Sum.inr (Sum.inr (d, k))))))
          (fun k => if d = d0 ∧ k = k0 then ε else 0))
        = ε * p (Sum.inr (Sum.inr
            (Sum.inr (Sum.inr (d0, k0))))) := by
      rw [Finset.sum_eq_single d0]
      · unfold claimPortfolioValue
        rw [Finset.sum_eq_single k0]
        · simp
          ring
        · intro k _ hk
          simp [hk]
        · simp
      · intro d _ hd
        unfold claimPortfolioValue
        apply Finset.sum_eq_zero
        intro k _
        simp [hd]
      · simp
    rw [hroot, hleaf, hclaim1]
    simp [claimPortfolioValue]
    ring
  have hval_alt : MaximumTheorem.val p alt
      ≤ MaximumTheorem.val p x := by
    have hsplit : MaximumTheorem.val p alt
        = MaximumTheorem.val p x
          + MaximumTheorem.val p bump := by
      unfold MaximumTheorem.val
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by
        show p s * (x s + bump s) = p s * x s + p s * bump s
        ring
    have hpt : p (Sum.inl g0) * t
        = ε * (partialVal
            - p (Sum.inr (Sum.inr
                (Sum.inr (Sum.inr (d0, k0)))))) / 2 := by
      rw [ht_def]
      field_simp [(hpRoot g0).ne']
    have hgap : 0 < ε * (partialVal
        - p (Sum.inr (Sum.inr
            (Sum.inr (Sum.inr (d0, k0)))))) :=
      mul_pos hε (sub_pos.mpr hcon)
    rw [hsplit, hval_bump, hpt]
    linarith
  have hle := hopt alt halt_nonneg hval_alt
  have hgt : E.U i (planLeafWithDividends dm dl x)
      < E.U i (planLeafWithDividends dm dl alt) := by
    apply E.U_mono i
    · intro n g
      cases n with
      | inl _u =>
          show x (Sum.inl g) ≤ alt (Sum.inl g)
          rw [halt_root g]
          split_ifs <;> linarith [ht.le]
      | inr n =>
          cases n with
          | inl d =>
              show x (Sum.inr (Sum.inl (d, g)))
                  + ∑ k, x (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inl k)))) * dm k d g
                ≤ alt (Sum.inr (Sum.inl (d, g)))
                  + ∑ k, alt (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inl k)))) * dm k d g
              rw [halt_mid d g]
              refine add_le_add le_rfl ?_
              exact Finset.sum_le_sum fun k _ => by
                rw [halt_strip0 k]
          | inr de =>
              obtain ⟨d, e⟩ := de
              show x (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))
                  + ∑ k, x (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inr (d, k)))) )
                      * dl k d e g
                ≤ alt (Sum.inr (Sum.inr
                      (Sum.inl ((d, e), g))))
                  + ∑ k, alt (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inr (d, k)))) )
                      * dl k d e g
              have hsum : (∑ k, alt (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inr (d, k)))) )
                      * dl k d e g)
                  = (∑ k, x (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inr (d, k)))) )
                      * dl k d e g)
                    + (if d = d0 then ε * dl k0 d e g
                        else 0) := by
                by_cases hd : d = d0
                · subst hd
                  rw [ite_eq_left rfl]
                  rw [Finset.sum_congr rfl
                    (fun k _ => by rw [halt_strip1 d k])]
                  have h := sum_strip_bump
                    (fun k => x (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inr (d, k)))) ))
                    (fun k => dl k d e g) k0 ε
                  have hterm : ∀ k, (x (Sum.inr (Sum.inr
                        (Sum.inr (Sum.inr (d, k)))) )
                        + (if d = d ∧ k = k0 then ε else 0))
                        * dl k d e g
                      = (x (Sum.inr (Sum.inr
                          (Sum.inr (Sum.inr (d, k)))) )
                          + (if k = k0 then ε else 0))
                        * dl k d e g := by
                    intro k
                    by_cases hk : k = k0 <;> simp [hk]
                  rw [Finset.sum_congr rfl
                    (fun k _ => hterm k), h]
                · rw [ite_eq_right hd, add_zero]
                  exact Finset.sum_congr rfl fun k _ => by
                    rw [halt_strip1 d k, ite_eq_right (fun h => hd h.1),
                      add_zero]
              rw [halt_leaf d e g, hsum]
              by_cases hd : d = d0
              · subst hd
                rw [ite_eq_left rfl]
                by_cases heg : (e, g) ∈ A
                · rw [ite_eq_left ⟨rfl, heg⟩]
                  linarith
                · rw [ite_eq_right (fun h => heg h.2)]
                  have hprod : 0 ≤ ε * dl k0 d e g :=
                    mul_nonneg hε.le (hdl k0 d e g)
                  linarith
              · rw [ite_eq_right hd, ite_eq_right (fun h => hd h.1)]
                linarith
    · refine ⟨Sum.inl (), g0, ?_⟩
      show x (Sum.inl g0) < alt (Sum.inl g0)
      rw [halt_root g0]
      simp [ht]
  linarith

/-- Root leg spending in the root Arrow budget: root
goods plus root strip holdings. -/
def rootNodeSpend (p : CommodityLeaf G D L K -> ℝ)
    (x : CommodityLeaf G D L K -> ℝ) : ℝ :=
  (∑ g, rootPricesLeaf p g * x (Sum.inl g))
    + ∑ k, p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
        * x (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))

/-- Spending leg below intermediate node `d` in the root
Arrow budget: intermediate goods at `d`, leaf goods below
`d`, and contingent strip holdings below `d`. This is an
accounting leg of the single root budget, not a
sequential budget constraint at `d`. -/
def midNodeSpend (p : CommodityLeaf G D L K -> ℝ)
    (x : CommodityLeaf G D L K -> ℝ) (d : D) : ℝ :=
  (∑ g, midPricesLeaf p d g
      * x (Sum.inr (Sum.inl (d, g))))
    + (∑ e, ∑ g, (leafPrices p) d e g
        * x (Sum.inr (Sum.inr (Sum.inl ((d, e), g)))))
    + ∑ k, p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
        * x (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))

/-- Root leg resources in joint leaf wealth: root goods
endowment net of the initial owner share of root
investment, plus initial root strip holdings value. -/
def rootNodeResources (J : JointLeafEconomy I K D L G)
    (p : CommodityLeaf G D L K -> ℝ)
    (z : K -> TreeTuple D L G) (i : I) : ℝ :=
  (∑ g, rootPricesLeaf p g * (J.E.omegaRoot i g
      - ∑ k, J.E.theta i k * (z k).2.2.1 g))
    + ∑ k, p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
        * J.E.theta i k

/-- Resource leg below intermediate node `d` in joint
leaf wealth: intermediate goods endowment at `d` net of
the initial owner share of intermediate investment at
`d`, leaf endowment below `d`, and initial contingent
strip holdings below `d`. -/
def midNodeResources (J : JointLeafEconomy I K D L G)
    (p : CommodityLeaf G D L K -> ℝ)
    (z : K -> TreeTuple D L G) (i : I) (d : D) : ℝ :=
  (∑ g, midPricesLeaf p d g * (J.E.omegaMid i d g
      - ∑ k, J.E.theta i k * (z k).2.2.2.1 d g))
    + (∑ e, ∑ g, (leafPrices p) d e g
        * J.E.endowLeaf i d e g)
    + ∑ k, p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
        * J.E.theta i k

/-- Root Arrow spending decomposes exactly into the root
leg plus the sum of intermediate node legs. -/
theorem val_eq_root_add_midNodeSpend
    (p x : CommodityLeaf G D L K -> ℝ) :
    MaximumTheorem.val p x
      = rootNodeSpend p x + ∑ d, midNodeSpend p x d := by
  rw [val_extendedLeafGoods]
  unfold rootNodeSpend midNodeSpend valueLeafGoods valueOf
    midValue leafValue rootValue claimPortfolioValue
    rootPricesLeaf midPricesLeaf leafPrices
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

/-- Joint leaf wealth decomposes exactly into root leg
resources plus the sum of intermediate node leg
resources. -/
theorem jointLeafWealth_eq_root_add_midNodeResources
    (J : JointLeafEconomy I K D L G)
    (p : CommodityLeaf G D L K -> ℝ)
    (z : K -> TreeTuple D L G) (i : I) :
    jointLeafWealth J p z i
      = rootNodeResources J p z i
        + ∑ d, midNodeResources J p z i d := by
  unfold jointLeafWealth jointLeafEndowment
    jointLeafEndowmentOf
  rw [val_extendedLeafGoods]
  unfold rootNodeResources midNodeResources valueLeafGoods
    valueOf midValue leafValue rootValue claimPortfolioValue
    rootPricesLeaf midPricesLeaf leafPrices
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

/-- Intermediate plan value at node `d`: intermediate
goods spending at `d` plus root strip holdings times the
dividend value at `d`, sector by sector. -/
theorem mid_plan_value_at_node
    (p x : CommodityLeaf G D L K -> ℝ)
    (dm : K -> D -> G -> ℝ) (dl : K -> D -> L -> G -> ℝ)
    (d : D) :
    (∑ g, midPricesLeaf p d g
        * planLeafWithDividends dm dl x
            (Sum.inr (Sum.inl d)) g)
      = (∑ g, midPricesLeaf p d g
            * x (Sum.inr (Sum.inl (d, g))))
        + ∑ k, x (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
            * ∑ g, midPricesLeaf p d g * dm k d g := by
  have hterm : ∀ g, midPricesLeaf p d g
        * planLeafWithDividends dm dl x
            (Sum.inr (Sum.inl d)) g
      = midPricesLeaf p d g * x (Sum.inr (Sum.inl (d, g)))
        + ∑ k, x (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
            * (midPricesLeaf p d g * dm k d g) := by
    intro g
    show midPricesLeaf p d g
          * (x (Sum.inr (Sum.inl (d, g)))
            + ∑ k, x (Sum.inr (Sum.inr
                (Sum.inr (Sum.inl k)))) * dm k d g)
        = midPricesLeaf p d g * x (Sum.inr (Sum.inl (d, g)))
          + ∑ k, x (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
              * (midPricesLeaf p d g * dm k d g)
    rw [mul_add, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
    ring
  rw [Finset.sum_congr rfl (fun g _ => hterm g),
    Finset.sum_add_distrib, Finset.sum_comm]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  rw [Finset.mul_sum]

/-- Leaf plan value below node `d`: leaf goods spending
below `d` plus contingent strip holdings times leaf
dividend value below `d`, sector by sector. -/
theorem leaf_plan_value_below_node
    (p x : CommodityLeaf G D L K -> ℝ)
    (dm : K -> D -> G -> ℝ) (dl : K -> D -> L -> G -> ℝ)
    (d : D) :
    (∑ e, ∑ g, (leafPrices p) d e g
        * planLeafWithDividends dm dl x
            (Sum.inr (Sum.inr (d, e))) g)
      = (∑ e, ∑ g, (leafPrices p) d e g
            * x (Sum.inr (Sum.inr (Sum.inl ((d, e), g)))))
        + ∑ k, x (Sum.inr (Sum.inr
              (Sum.inr (Sum.inr (d, k)))))
            * ∑ e, ∑ g, (leafPrices p) d e g
                * dl k d e g := by
  have hterm : ∀ e g, (leafPrices p) d e g
        * planLeafWithDividends dm dl x
            (Sum.inr (Sum.inr (d, e))) g
      = (leafPrices p) d e g
            * x (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))
        + ∑ k, x (Sum.inr (Sum.inr
              (Sum.inr (Sum.inr (d, k)))))
            * ((leafPrices p) d e g * dl k d e g) := by
    intro e g
    show (leafPrices p) d e g
          * (x (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))
            + ∑ k, x (Sum.inr (Sum.inr
                (Sum.inr (Sum.inr (d, k)))))
                * dl k d e g)
        = (leafPrices p) d e g
              * x (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))
          + ∑ k, x (Sum.inr (Sum.inr
                (Sum.inr (Sum.inr (d, k)))))
              * ((leafPrices p) d e g * dl k d e g)
    rw [mul_add, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
    ring
  rw [Finset.sum_congr rfl (fun e _ =>
      Finset.sum_congr rfl (fun g _ => hterm e g))]
  rw [Finset.sum_congr rfl (fun e _ => Finset.sum_add_distrib),
    Finset.sum_add_distrib]
  congr 1
  have hswap : (∑ e, ∑ g, ∑ k, x (Sum.inr (Sum.inr
          (Sum.inr (Sum.inr (d, k)))))
        * ((leafPrices p) d e g * dl k d e g))
      = ∑ k, ∑ e, ∑ g, x (Sum.inr (Sum.inr
          (Sum.inr (Sum.inr (d, k)))))
        * ((leafPrices p) d e g * dl k d e g) := by
    rw [Finset.sum_comm_cycle]
  rw [hswap]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.mul_sum]

/-- Contingent strip holdings finance the leaf plan in
value terms below node `d`: leaf plan value is leaf
goods spending plus contingent strip spending plus the
holdings-weighted dividend gap. At strip equality the
gap term vanishes and strip holdings value exactly
finances the dividend part of the leaf plan. -/
theorem leaf_plan_value_eq_spend_add_strip1_add_gap
    (p x : CommodityLeaf G D L K -> ℝ)
    (dm : K -> D -> G -> ℝ) (dl : K -> D -> L -> G -> ℝ)
    (d : D) :
    (∑ e, ∑ g, (leafPrices p) d e g
        * planLeafWithDividends dm dl x
            (Sum.inr (Sum.inr (d, e))) g)
      = (∑ e, ∑ g, (leafPrices p) d e g
            * x (Sum.inr (Sum.inr (Sum.inl ((d, e), g)))))
        + (∑ k, p (Sum.inr (Sum.inr
              (Sum.inr (Sum.inr (d, k)))))
            * x (Sum.inr (Sum.inr
                (Sum.inr (Sum.inr (d, k))))))
        + ∑ k, x (Sum.inr (Sum.inr
              (Sum.inr (Sum.inr (d, k)))))
            * ((∑ e, ∑ g, (leafPrices p) d e g
                  * dl k d e g)
              - p (Sum.inr (Sum.inr
                  (Sum.inr (Sum.inr (d, k)))))) := by
  rw [leaf_plan_value_below_node p x dm dl d, add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Root strip holdings finance the intermediate plan in
value terms across all intermediate nodes: total
intermediate plan value is intermediate goods spending
plus root strip spending plus the holdings-weighted
dividend gap. At strip equality the gap vanishes. -/
theorem mid_plan_value_eq_spend_add_strip0_add_gap
    (p x : CommodityLeaf G D L K -> ℝ)
    (dm : K -> D -> G -> ℝ) (dl : K -> D -> L -> G -> ℝ) :
    (∑ d, ∑ g, midPricesLeaf p d g
        * planLeafWithDividends dm dl x
            (Sum.inr (Sum.inl d)) g)
      = (∑ d, ∑ g, midPricesLeaf p d g
            * x (Sum.inr (Sum.inl (d, g))))
        + (∑ k, p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
            * x (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))
        + ∑ k, x (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
            * ((∑ d, ∑ g, midPricesLeaf p d g * dm k d g)
              - p (Sum.inr (Sum.inr
                  (Sum.inr (Sum.inl k))))) := by
  rw [Finset.sum_congr rfl (fun d _ =>
    mid_plan_value_at_node p x dm dl d),
    Finset.sum_add_distrib, add_assoc]
  congr 1
  have hcomm : (∑ d, ∑ k, x (Sum.inr (Sum.inr
          (Sum.inr (Sum.inl k))))
        * ∑ g, midPricesLeaf p d g * dm k d g)
      = ∑ k, ∑ d, x (Sum.inr (Sum.inr
          (Sum.inr (Sum.inl k))))
        * ∑ g, midPricesLeaf p d g * dm k d g :=
    Finset.sum_comm
  rw [hcomm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum]
  ring

/-- Sector profit incidence identity: profit is net
strip proceeds, namely root and contingent strip prices
less root and intermediate investment value, plus the
root strip dividend gap and the contingent strip
dividend gaps. The net strip proceeds leg is the leg in
initial owner wealth; the gap leg is cash to no one. -/
theorem sectorProfit_eq_net_strip_proceeds_add_gaps
    (p : CommodityLeaf G D L K -> ℝ)
    (z : K -> TreeTuple D L G) (k : K) :
    sectorProfit (rootPricesLeaf p) (midPricesLeaf p)
        (leafPrices p) (z k)
      = (p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
          + (∑ d, p (Sum.inr (Sum.inr
                (Sum.inr (Sum.inr (d, k))))))
          - ((∑ g, rootPricesLeaf p g * (z k).2.2.1 g)
            + ∑ d, ∑ g, midPricesLeaf p d g
                * (z k).2.2.2.1 d g))
        + (((∑ d, ∑ g, midPricesLeaf p d g
                * sectorOutMid z k d g)
              - p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))
          + ∑ d, ((∑ e, ∑ g, (leafPrices p) d e g
                * sectorOutLeaf z k d e g)
              - p (Sum.inr (Sum.inr
                  (Sum.inr (Sum.inr (d, k))))))) := by
  unfold sectorProfit sectorOutMid sectorOutLeaf
  rw [Finset.sum_sub_distrib]
  ring

/-- Joint leaf wealth is goods endowment value plus,
sector by sector, the initial holding share of net
strip proceeds. Initial owners are therefore the named
receivers of the net strip proceeds leg of sector
profit, in proportion to `theta`, through wealth. -/
theorem jointLeafWealth_eq_goods_add_theta_net_strip
    (J : JointLeafEconomy I K D L G)
    (p : CommodityLeaf G D L K -> ℝ)
    (z : K -> TreeTuple D L G) (i : I) :
    jointLeafWealth J p z i
      = ((∑ g, rootPricesLeaf p g * J.E.omegaRoot i g)
          + (∑ d, ∑ g, midPricesLeaf p d g
              * J.E.omegaMid i d g)
          + ∑ d, ∑ e, ∑ g, (leafPrices p) d e g
              * J.E.endowLeaf i d e g)
        + ∑ k, J.E.theta i k
            * (p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
              + (∑ d, p (Sum.inr (Sum.inr
                    (Sum.inr (Sum.inr (d, k))))))
              - ((∑ g, rootPricesLeaf p g * (z k).2.2.1 g)
                + ∑ d, ∑ g, midPricesLeaf p d g
                    * (z k).2.2.2.1 d g)) := by
  unfold jointLeafWealth jointLeafEndowment
    jointLeafEndowmentOf
  rw [val_extendedLeafGoods]
  unfold valueLeafGoods valueOf midValue leafValue rootValue
    claimPortfolioValue rootPricesLeaf midPricesLeaf leafPrices
  have hrootinv : (∑ g, p (Sum.inl g)
        * (∑ k, J.E.theta i k * (z k).2.2.1 g))
      = ∑ k, J.E.theta i k
          * ∑ g, p (Sum.inl g) * (z k).2.2.1 g := by
    rw [Finset.sum_congr rfl (fun g _ =>
        Finset.mul_sum Finset.univ
          (fun k => J.E.theta i k * (z k).2.2.1 g)
          (p (Sum.inl g))),
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    ring
  have hmidinv : (∑ d, ∑ g, p (Sum.inr (Sum.inl (d, g)))
        * (∑ k, J.E.theta i k * (z k).2.2.2.1 d g))
      = ∑ k, J.E.theta i k
          * ∑ d, ∑ g, p (Sum.inr (Sum.inl (d, g)))
              * (z k).2.2.2.1 d g := by
    rw [Finset.sum_congr rfl (fun d _ =>
        Finset.sum_congr rfl (fun g _ =>
          Finset.mul_sum Finset.univ
            (fun k => J.E.theta i k * (z k).2.2.2.1 d g)
            (p (Sum.inr (Sum.inl (d, g)))))),
      Finset.sum_comm_cycle]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    ring
  have hstrip1 : (∑ d, ∑ k,
        p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
          * J.E.theta i k)
      = ∑ k, J.E.theta i k
          * ∑ d, p (Sum.inr (Sum.inr
              (Sum.inr (Sum.inr (d, k))))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hrootinv, hmidinv, hstrip1]
  rw [Finset.sum_congr rfl (fun k _ =>
    show p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
          * J.E.theta i k
        = J.E.theta i k
          * p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
      from by ring)]
  simp only [mul_add, Finset.sum_add_distrib]
  ring

/-- Under strip equality at both strips, joint leaf
wealth is goods endowment value plus the initial holding
share of sector profit, sector by sector. Initial owners
are the named profit receivers in wealth exactly in this
case; below equality the gap leg in
`sectorProfit_eq_net_strip_proceeds_add_gaps` is cash to
no one. -/
theorem jointLeafWealth_eq_goods_add_theta_profit_of_strip_eq
    (J : JointLeafEconomy I K D L G)
    (p : CommodityLeaf G D L K -> ℝ)
    (z : K -> TreeTuple D L G) (i : I)
    (heq0 : ∀ k, p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
      = ∑ d, ∑ g, midPricesLeaf p d g
          * sectorOutMid z k d g)
    (heq1 : ∀ d k, p (Sum.inr (Sum.inr
          (Sum.inr (Sum.inr (d, k)))))
      = ∑ e, ∑ g, (leafPrices p) d e g
          * sectorOutLeaf z k d e g) :
    jointLeafWealth J p z i
      = ((∑ g, rootPricesLeaf p g * J.E.omegaRoot i g)
          + (∑ d, ∑ g, midPricesLeaf p d g
              * J.E.omegaMid i d g)
          + ∑ d, ∑ e, ∑ g, (leafPrices p) d e g
              * J.E.endowLeaf i d e g)
        + ∑ k, J.E.theta i k
            * sectorProfit (rootPricesLeaf p)
                (midPricesLeaf p) (leafPrices p) (z k) := by
  rw [jointLeafWealth_eq_goods_add_theta_net_strip J p z i]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  rw [sectorProfit_eq_net_strip_proceeds_add_gaps p z k,
    heq0 k]
  have hgap1 : (∑ d, ((∑ e, ∑ g, (leafPrices p) d e g
          * sectorOutLeaf z k d e g)
        - p (Sum.inr (Sum.inr
            (Sum.inr (Sum.inr (d, k))))))) = 0 := by
    apply Finset.sum_eq_zero
    intro d _
    rw [heq1 d k, sub_self]
  rw [hgap1]
  ring

/-- Theta shares of any sector quantity sum to the whole
quantity, since initial holdings sum to one. Applied to
net strip proceeds, the initial owner shares in wealth
sum to the whole net strip proceeds leg of profit. -/
theorem theta_sum_mul (E : TreeEconomy I K D L G)
    (k : K) (y : ℝ) :
    (∑ i, E.theta i k * y) = y := by
  rw [← Finset.sum_mul, E.theta_sum k, one_mul]


/-- Specialised household economy for the strict strip
discount example: household zero weights intermediate
consumption at the false node heavily and at the true
node lightly, household one conversely; root and leaf
weights are common. Unit endowments, initial holdings
one half, identity depreciation, unit stocks and constant
unit definitional dividends. -/
def cornerEconomy : TreeEconomy (Fin 2) Unit Bool Bool Unit where
  U := fun i c => if i = 0 then
      3 * c (Sum.inl ()) ()
        + 3 * c (Sum.inr (Sum.inl false)) ()
        + c (Sum.inr (Sum.inl true)) ()
        + (3 / 2) * (c (Sum.inr (Sum.inr (false, false))) ()
            + c (Sum.inr (Sum.inr (false, true))) ()
            + c (Sum.inr (Sum.inr (true, false))) ()
            + c (Sum.inr (Sum.inr (true, true))) ())
    else
      3 * c (Sum.inl ()) ()
        + c (Sum.inr (Sum.inl false)) ()
        + 3 * c (Sum.inr (Sum.inl true)) ()
        + (3 / 2) * (c (Sum.inr (Sum.inr (false, false))) ()
            + c (Sum.inr (Sum.inr (false, true))) ()
            + c (Sum.inr (Sum.inr (true, false))) ()
            + c (Sum.inr (Sum.inr (true, true))) ())
  U_cont := by
    intro i
    by_cases h : i = 0 <;> simp only [h, ite_true, ite_false] <;>
      continuity
  U_concave := by
    intro i
    refine ⟨convex_univ, ?_⟩
    intro c _ c' _ a b _ _ _
    by_cases h : i = 0 <;>
      simp only [h, ite_true, ite_false, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul] <;>
      apply le_of_eq <;> ring
  U_mono := by
    intro i c c' hle hlt
    obtain ⟨n, g, hn⟩ := hlt
    have hroot := hle (Sum.inl ()) ()
    have hmidF := hle (Sum.inr (Sum.inl false)) ()
    have hmidT := hle (Sum.inr (Sum.inl true)) ()
    have hleafFF := hle (Sum.inr (Sum.inr (false, false))) ()
    have hleafFT := hle (Sum.inr (Sum.inr (false, true))) ()
    have hleafTF := hle (Sum.inr (Sum.inr (true, false))) ()
    have hleafTT := hle (Sum.inr (Sum.inr (true, true))) ()
    have hstrict : c (Sum.inl ()) () < c' (Sum.inl ()) ()
        ∨ c (Sum.inr (Sum.inl false)) ()
            < c' (Sum.inr (Sum.inl false)) ()
        ∨ c (Sum.inr (Sum.inl true)) ()
            < c' (Sum.inr (Sum.inl true)) ()
        ∨ c (Sum.inr (Sum.inr (false, false))) ()
            < c' (Sum.inr (Sum.inr (false, false))) ()
        ∨ c (Sum.inr (Sum.inr (false, true))) ()
            < c' (Sum.inr (Sum.inr (false, true))) ()
        ∨ c (Sum.inr (Sum.inr (true, false))) ()
            < c' (Sum.inr (Sum.inr (true, false))) ()
        ∨ c (Sum.inr (Sum.inr (true, true))) ()
            < c' (Sum.inr (Sum.inr (true, true))) () := by
      cases g
      cases n with
      | inl u =>
          cases u
          exact Or.inl hn
      | inr n =>
          cases n with
          | inl d =>
              cases d with
              | false => exact Or.inr (Or.inl hn)
              | true => exact Or.inr (Or.inr (Or.inl hn))
          | inr de =>
              obtain ⟨d, e⟩ := de
              cases d with
              | false =>
                  cases e with
                  | false =>
                      exact Or.inr (Or.inr (Or.inr (Or.inl hn)))
                  | true =>
                      exact Or.inr (Or.inr (Or.inr
                        (Or.inr (Or.inl hn))))
              | true =>
                  cases e with
                  | false =>
                      exact Or.inr (Or.inr (Or.inr
                        (Or.inr (Or.inr (Or.inl hn)))))
                  | true =>
                      exact Or.inr (Or.inr (Or.inr
                        (Or.inr (Or.inr (Or.inr hn)))))
    by_cases h : i = 0 <;> simp only [h, ite_true, ite_false] <;>
      rcases hstrict with hs | hs | hs | hs | hs | hs | hs <;>
      linarith
  omegaRoot := fun _ _ => 1
  omegaRoot_pos := fun _ _ => one_pos
  omegaMid := fun _ _ _ => 1
  omegaMid_pos := fun _ _ _ => one_pos
  endowLeaf := fun _ _ _ _ => 1
  endowLeaf_nonneg := fun _ _ _ _ => zero_le_one
  theta := fun _ _ => 1 / 2
  theta_pos := fun _ _ => by norm_num
  theta_sum := by
    intro k
    norm_num [Fin.sum_univ_two]
  Δ := fun _ s => s
  stockRoot := fun _ _ => 1
  stockRoot_nonneg := fun _ _ => zero_le_one
  stockMid := fun _ _ _ => 1
  stockMid_nonneg := fun _ _ _ => zero_le_one
  stockLeaf := fun _ _ _ _ => 1
  stockLeaf_nonneg := fun _ _ _ _ => zero_le_one
  F := fun _ _ _ => 1
  F_nonneg := fun _ _ _ _ => zero_le_one
  divMid_pos_somewhere := fun _ => ⟨false, (), one_pos⟩
  divLeaf_pos_somewhere := fun _ _ => ⟨false, (), one_pos⟩
  affordRoot := by
    intro i g
    have hreq : reqRoot
        ((fun _ s => s) : Unit -> (Unit -> ℝ) -> Unit -> ℝ)
        ((fun _ _ => 1) : Unit -> Unit -> ℝ)
        ((fun _ _ _ => 1) : Unit -> Bool -> Unit -> ℝ) () g = 0 := by
      simp [reqRoot]
    simp [hreq]
  affordMid := by
    intro i d g
    have hreq : reqMid
        ((fun _ s => s) : Unit -> (Unit -> ℝ) -> Unit -> ℝ)
        ((fun _ _ _ => 1) : Unit -> Bool -> Unit -> ℝ)
        ((fun _ _ _ _ => 1) :
          Unit -> Bool -> Bool -> Unit -> ℝ) () d g = 0 := by
      simp [reqMid]
    simp [hreq]

/-- Sector technology for the strict strip discount
example: identity depreciation, unit root stock, output
nonnegative, at most stock and at most one, cap one.
Output is therefore at most one at every node, so unit
output with zero investment maximises profit at positive
output prices. -/
def cornerTech : SectorTech Unit Bool Bool Unit where
  Δ := fun _ s => s
  Δ_cont := fun _ => continuous_id
  Δ_mono := fun _ _s _s' h g => h g
  Δ_nonneg := fun _ _s hs g => hs g
  Δ_le := fun _ _s _hs _g => le_refl _
  Δ_concave := by
    intro _k s s' a b _ha _hb _hab g
    show a * s g + b * s' g ≤ (a • s + b • s') g
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact le_refl _
  stockRoot := fun _ _ => 1
  stockRoot_nonneg := fun _ _ => zero_le_one
  Φ := fun _ s _inv => {out | ∀ g, 0 ≤ out g ∧ out g ≤ s g ∧
    out g ≤ 1}
  Φ_nonneg := by
    intro k s inv out hout g
    have h : ∀ g, 0 ≤ out g ∧ out g ≤ s g ∧ out g ≤ 1 := hout
    exact (h g).1
  Φ_zero := by
    intro k s hs g
    refine ⟨by simp, by simpa using hs g, by simp⟩
  Φ_zero_stock := by
    intro k inv out hout g
    have h : 0 ≤ out g ∧ out g ≤ (0 : Unit -> ℝ) g ∧
        out g ≤ 1 := hout g
    simp only [Pi.zero_apply] at h
    linarith [h.1, h.2.1]
  Φ_graph_convex := by
    intro k w hw w' hw' a b ha hb hab
    obtain ⟨hw1, hw2, hw3⟩ := hw
    obtain ⟨hw1', hw2', hw3'⟩ := hw'
    refine ⟨fun g => ?_, fun g => ?_, ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hw1 g))
        (mul_nonneg hb (hw1' g))
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add,
        Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hw2 g))
        (mul_nonneg hb (hw2' g))
    · intro g
      refine ⟨?_, ?_, ?_⟩ <;>
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst,
          Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]
      · exact add_nonneg (mul_nonneg ha (hw3 g).1)
          (mul_nonneg hb (hw3' g).1)
      · have h1 := mul_le_mul_of_nonneg_left (hw3 g).2.1 ha
        have h2 := mul_le_mul_of_nonneg_left (hw3' g).2.1 hb
        linarith
      · have h1 := mul_le_mul_of_nonneg_left (hw3 g).2.2 ha
        have h2 := mul_le_mul_of_nonneg_left (hw3' g).2.2 hb
        have h3 : a * (1 : ℝ) + b * 1 = 1 := by
          rw [← add_mul, hab, one_mul]
        linarith
  Φ_graph_closed := by
    intro k
    have hcFst : ∀ g, Continuous
        fun w : (Unit -> ℝ) × (Unit -> ℝ) × (Unit -> ℝ) =>
          w.1 g :=
      fun g => (continuous_apply g).comp continuous_fst
    have hcMid : ∀ g, Continuous
        fun w : (Unit -> ℝ) × (Unit -> ℝ) × (Unit -> ℝ) =>
          w.2.1 g :=
      fun g => (continuous_apply g).comp
        (continuous_fst.comp continuous_snd)
    have hcOut : ∀ g, Continuous
        fun w : (Unit -> ℝ) × (Unit -> ℝ) × (Unit -> ℝ) =>
          w.2.2 g :=
      fun g => (continuous_apply g).comp
        (continuous_snd.comp continuous_snd)
    show IsClosed (GeneralOwnership.productionGraph
      (fun s _inv => {out : Unit -> ℝ | ∀ g, 0 ≤ out g ∧
        out g ≤ s g ∧ out g ≤ 1}))
    have hset : GeneralOwnership.productionGraph
          (fun s _inv => {out : Unit -> ℝ | ∀ g, 0 ≤ out g ∧
            out g ≤ s g ∧ out g ≤ 1})
        = (⋂ g, {w : (Unit -> ℝ) × (Unit -> ℝ) × (Unit -> ℝ) |
              0 ≤ w.1 g}) ∩
          ((⋂ g, {w : (Unit -> ℝ) × (Unit -> ℝ) × (Unit -> ℝ) |
              0 ≤ w.2.1 g}) ∩
          (⋂ g, {w : (Unit -> ℝ) × (Unit -> ℝ) × (Unit -> ℝ) |
              0 ≤ w.2.2 g} ∩
            ({w : (Unit -> ℝ) × (Unit -> ℝ) × (Unit -> ℝ) |
                w.2.2 g ≤ w.1 g} ∩
              {w : (Unit -> ℝ) × (Unit -> ℝ) × (Unit -> ℝ) |
                w.2.2 g ≤ 1}))) := by
      ext w
      simp only [GeneralOwnership.productionGraph,
        Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [hset]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
    · exact isClosed_iInter fun g =>
        isClosed_le continuous_const (hcFst g)
    · exact isClosed_iInter fun g =>
        isClosed_le continuous_const (hcMid g)
    · exact isClosed_iInter fun g =>
        IsClosed.inter
          (isClosed_le continuous_const (hcOut g))
          (IsClosed.inter
            (isClosed_le (hcOut g) (hcFst g))
            (isClosed_le (hcOut g) continuous_const))
  bound := fun _ _ => 1
  Φ_bound := by
    intro k s inv out hout g
    have h : ∀ g, 0 ≤ out g ∧ out g ≤ s g ∧ out g ≤ 1 := hout
    exact (h g).2.2
  cap := fun _ _ => 1
  cap_nonneg := fun _ _ => zero_le_one

/-- Joint leaf economy for the strict strip discount
example: specialised households, output at most one
technology, box bound ten, cap affordability and leaf
endowment positivity. -/
def cornerJointEconomy :
    JointLeafEconomy (Fin 2) Unit Bool Bool Unit where
  E := cornerEconomy
  S := cornerTech
  M := 10
  M_pos := by norm_num
  affordCap := by
    constructor
    · intro i g
      norm_num [cornerEconomy, cornerTech, Finset.univ_unique]
    · intro i d g
      norm_num [cornerEconomy, cornerTech, Finset.univ_unique]
  hendowLeaf_pos := fun _ _ _ _ => one_pos

theorem corner_boxLarge :
    jointLeafBoxLarge cornerJointEconomy := by
  refine ⟨fun g => ?_, fun d g => ?_, fun d e g => ?_,
    by norm_num [cornerJointEconomy]⟩ <;>
    norm_num [cornerJointEconomy, cornerEconomy,
      Fin.sum_univ_two, Finset.univ_unique]

/-- Normalised prices for the strict strip discount
example: root and intermediate goods `3 / 25`, leaf goods
`3 / 50`, root strip `4 / 25`, contingent strips
`3 / 25`. The root strip price is strictly below its
dividend value `6 / 25`; contingent strip prices equal
their leaf dividend value `3 / 25`. -/
def cornerPrices : CommodityLeaf Unit Bool Bool Unit -> ℝ :=
  fun s => match s with
    | Sum.inl _ => 3 / 25
    | Sum.inr (Sum.inl _) => 3 / 25
    | Sum.inr (Sum.inr (Sum.inl _)) => 3 / 50
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 4 / 25
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => 3 / 25

/-- Specialised allocation for the strict strip discount
example: household zero holds intermediate goods only at
the false node, household one only at the true node, each
holds root goods one, leaf goods one at every leaf, and
one half of every strip. -/
def cornerAlloc :
    Fin 2 -> CommodityLeaf Unit Bool Bool Unit -> ℝ :=
  fun i s => match s with
    | Sum.inl _ => 1
    | Sum.inr (Sum.inl (d, _)) =>
        if (i = 0 ∧ d = false) ∨ (i = 1 ∧ d = true)
          then 2 else 0
    | Sum.inr (Sum.inr (Sum.inl _)) => 1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 1 / 2
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => 1 / 2

/-- Sector tuple for the strict strip discount example:
unit intermediate and leaf stocks, zero investment, unit
intermediate and leaf output at every node. -/
def cornerSector : Unit -> TreeTuple Bool Bool Unit :=
  fun _ => ((fun _ _ => 1), (fun _ _ _ => 1), (fun _ => 0),
    (fun _ _ => 0), (fun _ _ => 1), (fun _ _ _ => 1))

/-- NEGATIVE, strict strip discount under exact clearing.
In `cornerJointEconomy`, which satisfies
`jointLeafBoxLarge` by `corner_boxLarge`, the explicit
prices, sector tuple and specialised allocation form an
equilibrium tuple of the same kind as the headline:
simplex prices with positive goods prices, sector
feasibility and profit maximality with profit `12 / 25`,
nonnegative bundles, budget exhaustion at wealth
`4 / 5`, unboxed optimality, and exact clearing of root,
intermediate and leaf goods and of both strips. Yet the
root strip price `4 / 25` is strictly below dividend
value `6 / 25`, every household is at a corner in one
intermediate node with positive sector output, no
household satisfies scaled interiority for the root
strip, partial dividend value `3 / 25` is at most strip
price, the gap `2 / 25` is at most missed value `3 / 25`,
contingent strips price at equality, household zero has
a per-node budget deficit below the false node, and the
profit gap leg is `2 / 25`. Interiority and per-node
budget balance therefore cannot be derived from the
current primitives plus exact clearing. -/
theorem strict_strip_gap_equilibrium_NEGATIVE :
    cornerPrices ∈ GEOverlap.priceSimplex
        (CommodityLeaf Unit Bool Bool Unit) ∧
    (∀ g, 0 < cornerPrices (Sum.inl g)) ∧
    (∀ d g, 0 < cornerPrices (Sum.inr (Sum.inl (d, g)))) ∧
    (∀ d e g, 0 < cornerPrices
        (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))) ∧
    cornerSector () ∈ treeTupleSet cornerTech () ∧
    (∀ z' : TreeTuple Bool Bool Unit,
      z' ∈ treeTupleSet cornerTech () ->
      sectorProfit (rootPricesLeaf cornerPrices)
          (midPricesLeaf cornerPrices)
          (leafPrices cornerPrices) z'
        ≤ sectorProfit (rootPricesLeaf cornerPrices)
            (midPricesLeaf cornerPrices)
            (leafPrices cornerPrices) (cornerSector ())) ∧
    sectorProfit (rootPricesLeaf cornerPrices)
        (midPricesLeaf cornerPrices)
        (leafPrices cornerPrices) (cornerSector ())
      = 12 / 25 ∧
    (∀ i s, 0 ≤ cornerAlloc i s) ∧
    (∀ i, MaximumTheorem.val cornerPrices (cornerAlloc i)
      = jointLeafWealth cornerJointEconomy cornerPrices
          cornerSector i) ∧
    (∀ i, jointLeafWealth cornerJointEconomy cornerPrices
        cornerSector i = 4 / 5) ∧
    (∀ i (y : CommodityLeaf Unit Bool Bool Unit -> ℝ),
      (∀ s, 0 ≤ y s) ->
      MaximumTheorem.val cornerPrices y
        ≤ jointLeafWealth cornerJointEconomy cornerPrices
            cornerSector i ->
      cornerEconomy.U i (planLeafWithDividends
          (sectorOutMid cornerSector)
          (sectorOutLeaf cornerSector) y)
        ≤ cornerEconomy.U i (planLeafWithDividends
            (sectorOutMid cornerSector)
            (sectorOutLeaf cornerSector) (cornerAlloc i))) ∧
    (∀ g, (∑ i, cornerAlloc i (Sum.inl g))
        + ∑ k, (cornerSector k).2.2.1 g
      = ∑ i, cornerEconomy.omegaRoot i g) ∧
    (∀ d g, (∑ i, cornerAlloc i (Sum.inr (Sum.inl (d, g))))
        + ∑ k, (cornerSector k).2.2.2.1 d g
      = ∑ i, cornerEconomy.omegaMid i d g) ∧
    (∀ d e g, (∑ i, cornerAlloc i
          (Sum.inr (Sum.inr (Sum.inl ((d, e), g)))))
      = ∑ i, cornerEconomy.endowLeaf i d e g) ∧
    (∀ k, (∑ i, cornerAlloc i
          (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))) = 1) ∧
    (∀ d k, (∑ i, cornerAlloc i
          (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))) = 1) ∧
    cornerPrices (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))
      = 4 / 25 ∧
    (∑ d, ∑ g, midPricesLeaf cornerPrices d g
        * sectorOutMid cornerSector () d g) = 6 / 25 ∧
    cornerPrices (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))
      < ∑ d, ∑ g, midPricesLeaf cornerPrices d g
          * sectorOutMid cornerSector () d g ∧
    (∀ i, ∃ d g, 0 < sectorOutMid cornerSector () d g ∧
      cornerAlloc i (Sum.inr (Sum.inl (d, g))) = 0) ∧
    (∀ i, ¬ ∃ ε : ℝ, 0 < ε ∧ ∀ d g,
      ε * sectorOutMid cornerSector () d g
        ≤ cornerAlloc i (Sum.inr (Sum.inl (d, g)))) ∧
    (∀ i, (∑ dg ∈ Finset.univ.filter (fun dg : Bool × Unit =>
          0 < cornerAlloc i (Sum.inr (Sum.inl dg))),
        midPricesLeaf cornerPrices dg.1 dg.2
          * sectorOutMid cornerSector () dg.1 dg.2)
      = 3 / 25) ∧
    (∀ d, cornerPrices
          (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, ())))))
        = ∑ e, ∑ g, (leafPrices cornerPrices) d e g
            * sectorOutLeaf cornerSector () d e g) ∧
    midNodeResources cornerJointEconomy cornerPrices
        cornerSector 0 false
      < midNodeSpend cornerPrices (cornerAlloc 0) false ∧
    midNodeSpend cornerPrices (cornerAlloc 0) false
        - midNodeResources cornerJointEconomy cornerPrices
            cornerSector 0 false = 3 / 25 ∧
    ((∑ d, ∑ g, midPricesLeaf cornerPrices d g
          * sectorOutMid cornerSector () d g)
        - cornerPrices
            (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))
      + ∑ d, ((∑ e, ∑ g, (leafPrices cornerPrices) d e g
            * sectorOutLeaf cornerSector () d e g)
          - cornerPrices
              (Sum.inr (Sum.inr
                (Sum.inr (Sum.inr (d, ()))))))) = 2 / 25 := by
  have hval : ∀ y : CommodityLeaf Unit Bool Bool Unit -> ℝ,
      MaximumTheorem.val cornerPrices y
        = 3 / 25 * y (Sum.inl ())
          + 3 / 25 * (y (Sum.inr (Sum.inl (false, ())))
              + y (Sum.inr (Sum.inl (true, ()))))
          + 3 / 50
              * (y (Sum.inr (Sum.inr
                    (Sum.inl ((false, false), ()))))
                + y (Sum.inr (Sum.inr
                    (Sum.inl ((false, true), ()))))
                + y (Sum.inr (Sum.inr
                    (Sum.inl ((true, false), ()))))
                + y (Sum.inr (Sum.inr
                    (Sum.inl ((true, true), ())))))
          + 4 / 25
              * y (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))
          + 3 / 25
              * (y (Sum.inr (Sum.inr
                    (Sum.inr (Sum.inr (false, ())))))
                + y (Sum.inr (Sum.inr
                    (Sum.inr (Sum.inr (true, ())))))) := by
    intro y
    rw [val_extendedLeafGoods]
    unfold valueLeafGoods valueOf midValue leafValue rootValue
      claimPortfolioValue cornerPrices
    simp
    ring
  have hwealth : ∀ i, jointLeafWealth cornerJointEconomy
        cornerPrices cornerSector i = 4 / 5 := by
    intro i
    unfold jointLeafWealth
    rw [hval]
    simp [jointLeafEndowment, jointLeafEndowmentOf,
      cornerJointEconomy, cornerEconomy, cornerSector]
    norm_num
  have halloc_val : ∀ i,
      MaximumTheorem.val cornerPrices (cornerAlloc i)
        = 4 / 5 := by
    intro i
    rw [hval]
    fin_cases i <;>
      norm_num [cornerAlloc]
  have hU_le : ∀ (i : Fin 2)
      (y : CommodityLeaf Unit Bool Bool Unit -> ℝ),
      (∀ s, 0 ≤ y s) ->
      cornerEconomy.U i (planLeafWithDividends
          (sectorOutMid cornerSector)
          (sectorOutLeaf cornerSector) y)
        ≤ 25 * MaximumTheorem.val cornerPrices y := by
    intro i y hy
    rw [hval]
    fin_cases i
    · simp only [cornerEconomy, planLeafWithDividends,
        sectorOutMid, sectorOutLeaf, cornerSector]
      norm_num
      have hmidT := hy (Sum.inr (Sum.inl (true, ())))
      linarith
    · simp only [cornerEconomy, planLeafWithDividends,
        sectorOutMid, sectorOutLeaf, cornerSector]
      norm_num
      have hmidF := hy (Sum.inr (Sum.inl (false, ())))
      linarith
  have hU_alloc : ∀ i, cornerEconomy.U i
        (planLeafWithDividends (sectorOutMid cornerSector)
          (sectorOutLeaf cornerSector) (cornerAlloc i))
      = 20 := by
    intro i
    fin_cases i <;>
      simp [cornerEconomy, planLeafWithDividends, sectorOutMid,
        sectorOutLeaf, cornerSector, cornerAlloc] <;>
      norm_num
  have hz_mem : cornerSector () ∈ treeTupleSet cornerTech () := by
    rw [mem_treeTupleSet]
    refine ⟨⟨fun d g => by norm_num [cornerSector],
      fun d e g => by norm_num [cornerSector],
      fun g => by norm_num [cornerSector],
      fun d g => by norm_num [cornerSector],
      fun d g => ?_, fun d e g => ?_,
      fun d g => by norm_num [cornerSector, cornerTech],
      fun d e g => by norm_num [cornerSector, cornerTech]⟩,
      fun g => by norm_num [cornerSector, cornerTech],
      fun d g => by norm_num [cornerSector, cornerTech]⟩
    · exact ⟨by norm_num [cornerSector],
        by norm_num [cornerSector], by norm_num [cornerSector]⟩
    · exact ⟨by norm_num [cornerSector],
        by norm_num [cornerSector], by norm_num [cornerSector]⟩
  have hprofit : sectorProfit (rootPricesLeaf cornerPrices)
        (midPricesLeaf cornerPrices)
        (leafPrices cornerPrices) (cornerSector ())
      = 12 / 25 := by
    unfold sectorProfit rootPricesLeaf midPricesLeaf leafPrices
      cornerPrices cornerSector
    simp
    norm_num
  have hprofit_max : ∀ z' : TreeTuple Bool Bool Unit,
      z' ∈ treeTupleSet cornerTech () ->
      sectorProfit (rootPricesLeaf cornerPrices)
          (midPricesLeaf cornerPrices)
          (leafPrices cornerPrices) z'
        ≤ sectorProfit (rootPricesLeaf cornerPrices)
            (midPricesLeaf cornerPrices)
            (leafPrices cornerPrices) (cornerSector ()) := by
    intro z' hz'
    rw [hprofit]
    have hfeas := (mem_treeTupleSet.mp hz').1
    have hmid_out : ∀ d, z'.2.2.2.2.1 d () ≤ 1 :=
      fun d => (hfeas.2.2.2.2.1 d ()).2.2
    have hleaf_out : ∀ d e, z'.2.2.2.2.2 d e () ≤ 1 :=
      fun d e => (hfeas.2.2.2.2.2.1 d e ()).2.2
    have hinvR : 0 ≤ z'.2.2.1 () := hfeas.2.2.1 ()
    have hinvM : ∀ d, 0 ≤ z'.2.2.2.1 d () :=
      fun d => hfeas.2.2.2.1 d ()
    unfold sectorProfit rootPricesLeaf midPricesLeaf leafPrices
      cornerPrices
    simp only [Fintype.sum_bool, Finset.univ_unique,
      Finset.sum_singleton]
    have hmF := hmid_out false
    have hmT := hmid_out true
    have hlFF := hleaf_out false false
    have hlFT := hleaf_out false true
    have hlTF := hleaf_out true false
    have hlTT := hleaf_out true true
    have hiF := hinvM false
    have hiT := hinvM true
    linarith
  refine ⟨⟨?_, ?_⟩, fun g => by norm_num [cornerPrices],
    fun d g => by norm_num [cornerPrices],
    fun d e g => by norm_num [cornerPrices],
    hz_mem, hprofit_max, hprofit, ?_, ?_, hwealth, ?_,
    ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro s
    cases s with
    | inl g => norm_num [cornerPrices]
    | inr s =>
        cases s with
        | inl dg => norm_num [cornerPrices]
        | inr s =>
            cases s with
            | inl deg => norm_num [cornerPrices]
            | inr s =>
                cases s with
                | inl k => norm_num [cornerPrices]
                | inr dk => norm_num [cornerPrices]
  · simp [cornerPrices, Fintype.sum_sum_type]
    norm_num
  · intro i s
    cases s with
    | inl g => norm_num [cornerAlloc]
    | inr s =>
        cases s with
        | inl dg =>
            obtain ⟨d, g⟩ := dg
            fin_cases i <;> cases d <;> norm_num [cornerAlloc]
        | inr s =>
            cases s with
            | inl deg => norm_num [cornerAlloc]
            | inr s =>
                cases s with
                | inl k => norm_num [cornerAlloc]
                | inr dk => norm_num [cornerAlloc]
  · intro i
    rw [halloc_val i, hwealth i]
  · intro i y hy hvaly
    rw [hwealth i] at hvaly
    have h1 := hU_le i y hy
    rw [hU_alloc i]
    linarith
  · intro g
    norm_num [cornerAlloc, cornerSector, cornerEconomy,
      Fin.sum_univ_two]
  · intro d g
    cases d <;>
      norm_num [cornerAlloc, cornerSector, cornerEconomy,
        Fin.sum_univ_two]
  · intro d e g
    norm_num [cornerAlloc, cornerEconomy, Fin.sum_univ_two]
  · intro k
    norm_num [cornerAlloc, Fin.sum_univ_two]
  · intro d k
    norm_num [cornerAlloc, Fin.sum_univ_two]
  · simp [midPricesLeaf, cornerPrices, sectorOutMid,
      cornerSector]
    norm_num
  · norm_num [cornerPrices, midPricesLeaf, sectorOutMid,
      cornerSector, Fintype.sum_bool]
  · intro i
    fin_cases i
    · exact ⟨true, (), by norm_num [sectorOutMid, cornerSector],
        by norm_num [cornerAlloc]⟩
    · exact ⟨false, (), by norm_num [sectorOutMid, cornerSector],
        by norm_num [cornerAlloc]⟩
  · intro i h
    obtain ⟨ε, hε, hgoods⟩ := h
    fin_cases i
    · have h1 := hgoods true ()
      norm_num [sectorOutMid, cornerSector, cornerAlloc] at h1
      linarith
    · have h1 := hgoods false ()
      norm_num [sectorOutMid, cornerSector, cornerAlloc] at h1
      linarith
  · intro i
    fin_cases i <;> rw [Finset.sum_filter] <;>
      simp [Fintype.sum_prod_type,
        cornerAlloc, midPricesLeaf, cornerPrices,
        sectorOutMid, cornerSector]
  · intro d
    cases d <;>
      simp [cornerPrices, leafPrices, sectorOutLeaf,
        cornerSector] <;>
      norm_num
  · norm_num [midNodeSpend, midNodeResources, cornerPrices,
      cornerAlloc, cornerJointEconomy, cornerEconomy,
      cornerSector, midPricesLeaf, leafPrices,
      Fintype.sum_bool]
  · norm_num [midNodeSpend, midNodeResources, cornerPrices,
      cornerAlloc, cornerJointEconomy, cornerEconomy,
      cornerSector, midPricesLeaf, leafPrices,
      Fintype.sum_bool]
  · simp [midPricesLeaf, leafPrices, cornerPrices,
      sectorOutMid, sectorOutLeaf, cornerSector]
    norm_num

/-- Equality with a corner is consistent with unboxed
optimality, so the sharp dichotomy does not assert that
corners occur only under a strict discount. Unit
dividends, intermediate and leaf prices one, root strip
price two equal to dividend value two, chosen
intermediate goods one at the false node and zero at the
true node, root strip holding one, unboxed optimal for
household zero of `witnessEconomy`. -/
theorem strip0_equality_with_corner_witness :
    ∃ (p x : CommodityLeaf Unit Bool Bool Unit -> ℝ),
      (∀ s, 0 ≤ x s) ∧
      (∀ x' : CommodityLeaf Unit Bool Bool Unit -> ℝ,
        (∀ s, 0 ≤ x' s) ->
        MaximumTheorem.val p x' ≤ MaximumTheorem.val p x ->
        witnessEconomy.U 0 (planLeafWithDividends
            (fun _ _ _ => 1) (fun _ _ _ _ => 1) x')
          ≤ witnessEconomy.U 0 (planLeafWithDividends
              (fun _ _ _ => 1) (fun _ _ _ _ => 1) x)) ∧
      x (Sum.inr (Sum.inl (true, ()))) = 0 ∧
      p (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))
        = ∑ d, ∑ g, midPricesLeaf p d g * 1 := by
  refine ⟨fun s => match s with
        | Sum.inl _ => 2
        | Sum.inr (Sum.inl _) => 1
        | Sum.inr (Sum.inr (Sum.inl _)) => 1
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 2
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => 1,
      fun s => match s with
        | Sum.inl _ => 0
        | Sum.inr (Sum.inl (d, _)) => if d = false then 1 else 0
        | Sum.inr (Sum.inr (Sum.inl _)) => 0
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 1
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => 0,
      ?_, ?_, rfl, by simp only [midPricesLeaf]; norm_num⟩
  · intro s
    cases s with
    | inl g => norm_num
    | inr s =>
        cases s with
        | inl dg =>
            obtain ⟨d, g⟩ := dg
            cases d <;> norm_num
        | inr s =>
            cases s with
            | inl deg => norm_num
            | inr s =>
                cases s with
                | inl k => norm_num
                | inr dk => norm_num
  · intro x' hx' hval
    have hval' : 2 * x' (Sum.inl ())
        + x' (Sum.inr (Sum.inl (false, ())))
        + x' (Sum.inr (Sum.inl (true, ())))
        + x' (Sum.inr (Sum.inr (Sum.inl ((false, false), ()))))
        + x' (Sum.inr (Sum.inr (Sum.inl ((false, true), ()))))
        + x' (Sum.inr (Sum.inr (Sum.inl ((true, false), ()))))
        + x' (Sum.inr (Sum.inr (Sum.inl ((true, true), ()))))
        + 2 * x' (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))
        + x' (Sum.inr (Sum.inr
            (Sum.inr (Sum.inr (false, ())))))
        + x' (Sum.inr (Sum.inr
            (Sum.inr (Sum.inr (true, ())))))
        ≤ 3 := by
      have h := hval
      rw [val_extendedLeafGoods, val_extendedLeafGoods] at h
      simp [valueLeafGoods, valueOf, midValue, leafValue,
        rootValue, claimPortfolioValue] at h
      linarith
    have hU : witnessEconomy.U 0 (planLeafWithDividends
          (fun _ _ _ => (1 : ℝ)) (fun _ _ _ _ => 1) x')
        = 4 * x' (Sum.inl ())
          + 2 * (x' (Sum.inr (Sum.inl (false, ())))
              + x' (Sum.inr (Sum.inr
                  (Sum.inr (Sum.inl ())))))
          + 2 * (x' (Sum.inr (Sum.inl (true, ())))
              + x' (Sum.inr (Sum.inr
                  (Sum.inr (Sum.inl ())))))
          + (1 / 4)
            * (x' (Sum.inr (Sum.inr
                  (Sum.inl ((false, false), ()))) )
                + x' (Sum.inr (Sum.inr
                    (Sum.inr (Sum.inr (false, ())))))
              + (x' (Sum.inr (Sum.inr
                    (Sum.inl ((false, true), ()))) )
                  + x' (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inr (false, ()))))))
              + (x' (Sum.inr (Sum.inr
                    (Sum.inl ((true, false), ()))) )
                  + x' (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inr (true, ()))))))
              + (x' (Sum.inr (Sum.inr
                    (Sum.inl ((true, true), ()))) )
                  + x' (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inr (true, ()))))))) := by
      simp [witnessEconomy, planLeafWithDividends]
      ring
    have hUx : witnessEconomy.U 0 (planLeafWithDividends
          (fun _ _ _ => (1 : ℝ)) (fun _ _ _ _ => 1)
          (fun s : CommodityLeaf Unit Bool Bool Unit =>
            match s with
            | Sum.inl _ => (0 : ℝ)
            | Sum.inr (Sum.inl (d, _)) =>
                if d = false then 1 else 0
            | Sum.inr (Sum.inr (Sum.inl _)) => 0
            | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 1
            | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => 0))
        = 6 := by
      simp [witnessEconomy, planLeafWithDividends]
      norm_num
    rw [hU, hUx]
    have h0 := hx' (Sum.inl ())
    have h1 := hx' (Sum.inr (Sum.inl (false, ())))
    have h2 := hx' (Sum.inr (Sum.inl (true, ())))
    have h3 := hx' (Sum.inr (Sum.inr
      (Sum.inl ((false, false), ()))))
    have h4 := hx' (Sum.inr (Sum.inr
      (Sum.inl ((false, true), ()))))
    have h5 := hx' (Sum.inr (Sum.inr
      (Sum.inl ((true, false), ()))))
    have h6 := hx' (Sum.inr (Sum.inr
      (Sum.inl ((true, true), ()))))
    have h7 := hx' (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))
    have h8 := hx' (Sum.inr (Sum.inr
      (Sum.inr (Sum.inr (false, ())))))
    have h9 := hx' (Sum.inr (Sum.inr
      (Sum.inr (Sum.inr (true, ())))))
    linarith


/-- R11 headline, PROVED as stated under
`jointLeafBoxLarge` and PARTIAL as sequential resale,
intermediate node budgets and a firm equilibrium.
Composing `jointLeaf_boxLarge_equilibrium_exists` by name
and retaining sector feasibility, sector profit
maximality and nonnegative profit: the joint leaf
equilibrium tuple with positive goods prices, strip
prices at most dividend value, budget exhaustion,
unboxed optimality, exact goods clearing, exact clearing
of every enlarged commodity after reallocation and sector
investment equal to required minima; partial dividend
value on each household held support at most strip price
for both strips, the variational Euler inequalities;
the sharp price dichotomy for both strips, equality or
strict discount with every household at a corner and gap
at most missed value; interiority implying equality;
exact root and intermediate node leg accounting with no
per-node budget balance asserted; strip holdings
financing plan dividends up to the exact gap terms;
sector profit incidence into theta net strip proceeds
plus dividend gaps, with theta profit in wealth under
strip equality; and feasible resale at equality
preserving value, plan, utility and budget exhaustion,
with zero-sum resale preserving aggregates, plans,
utilities and exact value changes. Sequential spot
resale, per-node budget balance, a differentiable Euler
equation, deriving interiority or cap largeness, and
cash receivers for output, investment and the profit gap
leg remain OPEN or NOWHERE as stated in the section
header. -/
theorem jointLeaf_sharp_dichotomy_node_budget_profit
    [DecidableEq L]
    (J : JointLeafEconomy I K D L G)
    (hM : jointLeafBoxLarge J) :
    ∃ (p : CommodityLeaf G D L K -> ℝ)
      (z : K -> TreeTuple D L G)
      (x : I -> CommodityLeaf G D L K -> ℝ),
      p ∈ GEOverlap.priceSimplex (CommodityLeaf G D L K) ∧
      (∀ k, z k ∈ treeTupleSet J.S k ∧
        (∀ z' : TreeTuple D L G,
          z' ∈ treeTupleSet J.S k ->
          sectorProfit (rootPricesLeaf p) (midPricesLeaf p)
              (leafPrices p) z'
            ≤ sectorProfit (rootPricesLeaf p)
                (midPricesLeaf p) (leafPrices p) (z k)) ∧
        0 ≤ sectorProfit (rootPricesLeaf p) (midPricesLeaf p)
            (leafPrices p) (z k)) ∧
      (∀ i, 0 < jointLeafWealth J p z i ∧
        x i ∈ budgetLeafBox J.M p (jointLeafWealth J p z i) ∧
        ∀ x' : CommodityLeaf G D L K -> ℝ,
          x' ∈ budgetLeafBox J.M p
              (jointLeafWealth J p z i) ->
          J.E.U i (planLeafWithDividends
              (sectorOutMid z) (sectorOutLeaf z) x')
            ≤ J.E.U i (planLeafWithDividends
                (sectorOutMid z) (sectorOutLeaf z)
                (x i))) ∧
      (∀ g, 0 < p (Sum.inl g)) ∧
      (∀ d g, 0 < p (Sum.inr (Sum.inl (d, g)))) ∧
      (∀ d e g,
        0 < p (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))) ∧
      (∀ k, p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
        ≤ ∑ d, ∑ g, midPricesLeaf p d g
            * sectorOutMid z k d g) ∧
      (∀ d k, p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
        ≤ ∑ e, ∑ g, (leafPrices p) d e g
            * sectorOutLeaf z k d e g) ∧
      (∀ i, MaximumTheorem.val p (x i)
        = jointLeafWealth J p z i) ∧
      (∀ i (x' : CommodityLeaf G D L K -> ℝ),
        (∀ s, 0 ≤ x' s) ->
        MaximumTheorem.val p x' ≤ jointLeafWealth J p z i ->
        J.E.U i (planLeafWithDividends
            (sectorOutMid z) (sectorOutLeaf z) x')
          ≤ J.E.U i (planLeafWithDividends
              (sectorOutMid z) (sectorOutLeaf z) (x i))) ∧
      (∀ g, (∑ i, x i (Sum.inl g)) + ∑ k, (z k).2.2.1 g
        = ∑ i, J.E.omegaRoot i g) ∧
      (∀ d g, (∑ i, x i (Sum.inr (Sum.inl (d, g))))
          + ∑ k, (z k).2.2.2.1 d g
        = ∑ i, J.E.omegaMid i d g) ∧
      (∀ d e g, (∑ i, x i
            (Sum.inr (Sum.inr (Sum.inl ((d, e), g)))))
        = ∑ i, J.E.endowLeaf i d e g) ∧
      (∀ s, jointLeafExcess J (jointLeafReallocate J p x) z s
        = 0) ∧
      (∀ k, (∀ g, (z k).2.2.1 g
          = reqRoot J.S.Δ (fun _ => J.S.stockRoot k)
              (fun _ => (z k).1) k g)
        ∧ ∀ d g, (z k).2.2.2.1 d g
            = reqMid J.S.Δ (fun _ => (z k).1)
                (fun _ => (z k).2.1) k d g) ∧
      (∀ k i, (∑ dg ∈ Finset.univ.filter
            (fun dg : D × G =>
              0 < x i (Sum.inr (Sum.inl dg))),
          midPricesLeaf p dg.1 dg.2
            * sectorOutMid z k dg.1 dg.2)
        ≤ p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))) ∧
      (∀ d k i, (∑ eg ∈ Finset.univ.filter
            (fun eg : L × G => 0 < x i
              (Sum.inr (Sum.inr (Sum.inl ((d, eg.1), eg.2))))),
          (leafPrices p) d eg.1 eg.2
            * sectorOutLeaf z k d eg.1 eg.2)
        ≤ p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))) ∧
      (∀ k, p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
            = ∑ d, ∑ g, midPricesLeaf p d g
                * sectorOutMid z k d g
          ∨ (p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
              < ∑ d, ∑ g, midPricesLeaf p d g
                  * sectorOutMid z k d g
            ∧ ∀ i, (∑ dg ∈ Finset.univ.filter
                  (fun dg : D × G =>
                    0 < x i (Sum.inr (Sum.inl dg))),
                midPricesLeaf p dg.1 dg.2
                  * sectorOutMid z k dg.1 dg.2)
              ≤ p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
              ∧ ((∑ d, ∑ g, midPricesLeaf p d g
                    * sectorOutMid z k d g)
                  - p (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inl k)))))
                ≤ (∑ d, ∑ g, midPricesLeaf p d g
                      * sectorOutMid z k d g)
                  - ∑ dg ∈ Finset.univ.filter
                      (fun dg : D × G =>
                        0 < x i (Sum.inr (Sum.inl dg))),
                    midPricesLeaf p dg.1 dg.2
                      * sectorOutMid z k dg.1 dg.2
              ∧ ∃ d g, 0 < sectorOutMid z k d g ∧
                  x i (Sum.inr (Sum.inl (d, g))) = 0)) ∧
      (∀ d k, p (Sum.inr (Sum.inr
              (Sum.inr (Sum.inr (d, k)))))
            = ∑ e, ∑ g, (leafPrices p) d e g
                * sectorOutLeaf z k d e g
          ∨ (p (Sum.inr (Sum.inr
                (Sum.inr (Sum.inr (d, k)))))
              < ∑ e, ∑ g, (leafPrices p) d e g
                  * sectorOutLeaf z k d e g
            ∧ ∀ i, (∑ eg ∈ Finset.univ.filter
                  (fun eg : L × G => 0 < x i
                    (Sum.inr (Sum.inr
                      (Sum.inl ((d, eg.1), eg.2))))),
                (leafPrices p) d eg.1 eg.2
                  * sectorOutLeaf z k d eg.1 eg.2)
              ≤ p (Sum.inr (Sum.inr
                  (Sum.inr (Sum.inr (d, k)))))
              ∧ ((∑ e, ∑ g, (leafPrices p) d e g
                    * sectorOutLeaf z k d e g)
                  - p (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inr (d, k))))))
                ≤ (∑ e, ∑ g, (leafPrices p) d e g
                      * sectorOutLeaf z k d e g)
                  - ∑ eg ∈ Finset.univ.filter
                      (fun eg : L × G => 0 < x i
                        (Sum.inr (Sum.inr
                          (Sum.inl ((d, eg.1), eg.2))))),
                    (leafPrices p) d eg.1 eg.2
                      * sectorOutLeaf z k d eg.1 eg.2
              ∧ ∃ e g, 0 < sectorOutLeaf z k d e g ∧
                  x i (Sum.inr (Sum.inr
                    (Sum.inl ((d, e), g)))) = 0)) ∧
      (∀ k, (∃ i ε, 0 < ε ∧ ∀ d g,
          ε * sectorOutMid z k d g
            ≤ x i (Sum.inr (Sum.inl (d, g)))) ->
        p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
          = ∑ d, ∑ g, midPricesLeaf p d g
              * sectorOutMid z k d g) ∧
      (∀ d k, (∃ i ε, 0 < ε ∧ ∀ e g,
          ε * sectorOutLeaf z k d e g
            ≤ x i (Sum.inr (Sum.inr
                (Sum.inl ((d, e), g))))) ->
        p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
          = ∑ e, ∑ g, (leafPrices p) d e g
              * sectorOutLeaf z k d e g) ∧
      (∀ i, MaximumTheorem.val p (x i)
          = rootNodeSpend p (x i)
            + ∑ d, midNodeSpend p (x i) d
        ∧ jointLeafWealth J p z i
          = rootNodeResources J p z i
            + ∑ d, midNodeResources J p z i d
        ∧ (rootNodeSpend p (x i) - rootNodeResources J p z i)
          + ∑ d, (midNodeSpend p (x i) d
              - midNodeResources J p z i d) = 0) ∧
      (∀ i d, (∑ e, ∑ g, (leafPrices p) d e g
            * planLeafWithDividends (sectorOutMid z)
                (sectorOutLeaf z) (x i)
                (Sum.inr (Sum.inr (d, e))) g)
          = (∑ e, ∑ g, (leafPrices p) d e g
                * x i (Sum.inr (Sum.inr
                    (Sum.inl ((d, e), g)))))
            + (∑ k, p (Sum.inr (Sum.inr
                  (Sum.inr (Sum.inr (d, k)))))
                * x i (Sum.inr (Sum.inr
                    (Sum.inr (Sum.inr (d, k))))))
            + ∑ k, x i (Sum.inr (Sum.inr
                  (Sum.inr (Sum.inr (d, k)))))
                * ((∑ e, ∑ g, (leafPrices p) d e g
                      * sectorOutLeaf z k d e g)
                  - p (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inr (d, k))))))) ∧
      (∀ i, (∑ d, ∑ g, midPricesLeaf p d g
            * planLeafWithDividends (sectorOutMid z)
                (sectorOutLeaf z) (x i)
                (Sum.inr (Sum.inl d)) g)
          = (∑ d, ∑ g, midPricesLeaf p d g
                * x i (Sum.inr (Sum.inl (d, g))))
            + (∑ k, p (Sum.inr (Sum.inr
                  (Sum.inr (Sum.inl k))))
                * x i (Sum.inr (Sum.inr
                    (Sum.inr (Sum.inl k)))))
            + ∑ k, x i (Sum.inr (Sum.inr
                  (Sum.inr (Sum.inl k))))
                * ((∑ d, ∑ g, midPricesLeaf p d g
                      * sectorOutMid z k d g)
                  - p (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inl k)))))) ∧
      (∀ k, sectorProfit (rootPricesLeaf p)
            (midPricesLeaf p) (leafPrices p) (z k)
          = (p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
              + (∑ d, p (Sum.inr (Sum.inr
                    (Sum.inr (Sum.inr (d, k))))))
              - ((∑ g, rootPricesLeaf p g * (z k).2.2.1 g)
                + ∑ d, ∑ g, midPricesLeaf p d g
                    * (z k).2.2.2.1 d g))
            + (((∑ d, ∑ g, midPricesLeaf p d g
                    * sectorOutMid z k d g)
                  - p (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inl k)))))
              + ∑ d, ((∑ e, ∑ g, (leafPrices p) d e g
                    * sectorOutLeaf z k d e g)
                  - p (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inr (d, k)))))))
        ∧ (∑ i, J.E.theta i k
            * (p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
              + (∑ d, p (Sum.inr (Sum.inr
                    (Sum.inr (Sum.inr (d, k))))))
              - ((∑ g, rootPricesLeaf p g * (z k).2.2.1 g)
                + ∑ d, ∑ g, midPricesLeaf p d g
                    * (z k).2.2.2.1 d g)))
          = p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
            + (∑ d, p (Sum.inr (Sum.inr
                  (Sum.inr (Sum.inr (d, k))))))
            - ((∑ g, rootPricesLeaf p g * (z k).2.2.1 g)
              + ∑ d, ∑ g, midPricesLeaf p d g
                  * (z k).2.2.2.1 d g)) ∧
      ((∀ k, p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
          = ∑ d, ∑ g, midPricesLeaf p d g
              * sectorOutMid z k d g) ->
        (∀ d k, p (Sum.inr (Sum.inr
              (Sum.inr (Sum.inr (d, k)))))
          = ∑ e, ∑ g, (leafPrices p) d e g
              * sectorOutLeaf z k d e g) ->
        ∀ i, jointLeafWealth J p z i
          = ((∑ g, rootPricesLeaf p g * J.E.omegaRoot i g)
              + (∑ d, ∑ g, midPricesLeaf p d g
                  * J.E.omegaMid i d g)
              + ∑ d, ∑ e, ∑ g, (leafPrices p) d e g
                  * J.E.endowLeaf i d e g)
            + ∑ k, J.E.theta i k
                * sectorProfit (rootPricesLeaf p)
                    (midPricesLeaf p) (leafPrices p)
                    (z k)) ∧
      (∀ k, p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
            = ∑ d, ∑ g, midPricesLeaf p d g
                * sectorOutMid z k d g ->
          ∀ i ε, (∀ s, 0 ≤ (x i
                + rebalanceStrip0 L (sectorOutMid z) k ε) s) ->
            MaximumTheorem.val p
                  (x i + rebalanceStrip0 L (sectorOutMid z)
                    k ε)
                = jointLeafWealth J p z i
              ∧ planLeafWithDividends (sectorOutMid z)
                    (sectorOutLeaf z)
                    (x i + rebalanceStrip0 L (sectorOutMid z)
                      k ε)
                  = planLeafWithDividends (sectorOutMid z)
                      (sectorOutLeaf z) (x i)
              ∧ J.E.U i (planLeafWithDividends
                    (sectorOutMid z) (sectorOutLeaf z)
                    (x i + rebalanceStrip0 L (sectorOutMid z)
                      k ε))
                  = J.E.U i (planLeafWithDividends
                      (sectorOutMid z) (sectorOutLeaf z)
                      (x i))) ∧
      (∀ d k, p (Sum.inr (Sum.inr
              (Sum.inr (Sum.inr (d, k)))))
            = ∑ e, ∑ g, (leafPrices p) d e g
                * sectorOutLeaf z k d e g ->
          ∀ i ε, (∀ s, 0 ≤ (x i
                + rebalanceStrip1 (sectorOutLeaf z)
                    d k ε) s) ->
            MaximumTheorem.val p
                  (x i + rebalanceStrip1 (sectorOutLeaf z)
                    d k ε)
                = jointLeafWealth J p z i
              ∧ planLeafWithDividends (sectorOutMid z)
                    (sectorOutLeaf z)
                    (x i + rebalanceStrip1 (sectorOutLeaf z)
                      d k ε)
                  = planLeafWithDividends (sectorOutMid z)
                      (sectorOutLeaf z) (x i)
              ∧ J.E.U i (planLeafWithDividends
                    (sectorOutMid z) (sectorOutLeaf z)
                    (x i + rebalanceStrip1 (sectorOutLeaf z)
                      d k ε))
                  = J.E.U i (planLeafWithDividends
                      (sectorOutMid z) (sectorOutLeaf z)
                      (x i))) ∧
      (∀ k (ε : I -> ℝ), (∑ i, ε i) = 0 ->
        (∀ i s, 0 ≤ (x i
            + rebalanceStrip0 L (sectorOutMid z) k (ε i)) s) ->
        (∀ s, (∑ i, (x i
              + rebalanceStrip0 L (sectorOutMid z)
                k (ε i)) s)
            = ∑ i, x i s)
          ∧ ∀ i, planLeafWithDividends (sectorOutMid z)
                (sectorOutLeaf z)
                (x i + rebalanceStrip0 L (sectorOutMid z)
                  k (ε i))
              = planLeafWithDividends (sectorOutMid z)
                  (sectorOutLeaf z) (x i)
            ∧ J.E.U i (planLeafWithDividends
                  (sectorOutMid z) (sectorOutLeaf z)
                  (x i + rebalanceStrip0 L (sectorOutMid z)
                    k (ε i)))
                = J.E.U i (planLeafWithDividends
                    (sectorOutMid z) (sectorOutLeaf z)
                    (x i))
            ∧ MaximumTheorem.val p
                  (x i + rebalanceStrip0 L (sectorOutMid z)
                    k (ε i))
                = jointLeafWealth J p z i
                  + ε i * (p (Sum.inr (Sum.inr
                        (Sum.inr (Sum.inl k))))
                      - ∑ d, ∑ g, midPricesLeaf p d g
                          * sectorOutMid z k d g)) ∧
      (∀ d k (ε : I -> ℝ), (∑ i, ε i) = 0 ->
        (∀ i s, 0 ≤ (x i
            + rebalanceStrip1 (sectorOutLeaf z)
                d k (ε i)) s) ->
        (∀ s, (∑ i, (x i
              + rebalanceStrip1 (sectorOutLeaf z)
                d k (ε i)) s)
            = ∑ i, x i s)
          ∧ ∀ i, planLeafWithDividends (sectorOutMid z)
                (sectorOutLeaf z)
                (x i + rebalanceStrip1 (sectorOutLeaf z)
                  d k (ε i))
              = planLeafWithDividends (sectorOutMid z)
                  (sectorOutLeaf z) (x i)
            ∧ J.E.U i (planLeafWithDividends
                  (sectorOutMid z) (sectorOutLeaf z)
                  (x i + rebalanceStrip1 (sectorOutLeaf z)
                    d k (ε i)))
                = J.E.U i (planLeafWithDividends
                    (sectorOutMid z) (sectorOutLeaf z)
                    (x i))
            ∧ MaximumTheorem.val p
                  (x i + rebalanceStrip1 (sectorOutLeaf z)
                    d k (ε i))
                = jointLeafWealth J p z i
                  + ε i * (p (Sum.inr (Sum.inr
                        (Sum.inr (Sum.inr (d, k)))))
                      - ∑ e, ∑ g, (leafPrices p) d e g
                          * sectorOutLeaf z k d e g)) := by
  obtain ⟨p, z, x, hp, hsector, hhouse, _hexcess, _hwal,
    _hx_lt, hprice_root, hprice_mid, hprice_leaf,
    _hdich0, _hdich1, hstrip0_le, hstrip1_le,
    hexhaust, hunboxed, hroot_exact, hmid_exact,
    hleaf_exact, _hleaf_value_pos, _hrealloc_lt,
    _hrealloc_val, _hrealloc_plan, hrealloc_excess,
    _hrealloc_agg_mid, _hrealloc_agg_leaf,
    hinvestment_req⟩ :=
    jointLeaf_boxLarge_equilibrium_exists J hM
  have hx_nonneg : ∀ i s, 0 ≤ x i s :=
    fun i s => ((hhouse i).2.1.1 s).1
  have hopt : ∀ i (x' : CommodityLeaf G D L K -> ℝ),
      (∀ s, 0 ≤ x' s) ->
      MaximumTheorem.val p x'
        ≤ MaximumTheorem.val p (x i) ->
      J.E.U i (planLeafWithDividends
          (sectorOutMid z) (sectorOutLeaf z) x')
        ≤ J.E.U i (planLeafWithDividends
            (sectorOutMid z) (sectorOutLeaf z) (x i)) :=
    fun i x' hx' hval => hunboxed i x' hx'
      (by rw [← hexhaust i]; exact hval)
  have houtMid_nonneg : ∀ k d g, 0 ≤ sectorOutMid z k d g := by
    intro k d g
    have hfeas := (mem_treeTupleSet.mp (hsector k).1).1
    exact J.S.Φ_nonneg k ((z k).1 d) 0 _
      (hfeas.2.2.2.2.1 d) g
  have houtLeaf_nonneg : ∀ k d e g,
      0 ≤ sectorOutLeaf z k d e g := by
    intro k d e g
    have hfeas := (mem_treeTupleSet.mp (hsector k).1).1
    exact J.S.Φ_nonneg k ((z k).2.1 d e) 0 _
      (hfeas.2.2.2.2.2.1 d e) g
  have hpartial0 : ∀ k i, (∑ dg ∈ Finset.univ.filter
        (fun dg : D × G => 0 < x i (Sum.inr (Sum.inl dg))),
      midPricesLeaf p dg.1 dg.2 * sectorOutMid z k dg.1 dg.2)
      ≤ p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))) := by
    intro k i
    refine strip0_partial_replication_le_price J.E i p (x i)
      (sectorOutMid z) (sectorOutLeaf z) houtMid_nonneg
      (hx_nonneg i) (hopt i) hprice_root k
      (Finset.univ.filter
        (fun dg : D × G => 0 < x i (Sum.inr (Sum.inl dg))))
      (fun dg hdg => (Finset.mem_filter.mp hdg).2)
  have hpartial1 : ∀ d k i, (∑ eg ∈ Finset.univ.filter
        (fun eg : L × G => 0 < x i
          (Sum.inr (Sum.inr (Sum.inl ((d, eg.1), eg.2))))),
      (leafPrices p) d eg.1 eg.2
        * sectorOutLeaf z k d eg.1 eg.2)
      ≤ p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k))))) := by
    intro d k i
    refine strip1_partial_replication_le_price J.E i p (x i)
      (sectorOutMid z) (sectorOutLeaf z) houtLeaf_nonneg
      (hx_nonneg i) (hopt i) hprice_root d k
      (Finset.univ.filter
        (fun eg : L × G => 0 < x i
          (Sum.inr (Sum.inr (Sum.inl ((d, eg.1), eg.2))))))
      (fun eg heg => (Finset.mem_filter.mp heg).2)
  have hdichotomy0 : ∀ k,
      p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
          = ∑ d, ∑ g, midPricesLeaf p d g
              * sectorOutMid z k d g
        ∨ (p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
            < ∑ d, ∑ g, midPricesLeaf p d g
                * sectorOutMid z k d g
          ∧ ∀ i, (∑ dg ∈ Finset.univ.filter
                (fun dg : D × G =>
                  0 < x i (Sum.inr (Sum.inl dg))),
              midPricesLeaf p dg.1 dg.2
                * sectorOutMid z k dg.1 dg.2)
            ≤ p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
            ∧ ((∑ d, ∑ g, midPricesLeaf p d g
                  * sectorOutMid z k d g)
                - p (Sum.inr (Sum.inr
                    (Sum.inr (Sum.inl k)))))
              ≤ (∑ d, ∑ g, midPricesLeaf p d g
                    * sectorOutMid z k d g)
                - ∑ dg ∈ Finset.univ.filter
                    (fun dg : D × G =>
                      0 < x i (Sum.inr (Sum.inl dg))),
                  midPricesLeaf p dg.1 dg.2
                    * sectorOutMid z k dg.1 dg.2
            ∧ ∃ d g, 0 < sectorOutMid z k d g ∧
                x i (Sum.inr (Sum.inl (d, g))) = 0) := by
    intro k
    by_cases heq : p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
        = ∑ d, ∑ g, midPricesLeaf p d g
            * sectorOutMid z k d g
    · exact Or.inl heq
    · refine Or.inr ⟨lt_of_le_of_ne (hstrip0_le k) heq,
        fun i => ⟨hpartial0 k i, by
          have h := hpartial0 k i
          linarith, ?_⟩⟩
      by_contra hcorner
      push Not at hcorner
      have hpartial_eq : (∑ dg ∈ Finset.univ.filter
            (fun dg : D × G =>
              0 < x i (Sum.inr (Sum.inl dg))),
          midPricesLeaf p dg.1 dg.2
            * sectorOutMid z k dg.1 dg.2)
          = ∑ d, ∑ g, midPricesLeaf p d g
              * sectorOutMid z k d g := by
        have h1 : (∑ dg ∈ Finset.univ.filter
              (fun dg : D × G =>
                0 < x i (Sum.inr (Sum.inl dg))),
            midPricesLeaf p dg.1 dg.2
              * sectorOutMid z k dg.1 dg.2)
            = ∑ dg : D × G, midPricesLeaf p dg.1 dg.2
                * sectorOutMid z k dg.1 dg.2 := by
          refine Finset.sum_subset (Finset.filter_subset _ _) ?_
          intro dg _ hdg
          have hx0 : x i (Sum.inr (Sum.inl dg)) = 0 := by
            have hnot : ¬ 0 < x i (Sum.inr (Sum.inl dg)) :=
              fun hpos => hdg (Finset.mem_filter.mpr
                ⟨Finset.mem_univ dg, hpos⟩)
            exact le_antisymm (le_of_not_gt hnot)
              (hx_nonneg i _)
          have hout0 : sectorOutMid z k dg.1 dg.2 = 0 := by
            by_contra hne
            have hpos : 0 < sectorOutMid z k dg.1 dg.2 :=
              lt_of_le_of_ne (houtMid_nonneg k dg.1 dg.2)
                (Ne.symm hne)
            exact hcorner dg.1 dg.2 hpos hx0
          rw [hout0, mul_zero]
        rw [h1, ← Finset.univ_product_univ, Finset.sum_product]
      have hle := hpartial0 k i
      rw [hpartial_eq] at hle
      exact heq (le_antisymm (hstrip0_le k) hle)
  have hdichotomy1 : ∀ d k,
      p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
          = ∑ e, ∑ g, (leafPrices p) d e g
              * sectorOutLeaf z k d e g
        ∨ (p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
            < ∑ e, ∑ g, (leafPrices p) d e g
                * sectorOutLeaf z k d e g
          ∧ ∀ i, (∑ eg ∈ Finset.univ.filter
                (fun eg : L × G => 0 < x i
                  (Sum.inr (Sum.inr
                    (Sum.inl ((d, eg.1), eg.2))))),
              (leafPrices p) d eg.1 eg.2
                * sectorOutLeaf z k d eg.1 eg.2)
            ≤ p (Sum.inr (Sum.inr
                (Sum.inr (Sum.inr (d, k)))))
            ∧ ((∑ e, ∑ g, (leafPrices p) d e g
                  * sectorOutLeaf z k d e g)
                - p (Sum.inr (Sum.inr
                    (Sum.inr (Sum.inr (d, k))))))
              ≤ (∑ e, ∑ g, (leafPrices p) d e g
                    * sectorOutLeaf z k d e g)
                - ∑ eg ∈ Finset.univ.filter
                    (fun eg : L × G => 0 < x i
                      (Sum.inr (Sum.inr
                        (Sum.inl ((d, eg.1), eg.2))))),
                  (leafPrices p) d eg.1 eg.2
                    * sectorOutLeaf z k d eg.1 eg.2
            ∧ ∃ e g, 0 < sectorOutLeaf z k d e g ∧
                x i (Sum.inr (Sum.inr
                  (Sum.inl ((d, e), g)))) = 0) := by
    intro d k
    by_cases heq : p (Sum.inr (Sum.inr
          (Sum.inr (Sum.inr (d, k)))))
        = ∑ e, ∑ g, (leafPrices p) d e g
            * sectorOutLeaf z k d e g
    · exact Or.inl heq
    · refine Or.inr ⟨lt_of_le_of_ne (hstrip1_le d k) heq,
        fun i => ⟨hpartial1 d k i, by
          have h := hpartial1 d k i
          linarith, ?_⟩⟩
      by_contra hcorner
      push Not at hcorner
      have hpartial_eq : (∑ eg ∈ Finset.univ.filter
            (fun eg : L × G => 0 < x i
              (Sum.inr (Sum.inr (Sum.inl ((d, eg.1), eg.2))))),
          (leafPrices p) d eg.1 eg.2
            * sectorOutLeaf z k d eg.1 eg.2)
          = ∑ e, ∑ g, (leafPrices p) d e g
              * sectorOutLeaf z k d e g := by
        have h1 : (∑ eg ∈ Finset.univ.filter
              (fun eg : L × G => 0 < x i
                (Sum.inr (Sum.inr
                  (Sum.inl ((d, eg.1), eg.2))))),
            (leafPrices p) d eg.1 eg.2
              * sectorOutLeaf z k d eg.1 eg.2)
            = ∑ eg : L × G, (leafPrices p) d eg.1 eg.2
                * sectorOutLeaf z k d eg.1 eg.2 := by
          refine Finset.sum_subset (Finset.filter_subset _ _) ?_
          intro eg _ heg
          have hx0 : x i (Sum.inr (Sum.inr
              (Sum.inl ((d, eg.1), eg.2)))) = 0 := by
            have hnot : ¬ 0 < x i (Sum.inr (Sum.inr
                (Sum.inl ((d, eg.1), eg.2)))) :=
              fun hpos => heg (Finset.mem_filter.mpr
                ⟨Finset.mem_univ eg, hpos⟩)
            exact le_antisymm (le_of_not_gt hnot)
              (hx_nonneg i _)
          have hout0 : sectorOutLeaf z k d eg.1 eg.2 = 0 := by
            by_contra hne
            have hpos : 0 < sectorOutLeaf z k d eg.1 eg.2 :=
              lt_of_le_of_ne (houtLeaf_nonneg k d eg.1 eg.2)
                (Ne.symm hne)
            exact hcorner eg.1 eg.2 hpos hx0
          rw [hout0, mul_zero]
        rw [h1, ← Finset.univ_product_univ, Finset.sum_product]
      have hle := hpartial1 d k i
      rw [hpartial_eq] at hle
      exact heq (le_antisymm (hstrip1_le d k) hle)
  refine ⟨p, z, x, hp, hsector, hhouse, hprice_root,
    hprice_mid, hprice_leaf, hstrip0_le, hstrip1_le,
    hexhaust, hunboxed, hroot_exact, hmid_exact,
    hleaf_exact, hrealloc_excess, hinvestment_req,
    hpartial0, hpartial1, hdichotomy0, hdichotomy1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hinterior
    obtain ⟨i, ε, hε, hgoods⟩ := hinterior
    refine le_antisymm (hstrip0_le k) ?_
    exact strip0_dividend_value_le_price_of_interior J.E i p
      (x i) (sectorOutMid z) (sectorOutLeaf z)
      (hx_nonneg i) (hopt i) hprice_root k ⟨ε, hε, hgoods⟩
  · intro d k hinterior
    obtain ⟨i, ε, hε, hgoods⟩ := hinterior
    refine le_antisymm (hstrip1_le d k) ?_
    exact strip1_dividend_value_le_price_of_interior J.E i p
      (x i) (sectorOutMid z) (sectorOutLeaf z)
      (hx_nonneg i) (hopt i) hprice_root d k ⟨ε, hε, hgoods⟩
  · intro i
    refine ⟨val_eq_root_add_midNodeSpend p (x i),
      jointLeafWealth_eq_root_add_midNodeResources J p z i,
      ?_⟩
    have h := hexhaust i
    rw [val_eq_root_add_midNodeSpend p (x i),
      jointLeafWealth_eq_root_add_midNodeResources J p z i]
      at h
    rw [Finset.sum_sub_distrib]
    linarith
  · intro i d
    exact leaf_plan_value_eq_spend_add_strip1_add_gap p (x i)
      (sectorOutMid z) (sectorOutLeaf z) d
  · intro i
    exact mid_plan_value_eq_spend_add_strip0_add_gap p (x i)
      (sectorOutMid z) (sectorOutLeaf z)
  · intro k
    exact ⟨sectorProfit_eq_net_strip_proceeds_add_gaps p z k,
      theta_sum_mul J.E k _⟩
  · intro heq0 heq1 i
    exact jointLeafWealth_eq_goods_add_theta_profit_of_strip_eq
      J p z i heq0 heq1
  · intro k heq i ε _halt_nonneg
    obtain ⟨hval, hplan⟩ :=
      resaleStrip0_neutral_of_price_eq p (sectorOutMid z)
        (sectorOutLeaf z) (x i) k ε heq
    exact ⟨by rw [hval, hexhaust i], hplan, by rw [hplan]⟩
  · intro d k heq i ε _halt_nonneg
    obtain ⟨hval, hplan⟩ :=
      resaleStrip1_neutral_of_price_eq p (sectorOutMid z)
        (sectorOutLeaf z) (x i) d k ε heq
    exact ⟨by rw [hval, hexhaust i], hplan, by rw [hplan]⟩
  · intro k ε hsum _halt_nonneg
    obtain ⟨hagg, hplan⟩ := resaleStrip0_zero_sum
      (sectorOutMid z) (sectorOutLeaf z) x k ε hsum
    refine ⟨hagg, fun i => ⟨hplan i, by rw [hplan i], ?_⟩⟩
    rw [val_add_bundle, val_rebalanceStrip0, hexhaust i]
  · intro d k ε hsum _halt_nonneg
    obtain ⟨hagg, hplan⟩ := resaleStrip1_zero_sum
      (sectorOutMid z) (sectorOutLeaf z) x d k ε hsum
    refine ⟨hagg, fun i => ⟨hplan i, by rw [hplan i], ?_⟩⟩
    rw [val_add_bundle, val_rebalanceStrip1, hexhaust i]

/-- R11 witness, applying
`jointLeaf_sharp_dichotomy_node_budget_profit` by name to
`jointLeafWitnessEconomy` with
`jointLeafWitness_boxLarge` and retaining sector
feasibility and profit maximality, positive goods
prices, strip prices at most dividend value, exact
clearing against aggregate endowment `2`, partial
support bounds, the sharp dichotomy for both strips,
node leg accounting, profit incidence, box bound `10`
and initial holdings one half. No unique price and no
strip price equality is asserted at the witness
allocation. -/
theorem jointLeaf_sharp_dichotomy_witness :
    ∃ (p : CommodityLeaf Unit Bool Bool Unit -> ℝ)
      (z : Unit -> TreeTuple Bool Bool Unit)
      (x : Fin 2 -> CommodityLeaf Unit Bool Bool Unit -> ℝ),
      p ∈ GEOverlap.priceSimplex
          (CommodityLeaf Unit Bool Bool Unit) ∧
      (∀ k, z k ∈ treeTupleSet jointWitnessTech k ∧
        (∀ z' : TreeTuple Bool Bool Unit,
          z' ∈ treeTupleSet jointWitnessTech k ->
          sectorProfit (rootPricesLeaf p) (midPricesLeaf p)
              (leafPrices p) z'
            ≤ sectorProfit (rootPricesLeaf p)
                (midPricesLeaf p) (leafPrices p) (z k)) ∧
        0 ≤ sectorProfit (rootPricesLeaf p) (midPricesLeaf p)
            (leafPrices p) (z k)) ∧
      (∀ g, 0 < p (Sum.inl g)) ∧
      (∀ d g, 0 < p (Sum.inr (Sum.inl (d, g)))) ∧
      (∀ d e g,
        0 < p (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))) ∧
      (∀ k, p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
        ≤ ∑ d, ∑ g, midPricesLeaf p d g
            * sectorOutMid z k d g) ∧
      (∀ d k, p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
        ≤ ∑ e, ∑ g, (leafPrices p) d e g
            * sectorOutLeaf z k d e g) ∧
      (∀ g, (∑ i, x i (Sum.inl g)) + ∑ k, (z k).2.2.1 g
        = 2) ∧
      (∀ d g, (∑ i, x i (Sum.inr (Sum.inl (d, g))))
          + ∑ k, (z k).2.2.2.1 d g = 2) ∧
      (∀ d e g, (∑ i, x i
            (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))) = 2) ∧
      (∀ k i, (∑ dg ∈ Finset.univ.filter
            (fun dg : Bool × Unit =>
              0 < x i (Sum.inr (Sum.inl dg))),
          midPricesLeaf p dg.1 dg.2
            * sectorOutMid z k dg.1 dg.2)
        ≤ p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))) ∧
      (∀ k, p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
            = ∑ d, ∑ g, midPricesLeaf p d g
                * sectorOutMid z k d g
          ∨ (p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
              < ∑ d, ∑ g, midPricesLeaf p d g
                  * sectorOutMid z k d g
            ∧ ∀ i, ∃ d g, 0 < sectorOutMid z k d g ∧
                x i (Sum.inr (Sum.inl (d, g))) = 0)) ∧
      (∀ i, (rootNodeSpend p (x i)
            - rootNodeResources jointLeafWitnessEconomy
                p z i)
          + ∑ d, (midNodeSpend p (x i) d
              - midNodeResources jointLeafWitnessEconomy
                  p z i d) = 0) ∧
      (∀ k, sectorProfit (rootPricesLeaf p)
            (midPricesLeaf p) (leafPrices p) (z k)
          = (p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
              + (∑ d, p (Sum.inr (Sum.inr
                    (Sum.inr (Sum.inr (d, k))))))
              - ((∑ g, rootPricesLeaf p g * (z k).2.2.1 g)
                + ∑ d, ∑ g, midPricesLeaf p d g
                    * (z k).2.2.2.1 d g))
            + (((∑ d, ∑ g, midPricesLeaf p d g
                    * sectorOutMid z k d g)
                  - p (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inl k)))))
              + ∑ d, ((∑ e, ∑ g, (leafPrices p) d e g
                    * sectorOutLeaf z k d e g)
                  - p (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inr (d, k)))))))) ∧
      jointLeafWitnessEconomy.M = 10 ∧
      (∀ i k, leafWitnessEconomy.theta i k = 1 / 2) := by
  obtain ⟨p, z, x, hp, hsector, _hhouse, hprice_root,
    hprice_mid, hprice_leaf, hstrip0_le, hstrip1_le,
    _hexhaust, _hunboxed, hroot_exact, hmid_exact,
    hleaf_exact, _hrealloc_excess, _hinvestment_req,
    hpartial0, _hpartial1, hdichotomy0, _hdichotomy1,
    _hinterior0, _hinterior1, hnode, _hleaf_finance,
    _hmid_finance, hprofit, _htheta_profit, _hresale0,
    _hresale1, _hzero0, _hzero1⟩ :=
    jointLeaf_sharp_dichotomy_node_budget_profit
      jointLeafWitnessEconomy jointLeafWitness_boxLarge
  refine ⟨p, z, x, hp, hsector, hprice_root, hprice_mid,
    hprice_leaf, hstrip0_le, hstrip1_le, ?_, ?_, ?_,
    hpartial0, ?_, fun i => (hnode i).2.2,
    fun k => (hprofit k).1, rfl, fun i k => rfl⟩
  · intro g
    have h := hroot_exact g
    simpa [jointLeafWitnessEconomy, leafWitnessEconomy,
      witnessEconomy, Fin.sum_univ_two] using h
  · intro d g
    have h := hmid_exact d g
    simpa [jointLeafWitnessEconomy, leafWitnessEconomy,
      witnessEconomy, Fin.sum_univ_two] using h
  · intro d e g
    have h := hleaf_exact d e g
    simpa [jointLeafWitnessEconomy, leafWitnessEconomy,
      Fin.sum_univ_two] using h
  · intro k
    rcases hdichotomy0 k with heq | hstrict
    · exact Or.inl heq
    · exact Or.inr ⟨hstrict.1,
        fun i => (hstrict.2 i).2.2⟩

/-! R11 closing limits. Proved in this round: partial
replication on the held support for both strips, the
sharp price dichotomy at the joint leaf equilibrium with
sector maximality retained, strict discount with every
household at a corner and gap at most missed value in
the strict branch, interiority implying equality, an
explicit strict discount equilibrium under exact
clearing showing interiority and per-node budget balance
are not derivable from current primitives, equality with
a corner under unboxed optimality, exact root and
intermediate node leg accounting, strip holdings
financing plan dividends up to exact gap terms, sector
profit incidence into theta net strip proceeds plus
dividend gaps with theta profit in wealth under strip
equality, and feasible resale and zero-sum resale
composed with value, plan, utility and budget
consequences. PARTIAL and OPEN: sequential spot resale
after a shock is known, per-node budget balance or
borrowing constraints as derived facts, a per-node split
of the root strip price, a differentiable Euler equation
without differentiability primitives, deriving
interiority, essentiality or Inada conditions as a
modelling decision, deriving cap largeness or box
largeness at equilibrium prices, resale and rebalancing
of intermediate holdings into contingent strips as a
sequential market, issuance, and a firm equilibrium with
cash output buyers, cash investment suppliers and a cash
profit receiver. No quantity is paid twice: output is
paid in kind once to strip holders, net strip proceeds
are paid once to initial owners through wealth, the
dividend gap leg is cash to no one, investment is
charged once to initial owners and used once in goods
clearing, and node leg deficits cancel only against node
leg surpluses through the single root Arrow budget. -/

/-! ### Sequential node spot budget disaggregation round (R12)

Status: PROVED as stated, PARTIAL as a sequential spot
market and as a firm equilibrium. This round is not a
genuine sequential equilibrium existence theorem and does
not derive per-node budgets from an Arrow allocation
without added instruments. It disaggregates the Arrow
equilibrium of R9, on the reallocated allocation with
exact clearing of every commodity, into a root spot budget
and one spot budget below each intermediate node, using
supplied zero-sum node transfers `t i d`. The transfers
are an Arrow securities or completeness asset: they are
unrestricted in sign, there is no borrowing constraint,
no transfer issuer inside the model, and no sequential
price formation. Spot prices are derived from the Arrow
price vector under the supplied normalisation that the
goods prices at each node sum to one in spot units. The
normalisation weights `lambdaRoot` and `lambdaMid` are
sums of positive Arrow goods prices; they carry no
probability or discount interpretation. Leaf goods below
`d` are traded forward at node `d` and priced in node
`d` spot units. The sector remains root timed: sector
choice is the R9 capped profit maximisation at Arrow
prices, with no sector cash budget at any node.

Audit caveats, worst first. First, the transfers do the
work: with `t` unrestricted and chosen after the Arrow
allocation, per-node budget equality is an accounting
disaggregation, not a derived sequential constraint, and
the corner NEGATIVE below shows the false node budget
fails for household zero at `t = 0` for every admissible
contingent holding with aggregate clearing one. Second,
the root strip has no per-node price split: `spotQ0` is
one root spot price for the whole intermediate dividend
bundle, and no per-node Euler equation for the root
strip is stated. Third, contingent strips are bought at
the root as `a1`, resold or marked to market at node
`d` at `spotR1`, and the final holding is the Arrow
contingent holding; in the disaggregation `a1` equals
that final holding, so no resale trade need occur and
no resale price formation is proved. Fourth, dividends
are paid in kind and are not cash entries in the spot
budgets; the gross plan financing identities are stated
separately with their gap terms, so output value is not
counted both in kind and in cash. Fifth, investment is
already deducted from initial owner endowments in
proportion to `theta` in the spot resources and is not
charged again in any spot budget. Sixth, interiority,
cap largeness and box largeness at equilibrium prices
are not derived; strip equality and theta profit in
wealth hold only under the named interiority or
equality conditions. Seventh, resale and rebalancing
neutrality hold only at strip price equality and with
post-trade nonnegativity; the feasibility NEGATIVE
below shows zero-sum resale can drive a holding
negative when that hypothesis is dropped.

Overlap audit, exact names reused. The headline composes
`jointLeaf_boxLarge_equilibrium_exists` by name and uses
its reallocated allocation, so exact clearing, plan
equality and budget exhaustion are the R9 facts for
`jointLeafReallocate`, not facts mixed from a different
existential. It reuses `rootNodeSpend`, `midNodeSpend`,
`rootNodeResources`, `midNodeResources`,
`val_eq_root_add_midNodeSpend`,
`jointLeafWealth_eq_root_add_midNodeResources`,
`leaf_plan_value_eq_spend_add_strip1_add_gap`,
`mid_plan_value_eq_spend_add_strip0_add_gap`,
`sectorProfit_eq_net_strip_proceeds_add_gaps`,
`jointLeafWealth_eq_goods_add_theta_net_strip`,
`jointLeafWealth_eq_goods_add_theta_profit_of_strip_eq`,
`strip0_partial_replication_le_price`,
`strip1_partial_replication_le_price`,
`strip0_dividend_value_le_price_of_interior`,
`strip1_dividend_value_le_price_of_interior`,
`resaleStrip0_neutral_of_price_eq`,
`resaleStrip1_neutral_of_price_eq`,
`resaleStrip0_zero_sum`, `resaleStrip1_zero_sum`,
`jointLeafExcess_root`, `jointLeafExcess_mid`,
`jointLeafExcess_leaf`, `jointLeafExcess_strip0`,
`jointLeafExcess_strip1`, `theta_sum_mul`,
`jointLeafWitnessEconomy`, `jointLeafWitness_boxLarge`
and `strict_strip_gap_equilibrium_NEGATIVE`, all by
name. The witness applies the R12 headline by name to
`jointLeafWitnessEconomy`.

Spot budget form. The transfer `t i d` is measured in
node `d` spot units, received at node `d`, and paid for
at the root at the Arrow price ratio
`lambdaMid p d / lambdaRoot p` per unit. The root spot
budget is root goods at `piRoot`, plus the root strip
at `spotQ0`, plus contingent strip purchases `a1` and
transfers, both at the ratio times their node spot
value, at most root goods endowment net of the theta
share of root investment at `piRoot`, plus theta root
strip value at `spotQ0`, plus theta contingent strip
value at the ratio times `spotR1`. The node `d` spot
budget is intermediate goods at `piMid`, plus leaf
goods below `d` at `piLeaf`, plus the final contingent
holding at `spotR1`, at most intermediate endowment
net of the theta share of intermediate investment at
`piMid`, plus leaf endowment at `piLeaf`, plus resale
or mark to market proceeds `spotR1` times `a1`, plus
the transfer `t i d`. Weighting the root budget by
`lambdaRoot` and each node budget by `lambdaMid` and
adding recovers the Arrow budget exactly: transfers and
`a1` cancel. Conversely, at budget exhaustion the
transfer defined as node goods spending less node goods
resources in spot units, with `a1` equal to the final
contingent holding, makes every spot budget an equality,
and aggregate transfers are zero at each node under
exact goods and contingent strip clearing. The transfer
formula in Arrow node legs is `lambdaMid` times `t`
equals mid node spending less final contingent strip
value, less mid node resources less theta contingent
strip value; the contingent strip terms are netted
because `a1` is bought at the root and resold at the
node.

Leak table, R12.
* Root and contingent strip purchases: PAID by buyers
  to selling households through the root spot budget at
  `spotQ0` and at the ratio times `spotR1`; aggregate
  net purchases CANCELS under exact strip clearing with
  initial holdings summing to one.
* Contingent strip resale or mark to market at node
  `d`: PAID by the final holder to the root purchaser
  of `a1` in the node spot budget; in the disaggregation
  `a1` equals the final holding, so the leg CANCELS
  household by household and no resale counterparty
  trade need occur.
* Node transfers `t i d`: PAID by households with
  negative transfer to households with positive transfer
  at each node, aggregate zero under exact clearing,
  CANCELS across households; the transfer issuer and
  the completeness market that would trade them
  sequentially are NOWHERE, supplied instruments only.
* Intermediate and leaf output: PAID in kind once to
  strip holders through the plan; output buyer as a
  cash counterparty of the sector is NOWHERE, and the
  dividend gap leg in the financing identities is
  NOWHERE as cash, captured in kind by strip holders.
* Investment: PAID once as the theta deduction from
  initial owner endowments in spot resources and used
  once in goods clearing; investment supplier as a cash
  counterparty is NOWHERE, and investment is not
  charged again in the spot budgets.
* Sector profit: net strip proceeds PAID to initial
  owners in proportion to `theta` through wealth;
  theta profit in wealth only under strip equality at
  both strips; sector retained cash and profit receiver
  as a cash payment are NOWHERE.
* Issuance proceeds, capital gains between nodes and
  sequential spot price formation: NOWHERE, and none
  is claimed.

Witness and NEGATIVE. `jointLeaf_sequential_spot_witness`
applies the headline by name and retains its conjuncts
at the witness numbers. The NEGATIVE is the same model
strict corner example of R11: spot weights `3 / 25`,
spot goods prices one, leaf spot price `1 / 2`, root
strip spot price `4 / 3`, contingent spot price one,
constructed transfers `1` and `-1` at the false node,
and at `t = 0` the false node budget of household zero
fails for every nonnegative contingent holding profile
with aggregate holding one. It drops exactly the
supplied transfers. A second NEGATIVE shows zero-sum
resale with post-trade nonnegativity dropped drives the
corner root strip holding negative. -/

/-- Root spot normalisation weight: the sum of positive
Arrow root goods prices. No probability or discount
interpretation is asserted. -/
def lambdaRoot (p : CommodityLeaf G D L K -> ℝ) : ℝ :=
  ∑ g, rootPricesLeaf p g

/-- Intermediate node spot normalisation weight: the sum
of positive Arrow intermediate goods prices at node
`d`. No probability or discount interpretation is
asserted. -/
def lambdaMid (p : CommodityLeaf G D L K -> ℝ) (d : D) : ℝ :=
  ∑ g, midPricesLeaf p d g

/-- Root spot goods prices under the supplied
normalisation that root spot goods prices sum to one. -/
def piRoot (p : CommodityLeaf G D L K -> ℝ) (g : G) : ℝ :=
  rootPricesLeaf p g / lambdaRoot p

/-- Intermediate spot goods prices at node `d` under the
supplied normalisation that spot goods prices at `d`
sum to one. -/
def piMid (p : CommodityLeaf G D L K -> ℝ) (d : D)
    (g : G) : ℝ :=
  midPricesLeaf p d g / lambdaMid p d

/-- Leaf spot prices in node `d` spot units: leaf goods
below `d` are traded forward at node `d`, so their
Arrow prices are divided by the node `d` weight, not by
a leaf node weight. -/
def piLeaf (p : CommodityLeaf G D L K -> ℝ) (d : D)
    (e : L) (g : G) : ℝ :=
  leafPrices p d e g / lambdaMid p d

/-- Root strip spot price in root spot units. This is
one price for the whole intermediate dividend bundle;
there is no per-node split of the root strip price. -/
def spotQ0 (p : CommodityLeaf G D L K -> ℝ) (k : K) : ℝ :=
  p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))) / lambdaRoot p

/-- Contingent strip spot price at node `d` in node `d`
spot units. Its root spot purchase price is the ratio
`lambdaMid p d / lambdaRoot p` times this price. -/
def spotR1 (p : CommodityLeaf G D L K -> ℝ) (d : D)
    (k : K) : ℝ :=
  p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
    / lambdaMid p d

/-- Spot normalisation: root spot goods prices sum to
one and spot goods prices at every intermediate node
sum to one. Leaf spot prices are forward prices in node
units and are not normalised to sum to one. -/
def spotNormalised (p : CommodityLeaf G D L K -> ℝ) : Prop :=
  (∑ g, piRoot p g) = 1 ∧ ∀ d, (∑ g, piMid p d g) = 1

/-- Spot consistency: weighting spot prices by the
normalisation weights recovers the Arrow prices, and
the root spot price of a contingent strip is the weight
ratio times its node spot price. -/
def spotConsistent (p : CommodityLeaf G D L K -> ℝ) : Prop :=
  (∀ g, lambdaRoot p * piRoot p g = rootPricesLeaf p g)
    ∧ (∀ d g, lambdaMid p d * piMid p d g
        = midPricesLeaf p d g)
    ∧ (∀ d e g, lambdaMid p d * piLeaf p d e g
        = leafPrices p d e g)
    ∧ (∀ k, lambdaRoot p * spotQ0 p k
        = p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))
    ∧ (∀ d k, lambdaMid p d * spotR1 p d k
        = p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k))))))
    ∧ ∀ d k, (lambdaMid p d / lambdaRoot p) * spotR1 p d k
        = p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
          / lambdaRoot p

theorem lambdaRoot_pos (p : CommodityLeaf G D L K -> ℝ)
    (hp : ∀ g, 0 < p (Sum.inl g)) : 0 < lambdaRoot p := by
  unfold lambdaRoot rootPricesLeaf
  exact Finset.sum_pos (fun g _ => hp g)
    ⟨Classical.arbitrary G, Finset.mem_univ _⟩

theorem lambdaMid_pos (p : CommodityLeaf G D L K -> ℝ)
    (hp : ∀ d g, 0 < p (Sum.inr (Sum.inl (d, g)))) (d : D) :
    0 < lambdaMid p d := by
  unfold lambdaMid midPricesLeaf
  exact Finset.sum_pos (fun g _ => hp d g)
    ⟨Classical.arbitrary G, Finset.mem_univ _⟩

theorem spot_normalised_consistent_of_pos
    (p : CommodityLeaf G D L K -> ℝ)
    (hpRoot : ∀ g, 0 < p (Sum.inl g))
    (hpMid : ∀ d g, 0 < p (Sum.inr (Sum.inl (d, g))))
    (hpLeaf : ∀ d e g,
      0 < p (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))) :
    0 < lambdaRoot p ∧ (∀ d, 0 < lambdaMid p d)
      ∧ spotNormalised p ∧ spotConsistent p
      ∧ (∀ g, 0 < piRoot p g)
      ∧ (∀ d g, 0 < piMid p d g)
      ∧ ∀ d e g, 0 < piLeaf p d e g := by
  have hlamR : 0 < lambdaRoot p := lambdaRoot_pos p hpRoot
  have hlamM : ∀ d, 0 < lambdaMid p d :=
    fun d => lambdaMid_pos p hpMid d
  refine ⟨hlamR, hlamM, ⟨?_, fun d => ?_⟩,
    ⟨fun g => by
      unfold piRoot
      exact mul_div_cancel₀ _ hlamR.ne',
     fun d g => by
      unfold piMid
      exact mul_div_cancel₀ _ (hlamM d).ne',
     fun d e g => by
      unfold piLeaf
      exact mul_div_cancel₀ _ (hlamM d).ne',
     fun k => by
      unfold spotQ0
      exact mul_div_cancel₀ _ hlamR.ne',
     fun d k => by
      unfold spotR1
      exact mul_div_cancel₀ _ (hlamM d).ne',
     fun d k => by
      unfold spotR1
      field_simp [hlamR.ne', (hlamM d).ne']⟩,
    fun g => div_pos (hpRoot g) hlamR,
    fun d g => div_pos (hpMid d g) (hlamM d),
    fun d e g => div_pos (hpLeaf d e g) (hlamM d)⟩
  · unfold piRoot lambdaRoot
    rw [← Finset.sum_div]
    exact div_self hlamR.ne'
  · unfold piMid lambdaMid
    rw [← Finset.sum_div]
    exact div_self (hlamM d).ne'

/-- Root spot spending: root goods, root strip, and
contingent strip purchases `a1` plus node transfers
`t`, the last two paid at the root at the weight ratio
times node spot value. Dividends in kind are not cash
entries here. -/
def rootSpotSpend (p : CommodityLeaf G D L K -> ℝ)
    (y : CommodityLeaf G D L K -> ℝ)
    (a1 : D -> K -> ℝ) (t : D -> ℝ) : ℝ :=
  (∑ g, piRoot p g * y (Sum.inl g))
    + (∑ k, spotQ0 p k
        * y (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))
    + ∑ d, (lambdaMid p d / lambdaRoot p)
        * ((∑ k, spotR1 p d k * a1 d k) + t d)

/-- Root spot resources: root endowment net of the theta
share of root investment, theta root strip value, and
theta contingent strip value at root spot purchase
prices. Investment is deducted here once and is not
charged again. -/
def rootSpotResources (J : JointLeafEconomy I K D L G)
    (p : CommodityLeaf G D L K -> ℝ)
    (z : K -> TreeTuple D L G) (i : I) : ℝ :=
  (∑ g, piRoot p g * (J.E.omegaRoot i g
      - ∑ k, J.E.theta i k * (z k).2.2.1 g))
    + (∑ k, spotQ0 p k * J.E.theta i k)
    + ∑ d, (lambdaMid p d / lambdaRoot p)
        * ∑ k, spotR1 p d k * J.E.theta i k

/-- Node `d` spot spending: intermediate goods, leaf
goods below `d` traded forward at `d`, and the final
contingent holding at `spotR1`. Dividends in kind are
not cash entries here. -/
def midSpotSpend (p : CommodityLeaf G D L K -> ℝ)
    (y : CommodityLeaf G D L K -> ℝ) (d : D) : ℝ :=
  (∑ g, piMid p d g * y (Sum.inr (Sum.inl (d, g))))
    + (∑ e, ∑ g, piLeaf p d e g
        * y (Sum.inr (Sum.inr (Sum.inl ((d, e), g)))))
    + ∑ k, spotR1 p d k
        * y (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))

/-- Node `d` spot resources: intermediate endowment net
of the theta share of intermediate investment, leaf
endowment below `d`, resale or mark to market proceeds
on the root purchase `a1`, and the supplied transfer
`t d` in node spot units. -/
def midSpotResources (J : JointLeafEconomy I K D L G)
    (p : CommodityLeaf G D L K -> ℝ)
    (z : K -> TreeTuple D L G) (i : I) (d : D)
    (a1 : D -> K -> ℝ) (t : D -> ℝ) : ℝ :=
  (∑ g, piMid p d g * (J.E.omegaMid i d g
      - ∑ k, J.E.theta i k * (z k).2.2.2.1 d g))
    + (∑ e, ∑ g, piLeaf p d e g * J.E.endowLeaf i d e g)
    + (∑ k, spotR1 p d k * a1 d k)
    + t d

/-- Root spot budget, net form. -/
def rootSpotBudget (J : JointLeafEconomy I K D L G)
    (p : CommodityLeaf G D L K -> ℝ)
    (z : K -> TreeTuple D L G) (i : I)
    (y : CommodityLeaf G D L K -> ℝ)
    (a1 : D -> K -> ℝ) (t : D -> ℝ) : Prop :=
  rootSpotSpend p y a1 t ≤ rootSpotResources J p z i

/-- Intermediate node spot budget, net form. The
transfer is supplied and unrestricted in sign; there is
no borrowing constraint in this definition. -/
def midSpotBudget (J : JointLeafEconomy I K D L G)
    (p : CommodityLeaf G D L K -> ℝ)
    (z : K -> TreeTuple D L G) (i : I) (d : D)
    (y : CommodityLeaf G D L K -> ℝ)
    (a1 : D -> K -> ℝ) (t : D -> ℝ) : Prop :=
  midSpotSpend p y d ≤ midSpotResources J p z i d a1 t

theorem mul_sum_div_mul {α : Type*} [Fintype α]
    (c : ℝ) (hc : c ≠ 0) (f y : α -> ℝ) :
    c * (∑ a, (f a / c) * y a) = ∑ a, f a * y a := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by field_simp [hc]

theorem mul_sum_sum_div_mul {α β : Type*} [Fintype α]
    [Fintype β] (c : ℝ) (hc : c ≠ 0)
    (f y : α -> β -> ℝ) :
    c * (∑ a, ∑ b, (f a b / c) * y a b)
      = ∑ a, ∑ b, f a b * y a b := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ =>
    mul_sum_div_mul c hc (f a) (y a)

theorem lambdaRoot_mul_rootSpotSpend
    (p : CommodityLeaf G D L K -> ℝ)
    (y : CommodityLeaf G D L K -> ℝ)
    (a1 : D -> K -> ℝ) (t : D -> ℝ)
    (hlam : lambdaRoot p ≠ 0) :
    lambdaRoot p * rootSpotSpend p y a1 t
      = rootNodeSpend p y
        + ∑ d, lambdaMid p d
            * ((∑ k, spotR1 p d k * a1 d k) + t d) := by
  unfold rootSpotSpend rootNodeSpend piRoot spotQ0
  rw [mul_add, mul_add,
    mul_sum_div_mul _ hlam,
    mul_sum_div_mul _ hlam, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun d _ => ?_)
  field_simp [hlam]

theorem lambdaRoot_mul_rootSpotResources
    (J : JointLeafEconomy I K D L G)
    (p : CommodityLeaf G D L K -> ℝ)
    (z : K -> TreeTuple D L G) (i : I)
    (hlamR : lambdaRoot p ≠ 0)
    (hlamM : ∀ d, lambdaMid p d ≠ 0) :
    lambdaRoot p * rootSpotResources J p z i
      = rootNodeResources J p z i
        + ∑ d, ∑ k,
            p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
              * J.E.theta i k := by
  unfold rootSpotResources rootNodeResources piRoot spotQ0
    spotR1
  rw [mul_add, mul_add,
    mul_sum_div_mul _ hlamR,
    mul_sum_div_mul _ hlamR, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun d _ => ?_)
  rw [show lambdaRoot p
        * ((lambdaMid p d / lambdaRoot p)
          * ∑ k, (p (Sum.inr (Sum.inr
                (Sum.inr (Sum.inr (d, k)))))
              / lambdaMid p d) * J.E.theta i k)
      = lambdaMid p d
          * ∑ k, (p (Sum.inr (Sum.inr
                (Sum.inr (Sum.inr (d, k)))))
              / lambdaMid p d) * J.E.theta i k from by
    field_simp [hlamR]]
  exact mul_sum_div_mul _ (hlamM d) _ _

theorem lambdaMid_mul_midSpotSpend
    (p : CommodityLeaf G D L K -> ℝ)
    (y : CommodityLeaf G D L K -> ℝ) (d : D)
    (hlam : lambdaMid p d ≠ 0) :
    lambdaMid p d * midSpotSpend p y d
      = midNodeSpend p y d := by
  unfold midSpotSpend midNodeSpend piMid piLeaf spotR1
  rw [mul_add, mul_add,
    mul_sum_div_mul _ hlam,
    mul_sum_sum_div_mul _ hlam,
    mul_sum_div_mul _ hlam]

theorem lambdaMid_mul_midSpotResources
    (J : JointLeafEconomy I K D L G)
    (p : CommodityLeaf G D L K -> ℝ)
    (z : K -> TreeTuple D L G) (i : I) (d : D)
    (a1 : D -> K -> ℝ) (t : D -> ℝ)
    (hlam : lambdaMid p d ≠ 0) :
    lambdaMid p d * midSpotResources J p z i d a1 t
      = midNodeResources J p z i d
        - (∑ k, p (Sum.inr (Sum.inr
              (Sum.inr (Sum.inr (d, k))))) * J.E.theta i k)
        + (∑ k, p (Sum.inr (Sum.inr
              (Sum.inr (Sum.inr (d, k))))) * a1 d k)
        + lambdaMid p d * t d := by
  unfold midSpotResources midNodeResources piMid piLeaf
    spotR1
  rw [mul_add, mul_add, mul_add,
    mul_sum_div_mul _ hlam,
    mul_sum_sum_div_mul _ hlam,
    mul_sum_div_mul _ hlam]
  ring

/-- Sequential spot budgets imply the Arrow budget:
weighting the root budget by `lambdaRoot` and each node
budget by `lambdaMid` and adding, transfers and the
contingent purchase `a1` cancel, composing
`val_eq_root_add_midNodeSpend` and
`jointLeafWealth_eq_root_add_midNodeResources` by name. -/
theorem sequential_budgets_imply_arrow_budget
    (J : JointLeafEconomy I K D L G)
    (p : CommodityLeaf G D L K -> ℝ)
    (z : K -> TreeTuple D L G) (i : I)
    (y : CommodityLeaf G D L K -> ℝ)
    (a1 : D -> K -> ℝ) (t : D -> ℝ)
    (hpRoot : ∀ g, 0 < p (Sum.inl g))
    (hpMid : ∀ d g, 0 < p (Sum.inr (Sum.inl (d, g))))
    (hroot : rootSpotBudget J p z i y a1 t)
    (hmid : ∀ d, midSpotBudget J p z i d y a1 t) :
    MaximumTheorem.val p y ≤ jointLeafWealth J p z i := by
  have hlamR : 0 < lambdaRoot p := lambdaRoot_pos p hpRoot
  have hlamM : ∀ d, 0 < lambdaMid p d :=
    fun d => lambdaMid_pos p hpMid d
  have hrootW := mul_le_mul_of_nonneg_left hroot hlamR.le
  rw [lambdaRoot_mul_rootSpotSpend p y a1 t hlamR.ne',
    lambdaRoot_mul_rootSpotResources J p z i hlamR.ne'
      (fun d => (hlamM d).ne')] at hrootW
  have hmidW : ∀ d, midNodeSpend p y d
      ≤ midNodeResources J p z i d
        - (∑ k, p (Sum.inr (Sum.inr
              (Sum.inr (Sum.inr (d, k))))) * J.E.theta i k)
        + (∑ k, p (Sum.inr (Sum.inr
              (Sum.inr (Sum.inr (d, k))))) * a1 d k)
        + lambdaMid p d * t d := by
    intro d
    have h := mul_le_mul_of_nonneg_left (hmid d) (hlamM d).le
    rw [lambdaMid_mul_midSpotSpend p y d (hlamM d).ne',
      lambdaMid_mul_midSpotResources J p z i d a1 t
        (hlamM d).ne'] at h
    exact h
  have hcancel : ∀ d, lambdaMid p d
        * ((∑ k, spotR1 p d k * a1 d k) + t d)
      = (∑ k, p (Sum.inr (Sum.inr
            (Sum.inr (Sum.inr (d, k))))) * a1 d k)
        + lambdaMid p d * t d := by
    intro d
    rw [mul_add]
    refine congrArg (fun u : ℝ => u + lambdaMid p d * t d) ?_
    unfold spotR1
    exact mul_sum_div_mul _ (hlamM d).ne' _ _
  simp only [hcancel] at hrootW
  have hsumMid : (∑ d, midNodeSpend p y d)
      ≤ ∑ d, (midNodeResources J p z i d
        - (∑ k, p (Sum.inr (Sum.inr
              (Sum.inr (Sum.inr (d, k))))) * J.E.theta i k)
        + (∑ k, p (Sum.inr (Sum.inr
              (Sum.inr (Sum.inr (d, k))))) * a1 d k)
        + lambdaMid p d * t d) :=
    Finset.sum_le_sum fun d _ => hmidW d
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_sub_distrib] at hsumMid
  rw [val_eq_root_add_midNodeSpend p y,
    jointLeafWealth_eq_root_add_midNodeResources J p z i]
  simp only [Finset.sum_add_distrib] at hrootW
  linarith

/-- Optimality over the sequential feasible projection:
any nonnegative bundle with some contingent purchase
profile and some supplied transfers satisfying the root
and node spot budgets is Arrow budget feasible by
`sequential_budgets_imply_arrow_budget`, hence no better
than an unboxed Arrow optimum. -/
theorem sequential_feasible_projection_optimal
    (J : JointLeafEconomy I K D L G)
    (p : CommodityLeaf G D L K -> ℝ)
    (z : K -> TreeTuple D L G) (i : I)
    (x : CommodityLeaf G D L K -> ℝ)
    (hpRoot : ∀ g, 0 < p (Sum.inl g))
    (hpMid : ∀ d g, 0 < p (Sum.inr (Sum.inl (d, g))))
    (hopt : ∀ y : CommodityLeaf G D L K -> ℝ,
      (∀ s, 0 ≤ y s) ->
      MaximumTheorem.val p y ≤ jointLeafWealth J p z i ->
      J.E.U i (planLeafWithDividends
          (sectorOutMid z) (sectorOutLeaf z) y)
        ≤ J.E.U i (planLeafWithDividends
            (sectorOutMid z) (sectorOutLeaf z) x))
    (y : CommodityLeaf G D L K -> ℝ)
    (a1 : D -> K -> ℝ) (t : D -> ℝ)
    (hy : ∀ s, 0 ≤ y s)
    (hroot : rootSpotBudget J p z i y a1 t)
    (hmid : ∀ d, midSpotBudget J p z i d y a1 t) :
    J.E.U i (planLeafWithDividends
        (sectorOutMid z) (sectorOutLeaf z) y)
      ≤ J.E.U i (planLeafWithDividends
          (sectorOutMid z) (sectorOutLeaf z) x) :=
  hopt y hy (sequential_budgets_imply_arrow_budget
    J p z i y a1 t hpRoot hpMid hroot hmid)

/-- Constructed node transfer in node spot units: node
goods spending, intermediate and leaf forward, less node
goods resources, intermediate net endowment and leaf
endowment. Equivalently, `lambdaMid` times the transfer
is mid node spending less final contingent strip value,
less mid node resources less theta contingent strip
value, by `lambdaMid_mul_nodeSpotTransfer`. The
transfer is supplied after the Arrow allocation and is
unrestricted in sign. -/
def nodeSpotTransfer (J : JointLeafEconomy I K D L G)
    (p : CommodityLeaf G D L K -> ℝ)
    (z : K -> TreeTuple D L G)
    (y : CommodityLeaf G D L K -> ℝ) (i : I) (d : D) : ℝ :=
  ((∑ g, piMid p d g * y (Sum.inr (Sum.inl (d, g))))
      + ∑ e, ∑ g, piLeaf p d e g
          * y (Sum.inr (Sum.inr (Sum.inl ((d, e), g)))))
    - ((∑ g, piMid p d g * (J.E.omegaMid i d g
          - ∑ k, J.E.theta i k * (z k).2.2.2.1 d g))
        + ∑ e, ∑ g, piLeaf p d e g
            * J.E.endowLeaf i d e g)

theorem lambdaMid_mul_nodeSpotTransfer
    (J : JointLeafEconomy I K D L G)
    (p : CommodityLeaf G D L K -> ℝ)
    (z : K -> TreeTuple D L G)
    (y : CommodityLeaf G D L K -> ℝ) (i : I) (d : D)
    (hlam : lambdaMid p d ≠ 0) :
    lambdaMid p d * nodeSpotTransfer J p z y i d
      = (midNodeSpend p y d
          - ∑ k, p (Sum.inr (Sum.inr
                (Sum.inr (Sum.inr (d, k)))))
              * y (Sum.inr (Sum.inr
                  (Sum.inr (Sum.inr (d, k))))))
        - (midNodeResources J p z i d
          - ∑ k, p (Sum.inr (Sum.inr
                (Sum.inr (Sum.inr (d, k)))))
              * J.E.theta i k) := by
  unfold nodeSpotTransfer midNodeSpend midNodeResources
    piMid piLeaf
  rw [mul_sub, mul_add, mul_add,
    mul_sum_div_mul _ hlam,
    mul_sum_sum_div_mul _ hlam,
    mul_sum_div_mul _ hlam,
    mul_sum_sum_div_mul _ hlam]
  ring

/-- Arrow budget exhaustion disaggregates into spot
budget equality at the root and at every intermediate
node, with contingent purchase `a1` equal to the final
contingent holding and transfers `nodeSpotTransfer`.
This is an accounting disaggregation with supplied
transfers, not a sequential equilibrium existence
theorem. -/
theorem arrow_budget_disaggregates
    (J : JointLeafEconomy I K D L G)
    (p : CommodityLeaf G D L K -> ℝ)
    (z : K -> TreeTuple D L G) (i : I)
    (y : CommodityLeaf G D L K -> ℝ)
    (hpRoot : ∀ g, 0 < p (Sum.inl g))
    (hpMid : ∀ d g, 0 < p (Sum.inr (Sum.inl (d, g))))
    (hexhaust : MaximumTheorem.val p y
      = jointLeafWealth J p z i) :
    rootSpotSpend p y
        (fun d k => y (Sum.inr (Sum.inr
          (Sum.inr (Sum.inr (d, k))))))
        (fun d => nodeSpotTransfer J p z y i d)
      = rootSpotResources J p z i
      ∧ ∀ d, midSpotSpend p y d
        = midSpotResources J p z i d
            (fun d k => y (Sum.inr (Sum.inr
              (Sum.inr (Sum.inr (d, k))))))
            (fun d => nodeSpotTransfer J p z y i d) := by
  have hlamR : 0 < lambdaRoot p := lambdaRoot_pos p hpRoot
  have hlamM : ∀ d, 0 < lambdaMid p d :=
    fun d => lambdaMid_pos p hpMid d
  have hnode : ∀ d, midSpotSpend p y d
      = midSpotResources J p z i d
          (fun d k => y (Sum.inr (Sum.inr
            (Sum.inr (Sum.inr (d, k))))))
          (fun d => nodeSpotTransfer J p z y i d) := by
    intro d
    unfold midSpotSpend midSpotResources nodeSpotTransfer
    ring
  refine ⟨?_, hnode⟩
  have hrootW : lambdaRoot p
        * rootSpotSpend p y
            (fun d k => y (Sum.inr (Sum.inr
              (Sum.inr (Sum.inr (d, k))))))
            (fun d => nodeSpotTransfer J p z y i d)
      = lambdaRoot p * rootSpotResources J p z i := by
    rw [lambdaRoot_mul_rootSpotSpend p y _ _ hlamR.ne',
      lambdaRoot_mul_rootSpotResources J p z i hlamR.ne'
        (fun d => (hlamM d).ne')]
    have hnodeW : ∀ d, midNodeSpend p y d
        = midNodeResources J p z i d
          - (∑ k, p (Sum.inr (Sum.inr
                (Sum.inr (Sum.inr (d, k)))))
              * J.E.theta i k)
          + (∑ k, p (Sum.inr (Sum.inr
                (Sum.inr (Sum.inr (d, k)))))
              * y (Sum.inr (Sum.inr
                  (Sum.inr (Sum.inr (d, k))))))
          + lambdaMid p d * nodeSpotTransfer J p z y i d := by
      intro d
      have h := congrArg (lambdaMid p d * ·) (hnode d)
      rw [lambdaMid_mul_midSpotSpend p y d (hlamM d).ne',
        lambdaMid_mul_midSpotResources J p z i d _ _
          (hlamM d).ne'] at h
      exact h
    have hcancel : ∀ d, lambdaMid p d
          * ((∑ k, spotR1 p d k
                * y (Sum.inr (Sum.inr
                    (Sum.inr (Sum.inr (d, k))))))
              + nodeSpotTransfer J p z y i d)
        = (∑ k, p (Sum.inr (Sum.inr
              (Sum.inr (Sum.inr (d, k)))))
            * y (Sum.inr (Sum.inr
                (Sum.inr (Sum.inr (d, k))))))
          + lambdaMid p d
              * nodeSpotTransfer J p z y i d := by
      intro d
      rw [mul_add]
      refine congrArg (fun u : ℝ => u + lambdaMid p d
        * nodeSpotTransfer J p z y i d) ?_
      unfold spotR1
      exact mul_sum_div_mul _ (hlamM d).ne' _ _
    have hsum_cancel : (∑ d, lambdaMid p d
          * ((∑ k, spotR1 p d k
                * y (Sum.inr (Sum.inr
                    (Sum.inr (Sum.inr (d, k))))))
              + nodeSpotTransfer J p z y i d))
        = ∑ d, ((∑ k, p (Sum.inr (Sum.inr
              (Sum.inr (Sum.inr (d, k)))))
            * y (Sum.inr (Sum.inr
                (Sum.inr (Sum.inr (d, k))))))
          + lambdaMid p d
              * nodeSpotTransfer J p z y i d) :=
      by apply Finset.sum_congr rfl; intro d _; exact hcancel d
    rw [hsum_cancel]
    have hsumNode : (∑ d, midNodeSpend p y d)
        = ∑ d, (midNodeResources J p z i d
          - (∑ k, p (Sum.inr (Sum.inr
                (Sum.inr (Sum.inr (d, k)))))
              * J.E.theta i k)
          + (∑ k, p (Sum.inr (Sum.inr
                (Sum.inr (Sum.inr (d, k)))))
              * y (Sum.inr (Sum.inr
                  (Sum.inr (Sum.inr (d, k))))))
          + lambdaMid p d
              * nodeSpotTransfer J p z y i d) :=
      by apply Finset.sum_congr rfl; intro d _; exact hnodeW d
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib] at hsumNode
    have htotal := hexhaust
    rw [val_eq_root_add_midNodeSpend p y,
      jointLeafWealth_eq_root_add_midNodeResources
        J p z i] at htotal
    simp only [Finset.sum_add_distrib]
    linarith
  exact mul_left_cancel₀ hlamR.ne' hrootW

/-- Aggregate constructed transfers are zero at each
node under exact intermediate goods, leaf goods and
contingent strip clearing. The exact aggregate formula
before clearing is node goods spending less node goods
resources summed over households; clearing makes the
two sides equal, with theta shares of investment
summing to the whole investment leg. -/
theorem aggregate_nodeSpotTransfer_eq_zero
    (J : JointLeafEconomy I K D L G)
    (p : CommodityLeaf G D L K -> ℝ)
    (z : K -> TreeTuple D L G)
    (y : I -> CommodityLeaf G D L K -> ℝ) (d : D)
    (hmid_clear : ∀ g,
      (∑ i, y i (Sum.inr (Sum.inl (d, g))))
        + ∑ k, (z k).2.2.2.1 d g
      = ∑ i, J.E.omegaMid i d g)
    (hleaf_clear : ∀ e g,
      (∑ i, y i (Sum.inr (Sum.inr (Sum.inl ((d, e), g)))))
      = ∑ i, J.E.endowLeaf i d e g) :
    (∑ i, nodeSpotTransfer J p z (y i) i d) = 0 := by
  unfold nodeSpotTransfer
  rw [Finset.sum_sub_distrib]
  have hspend : (∑ i, ((∑ g, piMid p d g
          * y i (Sum.inr (Sum.inl (d, g))))
        + ∑ e, ∑ g, piLeaf p d e g
            * y i (Sum.inr (Sum.inr
                (Sum.inl ((d, e), g))))))
      = (∑ g, piMid p d g
            * ((∑ i, J.E.omegaMid i d g)
              - ∑ k, (z k).2.2.2.1 d g))
        + ∑ e, ∑ g, piLeaf p d e g
            * ∑ i, J.E.endowLeaf i d e g := by
    rw [Finset.sum_add_distrib]
    refine congrArg₂ (fun u v : ℝ => u + v) ?_ ?_
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← Finset.mul_sum]
      have h := hmid_clear g
      have hagg : (∑ i, y i (Sum.inr (Sum.inl (d, g))))
          = (∑ i, J.E.omegaMid i d g)
            - ∑ k, (z k).2.2.2.1 d g := by linarith
      rw [hagg]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← Finset.mul_sum, hleaf_clear e g]
  have hres : (∑ i, ((∑ g, piMid p d g
          * (J.E.omegaMid i d g
            - ∑ k, J.E.theta i k * (z k).2.2.2.1 d g))
        + ∑ e, ∑ g, piLeaf p d e g
            * J.E.endowLeaf i d e g))
      = (∑ g, piMid p d g
            * ((∑ i, J.E.omegaMid i d g)
              - ∑ k, (z k).2.2.2.1 d g))
        + ∑ e, ∑ g, piLeaf p d e g
            * ∑ i, J.E.endowLeaf i d e g := by
    rw [Finset.sum_add_distrib]
    refine congrArg₂ (fun u v : ℝ => u + v) ?_ ?_
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← Finset.mul_sum]
      refine congrArg _ ?_
      rw [Finset.sum_sub_distrib]
      refine congrArg _ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_mul, J.E.theta_sum k, one_mul]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← Finset.mul_sum]
  rw [hspend, hres, sub_self]

/-- Spot dividend value of the root strip in root spot
units: each node dividend valued at node spot prices
and converted at the weight ratio. There is no per-node
split of the root strip price in this definition; the
sum over nodes is the whole bundle value. -/
def spotDivValueRoot (p : CommodityLeaf G D L K -> ℝ)
    (dm : K -> D -> G -> ℝ) (k : K) : ℝ :=
  ∑ d, (lambdaMid p d / lambdaRoot p)
    * ∑ g, piMid p d g * dm k d g

/-- Spot dividend value of a contingent strip in node
spot units, leaf output valued at forward leaf spot
prices. -/
def spotDivValueMid (p : CommodityLeaf G D L K -> ℝ)
    (dl : K -> D -> L -> G -> ℝ) (d : D) (k : K) : ℝ :=
  ∑ e, ∑ g, piLeaf p d e g * dl k d e g

theorem spotDivValueRoot_eq
    (p : CommodityLeaf G D L K -> ℝ)
    (dm : K -> D -> G -> ℝ) (k : K)
    (hlamR : lambdaRoot p ≠ 0)
    (hlamM : ∀ d, lambdaMid p d ≠ 0) :
    spotDivValueRoot p dm k
      = (∑ d, ∑ g, midPricesLeaf p d g * dm k d g)
        / lambdaRoot p := by
  unfold spotDivValueRoot piMid
  rw [Finset.sum_div (s := Finset.univ)
    (f := fun d => ∑ g, midPricesLeaf p d g * dm k d g)
    (a := lambdaRoot p)]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_div (s := Finset.univ)
    (f := fun g => midPricesLeaf p d g * dm k d g)
    (a := lambdaRoot p), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  field_simp [hlamR, hlamM d]

theorem spotDivValueMid_eq
    (p : CommodityLeaf G D L K -> ℝ)
    (dl : K -> D -> L -> G -> ℝ) (d : D) (k : K)
    (hlam : lambdaMid p d ≠ 0) :
    spotDivValueMid p dl d k
      = (∑ e, ∑ g, leafPrices p d e g * dl k d e g)
        / lambdaMid p d := by
  unfold spotDivValueMid piLeaf
  rw [Finset.sum_div (s := Finset.univ)
    (f := fun e => ∑ g, leafPrices p d e g * dl k d e g)
    (a := lambdaMid p d)]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_div (s := Finset.univ)
    (f := fun g => leafPrices p d e g * dl k d e g)
    (a := lambdaMid p d)]
  apply Finset.sum_congr rfl
  intro g _
  field_simp [hlam]


/-- R12 headline, PROVED as stated under
`jointLeafBoxLarge` and PARTIAL as a sequential spot
market and as a firm equilibrium. Composing
`jointLeaf_boxLarge_equilibrium_exists` by name and
taking the reallocated allocation, so exact clearing,
plan equality and budget exhaustion are facts about one
allocation: simplex Arrow prices, sector feasibility,
capped profit maximality and nonnegative profit,
positive root, intermediate and leaf goods prices,
strip dichotomy and strip prices at most dividend
value, budget exhaustion, unboxed optimality, exact
clearing of every commodity and sector investment equal
to required minima; spot normalisation and consistency
with positive spot goods prices; contingent purchases
equal to final contingent holdings, nonnegative and
clearing in aggregate; root and node spot budget
equality with supplied zero-sum transfers; optimality
over the sequential feasible projection; variational
Euler bounds in spot form, partial replication value at
most spot strip price at most full spot dividend value,
with equality under named interiority; gross plan
financing identities with gap terms; sector profit
incidence and theta net strip proceeds in wealth, with
theta profit in wealth only under strip equality at
both strips; and resale neutrality only at equality
with post-trade nonnegativity, plus zero-sum resale
with post-trade nonnegativity. Genuine sequential
equilibrium existence, sequential price formation, a
per-node split of the root strip price, a differentiable
Euler equation, deriving interiority or cap or box
largeness, a sector cash budget, and cash receivers for
output, investment, transfers and the profit gap leg
remain OPEN or NOWHERE as stated in the section
header. -/
theorem jointLeaf_sequential_spot_equivalence
    [DecidableEq L]
    (J : JointLeafEconomy I K D L G)
    (hM : jointLeafBoxLarge J) :
    ∃ (p : CommodityLeaf G D L K -> ℝ)
      (z : K -> TreeTuple D L G)
      (y : I -> CommodityLeaf G D L K -> ℝ)
      (a1 : I -> D -> K -> ℝ) (t : I -> D -> ℝ),
      p ∈ GEOverlap.priceSimplex (CommodityLeaf G D L K) ∧
      (∀ k, z k ∈ treeTupleSet J.S k ∧
        (∀ z' : TreeTuple D L G,
          z' ∈ treeTupleSet J.S k ->
          sectorProfit (rootPricesLeaf p) (midPricesLeaf p)
              (leafPrices p) z'
            ≤ sectorProfit (rootPricesLeaf p)
                (midPricesLeaf p) (leafPrices p) (z k)) ∧
        0 ≤ sectorProfit (rootPricesLeaf p) (midPricesLeaf p)
            (leafPrices p) (z k)) ∧
      (∀ i, 0 < jointLeafWealth J p z i ∧
        (∀ s, 0 ≤ y i s) ∧ (∀ s, y i s < J.M) ∧
        MaximumTheorem.val p (y i)
          = jointLeafWealth J p z i ∧
        ∀ y' : CommodityLeaf G D L K -> ℝ,
          (∀ s, 0 ≤ y' s) ->
          MaximumTheorem.val p y'
            ≤ jointLeafWealth J p z i ->
          J.E.U i (planLeafWithDividends
              (sectorOutMid z) (sectorOutLeaf z) y')
            ≤ J.E.U i (planLeafWithDividends
                (sectorOutMid z) (sectorOutLeaf z)
                (y i))) ∧
      (∀ g, 0 < p (Sum.inl g)) ∧
      (∀ d g, 0 < p (Sum.inr (Sum.inl (d, g)))) ∧
      (∀ d e g,
        0 < p (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))) ∧
      (∀ k, 0 < p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
        ∨ ∀ d g, sectorOutMid z k d g = 0) ∧
      (∀ d k,
        0 < p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
        ∨ ∀ e g, sectorOutLeaf z k d e g = 0) ∧
      (∀ k, p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
        ≤ ∑ d, ∑ g, midPricesLeaf p d g
            * sectorOutMid z k d g) ∧
      (∀ d k, p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
        ≤ ∑ e, ∑ g, (leafPrices p) d e g
            * sectorOutLeaf z k d e g) ∧
      (∀ s, jointLeafExcess J y z s = 0) ∧
      (∀ g, (∑ i, y i (Sum.inl g)) + ∑ k, (z k).2.2.1 g
        = ∑ i, J.E.omegaRoot i g) ∧
      (∀ d g, (∑ i, y i (Sum.inr (Sum.inl (d, g))))
          + ∑ k, (z k).2.2.2.1 d g
        = ∑ i, J.E.omegaMid i d g) ∧
      (∀ d e g, (∑ i, y i
            (Sum.inr (Sum.inr (Sum.inl ((d, e), g)))))
        = ∑ i, J.E.endowLeaf i d e g) ∧
      (∀ k, (∑ i, y i
          (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))) = 1) ∧
      (∀ d k, (∑ i, y i
          (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k))))))
        = 1) ∧
      (∀ d g, (∑ i, planLeafWithDividends
            (sectorOutMid z) (sectorOutLeaf z) (y i)
            (Sum.inr (Sum.inl d)) g)
        = ((∑ i, J.E.omegaMid i d g)
            - ∑ k, (z k).2.2.2.1 d g)
          + ∑ k, sectorOutMid z k d g) ∧
      (∀ d e g, (∑ i, planLeafWithDividends
            (sectorOutMid z) (sectorOutLeaf z) (y i)
            (Sum.inr (Sum.inr (d, e))) g)
        = (∑ i, J.E.endowLeaf i d e g)
          + ∑ k, sectorOutLeaf z k d e g) ∧
      (∀ k, (∀ g, (z k).2.2.1 g
          = reqRoot J.S.Δ (fun _ => J.S.stockRoot k)
              (fun _ => (z k).1) k g)
        ∧ ∀ d g, (z k).2.2.2.1 d g
            = reqMid J.S.Δ (fun _ => (z k).1)
                (fun _ => (z k).2.1) k d g) ∧
      (0 < lambdaRoot p ∧ (∀ d, 0 < lambdaMid p d)
        ∧ spotNormalised p ∧ spotConsistent p
        ∧ (∀ g, 0 < piRoot p g)
        ∧ (∀ d g, 0 < piMid p d g)
        ∧ ∀ d e g, 0 < piLeaf p d e g) ∧
      ((∀ i d k, a1 i d k
          = y i (Sum.inr (Sum.inr
              (Sum.inr (Sum.inr (d, k))))))
        ∧ (∀ i d k, 0 ≤ a1 i d k)
        ∧ ∀ d k, (∑ i, a1 i d k) = 1) ∧
      (∀ i, rootSpotSpend p (y i) (a1 i) (t i)
        = rootSpotResources J p z i) ∧
      (∀ i d, midSpotSpend p (y i) d
        = midSpotResources J p z i d (a1 i) (t i)) ∧
      (∀ d, (∑ i, t i d) = 0) ∧
      (∀ i (y' : CommodityLeaf G D L K -> ℝ)
          (a1' : D -> K -> ℝ) (t' : D -> ℝ),
        (∀ s, 0 ≤ y' s) ->
        rootSpotBudget J p z i y' a1' t' ->
        (∀ d, midSpotBudget J p z i d y' a1' t') ->
        J.E.U i (planLeafWithDividends
            (sectorOutMid z) (sectorOutLeaf z) y')
          ≤ J.E.U i (planLeafWithDividends
              (sectorOutMid z) (sectorOutLeaf z) (y i))) ∧
      (∀ k i, (∑ dg ∈ Finset.univ.filter
            (fun dg : D × G => 0 < y i (Sum.inr (Sum.inl dg))),
          (lambdaMid p dg.1 / lambdaRoot p)
            * piMid p dg.1 dg.2
            * sectorOutMid z k dg.1 dg.2)
          ≤ spotQ0 p k
        ∧ spotQ0 p k
          ≤ spotDivValueRoot p (sectorOutMid z) k) ∧
      (∀ d k i, (∑ eg ∈ Finset.univ.filter
            (fun eg : L × G => 0 < y i
              (Sum.inr (Sum.inr (Sum.inl ((d, eg.1), eg.2))))),
          piLeaf p d eg.1 eg.2
            * sectorOutLeaf z k d eg.1 eg.2)
          ≤ spotR1 p d k
        ∧ spotR1 p d k
          ≤ spotDivValueMid p (sectorOutLeaf z) d k) ∧
      (∀ k, (∃ i ε, 0 < ε ∧ ∀ d g,
          ε * sectorOutMid z k d g
            ≤ y i (Sum.inr (Sum.inl (d, g)))) ->
        spotQ0 p k = spotDivValueRoot p (sectorOutMid z) k) ∧
      (∀ d k, (∃ i ε, 0 < ε ∧ ∀ e g,
          ε * sectorOutLeaf z k d e g
            ≤ y i (Sum.inr (Sum.inr
                (Sum.inl ((d, e), g))))) ->
        spotR1 p d k
          = spotDivValueMid p (sectorOutLeaf z) d k) ∧
      (∀ i d, (∑ e, ∑ g, (leafPrices p) d e g
            * planLeafWithDividends (sectorOutMid z)
                (sectorOutLeaf z) (y i)
                (Sum.inr (Sum.inr (d, e))) g)
          = (∑ e, ∑ g, (leafPrices p) d e g
                * y i (Sum.inr (Sum.inr
                    (Sum.inl ((d, e), g)))) )
            + (∑ k, p (Sum.inr (Sum.inr
                  (Sum.inr (Sum.inr (d, k)))))
                * y i (Sum.inr (Sum.inr
                    (Sum.inr (Sum.inr (d, k))))))
            + ∑ k, y i (Sum.inr (Sum.inr
                  (Sum.inr (Sum.inr (d, k)))))
                * ((∑ e, ∑ g, (leafPrices p) d e g
                      * sectorOutLeaf z k d e g)
                  - p (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inr (d, k))))))) ∧
      (∀ i, (∑ d, ∑ g, midPricesLeaf p d g
            * planLeafWithDividends (sectorOutMid z)
                (sectorOutLeaf z) (y i)
                (Sum.inr (Sum.inl d)) g)
          = (∑ d, ∑ g, midPricesLeaf p d g
                * y i (Sum.inr (Sum.inl (d, g))))
            + (∑ k, p (Sum.inr (Sum.inr
                  (Sum.inr (Sum.inl k))))
                * y i (Sum.inr (Sum.inr
                    (Sum.inr (Sum.inl k)))))
            + ∑ k, y i (Sum.inr (Sum.inr
                  (Sum.inr (Sum.inl k))))
                * ((∑ d, ∑ g, midPricesLeaf p d g
                      * sectorOutMid z k d g)
                  - p (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inl k)))))) ∧
      (∀ k, sectorProfit (rootPricesLeaf p)
            (midPricesLeaf p) (leafPrices p) (z k)
          = (p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
              + (∑ d, p (Sum.inr (Sum.inr
                    (Sum.inr (Sum.inr (d, k))))))
              - ((∑ g, rootPricesLeaf p g * (z k).2.2.1 g)
                + ∑ d, ∑ g, midPricesLeaf p d g
                    * (z k).2.2.2.1 d g))
            + (((∑ d, ∑ g, midPricesLeaf p d g
                    * sectorOutMid z k d g)
                  - p (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inl k)))))
              + ∑ d, ((∑ e, ∑ g, (leafPrices p) d e g
                    * sectorOutLeaf z k d e g)
                  - p (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inr (d, k)))))))
        ∧ (∑ i, J.E.theta i k
            * (p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
              + (∑ d, p (Sum.inr (Sum.inr
                    (Sum.inr (Sum.inr (d, k))))))
              - ((∑ g, rootPricesLeaf p g * (z k).2.2.1 g)
                + ∑ d, ∑ g, midPricesLeaf p d g
                    * (z k).2.2.2.1 d g)))
          = p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
            + (∑ d, p (Sum.inr (Sum.inr
                  (Sum.inr (Sum.inr (d, k))))))
            - ((∑ g, rootPricesLeaf p g * (z k).2.2.1 g)
              + ∑ d, ∑ g, midPricesLeaf p d g
                  * (z k).2.2.2.1 d g)) ∧
      (∀ i, jointLeafWealth J p z i
          = ((∑ g, rootPricesLeaf p g * J.E.omegaRoot i g)
              + (∑ d, ∑ g, midPricesLeaf p d g
                  * J.E.omegaMid i d g)
              + ∑ d, ∑ e, ∑ g, (leafPrices p) d e g
                  * J.E.endowLeaf i d e g)
            + ∑ k, J.E.theta i k
                * (p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
                  + (∑ d, p (Sum.inr (Sum.inr
                        (Sum.inr (Sum.inr (d, k))))))
                  - ((∑ g, rootPricesLeaf p g
                        * (z k).2.2.1 g)
                    + ∑ d, ∑ g, midPricesLeaf p d g
                        * (z k).2.2.2.1 d g))) ∧
      ((∀ k, p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
          = ∑ d, ∑ g, midPricesLeaf p d g
              * sectorOutMid z k d g) ->
        (∀ d k, p (Sum.inr (Sum.inr
              (Sum.inr (Sum.inr (d, k)))))
          = ∑ e, ∑ g, (leafPrices p) d e g
              * sectorOutLeaf z k d e g) ->
        ∀ i, jointLeafWealth J p z i
          = ((∑ g, rootPricesLeaf p g * J.E.omegaRoot i g)
              + (∑ d, ∑ g, midPricesLeaf p d g
                  * J.E.omegaMid i d g)
              + ∑ d, ∑ e, ∑ g, (leafPrices p) d e g
                  * J.E.endowLeaf i d e g)
            + ∑ k, J.E.theta i k
                * sectorProfit (rootPricesLeaf p)
                    (midPricesLeaf p) (leafPrices p)
                    (z k)) ∧
      (∀ k, p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
            = ∑ d, ∑ g, midPricesLeaf p d g
                * sectorOutMid z k d g ->
          ∀ i ε, (∀ s, 0 ≤ (y i
                + rebalanceStrip0 L (sectorOutMid z) k ε) s) ->
            MaximumTheorem.val p
                  (y i + rebalanceStrip0 L (sectorOutMid z)
                    k ε)
                = jointLeafWealth J p z i
              ∧ planLeafWithDividends (sectorOutMid z)
                    (sectorOutLeaf z)
                    (y i + rebalanceStrip0 L (sectorOutMid z)
                      k ε)
                  = planLeafWithDividends (sectorOutMid z)
                      (sectorOutLeaf z) (y i)
              ∧ J.E.U i (planLeafWithDividends
                    (sectorOutMid z) (sectorOutLeaf z)
                    (y i + rebalanceStrip0 L (sectorOutMid z)
                      k ε))
                  = J.E.U i (planLeafWithDividends
                      (sectorOutMid z) (sectorOutLeaf z)
                      (y i))) ∧
      (∀ d k, p (Sum.inr (Sum.inr
              (Sum.inr (Sum.inr (d, k)))))
            = ∑ e, ∑ g, (leafPrices p) d e g
                * sectorOutLeaf z k d e g ->
          ∀ i ε, (∀ s, 0 ≤ (y i
                + rebalanceStrip1 (sectorOutLeaf z)
                    d k ε) s) ->
            MaximumTheorem.val p
                  (y i + rebalanceStrip1 (sectorOutLeaf z)
                    d k ε)
                = jointLeafWealth J p z i
              ∧ planLeafWithDividends (sectorOutMid z)
                    (sectorOutLeaf z)
                    (y i + rebalanceStrip1 (sectorOutLeaf z)
                      d k ε)
                  = planLeafWithDividends (sectorOutMid z)
                      (sectorOutLeaf z) (y i)
              ∧ J.E.U i (planLeafWithDividends
                    (sectorOutMid z) (sectorOutLeaf z)
                    (y i + rebalanceStrip1 (sectorOutLeaf z)
                      d k ε))
                  = J.E.U i (planLeafWithDividends
                      (sectorOutMid z) (sectorOutLeaf z)
                      (y i))) ∧
      (∀ k (ε : I -> ℝ), (∑ i, ε i) = 0 ->
        (∀ i s, 0 ≤ (y i
            + rebalanceStrip0 L (sectorOutMid z) k (ε i)) s) ->
        (∀ s, (∑ i, (y i
              + rebalanceStrip0 L (sectorOutMid z)
                k (ε i)) s)
            = ∑ i, y i s)
          ∧ ∀ i, planLeafWithDividends (sectorOutMid z)
                (sectorOutLeaf z)
                (y i + rebalanceStrip0 L (sectorOutMid z)
                  k (ε i))
              = planLeafWithDividends (sectorOutMid z)
                  (sectorOutLeaf z) (y i)
            ∧ J.E.U i (planLeafWithDividends
                  (sectorOutMid z) (sectorOutLeaf z)
                  (y i + rebalanceStrip0 L (sectorOutMid z)
                    k (ε i)))
                = J.E.U i (planLeafWithDividends
                    (sectorOutMid z) (sectorOutLeaf z)
                    (y i))
            ∧ MaximumTheorem.val p
                  (y i + rebalanceStrip0 L (sectorOutMid z)
                    k (ε i))
                = jointLeafWealth J p z i
                  + ε i * (p (Sum.inr (Sum.inr
                        (Sum.inr (Sum.inl k))))
                      - ∑ d, ∑ g, midPricesLeaf p d g
                          * sectorOutMid z k d g)) ∧
      (∀ d k (ε : I -> ℝ), (∑ i, ε i) = 0 ->
        (∀ i s, 0 ≤ (y i
            + rebalanceStrip1 (sectorOutLeaf z)
                d k (ε i)) s) ->
        (∀ s, (∑ i, (y i
              + rebalanceStrip1 (sectorOutLeaf z)
                d k (ε i)) s)
            = ∑ i, y i s)
          ∧ ∀ i, planLeafWithDividends (sectorOutMid z)
                (sectorOutLeaf z)
                (y i + rebalanceStrip1 (sectorOutLeaf z)
                  d k (ε i))
              = planLeafWithDividends (sectorOutMid z)
                  (sectorOutLeaf z) (y i)
            ∧ J.E.U i (planLeafWithDividends
                  (sectorOutMid z) (sectorOutLeaf z)
                  (y i + rebalanceStrip1 (sectorOutLeaf z)
                    d k (ε i)))
                = J.E.U i (planLeafWithDividends
                    (sectorOutMid z) (sectorOutLeaf z)
                    (y i))
            ∧ MaximumTheorem.val p
                  (y i + rebalanceStrip1 (sectorOutLeaf z)
                    d k (ε i))
                = jointLeafWealth J p z i
                  + ε i * (p (Sum.inr (Sum.inr
                        (Sum.inr (Sum.inr (d, k)))))
                      - ∑ e, ∑ g, (leafPrices p) d e g
                          * sectorOutLeaf z k d e g)) := by
  obtain ⟨p, z, x, hp, hsector, hhouse, _hexcess, _hwal,
    _hx_lt, hprice_root, hprice_mid, hprice_leaf,
    hdich0, hdich1, hstrip0_le, hstrip1_le,
    hexhaust, hunboxed, _hroot_exact, _hmid_exact,
    _hleaf_exact, _hleaf_value_pos,
    hrealloc_lt, hrealloc_val, hrealloc_plan,
    hrealloc_excess, hrealloc_agg_mid, hrealloc_agg_leaf,
    hinvestment_req⟩ :=
    jointLeaf_boxLarge_equilibrium_exists J hM
  set y : I -> CommodityLeaf G D L K -> ℝ :=
    jointLeafReallocate J p x with hy_def
  have hx_nonneg : ∀ i s, 0 ≤ x i s :=
    fun i s => ((hhouse i).2.1.1 s).1
  have hy_nonneg : ∀ i s, 0 ≤ y i s := by
    intro i s
    cases s with
    | inl g => exact hx_nonneg i _
    | inr s =>
        cases s with
        | inl dg => exact hx_nonneg i _
        | inr s =>
            cases s with
            | inl deg => exact hx_nonneg i _
            | inr s =>
                cases s with
                | inl k =>
                    show 0 ≤ (if p (Sum.inr (Sum.inr
                          (Sum.inr (Sum.inl k)))) = 0
                        then J.E.theta i k
                        else x i (Sum.inr (Sum.inr
                          (Sum.inr (Sum.inl k)))))
                    split_ifs
                    · exact (J.E.theta_pos i k).le
                    · exact hx_nonneg i _
                | inr dk =>
                    obtain ⟨d, k⟩ := dk
                    show 0 ≤ (if p (Sum.inr (Sum.inr
                          (Sum.inr (Sum.inr (d, k))))) = 0
                        then J.E.theta i k
                        else x i (Sum.inr (Sum.inr
                          (Sum.inr (Sum.inr (d, k))))))
                    split_ifs
                    · exact (J.E.theta_pos i k).le
                    · exact hx_nonneg i _
  have hopt_y : ∀ i (y' : CommodityLeaf G D L K -> ℝ),
      (∀ s, 0 ≤ y' s) ->
      MaximumTheorem.val p y' ≤ jointLeafWealth J p z i ->
      J.E.U i (planLeafWithDividends
          (sectorOutMid z) (sectorOutLeaf z) y')
        ≤ J.E.U i (planLeafWithDividends
            (sectorOutMid z) (sectorOutLeaf z) (y i)) := by
    intro i y' hy' hval
    have h := hunboxed i y' hy' hval
    rw [← hrealloc_plan i] at h
    exact h
  have hopt_val_y : ∀ i (y' : CommodityLeaf G D L K -> ℝ),
      (∀ s, 0 ≤ y' s) ->
      MaximumTheorem.val p y'
        ≤ MaximumTheorem.val p (y i) ->
      J.E.U i (planLeafWithDividends
          (sectorOutMid z) (sectorOutLeaf z) y')
        ≤ J.E.U i (planLeafWithDividends
            (sectorOutMid z) (sectorOutLeaf z) (y i)) :=
    fun i y' hy' hval => hopt_y i y' hy'
      (by rw [hrealloc_val i] at hval; exact hval)
  have houtMid_nonneg : ∀ k d g, 0 ≤ sectorOutMid z k d g := by
    intro k d g
    have hfeas := (mem_treeTupleSet.mp (hsector k).1).1
    exact J.S.Φ_nonneg k ((z k).1 d) 0 _
      (hfeas.2.2.2.2.1 d) g
  have houtLeaf_nonneg : ∀ k d e g,
      0 ≤ sectorOutLeaf z k d e g := by
    intro k d e g
    have hfeas := (mem_treeTupleSet.mp (hsector k).1).1
    exact J.S.Φ_nonneg k ((z k).2.1 d e) 0 _
      (hfeas.2.2.2.2.2.1 d e) g
  have hspot := spot_normalised_consistent_of_pos p
    hprice_root hprice_mid hprice_leaf
  have hlamR : 0 < lambdaRoot p := hspot.1
  have hlamM : ∀ d, 0 < lambdaMid p d := hspot.2.1
  have hroot_clear : ∀ g,
      (∑ i, y i (Sum.inl g)) + ∑ k, (z k).2.2.1 g
        = ∑ i, J.E.omegaRoot i g := by
    intro g
    have h := hrealloc_excess (Sum.inl g)
    rw [jointLeafExcess_root] at h
    linarith
  have hmid_clear : ∀ d g,
      (∑ i, y i (Sum.inr (Sum.inl (d, g))))
          + ∑ k, (z k).2.2.2.1 d g
        = ∑ i, J.E.omegaMid i d g := by
    intro d g
    have h := hrealloc_excess (Sum.inr (Sum.inl (d, g)))
    rw [jointLeafExcess_mid] at h
    linarith
  have hleaf_clear : ∀ d e g,
      (∑ i, y i (Sum.inr (Sum.inr (Sum.inl ((d, e), g)))))
        = ∑ i, J.E.endowLeaf i d e g := by
    intro d e g
    have h := hrealloc_excess
      (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))
    rw [jointLeafExcess_leaf] at h
    linarith
  have hstrip0_clear : ∀ k,
      (∑ i, y i (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))
        = 1 := by
    intro k
    have h := hrealloc_excess
      (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
    rw [jointLeafExcess_strip0] at h
    linarith
  have hstrip1_clear : ∀ d k,
      (∑ i, y i (Sum.inr (Sum.inr
          (Sum.inr (Sum.inr (d, k)))))) = 1 := by
    intro d k
    have h := hrealloc_excess
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
    rw [jointLeafExcess_strip1] at h
    linarith
  have hdisagg : ∀ i,
      rootSpotSpend p (y i)
          (fun d k => y i (Sum.inr (Sum.inr
            (Sum.inr (Sum.inr (d, k))))))
          (fun d => nodeSpotTransfer J p z (y i) i d)
        = rootSpotResources J p z i
        ∧ ∀ d, midSpotSpend p (y i) d
          = midSpotResources J p z i d
              (fun d k => y i (Sum.inr (Sum.inr
                (Sum.inr (Sum.inr (d, k))))))
              (fun d => nodeSpotTransfer J p z (y i) i d) :=
    fun i => arrow_budget_disaggregates J p z i (y i)
      hprice_root hprice_mid (hrealloc_val i)
  have hpartial0 : ∀ k i,
      (∑ dg ∈ Finset.univ.filter
          (fun dg : D × G => 0 < y i (Sum.inr (Sum.inl dg))),
        midPricesLeaf p dg.1 dg.2
          * sectorOutMid z k dg.1 dg.2)
        ≤ p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))) := by
    intro k i
    refine strip0_partial_replication_le_price J.E i p (y i)
      (sectorOutMid z) (sectorOutLeaf z) houtMid_nonneg
      (hy_nonneg i) (hopt_val_y i) hprice_root k
      (Finset.univ.filter
        (fun dg : D × G => 0 < y i (Sum.inr (Sum.inl dg))))
      (fun dg hdg => (Finset.mem_filter.mp hdg).2)
  have hpartial1 : ∀ d k i,
      (∑ eg ∈ Finset.univ.filter
          (fun eg : L × G => 0 < y i
            (Sum.inr (Sum.inr (Sum.inl ((d, eg.1), eg.2))))),
        (leafPrices p) d eg.1 eg.2
          * sectorOutLeaf z k d eg.1 eg.2)
        ≤ p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k))))) := by
    intro d k i
    refine strip1_partial_replication_le_price J.E i p (y i)
      (sectorOutMid z) (sectorOutLeaf z) houtLeaf_nonneg
      (hy_nonneg i) (hopt_val_y i) hprice_root d k
      (Finset.univ.filter
        (fun eg : L × G => 0 < y i
          (Sum.inr (Sum.inr (Sum.inl ((d, eg.1), eg.2))))))
      (fun eg heg => (Finset.mem_filter.mp heg).2)
  refine ⟨p, z, y,
    fun i d k => y i (Sum.inr (Sum.inr
      (Sum.inr (Sum.inr (d, k))))),
    fun i d => nodeSpotTransfer J p z (y i) i d,
    hp, hsector,
    fun i => ⟨(hhouse i).1, hy_nonneg i, hrealloc_lt i,
      hrealloc_val i, hopt_y i⟩,
    hprice_root, hprice_mid, hprice_leaf, hdich0, hdich1,
    hstrip0_le, hstrip1_le, hrealloc_excess,
    hroot_clear, hmid_clear, hleaf_clear,
    hstrip0_clear, hstrip1_clear,
    hrealloc_agg_mid, hrealloc_agg_leaf, hinvestment_req,
    hspot,
    ⟨fun i d k => rfl, fun i d k => hy_nonneg i _,
      fun d k => hstrip1_clear d k⟩,
    fun i => (hdisagg i).1,
    fun i d => (hdisagg i).2 d,
    fun d => aggregate_nodeSpotTransfer_eq_zero J p z y d
      (fun g => hmid_clear d g)
      (fun e g => hleaf_clear d e g),
    fun i y' a1' t' hy' hroot hmid =>
      sequential_feasible_projection_optimal J p z i (y i)
        hprice_root hprice_mid (hopt_y i) y' a1' t' hy'
        hroot hmid,
    ?_, ?_, ?_, ?_,
    fun i d => leaf_plan_value_eq_spend_add_strip1_add_gap
      p (y i) (sectorOutMid z) (sectorOutLeaf z) d,
    fun i => mid_plan_value_eq_spend_add_strip0_add_gap
      p (y i) (sectorOutMid z) (sectorOutLeaf z),
    fun k => ⟨sectorProfit_eq_net_strip_proceeds_add_gaps
        p z k, theta_sum_mul J.E k _⟩,
    fun i => jointLeafWealth_eq_goods_add_theta_net_strip
      J p z i,
    fun heq0 heq1 i =>
      jointLeafWealth_eq_goods_add_theta_profit_of_strip_eq
        J p z i heq0 heq1,
    ?_, ?_, ?_, ?_⟩
  · intro k i
    have hpart_spot : (∑ dg ∈ Finset.univ.filter
          (fun dg : D × G => 0 < y i (Sum.inr (Sum.inl dg))),
        (lambdaMid p dg.1 / lambdaRoot p)
          * piMid p dg.1 dg.2
          * sectorOutMid z k dg.1 dg.2)
        = (∑ dg ∈ Finset.univ.filter
            (fun dg : D × G =>
              0 < y i (Sum.inr (Sum.inl dg))),
          midPricesLeaf p dg.1 dg.2
            * sectorOutMid z k dg.1 dg.2) / lambdaRoot p := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun dg _ => ?_
      unfold piMid
      field_simp [hlamR.ne', (hlamM dg.1).ne']
    refine ⟨?_, ?_⟩
    · rw [hpart_spot]
      unfold spotQ0
      exact div_le_div_of_nonneg_right (hpartial0 k i) hlamR.le
    · rw [spotDivValueRoot_eq p (sectorOutMid z) k
        hlamR.ne' (fun d => (hlamM d).ne')]
      unfold spotQ0
      exact div_le_div_of_nonneg_right (hstrip0_le k) hlamR.le
  · intro d k i
    have hpart_spot : (∑ eg ∈ Finset.univ.filter
          (fun eg : L × G => 0 < y i
            (Sum.inr (Sum.inr (Sum.inl ((d, eg.1), eg.2))))),
        piLeaf p d eg.1 eg.2
          * sectorOutLeaf z k d eg.1 eg.2)
        = (∑ eg ∈ Finset.univ.filter
            (fun eg : L × G => 0 < y i
              (Sum.inr (Sum.inr
                (Sum.inl ((d, eg.1), eg.2))))),
          (leafPrices p) d eg.1 eg.2
            * sectorOutLeaf z k d eg.1 eg.2)
          / lambdaMid p d := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun eg _ => ?_
      unfold piLeaf
      field_simp [(hlamM d).ne']
    refine ⟨?_, ?_⟩
    · rw [hpart_spot]
      unfold spotR1
      exact div_le_div_of_nonneg_right (hpartial1 d k i)
        (hlamM d).le
    · rw [spotDivValueMid_eq p (sectorOutLeaf z) d k
        (hlamM d).ne']
      unfold spotR1
      exact div_le_div_of_nonneg_right (hstrip1_le d k)
        (hlamM d).le
  · intro k hinterior
    obtain ⟨i, ε, hε, hgoods⟩ := hinterior
    have heq : p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
        = ∑ d, ∑ g, midPricesLeaf p d g
            * sectorOutMid z k d g :=
      le_antisymm (hstrip0_le k)
        (strip0_dividend_value_le_price_of_interior J.E i p
          (y i) (sectorOutMid z) (sectorOutLeaf z)
          (hy_nonneg i) (hopt_val_y i) hprice_root k
          ⟨ε, hε, hgoods⟩)
    rw [spotDivValueRoot_eq p (sectorOutMid z) k
      hlamR.ne' (fun d => (hlamM d).ne')]
    unfold spotQ0
    rw [heq]
  · intro d k hinterior
    obtain ⟨i, ε, hε, hgoods⟩ := hinterior
    have heq : p (Sum.inr (Sum.inr
          (Sum.inr (Sum.inr (d, k)))))
        = ∑ e, ∑ g, (leafPrices p) d e g
            * sectorOutLeaf z k d e g :=
      le_antisymm (hstrip1_le d k)
        (strip1_dividend_value_le_price_of_interior J.E i p
          (y i) (sectorOutMid z) (sectorOutLeaf z)
          (hy_nonneg i) (hopt_val_y i) hprice_root d k
          ⟨ε, hε, hgoods⟩)
    rw [spotDivValueMid_eq p (sectorOutLeaf z) d k
      (hlamM d).ne']
    unfold spotR1
    rw [heq]
  · intro k heq i ε _hpost
    obtain ⟨hval, hplan⟩ :=
      resaleStrip0_neutral_of_price_eq p (sectorOutMid z)
        (sectorOutLeaf z) (y i) k ε heq
    exact ⟨by rw [hval, hrealloc_val i], hplan,
      by rw [hplan]⟩
  · intro d k heq i ε _hpost
    obtain ⟨hval, hplan⟩ :=
      resaleStrip1_neutral_of_price_eq p (sectorOutMid z)
        (sectorOutLeaf z) (y i) d k ε heq
    exact ⟨by rw [hval, hrealloc_val i], hplan,
      by rw [hplan]⟩
  · intro k ε hsum _hpost
    obtain ⟨hagg, hplan⟩ := resaleStrip0_zero_sum
      (sectorOutMid z) (sectorOutLeaf z) y k ε hsum
    refine ⟨hagg, fun i => ⟨hplan i, by rw [hplan i], ?_⟩⟩
    rw [val_add_bundle, val_rebalanceStrip0, hrealloc_val i]
  · intro d k ε hsum _hpost
    obtain ⟨hagg, hplan⟩ := resaleStrip1_zero_sum
      (sectorOutMid z) (sectorOutLeaf z) y d k ε hsum
    refine ⟨hagg, fun i => ⟨hplan i, by rw [hplan i], ?_⟩⟩
    rw [val_add_bundle, val_rebalanceStrip1, hrealloc_val i]

/-- R12 witness, applying
`jointLeaf_sequential_spot_equivalence` by name to
`jointLeafWitnessEconomy` with
`jointLeafWitness_boxLarge` and retaining every headline
conjunct at the witness economy, with box bound `10`,
initial holdings one half, and aggregate root,
intermediate and leaf endowments each `2`, so retained
exact clearing is clearing against `2` after sector
investment. No unique price and no strip price equality
is asserted at the witness allocation. -/
theorem jointLeaf_sequential_spot_witness :
    ∃ (p : CommodityLeaf Unit Bool Bool Unit -> ℝ)
      (z : Unit -> TreeTuple Bool Bool Unit)
      (y : Fin 2 -> CommodityLeaf Unit Bool Bool Unit -> ℝ)
      (a1 : Fin 2 -> Bool -> Unit -> ℝ) (t : Fin 2 -> Bool -> ℝ),
      (p ∈ GEOverlap.priceSimplex (CommodityLeaf Unit Bool Bool Unit) ∧
      (∀ k, z k ∈ treeTupleSet jointLeafWitnessEconomy.S k ∧
        (∀ z' : TreeTuple Bool Bool Unit,
          z' ∈ treeTupleSet jointLeafWitnessEconomy.S k ->
          sectorProfit (rootPricesLeaf p) (midPricesLeaf p)
              (leafPrices p) z'
            ≤ sectorProfit (rootPricesLeaf p)
                (midPricesLeaf p) (leafPrices p) (z k)) ∧
        0 ≤ sectorProfit (rootPricesLeaf p) (midPricesLeaf p)
            (leafPrices p) (z k)) ∧
      (∀ i, 0 < jointLeafWealth jointLeafWitnessEconomy p z i ∧
        (∀ s, 0 ≤ y i s) ∧ (∀ s, y i s < jointLeafWitnessEconomy.M) ∧
        MaximumTheorem.val p (y i)
          = jointLeafWealth jointLeafWitnessEconomy p z i ∧
        ∀ y' : CommodityLeaf Unit Bool Bool Unit -> ℝ,
          (∀ s, 0 ≤ y' s) ->
          MaximumTheorem.val p y'
            ≤ jointLeafWealth jointLeafWitnessEconomy p z i ->
          jointLeafWitnessEconomy.E.U i (planLeafWithDividends
              (sectorOutMid z) (sectorOutLeaf z) y')
            ≤ jointLeafWitnessEconomy.E.U i (planLeafWithDividends
                (sectorOutMid z) (sectorOutLeaf z)
                (y i))) ∧
      (∀ g, 0 < p (Sum.inl g)) ∧
      (∀ d g, 0 < p (Sum.inr (Sum.inl (d, g)))) ∧
      (∀ d e g,
        0 < p (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))) ∧
      (∀ k, 0 < p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
        ∨ ∀ d g, sectorOutMid z k d g = 0) ∧
      (∀ d k,
        0 < p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
        ∨ ∀ e g, sectorOutLeaf z k d e g = 0) ∧
      (∀ k, p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
        ≤ ∑ d, ∑ g, midPricesLeaf p d g
            * sectorOutMid z k d g) ∧
      (∀ d k, p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
        ≤ ∑ e, ∑ g, (leafPrices p) d e g
            * sectorOutLeaf z k d e g) ∧
      (∀ s, jointLeafExcess jointLeafWitnessEconomy y z s = 0) ∧
      (∀ g, (∑ i, y i (Sum.inl g)) + ∑ k, (z k).2.2.1 g
        = ∑ i, jointLeafWitnessEconomy.E.omegaRoot i g) ∧
      (∀ d g, (∑ i, y i (Sum.inr (Sum.inl (d, g))))
          + ∑ k, (z k).2.2.2.1 d g
        = ∑ i, jointLeafWitnessEconomy.E.omegaMid i d g) ∧
      (∀ d e g, (∑ i, y i
            (Sum.inr (Sum.inr (Sum.inl ((d, e), g)))))
        = ∑ i, jointLeafWitnessEconomy.E.endowLeaf i d e g) ∧
      (∀ k, (∑ i, y i
          (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))) = 1) ∧
      (∀ d k, (∑ i, y i
          (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k))))))
        = 1) ∧
      (∀ d g, (∑ i, planLeafWithDividends
            (sectorOutMid z) (sectorOutLeaf z) (y i)
            (Sum.inr (Sum.inl d)) g)
        = ((∑ i, jointLeafWitnessEconomy.E.omegaMid i d g)
            - ∑ k, (z k).2.2.2.1 d g)
          + ∑ k, sectorOutMid z k d g) ∧
      (∀ d e g, (∑ i, planLeafWithDividends
            (sectorOutMid z) (sectorOutLeaf z) (y i)
            (Sum.inr (Sum.inr (d, e))) g)
        = (∑ i, jointLeafWitnessEconomy.E.endowLeaf i d e g)
          + ∑ k, sectorOutLeaf z k d e g) ∧
      (∀ k, (∀ g, (z k).2.2.1 g
          = reqRoot jointLeafWitnessEconomy.S.Δ (fun _ => jointLeafWitnessEconomy.S.stockRoot k)
              (fun _ => (z k).1) k g)
        ∧ ∀ d g, (z k).2.2.2.1 d g
            = reqMid jointLeafWitnessEconomy.S.Δ (fun _ => (z k).1)
                (fun _ => (z k).2.1) k d g) ∧
      (0 < lambdaRoot p ∧ (∀ d, 0 < lambdaMid p d)
        ∧ spotNormalised p ∧ spotConsistent p
        ∧ (∀ g, 0 < piRoot p g)
        ∧ (∀ d g, 0 < piMid p d g)
        ∧ ∀ d e g, 0 < piLeaf p d e g) ∧
      ((∀ i d k, a1 i d k
          = y i (Sum.inr (Sum.inr
              (Sum.inr (Sum.inr (d, k))))))
        ∧ (∀ i d k, 0 ≤ a1 i d k)
        ∧ ∀ d k, (∑ i, a1 i d k) = 1) ∧
      (∀ i, rootSpotSpend p (y i) (a1 i) (t i)
        = rootSpotResources jointLeafWitnessEconomy p z i) ∧
      (∀ i d, midSpotSpend p (y i) d
        = midSpotResources jointLeafWitnessEconomy p z i d (a1 i) (t i)) ∧
      (∀ d, (∑ i, t i d) = 0) ∧
      (∀ i (y' : CommodityLeaf Unit Bool Bool Unit -> ℝ)
          (a1' : Bool -> Unit -> ℝ) (t' : Bool -> ℝ),
        (∀ s, 0 ≤ y' s) ->
        rootSpotBudget jointLeafWitnessEconomy p z i y' a1' t' ->
        (∀ d, midSpotBudget jointLeafWitnessEconomy p z i d y' a1' t') ->
        jointLeafWitnessEconomy.E.U i (planLeafWithDividends
            (sectorOutMid z) (sectorOutLeaf z) y')
          ≤ jointLeafWitnessEconomy.E.U i (planLeafWithDividends
              (sectorOutMid z) (sectorOutLeaf z) (y i))) ∧
      (∀ k i, (∑ dg ∈ Finset.univ.filter
            (fun dg : Bool × Unit => 0 < y i (Sum.inr (Sum.inl dg))),
          (lambdaMid p dg.1 / lambdaRoot p)
            * piMid p dg.1 dg.2
            * sectorOutMid z k dg.1 dg.2)
          ≤ spotQ0 p k
        ∧ spotQ0 p k
          ≤ spotDivValueRoot p (sectorOutMid z) k) ∧
      (∀ d k i, (∑ eg ∈ Finset.univ.filter
            (fun eg : Bool × Unit => 0 < y i
              (Sum.inr (Sum.inr (Sum.inl ((d, eg.1), eg.2))))),
          piLeaf p d eg.1 eg.2
            * sectorOutLeaf z k d eg.1 eg.2)
          ≤ spotR1 p d k
        ∧ spotR1 p d k
          ≤ spotDivValueMid p (sectorOutLeaf z) d k) ∧
      (∀ k, (∃ i ε, 0 < ε ∧ ∀ d g,
          ε * sectorOutMid z k d g
            ≤ y i (Sum.inr (Sum.inl (d, g)))) ->
        spotQ0 p k = spotDivValueRoot p (sectorOutMid z) k) ∧
      (∀ d k, (∃ i ε, 0 < ε ∧ ∀ e g,
          ε * sectorOutLeaf z k d e g
            ≤ y i (Sum.inr (Sum.inr
                (Sum.inl ((d, e), g))))) ->
        spotR1 p d k
          = spotDivValueMid p (sectorOutLeaf z) d k) ∧
      (∀ i d, (∑ e, ∑ g, (leafPrices p) d e g
            * planLeafWithDividends (sectorOutMid z)
                (sectorOutLeaf z) (y i)
                (Sum.inr (Sum.inr (d, e))) g)
          = (∑ e, ∑ g, (leafPrices p) d e g
                * y i (Sum.inr (Sum.inr
                    (Sum.inl ((d, e), g)))) )
            + (∑ k, p (Sum.inr (Sum.inr
                  (Sum.inr (Sum.inr (d, k)))))
                * y i (Sum.inr (Sum.inr
                    (Sum.inr (Sum.inr (d, k))))))
            + ∑ k, y i (Sum.inr (Sum.inr
                  (Sum.inr (Sum.inr (d, k)))))
                * ((∑ e, ∑ g, (leafPrices p) d e g
                      * sectorOutLeaf z k d e g)
                  - p (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inr (d, k))))))) ∧
      (∀ i, (∑ d, ∑ g, midPricesLeaf p d g
            * planLeafWithDividends (sectorOutMid z)
                (sectorOutLeaf z) (y i)
                (Sum.inr (Sum.inl d)) g)
          = (∑ d, ∑ g, midPricesLeaf p d g
                * y i (Sum.inr (Sum.inl (d, g))))
            + (∑ k, p (Sum.inr (Sum.inr
                  (Sum.inr (Sum.inl k))))
                * y i (Sum.inr (Sum.inr
                    (Sum.inr (Sum.inl k)))))
            + ∑ k, y i (Sum.inr (Sum.inr
                  (Sum.inr (Sum.inl k))))
                * ((∑ d, ∑ g, midPricesLeaf p d g
                      * sectorOutMid z k d g)
                  - p (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inl k)))))) ∧
      (∀ k, sectorProfit (rootPricesLeaf p)
            (midPricesLeaf p) (leafPrices p) (z k)
          = (p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
              + (∑ d, p (Sum.inr (Sum.inr
                    (Sum.inr (Sum.inr (d, k))))))
              - ((∑ g, rootPricesLeaf p g * (z k).2.2.1 g)
                + ∑ d, ∑ g, midPricesLeaf p d g
                    * (z k).2.2.2.1 d g))
            + (((∑ d, ∑ g, midPricesLeaf p d g
                    * sectorOutMid z k d g)
                  - p (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inl k)))))
              + ∑ d, ((∑ e, ∑ g, (leafPrices p) d e g
                    * sectorOutLeaf z k d e g)
                  - p (Sum.inr (Sum.inr
                      (Sum.inr (Sum.inr (d, k)))))))
        ∧ (∑ i, jointLeafWitnessEconomy.E.theta i k
            * (p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
              + (∑ d, p (Sum.inr (Sum.inr
                    (Sum.inr (Sum.inr (d, k))))))
              - ((∑ g, rootPricesLeaf p g * (z k).2.2.1 g)
                + ∑ d, ∑ g, midPricesLeaf p d g
                    * (z k).2.2.2.1 d g)))
          = p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
            + (∑ d, p (Sum.inr (Sum.inr
                  (Sum.inr (Sum.inr (d, k))))))
            - ((∑ g, rootPricesLeaf p g * (z k).2.2.1 g)
              + ∑ d, ∑ g, midPricesLeaf p d g
                  * (z k).2.2.2.1 d g)) ∧
      (∀ i, jointLeafWealth jointLeafWitnessEconomy p z i
          = ((∑ g, rootPricesLeaf p g * jointLeafWitnessEconomy.E.omegaRoot i g)
              + (∑ d, ∑ g, midPricesLeaf p d g
                  * jointLeafWitnessEconomy.E.omegaMid i d g)
              + ∑ d, ∑ e, ∑ g, (leafPrices p) d e g
                  * jointLeafWitnessEconomy.E.endowLeaf i d e g)
            + ∑ k, jointLeafWitnessEconomy.E.theta i k
                * (p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
                  + (∑ d, p (Sum.inr (Sum.inr
                        (Sum.inr (Sum.inr (d, k))))))
                  - ((∑ g, rootPricesLeaf p g
                        * (z k).2.2.1 g)
                    + ∑ d, ∑ g, midPricesLeaf p d g
                        * (z k).2.2.2.1 d g))) ∧
      ((∀ k, p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
          = ∑ d, ∑ g, midPricesLeaf p d g
              * sectorOutMid z k d g) ->
        (∀ d k, p (Sum.inr (Sum.inr
              (Sum.inr (Sum.inr (d, k)))))
          = ∑ e, ∑ g, (leafPrices p) d e g
              * sectorOutLeaf z k d e g) ->
        ∀ i, jointLeafWealth jointLeafWitnessEconomy p z i
          = ((∑ g, rootPricesLeaf p g * jointLeafWitnessEconomy.E.omegaRoot i g)
              + (∑ d, ∑ g, midPricesLeaf p d g
                  * jointLeafWitnessEconomy.E.omegaMid i d g)
              + ∑ d, ∑ e, ∑ g, (leafPrices p) d e g
                  * jointLeafWitnessEconomy.E.endowLeaf i d e g)
            + ∑ k, jointLeafWitnessEconomy.E.theta i k
                * sectorProfit (rootPricesLeaf p)
                    (midPricesLeaf p) (leafPrices p)
                    (z k)) ∧
      (∀ k, p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
            = ∑ d, ∑ g, midPricesLeaf p d g
                * sectorOutMid z k d g ->
          ∀ i ε, (∀ s, 0 ≤ (y i
                + rebalanceStrip0 Bool (sectorOutMid z) k ε) s) ->
            MaximumTheorem.val p
                  (y i + rebalanceStrip0 Bool (sectorOutMid z)
                    k ε)
                = jointLeafWealth jointLeafWitnessEconomy p z i
              ∧ planLeafWithDividends (sectorOutMid z)
                    (sectorOutLeaf z)
                    (y i + rebalanceStrip0 Bool (sectorOutMid z)
                      k ε)
                  = planLeafWithDividends (sectorOutMid z)
                      (sectorOutLeaf z) (y i)
              ∧ jointLeafWitnessEconomy.E.U i (planLeafWithDividends
                    (sectorOutMid z) (sectorOutLeaf z)
                    (y i + rebalanceStrip0 Bool (sectorOutMid z)
                      k ε))
                  = jointLeafWitnessEconomy.E.U i (planLeafWithDividends
                      (sectorOutMid z) (sectorOutLeaf z)
                      (y i))) ∧
      (∀ d k, p (Sum.inr (Sum.inr
              (Sum.inr (Sum.inr (d, k)))))
            = ∑ e, ∑ g, (leafPrices p) d e g
                * sectorOutLeaf z k d e g ->
          ∀ i ε, (∀ s, 0 ≤ (y i
                + rebalanceStrip1 (sectorOutLeaf z)
                    d k ε) s) ->
            MaximumTheorem.val p
                  (y i + rebalanceStrip1 (sectorOutLeaf z)
                    d k ε)
                = jointLeafWealth jointLeafWitnessEconomy p z i
              ∧ planLeafWithDividends (sectorOutMid z)
                    (sectorOutLeaf z)
                    (y i + rebalanceStrip1 (sectorOutLeaf z)
                      d k ε)
                  = planLeafWithDividends (sectorOutMid z)
                      (sectorOutLeaf z) (y i)
              ∧ jointLeafWitnessEconomy.E.U i (planLeafWithDividends
                    (sectorOutMid z) (sectorOutLeaf z)
                    (y i + rebalanceStrip1 (sectorOutLeaf z)
                      d k ε))
                  = jointLeafWitnessEconomy.E.U i (planLeafWithDividends
                      (sectorOutMid z) (sectorOutLeaf z)
                      (y i))) ∧
      (∀ k (ε : Fin 2 -> ℝ), (∑ i, ε i) = 0 ->
        (∀ i s, 0 ≤ (y i
            + rebalanceStrip0 Bool (sectorOutMid z) k (ε i)) s) ->
        (∀ s, (∑ i, (y i
              + rebalanceStrip0 Bool (sectorOutMid z)
                k (ε i)) s)
            = ∑ i, y i s)
          ∧ ∀ i, planLeafWithDividends (sectorOutMid z)
                (sectorOutLeaf z)
                (y i + rebalanceStrip0 Bool (sectorOutMid z)
                  k (ε i))
              = planLeafWithDividends (sectorOutMid z)
                  (sectorOutLeaf z) (y i)
            ∧ jointLeafWitnessEconomy.E.U i (planLeafWithDividends
                  (sectorOutMid z) (sectorOutLeaf z)
                  (y i + rebalanceStrip0 Bool (sectorOutMid z)
                    k (ε i)))
                = jointLeafWitnessEconomy.E.U i (planLeafWithDividends
                    (sectorOutMid z) (sectorOutLeaf z)
                    (y i))
            ∧ MaximumTheorem.val p
                  (y i + rebalanceStrip0 Bool (sectorOutMid z)
                    k (ε i))
                = jointLeafWealth jointLeafWitnessEconomy p z i
                  + ε i * (p (Sum.inr (Sum.inr
                        (Sum.inr (Sum.inl k))))
                      - ∑ d, ∑ g, midPricesLeaf p d g
                          * sectorOutMid z k d g)) ∧
      (∀ d k (ε : Fin 2 -> ℝ), (∑ i, ε i) = 0 ->
        (∀ i s, 0 ≤ (y i
            + rebalanceStrip1 (sectorOutLeaf z)
                d k (ε i)) s) ->
        (∀ s, (∑ i, (y i
              + rebalanceStrip1 (sectorOutLeaf z)
                d k (ε i)) s)
            = ∑ i, y i s)
          ∧ ∀ i, planLeafWithDividends (sectorOutMid z)
                (sectorOutLeaf z)
                (y i + rebalanceStrip1 (sectorOutLeaf z)
                  d k (ε i))
              = planLeafWithDividends (sectorOutMid z)
                  (sectorOutLeaf z) (y i)
            ∧ jointLeafWitnessEconomy.E.U i (planLeafWithDividends
                  (sectorOutMid z) (sectorOutLeaf z)
                  (y i + rebalanceStrip1 (sectorOutLeaf z)
                    d k (ε i)))
                = jointLeafWitnessEconomy.E.U i (planLeafWithDividends
                    (sectorOutMid z) (sectorOutLeaf z)
                    (y i))
            ∧ MaximumTheorem.val p
                  (y i + rebalanceStrip1 (sectorOutLeaf z)
                    d k (ε i))
                = jointLeafWealth jointLeafWitnessEconomy p z i
                  + ε i * (p (Sum.inr (Sum.inr
                        (Sum.inr (Sum.inr (d, k)))))
                      - ∑ e, ∑ g, (leafPrices p) d e g
                          * sectorOutLeaf z k d e g))) ∧
      jointLeafWitnessEconomy.M = 10 ∧
      (∀ i k, leafWitnessEconomy.theta i k = 1 / 2) ∧
      (∀ g, (∑ i, jointLeafWitnessEconomy.E.omegaRoot i g)
        = 2) ∧
      (∀ d g, (∑ i, jointLeafWitnessEconomy.E.omegaMid i d g)
        = 2) ∧
      (∀ d e g,
        (∑ i, jointLeafWitnessEconomy.E.endowLeaf i d e g)
          = 2) := by
  obtain ⟨p, z, y, a1, t, h⟩ :=
    jointLeaf_sequential_spot_equivalence
      jointLeafWitnessEconomy jointLeafWitness_boxLarge
  refine ⟨p, z, y, a1, t, h, rfl, fun i k => rfl,
    fun g => ?_, fun d g => ?_, fun d e g => ?_⟩
  · norm_num [jointLeafWitnessEconomy, leafWitnessEconomy,
      witnessEconomy, Fin.sum_univ_two]
  · norm_num [jointLeafWitnessEconomy, leafWitnessEconomy,
      witnessEconomy, Fin.sum_univ_two]
  · norm_num [jointLeafWitnessEconomy, leafWitnessEconomy,
      Fin.sum_univ_two]

/-- NEGATIVE, supplied transfers are load-bearing. In
the same model strict corner example of R11, composing
`strict_strip_gap_equilibrium_NEGATIVE` by name for
budget exhaustion, unboxed optimality and exact strip
clearing: spot weights are `3 / 25`, spot goods prices
are one, leaf spot price is `1 / 2`, root strip spot
price is `4 / 3`, contingent spot price is one, and the
constructed transfers at the false node are `1` for
household zero and `-1` for household one. At transfer
zero, the false node spot budget of household zero
fails for every nonnegative contingent holding profile
with aggregate holding one at the false node. Dropping
exactly the supplied transfers therefore destroys the
node budget in an exact clearing optimum. -/
theorem sequential_spot_transfer_NEGATIVE :
    (∀ i, MaximumTheorem.val cornerPrices (cornerAlloc i)
      = jointLeafWealth cornerJointEconomy cornerPrices
          cornerSector i)
    ∧ (∀ i (y : CommodityLeaf Unit Bool Bool Unit -> ℝ),
        (∀ s, 0 ≤ y s) ->
        MaximumTheorem.val cornerPrices y
          ≤ jointLeafWealth cornerJointEconomy cornerPrices
              cornerSector i ->
        cornerEconomy.U i (planLeafWithDividends
            (sectorOutMid cornerSector)
            (sectorOutLeaf cornerSector) y)
          ≤ cornerEconomy.U i (planLeafWithDividends
              (sectorOutMid cornerSector)
              (sectorOutLeaf cornerSector)
              (cornerAlloc i)))
    ∧ (∀ k, (∑ i, cornerAlloc i
          (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))) = 1)
    ∧ (∀ d k, (∑ i, cornerAlloc i
          (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k))))))
        = 1)
    ∧ lambdaRoot cornerPrices = 3 / 25
    ∧ (∀ d, lambdaMid cornerPrices d = 3 / 25)
    ∧ (∀ g, piRoot cornerPrices g = 1)
    ∧ (∀ d g, piMid cornerPrices d g = 1)
    ∧ (∀ d e g, piLeaf cornerPrices d e g = 1 / 2)
    ∧ (∀ k, spotQ0 cornerPrices k = 4 / 3)
    ∧ (∀ d k, spotR1 cornerPrices d k = 1)
    ∧ nodeSpotTransfer cornerJointEconomy cornerPrices
        cornerSector (cornerAlloc 0) 0 false = 1
    ∧ nodeSpotTransfer cornerJointEconomy cornerPrices
        cornerSector (cornerAlloc 1) 1 false = -1
    ∧ ∀ a1 : Fin 2 -> Bool -> Unit -> ℝ,
        (∀ i d k, 0 ≤ a1 i d k) ->
        (∑ i, a1 i false ()) = 1 ->
        ¬ midSpotBudget cornerJointEconomy cornerPrices
            cornerSector 0 false (cornerAlloc 0) (a1 0)
            (fun _ => 0) := by
  obtain ⟨_hsimplex, _hrootpos, _hmidpos, _hleafpos,
    _hsector_mem, _hsector_max, _hprofit, _halloc_nonneg,
    hexhaust, _hwealth, hoptimal, _hroot_clear,
    _hmid_clear, _hleaf_clear, hstrip0_clear,
    hstrip1_clear, _hprice_eq, _hdiv_eq, _hprice_lt,
    _hcorner, _hno_interior, _hpartial, _hstrip1_eq,
    _hnode_deficit, _hnode_diff, _hgap⟩ :=
    strict_strip_gap_equilibrium_NEGATIVE
  have hlamR : lambdaRoot cornerPrices = 3 / 25 := by
    norm_num [lambdaRoot, rootPricesLeaf, cornerPrices]
  have hlamM : ∀ d, lambdaMid cornerPrices d = 3 / 25 := by
    intro d
    norm_num [lambdaMid, midPricesLeaf, cornerPrices]
  refine ⟨hexhaust, hoptimal, hstrip0_clear, hstrip1_clear,
    hlamR, hlamM, fun g => ?_, fun d g => ?_,
    fun d e g => ?_, fun k => ?_, fun d k => ?_, ?_, ?_,
    ?_⟩
  · norm_num [piRoot, hlamR, rootPricesLeaf, cornerPrices]
  · norm_num [piMid, hlamM d, midPricesLeaf, cornerPrices]
  · norm_num [piLeaf, hlamM d, leafPrices, cornerPrices]
  · norm_num [spotQ0, hlamR, cornerPrices]
  · norm_num [spotR1, hlamM d, cornerPrices]
  · norm_num [nodeSpotTransfer, piMid, piLeaf, hlamM,
      midPricesLeaf, leafPrices, cornerPrices, cornerAlloc,
      cornerJointEconomy, cornerEconomy, cornerSector,
      Fintype.sum_bool]
  · norm_num [nodeSpotTransfer, piMid, piLeaf, hlamM,
      midPricesLeaf, leafPrices, cornerPrices, cornerAlloc,
      cornerJointEconomy, cornerEconomy, cornerSector,
      Fintype.sum_bool]
  · intro a1 ha1 hagg hbudget
    have hagg2 : a1 0 false () + a1 1 false () = 1 := by
      have h := hagg
      rw [Fin.sum_univ_two] at h
      exact h
    have ha1_1 : 0 ≤ a1 1 false () := ha1 1 false ()
    unfold midSpotBudget midSpotSpend midSpotResources
      at hbudget
    norm_num [piMid, piLeaf, spotR1, hlamM, midPricesLeaf,
      leafPrices, cornerPrices, cornerAlloc,
      cornerJointEconomy, cornerEconomy, cornerSector,
      Fintype.sum_bool] at hbudget
    linarith

/-- NEGATIVE, post-trade nonnegativity is load-bearing
for resale feasibility. Zero-sum root strip resale in
the corner example with trade sizes `-1` and `1` drives
household zero root strip holding from `1 / 2` to
`-1 / 2`, so the post-trade nonnegativity hypothesis in
the headline resale conjuncts cannot be dropped. -/
theorem zero_sum_resale_feasibility_NEGATIVE :
    ∃ ε : Fin 2 -> ℝ, (∑ i, ε i) = 0
      ∧ ¬ ∀ i s, 0 ≤ (cornerAlloc i
          + rebalanceStrip0 Bool (sectorOutMid cornerSector)
              () (ε i)) s := by
  refine ⟨fun i => if i = 0 then -1 else 1, ?_, ?_⟩
  · norm_num [Fin.sum_univ_two]
  · intro h
    have h0 := h 0
      (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))
    norm_num [cornerAlloc, rebalanceStrip0_strip0] at h0

/-! R12 closing limits. Proved in this round: spot
normalisation and consistency from positive Arrow goods
prices, root and node spot budgets in exact net form,
sequential budgets implying the Arrow budget with
transfers and contingent purchases cancelling,
optimality over the sequential feasible projection,
Arrow exhaustion disaggregating into root and node spot
budget equality on the reallocated exact clearing
allocation with aggregate transfers zero, the headline
composing `jointLeaf_boxLarge_equilibrium_exists` by
name with sector maximality, positive goods prices,
exhaustion, unboxed optimality, exact clearing,
variational Euler bounds in spot form with equality
only under interiority, gross financing identities with
gaps, profit incidence with theta profit only under
strip equality, and resale neutrality only at equality
with post-trade nonnegativity, the witness applying the
headline by name, the corner NEGATIVE at transfer zero,
and the resale feasibility NEGATIVE. PARTIAL and OPEN:
genuine sequential equilibrium existence and sequential
price formation, per-node budgets derived without
supplied unrestricted transfers, a per-node split of
the root strip price, a differentiable Euler equation
without differentiability primitives, deriving
interiority, cap largeness or box largeness at
equilibrium prices, a sector cash budget at any node,
issuance, capital gains, and cash receivers for output,
investment, the transfer issuer and the profit gap leg.
No quantity is paid twice: strip purchases and resale
are paid once through spot budgets and cancel in
aggregate under exact clearing, transfers cancel across
households and between root and node budgets, output is
paid in kind once, investment is deducted once in spot
resources and used once in goods clearing, and net
strip proceeds are paid once to initial owners through
wealth. -/

/-! ### Genuine sequential market primitives and existence (R13)

Status: PROVED as stated, PARTIAL as a sequential market
and as a firm equilibrium. This round states the
sequential market first, with primitives that do not
mention an Arrow price vector, and then proves existence
under `jointLeafBoxLarge`. The primitives are: spot
goods prices at the root and at every intermediate node,
normalised to sum to one at each node; forward leaf
prices in intermediate node spot units; a root strip
price in root spot units; contingent strip prices in
node spot units; and, for every intermediate node, the
root spot price `rho d` of one unit of node `d` spot
purchasing power. The last is a traded node bond: a
household choosing `b d > 0` lends at the root and is
repaid `b d` in node spot units, and a household
choosing `b d < 0` issues the bond, receives
`- rho d * b d` at the root and pays `- b d` at the
node. The issuer is therefore inside the model: it is
exactly the households with negative bond holdings, the
counterparties are the households with positive
holdings, and bond market clearing is `∑ i, b i d = 0`
at every node. No transfer is supplied after an
allocation is chosen; `b` is a choice variable in every
household plan, priced at the root and settled at the
node, on the same footing as the contingent strip
purchase `a1` at the root and its resale or mark to
market against the final holding `c1` at the node.

Quantifier order in the existence statement. Prices,
sector tuples and household plans are existential, in
that order, and no price, holding, transfer or
allocation that the model should derive is supplied as
a hypothesis. The only hypotheses are the primitives of
`JointLeafEconomy` itself and `jointLeafBoxLarge`, the
same named box largeness hypothesis as R9 and R12,
which is not derived. Household optimality quantifies
over every sequential plan satisfying nonnegativity and
the root and node spot budgets at the existential
prices, so a deviating household may choose any root
goods, root strip, contingent strip purchases and bond
holdings at the root and any intermediate goods, leaf
goods and final contingent holdings at each node,
subject to settling its bond and resale positions in
each node budget. Solvency is not an extra supplied
constraint: `seqFeasible_solvent` derives it from
nonnegativity, positive spot goods prices and the node
budget, so bond issuance is bounded by node endowment
value plus contingent strip resale proceeds. Node
reoptimisation is also derived, in
`seqEquilibrium_node_reoptimisation`: holding the root
position fixed, no alternative intermediate goods, leaf
goods and final contingent holding feasible in the node
budget improves utility. Sequential budgets imply the
present value budget at the sequential prices, in
`seq_budgets_value_le`, with bond and contingent
purchase legs cancelling between root and node budgets.

Audit caveats, worst first. First, the proof route is
the Arrow fixed point of R9 through the R12
disaggregation, composed by name: existence of a
sequential equilibrium is proved, but sequential price
formation is not. There is no tatonnement, no order of
price discovery, and no proof that spot prices formed
node by node without a root present value price system
reach this equilibrium. Second, the node bond for every
node plus both strips make the asset span complete for
the node budgets in this depth two tree; existence with
an incomplete asset span, with bond issuance limits
tighter than derived solvency, or with default is OPEN,
and the NEGATIVE below shows the bond market itself is
load bearing: with bond holdings forced to zero the
corner node budget fails for every admissible contingent
purchase profile. Third, households choose contingent
plans: intermediate and leaf components are functions of
the node, chosen under one optimality quantifier with
derived node reoptimisation, not a dynamic programming
recursion with a value function, and there is no
information or measurability structure beyond the finite
tree. Fourth, the sector remains root timed: sector
tuples maximise present value profit at the sequential
prices, with no sector cash budget at the root or at any
node, no sector bond issuance and no sequential sector
choice after the shock. Fifth, leaf goods are traded
forward at the intermediate node in node spot units;
there is no leaf node spot market and no leaf bond.
Sixth, the root strip is bought at the root and pays the
intermediate dividend in kind; it has one root price, no
per node resale price, and strip prices are at most
dividend value, with equality only under the named
interiority conditions of R10 and R12, not derived here.
Seventh, dividends are paid in kind once and are not
cash entries in any spot budget, investment is deducted
once from initial owner endowments in proportion to
`theta` in spot resources and used once in goods
clearing, and `jointLeafBoxLarge`, cap affordability
inside `JointLeafEconomy` and sector cap slack at
equilibrium prices are not derived.

Overlap audit, exact names reused. The existence proof
composes `jointLeaf_sequential_spot_equivalence` by name
and therefore, through it,
`jointLeaf_boxLarge_equilibrium_exists`, reusing its
reallocated exact clearing allocation, sector maximality,
positive goods prices, budget exhaustion, unboxed
optimality, spot normalisation and consistency, spot
budget equality, aggregate transfers zero and strip
price bounds, all by name through the R12 conjuncts. The
sequential primitives are new definitions, not renames
of the R12 supplied transfer accounting: `SeqPrices`,
`SeqPlan`, `seqRootBudget`, `seqMidBudget`,
`seqFeasible`, `seqEquilibrium` and the bond clearing
conjunct have no Arrow price argument. The bridge
`seqPricesOfArrow` and `seqPlanOfBundle` is used only in
the existence proof and in the NEGATIVE. The witness
applies the existence theorem by name to
`jointLeafWitnessEconomy` with
`jointLeafWitness_boxLarge`. The NEGATIVE composes
`sequential_spot_transfer_NEGATIVE` by name.

Leak table, R13.
* Root goods, root strip and contingent strip purchases
  at the root: PAID by buyers to selling households
  through the root spot budget at `piRoot`, `q0` and
  `rho d * r1 d`; aggregate net purchases CANCELS under
  exact clearing with initial holdings summing to one.
* Node bond: PAID by lenders to issuers at the root at
  `rho d` per unit and repaid by issuers to lenders at
  the node at one per unit; aggregate holdings CANCELS
  by bond clearing at every node, and the issuer and
  counterparty are households inside the model.
* Contingent strip resale at node `d`: PAID by the final
  holder to the root purchaser in the node spot budget
  at `r1 d`; aggregate root purchases and final holdings
  each clear to one, so the resale leg CANCELS in
  aggregate, and in the constructed equilibrium root
  purchase equals final holding household by household,
  so no resale trade need occur there.
* Intermediate and leaf output: PAID in kind once to
  strip holders through the consumption plan; output
  buyer as a cash counterparty of the sector is NOWHERE,
  and the dividend gap leg below strip price equality is
  NOWHERE as cash, captured in kind by strip holders.
* Investment: PAID once as the theta deduction from
  initial owner endowments in spot resources and used
  once in goods clearing; investment supplier as a cash
  counterparty is NOWHERE, and investment is not charged
  again in any spot budget.
* Sector profit: net strip proceeds PAID to initial
  owners in proportion to `theta` through wealth in the
  R12 accounting composed here; theta profit in wealth
  only under strip equality at both strips; sector
  retained cash, sector node budgets and profit receiver
  as a cash payment are NOWHERE.
* Issuance proceeds of new strips, capital gains between
  nodes as a separate payment, leaf spot price formation
  and sequential price formation dynamics: NOWHERE, and
  none is claimed.

Witness and NEGATIVE. `jointLeaf_sequential_market_witness`
applies the existence theorem by name and retains the
full equilibrium predicate at the witness economy, with
box bound `10`, initial holdings one half and aggregate
root, intermediate and leaf endowments each `2`. The
NEGATIVE is the same model corner example of R11 and
R12 read in the sequential primitives: constructed bond
holdings are `1` and `-1` at the false node and clear,
and with bond holdings forced to zero, dropping exactly
the bond market, the false node budget of household zero
fails for every nonnegative contingent purchase profile
with aggregate purchase one. -/

/-- Sequential spot prices, stated without any Arrow
price vector: normalised spot goods prices at the root
and at every intermediate node, forward leaf prices in
node spot units, root and contingent strip prices, and
the root price `rho d` of one unit of node `d` spot
purchasing power, the node bond price. -/
structure SeqPrices (D L G K : Type*) [Fintype D]
    [Fintype G] where
  piRoot : G -> ℝ
  piMid : D -> G -> ℝ
  piLeaf : D -> L -> G -> ℝ
  q0 : K -> ℝ
  r1 : D -> K -> ℝ
  rho : D -> ℝ
  piRoot_pos : ∀ g, 0 < piRoot g
  piMid_pos : ∀ d g, 0 < piMid d g
  piLeaf_pos : ∀ d e g, 0 < piLeaf d e g
  q0_nonneg : ∀ k, 0 ≤ q0 k
  r1_nonneg : ∀ d k, 0 ≤ r1 d k
  rho_pos : ∀ d, 0 < rho d
  piRoot_sum : (∑ g, piRoot g) = 1
  piMid_sum : ∀ d, (∑ g, piMid d g) = 1

/-- A sequential household plan: root goods, intermediate
goods at every node, leaf goods below every node, root
strip holding, contingent strip purchases at the root,
final contingent holdings after resale at each node, and
node bond holdings, positive for lending and negative
for issuance. -/
structure SeqPlan (D L G K : Type*) where
  xRoot : G -> ℝ
  xMid : D -> G -> ℝ
  xLeaf : D -> L -> G -> ℝ
  a0 : K -> ℝ
  a1 : D -> K -> ℝ
  c1 : D -> K -> ℝ
  b : D -> ℝ

/-- Root spot spending of a sequential plan: root goods,
root strip, and contingent strip purchases plus node
bond holdings, the last two paid at the root at the bond
price times their node spot value. Dividends in kind are
not cash entries here. -/
def seqRootSpend (P : SeqPrices D L G K)
    (plan : SeqPlan D L G K) : ℝ :=
  (∑ g, P.piRoot g * plan.xRoot g)
    + (∑ k, P.q0 k * plan.a0 k)
    + ∑ d, P.rho d
        * ((∑ k, P.r1 d k * plan.a1 d k) + plan.b d)

/-- Root spot resources: root endowment net of the theta
share of root investment, theta root strip value, and
theta contingent strip value at root purchase prices.
Investment is deducted here once and is not charged
again. Initial bond holdings are zero. -/
def seqRootResources (J : JointLeafEconomy I K D L G)
    (P : SeqPrices D L G K)
    (z : K -> TreeTuple D L G) (i : I) : ℝ :=
  (∑ g, P.piRoot g * (J.E.omegaRoot i g
      - ∑ k, J.E.theta i k * (z k).2.2.1 g))
    + (∑ k, P.q0 k * J.E.theta i k)
    + ∑ d, P.rho d * ∑ k, P.r1 d k * J.E.theta i k

/-- Node `d` spot spending of a sequential plan:
intermediate goods, leaf goods below `d` traded forward
at `d`, and the final contingent holding after resale.
Dividends in kind are not cash entries here. -/
def seqMidSpend (P : SeqPrices D L G K)
    (plan : SeqPlan D L G K) (d : D) : ℝ :=
  (∑ g, P.piMid d g * plan.xMid d g)
    + (∑ e, ∑ g, P.piLeaf d e g * plan.xLeaf d e g)
    + ∑ k, P.r1 d k * plan.c1 d k

/-- Node `d` endowment value in node spot units:
intermediate endowment net of the theta share of
intermediate investment, plus leaf endowment below `d`
at forward prices. -/
def seqNodeEndowmentValue (J : JointLeafEconomy I K D L G)
    (P : SeqPrices D L G K)
    (z : K -> TreeTuple D L G) (i : I) (d : D) : ℝ :=
  (∑ g, P.piMid d g * (J.E.omegaMid i d g
      - ∑ k, J.E.theta i k * (z k).2.2.2.1 d g))
    + ∑ e, ∑ g, P.piLeaf d e g * J.E.endowLeaf i d e g

/-- Node `d` spot resources: node endowment value, resale
or mark to market proceeds on the root contingent strip
purchase, and bond repayment `plan.b d`, received by
lenders and paid by issuers. -/
def seqMidResources (J : JointLeafEconomy I K D L G)
    (P : SeqPrices D L G K)
    (z : K -> TreeTuple D L G) (i : I)
    (plan : SeqPlan D L G K) (d : D) : ℝ :=
  seqNodeEndowmentValue J P z i d
    + (∑ k, P.r1 d k * plan.a1 d k)
    + plan.b d

/-- Root spot budget of a sequential plan. -/
def seqRootBudget (J : JointLeafEconomy I K D L G)
    (P : SeqPrices D L G K)
    (z : K -> TreeTuple D L G) (i : I)
    (plan : SeqPlan D L G K) : Prop :=
  seqRootSpend P plan ≤ seqRootResources J P z i

/-- Intermediate node spot budget of a sequential plan. -/
def seqMidBudget (J : JointLeafEconomy I K D L G)
    (P : SeqPrices D L G K)
    (z : K -> TreeTuple D L G) (i : I)
    (plan : SeqPlan D L G K) (d : D) : Prop :=
  seqMidSpend P plan d ≤ seqMidResources J P z i plan d

/-- Sequential feasibility: nonnegative goods and strip
holdings at every node, the root spot budget, and every
node spot budget. Bond holdings are unrestricted in sign
here; solvency is derived in `seqFeasible_solvent`. -/
def seqFeasible (J : JointLeafEconomy I K D L G)
    (P : SeqPrices D L G K)
    (z : K -> TreeTuple D L G) (i : I)
    (plan : SeqPlan D L G K) : Prop :=
  (∀ g, 0 ≤ plan.xRoot g)
    ∧ (∀ d g, 0 ≤ plan.xMid d g)
    ∧ (∀ d e g, 0 ≤ plan.xLeaf d e g)
    ∧ (∀ k, 0 ≤ plan.a0 k)
    ∧ (∀ d k, 0 ≤ plan.a1 d k)
    ∧ (∀ d k, 0 ≤ plan.c1 d k)
    ∧ seqRootBudget J P z i plan
    ∧ ∀ d, seqMidBudget J P z i plan d

/-- Derived solvency bound on bond issuance: debt due at
node `d` is at most node endowment value plus contingent
strip resale proceeds at that node. -/
def seqSolvent (J : JointLeafEconomy I K D L G)
    (P : SeqPrices D L G K)
    (z : K -> TreeTuple D L G) (i : I)
    (plan : SeqPlan D L G K) : Prop :=
  ∀ d, -(seqNodeEndowmentValue J P z i d
      + ∑ k, P.r1 d k * plan.a1 d k) ≤ plan.b d

/-- The enlarged commodity bundle of a sequential plan,
for the consumption plan with dividends in kind. The
root contingent purchase and bond holding are financing
positions and do not enter consumption; the final
contingent holding does. -/
def seqBundle (plan : SeqPlan D L G K) :
    CommodityLeaf G D L K -> ℝ :=
  fun s => match s with
    | Sum.inl g => plan.xRoot g
    | Sum.inr (Sum.inl (d, g)) => plan.xMid d g
    | Sum.inr (Sum.inr (Sum.inl ((d, e), g))) =>
        plan.xLeaf d e g
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) => plan.a0 k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))) =>
        plan.c1 d k

/-- Present value of a sequential plan bundle at
sequential prices, in root spot units. -/
def seqBundleValue (P : SeqPrices D L G K)
    (plan : SeqPlan D L G K) : ℝ :=
  (∑ g, P.piRoot g * plan.xRoot g)
    + (∑ k, P.q0 k * plan.a0 k)
    + ∑ d, P.rho d
        * ((∑ g, P.piMid d g * plan.xMid d g)
          + (∑ e, ∑ g, P.piLeaf d e g * plan.xLeaf d e g)
          + ∑ k, P.r1 d k * plan.c1 d k)

/-- Present value wealth at sequential prices: root spot
resources plus bond price weighted node endowment
values. -/
def seqWealth (J : JointLeafEconomy I K D L G)
    (P : SeqPrices D L G K)
    (z : K -> TreeTuple D L G) (i : I) : ℝ :=
  seqRootResources J P z i
    + ∑ d, P.rho d * seqNodeEndowmentValue J P z i d

/-- Root strip dividend value in root spot units at
sequential prices: each node dividend valued at node
spot prices and converted at the bond price. -/
def seqDivValueRoot (P : SeqPrices D L G K)
    (dm : K -> D -> G -> ℝ) (k : K) : ℝ :=
  ∑ d, P.rho d * ∑ g, P.piMid d g * dm k d g

/-- Contingent strip dividend value in node spot units at
sequential prices, leaf output valued at forward leaf
prices. -/
def seqDivValueMid (P : SeqPrices D L G K)
    (dl : K -> D -> L -> G -> ℝ) (d : D) (k : K) : ℝ :=
  ∑ e, ∑ g, P.piLeaf d e g * dl k d e g

/-- Sector present value profit at sequential prices:
intermediate and leaf output valued at bond price times
node spot prices, less root and intermediate investment
valued the same way. The sector is root timed; this is
not a sector cash budget at any node. -/
def seqSectorProfit (P : SeqPrices D L G K)
    (tuple : TreeTuple D L G) : ℝ :=
  sectorProfit P.piRoot
    (fun d g => P.rho d * P.piMid d g)
    (fun d e g => P.rho d * P.piLeaf d e g) tuple

/-- Sequential market equilibrium, stated in the
sequential primitives only. Sector tuples are feasible,
maximise present value profit at the sequential prices
and earn nonnegative profit. Every household plan is
sequentially feasible with root and node budget equality
and derived solvency, and is optimal over every
sequentially feasible plan at the same prices. Root
goods, intermediate goods and leaf goods clear exactly
against endowments net of sector investment where the
investment leg applies; root strip holdings, contingent
strip purchases and final contingent holdings each clear
to one; node bond holdings clear to zero at every node,
so issuers and lenders are households inside the model.
Strip prices are at most dividend value at sequential
prices. No Arrow price, supplied transfer or supplied
allocation appears in this definition. -/
def seqEquilibrium (J : JointLeafEconomy I K D L G)
    (P : SeqPrices D L G K)
    (z : K -> TreeTuple D L G)
    (plans : I -> SeqPlan D L G K) : Prop :=
  (∀ k, z k ∈ treeTupleSet J.S k ∧
      (∀ tuple : TreeTuple D L G,
        tuple ∈ treeTupleSet J.S k ->
        seqSectorProfit P tuple ≤ seqSectorProfit P (z k)) ∧
      0 ≤ seqSectorProfit P (z k))
    ∧ (∀ i, seqFeasible J P z i (plans i)
        ∧ seqRootSpend P (plans i)
            = seqRootResources J P z i
        ∧ (∀ d, seqMidSpend P (plans i) d
            = seqMidResources J P z i (plans i) d)
        ∧ seqSolvent J P z i (plans i))
    ∧ (∀ i (plan' : SeqPlan D L G K),
        seqFeasible J P z i plan' ->
        J.E.U i (planLeafWithDividends
            (sectorOutMid z) (sectorOutLeaf z)
            (seqBundle plan'))
          ≤ J.E.U i (planLeafWithDividends
              (sectorOutMid z) (sectorOutLeaf z)
              (seqBundle (plans i))))
    ∧ (∀ g, (∑ i, (plans i).xRoot g) + ∑ k, (z k).2.2.1 g
        = ∑ i, J.E.omegaRoot i g)
    ∧ (∀ d g, (∑ i, (plans i).xMid d g)
          + ∑ k, (z k).2.2.2.1 d g
        = ∑ i, J.E.omegaMid i d g)
    ∧ (∀ d e g, (∑ i, (plans i).xLeaf d e g)
        = ∑ i, J.E.endowLeaf i d e g)
    ∧ (∀ k, (∑ i, (plans i).a0 k) = 1)
    ∧ (∀ d k, (∑ i, (plans i).a1 d k) = 1)
    ∧ (∀ d k, (∑ i, (plans i).c1 d k) = 1)
    ∧ (∀ d, (∑ i, (plans i).b d) = 0)
    ∧ (∀ k, P.q0 k
        ≤ seqDivValueRoot P (sectorOutMid z) k)
    ∧ ∀ d k, P.r1 d k
        ≤ seqDivValueMid P (sectorOutLeaf z) d k

/-- Solvency is derived, not supplied: nonnegative node
spending at positive spot goods prices and nonnegative
contingent strip prices, with the node budget, bounds
bond issuance by node endowment value plus resale
proceeds. -/
theorem seqFeasible_solvent
    (J : JointLeafEconomy I K D L G)
    (P : SeqPrices D L G K)
    (z : K -> TreeTuple D L G) (i : I)
    (plan : SeqPlan D L G K)
    (hfeas : seqFeasible J P z i plan) :
    seqSolvent J P z i plan := by
  intro d
  have hspend : 0 ≤ seqMidSpend P plan d := by
    unfold seqMidSpend
    refine add_nonneg (add_nonneg ?_ ?_) ?_
    · exact Finset.sum_nonneg fun g _ =>
        mul_nonneg (P.piMid_pos d g).le (hfeas.2.1 d g)
    · exact Finset.sum_nonneg fun e _ =>
        Finset.sum_nonneg fun g _ =>
          mul_nonneg (P.piLeaf_pos d e g).le
            (hfeas.2.2.1 d e g)
    · exact Finset.sum_nonneg fun k _ =>
        mul_nonneg (P.r1_nonneg d k) (hfeas.2.2.2.2.2.1 d k)
  have hbudget := hfeas.2.2.2.2.2.2.2 d
  unfold seqMidBudget seqMidResources at hbudget
  linarith

/-- Sequential budgets imply the present value budget at
sequential prices: weighting each node budget by the
bond price and adding the root budget, contingent strip
purchases and bond holdings cancel between the root and
node legs. -/
theorem seq_budgets_value_le
    (J : JointLeafEconomy I K D L G)
    (P : SeqPrices D L G K)
    (z : K -> TreeTuple D L G) (i : I)
    (plan : SeqPlan D L G K)
    (hroot : seqRootBudget J P z i plan)
    (hmid : ∀ d, seqMidBudget J P z i plan d) :
    seqBundleValue P plan ≤ seqWealth J P z i := by
  have hsum : (∑ d, P.rho d * seqMidSpend P plan d)
      ≤ ∑ d, P.rho d * seqMidResources J P z i plan d :=
    Finset.sum_le_sum fun d _ =>
      mul_le_mul_of_nonneg_left (hmid d) (P.rho_pos d).le
  unfold seqRootBudget seqRootSpend at hroot
  unfold seqBundleValue seqWealth
  simp only [seqMidSpend, seqMidResources] at hsum
  have hdist : ∀ d, P.rho d
        * (seqNodeEndowmentValue J P z i d
          + (∑ k, P.r1 d k * plan.a1 d k) + plan.b d)
      = P.rho d * seqNodeEndowmentValue J P z i d
        + P.rho d
          * ((∑ k, P.r1 d k * plan.a1 d k) + plan.b d) :=
    fun d => by ring
  simp only [hdist, Finset.sum_add_distrib] at hsum
  linarith

/-- A sequential plan with the node `d` components
replaced, root position and all other nodes unchanged. -/
def seqPlanAtNode (plan : SeqPlan D L G K) (d : D)
    (xMid : G -> ℝ) (xLeaf : L -> G -> ℝ)
    (c1 : K -> ℝ) : SeqPlan D L G K where
  xRoot := plan.xRoot
  xMid := Function.update plan.xMid d xMid
  xLeaf := Function.update plan.xLeaf d xLeaf
  a0 := plan.a0
  a1 := plan.a1
  c1 := Function.update plan.c1 d c1
  b := plan.b

/-- Node reoptimisation is derived from sequential
equilibrium optimality: holding the root position fixed,
no alternative intermediate goods, leaf goods and final
contingent holding feasible in the node `d` budget
improves utility. -/
theorem seqEquilibrium_node_reoptimisation
    (J : JointLeafEconomy I K D L G)
    (P : SeqPrices D L G K)
    (z : K -> TreeTuple D L G)
    (plans : I -> SeqPlan D L G K)
    (heq : seqEquilibrium J P z plans)
    (i : I) (d : D) (xMid : G -> ℝ)
    (xLeaf : L -> G -> ℝ) (c1 : K -> ℝ)
    (hxMid : ∀ g, 0 ≤ xMid g)
    (hxLeaf : ∀ e g, 0 ≤ xLeaf e g)
    (hc1 : ∀ k, 0 ≤ c1 k)
    (hbudget : seqMidBudget J P z i
      (seqPlanAtNode (plans i) d xMid xLeaf c1) d) :
    J.E.U i (planLeafWithDividends
        (sectorOutMid z) (sectorOutLeaf z)
        (seqBundle (seqPlanAtNode (plans i) d
          xMid xLeaf c1)))
      ≤ J.E.U i (planLeafWithDividends
          (sectorOutMid z) (sectorOutLeaf z)
          (seqBundle (plans i))) := by
  have hfeas := (heq.2.1 i).1
  refine heq.2.2.1 i _ ⟨hfeas.1, ?_, ?_, hfeas.2.2.2.1,
    hfeas.2.2.2.2.1, ?_, ?_, ?_⟩
  · intro d' g
    by_cases hd : d' = d
    · subst hd
      simpa [seqPlanAtNode] using hxMid g
    · simpa [seqPlanAtNode, Function.update, hd]
        using hfeas.2.1 d' g
  · intro d' e g
    by_cases hd : d' = d
    · subst hd
      simpa [seqPlanAtNode] using hxLeaf e g
    · simpa [seqPlanAtNode, Function.update, hd]
        using hfeas.2.2.1 d' e g
  · intro d' k
    by_cases hd : d' = d
    · subst hd
      simpa [seqPlanAtNode] using hc1 k
    · simpa [seqPlanAtNode, Function.update, hd]
        using hfeas.2.2.2.2.2.1 d' k
  · exact hfeas.2.2.2.2.2.2.1
  · intro d'
    by_cases hd : d' = d
    · subst hd
      exact hbudget
    · have h := hfeas.2.2.2.2.2.2.2 d'
      unfold seqMidBudget seqMidSpend seqMidResources
        at h ⊢
      unfold seqPlanAtNode
      simp only [Function.update, hd]
      exact h

/-- Bridge from Arrow prices to sequential prices, used
only in the existence proof and the NEGATIVE. The bond
price is the ratio of node to root normalisation
weights. The equilibrium definition itself has no Arrow
price argument. -/
def seqPricesOfArrow (p : CommodityLeaf G D L K -> ℝ)
    (hpRoot : ∀ g, 0 < p (Sum.inl g))
    (hpMid : ∀ d g, 0 < p (Sum.inr (Sum.inl (d, g))))
    (hpLeaf : ∀ d e g,
      0 < p (Sum.inr (Sum.inr (Sum.inl ((d, e), g)))))
    (hpStrip0 : ∀ k,
      0 ≤ p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))
    (hpStrip1 : ∀ d k,
      0 ≤ p (Sum.inr (Sum.inr
        (Sum.inr (Sum.inr (d, k)))))) :
    SeqPrices D L G K where
  piRoot := piRoot p
  piMid := piMid p
  piLeaf := piLeaf p
  q0 := spotQ0 p
  r1 := spotR1 p
  rho := fun d => lambdaMid p d / lambdaRoot p
  piRoot_pos :=
    (spot_normalised_consistent_of_pos p hpRoot hpMid
      hpLeaf).2.2.2.2.1
  piMid_pos :=
    (spot_normalised_consistent_of_pos p hpRoot hpMid
      hpLeaf).2.2.2.2.2.1
  piLeaf_pos :=
    (spot_normalised_consistent_of_pos p hpRoot hpMid
      hpLeaf).2.2.2.2.2.2
  q0_nonneg := fun k => by
    unfold spotQ0
    exact div_nonneg (hpStrip0 k)
      (lambdaRoot_pos p hpRoot).le
  r1_nonneg := fun d k => by
    unfold spotR1
    exact div_nonneg (hpStrip1 d k)
      (lambdaMid_pos p hpMid d).le
  rho_pos := fun d =>
    div_pos (lambdaMid_pos p hpMid d)
      (lambdaRoot_pos p hpRoot)
  piRoot_sum :=
    (spot_normalised_consistent_of_pos p hpRoot hpMid
      hpLeaf).2.2.1.1
  piMid_sum :=
    (spot_normalised_consistent_of_pos p hpRoot hpMid
      hpLeaf).2.2.1.2

/-- Bridge from an enlarged commodity bundle with root
contingent purchases and bond holdings to a sequential
plan, used only in the existence proof and the
NEGATIVE. -/
def seqPlanOfBundle (y : CommodityLeaf G D L K -> ℝ)
    (a1 : D -> K -> ℝ) (b : D -> ℝ) :
    SeqPlan D L G K where
  xRoot := fun g => y (Sum.inl g)
  xMid := fun d g => y (Sum.inr (Sum.inl (d, g)))
  xLeaf := fun d e g =>
    y (Sum.inr (Sum.inr (Sum.inl ((d, e), g))))
  a0 := fun k => y (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
  a1 := a1
  c1 := fun d k =>
    y (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k)))))
  b := b

theorem seqBundle_seqPlanOfBundle
    (y : CommodityLeaf G D L K -> ℝ)
    (a1 : D -> K -> ℝ) (b : D -> ℝ) :
    seqBundle (seqPlanOfBundle y a1 b) = y := by
  funext s
  cases s with
  | inl g => rfl
  | inr s =>
      cases s with
      | inl dg => obtain ⟨d, g⟩ := dg; rfl
      | inr s =>
          cases s with
          | inl deg =>
              obtain ⟨⟨d, e⟩, g⟩ := deg; rfl
          | inr s =>
              cases s with
              | inl k => rfl
              | inr dk => obtain ⟨d, k⟩ := dk; rfl

/-- Sector present value profit at sequential prices
built from Arrow prices is Arrow sector profit divided
by the root normalisation weight, so maximality and
nonnegativity transfer by positive scaling. -/
theorem seqSectorProfit_ofArrow
    (p : CommodityLeaf G D L K -> ℝ)
    (hpRoot : ∀ g, 0 < p (Sum.inl g))
    (hpMid : ∀ d g, 0 < p (Sum.inr (Sum.inl (d, g))))
    (hpLeaf : ∀ d e g,
      0 < p (Sum.inr (Sum.inr (Sum.inl ((d, e), g)))))
    (hpStrip0 : ∀ k,
      0 ≤ p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))
    (hpStrip1 : ∀ d k,
      0 ≤ p (Sum.inr (Sum.inr
        (Sum.inr (Sum.inr (d, k))))))
    (tuple : TreeTuple D L G) :
    seqSectorProfit
        (seqPricesOfArrow p hpRoot hpMid hpLeaf
          hpStrip0 hpStrip1) tuple
      = sectorProfit (rootPricesLeaf p) (midPricesLeaf p)
          (leafPrices p) tuple / lambdaRoot p := by
  have hlamR : 0 < lambdaRoot p := lambdaRoot_pos p hpRoot
  have hlamM : ∀ d, 0 < lambdaMid p d :=
    fun d => lambdaMid_pos p hpMid d
  have hmid : ∀ d g,
      (lambdaMid p d / lambdaRoot p)
          * (midPricesLeaf p d g / lambdaMid p d)
        = midPricesLeaf p d g / lambdaRoot p := by
    intro d g
    field_simp [hlamR.ne', (hlamM d).ne']
  have hleaf : ∀ d e g,
      (lambdaMid p d / lambdaRoot p)
          * (leafPrices p d e g / lambdaMid p d)
        = leafPrices p d e g / lambdaRoot p := by
    intro d e g
    field_simp [hlamR.ne', (hlamM d).ne']
  unfold seqSectorProfit sectorProfit seqPricesOfArrow
    piRoot piMid piLeaf
  simp only [sub_div, add_div, Finset.sum_div]
  refine congrArg₂ (· - ·)
    (congrArg₂ (· - ·)
      (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  · refine Finset.sum_congr rfl fun d _ => ?_
    exact Finset.sum_congr rfl fun g _ => by
      rw [hmid d g]; ring
  · refine Finset.sum_congr rfl fun d _ => ?_
    refine Finset.sum_congr rfl fun e _ => ?_
    exact Finset.sum_congr rfl fun g _ => by
      rw [hleaf d e g]; ring
  · exact Finset.sum_congr rfl fun g _ => by ring
  · refine Finset.sum_congr rfl fun d _ => ?_
    exact Finset.sum_congr rfl fun g _ => by
      rw [hmid d g]; ring

/-- R13 headline, PROVED as stated under
`jointLeafBoxLarge` and PARTIAL as a sequential market
and as a firm equilibrium. There exist sequential spot
prices, sector tuples and household sequential plans
forming a sequential market equilibrium in the
primitives of `seqEquilibrium`: normalised positive spot
goods prices and bond prices, sector present value
profit maximality, household sequential feasibility with
root and node budget equality, derived solvency and
optimality over every sequentially feasible plan, exact
clearing of root, intermediate and leaf goods, both
strips at root purchase and final holding, and node
bonds to zero at every node with household issuers and
lenders inside the model, and strip prices at most
dividend value. The proof composes
`jointLeaf_sequential_spot_equivalence` by name; the
statement supplies no Arrow price, transfer or
allocation. Sequential price formation, incomplete asset
span existence, dynamic programming recursion, sector
node cash budgets, leaf spot markets, strip equality
without interiority, and deriving box largeness or cap
slack remain OPEN as stated in the section header. -/
theorem jointLeaf_sequential_market_exists
    [DecidableEq L]
    (J : JointLeafEconomy I K D L G)
    (hM : jointLeafBoxLarge J) :
    ∃ (P : SeqPrices D L G K)
      (z : K -> TreeTuple D L G)
      (plans : I -> SeqPlan D L G K),
      seqEquilibrium J P z plans := by
  obtain ⟨p, z, y, a1, t, hp, hsector, hhouse,
    hprice_root, hprice_mid, hprice_leaf, _hdich0,
    _hdich1, _hstrip0_le, _hstrip1_le, _hexcess,
    hroot_clear, hmid_clear, hleaf_clear, hstrip0_clear,
    hstrip1_clear, _hagg_mid, _hagg_leaf, _hinvestment,
    _hspot, ha1, hroot_eq, hmid_eq, ht_sum, hoptimal,
    _hpartial0, _hpartial1, _heq0, _heq1, _hfin1, _hfin0,
    _hprofit, _hwealth, _hwealth_eq, _hresale0, _hresale1,
    _hzero0, _hzero1⟩ :=
    jointLeaf_sequential_spot_equivalence J hM
  have hpStrip0 : ∀ k,
      0 ≤ p (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))) :=
    fun k => hp.1 _
  have hpStrip1 : ∀ d k,
      0 ≤ p (Sum.inr (Sum.inr
        (Sum.inr (Sum.inr (d, k))))) :=
    fun d k => hp.1 _
  set P := seqPricesOfArrow p hprice_root hprice_mid
    hprice_leaf hpStrip0 hpStrip1 with hP
  set plans : I -> SeqPlan D L G K :=
    fun i => seqPlanOfBundle (y i) (a1 i) (t i) with hplans
  have hfeas : ∀ i, seqFeasible J P z i (plans i) := by
    intro i
    have hy := (hhouse i).2.1
    refine ⟨fun g => hy _, fun d g => hy _,
      fun d e g => hy _, fun k => hy _,
      fun d k => ha1.2.1 i d k, fun d k => hy _, ?_, ?_⟩
    · show seqRootSpend P (plans i)
          ≤ seqRootResources J P z i
      rw [show seqRootSpend P (plans i)
            = rootSpotSpend p (y i) (a1 i) (t i) from rfl,
        show seqRootResources J P z i
            = rootSpotResources J p z i from rfl,
        hroot_eq i]
    · intro d
      show seqMidSpend P (plans i) d
          ≤ seqMidResources J P z i (plans i) d
      rw [show seqMidSpend P (plans i) d
            = midSpotSpend p (y i) d from rfl,
        show seqMidResources J P z i (plans i) d
            = midSpotResources J p z i d (a1 i) (t i)
          from rfl,
        hmid_eq i d]
  refine ⟨P, z, plans, ?_, ?_, ?_, hroot_clear,
    hmid_clear, hleaf_clear, hstrip0_clear,
    fun d k => ha1.2.2 d k, hstrip1_clear, ht_sum,
    ?_, ?_⟩
  · intro k
    refine ⟨(hsector k).1, fun tuple htuple => ?_, ?_⟩
    · rw [seqSectorProfit_ofArrow p hprice_root
          hprice_mid hprice_leaf hpStrip0 hpStrip1 tuple,
        seqSectorProfit_ofArrow p hprice_root
          hprice_mid hprice_leaf hpStrip0 hpStrip1 (z k)]
      exact div_le_div_of_nonneg_right
        ((hsector k).2.1 tuple htuple)
        (lambdaRoot_pos p hprice_root).le
    · rw [seqSectorProfit_ofArrow p hprice_root
        hprice_mid hprice_leaf hpStrip0 hpStrip1 (z k)]
      exact div_nonneg (hsector k).2.2
        (lambdaRoot_pos p hprice_root).le
  · intro i
    refine ⟨hfeas i, ?_, ?_,
      seqFeasible_solvent J P z i (plans i) (hfeas i)⟩
    · rw [show seqRootSpend P (plans i)
            = rootSpotSpend p (y i) (a1 i) (t i) from rfl,
        show seqRootResources J P z i
            = rootSpotResources J p z i from rfl]
      exact hroot_eq i
    · intro d
      rw [show seqMidSpend P (plans i) d
            = midSpotSpend p (y i) d from rfl,
        show seqMidResources J P z i (plans i) d
            = midSpotResources J p z i d (a1 i) (t i)
          from rfl]
      exact hmid_eq i d
  · intro i plan' hplan'
    have hbundle_nonneg :
        ∀ s, 0 ≤ seqBundle plan' s := by
      intro s
      cases s with
      | inl g => exact hplan'.1 g
      | inr s =>
          cases s with
          | inl dg =>
              obtain ⟨d, g⟩ := dg
              exact hplan'.2.1 d g
          | inr s =>
              cases s with
              | inl deg =>
                  obtain ⟨⟨d, e⟩, g⟩ := deg
                  exact hplan'.2.2.1 d e g
              | inr s =>
                  cases s with
                  | inl k => exact hplan'.2.2.2.1 k
                  | inr dk =>
                      obtain ⟨d, k⟩ := dk
                      exact hplan'.2.2.2.2.2.1 d k
    have hroot' : rootSpotBudget J p z i
        (seqBundle plan') plan'.a1 plan'.b := by
      have h := hplan'.2.2.2.2.2.2.1
      unfold seqRootBudget seqRootSpend seqRootResources
        at h
      unfold rootSpotBudget rootSpotSpend rootSpotResources
      exact h
    have hmid' : ∀ d, midSpotBudget J p z i d
        (seqBundle plan') plan'.a1 plan'.b := by
      intro d
      have h := hplan'.2.2.2.2.2.2.2 d
      unfold seqMidBudget seqMidSpend seqMidResources
        seqNodeEndowmentValue at h
      unfold midSpotBudget midSpotSpend midSpotResources
      exact h
    have h := hoptimal i (seqBundle plan') plan'.a1
      plan'.b hbundle_nonneg hroot' hmid'
    exact h
  · intro k
    have h := _hpartial0 k (Classical.arbitrary I)
    exact h.2
  · intro d k
    have h := _hpartial1 d k (Classical.arbitrary I)
    exact h.2

/-- R13 witness, applying
`jointLeaf_sequential_market_exists` by name to
`jointLeafWitnessEconomy` with
`jointLeafWitness_boxLarge` and retaining the full
sequential equilibrium predicate at the witness economy,
with box bound `10`, initial holdings one half, and
aggregate root, intermediate and leaf endowments each
`2`, so retained exact clearing is clearing against `2`
after sector investment and retained bond clearing is
zero at every node. No unique price and no strip price
equality is asserted at the witness equilibrium. -/
theorem jointLeaf_sequential_market_witness :
    ∃ (P : SeqPrices Bool Bool Unit Unit)
      (z : Unit -> TreeTuple Bool Bool Unit)
      (plans : Fin 2 -> SeqPlan Bool Bool Unit Unit),
      seqEquilibrium jointLeafWitnessEconomy P z plans
        ∧ jointLeafWitnessEconomy.M = 10
        ∧ (∀ i k, leafWitnessEconomy.theta i k = 1 / 2)
        ∧ (∀ g, (∑ i,
            jointLeafWitnessEconomy.E.omegaRoot i g) = 2)
        ∧ (∀ d g, (∑ i,
            jointLeafWitnessEconomy.E.omegaMid i d g) = 2)
        ∧ ∀ d e g, (∑ i,
            jointLeafWitnessEconomy.E.endowLeaf i d e g)
            = 2 := by
  obtain ⟨P, z, plans, heq⟩ :=
    jointLeaf_sequential_market_exists
      jointLeafWitnessEconomy jointLeafWitness_boxLarge
  refine ⟨P, z, plans, heq, rfl, fun i k => rfl,
    fun g => ?_, fun d g => ?_, fun d e g => ?_⟩
  · norm_num [jointLeafWitnessEconomy, leafWitnessEconomy,
      witnessEconomy, Fin.sum_univ_two]
  · norm_num [jointLeafWitnessEconomy, leafWitnessEconomy,
      witnessEconomy, Fin.sum_univ_two]
  · norm_num [jointLeafWitnessEconomy, leafWitnessEconomy,
      Fin.sum_univ_two]

/-- NEGATIVE, the node bond market is load bearing. In
the same model corner example of R11 and R12, read in
the sequential primitives by composing
`sequential_spot_transfer_NEGATIVE` by name: constructed
bond holdings at the false node are `1` for household
zero and `-1` for household one and clear to zero, and
with bond holdings forced to zero, dropping exactly the
bond market, the false node spot budget of household
zero fails for every nonnegative contingent strip
purchase profile with aggregate purchase one at the
false node. Sequential existence therefore cannot be
stated with bond holdings suppressed; the issuer and
lender positions are part of the equilibrium. -/
theorem sequential_bond_market_NEGATIVE :
    (∀ i, MaximumTheorem.val cornerPrices (cornerAlloc i)
      = jointLeafWealth cornerJointEconomy cornerPrices
          cornerSector i)
    ∧ (∀ k, (∑ i, cornerAlloc i
          (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))) = 1)
    ∧ (∀ d k, (∑ i, cornerAlloc i
          (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k))))))
        = 1)
    ∧ nodeSpotTransfer cornerJointEconomy cornerPrices
        cornerSector (cornerAlloc 0) 0 false = 1
    ∧ nodeSpotTransfer cornerJointEconomy cornerPrices
        cornerSector (cornerAlloc 1) 1 false = -1
    ∧ (nodeSpotTransfer cornerJointEconomy cornerPrices
          cornerSector (cornerAlloc 0) 0 false
        + nodeSpotTransfer cornerJointEconomy cornerPrices
            cornerSector (cornerAlloc 1) 1 false = 0)
    ∧ ∀ a1 : Fin 2 -> Bool -> Unit -> ℝ,
        (∀ i d k, 0 ≤ a1 i d k) ->
        (∑ i, a1 i false ()) = 1 ->
        ¬ seqMidBudget cornerJointEconomy
            (seqPricesOfArrow cornerPrices
              (by norm_num [cornerPrices])
              (by norm_num [cornerPrices])
              (by norm_num [cornerPrices])
              (by norm_num [cornerPrices])
              (by norm_num [cornerPrices]))
            cornerSector 0
            (seqPlanOfBundle (cornerAlloc 0) (a1 0)
              (fun _ => 0)) false := by
  obtain ⟨hexhaust, _hoptimal, hstrip0_clear,
    hstrip1_clear, _hlamR, _hlamM, _hpiRoot, _hpiMid,
    _hpiLeaf, _hq0, _hr1, ht0, ht1, hfail⟩ :=
    sequential_spot_transfer_NEGATIVE
  refine ⟨hexhaust, hstrip0_clear, hstrip1_clear, ht0,
    ht1, by rw [ht0, ht1]; norm_num, ?_⟩
  intro a1 ha1 hagg hbudget
  exact hfail a1 ha1 hagg hbudget

/-! R13 closing limits. Proved in this round: sequential
spot price and plan primitives with no Arrow price
argument, root and node spot budgets with a traded node
bond whose issuers and lenders are households and whose
holdings clear to zero at every node, contingent strip
purchase at the root and resale against final holdings
at each node with both clearing to one, derived solvency
from feasibility, sequential budgets implying the present
value budget with bond and contingent purchase legs
cancelling, derived node reoptimisation, the equilibrium
predicate with sector present value profit maximality,
household optimality over every sequentially feasible
plan, budget equality and exact clearing of all goods
and strips, existence under `jointLeafBoxLarge` composing
`jointLeaf_sequential_spot_equivalence` by name, the
witness applying existence by name, and the bond market
NEGATIVE in the corner example. PARTIAL and OPEN:
sequential price formation dynamics, existence with an
incomplete asset span or tighter issuance limits or
default, dynamic programming recursion and information
structure beyond the finite tree, sector cash budgets at
any node and sequential sector choice, leaf node spot
markets, a per node root strip resale price, strip price
equality without interiority, a differentiable Euler
equation, and deriving box largeness, cap affordability
or cap slack at equilibrium prices. No quantity is paid
twice: goods and strips are paid once through spot
budgets and cancel in aggregate under exact clearing,
bond principal is paid once at the root and repaid once
at the node and cancels in aggregate under bond clearing,
output is paid in kind once, investment is deducted once
in spot resources and used once in goods clearing, and
net strip proceeds are paid once to initial owners
through wealth. -/

/-! ### Incomplete asset span sequential market (R14)

Status: PROVED as stated, PARTIAL as an incomplete asset
span sequential market. Full existence is OPEN and is not
claimed. This round states the incomplete span market
first and proves the strongest named remainder that the
existing base supports, with an exact counterexample
showing why the remainder cannot be strengthened by
dropping its named hypothesis.

Statement first. The traded assets are the root strip
`a0`, bought at the root at `q0`, and the contingent
strip purchases `a1 d`, bought at the root at
`rho d * r1 d` and resold or marked to market at node
`d` at `r1 d` against the final holding `c1 d`. There is
no node bond: a household plan `IncPlan` has no bond
holding field, so no household can issue or lend a claim
paying one unit of node spot purchasing power at a chosen
node. The only leg transferring root resources into node
`d` spot resources is contingent strip resale proceeds
`incNodeTransfer P plan d = ∑ k, P.r1 d k * plan.a1 d k`,
and `inc_node_transfer_nonneg` proves this leg is
nonnegative whenever purchases are nonnegative, because
`a1` itself is constrained nonnegative. A negative node
transfer, borrowing against node resources beyond selling
the initial contingent holding, is therefore outside the
span of the traded assets as constrained here. Prices are
the `SeqPrices` of R13, reused by name: `rho d` remains
the root price of contingent strip resale value and the
sector present value weight, but with no bond field it is
not the price of a traded bond, and no bond clearing
conjunct appears in `incEquilibrium`.

Quantifier order in the headline. Prices, sector tuples
and household plans are existential, in that order, and
no price, holding, transfer or allocation is supplied.
The hypotheses are the primitives of `JointLeafEconomy`,
`jointLeafBoxLarge`, and the named economy property
`incZeroBondEconomy J`: every complete span sequential
equilibrium of R13 at `J` has zero bond holdings for
every household at every node. That property is a
hypothesis on the economy, stated before any equilibrium
is chosen; it is not derived from the primitives in
general, and deriving it, or proving existence without
it, is OPEN. The NEGATIVE below shows the hypothesis
cannot simply be dropped at the corner allocation: there
the constructed bond holdings are `1` and `-1` at the
false node and the incomplete span node budget of
household zero fails for every admissible contingent
purchase profile.

Audit caveats, worst first. First, unconditional
incomplete span existence is OPEN: the headline is
conditional on `incZeroBondEconomy`, and no proof is
given that this property holds for a general economy
with two or more households, nor that an incomplete span
equilibrium exists when it fails. Second, the witness is
a single household economy, where bond clearing forces
the one bond holding to zero; it applies the headline by
name and retains the full equilibrium predicate, but it
is hollow as evidence for multi household incomplete
span existence and is labelled as such. Third, the
sector remains root timed and maximises present value
profit at the `rho` weights; with no traded bond those
weights are a valuation supplied in the price structure,
not a market price discovered by bond trade, and there
is still no sector cash budget at any node. Fourth,
households choose contingent plans under one optimality
quantifier with derived node reoptimisation, not a
dynamic programming recursion, and there is no sequential
price formation. Fifth, strip prices are at most dividend
value, with equality only under the named interiority
conditions of R10 and R12. Sixth, `jointLeafBoxLarge`,
cap affordability inside `JointLeafEconomy` and sector
cap slack at equilibrium prices are not derived.

Overlap audit, exact names reused. The headline composes
`jointLeaf_sequential_market_exists` by name and then
`incEquilibrium_of_seqEquilibrium`, which is proved here
from the R13 predicate `seqEquilibrium` by name.
`incFeasible_solvent` composes `seqFeasible_solvent` by
name through the zero bond embedding `incPlanToSeq`, and
`inc_budgets_value_le` composes `seq_budgets_value_le` by
name the same way. The converse gap theorem
`seqEquilibrium_of_incEquilibrium_of_bond_optimal` shows
bond deviation optimality is exactly the conjunct an
incomplete span equilibrium lacks relative to R13. The
NEGATIVE composes `sequential_bond_market_NEGATIVE` by
name. The witness economy reuses `jointWitnessTech` by
name. The incomplete span primitives `IncPlan`,
`incRootBudget`, `incMidBudget`, `incFeasible` and
`incEquilibrium` are new definitions with no bond field,
not renames of the R13 definitions.

Leak table, R14.
* Root goods, root strip and contingent strip purchases
  at the root: PAID by buyers to selling households
  through the root spot budget at `piRoot`, `q0` and
  `rho d * r1 d`; aggregate net purchases CANCELS under
  exact clearing with initial holdings summing to one.
* Node bond principal and repayment: NOWHERE, by
  construction; there is no bond field, no issuer and no
  lender, and the negative node transfer leg that a bond
  would finance is exactly the missing span direction in
  the NEGATIVE.
* Contingent strip resale at node `d`: PAID by the final
  holder to the root purchaser in the node spot budget
  at `r1 d`; aggregate root purchases and final holdings
  each clear to one, so the resale leg CANCELS in
  aggregate, and the leg into any one household node
  budget is nonnegative by `inc_node_transfer_nonneg`.
* Intermediate and leaf output: PAID in kind once to
  strip holders through the consumption plan; output
  buyer as a cash counterparty of the sector is NOWHERE.
* Investment: PAID once as the theta deduction from
  initial owner endowments in spot resources and used
  once in goods clearing; investment supplier as a cash
  counterparty is NOWHERE.
* Sector profit: net strip proceeds PAID to initial
  owners in proportion to `theta` through wealth in the
  R12 accounting composed through R13; sector retained
  cash, sector node budgets and profit receiver as a
  cash payment are NOWHERE.
* Issuance proceeds of new strips, a traded bond price,
  leaf spot price formation and sequential price
  formation dynamics: NOWHERE, and none is claimed.

Witness and NEGATIVE. `jointLeaf_incomplete_span_witness`
applies the headline by name to the single household
economy `incJointWitnessEconomy`, where
`incZeroBondEconomy_of_subsingleton` derives the named
hypothesis from bond clearing, and retains the full
incomplete span equilibrium predicate with box bound
`10`, initial holding one and aggregate root,
intermediate and leaf endowments `2`, `2` and `1`. The
NEGATIVE is the same model corner example of R11, R12
and R13 read in the incomplete span primitives: dropping
exactly the bond market, the false node budget of
household zero fails for every nonnegative contingent
purchase profile with aggregate purchase one. -/

/-- An incomplete span household plan: root goods,
intermediate goods at every node, leaf goods below every
node, root strip holding, contingent strip purchases at
the root and final contingent holdings after resale at
each node. There is no bond holding field. -/
structure IncPlan (D L G K : Type*) where
  xRoot : G -> ℝ
  xMid : D -> G -> ℝ
  xLeaf : D -> L -> G -> ℝ
  a0 : K -> ℝ
  a1 : D -> K -> ℝ
  c1 : D -> K -> ℝ

/-- Embedding of an incomplete span plan into a complete
span sequential plan with zero bond holdings, used only
to compose R13 results by name. -/
def incPlanToSeq (plan : IncPlan D L G K) :
    SeqPlan D L G K where
  xRoot := plan.xRoot
  xMid := plan.xMid
  xLeaf := plan.xLeaf
  a0 := plan.a0
  a1 := plan.a1
  c1 := plan.c1
  b := fun _ => 0

/-- Dropping the bond holding of a complete span
sequential plan. -/
def incPlanOfSeq (plan : SeqPlan D L G K) :
    IncPlan D L G K where
  xRoot := plan.xRoot
  xMid := plan.xMid
  xLeaf := plan.xLeaf
  a0 := plan.a0
  a1 := plan.a1
  c1 := plan.c1

/-- Root spot spending of an incomplete span plan: root
goods, root strip and contingent strip purchases. No
bond purchase leg appears. -/
def incRootSpend (P : SeqPrices D L G K)
    (plan : IncPlan D L G K) : ℝ :=
  (∑ g, P.piRoot g * plan.xRoot g)
    + (∑ k, P.q0 k * plan.a0 k)
    + ∑ d, P.rho d * ∑ k, P.r1 d k * plan.a1 d k

/-- Node `d` spot spending of an incomplete span plan:
intermediate goods, leaf goods below `d` traded forward
at `d`, and the final contingent holding after resale. -/
def incMidSpend (P : SeqPrices D L G K)
    (plan : IncPlan D L G K) (d : D) : ℝ :=
  (∑ g, P.piMid d g * plan.xMid d g)
    + (∑ e, ∑ g, P.piLeaf d e g * plan.xLeaf d e g)
    + ∑ k, P.r1 d k * plan.c1 d k

/-- The only leg transferring root resources into node
`d` spot resources in the incomplete span market:
contingent strip resale proceeds at node `d`. -/
def incNodeTransfer (P : SeqPrices D L G K)
    (plan : IncPlan D L G K) (d : D) : ℝ :=
  ∑ k, P.r1 d k * plan.a1 d k

/-- Node `d` spot resources of an incomplete span plan:
node endowment value plus contingent strip resale
proceeds. No bond repayment leg appears. -/
def incMidResources (J : JointLeafEconomy I K D L G)
    (P : SeqPrices D L G K)
    (z : K -> TreeTuple D L G) (i : I)
    (plan : IncPlan D L G K) (d : D) : ℝ :=
  seqNodeEndowmentValue J P z i d
    + incNodeTransfer P plan d

/-- Root spot budget of an incomplete span plan, against
the same root spot resources as R13. -/
def incRootBudget (J : JointLeafEconomy I K D L G)
    (P : SeqPrices D L G K)
    (z : K -> TreeTuple D L G) (i : I)
    (plan : IncPlan D L G K) : Prop :=
  incRootSpend P plan ≤ seqRootResources J P z i

/-- Intermediate node spot budget of an incomplete span
plan. -/
def incMidBudget (J : JointLeafEconomy I K D L G)
    (P : SeqPrices D L G K)
    (z : K -> TreeTuple D L G) (i : I)
    (plan : IncPlan D L G K) (d : D) : Prop :=
  incMidSpend P plan d ≤ incMidResources J P z i plan d

/-- Incomplete span feasibility: nonnegative goods and
strip holdings at every node, the root spot budget and
every node spot budget. -/
def incFeasible (J : JointLeafEconomy I K D L G)
    (P : SeqPrices D L G K)
    (z : K -> TreeTuple D L G) (i : I)
    (plan : IncPlan D L G K) : Prop :=
  (∀ g, 0 ≤ plan.xRoot g)
    ∧ (∀ d g, 0 ≤ plan.xMid d g)
    ∧ (∀ d e g, 0 ≤ plan.xLeaf d e g)
    ∧ (∀ k, 0 ≤ plan.a0 k)
    ∧ (∀ d k, 0 ≤ plan.a1 d k)
    ∧ (∀ d k, 0 ≤ plan.c1 d k)
    ∧ incRootBudget J P z i plan
    ∧ ∀ d, incMidBudget J P z i plan d

/-- Derived solvency in the incomplete span market: node
endowment value plus resale proceeds is nonnegative at
every node, since node spending is nonnegative. -/
def incSolvent (J : JointLeafEconomy I K D L G)
    (P : SeqPrices D L G K)
    (z : K -> TreeTuple D L G) (i : I)
    (plan : IncPlan D L G K) : Prop :=
  ∀ d, 0 ≤ seqNodeEndowmentValue J P z i d
    + incNodeTransfer P plan d

/-- The enlarged commodity bundle of an incomplete span
plan, through the zero bond embedding. -/
def incBundle (plan : IncPlan D L G K) :
    CommodityLeaf G D L K -> ℝ :=
  seqBundle (incPlanToSeq plan)

/-- Incomplete span sequential market equilibrium, stated
in the incomplete span primitives. Sector tuples are
feasible, maximise present value profit at the sequential
prices and earn nonnegative profit. Every household plan
is feasible with root and node budget equality and
derived solvency, and is optimal over every feasible
incomplete span plan at the same prices. Root goods,
intermediate goods and leaf goods clear exactly; root
strip holdings, contingent strip purchases and final
contingent holdings each clear to one. There is no bond
holding and no bond clearing conjunct. Strip prices are
at most dividend value at sequential prices. -/
def incEquilibrium (J : JointLeafEconomy I K D L G)
    (P : SeqPrices D L G K)
    (z : K -> TreeTuple D L G)
    (plans : I -> IncPlan D L G K) : Prop :=
  (∀ k, z k ∈ treeTupleSet J.S k ∧
      (∀ tuple : TreeTuple D L G,
        tuple ∈ treeTupleSet J.S k ->
        seqSectorProfit P tuple ≤ seqSectorProfit P (z k)) ∧
      0 ≤ seqSectorProfit P (z k))
    ∧ (∀ i, incFeasible J P z i (plans i)
        ∧ incRootSpend P (plans i)
            = seqRootResources J P z i
        ∧ (∀ d, incMidSpend P (plans i) d
            = incMidResources J P z i (plans i) d)
        ∧ incSolvent J P z i (plans i))
    ∧ (∀ i (plan' : IncPlan D L G K),
        incFeasible J P z i plan' ->
        J.E.U i (planLeafWithDividends
            (sectorOutMid z) (sectorOutLeaf z)
            (incBundle plan'))
          ≤ J.E.U i (planLeafWithDividends
              (sectorOutMid z) (sectorOutLeaf z)
              (incBundle (plans i))))
    ∧ (∀ g, (∑ i, (plans i).xRoot g) + ∑ k, (z k).2.2.1 g
        = ∑ i, J.E.omegaRoot i g)
    ∧ (∀ d g, (∑ i, (plans i).xMid d g)
          + ∑ k, (z k).2.2.2.1 d g
        = ∑ i, J.E.omegaMid i d g)
    ∧ (∀ d e g, (∑ i, (plans i).xLeaf d e g)
        = ∑ i, J.E.endowLeaf i d e g)
    ∧ (∀ k, (∑ i, (plans i).a0 k) = 1)
    ∧ (∀ d k, (∑ i, (plans i).a1 d k) = 1)
    ∧ (∀ d k, (∑ i, (plans i).c1 d k) = 1)
    ∧ (∀ k, P.q0 k
        ≤ seqDivValueRoot P (sectorOutMid z) k)
    ∧ ∀ d k, P.r1 d k
        ≤ seqDivValueMid P (sectorOutLeaf z) d k

/-- The named economy property in the headline: every
complete span sequential equilibrium of R13 at `J` has
zero bond holdings for every household at every node.
This is a hypothesis on the economy, not derived from
the primitives in general. -/
def incZeroBondEconomy (J : JointLeafEconomy I K D L G) :
    Prop :=
  ∀ (P : SeqPrices D L G K) (z : K -> TreeTuple D L G)
    (plans : I -> SeqPlan D L G K),
    seqEquilibrium J P z plans ->
    ∀ i d, (plans i).b d = 0

theorem incRootSpend_eq (P : SeqPrices D L G K)
    (plan : IncPlan D L G K) :
    incRootSpend P plan
      = seqRootSpend P (incPlanToSeq plan) := by
  simp [incRootSpend, seqRootSpend, incPlanToSeq]

theorem incMidSpend_eq (P : SeqPrices D L G K)
    (plan : IncPlan D L G K) (d : D) :
    incMidSpend P plan d
      = seqMidSpend P (incPlanToSeq plan) d := rfl

theorem incMidResources_eq (J : JointLeafEconomy I K D L G)
    (P : SeqPrices D L G K)
    (z : K -> TreeTuple D L G) (i : I)
    (plan : IncPlan D L G K) (d : D) :
    incMidResources J P z i plan d
      = seqMidResources J P z i (incPlanToSeq plan) d := by
  simp [incMidResources, incNodeTransfer, seqMidResources,
    incPlanToSeq]

/-- Incomplete span feasibility is exactly complete span
feasibility of the zero bond embedding. -/
theorem incFeasible_iff_seqFeasible
    (J : JointLeafEconomy I K D L G)
    (P : SeqPrices D L G K)
    (z : K -> TreeTuple D L G) (i : I)
    (plan : IncPlan D L G K) :
    incFeasible J P z i plan
      ↔ seqFeasible J P z i (incPlanToSeq plan) := by
  unfold incFeasible seqFeasible incRootBudget
    incMidBudget seqRootBudget seqMidBudget
  rw [incRootSpend_eq]
  simp only [incMidSpend_eq, incMidResources_eq,
    incPlanToSeq]

/-- Solvency is derived, not supplied, composing
`seqFeasible_solvent` by name through the zero bond
embedding. -/
theorem incFeasible_solvent
    (J : JointLeafEconomy I K D L G)
    (P : SeqPrices D L G K)
    (z : K -> TreeTuple D L G) (i : I)
    (plan : IncPlan D L G K)
    (hfeas : incFeasible J P z i plan) :
    incSolvent J P z i plan := by
  intro d
  have h := seqFeasible_solvent J P z i (incPlanToSeq plan)
    ((incFeasible_iff_seqFeasible J P z i plan).mp hfeas) d
  simp only [incPlanToSeq] at h
  unfold incNodeTransfer
  linarith

/-- Incomplete span budgets imply the present value
budget at sequential prices, composing
`seq_budgets_value_le` by name through the zero bond
embedding. -/
theorem inc_budgets_value_le
    (J : JointLeafEconomy I K D L G)
    (P : SeqPrices D L G K)
    (z : K -> TreeTuple D L G) (i : I)
    (plan : IncPlan D L G K)
    (hroot : incRootBudget J P z i plan)
    (hmid : ∀ d, incMidBudget J P z i plan d) :
    seqBundleValue P (incPlanToSeq plan)
      ≤ seqWealth J P z i := by
  refine seq_budgets_value_le J P z i (incPlanToSeq plan)
    ?_ ?_
  · unfold seqRootBudget
    rw [← incRootSpend_eq]
    exact hroot
  · intro d
    unfold seqMidBudget
    rw [← incMidSpend_eq, ← incMidResources_eq]
    exact hmid d

/-- The span sign limit: the only leg transferring root
resources into node `d` spot resources is contingent
strip resale proceeds, it is exactly the excess of node
resources over node endowment value, and it is
nonnegative whenever contingent purchases are
nonnegative. A negative node transfer is outside the
span of the traded assets as constrained here. -/
theorem inc_node_transfer_nonneg
    (J : JointLeafEconomy I K D L G)
    (P : SeqPrices D L G K)
    (z : K -> TreeTuple D L G) (i : I)
    (plan : IncPlan D L G K) (d : D)
    (ha1 : ∀ k, 0 ≤ plan.a1 d k) :
    incMidResources J P z i plan d
        - seqNodeEndowmentValue J P z i d
      = incNodeTransfer P plan d
    ∧ 0 ≤ incNodeTransfer P plan d := by
  refine ⟨by simp [incMidResources], ?_⟩
  unfold incNodeTransfer
  exact Finset.sum_nonneg fun k _ =>
    mul_nonneg (P.r1_nonneg d k) (ha1 k)

/-- An incomplete span plan with the node `d` components
replaced, root position and all other nodes unchanged. -/
def incPlanAtNode (plan : IncPlan D L G K) (d : D)
    (xMid : G -> ℝ) (xLeaf : L -> G -> ℝ)
    (c1 : K -> ℝ) : IncPlan D L G K where
  xRoot := plan.xRoot
  xMid := Function.update plan.xMid d xMid
  xLeaf := Function.update plan.xLeaf d xLeaf
  a0 := plan.a0
  a1 := plan.a1
  c1 := Function.update plan.c1 d c1

/-- Node reoptimisation is derived from incomplete span
equilibrium optimality: holding the root position fixed,
no alternative intermediate goods, leaf goods and final
contingent holding feasible in the node `d` budget
improves utility. -/
theorem incEquilibrium_node_reoptimisation
    (J : JointLeafEconomy I K D L G)
    (P : SeqPrices D L G K)
    (z : K -> TreeTuple D L G)
    (plans : I -> IncPlan D L G K)
    (heq : incEquilibrium J P z plans)
    (i : I) (d : D) (xMid : G -> ℝ)
    (xLeaf : L -> G -> ℝ) (c1 : K -> ℝ)
    (hxMid : ∀ g, 0 ≤ xMid g)
    (hxLeaf : ∀ e g, 0 ≤ xLeaf e g)
    (hc1 : ∀ k, 0 ≤ c1 k)
    (hbudget : incMidBudget J P z i
      (incPlanAtNode (plans i) d xMid xLeaf c1) d) :
    J.E.U i (planLeafWithDividends
        (sectorOutMid z) (sectorOutLeaf z)
        (incBundle (incPlanAtNode (plans i) d
          xMid xLeaf c1)))
      ≤ J.E.U i (planLeafWithDividends
          (sectorOutMid z) (sectorOutLeaf z)
          (incBundle (plans i))) := by
  have hfeas := (heq.2.1 i).1
  refine heq.2.2.1 i _ ⟨hfeas.1, ?_, ?_, hfeas.2.2.2.1,
    hfeas.2.2.2.2.1, ?_, ?_, ?_⟩
  · intro d' g
    by_cases hd : d' = d
    · subst hd
      simpa [incPlanAtNode] using hxMid g
    · simpa [incPlanAtNode, Function.update, hd]
        using hfeas.2.1 d' g
  · intro d' e g
    by_cases hd : d' = d
    · subst hd
      simpa [incPlanAtNode] using hxLeaf e g
    · simpa [incPlanAtNode, Function.update, hd]
        using hfeas.2.2.1 d' e g
  · intro d' k
    by_cases hd : d' = d
    · subst hd
      simpa [incPlanAtNode] using hc1 k
    · simpa [incPlanAtNode, Function.update, hd]
        using hfeas.2.2.2.2.2.1 d' k
  · exact hfeas.2.2.2.2.2.2.1
  · intro d'
    by_cases hd : d' = d
    · subst hd
      exact hbudget
    · have h := hfeas.2.2.2.2.2.2.2 d'
      unfold incMidBudget incMidSpend incMidResources
        incNodeTransfer at h ⊢
      unfold incPlanAtNode
      simp only [Function.update, hd]
      exact h

/-- A complete span sequential equilibrium with zero bond
holdings is an incomplete span equilibrium at the same
prices and sector tuples, dropping the bond field. -/
theorem incEquilibrium_of_seqEquilibrium
    (J : JointLeafEconomy I K D L G)
    (P : SeqPrices D L G K)
    (z : K -> TreeTuple D L G)
    (plans : I -> SeqPlan D L G K)
    (heq : seqEquilibrium J P z plans)
    (hb : ∀ i d, (plans i).b d = 0) :
    incEquilibrium J P z (fun i => incPlanOfSeq (plans i)) := by
  obtain ⟨hsector, hhouse, hopt, hroot_clear, hmid_clear,
    hleaf_clear, hstrip0_clear, ha1_clear, hc1_clear,
    _hbond_clear, hstrip0_le, hstrip1_le⟩ := heq
  have hroot_spend : ∀ i,
      incRootSpend P (incPlanOfSeq (plans i))
        = seqRootSpend P (plans i) := by
    intro i
    simp [incRootSpend, seqRootSpend, incPlanOfSeq, hb i]
  have hmid_spend : ∀ i d,
      incMidSpend P (incPlanOfSeq (plans i)) d
        = seqMidSpend P (plans i) d := fun i d => rfl
  have hmid_res : ∀ i d,
      incMidResources J P z i (incPlanOfSeq (plans i)) d
        = seqMidResources J P z i (plans i) d := by
    intro i d
    simp [incMidResources, incNodeTransfer, seqMidResources,
      incPlanOfSeq, hb i d]
  refine ⟨hsector, ?_, ?_, hroot_clear, hmid_clear,
    hleaf_clear, hstrip0_clear, ha1_clear, hc1_clear,
    hstrip0_le, hstrip1_le⟩
  · intro i
    have hfeas := (hhouse i).1
    refine ⟨⟨hfeas.1, hfeas.2.1, hfeas.2.2.1,
      hfeas.2.2.2.1, hfeas.2.2.2.2.1, hfeas.2.2.2.2.2.1,
      ?_, ?_⟩, ?_, ?_, ?_⟩
    · unfold incRootBudget
      rw [hroot_spend i]
      exact hfeas.2.2.2.2.2.2.1
    · intro d
      unfold incMidBudget
      rw [hmid_spend i d, hmid_res i d]
      exact hfeas.2.2.2.2.2.2.2 d
    · rw [hroot_spend i]
      exact (hhouse i).2.1
    · intro d
      rw [hmid_spend i d, hmid_res i d]
      exact (hhouse i).2.2.1 d
    · intro d
      have h := (hhouse i).2.2.2 d
      simp only [hb i d] at h
      unfold incNodeTransfer
      simp only [incPlanOfSeq]
      linarith
  · intro i plan' hplan'
    have h := hopt i (incPlanToSeq plan')
      ((incFeasible_iff_seqFeasible J P z i plan').mp hplan')
    exact h

/-- The exact gap to R13: an incomplete span equilibrium
whose plans are also optimal over every complete span
feasible plan, bond deviations included, is a complete
span sequential equilibrium at the same prices and sector
tuples with zero bond holdings. Bond deviation optimality
is the only conjunct the incomplete span predicate
lacks. -/
theorem seqEquilibrium_of_incEquilibrium_of_bond_optimal
    (J : JointLeafEconomy I K D L G)
    (P : SeqPrices D L G K)
    (z : K -> TreeTuple D L G)
    (plans : I -> IncPlan D L G K)
    (heq : incEquilibrium J P z plans)
    (hopt : ∀ i (plan' : SeqPlan D L G K),
      seqFeasible J P z i plan' ->
      J.E.U i (planLeafWithDividends
          (sectorOutMid z) (sectorOutLeaf z)
          (seqBundle plan'))
        ≤ J.E.U i (planLeafWithDividends
            (sectorOutMid z) (sectorOutLeaf z)
            (seqBundle (incPlanToSeq (plans i))))) :
    seqEquilibrium J P z
      (fun i => incPlanToSeq (plans i)) := by
  obtain ⟨hsector, hhouse, _hopt_inc, hroot_clear,
    hmid_clear, hleaf_clear, hstrip0_clear, ha1_clear,
    hc1_clear, hstrip0_le, hstrip1_le⟩ := heq
  refine ⟨hsector, ?_, hopt, hroot_clear, hmid_clear,
    hleaf_clear, hstrip0_clear, ha1_clear, hc1_clear, ?_,
    hstrip0_le, hstrip1_le⟩
  · intro i
    have hfeas : seqFeasible J P z i
        (incPlanToSeq (plans i)) :=
      (incFeasible_iff_seqFeasible J P z i (plans i)).mp
        (hhouse i).1
    refine ⟨hfeas, ?_, ?_,
      seqFeasible_solvent J P z i (incPlanToSeq (plans i))
        hfeas⟩
    · rw [← incRootSpend_eq]
      exact (hhouse i).2.1
    · intro d
      rw [← incMidSpend_eq, ← incMidResources_eq]
      exact (hhouse i).2.2.1 d
  · intro d
    simp [incPlanToSeq]

/-- With a single household, bond clearing forces the one
bond holding to zero at every node, so the named economy
property holds. This is the only derivation of the
property proved here; the multi household case is OPEN. -/
theorem incZeroBondEconomy_of_subsingleton [Subsingleton I]
    (J : JointLeafEconomy I K D L G) :
    incZeroBondEconomy J := by
  intro P z plans heq i d
  have hclear := heq.2.2.2.2.2.2.2.2.2.1 d
  have hsum : (∑ j, (plans j).b d) = (plans i).b d :=
    Fintype.sum_subsingleton _ i
  rw [hsum] at hclear
  exact hclear

/-- R14 headline, PROVED as stated under
`jointLeafBoxLarge` and `incZeroBondEconomy` and PARTIAL
as an incomplete asset span sequential market. There
exist sequential spot prices, sector tuples and household
incomplete span plans forming an incomplete span
equilibrium in the primitives of `incEquilibrium`: sector
present value profit maximality, household feasibility
with root and node budget equality, derived solvency and
optimality over every feasible incomplete span plan, exact
clearing of root, intermediate and leaf goods and of both
strips at purchase and final holding, and strip prices at
most dividend value, with no bond holding, no bond
clearing and no negative node transfer available. The
proof composes `jointLeaf_sequential_market_exists` by
name and drops the bond field, which the named hypothesis
forces to zero. Unconditional incomplete span existence,
deriving `incZeroBondEconomy` for a general multi
household economy, sequential price formation, dynamic
programming recursion, sector node cash budgets, leaf spot
markets, strip equality without interiority, and deriving
box largeness or cap slack remain OPEN as stated in the
section header. -/
theorem jointLeaf_incomplete_span_conditional_exists
    [DecidableEq L]
    (J : JointLeafEconomy I K D L G)
    (hM : jointLeafBoxLarge J)
    (hzero : incZeroBondEconomy J) :
    ∃ (P : SeqPrices D L G K)
      (z : K -> TreeTuple D L G)
      (plans : I -> IncPlan D L G K),
      incEquilibrium J P z plans := by
  obtain ⟨P, z, plans, heq⟩ :=
    jointLeaf_sequential_market_exists J hM
  exact ⟨P, z, fun i => incPlanOfSeq (plans i),
    incEquilibrium_of_seqEquilibrium J P z plans heq
      (hzero P z plans heq)⟩

/-- Single household witness economy for the incomplete
span round: unit weights on every consumption coordinate,
root and intermediate endowments two, leaf endowment one,
initial holding one, constant unit stocks and dividends.
Bond clearing forces the one bond holding to zero here,
so this witness is hollow for multi household incomplete
span existence and is labelled as such. -/
def incWitnessEconomy : TreeEconomy (Fin 1) Unit Bool Bool Unit where
  U := fun _ c =>
    c (Sum.inl ()) ()
      + c (Sum.inr (Sum.inl false)) ()
      + c (Sum.inr (Sum.inl true)) ()
      + c (Sum.inr (Sum.inr (false, false))) ()
      + c (Sum.inr (Sum.inr (false, true))) ()
      + c (Sum.inr (Sum.inr (true, false))) ()
      + c (Sum.inr (Sum.inr (true, true))) ()
  U_cont := by
    intro i
    continuity
  U_concave := by
    intro i
    refine ⟨convex_univ, ?_⟩
    intro c _ c' _ a b _ _ _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    apply le_of_eq
    ring
  U_mono := by
    intro i c c' hle hlt
    obtain ⟨n, g, hn⟩ := hlt
    have hroot := hle (Sum.inl ()) ()
    have hmidF := hle (Sum.inr (Sum.inl false)) ()
    have hmidT := hle (Sum.inr (Sum.inl true)) ()
    have hleafFF := hle (Sum.inr (Sum.inr (false, false))) ()
    have hleafFT := hle (Sum.inr (Sum.inr (false, true))) ()
    have hleafTF := hle (Sum.inr (Sum.inr (true, false))) ()
    have hleafTT := hle (Sum.inr (Sum.inr (true, true))) ()
    have hstrict : c (Sum.inl ()) () < c' (Sum.inl ()) ()
        ∨ c (Sum.inr (Sum.inl false)) ()
            < c' (Sum.inr (Sum.inl false)) ()
        ∨ c (Sum.inr (Sum.inl true)) ()
            < c' (Sum.inr (Sum.inl true)) ()
        ∨ c (Sum.inr (Sum.inr (false, false))) ()
            < c' (Sum.inr (Sum.inr (false, false))) ()
        ∨ c (Sum.inr (Sum.inr (false, true))) ()
            < c' (Sum.inr (Sum.inr (false, true))) ()
        ∨ c (Sum.inr (Sum.inr (true, false))) ()
            < c' (Sum.inr (Sum.inr (true, false))) ()
        ∨ c (Sum.inr (Sum.inr (true, true))) ()
            < c' (Sum.inr (Sum.inr (true, true))) () := by
      cases g
      cases n with
      | inl u =>
          cases u
          exact Or.inl hn
      | inr n =>
          cases n with
          | inl d =>
              cases d with
              | false => exact Or.inr (Or.inl hn)
              | true => exact Or.inr (Or.inr (Or.inl hn))
          | inr de =>
              obtain ⟨d, e⟩ := de
              cases d with
              | false =>
                  cases e with
                  | false =>
                      exact Or.inr (Or.inr (Or.inr (Or.inl hn)))
                  | true =>
                      exact Or.inr (Or.inr (Or.inr
                        (Or.inr (Or.inl hn))))
              | true =>
                  cases e with
                  | false =>
                      exact Or.inr (Or.inr (Or.inr
                        (Or.inr (Or.inr (Or.inl hn)))))
                  | true =>
                      exact Or.inr (Or.inr (Or.inr
                        (Or.inr (Or.inr (Or.inr hn)))))
    rcases hstrict with hs | hs | hs | hs | hs | hs | hs <;>
      linarith
  omegaRoot := fun _ _ => 2
  omegaRoot_pos := fun _ _ => by norm_num
  omegaMid := fun _ _ _ => 2
  omegaMid_pos := fun _ _ _ => by norm_num
  endowLeaf := fun _ _ _ _ => 1
  endowLeaf_nonneg := fun _ _ _ _ => zero_le_one
  theta := fun _ _ => 1
  theta_pos := fun _ _ => one_pos
  theta_sum := by
    intro k
    simp
  Δ := fun _ s => s
  stockRoot := fun _ _ => 1
  stockRoot_nonneg := fun _ _ => zero_le_one
  stockMid := fun _ _ _ => 1
  stockMid_nonneg := fun _ _ _ => zero_le_one
  stockLeaf := fun _ _ _ _ => 1
  stockLeaf_nonneg := fun _ _ _ _ => zero_le_one
  F := fun _ _ _ => 1
  F_nonneg := fun _ _ _ _ => zero_le_one
  divMid_pos_somewhere := fun _ => ⟨false, (), one_pos⟩
  divLeaf_pos_somewhere := fun _ _ => ⟨false, (), one_pos⟩
  affordRoot := by
    intro i g
    have hreq : reqRoot
        ((fun _ s => s) : Unit -> (Unit -> ℝ) -> Unit -> ℝ)
        ((fun _ _ => 1) : Unit -> Unit -> ℝ)
        ((fun _ _ _ => 1) : Unit -> Bool -> Unit -> ℝ) () g = 0 := by
      simp [reqRoot]
    simp [hreq]
  affordMid := by
    intro i d g
    have hreq : reqMid
        ((fun _ s => s) : Unit -> (Unit -> ℝ) -> Unit -> ℝ)
        ((fun _ _ _ => 1) : Unit -> Bool -> Unit -> ℝ)
        ((fun _ _ _ _ => 1) :
          Unit -> Bool -> Bool -> Unit -> ℝ) () d g = 0 := by
      simp [reqMid]
    simp [hreq]

/-- Single household joint leaf witness economy for the
incomplete span round: `incWitnessEconomy` with
`jointWitnessTech`, box bound `10`, cap affordability
since the initial holding is one, the cap is one and
goods endowments are two, and leaf endowment positivity. -/
def incJointWitnessEconomy :
    JointLeafEconomy (Fin 1) Unit Bool Bool Unit where
  E := incWitnessEconomy
  S := jointWitnessTech
  M := 10
  M_pos := by norm_num
  affordCap := by
    constructor
    · intro i g
      norm_num [incWitnessEconomy, jointWitnessTech,
        sectorWitnessTech]
    · intro i d g
      norm_num [incWitnessEconomy, jointWitnessTech,
        sectorWitnessTech]
  hendowLeaf_pos := fun _ _ _ _ => one_pos

theorem incJointWitness_boxLarge :
    jointLeafBoxLarge incJointWitnessEconomy := by
  refine ⟨fun g => ?_, fun d g => ?_, fun d e g => ?_,
    by norm_num [incJointWitnessEconomy]⟩ <;>
    norm_num [incJointWitnessEconomy, incWitnessEconomy]

/-- R14 witness, applying
`jointLeaf_incomplete_span_conditional_exists` by name to
`incJointWitnessEconomy` with `incJointWitness_boxLarge`
and `incZeroBondEconomy_of_subsingleton`, retaining the
full incomplete span equilibrium predicate at the witness
economy, with box bound `10`, initial holding one and
aggregate root, intermediate and leaf endowments `2`, `2`
and `1`, so retained exact clearing is clearing against
those aggregates after sector investment. The witness is
a single household economy and is hollow for multi
household incomplete span existence. No unique price and
no strip price equality is asserted. -/
theorem jointLeaf_incomplete_span_witness :
    ∃ (P : SeqPrices Bool Bool Unit Unit)
      (z : Unit -> TreeTuple Bool Bool Unit)
      (plans : Fin 1 -> IncPlan Bool Bool Unit Unit),
      incEquilibrium incJointWitnessEconomy P z plans
        ∧ incJointWitnessEconomy.M = 10
        ∧ (∀ i k, incWitnessEconomy.theta i k = 1)
        ∧ (∀ g, (∑ i,
            incJointWitnessEconomy.E.omegaRoot i g) = 2)
        ∧ (∀ d g, (∑ i,
            incJointWitnessEconomy.E.omegaMid i d g) = 2)
        ∧ ∀ d e g, (∑ i,
            incJointWitnessEconomy.E.endowLeaf i d e g)
            = 1 := by
  obtain ⟨P, z, plans, heq⟩ :=
    jointLeaf_incomplete_span_conditional_exists
      incJointWitnessEconomy incJointWitness_boxLarge
      (incZeroBondEconomy_of_subsingleton
        incJointWitnessEconomy)
  refine ⟨P, z, plans, heq, rfl, fun i k => rfl,
    fun g => ?_, fun d g => ?_, fun d e g => ?_⟩ <;>
    norm_num [incJointWitnessEconomy, incWitnessEconomy]

/-- NEGATIVE, the bond market is load bearing for the
incomplete span statement. In the same model corner
example of R11, R12 and R13, read in the incomplete span
primitives by composing `sequential_bond_market_NEGATIVE`
by name: constructed bond holdings at the false node are
`1` for household zero and `-1` for household one and
clear to zero, and with the bond market dropped, which
is exactly the incomplete span market, the false node
budget of household zero fails for every nonnegative
contingent strip purchase profile with aggregate purchase
one at the false node. The named hypothesis
`incZeroBondEconomy` therefore cannot be dropped at this
allocation, and unconditional incomplete span existence
cannot be obtained by suppressing bond holdings in the
R13 equilibrium. -/
theorem incomplete_span_bond_NEGATIVE :
    (∀ i, MaximumTheorem.val cornerPrices (cornerAlloc i)
      = jointLeafWealth cornerJointEconomy cornerPrices
          cornerSector i)
    ∧ (∀ k, (∑ i, cornerAlloc i
          (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))) = 1)
    ∧ (∀ d k, (∑ i, cornerAlloc i
          (Sum.inr (Sum.inr (Sum.inr (Sum.inr (d, k))))))
        = 1)
    ∧ nodeSpotTransfer cornerJointEconomy cornerPrices
        cornerSector (cornerAlloc 0) 0 false = 1
    ∧ nodeSpotTransfer cornerJointEconomy cornerPrices
        cornerSector (cornerAlloc 1) 1 false = -1
    ∧ (nodeSpotTransfer cornerJointEconomy cornerPrices
          cornerSector (cornerAlloc 0) 0 false
        + nodeSpotTransfer cornerJointEconomy cornerPrices
            cornerSector (cornerAlloc 1) 1 false = 0)
    ∧ ∀ a1 : Fin 2 -> Bool -> Unit -> ℝ,
        (∀ i d k, 0 ≤ a1 i d k) ->
        (∑ i, a1 i false ()) = 1 ->
        ¬ incMidBudget cornerJointEconomy
            (seqPricesOfArrow cornerPrices
              (by norm_num [cornerPrices])
              (by norm_num [cornerPrices])
              (by norm_num [cornerPrices])
              (by norm_num [cornerPrices])
              (by norm_num [cornerPrices]))
            cornerSector 0
            (incPlanOfSeq (seqPlanOfBundle (cornerAlloc 0)
              (a1 0) (fun _ => 0))) false := by
  obtain ⟨hexhaust, hstrip0_clear, hstrip1_clear, ht0, ht1,
    htsum, hfail⟩ := sequential_bond_market_NEGATIVE
  refine ⟨hexhaust, hstrip0_clear, hstrip1_clear, ht0, ht1,
    htsum, ?_⟩
  intro a1 ha1 hagg hbudget
  apply hfail a1 ha1 hagg
  unfold incMidBudget at hbudget
  unfold seqMidBudget
  rw [incMidSpend_eq, incMidResources_eq] at hbudget
  exact hbudget

/-! R14 closing limits. Proved in this round: incomplete
span plan, budget, feasibility and equilibrium primitives
with no bond field, the span sign limit that the only
node transfer leg is nonnegative contingent strip resale
proceeds, derived solvency and the present value budget
composing R13 lemmas by name through the zero bond
embedding, derived node reoptimisation, a complete span
equilibrium with zero bond holdings read as an incomplete
span equilibrium, the exact gap theorem that bond
deviation optimality is the only conjunct separating the
two predicates, the named economy property
`incZeroBondEconomy` derived for a single household from
bond clearing, conditional incomplete span existence
under `jointLeafBoxLarge` and that named property
composing `jointLeaf_sequential_market_exists` by name,
the single household witness applying the headline by
name, and the corner NEGATIVE showing the bond market
cannot be dropped at that allocation. PARTIAL and OPEN:
unconditional incomplete span existence, deriving
`incZeroBondEconomy` for a general multi household
economy, sequential price formation dynamics, dynamic
programming recursion and information structure beyond the
finite tree, sector cash budgets at any node and
sequential sector choice, leaf node spot markets, a per
node root strip resale price, strip price equality
without interiority, a differentiable Euler equation, and
deriving box largeness, cap affordability or cap slack at
equilibrium prices. No quantity is paid twice: goods and
strips are paid once through spot budgets and cancel in
aggregate under exact clearing, contingent resale is paid
once at the node and cancels in aggregate, bond principal
and repayment are nowhere because there is no bond,
output is paid in kind once, investment is deducted once
in spot resources and used once in goods clearing, and
net strip proceeds are paid once to initial owners
through wealth. -/


end GeneralOwnershipTreeTrade

#print axioms GeneralOwnershipTreeTrade.reqRoot_nonneg
#print axioms GeneralOwnershipTreeTrade.reqMid_nonneg
#print axioms GeneralOwnershipTreeTrade.stockMid_le_reqRoot
#print axioms GeneralOwnershipTreeTrade.stockLeaf_le_reqMid
#print axioms GeneralOwnershipTreeTrade.reqRoot_le_of_feasible
#print axioms GeneralOwnershipTreeTrade.reqMid_le_of_feasible
#print axioms GeneralOwnershipTreeTrade.TreeEconomy.divMid_nonneg
#print axioms GeneralOwnershipTreeTrade.TreeEconomy.divLeaf_nonneg
#print axioms GeneralOwnershipTreeTrade.TreeEconomy.endowRoot_pos
#print axioms GeneralOwnershipTreeTrade.TreeEconomy.endowMid_pos
#print axioms GeneralOwnershipTreeTrade.TreeEconomy.plan_root
#print axioms GeneralOwnershipTreeTrade.TreeEconomy.plan_mid
#print axioms GeneralOwnershipTreeTrade.TreeEconomy.plan_leaf
#print axioms GeneralOwnershipTreeTrade.TreeEconomy.plan_affine
#print axioms GeneralOwnershipTreeTrade.TreeEconomy.utilityOf_continuous
#print axioms GeneralOwnershipTreeTrade.TreeEconomy.utilityOf_concave
#print axioms GeneralOwnershipTreeTrade.TreeEconomy.utilityOf_semistrict
#print axioms GeneralOwnershipTreeTrade.TreeEconomy.utilityOf_nonsatiation
#print axioms GeneralOwnershipTreeTrade.midValue_indicator
#print axioms GeneralOwnershipTreeTrade.claimSum_indicator
#print axioms GeneralOwnershipTreeTrade.val_extended
#print axioms GeneralOwnershipTreeTrade.rootValue_sub_theta_req
#print axioms GeneralOwnershipTreeTrade.midValue_sub_theta_req
#print axioms GeneralOwnershipTreeTrade.valueOf_endowment
#print axioms GeneralOwnershipTreeTrade.TreeEconomy.tree_trade_equilibrium_exists
#print axioms GeneralOwnershipTreeTrade.witness_reqRoot
#print axioms GeneralOwnershipTreeTrade.witness_reqMid
#print axioms GeneralOwnershipTreeTrade.witness_divMid
#print axioms GeneralOwnershipTreeTrade.witness_divLeaf
#print axioms GeneralOwnershipTreeTrade.witness_tree_trade
#print axioms GeneralOwnershipTreeTrade.theta_sum_NEGATIVE
#print axioms GeneralOwnershipTreeTrade.mem_treeTupleSet
#print axioms GeneralOwnershipTreeTrade.treeTupleSet_zero_mem
#print axioms GeneralOwnershipTreeTrade.treeTupleSet_nonempty
#print axioms GeneralOwnershipTreeTrade.treeTupleSet_convex
#print axioms GeneralOwnershipTreeTrade.treeTupleSet_closed
#print axioms GeneralOwnershipTreeTrade.treeTupleSet_compact
#print axioms GeneralOwnershipTreeTrade.sectorProfit_continuous
#print axioms GeneralOwnershipTreeTrade.sector_best_response
#print axioms GeneralOwnershipTreeTrade.sectorWitness_profit_le
#print axioms GeneralOwnershipTreeTrade.sectorWitness_best_response
#print axioms GeneralOwnershipTreeTrade.sector_cap_NEGATIVE
#print axioms GeneralOwnershipTreeTrade.sectorProfit_eq_dividend_value_add_gaps
#print axioms GeneralOwnershipTreeTrade.joint_household_sector_same_prices
#print axioms GeneralOwnershipTreeTrade.jointWitnessTech
#print axioms GeneralOwnershipTreeTrade.joint_witness
#print axioms GeneralOwnershipTreeTrade.joint_consistency_NEGATIVE
#print axioms GeneralOwnershipTreeTrade.joint_witness_strong
#print axioms GeneralOwnershipTreeTrade.joint_match_NEGATIVE
#print axioms GeneralOwnershipTreeTrade.sectorBestResponseSet
#print axioms GeneralOwnershipTreeTrade.mem_sectorBestResponseSet
#print axioms GeneralOwnershipTreeTrade.sectorProfit_continuous_pair
#print axioms GeneralOwnershipTreeTrade.sectorProfit_mix
#print axioms GeneralOwnershipTreeTrade.sectorBestResponseSet_nonempty
#print axioms GeneralOwnershipTreeTrade.sectorBestResponseSet_convex
#print axioms GeneralOwnershipTreeTrade.sectorBestResponseSet_closedGraph
#print axioms GeneralOwnershipTreeTrade.sectorBestResponseSet_compact
#print axioms GeneralOwnershipTreeTrade.sectorBestResponseSet_witness
#print axioms GeneralOwnershipTreeTrade.planWithDividends
#print axioms GeneralOwnershipTreeTrade.planWithDividends_affine
#print axioms GeneralOwnershipTreeTrade.utilityWithDividends_concave
#print axioms GeneralOwnershipTreeTrade.budgetWithDividends
#print axioms GeneralOwnershipTreeTrade.budgetWithDividends_convex
#print axioms GeneralOwnershipTreeTrade.budgetWithDividends_compact
#print axioms GeneralOwnershipTreeTrade.budgetWithDividends_nonempty
#print axioms GeneralOwnershipTreeTrade.demandWithDividends
#print axioms GeneralOwnershipTreeTrade.mem_demandWithDividends
#print axioms GeneralOwnershipTreeTrade.demandObjective_continuous
#print axioms GeneralOwnershipTreeTrade.budgetWithDividends_closedGraph
#print axioms GeneralOwnershipTreeTrade.budgetWithDividends_lhc
#print axioms GeneralOwnershipTreeTrade.demandWithDividends_closedGraph
#print axioms GeneralOwnershipTreeTrade.demandWithDividends_nonempty
#print axioms GeneralOwnershipTreeTrade.demandWithDividends_convex
#print axioms GeneralOwnershipTreeTrade.demandWithDividends_compact
#print axioms GeneralOwnershipTreeTrade.demandWithDividends_witness
#print axioms GeneralOwnershipTreeTrade.budgetWithDividends_NEGATIVE
#print axioms GeneralOwnershipTreeTrade.jointKakutaniDomain
#print axioms GeneralOwnershipTreeTrade.jointKakutaniDomain_compact_convex_nonempty
#print axioms GeneralOwnershipTreeTrade.JointEconomy
#print axioms GeneralOwnershipTreeTrade.rootPrices
#print axioms GeneralOwnershipTreeTrade.midPrices
#print axioms GeneralOwnershipTreeTrade.sectorOutMid
#print axioms GeneralOwnershipTreeTrade.sectorOutLeaf
#print axioms GeneralOwnershipTreeTrade.jointEndowmentOf
#print axioms GeneralOwnershipTreeTrade.jointEndowment
#print axioms GeneralOwnershipTreeTrade.jointWealth
#print axioms GeneralOwnershipTreeTrade.jointExcess
#print axioms GeneralOwnershipTreeTrade.jointEndowment_pos
#print axioms GeneralOwnershipTreeTrade.jointWealth_pos
#print axioms GeneralOwnershipTreeTrade.jointExcess_root
#print axioms GeneralOwnershipTreeTrade.jointExcess_mid
#print axioms GeneralOwnershipTreeTrade.jointExcess_strip0
#print axioms GeneralOwnershipTreeTrade.jointExcess_strip1
#print axioms GeneralOwnershipTreeTrade.jointExcess_walras
#print axioms GeneralOwnershipTreeTrade.jointDomain
#print axioms GeneralOwnershipTreeTrade.jointDomain_compact_convex_nonempty
#print axioms GeneralOwnershipTreeTrade.jointDemandParam
#print axioms GeneralOwnershipTreeTrade.jointCorrespondence
#print axioms GeneralOwnershipTreeTrade.jointCorrespondence_values
#print axioms GeneralOwnershipTreeTrade.jointEndowment_continuous
#print axioms GeneralOwnershipTreeTrade.jointWealth_continuous
#print axioms GeneralOwnershipTreeTrade.jointExcess_continuous
#print axioms GeneralOwnershipTreeTrade.jointCorrespondence_closedGraph
#print axioms GeneralOwnershipTreeTrade.jointCorrespondence_fixed_point
#print axioms GeneralOwnershipTreeTrade.joint_excess_demand_equilibrium_exists
#print axioms GeneralOwnershipTreeTrade.jointWitnessEconomy
#print axioms GeneralOwnershipTreeTrade.joint_witness_excess
#print axioms GeneralOwnershipTreeTrade.jointCapNegativeTech
#print axioms GeneralOwnershipTreeTrade.joint_affordCap_NEGATIVE
#print axioms GeneralOwnershipTreeTrade.jointBoxLarge
#print axioms GeneralOwnershipTreeTrade.planWithDividends_bump_utility_strict
#print axioms GeneralOwnershipTreeTrade.val_bump
#print axioms GeneralOwnershipTreeTrade.joint_sector_investment_eq_req
#print axioms GeneralOwnershipTreeTrade.jointReallocate
#print axioms GeneralOwnershipTreeTrade.joint_upgrade_of_boxLarge
#print axioms GeneralOwnershipTreeTrade.joint_boxLarge_equilibrium_exists
#print axioms GeneralOwnershipTreeTrade.jointWitness_boxLarge
#print axioms GeneralOwnershipTreeTrade.joint_witness_boxLarge
#print axioms GeneralOwnershipTreeTrade.joint_boxLarge_NEGATIVE
#print axioms GeneralOwnershipTreeTrade.treeFeasible_mix
#print axioms GeneralOwnershipTreeTrade.sectorOutputValueBound
#print axioms GeneralOwnershipTreeTrade.sectorCapLarge
#print axioms GeneralOwnershipTreeTrade.sectorProfit_add_investment_le
#print axioms GeneralOwnershipTreeTrade.sectorProfit_le_bound_sub_root
#print axioms GeneralOwnershipTreeTrade.sectorProfit_le_bound_sub_mid
#print axioms GeneralOwnershipTreeTrade.sector_uncapped_of_capSlack
#print axioms GeneralOwnershipTreeTrade.sector_capLarge_best_response
#print axioms GeneralOwnershipTreeTrade.sectorCapLargeWitnessTech
#print axioms GeneralOwnershipTreeTrade.sectorCapLargeWitness_capLarge
#print axioms GeneralOwnershipTreeTrade.sector_capLarge_witness
#print axioms GeneralOwnershipTreeTrade.sector_capLarge_NEGATIVE
#print axioms GeneralOwnershipTreeTrade.joint_sector_uncapped_of_capSlack
#print axioms GeneralOwnershipTreeTrade.joint_boxLarge_capSlack_uncapped
#print axioms GeneralOwnershipTreeTrade.joint_witness_capSlack
#print axioms GeneralOwnershipTreeTrade.CommodityLeaf
#print axioms GeneralOwnershipTreeTrade.planLeafGoods
#print axioms GeneralOwnershipTreeTrade.planLeafGoods_leaf
#print axioms GeneralOwnershipTreeTrade.utilityLeafGoods
#print axioms GeneralOwnershipTreeTrade.endowmentLeafGoods
#print axioms GeneralOwnershipTreeTrade.leafValue
#print axioms GeneralOwnershipTreeTrade.valueLeafGoods
#print axioms GeneralOwnershipTreeTrade.wealthLeafGoods
#print axioms GeneralOwnershipTreeTrade.planLeafGoods_affine
#print axioms GeneralOwnershipTreeTrade.utilityLeafGoods_continuous
#print axioms GeneralOwnershipTreeTrade.utilityLeafGoods_concave
#print axioms GeneralOwnershipTreeTrade.utilityLeafGoods_semistrict
#print axioms GeneralOwnershipTreeTrade.utilityLeafGoods_nonsatiation
#print axioms GeneralOwnershipTreeTrade.toArrowLeafGoods
#print axioms GeneralOwnershipTreeTrade.val_extendedLeafGoods
#print axioms GeneralOwnershipTreeTrade.valueLeafGoods_endowment
#print axioms GeneralOwnershipTreeTrade.leafValue_pos_of_pos
#print axioms GeneralOwnershipTreeTrade.leafValue_add_div
#print axioms GeneralOwnershipTreeTrade.val_bump_leafGoods
#print axioms GeneralOwnershipTreeTrade.utilityLeafGoods_bump_strict
#print axioms GeneralOwnershipTreeTrade.LeafMarketEquilibrium
#print axioms GeneralOwnershipTreeTrade.leaf_market_equilibrium_exists
#print axioms GeneralOwnershipTreeTrade.leaf_market_sector_same_prices
#print axioms GeneralOwnershipTreeTrade.leafWitnessEconomy
#print axioms GeneralOwnershipTreeTrade.leafWitness_endowLeaf_pos
#print axioms GeneralOwnershipTreeTrade.leafWitness_endowLeaf
#print axioms GeneralOwnershipTreeTrade.leafWitness_divLeaf
#print axioms GeneralOwnershipTreeTrade.leaf_witness
#print axioms GeneralOwnershipTreeTrade.leaf_sector_witness
#print axioms GeneralOwnershipTreeTrade.leaf_endowment_pos_NEGATIVE
#print axioms GeneralOwnershipTreeTrade.rootPricesLeaf
#print axioms GeneralOwnershipTreeTrade.midPricesLeaf
#print axioms GeneralOwnershipTreeTrade.leafPrices
#print axioms GeneralOwnershipTreeTrade.sectorBestResponseSetLeaf
#print axioms GeneralOwnershipTreeTrade.mem_sectorBestResponseSetLeaf
#print axioms GeneralOwnershipTreeTrade.sectorProfit_continuous_triple
#print axioms GeneralOwnershipTreeTrade.sectorBestResponseSetLeaf_nonempty
#print axioms GeneralOwnershipTreeTrade.sectorBestResponseSetLeaf_convex
#print axioms GeneralOwnershipTreeTrade.sectorBestResponseSetLeaf_closedGraph
#print axioms GeneralOwnershipTreeTrade.sectorBestResponseSetLeaf_compact
#print axioms GeneralOwnershipTreeTrade.planLeafWithDividends
#print axioms GeneralOwnershipTreeTrade.planLeafWithDividends_eq_planLeafGoods
#print axioms GeneralOwnershipTreeTrade.planLeafWithDividends_affine
#print axioms GeneralOwnershipTreeTrade.utilityLeafWithDividends_concave
#print axioms GeneralOwnershipTreeTrade.budgetLeafBox
#print axioms GeneralOwnershipTreeTrade.budgetLeafBox_convex
#print axioms GeneralOwnershipTreeTrade.budgetLeafBox_compact
#print axioms GeneralOwnershipTreeTrade.budgetLeafBox_nonempty
#print axioms GeneralOwnershipTreeTrade.demandLeafWithDividends
#print axioms GeneralOwnershipTreeTrade.mem_demandLeafWithDividends
#print axioms GeneralOwnershipTreeTrade.demandLeafObjective_continuous
#print axioms GeneralOwnershipTreeTrade.budgetLeafBox_closedGraph
#print axioms GeneralOwnershipTreeTrade.budgetLeafBox_lhc
#print axioms GeneralOwnershipTreeTrade.demandLeafWithDividends_closedGraph
#print axioms GeneralOwnershipTreeTrade.demandLeafWithDividends_nonempty
#print axioms GeneralOwnershipTreeTrade.demandLeafWithDividends_convex
#print axioms GeneralOwnershipTreeTrade.demandLeafWithDividends_compact
#print axioms GeneralOwnershipTreeTrade.sum_strip_bump
#print axioms GeneralOwnershipTreeTrade.jointLeafDecidableEq
#print axioms GeneralOwnershipTreeTrade.val_bump_gen
#print axioms GeneralOwnershipTreeTrade.planLeafWithDividends_bump_utility_strict
#print axioms GeneralOwnershipTreeTrade.JointLeafEconomy
#print axioms GeneralOwnershipTreeTrade.jointLeafEndowmentOf
#print axioms GeneralOwnershipTreeTrade.jointLeafEndowment
#print axioms GeneralOwnershipTreeTrade.jointLeafWealth
#print axioms GeneralOwnershipTreeTrade.jointLeafExcess
#print axioms GeneralOwnershipTreeTrade.jointLeafEndowment_pos
#print axioms GeneralOwnershipTreeTrade.jointLeafWealth_pos
#print axioms GeneralOwnershipTreeTrade.jointLeafExcess_root
#print axioms GeneralOwnershipTreeTrade.jointLeafExcess_mid
#print axioms GeneralOwnershipTreeTrade.jointLeafExcess_leaf
#print axioms GeneralOwnershipTreeTrade.jointLeafExcess_strip0
#print axioms GeneralOwnershipTreeTrade.jointLeafExcess_strip1
#print axioms GeneralOwnershipTreeTrade.jointLeafExcess_walras
#print axioms GeneralOwnershipTreeTrade.jointLeafDomain
#print axioms GeneralOwnershipTreeTrade.jointLeafDomain_compact_convex_nonempty
#print axioms GeneralOwnershipTreeTrade.jointLeafDemandParam
#print axioms GeneralOwnershipTreeTrade.jointLeafCorrespondence
#print axioms GeneralOwnershipTreeTrade.jointLeafCorrespondence_values
#print axioms GeneralOwnershipTreeTrade.jointLeafEndowment_continuous
#print axioms GeneralOwnershipTreeTrade.jointLeafWealth_continuous
#print axioms GeneralOwnershipTreeTrade.jointLeafExcess_continuous
#print axioms GeneralOwnershipTreeTrade.jointLeafCorrespondence_closedGraph
#print axioms GeneralOwnershipTreeTrade.jointLeafCorrespondence_fixed_point
#print axioms GeneralOwnershipTreeTrade.jointLeaf_excess_demand_equilibrium_exists
#print axioms GeneralOwnershipTreeTrade.jointLeafBoxLarge
#print axioms GeneralOwnershipTreeTrade.jointLeafReallocate
#print axioms GeneralOwnershipTreeTrade.strip0_price_le_dividend_value
#print axioms GeneralOwnershipTreeTrade.strip1_price_le_dividend_value
#print axioms GeneralOwnershipTreeTrade.jointLeaf_upgrade_of_boxLarge
#print axioms GeneralOwnershipTreeTrade.jointLeaf_boxLarge_equilibrium_exists
#print axioms GeneralOwnershipTreeTrade.jointLeaf_boxLarge_capLarge_uncapped
#print axioms GeneralOwnershipTreeTrade.jointLeaf_suppliedLeaf_comparison
#print axioms GeneralOwnershipTreeTrade.jointLeafWitnessEconomy
#print axioms GeneralOwnershipTreeTrade.jointLeafWitness_boxLarge
#print axioms GeneralOwnershipTreeTrade.jointLeaf_witness
#print axioms GeneralOwnershipTreeTrade.jointLeaf_boxLarge_NEGATIVE
#print axioms GeneralOwnershipTreeTrade.rebalanceStrip0
#print axioms GeneralOwnershipTreeTrade.rebalanceStrip1
#print axioms GeneralOwnershipTreeTrade.rebalanceStrip0_root
#print axioms GeneralOwnershipTreeTrade.rebalanceStrip0_mid
#print axioms GeneralOwnershipTreeTrade.rebalanceStrip0_leaf
#print axioms GeneralOwnershipTreeTrade.rebalanceStrip0_strip0
#print axioms GeneralOwnershipTreeTrade.rebalanceStrip0_strip1
#print axioms GeneralOwnershipTreeTrade.rebalanceStrip1_root
#print axioms GeneralOwnershipTreeTrade.rebalanceStrip1_mid
#print axioms GeneralOwnershipTreeTrade.rebalanceStrip1_leaf
#print axioms GeneralOwnershipTreeTrade.rebalanceStrip1_strip0
#print axioms GeneralOwnershipTreeTrade.rebalanceStrip1_strip1
#print axioms GeneralOwnershipTreeTrade.val_add_bundle
#print axioms GeneralOwnershipTreeTrade.plan_add_rebalanceStrip0
#print axioms GeneralOwnershipTreeTrade.plan_add_rebalanceStrip1
#print axioms GeneralOwnershipTreeTrade.val_rebalanceStrip0
#print axioms GeneralOwnershipTreeTrade.val_rebalanceStrip1
#print axioms GeneralOwnershipTreeTrade.rebalanceStrip0_nonneg
#print axioms GeneralOwnershipTreeTrade.rebalanceStrip1_nonneg
#print axioms GeneralOwnershipTreeTrade.strip0_dividend_value_le_price_of_interior
#print axioms GeneralOwnershipTreeTrade.strip1_dividend_value_le_price_of_interior
#print axioms GeneralOwnershipTreeTrade.strip0_price_eq_dividend_value_of_interior
#print axioms GeneralOwnershipTreeTrade.strip1_price_eq_dividend_value_of_interior
#print axioms GeneralOwnershipTreeTrade.resaleStrip0_neutral_of_price_eq
#print axioms GeneralOwnershipTreeTrade.resaleStrip1_neutral_of_price_eq
#print axioms GeneralOwnershipTreeTrade.resaleStrip0_zero_sum
#print axioms GeneralOwnershipTreeTrade.resaleStrip1_zero_sum
#print axioms GeneralOwnershipTreeTrade.jointLeaf_interior_strip_equality
#print axioms GeneralOwnershipTreeTrade.jointLeaf_interior_witness
#print axioms GeneralOwnershipTreeTrade.strip0_interiority_witness_and_NEGATIVE
#print axioms GeneralOwnershipTreeTrade.strip0_partial_replication_le_price
#print axioms GeneralOwnershipTreeTrade.strip1_partial_replication_le_price
#print axioms GeneralOwnershipTreeTrade.rootNodeSpend
#print axioms GeneralOwnershipTreeTrade.midNodeSpend
#print axioms GeneralOwnershipTreeTrade.rootNodeResources
#print axioms GeneralOwnershipTreeTrade.midNodeResources
#print axioms GeneralOwnershipTreeTrade.val_eq_root_add_midNodeSpend
#print axioms GeneralOwnershipTreeTrade.jointLeafWealth_eq_root_add_midNodeResources
#print axioms GeneralOwnershipTreeTrade.mid_plan_value_at_node
#print axioms GeneralOwnershipTreeTrade.leaf_plan_value_below_node
#print axioms GeneralOwnershipTreeTrade.leaf_plan_value_eq_spend_add_strip1_add_gap
#print axioms GeneralOwnershipTreeTrade.mid_plan_value_eq_spend_add_strip0_add_gap
#print axioms GeneralOwnershipTreeTrade.sectorProfit_eq_net_strip_proceeds_add_gaps
#print axioms GeneralOwnershipTreeTrade.jointLeafWealth_eq_goods_add_theta_net_strip
#print axioms GeneralOwnershipTreeTrade.jointLeafWealth_eq_goods_add_theta_profit_of_strip_eq
#print axioms GeneralOwnershipTreeTrade.theta_sum_mul
#print axioms GeneralOwnershipTreeTrade.cornerEconomy
#print axioms GeneralOwnershipTreeTrade.cornerTech
#print axioms GeneralOwnershipTreeTrade.cornerJointEconomy
#print axioms GeneralOwnershipTreeTrade.corner_boxLarge
#print axioms GeneralOwnershipTreeTrade.cornerPrices
#print axioms GeneralOwnershipTreeTrade.cornerAlloc
#print axioms GeneralOwnershipTreeTrade.cornerSector
#print axioms GeneralOwnershipTreeTrade.strict_strip_gap_equilibrium_NEGATIVE
#print axioms GeneralOwnershipTreeTrade.strip0_equality_with_corner_witness
#print axioms GeneralOwnershipTreeTrade.jointLeaf_sharp_dichotomy_node_budget_profit
#print axioms GeneralOwnershipTreeTrade.jointLeaf_sharp_dichotomy_witness
#print axioms GeneralOwnershipTreeTrade.lambdaRoot
#print axioms GeneralOwnershipTreeTrade.lambdaMid
#print axioms GeneralOwnershipTreeTrade.piRoot
#print axioms GeneralOwnershipTreeTrade.piMid
#print axioms GeneralOwnershipTreeTrade.piLeaf
#print axioms GeneralOwnershipTreeTrade.spotQ0
#print axioms GeneralOwnershipTreeTrade.spotR1
#print axioms GeneralOwnershipTreeTrade.spotNormalised
#print axioms GeneralOwnershipTreeTrade.spotConsistent
#print axioms GeneralOwnershipTreeTrade.lambdaRoot_pos
#print axioms GeneralOwnershipTreeTrade.lambdaMid_pos
#print axioms GeneralOwnershipTreeTrade.spot_normalised_consistent_of_pos
#print axioms GeneralOwnershipTreeTrade.rootSpotSpend
#print axioms GeneralOwnershipTreeTrade.rootSpotResources
#print axioms GeneralOwnershipTreeTrade.midSpotSpend
#print axioms GeneralOwnershipTreeTrade.midSpotResources
#print axioms GeneralOwnershipTreeTrade.rootSpotBudget
#print axioms GeneralOwnershipTreeTrade.midSpotBudget
#print axioms GeneralOwnershipTreeTrade.mul_sum_div_mul
#print axioms GeneralOwnershipTreeTrade.mul_sum_sum_div_mul
#print axioms GeneralOwnershipTreeTrade.lambdaRoot_mul_rootSpotSpend
#print axioms GeneralOwnershipTreeTrade.lambdaRoot_mul_rootSpotResources
#print axioms GeneralOwnershipTreeTrade.lambdaMid_mul_midSpotSpend
#print axioms GeneralOwnershipTreeTrade.lambdaMid_mul_midSpotResources
#print axioms GeneralOwnershipTreeTrade.sequential_budgets_imply_arrow_budget
#print axioms GeneralOwnershipTreeTrade.sequential_feasible_projection_optimal
#print axioms GeneralOwnershipTreeTrade.nodeSpotTransfer
#print axioms GeneralOwnershipTreeTrade.lambdaMid_mul_nodeSpotTransfer
#print axioms GeneralOwnershipTreeTrade.arrow_budget_disaggregates
#print axioms GeneralOwnershipTreeTrade.aggregate_nodeSpotTransfer_eq_zero
#print axioms GeneralOwnershipTreeTrade.spotDivValueRoot
#print axioms GeneralOwnershipTreeTrade.spotDivValueMid
#print axioms GeneralOwnershipTreeTrade.spotDivValueRoot_eq
#print axioms GeneralOwnershipTreeTrade.spotDivValueMid_eq
#print axioms GeneralOwnershipTreeTrade.jointLeaf_sequential_spot_equivalence
#print axioms GeneralOwnershipTreeTrade.jointLeaf_sequential_spot_witness
#print axioms GeneralOwnershipTreeTrade.sequential_spot_transfer_NEGATIVE
#print axioms GeneralOwnershipTreeTrade.zero_sum_resale_feasibility_NEGATIVE
#print axioms GeneralOwnershipTreeTrade.SeqPrices
#print axioms GeneralOwnershipTreeTrade.SeqPlan
#print axioms GeneralOwnershipTreeTrade.seqRootSpend
#print axioms GeneralOwnershipTreeTrade.seqRootResources
#print axioms GeneralOwnershipTreeTrade.seqMidSpend
#print axioms GeneralOwnershipTreeTrade.seqNodeEndowmentValue
#print axioms GeneralOwnershipTreeTrade.seqMidResources
#print axioms GeneralOwnershipTreeTrade.seqRootBudget
#print axioms GeneralOwnershipTreeTrade.seqMidBudget
#print axioms GeneralOwnershipTreeTrade.seqFeasible
#print axioms GeneralOwnershipTreeTrade.seqSolvent
#print axioms GeneralOwnershipTreeTrade.seqBundle
#print axioms GeneralOwnershipTreeTrade.seqBundleValue
#print axioms GeneralOwnershipTreeTrade.seqWealth
#print axioms GeneralOwnershipTreeTrade.seqDivValueRoot
#print axioms GeneralOwnershipTreeTrade.seqDivValueMid
#print axioms GeneralOwnershipTreeTrade.seqSectorProfit
#print axioms GeneralOwnershipTreeTrade.seqEquilibrium
#print axioms GeneralOwnershipTreeTrade.seqFeasible_solvent
#print axioms GeneralOwnershipTreeTrade.seq_budgets_value_le
#print axioms GeneralOwnershipTreeTrade.seqPlanAtNode
#print axioms GeneralOwnershipTreeTrade.seqEquilibrium_node_reoptimisation
#print axioms GeneralOwnershipTreeTrade.seqPricesOfArrow
#print axioms GeneralOwnershipTreeTrade.seqPlanOfBundle
#print axioms GeneralOwnershipTreeTrade.seqBundle_seqPlanOfBundle
#print axioms GeneralOwnershipTreeTrade.seqSectorProfit_ofArrow
#print axioms GeneralOwnershipTreeTrade.jointLeaf_sequential_market_exists
#print axioms GeneralOwnershipTreeTrade.jointLeaf_sequential_market_witness
#print axioms GeneralOwnershipTreeTrade.sequential_bond_market_NEGATIVE
#print axioms GeneralOwnershipTreeTrade.IncPlan
#print axioms GeneralOwnershipTreeTrade.incPlanToSeq
#print axioms GeneralOwnershipTreeTrade.incPlanOfSeq
#print axioms GeneralOwnershipTreeTrade.incRootSpend
#print axioms GeneralOwnershipTreeTrade.incMidSpend
#print axioms GeneralOwnershipTreeTrade.incNodeTransfer
#print axioms GeneralOwnershipTreeTrade.incMidResources
#print axioms GeneralOwnershipTreeTrade.incRootBudget
#print axioms GeneralOwnershipTreeTrade.incMidBudget
#print axioms GeneralOwnershipTreeTrade.incFeasible
#print axioms GeneralOwnershipTreeTrade.incSolvent
#print axioms GeneralOwnershipTreeTrade.incBundle
#print axioms GeneralOwnershipTreeTrade.incEquilibrium
#print axioms GeneralOwnershipTreeTrade.incZeroBondEconomy
#print axioms GeneralOwnershipTreeTrade.incRootSpend_eq
#print axioms GeneralOwnershipTreeTrade.incMidSpend_eq
#print axioms GeneralOwnershipTreeTrade.incMidResources_eq
#print axioms GeneralOwnershipTreeTrade.incFeasible_iff_seqFeasible
#print axioms GeneralOwnershipTreeTrade.incFeasible_solvent
#print axioms GeneralOwnershipTreeTrade.inc_budgets_value_le
#print axioms GeneralOwnershipTreeTrade.inc_node_transfer_nonneg
#print axioms GeneralOwnershipTreeTrade.incPlanAtNode
#print axioms GeneralOwnershipTreeTrade.incEquilibrium_node_reoptimisation
#print axioms GeneralOwnershipTreeTrade.incEquilibrium_of_seqEquilibrium
#print axioms GeneralOwnershipTreeTrade.seqEquilibrium_of_incEquilibrium_of_bond_optimal
#print axioms GeneralOwnershipTreeTrade.incZeroBondEconomy_of_subsingleton
#print axioms GeneralOwnershipTreeTrade.jointLeaf_incomplete_span_conditional_exists
#print axioms GeneralOwnershipTreeTrade.incWitnessEconomy
#print axioms GeneralOwnershipTreeTrade.incJointWitnessEconomy
#print axioms GeneralOwnershipTreeTrade.incJointWitness_boxLarge
#print axioms GeneralOwnershipTreeTrade.jointLeaf_incomplete_span_witness
#print axioms GeneralOwnershipTreeTrade.incomplete_span_bond_NEGATIVE
