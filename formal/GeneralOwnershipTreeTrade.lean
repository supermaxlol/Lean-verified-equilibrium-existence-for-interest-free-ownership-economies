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

#print axioms reqRoot_nonneg
#print axioms reqMid_nonneg
#print axioms stockMid_le_reqRoot
#print axioms stockLeaf_le_reqMid
#print axioms reqRoot_le_of_feasible
#print axioms reqMid_le_of_feasible
#print axioms TreeEconomy.divMid_nonneg
#print axioms TreeEconomy.divLeaf_nonneg
#print axioms TreeEconomy.endowRoot_pos
#print axioms TreeEconomy.endowMid_pos
#print axioms TreeEconomy.plan_root
#print axioms TreeEconomy.plan_mid
#print axioms TreeEconomy.plan_leaf
#print axioms TreeEconomy.plan_affine
#print axioms TreeEconomy.utilityOf_continuous
#print axioms TreeEconomy.utilityOf_concave
#print axioms TreeEconomy.utilityOf_semistrict
#print axioms TreeEconomy.utilityOf_nonsatiation
#print axioms midValue_indicator
#print axioms claimSum_indicator
#print axioms val_extended
#print axioms rootValue_sub_theta_req
#print axioms midValue_sub_theta_req
#print axioms valueOf_endowment
#print axioms TreeEconomy.tree_trade_equilibrium_exists
#print axioms witness_reqRoot
#print axioms witness_reqMid
#print axioms witness_divMid
#print axioms witness_divLeaf
#print axioms witness_tree_trade
#print axioms theta_sum_NEGATIVE
#print axioms mem_treeTupleSet
#print axioms treeTupleSet_zero_mem
#print axioms treeTupleSet_nonempty
#print axioms treeTupleSet_convex
#print axioms treeTupleSet_closed
#print axioms treeTupleSet_compact
#print axioms sectorProfit_continuous
#print axioms sector_best_response
#print axioms sectorWitness_profit_le
#print axioms sectorWitness_best_response
#print axioms sector_cap_NEGATIVE
#print axioms sectorProfit_eq_dividend_value_add_gaps
#print axioms joint_household_sector_same_prices
#print axioms jointWitnessTech
#print axioms joint_witness
#print axioms joint_consistency_NEGATIVE

end GeneralOwnershipTreeTrade
