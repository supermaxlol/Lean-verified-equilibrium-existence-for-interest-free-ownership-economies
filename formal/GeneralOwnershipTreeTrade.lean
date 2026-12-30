/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import GeneralOwnershipClaimTrade

set_option linter.unusedSectionVars false

/-!
# Depth-two tree claim trade with production-derived dividends

Status: PROVED as stated, PARTIAL as general Module 1.

The tree has a root node, intermediate shock nodes `d`, and leaf
nodes `(d, e)`. Households choose root consumption, intermediate
consumption at every `d`, root holdings `alpha0 i k`, and contingent
intermediate holdings `alpha1 i d k` jointly in one root budget.
This is a dated-commodity reduction over tree nodes, labelled
exactly: rebalancing at an intermediate node is a root-planned
contingent holding `alpha1 i d k`, chosen before `d` is known in
the root budget, not a sequential spot-market trade after `d` is
known. There is no separate intermediate-node budget, no borrowing
constraint at `d`, and no Euler equation. Root claim prices `q0 k`
and contingent intermediate claim prices `q1 d k` are existential
variables derived by composing
`ArrowDebreu.Economy.competitive_equilibrium` by name on the
extended commodity space of root goods, intermediate goods, root
claims and intermediate claims. They are not asserted to equal
`GeneralOwnershipSequential.claimValue`, and no resale receiver at
a sequential spot price is claimed.

Dividends are production-derived, not supplied bundles. Sector `k`
has a stock path `stockRoot`, `stockMid d`, `stockLeaf d e`, a
depreciation operator `Δ`, and a deterministic production function
`F`. The dividend bundle at an intermediate node is
`divMid k d g = F k (stockMid k d) g`, and at a leaf it is
`divLeaf k d e g = F k (stockLeaf k d e) g`. The investment needed
to sustain the stock path is derived as the componentwise minimum
`reqRoot` at the root and `reqMid d` at intermediate nodes:
`stockMid k d g ≤ Δ k (stockRoot k) g + reqRoot k g` and
`stockLeaf k d e g ≤ Δ k (stockMid k d) g + reqMid k d g`, and any
other feasible investment is componentwise at least these minima,
so they are cost-minimising at any nonnegative prices. Initial
owners pay for this investment in proportion to `theta`: household
goods endowments in the extended economy are root and intermediate
endowments less the `theta`-share of required investment, under an
explicit affordability hypothesis that the remainder is positive.
Exact clearing therefore reads aggregate root consumption equals
aggregate root endowment less total required root investment, and
likewise at intermediate nodes. Aggregate intermediate consumption
is endowment less required investment plus the whole production
dividend bundle, and aggregate leaf consumption is leaf endowment
plus the whole leaf dividend bundle.

Limits, named. The stock path and the deterministic production
function `F` are primitives: output is not chosen from a set-valued
production map `Φ` at endogenous leaf prices, there is no leaf spot
market, and the stock path is not itself chosen by a profit
maximising sector. Investment quantity is the derived minimum that
sustains the primitive stock path, paid by initial owners; a sector
choosing stock, investment and output jointly at node prices
remains OPEN. Sequential spot budgets at intermediate nodes,
resale and capital gains after the root, issuance, a deeper tree,
infinite iteration, and `q = claimValue` with an Euler equation
remain OPEN. This round closes depth-two contingent rebalancing
with exact clearing at the root and at every intermediate node,
positive root, intermediate and claim prices, joint optimality
over consumption and both holdings, and dividends derived from
stock and production function with investment paid for. It does
not close the full sequential general theory.

Leak table.
* Root claim purchases and contingent intermediate claim purchases:
  PAID by buyers to selling households through the root budget;
  aggregate net claim purchases are zero by exact claim clearing
  at the root and at every intermediate node together with initial
  holdings summing to one.
* Intermediate dividends `alpha0 i k * divMid k d g`: PAID in kind
  by sector production `F k (stockMid k d)` to root holders;
  aggregate intermediate consumption names the whole bundle.
* Leaf dividends `alpha1 i d k * divLeaf k d e g`: PAID in kind by
  sector production `F k (stockLeaf k d e)` to contingent
  intermediate holders; aggregate leaf consumption names the
  whole bundle.
* Required investment `reqRoot` and `reqMid`: PAID by initial
  owners in proportion to `theta` through reduced goods
  endowments; the receiver is sector stock maintenance, and exact
  goods clearing subtracts total required investment once.
* Root and intermediate consumption: PAID from endowment value
  plus the value of initial root and intermediate claims, less
  the `theta`-share of required investment cost, by budget
  exhaustion.
* Resale proceeds at a sequential spot price, capital gains and
  issuance proceeds: NOWHERE in this round, and none is claimed.
  The contingent claim price `q1 d k` is a root budget price for
  holdings at node `d`, not a spot resale price paid at `d`.
* Leaf spot purchases: NOWHERE; leaf consumption is leaf
  endowment plus dividends in kind.

Witness. Two households, one sector, intermediate shocks `Bool`,
leaf shocks `Bool`, one good, initial holdings one half each, unit
root and intermediate endowments, unit stock at every node,
identity depreciation and constant unit production function, so
required investment is zero and every dividend bundle is one, by
production. Household zero weights intermediate consumption
heavily and leaf consumption lightly; household one weights leaf
consumption heavily and intermediate consumption lightly. Applying
the headline by name and then joint optimality forces root
holdings `(1, 0)` and intermediate holdings `(0, 1)` at every
intermediate node. Holdings therefore change at the intermediate
node, trade against initial holdings is nonzero, and the dividend
bundles are derived from the production function and stock, not
supplied. The witness does not claim unique prices.

NEGATIVE. In the scalar node accounting of the same model with
zero required investment, if initial holdings sum to one half
instead of one, exact goods clearing, exact root and intermediate
claim clearing, budget exhaustion and positive claim prices cannot
hold together: aggregate budgets leave half the claim value
unpaid. The initial-holdings sum is load-bearing accounting.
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

/-- Minimum root investment that sustains every intermediate stock
from the root stock under depreciation `Δ`. -/
def reqRoot (Δ : K -> (G -> ℝ) -> G -> ℝ) (stockRoot : K -> G -> ℝ)
    (stockMid : K -> D -> G -> ℝ) (k : K) (g : G) : ℝ :=
  max 0 ((Finset.univ.image
    fun d => stockMid k d g - Δ k (stockRoot k) g).max'
    (Finset.image_nonempty.mpr
      ⟨Classical.arbitrary D, Finset.mem_univ _⟩))

/-- Minimum intermediate investment at node `d` that sustains every
leaf stock below `d` from the intermediate stock. -/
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

/-- Depth-two tree economy. Utilities are over consumption plans on
tree nodes, with no functional form imposed. Sector dividends are
derived from the production function `F` applied to the stock
path; required investment is derived by `reqRoot` and `reqMid`
and paid by initial owners under the affordability hypotheses. -/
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

/-- Production-derived dividend bundle at an intermediate node. -/
def divMid (k : K) (d : D) (g : G) : ℝ :=
  E.F k (E.stockMid k d) g

/-- Production-derived dividend bundle at a leaf node. -/
def divLeaf (k : K) (d : D) (e : L) (g : G) : ℝ :=
  E.F k (E.stockLeaf k d e) g

theorem divMid_nonneg (k : K) (d : D) (g : G) :
    0 ≤ E.divMid k d g :=
  E.F_nonneg k _ (fun g' => E.stockMid_nonneg k d g') g

theorem divLeaf_nonneg (k : K) (d : D) (e : L) (g : G) :
    0 ≤ E.divLeaf k d e g :=
  E.F_nonneg k _ (fun g' => E.stockLeaf_nonneg k d e g') g

/-- Root goods endowment after the initial-owner share of required
root investment is paid. -/
def endowRoot (i : I) (g : G) : ℝ :=
  E.omegaRoot i g
    - ∑ k, E.theta i k
        * reqRoot E.Δ E.stockRoot E.stockMid k g

/-- Intermediate goods endowment after the initial-owner share of
required intermediate investment is paid. -/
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

/-- Consumption plan on the depth-two tree. Root holdings pay the
intermediate dividend; contingent intermediate holdings pay the
leaf dividend below their node. -/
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

/-- Extended endowment: goods after required investment is paid,
together with initial root and contingent intermediate claims. -/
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
There are no firms in the extended economy: required investment
is paid through reduced goods endowments, and root and contingent
intermediate claims are traded commodities in the root budget. -/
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

/-- Household wealth in the root budget: endowment and initial
claim value, less the initial-owner share of required investment
cost at root and intermediate prices. -/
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
      congr 1
      funext k
      simp [hd]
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

/-- **Depth-two tree claim-trade equilibrium with
production-derived dividends.** Root and intermediate spot prices
and root and contingent intermediate claim prices are positive and
jointly normalised; root and contingent intermediate holdings are
chosen jointly with consumption and clear exactly; goods clear
exactly after required investment is paid; budgets bind;
optimality is joint; aggregate intermediate and leaf consumption
name the whole production dividend bundles; stock feasibility and
investment minimality hold at the derived required investment. -/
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
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [hd]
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

/-! ### Witness: rebalancing actually happens -/

/-- Two households, one sector, intermediate and leaf shocks
`Bool`, one good. Household zero weights intermediate consumption
heavily; household one weights leaf consumption heavily. Stock is
unit at every node, depreciation is identity, and the production
function is constant unit, so dividends are one by production and
required investment is zero. -/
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

/-- Applying the headline to the witness economy forces root
holdings `(1, 0)` and intermediate holdings `(0, 1)` at every
intermediate node: household zero holds the claim through the
intermediate dividend, then household one holds it for the leaf
dividend. Holdings change at the intermediate node and differ
from initial holdings. Dividends are one by production and
required investment is zero. No unique price is claimed. -/
theorem witness_tree_trade :
    ∃ (pRoot : Unit -> ℝ) (pMid : Bool -> Unit -> ℝ)
      (q0 : Unit -> ℝ) (q1 : Bool -> Unit -> ℝ)
      (xRoot : Fin 2 -> Unit -> ℝ)
      (xMid : Fin 2 -> Bool -> Unit -> ℝ)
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
              ring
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

/-- NEGATIVE: initial holdings summing to one half cannot support
exact goods clearing, exact root and intermediate claim clearing,
budget exhaustion and positive claim prices in the scalar node
accounting with zero required investment. Half the claim value
is unpaid. -/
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

end GeneralOwnershipTreeTrade
