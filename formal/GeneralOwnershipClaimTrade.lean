/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import GeneralOwnershipSequential

set_option linter.unusedSectionVars false

/-!
# Endogenous claim trade on a depth-one shock tree

Status: PROVED as stated, PARTIAL as general Module 1.

The tree has one root node `none` and child shock nodes `some d`.
Households trade productive-ownership claims at the root, before the
child shock is known. The chosen holdings `alpha i k` therefore have
no child-node argument: root measurability is by type, and the same
holdings pay dividends at every child. Initial holdings `theta i k`
are primitives, strictly positive and summing to one in each sector.
Claim prices `q k` and root spot prices `p g` are existential
variables, not definitions. They are derived by composing
`ArrowDebreu.Economy.competitive_equilibrium` on the extended
commodity space `G ⊕ K`, where root goods and claims are the two
kinds of root-traded commodities. Household optimality is joint over
root consumption and holdings, with purchases charged at `q`.
Claim clearing `∑ i, alpha i k = 1` and root-goods clearing are
conclusions. Positive root and claim prices are also conclusions:
at a zero root price a household could consume more at the root for
free, and at a zero claim price it could hold more of a sector with
a positive dividend bundle somewhere for free.

Child consumption is paid in kind:
`childEndow i d g + ∑ k, alpha i k * div k d g`.
There is no child spot market, no borrowing across child nodes, no
resale after the root, no issuance, and no capital-gain leg. The
dividend bundles `div k d` are supplied primitives in this round;
they are not yet derived from a sector production choice at
endogenous child prices. That production link, a deeper tree with
rebalancing at intermediate nodes, child spot prices, and iteration
to an infinite horizon remain OPEN. This is therefore a genuine
root claim market with exact clearing, not yet the full sequential
general theory.

Leak table.
* Claim purchases `∑ k, q k * (alpha i k - theta i k)`: PAID by
  buyers to selling households through the root budget; the
  aggregate net purchase is zero by claim clearing and initial
  holdings summing to one.
* Child dividends `alpha i k * div k d g`: PAID in kind by the
  supplied sector dividend bundle; aggregate child consumption is
  child endowments plus the whole dividend bundle in every sector.
* Root consumption: PAID from root endowment value plus the value
  of initial claims, less net claim purchases, by budget exhaustion.
* Resale proceeds, capital gains, issuance proceeds: NOWHERE in
  this depth-one round, and none is claimed.
* Production of `div`: NOWHERE here; supplied bundle, named above.

Witness. Two households, one sector, two child shocks, one good,
initial holdings one half each, unit root endowments, unit dividend
in both children. Household zero weights root consumption heavily;
household one weights child consumption heavily. Applying the
headline by name and then the joint optimality conditions forces
holdings `(0, 1)`, so trade volume is positive and holdings differ
from initial holdings. The witness does not claim a unique price.

NEGATIVE. If initial holdings sum to one half instead of one, exact
root clearing, exact claim clearing, budget exhaustion and a
positive claim price cannot hold together: aggregate budgets leave
half the claim value unpaid. The initial-holdings sum is therefore
load-bearing accounting, not decoration.
-/

noncomputable section

open scoped BigOperators

namespace GeneralOwnershipClaimTrade

variable {I K D G : Type*} [Fintype I] [Fintype K] [Fintype D]
  [Fintype G] [Nonempty I] [Nonempty D] [Nonempty G]
  [DecidableEq G] [DecidableEq K]

/-- Depth-one claim-trade economy. Utilities are over root and child
consumption plans, with no functional form imposed. -/
structure ClaimEconomy (I K D G : Type*) [Fintype I] [Fintype K]
    [Fintype D] [Fintype G] where
  U : I -> (Option D -> G -> ℝ) -> ℝ
  U_cont : ∀ i, Continuous (U i)
  U_concave : ∀ i, ConcaveOn ℝ Set.univ (U i)
  U_mono : ∀ i (c c' : Option D -> G -> ℝ),
    (∀ n g, c n g ≤ c' n g) -> (∃ n g, c n g < c' n g) ->
    U i c < U i c'
  omega : I -> G -> ℝ
  omega_pos : ∀ i g, 0 < omega i g
  childEndow : I -> D -> G -> ℝ
  childEndow_nonneg : ∀ i d g, 0 ≤ childEndow i d g
  theta : I -> K -> ℝ
  theta_pos : ∀ i k, 0 < theta i k
  theta_sum : ∀ k, ∑ i, theta i k = 1
  div : K -> D -> G -> ℝ
  div_nonneg : ∀ k d g, 0 ≤ div k d g
  div_pos_somewhere : ∀ k, ∃ d g, 0 < div k d g

namespace ClaimEconomy

variable (E : ClaimEconomy I K D G)

/-- Child consumption financed in kind by child endowment and the
dividends on root-chosen holdings. -/
def childConsumption (i : I) (alpha : K -> ℝ) (d : D) (g : G) : ℝ :=
  E.childEndow i d g + ∑ k, alpha k * E.div k d g

/-- Full consumption plan on the depth-one tree. The same `alpha`
appears at every child: holdings are chosen at the root. -/
def plan (i : I) (x : G -> ℝ) (alpha : K -> ℝ) :
    Option D -> G -> ℝ :=
  fun n g => match n with
    | none => x g
    | some d => E.childConsumption i alpha d g

/-- Utility as a function of the extended root bundle: root goods
together with claim holdings. -/
def utilityOf (i : I) (z : G ⊕ K -> ℝ) : ℝ :=
  E.U i (E.plan i (fun g => z (Sum.inl g)) (fun k => z (Sum.inr k)))

/-- Extended root endowment: root goods together with initial
claim holdings. -/
def endowment (i : I) : G ⊕ K -> ℝ :=
  Sum.elim (E.omega i) (E.theta i)

theorem plan_none (i : I) (x : G -> ℝ) (alpha : K -> ℝ) (g : G) :
    E.plan i x alpha none g = x g := rfl

theorem plan_some (i : I) (x : G -> ℝ) (alpha : K -> ℝ)
    (d : D) (g : G) :
    E.plan i x alpha (some d) g = E.childConsumption i alpha d g := rfl

theorem plan_affine (i : I) (z w : G ⊕ K -> ℝ) (a b : ℝ)
    (hab : a + b = 1) :
    E.plan i (fun g => (a • z + b • w) (Sum.inl g))
        (fun k => (a • z + b • w) (Sum.inr k))
      = a • E.plan i (fun g => z (Sum.inl g)) (fun k => z (Sum.inr k))
        + b • E.plan i (fun g => w (Sum.inl g))
            (fun k => w (Sum.inr k)) := by
  funext n g
  cases n with
  | none =>
      simp [plan, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  | some d =>
      simp only [plan, childConsumption, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      have hsum : (∑ k, (a * z (Sum.inr k) + b * w (Sum.inr k))
            * E.div k d g)
          = a * (∑ k, z (Sum.inr k) * E.div k d g)
            + b * (∑ k, w (Sum.inr k) * E.div k d g) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      have he : a * E.childEndow i d g + b * E.childEndow i d g
          = E.childEndow i d g := by
        rw [← add_mul, hab, one_mul]
      rw [hsum, mul_add, mul_add]
      linarith [he]

theorem utilityOf_continuous (i : I) : Continuous (E.utilityOf i) := by
  unfold utilityOf
  apply (E.U_cont i).comp
  apply continuous_pi
  intro n
  apply continuous_pi
  intro g
  cases n with
  | none =>
      exact continuous_apply (Sum.inl g)
  | some d =>
      simp only [plan, childConsumption]
      exact continuous_const.add
        (continuous_finsetSum _ fun k _ =>
          (continuous_apply (Sum.inr k)).mul continuous_const)

theorem utilityOf_concave (i : I) :
    ConcaveOn ℝ Set.univ (E.utilityOf i) := by
  refine ⟨convex_univ, ?_⟩
  intro z _ w _ a b ha hb hab
  have h := (E.U_concave i).2
    (x := E.plan i (fun g => z (Sum.inl g)) (fun k => z (Sum.inr k)))
    (y := E.plan i (fun g => w (Sum.inl g)) (fun k => w (Sum.inr k)))
    (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  rw [← E.plan_affine i z w a b hab] at h
  exact h

theorem utilityOf_semistrict (i : I) :
    ∀ z z' : G ⊕ K -> ℝ, E.utilityOf i z < E.utilityOf i z' ->
      ∀ t : ℝ, 0 < t -> t < 1 ->
        E.utilityOf i z < E.utilityOf i ((1 - t) • z + t • z') :=
  ArrowDebreu.semistrict_of_concave _ (E.utilityOf_concave i)

theorem utilityOf_nonsatiation (i : I) :
    ∀ z : G ⊕ K -> ℝ, (∀ s, 0 ≤ z s) ->
      ∃ z' : G ⊕ K -> ℝ, (∀ s, 0 ≤ z' s) ∧
        E.utilityOf i z < E.utilityOf i z' := by
  intro z hz
  obtain ⟨g0⟩ := ‹Nonempty G›
  refine ⟨z + Sum.elim (fun g => if g = g0 then 1 else 0)
      (fun _ => 0), fun s => ?_, ?_⟩
  · cases s with
    | inl g =>
        simp only [Pi.add_apply, Sum.elim_inl]
        split_ifs <;> linarith [hz (Sum.inl g)]
    | inr k =>
        simp [hz (Sum.inr k)]
  · apply E.U_mono i
    · intro n g
      cases n with
      | none =>
          simp only [plan, Pi.add_apply, Sum.elim_inl]
          split_ifs <;> linarith
      | some d =>
          simp [plan, childConsumption]
    · exact ⟨none, g0, by simp [plan]⟩

/-- The extended-commodity Arrow-Debreu economy underneath `E`.
There are no firms in the extended economy: sector dividend bundles
are primitives of `E`, and claims themselves are traded commodities
at the root. -/
def toArrow : ArrowDebreu.Economy I Empty (G ⊕ K) where
  U := E.utilityOf
  U_cont := E.utilityOf_continuous
  U_qc := fun i => (E.utilityOf_concave i).quasiconcaveOn
  ω := E.endowment
  ω_pos := by
    intro i s
    cases s with
    | inl g => exact E.omega_pos i g
    | inr k => exact E.theta_pos i k
  θ := fun _ j => Empty.elim j
  θ_nonneg := fun _ j => Empty.elim j
  θ_sum := fun j => Empty.elim j
  Y := fun j => Empty.elim j
  Y_compact := fun j => Empty.elim j
  Y_convex := fun j => Empty.elim j
  Y_zero := fun j => Empty.elim j
  M := 0
  M_nonneg := le_rfl

end ClaimEconomy

/-- Value of a root-goods bundle at root spot prices. -/
def rootValue (p : G -> ℝ) (x : G -> ℝ) : ℝ :=
  ∑ g, p g * x g

/-- Value of a claim portfolio at claim prices. -/
def claimPortfolioValue (q : K -> ℝ) (alpha : K -> ℝ) : ℝ :=
  ∑ k, q k * alpha k

theorem val_extended (P z : G ⊕ K -> ℝ) :
    MaximumTheorem.val P z
      = rootValue (fun g => P (Sum.inl g)) (fun g => z (Sum.inl g))
        + claimPortfolioValue (fun k => P (Sum.inr k))
            (fun k => z (Sum.inr k)) := by
  unfold MaximumTheorem.val rootValue claimPortfolioValue
  rw [Fintype.sum_sum_type]

theorem rootValue_indicator (p x : G -> ℝ) (g0 : G) (t : ℝ) :
    rootValue p (fun g => x g + if g = g0 then t else 0)
      = rootValue p x + p g0 * t := by
  unfold rootValue
  calc (∑ g, p g * (x g + if g = g0 then t else 0))
      = ∑ g, (p g * x g + if g = g0 then p g0 * t else 0) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        by_cases h : g = g0
        · subst h
          simp
          ring
        · simp [h]
    _ = (∑ g, p g * x g)
        + ∑ g, (if g = g0 then p g0 * t else 0) :=
        Finset.sum_add_distrib
    _ = (∑ g, p g * x g) + p g0 * t := by simp

theorem claimPortfolioValue_indicator (q alpha : K -> ℝ)
    (k0 : K) (t : ℝ) :
    claimPortfolioValue q (fun k => alpha k + if k = k0 then t else 0)
      = claimPortfolioValue q alpha + q k0 * t := by
  unfold claimPortfolioValue
  calc (∑ k, q k * (alpha k + if k = k0 then t else 0))
      = ∑ k, (q k * alpha k + if k = k0 then q k0 * t else 0) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases h : k = k0
        · subst h
          simp
          ring
        · simp [h]
    _ = (∑ k, q k * alpha k)
        + ∑ k, (if k = k0 then q k0 * t else 0) :=
        Finset.sum_add_distrib
    _ = (∑ k, q k * alpha k) + q k0 * t := by simp

namespace ClaimEconomy

variable (E : ClaimEconomy I K D G)

/-- **Endogenous claim-trade equilibrium on a depth-one shock tree.**
Root spot prices and claim prices are positive and jointly
normalised; holdings are chosen at the root and clear exactly;
root goods clear exactly; budgets bind; optimality is joint over
root consumption and holdings; aggregate child consumption equals
child endowments plus the full supplied dividend bundles. -/
theorem claim_trade_equilibrium_exists :
    ∃ (p : G -> ℝ) (q : K -> ℝ) (x : I -> G -> ℝ)
      (alpha : I -> K -> ℝ),
      (∀ g, 0 < p g) ∧ (∀ k, 0 < q k) ∧
      (∑ g, p g) + (∑ k, q k) = 1 ∧
      (∀ i g, 0 ≤ x i g) ∧ (∀ i k, 0 ≤ alpha i k) ∧
      (∀ i, rootValue p (x i) + claimPortfolioValue q (alpha i)
        = rootValue p (E.omega i)
          + claimPortfolioValue q (E.theta i)) ∧
      (∀ i (x' : G -> ℝ) (alpha' : K -> ℝ),
        (∀ g, 0 ≤ x' g) -> (∀ k, 0 ≤ alpha' k) ->
        rootValue p x' + claimPortfolioValue q alpha'
          ≤ rootValue p (E.omega i)
            + claimPortfolioValue q (E.theta i) ->
        E.U i (E.plan i x' alpha') ≤ E.U i (E.plan i (x i) (alpha i))) ∧
      (∀ g, ∑ i, x i g = ∑ i, E.omega i g) ∧
      (∀ k, ∑ i, alpha i k = 1) ∧
      (∀ d g, ∑ i, E.plan i (x i) (alpha i) (some d) g
        = (∑ i, E.childEndow i d g) + ∑ k, E.div k d g) ∧
      (∀ i, claimPortfolioValue q (alpha i)
          - claimPortfolioValue q (E.theta i)
        = rootValue p (E.omega i) - rootValue p (x i)) ∧
      (∑ i, (claimPortfolioValue q (alpha i)
          - claimPortfolioValue q (E.theta i))) = 0 := by
  obtain ⟨P, hP, z, y, _hy, hz, hclear, hcs⟩ :=
    E.toArrow.competitive_equilibrium
      (fun i => E.utilityOf_semistrict i)
      (fun i => E.utilityOf_nonsatiation i)
  set p : G -> ℝ := fun g => P (Sum.inl g) with hp_def
  set q : K -> ℝ := fun k => P (Sum.inr k) with hq_def
  set x : I -> G -> ℝ := fun i g => z i (Sum.inl g) with hx_def
  set alpha : I -> K -> ℝ := fun i k => z i (Sum.inr k) with halpha_def
  have hP_nonneg : ∀ s, 0 ≤ P s := hP.1
  have hP_sum : (∑ g, p g) + (∑ k, q k) = 1 := by
    have h := hP.2
    rw [Fintype.sum_sum_type] at h
    exact h
  have hx_nonneg : ∀ i g, 0 ≤ x i g :=
    fun i g => (hz i).1.1 (Sum.inl g)
  have halpha_nonneg : ∀ i k, 0 ≤ alpha i k :=
    fun i k => (hz i).1.1 (Sum.inr k)
  -- Wealth and budget in root-goods plus claims form.
  have hwealth : ∀ i, MaximumTheorem.val P (E.toArrow.ω i)
      + ∑ j : Empty, E.toArrow.θ i j
          * MaximumTheorem.val P (y j)
      = rootValue p (E.omega i)
        + claimPortfolioValue q (E.theta i) := by
    intro i
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rw [val_extended P (E.toArrow.ω i)]
    rfl
  have hbudget_le : ∀ i, rootValue p (x i)
      + claimPortfolioValue q (alpha i)
      ≤ rootValue p (E.omega i)
        + claimPortfolioValue q (E.theta i) := by
    intro i
    have h := (hz i).1.2
    rw [hwealth i] at h
    rwa [val_extended P (z i)] at h
  have hopt : ∀ i (x' : G -> ℝ) (alpha' : K -> ℝ),
      (∀ g, 0 ≤ x' g) -> (∀ k, 0 ≤ alpha' k) ->
      rootValue p x' + claimPortfolioValue q alpha'
        ≤ rootValue p (E.omega i)
          + claimPortfolioValue q (E.theta i) ->
      E.U i (E.plan i x' alpha')
        ≤ E.U i (E.plan i (x i) (alpha i)) := by
    intro i x' alpha' hx' halpha' hbud
    have hmem : Sum.elim x' alpha' ∈ ArrowDebreu.budgetU P
        (MaximumTheorem.val P (E.toArrow.ω i)
          + ∑ j : Empty, E.toArrow.θ i j
              * MaximumTheorem.val P (y j)) := by
      refine ⟨fun s => ?_, ?_⟩
      · cases s with
        | inl g => exact hx' g
        | inr k => exact halpha' k
      · rw [hwealth i, val_extended P (Sum.elim x' alpha')]
        simpa using hbud
    have h := (hz i).2 _ hmem
    exact h
  -- Positive prices from joint optimality.
  have hp_pos : ∀ g, 0 < p g := by
    intro g0
    refine lt_of_le_of_ne (hP_nonneg (Sum.inl g0)) ?_
    intro hzero
    obtain ⟨i⟩ := ‹Nonempty I›
    have hle := hopt i
      (fun g => x i g + if g = g0 then 1 else 0) (alpha i)
      (fun g => by
        split_ifs <;> linarith [hx_nonneg i g])
      (halpha_nonneg i)
      (by
        rw [rootValue_indicator p (x i) g0 1]
        have hpg : p g0 = 0 := hzero.symm
        rw [hpg]
        simp
        exact hbudget_le i)
    have hgt : E.U i (E.plan i (x i) (alpha i))
        < E.U i (E.plan i
            (fun g => x i g + if g = g0 then 1 else 0) (alpha i)) := by
      apply E.U_mono i
      · intro n g
        cases n with
        | none =>
            simp only [plan]
            split_ifs <;> linarith
        | some d =>
            simp [plan]
      · exact ⟨none, g0, by simp [plan]⟩
    linarith
  have hq_pos : ∀ k, 0 < q k := by
    intro k0
    refine lt_of_le_of_ne (hP_nonneg (Sum.inr k0)) ?_
    intro hzero
    obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨d0, g0, hdiv⟩ := E.div_pos_somewhere k0
    have hle := hopt i (x i)
      (fun k => alpha i k + if k = k0 then 1 else 0)
      (hx_nonneg i)
      (fun k => by
        split_ifs <;> linarith [halpha_nonneg i k])
      (by
        rw [claimPortfolioValue_indicator q (alpha i) k0 1]
        have hqk : q k0 = 0 := hzero.symm
        rw [hqk]
        simp
        exact hbudget_le i)
    have hgt : E.U i (E.plan i (x i) (alpha i))
        < E.U i (E.plan i (x i)
            (fun k => alpha i k + if k = k0 then 1 else 0)) := by
      apply E.U_mono i
      · intro n g
        cases n with
        | none => simp [plan]
        | some d =>
            simp only [plan, childConsumption]
            refine add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_)
            by_cases h : k = k0
            · subst h
              simp only [ite_true]
              have hdiv := E.div_nonneg k d g
              nlinarith [halpha_nonneg i k, hdiv]
            · simp [h]
      · refine ⟨some d0, g0, ?_⟩
        simp only [plan, childConsumption]
        have hsum : (∑ k, (alpha i k + if k = k0 then (1 : ℝ) else 0)
              * E.div k d0 g0)
            = (∑ k, alpha i k * E.div k d0 g0) + E.div k0 d0 g0 := by
          calc (∑ k, (alpha i k + if k = k0 then (1 : ℝ) else 0)
                * E.div k d0 g0)
              = ∑ k, (alpha i k * E.div k d0 g0
                  + if k = k0 then E.div k0 d0 g0 else 0) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                by_cases h : k = k0
                · subst h
                  simp
                  ring
                · simp [h]
            _ = (∑ k, alpha i k * E.div k d0 g0)
                + ∑ k, (if k = k0 then E.div k0 d0 g0 else 0) :=
                Finset.sum_add_distrib
            _ = (∑ k, alpha i k * E.div k d0 g0)
                + E.div k0 d0 g0 := by simp
        rw [hsum]
        linarith [hdiv]
    linarith
  -- Budget exhaustion from nonsatiation in the extended economy.
  have hbudget_eq : ∀ i, rootValue p (x i)
      + claimPortfolioValue q (alpha i)
      = rootValue p (E.omega i)
        + claimPortfolioValue q (E.theta i) := by
    intro i
    have h := ArrowDebreu.budget_binds (E.utilityOf i)
      (E.utilityOf_semistrict i) (E.utilityOf_nonsatiation i) P
      (MaximumTheorem.val P (E.toArrow.ω i)
        + ∑ j : Empty, E.toArrow.θ i j
            * MaximumTheorem.val P (y j))
      (z i) (hz i).1 (hz i).2
    rw [hwealth i, val_extended P (z i)] at h
    exact h
  -- Exact clearing from complementary slackness and positive prices.
  have hclear_exact : ∀ s, ∑ i, z i s = ∑ i, E.endowment i s := by
    intro s
    have h := hcs s
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h
    have hPpos : 0 < P s := by
      cases s with
      | inl g => exact hp_pos g
      | inr k => exact hq_pos k
    have hdiff : (∑ i, E.endowment i s) - ∑ i, z i s = 0 := by
      exact (mul_eq_zero.mp h).resolve_left hPpos.ne'
    linarith
  have hroot_clear : ∀ g, ∑ i, x i g = ∑ i, E.omega i g := by
    intro g
    have h := hclear_exact (Sum.inl g)
    simpa [endowment] using h
  have hclaim_clear : ∀ k, ∑ i, alpha i k = 1 := by
    intro k
    have h := hclear_exact (Sum.inr k)
    simp only [endowment, Sum.elim_inr] at h
    rw [E.theta_sum k] at h
    exact h
  have hchild_clear : ∀ d g,
      ∑ i, E.plan i (x i) (alpha i) (some d) g
        = (∑ i, E.childEndow i d g) + ∑ k, E.div k d g := by
    intro d g
    simp only [plan, childConsumption, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_mul, hclaim_clear k, one_mul]
  have hnet : ∀ i, claimPortfolioValue q (alpha i)
        - claimPortfolioValue q (E.theta i)
      = rootValue p (E.omega i) - rootValue p (x i) := by
    intro i
    have h := hbudget_eq i
    linarith
  have hnet_agg : (∑ i, (claimPortfolioValue q (alpha i)
        - claimPortfolioValue q (E.theta i))) = 0 := by
    have h1 : ∑ i, claimPortfolioValue q (alpha i) = ∑ k, q k := by
      unfold claimPortfolioValue
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum, hclaim_clear k, mul_one]
    have h2 : ∑ i, claimPortfolioValue q (E.theta i) = ∑ k, q k := by
      unfold claimPortfolioValue
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum, E.theta_sum k, mul_one]
    rw [Finset.sum_sub_distrib, h1, h2, sub_self]
  exact ⟨p, q, x, alpha, hp_pos, hq_pos, hP_sum, hx_nonneg,
    halpha_nonneg, hbudget_eq, hopt, hroot_clear, hclaim_clear,
    hchild_clear, hnet, hnet_agg⟩

end ClaimEconomy

/-! ### Witness: trade actually happens -/

/-- Two households, one sector, two child shocks, one good.
Household zero weights the root heavily, household one weights the
children heavily. Initial holdings are one half each. -/
def witnessEconomy : ClaimEconomy (Fin 2) Unit Bool Unit where
  U := fun i c => if i = 0 then
      4 * c none () + c (some false) () + c (some true) ()
    else
      c none () + 2 * c (some false) () + 2 * c (some true) ()
  U_cont := by
    intro i
    by_cases h : i = 0 <;> simp only [h, ite_true, ite_false] <;> continuity
  U_concave := by
    intro i
    refine ⟨convex_univ, ?_⟩
    intro c _ c' _ a b _ _ _
    by_cases h : i = 0 <;>
      simp only [h, ite_true, ite_false, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] <;>
      apply le_of_eq <;> ring
  U_mono := by
    intro i c c' hle hlt
    obtain ⟨n, g, hn⟩ := hlt
    have h0 := hle none ()
    have hf := hle (some false) ()
    have ht := hle (some true) ()
    have hstrict : c none () < c' none ()
        ∨ c (some false) () < c' (some false) ()
        ∨ c (some true) () < c' (some true) () := by
      cases n with
      | none => exact Or.inl hn
      | some d =>
          cases d with
          | false => exact Or.inr (Or.inl hn)
          | true => exact Or.inr (Or.inr hn)
    by_cases h : i = 0 <;> simp only [h, ite_true, ite_false] <;>
      rcases hstrict with hs | hs | hs <;> linarith
  omega := fun _ _ => 1
  omega_pos := fun _ _ => one_pos
  childEndow := fun _ _ _ => 0
  childEndow_nonneg := fun _ _ _ => le_rfl
  theta := fun _ _ => 1 / 2
  theta_pos := fun _ _ => by norm_num
  theta_sum := by
    intro k
    norm_num [Fin.sum_univ_two]
  div := fun _ _ _ => 1
  div_nonneg := fun _ _ _ => zero_le_one
  div_pos_somewhere := fun _ => ⟨false, (), one_pos⟩

/-- Applying the headline to the witness economy forces holdings
`(0, 1)`: household zero sells its whole initial holding to
household one. Trade is positive and holdings differ from initial
holdings. No unique price is claimed. -/
theorem witness_claim_trade :
    ∃ (p : Unit -> ℝ) (q : Unit -> ℝ) (x : Fin 2 -> Unit -> ℝ)
      (alpha : Fin 2 -> Unit -> ℝ),
      (∀ g, 0 < p g) ∧ (∀ k, 0 < q k) ∧
      alpha 0 () = 0 ∧ alpha 1 () = 1 ∧
      alpha ≠ witnessEconomy.theta ∧
      (∀ k, ∑ i, alpha i k = 1) ∧
      (∀ i, rootValue p (x i)
          + claimPortfolioValue q (alpha i)
        = rootValue p (witnessEconomy.omega i)
          + claimPortfolioValue q
              (witnessEconomy.theta i)) := by
  obtain ⟨p, q, x, alpha, hp, hq, _hsum, hx0, ha0, hbudget, hopt,
    _hroot, hclaim, _hchild, _hnet, _hnetagg⟩ :=
    witnessEconomy.claim_trade_equilibrium_exists
  have hpp : 0 < p () := hp ()
  have hqq : 0 < q () := hq ()
  have hclear : alpha 0 () + alpha 1 () = 1 := by
    have h := hclaim ()
    rwa [Fin.sum_univ_two] at h
  have hbud : ∀ i, p () * x i () + q () * alpha i ()
      = p () + q () * (1 / 2) := by
    intro i
    have h := hbudget i
    simp [rootValue, claimPortfolioValue, witnessEconomy] at h
    linarith [h]
  have hutil : ∀ (i : Fin 2) (x' : Unit -> ℝ) (alpha' : Unit -> ℝ),
      witnessEconomy.U i (witnessEconomy.plan i x' alpha')
        = if i = 0 then 4 * x' () + 2 * alpha' ()
          else x' () + 4 * alpha' () := by
    intro i x' alpha'
    by_cases h : i = 0 <;>
      simp [witnessEconomy, ClaimEconomy.plan,
        ClaimEconomy.childConsumption, h] <;> ring
  have ha00 : alpha 0 () = 0 := by
    by_contra hne
    have ha0pos : 0 < alpha 0 () :=
      lt_of_le_of_ne (ha0 0 ()) (Ne.symm hne)
    -- Household zero sells half its holding and buys root goods.
    set eps := alpha 0 () / 2 with heps
    have hepspos : 0 < eps := by rw [heps]; linarith
    have hle0 := hopt 0
      (fun _ => x 0 () + q () * eps / p ())
      (fun _ => alpha 0 () - eps)
      (fun _ => by
        have : 0 ≤ q () * eps / p () :=
          div_nonneg (mul_nonneg hqq.le hepspos.le) hpp.le
        linarith [hx0 0 ()])
      (fun _ => by rw [heps]; linarith)
      (by
        simp only [rootValue, claimPortfolioValue,
          Finset.univ_unique, Finset.sum_singleton]
        show p () * (x 0 () + q () * eps / p ())
            + q () * (alpha 0 () - eps)
          ≤ p () * 1 + q () * (1 / 2)
        have hmul : p () * (q () * eps / p ()) = q () * eps := by
          field_simp
        have h := hbud 0
        rw [mul_add, hmul]
        linarith [h])
    rw [hutil 0, hutil 0] at hle0
    simp only [ite_true] at hle0
    have hratio : q () ≤ p () / 2 := by
      have h1 : 4 * (q () * eps / p ()) ≤ 2 * eps := by
        linarith [hle0]
      have h2 : q () * eps / p () ≤ eps / 2 := by linarith
      have h3 : q () * eps ≤ (eps / 2) * p () := by
        rw [div_le_iff₀ hpp] at h2
        linarith [h2]
      have h4 : q () * eps ≤ (p () / 2) * eps := by
        calc q () * eps ≤ (eps / 2) * p () := h3
          _ = (p () / 2) * eps := by ring
      exact le_of_mul_le_mul_right h4 hepspos
    -- Household one therefore holds no root goods: otherwise it
    -- would buy more claims.
    have hx10 : x 1 () = 0 := by
      by_contra hxne
      have hx1pos : 0 < x 1 () :=
        lt_of_le_of_ne (hx0 1 ()) (Ne.symm hxne)
      set eps1 := min 1 (p () * x 1 () / (2 * q ())) with heps1
      have heps1pos : 0 < eps1 := by
        rw [heps1]
        exact lt_min one_pos
          (div_pos (mul_pos hpp hx1pos) (by positivity))
      have hcost : q () * eps1 / p () ≤ x 1 () / 2 := by
        have hle : eps1 ≤ p () * x 1 () / (2 * q ()) :=
          min_le_right _ _
        rw [le_div_iff₀ (by positivity : (0:ℝ) < 2 * q ())] at hle
        rw [div_le_iff₀ hpp]
        nlinarith [hle, hpp, hqq, hx1pos]
      have hle1 := hopt 1
        (fun _ => x 1 () - q () * eps1 / p ())
        (fun _ => alpha 1 () + eps1)
        (fun _ => by linarith [hcost, hx1pos])
        (fun _ => by linarith [ha0 1 (), heps1pos.le])
        (by
          simp only [rootValue, claimPortfolioValue,
            Finset.univ_unique, Finset.sum_singleton]
          show p () * (x 1 () - q () * eps1 / p ())
              + q () * (alpha 1 () + eps1)
            ≤ p () * 1 + q () * (1 / 2)
          have hmul : p () * (q () * eps1 / p ()) = q () * eps1 := by
            field_simp
          have h := hbud 1
          rw [mul_sub, hmul]
          linarith [h])
      rw [hutil 1, hutil 1] at hle1
      norm_num at hle1
      have hgain : 4 * eps1 ≤ q () * eps1 / p () := by
        linarith [hle1]
      have hlt : q () * eps1 / p () < 4 * eps1 := by
        rw [div_lt_iff₀ hpp]
        nlinarith [hratio, heps1pos, hpp, hqq]
      linarith
    -- Its budget then contradicts the price ratio bound.
    have h1 := hbud 1
    rw [hx10] at h1
    have hpp_eq : p () = q () * (1 / 2 - alpha 0 ()) := by
      nlinarith [h1, hclear]
    have hlt : p () < q () / 2 := by
      rw [hpp_eq]
      nlinarith [mul_pos hqq ha0pos]
    linarith [hratio, hlt, hqq]
  have ha11 : alpha 1 () = 1 := by linarith [hclear, ha00]
  refine ⟨p, q, x, alpha, hp, hq, ha00, ha11, ?_, hclaim, hbudget⟩
  intro hEq
  have h := congrFun (congrFun hEq 0) ()
  rw [ha00] at h
  norm_num [witnessEconomy] at h

/-- NEGATIVE: initial holdings summing to one half cannot support
exact root clearing, exact claim clearing, budget exhaustion and a
positive claim price. Half the claim value is unpaid. -/
theorem theta_sum_NEGATIVE :
    ¬ ∃ (p q x0 x1 a0 a1 : ℝ), 0 < q ∧
      p * x0 + q * a0 = p * 1 + q * (1 / 4) ∧
      p * x1 + q * a1 = p * 1 + q * (1 / 4) ∧
      x0 + x1 = 2 ∧ a0 + a1 = 1 := by
  rintro ⟨p, q, x0, x1, a0, a1, hq, hb0, hb1, hroot, hclaim⟩
  have hsum : p * (x0 + x1) + q * (a0 + a1)
      = p * 2 + q * (1 / 2) := by
    linarith [hb0, hb1]
  rw [hroot, hclaim] at hsum
  linarith [hsum, hq]
end GeneralOwnershipClaimTrade

#print axioms GeneralOwnershipClaimTrade.ClaimEconomy.plan_affine
#print axioms GeneralOwnershipClaimTrade.ClaimEconomy.utilityOf_continuous
#print axioms GeneralOwnershipClaimTrade.ClaimEconomy.utilityOf_concave
#print axioms GeneralOwnershipClaimTrade.ClaimEconomy.utilityOf_semistrict
#print axioms GeneralOwnershipClaimTrade.ClaimEconomy.utilityOf_nonsatiation
#print axioms GeneralOwnershipClaimTrade.val_extended
#print axioms GeneralOwnershipClaimTrade.rootValue_indicator
#print axioms GeneralOwnershipClaimTrade.claimPortfolioValue_indicator
#print axioms GeneralOwnershipClaimTrade.ClaimEconomy.claim_trade_equilibrium_exists
#print axioms GeneralOwnershipClaimTrade.witness_claim_trade
#print axioms GeneralOwnershipClaimTrade.theta_sum_NEGATIVE
