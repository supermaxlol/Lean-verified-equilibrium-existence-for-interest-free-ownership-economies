/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteTreeHouse
import CompleteLoopVoteMarket
import CompleteLoopVoteCRRAExistence

/-!
# Votes on the event tree

Work in progress.
-/

namespace CompleteLoopVoteTree

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopTree
  CompleteLoopVoteTreeHouse CompleteLoopVoteMarket CompleteLoopVoteEconomy
  CompleteLoopVoteBallot CompleteLoopRationed CrraGeneralSigma
open CompleteLoopTreeRange (flat flat_cont flat_mono flat_sconc flat_eq flat_le exists_low
  exists_pos_le Btop_nonneg)

variable {Nd I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-! ## The economy -/

/-- **The voting economy on an event tree.** `lam n` is the levy at a node,
as a share of output there. `kap n` is one where financing is open and zero
where a failed repair has closed it, and `pr n` is the chance of the node. -/
structure VTree (Nd I κ J : Type*) [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] where
  tr : CompleteLoopTree.Tree Nd
  P : CanonicalPrimitives I κ J
  σ : I → ℝ
  ℓ : I → ℝ
  prod : Mkt
  lam : Nd → ℝ
  kap : Nd → ℝ
  pr : Nd → ℝ
  dc : ℝ
  bc : ℝ
  tlo : ℝ
  thi : ℝ
  cl : ℝ
  rule : VotingRulesOnMenu.VotingRule I

/-- What is decided at each node: capital carried out, capacity carried out,
the split of the levy, and the share of the useful investment. -/
abbrev Plan (Nd : Type*) := Nd → Fin 4 → ℝ

section Defs

variable (V : VTree Nd I κ J) (ρ : Nd → ℝ → ℝ) (z : Plan Nd)

/-- The households' side. `ut` is the utility used in the proof. -/
noncomputable def frame (ut : I → ℝ → ℝ) : TreeEcon Nd I where
  tr := V.tr
  K0 := V.P.K0
  R := fun _ _ => 0
  y := fun _ _ _ => 0
  F0 := fun j => V.P.x0 j * V.P.K0
  π := fun j n => V.P.β j ^ V.tr.rank n * V.pr n
  u := ut
  κ := V.kap
  dep := V.P.δ

/-- Another date can follow the node. -/
def Inner (n : Nd) : Prop := ∃ k, V.tr.par k = some n

/-- Capital at a node. The reading `ρ` is the identity in the economy, and
holds capital in a band inside the proof. -/
noncomputable def kN (n : Nd) : ℝ :=
  match V.tr.par n with
  | none => V.P.K0
  | some m => ρ m (z m 0)

/-- Capacity at a node. -/
noncomputable def cap (n : Nd) : ℝ :=
  match V.tr.par n with
  | none => capTot V.P
  | some m => z m 1

/-- Output at a node. -/
noncomputable def yN (n : Nd) : ℝ := V.prod.Y (cap V z n) (kN V ρ z n)
/-- Compute rent at a node. -/
noncomputable def rnN (n : Nd) : ℝ := V.prod.rn (cap V z n) (kN V ρ z n)
/-- The first call on the rent: what keeps capacity at the floor. -/
noncomputable def baseN (n : Nd) : ℝ := V.bc * max 0 (V.cl - (1 - V.dc) * cap V z n)
/-- The most useful investment: at most the rent, and never beyond the demand
of the next nodes, which all have the same capital. -/
noncomputable def topN (n : Nd) : ℝ :=
  min (rnN V ρ z n) (V.bc * max 0 (V.prod.D (ρ n (z n 0)) - (1 - V.dc) * cap V z n))
open Classical in
/-- Investment at a node when the voted share is `θ`. Nothing is invested at
a last date. -/
noncomputable def spN (n : Nd) (θ : ℝ) : ℝ :=
  if Inner V n then baseN V z n + θ * (topN V ρ z n - baseN V z n) else 0
/-- Investment at a node. -/
noncomputable def iN (n : Nd) : ℝ := spN V ρ z n (z n 3)
/-- Capital income: capital's share less its part of the levy, the rent that
is paid out, and undepreciated capital. -/
noncomputable def capI (n : Nd) : ℝ :=
  (V.prod.α - z n 2 * V.lam n) * yN V ρ z n + (rnN V ρ z n - iN V ρ z n)
    + (1 - V.P.δ) * kN V ρ z n
/-- Net wages, labour's part of the levy taken out. -/
noncomputable def wgN (n : Nd) : ℝ := (V.prod.ω - (1 - z n 2) * V.lam n) * yN V ρ z n
/-- **The returns and incomes** the households face. -/
noncomputable def nums : (Nd → ℝ) × (I → Nd → ℝ) :=
  (fun n => capI V ρ z n / kN V ρ z n, fun j n => V.ℓ j * wgN V ρ z n)

open Classical in
/-- Capacity that a node carries out. -/
noncomputable def capOut (n : Nd) : ℝ :=
  if Inner V n then (1 - V.dc) * cap V z n + iN V ρ z n / V.bc else V.cl

end Defs

/-! ## Votes -/

section Votes

variable (V : VTree Nd I κ J) (ρ : Nd → ℝ → ℝ) (z : Plan Nd) (a : I → Nd → ℝ)

/-- Household `j`'s share of the claims brought into a node. -/
noncomputable def xN (n : Nd) (j : I) : ℝ :=
  ain (frame V fun j => crraUtility (V.σ j)) j (a j) n / kN V ρ z n

/-- `k` is `n` or comes after it. -/
inductive Below (tr : CompleteLoopTree.Tree Nd) (n : Nd) : Nd → Prop
  | refl : Below tr n n
  | step {m k : Nd} : Below tr n m → tr.par k = some m → Below tr n k

variable [Fintype Nd]

/-- **Household `j` gains when its incomes become `y'`.** From node `n` on it
has a plan that keeps the limits, consumes a positive amount everywhere, and
gives strictly more expected utility than its plan in force. What it did
elsewhere on the tree stays. -/
def Gains (j : I) (n : Nd) (r : Nd → ℝ) (y y' : I → Nd → ℝ) : Prop :=
  ∃ b, Limits (frame V fun j => crraUtility (V.σ j)) j b ∧
    (∀ k, ¬ Below V.tr n k → b k = a j k) ∧
    (∀ k, 0 < cN (frame V fun j => crraUtility (V.σ j)) r y' j b k) ∧
    uN (frame V fun j => crraUtility (V.σ j)) (V.σ j) r y j (a j)
      < uN (frame V fun j => crraUtility (V.σ j)) (V.σ j) r y' j b

open Classical in
/-- Incomes when the split at node `n` becomes `τ`: each household's part of
the levy there changes. -/
noncomputable def ySplit (n : Nd) (τ : ℝ) (j : I) (k : Nd) : ℝ :=
  (nums V ρ z).2 j k
    + if k = n then (τ - z n 2) * (V.lam n * yN V ρ z n) * (V.ℓ j - xN V ρ z a n j) else 0

/-- Household `j`'s income from output and rent at node `k`, if capacity
there were `C`. -/
noncomputable def incN (j : I) (k : Nd) (C : ℝ) : ℝ :=
  xN V ρ z a k j * ((V.prod.α - z k 2 * V.lam k) * V.prod.Y C (kN V ρ z k)
      + V.prod.rn C (kN V ρ z k))
    + V.ℓ j * ((V.prod.ω - (1 - z k 2) * V.lam k) * V.prod.Y C (kN V ρ z k))

/-- Capacity carried out of `n` when the investment share there is `θ`. -/
noncomputable def capTh (n : Nd) (θ : ℝ) : ℝ :=
  (1 - V.dc) * cap V z n + spN V ρ z n θ / V.bc

open Classical in
/-- Incomes when the investment share at node `n` becomes `θ`: the owners of
claims pay for it there, and incomes at the next nodes move with capacity. -/
noncomputable def yInv (n : Nd) (θ : ℝ) (j : I) (k : Nd) : ℝ :=
  (nums V ρ z).2 j k
    + ((if k = n then xN V ρ z a n j * (iN V ρ z n - spN V ρ z n θ) else 0)
      + if V.tr.par k = some n then
          incN V ρ z a j k (capTh V ρ z n θ) - incN V ρ z a j k (capTh V ρ z n (z n 3)) else 0)

/-- **A coalition carries a change** when it is decisive under the rule and
every member gains. -/
def Moves (n : Nd) (y' : I → Nd → ℝ) : Prop :=
  ∃ G : Finset I, VotingPower.Decisive (V.rule.weights (xN V ρ z a n)) V.rule.quota G ∧
    ∀ i ∈ G, Gains V a i n (nums V ρ z).1 (nums V ρ z).2 y'

/-- **A vote equilibrium on the tree**, under the reading `ρ`. -/
structure VoteEq : Prop where
  /-- each plan is best against the risk, among plans that never borrow -/
  best : ∀ j, BestN (frame V fun j => crraUtility (V.σ j)) (V.σ j) (nums V ρ z).1 (nums V ρ z).2 j (a j)
  /-- capital carried out is the claims carried out -/
  clear : ∀ n, z n 0 = ∑ j, a j n
  /-- capacity is what the floor rule and the voted investment build -/
  build : ∀ n, z n 1 = capOut V ρ z n
  split_mem : ∀ n, z n 2 ∈ Set.Icc V.tlo V.thi
  share_mem : ∀ n, z n 3 ∈ Set.Icc (0 : ℝ) 1
  /-- no split beats the one in force -/
  split_unbeaten : ∀ n, ∀ τ ∈ Set.Icc V.tlo V.thi, ¬ Moves V ρ z a n (ySplit V ρ z a n τ)
  /-- no investment share beats the one in force -/
  invest_unbeaten : ∀ n, ∀ θ ∈ Set.Icc (0 : ℝ) 1, ¬ Moves V ρ z a n (yInv V ρ z a n θ)

end Votes

/-! ## Conditions -/

/-- **The standing conditions.** `ψ n` is the least capital carried out of a
node, `mm` is a level below all of them, `M` is the most capital and `ch` the
most capacity. -/
structure VHypT [Fintype Nd] (V : VTree Nd I κ J) (lbar mm M ch : ℝ) (ψ : Nd → ℝ) : Prop where
  reg : Regular V.P
  mreg : MktReg V.prod
  σ_gt_one : ∀ j, 1 < V.σ j
  ℓ_pos : ∀ j, 0 < V.ℓ j
  ℓ_sum : ∑ j, V.ℓ j = 1
  δ_nonneg : 0 ≤ V.P.δ
  lam_nonneg : ∀ n, 0 ≤ V.lam n
  lam_le : ∀ n, V.lam n ≤ lbar
  kap_open : ∀ n, V.kap n = 0 ∨ V.kap n = 1
  pr_pos : ∀ n, 0 < V.pr n
  dc_nonneg : 0 ≤ V.dc
  dc_lt_one : V.dc < 1
  bc_pos : 0 < V.bc
  tlo_nonneg : 0 ≤ V.tlo
  tlo_le : V.tlo ≤ V.thi
  thi_le_one : V.thi ≤ 1
  cap_ok : V.thi * lbar < V.prod.α
  wage_ok : (1 - V.tlo) * lbar < V.prod.ω
  quota : 1 / 2 ≤ V.rule.quota
  weights_cont : ∀ j, Continuous fun x => V.rule.weights x j
  mm_pos : 0 < mm
  mm_le : mm ≤ V.P.K0
  le_M : V.P.K0 ≤ M
  ψ_ge : ∀ n, mm ≤ ψ n
  ψ_le : ∀ n, ψ n ≤ M
  cl_pos : 0 < V.cl
  cl_le : V.cl ≤ capTot V.P
  le_ch : capTot V.P ≤ ch
  demand_ch : V.prod.D M ≤ ch
  cl_demand : V.cl ≤ (1 - V.dc) * V.prod.D mm
  floor_rent : (V.prod.uc / (1 - V.dc) + V.bc * V.dc) * V.cl
    ≤ V.prod.γ * (V.prod.bs mm * V.cl ^ V.prod.g)

/-- The reading that holds capital in the band. -/
noncomputable def hold (ψ : Nd → ℝ) (M : ℝ) (n : Nd) (x : ℝ) : ℝ := max (ψ n) (min x M)

/-- **The range, as one named input.** In every vote equilibrium read in the
band, capital carried out of a node with a next date is in the band. -/
def RangeIn [Fintype Nd] (V : VTree Nd I κ J) (ψ : Nd → ℝ) (M : ℝ) : Prop :=
  ∀ z a, VoteEq V (hold ψ M) z a → ∀ n, Inner V n → ψ n ≤ z n 0 ∧ z n 0 ≤ M

/-! ## Facts on the box -/

/-- Capacity, the split and the share are in their ranges. -/
def ZBox (V : VTree Nd I κ J) (MM ch : ℝ) : Set (Plan Nd) :=
  {z | ∀ n, z n 0 ∈ Set.Icc 0 MM ∧ z n 1 ∈ Set.Icc V.cl ch ∧ z n 2 ∈ Set.Icc V.tlo V.thi ∧
    z n 3 ∈ Set.Icc (0 : ℝ) 1}

section Facts

variable [Fintype Nd] {V : VTree Nd I κ J} {lbar mm M ch MM : ℝ} {ψ : Nd → ℝ}
  (h : VHypT V lbar mm M ch ψ)
include h

theorem mm_le_M : mm ≤ M := h.mm_le.trans h.le_M

theorem hold_mem (n : Nd) (x : ℝ) : mm ≤ hold ψ M n x ∧ hold ψ M n x ≤ M :=
  ⟨(h.ψ_ge n).trans (le_max_left _ _), max_le (h.ψ_le n) (min_le_right _ _)⟩

theorem kN_mem (z : Plan Nd) (n : Nd) :
    mm ≤ kN V (hold ψ M) z n ∧ kN V (hold ψ M) z n ≤ M := by
  unfold kN
  rcases V.tr.par n with _ | m
  · exact ⟨h.mm_le, h.le_M⟩
  · exact hold_mem h m _

theorem kN_pos (z : Plan Nd) (n : Nd) : 0 < kN V (hold ψ M) z n :=
  h.mm_pos.trans_le (kN_mem h z n).1

theorem lbar_nonneg [Nonempty Nd] : 0 ≤ lbar := by
  obtain ⟨n⟩ := (inferInstance : Nonempty Nd)
  exact (h.lam_nonneg n).trans (h.lam_le n)

variable {z : Plan Nd} (hz : z ∈ ZBox V MM ch)
include hz

theorem cap_mem (n : Nd) : V.cl ≤ cap V z n ∧ cap V z n ≤ ch := by
  unfold cap
  rcases V.tr.par n with _ | m
  · exact ⟨h.cl_le, h.le_ch⟩
  · exact (hz m).2.1

theorem cap_pos (n : Nd) : 0 < cap V z n := h.cl_pos.trans_le (cap_mem h hz n).1

theorem yN_pos (n : Nd) : 0 < yN V (hold ψ M) z n :=
  h.mreg.Y_pos (cap_pos h hz n) (kN_pos h z n)

theorem split_pos (n : Nd) : V.prod.α - V.thi * lbar ≤ V.prod.α - z n 2 * V.lam n ∧
    V.prod.ω - (1 - V.tlo) * lbar ≤ V.prod.ω - (1 - z n 2) * V.lam n ∧
    0 < V.prod.α - z n 2 * V.lam n ∧ 0 < V.prod.ω - (1 - z n 2) * V.lam n := by
  have hτ := (hz n).2.2.1
  have hl := h.lam_nonneg n
  have hl' := h.lam_le n
  have hthi := h.thi_le_one
  have h0 : 0 ≤ V.thi := h.tlo_nonneg.trans h.tlo_le
  have h1 : z n 2 * V.lam n ≤ V.thi * lbar := mul_le_mul hτ.2 hl' hl h0
  have h2 : (1 - z n 2) * V.lam n ≤ (1 - V.tlo) * lbar :=
    mul_le_mul (by linarith [hτ.1]) hl' hl (by linarith [h.tlo_le])
  exact ⟨by linarith, by linarith, by linarith [h.cap_ok], by linarith [h.wage_ok]⟩

theorem rnN_bounds (n : Nd) : 0 ≤ rnN V (hold ψ M) z n ∧
    rnN V (hold ψ M) z n ≤ V.prod.γ * yN V (hold ψ M) z n :=
  ⟨h.mreg.rn_nonneg (cap_pos h hz n) (kN_pos h z n), rn_le h.mreg (cap_pos h hz n) (kN_pos h z n)⟩

omit hz in
theorem baseN_nonneg (z : Plan Nd) (n : Nd) : 0 ≤ baseN V z n :=
  mul_nonneg h.bc_pos.le (le_max_left _ _)

/-- **The rent covers the floor** at every node. -/
theorem base_le_rent (n : Nd) : baseN V z n ≤ rnN V (hold ψ M) z n := by
  have hd : 0 < 1 - V.dc := by linarith [h.dc_lt_one]
  have hC := cap_pos h hz n
  have hK := kN_pos h z n
  have hKm := (kN_mem h z n).1
  unfold baseN
  rcases le_total (V.cl - (1 - V.dc) * cap V z n) 0 with hs | hs
  · rw [max_eq_left hs, mul_zero]; exact (rnN_bounds h hz n).1
  · rw [max_eq_right hs]
    have hCle : cap V z n ≤ V.cl / (1 - V.dc) := by rw [le_div_iff₀ hd]; linarith
    have hdem : cap V z n ≤ V.prod.D (kN V (hold ψ M) z n) := by
      refine hCle.trans (le_trans ?_ (h.mreg.D_mono h.mm_pos hKm))
      rw [div_le_iff₀ hd]; linarith [h.cl_demand]
    have e : rnN V (hold ψ M) z n = V.prod.γ * (V.prod.bs (kN V (hold ψ M) z n)
        * cap V z n ^ V.prod.g) - V.prod.uc * cap V z n := by
      unfold rnN
      rw [h.mreg.rn_eq hC hK, h.mreg.Y_binding hC hK hdem, min_eq_right hdem]
    have h1 : V.prod.bs mm * V.cl ^ V.prod.g
        ≤ V.prod.bs (kN V (hold ψ M) z n) * cap V z n ^ V.prod.g :=
      mul_le_mul (h.mreg.bs_mono h.mm_pos hKm)
        (Real.rpow_le_rpow h.cl_pos.le (cap_mem h hz n).1 (h.mreg.γ_pos.le.trans h.mreg.γ_le_g))
        (Real.rpow_nonneg h.cl_pos.le _) (h.mreg.bs_pos hK).le
    have h2 := mul_le_mul_of_nonneg_left h1 h.mreg.γ_pos.le
    have hu : 0 < V.prod.uc := h.mreg.uc_pos
    have h3 := mul_le_mul_of_nonneg_left hCle hu.le
    have h4 : V.prod.uc * (V.cl / (1 - V.dc)) = V.prod.uc / (1 - V.dc) * V.cl := by ring
    have h5 : V.bc * (V.cl - (1 - V.dc) * cap V z n) ≤ V.bc * V.dc * V.cl := by
      have h6 := mul_le_mul_of_nonneg_left (cap_mem h hz n).1 hd.le
      have := mul_le_mul_of_nonneg_left
        (show V.cl - (1 - V.dc) * cap V z n ≤ V.dc * V.cl by linarith) h.bc_pos.le
      linarith
    rw [e]
    linarith [h.floor_rent]

theorem base_le_top (n : Nd) : baseN V z n ≤ topN V (hold ψ M) z n := by
  refine le_min (base_le_rent h hz n) (mul_le_mul_of_nonneg_left ?_ h.bc_pos.le)
  refine max_le_max le_rfl (sub_le_sub_right ?_ _)
  refine le_trans ?_ (h.mreg.D_mono h.mm_pos (hold_mem h n _).1)
  have h1 := (h.mreg.D_pos h.mm_pos).le
  nlinarith [h.cl_demand, mul_nonneg h.dc_nonneg h1]

theorem spN_bounds (n : Nd) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ spN V (hold ψ M) z n θ ∧ spN V (hold ψ M) z n θ ≤ rnN V (hold ψ M) z n ∧
      (Inner V n → baseN V z n ≤ spN V (hold ψ M) z n θ ∧
        spN V (hold ψ M) z n θ ≤ topN V (hold ψ M) z n) := by
  have h1 := base_le_top h hz n
  have h2 := baseN_nonneg h z n
  have h3 : topN V (hold ψ M) z n ≤ rnN V (hold ψ M) z n := min_le_left _ _
  have h4 := mul_nonneg hθ.1 (sub_nonneg.mpr h1)
  have h5 := mul_le_mul_of_nonneg_right hθ.2 (sub_nonneg.mpr h1)
  by_cases hi : Inner V n
  · have e : spN V (hold ψ M) z n θ
        = baseN V z n + θ * (topN V (hold ψ M) z n - baseN V z n) := by
      unfold spN; exact ite_eq_left hi
    rw [e]
    exact ⟨by linarith, by linarith, fun _ => ⟨by linarith, by linarith⟩⟩
  · have e : spN V (hold ψ M) z n θ = 0 := by unfold spN; exact ite_eq_right hi
    rw [e]
    exact ⟨le_rfl, (rnN_bounds h hz n).1, fun hh => absurd hh hi⟩

/-- Capacity carried out stays in its range. -/
theorem capOut_mem (n : Nd) : V.cl ≤ capOut V (hold ψ M) z n ∧ capOut V (hold ψ M) z n ≤ ch := by
  have hb := h.bc_pos
  by_cases hi : Inner V n
  · have e : capOut V (hold ψ M) z n
        = (1 - V.dc) * cap V z n + iN V (hold ψ M) z n / V.bc := by
      unfold capOut; exact ite_eq_left hi
    obtain ⟨-, -, h3⟩ := spN_bounds h hz n (hz n).2.2.2
    obtain ⟨h3, h4⟩ := h3 hi
    rw [e]
    constructor
    · have h5 : V.cl - (1 - V.dc) * cap V z n ≤ iN V (hold ψ M) z n / V.bc := by
        rw [le_div_iff₀ hb]
        refine le_trans ?_ h3
        unfold baseN
        have := mul_le_mul_of_nonneg_left (le_max_right 0 (V.cl - (1 - V.dc) * cap V z n)) hb.le
        linarith
      linarith
    · have h5 : iN V (hold ψ M) z n / V.bc
          ≤ max 0 (V.prod.D (hold ψ M n (z n 0)) - (1 - V.dc) * cap V z n) := by
        rw [div_le_iff₀ hb]
        have h6 : topN V (hold ψ M) z n ≤ V.bc * _ := min_le_right _ _
        unfold iN
        linarith
      have hD : V.prod.D (hold ψ M n (z n 0)) ≤ ch :=
        (h.mreg.D_mono (h.mm_pos.trans_le (hold_mem h n _).1) (hold_mem h n _).2).trans h.demand_ch
      rcases le_total (V.prod.D (hold ψ M n (z n 0)) - (1 - V.dc) * cap V z n) 0 with h7 | h7
      · rw [max_eq_left h7] at h5
        have := mul_nonneg h.dc_nonneg (cap_pos h hz n).le
        linarith [(cap_mem h hz n).2]
      · rw [max_eq_right h7] at h5
        linarith
  · have e : capOut V (hold ψ M) z n = V.cl := by unfold capOut; exact ite_eq_right hi
    rw [e]; exact ⟨le_rfl, h.cl_le.trans h.le_ch⟩

/-- Less capacity than the next nodes want, if there is anything useful to
build. -/
theorem capTh_dem {n : Nd} (hi : Inner V n)
    (hJ : 0 < topN V (hold ψ M) z n - baseN V z n) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    0 < capTh V (hold ψ M) z n θ ∧
      capTh V (hold ψ M) z n θ ≤ V.prod.D (hold ψ M n (z n 0)) := by
  have hb := h.bc_pos
  obtain ⟨h1, -, h2⟩ := spN_bounds h hz n hθ
  obtain ⟨-, h2⟩ := h2 hi
  have h3 : topN V (hold ψ M) z n
      ≤ V.bc * max 0 (V.prod.D (hold ψ M n (z n 0)) - (1 - V.dc) * cap V z n) := min_le_right _ _
  have hpos : 0 < V.prod.D (hold ψ M n (z n 0)) - (1 - V.dc) * cap V z n := by
    by_contra hn
    rw [max_eq_left (not_lt.mp hn), mul_zero] at h3
    linarith [baseN_nonneg h z n]
  rw [max_eq_right hpos.le] at h3
  constructor
  · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith [h.dc_lt_one]) (cap_pos h hz n))
      (div_nonneg h1 hb.le)
  · have : spN V (hold ψ M) z n θ / V.bc
        ≤ V.prod.D (hold ψ M n (z n 0)) - (1 - V.dc) * cap V z n := by
      rw [div_le_iff₀ hb]; linarith
    unfold capTh; linarith

end Facts

end CompleteLoopVoteTree
