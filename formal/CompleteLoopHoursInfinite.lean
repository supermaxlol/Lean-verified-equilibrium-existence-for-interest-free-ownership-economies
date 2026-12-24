/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopTreeProductionInfinite
import CompleteLoopHoursTree

/-!
# Chosen hours on the infinite tree, from primitives

**Status: PROVED.**

`CompleteLoopHoursTree` shows that the economy at chosen hours is the tree
economy `prodTree` with output at chosen hours `YH`, compute rent `rentH` and
the cost of work added to the levy, and proves its `Prim`, `RentHyp` and both
output ratios. Those are exactly the inputs of
`CompleteLoopTreeRangeInfinite.infinite_conditions`, so the conditions `IHyp`
and the finite equilibria in one band follow, and
`CompleteLoopTreeInf.infinite_tree_equilibrium` gives the limit.

## Results

- PROVED `hours_infinite`: from technology, patience, the cost of work, the
  levy and the law of shocks, a band `[m, M]` and, for every law of shocks
  with rare closures and every levy rule, capital and plans of claims and
  hours such that at every node of the tree with no last date: capital is
  in the band; the labour and compute markets clear at the hours households
  choose; claims add up to capital on the way in and out; dues add up to the
  levy; goods balance, with compute's rent paid to claims; each household's
  joint plan is feasible, consumption exceeds the cost of work, the plan
  catches up with every feasible joint plan of claims and hours with positive
  consumption net of the cost of work, and its value converges.
- PROVED `goods_node_cl`: goods balance from clearing alone, any rent: the
  proof of `goods_node`, which uses only clearing.
- PROVED `yearly_hours_infinite`: yearly numbers, a cut of chance `1/4` after
  every history that closes financing, the next quiet date reopening it,
  positive compute rent, both households working. The equilibrium exists.
- NEGATIVE `levy_too_large_inf_NEGATIVE`: drop the bound on the levy and
  some household has no feasible joint plan at the root, whatever capital is.

## Gaps, named

- Curvature above one for every household; optimality is catching up among
  rival joint plans with positive net consumption; rival plans cannot
  borrow.
- The levy rule, the law of shocks and `ClosureRare` are inputs; the vote on
  the levy split is the hours worker's next piece, not joined here.
- Hours are those of `CompleteLoopHoursTree`: no wealth effect on hours,
  the levy on wages at a constant rate.
- Leaks, named. Compute capacity is fixed forever, with no wear and no
  cost; in the final theorem it must wear out and be paid for from the
  rent, as the votes do. The levy is counted as used up in goods balance,
  but the institution uses only its administration cost; the rest has no
  receiver here.
-/

namespace CompleteLoopHoursInfinite

open Filter Topology Finset
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopRationed
open CompleteLoopVoteEconomy CompleteLoopHours CompleteLoopHoursMarket CrraGeneralSigma
open CompleteLoopOneChain (Econ capI)
open CompleteLoopCapitalRange (Prim)
open CompleteLoopTree (TreeEcon Kof ain Vof capOf VA capA cnsA valA Feasible)
open CompleteLoopTreeEconomy (prodTree retN)
open CompleteLoopTreeRange (RentHyp lowK)
open CompleteLoopTreeInf (IHist itree dsum Xstar IHyp FinEq trunc emb dsum_mono' dsum_congr
  infinite_tree_equilibrium εf_pos)
open CompleteLoopTreeRangeInfinite (IChance ILevy ClosureRare infinite_conditions crraE crraE_eq)
open CompleteLoopHoursTree

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]

/-! ## Goods balance with clearing alone, any rent -/

section Goods

variable {Nd : Type*} {E : Econ I κ J} {rn : ℝ → ℝ} {tr : CompleteLoopTree.Tree Nd}
  {tx : Nd → ℝ → ℝ} {kap p : Nd → ℝ} {ut : I → ℝ → ℝ} {S : Nd → ℝ} {a : I → Nd → ℝ}

/-- **Goods balance at a node, with clearing alone and any rent (PROVED).**
The proof of `CompleteLoopTreeEconomy.goods_node`, which uses only clearing. -/
theorem goods_node_cl (hx : ∑ j, E.P.x0 j = 1) (hℓ : ∑ j, E.ℓ j = 1)
    (hcl : ∀ n, S n = ∑ j, a j n) (n : Nd)
    (hK : 0 < Kof (prodTree E rn tr tx kap p ut) S n) :
    ∑ j, cnsA (prodTree E rn tr tx kap p ut) S j (a j) n + S n
        + tx n (Kof (prodTree E rn tr tx kap p ut) S n)
        + (E.P.γ * E.Y (Kof (prodTree E rn tr tx kap p ut) S n)
          - rn (Kof (prodTree E rn tr tx kap p ut) S n))
      = E.Y (Kof (prodTree E rn tr tx kap p ut) S n)
        + (1 - E.P.δ) * Kof (prodTree E rn tr tx kap p ut) S n := by
  have hin := CompleteLoopTreeProductionInfinite.ain_total_cl (rn := rn) (tr := tr) (tx := tx)
    (kap := kap) (p := p) (ut := ut) hx hcl n
  set K := Kof (prodTree E rn tr tx kap p ut) S n with hKd
  have hret : retN E rn K * K = E.P.α * E.Y K + (1 - E.P.δ) * K + rn K := by
    unfold retN capI
    field_simp
  have hV : ∑ j, VA (prodTree E rn tr tx kap p ut) S j (a j) n
      = retN E rn K * K + ((1 - E.P.α - E.P.γ) * E.Y K - tx n K) := by
    show ∑ j, (retN E rn K * ain (prodTree E rn tr tx kap p ut) j (a j) n
      + E.ℓ j * ((1 - E.P.α - E.P.γ) * E.Y K - tx n K)) = _
    rw [sum_add_distrib, ← mul_sum, hin, ← sum_mul, hℓ, one_mul]
  unfold cnsA
  rw [sum_sub_distrib, hV, hcl n, hret]
  ring

end Goods


/-! ## Chosen hours on the infinite tree -/

section Hours

variable {S : Type*} [Fintype S]

/-- Value to depth `N` of a joint plan of claims and hours, with true CRRA
utility of consumption net of the cost of work. -/
noncomputable def valH (E : HEcon I κ J) (Tx : IHist S → ℝ → ℝ) (X pr : IHist S → ℝ) (j : I)
    (b h : IHist S → ℝ) (N : ℕ) : ℝ :=
  dsum N fun n => E.P.β j ^ n.1 * pr n
    * crraUtility (E.σ j) (consN E (itree S) Tx X j b h n - cost E.ψ (E.χ j) (h n))

variable {E : HEcon I κ J} (H : HReg E)
include H

omit [Fintype S] in
/-- The levy in the tree economy: the levy in goods plus the cost of work. -/
theorem levy_hours {lbar : ℝ} {Tx : IHist S → ℝ → ℝ} {kap : IHist S → ℝ}
    (hL : ILevy (treeE E) lbar Tx kap) :
    ILevy (treeE E) (lbar + workShare E) (fun n K => Tx n K + workShare E * YH E K) kap where
  kap_nonneg := hL.kap_nonneg
  kap_le := hL.kap_le
  tx_cont := fun n => (hL.tx_cont n).add (continuousOn_const.mul (YH_contOn H))
  tx_nonneg := fun n K hK => add_nonneg (hL.tx_nonneg n K hK)
    (mul_nonneg (workShare_nonneg H) (YH_pos H hK).le)
  tx_le := fun n K hK => by
    have : Tx n K ≤ lbar * YH E K := hL.tx_le n K hK
    show Tx n K + workShare E * YH E K ≤ (lbar + workShare E) * YH E K
    linarith

/-- **Chosen hours on the tree with no last date, from primitives (PROVED).**
From technology, patience, the cost of work, the levy and the law of shocks:
a band `[m, M]` and, for every law of shocks with rare closures and every
levy rule, capital and plans of claims and hours such that at every node of
the infinite tree
- capital is in the band; the labour and compute markets clear at the hours
  households choose; claims add up to capital on the way in and out; dues add
  up to the levy; goods balance, with compute's rent paid to claims;
- each household's joint plan is feasible, with consumption above the cost of
  work, and catches up with every feasible joint plan of claims and hours with
  positive consumption net of the cost of work; its value converges. -/
theorem hours_infinite [DecidableEq S] [DecidableEq J] [Nonempty I] [Nonempty S] {lbar : ℝ}
    (hσ : ∀ j, 1 < E.σ j) (hβ : ∀ j, E.P.β j < 1) (hδ : 0 < E.P.δ) (hδ1 : E.P.δ < 1)
    (he : ∀ j, 0 < E.e j) (hl : 0 ≤ lbar) (hroom : lbar - E.τ < nu E / (1 + E.ψ)) :
    ∃ m M, 0 < m ∧ m ≤ E.P.K0 ∧ E.P.K0 ≤ M ∧
      ∀ (Tx : IHist S → ℝ → ℝ) (kap pr : IHist S → ℝ) (q : ℝ), IChance kap pr q →
        ILevy (treeE E) lbar Tx kap → 0 ≤ q → q ≤ 1 → ClosureRare (treeE E) q →
        ∃ (X : IHist S → ℝ) (a : I → IHist S → ℝ),
          (∀ n,
            (lowK (treeE E) (itree S) kap m n ≤ KN E (itree S) X n ∧ KN E (itree S) X n ≤ M) ∧
            MarketProps E (KN E (itree S) X n) (capTot E.P) E.τ ∧
            ∑ j, inN E (itree S) j (a j) n = KN E (itree S) X n ∧ ∑ j, a j n = X n ∧
            ∑ j, duesN E (itree S) Tx X j n = Tx n (KN E (itree S) X n) ∧
            ∑ j, consN E (itree S) Tx X j (a j) (hN E (itree S) X j) n + X n
                + Tx n (KN E (itree S) X n)
                + uc E.P * min (computeAt (atL E.P (LN E (KN E (itree S) X n)))
                    (KN E (itree S) X n)) (capTot E.P)
              = YH E (KN E (itree S) X n) + (1 - E.P.δ) * KN E (itree S) X n) ∧
          ∀ j, JointFeas E (itree S) Tx X kap j (a j) (hN E (itree S) X j) ∧
            (∀ n, 0 < consN E (itree S) Tx X j (a j) (hN E (itree S) X j) n
              - cost E.ψ (E.χ j) (hN E (itree S) X j n)) ∧
            (∀ b h, JointFeas E (itree S) Tx X kap j b h →
              (∀ n, 0 < consN E (itree S) Tx X j b h n - cost E.ψ (E.χ j) (h n)) →
              ∀ ε > 0, ∀ᶠ N in atTop,
                valH E Tx X pr j b h N ≤ valH E Tx X pr j (a j) (hN E (itree S) X j) N + ε) ∧
            ∃ v, Tendsto (fun N => valH E Tx X pr j (a j) (hN E (itree S) X j) N) atTop (𝓝 v) := by
  have p := treeE_prim H hσ hβ hl hroom
  obtain ⟨m, M, h1, h2, h3, hall⟩ := infinite_conditions (S := S) p (rentH_hyp H) hδ hδ1
    (fun j => div_pos (eff_pos H (he j)) (Th_pos H)) hσ (YH_ratio_zero H) (YH_ratio_inf H)
  refine ⟨m, M, h1, h2, h3, fun Tx kap pr q hch hL hq0 hq1 hrare => ?_⟩
  obtain ⟨Hy, hfin⟩ := hall _ kap pr q hch (levy_hours H hL) hq0 hq1 hrare
  choose d hd hdd Sp a hFE hband using fun T : ℕ => hfin T (1 / ((T : ℝ) + 1)) (by positivity)
  have hd0 : Tendsto d atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun T => (hd T).le) hdd
  obtain ⟨astar, hK, hF, hfl, hC, hV⟩ := infinite_tree_equilibrium Hy hd hd0 hFE hband
  set X := Xstar astar with hX
  have hband' : ∀ n, lowK (treeE E) (itree S) kap m n ≤ KN E (itree S) X n
      ∧ KN E (itree S) X n ≤ M := hK
  have hKp : ∀ n, 0 < KN E (itree S) X n := fun n => (Hy.m_pos n).trans_le (hband' n).1
  have hcns : ∀ (ut : I → ℝ → ℝ) j b n, cnsA (hoursTree E (itree S) Tx kap pr ut) X j b n
      = consN E (itree S) Tx X j b (hN E (itree S) X j) n
        - cost E.ψ (E.χ j) (hN E (itree S) X j n) := by
    intro ut j b n
    unfold cnsA
    rw [VA_eq H ut j b n (hKp n)]
    unfold resN; ring
  have hcl : ∀ n, X n = ∑ j, astar j n := fun n => rfl
  have hpa : ∀ j n, 0 < cnsA (hoursTree E (itree S) Tx kap pr fun j => crraE (E.σ j)) X j (astar j) n :=
    fun j n => lt_of_lt_of_le (εf_pos Hy j n) (hfl j n)
  have hterm : ∀ j n, E.P.β j ^ n.1 * pr n
        * crraE (E.σ j) (cnsA (hoursTree E (itree S) Tx kap pr fun j => crraE (E.σ j)) X j (astar j) n)
      = E.P.β j ^ n.1 * pr n * crraUtility (E.σ j) (consN E (itree S) Tx X j (astar j)
          (hN E (itree S) X j) n - cost E.ψ (E.χ j) (hN E (itree S) X j n)) := fun j n => by
    rw [crraE_eq (hpa j n), hcns]
  refine ⟨X, astar, fun n => ⟨hband' n, market_clears H (hKp n) (capTot_pos H.reg) H.τ_nonneg
      H.wage_room, CompleteLoopTreeProductionInfinite.ain_total_cl (E := treeE E) (rn := rentH E)
        (tr := itree S) (tx := fun n K => Tx n K + workShare E * YH E K) (kap := kap) (p := pr)
        (ut := fun j => crraE (E.σ j)) H.reg.x0_sum hcl n, (hcl n).symm, ?_, ?_⟩, fun j =>
    ⟨(feas_iff H _ hKp j (astar j)).mp (hF j), fun n => ?_, fun b h hbh hpos => ?_, ?_⟩⟩
  · -- dues add up to the levy
    have hdue : ∀ j, duesN E (itree S) Tx X j n = ell E j * Tx n (KN E (itree S) X n) := fun j => by
      have hN0 := (LN_pos H (hKp n)).ne'
      have hag := (one_sub_ag_pos H).ne'
      have hs : E.e j * hN E (itree S) X j n = ell E j * LN E (KN E (itree S) X n) :=
        ehours_share H (hKp n) j
      have hg : grossW E (KN E (itree S) X n) (LN E (KN E (itree S) X n))
          = (1 - E.P.α - E.P.γ) * YH E (KN E (itree S) X n) / LN E (KN E (itree S) X n) := rfl
      unfold duesN headN
      rw [mul_assoc, hs, hg]
      field_simp
      ring
    simp only [hdue]
    rw [← sum_mul, ell_sum H, one_mul]
  · -- goods balance
    have hg := goods_node_cl (E := treeE E) (rn := rentH E) (tr := itree S)
      (tx := fun n K => Tx n K + workShare E * YH E K) (kap := kap) (p := pr)
      (ut := fun j => crraE (E.σ j)) H.reg.x0_sum (ell_sum H) hcl n (hKp n)
    have h1 : ∑ j, cnsA (hoursTree E (itree S) Tx kap pr (fun j => crraE (E.σ j))) X j (astar j) n
        = ∑ j, consN E (itree S) Tx X j (astar j) (hN E (itree S) X j) n
          - workShare E * YH E (KN E (itree S) X n) := by
      simp only [hcns]
      rw [sum_sub_distrib]
      congr 1
      have : ∀ j, cost E.ψ (E.χ j) (hN E (itree S) X j n)
          = ell E j * (workShare E * YH E (KN E (itree S) X n)) := fun j => by
        refine (cost_share H (hKp n) j).trans ?_
        unfold workShare; ring
      simp only [this]
      rw [← sum_mul, ell_sum H, one_mul]
    have h2 : ∑ j, cnsA (hoursTree E (itree S) Tx kap pr (fun j => crraE (E.σ j))) X j (astar j) n
        + X n + (Tx n (KN E (itree S) X n) + workShare E * YH E (KN E (itree S) X n))
        + (E.P.γ * YH E (KN E (itree S) X n) - rentH E (KN E (itree S) X n))
        = YH E (KN E (itree S) X n) + (1 - E.P.δ) * KN E (itree S) X n := hg
    rw [h1, rentH_eq H] at h2
    linarith
  · -- consumption above the cost of work
    rw [← hcns (fun j => crraE (E.σ j))]
    exact lt_of_lt_of_le (εf_pos Hy j n) (hfl j n)
  · -- catching up against joint plans
    have hle : ∀ n, consN E (itree S) Tx X j b h n - cost E.ψ (E.χ j) (h n)
        ≤ cnsA (hoursTree E (itree S) Tx kap pr fun j => crraE (E.σ j)) X j b n := fun n => by
      have := resN_le H (Tx := Tx) j b h n (hKp n) (hbh n).1
      rw [hcns]
      unfold resN at this
      have e : ∀ x, consN E (itree S) Tx X j b x n + b n - b n
          = consN E (itree S) Tx X j b x n := fun x => by ring
      linarith [e h, e (hN E (itree S) X j)]
    have hfeas : Feasible (hoursTree E (itree S) Tx kap pr fun j => crraE (E.σ j)) X j b := by
      refine (feas_iff H _ hKp j b).mpr fun n => ⟨nK_nonneg H (hKp n) j, (hbh n).2.1,
        (hbh n).2.2.trans ?_⟩
      have := resN_le H (Tx := Tx) j b h n (hKp n) (hbh n).1
      exact min_le_min (by linarith [mul_le_mul_of_nonneg_left this (hL.kap_nonneg n)]) this
    have hbpos : ∀ n, 0 < cnsA (hoursTree E (itree S) Tx kap pr fun j => crraE (E.σ j)) X j b n :=
      fun n => (hpos n).trans_le (hle n)
    intro ε hε
    filter_upwards [hC j b hfeas hbpos ε hε] with N hNb
    have hb : valH E Tx X pr j b h N
        ≤ CompleteLoopTreeInf.valN (hoursTree E (itree S) Tx kap pr fun j => crraE (E.σ j)) X j b N := by
      unfold valH CompleteLoopTreeInf.valN
      refine dsum_mono' (fun n => ?_) N
      refine mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (pow_nonneg (H.reg.β_pos j).le _) (hch.p_pos n).le)
      show _ ≤ crraE (E.σ j) _
      rw [crraE_eq (hbpos n)]
      exact CompleteLoopHours.crra_mono (by linarith [hσ j]) (hσ j).ne' (hpos n) (hle n)
    have ha : CompleteLoopTreeInf.valN (hoursTree E (itree S) Tx kap pr fun j => crraE (E.σ j)) X j (astar j) N
        = valH E Tx X pr j (astar j) (hN E (itree S) X j) N := by
      unfold valH CompleteLoopTreeInf.valN
      exact dsum_congr fun n _ => hterm j n
    exact (le_trans hb hNb).trans_eq (congrArg (· + ε) ha)
  · -- the value converges
    obtain ⟨v, hv⟩ := hV j
    refine ⟨v, hv.congr fun N => ?_⟩
    unfold valH CompleteLoopTreeInf.valN
    exact dsum_congr fun n _ => hterm j n

end Hours


/-! ## Witness: yearly numbers with chosen hours and no last date -/

section Witness

open CompleteLoopTreeRangeWitness CompleteLoopTreeRangeInfiniteWitness
open CompleteLoopTreeRangeInfinite (ich)

/-- The levy at a node: the institution's 150 units, `0.75` per cent of output. -/
noncomputable def yearTxI (_n : IHist Bool) (K : ℝ) : ℝ := 3 / 400 * YH yearH K

theorem yearH_levy : ILevy (treeE yearH) (1 / 50) yearTxI kapI := by
  have H := yearH_reg
  refine ⟨year_levy.kap_nonneg, year_levy.kap_le, fun n => continuousOn_const.mul (YH_contOn H),
    fun n K hK => mul_nonneg (by norm_num) (YH_pos H hK).le,
    fun n K hK => mul_le_mul_of_nonneg_right (by norm_num) (YH_pos H hK).le⟩

theorem yearH_rare : ClosureRare (treeE yearH) (1 / 4) := fun j => by
  have e : (1 - (treeE yearH).P.δ) ^ (1 - (treeE yearH).σ j) = 25 / 23 := by
    show (1 - 2 / 25 : ℝ) ^ (1 - (2 : ℝ)) = _
    rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]; norm_num
  rw [e]
  fin_cases j <;> norm_num [treeE, toEcon, yearH, scarceP, CompleteLoopCapitalRange.ordP]

/-- **Witness (PROVED).** Yearly numbers with chosen hours on the infinite
tree. A budget cut comes with chance `1/4` after every history and closes
financing; the next quiet date reopens it. Compute's rent is positive at the
start. Both households work. The equilibrium of `hours_infinite` exists. -/
theorem yearly_hours_infinite :
    (∀ n, kapI (ich n true) = 0 ∧ kapI (ich n false) = 1) ∧ 0 < rentH yearH yearH.P.K0 ∧
    ∃ m M, 0 < m ∧ m ≤ 64 ∧ 64 ≤ M ∧
      ∃ (X : IHist Bool → ℝ) (a : Fin 2 → IHist Bool → ℝ),
        (∀ n,
          (lowK (treeE yearH) (itree Bool) kapI m n ≤ KN yearH (itree Bool) X n ∧
            KN yearH (itree Bool) X n ≤ M) ∧
          MarketProps yearH (KN yearH (itree Bool) X n) (capTot yearH.P) yearH.τ ∧
          ∑ j, inN yearH (itree Bool) j (a j) n = KN yearH (itree Bool) X n ∧ ∑ j, a j n = X n ∧
          ∑ j, duesN yearH (itree Bool) yearTxI X j n = yearTxI n (KN yearH (itree Bool) X n) ∧
          ∑ j, consN yearH (itree Bool) yearTxI X j (a j) (hN yearH (itree Bool) X j) n + X n
              + yearTxI n (KN yearH (itree Bool) X n)
              + uc yearH.P * min (computeAt (atL yearH.P (LN yearH (KN yearH (itree Bool) X n)))
                  (KN yearH (itree Bool) X n)) (capTot yearH.P)
            = YH yearH (KN yearH (itree Bool) X n) + (1 - yearH.P.δ) * KN yearH (itree Bool) X n) ∧
        ∀ j, JointFeas yearH (itree Bool) yearTxI X kapI j (a j) (hN yearH (itree Bool) X j) ∧
          (∀ n, 0 < consN yearH (itree Bool) yearTxI X j (a j) (hN yearH (itree Bool) X j) n
            - cost yearH.ψ (yearH.χ j) (hN yearH (itree Bool) X j n)) ∧
          (∀ b h, JointFeas yearH (itree Bool) yearTxI X kapI j b h →
            (∀ n, 0 < consN yearH (itree Bool) yearTxI X j b h n - cost yearH.ψ (yearH.χ j) (h n)) →
            ∀ ε > 0, ∀ᶠ N in atTop,
              valH yearH yearTxI X pI j b h N
                ≤ valH yearH yearTxI X pI j (a j) (hN yearH (itree Bool) X j) N + ε) ∧
          ∃ v, Tendsto (fun N => valH yearH yearTxI X pI j (a j) (hN yearH (itree Bool) X j) N)
            atTop (𝓝 v) := by
  have H := yearH_reg
  refine ⟨kapI_ich, yearH_rent, ?_⟩
  obtain ⟨m, M, h1, h2, h3, h⟩ := hours_infinite (S := Bool) H (lbar := 1 / 50)
    (fun _ => by norm_num [yearH])
    (fun j => by fin_cases j <;> norm_num [yearH, scarceP, CompleteLoopCapitalRange.ordP])
    (by norm_num [yearH, scarceP, CompleteLoopCapitalRange.ordP])
    (by norm_num [yearH, scarceP, CompleteLoopCapitalRange.ordP])
    (fun j => by fin_cases j <;> norm_num [yearH]) (by norm_num)
    (by rw [yearH_nu]; norm_num [yearH])
  exact ⟨m, M, h1, h2, h3,
    h yearTxI kapI pI (1 / 4) year_chance yearH_levy (by norm_num) (by norm_num) yearH_rare⟩

end Witness


/-! ## NEGATIVE: a levy that pay cannot cover -/

/-- **NEGATIVE: drop only the bound `hroom` on the levy in `hours_infinite`.**
In every economy there is a levy, a constant share of output, that meets
`ILevy`, under which some household has no feasible joint plan of claims and
hours on the infinite tree, whatever capital is: at the root it owes more
than its claims and its best hours bring in. The proof is that of
`CompleteLoopHoursTree.levy_too_large_NEGATIVE`, at the root of the infinite
tree and for any hours. -/
theorem levy_too_large_inf_NEGATIVE [DecidableEq J] {S : Type*} {E : HEcon I κ J}
    (H : HReg E) :
    ∃ j lbar, 0 ≤ lbar ∧ ILevy (treeE E) lbar (fun (_ : IHist S) K => lbar * YH E K) (fun _ => 1) ∧
      ∀ X b h, ¬ JointFeas E (itree S) (fun _ K => lbar * YH E K) X (fun _ => 1) j b h := by
  obtain ⟨j, hj⟩ := H.works
  have hK := H.reg.K0_pos
  have hℓ : 0 < ell E j := div_pos (eff_pos H hj) (Th_pos H)
  have hY := YH_pos H hK
  set Z := retH E E.P.K0 * (E.P.x0 j * E.P.K0) + wK E E.P.K0 * E.e j * nK E j E.P.K0
    - cost E.ψ (E.χ j) (nK E j E.P.K0) with hZ
  have hl : 0 ≤ E.τ + (|Z| + 1) / (ell E j * YH E E.P.K0) :=
    add_nonneg H.τ_nonneg (div_nonneg (by positivity) (mul_pos hℓ hY).le)
  refine ⟨j, _, hl, ⟨fun _ => zero_le_one, fun _ => le_rfl,
    fun _ => continuousOn_const.mul (YH_contOn H), fun _ K hK => mul_nonneg hl (YH_pos H hK).le,
    fun _ K _ => le_rfl⟩, ?_⟩
  intro X b h hf
  set n0 : IHist S := ⟨0, Fin.elim0⟩ with hn0
  have hpar : (itree S).par n0 = none := by
    show CompleteLoopTreeInf.ipar n0 = none
    unfold CompleteLoopTreeInf.ipar
    simp [hn0]
  have hKN : KN E (itree S) X n0 = E.P.K0 := by unfold KN; rw [hpar]
  have hin : inN E (itree S) j b n0 = E.P.x0 j * E.P.K0 := by unfold inN; rw [hpar]
  obtain ⟨hh, h1, h2⟩ := hf n0
  have h3 := h1.trans (h2.trans (min_le_right _ _))
  have h4 := resN_le H (Tx := fun _ K => (E.τ + (|Z| + 1) / (ell E j * YH E E.P.K0)) * YH E K)
    j b h n0 (by rw [hKN]; exact hK) hh
  have h5 := h3.trans h4
  unfold resN consN headN hN at h5
  rw [hKN, hin] at h5
  have e : ell E j * ((E.τ + (|Z| + 1) / (ell E j * YH E E.P.K0)) * YH E E.P.K0
      - E.τ * YH E E.P.K0) = |Z| + 1 := by
    field_simp
    ring
  rw [e] at h5
  linarith [le_abs_self Z]

end CompleteLoopHoursInfinite

#print axioms CompleteLoopHoursInfinite.goods_node_cl
#print axioms CompleteLoopHoursInfinite.levy_hours
#print axioms CompleteLoopHoursInfinite.hours_infinite
#print axioms CompleteLoopHoursInfinite.yearH_levy
#print axioms CompleteLoopHoursInfinite.yearH_rare
#print axioms CompleteLoopHoursInfinite.yearly_hours_infinite
#print axioms CompleteLoopHoursInfinite.levy_too_large_inf_NEGATIVE
