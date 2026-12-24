/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopTreeRangeInfiniteWitness

/-!
# The production economy on the infinite tree, from primitives

**Status: PROVED.**

This file joins two pieces. `CompleteLoopTreeRangeInfinite.infinite_from_plain`
derives, from technology, patience, the levy and the law of shocks, the
conditions `IHyp` and an equilibrium of the economy cut at every date with
capital in one band, node by node. `CompleteLoopTreeInf.infinite_tree_equilibrium`
turns such finite equilibria into an equilibrium on the tree with no last date.

## Results

- PROVED `production_infinite`: from primitives alone, a band `[m, M]` and,
  for every law of shocks with rare closures and every levy rule, plans for
  every household such that at every node of the infinite tree capital is in
  the band and equals the claims carried in; each plan keeps the no-borrowing
  limit and the limit after a closure by choice; consumption is positive;
  each plan catches up with every feasible plan with positive consumption,
  with true CRRA utility, and its value converges; and goods balance, with
  compute's rent paid to claims and only compute's running cost used up.
  No equilibrium and no band are assumed.
- PROVED `goods_cl`: goods balance at a node from clearing alone. It is the
  proof of `goods_node` and `goods_core`, which take a finite-tree
  equilibrium but use only its clearing.
- PROVED `yearly_production_infinite`: at yearly numbers, with a cut of
  chance `1/4` after every history that closes financing, the next quiet
  date reopening it, and positive compute rent, the equilibrium exists.
- NEGATIVE `closures_for_good_NEGATIVE`: with financing closed at every node
  (no `ClosureRare`), no clearing path has a convergent value.

## Gaps, named

- Curvature above one for every household. Below one the consumption floor
  is not derived.
- Optimality is catching up, among rival plans with positive consumption at
  every node; rival plans cannot borrow.
- The levy rule, the law of shocks and when financing closes are inputs
  here (`ILevy`, `IChance`, `ClosureRare`). Votes on the levy and hours are
  other workers' pieces, not joined here.
- Production needs depreciation below one (`hδ1`).
- Leaks, named. Compute capacity is fixed forever, with no wear and no
  cost; in the final theorem it must wear out and be paid for from the
  rent, as the votes do. The levy is counted as used up in goods balance,
  but the institution uses only its administration cost; the rest has no
  receiver here.
-/

namespace CompleteLoopTreeProductionInfinite

open Finset Filter Topology
open DatedJointExistence CompleteLoopProduction CompleteLoopOneChain CompleteLoopCapitalRange
  CompleteLoopTree CompleteLoopTreeEconomy CompleteLoopTreeRange CompleteLoopTreeInf
  CompleteLoopTreeRangeInfinite CompleteLoopJoins CrraGeneralSigma EndogenousLoopClosure
  CompleteLoopRationed

/-! ## Goods balance with clearing alone -/

section Goods

variable {Nd I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J] {E : Econ I κ J}
  {rn : ℝ → ℝ} {tr : CompleteLoopTree.Tree Nd} {tx : Nd → ℝ → ℝ} {kap p : Nd → ℝ}
  {ut : I → ℝ → ℝ} {S : Nd → ℝ} {a : I → Nd → ℝ}

/-- `ain_total` of `CompleteLoopTreeEconomy` uses only clearing; restated with
clearing alone, so it serves an infinite tree. -/
theorem ain_total_cl (hx : ∑ j, E.P.x0 j = 1) (hcl : ∀ n, S n = ∑ j, a j n) (n : Nd) :
    ∑ j, ain (prodTree E rn tr tx kap p ut) j (a j) n = Kof (prodTree E rn tr tx kap p ut) S n := by
  show ∑ j, (match tr.par n with
      | none => E.P.x0 j * E.P.K0
      | some m => a j m) = match tr.par n with
      | none => E.P.K0
      | some m => S m
  rcases tr.par n with _ | m
  · show ∑ j, E.P.x0 j * E.P.K0 = E.P.K0
    rw [← sum_mul, hx, one_mul]
  · exact (hcl m).symm

/-- **Goods balance at a node, with clearing alone (PROVED).** The proof of
`goods_node` and `goods_core`, which use only clearing from `TreeEq`. -/
theorem goods_cl [DecidableEq J] (hP : Regular E.P) (hαγ : E.P.α + E.P.γ < 1)
    (hY : E.Y = outR E.P) (hℓ : ∑ j, E.ℓ j = 1) (hcl : ∀ n, S n = ∑ j, a j n) (n : Nd)
    (hK : 0 < Kof (prodTree E (rent E.P) tr tx kap p ut) S n) :
    ∑ j, cnsA (prodTree E (rent E.P) tr tx kap p ut) S j (a j) n + S n
        + tx n (Kof (prodTree E (rent E.P) tr tx kap p ut) S n)
        + uc E.P * (clearPC E.P (Kof (prodTree E (rent E.P) tr tx kap p ut) S n)).2
      = outR E.P (Kof (prodTree E (rent E.P) tr tx kap p ut) S n)
        + (1 - E.P.δ) * Kof (prodTree E (rent E.P) tr tx kap p ut) S n := by
  have hin := ain_total_cl (rn := rent E.P) (tr := tr) (tx := tx) (kap := kap) (p := p) (ut := ut)
    hP.x0_sum hcl n
  set K := Kof (prodTree E (rent E.P) tr tx kap p ut) S n with hKd
  have hret : retN E (rent E.P) K * K = E.P.α * E.Y K + (1 - E.P.δ) * K + rent E.P K := by
    unfold retN capI
    field_simp
  have hV : ∑ j, VA (prodTree E (rent E.P) tr tx kap p ut) S j (a j) n
      = retN E (rent E.P) K * K + ((1 - E.P.α - E.P.γ) * E.Y K - tx n K) := by
    show ∑ j, (retN E (rent E.P) K * ain (prodTree E (rent E.P) tr tx kap p ut) j (a j) n
      + E.ℓ j * ((1 - E.P.α - E.P.γ) * E.Y K - tx n K)) = _
    rw [sum_add_distrib, ← mul_sum, hin, ← sum_mul, hℓ, one_mul]
  have hrc := running_cost hP hαγ hK
  unfold cnsA
  rw [sum_sub_distrib, hV, hcl n, hret, ← hrc, ← hY]
  ring

end Goods


/-! ## The economy on the infinite tree -/

section Economy

variable {S I κ J : Type*} [Fintype S] [Fintype I] [Fintype κ] [Fintype J]

/-- The production economy on the infinite tree, with compute's rent paid to
claims and true CRRA utility (`crraE` is CRRA for positive consumption). -/
noncomputable def PE (E : Econ I κ J) (tx : IHist S → ℝ → ℝ) (kap p : IHist S → ℝ) :
    TreeEcon (IHist S) I :=
  prodTree E (rent E.P) (itree S) tx kap p (fun j => crraE (E.σ j))

/-- Value to depth `N` with true CRRA utility. -/
noncomputable def valC (E : Econ I κ J) (tx : IHist S → ℝ → ℝ) (kap p : IHist S → ℝ)
    (X : IHist S → ℝ) (j : I) (b : IHist S → ℝ) (N : ℕ) : ℝ :=
  dsum N fun n => (PE E tx kap p).π j n * crraUtility (E.σ j) (cnsA (PE E tx kap p) X j b n)

theorem valN_eq_valC {E : Econ I κ J} {tx : IHist S → ℝ → ℝ} {kap p : IHist S → ℝ}
    {X : IHist S → ℝ} {j : I} {b : IHist S → ℝ} (hb : ∀ n, 0 < cnsA (PE E tx kap p) X j b n)
    (N : ℕ) : valN (PE E tx kap p) X j b N = valC E tx kap p X j b N := by
  unfold valN valC
  exact dsum_congr fun n _ => by
    show _ * crraE (E.σ j) _ = _
    rw [crraE_eq (hb n)]

/-- **Equilibrium of the production economy on the infinite tree, from
primitives (PROVED).** From technology, patience, the levy and the law of
shocks alone: there is a band `[m, M]`, and for every law of shocks with
rare closures and every levy rule there are plans for every household such
that, at every node of the infinite tree,
- capital is in the band, and equals the claims households carried in;
- each plan respects the no-borrowing limit and the limit after a closure;
- consumption is positive;
- each plan catches up with every feasible plan with positive consumption,
  with true CRRA utility, and its value converges;
- goods balance: consumption, capital carried out, the levy and compute's
  running cost use up output and the undepreciated capital, with compute's
  rent paid to claims.
No equilibrium and no band are assumed. -/
theorem production_infinite [DecidableEq S] [DecidableEq J] [Nonempty I] [Nonempty S]
    {E : Econ I κ J} {lbar : ℝ} (h : Plain E lbar)
    (hδ1 : E.P.δ < 1) (hℓ : ∀ j, 0 < E.ℓ j) (hσ : ∀ j, 1 < E.σ j) :
    ∃ m M, 0 < m ∧ m ≤ E.P.K0 ∧ E.P.K0 ≤ M ∧
      ∀ (tx : IHist S → ℝ → ℝ) (kap p : IHist S → ℝ) (q : ℝ), IChance kap p q →
        ILevy E lbar tx kap → 0 ≤ q → q ≤ 1 → ClosureRare E q →
        ∃ astar : I → IHist S → ℝ,
          (∀ n, Kof (PE E tx kap p) (Xstar astar) n
            ∈ Set.Icc (lowK E (itree S) kap m n) M) ∧
          (∀ j, Feasible (PE E tx kap p) (Xstar astar) j (astar j)) ∧
          (∀ j n, 0 < cnsA (PE E tx kap p) (Xstar astar) j (astar j) n) ∧
          (∀ j b, Feasible (PE E tx kap p) (Xstar astar) j b →
            (∀ n, 0 < cnsA (PE E tx kap p) (Xstar astar) j b n) →
            ∀ ε > 0, ∀ᶠ N in atTop,
              valC E tx kap p (Xstar astar) j b N
                ≤ valC E tx kap p (Xstar astar) j (astar j) N + ε) ∧
          (∀ j, ∃ v, Tendsto (fun N => valC E tx kap p (Xstar astar) j (astar j) N)
            atTop (𝓝 v)) ∧
          (∀ n, ∑ j, cnsA (PE E tx kap p) (Xstar astar) j (astar j) n + Xstar astar n
              + tx n (Kof (PE E tx kap p) (Xstar astar) n)
              + uc E.P * (clearPC E.P (Kof (PE E tx kap p) (Xstar astar) n)).2
            = outR E.P (Kof (PE E tx kap p) (Xstar astar) n)
              + (1 - E.P.δ) * Kof (PE E tx kap p) (Xstar astar) n) := by
  obtain ⟨m, M, hm, hmK, hKM, hall⟩ := infinite_from_plain (S := S) h hδ1 hℓ hσ
  refine ⟨m, M, hm, hmK, hKM, fun tx kap p q hch hL hq0 hq1 hrare => ?_⟩
  obtain ⟨H, hfin⟩ := hall tx kap p q hch hL hq0 hq1 hrare
  choose d hd hdd Sp a hFE hband using fun T : ℕ => hfin T (1 / ((T : ℝ) + 1)) (by positivity)
  have hd0 : Tendsto d atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun T => (hd T).le) hdd
  obtain ⟨astar, hK, hF, hfl, hC, hV⟩ := infinite_tree_equilibrium H hd hd0 hFE hband
  have hpos : ∀ j n, 0 < cnsA (PE E tx kap p) (Xstar astar) j (astar j) n := fun j n =>
    lt_of_lt_of_le (εf_pos H j n) (hfl j n)
  refine ⟨astar, hK, hF, hpos, fun j b hb hbpos ε hε => ?_, fun j => ?_, fun n => ?_⟩
  · filter_upwards [hC j b hb hbpos ε hε] with N hN
    rwa [← valN_eq_valC hbpos, ← valN_eq_valC (hpos j)]
  · obtain ⟨v, hv⟩ := hV j
    exact ⟨v, hv.congr fun N => valN_eq_valC (hpos j) N⟩
  · exact goods_cl h.reg h.shares h.out h.ℓ_sum (fun n => rfl) n
      (lt_of_lt_of_le (H.m_pos n) (hK n).1)

end Economy


/-! ## Witness at yearly numbers, with a closure that happens -/

section Witness

open CompleteLoopTreeRangeWitness CompleteLoopTreeRangeInfiniteWitness

/-- **The production economy on the infinite tree at yearly numbers
(PROVED).** Two households, a cut with chance `1/4` after every history that
closes financing, the next quiet date reopening it, and compute's rent
positive at the start. The equilibrium of `production_infinite` exists. -/
theorem yearly_production_infinite :
    (∀ n, kapI (ich n true) = 0 ∧ kapI (ich n false) = 1) ∧
    (∀ n, pI (ich n true) = 1 / 4 * pI n) ∧
    0 < rent yearE.P yearE.P.K0 ∧
    ∃ m M, 0 < m ∧ m ≤ 64 ∧ 64 ≤ M ∧ ∃ astar : Fin 2 → IHist Bool → ℝ,
      (∀ n, Kof (PE yearE txI kapI pI) (Xstar astar) n
        ∈ Set.Icc (lowK yearE (itree Bool) kapI m n) M) ∧
      (∀ j, Feasible (PE yearE txI kapI pI) (Xstar astar) j (astar j)) ∧
      (∀ j n, 0 < cnsA (PE yearE txI kapI pI) (Xstar astar) j (astar j) n) ∧
      (∀ j b, Feasible (PE yearE txI kapI pI) (Xstar astar) j b →
        (∀ n, 0 < cnsA (PE yearE txI kapI pI) (Xstar astar) j b n) →
        ∀ ε > 0, ∀ᶠ N in atTop,
          valC yearE txI kapI pI (Xstar astar) j b N
            ≤ valC yearE txI kapI pI (Xstar astar) j (astar j) N + ε) ∧
      (∀ j, ∃ v, Tendsto (fun N => valC yearE txI kapI pI (Xstar astar) j (astar j) N)
        atTop (𝓝 v)) ∧
      (∀ n, ∑ j, cnsA (PE yearE txI kapI pI) (Xstar astar) j (astar j) n + Xstar astar n
          + txI n (Kof (PE yearE txI kapI pI) (Xstar astar) n)
          + uc yearE.P * (clearPC yearE.P (Kof (PE yearE txI kapI pI) (Xstar astar) n)).2
        = outR yearE.P (Kof (PE yearE txI kapI pI) (Xstar astar) n)
          + (1 - yearE.P.δ) * Kof (PE yearE txI kapI pI) (Xstar astar) n) := by
  refine ⟨kapI_ich, fun n => by rw [pI_ich]; norm_num, yearE_rent, ?_⟩
  obtain ⟨m, M, h1, h2, h3, h⟩ := production_infinite (S := Bool) yearE_plain
    (by norm_num [yearE, scarceP, ordP]) (fun _ => by norm_num [yearE])
    (fun _ => by norm_num [yearE])
  exact ⟨m, M, h1, h2, h3,
    h txI kapI pI (1 / 4) year_chance year_levy (by norm_num) (by norm_num) year_rare⟩

/-- **NEGATIVE (closures for good).** Drop `ClosureRare`: financing closed at
every node, curvature four, all else at yearly numbers. Then no clearing
path with no borrowing and positive consumption has a convergent value for
any household, so the conclusion of `production_infinite` fails. From
`closed_for_good_NEGATIVE`. -/
theorem closures_for_good_NEGATIVE [Fintype S] {tx : IHist S → ℝ → ℝ} {p : IHist S → ℝ}
    {Sp : IHist S → ℝ} {a : Fin 2 → IHist S → ℝ} {kap : IHist S → ℝ} {q : ℝ}
    (H : IChance kap p q) (htx : ∀ n K, 0 ≤ K → 0 ≤ tx n K)
    (hf : ∀ j, Feasible (shutE tx p) Sp j (a j)) (hcl : ∀ n, Sp n = ∑ j, a j n)
    (hpos : ∀ j n, 0 < cnsA (shutE tx p) Sp j (a j) n) (j : Fin 2) :
    ¬ ∃ v, Tendsto (fun N => valN (shutE tx p) Sp j (a j) N) atTop (𝓝 v) := by
  rintro ⟨v, hv⟩
  obtain ⟨L, hL⟩ := hv.bddBelow_range
  obtain ⟨N, hN⟩ := closed_for_good_NEGATIVE H htx hf hcl hpos j L
  exact absurd (hL ⟨N, rfl⟩) (not_le.2 hN)

end Witness

end CompleteLoopTreeProductionInfinite

#print axioms CompleteLoopTreeProductionInfinite.ain_total_cl
#print axioms CompleteLoopTreeProductionInfinite.goods_cl
#print axioms CompleteLoopTreeProductionInfinite.valN_eq_valC
#print axioms CompleteLoopTreeProductionInfinite.production_infinite
#print axioms CompleteLoopTreeProductionInfinite.yearly_production_infinite
#print axioms CompleteLoopTreeProductionInfinite.closures_for_good_NEGATIVE
