/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreClaimsForever
import CorePriceWhenShut

/-!
# Core: when a claim costs more than a unit of new capital, and when less

`CoreClaimsForever.claims_market` gives an economy in which capital can't be turned back into goods and old claims are traded at one price. This file says when that price is
one, above one and below one.

1. **PROVED: what a claim costs is what it brings next.** `save_le`: for everybody, what a claim pays at the next nodes, weighed by patience, chance and need, is no more than what
it costs now. `save_eq`: the two are equal for everybody who holds claims. The proof is a small move between one node and the next, with no last date.

2. **PROVED: above one where little capital meets shut financing.** `dear_when_shut`: at a node with financing shut nothing can be built. If all would want to eat less than there
is to eat while a claim costs one or less, then a claim costs more than one. This holds in every equilibrium, and people may differ in patience, curvature, wealth and work.

3. **NEGATIVE: a price of one at every node.** `price_one_NEGATIVE`: take a household that owns the part `x` of all claims at the start and has `β (1-δ)^(1-σ) < 1`. From some
level of first capital on, no equilibrium has a price of one at every node. The level depends on `x`, on that household's patience and curvature, on wear and on technology, and
on nothing else. When financing is always open, some claim then costs less than one, and nothing is built at that node (`price_below_one`). The core sets the price at one by letting old
capital turn back into goods. Here is what that hides.

4. **PROVED: the core is the case of a price of one.** `core_is_one`: when financing is always open, an equilibrium of this market with a price of one at every node is the same thing
as a core equilibrium in which capital never falls faster than it wears.

5. **PROVED, two worked examples.** `dear_witness`: yearly numbers, wear 8% a year, an owner without work with patience `0.94` and a worker with patience `0.96`, both with curvature `3/2`.
Financing is shut at the first date, first capital is one, and a claim costs more than one there. `cheap_witness`: the same people with financing always open and a large first capital.
Some claim costs less than one.

**Limits.**
* In `dear_witness` first capital is less than a tenth of a year's output. That is a very poor start. The other numbers are yearly. Nothing here is fitted to data.
* `cheap_witness` holds for a first capital that is large enough. How large is not given, so it is no calibration.
* `price_one_NEGATIVE` asks that some household with claims at the start has `β (1-δ)^(1-σ) < 1`. This rules out very patient owners with high curvature. If every owner is like that, the
question is OPEN: they may spread a large capital so thinly over time that a price of one lasts.
* `core_is_one` asks that financing is always open. At a node with financing shut nobody can buy a claim in the core, and here anybody can. So the two are different economies there, even at
a price of one.
* The price is for the whole claim. Prices for the parts of a claim are in `CorePartPrices`, for the core's own rule.
* `dear_when_shut` gives a condition that is enough. It is not needed. By how much the price is above one is not said.
-/

namespace CoreClaimsPrice

open Finset Filter Topology
open DatedJointExistence CompleteLoopTree CompleteLoopTreeInf CompleteLoopVoteTree CompleteLoopVoteTreeHouse CrraGeneralSigma
  CompleteLoopNodeRange CompleteLoopVoteTreeRange CompleteLoopVoteTreeCut CoreClaimsTree CoreClaimsBand CoreClaimsForever CompleteLoopVoteMarket
open CompleteLoopTreeRange (bump ain_bump par_ne)
open CompleteLoopTreeRangeInfinite (ich ipar_ich crraE crraE_eq)

universe u

variable {S : Type u} [Fintype S] {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  {W : VInf S I κ J} {c : ℝ} {z : Plan (IHist S)} {v : IHist S → ℝ} {a : I → IHist S → ℝ}

/-! ## What a claim costs is what it brings next -/

/-- **A small move between a node and what follows it is not worth making.** -/
theorem move_none (hA : AllocF W c z v a) (hβ : ∀ j, 0 < W.P.β j) (j : I) (n : IHist S) {x : ℝ} (hx : 0 ≤ a j n + x)
    (h0 : 0 < cN (houseM W c) (rM W c z v) (yM W c z v) j (a j) n - x)
    (h1 : ∀ s, 0 < cN (houseM W c) (rM W c z v) (yM W c z v) j (a j) (ich n s) + rM W c z v (ich n s) * x) :
    W.pr n * (crraUtility (W.σ j) (cN (houseM W c) (rM W c z v) (yM W c z v) j (a j) n - x)
        - crraUtility (W.σ j) (cN (houseM W c) (rM W c z v) (yM W c z v) j (a j) n))
      + ∑ s, W.P.β j * W.pr (ich n s) * (crraUtility (W.σ j) (cN (houseM W c) (rM W c z v) (yM W c z v) j (a j) (ich n s) + rM W c z v (ich n s) * x)
        - crraUtility (W.σ j) (cN (houseM W c) (rM W c z v) (yM W c z v) j (a j) (ich n s))) ≤ 0 := by
  classical
  set r := rM W c z v
  set y := yM W c z v
  set ca := cN (houseM W c) r y j (a j) with hca
  have hpos := hA.pos j
  set b := bump (a j) n x with hb
  have hain : ∀ k, ain (houseM W c) j b k = ain (houseM W c) j (a j) k + if ipar k = some n then x else 0 := fun k => by
    rw [hb, ain_bump]; rfl
  have hbk : ∀ k, b k = a j k + if k = n then x else 0 := fun k => by
    rw [hb]; unfold bump; split_ifs <;> ring
  have hcb : ∀ k, cN (houseM W c) r y j b k = ca k + (if ipar k = some n then r k * x else 0) - if k = n then x else 0 := fun k => by
    rw [hca]; unfold cN; rw [hain, hbk]; split_ifs <;> ring
  have hne : ∀ s, ich n s ≠ n := fun s e => by have := congrArg Sigma.fst e; simp [ich] at this
  have hnp : ipar n ≠ some n := par_ne (T := houseM W c) n
  have hcn : cN (houseM W c) r y j b n = ca n - x := by rw [hcb, ite_eq_right hnp, ite_eq_left rfl]; ring
  have hcs : ∀ s, cN (houseM W c) r y j b (ich n s) = ca (ich n s) + r (ich n s) * x := fun s => by
    rw [hcb, ite_eq_left (ipar_ich n s), ite_eq_right (hne s)]; ring
  have hco : ∀ k, k ≠ n → ipar k ≠ some n → cN (houseM W c) r y j b k = ca k := fun k h2 h3 => by
    rw [hcb, ite_eq_right h3, ite_eq_right h2]; ring
  have hbpos : ∀ k, 0 < cN (houseM W c) r y j b k := fun k => by
    by_cases h2 : k = n
    · rw [h2, hcn]; exact h0
    by_cases h3 : ipar k = some n
    · obtain ⟨s, rfl⟩ := CompleteLoopTreeRangeInfinite.ich_of_par h3
      rw [hcs]; exact h1 s
    · rw [hco k h2 h3]; exact hpos k
  have hbl : Limits (houseM W c) j b := fun k => ⟨by
    rw [hbk]; split_ifs with h2
    · rw [h2]; exact hx
    · rw [add_zero]; exact (hA.limits j k).1, fun hk => absurd (show (1 : ℝ) = 0 from hk) one_ne_zero⟩
  have hval : ∀ {q : IHist S → ℝ}, (∀ k, 0 < cN (houseM W c) r y j q k) → ∀ N,
      valN (atM W c z v y) 0 j q N = dsum N fun k => (houseM W c).π j k * crraUtility (W.σ j) (cN (houseM W c) r y j q k) :=
    fun hq N => dsum_congr fun k _ => congrArg _ (crraE_eq (hq k))
  set D : IHist S → ℝ := fun k => (houseM W c).π j k * crraUtility (W.σ j) (cN (houseM W c) r y j b k)
    - (houseM W c).π j k * crraUtility (W.σ j) (ca k) with hD
  have hDz : ∀ k, k ≠ n → ipar k ≠ some n → D k = 0 := fun k h2 h3 => by simp only [hD]; rw [hco k h2 h3]; ring
  have key : D n + ∑ s, D (ich n s) ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, hN, hNn⟩ := ((hA.best j b hbl hbpos ε hε).and (eventually_gt_atTop (n.1 + 1))).exists
    rw [hval hbpos, hval hpos] at hN
    have h2 := CompleteLoopTreeInf.dsum_sub N (fun k => (houseM W c).π j k * crraUtility (W.σ j) (cN (houseM W c) r y j b k))
      fun k => (houseM W c).π j k * crraUtility (W.σ j) (ca k)
    rw [← dsum_two hNn D hDz]
    linarith
  have hP : 0 < W.P.β j ^ n.1 := pow_pos (hβ j) _
  have e : D n + ∑ s, D (ich n s) = W.P.β j ^ n.1 * (W.pr n * (crraUtility (W.σ j) (ca n - x) - crraUtility (W.σ j) (ca n))
      + ∑ s, W.P.β j * W.pr (ich n s) * (crraUtility (W.σ j) (ca (ich n s) + r (ich n s) * x) - crraUtility (W.σ j) (ca (ich n s)))) := by
    rw [mul_add, mul_sum]
    congr 1
    · simp only [hD]; rw [hcn]
      show W.P.β j ^ n.1 * W.pr n * _ - W.P.β j ^ n.1 * W.pr n * _ = _
      ring
    · refine sum_congr rfl fun s _ => ?_
      simp only [hD]; rw [hcs]
      show W.P.β j ^ (n.1 + 1) * W.pr (ich n s) * _ - W.P.β j ^ (n.1 + 1) * W.pr (ich n s) * _ = _
      rw [pow_succ]; ring
  rw [e] at key
  exact nonpos_of_mul_nonpos_right key hP

/-- The slope of the move at zero. -/
theorem move_slopeF (hA : AllocF W c z v a) (hσ : ∀ j, 1 < W.σ j) (j : I) (n : IHist S) :
    HasDerivAt (fun x : ℝ => W.pr n * (crraUtility (W.σ j) (cN (houseM W c) (rM W c z v) (yM W c z v) j (a j) n - x)
        - crraUtility (W.σ j) (cN (houseM W c) (rM W c z v) (yM W c z v) j (a j) n))
      + ∑ s, W.P.β j * W.pr (ich n s) * (crraUtility (W.σ j) (cN (houseM W c) (rM W c z v) (yM W c z v) j (a j) (ich n s) + rM W c z v (ich n s) * x)
        - crraUtility (W.σ j) (cN (houseM W c) (rM W c z v) (yM W c z v) j (a j) (ich n s))))
      (-(W.pr n * cN (houseM W c) (rM W c z v) (yM W c z v) j (a j) n ^ (-W.σ j))
        + ∑ s, W.P.β j * W.pr (ich n s) * (cN (houseM W c) (rM W c z v) (yM W c z v) j (a j) (ich n s) ^ (-W.σ j) * rM W c z v (ich n s))) 0 := by
  have hne : W.σ j ≠ 1 := (hσ j).ne'
  have hpos := hA.pos j
  set ca := cN (houseM W c) (rM W c z v) (yM W c z v) j (a j)
  have g : ∀ (k : IHist S) (R : ℝ), HasDerivAt (fun x : ℝ => crraUtility (W.σ j) (ca k + R * x) - crraUtility (W.σ j) (ca k))
      (ca k ^ (-W.σ j) * R) 0 := fun k R => by
    have e2 : HasDerivAt (fun x : ℝ => ca k + R * x) R 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul R).const_add (ca k)
    have f2 := CompleteLoopTreeRange.crra_deriv hne (x := ca k + R * 0) (by simpa using hpos k)
    have f3 := (f2.comp (0 : ℝ) e2).sub_const (crraUtility (W.σ j) (ca k))
    simpa using f3
  have g1 := (g n (-1)).const_mul (W.pr n)
  have g2 := HasDerivAt.fun_sum fun s (_ : s ∈ univ) => (g (ich n s) (rM W c z v (ich n s))).const_mul (W.P.β j * W.pr (ich n s))
  refine ((g1.add g2).congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  · ring
  · simp only [Pi.add_apply]
    rw [show ca n + -1 * x = ca n - x by ring]

/-- **Claims bring no more than they cost, for anybody (PROVED).** Everybody can always buy more. -/
theorem save_le (hA : AllocF W c z v a) (hσ : ∀ j, 1 < W.σ j) (hβ : ∀ j, 0 < W.P.β j) (j : I) (n : IHist S) :
    ∑ s, W.P.β j * W.pr (ich n s) * (cN (houseM W c) (rM W c z v) (yM W c z v) j (a j) (ich n s) ^ (-W.σ j) * rM W c z v (ich n s))
      ≤ W.pr n * cN (houseM W c) (rM W c z v) (yM W c z v) j (a j) n ^ (-W.σ j) := by
  by_contra hlt
  push Not at hlt
  have hd := move_slopeF hA hσ j n
  have h1 := hd.hasDerivWithinAt (s := Set.Ioi 0)
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at h1
  have h2 := h1.eventually_const_lt (show (0 : ℝ) < _ by linarith)
  have hpos := hA.pos j
  have c1 : ∀ᶠ x : ℝ in 𝓝 0, 0 < cN (houseM W c) (rM W c z v) (yM W c z v) j (a j) n - x := by
    have : Continuous fun x : ℝ => cN (houseM W c) (rM W c z v) (yM W c z v) j (a j) n - x := by fun_prop
    exact (this.tendsto 0).eventually_const_lt (by simpa using hpos n)
  have c2 : ∀ᶠ x : ℝ in 𝓝 0, ∀ s, 0 < cN (houseM W c) (rM W c z v) (yM W c z v) j (a j) (ich n s) + rM W c z v (ich n s) * x :=
    eventually_all.2 fun s => by
      have : Continuous fun x : ℝ => cN (houseM W c) (rM W c z v) (yM W c z v) j (a j) (ich n s) + rM W c z v (ich n s) * x := by fun_prop
      exact (this.tendsto 0).eventually_const_lt (by simpa using hpos (ich n s))
  obtain ⟨x, h4, ⟨h5, h6⟩, h7⟩ := (h2.and (((c1.and c2).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
  have hx : 0 < x := h7
  have h8 := move_none hA hβ j n (add_nonneg (hA.limits j n).1 hx.le) h5 h6
  rw [slope_def_field, sub_zero] at h4
  refine absurd h4 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg ?_ (by rw [sub_zero]; exact hx.le)))
  simp only [sub_zero, mul_zero, add_zero, sub_self, sum_const_zero]
  exact h8

/-- **What a claim costs is what it brings next, for whoever holds claims (PROVED).** -/
theorem save_eq (hA : AllocF W c z v a) (hσ : ∀ j, 1 < W.σ j) (hβ : ∀ j, 0 < W.P.β j) {j : I} {n : IHist S} (ha : 0 < a j n) :
    ∑ s, W.P.β j * W.pr (ich n s) * (cN (houseM W c) (rM W c z v) (yM W c z v) j (a j) (ich n s) ^ (-W.σ j) * rM W c z v (ich n s))
      = W.pr n * cN (houseM W c) (rM W c z v) (yM W c z v) j (a j) n ^ (-W.σ j) := by
  have hd := move_slopeF hA hσ j n
  have hpos := hA.pos j
  have c1 : ∀ᶠ x : ℝ in 𝓝 0, 0 < cN (houseM W c) (rM W c z v) (yM W c z v) j (a j) n - x := by
    have : Continuous fun x : ℝ => cN (houseM W c) (rM W c z v) (yM W c z v) j (a j) n - x := by fun_prop
    exact (this.tendsto 0).eventually_const_lt (by simpa using hpos n)
  have c2 : ∀ᶠ x : ℝ in 𝓝 0, ∀ s, 0 < cN (houseM W c) (rM W c z v) (yM W c z v) j (a j) (ich n s) + rM W c z v (ich n s) * x :=
    eventually_all.2 fun s => by
      have : Continuous fun x : ℝ => cN (houseM W c) (rM W c z v) (yM W c z v) j (a j) (ich n s) + rM W c z v (ich n s) * x := by fun_prop
      exact (this.tendsto 0).eventually_const_lt (by simpa using hpos (ich n s))
  have c3 : ∀ᶠ x : ℝ in 𝓝 0, 0 < a j n + x := by
    have : Continuous fun x : ℝ => a j n + x := by fun_prop
    exact (this.tendsto 0).eventually_const_lt (by simpa using ha)
  have hmax : IsLocalMax (fun x : ℝ => W.pr n * (crraUtility (W.σ j) (cN (houseM W c) (rM W c z v) (yM W c z v) j (a j) n - x)
        - crraUtility (W.σ j) (cN (houseM W c) (rM W c z v) (yM W c z v) j (a j) n))
      + ∑ s, W.P.β j * W.pr (ich n s) * (crraUtility (W.σ j) (cN (houseM W c) (rM W c z v) (yM W c z v) j (a j) (ich n s) + rM W c z v (ich n s) * x)
        - crraUtility (W.σ j) (cN (houseM W c) (rM W c z v) (yM W c z v) j (a j) (ich n s)))) 0 := by
    filter_upwards [c1, c2, c3] with x h1 h2 h3
    simp only [sub_zero, mul_zero, add_zero, sub_self, sum_const_zero]
    exact move_none hA hβ j n h3.le h1 h2
  have := hmax.hasDerivAt_eq_zero hd
  linarith

/-! ## An equilibrium and its band -/

/-- **An equilibrium with a market for claims and no last date, with the band it stays in.** `CoreClaimsForever.claims_market` gives one. -/
structure Stands (W : VInf S I κ J) (lbar : ℝ) (k : ℕ) (m0 M v0 vt c ch : ℝ) (z : Plan (IHist S)) (v : IHist S → ℝ) (a : I → IHist S → ℝ) : Prop where
  ok : InfOK W lbar k
  eq : VoteEqF W c z v a
  m0_pos : 0 < m0
  v0_pos : 0 < v0
  c_pos : 0 < c
  band : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M
  bandV : ∀ n, v0 ≤ v n ∧ v n ≤ vt
  hyp : VHypT (W.full c) lbar M ch fun _ => m0
  box : z ∈ ZBox (W.full c) (max vt M) ch

/-- **The equilibrium of `claims_market` stands (PROVED).** -/
theorem stands_exist [DecidableEq S] [Nonempty S] [Nonempty I] {lbar : ℝ} {k : ℕ} (hb : VoteBase W.toVData lbar) (h : InfOK W lbar k)
    (hj : ∀ j, 0 < W.ℓ j ∨ W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1) :
    ∃ m0 M v0 vt c ch z v a, Stands W lbar k m0 M v0 vt c ch z v a := by
  obtain ⟨m0, M, v0, vt, c, ch, z, v, a, h1, h2, h3, h4, h5, h6, -, h8, h9⟩ := claims_market hb h hj
  exact ⟨m0, M, v0, vt, c, ch, z, v, a, h, h4, h1, h2, h3, h5, h6, h8, h9⟩

section Facts

variable {lbar m0 M v0 vt ch : ℝ} {k : ℕ} (E : Stands W lbar k m0 M v0 vt c ch z v a)
include E

theorem Stands.kN_pos (n : IHist S) : 0 < kN (W.full c) plain z n := by
  unfold kN
  rcases (W.full c).tr.par n with _ | i
  · exact E.hyp.reg.K0_pos
  · exact E.m0_pos.trans_le (E.band i).1

theorem Stands.yN_pos (n : IHist S) : 0 < yN (W.full c) plain z n :=
  E.hyp.mreg.Y_pos (cap_pos E.hyp E.box n) (E.kN_pos n)

/-- Whatever is built, claims get something out of output. -/
theorem Stands.pays (n : IHist S) : 0 < (W.prod.α - z n 2 * W.lam n) * yN (W.full c) plain z n
    + (rnN (W.full c) plain z n - iN (W.full c) plain z n) := by
  have hr : ∀ n, Inner (W.full c) n → m0 ≤ z n 0 ∧ z n 0 ≤ M := fun n _ => E.band n
  have h1 := pay_pos E.hyp E.box n (E.box n).2.2.2
  rwa [spN_plain (V := W.full c) hr, show rnN (W.full c) (hold (fun _ => m0) M) z n = rnN (W.full c) plain z n by unfold rnN; rw [kN_plain (V := W.full c) hr],
    show yN (W.full c) (hold (fun _ => m0) M) z n = yN (W.full c) plain z n by unfold yN; rw [kN_plain (V := W.full c) hr]] at h1

theorem Stands.invest (n : IHist S) : 0 ≤ iN (W.full c) plain z n ∧ (W.topUp = 0 → iN (W.full c) plain z n ≤ rnN (W.full c) plain z n) := by
  have hr : ∀ n, Inner (W.full c) n → m0 ≤ z n 0 ∧ z n 0 ≤ M := fun n _ => E.band n
  have h1 := spN_bounds E.hyp E.box n (E.box n).2.2.2
  have h2 := spN_plain (V := W.full c) hr
  have h3 : rnN (W.full c) (hold (fun _ => m0) M) z n = rnN (W.full c) plain z n := by unfold rnN; rw [kN_plain (V := W.full c) hr]
  rw [h2, h3] at h1
  exact ⟨h1.1, fun h0 => by have h4 := h1.2.1; rwa [topUpN_zero _ _ _ h0, add_zero] at h4⟩

/-- All that is eaten is output less what is built, the levy, compute and the cost of work. -/
theorem Stands.eaten [Nonempty S] (n : IHist S) :
    ∑ j, cN (houseM W c) (rM W c z v) (yM W c z v) j (a j) n
      = (W.prod.α + W.prod.ω - W.lam n) * yN (W.full c) plain z n + (rnN (W.full c) plain z n - iN (W.full c) plain z n)
        - builtN (W.full c) z n := by
  have h1 := goodsF E.eq.toAllocF E.hyp E.box E.m0_pos E.v0_pos (fun n => (E.band n).1) (fun n => (E.bandV n).1) n
  have h2 := E.hyp.mreg.rn_eq (cap_pos E.hyp E.box n) (E.kN_pos n)
  have h3 := E.hyp.work_sum _ _ (cap_pos E.hyp E.box n) (E.kN_pos n)
  change ∑ j, W.work j (cap (W.full c) z n) (kN (W.full c) plain z n) = _ at h3
  rw [h3] at h1
  have h4 : rnN (W.full c) plain z n = W.prod.γ * yN (W.full c) plain z n
      - W.prod.uc * min (W.prod.D (kN (W.full c) plain z n)) (cap (W.full c) z n) := h2
  have h5 : ∑ j, cN (houseM W c) (rM W c z v) (yM W c z v) j (a j) n + builtN (W.full c) z n + iN (W.full c) plain z n + W.lam n * yN (W.full c) plain z n
      + W.prod.uc * min (W.prod.D (kN (W.full c) plain z n)) (cap (W.full c) z n) + (1 - W.prod.α - W.prod.γ - W.prod.ω) * yN (W.full c) plain z n
      = yN (W.full c) plain z n := h1
  rw [h4]
  linarith

/-- Nobody eats more than output. -/
theorem Stands.eats_le [Nonempty S] (j : I) (n : IHist S) :
    cN (houseM W c) (rM W c z v) (yM W c z v) j (a j) n ≤ yN (W.full c) plain z n := by
  refine (single_le_sum (f := fun j => cN (houseM W c) (rM W c z v) (yM W c z v) j (a j) n) (fun i _ => (E.eq.pos i n).le) (mem_univ j)).trans ?_
  have h1 := E.eaten n
  have h2 := (E.invest n).1
  have h3 := (price_ruleF E.eq.toAllocF E.m0_pos E.v0_pos (fun n => (E.band n).1) (fun n => (E.bandV n).1) n).1
  have h4 := CompleteLoopVoteMarket.rn_le E.hyp.mreg (cap_pos E.hyp E.box n) (E.kN_pos n)
  have h5 := mul_nonneg (E.ok.lam_nonneg n) (E.yN_pos n).le
  have h6 := mul_le_mul_of_nonneg_right E.hyp.mreg.shares (E.yN_pos n).le
  change (W.prod.α + W.prod.γ + W.prod.ω) * _ ≤ _ at h6
  change rnN (W.full c) plain z n ≤ W.prod.γ * yN (W.full c) plain z n at h4
  linarith

end Facts

/-! ## A price above one -/

/-- **Old claims cost more than one where little capital meets shut financing (PROVED).** Take any equilibrium and any node with financing shut. Suppose a unit of what
wear leaves there brings at least `R` at each next node, and output there is at most `Y'`. If what everybody would then want to eat is less than what there is to eat, a claim
costs more than one. Nothing can be built, so the price has to rise until people are content with that. People may differ in any way. -/
theorem dear_when_shut [Nonempty S] {lbar m0 M v0 vt ch : ℝ} {k : ℕ} (E : Stands W lbar k m0 M v0 vt c ch z v a) (htop : W.topUp = 0) {n : IHist S} (hshut : W.kap n = 0)
    {R Y' : ℝ} (hR0 : 0 < R) (hR : ∀ s, R ≤ (W.prod.α - z (ich n s) 2 * W.lam (ich n s)) * yN (W.full c) plain z (ich n s) / z n 0)
    (hY : ∀ s, yN (W.full c) plain z (ich n s) ≤ Y')
    (hsmall : ∑ j, Y' / (W.P.β j * R) ^ (1 / W.σ j) < (W.prod.α + W.prod.ω - W.lam n) * yN (W.full c) plain z n) :
    1 < price z v n := by
  have hz : 0 < z n 0 := E.m0_pos.trans_le (E.band n).1
  by_contra hle
  push Not at hle
  have hvz : v n ≤ z n 0 := (div_le_one hz).mp hle
  have hvn : 0 < v n := E.v0_pos.trans_le (E.bandV n).1
  have hσ := E.hyp.σ_gt_one
  have hβ := E.hyp.reg.β_pos
  have hY0 : 0 < Y' := (E.yN_pos _).trans_le (hY (Classical.arbitrary S))
  have hr : ∀ s, R ≤ rM W c z v (ich n s) := fun s => by
    have e1 : vIn (W.full c) plain v (ich n s) = v n := by
      unfold vIn; rw [show (W.full c).tr.par (ich n s) = some n from ipar_ich n s]; rfl
    show R ≤ payN (W.full c) plain plain z v (ich n s) / vIn (W.full c) plain v (ich n s)
    rw [e1]
    have h1 : 0 ≤ oldN (W.full c) plain plain z v (ich n s) := by
      unfold oldN
      rw [ite_eq_left (inner_full _)]
      have h2 : 0 ≤ plain (ich n s) (v (ich n s)) := E.v0_pos.le.trans (E.bandV _).1
      split_ifs
      · exact h2
      · exact le_min h2 (mul_nonneg (sub_nonneg.2 E.hyp.reg.δ_le_one) (E.kN_pos _).le)
    have h2 := (E.invest (ich n s)).2 htop
    have h3 : (W.prod.α - z (ich n s) 2 * W.lam (ich n s)) * yN (W.full c) plain z (ich n s) ≤ payN (W.full c) plain plain z v (ich n s) := by
      unfold payN
      change _ ≤ (W.prod.α - z (ich n s) 2 * W.lam (ich n s)) * _ + _ + _
      linarith
    have h4 : 0 < (W.prod.α - z (ich n s) 2 * W.lam (ich n s)) * yN (W.full c) plain z (ich n s) :=
      mul_pos (split_pos E.hyp E.box (ich n s)).2.2.1 (E.yN_pos _)
    exact (hR s).trans (div_le_div₀ (h4.le.trans h3) h3 hvn hvz)
  have hwant : ∀ j, cN (houseM W c) (rM W c z v) (yM W c z v) j (a j) n ≤ Y' / (W.P.β j * R) ^ (1 / W.σ j) := fun j => by
    have hσ0 : 0 < W.σ j := one_pos.trans (hσ j)
    refine le_of_rpow_neg hσ0 (E.eq.pos j n) hY0 (mul_pos (hβ j) hR0) ?_
    have h1 := save_le E.eq.toAllocF hσ hβ j n
    refine le_of_mul_le_mul_left (le_trans ?_ h1) (E.ok.pr_pos n)
    have e : W.pr n * (W.P.β j * R * Y' ^ (-W.σ j)) = ∑ s, W.P.β j * W.pr (ich n s) * (Y' ^ (-W.σ j) * R) := by
      rw [← sum_mul, ← mul_sum, E.ok.pr_sum n]; ring
    rw [e]
    refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (mul_pos (hβ j) (E.ok.pr_pos _)).le
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos (E.eq.pos j _) ((E.eats_le j _).trans (hY s)) (neg_nonpos.mpr hσ0.le)) (hr s) hR0.le
      (Real.rpow_pos_of_pos (E.eq.pos j _) _).le
  have h1 := sum_le_sum fun j (_ : j ∈ univ) => hwant j
  rw [E.eaten n, (price_ruleF E.eq.toAllocF E.m0_pos E.v0_pos (fun n => (E.band n).1) (fun n => (E.bandV n).1) n).2.2.2 hshut] at h1
  linarith [(E.invest n).2 htop]

/-! ## A price below one -/

omit [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] in
/-- Discounted chances up to any depth. -/
theorem disc_le {kp pp : IHist S → ℝ} (h : CompleteLoopTreeRangeInfinite.IChance (S := S) kp pp 1) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (N : ℕ) :
    dsum N (fun n => β ^ (itree S).rank n * pp n) ≤ 1 / (1 - β) := by
  have hdat : ∀ t, CompleteLoopTreeRangeInfinite.dat t (fun n => β ^ (itree S).rank n * pp n) = β ^ t := fun t => by
    have e : CompleteLoopTreeRangeInfinite.dat t (fun n => β ^ (itree S).rank n * pp n) = β ^ t * CompleteLoopTreeRangeInfinite.dat t pp := by
      unfold CompleteLoopTreeRangeInfinite.dat; rw [mul_sum]; rfl
    rw [e, CompleteLoopTreeRangeInfinite.dat_p h t, mul_one]
  rw [CompleteLoopTreeRangeInfinite.dsum_eq, one_div, ← tsum_geometric_of_lt_one hβ.le hβ1]
  simp only [hdat]
  exact (summable_geometric_of_lt_one hβ.le hβ1).sum_le_tsum (range N) fun t _ => pow_nonneg hβ.le t

/-- **A price of one everywhere fails from a large first capital (NEGATIVE).** Take technology, wear, and the patience `β` and curvature `σ` of one household with
`β (1-δ)^(1-σ) < 1`. Say it starts with the part `x` of all claims, or more. Then there is a level of first capital, which depends on `x`, from which no equilibrium has a price of one at
every node. At a price of one that household could sell at a steady rate, so at the start it eats at least a fixed part of what it holds. That is more than all output when capital
is large. Everything else may be anything: other people, votes, levies, chances and closures. -/
theorem price_one_NEGATIVE [Nonempty S] {μ : Mkt} (T : TopReg μ) {β σ δ x : ℝ} (hβ : 0 < β) (hσ : 1 < σ) (hδ1 : δ < 1) (hx : 0 < x)
    (hbs : β * (1 - δ) ^ (1 - σ) < 1) :
    ∃ Kbar, ∀ (W : VInf S I κ J) (lbar m0 M v0 vt c ch : ℝ) (k : ℕ) (z : Plan (IHist S)) (v : IHist S → ℝ) (a : I → IHist S → ℝ) (j : I),
      W.prod = μ → W.P.δ = δ → W.P.β j = β → W.σ j = σ → x ≤ W.x0 j → Kbar ≤ W.P.K0 →
      Stands W lbar k m0 M v0 vt c ch z v a → ¬ ∀ n, price z v n = 1 := by
  set s := 1 - δ with hs
  have hs0 : 0 < s := by rw [hs]; linarith
  obtain ⟨q, ⟨hq0, hq1⟩, hqb⟩ : ∃ q, (0 < q ∧ q < s) ∧ β * q ^ (1 - σ) < 1 := by
    have h1 : Tendsto (fun q : ℝ => β * q ^ (1 - σ)) (𝓝[<] s) (𝓝 (β * s ^ (1 - σ))) :=
      ((Real.continuousAt_rpow_const _ _ (Or.inl hs0.ne')).tendsto.mono_left nhdsWithin_le_nhds).const_mul _
    have h2 : ∀ᶠ q : ℝ in 𝓝[<] s, q < s := self_mem_nhdsWithin
    exact ((((eventually_gt_nhds hs0).filter_mono nhdsWithin_le_nhds).and h2).and (h1.eventually_lt_const hbs)).exists
  set ρ := β * q ^ (1 - σ) with hρ
  have hρ0 : 0 < ρ := mul_pos hβ (Real.rpow_pos_of_pos hq0 _)
  have hρ1 : 0 < 1 - ρ := by linarith
  have hσ1 : 0 < σ - 1 := by linarith
  set κ0 := (s - q) * (1 - ρ) ^ (1 / (σ - 1)) with hκ0
  have hκ : 0 < κ0 * x := mul_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos hρ1 _)) hx
  obtain ⟨Kbar, hKbar⟩ := eventually_atTop.1 (T.inf.eventually_lt_const hκ)
  refine ⟨Kbar, fun W lbar m0 M v0 vt c ch k z v a j e1 e2 e3 e4 hxj hK E hone => ?_⟩
  have hK0 := E.hyp.reg.K0_pos
  have hvz : ∀ n, v n = z n 0 := fun n => by
    have := hone n
    unfold price at this
    rwa [div_eq_one_iff_eq (E.m0_pos.trans_le (E.band n).1).ne'] at this
  have hsW : 1 - W.P.δ = s := by rw [e2]
  -- returns are at least what wear leaves
  have hr : ∀ n, s ≤ rM W c z v n := fun n => by
    have hKn := E.kN_pos n
    have f1 : vIn (W.full c) plain v n = kN (W.full c) plain z n := by
      unfold vIn kN
      rcases (W.full c).tr.par n with _ | i
      · rfl
      · exact hvz i
    show s ≤ payN (W.full c) plain plain z v n / vIn (W.full c) plain v n
    rw [f1, le_div_iff₀ hKn]
    have f2 : s * kN (W.full c) plain z n ≤ oldN (W.full c) plain plain z v n := by
      have hc := E.eq.capital n
      have f3 : restN (W.full c) plain z n = s * kN (W.full c) plain z n := by
        show (1 - W.P.δ) * _ = _; rw [hsW]
      unfold nextK at hc
      unfold oldN
      rw [ite_eq_left (inner_full n)]
      rw [f3] at hc ⊢
      split_ifs at hc ⊢
      · show _ ≤ v n; rw [hvz n, hc]
      · refine le_min ?_ le_rfl
        show _ ≤ v n; rw [hvz n, hc]; exact le_max_right _ _
    have f4 : 0 < ((W.full c).prod.α - z n 2 * (W.full c).lam n) * yN (W.full c) plain z n
      + (rnN (W.full c) plain z n - iN (W.full c) plain z n) := E.pays n
    unfold payN
    linarith
  -- selling at a steady rate
  set F := W.x0 j * W.P.K0 with hF
  have hF0 : 0 < F := mul_pos (hx.trans_le hxj) hK0
  set b : IHist S → ℝ := fun n => q * (q ^ (itree S).rank n * F) with hb
  set low : IHist S → ℝ := fun n => (s - q) * (q ^ (itree S).rank n * F) with hlow
  have hX : ∀ n, 0 < q ^ (itree S).rank n * F := fun n => mul_pos (pow_pos hq0 _) hF0
  have hl0 : ∀ n, 0 < low n := fun n => mul_pos (by linarith) (hX n)
  have hain : ∀ n, ain (houseM W c) j b n = q ^ (itree S).rank n * F := fun n => by
    unfold ain
    rw [show (houseM W c).tr = itree S from rfl]
    rcases hp : (itree S).par n with _ | m
    · rw [(itree S).rank_root n hp, pow_zero, one_mul]; rfl
    · simp only [hb]; rw [(itree S).rank_par n m hp, pow_succ]; ring
  have hle : ∀ n, low n ≤ cN (houseM W c) (rM W c z v) (yM W c z v) j b n := fun n => by
    unfold cN
    rw [hain]
    have h1 := mul_le_mul_of_nonneg_right (hr n) (hX n).le
    have h2 : 0 ≤ yM W c z v j n := mul_nonneg (lab_nonneg E.hyp j n) (mul_pos (split_pos E.hyp E.box n).2.2.2 (E.yN_pos n)).le
    simp only [hlow, hb]
    linarith
  have hbl : Limits (houseM W c) j b := fun n =>
    ⟨(mul_pos hq0 (hX n)).le, fun hk => absurd (show (1 : ℝ) = 0 from hk) one_ne_zero⟩
  have hbp : ∀ n, 0 < cN (houseM W c) (rM W c z v) (yM W c z v) j b n := fun n => (hl0 n).trans_le (hle n)
  have hap := E.eq.pos j
  set ca := cN (houseM W c) (rM W c z v) (yM W c z v) j (a j) with hca
  have hval : ∀ {p : IHist S → ℝ}, (∀ k, 0 < cN (houseM W c) (rM W c z v) (yM W c z v) j p k) → ∀ N,
      valN (atM W c z v (yM W c z v)) 0 j p N
        = dsum N (fun n => 1 / (σ - 1) * (houseM W c).π j n)
          - 1 / (σ - 1) * dsum N fun n => (houseM W c).π j n * cN (houseM W c) (rM W c z v) (yM W c z v) j p n ^ (1 - σ) := fun {p} hq N => by
    rw [← dsum_cmul (S := S), ← CompleteLoopTreeInf.dsum_sub]
    refine dsum_congr fun n _ => ?_
    show (houseM W c).π j n * crraE (W.σ j) (cN (houseM W c) (rM W c z v) (yM W c z v) j p n) = _
    rw [crraE_eq (hq n), e4]
    unfold crraUtility
    rw [← neg_div_neg_eq, neg_sub, neg_sub]; ring
  have hπ : ∀ n, 0 < (houseM W c).π j n := fun n => mul_pos (pow_pos (E.hyp.reg.β_pos j) _) (E.ok.pr_pos n)
  let r0 : IHist S := ⟨0, Fin.elim0⟩
  have hroot : ca r0 ^ (1 - σ) ≤ ((s - q) * F) ^ (1 - σ) / (1 - ρ) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, hN, hN1⟩ := ((E.eq.best j b hbl hbp (ε / (σ - 1)) (div_pos hε hσ1)).and (eventually_gt_atTop 0)).exists
    rw [hval hbp, hval hap] at hN
    have h1 : dsum N (fun n => (houseM W c).π j n * ca n ^ (1 - σ))
        ≤ dsum N (fun n => (houseM W c).π j n * cN (houseM W c) (rM W c z v) (yM W c z v) j b n ^ (1 - σ)) + ε := by
      have h2 : 1 / (σ - 1) * dsum N (fun n => (houseM W c).π j n * ca n ^ (1 - σ))
          ≤ 1 / (σ - 1) * (dsum N (fun n => (houseM W c).π j n * cN (houseM W c) (rM W c z v) (yM W c z v) j b n ^ (1 - σ)) + ε) := by
        rw [mul_add, show 1 / (σ - 1) * ε = ε / (σ - 1) by ring]; linarith
      exact le_of_mul_le_mul_left h2 (one_div_pos.mpr hσ1)
    have h2 : dsum N (fun n => (houseM W c).π j n * cN (houseM W c) (rM W c z v) (yM W c z v) j b n ^ (1 - σ))
        ≤ ((s - q) * F) ^ (1 - σ) * (1 / (1 - ρ)) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (disc_le (chance_of E.ok) hρ0 (by linarith) N) (Real.rpow_pos_of_pos (mul_pos (by linarith) hF0) _).le)
      rw [← dsum_cmul (S := S)]
      refine dsum_mono' (fun n => ?_) N
      refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (hl0 n) (hle n) (by linarith)) (hπ n).le).trans (le_of_eq ?_)
      show W.P.β j ^ (itree S).rank n * W.pr n * ((s - q) * (q ^ (itree S).rank n * F)) ^ (1 - σ) = _
      have g1 : (q ^ (itree S).rank n) ^ (1 - σ) = (q ^ (1 - σ)) ^ (itree S).rank n := by
        rw [← Real.rpow_natCast q, ← Real.rpow_natCast (q ^ (1 - σ)), ← Real.rpow_mul hq0.le, ← Real.rpow_mul hq0.le, mul_comm]
      rw [show (s - q) * (q ^ (itree S).rank n * F) = ((s - q) * F) * q ^ (itree S).rank n by ring,
        Real.mul_rpow (mul_pos (by linarith) hF0).le (pow_pos hq0 _).le, g1, hρ, mul_pow, e3]
      ring
    have h3 : ca r0 ^ (1 - σ) ≤ dsum N (fun n => (houseM W c).π j n * ca n ^ (1 - σ)) := by
      classical
      have g1 := dsum_one (S := S) (n := r0) hN1 (fun n => if n = r0 then (houseM W c).π j n * ca n ^ (1 - σ) else 0) fun k hk => ite_eq_right hk
      have g2 : (houseM W c).π j r0 = 1 := by
        show W.P.β j ^ 0 * W.pr r0 = 1; rw [pow_zero, one_mul]; exact E.ok.pr_root _
      simp only [ite_true, g2, one_mul] at g1
      rw [← g1]
      refine dsum_mono' (fun n => ?_) N
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (hπ n).le (Real.rpow_pos_of_pos (hap n) _).le
    rw [div_eq_mul_one_div]
    linarith
  have hsq : 0 < s - q := by linarith
  have h1 : κ0 * F ≤ ca r0 := by
    have g1 : (κ0 * F) ^ (1 - σ) = ((s - q) * F) ^ (1 - σ) / (1 - ρ) := by
      rw [hκ0, show (s - q) * (1 - ρ) ^ (1 / (σ - 1)) * F = (s - q) * F * (1 - ρ) ^ (1 / (σ - 1)) by ring,
        Real.mul_rpow (mul_pos hsq hF0).le (Real.rpow_pos_of_pos hρ1 _).le, ← Real.rpow_mul hρ1.le,
        show 1 / (σ - 1) * (1 - σ) = -1 by field_simp; ring, Real.rpow_neg_one, div_eq_mul_inv]
    rw [← g1] at hroot
    exact (Real.rpow_le_rpow_iff_of_neg (hap r0) (mul_pos (mul_pos hsq (Real.rpow_pos_of_pos hρ1 _)) hF0) (by linarith)).mp hroot
  have h2 := E.eats_le j r0
  have h3 : yN (W.full c) plain z r0 ≤ μ.top W.P.K0 := by
    rw [← e1]; exact E.hyp.mreg.Y_le_top (cap_pos E.hyp E.box r0) (E.kN_pos r0)
  have h4 := hKbar _ hK
  have h4 := (div_lt_iff₀ (show (0 : ℝ) < W.P.K0 from hK0)).mp h4
  have h5 : κ0 * x * W.P.K0 ≤ κ0 * F := by
    rw [hF, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxj (mul_pos hsq (Real.rpow_pos_of_pos hρ1 _)).le) hK0.le
  linarith

/-- **With financing always open, a price of one can only fail from below.** So somewhere old capital costs less than new, and nothing is built there. -/
theorem price_below_one {lbar m0 M v0 vt ch : ℝ} {k : ℕ} (E : Stands W lbar k m0 M v0 vt c ch z v a) (hopen : ∀ n, W.kap n = 1)
    (h : ¬ ∀ n, price z v n = 1) : ∃ n, price z v n < 1 ∧ builtN (W.full c) z n = 0 := by
  push Not at h
  obtain ⟨n, hn⟩ := h
  have h1 := (price_ruleF E.eq.toAllocF E.m0_pos E.v0_pos (fun n => (E.band n).1) (fun n => (E.bandV n).1) n).2.2.1
    (by rw [hopen n]; exact one_ne_zero)
  exact ⟨n, lt_of_le_of_ne h1.1 hn, h1.2 (lt_of_le_of_ne h1.1 hn)⟩

/-! ## The core is the case of a price of one -/

/-- **The core is the case of a price of one, when financing is always open (PROVED).** A core equilibrium in which capital never falls faster than it wears is an equilibrium with
a market for claims at a price of one at every node, and the other way round. The plan, claims, votes and capital are the same. Where financing is shut the two differ: in the core nobody can buy
an old claim there. -/
theorem core_is_one [Nonempty S] (hopen : ∀ n, W.kap n = 1) :
    VoteEqF W c z (fun n => z n 0) a ↔ W.VoteEq c z a ∧ ∀ n, (1 - W.P.δ) * kN (W.full c) plain z n ≤ z n 0 := by
  have hκ : houseM W c = W.house c := by
    have e : (W.full c).kap = fun _ => 1 := funext hopen
    unfold houseM frameM VInf.house frame
    simp only [e]
  have hin : vIn (W.full c) plain (fun n => z n 0) = kN (W.full c) plain z := by
    funext n; unfold vIn kN; rcases (W.full c).tr.par n with _ | i <;> rfl
  have hx : xM (W.full c) plain (fun n => z n 0) a = xN (W.full c) plain z a := by
    funext n j; unfold xM xN; rw [hin]; rfl
  have hne : ∀ n, (W.full c).kap n ≠ 0 := fun n => by show W.kap n ≠ 0; rw [hopen n]; exact one_ne_zero
  have key : (∀ n, (1 - W.P.δ) * kN (W.full c) plain z n ≤ z n 0) →
      numsM (W.full c) plain plain z (fun n => z n 0) = nums (W.full c) plain z := fun hk => by
    unfold numsM nums
    refine Prod.ext (funext fun n => ?_) rfl
    show payN _ _ _ _ _ n / vIn _ _ _ n = capI _ _ _ n / kN _ _ _ n
    rw [hin]
    congr 1
    unfold payN capI oldN
    rw [ite_eq_left (inner_full n), ite_eq_right (hne n), min_eq_right (show restN (W.full c) plain z n ≤ plain n (z n 0) from hk n)]
    rfl
  have hcapital : (∀ n, z n 0 = nextK (W.full c) plain plain z (fun n => z n 0) n) ↔ ∀ n, (1 - W.P.δ) * kN (W.full c) plain z n ≤ z n 0 := by
    refine forall_congr' fun n => ?_
    unfold nextK
    rw [ite_eq_right (hne n)]
    exact ⟨fun h1 => by rw [h1]; exact le_max_right _ _, fun h1 => (max_eq_left h1).symm⟩
  have main : (∀ n, (1 - W.P.δ) * kN (W.full c) plain z n ≤ z n 0) → (VoteEqF W c z (fun n => z n 0) a ↔ W.VoteEq c z a) := fun hk => by
    have hn := key hk
    have hr : rM W c z (fun n => z n 0) = W.r c z := by unfold rM VInf.r; rw [hn]
    have hy : yM W c z (fun n => z n 0) = W.y c z := by unfold yM VInf.y; rw [hn]
    have hat : atM W c z (fun n => z n 0) = W.at c z := by funext y'; unfold atM VInf.at; rw [hκ, hr]
    have hys : ySplitM (W.full c) plain plain z (fun n => z n 0) a = ySplit (W.full c) plain z a := by
      funext n τ j k; unfold ySplitM ySplit; rw [hn, hx]
    have hinc : incM (W.full c) plain plain z (fun n => z n 0) a = incN (W.full c) plain z a := by
      funext j k C; unfold incM incN; rw [hx]
    have hyi : yInvM (W.full c) plain plain z (fun n => z n 0) a = yInv (W.full c) plain z a := by
      funext n θ j k; unfold yInvM yInv; rw [hn, hx, hinc]
    have hg : GainsF W c z (fun n => z n 0) a = W.Gains c z a := by
      funext j n y'; unfold GainsF VInf.Gains; rw [hκ, hr, hat, hy]
    have hm : MovesF W c z (fun n => z n 0) a = W.Moves c z a := by
      funext n y'; unfold MovesF VInf.Moves; rw [hx, hg]
    constructor
    · rintro ⟨⟨v1, v2, v3, v4, v5, v6, v7, v8⟩, v9, v10⟩
      rw [hκ] at v1; rw [hκ, hr, hy] at v2; rw [hκ, hr, hy, hat] at v3; rw [hm, hys] at v9; rw [hm, hyi] at v10
      exact ⟨⟨v1, v2, v3, v4, v6, v7, v8⟩, v9, v10⟩
    · rintro ⟨⟨v1, v2, v3, v4, v6, v7, v8⟩, v9, v10⟩
      rw [← hκ] at v1; rw [← hκ, ← hr, ← hy] at v2; rw [← hκ, ← hr, ← hy, ← hat] at v3; rw [← hm, ← hys] at v9; rw [← hm, ← hyi] at v10
      exact ⟨⟨v1, v2, v3, v4, hcapital.mpr hk, v6, v7, v8⟩, v9, v10⟩
  constructor
  · intro h
    have hk := hcapital.mp h.capital
    exact ⟨(main hk).mp h, hk⟩
  · rintro ⟨h, hk⟩
    exact (main hk).mpr h

/-! ## Worked examples at yearly numbers -/

section Witness

open EndogenousLoopClosure CompleteLoopProduction CompleteLoopRationed CompleteLoopOneOutcome CorePriceWhenShut
open CompleteLoopTreeRangeWitness CompleteLoopVoteTreeWitness CompleteLoopCapitalRange CorePartPrices
  CompleteLoopOutOfOrder CompleteLoopRepairEquilibrium CompleteLoopRepairInfinite CompleteLoopRepairLedger
  InstitutionalAccessControl
open CompleteLoopVoteTight (cutP_law)
open CompleteLoopVoteEconomy (outC)

/-- Yearly numbers for two unlike households. The first owns three quarters of the claims at the start and does no work. Its patience is `0.94`. The second does all the work,
owns the last quarter and has patience `0.96`. Both have curvature `3/2`, and wear is 8% a year. First capital is `K0`. -/
noncomputable def mixD (K0 : ℝ) : VData (Fin 2) (Fin 1) (Fin 1) :=
  { yearD with P := { yearD.P with β := ![47 / 50, 24 / 25], K0 := K0 }, x0 := ![3 / 4, 1 / 4], ℓ := ![0, 1], σ := fun _ => 3 / 2, tlo := 1 / 2 }

theorem mixD_base {K0 : ℝ} (hK : 0 < K0) : VoteBase (mixD K0) (1 / 50) :=
  { yearD_base with
    reg := { yearD_base.reg with β_pos := fun j => by fin_cases j <;> norm_num [mixD], K0_pos := hK }
    β_lt_one := fun j => by fin_cases j <;> norm_num [mixD]
    σ_gt_one := fun _ => by norm_num [mixD]
    ℓ_nonneg := fun j => by fin_cases j <;> norm_num [mixD]
    ℓ_sum := by simp [mixD, Fin.sum_univ_two]
    x0_nonneg := fun j => by fin_cases j <;> norm_num [mixD]
    x0_sum := by simp [mixD, Fin.sum_univ_two]; norm_num
    able := fun j => Or.inr (by fin_cases j <;> norm_num [mixD])
    tlo_nonneg := by norm_num [mixD]
    tlo_le := by norm_num [mixD, yearD]
    wage_ok := by norm_num [mixD, yearD, fixedL, scarceP, ordP] }

/-- The owner without work meets the condition on how fast it could sell. -/
theorem owner_ok : (47 / 50 : ℝ) * (1 - 2 / 25) ^ (1 - 3 / 2 : ℝ) < 1 := by
  have h1 : (47 / 50 : ℝ) < (1 - 2 / 25 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  rw [show (1 - 3 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg (by norm_num), ← div_eq_mul_inv]
  exact (div_lt_one ((by norm_num : (0 : ℝ) < 47 / 50).trans h1)).mpr h1

/-- The institution starts out of order, as in `CorePriceWhenShut.poorW`, and its levy rule repairs it. Until then financing is shut. First capital is one, which is less
than a tenth of a year's output. -/
noncomputable def mixW : VInf Bool (Fin 2) (Fin 1) (Fin 1) :=
  fromStart reviewer canonicalInstitutionalState (refound canonicalInstitutionalState brokenState) (capped 150) cutP (mixD 1) (1 / 10000)

instance : mixW.Plain := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem mix_ok : InfOK mixW (1 / 50) 2 :=
  { lam_nonneg := poor_ok.lam_nonneg, lam_le := poor_ok.lam_le, open_or := poor_ok.open_or, rows := poor_ok.rows
    pr_pos := poor_ok.pr_pos, pr_root := poor_ok.pr_root, pr_sum := poor_ok.pr_sum }

/-- Output from a capital of one is at least twelve. -/
theorem out_twelve : 12 ≤ outY scarceP 1 := by
  have hb : bse scarceP 1 = 16 := by
    unfold bse FirmOptimalComputeDemand.base
    norm_num [scarceP, ordP, witY]
  have hu : uc scarceP = 4 := by
    norm_num [uc, JointComputeFactorChoice.unitCost, scarceP, ordP, witY]
  have hD : computeAt scarceP 1 = (1 / 5 : ℝ) ^ (20 / 19 : ℝ) := by
    unfold computeAt FirmOptimalComputeDemand.Cstar
    rw [show FirmOptimalComputeDemand.base scarceP.A scarceP.α scarceP.γ 1 scarceP.Lbar = 16 from hb, hu]
    norm_num [scarceP, ordP]
  show 12 ≤ bse scarceP 1 * computeAt scarceP 1 ^ scarceP.γ
  rw [hb, hD, show scarceP.γ = 1 / 20 by norm_num [scarceP, ordP], ← Real.rpow_mul (by norm_num)]
  have h2 : (3 / 4 : ℝ) ≤ (1 / 5 : ℝ) ^ ((20 / 19 : ℝ) * (1 / 20)) := by
    have h3 : ((3 / 4 : ℝ) ^ (19 : ℝ)) ^ ((20 / 19 : ℝ) * (1 / 20)) = 3 / 4 := by
      rw [← Real.rpow_mul (by norm_num)]; norm_num
    rw [← h3]
    exact Real.rpow_le_rpow (by positivity) (by norm_num) (by norm_num)
  linarith

/-- How much a claim that brings `3.72` is wanted at these numbers. -/
theorem want_low {β : ℝ} (hβ : 47 / 50 ≤ β) : (11 / 5 : ℝ) ≤ (β * (93 / 25)) ^ (1 / (3 / 2) : ℝ) := by
  have h0 : (0 : ℝ) < β * (93 / 25) := by linarith
  have h1 : ((11 / 5 : ℝ) ^ (3 / 2 : ℝ)) ≤ β * (93 / 25) := by
    refine le_of_sq_le_sq ?_ h0.le
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
    nlinarith
  calc (11 / 5 : ℝ) = ((11 / 5 : ℝ) ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2) : ℝ) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) h1 (by norm_num)

/-- **Worked example of a price above one (PROVED, non-vacuity).** Yearly numbers, an owner without work and a worker who differ in patience, wealth and work, and an institution
out of order at the start, which its levy rule repairs. There is an equilibrium with a market for claims, votes and no last date in which financing is shut at the first date
and a claim costs more than one there. So `CoreClaimsForever.claims_market`, `save_le`, `save_eq` and `dear_when_shut` all speak of something that is there. -/
theorem dear_witness : ∃ (m0 M v0 vt c ch : ℝ) (z : Plan (IHist Bool)) (v : IHist Bool → ℝ) (a : Fin 2 → IHist Bool → ℝ),
    Stands mixW (1 / 50) 2 m0 M v0 vt c ch z v a ∧ mixW.kap first = 0 ∧ 1 < price z v first := by
  have hb : VoteBase mixW.toVData (1 / 50) := mixD_base one_pos
  have ho := mix_ok
  have hα : scarceP.α = 33 / 100 := by norm_num [scarceP, ordP]
  have hγ : scarceP.γ = 1 / 20 := by norm_num [scarceP, ordP]
  have hδ : scarceP.δ = 2 / 25 := by norm_num [scarceP, ordP]
  obtain ⟨m0, M, v0, vt, c, ch, z, v, a, E⟩ := stands_exist hb ho (fun j => by
    fin_cases j
    · right
      show (47 / 50 : ℝ) * (1 - scarceP.δ) ^ (1 - 3 / 2 : ℝ) < 1
      rw [hδ]; exact owner_ok
    · left; show (0 : ℝ) < 1; exact one_pos)
  have hshut : mixW.kap first = 0 := poor_shut
  refine ⟨m0, M, v0, vt, c, ch, z, v, a, E, hshut, ?_⟩
  obtain ⟨hD, -⟩ := poor_out
  have hY := out_twelve
  have hK1 : kN (mixW.full c) plain z first = 1 := rfl
  have hC1 : cap (mixW.full c) z first = 1 / 4 := year_start.1
  have hz1 : z first 0 = 23 / 25 := by
    have h3 := E.eq.capital first
    unfold nextK at h3
    rw [ite_eq_left (show (mixW.full c).kap first = 0 from hshut)] at h3
    rw [h3]
    show (1 - scarceP.δ) * 1 = _
    rw [hδ]; norm_num
  have hz0 : 0 < z first 0 := by rw [hz1]; norm_num
  have hYn : yN (mixW.full c) plain z first = outY scarceP 1 := by
    show outC scarceP (cap (mixW.full c) z first) (kN (mixW.full c) plain z first) = _
    rw [hK1, hC1]; exact out_free one_pos (hD.trans (by norm_num))
  have hC2 : ∀ s, 1 / 5 ≤ cap (mixW.full c) z (ich first s) := fun s => by
    have h1 : cap (mixW.full c) z (ich first s) = z first 1 := by
      unfold cap; rw [show (mixW.full c).tr.par (ich first s) = some first from ipar_ich first s]
    rw [h1, E.eq.build first]
    unfold capOut
    rw [ite_eq_left (inner_full first), hC1]
    have h3 : 0 ≤ iN (mixW.full c) plain z first / (mixW.full c).bc := div_nonneg (E.invest first).1 hb.bc_pos.le
    have h4 : (mixW.full c).dc = 1 / 5 := rfl
    rw [h4]; linarith
  have hYs : ∀ s, yN (mixW.full c) plain z (ich first s) = outY scarceP (z first 0) := fun s => by
    show outC scarceP (cap (mixW.full c) z (ich first s)) (kN (mixW.full c) plain z (ich first s)) = _
    have h3 : kN (mixW.full c) plain z (ich first s) = z first 0 := by
      unfold kN; rw [show (mixW.full c).tr.par (ich first s) = some first from ipar_ich first s]; rfl
    rw [h3]
    exact out_free hz0 (((computeAt_mono scarceP_regular hz0 (by rw [hz1]; norm_num)).trans hD).trans (hC2 s))
  have hag : scarceP.α + scarceP.γ < 1 := by rw [hα, hγ]; norm_num
  have hY1 : outY scarceP (z first 0) ≤ outY scarceP 1 := outY_mono scarceP_regular hz0 (by rw [hz1]; norm_num)
  have hY2 : outY scarceP 1 ≤ outY scarceP (z first 0) / z first 0 := by
    have := outY_div_anti scarceP_regular hag hz0 (show z first 0 ≤ 1 by rw [hz1]; norm_num)
    rwa [div_one] at this
  refine dear_when_shut E rfl hshut (R := 93 / 25) (Y' := outY scarceP 1) (by norm_num) (fun s => ?_) (fun s => by rw [hYs]; exact hY1) ?_
  · have hl2 := ho.lam_le (ich first s)
    have hl0 := ho.lam_nonneg (ich first s)
    have hτ1 : z (ich first s) 2 ≤ 1 := ((mixW.full c).wide (n := ich first s) (E.eq.split_mem (ich first s))).2.trans hb.thi_le_one
    have h3 : z (ich first s) 2 * mixW.lam (ich first s) ≤ 1 / 50 :=
      (mul_le_mul_of_nonneg_right hτ1 hl0).trans (by rw [one_mul]; exact hl2)
    rw [hYs, show mixW.prod.α = 33 / 100 from hα, mul_div_assoc]
    calc (93 / 25 : ℝ) = 31 / 100 * 12 := by norm_num
      _ ≤ _ := mul_le_mul (by linarith) (hY.trans hY2) (by norm_num) (by linarith)
  · rw [hYn, show mixW.prod.α = 33 / 100 from hα, show mixW.prod.ω = 31 / 50 by
      show 1 - scarceP.α - scarceP.γ = _; rw [hα, hγ]; norm_num]
    have hl := ho.lam_le first
    have hw : ∀ j, outY scarceP 1 / (mixW.P.β j * (93 / 25)) ^ (1 / mixW.σ j) ≤ outY scarceP 1 / (11 / 5) := fun j =>
      div_le_div_of_nonneg_left (by linarith) (by norm_num) (want_low (β := mixW.P.β j) (by
        fin_cases j
        · show (47 / 50 : ℝ) ≤ 47 / 50; exact le_rfl
        · show (47 / 50 : ℝ) ≤ 24 / 25; norm_num))
    rw [Fin.sum_univ_two]
    have h1 := hw 0
    have h2 := hw 1
    nlinarith

/-- The same two people with financing always open, a levy of 1%, and first capital `K0`. -/
noncomputable def mixO (K0 : ℝ) : VInf Bool (Fin 2) (Fin 1) (Fin 1) :=
  { mixD K0 with lam := fun _ => 1 / 100, kap := fun _ => 1, pr := poorW.pr }

instance (K0 : ℝ) : (mixO K0).Plain := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Worked example of a price below one (PROVED, non-vacuity).** The same people, wear and patience, with financing always open. When first capital is large enough there is an
equilibrium in which some claim costs less than one, and nothing is built at that node. How large is not given, so this is no yearly calibration. -/
theorem cheap_witness : ∃ (K0 m0 M v0 vt c ch : ℝ) (z : Plan (IHist Bool)) (v : IHist Bool → ℝ) (a : Fin 2 → IHist Bool → ℝ),
    Stands (mixO K0) (1 / 50) 0 m0 M v0 vt c ch z v a ∧ ∃ n, price z v n < 1 ∧ builtN ((mixO K0).full c) z n = 0 := by
  have hδ : scarceP.δ = 2 / 25 := by norm_num [scarceP, ordP]
  obtain ⟨Kbar, hK⟩ := price_one_NEGATIVE (S := Bool) (I := Fin 2) (κ := Fin 1) (J := Fin 1) yearD_base.top (β := 47 / 50) (σ := 3 / 2) (δ := 2 / 25) (x := 3 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) owner_ok
  set K0 := max Kbar 1
  have hb : VoteBase (mixO K0).toVData (1 / 50) := mixD_base (one_pos.trans_le (le_max_right _ _))
  have ho : InfOK (mixO K0) (1 / 50) 0 :=
    { lam_nonneg := fun _ => by show (0 : ℝ) ≤ 1 / 100; norm_num
      lam_le := fun _ => by show (1 / 100 : ℝ) ≤ 1 / 50; norm_num
      open_or := fun _ => Or.inr rfl
      rows := fun n => by rw [row_eq]; simp [mixO]
      pr_pos := poor_ok.pr_pos, pr_root := poor_ok.pr_root, pr_sum := poor_ok.pr_sum }
  obtain ⟨m0, M, v0, vt, c, ch, z, v, a, E⟩ := stands_exist hb ho (fun j => by
    fin_cases j
    · right
      show (47 / 50 : ℝ) * (1 - scarceP.δ) ^ (1 - 3 / 2 : ℝ) < 1
      rw [hδ]; exact owner_ok
    · left; show (0 : ℝ) < 1; exact one_pos)
  exact ⟨K0, m0, M, v0, vt, c, ch, z, v, a, E, price_below_one E (fun _ => rfl)
    (hK (mixO K0) _ _ _ _ _ _ _ _ z v a 0 rfl hδ rfl rfl le_rfl (le_max_left _ _) E)⟩

end Witness

end CoreClaimsPrice

#print axioms CoreClaimsPrice.save_le
#print axioms CoreClaimsPrice.save_eq
#print axioms CoreClaimsPrice.stands_exist
#print axioms CoreClaimsPrice.dear_when_shut
#print axioms CoreClaimsPrice.price_one_NEGATIVE
#print axioms CoreClaimsPrice.price_below_one
#print axioms CoreClaimsPrice.core_is_one
#print axioms CoreClaimsPrice.dear_witness
#print axioms CoreClaimsPrice.cheap_witness
