/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreLateMeals

/-!
# WIP
-/

namespace CoreAnyCurvature

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopTree CompleteLoopTreeInf CompleteLoopVoteTree
  CompleteLoopVoteTreeHouse CrraGeneralSigma CompleteLoopNodeRange CompleteLoopVoteTreeRange CompleteLoopTreeRange
  CompleteLoopVoteTreeCut CompleteLoopVoteTreeBounds CompleteLoopVoteMarket CompleteLoopRationed
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par crraE crraE_eq dat dat_succ)
open CompleteLoopBorrowFloor CompleteLoopBorrowTree CompleteLoopBorrowForever
open CoreMargins (Best wt)
open CoreLateMeals

universe u

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-! ## One band for all curvatures up to a given one -/

/-- The same economy with curvatures `s`. -/
def sigD (D : VData I κ J) (s : I → ℝ) : VData I κ J := { D with σ := s }

theorem base_sig {D : VData I κ J} {lbar : ℝ} (b : VoteBase D lbar) {s : I → ℝ} (hs : ∀ j, 1 < s j) : VoteBase (sigD D s) lbar :=
  { b with σ_gt_one := hs }

/-- The edges of the capital range at one curvature serve every lower one above one, once the floor is small. -/
theorem edges_sig {D : VData I κ J} {lbar a0 w0 η ζ m M : ℝ} (b : Base D lbar) (ha : 0 < a0) (hη : 0 < η)
    (e : FamEdges (full D) a0 w0 η ζ m M) :
    ∃ m', 0 < m' ∧ m' ≤ m ∧ ∀ s : I → ℝ, (∀ j, 1 < s j ∧ s j ≤ D.σ j) → FamEdges (full (sigD D s)) a0 w0 η ζ m' M := by
  have hd : 0 < 1 - D.P.δ := by linarith [b.δ_lt_one]
  have h1 : ∀ᶠ k in 𝓝[>] (0 : ℝ), ∀ j, 1 ≤ D.P.β j * (a0 * (η * D.prod.top k) / k + (1 - D.P.δ)) := by
    refine eventually_all.2 fun j => ?_
    have hβ := b.reg.β_pos j
    filter_upwards [b.top.zero.eventually_ge_atTop (1 / (D.P.β j * (a0 * η)))] with k hk
    rw [div_le_iff₀ (mul_pos hβ (mul_pos ha hη))] at hk
    have : D.P.β j * (a0 * (η * D.prod.top k) / k) = D.prod.top k / k * (D.P.β j * (a0 * η)) := by ring
    rw [mul_add, this]
    linarith [mul_pos hβ hd]
  obtain ⟨ε, hε, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
  have hε0 : (0 : ℝ) < ε := hε
  have hm' : 0 < min m (ε / 2) := lt_min e.m_pos (half_pos hε0)
  refine ⟨min m (ε / 2), hm', min_le_left _ _, fun s hs => ?_⟩
  have e' := e.lower hm' (min_le_left _ _)
  have hw : ∀ j k, 0 < k → k ≤ min m (ε / 2) → want (full (sigD D s)) a0 η j k ≤ want (full D) a0 η j k := fun j k hk hkm => by
    have hX := hsub ⟨hk, (hkm.trans (min_le_right _ _)).trans_lt (half_lt_self hε0)⟩ j
    have hf : 0 ≤ fY (full D) k := add_nonneg ((full_prim b).Y_pos hk).le (mul_nonneg hd.le hk.le)
    refine div_le_div_of_nonneg_left hf (Real.rpow_pos_of_pos (one_pos.trans_le hX) _) ?_
    exact Real.rpow_le_rpow_of_exponent_le hX (one_div_le_one_div_of_le (one_pos.trans (hs j).1) (hs j).2)
  exact ⟨hm', e'.m_le, e'.le_M, e'.top, fun k hk hkm => (add_le_add le_rfl (sum_le_sum fun j _ => hw j k hk hkm)).trans (e'.drift k hk hkm),
    fun j k hk hkm => (hw j k hk hkm).trans (e'.hold_own j k hk hkm), fun j k hk hkm => (hw j k hk hkm).trans (e'.hold_wage j k hk hkm)⟩

/-- **One band for all curvatures (PROVED).** The band for capital and the floors under compute that hold at curvatures `D.σ`
serve every economy that differs from `D` only in having curvatures above one and up to `D.σ`. -/
theorem bands_sig [Nonempty I] {D : VData I κ J} {lbar : ℝ} (b : VoteBase D lbar) (k : ℕ) :
    ∃ m0 M c cT ch, ∀ s : I → ℝ, (∀ j, 1 < s j ∧ s j ≤ D.σ j) → Bands.{u} (sigD D s) lbar k m0 M c cT ch := by
  have hd : 0 < 1 - D.P.δ := by linarith [b.δ_lt_one]
  have hs := pow_pos hd k
  have hs1 : (1 - D.P.δ) ^ k ≤ 1 := pow_le_one₀ hd.le (by linarith [b.δ_pos])
  have hK0 := b.reg.K0_pos
  have hD0 := b.mreg.D_pos hK0
  have hct := capTot_pos b.reg
  obtain ⟨q0, h1, h2, hq⟩ := CompleteLoopVoteTreeChain.floor_share b.mreg b.dc_nonneg b.dc_lt_one b.bc_pos
  set q := min q0 (capTot D.P / D.prod.D D.P.K0) with hqd
  have hq0 : 0 < q := lt_min h1 (div_pos hct hD0)
  have hq1 : q ≤ 1 := (min_le_left _ _).trans h2
  obtain ⟨m1, M, e1, h4'⟩ := votes_edges b.toBase hq0 hq1 k
  obtain ⟨m, h3, hmm, e⟩ := edges_sig b.toBase (mul_pos (sub_pos.2 D.topUp_ok.2) (sub_pos.2 b.cap_ok))
    (Real.rpow_pos_of_pos (mul_pos hq0 hs) D.prod.g) e1
  have h4 := hmm.trans h4'
  have h5 := e1.le_M
  set m0 := m * (1 - D.P.δ) ^ k with hm0
  have hm : 0 < m0 := mul_pos h3 hs
  have hmK : m0 ≤ D.P.K0 := (mul_le_of_le_one_right h3.le hs1).trans h4
  have hDm := b.mreg.D_pos hm
  set c := q * D.prod.D m0 with hc
  have hc0 : 0 < c := mul_pos hq0 hDm
  have hcq : c ≤ q0 * D.prod.D m0 := mul_le_mul_of_nonneg_right (min_le_left _ _) hDm.le
  obtain ⟨hcD, hrent⟩ := hq m0 hm c hc0 hcq
  have hcT : c ≤ capTot D.P := by
    have h6 := mul_le_mul_of_nonneg_left (b.mreg.D_mono hm hmK) hq0.le
    have h7 := mul_le_mul_of_nonneg_right (min_le_right q0 (capTot D.P / D.prod.D D.P.K0)) hD0.le
    rw [div_mul_cancel₀ _ hD0.ne'] at h7
    exact h6.trans h7
  have hcm : 0 < min c (capTot D.P) := lt_min hc0 hct
  refine ⟨m0, M, min c (capTot D.P), c, max (capTot D.P) (D.prod.D M), fun s hs' => ⟨hm, hmK, h5, hcm, min_le_left _ _,
    fun j hj => mul_pos hj (mul_pos (sub_pos.mpr b.wage_ok) (b.mreg.Y_pos hcm hm)), fun Nd _ _ V hV hcl t hroot => ?_⟩⟩
  have bV : VoteBase V.toVData lbar := hV ▸ base_sig b fun j => (hs' j).1
  obtain ⟨D', tr, lam, kap, pr, cl, lq, lab, lo', hi', rl, keep⟩ := V
  obtain rfl : D' = _ := hV
  set V : VTree Nd I κ J := ⟨sigD D s, tr, lam, kap, pr, cl, lq, lab, lo', hi', rl, keep⟩ with hVd
  have h : VHypT V lbar M (max (capTot V.P) (V.prod.D M)) (fun _ => m0) :=
    hyp_of_base bV t hcl hm hmK h5 hc0 hcT (le_max_left _ _) (le_max_right _ _) hcD hrent
  refine ⟨h, vote_equilibrium_on_tree h (ballot_range_from (V := V) bV.toBase le_rfl le_rfl b.cap_ok b.wage_ok
    hq0 hq1 (e s hs') h3 le_rfl h (fun _ _ => .inl h4) t.rows t.pr_sum hcT fun n => by rw [hcl]; exact le_rfl), fun z a hv hr n => ?_⟩
  exact node_bounds h hm hmK (fun _ => le_rfl) hcm (min_le_right _ _)
    (fun n => by rw [hcl]; exact min_le_left _ _) b.β_lt_one t.pr_sum hroot hv hr n

/-! ## The vote equilibrium at any curvature -/

section Defs

variable {S : Type u} [Fintype S] (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ)

/-- The households' side with one utility for every curvature, `log` among them. -/
noncomputable def houseA : TreeEcon (IHist S) I := frame (W.full c) fun j => uE (W.σ j)

/-- `VInf.Gains` with the utility `uAny`. -/
def GainsA (j : I) (n : IHist S) (y' : I → IHist S → ℝ) : Prop :=
  ∃ b, Limits (houseA W c) j b ∧ (∀ k, ¬ Below (itree S) n k → b k = a j k) ∧
    (∀ k, 0 < cN (houseA W c) (W.r c z) y' j b k) ∧
    ∃ η > 0, ∃ᶠ N in atTop, valN (atNum (houseA W c) (W.r c z) (W.y c z)) 0 j (a j) N + η
      ≤ valN (atNum (houseA W c) (W.r c z) y') 0 j b N

/-- `VInf.Moves` with the utility `uAny`. -/
def MovesA (n : IHist S) (y' : I → IHist S → ℝ) : Prop :=
  ∃ G : Finset I, VotingPower.Decisive ((W.rl n).weights (xN (W.full c) plain z a n)) (W.rl n).quota G ∧
    ∀ i ∈ G, GainsA W c z a i n y'

/-- **A vote equilibrium with no last date at any curvature.** Word for word `VInf.VoteEq`, with the utility `uAny`. -/
structure VoteEqA : Prop where
  limits : ∀ j, Limits (houseA W c) j (a j)
  pos : ∀ j n, 0 < cN (houseA W c) (W.r c z) (W.y c z) j (a j) n
  best : ∀ j b, Limits (houseA W c) j b → (∀ n, 0 < cN (houseA W c) (W.r c z) (W.y c z) j b n) →
    ∀ ε > 0, ∀ᶠ N in atTop, valN (atNum (houseA W c) (W.r c z) (W.y c z)) 0 j b N
      ≤ valN (atNum (houseA W c) (W.r c z) (W.y c z)) 0 j (a j) N + ε
  clear : ∀ n, z n 0 = ∑ j, a j n
  build : ∀ n, z n 1 = capOut (W.full c) plain z n
  split_mem : ∀ n, z n 2 ∈ Set.Icc (W.lo n) (W.hi n)
  share_mem : ∀ n, z n 3 ∈ Set.Icc (0 : ℝ) 1
  split_unbeaten : ∀ n, ∀ τ ∈ Set.Icc (W.lo n) (W.hi n), ¬ MovesA W c z a n (ySplit (W.full c) plain z a n τ)
  invest_unbeaten : ∀ n, ∀ θ ∈ Set.Icc (0 : ℝ) 1, ¬ MovesA W c z a n (yInv (W.full c) plain z a n θ)

variable {W c z a}

/-- **Where no curvature is one it is the core's own equilibrium (PROVED).** -/
theorem voteEqA_iff (hσ : ∀ j, W.σ j ≠ 1) : VoteEqA W c z a ↔ W.VoteEq c z a := by
  have e : houseA W c = W.house c := by
    unfold houseA VInf.house; congr 1; funext j; exact uE_crra (hσ j)
  have eM : ∀ n y', MovesA W c z a n y' ↔ W.Moves c z a n y' := fun n y' => by
    unfold MovesA VInf.Moves GainsA VInf.Gains VInf.at; rw [e]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    rw [e] at h1 h2 h3
    exact ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, fun n τ hτ h => h8 n τ hτ ((eM _ _).2 h), fun n θ hθ h => h9 n θ hθ ((eM _ _).2 h)⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8, h9⟩
    refine ⟨?_, ?_, ?_, h4, h5, h6, h7, fun n τ hτ h => h8 n τ hτ ((eM _ _).1 h), fun n θ hθ h => h9 n θ hθ ((eM _ _).1 h)⟩ <;>
      rw [e] <;> assumption

/-- A household that gains has a positive change in income at its own marginal utility, at any curvature. -/
theorem gain_posA (hσ : ∀ j, 0 < W.σ j) (hπ : ∀ j n, 0 < (houseA W c).π j n) (hκ : ∀ n, W.kap n = 0 ∨ W.kap n = 1)
    {j : I} (hl : Limits (houseA W c) j (a j)) (hp : ∀ n, 0 < cN (houseA W c) (W.r c z) (W.y c z) j (a j) n)
    (hbest : ∀ b, Limits (houseA W c) j b → (∀ n, 0 < cN (houseA W c) (W.r c z) (W.y c z) j b n) →
      ∀ ε > 0, ∀ᶠ N in atTop, valN (atNum (houseA W c) (W.r c z) (W.y c z)) 0 j b N
        ≤ valN (atNum (houseA W c) (W.r c z) (W.y c z)) 0 j (a j) N + ε)
    {n : IHist S} {y' : I → IHist S → ℝ} {N0 : ℕ}
    (hg0 : ∀ k : IHist S, N0 ≤ k.1 → y' j k - W.y c z j k = 0) (hG : GainsA W c z a j n y') :
    0 < dsum N0 (fun k => mu (W.full c) plain z a j k * (y' j k - W.y c z j k)) := by
  classical
  obtain ⟨b, hbl, -, hbp, η, hη, hfr⟩ := hG
  set g : IHist S → ℝ := fun k => y' j k - W.y c z j k with hgdef
  set E := atNum (houseA W c) (W.r c z) (W.y c z) with hE
  set y'' : I → IHist S → ℝ := fun i k => W.y c z i k + if i = j then g k else 0 with hy''
  have hEu : CompleteLoopTreeGain.incomeUp E j g = atNum (houseA W c) (W.r c z) y'' := rfl
  have hcy : ∀ k, cN (houseA W c) (W.r c z) y'' j b k = cN (houseA W c) (W.r c z) y' j b k :=
    fun k => by unfold cN; simp only [hy'', hgdef, ↓reduceIte]; ring
  have hbpos : ∀ k, 0 < cnsA (CompleteLoopTreeGain.incomeUp E j g) 0 j b k := fun k => by
    rw [hEu, cN_eq, hcy]; exact hbp k
  have hbf : Feasible (CompleteLoopTreeGain.incomeUp E j g) 0 j b := by
    rw [hEu]
    exact (feasible_iff hκ fun k => by rw [hcy]; exact hbp k).2 hbl
  have hval : ∀ N, valN (CompleteLoopTreeGain.incomeUp E j g) 0 j b N = valN (atNum (houseA W c) (W.r c z) y') 0 j b N := fun N =>
    dsum_congr fun k _ => by
      show _ * _ = _ * _
      rw [hEu, cN_eq, cN_eq, hcy]; rfl
  have hgb := CompleteLoopTreeGain.gain_bound (E := E) (X := 0) (j := j) (a := a j) (g := g) (N0 := N0)
    (du := fun x => x ^ (-W.σ j)) (hπ j)
    (fun k => by show 0 ≤ W.kap k; rcases hκ k with e | e <;> simp [e])
    (fun x hx y hy => by
      show uE (W.σ j) y ≤ uE (W.σ j) x + x ^ (-W.σ j) * (y - x)
      rw [uE_eq hx, uE_eq hy]
      exact uAny_support (hσ j) hx hy)
    (fun k _ => Real.continuousAt_rpow_const _ _ (Or.inl (hp k).ne'))
    hg0 (fun k _ => hκ k) ((feasible_iff hκ hp).2 hl) hp
    (fun b' hb' hbp' ε hε => hbest b' ((feasible_iff hκ hbp').1 hb') hbp' ε hε) hbf hbpos
  obtain ⟨N, h1, h2⟩ := (hfr.and_eventually (hgb (η / 2) (half_pos hη))).exists
  rw [hval] at h2
  have hD : dsum N0 (fun k => E.π j k * ((fun x => x ^ (-W.σ j)) (cnsA E 0 j (a j) k) * g k))
      = dsum N0 (fun k => mu (W.full c) plain z a j k * (y' j k - W.y c z j k)) :=
    dsum_congr fun k _ => by
      show (W.full c).P.β j ^ (W.full c).tr.rank k * (W.full c).pr k
          * (cN (frame (W.full c) fun j => crraUtility ((W.full c).σ j)) (nums (W.full c) plain z).1
            (nums (W.full c) plain z).2 j (a j) k ^ (-(W.full c).σ j) * g k) = _
      simp only [hgdef]; unfold mu; ring
  rw [hD] at h2
  linarith

end Defs

/-! ## The limit of the curvatures -/

section Limit

variable {S : Type u} [Fintype S] [DecidableEq S] [Nonempty S]

/-- The same economy with no last date and curvatures `s`. Prices, incomes and the law of capital do not see them. -/
def sigW (W : VInf S I κ J) (s : I → ℝ) : VInf S I κ J := { W with σ := s }

omit [DecidableEq S] [Nonempty S] in
/-- Shares of claims and what one more unit of compute brings move continuously with plans. -/
theorem parts_tend {U : VInf S I κ J} {lbar M m0 cT ch : ℝ} {zq : ℕ → Plan (IHist S)} {aq : ℕ → I → IHist S → ℝ} {z : Plan (IHist S)}
    {a : I → IHist S → ℝ} (hfull : VHypT (U.full cT) lbar M ch (fun _ => m0)) (hzB : z ∈ ZBox (U.full cT) M ch)
    (hz : ∀ n i, Tendsto (fun q => zq q n i) atTop (𝓝 (z n i))) (ha : ∀ j n, Tendsto (fun q => aq q j n) atTop (𝓝 (a j n)))
    (hbq : ∀ q n, m0 ≤ zq q n 0 ∧ zq q n 0 ≤ M) (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) :
    (∀ m j, Tendsto (fun q => xN (U.full cT) plain (zq q) (aq q) m j) atTop (𝓝 (xN (U.full cT) plain z a m j))) ∧
    ∀ m j, Tendsto (fun q => mInc (U.full cT) plain (zq q) (aq q) m j) atTop (𝓝 (mInc (U.full cT) plain z a m j)) := by
  set ρ : IHist S → ℝ → ℝ := hold (fun _ => m0) M
  have hzt : Tendsto zq atTop (𝓝 z) := tendsto_pi_nhds.2 fun n => tendsto_pi_nhds.2 fun i => hz n i
  have hkN : ∀ m, Tendsto (fun q => kN (U.full cT) ρ (zq q) m) atTop (𝓝 (kN (U.full cT) ρ z m)) := fun m =>
    ((continuousOn_univ.1 (kN_cont (V := U.full cT) (ψ := fun _ => m0) (M := M) m)).tendsto z).comp hzt
  have hcap : ∀ m, Tendsto (fun q => cap (U.full cT) (zq q) m) atTop (𝓝 (cap (U.full cT) z m)) :=
    fun m => ((continuousOn_univ.1 (cap_cont (V := U.full cT) m)).tendsto z).comp hzt
  have hain : ∀ (u : I → ℝ → ℝ) j m, Tendsto (fun q => ain (frame (U.full cT) u) j (aq q j) m)
      atTop (𝓝 (ain (frame (U.full cT) u) j (a j) m)) := by
    intro u j m
    unfold ain
    rcases (frame (U.full cT) u).tr.par m with _ | p
    · exact tendsto_const_nhds
    · exact ha j p
  have hKp : ∀ m, 0 < kN (U.full cT) ρ z m := fun m => kN_pos hfull z m
  have hCp : ∀ m, 0 < cap (U.full cT) z m := fun m => cap_pos hfull hzB m
  have hxN : ∀ m j, Tendsto (fun q => xN (U.full cT) ρ (zq q) (aq q) m j) atTop
      (𝓝 (xN (U.full cT) ρ z a m j)) := fun m j => (hain _ j m).div (hkN m) (hKp m).ne'
  have hmpc : ∀ m, Tendsto (fun q => mpc (U.full cT) ρ (zq q) m) atTop (𝓝 (mpc (U.full cT) ρ z m)) := fun m =>
    tendsto_const_nhds.mul
      (((hfull.mreg.bs_cont.continuousAt (Ioi_mem_nhds (hKp m))).tendsto.comp (hkN m)).mul
        ((hcap m).rpow_const (Or.inl (hCp m).ne')))
  have hmInc : ∀ m j, Tendsto (fun q => mInc (U.full cT) ρ (zq q) (aq q) m j) atTop
      (𝓝 (mInc (U.full cT) ρ z a m j)) := fun m j =>
    ((hxN m j).mul ((((tendsto_const_nhds.sub ((hz m 2).mul tendsto_const_nhds)).mul (hmpc m)).add
      ((tendsto_const_nhds.mul (hmpc m)).sub tendsto_const_nhds)))).add
      (tendsto_const_nhds.mul (((tendsto_const_nhds.sub ((tendsto_const_nhds.sub (hz m 2)).mul
        tendsto_const_nhds)).mul (hmpc m))))
  have hp : ∀ (w : Plan (IHist S)) (b : I → IHist S → ℝ), (∀ n, m0 ≤ w n 0 ∧ w n 0 ≤ M) →
      xN (U.full cT) ρ w b = xN (U.full cT) plain w b ∧ mInc (U.full cT) ρ w b = mInc (U.full cT) plain w b := fun w b hw => by
    have hx := (marg_hold_plain (W := U) (c := cT) (a := b) hw).1
    refine ⟨hx, ?_⟩
    funext k j; unfold mInc mpc; rw [hx, kN_plain (V := U.full cT) fun n _ => hw n]
  simp only [(hp _ _ (hbq _)).1, (hp _ _ hband).1] at hxN
  simp only [(hp _ _ (hbq _)).2, (hp _ _ hband).2] at hmInc
  exact ⟨hxN, hmInc⟩

omit [DecidableEq S] in
/-- **Vote equilibria at curvatures that go to the economy's own lead to one at those (PROVED)**, also where the own curvature is one. -/
theorem curvature_closed [Nonempty I] {W : VInf S I κ J} {lbar M m0 cT ch : ℝ} {k : ℕ} {t : I → ℝ}
    (hb : VoteBase (sigW W t).toVData lbar) (h : InfOK W lbar k) (hσ : ∀ j, 1 ≤ W.σ j)
    (hj : ∀ j, 0 < W.ℓ j ∨ (∀ n, W.lab j n = 0) ∧ W.P.β j * (1 - W.P.δ) ^ (1 - t j) < 1)
    (hfull : VHypT ((sigW W t).full cT) lbar M ch (fun _ => m0)) (hm0 : 0 < m0) (hmK : m0 ≤ W.P.K0)
    {sq : ℕ → I → ℝ} (hs1 : ∀ q j, 1 < sq q j) (hst : ∀ q j, sq q j ≤ t j) (hsl : ∀ j, Tendsto (fun q => sq q j) atTop (𝓝 (W.σ j)))
    {zq : ℕ → Plan (IHist S)} {aq : ℕ → I → IHist S → ℝ} (hA : ∀ q, (sigW W (sq q)).Alloc cT (zq q) (aq q))
    (hS : ∀ q, (sigW W (sq q)).Slopes cT (zq q) (aq q)) (hbq : ∀ q n, m0 ≤ zq q n 0 ∧ zq q n 0 ≤ M)
    (hBq : ∀ q, zq q ∈ ZBox ((sigW W t).full cT) M ch) {z : Plan (IHist S)} {a : I → IHist S → ℝ}
    (hz : ∀ n i, Tendsto (fun q => zq q n i) atTop (𝓝 (z n i))) (ha : ∀ j n, Tendsto (fun q => aq q j n) atTop (𝓝 (a j n))) :
    VoteEqA W cT z a := by
  set U := sigW W t with hU
  have hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M := fun n =>
    ⟨ge_of_tendsto' (hz n 0) fun q => (hbq q n).1, le_of_tendsto' (hz n 0) fun q => (hbq q n).2⟩
  have hin : ∀ n i {lo hi : ℝ}, (∀ q, zq q n i ∈ Set.Icc lo hi) → z n i ∈ Set.Icc lo hi :=
    fun n i _ _ hq => isClosed_Icc.mem_of_tendsto (hz n i) (Eventually.of_forall hq)
  have hzB : z ∈ ZBox (U.full cT) M ch := fun n =>
    ⟨hin n 0 fun q => (hBq q n).1, hin n 1 fun q => (hBq q n).2.1, hin n 2 fun q => (hBq q n).2.2.1,
      hin n 3 fun q => (hBq q n).2.2.2⟩
  have hzt : Tendsto zq atTop (𝓝 z) := tendsto_pi_nhds.2 fun n => tendsto_pi_nhds.2 fun i => hz n i
  have hzw : Tendsto zq atTop (𝓝[ZBox (U.full cT) M ch] z) := tendsto_nhdsWithin_iff.2 ⟨hzt, Eventually.of_forall hBq⟩
  have hnums := ((nums_cont (MM := M) hfull).continuousWithinAt hzB).tendsto.comp hzw
  have hpl : ∀ {w : Plan (IHist S)}, (∀ n, m0 ≤ w n 0 ∧ w n 0 ≤ M) →
      nums (U.full cT) (hold (fun _ => m0) M) w = nums (U.full cT) plain w ∧
        capOut (U.full cT) (hold (fun _ => m0) M) w = capOut (U.full cT) plain w := fun hw =>
    nums_hold_plain (V := U.full cT) fun n _ => hw n
  have hrl : ∀ n, Tendsto (fun q => U.r cT (zq q) n) atTop (𝓝 (U.r cT z n)) := fun n => by
    have t := tendsto_pi_nhds.1 ((continuous_fst.tendsto _).comp hnums) n
    simp only [Function.comp_def, (hpl (hbq _)).1, (hpl hband).1] at t
    exact t
  have hyl : ∀ j n, Tendsto (fun q => U.y cT (zq q) j n) atTop (𝓝 (U.y cT z j n)) := fun j n => by
    have t := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp hnums) j) n
    simp only [Function.comp_def, (hpl (hbq _)).1, (hpl hband).1] at t
    exact t
  have hclear : ∀ n, z n 0 = ∑ j, a j n := fun n =>
    tendsto_nhds_unique (hz n 0) ((tendsto_finsetSum _ fun j _ => ha j n).congr fun q => ((hA q).clear n).symm)
  have hbuild : ∀ n, z n 1 = capOut (U.full cT) plain z n := fun n => by
    have t := ((capOut_cont (MM := M) hfull n).continuousWithinAt hzB).tendsto.comp hzw
    simp only [Function.comp_def, (hpl (hbq _)).2, (hpl hband).2] at t
    exact tendsto_nhds_unique (hz n 1) (t.congr fun q => ((hA q).build n).symm)
  have hmk : ∀ n, m0 ≤ kFl (U.full cT) (fun _ => m0) n := fun n => kFl_ge hfull hmK n
  -- the household's own data
  have hd : 0 < 1 - W.P.δ := by linarith [show W.P.δ < 1 from hb.δ_lt_one]
  have hπ : ∀ j n, 0 < (U.house cT).π j n := fun j n => mul_pos (pow_pos (hb.reg.β_pos j) _) (h.pr_pos n)
  have hF : ∀ j, 0 ≤ (U.house cT).F0 j := fun j => mul_nonneg (hb.x0_nonneg j) hb.reg.K0_pos.le
  have hU' : InfOK U lbar k := ⟨h.lam_nonneg, h.lam_le, h.open_or, h.rows, h.pr_pos, h.pr_root, h.pr_sum⟩
  obtain ⟨wl, hwl, hwX⟩ := CompleteLoopBorrowZero.wage_floor hfull
  have hylow : ∀ q j n, W.lq * W.ℓ j * wl ≤ U.y cT (zq q) j n := fun q j n => by
    have h1 := mul_le_mul_of_nonneg_left (wage_low hfull (hBq q) n) (lab_nonneg hfull j n)
    have h2 := mul_le_mul (W.keep.lab_low j n) ((hwX n).trans (half_le_self (low_pos hfull n).le)) hwl.le (lab_nonneg hfull j n)
    refine h2.trans (h1.trans (le_of_eq ?_))
    show (nums (U.full cT) (hold (fun _ => m0) M) (zq q)).2 j n = _
    rw [(hpl (hbq q)).1]; rfl
  have hrB : ∀ q n, 1 - W.P.δ ≤ U.r cT (zq q) n ∧ U.r cT (zq q) n ≤ RbV (U.full cT) m0 M := fun q n => by
    have h1 := ret_mem hfull (hBq q) hm0 hmk n
    rw [(hpl (hbq q)).1] at h1; exact h1
  have hRb : 0 < RbV (U.full cT) m0 M := hd.trans_le ((hrB 0 ⟨0, Fin.elim0⟩).1.trans (hrB 0 ⟨0, Fin.elim0⟩).2)
  have hlq := W.keep.lq_pos
  have hplan : ∀ j, Limits (U.house cT) j (a j) ∧ (∀ n, 0 < cN (U.house cT) (U.r cT z) (U.y cT z) j (a j) n) ∧
      ∀ b, Limits (U.house cT) j b → (∀ n, 0 < cN (U.house cT) (U.r cT z) (U.y cT z) j b n) → ∀ ε > 0, ∀ᶠ N in atTop,
        dsum N (fun n => (U.house cT).π j n * uAny (W.σ j) (cN (U.house cT) (U.r cT z) (U.y cT z) j b n))
          ≤ dsum N (fun n => (U.house cT).π j n * uAny (W.σ j) (cN (U.house cT) (U.r cT z) (U.y cT z) j (a j) n)) + ε := fun j => by
    have hℓ := hb.ℓ_nonneg j
    set w := if 0 < W.ℓ j then W.lq * W.ℓ j * wl else 1 with hw
    have hw0 : 0 < w := by
      rw [hw]; split_ifs with e
      · exact mul_pos (mul_pos hlq e) hwl
      · exact one_pos
    obtain ⟨τ, hτ0, hτ⟩ := late_small (E := U.house cT) (j := j) (hπ j) rfl (hb.reg.β_pos j) (hb.β_lt_one j) (fun n => by
        show ∑ s, W.P.β j ^ (n.1 + 1) * W.pr (ich n s) = W.P.β j * (W.P.β j ^ n.1 * W.pr n)
        rw [← mul_sum, h.pr_sum, pow_succ]; ring) (by
        show ∑ v : Fin 0 → S, W.P.β j ^ 0 * W.pr ⟨0, v⟩ ≤ 1
        simp [h.pr_root]) (hF j) hd (sub_le_self _ (show 0 ≤ W.P.δ from hb.δ_pos.le)) (s := t j) hRb hw0
    have hPO : ∀ q, PaidOr ((U.house cT).F0 j) (U.house cT).dep (W.P.β j) (t j) w (U.y cT (zq q) j) := fun q => by
      by_cases e : 0 < W.ℓ j
      · left; intro n; rw [hw, ite_eq_left e]; exact hylow q j n
      · obtain ⟨e1, e2⟩ := (hj j).resolve_left e
        refine Or.inr ⟨fun n => ?_, mul_pos ((hb.able j).resolve_left e) hb.reg.K0_pos, e2⟩
        show W.lab j n * _ = 0
        rw [e1, zero_mul]
    have hB : ∀ q, Best { U.house cT with u := fun i => crraE (sq q i) } (U.r cT (zq q)) (U.y cT (zq q)) j (aq q j) := fun q =>
      ⟨(hA q).limits j, (hA q).pos j, (hA q).best j⟩
    obtain ⟨pl, low, Q, hp1, hp2, hp3, -⟩ := safe_plan hb hU' cT (yl := W.lq * W.ℓ j * wl)
      (fun e => mul_pos (mul_pos hlq e) hwl) (mul_nonneg (mul_nonneg hlq.le hℓ) hwl.le) ((hj j).imp_right And.right)
    exact best_limit (E := U.house cT) (σq := fun q => sq q j) (uq := fun q i => crraE (sq q i)) (hπ j) rfl (hF j) hd.le
      (fun q => hs1 q j) (hσ j) (hsl j) (fun _ => rfl) (fun q n => hd.le.trans (hrB q n).1)
      (fun q n => (mul_nonneg (mul_nonneg hlq.le hℓ) hwl.le).trans (hylow q j n)) hB hrl (hyl j) (ha j) hp1 hp2
      (fun q n => hp3 n _ _ (hrB q n).1 (hylow q j n)) hτ0
      (fun q => hτ (sq q j) _ _ _ _ (hs1 q j) (hst q j) rfl (hrB q) (hPO q) (hB q))
  have hlim : ∀ j, Limits (houseA W cT) j (a j) := fun j => (hplan j).1
  have hpos : ∀ j n, 0 < cN (houseA W cT) (W.r cT z) (W.y cT z) j (a j) n := fun j => (hplan j).2.1
  have hval : ∀ j (b : IHist S → ℝ), (∀ n, 0 < cN (houseA W cT) (W.r cT z) (W.y cT z) j b n) → ∀ N,
      valN (atNum (houseA W cT) (W.r cT z) (W.y cT z)) 0 j b N
        = dsum N (fun n => (U.house cT).π j n * uAny (W.σ j) (cN (U.house cT) (U.r cT z) (U.y cT z) j b n)) := fun j b hp N =>
    dsum_congr fun n _ => congrArg (_ * ·) (uE_eq (hp n))
  have hbest : ∀ j b, Limits (houseA W cT) j b → (∀ n, 0 < cN (houseA W cT) (W.r cT z) (W.y cT z) j b n) →
      ∀ ε > 0, ∀ᶠ N in atTop, valN (atNum (houseA W cT) (W.r cT z) (W.y cT z)) 0 j b N
        ≤ valN (atNum (houseA W cT) (W.r cT z) (W.y cT z)) 0 j (a j) N + ε := fun j b hbl hbp ε hε => by
    simp only [hval j b hbp, hval j _ (hpos j)]
    exact (hplan j).2.2 b hbl hbp ε hε
  -- the votes
  obtain ⟨hxl, hil⟩ := parts_tend hfull hzB hz ha hbq hband
  have hx0 : ∀ n j, 0 ≤ xN (U.full cT) plain z a n j := fun n j => by
    rw [← (marg_hold_plain (W := U) (c := cT) (a := a) hband).1]
    refine div_nonneg ?_ (kN_pos hfull z n).le
    exact ain_nonneg (E := U.house cT) rfl (hF j) (fun m => (hlim j m).1) n
  have hvw : ∀ n, vw (U.full cT) plain z a n = xN (U.full cT) plain z a n := fun n => funext fun j => max_eq_right (hx0 n j)
  have hwt : ∀ n j, Tendsto (fun q => (W.rl n).weights (xN (U.full cT) plain (zq q) (aq q) n) j) atTop
      (𝓝 ((W.rl n).weights (xN (U.full cT) plain z a n) j)) := fun n j =>
    ((W.keep.cont hfull.weights_cont n j).tendsto _).comp (tendsto_pi_nhds.2 fun j => hxl n j)
  set m : I → IHist S → ℝ := mu (W.full cT) plain z a
  set mq : ℕ → I → IHist S → ℝ := fun q => mu ((sigW W (sq q)).full cT) plain (zq q) (aq q)
  have hm : ∀ j n, 0 < m j n := fun j n => mul_pos (hπ j n) (Real.rpow_pos_of_pos (hpos j n) _)
  have hmq : ∀ q j n, 0 < mq q j n := fun q j n => mul_pos (hπ j n) (Real.rpow_pos_of_pos ((hA q).pos j n) _)
  have hml : ∀ j n, Tendsto (fun q => mq q j n) atTop (𝓝 (m j n)) := fun j n => by
    have hc : Tendsto (fun q => cN (U.house cT) (U.r cT (zq q)) (U.y cT (zq q)) j (aq q j) n) atTop
        (𝓝 (cN (U.house cT) (U.r cT z) (U.y cT z) j (a j) n)) := by
      refine (((hrl n).mul ?_).add (hyl j n)).sub (ha j n)
      simp only [ain_eq (E := U.house cT) rfl]
      rcases ipar n with _ | p
      · exact tendsto_const_nhds
      · exact ha j p
    exact (hc.rpow (hsl j).neg (Or.inl (hpos j n).ne')).const_mul _
  have hdI : ∀ n j, Tendsto (fun q => dInvAt U cT (zq q) (aq q) (mq q) n j) atTop (𝓝 (dInvAt U cT z a m n j)) := fun n j =>
    (((hml j n).mul (hxl n j)).neg).add
      (tendsto_finsetSum _ fun s _ => ((hml j (ich n s)).mul (hil (ich n s) j)).div_const _)
  have hl0 : LoanOK (U.full cT) lbar M m0 4 (fun _ => m0) (fun _ _ => 0) :=
    { nonneg := fun _ _ => le_rfl
      carry := fun j n => by
        have : bef (U.full cT).tr (fun (_ : I) (_ : IHist S) => (0 : ℝ)) j n = 0 := by
          unfold bef; split <;> rfl
        rw [this, mul_zero, mul_zero]
        exact mul_nonneg (lab_nonneg hfull j n) (low_pos hfull n).le }
  have hgain := fun {i n y' N0} => gain_posA (W := W) (c := cT) (z := z) (a := a) (y' := y') (N0 := N0) (n := n)
    (fun j => one_pos.trans_le (hσ j)) hπ h.open_or (hlim i) (hpos i) (hbest i)
  refine ⟨hlim, hpos, hbest, hclear, hbuild, fun n => hin n 2 fun q => (hA q).split_mem n, fun n => hin n 3 fun q => (hA q).share_mem n,
    ?_, ?_⟩
  · rintro n τ hτ ⟨G, hG, hg⟩
    refine split_no_move_at (W := U) (c := cT) (a := a) hm (fun n G _ hG hp => ?_) (fun n G _ hG hp => ?_) hfull hzB hband n τ hτ G
      (by rw [hvw]; exact hG) fun i hi => hgain (fun k hk => ?_) (hg i hi)
    · rw [hvw] at hG
      refine lim_of_ev (hz n 2) ?_
      filter_upwards [decisive_ev (hwt n) hG, (eventually_all_finset G).2 fun i hi =>
        (tendsto_const_nhds.sub (hxl n i)).eventually (lt_mem_nhds (hp i hi))] with q hd hg
      exact (hS q).split_up n G hd fun i hi => mul_pos (hmq q i n) (hg i hi)
    · rw [hvw] at hG
      refine lim_of_ev (hz n 2) ?_
      filter_upwards [decisive_ev (hwt n) hG, (eventually_all_finset G).2 fun i hi =>
        (tendsto_const_nhds.sub (hxl n i)).eventually (gt_mem_nhds (hp i hi))] with q hd hg
      exact (hS q).split_down n G hd fun i hi => mul_neg_of_pos_of_neg (hmq q i n) (hg i hi)
    · show ySplit (W.full cT) plain z a n τ i k - W.y cT z i k = 0
      unfold ySplit VInf.y
      rw [ite_eq_right fun e => by rw [e] at hk; omega]; ring
  · rintro n θ hθ ⟨G, hG, hg⟩
    refine invest_no_move_at (W := U) (c := cT) (a := a) hm hbuild (fun j n => ?_) (fun n G _ hG hp => ?_) (fun n G _ hG hp => ?_)
      hfull hl0 hm0 hmK hzB hband n θ hθ G (by rw [hvw]; exact hG) fun i hi => hgain (fun k hk => ?_) (hg i hi)
    · have : bef (U.full cT).tr (fun (_ : I) (_ : IHist S) => (0 : ℝ)) j n = 0 := by
        unfold bef; split <;> rfl
      rw [this, neg_zero]
      exact ain_nonneg (E := U.house cT) rfl (hF j) (fun m => (hlim j m).1) n
    · rw [hvw] at hG
      refine lim_of_ev (hz n 3) ?_
      filter_upwards [decisive_ev (hwt n) hG, (eventually_all_finset G).2 fun i hi =>
        (hdI n i).eventually (lt_mem_nhds (hp i hi))] with q hd hg
      exact (hS q).invest_up n G hd fun i hi => hg i hi
    · rw [hvw] at hG
      refine lim_of_ev (hz n 3) ?_
      filter_upwards [decisive_ev (hwt n) hG, (eventually_all_finset G).2 fun i hi =>
        (hdI n i).eventually (gt_mem_nhds (hp i hi))] with q hd hg
      exact (hS q).invest_down n G hd fun i hi => hg i hi
    · show yInv (W.full cT) plain z a n θ i k - W.y cT z i k = 0
      unfold yInv VInf.y
      rw [ite_eq_right fun e => by rw [e] at hk; omega,
        ite_eq_right (show ¬ (W.full cT).tr.par k = some n from fun e => by
          have : k.1 = n.1 + 1 := (itree S).rank_par k n e
          omega)]
      ring

/-- **Vote equilibria at any curvature of one and above, `log` among them (PROVED).** `D` may give each household its own curvature,
one or more. One band for capital and one floor under compute serve every tree with no last date, all levies up to `lbar` and at most
`k` closures in a row. On each there is a vote equilibrium: best plans at `uAny`, claims that add up to capital,
compute built from the rent, and ballots that no decisive group can better. -/
theorem any_curvature_in_band [Nonempty I] {D : VData I κ J} {lbar : ℝ} (hb : VoteBase (sigD D fun _ => 2) lbar)
    (hσ : ∀ j, 1 ≤ D.σ j) (hj : ∀ j, D.ℓ j = 0 → D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1) (k : ℕ) :
    ∃ m0 M cT ch, 0 < m0 ∧ 0 < cT ∧ ∀ (S : Type u) [Fintype S] [DecidableEq S] [Nonempty S] (W : VInf S I κ J), W.toVData = D →
      InfOK W lbar k → (∀ j, W.ℓ j = 0 → ∀ n, W.lab j n = 0) →
        ∃ z a, VoteEqA W cT z a ∧ ∀ n, (m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ cT ≤ z n 1 ∧ z n 1 ≤ ch := by
  have hd : 0 < 1 - D.P.δ := by linarith [show D.P.δ < 1 from hb.δ_lt_one]
  -- one step above curvature one at which nobody without work is too patient
  obtain ⟨ε, ⟨hε0, hε1⟩, hε⟩ : ∃ ε : ℝ, (0 < ε ∧ ε < 1) ∧ ∀ j, D.P.β j * (1 - D.P.δ) ^ (1 - (1 + ε)) < 1 := by
    have h1 : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ j, D.P.β j * (1 - D.P.δ) ^ (1 - (1 + e)) < 1 := by
      refine eventually_all.2 fun j => ?_
      have hc : Continuous fun e : ℝ => D.P.β j * (1 - D.P.δ) ^ (1 - (1 + e)) :=
        continuous_const.mul (continuous_const.rpow (by fun_prop) fun _ => Or.inl hd.ne')
      refine ((hc.tendsto 0).eventually_lt_const ?_).filter_mono nhdsWithin_le_nhds
      simpa using show D.P.β j < 1 from hb.β_lt_one j
    exact ((show ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e ∧ e < 1 from Ioo_mem_nhdsGT one_pos).and h1).exists
  set t : I → ℝ := fun j => if 1 < D.σ j then D.σ j else 1 + ε with ht
  set sq : ℕ → I → ℝ := fun q j => if 1 < D.σ j then D.σ j else 1 + ε * (1 / ((q : ℝ) + 1)) with hsq
  have hq0 : ∀ q : ℕ, 0 < 1 / ((q : ℝ) + 1) ∧ 1 / ((q : ℝ) + 1) ≤ 1 := fun q =>
    ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]⟩
  have ht1 : ∀ j, 1 < t j := fun j => by
    simp only [ht]; split_ifs with e
    · exact e
    · linarith
  have hs1 : ∀ q j, 1 < sq q j := fun q j => by
    simp only [hsq]; split_ifs with e
    · exact e
    · linarith [mul_pos hε0 (hq0 q).1]
  have hst : ∀ q j, sq q j ≤ t j := fun q j => by
    simp only [hsq, ht]; split_ifs with e
    · exact le_rfl
    · linarith [mul_le_of_le_one_right hε0.le (hq0 q).2]
  have hsl : ∀ j, Tendsto (fun q => sq q j) atTop (𝓝 (D.σ j)) := fun j => by
    simp only [hsq]; split_ifs with e
    · exact tendsto_const_nhds
    · rw [le_antisymm (not_lt.1 e) (hσ j)]
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ε).const_add 1
  have hjt : ∀ j, D.ℓ j = 0 → D.P.β j * (1 - D.P.δ) ^ (1 - t j) < 1 := fun j e => by
    simp only [ht]; split_ifs
    · exact hj j e
    · exact hε j
  have hbs : ∀ s : I → ℝ, (∀ j, 1 < s j) → VoteBase (sigD D s) lbar := fun s hs => base_sig hb hs
  obtain ⟨m0, M, c, cT, ch, B⟩ := bands_sig.{u} (hbs t ht1) k
  have B0 := B t fun j => ⟨ht1 j, le_rfl⟩
  have hm0 := B0.1
  have hcT := B0.2.2.2.1.trans_le B0.2.2.2.2.1
  refine ⟨m0, M, cT, ch, hm0, hcT, fun S _ _ _ W hW h hown => ?_⟩
  subst hW
  have hI : ∀ s, InfOK (sigW W s) lbar k := fun s => ⟨h.lam_nonneg, h.lam_le, h.open_or, h.rows, h.pr_pos, h.pr_root, h.pr_sum⟩
  have hjq : ∀ s : I → ℝ, (∀ j, s j ≤ t j) → ∀ j, 0 < W.ℓ j ∨ W.P.β j * (1 - W.P.δ) ^ (1 - s j) < 1 := fun s hs j => by
    rcases (hb.ℓ_nonneg j).eq_or_lt with e | e
    · refine Or.inr (lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (hb.reg.β_pos j).le) (hjt j e.symm))
      exact Real.rpow_le_rpow_of_exponent_ge hd (sub_le_self _ hb.δ_pos.le) (by linarith [hs j])
    · exact Or.inl e
  have key : ∀ q, ∃ z a, (sigW W (sq q)).Alloc cT z a ∧ (sigW W (sq q)).Slopes cT z a ∧ (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
      z ∈ ZBox ((sigW W t).full cT) M ch ∧ (∀ n i, z n i ∈ Set.Icc (W.zlo m0 cT n i) (W.zhi M ch n i)) := fun q => by
    obtain ⟨zT, aT, φ, z, a, h1, -, -, -, hφ, hT, hzl, hal, hA, hband, hmem, hlohi, hzB, hfull, hzbox⟩ :=
      limit_core_from (W := sigW W (sq q)) (hbs _ (hs1 q)) (hI _) (hjq _ (hst q)) (B _ fun j => ⟨hs1 q j, hst q j⟩)
    exact ⟨z, a, hA, slopes_of_limit h1 hφ hT hzl hal hA hband hmem hlohi hzB hfull hzbox, hband, hzB, hzbox⟩
  choose zq aq hA hS hbq hBq hxq using key
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfull, -⟩ :=
    limit_core_from (W := sigW W t) (hbs t ht1) (hI _) (hjq _ fun _ => le_rfl) B0
  -- a part of them converges node by node
  have haq : ∀ q j n, aq q j n ∈ Set.Icc 0 M := fun q j n => by
    refine ⟨((hA q).limits j n).1, (single_le_sum (f := fun i => aq q i n) (fun i _ => ((hA q).limits i n).1) (mem_univ j)).trans ?_⟩
    rw [← (hA q).clear n]; exact (hbq q n).2
  have hK : IsCompact ((Set.pi Set.univ fun _ : I => Set.pi Set.univ fun _ : IHist S => Set.Icc 0 M) ×ˢ
      Set.pi Set.univ fun n : IHist S => Set.pi Set.univ fun i : Fin 4 => Set.Icc (W.zlo m0 cT n i) (W.zhi M ch n i)) :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc)
  obtain ⟨⟨a, z⟩, ⟨-, hzm⟩, φ, hφ, hl⟩ := hK.tendsto_subseq (x := fun q => (aq q, zq q))
    fun q => ⟨fun j _ n _ => haq q j n, fun n _ i _ => hxq q n i⟩
  have ha : ∀ j n, Tendsto (fun q => aq (φ q) j n) atTop (𝓝 (a j n)) := fun j n =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ((continuous_fst.tendsto _).comp hl) j) n
  have hz : ∀ n i, Tendsto (fun q => zq (φ q) n i) atTop (𝓝 (z n i)) := fun n i =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp hl) n) i
  refine ⟨z, a, curvature_closed (t := t) (sq := fun q => sq (φ q)) (hbs t ht1) h hσ (fun j => ?_) hfull hm0 B0.2.1
    (fun q => hs1 _) (fun q => hst _) (fun j => (hsl j).comp hφ.tendsto_atTop) (fun q => hA _) (fun q => hS _) (fun q => hbq _)
    (fun q => hBq _) hz ha, fun n => ⟨hzm n trivial 0 trivial, hzm n trivial 1 trivial⟩⟩
  rcases (hb.ℓ_nonneg j).eq_or_lt with e | e
  · exact Or.inr ⟨hown j e.symm, hjt j e.symm⟩
  · exact Or.inl e

end Limit

end CoreAnyCurvature
