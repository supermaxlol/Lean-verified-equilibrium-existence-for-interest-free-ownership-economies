/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreClaimsBand
import CoreClaimsCatch
import CompleteLoopVoteTreeCut

/-!
# A market for claims with no last date

Status: PROVED.

Capital can't be turned back into goods. Old claims are sold at every node, also where financing is shut. `CoreClaimsBand` finds an equilibrium on every finite tree, in one band.
Here the trees grow, and the equilibria converge to one with no last date.

* `not_trade`: whoever starts with claims can always keep what wear leaves of them. Whatever claims cost, it eats at least a number that doesn't see the tree. This is the safe
  plan that the limit needs, and it differs by cut, because prices do.
* `market_limit`: the laws at each node, best plans and the votes' slopes pass to the limit.
* `claims_market`: for every economy of the core there is an equilibrium with a market for claims and no last date. People plan best for ever, and no decisive coalition gains from another
  split or another investment share. Worked examples at yearly numbers are in `CoreClaimsPrice`, which also says when the price is one, above one and below one.
* `price_ruleF`, `goodsF`: capital is never eaten, a claim costs at most one where financing is open, and every use of output is named.

## Limits
- Curvature is above one for every household. An owner without work has to meet `β (1-δ)^(1-σ) < 1`, as in the core. It rules out very patient owners. Not shown to be needed here.
- Votes take the prices of claims as given. A gain is read weakly, as in the core.
- Prices are bounded. The band can be very wide, and nothing says that prices stay near one.
- Nothing here says that a price is at most what later payments are worth to one holder.
- One outcome is not claimed.
-/

namespace CoreClaimsForever

open Finset Filter Topology
open CompleteLoopTree CompleteLoopTreeInf CompleteLoopVoteTree CompleteLoopVoteTreeHouse CrraGeneralSigma
  CompleteLoopNodeRange CompleteLoopVoteTreeRange CompleteLoopVoteTreeCut CoreClaimsTree CoreClaimsBand CompleteLoopRationed
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par IChance crraE crraE_eq)
open CompleteLoopTreeGain (incomeUp gain_bound)

universe u

variable {S : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-! ## The equilibrium with no last date -/

section Defs

variable [Fintype S] (W : VInf S I κ J) (c : ℝ)

/-- The households, who can always buy old claims, with no last date. -/
noncomputable def houseM : TreeEcon (IHist S) I := frameM (W.full c) fun j => crraE (W.σ j)

variable (z : Plan (IHist S)) (v : IHist S → ℝ) (a : I → IHist S → ℝ)

/-- Returns on what claims cost. -/
noncomputable def rM : IHist S → ℝ := (numsM (W.full c) plain plain z v).1
/-- Incomes from work. -/
noncomputable def yM : I → IHist S → ℝ := (numsM (W.full c) plain plain z v).2

/-- The economy a household faces, at incomes `y'`. -/
noncomputable def atM (y' : I → IHist S → ℝ) : TreeEcon (IHist S) I := atNum (houseM W c) (rM W c z v) y'

/-- **Household `j` gains, with no last date**, when its incomes become `y'`. This is the core's weak reading of a gain. Prices of claims stay as they are. -/
def GainsF (j : I) (n : IHist S) (y' : I → IHist S → ℝ) : Prop :=
  ∃ b, Limits (houseM W c) j b ∧ (∀ k, ¬ Below (itree S) n k → b k = a j k) ∧
    (∀ k, 0 < cN (houseM W c) (rM W c z v) y' j b k) ∧
    ∃ η > 0, ∃ᶠ N in atTop, valN (atM W c z v (yM W c z v)) 0 j (a j) N + η
      ≤ valN (atM W c z v y') 0 j b N

/-- **A coalition carries a change**: it is decisive under the rule and every member gains. -/
def MovesF (n : IHist S) (y' : I → IHist S → ℝ) : Prop :=
  ∃ G : Finset I, VotingPower.Decisive ((W.rl n).weights (xM (W.full c) plain v a n)) (W.rl n).quota G ∧
    ∀ i ∈ G, GainsF W c z v a i n y'

/-- **The laws at each node, and best plans, with no last date.** `v n` is what all claims that leave node `n` are worth. -/
structure AllocF : Prop where
  limits : ∀ j, Limits (houseM W c) j (a j)
  pos : ∀ j n, 0 < cN (houseM W c) (rM W c z v) (yM W c z v) j (a j) n
  best : ∀ j b, Limits (houseM W c) j b → (∀ n, 0 < cN (houseM W c) (rM W c z v) (yM W c z v) j b n) →
    ∀ ε > 0, ∀ᶠ N in atTop,
      valN (atM W c z v (yM W c z v)) 0 j b N ≤ valN (atM W c z v (yM W c z v)) 0 j (a j) N + ε
  clear : ∀ n, v n = ∑ j, a j n
  capital : ∀ n, z n 0 = nextK (W.full c) plain plain z v n
  build : ∀ n, z n 1 = capOut (W.full c) plain z n
  split_mem : ∀ n, z n 2 ∈ Set.Icc (W.lo n) (W.hi n)
  share_mem : ∀ n, z n 3 ∈ Set.Icc (0 : ℝ) 1

/-- **An equilibrium with a market for claims and no last date.** -/
structure VoteEqF : Prop extends AllocF W c z v a where
  split_unbeaten : ∀ n, ∀ τ ∈ Set.Icc (W.lo n) (W.hi n), ¬ MovesF W c z v a n (ySplitM (W.full c) plain plain z v a n τ)
  invest_unbeaten : ∀ n, ∀ θ ∈ Set.Icc (0 : ℝ) 1, ¬ MovesF W c z v a n (yInvM (W.full c) plain plain z v a n θ)

/-- What one more unit of investment is worth, with no last date. -/
noncomputable def dInvF (ρ q : IHist S → ℝ → ℝ) (n : IHist S) (j : I) : ℝ :=
  -(muM (W.full c) ρ q z v a j n * xM (W.full c) q v a n j)
    + ∑ s, muM (W.full c) ρ q z v a j (ich n s) * mIncM (W.full c) ρ q z v a (ich n s) j / W.bc

/-- **The ballots through their slopes, with no last date.** -/
structure SlopesF : Prop where
  split_up : ∀ n G, VotingPower.Decisive ((W.rl n).weights (xM (W.full c) plain v a n))
    (W.rl n).quota G → (∀ i ∈ G, 0 < dSplitM (W.full c) plain plain z v a n i) → z n 2 = W.hi n
  split_down : ∀ n G, VotingPower.Decisive ((W.rl n).weights (xM (W.full c) plain v a n))
    (W.rl n).quota G → (∀ i ∈ G, dSplitM (W.full c) plain plain z v a n i < 0) → z n 2 = W.lo n
  invest_up : ∀ n G, VotingPower.Decisive ((W.rl n).weights (xM (W.full c) plain v a n))
    (W.rl n).quota G → (∀ i ∈ G, 0 < dInvF W c z v a plain plain n i) → z n 3 = 1
  invest_down : ∀ n G, VotingPower.Decisive ((W.rl n).weights (xM (W.full c) plain v a n))
    (W.rl n).quota G → (∀ i ∈ G, dInvF W c z v a plain plain n i < 0) → z n 3 = 0

end Defs

/-! ## What a cut says at a node with a next date is what the whole tree says -/

section Local

variable {W : VInf S I κ J} {c m0 M v0 vt : ℝ} {T : ℕ} {z : Plan (Hist S T)} {z' : Plan (IHist S)}
  {v : Hist S T → ℝ} {v' : IHist S → ℝ} {n : Hist S T}

/-- At a node and its parent, the whole tree carries the cut's capital and the cut's worth of claims, both in the band. -/
structure AgreeM (z : Plan (Hist S T)) (z' : Plan (IHist S)) (v : Hist S T → ℝ) (v' : IHist S → ℝ) (m0 M v0 vt : ℝ)
    (n : Hist S T) : Prop extends Agree z z' m0 M n where
  hereV : v' (emb T n) = v n
  bandV : v0 ≤ v n ∧ v n ≤ vt
  parV : ∀ m, histPar n = some m → v' (emb T m) = v m ∧ v0 ≤ v m ∧ v m ≤ vt

omit [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] in
theorem holdV_in {x : ℝ} (h : v0 ≤ x ∧ x ≤ vt) (k : IHist S) : holdV (fun _ => v0) (fun _ => vt) k x = x := by
  unfold holdV; rw [min_eq_left h.2, max_eq_right h.1]

variable (hA : AgreeM z z' v v' m0 M v0 vt n)
include hA

theorem vIn_loc : vIn (W.full c) (holdV (fun _ => v0) fun _ => vt) v' (emb T n) = vIn (W.cut T c) plain v n := by
  unfold vIn
  rw [full_par, cut_par]
  rcases h : histPar n with _ | m
  · rfl
  · obtain ⟨e, hm⟩ := hA.parV m h
    show holdV (fun _ => v0) (fun _ => vt) (emb T m) (v' (emb T m)) = v m
    rw [e, holdV_in hm]

theorem restN_loc : restN (W.full c) (hold (fun _ => m0) M) z' (emb T n) = restN (W.cut T c) plain z n := by
  unfold restN; rw [kN_loc hA.toAgree]; rfl

theorem oldN_loc [Nonempty S] (hn : n.1.val < T) :
    oldN (W.full c) (hold (fun _ => m0) M) (holdV (fun _ => v0) fun _ => vt) z' v' (emb T n) = oldN (W.cut T c) plain plain z v n := by
  unfold oldN
  rw [ite_eq_left (inner_full _), ite_eq_left (inner_cut hn), restN_loc hA, hA.hereV, holdV_in hA.bandV]; rfl

theorem payN_loc [Nonempty S] (hn : n.1.val < T) :
    payN (W.full c) (hold (fun _ => m0) M) (holdV (fun _ => v0) fun _ => vt) z' v' (emb T n) = payN (W.cut T c) plain plain z v n := by
  unfold payN; rw [yN_loc hA.toAgree, rnN_loc hA.toAgree, iN_loc hA.toAgree hn, oldN_loc hA hn, hA.here 2]; rfl

theorem numsM_loc [Nonempty S] (hn : n.1.val < T) :
    (numsM (W.full c) (hold (fun _ => m0) M) (holdV (fun _ => v0) fun _ => vt) z' v').1 (emb T n) = (numsM (W.cut T c) plain plain z v).1 n ∧
      ∀ j, (numsM (W.full c) (hold (fun _ => m0) M) (holdV (fun _ => v0) fun _ => vt) z' v').2 j (emb T n)
        = (numsM (W.cut T c) plain plain z v).2 j n := by
  refine ⟨?_, fun j => ?_⟩
  · show payN _ _ _ _ _ _ / vIn _ _ _ _ = payN _ _ _ _ _ _ / vIn _ _ _ _
    rw [payN_loc hA hn, vIn_loc hA]
  · show _ * wgN _ _ _ _ = _ * wgN _ _ _ _
    rw [wgN_loc hA.toAgree]; rfl

variable {a : I → Hist S T → ℝ}

omit hA in
theorem ainM_loc (j : I) (n : Hist S T) (u u' : I → ℝ → ℝ) :
    ain (frameM (W.full c) u) j (CompleteLoopTreeInf.ext T (a j)) (emb T n) = ain (frameM (W.cut T c) u') j (a j) n :=
  ain_loc W c j (a j) n u u'

theorem xM_loc (j : I) :
    xM (W.full c) (holdV (fun _ => v0) fun _ => vt) v' (fun j => CompleteLoopTreeInf.ext T (a j)) (emb T n) j
      = xM (W.cut T c) plain v a n j := by
  unfold xM; rw [vIn_loc hA, ainM_loc j n _ (fun j => crraUtility ((W.cut T c).σ j))]

theorem muM_loc [Nonempty S] (hn : n.1.val < T) (j : I) :
    muM (W.full c) (hold (fun _ => m0) M) (holdV (fun _ => v0) fun _ => vt) z' v' (fun j => CompleteLoopTreeInf.ext T (a j)) j (emb T n)
      = muM (W.cut T c) plain plain z v a j n := by
  unfold muM cN
  simp only [(numsM_loc hA hn).1, (numsM_loc hA hn).2 j,
    ainM_loc j n _ (fun j => crraUtility ((W.cut T c).σ j)), ext_emb]
  rfl

theorem dSplitM_loc [Nonempty S] (hn : n.1.val < T) (j : I) :
    dSplitM (W.full c) (hold (fun _ => m0) M) (holdV (fun _ => v0) fun _ => vt) z' v' (fun j => CompleteLoopTreeInf.ext T (a j)) (emb T n) j
      = dSplitM (W.cut T c) plain plain z v a n j := by
  unfold dSplitM; rw [muM_loc hA hn, xM_loc hA]; rfl

theorem mIncM_loc (j : I) :
    mIncM (W.full c) (hold (fun _ => m0) M) (holdV (fun _ => v0) fun _ => vt) z' v' (fun j => CompleteLoopTreeInf.ext T (a j)) (emb T n) j
      = mIncM (W.cut T c) plain plain z v a n j := by
  unfold mIncM; rw [xM_loc hA, mpc_loc hA.toAgree, hA.here 2]; rfl

end Local

/-- **The value of investment agrees two dates before the last (PROVED).** -/
theorem dInvM_loc [Fintype S] [DecidableEq S] [Nonempty S] {W : VInf S I κ J} {c m0 M v0 vt : ℝ} {T : ℕ}
    {z : Plan (Hist S T)} {z' : Plan (IHist S)} {v : Hist S T → ℝ} {v' : IHist S → ℝ} {n : Hist S T} {a : I → Hist S T → ℝ}
    (hn : n.1.val + 1 < T) (hA : AgreeM z z' v v' m0 M v0 vt n)
    (hAc : ∀ s, AgreeM z z' v v' m0 M v0 vt (CompleteLoopRepairRisk.child n (by omega) s)) (j : I) :
    dInvF W c z' v' (fun j => CompleteLoopTreeInf.ext T (a j)) (hold (fun _ => m0) M) (holdV (fun _ => v0) fun _ => vt) (emb T n) j
      = dInvM (W.cut T c) plain plain z v a n j := by
  unfold dInvF dInvM
  rw [muM_loc hA (by omega), xM_loc hA]
  congr 1
  refine Eq.trans ?_ ((children_sum n (by omega) (fun k => muM (W.cut T c) plain plain z v a j k
    * mIncM (W.cut T c) plain plain z v a k j / (W.cut T c).bc)).symm.trans
    (sum_congr rfl fun k _ => by
      split_ifs with h1 h2 h2 <;> first | rfl | (exact absurd h1 h2) | (exact absurd h2 h1)))
  refine sum_congr rfl fun s _ => ?_
  rw [← emb_child n (by omega) s, muM_loc (hAc s) (by show n.1.val + 1 < T; exact hn),
    mIncM_loc (hAc s)]
  rfl

/-! ## A safe plan for everybody -/

section Safe

variable {Nd : Type*} [Fintype Nd] {V : VTree Nd I κ J} {lbar M ch MM vb vt : ℝ} {ψ bl bh : Nd → ℝ}

/-- **Never trading is a plan, whatever claims cost (PROVED).** From the start on the household keeps what wear leaves of its units. What it holds is worth
`U k * (1-δ) * v k / K'`, with `U k` its units at node `k`. It eats at least its units times the least that a unit of capital pays. -/
theorem not_trade (h : VHypT V lbar M ch ψ) (B : VBand bl bh vb vt) {z : Plan Nd} {v : Nd → ℝ} {a : I → Nd → ℝ}
    (hv : VoteEqM V (hold ψ M) (holdV bl bh) z v a) (hz : z ∈ ZBox V MM ch) (hM : ∀ n, Inner V n → z n 0 ≤ M) {A : ℝ}
    (hA : 0 ≤ A) (hF : ∀ n, A ≤ flowN V (hold ψ M) z n) {j : I} {pl : Nd → ℝ}
    (hpl : ∀ k, Inner V k → pl k = V.x0 j * V.P.K0 * (1 - V.P.δ) ^ V.tr.rank k * (1 - V.P.δ) * holdV bl bh k (v k) / hold ψ M k (z k 0))
    (hpl0 : ∀ k, ¬ Inner V k → pl k = 0) (k : Nd) :
    V.x0 j * V.P.K0 * (1 - V.P.δ) ^ V.tr.rank k * (A / M)
      ≤ (numsM V (hold ψ M) (holdV bl bh) z v).1 k * ain (frameM V fun j => crraUtility (V.σ j)) j pl k
        + (numsM V (hold ψ M) (holdV bl bh) z v).2 j k - pl k := by
  set s := 1 - V.P.δ with hs
  have hs0 : 0 ≤ s := sub_nonneg.2 h.reg.δ_le_one
  have hKk := kN_pos h z k
  have hMp := M_pos h
  set U := V.x0 j * V.P.K0 * s ^ V.tr.rank k with hU
  have hU0 : 0 ≤ U := mul_nonneg (mul_nonneg (h.x0_nonneg j) h.reg.K0_pos.le) (pow_nonneg hs0 _)
  have hvI := vIn_pos h B v k
  have hbring : ain (frameM V fun j => crraUtility (V.σ j)) j pl k = vIn V (holdV bl bh) v k * (U / kN V (hold ψ M) z k) := by
    show (match V.tr.par k with
      | none => V.x0 j * V.P.K0
      | some i => pl i) = _
    rcases hp : V.tr.par k with _ | i
    · have e2 : vIn V (holdV bl bh) v k = V.P.K0 := by unfold vIn; rw [hp]
      have e3 : kN V (hold ψ M) z k = V.P.K0 := by unfold kN; rw [hp]
      rw [e2, e3, hU, V.tr.rank_root k hp, pow_zero, mul_one, mul_div_cancel₀ _ h.reg.K0_pos.ne']
    · have e2 : vIn V (holdV bl bh) v k = holdV bl bh i (v i) := by unfold vIn; rw [hp]
      have e3 : kN V (hold ψ M) z k = hold ψ M i (z i 0) := by unfold kN; rw [hp]
      show pl i = _
      rw [e2, e3, hpl i ⟨k, hp⟩, hU, V.tr.rank_par _ _ hp, pow_succ]
      ring
  have hy : 0 ≤ (numsM V (hold ψ M) (holdV bl bh) z v).2 j k :=
    mul_nonneg (lab_nonneg h j k) (mul_pos (split_pos h hz k).2.2.2 (yN_pos h hz k)).le
  rw [hbring]
  show _ ≤ payN V (hold ψ M) (holdV bl bh) z v k / vIn V (holdV bl bh) v k * (vIn V (holdV bl bh) v k * (U / kN V (hold ψ M) z k)) + _ - _
  rw [← mul_assoc, div_mul_cancel₀ _ hvI.ne', payN_eq, add_mul]
  have g1 : U * (A / M) ≤ flowN V (hold ψ M) z k * (U / kN V (hold ψ M) z k) := by
    have f3 : U / M ≤ U / kN V (hold ψ M) z k := div_le_div_of_nonneg_left hU0 hKk (kN_mem h z k).2
    calc U * (A / M) = A * (U / M) := by ring
      _ ≤ _ := mul_le_mul (hF k) f3 (div_nonneg hU0 hMp.le) (hA.trans (hF k))
  have g2 : pl k ≤ oldN V (hold ψ M) (holdV bl bh) z v k * (U / kN V (hold ψ M) z k) := by
    by_cases hi : Inner V k
    · rw [hpl k hi, mul_div_assoc', div_le_div_iff₀ (hold_pos h k _) hKk]
      have := mul_le_mul_of_nonneg_left (old_keeps h hv B hi (hM k hi)) hU0
      linarith
    · rw [hpl0 k hi]; exact mul_nonneg (oldN_mem h B z v k).1 (div_nonneg hU0 hKk.le)
  linarith

end Safe

/-! ## The limit -/

section Limit

variable [Fintype S] [DecidableEq S] [Nonempty S] {W : VInf S I κ J} {lbar lq : ℝ} {k : ℕ}

/-- Clamp-free extension of a cut's plan, with what claims are worth in the first place. Past the cut it is a plan inside the box. -/
noncomputable def extP (W : VInf S I κ J) (c v0 : ℝ) (T : ℕ) (z : Plan (Hist S T)) (v : Hist S T → ℝ) : Plan (IHist S) := fun n =>
  if h : n.1 < T then ![v (cutN T n h.le), z (cutN T n h.le) 1, z (cutN T n h.le) 2, z (cutN T n h.le) 3]
  else ![v0, c, W.lo n, 0]

/-- **The economy with a market for claims converges along cuts (PROVED).** Laws at each node, best plans and the slopes of the ballots pass to the limit. -/
theorem market_limit [Nonempty I] (hb : VoteBase W.toVData lbar) (h : InfOK W lbar k) (hlq : lq ≤ W.lq)
    (hj : ∀ j, 0 < W.ℓ j ∨ W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1) {m0 M v0 vt c ch : ℝ}
    (B : MarketBands.{u} W.toVData lbar lq k m0 M v0 vt c ch) :
    ∃ (z : Plan (IHist S)) (v : IHist S → ℝ) (a : I → IHist S → ℝ), AllocF W c z v a ∧ SlopesF W c z v a ∧
      (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, v0 ≤ v n ∧ v n ≤ vt) ∧ z ∈ ZBox (W.full c) (max vt M) ch ∧
      VHypT (W.full c) lbar M ch (fun _ => m0) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, hV⟩ := B
  have hT := fun T => hV (Hist S T) (W.cut T c) rfl hlq rfl (cut_ok h T c)
  have hyp := fun T => (hT T).1
  choose zT vT aT hE hzT using fun T => (hT T).2
  have hfull := full_hyp h hyp
  set ρ : IHist S → ℝ → ℝ := hold (fun _ => m0) M with hρ
  set q0 : IHist S → ℝ → ℝ := holdV (fun _ => v0) fun _ => vt with hq0
  have VB : VBand (fun _ : IHist S => v0) (fun _ => vt) v0 vt := ⟨h4, h5, fun _ => le_rfl, fun _ => h5, fun _ => le_rfl⟩
  have VBT : ∀ T, VBand (fun _ : Hist S T => v0) (fun _ => vt) v0 vt := fun T => ⟨h4, h5, fun _ => le_rfl, fun _ => h5, fun _ => le_rfl⟩
  let r0 : Hist S 0 := ⟨⟨0, Nat.succ_pos 0⟩, Fin.elim0⟩
  have hcch : c ≤ ch := (hyp 0).cl_le r0
  -- the plans of the cuts on the whole tree
  set pT : ℕ → Plan (IHist S) := fun T => extP W c v0 T (zT T) (vT T) with hpT
  set zE : ℕ → Plan (IHist S) := fun T => zH (W.full c) (fun _ => m0) M (fun _ => v0) (fun _ => vt) (pT T) with hzE
  have hin : ∀ T (m : Hist S T), m.1.val < T → (∀ i, i ≠ 0 → pT T (emb T m) i = zT T m i) ∧ pT T (emb T m) 0 = vT T m := by
    intro T m hm
    have e : pT T (emb T m) = ![vT T m, zT T m 1, zT T m 2, zT T m 3] := dite_eq_left (show (emb T m).1 < T from hm)
    refine ⟨fun i hi => ?_, by rw [e]; rfl⟩
    rw [e]
    fin_cases i
    · exact absurd rfl hi
    · rfl
    · rfl
    · rfl
  have hpB : ∀ T, pT T ∈ ZBox (W.full c) vt ch := fun T n => by
    by_cases hn : n.1 < T
    · obtain ⟨e1, e2⟩ := hin T (cutN T n hn.le) hn
      have hw := (hE T).worth _ (inner_cut (c := c) (W := W) (n := cutN T n hn.le) hn)
      have hbx := hzT T (cutN T n hn.le)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [show pT T n 0 = _ from e2]; exact ⟨h4.le.trans hw.1, hw.2⟩
      · rw [show pT T n 1 = _ from e1 1 (by decide)]; exact hbx.2.1
      · rw [show pT T n 2 = _ from e1 2 (by decide)]; exact hbx.2.2.1
      · rw [show pT T n 3 = _ from e1 3 (by decide)]; exact hbx.2.2.2
    · have e : pT T n = ![v0, c, W.lo n, 0] := dite_eq_right hn
      rw [e]
      exact ⟨⟨h4.le, h5⟩, ⟨le_rfl, hcch⟩, ⟨le_rfl, W.keep.lo_le hb.tlo_le n⟩, le_rfl, zero_le_one⟩
  have hzEi : ∀ T n i, i ≠ 0 → zE T n i = pT T n i := fun T n i hi => by
    fin_cases i
    · exact absurd rfl hi
    · rfl
    · rfl
    · rfl
  -- capital on the whole tree is the cut's
  have hcapE : ∀ T (m : Hist S T), m.1.val < T → zE T (emb T m) 0 = zT T m 0 := by
    intro T m
    refine Tree.induction (histTree S T) (fun m => m.1.val < T → zE T (emb T m) 0 = zT T m 0) ?_ ?_ m
    all_goals
      intro m
    · intro hroot hm
      have hw := (hE T).worth _ (inner_cut (c := c) (W := W) hm)
      have ek : kN (W.full c) ρ (zE T) (emb T m) = kN (W.cut T c) plain (zT T) m := by
        unfold kN; rw [full_par, cut_par, show histPar m = none from hroot]; rfl
      rw [(hE T).eq.capital m (inner_cut hm)]
      refine (zP_next (W.full c) _ _ (pT T) (emb T m)).trans ?_
      unfold nextK restN
      rw [show kN (W.full c) (hold (fun _ => m0) M) (zP (W.full c) (hold (fun _ => m0) M) (holdV (fun _ => v0) fun _ => vt) (pT T)) (emb T m) = _ from ek,
        show vP (pT T) (emb T m) = vT T m from (hin T m hm).2, holdV_in hw]
      rfl
    · intro p hp ih hm
      have hrk : m.1.val = p.1.val + 1 := (histTree S T).rank_par _ _ hp
      have hw := (hE T).worth _ (inner_cut (c := c) (W := W) hm)
      have ek : kN (W.full c) ρ (zE T) (emb T m) = kN (W.cut T c) plain (zT T) m := by
        unfold kN; rw [full_par, cut_par, show histPar m = some p from hp]
        show ρ (emb T p) (zE T (emb T p) 0) = zT T p 0
        rw [ih (by omega)]
        exact hold_in ((hE T).capital p (inner_cut (by omega))) _
      rw [(hE T).eq.capital m (inner_cut hm)]
      refine (zP_next (W.full c) _ _ (pT T) (emb T m)).trans ?_
      unfold nextK restN
      rw [show kN (W.full c) (hold (fun _ => m0) M) (zP (W.full c) (hold (fun _ => m0) M) (holdV (fun _ => v0) fun _ => vt) (pT T)) (emb T m) = _ from ek,
        show vP (pT T) (emb T m) = vT T m from (hin T m hm).2, holdV_in hw]
      rfl
  have hhere : ∀ T (m : Hist S T), m.1.val < T → ∀ i, zE T (emb T m) i = zT T m i := fun T m hm i => by
    by_cases hi : i = 0
    · rw [hi]; exact hcapE T m hm
    · rw [hzEi T _ i hi]; exact (hin T m hm).1 i hi
  have hAg : ∀ T (m : Hist S T), m.1.val < T → AgreeM (zT T) (zE T) (vT T) (vP (pT T)) m0 M v0 vt m := fun T m hm => by
    have hp' : ∀ p, histPar m = some p → p.1.val < T := fun p hp => by
      have : m.1.val = p.1.val + 1 := (histTree S T).rank_par _ _ hp
      omega
    exact
    { here := hhere T m hm
      band := (hE T).capital m (inner_cut hm)
      par := fun p hp => ⟨hhere T p (hp' p hp), (hE T).capital p (inner_cut (hp' p hp))⟩
      hereV := (hin T m hm).2
      bandV := (hE T).worth m (inner_cut hm)
      parV := fun p hp => ⟨(hin T p (hp' p hp)).2, (hE T).worth p (inner_cut (hp' p hp))⟩ }
  -- one subsequence
  have haT : ∀ T j n, CompleteLoopTreeInf.ext T (aT T j) n ∈ Set.Icc 0 vt := fun T j n => by
    unfold CompleteLoopTreeInf.ext
    split_ifs with hn
    · set m : Hist S T := ⟨⟨n.1, by omega⟩, n.2⟩
      have h0 : ∀ i, 0 ≤ aT T i m := fun i => (((hE T).eq.best i).1 m).1
      refine ⟨h0 j, ?_⟩
      have h8 : aT T j m ≤ vT T m := by
        rw [(hE T).eq.clear m]; exact single_le_sum (f := fun i => aT T i m) (fun i _ => h0 i) (mem_univ j)
      by_cases hi : Inner (W.cut T c) m
      · exact h8.trans ((hE T).worth m hi).2
      · rw [(hE T).last m hi] at h8; exact h8.trans (h4.le.trans h5)
    · exact ⟨le_rfl, h4.le.trans h5⟩
  have hKB : IsCompact (ZBox (W.full c) vt ch) := by
    rw [zbox_eq]; exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨⟨p, a⟩, ⟨hp, ha⟩, φ, hφ, hl⟩ := (hKB.prod (isCompact_univ_pi fun _ : I => isCompact_univ_pi fun _ : IHist S =>
      (isCompact_Icc : IsCompact (Set.Icc (0:ℝ) vt)))).tendsto_subseq
    (x := fun T => (pT T, fun j => CompleteLoopTreeInf.ext T (aT T j))) fun T => ⟨hpB T, fun j _ n _ => haT T j n⟩
  have hlp : Tendsto (fun q => pT (φ q)) atTop (𝓝 p) := (continuous_fst.tendsto _).comp hl
  have hla : ∀ j n, Tendsto (fun q => CompleteLoopTreeInf.ext (φ q) (aT (φ q) j) n) atTop (𝓝 (a j n)) := fun j n =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp hl) j) n
  have hpn : ∀ n i, Tendsto (fun q => pT (φ q) n i) atTop (𝓝 (p n i)) := fun n i =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlp n) i
  have hev : ∀ (n : IHist S) (d : ℕ), ∀ᶠ q in atTop, n.1 + d < φ q := fun n d =>
    eventually_atTop.2 ⟨n.1 + d + 1, fun q hq => lt_of_lt_of_le (show n.1 + d < q by omega) (hφ.id_le q)⟩
  have hev0 : ∀ n : IHist S, ∀ᶠ q in atTop, n.1 < φ q := fun n => (hev n 0).mono fun q hq => by omega
  have hpw : Tendsto (fun q => pT (φ q)) atTop (𝓝[ZBox (W.full c) vt ch] p) :=
    tendsto_nhdsWithin_iff.2 ⟨hlp, Eventually.of_forall fun q => hpB _⟩
  have lim : ∀ {f : Plan (IHist S) → ℝ}, ContinuousOn f (ZBox (W.full c) vt ch) →
      Tendsto (fun q => f (pT (φ q))) atTop (𝓝 (f p)) := fun hf => (hf p hp).tendsto.comp hpw
  set z : Plan (IHist S) := zH (W.full c) (fun _ => m0) M (fun _ => v0) (fun _ => vt) p with hz
  set v : IHist S → ℝ := vP p with hvd
  have hzl : Tendsto (fun q => zE (φ q)) atTop (𝓝 z) := (zH_cont.tendsto p).comp hlp
  have hzn : ∀ n i, Tendsto (fun q => zE (φ q) n i) atTop (𝓝 (z n i)) := fun n i =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hzl n) i
  have hzB : z ∈ ZBox (W.full c) (max vt M) ch := zH_maps hfull VB hp
  have hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M := fun n => by
    have : ∀ᶠ q in atTop, m0 ≤ zE (φ q) n 0 ∧ zE (φ q) n 0 ≤ M := by
      filter_upwards [hev0 n] with q hq
      rw [show zE (φ q) n 0 = _ from hcapE (φ q) (cutN (φ q) n hq.le) hq]
      exact (hE (φ q)).capital _ (inner_cut hq)
    exact ⟨ge_of_tendsto (hzn n 0) (this.mono fun _ e => e.1), le_of_tendsto (hzn n 0) (this.mono fun _ e => e.2)⟩
  have hbandV : ∀ n, v0 ≤ v n ∧ v n ≤ vt := fun n => by
    have : ∀ᶠ q in atTop, v0 ≤ pT (φ q) n 0 := by
      filter_upwards [hev0 n] with q hq
      rw [show pT (φ q) n 0 = _ from (hin (φ q) (cutN (φ q) n hq.le) hq).2]
      exact ((hE (φ q)).worth _ (inner_cut hq)).1
    exact ⟨ge_of_tendsto (hpn n 0) this, (hp n).1.2⟩
  obtain ⟨en, enx, eco, ex, -, -, emu, eds, emi⟩ := market_plain (V := W.full c) (M := M) (ψ := fun _ => m0) (bl := fun _ => v0) (bh := fun _ => vt)
    (z := z) (v := v) (fun n _ => ⟨hbandV n, hband n⟩) a
  -- numbers
  have hN1 : ∀ m, Tendsto (fun q => (numsM (W.full c) ρ q0 (zE (φ q)) (vP (pT (φ q)))).1 m) atTop
      (𝓝 ((numsM (W.full c) ρ q0 z v).1 m)) := fun m => lim (continuousOn_pi.mp (numsM_cont (MM := vt) hfull VB).fst m)
  have hN2 : ∀ j m, Tendsto (fun q => (numsM (W.full c) ρ q0 (zE (φ q)) (vP (pT (φ q)))).2 j m) atTop
      (𝓝 ((numsM (W.full c) ρ q0 z v).2 j m)) := fun j m =>
    lim (continuousOn_pi.mp (continuousOn_pi.mp (numsM_cont (MM := vt) hfull VB).snd j) m)
  have hclear : ∀ n, v n = ∑ j, a j n := fun n => by
    refine tendsto_nhds_unique (hpn n 0) ((tendsto_finsetSum _ fun j _ => hla j n).congr' ?_)
    filter_upwards [hev0 n] with q hq
    rw [show pT (φ q) n 0 = _ from (hin (φ q) (cutN (φ q) n hq.le) hq).2, (hE (φ q)).eq.clear]
    exact sum_congr rfl fun j _ => ext_cut _ hq.le
  have hbuild : ∀ n, z n 1 = capOut (W.full c) plain z n := fun n => by
    rw [← eco]
    refine tendsto_nhds_unique (hzn n 1) ((lim (lift hfull VB (capOut_cont hfull n))).congr' ?_)
    filter_upwards [hev0 n] with q hq
    rw [show zE (φ q) n 1 = _ from hhere (φ q) (cutN (φ q) n hq.le) hq 1, (hE (φ q)).eq.build]
    exact capOut_loc (hAg (φ q) (cutN (φ q) n hq.le) hq).toAgree hq
  -- plans stay best
  have hplain : ∀ T, (∀ n, Inner (W.cut T c) n → (v0 ≤ vT T n ∧ vT T n ≤ vt) ∧ m0 ≤ zT T n 0 ∧ zT T n 0 ≤ M) := fun T n hn =>
    ⟨(hE T).worth n hn, (hE T).capital n hn⟩
  have hvT : ∀ T, VoteEqM (W.cut T c) (hold (fun _ => m0) M) (holdV (fun _ => v0) fun _ => vt) (zT T) (vT T) (aT T) := fun T =>
    (market_hold_iff (V := W.cut T c) (ψ := fun _ => m0) (bl := fun _ => v0) (bh := fun _ => vt) (hplain T)).1.mpr (hE T).eq
  have hnT : ∀ T, numsM (W.cut T c) (hold (fun _ => m0) M) (holdV (fun _ => v0) fun _ => vt) (zT T) (vT T)
      = numsM (W.cut T c) plain plain (zT T) (vT T) := fun T =>
    (market_plain (V := W.cut T c) (ψ := fun _ => m0) (bl := fun _ => v0) (bh := fun _ => vt) (hplain T) (aT T)).1
  set Yl := W.prod.Y c m0 with hYl
  have hYl0 : 0 < Yl := hb.mreg.Y_pos h6 h1
  have hYT : ∀ T n, Yl ≤ yN (W.cut T c) (hold (fun _ => m0) M) (zT T) n := fun T n => by
    refine hb.mreg.Y_mono h6 (le_trans ?_ (cap_mem (hyp T) (hzT T) n).1) h1 (le_trans ?_ (kN_mem (hyp T) (zT T) n).1)
    · unfold cFl
      rcases (W.cut T c).tr.par n with _ | i
      · exact h7
      · exact le_rfl
    · unfold kFl
      rcases (W.cut T c).tr.par n with _ | i
      · exact h2
      · exact le_rfl
  have ha0 := aLow_pos hb.toBase
  have hw0 := wLow_pos hb.toBase
  have hMp : 0 < M := h1.trans_le (h2.trans h3)
  have hyT : ∀ T j n, W.lq * W.ℓ j * (wLow W.toVData lbar * Yl) ≤ (numsM (W.cut T c) plain plain (zT T) (vT T)).2 j n := fun T j n => by
    rw [← hnT]
    exact mul_le_mul ((W.cut T c).keep.lab_low j n) ((mul_le_mul_of_nonneg_left (hYT T n) hw0.le).trans (wage_ge (hyp T) (hzT T) n))
      (mul_pos hw0 hYl0).le (lab_nonneg (hyp T) j n)
  have hyT0 : ∀ T j n, 0 ≤ (numsM (W.cut T c) plain plain (zT T) (vT T)).2 j n := fun T j n =>
    (mul_nonneg (mul_nonneg W.keep.lq_pos.le (hb.ℓ_nonneg j)) (mul_pos hw0 hYl0).le).trans (hyT T j n)
  have hrT0 : ∀ T n, 0 ≤ (numsM (W.cut T c) plain plain (zT T) (vT T)).1 n := fun T n => by
    rw [← hnT]
    exact (div_pos (payN_pos (hyp T) (VBT T) (hzT T) _ n) (vIn_pos (hyp T) (VBT T) _ n)).le
  have hsafe : ∀ j, ∃ (plT : ℕ → IHist S → ℝ) (pl low : IHist S → ℝ) (Q : ℝ), (∀ T, Limits (houseM W c) j (plT T)) ∧
      (∀ n, Tendsto (fun q => plT (φ q) n) atTop (𝓝 (pl n))) ∧ (∀ n, 0 < low n) ∧
      (∀ T n, low (emb T n) ≤ (numsM (W.cut T c) plain plain (zT T) (vT T)).1 n * ain (houseM W c) j (plT T) (emb T n)
        + (numsM (W.cut T c) plain plain (zT T) (vT T)).2 j n - plT T (emb T n)) ∧
      Tendsto (fun N => dsum N fun n => (houseM W c).π j n * low n ^ (1 - W.σ j)) atTop (𝓝 Q) := fun j => by
    have hβ0 := hb.reg.β_pos j
    have hF0 : 0 ≤ W.x0 j * W.P.K0 := mul_nonneg (hb.x0_nonneg j) hb.reg.K0_pos.le
    have hκ1 : ∀ n, (houseM W c).κ n ≠ 0 := fun n => one_ne_zero
    by_cases hℓ : 0 < W.ℓ j
    · have hL0 : 0 < W.lq * W.ℓ j * (wLow W.toVData lbar * Yl) := mul_pos (mul_pos W.keep.lq_pos hℓ) (mul_pos hw0 hYl0)
      obtain ⟨Q, hQ⟩ := disc_sum (chance_of h) hβ0 (hb.β_lt_one j)
      refine ⟨fun _ _ => 0, fun _ => 0, fun _ => W.lq * W.ℓ j * (wLow W.toVData lbar * Yl),
        (W.lq * W.ℓ j * (wLow W.toVData lbar * Yl)) ^ (1 - W.σ j) * Q, fun T n => ⟨le_rfl, fun hk => absurd hk (hκ1 n)⟩,
        fun _ => tendsto_const_nhds, fun _ => hL0, fun T n => ?_, ?_⟩
      · have hx : 0 ≤ ain (houseM W c) j (fun _ => (0 : ℝ)) (emb T n) := by
          unfold ain
          rcases (houseM W c).tr.par (emb T n) with _ | m
          · exact hF0
          · exact le_rfl
        have := mul_nonneg (hrT0 T n) hx
        linarith [hyT T j n]
      · refine (hQ.const_mul _).congr fun N => ?_
        rw [← dsum_cmul]
        exact dsum_congr fun n _ => mul_comm _ _
    · have hx0 : 0 < W.x0 j * W.P.K0 := mul_pos ((hb.able j).resolve_left hℓ) hb.reg.K0_pos
      set s := 1 - W.P.δ with hs
      have hs0 : 0 < s := by rw [hs]; linarith [hb.δ_lt_one]
      set A := aLow W.toVData lbar * Yl with hA
      have hA0 : 0 < A := mul_pos ha0 hYl0
      obtain ⟨Q, hQ⟩ := disc_sum (chance_of h) (mul_pos hβ0 (Real.rpow_pos_of_pos hs0 _)) ((hj j).resolve_left hℓ)
      have hU0 : ∀ n : IHist S, 0 < W.x0 j * W.P.K0 * s ^ n.1 := fun n => mul_pos hx0 (pow_pos hs0 _)
      refine ⟨fun T n => if n.1 < T then W.x0 j * W.P.K0 * s ^ n.1 * s * pT T n 0 / zE T n 0 else 0,
        fun n => W.x0 j * W.P.K0 * s ^ n.1 * s * v n / z n 0, fun n => W.x0 j * W.P.K0 * s ^ n.1 * (A / M),
        (W.x0 j * W.P.K0 * (A / M)) ^ (1 - W.σ j) * Q, fun T n => ⟨?_, fun hk => absurd hk (hκ1 n)⟩, fun n => ?_,
        fun n => mul_pos (hU0 n) (div_pos hA0 hMp), fun T n => ?_, ?_⟩
      · show 0 ≤ if n.1 < T then _ else _
        split_ifs with hn
        · refine div_nonneg (mul_nonneg (mul_nonneg (hU0 n).le hs0.le) (hpB T n).1.1) ?_
          exact (zH_maps hfull VB (hpB T) n).1.1
        · exact le_rfl
      · refine (((hpn n 0).const_mul _).div (hzn n 0) (h1.trans_le (hband n).1).ne').congr' ?_
        filter_upwards [hev0 n] with q hq
        exact (ite_eq_left hq).symm
      · have key := not_trade (hyp T) (VBT T) (hvT T) (hzT T) (fun n hn => ((hE T).capital n hn).2) hA0.le
          (fun n => (mul_le_mul_of_nonneg_left (hYT T n) ha0.le).trans (flow_ge (hyp T) (hzT T) n)) (j := j)
          (pl := fun m => (fun n : IHist S => if n.1 < T then W.x0 j * W.P.K0 * s ^ n.1 * s * pT T n 0 / zE T n 0 else 0) (emb T m))
          (fun m hm => ?_) (fun m hm => ?_) n
        · rw [hnT] at key
          refine key.trans (le_of_eq ?_)
          congr 2
          exact congrArg _ (CompleteLoopTreeCatch.ain_emb (E := houseM W c) (j := j) rfl T
            (fun n : IHist S => if n.1 < T then W.x0 j * W.P.K0 * s ^ n.1 * s * pT T n 0 / zE T n 0 else 0) n)
        · have hmT : m.1.val < T := by
            obtain ⟨k', hk'⟩ := hm
            have : k'.1.val = m.1.val + 1 := (histTree S T).rank_par _ _ hk'
            have := k'.1.isLt
            omega
          have e1 : pT T (emb T m) 0 = vT T m := (hin T m hmT).2
          have e2 : zE T (emb T m) 0 = zT T m 0 := hcapE T m hmT
          have e3 : holdV (fun _ : Hist S T => v0) (fun _ => vt) m (vT T m) = vT T m := by
            unfold holdV; rw [min_eq_left ((hE T).worth m hm).2, max_eq_right ((hE T).worth m hm).1]
          have e4 : hold (fun _ : Hist S T => m0) M m (zT T m 0) = zT T m 0 := by
            unfold hold; rw [min_eq_left ((hE T).capital m hm).2, max_eq_right ((hE T).capital m hm).1]
          rw [e3, e4]
          show (if (emb T m).1 < T then _ else _) = _
          rw [ite_eq_left (show (emb T m).1 < T from hmT), e1, e2]
          rfl
        · exact ite_eq_right fun hn => hm (inner_cut hn)
      · refine (hQ.const_mul _).congr fun N => ?_
        rw [← dsum_cmul]
        refine dsum_congr fun n _ => ?_
        show _ = W.P.β j ^ (itree S).rank n * W.pr n * (W.x0 j * W.P.K0 * s ^ (itree S).rank n * (A / M)) ^ (1 - W.σ j)
        have e1 : (s ^ (itree S).rank n) ^ (1 - W.σ j) = (s ^ (1 - W.σ j)) ^ (itree S).rank n := by
          rw [← Real.rpow_natCast s, ← Real.rpow_natCast (s ^ (1 - W.σ j)), ← Real.rpow_mul hs0.le,
            ← Real.rpow_mul hs0.le, mul_comm]
        rw [show W.x0 j * W.P.K0 * s ^ (itree S).rank n * (A / M) = (W.x0 j * W.P.K0 * (A / M)) * s ^ (itree S).rank n by ring,
          Real.mul_rpow (mul_pos hx0 (div_pos hA0 hMp)).le (pow_pos hs0 _).le, e1, mul_pow]
        ring
  have hplan : ∀ j, Limits (houseM W c) j (a j) ∧
      (∀ n, 0 < cN (houseM W c) (rM W c z v) (yM W c z v) j (a j) n) ∧
      ∀ b, Limits (houseM W c) j b → (∀ n, 0 < cN (houseM W c) (rM W c z v) (yM W c z v) j b n) →
        ∀ ε > 0, ∀ᶠ N in atTop, dsum N (fun n => (houseM W c).π j n
            * crraUtility (W.σ j) (cN (houseM W c) (rM W c z v) (yM W c z v) j b n))
          ≤ dsum N (fun n => (houseM W c).π j n
            * crraUtility (W.σ j) (cN (houseM W c) (rM W c z v) (yM W c z v) j (a j) n)) + ε := fun j => by
    obtain ⟨plT, pl, low, Q, hp1, hp2, hp3, hp4, hp5⟩ := hsafe j
    refine CoreClaimsCatch.catch_moving (E := houseM W c) (j := j) (σ := W.σ j) rfl
      (hb.σ_gt_one j) (fun n => mul_pos (pow_pos (hb.reg.β_pos j) _) (h.pr_pos n))
      (mul_nonneg (hb.x0_nonneg j) hb.reg.K0_pos.le) (sub_nonneg.mpr hb.reg.δ_le_one) hφ
      (rT := fun T => (numsM (W.cut T c) plain plain (zT T) (vT T)).1)
      (yT := fun T => (numsM (W.cut T c) plain plain (zT T) (vT T)).2) (aT := fun T => aT T j)
      hrT0 (fun T n => hyT0 T j n) (fun T => (hE T).eq.best j) (r := rM W c z v) (y := yM W c z v) (a := a j) (fun n => ?_)
      (fun n => ?_) (hla j) hp1 hp2 hp3 hp4 hp5
    · unfold rM; rw [← en]
      refine (hN1 n).congr' ?_
      filter_upwards [hev0 n] with q hq
      exact ((numsM_loc (hAg (φ q) (cutN (φ q) n hq.le) hq) hq).1).trans (ext_cut _ hq.le).symm
    · unfold yM; rw [← en]
      refine (hN2 j n).congr' ?_
      filter_upwards [hev0 n] with q hq
      exact ((numsM_loc (hAg (φ q) (cutN (φ q) n hq.le) hq) hq).2 j).trans (ext_cut _ hq.le).symm
  have hc := fun j => (hplan j).2.1
  have hA : AllocF W c z v a :=
    { limits := fun j => (hplan j).1
      pos := hc
      best := fun j b hl hpb ε hε => by
        have e : ∀ p : IHist S → ℝ, (∀ n, 0 < cN (houseM W c) (rM W c z v) (yM W c z v) j p n) → ∀ N,
            valN (atM W c z v (yM W c z v)) 0 j p N = dsum N fun n => (houseM W c).π j n
              * crraUtility (W.σ j) (cN (houseM W c) (rM W c z v) (yM W c z v) j p n) :=
          fun p hp N => dsum_congr fun n _ => congrArg _ (crraE_eq (hp n))
        filter_upwards [(hplan j).2.2 b hl hpb ε hε] with N hN
        rw [e b hpb, e (a j) (hc j)]; exact hN
      clear := hclear
      capital := fun n => (zP_next (W.full c) _ _ p n).trans (enx n (inner_full n))
      build := hbuild
      split_mem := fun n => (hp n).2.2.1
      share_mem := fun n => (hp n).2.2.2 }
  refine ⟨z, v, a, hA, ?_, hband, hbandV, hzB, hfull⟩
  -- the slopes
  set ac : ℕ → I → IHist S → ℝ := fun q j => CompleteLoopTreeInf.ext (φ q) (aT (φ q) j) with hacdef
  have hain : ∀ (u : I → ℝ → ℝ) j m, Tendsto (fun q => ain (frameM (W.full c) u) j (ac q j) m)
      atTop (𝓝 (ain (frameM (W.full c) u) j (a j) m)) := by
    intro u j m
    unfold ain
    rcases (frameM (W.full c) u).tr.par m with _ | p'
    · exact tendsto_const_nhds
    · exact hla j p'
  have hxN : ∀ m j, Tendsto (fun q => xM (W.full c) q0 (vP (pT (φ q))) (ac q) m j) atTop
      (𝓝 (xM (W.full c) q0 v a m j)) := fun m j =>
    (hain _ j m).div (lim (vIn_cont m)) (vIn_pos hfull VB v m).ne'
  have hcN : ∀ j m, Tendsto (fun q => cN (frameM (W.full c) fun j => crraUtility (W.σ j))
      (numsM (W.full c) ρ q0 (zE (φ q)) (vP (pT (φ q)))).1 (numsM (W.full c) ρ q0 (zE (φ q)) (vP (pT (φ q)))).2 j (ac q j) m) atTop
      (𝓝 (cN (frameM (W.full c) fun j => crraUtility (W.σ j))
        (numsM (W.full c) ρ q0 z v).1 (numsM (W.full c) ρ q0 z v).2 j (a j) m)) := fun j m =>
    (((hN1 m).mul (hain _ j m)).add (hN2 j m)).sub (hla j m)
  have hcNp : ∀ j m, 0 < cN (frameM (W.full c) fun j => crraUtility (W.σ j))
      (numsM (W.full c) ρ q0 z v).1 (numsM (W.full c) ρ q0 z v).2 j (a j) m := fun j m => by
    rw [en]; exact hA.pos j m
  have hmu : ∀ j m, Tendsto (fun q => muM (W.full c) ρ q0 (zE (φ q)) (vP (pT (φ q))) (ac q) j m) atTop
      (𝓝 (muM (W.full c) ρ q0 z v a j m)) := fun j m =>
    tendsto_const_nhds.mul ((hcN j m).rpow_const (Or.inl (hcNp j m).ne'))
  have hdS : ∀ m j, Tendsto (fun q => dSplitM (W.full c) ρ q0 (zE (φ q)) (vP (pT (φ q))) (ac q) m j) atTop
      (𝓝 (dSplitM (W.full c) ρ q0 z v a m j)) := fun m j =>
    (hmu j m).mul (tendsto_const_nhds.sub (hxN m j))
  have hmpc : ∀ m, Tendsto (fun q => CompleteLoopVoteTree.mpc (W.full c) ρ (zE (φ q)) m) atTop
      (𝓝 (CompleteLoopVoteTree.mpc (W.full c) ρ z m)) := fun m => lim (lift hfull VB (mpc_cont hfull m))
  have hmInc : ∀ m j, Tendsto (fun q => mIncM (W.full c) ρ q0 (zE (φ q)) (vP (pT (φ q))) (ac q) m j) atTop
      (𝓝 (mIncM (W.full c) ρ q0 z v a m j)) := fun m j =>
    ((hxN m j).mul ((((tendsto_const_nhds.sub ((hzn m 2).mul tendsto_const_nhds)).mul (hmpc m)).add
      ((tendsto_const_nhds.mul (hmpc m)).sub tendsto_const_nhds)))).add
      (tendsto_const_nhds.mul (((tendsto_const_nhds.sub ((tendsto_const_nhds.sub (hzn m 2)).mul
        tendsto_const_nhds)).mul (hmpc m))))
  have hdI : ∀ m j, Tendsto (fun q => dInvF W c (zE (φ q)) (vP (pT (φ q))) (ac q) ρ q0 m j) atTop
      (𝓝 (dInvF W c z v a ρ q0 m j)) := fun m j =>
    (((hmu j m).mul (hxN m j)).neg).add
      (tendsto_finsetSum _ fun s _ => ((hmu j (ich m s)).mul (hmInc (ich m s) j)).div_const _)
  have hwt : ∀ m j, Tendsto (fun q => (W.rl m).weights (xM (W.full c) q0 (vP (pT (φ q))) (ac q) m) j) atTop
      (𝓝 ((W.rl m).weights (xM (W.full c) q0 v a m) j)) := fun m j =>
    ((W.keep.cont hfull.weights_cont m j).tendsto _).comp (tendsto_pi_nhds.2 fun j => hxN m j)
  have edi : dInvF W c z v a ρ q0 = dInvF W c z v a plain plain := by
    funext n j; unfold dInvF; rw [emu, ex, emi]
  have hcut : ∀ (n : IHist S) q (hq : n.1 < φ q),
      xM (W.full c) q0 (vP (pT (φ q))) (ac q) n = xM (W.cut (φ q) c) plain (vT (φ q)) (aT (φ q)) (cutN (φ q) n hq.le) ∧
      dSplitM (W.full c) ρ q0 (zE (φ q)) (vP (pT (φ q))) (ac q) n
        = dSplitM (W.cut (φ q) c) plain plain (zT (φ q)) (vT (φ q)) (aT (φ q)) (cutN (φ q) n hq.le) := by
    intro n q hq
    exact ⟨funext fun j => xM_loc (hAg (φ q) (cutN (φ q) n hq.le) hq) j,
      funext fun j => dSplitM_loc (hAg (φ q) (cutN (φ q) n hq.le) hq) hq j⟩
  have hcutI : ∀ (n : IHist S) q (hq : n.1 + 1 < φ q),
      dInvF W c (zE (φ q)) (vP (pT (φ q))) (ac q) ρ q0 n
        = dInvM (W.cut (φ q) c) plain plain (zT (φ q)) (vT (φ q)) (aT (φ q)) (cutN (φ q) n (by omega)) := by
    intro n q hq
    exact funext fun j => dInvM_loc (n := cutN (φ q) n (by omega)) hq
      (hAg (φ q) (cutN (φ q) n (by omega)) (by show n.1 < φ q; omega))
      (fun s => hAg (φ q) (CompleteLoopRepairRisk.child (cutN (φ q) n (by omega)) (by
        show n.1 < φ q; omega) s) (by show n.1 + 1 < φ q; exact hq)) j
  refine ⟨fun n G hG hp => ?_, fun n G hG hp => ?_, fun n G hG hp => ?_, fun n G hG hp => ?_⟩
  all_goals rw [← ex] at hG
  · rw [← eds] at hp
    refine lim_of_ev (hzn n 2) ?_
    filter_upwards [hev n 0, decisive_ev (hwt n) hG, (eventually_all_finset G).2 fun i hi =>
      (hdS n i).eventually (lt_mem_nhds (hp i hi))] with q hq hd hgain
    have hq' : n.1 < φ q := by omega
    obtain ⟨e1, e2⟩ := hcut n q hq'
    refine Eq.trans (hhere (φ q) (cutN (φ q) n hq'.le) hq' 2) ?_
    rw [e1] at hd
    exact (hE (φ q)).slopes.split_up _ G hd fun i hi => by rw [← e2]; exact hgain i hi
  · rw [← eds] at hp
    refine lim_of_ev (hzn n 2) ?_
    filter_upwards [hev n 0, decisive_ev (hwt n) hG, (eventually_all_finset G).2 fun i hi =>
      (hdS n i).eventually (gt_mem_nhds (hp i hi))] with q hq hd hgain
    have hq' : n.1 < φ q := by omega
    obtain ⟨e1, e2⟩ := hcut n q hq'
    refine Eq.trans (hhere (φ q) (cutN (φ q) n hq'.le) hq' 2) ?_
    rw [e1] at hd
    exact (hE (φ q)).slopes.split_down _ G hd fun i hi => by rw [← e2]; exact hgain i hi
  · rw [← edi] at hp
    refine lim_of_ev (hzn n 3) ?_
    filter_upwards [hev n 1, decisive_ev (hwt n) hG, (eventually_all_finset G).2 fun i hi =>
      (hdI n i).eventually (lt_mem_nhds (hp i hi))] with q hq hd hgain
    have hq' : n.1 < φ q := by omega
    obtain ⟨e1, -⟩ := hcut n q hq'
    refine Eq.trans (hhere (φ q) (cutN (φ q) n hq'.le) hq' 3) ?_
    rw [e1] at hd
    exact (hE (φ q)).slopes.invest_up _ G hd fun i hi => by
      rw [← hcutI n q hq]; exact hgain i hi
  · rw [← edi] at hp
    refine lim_of_ev (hzn n 3) ?_
    filter_upwards [hev n 1, decisive_ev (hwt n) hG, (eventually_all_finset G).2 fun i hi =>
      (hdI n i).eventually (gt_mem_nhds (hp i hi))] with q hq hd hgain
    have hq' : n.1 < φ q := by omega
    obtain ⟨e1, -⟩ := hcut n q hq'
    refine Eq.trans (hhere (φ q) (cutN (φ q) n hq'.le) hq' 3) ?_
    rw [e1] at hd
    exact (hE (φ q)).slopes.invest_down _ G hd fun i hi => by
      rw [← hcutI n q hq]; exact hgain i hi

end Limit

/-! ## No coalition gains -/

section NoGain

variable [Fintype S] {W : VInf S I κ J} {c : ℝ} {z : Plan (IHist S)} {v : IHist S → ℝ} {a : I → IHist S → ℝ}

omit [Fintype S] in
theorem vInF_pos {lbar M ch m0 : ℝ} (hfull : VHypT (W.full c) lbar M ch (fun _ => m0)) (hbv : ∀ n, 0 < v n) (n : IHist S) :
    0 < vIn (W.full c) plain v n := by
  unfold vIn
  rcases (W.full c).tr.par n with _ | p
  · exact hfull.reg.K0_pos
  · exact hbv p

/-- A household's part of all claims is never negative. -/
theorem partF_nonneg {lbar M ch m0 : ℝ} (hA : AllocF W c z v a) (hfull : VHypT (W.full c) lbar M ch (fun _ => m0)) (hbv : ∀ n, 0 < v n)
    (n : IHist S) (j : I) : 0 ≤ xM (W.full c) plain v a n j := by
  refine div_nonneg ?_ (vInF_pos hfull hbv n).le
  unfold ain
  rcases (frameM (W.full c) fun j => crraUtility ((W.full c).σ j)).tr.par n with _ | p
  · exact mul_nonneg (hfull.x0_nonneg j) hfull.reg.K0_pos.le
  · exact (hA.limits j p).1

/-- **A household that gains, with no last date, has a positive income gain at
its own marginal utility (PROVED).** This is `gain_bound` read on the voting
economy: where its incomes change only before depth `N0`, a gain of `η` for
infinitely many depths leaves the change, valued at marginal utility, above
`η / 2`. -/
theorem gain_posF (hA : AllocF W c z v a) (hσ : ∀ j, 1 < W.σ j)
    (hπ : ∀ j n, 0 < (houseM W c).π j n) {j : I}
    {n : IHist S} {y' : I → IHist S → ℝ} {N0 : ℕ}
    (hg0 : ∀ k : IHist S, N0 ≤ k.1 → y' j k - yM W c z v j k = 0) (hG : GainsF W c z v a j n y') :
    0 < dsum N0 (fun k => muM (W.full c) plain plain z v a j k * (y' j k - yM W c z v j k)) := by
  classical
  obtain ⟨b, hbl, -, hbp, η, hη, hfr⟩ := hG
  set g : IHist S → ℝ := fun k => y' j k - yM W c z v j k with hgdef
  set E := atM W c z v (yM W c z v) with hE
  set y'' : I → IHist S → ℝ := fun i k => yM W c z v i k + if i = j then g k else 0 with hy''
  have hEu : incomeUp E j g = atNum (houseM W c) (rM W c z v) y'' := rfl
  have hcy : ∀ k, cN (houseM W c) (rM W c z v) y'' j b k = cN (houseM W c) (rM W c z v) y' j b k :=
    fun k => by unfold cN; simp only [hy'', hgdef, ↓reduceIte]; ring
  have hbpos : ∀ k, 0 < cnsA (incomeUp E j g) 0 j b k := fun k => by
    rw [hEu, cN_eq, hcy]; exact hbp k
  have hbf : Feasible (incomeUp E j g) 0 j b := by
    rw [hEu]
    exact (feasible_iff (E := houseM W c) (fun _ => Or.inr rfl) fun k => by rw [hcy]; exact hbp k).2 hbl
  have hval : ∀ N, valN (incomeUp E j g) 0 j b N = valN (atM W c z v y') 0 j b N := fun N =>
    dsum_congr fun k _ => by
      show _ * _ = _ * _
      rw [hEu, cN_eq, show atM W c z v y' = atNum (houseM W c) (rM W c z v) y' from rfl, cN_eq, hcy]; rfl
  have hσ0 : ∀ j, 0 < W.σ j := fun j => by linarith [hσ j]
  have hgb := gain_bound (E := E) (X := 0) (j := j) (a := a j) (g := g) (N0 := N0)
    (du := fun x => x ^ (-W.σ j)) (hπ j)
    (fun k => zero_le_one)
    (fun x hx y hy => by
      show crraE (W.σ j) y ≤ crraE (W.σ j) x + x ^ (-W.σ j) * (y - x)
      rw [crraE_eq hx, crraE_eq hy]
      exact (crra_supergradient_general (hσ0 j) (by linarith [hσ j]) hx).2 y hy)
    (fun k _ => Real.continuousAt_rpow_const _ _ (Or.inl (hA.pos j k).ne'))
    hg0 (fun k _ => Or.inr rfl) ((feasible_iff (E := houseM W c) (fun _ => Or.inr rfl) (hA.pos j)).2 (hA.limits j)) (hA.pos j)
    (fun b' hb' hbp' ε hε => hA.best j b' ((feasible_iff (E := houseM W c) (r := rM W c z v) (y := yM W c z v) (fun _ => Or.inr rfl) hbp').1 hb') hbp' ε hε) hbf hbpos
  obtain ⟨N, h1, h2⟩ := (hfr.and_eventually (hgb (η / 2) (half_pos hη))).exists
  rw [hval] at h2
  have hD : dsum N0 (fun k => E.π j k * ((fun x => x ^ (-W.σ j)) (cnsA E 0 j (a j) k) * g k))
      = dsum N0 (fun k => muM (W.full c) plain plain z v a j k * (y' j k - yM W c z v j k)) :=
    dsum_congr fun k _ => by
      show (W.full c).P.β j ^ (W.full c).tr.rank k * (W.full c).pr k
          * (cN (frameM (W.full c) fun j => crraUtility ((W.full c).σ j)) (numsM (W.full c) plain plain z v).1
            (numsM (W.full c) plain plain z v).2 j (a j) k ^ (-(W.full c).σ j) * g k) = _
      simp only [hgdef]; unfold muM; ring
  rw [hD] at h2
  linarith

/-- **No split beats the one in force, with no last date (PROVED).** -/
theorem split_unbeatenF {lbar M MM ch m0 : ℝ} (hA : AllocF W c z v a) (hs : SlopesF W c z v a)
    (hfull : VHypT (W.full c) lbar M ch (fun _ => m0)) (hzB : z ∈ ZBox (W.full c) MM ch) (hbv : ∀ n, 0 < v n)
    (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) :
    ∀ n, ∀ τ ∈ Set.Icc (W.lo n) (W.hi n), ¬ MovesF W c z v a n (ySplitM (W.full c) plain plain z v a n τ) := by
  classical
  rintro n τ hτ ⟨G, hG, hgain⟩
  have hk : kN (W.full c) plain z = kN (W.full c) (hold (fun _ => m0) M) z :=
    (kN_plain (V := W.full c) fun n _ => hband n).symm
  have hx := partF_nonneg hA hfull hbv n
  have hy : 0 < yN (W.full c) plain z n := by
    unfold yN; rw [hk]; exact yN_pos hfull hzB n
  refine ballot_of_slopes (decisive_nonempty (W.keep.quota hfull.quota n) hx hG) hτ
    (mul_nonneg (hfull.lam_nonneg n) hy.le) (hs.split_up n G hG) (hs.split_down n G hG)
    fun i hi => ?_
  have hz0 : ∀ k, k ≠ n → ySplitM (W.full c) plain plain z v a n τ i k - yM W c z v i k = 0 := fun k hkn => by
    unfold ySplitM yM; rw [ite_eq_right hkn]; ring
  have h1 := gain_posF (N0 := n.1 + 1) hA hfull.σ_gt_one
    (fun j k => mul_pos (pow_pos (hfull.reg.β_pos j) _) (hfull.pr_pos k))
    (fun (k : IHist S) (hk' : n.1 + 1 ≤ k.1) => hz0 k fun e => by rw [e] at hk'; omega)
    (hgain i hi)
  rw [dsum_one (n := n) (by omega) _ fun k hkn => by rw [hz0 k hkn, mul_zero]] at h1
  refine h1.trans_le (le_of_eq ?_)
  unfold ySplitM yM dSplitM; rw [ite_eq_left rfl]; ring

end NoGain

/-! ## The investment ballot with no last date -/

section IncLe

variable {Nd : Type*} {V : VTree Nd I κ J} {lbar M ch MM : ℝ} {ψ : Nd → ℝ}
  (h : VHypT V lbar M ch ψ) {z : Plan Nd} (hz : z ∈ ZBox V MM ch) {v : Nd → ℝ} {q : Nd → ℝ → ℝ} {a : I → Nd → ℝ}
include h hz

/-- **More capacity at a next node adds at most its marginal income there
(PROVED).** The argument of the core, with parts of claims in place of units. -/
theorem inc_leF (hcap : ∀ n, z n 1 = capOut V (hold ψ M) z n) {n k : Nd}
    (hk : V.tr.par k = some n) (hJ : 0 < topN V (hold ψ M) z n - baseN V z n) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (j : I) (hx : 0 ≤ xM V q v a k j) :
    incM V (hold ψ M) q z v a j k (capTh V (hold ψ M) z n θ)
        - incM V (hold ψ M) q z v a j k (capTh V (hold ψ M) z n (z n 3))
      ≤ mIncM V (hold ψ M) q z v a k j
        * ((θ - z n 3) * (topN V (hold ψ M) z n - baseN V z n) / V.bc) := by
  have hi : Inner V n := ⟨k, hk⟩
  have hP := h.mreg
  have hK := kN_pos h z k
  have hKe : kN V (hold ψ M) z k = hold ψ M n (z n 0) := by unfold kN; rw [hk]
  have hCe : cap V z k = capTh V (hold ψ M) z n (z n 3) := by
    have e1 : cap V z k = z n 1 := by unfold cap; rw [hk]
    have e2 : capOut V (hold ψ M) z n = capTh V (hold ψ M) z n (z n 3) := by
      unfold capOut; exact ite_eq_left hi
    rw [e1, hcap n, e2]
  obtain ⟨hC, hD⟩ := capTh_dem h hz hi hJ hθ
  obtain ⟨hC2, hD2⟩ := capTh_dem h hz hi hJ (hz n).2.2.2
  rw [← hKe] at hD hD2
  have hsp : ∀ t, spN V (hold ψ M) z n t
      = baseN V z n + t * (topN V (hold ψ M) z n - baseN V z n) := fun t => by
    unfold spN; exact ite_eq_left hi
  set dC := capTh V (hold ψ M) z n θ - capTh V (hold ψ M) z n (z n 3) with hdC
  have hdC' : dC = (θ - z n 3) * (topN V (hold ψ M) z n - baseN V z n) / V.bc := by
    rw [hdC]; unfold capTh; rw [hsp, hsp]; ring
  have hbse := hP.bs_pos hK
  have o1 := hP.Y_binding hC hK hD
  have o2 := hP.Y_binding hC2 hK hD2
  have r1 := hP.rn_eq hC hK
  have r2 := hP.rn_eq hC2 hK
  rw [min_eq_right hD] at r1
  rw [min_eq_right hD2] at r2
  have hY : V.prod.Y (capTh V (hold ψ M) z n θ) (kN V (hold ψ M) z k)
      - V.prod.Y (capTh V (hold ψ M) z n (z n 3)) (kN V (hold ψ M) z k)
      ≤ CompleteLoopVoteTree.mpc V (hold ψ M) z k * dC := by
    have ht := CompleteLoopVoteBallot.rpow_tangent (hP.γ_pos.trans_le hP.γ_le_g) hP.g_lt_one hC2 hC
    have := mul_le_mul_of_nonneg_left ht hbse.le
    rw [o1, o2]
    unfold CompleteLoopVoteTree.mpc
    rw [hCe, hdC]
    linarith
  set Y1 := V.prod.Y (capTh V (hold ψ M) z n θ) (kN V (hold ψ M) z k)
  set Y2 := V.prod.Y (capTh V (hold ψ M) z n (z n 3)) (kN V (hold ψ M) z k)
  obtain ⟨-, -, hc1, hc2⟩ := split_pos h hz k
  rw [← hdC']
  have e : incM V (hold ψ M) q z v a j k (capTh V (hold ψ M) z n θ)
        - incM V (hold ψ M) q z v a j k (capTh V (hold ψ M) z n (z n 3))
      = (xM V q v a k j * ((V.prod.α - z k 2 * V.lam k) + V.prod.γ)
          + V.lab j k * (V.prod.ω - (1 - z k 2) * V.lam k)) * (Y1 - Y2)
        - xM V q v a k j * V.prod.uc * dC := by
    unfold incM; rw [r1, r2, hdC]; ring
  rw [e]
  have hcoef : 0 ≤ xM V q v a k j * ((V.prod.α - z k 2 * V.lam k) + V.prod.γ)
      + V.lab j k * (V.prod.ω - (1 - z k 2) * V.lam k) :=
    add_nonneg (mul_nonneg hx (by linarith [hP.γ_pos])) (mul_nonneg (lab_nonneg h j k) hc2.le)
  have h1 := mul_le_mul_of_nonneg_left hY hcoef
  refine (sub_le_sub_right h1 _).trans (le_of_eq ?_)
  unfold mIncM; ring

end IncLe

section Invest

variable [Fintype S] {W : VInf S I κ J} {c : ℝ} {z : Plan (IHist S)} {v : IHist S → ℝ} {a : I → IHist S → ℝ}

/-- **No investment share beats the one in force, with no last date
(PROVED).** Incomes move at the node and at its next nodes; the gain bound
values the change at marginal utility, more capacity adds at most its
marginal income, and the slope on investment puts the share at the end that a
decisive coalition prefers. -/
theorem invest_unbeatenF [Nonempty S] {lbar M MM ch m0 : ℝ} (hA : AllocF W c z v a)
    (hs : SlopesF W c z v a) (hfull : VHypT (W.full c) lbar M ch (fun _ => m0))
    (hzB : z ∈ ZBox (W.full c) MM ch) (hbv : ∀ n, 0 < v n) (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) :
    ∀ n, ∀ θ ∈ Set.Icc (0 : ℝ) 1, ¬ MovesF W c z v a n (yInvM (W.full c) plain plain z v a n θ) := by
  classical
  rintro n θ hθ ⟨G, hG, hgain⟩
  set ρ : IHist S → ℝ → ℝ := hold (fun _ => m0) M
  have hr' : ∀ n, Inner (W.full c) n → m0 ≤ z n 0 ∧ z n 0 ≤ M := fun n _ => hband n
  have hk := kN_plain (V := W.full c) hr'
  have hsp := spN_plain (V := W.full c) hr'
  have hcpe := (nums_hold_plain (V := W.full c) hr').2
  have hie : iN (W.full c) ρ z = iN (W.full c) plain z := by funext m; unfold iN; rw [hsp]
  have hcte : capTh (W.full c) ρ z = capTh (W.full c) plain z := by
    funext m t; unfold capTh; rw [hsp]
  have hince : incM (W.full c) ρ plain z v a = incM (W.full c) plain plain z v a := by
    funext j k C; unfold incM; rw [hk]
  have hmpe : CompleteLoopVoteTree.mpc (W.full c) ρ z = CompleteLoopVoteTree.mpc (W.full c) plain z := by
    funext k; unfold CompleteLoopVoteTree.mpc; rw [hk]
  have hmie : mIncM (W.full c) ρ plain z v a = mIncM (W.full c) plain plain z v a := by
    funext k j; unfold mIncM; rw [hmpe]
  have hin : ∀ m, Inner (W.full c) m := fun m => inner_full m
  have hte : topN (W.full c) ρ z n = topN (W.full c) plain z n := topN_plain hr' (hin n)
  have hKp : ∀ m, 0 < kN (W.full c) plain z m := fun m => by rw [← hk]; exact kN_pos hfull z m
  have hx := partF_nonneg hA hfull hbv
  have hJ0 : 0 ≤ topN (W.full c) plain z n - baseN (W.full c) z n := by
    rw [← hte]; exact sub_nonneg.mpr (base_le_top hfull hzB n)
  have hcap : ∀ m, z m 1 = capOut (W.full c) ρ z m := fun m => by rw [hcpe]; exact hA.build m
  have hspn : ∀ t, spN (W.full c) plain z n t
      = baseN (W.full c) z n + t * (topN (W.full c) plain z n - baseN (W.full c) z n) := fun t => by
    unfold spN; exact ite_eq_left (hin n)
  refine ballot_of_slopes (decisive_nonempty (W.keep.quota hfull.quota n) (hx n) hG) hθ
    (le_max_left 0 (topN (W.full c) plain z n - baseN (W.full c) z n)) (hs.invest_up n G hG) (hs.invest_down n G hG) fun i hi => ?_
  set g : IHist S → ℝ := fun k => yInvM (W.full c) plain plain z v a n θ i k - yM W c z v i k with hgdef
  have hpar : ∀ k : IHist S, ipar k = some n → k.1 = n.1 + 1 := fun k e => (itree S).rank_par k n e
  have hzero : ∀ k, k ≠ n → ipar k ≠ some n → g k = 0 := fun k h1 h2 => by
    simp only [hgdef]
    unfold yInvM yM
    rw [ite_eq_right h1, ite_eq_right (show ¬ (W.full c).tr.par k = some n from h2)]
    ring
  have h1 := gain_posF (N0 := n.1 + 2) hA hfull.σ_gt_one
    (fun j k => mul_pos (pow_pos (hfull.reg.β_pos j) _) (hfull.pr_pos k))
    (fun (k : IHist S) (hk' : n.1 + 2 ≤ k.1) => hzero k (fun e => by rw [e] at hk'; omega)
      fun e => by have := hpar k e; omega)
    (hgain i hi)
  rw [dsum_two (n := n) (by omega) _ fun k h1 h2 => by
    show _ * g k = 0
    rw [hzero k h1 h2, mul_zero]] at h1
  change 0 < muM (W.full c) plain plain z v a i n * g n
    + ∑ s, muM (W.full c) plain plain z v a i (ich n s) * g (ich n s) at h1
  have hgn : g n = xM (W.full c) plain v a n i
      * (iN (W.full c) plain z n - spN (W.full c) plain z n θ) := by
    simp only [hgdef]
    unfold yInvM yM
    rw [ite_eq_left rfl, ite_eq_right (show ¬ (W.full c).tr.par n = some n from fun e => by
      have := hpar n e; omega)]
    ring
  have hgc : ∀ s, g (ich n s) = incM (W.full c) plain plain z v a i (ich n s) (capTh (W.full c) plain z n θ)
      - incM (W.full c) plain plain z v a i (ich n s) (capTh (W.full c) plain z n (z n 3)) := fun s => by
    simp only [hgdef]
    unfold yInvM yM
    rw [ite_eq_right (show ich n s ≠ n from fun e => by
        have := congrArg Sigma.fst e; simp [ich] at this),
      ite_eq_left (show (W.full c).tr.par (ich n s) = some n from ipar_ich n s)]
    ring
  have hmu : ∀ m, 0 < muM (W.full c) plain plain z v a i m := fun m =>
    mul_pos (mul_pos (pow_pos (hfull.reg.β_pos i) _) (hfull.pr_pos m))
      (Real.rpow_pos_of_pos (hA.pos i m) _)
  set Jn := topN (W.full c) plain z n - baseN (W.full c) z n with hJn
  have hiN : iN (W.full c) plain z n - spN (W.full c) plain z n θ = (z n 3 - θ) * Jn := by
    unfold iN; rw [hspn, hspn]; ring
  rcases hJ0.eq_or_lt with hJ | hJ
  · exfalso
    have hct : capTh (W.full c) plain z n θ = capTh (W.full c) plain z n (z n 3) := by
      unfold capTh; rw [hspn, hspn, ← hJ]; ring
    rw [hgn, hiN, ← hJ] at h1
    simp only [hgc, hct, sub_self, mul_zero, sum_const_zero, add_zero] at h1
    exact lt_irrefl _ h1
  · rw [max_eq_right hJ.le]
    have hle : ∀ s, muM (W.full c) plain plain z v a i (ich n s) * g (ich n s)
        ≤ muM (W.full c) plain plain z v a i (ich n s)
          * (mIncM (W.full c) plain plain z v a (ich n s) i * ((θ - z n 3) * Jn / W.bc)) := fun s => by
      refine mul_le_mul_of_nonneg_left ?_ (hmu _).le
      have := inc_leF hfull hzB hcap
        (show (W.full c).tr.par (ich n s) = some n from ipar_ich n s) (by rw [hte]; exact hJ) hθ i
        (hx _ i)
      rw [hcte, hince, hmie, hte] at this
      rw [hgc]; exact this
    have h2 := h1.trans_le (add_le_add le_rfl (sum_le_sum fun s _ => hle s))
    rw [hgn, hiN] at h2
    refine h2.trans_le (le_of_eq ?_)
    unfold dInvF
    rw [mul_add, mul_add, mul_sum, mul_sum]
    congr 1
    · ring
    · refine sum_congr rfl fun s _ => ?_
      show _ = _ * (Jn * (muM (W.full c) plain plain z v a i (ich n s)
        * mIncM (W.full c) plain plain z v a (ich n s) i / W.bc))
      ring

end Invest

/-! ## The headline -/

/-- **A market for claims with no last date, from primitives (PROVED).** Capital can't be turned back into goods. Every household plans best against the risk, for ever. Old
claims are sold at every node, also where financing is shut. No decisive coalition gains from another split or another investment share. Capital, compute and what claims
are worth stay in one band for ever. -/
theorem claims_market [Fintype S] [DecidableEq S] [Nonempty S] [Nonempty I]
    {W : VInf S I κ J} {lbar : ℝ} {k : ℕ} (hb : VoteBase W.toVData lbar) (h : InfOK W lbar k)
    (hj : ∀ j, 0 < W.ℓ j ∨ W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1) :
    ∃ (m0 M v0 vt c ch : ℝ) (z : Plan (IHist S)) (v : IHist S → ℝ) (a : I → IHist S → ℝ), 0 < m0 ∧ 0 < v0 ∧ 0 < c ∧
      VoteEqF W c z v a ∧ (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, v0 ≤ v n ∧ v n ≤ vt) ∧ (∀ n, c ≤ z n 1 ∧ z n 1 ≤ ch) ∧
      VHypT (W.full c) lbar M ch (fun _ => m0) ∧ z ∈ ZBox (W.full c) (max vt M) ch := by
  obtain ⟨m0, M, v0, vt, c, ch, B⟩ := claims_on_every_tree.{u} hb W.keep.lq_pos hj k
  obtain ⟨z, v, a, hA, hS, hband, hbandV, hzB, hfull⟩ := market_limit hb h le_rfl hj B
  have hbv : ∀ n, 0 < v n := fun n => B.2.2.2.1.trans_le (hbandV n).1
  exact ⟨m0, M, v0, vt, c, ch, z, v, a, B.1, B.2.2.2.1, B.2.2.2.2.2.1,
    { toAllocF := hA
      split_unbeaten := split_unbeatenF hA hS hfull hzB hbv hband
      invest_unbeaten := invest_unbeatenF hA hS hfull hzB hbv hband }, hband, hbandV, fun n => (hzB n).2.1, hfull, hzB⟩

/-- **The rule of the price, for ever (PROVED).** Capital is never eaten. With financing open a claim costs at most one, and less only where nothing is built. With financing
shut nothing is built. -/
theorem price_ruleF [Fintype S] {W : VInf S I κ J} {c m0 v0 : ℝ} {z : Plan (IHist S)} {v : IHist S → ℝ} {a : I → IHist S → ℝ} (hA : AllocF W c z v a)
    (hm : 0 < m0) (hv0 : 0 < v0) (hK : ∀ n, m0 ≤ z n 0) (hw : ∀ n, v0 ≤ v n) (n : IHist S) :
    0 ≤ builtN (W.full c) z n ∧ 0 < price z v n ∧ (W.kap n ≠ 0 → price z v n ≤ 1 ∧ (price z v n < 1 → builtN (W.full c) z n = 0)) ∧
      (W.kap n = 0 → builtN (W.full c) z n = 0) :=
  price_at (V := W.full c) (hm.trans_le (hK n)) (hv0.trans_le (hw n)) (hA.capital n)

/-- **Where output goes, for ever (PROVED).** At every node all output is eaten, built into capital or compute, paid as levy or as compute's running cost, or is the
households' own cost of work. There is no last date, so no capital is left unused. -/
theorem goodsF [Fintype S] [Nonempty S] {W : VInf S I κ J} {lbar M MM ch c m0 v0 : ℝ} {z : Plan (IHist S)} {v : IHist S → ℝ} {a : I → IHist S → ℝ}
    (hA : AllocF W c z v a) (hfull : VHypT (W.full c) lbar M ch (fun _ => m0)) (hzB : z ∈ ZBox (W.full c) MM ch)
    (hm : 0 < m0) (hv0 : 0 < v0) (hK : ∀ n, m0 ≤ z n 0) (hw : ∀ n, v0 ≤ v n) (n : IHist S) :
    ∑ j, cN (houseM W c) (rM W c z v) (yM W c z v) j (a j) n + builtN (W.full c) z n + iN (W.full c) plain z n
      + W.lam n * yN (W.full c) plain z n + W.prod.uc * min (W.prod.D (kN (W.full c) plain z n)) (cap (W.full c) z n)
      + ∑ j, W.work j (cap (W.full c) z n) (kN (W.full c) plain z n) = yN (W.full c) plain z n := by
  have h1 := goods_at (V := W.full c) hfull (fun j => crraE (W.σ j)) hA.clear n (vInF_pos hfull (fun n => hv0.trans_le (hw n)) n).ne' ?_
    (cap_pos hfull hzB n) (fun _ => hA.capital n) fun hn => absurd (inner_full n) hn
  · rw [ite_eq_left (inner_full n)] at h1; exact h1
  · unfold kN
    rcases (W.full c).tr.par n with _ | i
    · exact hfull.reg.K0_pos
    · exact hm.trans_le (hK i)

end CoreClaimsForever

#print axioms CoreClaimsForever.not_trade
#print axioms CoreClaimsForever.market_limit
#print axioms CoreClaimsForever.split_unbeatenF
#print axioms CoreClaimsForever.invest_unbeatenF
#print axioms CoreClaimsForever.claims_market
#print axioms CoreClaimsForever.price_ruleF
#print axioms CoreClaimsForever.goodsF
