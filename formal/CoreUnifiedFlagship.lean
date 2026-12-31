/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreOneEconomy
import CoreClaimsPrice

/-!
# Unified productive-ownership flagship economy

Roadmap: `docs/roadmap/GENERAL_OWNERSHIP_THEORY.md`, Core Closure 3 (`CoreUnifiedFlagship`).

`CoreOneEconomy` united a multi-sector input-output production network (`Net G`), steady exponential growth of skill and population (`Grow`, `Γ * H`), overlapping family generations with births, deaths, and inheritance (`People S I L`), and institutional levy/closure shocks, while still assuming reversible one-for-one capital (`q = 1`). Conversely, `CoreClaimsForever` and `CoreClaimsPrice` established irreversible physical capital (`0 ≤ builtN`) and an active secondary equity market with endogenous claim prices `q_n = v_n / K_{n+1}` and capital gains across closures, on a stationary single-sector core without growth or overlapping generations.

This module joins both branches at **one single infinite-horizon equilibrium tuple `(cT, z, v, a)`**, read directly in growing physical levels across sectors and living individuals:

1. **Scale-Invariant Secondary-Market Equity Price and Physical Irreversibility in Growing Levels (`claimPriceL_eq`, `newCapL_eq_built`)**
   - Under growth factor `G_rate = E.G = Γ * H`, level aggregate equity capitalization `valOutL E v n = E.G ^ n.1 * v n` and level aggregate outgoing capital `levZ E z n 0 = E.G ^ n.1 * z n 0` yield a **scale-invariant** secondary-market equity price `claimPriceL E z v n = valOutL E v n / levZ E z n 0 = price z v n`.
   - Because detrended survival in `E.det` is `(1 - E.D.P.δ) / E.G`, detrended construction `builtN` scales to **exact physical gross investment in growing levels** for every sector `g ∈ G`: `newCapL N E (levZ E z) n g = pK N g * (E.G ^ n.1 * builtN (W.full cT) z n) ≥ 0`. Physical capital is never eaten back in any sector even along an exponentially growing path.

2. **Unified Infinite-Horizon Flagship Theorem (`unified_flagship_economy`)**
   - For any regular input-output network `N : Net G`, any `VoteBase D lbar` (under any continuous quota rule `D.rule`, including claims-weighted or headcount charters), steady growth `GrowOK (grown N D Γ H w)`, and institutional shock process `(e, x0, f, P, u)` with bounded consecutive closures, there exists **one single infinite-horizon equilibrium tuple `(cT, z, v, a)`** satisfying simultaneously:
     - `VoteEqF W cT z v a`: infinite-horizon household optimality with secondary equity claim trading across all shock histories (including when primary financing is shut), plus unbeaten levy-split and compute-investment ballots at every node,
     - Stochastic Euler equity pricing (`save_le` for all families and `save_eq` whenever `0 < a j n`),
     - Uniform exponential growth bands in levels for capital, equity market capitalization, and compute capacity,
     - `FlagshipNode` at every shock-history node `n` for **every** overlapping-generations population `Q : People S I L` (`PeopleOK Q`): positive sector stocks, physical stock accumulation without disinvestment (`0 ≤ newCapL`), Tobin's-`q` complementarity (`claimPriceL ≤ 1` when primary financing is open, zero physical construction across all sectors when `claimPriceL < 1` or primary financing is shut while secondary claims still trade at `0 < claimPriceL`), 100% ownership of every sector's secondary-market equity capitalization by living individuals (`∑_{h ∈ alive} carriesValP = claimPriceL * (pK g * Z n 0)`), input-output commodity clearing, zero-profit multi-sector firm competition, and exact level output accounting.

3. **Sharpness `NEGATIVE` Boundaries and Calibrated Yearly Witness**
   - `flagship_price_one_impossible_NEGATIVE`: above an initial capital threshold (`CoreClaimsPrice.price_one_NEGATIVE`), no flagship equilibrium can maintain unit claim price `claimPriceL = 1` at every node, proving that reversible `q = 1` capital (`CoreOneEconomy`) fails globally once irreversible capital is enforced.
   - `flagship_extinct_family_orphans_equity_NEGATIVE`: if a family holding positive equity value (`0 < a j n`) dies out (`Q.kin j n = ∅`), living people's equity holdings fall strictly short of sector equity capitalization in **every** sector `g ∈ G`.
   - `unified_flagship_witness`: calibrated yearly two-sector economy with `2%` annual skill growth, 80-year overlapping family generations, and `1 / 4` annual budget-cut shocks that shut primary financing while secondary equity claims trade at strictly positive endogenous prices and both physical capital and equity capitalization pass every bound.
-/

namespace CoreUnifiedFlagship

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk
  CompleteLoopRepairTree CompleteLoopRepairLedger CompleteLoopRepairInfinite
  CompleteLoopNodeRange CompleteLoopVoteTreeHouse CompleteLoopVoteMarket CompleteLoopVoteEconomy
  CompleteLoopVoteTree CompleteLoopVoteTreeRange CompleteLoopVoteTight CompleteLoopVoteNode
  CompleteLoopVoteTreeChain CompleteLoopVoteTreeCut CompleteLoopVoteTreeJoin CrraGeneralSigma
  CoreFirms CoreGrowth CoreOneEconomy CoreClaimsTree CoreClaimsBand CoreClaimsForever
  CoreClaimsPrice
open CoreSectors (Net NetReg mk lam sα sω sγ pK pL pC gross toFinal inter lvl netD
  twoN twoN_reg twoN_pos twoN_parts)
open CoreFamilies (People PeopleOK)
open CompleteLoopTreeRangeInfinite (ich ipar_ich crraE)

universe u

section LevelClaims

variable {S : Type u} {G I κ J L : Type*} [Fintype G] [DecidableEq G]
  [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- Aggregate secondary-market equity capitalization leaving node `n`, in growing levels. -/
noncomputable def valOutL (E : Grow I κ J) (v : IHist S → ℝ) (n : IHist S) : ℝ :=
  E.G ^ n.1 * v n

/-- Endogenous secondary-market equity price per unit of outgoing capital at node `n`, computed from level equity capitalization and level outgoing capital. -/
noncomputable def claimPriceL (E : Grow I κ J) (z : Plan (IHist S)) (v : IHist S → ℝ)
    (n : IHist S) : ℝ :=
  valOutL E v n / levZ E z n 0

/-- Secondary-market equity value on sector `g` carried out of node `n` by living individual `h`. -/
noncomputable def carriesValP (N : Net G) (Q : People S I L) (E : Grow I κ J)
    (a : I → IHist S → ℝ) (n : IHist S) (g : G) (h : L) : ℝ :=
  pK N g * (Q.part h n * (E.G ^ n.1 * a (Q.fam h) n))

/-- Consumption in growing levels of living individual `h` at node `n` in the secondary-claims economy. -/
noncomputable def eatsM_P [Fintype S] (Q : People S I L) (E : Grow I κ J) (W : VInf S I κ J)
    (c : ℝ) (z : Plan (IHist S)) (v : IHist S → ℝ) (a : I → IHist S → ℝ)
    (n : IHist S) (h : L) : ℝ :=
  Q.part h n * (E.G ^ n.1 * cN (houseM W c) (rM W c z v) (yM W c z v) (Q.fam h) (a (Q.fam h)) n)

/-- **Scale invariance of the secondary-market equity price under exponential growth (PROVED).** -/
theorem claimPriceL_eq {E : Grow I κ J} (hok : GrowOK E) (z : Plan (IHist S)) (v : IHist S → ℝ)
    (n : IHist S) :
    claimPriceL E z v n = CoreClaimsBand.price z v n := by
  unfold claimPriceL valOutL CoreClaimsBand.price
  show (E.G ^ n.1 * v n) / (E.G ^ n.1 * z n 0) = v n / z n 0
  exact mul_div_mul_left (v n) (z n 0) (pow_G_pos hok n.1).ne'

/-- **Exact sector-by-sector correspondence between level gross investment `newCapL` and detrended irreversible construction `builtN` (PROVED).** -/
theorem newCapL_eq_built [Nonempty G] {N : Net G} (r : NetReg N) (hl : ∀ g, 0 < lam N g)
    {E : Grow I κ J} (hok : GrowOK E) {W : VInf S I κ J} (hW : W.toVData = E.det)
    (c : ℝ) (z : Plan (IHist S)) (n : IHist S) :
    (∀ g, newCapL N E (levZ E z) n g = pK N g * (E.G ^ n.1 * builtN (W.full c) z n)) ∧
      ∑ g, newCapL N E (levZ E z) n g = E.G ^ n.1 * builtN (W.full c) z n := by
  have : E.G ≠ 0 := (Grow.G_pos hok).ne'
  have hs1 := (CoreSectors.parts r hl).2.2.2.1
  have hδ : (W.full c).P.δ = 1 - (1 - E.D.P.δ) / E.G := by
    show W.toVData.P.δ = _; rw [hW]; rfl
  have hagg : levZ E z n 0 - (1 - E.D.P.δ) * KL E (levZ E z) n
      = E.G ^ n.1 * builtN (W.full c) z n := by
    rw [KL_eq hok hW (c := c)]
    unfold builtN
    rw [hδ]
    show E.G ^ n.1 * z n 0 - (1 - E.D.P.δ) * (E.G ^ n.1 * (kN (W.full c) plain z n / E.G))
      = E.G ^ n.1 * (z n 0 - (1 - (1 - (1 - E.D.P.δ) / E.G)) * kN (W.full c) plain z n)
    field_simp
    ring
  have hsec : ∀ g, newCapL N E (levZ E z) n g = pK N g * (E.G ^ n.1 * builtN (W.full c) z n) := by
    intro g
    unfold newCapL stockL
    calc pK N g * levZ E z n 0 - (1 - E.D.P.δ) * (pK N g * KL E (levZ E z) n)
        = pK N g * (levZ E z n 0 - (1 - E.D.P.δ) * KL E (levZ E z) n) := by ring
      _ = pK N g * (E.G ^ n.1 * builtN (W.full c) z n) := by rw [hagg]
  refine ⟨hsec, ?_⟩
  rw [sum_congr rfl fun g _ => hsec g, ← sum_mul, hs1, one_mul]

/-- **All node-level laws of the unified multi-sector, growing, overlapping-generations, secondary-equity-market flagship economy.** -/
structure FlagshipNode [Fintype S] (N : Net G) (Q : People S I L) (E : Grow I κ J)
    (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S)) (v : IHist S → ℝ) (a : I → IHist S → ℝ)
    (n : IHist S) : Prop where
  /-- named sector stocks are strictly positive and sum to aggregate level capital -/
  stocks : (∀ g, 0 < stockL N E (levZ E z) n g) ∧ ∑ g, stockL N E (levZ E z) n g = KL E (levZ E z) n
  /-- physical stock accumulation across every shock branch -/
  roll : ∀ k, ipar k = some n → ∀ g,
    stockL N E (levZ E z) k g = (1 - E.D.P.δ) * stockL N E (levZ E z) n g + newCapL N E (levZ E z) n g
  /-- physical capital is irreversible in every sector even in growing levels -/
  irreversible : ∀ g, 0 ≤ newCapL N E (levZ E z) n g
  /-- endogenous secondary-market equity price is strictly positive -/
  price_pos : 0 < claimPriceL E z v n
  /-- Tobin's-`q` construction law when primary financing is open -/
  tobin_open : W.kap n ≠ 0 → claimPriceL E z v n ≤ 1 ∧
    (claimPriceL E z v n < 1 → ∀ g, newCapL N E (levZ E z) n g = 0)
  /-- when primary financing is shut, physical construction is zero in every sector while secondary claims still trade at `claimPriceL E z v n > 0` -/
  shut_no_build : W.kap n = 0 → ∀ g, newCapL N E (levZ E z) n g = 0
  /-- living individuals hold 100% of the secondary-market equity capitalization of every sector stock -/
  equity_owned : ∀ g, ∑ h ∈ Q.alive n, carriesValP N Q E a n g h
    = claimPriceL E z v n * (pK N g * levZ E z n 0)
  /-- every living person eats strictly positive output and holds non-negative equity value in every sector -/
  living_solvent : ∀ h ∈ Q.alive n,
    0 < eatsM_P Q E W c z v a n h ∧ ∀ g, 0 ≤ carriesValP N Q E a n g h
  /-- living individuals supply 100% of effective labour shares -/
  labor : ∑ h ∈ Q.alive n, E.D.ℓ (Q.fam h) * Q.part h n = 1
  /-- multi-sector input-output production and factor clearing -/
  makes : ∀ g, madeL N E (levZ E z) n g = mk N g (stockL N E (levZ E z) n g)
    (pL N g * labL E n) (pC N g * UL E (levZ E z) n)
    fun h => inter N (KL E (levZ E z) n) (labL E n) (UL E (levZ E z) n) h g
  factors : ∑ g, pL N g * labL E n = labL E n ∧ ∑ g, pC N g * UL E (levZ E z) n = UL E (levZ E z) n
  goods : ∀ g, madeL N E (levZ E z) n g =
    ∑ h, inter N (KL E (levZ E z) n) (labL E n) (UL E (levZ E z) n) g h
      + toFinal N (KL E (levZ E z) n) (labL E n) (UL E (levZ E z) n) g
  output : final N.θ (toFinal N (KL E (levZ E z) n) (labL E n) (UL E (levZ E z) n)) = YL E (levZ E z) n
  /-- zero-profit competitive firm condition in every sector -/
  firms : ∀ g (k l x : ℝ) (y : G → ℝ), 0 ≤ k → 0 ≤ l → 0 ≤ x → (∀ h, 0 ≤ y h) →
    priceL N E (levZ E z) n g * mk N g k l x y ≤ E.D.P.α * YL E (levZ E z) n / KL E (levZ E z) n * k
      + (1 - E.D.P.α - E.D.P.γ) * YL E (levZ E z) n / labL E n * l + chipL E (levZ E z) n * x
      + ∑ h, priceL N E (levZ E z) n h * y h
  /-- exact level final-output accounting across all living individuals, all named sector investments, compute investment, institutional levy, and compute operating cost -/
  uses : ∑ h ∈ Q.alive n, eatsM_P Q E W c z v a n h + ∑ g, newCapL N E (levZ E z) n g
    + spL E c (levZ E z) n (levZ E z n 3) + W.lam n * YL E (levZ E z) n
    + uc E.D.P * UL E (levZ E z) n = YL E (levZ E z) n

end LevelClaims

/-! ## 2. Unified Infinite-Horizon Flagship Theorem -/

section FlagshipTheorem

variable {S : Type u} {G I κ J : Type*} [Fintype G] [DecidableEq G]
  [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- **One unified productive-ownership flagship economy with multi-sector input-output capital, steady growth, overlapping family generations, irreversible capital, and endogenous secondary-market equity prices (PROVED).** -/
theorem unified_flagship_economy [Nonempty G] [Fintype S] [DecidableEq S] [Nonempty S]
    [Nonempty I] [DecidableEq J]
    {N : Net G} (r : NetReg N) (hl : ∀ g, 0 < lam N g)
    {D : VData I κ J} {lbar u : ℝ} (b : VoteBase D lbar)
    (hc : D.thi * lbar < sα N) (hw : (1 - D.tlo) * lbar < sω N)
    {Γ H : ℝ} {w : I → ℝ} (hok : GrowOK (grown N D Γ H w))
    (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) * (w j * H ^ (D.σ j - 1)) < 1)
    {e : S → Disturbance} {x0 : InstitutionalState} {f : LevyRule S} {P : List S → S → ℝ} {k : ℕ}
    (hu : 0 ≤ u) (_hx0 : InstitutionalViability x0) (hP : ∀ h s, 0 < P h s)
    (hP1 : ∀ h, ∑ s, P h s = 1)
    (hlev : ∀ n : IHist S, (levyAt e x0 f (ihl n) : ℝ) * u ≤ lbar)
    (hrow : ∀ n, row (itree S) (fun n => switchAt e x0 f (ihl n)) n ≤ k) :
    let E := grown N D Γ H w
    let W := onTree e x0 f P E.det u
    ∃ (m0 M v0 vt cT ch : ℝ) (z : Plan (IHist S)) (v : IHist S → ℝ) (a : I → IHist S → ℝ),
      0 < m0 ∧ 0 < v0 ∧ 0 < cT ∧
      VoteEqF W cT z v a ∧
      (∀ j n, ∑ s, W.P.β j * W.pr (ich n s) *
          (cN (houseM W cT) (rM W cT z v) (yM W cT z v) j (a j) (ich n s) ^ (-W.σ j)
            * rM W cT z v (ich n s))
        ≤ W.pr n * cN (houseM W cT) (rM W cT z v) (yM W cT z v) j (a j) n ^ (-W.σ j)) ∧
      (∀ j n, 0 < a j n → ∑ s, W.P.β j * W.pr (ich n s) *
          (cN (houseM W cT) (rM W cT z v) (yM W cT z v) j (a j) (ich n s) ^ (-W.σ j)
            * rM W cT z v (ich n s))
        = W.pr n * cN (houseM W cT) (rM W cT z v) (yM W cT z v) j (a j) n ^ (-W.σ j)) ∧
      (∀ n, m0 * (Γ * H) ^ n.1 ≤ levZ E z n 0 ∧ levZ E z n 0 ≤ M * (Γ * H) ^ n.1) ∧
      (∀ n, v0 * (Γ * H) ^ n.1 ≤ valOutL E v n ∧ valOutL E v n ≤ vt * (Γ * H) ^ n.1) ∧
      (∀ n, cT * (Γ * H) ^ n.1 ≤ levZ E z n 1 ∧ levZ E z n 1 ≤ ch * (Γ * H) ^ n.1) ∧
      ∀ (L : Type) (Q : People S I L), PeopleOK Q → ∀ n,
        FlagshipNode N Q E W cT z v a n := by
  set E := grown N D Γ H w
  set W := onTree e x0 f P E.det u
  have bN : VoteBase E.D lbar := CoreSectors.net_base r hl b hc hw
  have bDet : VoteBase W.toVData lbar := det_base hok bN
  have hWO : InfOK W lbar k := onTree_ok hu hP hP1 hlev hrow
  have hj' : ∀ j, 0 < W.ℓ j ∨ W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1 :=
    fun j => (hj j).imp id fun hi => (idle_owner_cond hok bN.δ_lt_one j).trans_lt hi
  obtain ⟨m0, M, v0, vt, cT, ch, z, v, a, hm0, hv0, hcT, hEq, hband, hbandV, hcap, hfull, hzB⟩ :=
    claims_market bDet hWO hj'
  have hG : 0 < E.G := Grow.G_pos hok
  have hGt : ∀ t, 0 < E.G ^ t := pow_G_pos hok
  have hkN : ∀ n, 0 < kN (W.full cT) plain z n := fun n => by
    unfold kN
    rcases (W.full cT).tr.par n with _ | p
    · exact bDet.reg.K0_pos
    · exact hm0.trans_le (hband p).1
  have hcapN : ∀ n, 0 < cap (W.full cT) z n := fun n => cap_pos hfull hzB n
  have hz_pos : ∀ n, 0 < z n 0 := fun n => hm0.trans_le (hband n).1
  obtain ⟨a1, _, _, s1, s2, s3⟩ := CoreSectors.parts r hl
  refine ⟨m0, M, v0, vt, cT, ch, z, v, a, hm0, hv0, hcT, hEq,
    fun j n => save_le hEq.toAllocF bDet.σ_gt_one bDet.reg.β_pos j n,
    fun j n hajn => save_eq hEq.toAllocF bDet.σ_gt_one bDet.reg.β_pos hajn,
    fun n => ?_, fun n => ?_, fun n => ?_, fun L Q hQ n => ?_⟩
  · have hs := (hGt n.1).le
    show m0 * E.G ^ n.1 ≤ E.G ^ n.1 * z n 0 ∧ E.G ^ n.1 * z n 0 ≤ M * E.G ^ n.1
    rw [mul_comm m0, mul_comm M]
    exact ⟨mul_le_mul_of_nonneg_left (hband n).1 hs, mul_le_mul_of_nonneg_left (hband n).2 hs⟩
  · have hs := (hGt n.1).le
    show v0 * E.G ^ n.1 ≤ E.G ^ n.1 * v n ∧ E.G ^ n.1 * v n ≤ vt * E.G ^ n.1
    rw [mul_comm v0, mul_comm vt]
    exact ⟨mul_le_mul_of_nonneg_left (hbandV n).1 hs, mul_le_mul_of_nonneg_left (hbandV n).2 hs⟩
  · have hs := (hGt n.1).le
    show cT * E.G ^ n.1 ≤ E.G ^ n.1 * z n 1 ∧ E.G ^ n.1 * z n 1 ≤ ch * E.G ^ n.1
    rw [mul_comm cT, mul_comm ch]
    exact ⟨mul_le_mul_of_nonneg_left (hcap n).1 hs, mul_le_mul_of_nonneg_left (hcap n).2 hs⟩
  · have hKL : 0 < KL E (levZ E z) n := by
      rw [KL_eq hok (W := W) rfl (c := cT)]
      exact mul_pos (hGt n.1) (div_pos (hkN n) hG)
    have hCL : 0 < CL E (levZ E z) n := by
      rw [CL_eq hok (W := W) rfl (c := cT)]
      exact mul_pos (hGt n.1) (div_pos (hcapN n) hG)
    have hPt := atL_reg bN.reg (hGt n.1)
    have hL : 0 < labL E n := hPt.Lbar_pos
    have hu_use : 0 < UL E (levZ E z) n := lt_min (computeAt_pos hPt hKL) hCL
    have hA_eq : E.D.P.A = lvl N := rfl
    have hα_eq : E.D.P.α = sα N := rfl
    have hγ_eq : E.D.P.γ = sγ N := rfl
    have hω_eq : 1 - E.D.P.α - E.D.P.γ = sω N := by
      rw [hα_eq, hγ_eq]
      linarith [CoreSectors.shares_one r]
    have hYm : YL E (levZ E z) n =
        make (lvl N) (sα N) (sω N) (sγ N) (KL E (levZ E z) n) (labL E n) (UL E (levZ E z) n) := by
      refine (out_make hPt hCL hKL).trans ?_
      show make E.D.P.A E.D.P.α (1 - E.D.P.α - E.D.P.γ) E.D.P.γ _ (labL E n) _ = _
      rw [hω_eq, hA_eq, hα_eq, hγ_eq]; rfl
    have hfin : final N.θ (toFinal N (KL E (levZ E z) n) (labL E n) (UL E (levZ E z) n))
        = YL E (levZ E z) n := by
      rw [CoreSectors.final_gross r hl hKL hL hu_use, hYm]
    have hYL_pos : 0 < YL E (levZ E z) n := by
      rw [YL_eq hok bN.reg rfl hkN hcapN]
      exact mul_pos (hGt n.1) (bDet.mreg.Y_pos (hcapN n) (hkN n))
    have hpc : chipL E (levZ E z) n = sγ N * YL E (levZ E z) n / UL E (levZ E z) n := by
      have hrn : RL E (levZ E z) n = E.D.P.γ * YL E (levZ E z) n - uc E.D.P * UL E (levZ E z) n := rfl
      unfold chipL
      rw [hrn, hγ_eq, eq_div_iff hu_use.ne', add_mul, div_mul_cancel₀ _ hu_use.ne']; ring
    obtain ⟨hsec_built, hsum_built⟩ := newCapL_eq_built r hl hok (W := W) rfl cT z n
    obtain ⟨hbuilt_nn, hp_pos, htobin, hshut⟩ :=
      price_ruleF hEq.toAllocF hm0 hv0 (fun m => (hband m).1) (fun m => (hbandV m).1) n
    have hp_eq : claimPriceL E z v n = CoreClaimsBand.price z v n := claimPriceL_eq hok z v n
    refine
      { stocks := ⟨fun g => mul_pos (a1 g) hKL, by unfold stockL; rw [← sum_mul, s1, one_mul]⟩
        roll := fun k' hk' g => ?_
        irreversible := fun g => by
          rw [hsec_built g]
          exact mul_nonneg (a1 g).le (mul_nonneg (hGt n.1).le hbuilt_nn)
        price_pos := by rw [hp_eq]; exact hp_pos
        tobin_open := fun hopen => by
          rw [hp_eq]
          obtain ⟨hle1, hlt1⟩ := htobin hopen
          refine ⟨hle1, fun hlt g => ?_⟩
          rw [hsec_built g, hlt1 hlt, mul_zero, mul_zero]
        shut_no_build := fun h0 g => by
          rw [hsec_built g, hshut h0, mul_zero, mul_zero]
        equity_owned := fun g => ?_
        living_solvent := fun h hh =>
          ⟨mul_pos (hQ.pos n h hh) (mul_pos (hGt n.1) (hEq.pos _ n)),
           fun g => mul_nonneg (a1 g).le (mul_nonneg (hQ.pos n h hh).le
             (mul_nonneg (hGt n.1).le (hEq.limits _ n).1))⟩
        labor := ?_
        makes := fun g => CoreSectors.gross_made r hl hKL hL hu_use g
        factors := ⟨by rw [← sum_mul, s2, one_mul], by rw [← sum_mul, s3, one_mul]⟩
        goods := fun g => CoreSectors.gross_used r hl _ _ _ g
        output := hfin
        firms := fun g k' l x y hk' hl' hx' hy => by
          rw [hω_eq, hα_eq, hpc]
          exact (CoreSectors.no_sector_profit r hl hYL_pos hKL hL hu_use g).1 k' l x y hk' hl' hx' hy
        uses := ?_ }
    · have e : KL E (levZ E z) k' = levZ E z n 0 := by unfold KL; rw [hk']
      unfold newCapL stockL; rw [e]; ring
    · unfold carriesValP
      rw [← mul_sum, CoreFamilies.parts_sum hQ n fun j => E.G ^ n.1 * a j n,
        ← mul_sum, ← hEq.clear n, hp_eq]
      unfold CoreClaimsBand.price
      have : (z n 0) ≠ 0 := (hz_pos n).ne'
      have : E.G ^ n.1 ≠ 0 := (hGt n.1).ne'
      show pK N g * (E.G ^ n.1 * v n) = v n / z n 0 * (pK N g * (E.G ^ n.1 * z n 0))
      field_simp
    · have := CoreFamilies.parts_sum hQ n E.D.ℓ
      rw [bN.ℓ_sum] at this
      rw [← this]
      exact sum_congr rfl fun p _ => mul_comm _ _
    · have hgF := goodsF hEq.toAllocF hfull hzB hm0 hv0
        (fun m => (hband m).1) (fun m => (hbandV m).1) n
      have hwork0 : ∑ j, W.work j (cap (W.full cT) z n) (kN (W.full cT) plain z n) = 0 := by
        refine sum_eq_zero fun j _ => ?_
        have hwork : W.work = E.D.work := by
          simp [W, onTree, Grow.det]
        rw [hwork]
        exact hok.work j (cap (W.full cT) z n) (kN (W.full cT) plain z n)
      rw [hwork0, add_zero] at hgF
      have heat : ∑ h ∈ Q.alive n, eatsM_P Q E W cT z v a n h
          = E.G ^ n.1 * ∑ j, cN (houseM W cT) (rM W cT z v) (yM W cT z v) j (a j) n := by
        unfold eatsM_P
        calc ∑ h ∈ Q.alive n, Q.part h n *
              (E.G ^ n.1 * cN (houseM W cT) (rM W cT z v) (yM W cT z v) (Q.fam h) (a (Q.fam h)) n)
            = ∑ j, E.G ^ n.1 * cN (houseM W cT) (rM W cT z v) (yM W cT z v) j (a j) n :=
                CoreFamilies.parts_sum hQ n (fun j =>
                  E.G ^ n.1 * cN (houseM W cT) (rM W cT z v) (yM W cT z v) j (a j) n)
          _ = E.G ^ n.1 * ∑ j, cN (houseM W cT) (rM W cT z v) (yM W cT z v) j (a j) n := by
                rw [Finset.mul_sum]
      have huc : W.prod.uc = uc E.D.P / E.G := by
        show (E.det).prod.uc = _; exact uc_det
      have hsp : spL E cT (levZ E z) n (levZ E z n 3)
          = E.G ^ n.1 * iN (W.full cT) plain z n := by
        show spL E cT (levZ E z) n (z n 3) = E.G ^ n.1 * spN (W.full cT) plain z n (z n 3)
        exact spL_eq hok bN.reg rfl hkN hcapN hz_pos n (z n 3)
      rw [heat, hsum_built, hsp, YL_eq hok bN.reg rfl hkN hcapN, UL_eq hok bN.reg rfl hkN]
      have hmul := congrArg (fun x => E.G ^ n.1 * x) hgF
      rw [huc] at hmul
      have : E.G ≠ 0 := hG.ne'
      linear_combination hmul

/-! ## 3. Sharpness NEGATIVEs and Calibrated Yearly Flagship Witness -/

/-- **Above a threshold initial capital, no flagship equilibrium can maintain unit claim price `claimPriceL = 1` at every node (NEGATIVE).**
Demonstrates mathematically why joining `CoreClaimsForever` strictly generalizes `CoreOneEconomy` (which imposed `q = 1` everywhere through reversible capital). -/
theorem flagship_price_one_impossible_NEGATIVE [Nonempty G] [Fintype S] [Nonempty S] [DecidableEq J]
    {N : Net G} (r : NetReg N) (hl : ∀ g, 0 < lam N g)
    {D : VData I κ J} {lbar : ℝ} (b : VoteBase D lbar)
    (hc : D.thi * lbar < sα N) (hw : (1 - D.tlo) * lbar < sω N)
    {Γ H : ℝ} {w : I → ℝ} (hok : GrowOK (grown N D Γ H w))
    {j0 : I} (hx0 : 0 < D.x0 j0)
    (hbs : D.P.β j0 * (1 - D.P.δ) ^ (1 - D.σ j0) * (w j0 * H ^ (D.σ j0 - 1)) < 1) :
    let E := grown N D Γ H w
    ∃ Kbar : ℝ, ∀ (W : VInf S I κ J) (m0 M v0 vt c ch : ℝ) (k : ℕ)
      (z : Plan (IHist S)) (v : IHist S → ℝ) (a : I → IHist S → ℝ),
      W.prod = E.det.prod → W.P.δ = E.det.P.δ →
      W.P.β j0 = E.det.P.β j0 → W.σ j0 = E.det.σ j0 →
      D.x0 j0 ≤ W.x0 j0 → Kbar ≤ W.P.K0 →
      Stands W lbar k m0 M v0 vt c ch z v a →
      ¬ ∀ n, claimPriceL E z v n = 1 := by
  dsimp only
  set E := grown N D Γ H w
  have bN : VoteBase E.D lbar := CoreSectors.net_base r hl b hc hw
  have bDet : VoteBase E.det lbar := det_base hok bN
  have hbs_det : E.det.P.β j0 * (1 - E.det.P.δ) ^ (1 - E.det.σ j0) < 1 :=
    (idle_owner_cond hok bN.δ_lt_one j0).trans_lt hbs
  obtain ⟨Kbar, hKbar⟩ := CoreClaimsPrice.price_one_NEGATIVE (S := S) (I := I) (κ := κ) (J := J)
    bDet.top (bDet.reg.β_pos j0) (bDet.σ_gt_one j0) bDet.δ_lt_one hx0 hbs_det
  refine ⟨Kbar, fun W m0 M v0 vt c ch k z v a e1 e2 e3 e4 hxj hK hSt hone => ?_⟩
  refine hKbar W lbar m0 M v0 vt c ch k z v a j0 e1 e2 e3 e4 hxj hK hSt fun n => ?_
  rw [← claimPriceL_eq hok z v n]
  exact hone n

/-- **If a family with positive outgoing equity value dies out without living heirs, living people's equity holdings fall strictly short of sector equity capitalization in every sector (NEGATIVE).** -/
theorem flagship_extinct_family_orphans_equity_NEGATIVE [Fintype S] [Nonempty G]
    {L : Type*} {N : Net G} (r : NetReg N) (hl : ∀ g, 0 < lam N g)
    {Q : People S I L} {E : Grow I κ J} (hok : GrowOK E)
    {W : VInf S I κ J} {c : ℝ} {z : Plan (IHist S)} {v : IHist S → ℝ} {a : I → IHist S → ℝ}
    (hEq : VoteEqF W c z v a) (hz : ∀ m, 0 < z m 0)
    {n : IHist S} {j0 : I}
    (hother : ∀ i, i ≠ j0 → ∑ h ∈ Q.kin i n, Q.part h n = 1)
    (hextinct : Q.kin j0 n = ∅)
    (ha_nn : ∀ i, 0 ≤ a i n) (ha_pos : 0 < a j0 n) (g : G) :
    ∑ h ∈ Q.alive n, carriesValP N Q E a n g h
      < claimPriceL E z v n * (pK N g * levZ E z n 0) := by
  have hpK := (CoreSectors.parts r hl).1 g
  have hGt := pow_G_pos hok n.1
  unfold carriesValP
  rw [← mul_sum, CoreFamilies.kin_sum, claimPriceL_eq hok z v n]
  unfold CoreClaimsBand.price
  have hval : v n / z n 0 * (pK N g * levZ E z n 0) = pK N g * (E.G ^ n.1 * ∑ i, a i n) := by
    have hclear := hEq.clear n
    have hz0 : z n 0 ≠ 0 := (hz n).ne'
    show v n / z n 0 * (pK N g * (E.G ^ n.1 * z n 0)) = pK N g * (E.G ^ n.1 * ∑ i, a i n)
    rw [hclear]
    field_simp
  rw [hval]
  refine mul_lt_mul_of_pos_left ?_ hpK
  rw [mul_sum]
  refine sum_lt_sum (fun i _ => ?_) ⟨j0, mem_univ j0, ?_⟩
  · have heq : ∀ h ∈ Q.kin i n, Q.part h n * (E.G ^ n.1 * a (Q.fam h) n)
        = Q.part h n * (E.G ^ n.1 * a i n) := fun h hh => by
      rw [(mem_filter.1 hh).2]
    rw [sum_congr rfl heq, ← sum_mul]
    by_cases hi : i = j0
    · subst hi; rw [hextinct, sum_empty, zero_mul]
      exact mul_nonneg hGt.le (ha_nn i)
    · rw [hother i hi, one_mul]
  · rw [hextinct, sum_empty]
    exact mul_pos hGt ha_pos

end FlagshipTheorem

/-! ## 4. Calibrated Yearly Multi-Sector Growing Secondary-Equity Flagship Witness -/

section Witness

open CompleteLoopVoteTight CompleteLoopTreeRangeWitness CoreSectors CompleteLoopVoteTreeWitness CompleteLoopRepairLedger

/-- **Calibrated yearly flagship witness (PROVED).**
Two unlike input-output sectors (`twoN`), `8%` annual capital wear, `2%` annual skill growth (`51 / 50`), two families with `3 / 4` and `1 / 4` initial claims, 80-year overlapping generations (`CoreFamilies.yearly Bool (Fin 2) 80`), and annual `1 / 4` budget-cut shocks (`shock`, `cutP`) whose first cut shuts primary financing (`¬ FinancingOpen ... [true]`). At one infinite-horizon equilibrium tuple `(cT, z, v, a)`, secondary equity claims trade at strictly positive endogenous prices `claimPriceL > 0` across every shock history (including when primary financing is shut), physical capital is never disinvested in either sector, living individuals own 100% of every sector's equity capitalization, and both physical capital and equity market capitalization grow past every bound. -/
theorem unified_flagship_witness :
    let E := grown twoN ownD (51 / 50) 1 (fun _ => 1)
    let W := onTree shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP E.det (1 / 10000)
    ∃ (m0 v0 cT : ℝ) (z : Plan (IHist Bool)) (v : IHist Bool → ℝ) (a : Fin 2 → IHist Bool → ℝ),
      0 < m0 ∧ 0 < v0 ∧ 0 < cT ∧
      VoteEqF W cT z v a ∧
      (∀ n, FlagshipNode twoN (CoreFamilies.yearly Bool (Fin 2) 80) E W cT z v a n) ∧
      (∀ X : ℝ, ∃ T, ∀ n : IHist Bool, T ≤ n.1 → X < levZ E z n 0) ∧
      (∀ X : ℝ, ∃ T, ∀ n : IHist Bool, T ≤ n.1 → X < valOutL E v n) ∧
      ¬ FinancingOpen (stateAt shock canonicalInstitutionalState
          (tightRule canonicalInstitutionalState) [true]) := by
  have hv := canonical_institutional_viability
  have hP : ∀ (h : List Bool) (s : Bool), 0 < cutP h s := fun _ s => by cases s <;> norm_num [cutP]
  obtain ⟨p1, p2, -⟩ := twoN_parts
  obtain ⟨m0, _M, v0, _vt, cT, _ch, z, v, a, hm0, hv0, hcT, hEq, _, _, hbandK, hbandV, _, hnode⟩ :=
    unified_flagship_economy (S := Bool) (e := shock)
      (x0 := canonicalInstitutionalState) (P := cutP) (u := 1 / 10000)
      (f := tightRule canonicalInstitutionalState) (k := 1)
      twoN_reg twoN_pos ownD_base
      (by rw [p1]; norm_num [ownD, yearD])
      (by rw [p2]; norm_num [ownD, yearD])
      CoreOneEconomy.grown_ok
      (fun _ => Or.inl (by show (0 : ℝ) < 1 / 2; norm_num))
      (by norm_num) hv hP (fun _ => by norm_num [cutP])
      (fun n => by
        have h1 : levyAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState)
            (ihl n) ≤ 200 := by
          show (if _ then 2 * 100 else 100) ≤ 200
          split_ifs <;> norm_num
        have h2 : (levyAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState)
            (ihl n) : ℝ) ≤ 200 := by exact_mod_cast h1
        linarith)
      (raise_row_inf hP hv fun h s _ hc => ((tight_stock hv canonical_tight.1
        (fun s => by cases s <;> decide) h).2.2.2 s).2 hc)
  set E := grown twoN ownD (51 / 50) 1 (fun _ => 1)
  have hG1 : 1 < E.G := by
    show (1 : ℝ) < (51 / 50 : ℝ) * 1
    norm_num
  have hpassV : ∀ X : ℝ, ∃ T, ∀ n : IHist Bool, T ≤ n.1 → X < valOutL E v n := by
    intro X
    obtain ⟨T, hT⟩ := pow_unbounded_of_one_lt (X / v0) hG1
    refine ⟨T, fun n hn => ?_⟩
    have h1 := pow_le_pow_right₀ hG1.le hn
    have h2 := (div_lt_iff₀ hv0).1 (hT.trans_le h1)
    have h3 : v0 * E.G ^ n.1 ≤ valOutL E v n := (hbandV n).1
    linarith
  exact ⟨m0, v0, cT, z, v, a, hm0, hv0, hcT, hEq,
    hnode _ _ (CoreFamilies.yearly_ok (by norm_num)),
    capital_passes (E := E) hG1 hm0 (fun n => (hbandK n).1),
    hpassV, first_cut_inf⟩

end Witness

end CoreUnifiedFlagship

#print axioms CoreUnifiedFlagship.valOutL
#print axioms CoreUnifiedFlagship.claimPriceL
#print axioms CoreUnifiedFlagship.carriesValP
#print axioms CoreUnifiedFlagship.eatsM_P
#print axioms CoreUnifiedFlagship.claimPriceL_eq
#print axioms CoreUnifiedFlagship.newCapL_eq_built
#print axioms CoreUnifiedFlagship.unified_flagship_economy
#print axioms CoreUnifiedFlagship.flagship_price_one_impossible_NEGATIVE
#print axioms CoreUnifiedFlagship.flagship_extinct_family_orphans_equity_NEGATIVE
#print axioms CoreUnifiedFlagship.unified_flagship_witness
