/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreWear
import CoreByPlace

/-!
# A shock that damages one stock, and who pays for it

**Status: PROVED.**

In `CoreSectors` and `CoreWear` a stock of capital wears by rules that are known a date
ahead. Here a shock may damage one stock and leave the others whole. The damage to each
stock may be different after every history, and people know its chances.

The damage is mended out of the same date's output, and what that costs is levied beside the
institution's levy. So everybody who holds claims shares the loss, and the vote on the
split says how much of it falls on work. Where a ballot leaves only one split, all of it
falls on claims.

## Results

- `hit_node` (**PROVED**): at every node of the core each stock loses its own damage and is
  mended. The damage is paid in full by named people, and the mending is a named use of
  output.
- `hit_loop` (**PROVED**): the complete loop with no last date and all of this at every node.
  One bound comes first, and damage below it never destroys more than the stock.
- `owners_bear` (**PROVED**): where the split is one, each household pays by its claims and
  work pays nothing.
- `hit_witness` (**PROVED**): yearly numbers, two sectors. A cut damages the second stock and not
  the first, and claims pay for it by the rule there: the ballot at such a node allows no
  other split, so nothing was decided by the vote.

## NEGATIVE

- `alone_NEGATIVE`: let the holders of a damaged stock pay for it alone. When a shock hits
  two stocks unlike, for their size, claims on them no longer return the same. The core
  has one return for all claims, so it can't say what people would then hold.

## Limits

- **Inside the proof the damage works as an extra levy that follows the shock.** In
  `HitNode.roll` and `HitNode.roll_claim` the damage and the mending cancel, so they name the
  flows and do not derive them.
- **Damage comes after production.** The hit stock still yields in full at that date, and
  nothing is missing at the next, because it is mended. A stock that yields less while it is
  damaged is not here.
- **The damage is a part of the date's output**, `x n g`, and not a part of the stock. Damage and the
  institution's levy together stay within the core's bound on levies, so a disaster that
  destroys most of a stock is not here.
- Damage is always mended at once, also at a node with financing closed. A stock that is lost
  and not rebuilt is **OPEN**. It needs wear that differs by node inside the core.
- Everybody holds the stocks in the same parts. Whoever wants to hold only one stock, and
  bear its shocks alone for a better price, is not here. That needs a price for claims
  on one stock against another. `CorePartPrices` has it for people alike in proportion, where nobody
  trades in the end. For people who differ it is **OPEN**.
- One vote sets the split of the institution's levy and of the damage together.
- Wear with age is one rate for all stocks, as in `CoreSectors`.
-/

namespace CoreHits

open Finset CoreSectors CoreByPlace
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk
  CompleteLoopRepairTree CompleteLoopRepairLedger CompleteLoopRepairInfinite CompleteLoopNodeRange
  CompleteLoopVoteTreeHouse CompleteLoopVoteTree CompleteLoopVoteTreeRange CompleteLoopVoteTight
  CompleteLoopVoteNode CompleteLoopVoteTreeChain CompleteLoopVoteTreeCut CompleteLoopVoteTreeJoin
  CompleteLoopVoteMarket CrraGeneralSigma CoreJointTuple
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par)
open VotingRulesOnMenu (VotingRule)

variable {G : Type*} [Fintype G] [DecidableEq G]

section Node

variable {Nd I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
variable (N : Net G) (V : VTree Nd I κ J) (z : Plan Nd) (a : I → Nd → ℝ) (x : G → ℝ) (L : ℝ)

/-- **What a shock destroys of the stock of sector `g`**, in units of the final good: the
part `x g` of output's worth. -/
noncomputable def loss (n : Nd) (g : G) : ℝ := x g * yN V plain z n

/-- What household `j` pays to mend the damage: by its share of claims for the part put on
claims, and by its labour for the rest. -/
noncomputable def pays (n : Nd) (j : I) : ℝ :=
  (xN V plain z a n j * z n 2 + V.lab j n * (1 - z n 2)) * ∑ g, loss V z x n g

/-- **A node where a shock damages the stocks unlike.** `x` is the damage and `L` the levy
for the institution. -/
structure HitNode (n : Nd) : Prop where
  /-- the sectors, their stocks, goods, prices and owners -/
  sectors : SectorNode N V z a n
  /-- damage is never below zero -/
  damage : ∀ g, 0 ≤ loss V z x n g
  /-- each stock at the next date is the old one, less its wear and its own damage, and what is
  put into it: the mending and the new capital -/
  roll : ∀ k, V.tr.par k = some n → ∀ g, stock N V z k g
    = stock N V z n g - V.P.δ * stock N V z n g - loss V z x n g
      + (loss V z x n g + newCap N V z n g)
  /-- the same for each holder of a stock, by share -/
  roll_claim : ∀ k, V.tr.par k = some n → ∀ g j, claim N V a k g j
    = claim N V a n g j - V.P.δ * claim N V a n g j
      - loss V z x n g * (claim N V a n g j / stock N V z n g)
      + (loss V z x n g * (claim N V a n g j / stock N V z n g) + newClaim N V a n g j)
  /-- the damage is paid in full, by named people -/
  paid : (∀ j, 0 ≤ pays V z a x n j) ∧ ∑ j, pays V z a x n j = ∑ g, loss V z x n g
  /-- what a household owes is its part of the levy for the institution and its part of
  the damage -/
  dues : ∀ j, owes V z a n j
    = xN V plain z a n j * (z n 2 * (L * yN V plain z n))
      + V.lab j n * ((1 - z n 2) * (L * yN V plain z n)) + pays V z a x n j
  /-- output is used up by named uses, and the mending is one of them -/
  uses : ∑ j, eats V z a j n + (∑ g, newCap N V z n g) + (∑ g, loss V z x n g)
      + iN V plain z n + L * yN V plain z n + V.prod.uc * used V z n = yN V plain z n
  /-- a claim on the damaged stock returns what a claim on any other does -/
  returns : ∀ g, retS N V z n g = (nums V plain z).1 n

variable {N V z a x L}

/-- **Damage to one stock at a node of the core (PROVED).** -/
theorem hit_node [Nonempty G] [DecidableEq J] {lbar : ℝ} (r : NetReg N) (hl : ∀ g, 0 < lam N g)
    (b : VoteBase V.toVData lbar) (hprod : V.prod = fixedL V.P) (hA : V.P.A = lvl N)
    (hα : V.P.α = sα N) (hγ : V.P.γ = sγ N) {n : Nd} (h : NodeLinks V z a n)
    (hlim : ∀ j, Limits (frame V fun j => crraUtility (V.σ j)) j (a j))
    (hz : z n 2 ∈ Set.Icc (V.lo n) (V.hi n)) (hx : ∀ g, 0 ≤ x g)
    (hL : V.lam n = L + ∑ g, x g) : HitNode N V z a x L n := by
  have hs : SectorNode N V z a n := sector_node r hl b hprod hA hα hγ h hlim
  have hK := h.owned.1
  have hY : 0 < yN V plain z n := b.mreg.Y_pos h.room hK
  have hsum : ∑ g, loss V z x n g = (∑ g, x g) * yN V plain z n := by
    unfold loss; rw [sum_mul]
  have hl0 : ∀ g, 0 ≤ loss V z x n g := fun g => mul_nonneg (hx g) hY.le
  have hS0 : 0 ≤ ∑ g, loss V z x n g := sum_nonneg fun g _ => hl0 g
  have hτ := V.wide hz
  have hx1 : ∑ j, xN V plain z a n j = 1 := by
    unfold xN; rw [← sum_div, h.owned.2, div_self hK.ne']
  have hx0 : ∀ j, 0 ≤ xN V plain z a n j := fun j => by
    refine div_nonneg ?_ hK.le
    unfold ain
    rcases (frame V fun j => crraUtility (V.σ j)).tr.par n with _ | m
    · exact mul_nonneg (b.x0_nonneg j) b.reg.K0_pos.le
    · exact (hlim j m).1
  have hlab : ∀ j, 0 ≤ V.lab j n := fun j =>
    (mul_nonneg V.keep.lq_pos.le (b.ℓ_nonneg j)).trans (V.keep.lab_low j n)
  refine ⟨hs, hl0, fun k hk g => ?_, fun k hk g j => ?_, ⟨fun j => ?_, ?_⟩, fun j => ?_, ?_,
    hs.returns⟩
  · rw [hs.roll k hk g]; ring
  · rw [hs.roll_claim k hk g j]; ring
  · exact mul_nonneg (add_nonneg (mul_nonneg (hx0 j) (b.tlo_nonneg.trans hτ.1))
      (mul_nonneg (hlab j) (sub_nonneg.2 (hτ.2.trans b.thi_le_one)))) hS0
  · unfold pays
    rw [← sum_mul, sum_add_distrib, ← sum_mul, ← sum_mul, hx1, V.keep.lab_sum b.ℓ_sum n]; ring
  · unfold owes pays
    rw [hsum, hL]; ring
  · have h1 := hs.uses
    rw [hL, add_mul, ← hsum] at h1
    linarith

omit [DecidableEq G] in
/-- **Claims pay for all of it when the ballot says so (PROVED).** At a node where the
ballot leaves only the split one, work pays nothing for the damage. Each household pays
by its claims. -/
theorem owners_bear {n : Nd} (h1 : z n 2 = 1) (j : I) :
    pays V z a x n j = xN V plain z a n j * ∑ g, loss V z x n g := by
  unfold pays; rw [h1]; ring

/-- What a claim on stock `g` would return if its holders alone paid for its damage. -/
noncomputable def retAlone (N : Net G) (V : VTree Nd I κ J) (z : Plan Nd) (x : G → ℝ) (n : Nd)
    (g : G) : ℝ :=
  retS N V z n g + pK N g * (z n 2 * ∑ i, loss V z x n i) / stock N V z n g
    - loss V z x n g / stock N V z n g

/-- **NEGATIVE: holders of the damaged stock alone (PROVED).** Let each stock's holders pay
for that stock's damage, and nobody else. If the shock hits two stocks unlike, for their
size, a claim on one no longer returns what a claim on the other does. So the core's one
return for all claims is lost, and with it the reason to hold the stocks in fixed
parts. -/
theorem alone_NEGATIVE [Nonempty G] {lbar : ℝ} (r : NetReg N) (hl : ∀ g, 0 < lam N g)
    (b : VoteBase V.toVData lbar) {n : Nd} (h : NodeLinks V z a n) (hn : HitNode N V z a x L n)
    {g g' : G} (hne : x g / pK N g ≠ x g' / pK N g') :
    retAlone N V z x n g ≠ retAlone N V z x n g' := by
  have hK := h.owned.1
  have hY : 0 < yN V plain z n := b.mreg.Y_pos h.room hK
  have hp := (parts r hl).1
  have key : ∀ i, retAlone N V z x n i = (nums V plain z).1 n
      + z n 2 * (∑ i, loss V z x n i) / kN V plain z n
      - x i / pK N i * (yN V plain z n / kN V plain z n) := fun i => by
    unfold retAlone
    rw [hn.returns i, show stock N V z n i = pK N i * kN V plain z n from rfl,
      show loss V z x n i = x i * yN V plain z n from rfl]
    have := (hp i).ne'
    have := hK.ne'
    field_simp
  rw [key, key]
  intro e
  refine hne (mul_right_cancel₀ (div_pos hY hK).ne' ?_)
  linarith

end Node

/-! ## No last date -/

section Loop

universe u

variable {S : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  [DecidableEq J] [Fintype S] {e : S → Disturbance} {x0 : InstitutionalState} {f : LevyRule S}
  {P : List S → S → ℝ} {D : VData I κ J} {u lbar : ℝ} {k : ℕ} {lq : ℝ} {lab : I → IHist S → ℝ}
  {lo hi : IHist S → ℝ} {rl : IHist S → VotingRule I}

/-- **The core where shocks damage stocks.** `x n g` is the damage to stock `g` at node `n`.
What is levied at a node pays for the institution and for the mending. -/
noncomputable def hitOn (e : S → Disturbance) (x0 : InstitutionalState) (f : LevyRule S)
    (P : List S → S → ℝ) (D : VData I κ J) (u : ℝ) (x : IHist S → G → ℝ)
    (hN : NodeData D.ℓ D.tlo D.thi D.rule (itree S) (fun n => switchAt e x0 f (ihl n)) lq lab lo
      hi rl) : VInf S I κ J :=
  { placed e x0 f P D u hN with lam := fun n => levyAt e x0 f (ihl n) * u + ∑ g, x n g }

/-- **Everything the loop says at every node, with damage to the stocks.** -/
structure HitLoop (N : Net G) (e : S → Disturbance) (x0 : InstitutionalState) (f : LevyRule S)
    (P : List S → S → ℝ) (u : ℝ) (x : IHist S → G → ℝ) (W : VInf S I κ J) (c : ℝ)
    (z : Plan (IHist S)) (a : I → IHist S → ℝ) : Prop where
  votes : W.VoteEq c z a
  chain : ∀ n, NodeChain (itree S) ihl e x0 f P (W.full c) z a n
  hits : ∀ n, HitNode N (W.full c) z a (x n) (levyAt e x0 f (ihl n) * u) n
  /-- settlement between a node and the next: the levy of the institution is spent, kept or
  lost by name, and the mending is paid beside it -/
  settle : ∀ m n, ipar n = some m → ∃ s, ihl n = s :: ihl m ∧
    ∑ j, eats (W.full c) z a j m + z m 0 + iN (W.full c) plain z m
        + (W.full c).prod.uc * min ((W.full c).prod.D (kN (W.full c) plain z m)) (cap (W.full c) z m)
        + ∑ g, loss (W.full c) z (x m) m g
        + paidAdmin (stateAt e x0 f (ihl m)) (levyAt e x0 f (ihl m)) (e s)
          * (u * yN (W.full c) plain z m)
        + (stateAt e x0 f (ihl n)).budget * (u * yN (W.full c) plain z m)
        + cutLoss (stateAt e x0 f (ihl m)) (e s) * (u * yN (W.full c) plain z m)
      = yN (W.full c) plain z m + (1 - (W.full c).P.δ) * kN (W.full c) plain z m
        + (stateAt e x0 f (ihl m)).budget * (u * yN (W.full c) plain z m)

/-- **The complete loop when a shock may damage one stock and not another (PROVED).** Take a
network of sectors, and at each node any damage `x n g` to each stock that together with
the institution's levy stays within the core's bound on levies. The damage may follow
what has happened, and people know its chances. There is a vote equilibrium with no last
date. At every node each stock loses its own damage and is mended, the damage is paid in full by
named people, by the split that is voted there within that node's ballot, and output is
used up by named uses. One band for capital and one bound `s` serve every pattern of damage.
The part `s` of output is never worth more than any one stock, so damage of at most `s` never
destroys more than the stock that is there. -/
theorem hit_loop [Nonempty G] [DecidableEq S] [Nonempty S] [Nonempty I] {N : Net G}
    (r : NetReg N) (hl : ∀ g, 0 < lam N g) (b : VoteBase D lbar) (hc : D.thi * lbar < sα N)
    (hw : (1 - D.tlo) * lbar < sω N)
    (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1) (hu : 0 ≤ u)
    (hx0 : InstitutionalViability x0) (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hrow : ∀ n, row (itree S) (fun n => switchAt e x0 f (ihl n)) n ≤ k)
    (hN : NodeData (netD N D).ℓ (netD N D).tlo (netD N D).thi (netD N D).rule (itree S)
      (fun n => switchAt e x0 f (ihl n)) lq lab lo hi rl) :
    ∃ m0 M cT ch s : ℝ, 0 < m0 ∧ 0 < cT ∧ 0 < s ∧
      ∀ x : IHist S → G → ℝ, (∀ n g, 0 ≤ x n g) →
      (∀ n : IHist S, (levyAt e x0 f (ihl n) : ℝ) * u + ∑ g, x n g ≤ lbar) →
      ∃ (z : Plan (IHist S)) (a : I → IHist S → ℝ),
        HitLoop N e x0 f P u x (hitOn e x0 f P (netD N D) u x hN) cT z a ∧
        (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧
        ∀ n g, s * yN ((hitOn e x0 f P (netD N D) u x hN).full cT) plain z n
          ≤ stock N ((hitOn e x0 f P (netD N D) u x hN).full cT) z n g := by
  have hb := net_base r hl b hc hw
  obtain ⟨m0, M, c, cT, ch, B⟩ := CompleteLoopVoteTreeBounds.votes_consumption_floor.{u} hb k
  have h1 : 0 < m0 := B.1
  have hmK : m0 ≤ D.P.K0 := B.2.1
  have hKM : D.P.K0 ≤ M := B.2.2.1
  have h2 : 0 < cT := B.2.2.2.1.trans_le B.2.2.2.2.1
  have hT : 0 < (netD N D).prod.top M := (hb.mreg.Y_pos one_pos (h1.trans_le (hmK.trans hKM))).trans_le
    (hb.mreg.Y_le_top one_pos (h1.trans_le (hmK.trans hKM)))
  have hp := (parts r hl).1
  obtain ⟨s, hs, hsg⟩ : ∃ s : ℝ, 0 < s ∧ ∀ g, s ≤ pK N g * m0 / (netD N D).prod.top M :=
    ⟨univ.inf' univ_nonempty fun g => pK N g * m0 / (netD N D).prod.top M,
      (lt_inf'_iff _).2 fun g _ => div_pos (mul_pos (hp g) h1) hT,
      fun g => inf'_le _ (mem_univ g)⟩
  refine ⟨m0, M, cT, ch, s, h1, h2, hs, fun x hx hlev => ?_⟩
  have hs0 : ∀ n, 0 ≤ ∑ g, x n g := fun n => sum_nonneg fun g _ => hx n g
  have hok := onTree_ok (D := netD N D) (e := e) (x0 := x0) (f := f) (lbar := lbar) hu hP hP1
    (fun n => by linarith [hlev n, hs0 n]) hrow
  have ho : InfOK (hitOn e x0 f P (netD N D) u x hN) lbar k :=
    ⟨fun n => add_nonneg (hok.lam_nonneg n) (hs0 n), hlev, hok.open_or, hok.rows, hok.pr_pos,
      hok.pr_root, hok.pr_sum⟩
  obtain ⟨z, a, hv, hband, hcap, hfull, hzB⟩ :=
    vote_equilibrium_in_band (W := hitOn e x0 f P (netD N D) u x hN) hb ho hj B
  set V := (hitOn e x0 f P (netD N D) u x hN).full cT with hV
  have hK : ∀ n, 0 < kN V plain z n := fun n => by
    unfold kN
    rcases V.tr.par n with _ | p
    · exact hb.reg.K0_pos
    · exact h1.trans_le (hband p).1
  have hC : ∀ n, 0 < cap V z n := fun n => by
    unfold cap
    rcases V.tr.par n with _ | p
    · exact capTot_pos hb.reg
    · exact h2.trans_le (hcap p).1
  have hf : ∀ n, Inner V n → baseN V z n ≤ topN V plain z n := fun n hi => by
    have := base_le_top hfull hzB n
    rwa [topN_plain (V := V) (ψ := fun _ => m0) (M := M) (fun n _ => hband n) hi] at this
  have hkept : Kept V z a := ⟨hv.limits, hv.pos, hv.clear, hv.build, hv.split_mem, hv.share_mem⟩
  have hn : ∀ n, NodeLinks V z a n := node_links hb ho.lam_nonneg ho.lam_le hkept hK hC hf
  have hF : Follows (itree S) ihl P := infinite_follows hP
  have hlam : ∀ n, V.lam n = levyAt e x0 f (ihl n) * u + ∑ g, x n g := fun _ => rfl
  refine ⟨z, a, ⟨hv, fun n => ⟨hn n, event_on hF hx0 n,
    (instAt_iff hx0 _).symm, fun hc => ?_⟩, fun n => hit_node r hl hb rfl rfl rfl rfl (hn n)
      (fun j => hv.limits j) (hv.split_mem n) (hx n) (hlam n), fun m n hp => ?_⟩, hband, hcap, fun n g => ?_⟩
  · have h0 : V.kap n = 0 := ite_eq_right hc
    have h3 := fun j => (hv.limits j n).2 h0
    refine ⟨fun hv => hc ((viable_iff_open hx0 _).1 hv), h3, ?_⟩
    rw [hv.clear n, ← (hn n).owned.2, mul_sum]
    exact sum_le_sum fun j _ => h3 j
  · obtain ⟨s, hs, h3⟩ := levy_split (e := e) (x0 := x0) (f := f) hF (u * yN V plain z m) hp
    have h4 := (hn m).goods
    have h5 : ∑ g, loss V z (x m) m g = (∑ g, x m g) * yN V plain z m := by
      unfold loss; rw [sum_mul]
    rw [hlam, add_mul, mul_assoc] at h4
    refine ⟨s, hs, ?_⟩
    rw [h5]
    linarith
  · have hKn : m0 ≤ kN V plain z n ∧ kN V plain z n ≤ M := by
      unfold kN
      rcases V.tr.par n with _ | p
      · exact ⟨hmK, hKM⟩
      · exact hband p
    have h6 : yN V plain z n ≤ (netD N D).prod.top M :=
      (hb.mreg.Y_le_top (hC n) (hK n)).trans (hb.mreg.top_mono (hK n) hKn.2)
    have h7 := (le_div_iff₀ hT).1 (hsg g)
    calc s * yN V plain z n ≤ s * (netD N D).prod.top M := mul_le_mul_of_nonneg_left h6 hs.le
      _ ≤ pK N g * m0 := h7
      _ ≤ pK N g * kN V plain z n := mul_le_mul_of_nonneg_left hKn.1 (hp g).le

end Loop

/-! ## Witness -/

section Witness

open CompleteLoopTreeRangeWitness CompleteLoopVoteTreeWitness CompleteLoopCapitalRange

/-- After a cut the second stock loses the worth of the part `s` of output. The first stock is
never hit. -/
noncomputable def hitW (s : ℝ) (n : IHist Bool) (g : Fin 2) : ℝ :=
  if (ihl n).head? = some true ∧ g = 1 then s else 0

/-- Where there is damage, the ballot puts all of what is levied on claims. Elsewhere any
split may be voted. -/
noncomputable def loW (n : IHist Bool) : ℝ := if (ihl n).head? = some true then 1 else 0

theorem data_hit : NodeData (netD twoN ownD).ℓ (netD twoN ownD).tlo (netD twoN ownD).thi
    (netD twoN ownD).rule (itree Bool) (fun n => switchAt shock canonicalInstitutionalState
      (tightRule canonicalInstitutionalState) (ihl n)) 1 (fun j _ => ownD.ℓ j) loW
      (fun _ => 1) (fun _ => ownD.rule) where
  lq_pos := one_pos
  lq_le := le_rfl
  lab_low := fun _ _ => (one_mul _).le
  lab_sum := fun h _ => h
  lab_shut := fun _ _ _ _ _ => le_rfl
  lo_ge := fun n => by show (0 : ℝ) ≤ _; unfold loW; split_ifs <;> norm_num
  lo_le := fun _ n => by unfold loW; split_ifs <;> norm_num
  hi_le := fun _ => le_rfl
  quota := fun h _ => h
  cont := fun h _ j => h j

/-- **Witness (PROVED).** The yearly economy with two sectors and a cut with chance `1/4`
after every history. The same cut damages the second stock and not the first. The loop
holds at every node. After a first cut the second stock has lost something, the first
has not. By the rule there, which leaves no other split to vote for, the two households
pay for it by their claims: whoever holds no claims pays nothing, however much they work. Nowhere is more destroyed than was there. -/
theorem hit_witness : ∃ (s cT : ℝ) (z : Plan (IHist Bool)) (a : Fin 2 → IHist Bool → ℝ),
    let W := hitOn shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP
      (netD twoN ownD) (1 / 20000) (hitW s) data_hit
    let n1 := ich (⟨0, Fin.elim0⟩ : IHist Bool) true
    HitLoop twoN shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP
      (1 / 20000) (hitW s) W cT z a ∧
    loss (W.full cT) z (hitW s n1) n1 0 = 0 ∧ 0 < loss (W.full cT) z (hitW s n1) n1 1 ∧
    (∀ n g, loss (W.full cT) z (hitW s n) n g ≤ stock twoN (W.full cT) z n g) ∧
    ∀ j, pays (W.full cT) z a (hitW s n1) n1 j
      = xN (W.full cT) plain z a n1 j * loss (W.full cT) z (hitW s n1) n1 1 := by
  obtain ⟨h1, h2, -⟩ := twoN_parts
  have hv := canonical_institutional_viability
  have hP : ∀ (h : List Bool) (s : Bool), 0 < cutP h s := fun _ s => by cases s <;> norm_num [cutP]
  have hc : ownD.thi * (1 / 50) < sα twoN := by rw [h1]; norm_num [ownD, yearD]
  have hw : (1 - ownD.tlo) * (1 / 50) < sω twoN := by rw [h2]; norm_num [ownD, yearD]
  obtain ⟨m0, M, cT, ch, s0, -, -, hs0, H⟩ := hit_loop (S := Bool) (e := shock)
    (x0 := canonicalInstitutionalState) (P := cutP) (u := 1 / 20000)
    (f := tightRule canonicalInstitutionalState) (k := 1) twoN_reg twoN_pos ownD_base hc hw
    (fun j => Or.inl (by show (0 : ℝ) < 1 / 2; norm_num)) (by norm_num) hv hP
    (fun _ => by norm_num [cutP])
    (raise_row_inf hP hv fun h s _ hc => ((tight_stock hv canonical_tight.1
      (fun s => by cases s <;> decide) h).2.2.2 s).2 hc) data_hit
  set s := min s0 (1 / 100) with hs
  have hsp : 0 < s := lt_min hs0 (by norm_num)
  have hx0 : ∀ n g, 0 ≤ hitW s n g ∧ hitW s n g ≤ s := fun n g => by
    unfold hitW; split_ifs
    · exact ⟨hsp.le, le_rfl⟩
    · exact ⟨le_rfl, hsp.le⟩
  obtain ⟨z, a, hL, -, -, hst⟩ := H (hitW s) (fun n g => (hx0 n g).1)
    (fun n => by
      have h1 : levyAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState)
          (ihl n) ≤ 200 := by
        show (if _ then 2 * 100 else 100) ≤ 200
        split_ifs <;> norm_num
      have h2 : (levyAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState)
          (ihl n) : ℝ) ≤ 200 := by exact_mod_cast h1
      have h3 : ∑ g, hitW s n g ≤ 1 / 100 := by
        have h4 : hitW s n 0 = 0 := ite_eq_right (by simp)
        rw [Fin.sum_univ_two, h4, zero_add]
        exact (hx0 n 1).2.trans (min_le_right _ _)
      linarith)
  have hb := net_base twoN_reg twoN_pos ownD_base hc hw
  set V := (hitOn shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP
      (netD twoN ownD) (1 / 20000) (hitW s) data_hit).full cT
  set n1 := ich (⟨0, Fin.elim0⟩ : IHist Bool) true
  have hh : (ihl n1).head? = some true := by rw [ihl_ich]; rfl
  have e0 : hitW s n1 0 = 0 := ite_eq_right (by simp)
  have e1 : hitW s n1 1 = s := ite_eq_left ⟨hh, rfl⟩
  have hY : 0 < yN V plain z n1 := hb.mreg.Y_pos (hL.chain n1).1.room (hL.chain n1).1.owned.1
  have hz : z n1 2 = 1 := le_antisymm (hL.votes.split_mem n1).2
    (le_of_eq_of_le (show (1 : ℝ) = loW n1 from (ite_eq_left hh).symm) (hL.votes.split_mem n1).1)
  have l0 : loss V z (hitW s n1) n1 0 = 0 := by unfold loss; rw [e0, zero_mul]
  refine ⟨s, cT, z, a, hL, l0, ?_, fun n g => (mul_le_mul_of_nonneg_right
    ((hx0 n g).2.trans (min_le_left _ _)) ?_).trans (hst n g), fun j => ?_⟩
  · unfold loss; rw [e1]; exact mul_pos hsp hY
  · exact (hb.mreg.Y_pos (hL.chain n).1.room (hL.chain n).1.owned.1).le
  · rw [owners_bear hz, Fin.sum_univ_two, l0, zero_add]

end Witness

end CoreHits

#print axioms CoreHits.hit_node
#print axioms CoreHits.owners_bear
#print axioms CoreHits.alone_NEGATIVE
#print axioms CoreHits.hitOn
#print axioms CoreHits.HitLoop
#print axioms CoreHits.hit_loop
#print axioms CoreHits.data_hit
#print axioms CoreHits.hit_witness
