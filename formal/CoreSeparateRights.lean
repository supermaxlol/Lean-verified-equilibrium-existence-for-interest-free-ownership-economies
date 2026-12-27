/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopGrant
import CompleteLoopConstitution

/-!
# Ownership as separate rights

One claim of the core brings four rights at once: a part of what capital earns, votes, the right to sell, and what is left after the
levy is paid. Which of them does the core need in one hand?

## PROVED

- `rights_apart`: each right may come from its own table. `Tables` lists what the tables have to keep: votes are not
  negative, move smoothly with claims if they move at all, and at least half carries. Unsold income rights are any parts of `θ` of
  output. Who bears the levy is any range of the ballot, a single point included. Then there is a complete loop with no last date
  in a band above zero. So **the existence proof doesn't use that votes follow claims**, nor that all income from capital does.
- `paid`: what each right brings at every node. The levy falls on both sides as the ballot says, so what is left after it is settled by
  the vote and not by who holds which right.
- `votes_only`: two economies differ only in who carries a vote alone at the first date. The split of the levy goes to
  opposite ends of the ballot, in every outcome, and each of the two households owes less with the votes than without.
- `rights_witness`: yearly numbers. Two owners hold the same claims and the same unsold income right. Whoever holds the votes owes
  less of the levy at the first date.
- `sale_kept`: a vote equilibrium in which some households never sell is also one when they have no right to sell. `sale_iff`: and only then.

## NEGATIVE

- `sale_used_NEGATIVE`: the right to sell is used. In a certain future with financing open, an owner who is less patient than another
  of the same curvature sells in every vote equilibrium in a band above zero. None of these is an equilibrium in which that owner
  can't sell.
- `sale_witness`: yearly numbers, with a grant.

## Limits

- "Sell" means to carry out less than what is left of the claims after wear. Claims are sold or eaten at book value.
- `sale_used_NEGATIVE` says that these equilibria need the right. That an economy without the right has no equilibrium at all is not
  claimed. Its existence is **OPEN**, and so is an example for `sale_kept` in which a household with claims never sells.
- `votes_only` is about the first date. The two owners differ in how much they work. If they were alike in everything they would
  vote alike, and who holds the votes would not matter.
- `votes_only` and `rights_witness` compare what each owner owes of the levy at that date. They don't say who is better off over the
  whole future.
- The tables are given. Votes and unsold income rights are not traded, and nobody chooses them. That is **OPEN**.
- Wear falls on claims alone, as in the core.

**Built on.** `CompleteLoopVoteTreeJoin.complete_no_last_date`, `CompleteLoopGrant.grantMkt_reg` and `grant_witness`,
`CompleteLoopConstitution.first_split`, `CompleteLoopLongShareWorkers.less_patient_worker`.
-/

namespace CoreSeparateRights

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk CompleteLoopRepairTree
  CompleteLoopRepairInfinite CompleteLoopVoteTreeHouse CompleteLoopVoteMarket CompleteLoopVoteTree
  CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange CompleteLoopVoteNode CompleteLoopVoteTreeCut
  CompleteLoopNodeRange CompleteLoopVoteTreeJoin CompleteLoopLongShare CompleteLoopLongShareWorkers
  CompleteLoopOneOutcome CompleteLoopWitness CrraGeneralSigma CompleteLoopGrant
open CompleteLoopRationed
open VotingRulesOnMenu (VotingRule)
open CompleteLoopConstitution (Charter Outcome Within root first_split has_outcome)

universe u

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-! ## Each right by its own table -/

/-- **Votes by a table**: household `j` has `w j` votes, whatever claims it holds. -/
def tableRule (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (q : ℝ) : VotingRule I where
  weights := fun _ => w
  quota := q
  weights_nonneg := fun _ _ => hw

/-- **The economy with the rights apart.** Household `j` gets the part `ent j` of `θ` of output. That right is not a
claim, so it can't be sold and brings no votes. Votes go by `R`, and the ballot on who bears the levy goes from
`lo` to `hi`. First claims stay as they are. -/
noncomputable def rightsD (D : VData I κ J) (θ : ℝ) (ent : I → ℝ) (R : VotingRule I) (lo hi : ℝ) : VData I κ J :=
  { D with
    prod := grantMkt D.prod θ
    ℓ := fun j => (D.prod.ω * D.ℓ j + θ * ent j) / (D.prod.ω + θ)
    rule := R
    tlo := lo
    thi := hi }

/-- **What the tables have to keep.** -/
structure Tables (D : VData I κ J) (lbar θ : ℝ) (ent : I → ℝ) (R : VotingRule I) (lo hi : ℝ) : Prop where
  /-- unsold income rights are parts of `θ` -/
  θ_nonneg : 0 ≤ θ
  ent_nonneg : ∀ j, 0 ≤ ent j
  ent_sum : ∑ j, ent j = 1
  /-- votes move smoothly with claims, if they move at all, and at least half carries -/
  quota : 1 / 2 ≤ R.quota
  smooth : ∀ j, Continuous fun x => R.weights x j
  /-- the ballot, a single point included -/
  lo_nonneg : 0 ≤ lo
  lo_le : lo ≤ hi
  hi_le : hi ≤ 1
  /-- each side can pay the most it may have to bear -/
  claims_ok : hi * lbar < D.prod.α - θ
  people_ok : (1 - lo) * lbar < D.prod.ω + θ

variable {D : VData I κ J} {lbar θ lo hi : ℝ} {ent : I → ℝ} {R : VotingRule I}

/-- **With the rights apart the economy meets the conditions of the core (PROVED).** -/
theorem rights_base (b : VoteBase D lbar) (t : Tables D lbar θ ent R lo hi) :
    VoteBase (rightsD D θ ent R lo hi) lbar := by
  have hω := b.mreg.ω_pos
  have hθ := t.θ_nonneg
  have hα : θ < D.prod.α := by
    linarith [t.claims_ok, mul_nonneg (t.lo_nonneg.trans t.lo_le) b.lbar_nonneg]
  have hs : 0 < D.prod.ω + θ := by linarith
  exact
    { reg := b.reg
      mreg := grantMkt_reg b.mreg hθ hα
      top := ⟨b.top.full, b.top.zero, b.top.inf⟩
      β_lt_one := b.β_lt_one
      σ_gt_one := b.σ_gt_one
      ℓ_nonneg := fun j => div_nonneg
        (add_nonneg (mul_nonneg hω.le (b.ℓ_nonneg j)) (mul_nonneg hθ (t.ent_nonneg j))) hs.le
      ℓ_sum := by
        show ∑ j, (D.prod.ω * D.ℓ j + θ * ent j) / (D.prod.ω + θ) = 1
        rw [← sum_div, sum_add_distrib, ← mul_sum, ← mul_sum, b.ℓ_sum, t.ent_sum, mul_one, mul_one]
        exact div_self hs.ne'
      δ_pos := b.δ_pos
      δ_lt_one := b.δ_lt_one
      lbar_nonneg := b.lbar_nonneg
      tlo_nonneg := t.lo_nonneg
      tlo_le := t.lo_le
      thi_le_one := t.hi_le
      cap_ok := t.claims_ok
      wage_ok := t.people_ok
      x0_nonneg := b.x0_nonneg
      able := fun j => (b.able j).imp (fun h => div_pos
        (add_pos_of_pos_of_nonneg (mul_pos hω h) (mul_nonneg hθ (t.ent_nonneg j))) hs) id
      x0_sum := b.x0_sum
      work_nonneg := b.work_nonneg
      work_sum := fun C K hC hK => (b.work_sum C K hC hK).trans (by
        show _ = (1 - (D.prod.α - θ) - D.prod.γ - (D.prod.ω + θ)) * D.prod.Y C K; ring)
      dc_nonneg := b.dc_nonneg
      dc_lt_one := b.dc_lt_one
      bc_pos := b.bc_pos
      quota := t.quota
      weights_cont := t.smooth }

/-- **What each right pays (PROVED).** The people's side: a household's wage and its unsold income right, less its part of
the levy on that side. The claims' side: the rest of output that is not compute's, after claims' part of the levy. -/
theorem paid {Nd : Type*} {V : VTree Nd I κ J} (hω : 0 < D.prod.ω + θ)
    (hV : V.toVData = rightsD D θ ent R lo hi) (hL : V.lab = fun j _ => V.ℓ j) (z : Plan Nd) (n : Nd) :
    (∀ j, (nums V plain z).2 j n = D.ℓ j * (D.prod.ω * yN V plain z n) + ent j * (θ * yN V plain z n)
        - (rightsD D θ ent R lo hi).ℓ j * ((1 - z n 2) * V.lam n * yN V plain z n)) ∧
      capI V plain z n = (D.prod.α - θ - z n 2 * V.lam n) * yN V plain z n
        + (rnN V plain z n - iN V plain z n) + (1 - D.P.δ) * kN V plain z n := by
  obtain ⟨D', tr, lam, kap, pr, cl, lq, lab, lo', hi', rl, keep⟩ := V
  obtain rfl : D' = _ := hV
  obtain rfl : lab = fun j _ => (rightsD D θ ent R lo hi).ℓ j := hL
  refine ⟨fun j => ?_, rfl⟩
  set V : VTree Nd I κ J := ⟨rightsD D θ ent R lo hi, tr, lam, kap, pr, cl, lq, _, lo', hi', rl, keep⟩
  show (rightsD D θ ent R lo hi).ℓ j * ((D.prod.ω + θ - (1 - z n 2) * lam n) * yN V plain z n) = _
  have h1 : (rightsD D θ ent R lo hi).ℓ j * (D.prod.ω + θ) = D.prod.ω * D.ℓ j + θ * ent j :=
    div_mul_cancel₀ _ hω.ne'
  calc _ = (rightsD D θ ent R lo hi).ℓ j * (D.prod.ω + θ) * yN V plain z n
        - (rightsD D θ ent R lo hi).ℓ j * ((1 - z n 2) * lam n * yN V plain z n) := by ring
    _ = _ := by rw [h1]; ring

section Loop

variable {St : Type u} {e : St → Disturbance} {x0 : InstitutionalState} {f : LevyRule St}
  {P : List St → St → ℝ} {u : ℝ} {k : ℕ}

/-- **The loop with the four rights apart (PROVED).** Claims, votes, unsold income rights and the ballot on who bears the levy
come from separate tables. Under the conditions of the core on the rest there is a complete loop with no last date,
in a band above zero, and `paid` says what each right brings at every node. -/
theorem rights_apart [Fintype St] [DecidableEq St] [Nonempty St] [Nonempty I] (b : VoteBase D lbar)
    (t : Tables D lbar θ ent R lo hi)
    (hj : ∀ j, 0 < D.ℓ j ∨ 0 < θ * ent j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1)
    (hu : 0 ≤ u) (hx0 : InstitutionalViability x0) (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hlev : ∀ n : IHist St, (levyAt e x0 f (ihl n) : ℝ) * u ≤ lbar)
    (hrow : ∀ n, row (itree St) (fun n => switchAt e x0 f (ihl n)) n ≤ k) :
    ∃ (m0 M cT ch : ℝ) (z : Plan (IHist St)) (a : I → IHist St → ℝ), 0 < m0 ∧ 0 < cT ∧
      Complete e x0 f P (rightsD D θ ent R lo hi) u cT z a ∧ (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
      ∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch := by
  have hω := b.mreg.ω_pos
  have hs : 0 < D.prod.ω + θ := by linarith [t.θ_nonneg]
  refine complete_no_last_date (rights_base b t) (fun j => ?_) hu hx0 hP hP1 hlev hrow
  rcases hj j with h | h | h
  · exact .inl (div_pos (add_pos_of_pos_of_nonneg (mul_pos hω h) (mul_nonneg t.θ_nonneg (t.ent_nonneg j))) hs)
  · exact .inl (div_pos (add_pos_of_nonneg_of_pos (mul_nonneg hω.le (b.ℓ_nonneg j)) h) hs)
  · exact .inr h

/-- **What a household owes at the first date**, in any outcome. -/
theorem owes_first [Fintype St] {D : VData I κ J} {lbar : ℝ} {g : Charter St I} (hg : Within e x0 D u lbar k g)
    (c : ℝ) (z : Plan (IHist St)) (a : I → IHist St → ℝ) (j : I) :
    owes ((onTree e x0 g.levy P (g.on D) u).full c) z a root j
      = (z root 2 * D.x0 j + (1 - z root 2) * D.ℓ j)
        * ((levyAt e x0 g.levy (ihl (root (St := St))) : ℝ) * u * D.prod.Y (capTot D.P) D.P.K0) := by
  have hx : xN ((onTree e x0 g.levy P (g.on D) u).full c) plain z a root j = D.x0 j :=
    mul_div_cancel_right₀ _ (show D.P.K0 ≠ 0 from hg.base.reg.K0_pos.ne')
  unfold owes
  rw [hx]
  show D.x0 j * (z root 2 * ((levyAt e x0 g.levy (ihl root) : ℝ) * u * D.prod.Y (capTot D.P) D.P.K0))
    + D.ℓ j * ((1 - z root 2) * ((levyAt e x0 g.levy (ihl root) : ℝ) * u * D.prod.Y (capTot D.P) D.P.K0)) = _
  ring

/-- **Who holds the votes decides who pays (PROVED).** Two economies differ in one thing: in the first household `i` carries a
vote alone at the first date, in the second household `i'` does. Household `i` has a larger part of claims than of
labour, and `i'` a smaller one. Then in every outcome of either the split at the first date is at the opposite end
of the ballot, and each of the two owes less with the votes than without. -/
theorem votes_only [Fintype St] [Nonempty St] {D : VData I κ J} {lbar : ℝ} {g g' : Charter St I}
    (hg : Within e x0 D u lbar k g) (hg' : Within e x0 D u lbar k g')
    (hhi : g'.thi = g.thi) (hlt : g.tlo < g.thi) (hf : g'.levy = g.levy) (hu : 0 ≤ u)
    (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hl : 0 < (levyAt e x0 g.levy (ihl (root (St := St))) : ℝ) * u) {i i' : I}
    (hi : VotingPower.Decisive (g.rule.weights D.x0) g.rule.quota {i})
    (hi' : VotingPower.Decisive (g'.rule.weights D.x0) g'.rule.quota {i'})
    (h1 : D.ℓ i < D.x0 i) (h2 : D.x0 i' < D.ℓ i')
    {c c' : ℝ} {z z' : Plan (IHist St)} {a a' : I → IHist St → ℝ}
    (h : Outcome e x0 P D u g c z a) (h' : Outcome e x0 P D u g' c' z' a') :
    z root 2 = g.tlo ∧ z' root 2 = g.thi ∧
      owes ((onTree e x0 g.levy P (g.on D) u).full c) z a root i
        < owes ((onTree e x0 g'.levy P (g'.on D) u).full c') z' a' root i ∧
      owes ((onTree e x0 g'.levy P (g'.on D) u).full c') z' a' root i'
        < owes ((onTree e x0 g.levy P (g.on D) u).full c) z a root i' := by
  have e1 := (first_split hg hu hP hP1 h hi hl).1 h1
  have e2 := (first_split hg' hu hP hP1 h' hi' (by rw [hf]; exact hl)).2 h2
  rw [hhi] at e2
  have hY : 0 < D.prod.Y (capTot D.P) D.P.K0 := hg.base.mreg.Y_pos (capTot_pos hg.base.reg) hg.base.reg.K0_pos
  have hp := mul_pos hl hY
  refine ⟨e1, e2, ?_, ?_⟩
  · rw [owes_first hg, owes_first hg', e1, e2, hf]
    exact mul_lt_mul_of_pos_right (by nlinarith) hp
  · rw [owes_first hg, owes_first hg', e1, e2, hf]
    exact mul_lt_mul_of_pos_right (by nlinarith) hp

end Loop

/-! ## The right to sell -/

section Sale

variable {S : Type u} [Fintype S] (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ)

/-- **A plan that never sells**: it carries out at least what is left of the claims after wear. -/
def Keeps (j : I) (p : IHist S → ℝ) : Prop := ∀ n, (1 - W.P.δ) * ain (W.house c) j p n ≤ p n

/-- A household gains, and if it is in `B` it gains with a plan that never sells. -/
def BarredGains (B : I → Prop) (j : I) (n : IHist S) (y' : I → IHist S → ℝ) : Prop :=
  ∃ b, Limits (W.house c) j b ∧ (B j → Keeps W c j b) ∧ (∀ k, ¬ Below (itree S) n k → b k = a j k) ∧
    (∀ k, 0 < cN (W.house c) (W.r c z) y' j b k) ∧
    ∃ η > 0, ∃ᶠ N in atTop, valN (W.at c z (W.y c z)) 0 j (a j) N + η
      ≤ valN (W.at c z y') 0 j b N

/-- A coalition carries a change, and each member gains within its rights. -/
def BarredMoves (B : I → Prop) (n : IHist S) (y' : I → IHist S → ℝ) : Prop :=
  ∃ G : Finset I, VotingPower.Decisive ((W.rl n).weights (xN (W.full c) plain z a n)) (W.rl n).quota G ∧
    ∀ i ∈ G, BarredGains W c z a B i n y'

/-- **A vote equilibrium in which the households of `B` have no right to sell.** Their plans never sell, they are best
among plans that never sell, and a voter of `B` who thinks of another split also has only such plans. -/
structure Barred (B : I → Prop) : Prop where
  limits : ∀ j, Limits (W.house c) j (a j)
  keeps : ∀ j, B j → Keeps W c j (a j)
  pos : ∀ j n, 0 < cN (W.house c) (W.r c z) (W.y c z) j (a j) n
  best : ∀ j b, Limits (W.house c) j b → (B j → Keeps W c j b) →
    (∀ n, 0 < cN (W.house c) (W.r c z) (W.y c z) j b n) →
    ∀ ε > 0, ∀ᶠ N in atTop,
      valN (W.at c z (W.y c z)) 0 j b N ≤ valN (W.at c z (W.y c z)) 0 j (a j) N + ε
  clear : ∀ n, z n 0 = ∑ j, a j n
  build : ∀ n, z n 1 = capOut (W.full c) plain z n
  split_mem : ∀ n, z n 2 ∈ Set.Icc (W.lo n) (W.hi n)
  share_mem : ∀ n, z n 3 ∈ Set.Icc (0 : ℝ) 1
  split_unbeaten : ∀ n, ∀ τ ∈ Set.Icc (W.lo n) (W.hi n),
    ¬ BarredMoves W c z a B n (ySplit (W.full c) plain z a n τ)
  invest_unbeaten : ∀ n, ∀ θ ∈ Set.Icc (0 : ℝ) 1, ¬ BarredMoves W c z a B n (yInv (W.full c) plain z a n θ)

variable {W c z a}

/-- **When the right to sell isn't used it isn't needed (PROVED).** A vote equilibrium in which no household of `B` ever sells is
also one when they have no right to sell. -/
theorem sale_kept {B : I → Prop} (h : W.VoteEq c z a) (hk : ∀ j, B j → Keeps W c j (a j)) :
    Barred W c z a B where
  limits := h.limits
  keeps := hk
  pos := h.pos
  best := fun j b h1 _ h2 => h.best j b h1 h2
  clear := h.clear
  build := h.build
  split_mem := h.split_mem
  share_mem := h.share_mem
  split_unbeaten := fun n τ hτ ⟨G, h1, h2⟩ => h.split_unbeaten n τ hτ
    ⟨G, h1, fun i hi => let ⟨b, h3, _, h4⟩ := h2 i hi; ⟨b, h3, h4⟩⟩
  invest_unbeaten := fun n θ hθ ⟨G, h1, h2⟩ => h.invest_unbeaten n θ hθ
    ⟨G, h1, fun i hi => let ⟨b, h3, _, h4⟩ := h2 i hi; ⟨b, h3, h4⟩⟩

/-- **The right to sell is not needed exactly when it isn't used (PROVED).** Here one thing changes between the two sides, and the
economy stays the same. -/
theorem sale_iff {B : I → Prop} (h : W.VoteEq c z a) :
    Barred W c z a B ↔ ∀ j, B j → Keeps W c j (a j) :=
  ⟨fun hb => hb.keeps, sale_kept h⟩

end Sale

section Line

variable {W : VInf Unit I κ J} {c lbar : ℝ} {k : ℕ} {z : Plan (IHist Unit)} {a : I → IHist Unit → ℝ}

/-- Who never sells and starts with claims has some at every date. -/
theorem keeps_pos {j : I} (hδ : W.P.δ < 1) (h0 : 0 < W.x0 j) (hK : 0 < W.P.K0) (h : Keeps W c j (a j)) (t : ℕ) :
    0 < a j (at' t) := by
  have hq : 0 < 1 - W.P.δ := by linarith
  induction t with
  | zero =>
    refine lt_of_lt_of_le (mul_pos hq ?_) (h (at' 0))
    unfold ain
    split
    · exact mul_pos h0 hK
    · rename_i m hm
      exact absurd ((show (itree Unit).par (at' 0) = some m from hm).symm.trans par_zero) (by simp)
  | succ t ih =>
    refine lt_of_lt_of_le (mul_pos hq ?_) (h (at' (t + 1)))
    unfold ain
    split
    · rename_i hm
      exact absurd ((show (itree Unit).par (at' (t + 1)) = none from hm).symm.trans (par_succ t)) (by simp)
    · rename_i m hm
      rw [Option.some.inj ((show (itree Unit).par (at' (t + 1)) = some m from hm).symm.trans (par_succ t))]
      exact ih

/-- **NEGATIVE: the right to sell is used (PROVED).** A certain future with financing open. In every vote equilibrium in a band above
zero a household that is less patient than another of the same curvature, has some labour and starts with claims, sells. So none of
these equilibria is one in which it has no right to sell.

This is not `sale_kept` with one condition dropped: the certain future, open financing and the band are asked here and not there. The pair
that differs in one thing is `sale_iff`. This theorem says where its right side fails. -/
theorem sale_used_NEGATIVE [W.Plain] (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hk : ∀ n, W.kap n = 1) {m0 M : ℝ} (h : W.VoteEq c z a) (h1 : 0 < m0) (h2 : 0 < c)
    (h3 : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) (h4 : ∀ n, c ≤ z n 1)
    (hl : ∀ n, NodeLinks (W.full c) z a n) (hK : ∀ n, kN (W.full c) plain z n ≤ M)
    {i j : I} (hℓ : 0 < W.ℓ i) (hσ : W.σ i = W.σ j) (hβ : W.P.β i < W.P.β j) (hx : 0 < W.x0 i)
    {B : I → Prop} (hB : B i) : ¬ Barred W c z a B := fun hb => by
  obtain ⟨t, ht⟩ := (less_patient_worker b ho hk h h1 h2 h3 h4 hl hK hℓ hσ hβ).exists
  exact (div_pos (keeps_pos b.δ_lt_one hx b.reg.K0_pos (hb.keeps i hB) t)
    (h1.trans_le (h3 (at' t)).1)).ne' ht

end Line

/-! ## Witness at yearly numbers -/

section Witness

open CompleteLoopTreeRangeWitness
open CompleteLoopCapitalRange (ordP)
open CompleteLoopVoteTreeWitness (yearD yearD_base)
open CompleteLoopRepairLedger (tightRule canonical_tight)
open CompleteLoopRepairTree (raiseRule)

/-- Two households with half of the claims each. The first does a quarter of the work. -/
noncomputable def halfD : VData (Fin 2) (Fin 1) (Fin 1) :=
  { yearD with x0 := ![1 / 2, 1 / 2], ℓ := ![1 / 4, 3 / 4] }

theorem halfD_base : VoteBase halfD (1 / 50) :=
  { yearD_base with
    ℓ_nonneg := fun j => by fin_cases j <;> norm_num [halfD]
    ℓ_sum := by simp [halfD, Fin.sum_univ_two]; norm_num
    x0_nonneg := fun j => by fin_cases j <;> norm_num [halfD]
    x0_sum := by simp [halfD, Fin.sum_univ_two]; norm_num
    able := fun j => Or.inl (by fin_cases j <;> norm_num [halfD]) }

/-- All votes to one household. -/
noncomputable def oneVoice (i : Fin 2) : VotingRule (Fin 2) :=
  tableRule (fun j => if j = i then 1 else 0) (fun _ => by split_ifs <;> norm_num) (1 / 2)

/-- Half of the unsold income right each. -/
noncomputable def halves : Fin 2 → ℝ := fun _ => 1 / 2

/-- Both have the same claims and the same unsold income right, half of 1% of output. -/
noncomputable def sameD : VData (Fin 2) (Fin 1) (Fin 1) :=
  rightsD halfD (1 / 100) halves (oneVoice 0) 0 1

noncomputable def voiceOf (i : Fin 2) : Charter Bool (Fin 2) :=
  ⟨oneVoice i, 0, 1, tightRule canonicalInstitutionalState⟩

theorem voice_tables (i : Fin 2) : Tables halfD (1 / 50) (1 / 100) halves (oneVoice i) 0 1 where
  θ_nonneg := by norm_num
  ent_nonneg := fun _ => by norm_num [halves]
  ent_sum := by norm_num [halves, Fin.sum_univ_two]
  quota := le_rfl
  smooth := fun _ => continuous_const
  lo_nonneg := le_rfl
  lo_le := zero_le_one
  hi_le := le_rfl
  claims_ok := by norm_num [halfD, yearD, fixedL, scarceP, ordP]
  people_ok := by norm_num [halfD, yearD, fixedL, scarceP, ordP]

theorem voice_within (i : Fin 2) : Within shock canonicalInstitutionalState sameD (1 / 10000) (1 / 50) 1
    (voiceOf i) := by
  have hP : ∀ (h : List Bool) s, 0 < cutP h s := fun _ s => by cases s <;> norm_num [cutP]
  have hA := canonical_tight.2
  have hk : (voiceOf i).levy ∈ CompleteLoopAmend.Keeps (adminCost canonicalInstitutionalState) 200 := fun h x => by
    show (raiseRule 100 200 : LevyRule Bool) h x ≤ 200 ∧
      (x.budget < adminCost x → 2 * adminCost canonicalInstitutionalState ≤ (raiseRule 100 200 : LevyRule Bool) h x)
    rw [hA]
    unfold raiseRule
    split_ifs with hx
    · exact ⟨le_rfl, fun _ => le_rfl⟩
    · exact ⟨by norm_num, fun h => absurd h hx⟩
  refine ⟨rights_base halfD_base (voice_tables i), fun n => ?_,
    CompleteLoopAmendForever.keeps_row canonical_institutional_viability
      (fun s => by cases s <;> decide) hP hk⟩
  have h1 : (levyAt shock canonicalInstitutionalState (voiceOf i).levy (ihl n) : ℝ) ≤ 200 := by
    exact_mod_cast (hk _ _).1
  linarith

/-- **Witness (PROVED).** Yearly numbers. Two owners hold the same claims and the same unsold income right. All votes go to the
first, or all to the second. Both economies have an outcome with no last date. In every outcome of the first the levy at the
first date falls on people's incomes, in every one of the second on claims, and each owner owes less there when the votes are its
own. -/
theorem rights_witness :
    (∀ i, ∃ c z a, Outcome shock canonicalInstitutionalState cutP sameD (1 / 10000) (voiceOf i) c z a) ∧
    sameD.x0 0 = sameD.x0 1 ∧ halves 0 = halves 1 ∧
    ∀ (c : Fin 2 → ℝ) (z : Fin 2 → Plan (IHist Bool)) (a : Fin 2 → Fin 2 → IHist Bool → ℝ),
      (∀ i, Outcome shock canonicalInstitutionalState cutP sameD (1 / 10000) (voiceOf i) (c i) (z i) (a i)) →
      z 0 root 2 = 0 ∧ z 1 root 2 = 1 ∧
      (∀ i i', i ≠ i' →
        owes ((onTree shock canonicalInstitutionalState (voiceOf i).levy cutP ((voiceOf i).on sameD) (1 / 10000)).full
          (c i)) (z i) (a i) root i
        < owes ((onTree shock canonicalInstitutionalState (voiceOf i').levy cutP ((voiceOf i').on sameD)
          (1 / 10000)).full (c i')) (z i') (a i') root i) := by
  have hP : ∀ (h : List Bool) s, 0 < cutP h s := fun _ s => by cases s <;> norm_num [cutP]
  have hP1 : ∀ h : List Bool, ∑ s, cutP h s = 1 := fun _ => by norm_num [cutP]
  have e0 : sameD.ℓ 0 = 16 / 63 := by
    norm_num [sameD, rightsD, halfD, halves, yearD, fixedL, scarceP, ordP]
  have e1 : sameD.ℓ 1 = 47 / 63 := by
    norm_num [sameD, rightsD, halfD, halves, yearD, fixedL, scarceP, ordP]
  have x : ∀ j, sameD.x0 j = 1 / 2 := fun j => by fin_cases j <;> rfl
  refine ⟨fun i => has_outcome (voice_within i) (fun j => .inl ?_) (by norm_num)
    canonical_institutional_viability hP hP1, by rw [x, x], rfl, fun c z a h => ?_⟩
  · fin_cases j
    · exact e0 ▸ (by norm_num)
    · exact e1 ▸ (by norm_num)
  have hl : 0 < (levyAt shock canonicalInstitutionalState (voiceOf 0).levy
      (ihl (root (St := Bool))) : ℝ) * (1 / 10000) := by
    have : 0 < levyAt shock canonicalInstitutionalState (voiceOf 0).levy (ihl (root (St := Bool))) := by
      rw [show (voiceOf 0).levy = tightRule canonicalInstitutionalState from rfl]
      unfold levyAt tightRule raiseRule
      rw [canonical_tight.2]; split_ifs <;> norm_num
    exact mul_pos (by exact_mod_cast this) (by norm_num)
  have hd : ∀ i, VotingPower.Decisive ((voiceOf i).rule.weights sameD.x0) (voiceOf i).rule.quota {i} := fun i => by
    norm_num [VotingPower.Decisive, VotingPower.weight, voiceOf, oneVoice, tableRule]
  obtain ⟨h1, h2, h3, h4⟩ := votes_only (voice_within 0) (voice_within 1) rfl zero_lt_one rfl (by norm_num) hP hP1 hl
    (hd 0) (hd 1) (by rw [e0, x]; norm_num) (by rw [e1, x]; norm_num) (h 0) (h 1)
  refine ⟨h1, h2, fun i i' hne => ?_⟩
  fin_cases i <;> fin_cases i'
  · exact absurd rfl hne
  · exact h3
  · exact h4
  · exact absurd rfl hne

/-- **Witness (PROVED).** Yearly numbers, a grant of 1% of output. The second household owns half of all claims and is less patient. There is
a vote equilibrium, and it is not one in which that household has no right to sell. -/
theorem sale_witness : ∃ (c : ℝ) (z : Plan (IHist Unit)) (a : Fin 2 → IHist Unit → ℝ),
    idleW.VoteEq c z a ∧ ¬ Barred idleW c z a fun j => j = 1 := by
  obtain ⟨c, fl, z, a, h, -, hx, -, -, hz, hf⟩ := grant_witness
  refine ⟨c, z, a, h, fun hb => ?_⟩
  obtain ⟨t, ht⟩ := hf.exists
  exact (div_pos (keeps_pos (W := idleW) (grant_base idleD_grant).δ_lt_one
    (show 0 < idleD.x0 1 by rw [hx]; norm_num) (grant_base idleD_grant).reg.K0_pos (hb.keeps 1 rfl) t)
    (hz (at' t))).ne' ht

end Witness

end CoreSeparateRights

#print axioms CoreSeparateRights.rights_base
#print axioms CoreSeparateRights.paid
#print axioms CoreSeparateRights.rights_apart
#print axioms CoreSeparateRights.owes_first
#print axioms CoreSeparateRights.votes_only
#print axioms CoreSeparateRights.sale_kept
#print axioms CoreSeparateRights.sale_iff
#print axioms CoreSeparateRights.keeps_pos
#print axioms CoreSeparateRights.sale_used_NEGATIVE
#print axioms CoreSeparateRights.halfD_base
#print axioms CoreSeparateRights.voice_tables
#print axioms CoreSeparateRights.voice_within
#print axioms CoreSeparateRights.rights_witness
#print axioms CoreSeparateRights.sale_witness
