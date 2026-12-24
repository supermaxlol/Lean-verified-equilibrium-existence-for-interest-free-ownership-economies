/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteTreeJoin

/-!
# Same rules for everyone, with no last date

In the economy that `CompleteLoopVoteTreeJoin.complete_no_last_date` gives,
the limits, the return on claims, the net wage and the two levy rates are
one set of numbers, the same for every household whatever its size, under
every levy rule that theorem allows. And renaming the households, together
with all their data, gives an equilibrium of the renamed economy, provided
the voting rule itself does not name a household.

## Results

- PROVED `rules_bind_all`: in every complete equilibrium there are numbers
  `r w qk ql`, chosen before any household is named, such that every
  household at every node keeps no debt, carries out at most the
  undepreciated claims it brought in where financing is shut (the same wear
  `D.P.δ` for everyone), consumes `r n * ain + ℓ j * w n - a j n`, and owes
  `qk n * ain + ql n * ℓ j`. Here `r` is the return per claim, `w` the net
  wage per unit of labour, `qk` the levy per claim brought in and `ql` the
  levy per unit of labour. Only the household's own claims and labour share
  scale what it pays and receives.
- PROVED `majorityRule_anon`: the majority rule (weights are shares, quota
  one half) is anonymous: `Anon`.
- PROVED `rename`: if the voting rule is anonymous, permuting the
  households together with their data (patience and starting shares in
  `D.P`, starting claims, curvature, labour, work cost) sends a complete
  equilibrium with no last date to a complete equilibrium of the permuted
  economy, with the same plan `z` and each household carrying the plan of
  the household it was renamed from. The voting rule is kept unchanged, not
  carried along with the names: carrying it would prove nothing about
  fairness. Every household field that `Complete` can reach is permuted:
  `Complete` reaches `D.P` only through `β` (in `frame`), `δ`, `K0` and
  `cap` (in `capTot`), and `D.P.x0` is not reached at all (`VData.x0` takes
  its place); `β` and `x0` in `D.P` are permuted anyway. Technology, wear,
  capacity, split limits, quota, levy rule, shocks and chances do not move.
- PROVED `same_rules_witness`: the same on `risk_witness`, the yearly
  economy with chosen hours, votes by claims, the tight rule and a cut with
  chance `1/4` after every history. The two households swap names and the
  result is still a complete equilibrium, under the same majority rule.
- NEGATIVE `named_rule_NEGATIVE`: a voting rule that counts one named
  household's share double is not anonymous, and at two equal shareholdings
  the named household alone is decisive while the other alone is not.
  Swapping the names changes who decides, so `rename` needs `Anon`.

## Limits

- `rules_bind_all` is about the numbers every household faces. It does not
  say households end up equal: claims, labour and work cost differ, and the
  smallest share can shrink under claim voting.
- `rename` needs the voting rule anonymous. A rule that names a household
  breaks it, as the NEGATIVE shows. It also permutes all household data
  together; permuting names without the data is not claimed.
- Nothing here says the levy rule or the voting rule is itself chosen
  fairly. The levy rule is any rule `complete_no_last_date` allows; who
  guards its two limits is a separate theorem.
-/

namespace CompleteLoopSameRules

open Finset Filter
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk CompleteLoopRepairTree
  CompleteLoopRepairLedger CompleteLoopRepairInfinite CompleteLoopVoteTreeHouse CompleteLoopVoteTree
  CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange CompleteLoopVoteTight CompleteLoopVoteNode
  CompleteLoopVoteTreeCut CompleteLoopNodeRange CompleteLoopVoteTreeJoin

universe u

variable {St : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- **An anonymous voting rule**: no household is named. Permuting the
shareholdings permutes the weights the same way. -/
def Anon (R : VotingRulesOnMenu.VotingRule I) : Prop :=
  ∀ (σ : Equiv.Perm I) (x : I → ℝ) (j : I),
    R.weights (fun i => x (σ i)) j = R.weights x (σ j)

/-- **The majority rule is anonymous (PROVED).** Weights are shares. -/
theorem majorityRule_anon : Anon (VotingRulesOnMenu.majorityRule (I := I)) :=
  fun _ _ _ => rfl

/-- Household `j` after renaming is the household formerly named `σ j`:
patience, starting shares, starting claims, curvature, labour and work cost
all move together. Technology, wear, capacity, split limits, quota, the
voting rule itself and everything else do not move. -/
def permData (D : VData I κ J) (σ : Equiv.Perm I) : VData I κ J where
  P := { D.P with β := fun j => D.P.β (σ j), x0 := fun j => D.P.x0 (σ j) }
  x0 := fun j => D.x0 (σ j)
  σ := fun j => D.σ (σ j)
  ℓ := fun j => D.ℓ (σ j)
  prod := D.prod
  work := fun j => D.work (σ j)
  dc := D.dc
  bc := D.bc
  tlo := D.tlo
  thi := D.thi
  rule := D.rule

/-! ## One set of numbers for every household -/

variable {e : St → Disturbance} {x0 : InstitutionalState} {f : LevyRule St}
  {P : List St → St → ℝ} {D : VData I κ J} {u c : ℝ} {z : Plan (IHist St)}
  {a : I → IHist St → ℝ}

/-- **Same rules for everyone, with no last date (PROVED).** In every
complete equilibrium, under every levy rule `complete_no_last_date` allows,
there is one set of numbers that does not depend on the household: a return
per claim `r`, a net wage `w`, a levy per claim brought in `qk` and a levy
per unit of labour `ql`, such that every household at every node keeps no
debt, carries out at most the undepreciated claims it brought in where
financing is shut, consumes `r n * ain + D.ℓ j * w n - a j n` and owes
`qk n * ain + ql n * D.ℓ j`. The existential comes before the household:
no household, whatever its size, faces its own numbers. -/
theorem rules_bind_all [Fintype St] (h : Complete e x0 f P D u c z a) :
    ∃ r w qk ql : IHist St → ℝ, ∀ j n,
      0 ≤ a j n ∧
      ((onTree e x0 f P D u).kap n = 0 →
        a j n ≤ (1 - D.P.δ) * ain ((onTree e x0 f P D u).house c) j (a j) n) ∧
      cN ((onTree e x0 f P D u).house c) ((onTree e x0 f P D u).r c z)
          ((onTree e x0 f P D u).y c z) j (a j) n
        = r n * ain ((onTree e x0 f P D u).house c) j (a j) n
          + D.ℓ j * w n - a j n ∧
      owes ((onTree e x0 f P D u).full c) z a n j
        = qk n * ain ((onTree e x0 f P D u).house c) j (a j) n + ql n * D.ℓ j := by
  refine ⟨(onTree e x0 f P D u).r c z, wgN ((onTree e x0 f P D u).full c) plain z,
    fun n => z n 2 * (onTree e x0 f P D u).lam n
      * yN ((onTree e x0 f P D u).full c) plain z n
      / kN ((onTree e x0 f P D u).full c) plain z n,
    fun n => (1 - z n 2) * (onTree e x0 f P D u).lam n
      * yN ((onTree e x0 f P D u).full c) plain z n, fun j n => ?_⟩
  have hlim := h.votes.limits j n
  refine ⟨hlim.1, fun hkap => ?_, rfl, ?_⟩
  · exact hlim.2 hkap
  · show xN ((onTree e x0 f P D u).full c) plain z a n j
        * (z n 2 * ((onTree e x0 f P D u).full c).lam n
          * yN ((onTree e x0 f P D u).full c) plain z n)
      + D.ℓ j * ((1 - z n 2) * ((onTree e x0 f P D u).full c).lam n
          * yN ((onTree e x0 f P D u).full c) plain z n) = _
    unfold xN
    rw [div_mul_eq_mul_div]
    ring

/-! ## Renaming households

The transport is done on a tree economy `V` and its renaming `permTree V σ`,
then applied to the infinite tree (`onTree` and `voteOn`), where the renamed
economy is definitionally the renaming of the original. -/

section Transport

variable {Nd : Type*} {V : VTree Nd I κ J} {σ : Equiv.Perm I}

/-- The renamed tree economy: household data permuted, the tree, levy,
financing switch, chances and capacity floor unchanged. -/
def permTree (V : VTree Nd I κ J) (σ : Equiv.Perm I) : VTree Nd I κ J where
  toVData := permData V.toVData σ
  tr := V.tr
  lam := V.lam
  kap := V.kap
  pr := V.pr
  cl := V.cl

theorem kN_perm (ρ : Nd → ℝ → ℝ) (z : Plan Nd) (n : Nd) :
    kN (permTree V σ) ρ z n = kN V ρ z n := rfl

theorem cap_perm (z : Plan Nd) (n : Nd) :
    cap (permTree V σ) z n = cap V z n := rfl

theorem yN_perm (ρ : Nd → ℝ → ℝ) (z : Plan Nd) (n : Nd) :
    yN (permTree V σ) ρ z n = yN V ρ z n := rfl

theorem rnN_perm (ρ : Nd → ℝ → ℝ) (z : Plan Nd) (n : Nd) :
    rnN (permTree V σ) ρ z n = rnN V ρ z n := rfl

theorem iN_perm (ρ : Nd → ℝ → ℝ) (z : Plan Nd) (n : Nd) :
    iN (permTree V σ) ρ z n = iN V ρ z n := rfl

theorem capOut_perm (ρ : Nd → ℝ → ℝ) (z : Plan Nd) (n : Nd) :
    capOut (permTree V σ) ρ z n = capOut V ρ z n := rfl

theorem wgN_perm (ρ : Nd → ℝ → ℝ) (z : Plan Nd) (n : Nd) :
    wgN (permTree V σ) ρ z n = wgN V ρ z n := rfl

theorem nums_fst_perm (ρ : Nd → ℝ → ℝ) (z : Plan Nd) :
    (nums (permTree V σ) ρ z).1 = (nums V ρ z).1 := rfl

theorem nums_snd_perm (ρ : Nd → ℝ → ℝ) (z : Plan Nd) (j : I) (n : Nd) :
    (nums (permTree V σ) ρ z).2 j n = (nums V ρ z).2 (σ j) n := rfl

/-- Claims brought in by the renamed household are those brought in by the
household it was renamed from, under the same plan. -/
theorem ain_frame_perm (ut : I → ℝ → ℝ) (j : I) (b : Nd → ℝ) (n : Nd) :
    ain (frame (permTree V σ) fun i => ut (σ i)) j b n
      = ain (frame V ut) (σ j) b n := by
  unfold ain
  rw [show (frame (permTree V σ) fun i => ut (σ i)).tr.par n = V.tr.par n from rfl,
    show (frame V ut).tr.par n = V.tr.par n from rfl]
  rcases V.tr.par n with _ | m <;> rfl

theorem xN_perm (ρ : Nd → ℝ → ℝ) (z : Plan Nd) (a : I → Nd → ℝ) (n : Nd) (j : I) :
    xN (permTree V σ) ρ z (fun i => a (σ i)) n j = xN V ρ z a n (σ j) := by
  unfold xN
  rw [ain_frame_perm, kN_perm]

theorem owes_perm (z : Plan Nd) (a : I → Nd → ℝ) (n : Nd) (j : I) :
    owes (permTree V σ) z (fun i => a (σ i)) n j = owes V z a n (σ j) := by
  unfold owes
  rw [xN_perm, yN_perm]

theorem gross_perm (z : Plan Nd) (a : I → Nd → ℝ) (n : Nd) (j : I) :
    gross (permTree V σ) z (fun i => a (σ i)) n j = gross V z a n (σ j) := by
  unfold gross
  rw [xN_perm, yN_perm, rnN_perm, iN_perm, kN_perm]

theorem cons_perm (z : Plan Nd) (a : I → Nd → ℝ) (j : I) (n : Nd) :
    cons (permTree V σ) z (fun i => a (σ i)) j n = cons V z a (σ j) n := by
  unfold cons cN
  rw [ain_frame_perm, nums_fst_perm, nums_snd_perm]

theorem eats_perm (z : Plan Nd) (a : I → Nd → ℝ) (j : I) (n : Nd) :
    eats (permTree V σ) z (fun i => a (σ i)) j n = eats V z a (σ j) n := by
  unfold eats
  rw [cons_perm, cap_perm, kN_perm]

theorem ySplit_perm (ρ : Nd → ℝ → ℝ) (z : Plan Nd) (a : I → Nd → ℝ) (n : Nd) (τ : ℝ)
    (j : I) (k : Nd) :
    ySplit (permTree V σ) ρ z (fun i => a (σ i)) n τ j k
      = ySplit V ρ z a n τ (σ j) k := by
  unfold ySplit
  rw [nums_snd_perm, yN_perm, xN_perm]

theorem incN_perm (ρ : Nd → ℝ → ℝ) (z : Plan Nd) (a : I → Nd → ℝ) (j : I) (k : Nd)
    (C : ℝ) :
    incN (permTree V σ) ρ z (fun i => a (σ i)) j k C = incN V ρ z a (σ j) k C := by
  unfold incN
  rw [xN_perm, kN_perm]

theorem yInv_perm (ρ : Nd → ℝ → ℝ) (z : Plan Nd) (a : I → Nd → ℝ) (n : Nd) (θ : ℝ)
    (j : I) (k : Nd) :
    yInv (permTree V σ) ρ z (fun i => a (σ i)) n θ j k
      = yInv V ρ z a n θ (σ j) k := by
  unfold yInv capTh
  rw [nums_snd_perm, xN_perm, iN_perm, cap_perm, incN_perm, incN_perm]

/-- The limits bind the renamed household exactly as they bound the
household it was renamed from. -/
theorem limits_frame_perm (ut : I → ℝ → ℝ) (j : I) (b : Nd → ℝ) :
    Limits (frame (permTree V σ) fun i => ut (σ i)) j b
      ↔ Limits (frame V ut) (σ j) b := by
  constructor <;> intro h n <;> obtain ⟨h0, h1⟩ := h n <;> refine ⟨h0, fun hκ => ?_⟩
  · have := h1 hκ
    rwa [ain_frame_perm] at this
  · have := h1 hκ
    rwa [ain_frame_perm]

theorem nodeLinks_perm {z : Plan Nd} {a : I → Nd → ℝ} {n : Nd}
    (h : NodeLinks V z a n) :
    NodeLinks (permTree V σ) z (fun i => a (σ i)) n := by
  refine ⟨⟨?_, ?_⟩, ?_, ⟨fun j => ?_, ?_, fun j => ?_⟩, ?_, ?_, ?_,
    fun j => ⟨?_, ?_⟩, ?_, ⟨?_, ?_, fun k hk => ?_⟩, ?_⟩
  · rw [kN_perm]; exact h.owned.1
  · rw [← h.owned.2]
    exact (Finset.sum_congr rfl fun j _ => ain_frame_perm _ j (a (σ j)) n).trans
      (Equiv.sum_comp σ fun j =>
        ain (frame V fun i => crraUtility (V.σ i)) j (a j) n)
  · rw [cap_perm]; exact h.room
  · rw [owes_perm]; exact h.dues.1 (σ j)
  · rw [yN_perm, ← h.dues.2.1]
    exact (Finset.sum_congr rfl fun j _ => owes_perm z a n j).trans
      (Equiv.sum_comp σ fun j => owes V z a n j)
  · rw [nums_fst_perm, ain_frame_perm, nums_snd_perm, gross_perm, owes_perm]
    exact h.dues.2.2 (σ j)
  · obtain ⟨h1, h2⟩ := h.covers
    refine ⟨h1, ?_⟩
    rwa [wgN_perm]
  · obtain ⟨h1, h2⟩ := h.compute
    refine ⟨?_, ?_⟩
    · rwa [rnN_perm]
    · rw [rnN_perm, cap_perm, kN_perm]; exact h2
  · show _ = capI V plain z n
    rw [← h.income]
    refine (Finset.sum_congr rfl fun j _ => ?_).trans
      (Equiv.sum_comp σ fun j =>
        (nums V plain z).1 n
          * ain (frame V fun i => crraUtility (V.σ i)) j (a j) n)
    rw [nums_fst_perm, ain_frame_perm]
  · exact (h.saving (σ j)).1
  · rw [cons_perm]; exact (h.saving (σ j)).2
  · rw [h.carried]
    exact (Equiv.sum_comp σ fun j => a j n).symm
  · obtain ⟨h1, h2, -⟩ := h.capacity
    rwa [iN_perm]
  · obtain ⟨-, h2, -⟩ := h.capacity
    rwa [iN_perm, rnN_perm]
  · have h3 := h.capacity.2.2 k hk
    rwa [cap_perm, cap_perm, iN_perm]
  · have hsum : ∑ j, eats (permTree V σ) z (fun i => a (σ i)) j n
        = ∑ j, eats V z a j n :=
      (Finset.sum_congr rfl fun j _ => eats_perm z a j n).trans
        (Equiv.sum_comp σ fun j => eats V z a j n)
    rw [hsum, iN_perm, yN_perm, cap_perm, kN_perm]
    exact h.goods

theorem voteClosed_perm {St' : Type*} {x0' : InstitutionalState} {e' : St' → Disturbance}
    {f' : LevyRule St'} {hl : Nd → List St'} {z : Plan Nd} {a : I → Nd → ℝ} {n : Nd}
    (h : VoteClosed x0' e' f' hl V z a n) :
    VoteClosed x0' e' f' hl (permTree V σ) z (fun i => a (σ i)) n := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun j => ?_, ?_⟩
  · have := h2 (σ j)
    rwa [ain_frame_perm]
  · rw [kN_perm]; exact h.owned.1

theorem voteSplit_perm {St' : Type*} {hl : Nd → List St'} {e' : St' → Disturbance}
    {x0' : InstitutionalState} {f' : LevyRule St'} {u' : ℝ} {z : Plan Nd}
    {a : I → Nd → ℝ} {m n : Nd}
    (h : VoteSplit hl e' x0' f' u' V z a m n) :
    VoteSplit hl e' x0' f' u' (permTree V σ) z (fun i => a (σ i)) m n := by
  obtain ⟨s, hs, hsum⟩ := h
  refine ⟨s, hs, ?_⟩
  have hsum' : ∑ j, eats (permTree V σ) z (fun i => a (σ i)) j m
      = ∑ j, eats V z a j m :=
    (Finset.sum_congr rfl fun j _ => eats_perm z a j m).trans
      (Equiv.sum_comp σ fun j => eats V z a j m)
  rw [hsum', iN_perm, yN_perm, cap_perm, kN_perm]
  exact hsum

end Transport

/-! ## Renaming on the infinite tree -/

section Rename

variable [Fintype St]

/-- Claims brought in on the infinite tree, renamed. -/
theorem ain_house_perm (j : I) (b : IHist St → ℝ) (n : IHist St) :
    ain ((onTree e x0 f P (permData D σ) u).house c) j b n
      = ain ((onTree e x0 f P D u).house c) (σ j) b n := by
  show ain (frame (permTree ((onTree e x0 f P D u).full c) σ)
      fun i => crraE (D.σ (σ i))) j b n = _
  rw [ain_frame_perm]

theorem limits_house_perm (j : I) (b : IHist St → ℝ) :
    Limits ((onTree e x0 f P (permData D σ) u).house c) j b
      ↔ Limits ((onTree e x0 f P D u).house c) (σ j) b := by
  show Limits (frame (permTree ((onTree e x0 f P D u).full c) σ)
      fun i => crraE (D.σ (σ i))) j b ↔ _
  rw [limits_frame_perm]

/-- Consumption of the renamed household at renamed incomes. -/
theorem cN_house_perm (y' : I → IHist St → ℝ) (j : I) (b : IHist St → ℝ)
    (n : IHist St) :
    cN ((onTree e x0 f P (permData D σ) u).house c)
        ((onTree e x0 f P (permData D σ) u).r c z) y' j b n
      = cN ((onTree e x0 f P D u).house c) ((onTree e x0 f P D u).r c z)
        (fun i => y' (σ.symm i)) (σ j) b n := by
  unfold cN
  rw [ain_house_perm, Equiv.symm_apply_apply]

/-- The value to any depth of the renamed household at renamed incomes. -/
theorem valN_perm (y' : I → IHist St → ℝ) (j : I) (b : IHist St → ℝ) (N : ℕ) :
    valN ((onTree e x0 f P (permData D σ) u).at c z y') 0 j b N
      = valN ((onTree e x0 f P D u).at c z (fun i => y' (σ.symm i))) 0 (σ j) b N := by
  unfold valN dsum
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun h _ => ?_
  have hain : ain ((onTree e x0 f P (permData D σ) u).at c z y') j b ⟨t, h⟩
      = ain ((onTree e x0 f P D u).at c z (fun i => y' (σ.symm i))) (σ j) b ⟨t, h⟩ :=
    ain_house_perm j b ⟨t, h⟩
  unfold cnsA VA Vof
  rw [hain, Equiv.symm_apply_apply]

/-- A gain of the renamed household is a gain of the household it was
renamed from, at the incomes renamed back. -/
theorem gains_perm {y' : I → IHist St → ℝ} {j : I} {n : IHist St}
    (h : (onTree e x0 f P (permData D σ) u).Gains c z (fun i => a (σ i)) j n y') :
    (onTree e x0 f P D u).Gains c z a (σ j) n (fun i => y' (σ.symm i)) := by
  obtain ⟨b, hlim, hsame, hpos, η, hη, hval⟩ := h
  refine ⟨b, (limits_house_perm j b).1 hlim, fun k hk => hsame k hk,
    fun k => by rw [← cN_house_perm]; exact hpos k, η, hη, ?_⟩
  refine hval.mono fun N hN => ?_
  have e1 : (fun i => ((onTree e x0 f P (permData D σ) u).y c z) (σ.symm i))
      = (onTree e x0 f P D u).y c z := by
    funext i k
    show D.ℓ (σ (σ.symm i)) * wgN ((onTree e x0 f P (permData D σ) u).full c) plain z k = _
    rw [Equiv.apply_symm_apply]
    rfl
  rw [← e1, ← valN_perm, ← valN_perm]
  exact hN

/-- A decisive coalition that gains after renaming was decisive and gained
before renaming. This is where anonymity is used: the rule is the same, and
`Anon` says its weights follow the names. -/
theorem moves_perm (hanon : Anon D.rule) {y' : I → IHist St → ℝ} {n : IHist St}
    (h : (onTree e x0 f P (permData D σ) u).Moves c z (fun i => a (σ i)) n y') :
    (onTree e x0 f P D u).Moves c z a n (fun i => y' (σ.symm i)) := by
  obtain ⟨G, hdec, hgains⟩ := h
  refine ⟨G.image σ, ?_, fun i hi => ?_⟩
  · -- decisiveness, transported along the renaming
    have hw : ∀ j, D.rule.weights
          (xN ((onTree e x0 f P (permData D σ) u).full c) plain z (fun i => a (σ i)) n) j
        = D.rule.weights (xN ((onTree e x0 f P D u).full c) plain z a n) (σ j) := by
      intro j
      have hx : xN ((onTree e x0 f P (permData D σ) u).full c) plain z
            (fun i => a (σ i)) n
          = fun i => xN ((onTree e x0 f P D u).full c) plain z a n (σ i) := by
        funext i
        show xN (permTree ((onTree e x0 f P D u).full c) σ) plain z (fun i => a (σ i)) n i
          = _
        rw [xN_perm]
      rw [hx]
      exact hanon σ _ j
    unfold VotingPower.Decisive VotingPower.weight at hdec ⊢
    have htot : ∑ i, D.rule.weights (xN ((onTree e x0 f P D u).full c) plain z a n) i
        = ∑ j, D.rule.weights
            (xN ((onTree e x0 f P (permData D σ) u).full c) plain z (fun i => a (σ i)) n) j :=
      (Equiv.sum_comp σ _).symm.trans (Finset.sum_congr rfl fun j _ => (hw j).symm)
    have hG : ∑ i ∈ G.image σ,
          D.rule.weights (xN ((onTree e x0 f P D u).full c) plain z a n) i
        = ∑ j ∈ G, D.rule.weights
            (xN ((onTree e x0 f P (permData D σ) u).full c) plain z (fun i => a (σ i)) n) j := by
      rw [Finset.sum_image (fun x _ y _ hxy => σ.injective hxy)]
      exact Finset.sum_congr rfl fun j _ => (hw j).symm
    rw [htot, hG]
    exact hdec
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
    exact gains_perm (hgains j hj)

/-- **Renaming households (PROVED).** If the voting rule is anonymous,
permuting the households together with all their data sends a complete
equilibrium with no last date to a complete equilibrium of the permuted
economy, with the same plan `z` and each household carrying the plan of the
household it was renamed from. The voting rule, the levy rule, technology,
wear, capacity, split limits, shocks and chances do not move. -/
theorem rename (hanon : Anon D.rule) (h : Complete e x0 f P D u c z a) :
    Complete e x0 f P (permData D σ) u c z (fun j => a (σ j)) := by
  obtain ⟨hv, hchain, hsplit⟩ := h
  refine ⟨⟨fun j => (limits_house_perm j (a (σ j))).2 (hv.limits (σ j)),
    fun j n => ?_, fun j b hlim hpos ε hε => ?_, fun n => ?_, fun n => ?_,
    hv.split_mem, hv.share_mem, fun n τ hτ hm => ?_, fun n θ hθ hm => ?_⟩,
    fun n => ?_, fun m n hm => ?_⟩
  · have e1 : (fun i => ((onTree e x0 f P (permData D σ) u).y c z) (σ.symm i))
        = (onTree e x0 f P D u).y c z := by
      funext i k
      show D.ℓ (σ (σ.symm i)) * wgN ((onTree e x0 f P (permData D σ) u).full c) plain z k = _
      rw [Equiv.apply_symm_apply]
      rfl
    rw [cN_house_perm, e1]
    exact hv.pos (σ j) n
  · have e1 : (fun i => ((onTree e x0 f P (permData D σ) u).y c z) (σ.symm i))
        = (onTree e x0 f P D u).y c z := by
      funext i k
      show D.ℓ (σ (σ.symm i)) * wgN ((onTree e x0 f P (permData D σ) u).full c) plain z k = _
      rw [Equiv.apply_symm_apply]
      rfl
    have hval := hv.best (σ j) b ((limits_house_perm j b).1 hlim)
      (fun n => by rw [← e1, ← cN_house_perm]; exact hpos n) ε hε
    refine hval.mono fun N hN => ?_
    rw [valN_perm, valN_perm, e1]
    exact hN
  · rw [hv.clear n]
    exact (Equiv.sum_comp σ fun j => a j n).symm
  · have := hv.build n
    rwa [show capOut ((onTree e x0 f P (permData D σ) u).full c) plain z n
        = capOut ((onTree e x0 f P D u).full c) plain z n from capOut_perm plain z n]
  · have hm' := moves_perm hanon hm
    have e1 : (fun i => ySplit ((onTree e x0 f P (permData D σ) u).full c) plain z
          (fun i => a (σ i)) n τ (σ.symm i))
        = ySplit ((onTree e x0 f P D u).full c) plain z a n τ := by
      funext i k
      show ySplit (permTree ((onTree e x0 f P D u).full c) σ) plain z (fun i => a (σ i))
          n τ (σ.symm i) k = _
      rw [ySplit_perm, Equiv.apply_symm_apply]
    rw [e1] at hm'
    exact hv.split_unbeaten n τ hτ hm'
  · have hm' := moves_perm hanon hm
    have e1 : (fun i => yInv ((onTree e x0 f P (permData D σ) u).full c) plain z
          (fun i => a (σ i)) n θ (σ.symm i))
        = yInv ((onTree e x0 f P D u).full c) plain z a n θ := by
      funext i k
      show yInv (permTree ((onTree e x0 f P D u).full c) σ) plain z (fun i => a (σ i))
          n θ (σ.symm i) k = _
      rw [yInv_perm, Equiv.apply_symm_apply]
    rw [e1] at hm'
    exact hv.invest_unbeaten n θ hθ hm'
  · obtain ⟨hlinks, hevent, hiff, hclosed⟩ := hchain n
    refine ⟨?_, hevent, hiff, fun hc => ?_⟩
    · show NodeLinks (permTree (voteOn (itree St) ihl e x0 f P D u fun _ => c) σ) z
        (fun i => a (σ i)) n
      exact nodeLinks_perm hlinks
    · have := hclosed hc
      show VoteClosed x0 e f ihl (permTree (voteOn (itree St) ihl e x0 f P D u fun _ => c) σ)
        z (fun i => a (σ i)) n
      exact voteClosed_perm this
  · have := hsplit m n hm
    show VoteSplit ihl e x0 f u (permTree (voteOn (itree St) ihl e x0 f P D u fun _ => c) σ)
      z (fun i => a (σ i)) m n
    exact voteSplit_perm this

end Rename

/-! ## The witness on the core economy -/

/-- **Same rules on the core economy (PROVED).** In `risk_witness`, the
yearly economy with chosen hours, votes by claims, the tight rule and a cut
with chance `1/4` after every history, one set of numbers binds both
households, and swapping their names (with all their data) is still a
complete equilibrium under the same majority rule. -/
theorem same_rules_witness :
    ∃ (m0 M cT ch : ℝ) (z : Plan (IHist Bool)) (a : Fin 2 → IHist Bool → ℝ),
      0 < m0 ∧ 0 < cT ∧
      Complete shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP
        (hoursD yearG ![1, 0] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule) (1 / 10000) cT z a ∧
      Complete shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP
        (permData (hoursD yearG ![1, 0] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule)
          (Equiv.swap 0 1)) (1 / 10000) cT z (fun j => a (Equiv.swap 0 1 j)) ∧
      ¬ FinancingOpen (stateAt shock canonicalInstitutionalState
        (tightRule canonicalInstitutionalState) [true]) := by
  obtain ⟨m0, M, cT, ch, z, a, h1, h2, hc, -, -, -, hcut⟩ := risk_witness
  exact ⟨m0, M, cT, ch, z, a, h1, h2, hc,
    rename majorityRule_anon hc, hcut⟩

/-! ## NEGATIVE: a rule that names a household -/

/-- A voting rule that counts household `j₀`'s share double. -/
def namedRule (j₀ : Fin 2) : VotingRulesOnMenu.VotingRule (Fin 2) where
  weights := fun x j => if j = j₀ then 2 * x j else x j
  quota := 1 / 2
  weights_nonneg := fun x hx j => by
    by_cases hj : j = j₀ <;> simp [hj, hx j]

/-- **NEGATIVE: a named household (PROVED).** The rule that counts household
`0`'s share double is not anonymous, and at two equal shareholdings
household `0` alone is decisive while household `1` alone is not. Swapping
the names changes who decides, so `rename` cannot drop `Anon`. -/
theorem named_rule_NEGATIVE :
    ¬ Anon (namedRule 0) ∧
    VotingPower.Decisive ((namedRule 0).weights ![1, 1]) (namedRule 0).quota {0} ∧
    ¬ VotingPower.Decisive ((namedRule 0).weights ![1, 1]) (namedRule 0).quota {1} := by
  refine ⟨fun h => ?_, ?_, ?_⟩
  · have := h (Equiv.swap 0 1) ![1, 1] 0
    norm_num [namedRule] at this
  · norm_num [VotingPower.Decisive, VotingPower.weight, namedRule, Fin.sum_univ_two]
  · norm_num [VotingPower.Decisive, VotingPower.weight, namedRule, Fin.sum_univ_two]

end CompleteLoopSameRules

#print axioms CompleteLoopSameRules.rules_bind_all
#print axioms CompleteLoopSameRules.majorityRule_anon
#print axioms CompleteLoopSameRules.rename
#print axioms CompleteLoopSameRules.same_rules_witness
#print axioms CompleteLoopSameRules.named_rule_NEGATIVE
