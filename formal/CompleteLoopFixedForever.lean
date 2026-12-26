/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopFixedCatch
import CompleteLoopFixedTree
import CompleteLoopFixedLoan

/-!
# Loans with a fixed interest, with real shocks and no last date

This is a comparison. The core has no loan with a fixed interest. Here households may also lend and owe a payment
that is the same at every shock. The question is whether the core's economy still has an equilibrium then, with
risk, closures and votes.

## PROVED

- `fixed_small_limits`: technology, patience, labour, the bound on the levy and a bound on closures in a row give one band
  for capital and one `ε > 0`. They serve every finite set of shocks and its tree with no last date, and every limit on
  what is due up to `ε` times a household's least labour. For each there is a vote equilibrium with claims,
  loans and a price for the loans at every node (`CompleteLoopFixedLoan.VoteEqX`). Loans add up to zero. All are paid, at every shock.
- `fixed_limit`: how it is reached. Equilibria on trees cut at later and later dates have a limit. The dislike of loans,
  the top on lending, the smoothing of ballots and the part of labour shared alike go away together with the last date.
- `vote_of_limit`: the limit is a vote equilibrium. Best plans and the slopes of the ballots are enough for it.
- `price_pos`: where financing is open a loan has a price above zero.
- `interest_ge_worst`: if somebody lends at a node, the return on claims is no better than the interest at one of the next nodes.
- `no_free`: no plan within the limits eats as much as a best one everywhere and more somewhere.

## What this says

A loan with a fixed interest does not break the core's economy when the limits on it are small. The payment does not
move with the harvest, so the one who owes carries that risk. Votes go with claims, and a loan gives none.

## Limits

- With every limit at zero this gives back the core (`CompleteLoopFixedLoan.zero_is_core_fixed`). So the theorem alone does not show that
  anybody owes. That is `CompleteLoopFixedUsed.somebody_owes`.
- The limit is on what is due, not on the goods borrowed now. It is so small that it can be paid from pay alone after
  every shock. So nobody fails to pay, and what happens after a failure is not treated here.
- `ε` is above zero, but its size is not worked out.
- The interest is a comparison only. Nothing in the core uses it.
-/

namespace CompleteLoopFixedForever

open Finset Filter Topology
open CompleteLoopTree CompleteLoopTreeInf CompleteLoopVoteTree CompleteLoopVoteTreeHouse CrraGeneralSigma
  CompleteLoopNodeRange CompleteLoopVoteTreeRange CompleteLoopTreeRange CompleteLoopVoteTreeCut
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par crraE crraE_eq dat dsum_eq)
open CompleteLoopVoteBallot (sg clamp)
open CompleteLoopBorrowFloor CompleteLoopBorrowTree CompleteLoopBorrowForever CompleteLoopFixedLoan
  CompleteLoopFixedHouse CompleteLoopFixedTree CompleteLoopFixedCatch

universe u

variable {S : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-! ## Plans on later and later cuts have a limit -/

section Cuts

variable [Fintype S] [DecidableEq S] [Nonempty S] {W : VInf S I κ J} {lbar m0 M cT ch : ℝ} {k : ℕ}
  {zT : ∀ T, Plan (Hist S T)}

omit [DecidableEq S] in
/-- **A limit of decisions and profiles (PROVED).** Decisions stay in the band and `F` stays below `B` before the last
date. Then along a subsequence all converge node by node, and the numbers of the cuts converge to those of the
whole tree. -/
theorem cuts_tend {K : Type*} [Countable K] {F : ∀ T, K → Hist S T → ℝ} {B : ℝ}
    (hb : VoteBase W.toVData lbar) (hm0 : 0 < m0) (hmM : m0 ≤ M) (hB : 0 ≤ B)
    (hyp : ∀ T, VHypT (W.cut T cT) lbar M ch (fun _ => m0))
    (hbd : ∀ T n, Inner (W.cut T cT) n → m0 ≤ zT T n 0 ∧ zT T n 0 ≤ M)
    (hbox : ∀ T, ∃ MM, zT T ∈ ZBox (W.cut T cT) MM ch)
    (hF : ∀ T i (m : Hist S T), m.1.val < T → F T i m ∈ Set.Icc (-B) B) :
    ∃ (φ : ℕ → ℕ) (z : Plan (IHist S)) (f : K → IHist S → ℝ) (zc : ℕ → Plan (IHist S)), StrictMono φ ∧
      (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ z ∈ ZBox (W.full cT) M ch ∧
      (∀ i n, Tendsto (fun q => ext (φ q) (F (φ q) i) n) atTop (𝓝 (f i n))) ∧
      (∀ n i, Tendsto (fun q => zc q n i) atTop (𝓝 (z n i))) ∧ (∀ q, zc q ∈ ZBox (W.full cT) M ch) ∧
      ∀ q (m : Hist S (φ q)), m.1.val < φ q → Agree (zT (φ q)) (zc q) m0 M m := by
  have hmem : ∀ T (m : Hist S T), m.1.val < T → ∀ i, zT T m i ∈
      Set.Icc (W.zlo m0 cT (emb T m) i) (W.zhi M ch (emb T m) i) := fun T m hm i => by
    have h1 := hbd T m (inner_cut hm)
    obtain ⟨MM, h2⟩ := hbox T
    fin_cases i
    · exact h1
    · exact (h2 m).2.1
    · exact (h2 m).2.2.1
    · exact (h2 m).2.2.2
  set zE : ℕ → Plan (IHist S) := fun T n i =>
    if hn : n.1 < T then zT T (cutN T n hn.le) i else W.zlo m0 cT n i with hzE
  set aE : ℕ → K → IHist S → ℝ := fun T j n =>
    if hn : n.1 < T then F T j (cutN T n hn.le) else 0 with haE
  let r0 : Hist S 0 := ⟨⟨0, Nat.succ_pos 0⟩, Fin.elim0⟩
  have hlohi : ∀ n i, W.zlo m0 cT n i ≤ W.zhi M ch n i := by
    intro n i
    fin_cases i
    · exact hmM
    · exact (hyp 0).cl_le r0
    · exact W.keep.lo_le hb.tlo_le n
    · show (0 : ℝ) ≤ 1; norm_num
  have hzEm : ∀ T n i, zE T n i ∈ Set.Icc (W.zlo m0 cT n i) (W.zhi M ch n i) := fun T n i => by
    simp only [hzE]
    split_ifs with hn
    · exact hmem T (cutN T n hn.le) hn i
    · exact ⟨le_rfl, hlohi n i⟩
  have haEm : ∀ T j n, aE T j n ∈ Set.Icc (-B) B := fun T j n => by
    simp only [haE]
    split_ifs with hn
    · exact hF T j (cutN T n hn.le) hn
    · exact ⟨by linarith, hB⟩
  obtain ⟨φ, hφ, a, z, hzm, hla, hzc⟩ : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (a : K → IHist S → ℝ) (z : Plan (IHist S)),
        (∀ n i, z n i ∈ Set.Icc (W.zlo m0 cT n i) (W.zhi M ch n i)) ∧
        (∀ j n, Tendsto (fun q => aE (φ q) j n) atTop (𝓝 (a j n))) ∧
        ∀ n i, Tendsto (fun q => zE (φ q) n i) atTop (𝓝 (z n i)) := by
    have hK : IsCompact ((Set.pi Set.univ fun _ : K => Set.pi Set.univ fun _ : IHist S =>
        Set.Icc (-B) B) ×ˢ Set.pi Set.univ fun n : IHist S => Set.pi Set.univ fun i : Fin 4 =>
          Set.Icc (W.zlo m0 cT n i) (W.zhi M ch n i)) :=
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).prod
        (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc)
    obtain ⟨⟨a, z⟩, ⟨-, hz⟩, φ, hφ, hl⟩ := hK.tendsto_subseq (x := fun T => (aE T, zE T))
      fun T => ⟨fun j _ n _ => haEm T j n, fun n _ i _ => hzEm T n i⟩
    exact ⟨φ, hφ, a, z, fun n i => hz n trivial i trivial, fun j n =>
      tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ((continuous_fst.tendsto _).comp hl) j) n,
      fun n i => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp hl) n) i⟩
  have hev : ∀ n : IHist S, ∀ᶠ q in atTop, n.1 < φ q := fun n =>
    eventually_atTop.2 ⟨n.1 + 1, fun q hq => lt_of_lt_of_le (show n.1 < q by omega) (hφ.id_le q)⟩
  have hhere : ∀ q (m : Hist S (φ q)), m.1.val < φ q → ∀ i,
      zE (φ q) (emb (φ q) m) i = zT (φ q) m i := fun q m hm i => by
    simp only [hzE]
    rw [dite_eq_left (show (emb (φ q) m).1 < φ q from hm)]; rfl
  have hBox : ∀ {w : Plan (IHist S)}, (∀ n i, w n i ∈ Set.Icc (W.zlo m0 cT n i) (W.zhi M ch n i)) →
      w ∈ ZBox (W.full cT) M ch := fun {w} hw n =>
    ⟨⟨hm0.le.trans (hw n 0).1, (hw n 0).2⟩, hw n 1, hw n 2, hw n 3⟩
  refine ⟨φ, z, a, fun q => zE (φ q), hφ, fun n => hzm n 0, hBox hzm, fun j n => ?_, hzc,
    fun q => hBox (hzEm _), fun q m hq => ⟨hhere q m hq, ⟨(hmem _ m hq 0).1, (hmem _ m hq 0).2⟩, fun p hp => ?_⟩⟩
  · refine (hla j n).congr' ?_
    filter_upwards [hev n] with q hq
    rw [ext_cut _ hq.le]
    simp only [haE]; rw [dite_eq_left hq]
  · have hr : m.1.val = p.1.val + 1 := (histTree S (φ q)).rank_par _ _ hp
    have hp' : p.1.val < φ q := by omega
    exact ⟨hhere q p hp', (hmem _ p hp' 0).1, (hmem _ p hp' 0).2⟩

omit [Fintype S] [DecidableEq S] [Nonempty S] in
/-- Numbers of the whole tree, read in the band, converge to the economy's own. -/
theorem nums_tend {z : Plan (IHist S)} {zc : ℕ → Plan (IHist S)} {f : Plan (IHist S) → ℝ}
    (hzc : ∀ n i, Tendsto (fun q => zc q n i) atTop (𝓝 (z n i))) (hzcB : ∀ q, zc q ∈ ZBox (W.full cT) M ch)
    (hzB : z ∈ ZBox (W.full cT) M ch) (hf : ContinuousOn f (ZBox (W.full cT) M ch)) :
    Tendsto (fun q => f (zc q)) atTop (𝓝 (f z)) :=
  (hf z hzB).tendsto.comp (tendsto_nhdsWithin_iff.2
    ⟨tendsto_pi_nhds.2 fun n => tendsto_pi_nhds.2 fun i => hzc n i, Eventually.of_forall hzcB⟩)

end Cuts

/-! ## The limit is an equilibrium with loans -/

section Limit

variable [Fintype S] {W : VInf S I κ J}

/-- **What the limits on loans have to meet, with no last date.** What `j` may owe is at most `ε` times its least
labour, and no loan is made while financing is shut. -/
structure DueOK (W : VInf S I κ J) (ε : ℝ) (D : I → IHist S → ℝ) : Prop where
  nonneg : ∀ j n, 0 ≤ D j n
  small : ∀ j n, D j n ≤ ε * (W.lq * W.ℓ j)
  shut : ∀ n, W.kap n = 0 → ∀ j, D j n = 0

open Classical in
/-- The top on lending on the tree cut at `T`. It grows with `T`. -/
noncomputable def capU (W : VInf S I κ J) (T : ℕ) (n : Hist S T) : ℝ :=
  if n.1.val < T ∧ W.kap (emb T n) ≠ 0 then (T : ℝ) else 0

omit [Fintype S] in
theorem cut_due [Nonempty S] {ε : ℝ} {D : I → IHist S → ℝ} (l : DueOK W ε D) (hε : 0 ≤ ε) (hℓ : ∀ j, 0 ≤ W.ℓ j)
    (T : ℕ) (c : ℝ) : SmallDue (W.cut T c) ε (cutS D T) (capU W T) where
  nonneg := fun j n => by
    unfold cutS; split_ifs
    · exact l.nonneg j _
    · exact le_rfl
  top := fun n => by
    unfold capU; split_ifs
    · exact Nat.cast_nonneg T
    · exact le_rfl
  small := fun j n => by
    unfold cutS; split_ifs
    · exact l.small j _
    · exact mul_nonneg hε (mul_nonneg W.keep.lq_pos.le (hℓ j))
  shut := fun n hn => by
    have h : ¬ (n.1.val < T ∧ W.kap (emb T n) ≠ 0) := fun ⟨h1, h2⟩ => by
      rcases hn with hn | hn
      · exact h2 hn
      · exact hn (inner_cut h1)
    refine ⟨by unfold capU; exact ite_eq_right h, fun j => ?_⟩
    unfold cutS
    split_ifs with h1
    · exact l.shut _ (by_contra fun h2 => h ⟨h1, h2⟩) j
    · rfl

omit [Fintype S] in
/-- Meals in the two ways they are written. -/
theorem cN_ct {c : ℝ} (r q : IHist S → ℝ) (y d : I → IHist S → ℝ) (j : I) (b : IHist S → ℝ) (n : IHist S) :
    cN (W.house c) r (yF q d y) j b n = ct (W.house c) r (fun _ => y j) q j (b, d j) n := by
  rw [ct_eq]
  unfold cN yF
  have : bef (itree S) d j n = bef (W.house c).tr (fun _ : I => d j) j n := by
    unfold bef; rfl
  rw [this]; ring

/-- The marginal utility of `j` at the meals with loans. -/
noncomputable def mX (W : VInf S I κ J) (c : ℝ) (q : IHist S → ℝ) (z : Plan (IHist S)) (a d : I → IHist S → ℝ)
    (j : I) (n : IHist S) : ℝ :=
  (W.house c).π j n * cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n ^ (-W.σ j)

/-- **The ballots through their slopes, with fixed loans.** Votes go with claims. A loan gives none. -/
structure SlopesX (W : VInf S I κ J) (c : ℝ) (q : IHist S → ℝ) (z : Plan (IHist S)) (a d : I → IHist S → ℝ) : Prop where
  split_up : ∀ n G, VotingPower.Decisive ((W.rl n).weights (vw (W.full c) plain z a n)) (W.rl n).quota G →
    (∀ i ∈ G, 0 < W.lab i n - xN (W.full c) plain z a n i) → z n 2 = W.hi n
  split_down : ∀ n G, VotingPower.Decisive ((W.rl n).weights (vw (W.full c) plain z a n)) (W.rl n).quota G →
    (∀ i ∈ G, W.lab i n - xN (W.full c) plain z a n i < 0) → z n 2 = W.lo n
  invest_up : ∀ n G, VotingPower.Decisive ((W.rl n).weights (vw (W.full c) plain z a n)) (W.rl n).quota G →
    (∀ i ∈ G, 0 < dInvAt W c z a (mX W c q z a d) n i) → z n 3 = 1
  invest_down : ∀ n G, VotingPower.Decisive ((W.rl n).weights (vw (W.full c) plain z a n)) (W.rl n).quota G →
    (∀ i ∈ G, dInvAt W c z a (mX W c q z a d) n i < 0) → z n 3 = 0

/-- **Claims `a` and loans `d` are a best plan of `j`, with no last date.** It keeps the limits, eats something at every
node, and catches up with every rival that does so. What is due is at most `D n`. -/
def BestX (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S)) (q D : IHist S → ℝ) (j : I) (a d : IHist S → ℝ) : Prop :=
  Limits (W.house c) j a ∧ (∀ n, -D n ≤ d n ∧ (¬ W.kap n ≠ 0 → d n = 0)) ∧
    (∀ n, 0 < ct (W.house c) (W.r c z) (fun _ => W.y c z j) q j (a, d) n) ∧
    ∀ b e, Limits (W.house c) j b → (∀ n, -D n ≤ e n ∧ (¬ W.kap n ≠ 0 → e n = 0)) →
      (∀ n, 0 < ct (W.house c) (W.r c z) (fun _ => W.y c z j) q j (b, e) n) → ∀ ε > 0, ∀ᶠ N in atTop,
      dsum N (fun n => (W.house c).π j n * crraUtility (W.σ j)
          (ct (W.house c) (W.r c z) (fun _ => W.y c z j) q j (b, e) n))
        ≤ dsum N (fun n => (W.house c).π j n * crraUtility (W.σ j)
          (ct (W.house c) (W.r c z) (fun _ => W.y c z j) q j (a, d) n)) + ε

/-- **The limit of equilibria on the cuts (PROVED).** All devices of the proof go away together: the last date, the
dislike of loans, the top on lending, the smoothing of ballots and the part of labour shared alike. -/
theorem fixed_limit [DecidableEq S] [Nonempty S] [Nonempty I] {lbar ε R wl m0 M cT ch : ℝ} {k : ℕ}
    {D : I → IHist S → ℝ} (hb : VoteBase W.toVData lbar) (h : InfOK W lbar k)
    (hj : ∀ j, 0 < W.ℓ j ∨ W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1) (hm0 : 0 < m0)
    (hmM : m0 ≤ M) (hε : 0 ≤ ε) (hwl : 0 < wl) (hεw : ε ≤ wl) (l : DueOK W ε D)
    (hyp : ∀ T, VHypT (W.cut T cT) lbar M ch (fun _ => m0))
    {kT eT : ℕ → ℝ} (hk0 : ∀ T, 0 < kT T) (hk : Tendsto kT atTop (𝓝 0)) (he : Tendsto eT atTop (𝓝 0))
    (h0 : ∀ T, 0 < eT T) (h1 : ∀ T, eT T ≤ 1 / 2)
    {zT : ∀ T, Plan (Hist S T)} {qT : ∀ T, Hist S T → ℝ} {aT dT : ∀ T, I → Hist S T → ℝ}
    (hvT : ∀ T, FixT (mix (W.cut T cT) (eT T) (h0 T) (h1 T)) plain (zT T) (qT T) (aT T) (dT T) (cutS D T)
      (capU W T) (kT T) T)
    (hbd : ∀ T n, Inner (W.cut T cT) n → m0 ≤ zT T n 0 ∧ zT T n 0 ≤ M)
    (hbox : ∀ T, ∃ MM, zT T ∈ ZBox (W.cut T cT) MM ch)
    (hnb : ∀ T n, (1 - W.P.δ ≤ (nums (mix (W.cut T cT) (eT T) (h0 T) (h1 T)) plain (zT T)).1 n ∧
        (nums (mix (W.cut T cT) (eT T) (h0 T) (h1 T)) plain (zT T)).1 n ≤ R) ∧
      ∀ j, W.lq * W.ℓ j * wl ≤ (nums (mix (W.cut T cT) (eT T) (h0 T) (h1 T)) plain (zT T)).2 j n) :
    ∃ (z : Plan (IHist S)) (q : IHist S → ℝ) (a d : I → IHist S → ℝ),
      (∀ n, 0 ≤ q n ∧ q n ≤ 1 / (1 - W.P.δ)) ∧
      (∀ j, BestX W cT z q (D j) j (a j) (d j)) ∧
      (∀ n, z n 0 = ∑ j, a j n) ∧ (∀ n, ∑ j, d j n = 0) ∧ (∀ n, z n 1 = capOut (W.full cT) plain z n) ∧
      (∀ j n, W.lq * W.ℓ j * wl ≤ W.y cT z j n) ∧
      SlopesX W cT q z a d ∧ (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ z ∈ ZBox (W.full cT) M ch := by
  classical
  have hfull := full_hyp h hyp
  have hlq := W.keep.lq_pos
  have hd0 : 0 < 1 - W.P.δ := by linarith [hb.δ_lt_one]
  have hlℓ : ∀ j, 0 ≤ W.lq * W.ℓ j := fun j => mul_nonneg hlq.le (hb.ℓ_nonneg j)
  have hDsum : ∀ n, ∑ j, D j n ≤ ε := fun n => by
    refine (sum_le_sum fun j _ => l.small j n).trans ?_
    rw [← mul_sum, ← mul_sum, show ∑ j, W.ℓ j = 1 from hb.ℓ_sum, mul_one]
    exact mul_le_of_le_one_right hε W.keep.lq_le
  have hDle : ∀ j n, D j n ≤ ε := fun j n =>
    (single_le_sum (f := fun j => D j n) (fun i _ => l.nonneg i n) (mem_univ j)).trans (hDsum n)
  set F : ∀ T, (I ⊕ I) ⊕ Unit → Hist S T → ℝ := fun T i => match i with
    | .inl (.inl j) => aT T j
    | .inl (.inr j) => dT T j
    | .inr _ => qT T with hF
  set B := M + ε + 1 / (1 - W.P.δ) with hB
  have hq0 : 0 ≤ 1 / (1 - W.P.δ) := (one_div_pos.mpr hd0).le
  have hM0 : 0 ≤ M := hm0.le.trans hmM
  have hdlo : ∀ T j (m : Hist S T), m.1.val < T → -D j (emb T m) ≤ dT T j m := fun T j m hm => by
    have h2 : -cutS D T j m ≤ dT T j m := (((hvT T).best j).2.1 m).1
    rwa [cutS_in hm] at h2
  obtain ⟨φ, z, f, zc, hφ, hband, hzB, hfl, hzc, hzcB, hAg⟩ := cuts_tend (W := W) (F := F) (B := B) hb hm0 hmM
    (by linarith) hyp hbd hbox fun T i m hm => by
      rcases i with (j | j) | -
      · have h2 : 0 ≤ aT T j m := (((hvT T).best j).1 m).1
        have h3 := (hvT T).clear m
        have h4 := single_le_sum (f := fun i => aT T i m) (fun i _ => (((hvT T).best i).1 m).1) (mem_univ j)
        have h5 := (hbd T m (inner_cut hm)).2
        show aT T j m ∈ _
        constructor <;> linarith
      · have h2 := hdlo T j m hm
        have h3 : dT T j m + D j (emb T m) ≤ ∑ i, (dT T i m + D i (emb T m)) :=
          single_le_sum (f := fun i => dT T i m + D i (emb T m))
            (fun i _ => by linarith [hdlo T i m hm]) (mem_univ j)
        rw [sum_add_distrib, (hvT T).loans m, zero_add] at h3
        have h4 := hDle j (emb T m)
        have h5 := hDsum (emb T m)
        have h6 := l.nonneg j (emb T m)
        show dT T j m ∈ _
        constructor <;> linarith
      · have h2 := (hvT T).price m
        have h3 : qT T m ≤ 1 / (1 - W.P.δ) := h2.2
        have h4 : 0 ≤ qT T m := h2.1
        show qT T m ∈ _
        constructor <;> linarith
  set a : I → IHist S → ℝ := fun j => f (.inl (.inl j)) with had
  set d : I → IHist S → ℝ := fun j => f (.inl (.inr j)) with hdd
  set q : IHist S → ℝ := f (.inr ()) with hqd
  have ha : ∀ j n, Tendsto (fun t => CompleteLoopTreeInf.ext (φ t) (aT (φ t) j) n) atTop (𝓝 (a j n)) := fun j n =>
    hfl (.inl (.inl j)) n
  have hd : ∀ j n, Tendsto (fun t => CompleteLoopTreeInf.ext (φ t) (dT (φ t) j) n) atTop (𝓝 (d j n)) := fun j n =>
    hfl (.inl (.inr j)) n
  have hq : ∀ n, Tendsto (fun t => CompleteLoopTreeInf.ext (φ t) (qT (φ t)) n) atTop (𝓝 (q n)) := fun n =>
    hfl (.inr ()) n
  set V : ∀ T, VTree (Hist S T) I κ J := fun T => mix (W.cut T cT) (eT T) (h0 T) (h1 T) with hV
  set ρ : IHist S → ℝ → ℝ := hold (fun _ => m0) M with hρ
  have hev : ∀ (n : IHist S) (i : ℕ), ∀ᶠ t in atTop, n.1 + i < φ t := fun n i =>
    eventually_atTop.2 ⟨n.1 + i + 1, fun t ht => lt_of_lt_of_le (show n.1 + i < t by omega) (hφ.id_le t)⟩
  have hr' : ∀ n, Inner (W.full cT) n → m0 ≤ z n 0 ∧ z n 0 ≤ M := fun n _ => hband n
  obtain ⟨hnp, hcp⟩ := nums_hold_plain (V := W.full cT) (ψ := fun _ => m0) (M := M) (z := z) hr'
  have hkp := kN_plain (V := W.full cT) hr'
  obtain ⟨hxp, -, -, -⟩ := marg_hold_plain (W := W) (c := cT) (a := a) hband
  -- numbers of the cuts
  have hrl : ∀ n, Tendsto (fun t => CompleteLoopTreeInf.ext (φ t) (nums (V (φ t)) plain (zT (φ t))).1 n) atTop
      (𝓝 (W.r cT z n)) := fun n => by
    have t2 := nums_tend hzc hzcB hzB (continuousOn_pi.mp (nums_cont (MM := M) hfull).fst n)
    rw [hnp] at t2
    refine t2.congr' ?_
    filter_upwards [hev n 0] with t ht
    have ht' : n.1 < φ t := by omega
    rw [ext_cut _ ht'.le]
    exact (nums_loc (hAg t (cutN (φ t) n ht'.le) ht') ht').1
  have hlabT : ∀ j n, Tendsto (fun t => (1 - eT (φ t)) * W.lab j n + eT (φ t) / Fintype.card I) atTop
      (𝓝 (W.lab j n)) := fun j n => by
    have h2 := he.comp hφ.tendsto_atTop
    have h3 := ((h2.const_sub 1).mul_const (W.lab j n)).add (h2.div_const (Fintype.card I : ℝ))
    rw [sub_zero, one_mul, zero_div, add_zero] at h3
    exact h3
  have hyl : ∀ j n, Tendsto (fun t => CompleteLoopTreeInf.ext (φ t) ((nums (V (φ t)) plain (zT (φ t))).2 j) n) atTop
      (𝓝 (W.y cT z j n)) := fun j n => by
    have t2 := nums_tend hzc hzcB hzB (wgN_cont (MM := M) hfull n)
    have t3 := (hlabT j n).mul t2
    have e1 : W.lab j n * wgN (W.full cT) ρ z n = W.y cT z j n := by
      show (nums (W.full cT) ρ z).2 j n = _
      rw [hnp]; rfl
    rw [e1] at t3
    refine t3.congr' ?_
    filter_upwards [hev n 0] with t ht
    have ht' : n.1 < φ t := by omega
    rw [ext_cut _ ht'.le]
    have h3 : wgN (W.full cT) ρ (zc t) n = wgN (W.cut (φ t) cT) plain (zT (φ t)) (cutN (φ t) n ht'.le) :=
      wgN_loc (hAg t (cutN (φ t) n ht'.le) ht')
    rw [h3]; rfl
  -- best plans
  have hplan : ∀ j, BestX W cT z q (D j) j (a j) (d j) := fun j => by
    have hy0 : 0 ≤ W.lq * W.ℓ j * wl := mul_nonneg (hlℓ j) hwl.le
    obtain ⟨pl, low, Q, hp1, hp2, hp3, hp4⟩ := safe_plan hb h cT (yl := W.lq * W.ℓ j * wl)
      (fun e => mul_pos (mul_pos hlq e) hwl) hy0 (hj j)
    exact catch_loans (E := W.house cT) (j := j) (σ := W.σ j) rfl (hb.σ_gt_one j)
      (fun n => mul_pos (pow_pos (hb.reg.β_pos j) _) (h.pr_pos n))
      (mul_nonneg (hb.x0_nonneg j) hb.reg.K0_pos.le) hd0.le hφ
      (rT := fun T => (nums (V T) plain (zT T)).1) (qT := qT) (aT := fun T => aT T j) (dT := fun T => dT T j)
      (DT := fun T => cutS D T j) (UT := capU W) (yT := fun T => (nums (V T) plain (zT T)).2) (kT := kT)
      (fun T n => hd0.le.trans (hnb T n).1.1) (fun T => (hk0 T).le) hk (fun T => (hvT T).best j)
      (D := D j) (opn := fun n => W.kap n ≠ 0) (l.nonneg j)
      (fun T n hn ho => ⟨cutS_in hn, by unfold capU; rw [ite_eq_left ⟨hn, ho⟩]⟩)
      (fun T n hn => by
        have h2 := (cut_due l hε hb.ℓ_nonneg T cT).shut n (by
          by_cases h3 : W.kap (emb T n) = 0
          · exact Or.inl h3
          · refine Or.inr fun ⟨m, hm⟩ => hn ⟨?_, h3⟩
            have h4 : m.1.val = n.1.val + 1 := (histTree S T).rank_par _ _ hm
            have := m.1.isLt; omega)
        exact ⟨h2.2 j, h2.1⟩)
      (fun T n => by
        refine le_trans ?_ ((hnb T n).2 j)
        unfold bef
        rcases (itree S).par (emb T n) with _ | m
        · exact hy0
        · have := mul_le_mul_of_nonneg_left hεw (hlℓ j)
          show D j m ≤ _
          linarith [l.small j m])
      (r := W.r cT z) (y := W.y cT z j) (q := q) (a := a j) (d := d j) hrl (hyl j) hq (ha j) (hd j)
      hp1 hp2 (fun T n => hp3 _ _ _ (hnb T n).1.1 ((hnb T n).2 j)) hp4
  have hylow : ∀ j n, W.lq * W.ℓ j * wl ≤ W.y cT z j n := fun j n => by
    refine ge_of_tendsto (hyl j n) ?_
    filter_upwards [hev n 0] with t ht
    rw [ext_cut _ (by omega)]
    exact (hnb _ _).2 j
  have hsumt : ∀ {g : ∀ T, I → Hist S T → ℝ} {g0 : I → IHist S → ℝ} {v : ℕ → ℝ} {v0 : ℝ} (n : IHist S),
      (∀ j, Tendsto (fun t => CompleteLoopTreeInf.ext (φ t) (g (φ t) j) n) atTop (𝓝 (g0 j n))) →
      Tendsto v atTop (𝓝 v0) →
      (∀ t (hn : n.1 < φ t), v t = ∑ j, g (φ t) j (cutN (φ t) n hn.le)) → v0 = ∑ j, g0 j n :=
    fun {g g0 v v0} n hg hv0 hgv => by
      refine tendsto_nhds_unique hv0 ((tendsto_finsetSum univ fun j _ => hg j).congr' ?_)
      filter_upwards [hev n 0] with t ht
      have ht' : n.1 < φ t := by omega
      rw [hgv t ht']
      exact sum_congr rfl fun j _ => ext_cut _ ht'.le
  have hclear : ∀ n, z n 0 = ∑ j, a j n := fun n =>
    hsumt (g := aT) n (fun j => ha j n) (hzc n 0) fun t ht =>
      ((hAg t (cutN (φ t) n ht.le) ht).here 0).trans ((hvT _).clear _)
  have hloans : ∀ n, ∑ j, d j n = 0 := fun n =>
    (hsumt (g := dT) n (fun j => hd j n) (tendsto_const_nhds (x := (0 : ℝ))) fun t ht =>
      ((hvT (φ t)).loans _).symm).symm
  have hbuild : ∀ n, z n 1 = capOut (W.full cT) plain z n := fun n => by
    have hco := nums_tend hzc hzcB hzB (capOut_cont (MM := M) hfull n)
    rw [hcp] at hco
    refine tendsto_nhds_unique (hzc n 1) (hco.congr' ?_)
    filter_upwards [hev n 0] with t ht
    have ht' : n.1 < φ t := by omega
    refine Eq.trans ?_ (((hAg t (cutN (φ t) n ht'.le) ht').here 1).trans ((hvT _).build _)).symm
    exact capOut_loc (hAg t (cutN (φ t) n ht'.le) ht') ht'
  refine ⟨z, q, a, d, fun n => ⟨ge_of_tendsto (hq n) ?_, le_of_tendsto (hq n) ?_⟩, hplan, hclear, hloans, hbuild,
    hylow, ?_, hband, hzB⟩
  · filter_upwards [hev n 0] with t ht
    rw [ext_cut _ (by omega)]; exact ((hvT _).price _).1
  · filter_upwards [hev n 0] with t ht
    rw [ext_cut _ (by omega)]; exact ((hvT _).price _).2
  -- the ballots
  set ac : ℕ → I → IHist S → ℝ := fun t j => CompleteLoopTreeInf.ext (φ t) (aT (φ t) j) with hac
  have hxc : ∀ n j, Tendsto (fun t => xN (W.full cT) ρ (zc t) (ac t) n j) atTop
      (𝓝 (xN (W.full cT) plain z a n j)) := fun n j => by
    rw [← hxp]
    exact (ain_tend _ j n fun p _ => ha j p).div (nums_tend hzc hzcB hzB (kN_cont n)) (kN_pos hfull z n).ne'
  have hvw : ∀ n j, Tendsto (fun t => vw (W.full cT) ρ (zc t) (ac t) n j) atTop
      (𝓝 (vw (W.full cT) plain z a n j)) := fun n j => tendsto_const_nhds.max (hxc n j)
  have hwc : ∀ n j, Tendsto (fun t => (W.rl n).weights (vw (W.full cT) ρ (zc t) (ac t) n) j) atTop
      (𝓝 ((W.rl n).weights (vw (W.full cT) plain z a n) j)) := fun n j =>
    ((W.keep.cont hfull.weights_cont n j).tendsto _).comp (tendsto_pi_nhds.2 (hvw n))
  have hmpp : ∀ k, CompleteLoopVoteTree.mpc (W.full cT) ρ z k = CompleteLoopVoteTree.mpc (W.full cT) plain z k :=
    fun k => by unfold CompleteLoopVoteTree.mpc; rw [hkp]
  have hmpc : ∀ k, Tendsto (fun t => CompleteLoopVoteTree.mpc (W.full cT) ρ (zc t) k) atTop
      (𝓝 (CompleteLoopVoteTree.mpc (W.full cT) plain z k)) := fun k => by
    rw [← hmpp]; exact nums_tend hzc hzcB hzB (mpc_cont hfull k)
  have hbk : ∀ k, Tendsto (fun t => (W.prod.ω - (1 - zc t k 2) * W.lam k)
      * CompleteLoopVoteTree.mpc (W.full cT) ρ (zc t) k) atTop
      (𝓝 ((W.prod.ω - (1 - z k 2) * W.lam k) * CompleteLoopVoteTree.mpc (W.full cT) plain z k)) := fun k =>
    (((((hzc k 2).const_sub 1).mul_const _).const_sub _)).mul (hmpc k)
  set lT : ℕ → I → IHist S → ℝ := fun t j n => (1 - eT (φ t)) * W.lab j n + eT (φ t) / Fintype.card I with hlT
  set g1 : ℕ → I → IHist S → ℝ := fun t j k => xN (W.full cT) ρ (zc t) (ac t) k j
      * ((W.prod.α - zc t k 2 * W.lam k) * CompleteLoopVoteTree.mpc (W.full cT) ρ (zc t) k
        + (W.prod.γ * CompleteLoopVoteTree.mpc (W.full cT) ρ (zc t) k - W.prod.uc))
      + lT t j k * ((W.prod.ω - (1 - zc t k 2) * W.lam k) * CompleteLoopVoteTree.mpc (W.full cT) ρ (zc t) k) with hg1
  have hg1t : ∀ j k, Tendsto (fun t => g1 t j k) atTop (𝓝 (mInc (W.full cT) plain z a k j)) := fun j k =>
    ((hxc k j).mul ((((hzc k 2).mul_const _).const_sub _).mul (hmpc k) |>.add
      (((hmpc k).const_mul _).sub_const _))).add ((hlabT j k).mul (hbk k))
  have hg1e : ∀ t (n : IHist S) (hn : n.1 < φ t) j,
      mInc (V (φ t)) plain (zT (φ t)) (aT (φ t)) (cutN (φ t) n hn.le) j = g1 t j n := fun t n hn j => by
    have hA := hAg t (cutN (φ t) n hn.le) hn
    have e1 : xN (W.full cT) ρ (zc t) (ac t) n j = xN (W.cut (φ t) cT) plain (zT (φ t)) (aT (φ t))
      (cutN (φ t) n hn.le) j := xN_loc hA j
    have e2 : CompleteLoopVoteTree.mpc (W.full cT) ρ (zc t) n
      = CompleteLoopVoteTree.mpc (W.cut (φ t) cT) plain (zT (φ t)) (cutN (φ t) n hn.le) := mpc_loc hA
    have e3 : zc t n 2 = zT (φ t) (cutN (φ t) n hn.le) 2 := hA.here 2
    simp only [hg1]
    rw [e1, e2, e3]; rfl
  set mT : ℕ → I → IHist S → ℝ := fun t j => CompleteLoopTreeInf.ext (φ t)
    (mG (V (φ t)) (cF (V (φ t)) plain (zT (φ t)) (qT (φ t)) (aT (φ t)) (dT (φ t))) j) with hmT
  have hmt : ∀ j n, Tendsto (fun t => mT t j n) atTop (𝓝 (mX W cT q z a d j n)) := fun j n => by
    have t1 := cX_tend (E := W.house cT) (j := j) rfl (rT := fun T => (nums (V T) plain (zT T)).1)
      (yT := fun T => (nums (V T) plain (zT T)).2 j) hrl (hyl j) hq
      (ha j) (hd j) n
    have t2 := (t1.rpow_const (p := -W.σ j) (Or.inl ((hplan j).2.2.1 n).ne')).const_mul ((W.house cT).π j n)
    unfold mX
    rw [cN_ct]
    refine t2.congr' ?_
    filter_upwards [hev n 0] with t ht
    have ht' : n.1 ≤ φ t := by omega
    simp only [hmT]
    rw [ext_cut _ ht']
    have e1 := ct_cut (E := W.house cT) (j := j) rfl (φ t) (nums (V (φ t)) plain (zT (φ t))).1 (qT (φ t))
      (aT (φ t) j) (dT (φ t) j) (nums (V (φ t)) plain (zT (φ t))).2 (cutN (φ t) n ht')
    exact congrArg (fun x => (W.house cT).π j n * x ^ (-W.σ j)) e1.symm
  have hvloc : ∀ t (n : IHist S) (hn : n.1 < φ t), vw (V (φ t)) plain (zT (φ t)) (aT (φ t)) (cutN (φ t) n hn.le)
      = vw (W.full cT) ρ (zc t) (ac t) n := fun t n hn =>
    funext fun j => congrArg (max 0) (xN_loc (hAg t (cutN (φ t) n hn.le) hn) j).symm
  have hsp := fun n G => slopes_limit (N := φ) hφ.tendsto_atTop (W.rl n) (W.keep.quota hfull.quota n)
    (W.keep.lo_le hb.tlo_le n) (hzc n 2) (hzB n).2.2.1 (x := fun t => vw (W.full cT) ρ (zc t) (ac t) n)
    (fun t j => le_max_left _ _) (fun j => le_max_left _ _) (hwc n)
    (d := fun t j => lT t j n - xN (W.full cT) ρ (zc t) (ac t) n j)
    (d0 := fun j => W.lab j n - xN (W.full cT) plain z a n j) (fun j => (hlabT j n).sub (hxc n j)) (by
      filter_upwards [hev n 0] with t ht
      have ht' : n.1 < φ t := by omega
      have hA := hAg t (cutN (φ t) n ht'.le) ht'
      have e1 : zc t n 2 = zT (φ t) (cutN (φ t) n ht'.le) 2 := hA.here 2
      have e2 := (hvT (φ t)).split (cutN (φ t) n ht'.le)
      have e3 : ∀ j, xN (V (φ t)) plain (zT (φ t)) (aT (φ t)) (cutN (φ t) n ht'.le) j
        = xN (W.full cT) ρ (zc t) (ac t) n j := fun j => (xN_loc hA j).symm
      rw [hvloc t n ht'] at e2
      rw [e1]
      exact e2.trans (congrArg (fun x => clamp (W.lo n) (W.hi n) (zT (φ t) (cutN (φ t) n ht'.le) 2 + x))
        (sum_congr rfl fun j _ => congrArg (fun x => (W.rl n).weights (vw (W.full cT) ρ (zc t) (ac t) n) j
          * sg (φ t) (lT t j n - x)) (e3 j)))) (G := G)
  have hin := fun n G => slopes_limit (N := φ) hφ.tendsto_atTop (W.rl n) (W.keep.quota hfull.quota n)
    zero_le_one (hzc n 3) (hzB n).2.2.2 (x := fun t => vw (W.full cT) ρ (zc t) (ac t) n)
    (fun t j => le_max_left _ _) (fun j => le_max_left _ _) (hwc n)
    (d := fun t j => -(mT t j n * xN (W.full cT) ρ (zc t) (ac t) n j)
      + ∑ s, mT t j (ich n s) * g1 t j (ich n s) / W.bc)
    (d0 := dInvAt W cT z a (mX W cT q z a d) n) (fun j => (((hmt j n).mul (hxc n j)).neg).add
      (tendsto_finsetSum _ fun s _ => ((hmt j (ich n s)).mul (hg1t j (ich n s))).div_const _)) (by
      filter_upwards [hev n 1] with t ht
      have ht' : n.1 < φ t := by omega
      have hA := hAg t (cutN (φ t) n ht'.le) ht'
      have e1 : zc t n 3 = zT (φ t) (cutN (φ t) n ht'.le) 3 := hA.here 3
      have e2 := (hvT (φ t)).invest (cutN (φ t) n ht'.le)
      have e3 : ∀ j, dIm (V (φ t)) plain (zT (φ t)) (aT (φ t)) (mG (V (φ t)) (cF (V (φ t)) plain (zT (φ t))
          (qT (φ t)) (aT (φ t)) (dT (φ t)))) (cutN (φ t) n ht'.le) j
        = -(mT t j n * xN (W.full cT) ρ (zc t) (ac t) n j)
          + ∑ s, mT t j (ich n s) * g1 t j (ich n s) / W.bc := fun j => by
        unfold dIm
        have k1 : mT t j n = mG (V (φ t)) (cF (V (φ t)) plain (zT (φ t)) (qT (φ t)) (aT (φ t)) (dT (φ t))) j
          (cutN (φ t) n ht'.le) := ext_cut _ ht'.le
        have k2 : xN (W.full cT) ρ (zc t) (ac t) n j
          = xN (V (φ t)) plain (zT (φ t)) (aT (φ t)) (cutN (φ t) n ht'.le) j := xN_loc hA j
        rw [k1, k2]
        congr 1
        have k3 := children_sum (cutN (φ t) n ht'.le) ht' fun k => mG (V (φ t)) (cF (V (φ t)) plain (zT (φ t))
          (qT (φ t)) (aT (φ t)) (dT (φ t))) j k * mInc (V (φ t)) plain (zT (φ t)) (aT (φ t)) k j / (V (φ t)).bc
        refine Eq.trans (sum_congr rfl fun k _ => ?_) (k3.trans (sum_congr rfl fun s _ => ?_))
        · split_ifs with h1 h2 h2 <;> first | rfl | (exact absurd h1 h2) | (exact absurd h2 h1)
        · have hs : (ich n s).1 < φ t := ht
          have k4 : mT t j (ich n s) = mG (V (φ t)) (cF (V (φ t)) plain (zT (φ t)) (qT (φ t)) (aT (φ t))
            (dT (φ t))) j (cutN (φ t) (ich n s) hs.le) := ext_cut _ hs.le
          rw [k4, ← hg1e t (ich n s) hs j]; rfl
      rw [hvloc t n ht'] at e2
      rw [e1]
      exact e2.trans (congrArg (fun x => clamp 0 1 (zT (φ t) (cutN (φ t) n ht'.le) 3 + x))
        (sum_congr rfl fun j _ => congrArg (fun x => (W.rl n).weights (vw (W.full cT) ρ (zc t) (ac t) n) j
          * sg (φ t) x) (e3 j)))) (G := G)
  exact ⟨fun n G hG => (hsp n G hG).1, fun n G hG => (hsp n G hG).2, fun n G hG => (hin n G hG).1,
    fun n G hG => (hin n G hG).2⟩

end Limit

/-! ## Prices of loans, and what a gain is worth -/

section Use

variable [Fintype S] {W : VInf S I κ J} {c : ℝ} {z : Plan (IHist S)} {q D : IHist S → ℝ} {j : I}
  {a d : IHist S → ℝ}

/-- **Nothing is free at a best plan (PROVED).** No rival eats at least as much at every node and more at one. -/
theorem no_free (hσ : ∀ j, 1 < W.σ j) (hπ : ∀ j n, 0 < (W.house c).π j n) (h : BestX W c z q D j a d)
    {b e : IHist S → ℝ} (hb : Limits (W.house c) j b) (he : ∀ n, -D n ≤ e n ∧ (¬ W.kap n ≠ 0 → e n = 0))
    (hge : ∀ n, ct (W.house c) (W.r c z) (fun _ => W.y c z j) q j (a, d) n
      ≤ ct (W.house c) (W.r c z) (fun _ => W.y c z j) q j (b, e) n) (m : IHist S) :
    ct (W.house c) (W.r c z) (fun _ => W.y c z j) q j (b, e) m
      ≤ ct (W.house c) (W.r c z) (fun _ => W.y c z j) q j (a, d) m := by
  by_contra hlt
  push Not at hlt
  have hσ0 : 0 < W.σ j := by linarith [hσ j]
  set x := fun n => ct (W.house c) (W.r c z) (fun _ => W.y c z j) q j (a, d) n
  set x' := fun n => ct (W.house c) (W.r c z) (fun _ => W.y c z j) q j (b, e) n
  set g : IHist S → ℝ := fun n => (W.house c).π j n * crraUtility (W.σ j) (x' n)
    - (W.house c).π j n * crraUtility (W.σ j) (x n) with hg
  have hg0 : ∀ n, 0 ≤ g n := fun n => by
    rw [hg]
    refine sub_nonneg.mpr (mul_le_mul_of_nonneg_left ?_ (hπ j n).le)
    rcases (hge n).eq_or_lt with h1 | h1
    · exact le_of_eq (congrArg _ h1)
    · exact (crra_strict hσ0 (hσ j).ne' (h.2.2.1 n) h1).le
  have hgm : 0 < g m := sub_pos.mpr (mul_lt_mul_of_pos_left (crra_strict hσ0 (hσ j).ne' (h.2.2.1 m) hlt) (hπ j m))
  obtain ⟨N, h1, h2⟩ := ((h.2.2.2 b e hb he (fun n => (h.2.2.1 n).trans_le (hge n)) (g m / 2) (half_pos hgm)).and
    (eventually_ge_atTop (m.1 + 1))).exists
  have h3 := CompleteLoopBorrowZero.le_dsum hg0 (show m.1 < N by omega)
  rw [hg, dsum_sub] at h3
  linarith

/-- **A loan has a price (PROVED).** Where financing is open the price of a loan is above zero, since one more unit
lent at the price zero is free. -/
theorem price_pos [Nonempty S] (hσ : ∀ j, 1 < W.σ j) (hπ : ∀ j n, 0 < (W.house c).π j n) (h : BestX W c z q D j a d)
    {n : IHist S} (hop : W.kap n ≠ 0) (hq : 0 ≤ q n) : 0 < q n := by
  classical
  refine lt_of_le_of_ne hq fun h0 => ?_
  have key := fun m => ct_change (E := W.house c) (r := W.r c z) (y := fun _ => W.y c z j) (q := q) (j := j)
    (x := (a, d)) n 0 1 m
  have hL : Limits (W.house c) j (fun k => a k + if k = n then 0 else 0) := by simpa using h.1
  have h1 := no_free hσ hπ h hL (e := fun k => d k + if k = n then 1 else 0) (fun k => by
      have := h.2.1 k
      by_cases hk : k = n
      · subst hk; simp only [↓reduceIte]
        exact ⟨by linarith [this.1], fun h1 => absurd hop h1⟩
      · simp only [hk, ↓reduceIte, add_zero]; exact this) (fun m => by
      rw [key m, ← h0]
      split_ifs <;> simp) (ich n (Classical.arbitrary S))
  rw [key, ite_eq_left (show (W.house c).tr.par (ich n _) = some n from ipar_ich _ _),
    ite_eq_right (show ich n (Classical.arbitrary S) ≠ n from fun e => by
      have := congrArg Sigma.fst e; simp [ich] at this)] at h1
  linarith

/-- **The interest is at least the worst return (PROVED).** If somebody lends at a node, then the return on claims is no
better than the interest at one of the next nodes. -/
theorem interest_ge_worst [Nonempty S] (hσ : ∀ j, 1 < W.σ j) (hπ : ∀ j n, 0 < (W.house c).π j n)
    (hδ : W.P.δ ≤ 1) (hD : ∀ n, 0 ≤ D n)
    (h : BestX W c z q D j a d) {n : IHist S} (hq : 0 ≤ q n) (hl : 0 < d n) : ∃ s, q n * W.r c z (ich n s) ≤ 1 := by
  classical
  by_contra hno
  push Not at hno
  have hop : W.kap n ≠ 0 := fun h0 => hl.ne' ((h.2.1 n).2 (not_not.mpr h0))
  have key := fun m => ct_change (E := W.house c) (r := W.r c z) (y := fun _ => W.y c z j) (q := q) (j := j)
    (x := (a, d)) n (q n * d n) (-d n) m
  have hu : 0 ≤ q n * d n := mul_nonneg hq hl.le
  have hL : Limits (W.house c) j (fun k => a k + if k = n then q n * d n else 0) := fun k => by
    refine ⟨?_, fun hk => ?_⟩
    · have := (h.1 k).1; show 0 ≤ a k + (if k = n then q n * d n else 0); split_ifs <;> linarith
    · have h1 : k ≠ n := fun e => hop (e ▸ hk)
      have h2 := (h.1 k).2 hk
      have h3 : ain (W.house c) j a k ≤ ain (W.house c) j (fun k => a k + if k = n then q n * d n else 0) k := by
        unfold ain
        rcases (W.house c).tr.par k with _ | i
        · exact le_rfl
        · show a i ≤ a i + _
          split_ifs <;> linarith
      have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 - (W.house c).dep from sub_nonneg.mpr hδ)
      simp only [h1, ↓reduceIte, add_zero]
      linarith
  have hge : ∀ m, ct (W.house c) (W.r c z) (fun _ => W.y c z j) q j (a, d) m
      ≤ ct (W.house c) (W.r c z) (fun _ => W.y c z j) q j (fun k => a k + if k = n then q n * d n else 0,
        fun k => d k + if k = n then -d n else 0) m := fun m => by
    rw [key m]
    have h1 : 0 ≤ if (W.house c).tr.par m = some n then W.r c z m * (q n * d n) + -d n else 0 := by
      split_ifs with e
      · obtain ⟨s, rfl⟩ := ich_of_par (show (itree S).par m = some n from e)
        have := mul_le_mul_of_nonneg_right (hno s).le hl.le
        linarith
      · exact le_rfl
    have h2 : (if m = n then q n * -d n + q n * d n else 0) = 0 := by split_ifs <;> ring
    linarith
  have h1 := no_free hσ hπ h hL (e := fun k => d k + if k = n then -d n else 0) (fun k => by
      have := h.2.1 k
      by_cases hk : k = n
      · subst hk; simp only [↓reduceIte, add_neg_cancel]
        exact ⟨by linarith [hD k], fun _ => trivial⟩
      · simp only [hk, ↓reduceIte, add_zero]; exact this) hge (ich n (Classical.arbitrary S))
  rw [key, ite_eq_left (show (W.house c).tr.par (ich n _) = some n from ipar_ich _ _),
    ite_eq_right (show ich n (Classical.arbitrary S) ≠ n from fun e => by
      have := congrArg Sigma.fst e; simp [ich] at this)] at h1
  have := mul_lt_mul_of_pos_right (hno (Classical.arbitrary S)) hl
  linarith

/-- The values of a best plan add up to a finite sum. -/
theorem power_sum {lbar wl : ℝ} {k : ℕ} (hb : VoteBase W.toVData lbar) (h : InfOK W lbar k)
    (hj : 0 < W.ℓ j ∨ W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1) (hwl : 0 < wl) (hD : ∀ n, 0 ≤ D n)
    (hr : ∀ n, 1 - W.P.δ ≤ W.r c z n) (hy : ∀ n, W.lq * W.ℓ j * wl ≤ W.y c z j n) (hB : BestX W c z q D j a d) :
    ∃ Q, Tendsto (fun N => dsum N fun n => (W.house c).π j n
      * ct (W.house c) (W.r c z) (fun _ => W.y c z j) q j (a, d) n ^ (1 - W.σ j)) atTop (𝓝 Q) := by
  have hlq := W.keep.lq_pos
  have hs : 0 < W.σ j - 1 := by linarith [hb.σ_gt_one j]
  have hπ : ∀ n, 0 < (W.house c).π j n := fun n => mul_pos (pow_pos (hb.reg.β_pos j) _) (h.pr_pos n)
  obtain ⟨pl, low, Q, hp1, hp2, hp3, hp4⟩ := safe_plan hb h c (yl := W.lq * W.ℓ j * wl)
    (fun e => mul_pos (mul_pos hlq e) hwl) (mul_nonneg (mul_nonneg hlq.le (hb.ℓ_nonneg j)) hwl.le) hj
  have hlow : ∀ n, low n ≤ ct (W.house c) (W.r c z) (fun _ => W.y c z j) q j (pl, fun _ => 0) n := fun n => by
    have h1 := hp3 n _ _ (hr n) (hy n)
    rw [ct_eq]
    have h2 : bef (W.house c).tr (fun _ : I => fun _ => (0 : ℝ)) j n = 0 := by
      unfold bef; rcases (W.house c).tr.par n with _ | m <;> rfl
    simp only [h2]; linarith
  have h1 := hB.2.2.2 pl (fun _ => 0) hp1 (fun n => ⟨neg_nonpos.mpr (hD n), fun _ => rfl⟩)
    (fun n => (hp2 n).trans_le (hlow n)) 1 one_pos
  have hw0 : ∀ n, 0 ≤ (W.house c).π j n * ct (W.house c) (W.r c z) (fun _ => W.y c z j) q j (a, d) n ^ (1 - W.σ j) :=
    fun n => mul_nonneg (hπ n).le (Real.rpow_nonneg (hB.2.2.1 n).le _)
  refine CompleteLoopTreeRangeInfinite.dsum_tendsto hw0 (B := Q + (W.σ j - 1)) fun N => ?_
  obtain ⟨N', h2, h3⟩ := (h1.and (eventually_ge_atTop N)).exists
  refine (dsum_mono hw0 h3).trans ?_
  have e := fun x : IHist S → ℝ => utility_sum ((W.house c).π j) x (W.σ j) N'
  rw [e, e] at h2
  have h4 : dsum N' (fun n => (W.house c).π j n * ct (W.house c) (W.r c z) (fun _ => W.y c z j) q j
      (pl, fun _ => 0) n ^ (1 - W.σ j)) ≤ Q := by
    refine le_trans ?_ (dsum_le_lim (fun n => mul_nonneg (hπ n).le (Real.rpow_nonneg (hp2 n).le _)) hp4 N')
    exact sum_le_sum fun t _ => sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (hp2 _) (hlow _) (by linarith)) (hπ _).le
  have h5 := mul_le_mul_of_nonneg_left (show 1 / (W.σ j - 1) * dsum N' (fun n => (W.house c).π j n
    * ct (W.house c) (W.r c z) (fun _ => W.y c z j) q j (a, d) n ^ (1 - W.σ j))
      ≤ 1 / (W.σ j - 1) * Q + 1 by
    have := mul_le_mul_of_nonneg_left h4 (one_div_pos.mpr hs).le
    linarith) hs.le
  rw [mul_add, ← mul_assoc, ← mul_assoc, mul_one_div_cancel hs.ne', one_mul, one_mul, mul_one] at h5
  exact h5

end Use

/-! ## The headline -/

section Head

variable [Fintype S] {W : VInf S I κ J}

omit [Fintype S] in
/-- Where no loan is made its price does not matter. -/
theorem ct_price {c : ℝ} {r q q' : IHist S → ℝ} {y : I → IHist S → ℝ} {j : I} {b e : IHist S → ℝ}
    (hq : ∀ n, W.kap n ≠ 0 → q' n = q n) (he : ∀ n, ¬ W.kap n ≠ 0 → e n = 0) :
    ct (W.house c) r y q' j (b, e) = ct (W.house c) r y q j (b, e) := by
  funext n
  rw [ct_eq, ct_eq]
  by_cases h : W.kap n ≠ 0
  · rw [hq n h]
  · simp only [he n h, mul_zero]

/-- **From best plans and slopes to a vote equilibrium (PROVED).** The gain of a member from another plan is worth
something at its own marginal utility, loans included. So no decisive group is better off with another ballot. -/
theorem vote_of_limit [Nonempty S] {lbar ε wl m0 M c ch : ℝ} {k : ℕ} {D : I → IHist S → ℝ}
    {z : Plan (IHist S)} {q : IHist S → ℝ} {a d : I → IHist S → ℝ}
    (hb : VoteBase W.toVData lbar) (h : InfOK W lbar k)
    (hj : ∀ j, 0 < W.ℓ j ∨ W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1) (hwl : 0 < wl) (hεw : ε ≤ wl) (l : DueOK W ε D)
    (hfull : VHypT (W.full c) lbar M ch (fun _ => m0)) (hm0 : 0 < m0) (hmK : m0 ≤ W.P.K0)
    (hq : ∀ n, 0 < q n) (hB : ∀ j, BestX W c z q (D j) j (a j) (d j)) (hcl : ∀ n, z n 0 = ∑ j, a j n)
    (hd0 : ∀ n, ∑ j, d j n = 0) (hbu : ∀ n, z n 1 = capOut (W.full c) plain z n)
    (hy : ∀ j n, W.lq * W.ℓ j * wl ≤ W.y c z j n) (hS : SlopesX W c q z a d)
    (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) (hzB : z ∈ ZBox (W.full c) M ch) :
    VoteEqX W (fun j n => q n * D j n) c q z a d := by
  classical
  have hπ : ∀ j n, 0 < (W.house c).π j n := fun j n => mul_pos (pow_pos (hb.reg.β_pos j) _) (h.pr_pos n)
  have hd : 0 ≤ 1 - W.P.δ := sub_nonneg.mpr hb.reg.δ_le_one
  have hDy : ∀ j n m, D j n ≤ W.y c z j m := fun j n m => by
    have h1 := mul_nonneg W.keep.lq_pos.le (hb.ℓ_nonneg j)
    have h2 := mul_le_mul_of_nonneg_right hεw h1
    linarith [l.small j n, hy j m]
  have hr : ∀ n, 1 - W.P.δ ≤ W.r c z n := fun n => by
    have h1 := (ret_mem hfull hzB hm0 (fun n => kFl_ge hfull hmK n) n).1
    rwa [(nums_hold_plain (V := W.full c) (ψ := fun _ => m0) (M := M) (z := z) fun n _ => hband n).1] at h1
  have hplan : ∀ (e : I → IHist S → ℝ) j, LoanPlan W (fun j n => q n * D j n) q e j →
      ∀ n, -D j n ≤ e j n ∧ (¬ W.kap n ≠ 0 → e j n = 0) := fun e j he n => by
    refine ⟨?_, fun h0 => (he n).2 (not_not.mp h0)⟩
    have h1 := (he n).1
    have h2 : q n * -D j n ≤ q n * e j n := by linarith
    exact le_of_mul_le_mul_left h2 (hq n)
  have hval : ∀ (y' : I → IHist S → ℝ) j (p : IHist S → ℝ),
      (∀ n, 0 < cN (W.house c) (W.r c z) y' j p n) → ∀ N, valN (W.at c z y') 0 j p N
        = dsum N fun n => (W.house c).π j n * crraUtility (W.σ j) (cN (W.house c) (W.r c z) y' j p n) :=
    fun y' j p hp N => dsum_congr fun n _ => congrArg _ (crraE_eq (hp n))
  have hpos : ∀ j n, 0 < cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n := fun j n => by
    rw [cN_ct]; exact (hB j).2.2.1 n
  have hmu : ∀ j n, 0 < mX W c q z a d j n := fun j n =>
    mul_pos (hπ j n) (Real.rpow_pos_of_pos (hpos j n) _)
  -- what a rival can add
  have key : ∀ j (b : IHist S → ℝ) (e y' : I → IHist S → ℝ), Limits (W.house c) j b →
      LoanPlan W (fun j n => q n * D j n) q e j → (∀ n, 0 < cN (W.house c) (W.r c z) (yF q e y') j b n) → ∀ ε > 0,
      ∀ᶠ N in atTop, valN (W.at c z (yF q e y')) 0 j b N ≤ valN (W.at c z (yF q d (W.y c z))) 0 j (a j) N + ε
        + dsum N fun n => mX W c q z a d j n * (y' j n - W.y c z j n) := by
    intro j b e y' hbl hel hpc ε' hε
    obtain ⟨Q, hQ⟩ := power_sum hb h (hj j) hwl (l.nonneg j) hr (hy j) (hB j)
    filter_upwards [(hQ.const_sub Q).eventually (gt_mem_nhds (show Q - Q < ε' by linarith))] with N hN
    rw [hval _ j b hpc, hval _ j (a j) (hpos j)]
    have h1 := rival_bound (E := W.house c) (y := W.y c z j) (y' := y' j) rfl (hb.σ_gt_one j) (hπ j)
      (mul_nonneg (hb.x0_nonneg j) hb.reg.K0_pos.le) hd (fun n => hd.trans (hr n)) (l.nonneg j) (fun n => by
        unfold bef
        rcases (itree S).par n with _ | m
        · exact (mul_nonneg (mul_nonneg W.keep.lq_pos.le (hb.ℓ_nonneg j)) hwl.le).trans (hy j n)
        · exact hDy j m n) (hB j).1 (hB j).2.1 (hB j).2.2.1 (hB j).2.2.2 hQ hbl (hplan e j hel)
        (fun n => by rw [← cN_ct]; exact hpc n) N
    simp only [cN_ct]
    unfold mX
    simp only [cN_ct]
    linarith
  have hxp : ∀ n j, 0 ≤ xN (W.full c) plain z a n j := fun n j => by
    refine div_nonneg ?_ ?_
    · unfold ain
      rcases (frame (W.full c) fun j => crraUtility ((W.full c).σ j)).tr.par n with _ | m
      · exact mul_nonneg (hb.x0_nonneg j) hb.reg.K0_pos.le
      · exact ((hB j).1 m).1
    · unfold kN
      rcases (W.full c).tr.par n with _ | m
      · exact hb.reg.K0_pos.le
      · exact hm0.le.trans (hband m).1
  have hvw : vw (W.full c) plain z a = xN (W.full c) plain z a := by
    funext n j; exact max_eq_right (hxp n j)
  have hgain : ∀ {i n y' N0}, (∀ m : IHist S, N0 ≤ m.1 → y' i m = W.y c z i m) →
      GainsX W (fun j n => q n * D j n) c q z a d i n y' →
      0 < dsum N0 fun m => mX W c q z a d i m * (y' i m - W.y c z i m) := by
    intro i n y' N0 h0 hg
    obtain ⟨b, e, h1, h2, -, h3, η, hη, h4⟩ := hg
    obtain ⟨N, ⟨g1, g2⟩, g3⟩ := ((h4.and_eventually (key i b e y' h1 h2 h3 (η / 2) (half_pos hη))).and_eventually
      (eventually_ge_atTop N0)).exists
    rw [dsum_split g3] at g2
    have : dIco N0 N (fun m => mX W c q z a d i m * (y' i m - W.y c z i m)) = 0 := by
      unfold dIco
      refine sum_eq_zero fun t ht => sum_eq_zero fun v _ => ?_
      show _ * (y' i ⟨t, v⟩ - _) = 0
      rw [h0 ⟨t, v⟩ (mem_Ico.1 ht).1, sub_self, mul_zero]
    linarith
  have hz0 : ∀ (j : I) (n : IHist S), bef (W.full c).tr (fun _ _ => (0 : ℝ)) j n = 0 := fun j n => by
    unfold bef; rcases (W.full c).tr.par n with _ | m <;> rfl
  have hl0 : LoanOK (W.full c) lbar M m0 4 (fun _ => m0) fun _ _ => 0 :=
    { nonneg := fun _ _ => le_rfl
      carry := fun j n => by
        rw [hz0, mul_zero, mul_zero]
        exact mul_nonneg (lab_nonneg hfull j n) (low_pos hfull n).le }
  exact
    { price := hq
      safe := fun j n t => by
        show q n * D j n / q n ≤ _
        rw [mul_div_cancel_left₀ _ (hq n).ne']; exact hDy j n _
      limits := fun j => (hB j).1
      loans := fun j n => ⟨by
        have := mul_le_mul_of_nonneg_left ((hB j).2.1 n).1 (hq n).le
        show -(q n * D j n) ≤ _
        linarith, fun h0 => ((hB j).2.1 n).2 (not_not.mpr h0)⟩
      pos := hpos
      best := fun j b e h1 h2 h3 ε' hε => by
        filter_upwards [key j b e (W.y c z) h1 h2 h3 ε' hε] with N hN
        simp only [sub_self, mul_zero] at hN
        have : dsum N (fun _ : IHist S => (0 : ℝ)) = 0 := by unfold dsum; simp
        linarith
      clear := hcl
      loans_clear := hd0
      build := hbu
      split_mem := fun n => (hzB n).2.2.1
      share_mem := fun n => (hzB n).2.2.2
      split_unbeaten := fun n τ hτ ⟨G, hG, hg⟩ => by
        rw [← hvw] at hG
        refine split_no_move_at hmu (fun n G _ h1 h2 => hS.split_up n G h1 h2) (fun n G _ h1 h2 => hS.split_down n G h1 h2)
          hfull hzB hband n τ hτ G hG fun i hi => hgain (fun m hm => ?_) (hg i hi)
        unfold ySplit VInf.y
        rw [ite_eq_right fun e => by rw [e] at hm; omega]; ring
      invest_unbeaten := fun n θ hθ ⟨G, hG, hg⟩ => by
        rw [← hvw] at hG
        refine invest_no_move_at (sl := fun _ _ => 0) hmu hbu (fun j n => by
            rw [hz0, neg_zero]
            unfold ain
            rcases (fr (W.full c)).tr.par n with _ | m
            · exact mul_nonneg (hb.x0_nonneg j) hb.reg.K0_pos.le
            · exact ((hB j).1 m).1)
          (fun n G _ h1 h2 => hS.invest_up n G h1 h2) (fun n G _ h1 h2 => hS.invest_down n G h1 h2)
          hfull hl0 hm0 hmK hzB hband n θ hθ G hG fun i hi => hgain (fun m hm => ?_) (hg i hi)
        unfold yInv VInf.y
        rw [ite_eq_right fun e => by rw [e] at hm; omega,
          ite_eq_right (show ¬ (W.full c).tr.par m = some n from fun e => by
            have : m.1 = n.1 + 1 := (itree S).rank_par m n e
            omega)]
        ring }

/-- **The band, the bound on limits and what they give (PROVED).** This is `fixed_small_limits` with the standing
conditions kept, for later use. -/
theorem fixed_small_data [Nonempty I] {D0 : VData I κ J} {lbar : ℝ} (hb : VoteBase D0 lbar) (k : ℕ)
    (hj : ∀ j, 0 < D0.ℓ j ∨ D0.P.β j * (1 - D0.P.δ) ^ (1 - D0.σ j) < 1) :
    ∃ m0 M cT ch ε wl, 0 < m0 ∧ m0 ≤ D0.P.K0 ∧ 0 < cT ∧ 0 < ε ∧ 0 < wl ∧ ε ≤ wl ∧
      ∀ (S : Type u) [Fintype S] [DecidableEq S] [Nonempty S] (W : VInf S I κ J), W.toVData = D0 →
      InfOK W lbar k → VHypT (W.full cT) lbar M ch (fun _ => m0) ∧ ∀ D, DueOK W ε D → ∃ (z : Plan (IHist S)) (q : IHist S → ℝ) (a d : I → IHist S → ℝ),
        VoteEqX W (fun j n => q n * D j n) cT q z a d ∧ (∀ j, BestX W cT z q (D j) j (a j) (d j)) ∧
        (∀ n, q n ≤ 1 / (1 - W.P.δ)) ∧ (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ z ∈ ZBox (W.full cT) M ch ∧
        ∀ j n, W.lq * W.ℓ j * wl ≤ W.y cT z j n := by
  obtain ⟨m0, M, cT, ch, ε, R, wl, h1, h2, h3, h4, h5, h6, h7, H⟩ := fixed_on_every_tree.{u} hb k
  refine ⟨m0, M, cT, ch, ε, wl, h1, h2, h4, h5, h6, by linarith, fun S _ _ _ W hW h => ?_⟩
  subst hW
  have : ∀ T, Nonempty (Hist S T) := fun T => ⟨⟨⟨0, Nat.succ_pos T⟩, Fin.elim0⟩⟩
  have hT := fun T => H (Hist S T) (W.cut T cT) rfl rfl (cut_ok h T cT)
  have hyp := fun T => (hT T).1
  have hfull := full_hyp h hyp
  refine ⟨hfull, fun D l => ?_⟩
  have hk0 : ∀ T : ℕ, (0 : ℝ) < 1 / ((T : ℝ) + 1) := fun T => by positivity
  have he0 : ∀ T : ℕ, (0 : ℝ) < 1 / ((T : ℝ) + 2) := fun T => by positivity
  have he1 : ∀ T : ℕ, 1 / ((T : ℝ) + 2) ≤ (1 : ℝ) / 2 := fun T =>
    one_div_le_one_div_of_le two_pos (by linarith [Nat.cast_nonneg (α := ℝ) T])
  have hkt : Tendsto (fun T : ℕ => 1 / ((T : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have het : Tendsto (fun T : ℕ => 1 / ((T : ℝ) + 2)) atTop (𝓝 0) := by
    refine ((tendsto_add_atTop_iff_nat 1).mpr hkt).congr fun T => ?_
    push_cast; ring
  choose zT qT aT dT hvT hbd hbox hnb using fun T =>
    (hT T).2 (cutS D T) (capU W T) (cut_due l h5.le hb.ℓ_nonneg T cT) _ (hk0 T) T _ (he0 T) (he1 T)
  obtain ⟨z, q, a, d, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := fixed_limit hb h hj h1 (h2.trans h3) h5.le h6
    (by linarith) l hyp hk0 hkt het he0 he1 hvT hbd hbox hnb
  have hd : 0 < 1 - W.P.δ := by linarith [hb.δ_lt_one]
  have hπ : ∀ j n, 0 < (W.house cT).π j n := fun j n => mul_pos (pow_pos (hb.reg.β_pos j) _) (h.pr_pos n)
  classical
  set q' : IHist S → ℝ := fun n => if W.kap n ≠ 0 then q n else 1 with hq'
  have e1 : ∀ n, W.kap n ≠ 0 → q' n = q n := fun n hn => ite_eq_left hn
  have hq0 : ∀ n, 0 < q' n := fun n => by
    simp only [hq']
    split_ifs with hn
    · exact price_pos hb.σ_gt_one hπ (g2 (Classical.arbitrary I)) hn (g1 n).1
    · exact one_pos
  have hB : ∀ j, BestX W cT z q' (D j) j (a j) (d j) := fun j => by
    have e2 := ct_price (c := cT) (r := W.r cT z) (y := fun _ => W.y cT z j) (j := j) (b := a j) e1
      fun n => ((g2 j).2.1 n).2
    refine ⟨(g2 j).1, (g2 j).2.1, fun n => by rw [e2]; exact (g2 j).2.2.1 n, fun b e h1 h2 h3 => ?_⟩
    have e3 := ct_price (c := cT) (r := W.r cT z) (y := fun _ => W.y cT z j) (j := j) (b := b) e1 fun n => (h2 n).2
    rw [e2, e3]
    rw [e3] at h3
    exact (g2 j).2.2.2 b e h1 h2 h3
  have hm : mX W cT q' z a d = mX W cT q z a d := by
    funext j n
    unfold mX
    rw [cN_ct, cN_ct, ct_price e1 fun n => ((g2 j).2.1 n).2]
  have hS : SlopesX W cT q' z a d := ⟨g7.split_up, g7.split_down, by rw [hm]; exact g7.invest_up,
    by rw [hm]; exact g7.invest_down⟩
  refine ⟨z, q', a, d, vote_of_limit hb h hj h6 (by linarith) l hfull h1 h2 hq0 hB g3 g4 g5 g6 hS g8 g9, hB,
    fun n => ?_, g8, g9, g6⟩
  simp only [hq']
  split_ifs
  · exact (g1 n).2
  · rw [le_div_iff₀ hd]; linarith [hb.δ_pos]

/-- **Loans with a fixed interest, real shocks and no last date (PROVED).** Technology, patience, labour, the bound on the
levy and a bound `k` on closures in a row give one band for capital and one `ε > 0`. They serve every finite set of
shocks and its tree with no last date, and all limits on what is due up to `ε` times a household's least labour. For
each there is a vote equilibrium with claims and loans, and a price for the loans at every node. With `D = 0` nobody
may owe, and this gives back the core. So the theorem alone does not show that loans are used. -/
theorem fixed_small_limits [Nonempty I] {D0 : VData I κ J} {lbar : ℝ} (hb : VoteBase D0 lbar) (k : ℕ)
    (hj : ∀ j, 0 < D0.ℓ j ∨ D0.P.β j * (1 - D0.P.δ) ^ (1 - D0.σ j) < 1) :
    ∃ m0 M cT ch ε, 0 < m0 ∧ 0 < cT ∧ 0 < ε ∧
      ∀ (S : Type u) [Fintype S] [DecidableEq S] [Nonempty S] (W : VInf S I κ J), W.toVData = D0 →
      InfOK W lbar k → ∀ D, DueOK W ε D → ∃ (z : Plan (IHist S)) (q : IHist S → ℝ) (a d : I → IHist S → ℝ),
        VoteEqX W (fun j n => q n * D j n) cT q z a d ∧ (∀ j n, -D j n ≤ d j n) ∧
        (∀ n, 0 < q n ∧ q n ≤ 1 / (1 - W.P.δ)) ∧ (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ ∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch := by
  obtain ⟨m0, M, cT, ch, ε, wl, h1, -, h3, h4, -, -, H⟩ := fixed_small_data.{u} hb k hj
  refine ⟨m0, M, cT, ch, ε, h1, h3, h4, fun S _ _ _ W hW h D l => ?_⟩
  obtain ⟨z, q, a, d, hv, hB, h5, h6, h7, -⟩ := (H S W hW h).2 D l
  exact ⟨z, q, a, d, hv, fun j n => ((hB j).2.1 n).1, fun n => ⟨hv.price n, h5 n⟩, h6, fun n => (h7 n).2.1⟩

end Head

end CompleteLoopFixedForever

#print axioms CompleteLoopFixedForever.cuts_tend
#print axioms CompleteLoopFixedForever.nums_tend
#print axioms CompleteLoopFixedForever.cut_due
#print axioms CompleteLoopFixedForever.cN_ct
#print axioms CompleteLoopFixedForever.fixed_limit
#print axioms CompleteLoopFixedForever.no_free
#print axioms CompleteLoopFixedForever.price_pos
#print axioms CompleteLoopFixedForever.interest_ge_worst
#print axioms CompleteLoopFixedForever.power_sum
#print axioms CompleteLoopFixedForever.ct_price
#print axioms CompleteLoopFixedForever.vote_of_limit
#print axioms CompleteLoopFixedForever.fixed_small_data
#print axioms CompleteLoopFixedForever.fixed_small_limits
