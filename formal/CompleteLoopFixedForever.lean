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

end CompleteLoopFixedForever

#print axioms CompleteLoopFixedForever.cuts_tend
#print axioms CompleteLoopFixedForever.nums_tend
