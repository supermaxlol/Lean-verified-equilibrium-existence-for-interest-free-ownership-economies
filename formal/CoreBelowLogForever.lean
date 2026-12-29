/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreBelowLog

/-!
# Curvature below log with no last date: everybody works

`CoreBelowLog` proves the finite vote equilibrium below log when
every household works (`BandsA`, `bandsA_of_voteBaseA`). This file
closes the infinite horizon in that case, by the route the finite
result invites. On every cut `W.cut T cT` the band gives a vote
equilibrium, slopes and `NodeBoundsA` at one set of constants. A
diagonal subsequence of the plans converges node by node in the
band. Clearing, the build law and the ranges pass to the limit by
continuity (`nums_contA`, `capOut_contA`).

Best plans pass by the two-sided bound below log. Consumption in
the band is at most the goods cap `gTop`, so its utility is at most
`u (gTop)`; consumption of any rival is at least zero, so its
utility is at least the floor `-1 / (1 - σ)`. Fix a date `M` and a
rival `b`. On a cut far beyond `M`, the stopped rival `stopAt M b`
is admissible: before `M` it eats what `b` eats in the limit, and
from `M` on it carries nothing and eats its income, which is
positive because everybody works. Finite bestness, split at `M`,
bounds the rival's head by the equilibrium head plus a tail of
size `(|u (gTop)| + 1 / (1 - σ)) * β ^ M / (1 - β)`. Let the cut
go out, then `M`: the limit plan catches up with every rival.
That is `VoteEqA.best` at curvatures below one, where the
above-log flattening and `catch_limit` do not apply.

Slopes pass to the limit by continuity of shares and marginal
values, and no decisive group gains by `gain_posA`, which needs
only `0 < σ`. The split and investment ballots are closed by
`split_no_move_at` and `invest_no_move_at` read on the same
economy at curvature two, where their standing conditions hold;
the weights there are the marginal utilities below log, and
prices, incomes and the ballots do not see curvature. The chain
and settlement join as in `loop_any_curvature`, through
`node_links` at curvature two and `node_chain`.

## Results

- PROVED `below_log_in_band`: from `VoteBaseA`, everybody
  working and every curvature below one, one band serves every
  tree with no last date within the levy and closure limits:
  a `VoteEqA` equilibrium in the band, capacity in `[cT, ch]`.
- PROVED `loop_below_log`: the complete loop with no last date
  below log (`CompleteA`), chain and settlement at every node.
- PROVED `below_log_forever_witness`: the yearly town, both
  households working, tight rule, cut chance `1 / 4`, curvature
  `1 / 2` for both: `CompleteA` in a band.
- NEGATIVE `floor_zero_no_work_NEGATIVE`: dropping everybody
  working kills the consumption floor the stopped rival and
  limit positivity are paid by; it is exactly zero.

## Limits

- Everybody works. A household that never works, mixed
  curvature across log, and log itself in this route are OPEN:
  there is no finite `BandsA` for them to diagonalise. Log and
  above log are `CoreAnyCurvature`.
- Each ballot changes one node's split or investment share, at
  given later returns. The levy rule itself is not chosen here.
- The cost of work is given, with the sum `VoteBaseA.work_sum`
  asks for, as in the complete loop above log. The levy is
  paid out of gross income (`NodeLinks.dues`); no receiver
  beyond the accounts named there is claimed.
- Uniqueness and long-run shares below log are not claimed.
-/

namespace CoreBelowLogForever

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopTree
  CompleteLoopTreeInf CompleteLoopVoteTree CompleteLoopVoteTreeHouse CrraGeneralSigma
  CompleteLoopNodeRange CompleteLoopVoteTreeRange CompleteLoopTreeRange
  CompleteLoopVoteTreeCut CompleteLoopVoteTreeBounds CompleteLoopVoteMarket
  CompleteLoopRationed CompleteLoopVoteNode CompleteLoopVoteTreeJoin
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par crraE crraE_eq dat dat_succ)
open CompleteLoopBorrowFloor CompleteLoopBorrowTree CompleteLoopBorrowForever
open CoreMargins (Best wt)
open CoreLateMeals CoreAnyCurvature CoreBelowLog

universe u

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- The standing conditions at curvature two, from those below
log: only the curvature field changes. Prices and accounts do
not see it, so the above-log ballot lemmas can be read there. -/
theorem voteBase_two {D : VData I κ J} {lbar : ℝ} (b : VoteBaseA D lbar) :
    VoteBase (sigD D fun _ => 2) lbar where
  reg := b.reg
  mreg := b.mreg
  top := b.top
  β_lt_one := b.β_lt_one
  σ_gt_one := fun _ => one_lt_two
  ℓ_nonneg := b.ℓ_nonneg
  ℓ_sum := b.ℓ_sum
  δ_pos := b.δ_pos
  δ_lt_one := b.δ_lt_one
  lbar_nonneg := b.lbar_nonneg
  tlo_nonneg := b.tlo_nonneg
  tlo_le := b.tlo_le
  thi_le_one := b.thi_le_one
  cap_ok := b.cap_ok
  wage_ok := b.wage_ok
  x0_nonneg := b.x0_nonneg
  able := b.able
  x0_sum := b.x0_sum
  work_nonneg := b.work_nonneg
  work_sum := b.work_sum
  dc_nonneg := b.dc_nonneg
  dc_lt_one := b.dc_lt_one
  bc_pos := b.bc_pos
  quota := b.quota
  weights_cont := b.weights_cont

variable {S : Type u} [Fintype S] [DecidableEq S] [Nonempty S]
  {W : VInf S I κ J} {lbar m0 M c cT ch : ℝ} {k : ℕ}

omit [DecidableEq S] [Nonempty S] in
/-- The standing conditions on the whole tree below log, from
those on every cut: `full_hyp` with the curvature fields swapped. -/
theorem full_hypA (h : InfOK W lbar k)
    (hyp : ∀ T, VHypTA (W.cut T cT) lbar M ch (fun _ => m0)) :
    VHypTA (W.full cT) lbar M ch (fun _ => m0) := by
  have h0 := hyp 0
  let r0 : Hist S 0 := ⟨⟨0, Nat.succ_pos 0⟩, Fin.elim0⟩
  exact
  { reg := h0.reg, mreg := h0.mreg, x0_nonneg := h0.x0_nonneg, x0_sum := h0.x0_sum
    work_nonneg := h0.work_nonneg, work_sum := h0.work_sum, σ_pos := h0.σ_pos
    σ_ne_one := h0.σ_ne_one, ℓ_nonneg := h0.ℓ_nonneg, able := h0.able
    ℓ_sum := h0.ℓ_sum, δ_nonneg := h0.δ_nonneg, lam_nonneg := h.lam_nonneg
    lam_le := h.lam_le, kap_open := h.open_or, pr_pos := h.pr_pos
    dc_nonneg := h0.dc_nonneg, dc_lt_one := h0.dc_lt_one, bc_pos := h0.bc_pos
    tlo_nonneg := h0.tlo_nonneg, tlo_le := h0.tlo_le, thi_le_one := h0.thi_le_one
    cap_ok := h0.cap_ok, wage_ok := h0.wage_ok, quota := h0.quota
    weights_cont := h0.weights_cont, K0_le := h0.K0_le
    ψ_pos := fun _ => h0.ψ_pos r0, ψ_le := fun _ => h0.ψ_le r0
    le_ch := h0.le_ch, demand_ch := h0.demand_ch, cl_pos := fun _ => h0.cl_pos r0
    cl_le := fun _ => h0.cl_le r0, cl_demand := fun _ => h0.cl_demand r0
    floor_rent := fun n C K hC hC' hK hK' =>
      (hyp n.1).floor_rent ⟨⟨n.1, Nat.lt_succ_self _⟩, n.2⟩ C K
        (by rw [← cFl_loc]; exact hC) hC' (by rw [← kFl_loc]; exact hK) hK' }

omit [Fintype S] [DecidableEq S] [Nonempty S] in
/-- The standing conditions at curvature two on the whole tree,
from those below log. -/
theorem hypT_two (hfull : VHypTA (W.full cT) lbar M ch (fun _ => m0)) :
    VHypT ((sigW W fun _ => 2).full cT) lbar M ch (fun _ => m0) where
  reg := hfull.reg
  mreg := hfull.mreg
  x0_nonneg := hfull.x0_nonneg
  x0_sum := hfull.x0_sum
  work_nonneg := hfull.work_nonneg
  work_sum := hfull.work_sum
  σ_gt_one := fun _ => one_lt_two
  ℓ_nonneg := hfull.ℓ_nonneg
  able := hfull.able
  ℓ_sum := hfull.ℓ_sum
  δ_nonneg := hfull.δ_nonneg
  lam_nonneg := hfull.lam_nonneg
  lam_le := hfull.lam_le
  kap_open := hfull.kap_open
  pr_pos := hfull.pr_pos
  dc_nonneg := hfull.dc_nonneg
  dc_lt_one := hfull.dc_lt_one
  bc_pos := hfull.bc_pos
  tlo_nonneg := hfull.tlo_nonneg
  tlo_le := hfull.tlo_le
  thi_le_one := hfull.thi_le_one
  cap_ok := hfull.cap_ok
  wage_ok := hfull.wage_ok
  quota := hfull.quota
  weights_cont := hfull.weights_cont
  K0_le := hfull.K0_le
  ψ_pos := hfull.ψ_pos
  ψ_le := hfull.ψ_le
  le_ch := hfull.le_ch
  demand_ch := hfull.demand_ch
  cl_pos := hfull.cl_pos
  cl_le := hfull.cl_le
  cl_demand := hfull.cl_demand
  floor_rent := hfull.floor_rent

omit [DecidableEq S] [Nonempty S] in
/-- Discounted chances from date `N` on add to at most
`β ^ N / (1 - β)`: at each date the chances add to one. -/
theorem tail_weight_le (h : InfOK W lbar k) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (N T : ℕ) : dIco N T (fun n => β ^ (itree S).rank n * W.pr n)
      ≤ β ^ N / (1 - β) := by
  have hdat : ∀ t, dat t (fun n => β ^ (itree S).rank n * W.pr n) = β ^ t := fun t => by
    have e : dat t (fun n => β ^ (itree S).rank n * W.pr n)
        = β ^ t * dat t W.pr := by unfold dat; rw [mul_sum]; rfl
    rw [e, CompleteLoopTreeRangeInfinite.dat_p (chance_of h) t, mul_one]
  show ∑ t ∈ Finset.Ico N T, dat t (fun n => β ^ (itree S).rank n * W.pr n) ≤ _
  simp only [hdat]
  by_cases hNT : N ≤ T
  · rw [Finset.sum_Ico_eq_sum_range]
    calc ∑ i ∈ Finset.range (T - N), β ^ (N + i)
          = β ^ N * ∑ i ∈ Finset.range (T - N), β ^ i := by
          rw [Finset.mul_sum]
          exact sum_congr rfl fun i _ => by rw [pow_add]
      _ ≤ β ^ N * (1 / (1 - β)) :=
          mul_le_mul_of_nonneg_left (by
            rw [geom_sum_eq hβ1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
            exact div_le_div_of_nonneg_right
              (by linarith [pow_pos hβ (T - N)]) (by linarith))
            (pow_nonneg hβ.le N)
      _ = β ^ N / (1 - β) := by ring
  · rw [Finset.Ico_eq_empty (by omega : ¬ N < T)]
    simp [div_nonneg (pow_nonneg hβ.le N) (sub_pos.mpr hβ1).le]

/-- **The diagonal below log (PROVED).** Every cut has a vote
equilibrium in the one band; a subsequence converges node by
node; clearing, the build law, the ranges, household limits and
positive consumption pass to the limit, and returns and incomes
on the cuts converge to those on the whole tree. Best plans are
`bestA_of_limit`; slopes are `slopesA_of_limit`. -/
theorem limitA_from [Nonempty I] (h : InfOK W lbar k)
    (B : BandsA.{u} W.toVData lbar k m0 M c cT ch) :
    ∃ (zT : ∀ T, Plan (Hist S T)) (aT : ∀ T, I → Hist S T → ℝ) (φ : ℕ → ℕ)
      (z : Plan (IHist S)) (a : I → IHist S → ℝ), StrictMono φ ∧
      (∀ T, VHypTA (W.cut T cT) lbar M ch (fun _ => m0) ∧
        VoteEq (W.cut T cT) plain (zT T) (aT T) ∧ Slopes (W.cut T cT) plain (zT T) (aT T) ∧
        ∀ n, NodeBoundsA (W.cut T cT) lbar m0 M c ch (zT T) (aT T) n) ∧
      (∀ n i, Tendsto (fun q => ext (φ q) (fun m => zT (φ q) m i) n) atTop (𝓝 (z n i))) ∧
      (∀ j n, Tendsto (fun q => ext (φ q) (aT (φ q) j) n) atTop (𝓝 (a j n))) ∧
      (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧
      z ∈ ZBox (W.full cT) M ch ∧ VHypTA (W.full cT) lbar M ch (fun _ => m0) ∧
      (∀ T (m : Hist S T), m.1.val < T → ∀ i,
        zT T m i ∈ Set.Icc (W.zlo m0 cT (emb T m) i) (W.zhi M ch (emb T m) i)) ∧
      (∀ n i, W.zlo m0 cT n i ≤ W.zhi M ch n i) ∧
      (∀ n i, z n i ∈ Set.Icc (W.zlo m0 cT n i) (W.zhi M ch n i)) ∧
      (∀ n, z n 0 = ∑ j, a j n) ∧ (∀ n, z n 1 = capOut (W.full cT) plain z n) ∧
      (∀ n, z n 2 ∈ Set.Icc (W.lo n) (W.hi n)) ∧ (∀ n, z n 3 ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ n, Tendsto (fun q => ext (φ q) (nums (W.cut (φ q) cT) plain (zT (φ q))).1 n)
        atTop (𝓝 (W.r cT z n))) ∧
      (∀ j n, Tendsto (fun q => ext (φ q) ((nums (W.cut (φ q) cT) plain (zT (φ q))).2 j) n)
        atTop (𝓝 (W.y cT z j n))) ∧
      (∀ j, Limits (houseA W cT) j (a j)) ∧
      ∀ j n, 0 < cN (houseA W cT) (W.r cT z) (W.y cT z) j (a j) n := by
  obtain ⟨hb, hℓ, hσ, h1, h2, h3, h4, h5, h6,
  hV⟩ := B
  have hT := fun T => hV (Hist S T) (W.cut T cT) rfl rfl (cut_ok h T cT) (root_sum h T cT)
  have hyp := fun T => (hT T).1
  choose zT aT hv hs hbd using fun T => (hT T).2.1
  have hnb := fun T => (hT T).2.2 (zT T) (aT T) (hv T) (hbd T)
  set lo := W.zlo m0 cT
  set hi := W.zhi M ch
  have hmM : m0 ≤ M := h2.trans h3
  have hcch : cT ≤ ch := (hyp 0).cl_le ⟨⟨0, Nat.succ_pos 0⟩, Fin.elim0⟩
  have hlohi : ∀ n i, lo n i ≤ hi n i := by
    intro n i; fin_cases i
    · exact hmM
    · exact hcch
    · exact W.keep.lo_le hb.tlo_le n
    · show (0 : ℝ) ≤ 1; norm_num
  have hg0 : 0 ≤ gTop W.toVData M := by
    obtain ⟨e1,
  e2⟩ := (hnb 0 ⟨⟨0, Nat.succ_pos 0⟩, Fin.elim0⟩).claims
      (Classical.arbitrary I)
    exact e1.trans e2
  have hab : ∀ T j n, ext T (aT T j) n ∈ Set.Icc 0 (gTop W.toVData M) := fun T j n => by
    unfold CompleteLoopTreeInf.ext; split_ifs
    · exact (hnb T _).claims j
    · exact ⟨le_rfl, hg0⟩
  have hK : IsCompact ((Set.pi Set.univ fun _ : I => Set.pi Set.univ
        fun _ : IHist S => Set.Icc 0 (gTop W.toVData M)) ×ˢ
      Set.pi Set.univ fun n : IHist S => Set.pi Set.univ
        fun i : Fin 4 => Set.Icc (lo n i) (hi n i)) :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc)
  obtain ⟨⟨a, z⟩, ⟨-, hzbox⟩, φ, hφ,
  hl⟩ := hK.tendsto_subseq (x := fun T =>
      ((fun j => ext T (aT T j)),
        fun n i => clampR (lo n i) (hi n i) (ext T (fun m => zT T m i) n)))
    fun T => ⟨fun j _ n _ => hab T j n, fun n _ i _ => clampR_mem (hlohi n i) _⟩
  have ha : ∀ j n, Tendsto (fun q => ext (φ q) (aT (φ q) j) n) atTop (𝓝 (a j n)) :=
    fun j n => tendsto_pi_nhds.1 (tendsto_pi_nhds.1
      ((continuous_fst.tendsto _).comp hl) j) n
  set zc : ℕ → Plan (IHist S) := fun q n i =>
    clampR (lo n i) (hi n i) (ext (φ q) (fun m => zT (φ q) m i) n) with hzcdef
  have hzc : ∀ n i, Tendsto (fun q => zc q n i) atTop (𝓝 (z n i)) := fun n i =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp hl) n) i
  have hzbox' : ∀ n i, z n i ∈ Set.Icc (lo n i) (hi n i) :=
    fun n i => hzbox n trivial i trivial
  have hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M := fun n => hzbox' n 0
  have hcapband : ∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch := fun n => hzbox' n 1
  have hzcB : ∀ q, zc q ∈ ZBox (W.full cT) M ch := fun q n => by
    have hb' : ∀ i, zc q n i ∈ Set.Icc (lo n i) (hi n i) :=
      fun i => clampR_mem (hlohi n i) _
    exact ⟨⟨h1.le.trans (hb' 0).1, (hb' 0).2⟩, hb' 1, hb' 2, hb' 3⟩
  have hzB : z ∈ ZBox (W.full cT) M ch := fun n =>
    ⟨⟨h1.le.trans (hzbox' n 0).1, (hzbox' n 0).2⟩, hzbox' n 1, hzbox' n 2, hzbox' n 3⟩
  have hfull := full_hypA h hyp
  have hmem : ∀ T (m : Hist S T), m.1.val < T → ∀ i,
      zT T m i ∈ Set.Icc (lo (emb T m) i) (hi (emb T m) i) := by
    intro T m hm i
    fin_cases i
    · exact hbd T m (inner_cut hm)
    · obtain ⟨MM,
  hbox⟩ := in_boxA (hyp T) ((voteEq_hold_iff (hbd T)).1.mpr (hv T))
      exact (hbox m).2.1
    · exact (hv T).split_mem m
    · exact (hv T).share_mem m
  have hev : ∀ n : IHist S, ∀ᶠ q in atTop, n.1 < φ q := fun n =>
    eventually_atTop.2 ⟨n.1 + 1, fun q hq =>
      lt_of_lt_of_le (show n.1 < q by omega) (hφ.id_le q)⟩
  have hhere : ∀ q (m : Hist S (φ q)), m.1.val < φ q → ∀ i,
      zc q (emb (φ q) m) i = zT (φ q) m i := fun q m hm i => by
    show clampR (lo _ i) (hi _ i) (ext (φ q) (fun m => zT (φ q) m i) (emb (φ q) m)) = _
    rw [ext_emb, clampR_eq (hmem _ m hm i)]
  have hAg' : ∀ q (m : Hist S (φ q)), m.1.val < φ q →
      Agree (zT (φ q)) (zc q) m0 M m := fun q m hm =>
    ⟨hhere q m hm, ⟨(hmem _ m hm 0).1, (hmem _ m hm 0).2⟩, fun p hp => by
      have hr : m.1.val = p.1.val + 1 := (histTree S (φ q)).rank_par _ _ hp
      have hp' : p.1.val < φ q := by omega
      exact ⟨hhere q p hp', (hmem _ p hp' 0).1, (hmem _ p hp' 0).2⟩⟩
  have hAg : ∀ q (n : IHist S) (hq : n.1 < φ q),
      Agree (zT (φ q)) (zc q) m0 M (cutN (φ q) n hq.le) := fun q n hq =>
    hAg' q _ hq
  have hzct : Tendsto zc atTop (𝓝 z) :=
    tendsto_pi_nhds.2 fun n => tendsto_pi_nhds.2 fun i => hzc n i
  have hzw : Tendsto zc atTop (𝓝[ZBox (W.full cT) M ch] z) :=
    tendsto_nhdsWithin_iff.2 ⟨hzct, Eventually.of_forall hzcB⟩
  have hnums := ((nums_contA (MM := M) hfull).continuousWithinAt hzB).tendsto.comp hzw
  obtain ⟨hnp,
  hcp⟩ := nums_hold_plain (V := W.full cT) (ψ := fun _ => m0) (M := M)
    (z := z) fun n _ => hband n
  have hrTend : ∀ n, Tendsto
      (fun q => ext (φ q) (nums (W.cut (φ q) cT) plain (zT (φ q))).1 n)
      atTop (𝓝 (W.r cT z n)) := fun n => by
    have t2 : Tendsto (fun q => (nums (W.full cT) (hold (fun _ => m0) M) (zc q)).1 n)
        atTop (𝓝 (W.r cT z n)) := by
      have t := tendsto_pi_nhds.1 ((continuous_fst.tendsto _).comp hnums) n
      rw [hnp] at t; exact t
    refine t2.congr' ?_
    filter_upwards [hev n] with q hq
    exact (nums_loc (hAg q n hq) hq).1.trans (ext_cut _ hq.le).symm
  have hyTend : ∀ j n, Tendsto
      (fun q => ext (φ q) ((nums (W.cut (φ q) cT) plain (zT (φ q))).2 j) n)
      atTop (𝓝 (W.y cT z j n)) := fun j n => by
    have t2 : Tendsto (fun q => (nums (W.full cT) (hold (fun _ => m0) M) (zc q)).2 j n)
        atTop (𝓝 (W.y cT z j n)) := by
      have t := tendsto_pi_nhds.1 (tendsto_pi_nhds.1
        ((continuous_snd.tendsto _).comp hnums) j) n
      rw [hnp] at t; exact t
    refine t2.congr' ?_
    filter_upwards [hev n] with q hq
    exact ((nums_loc (hAg q n hq) hq).2 j).trans (ext_cut _ hq.le).symm
  have hclear : ∀ n, z n 0 = ∑ j, a j n := fun n => by
    have t2 : Tendsto (fun q => ∑ j, ext (φ q) (aT (φ q) j) n) atTop
        (𝓝 (∑ j, a j n)) := tendsto_finsetSum _ fun j _ => ha j n
    have t3 : ∀ᶠ q in atTop, zc q n 0 = ∑ j, ext (φ q) (aT (φ q) j) n := by
      filter_upwards [hev n] with q hq
      refine ((hAg q n hq).here 0).trans ?_
      rw [(hv _).clear]
      exact sum_congr rfl fun j _ => (ext_cut _ hq.le).symm
    exact tendsto_nhds_unique (hzc n 0) (t2.congr' (t3.mono fun q e => e.symm))
  have hbuild : ∀ n, z n 1 = capOut (W.full cT) plain z n := fun n => by
    have hco := ((capOut_contA (MM := M) hfull n).continuousWithinAt hzB).tendsto.comp hzw
    have t3 : ∀ᶠ q in atTop,
        zc q n 1 = capOut (W.full cT) (hold (fun _ => m0) M) (zc q) n := by
      filter_upwards [hev n] with q hq
      refine ((hAg q n hq).here 1).trans ?_
      rw [(hv _).build]
      exact (capOut_loc (hAg q n hq) hq).symm
    have hlim := tendsto_nhds_unique (hzc n 1) (hco.congr' (t3.mono fun q e => e.symm))
    rw [hlim, hcp]
  have hainTend : ∀ j n, Tendsto
      (fun q => ain (houseA W cT) j (ext (φ q) (aT (φ q) j)) n)
      atTop (𝓝 (ain (houseA W cT) j (a j) n)) := fun j n => by
    simp only [ain_eq (E := houseA W cT) rfl]
    rcases ipar n with _ | p
    · exact tendsto_const_nhds
    · exact ha j p
  have hlim : ∀ j, Limits (houseA W cT) j (a j) := fun j n => by
    refine ⟨ge_of_tendsto' (ha j n) fun q => (hab (φ q) j n).1, fun hk => ?_⟩
    refine le_of_tendsto_of_tendsto (ha j n)
      (tendsto_const_nhds.mul (hainTend j n)) ?_
    filter_upwards [hev n] with q hq
    have hfin := ((hv (φ q)).best j).1 (cutN (φ q) n hq.le)
    have hain : ain (houseA W cT) j (ext (φ q) (aT (φ q) j)) n
        = ain (frame (W.cut (φ q) cT) fun j => crraUtility ((W.cut (φ q) cT).σ j))
          j (aT (φ q) j) (cutN (φ q) n hq.le) :=
      ain_loc W cT j (aT (φ q) j) (cutN (φ q) n hq.le) _ _
    rw [hain, ext_cut _ hq.le]
    exact hfin.2 hk
  have hpos : ∀ j n, 0 < cN (houseA W cT) (W.r cT z) (W.y cT z) j (a j) n := by
    intro j n
    set fl := cLowA (W.σ j) (W.P.β j ^ n.1 * W.pr n)
      (KbA (W.full cT) lbar m0 c M j) with hfl
    have hfl0 : 0 < fl := nodeBoundsA_floor_pos hfull h1 h4 (h1.le.trans hmM)
      (hℓ j) (hb.β_lt_one j)
    have hE : Tendsto (fun q => ext (φ q) (nums (W.cut (φ q) cT) plain (zT (φ q))).1 n
          * ain (houseA W cT) j (ext (φ q) (aT (φ q) j)) n
          + ext (φ q) ((nums (W.cut (φ q) cT) plain (zT (φ q))).2 j) n
          - ext (φ q) (aT (φ q) j) n)
        atTop (𝓝 (cN (houseA W cT) (W.r cT z) (W.y cT z) j (a j) n)) :=
      (((hrTend n).mul (hainTend j n)).add (hyTend j n)).sub (ha j n)
    refine hfl0.trans_le (ge_of_tendsto hE ?_)
    filter_upwards [hev n] with q hq
    have hain : ain (houseA W cT) j (ext (φ q) (aT (φ q) j)) n
        = ain (frame (W.cut (φ q) cT) fun j => crraUtility ((W.cut (φ q) cT).σ j))
          j (aT (φ q) j) (cutN (φ q) n hq.le) :=
      ain_loc W cT j (aT (φ q) j) (cutN (φ q) n hq.le) _ _
    rw [hain, ext_cut _ hq.le, ext_cut _ hq.le, ext_cut _ hq.le]
    exact ((hnb (φ q) (cutN (φ q) n hq.le)).consumption j).1 (hℓ j)
  refine ⟨zT, aT, φ, z, a, hφ, fun T => ⟨hyp T, hv T, hs T, hnb T⟩,
    fun n i => ?_, ha, hband, hcapband, hzB, hfull, hmem, hlohi, hzbox',
    hclear, hbuild, fun n => hzbox' n 2, fun n => hzbox' n 3,
    hrTend, hyTend, hlim, hpos⟩
  refine (hzc n i).congr' ?_
  filter_upwards [hev n] with q hq
  show clampR _ _ _ = _
  rw [ext_cut _ hq.le]
  exact clampR_eq (hmem _ (cutN (φ q) n hq.le) hq i)

omit [DecidableEq S] [Nonempty S] in
/-- **Best plans pass to the limit below log (PROVED).** Fix a
date `Mm` and a rival. On cuts far beyond `Mm` the stopped rival
is admissible and finite bestness applies; split at `Mm`, the
rival tail is floored by `-1 / (1 - σ)` and the equilibrium tail
capped by utility at the goods cap, both with discounted weight
at most `β ^ Mm / (1 - β)`. Let the cut go out, then `Mm`. -/
theorem bestA_of_limit (h : InfOK W lbar k) (hb : VoteBaseA W.toVData lbar)
    (hσ : ∀ j, W.σ j < 1) (hyl : ∀ j, 0 < W.lq * yLow W.toVData lbar m0 c j)
    {zT : ∀ T, Plan (Hist S T)} {aT : ∀ T, I → Hist S T → ℝ} {φ : ℕ → ℕ}
    {z : Plan (IHist S)} {a : I → IHist S → ℝ} (hφ : StrictMono φ)
    (hT : ∀ T, VHypTA (W.cut T cT) lbar M ch (fun _ => m0) ∧
      VoteEq (W.cut T cT) plain (zT T) (aT T) ∧ Slopes (W.cut T cT) plain (zT T) (aT T) ∧
      ∀ n, NodeBoundsA (W.cut T cT) lbar m0 M c ch (zT T) (aT T) n)
    (hrTend : ∀ n, Tendsto
      (fun q => ext (φ q) (nums (W.cut (φ q) cT) plain (zT (φ q))).1 n)
      atTop (𝓝 (W.r cT z n)))
    (hyTend : ∀ j n, Tendsto
      (fun q => ext (φ q) ((nums (W.cut (φ q) cT) plain (zT (φ q))).2 j) n)
      atTop (𝓝 (W.y cT z j n)))
    (ha : ∀ j n, Tendsto (fun q => ext (φ q) (aT (φ q) j) n) atTop (𝓝 (a j n)))
    (hpos : ∀ j n, 0 < cN (houseA W cT) (W.r cT z) (W.y cT z) j (a j) n) :
    ∀ j b, Limits (houseA W cT) j b →
      (∀ n, 0 < cN (houseA W cT) (W.r cT z) (W.y cT z) j b n) → ∀ ε > 0,
      ∀ᶠ N in atTop, valN (atNum (houseA W cT) (W.r cT z) (W.y cT z)) 0 j b N
        ≤ valN (atNum (houseA W cT) (W.r cT z) (W.y cT z)) 0 j (a j) N + ε := by
  intro j b hbl hbpos ε hε
  set σ := W.σ j with hσdef
  set β := W.P.β j with hβdef
  set π : IHist S → ℝ := fun n => β ^ n.1 * W.pr n with hπdef
  set C := |crraUtility σ (gTop W.toVData M)| + 1 / (1 - σ) with hCdef
  have hσ0 : 0 < σ := hb.σ_pos j
  have hσ1 : σ < 1 := hσ j
  have hβ0 : 0 < β := hb.reg.β_pos j
  have hβ1 : β < 1 := hb.β_lt_one j
  have hπpos : ∀ n, 0 < π n := fun n => mul_pos (pow_pos hβ0 _) (h.pr_pos n)
  have hF : 0 ≤ (houseA W cT).F0 j :=
    mul_nonneg (hb.x0_nonneg j) hb.reg.K0_pos.le
  have hainTend : ∀ n, Tendsto
      (fun q => ain (houseA W cT) j (ext (φ q) (aT (φ q) j)) n)
      atTop (𝓝 (ain (houseA W cT) j (a j) n)) := fun n => by
    simp only [ain_eq (E := houseA W cT) rfl]
    rcases ipar n with _ | p
    · exact tendsto_const_nhds
    · exact ha j p
  have hval : ∀ (p : IHist S → ℝ),
      (∀ n, 0 < cN (houseA W cT) (W.r cT z) (W.y cT z) j p n) → ∀ N,
      valN (atNum (houseA W cT) (W.r cT z) (W.y cT z)) 0 j p N
        = dsum N (fun n => π n * crraUtility σ
            (cN (houseA W cT) (W.r cT z) (W.y cT z) j p n)) := fun p hp N =>
    dsum_congr fun n _ => by
      show π n * uE σ (cN (houseA W cT) (W.r cT z) (W.y cT z) j p n) = _
      rw [uE_eq (hp n)]
      unfold uAny; rw [ite_eq_right hσ1.ne]
  have key : ∀ Mm, dsum Mm (fun n => π n * crraUtility σ
        (cN (houseA W cT) (W.r cT z) (W.y cT z) j b n))
      ≤ dsum Mm (fun n => π n * crraUtility σ
        (cN (houseA W cT) (W.r cT z) (W.y cT z) j (a j) n))
        + C * β ^ Mm / (1 - β) := by
    intro Mm
    set Fb : ℕ → IHist S → ℝ := fun q n => π n * crraUtility σ
      (ext (φ q) (nums (W.cut (φ q) cT) plain (zT (φ q))).1 n
        * ain (houseA W cT) j b n
        + ext (φ q) ((nums (W.cut (φ q) cT) plain (zT (φ q))).2 j) n - b n) with hFb
    set Fa : ℕ → IHist S → ℝ := fun q n => π n * crraUtility σ
      (ext (φ q) (nums (W.cut (φ q) cT) plain (zT (φ q))).1 n
        * ain (houseA W cT) j (ext (φ q) (aT (φ q) j)) n
        + ext (φ q) ((nums (W.cut (φ q) cT) plain (zT (φ q))).2 j) n
        - ext (φ q) (aT (φ q) j) n) with hFa
    have hcbTend : ∀ n, Tendsto (fun q =>
        ext (φ q) (nums (W.cut (φ q) cT) plain (zT (φ q))).1 n
          * ain (houseA W cT) j b n
          + ext (φ q) ((nums (W.cut (φ q) cT) plain (zT (φ q))).2 j) n - b n)
        atTop (𝓝 (cN (houseA W cT) (W.r cT z) (W.y cT z) j b n)) := fun n =>
      (((hrTend n).mul tendsto_const_nhds).add (hyTend j n)).sub tendsto_const_nhds
    have hcaTend : ∀ n, Tendsto (fun q =>
        ext (φ q) (nums (W.cut (φ q) cT) plain (zT (φ q))).1 n
          * ain (houseA W cT) j (ext (φ q) (aT (φ q) j)) n
          + ext (φ q) ((nums (W.cut (φ q) cT) plain (zT (φ q))).2 j) n
          - ext (φ q) (aT (φ q) j) n)
        atTop (𝓝 (cN (houseA W cT) (W.r cT z) (W.y cT z) j (a j) n)) := fun n =>
      (((hrTend n).mul (hainTend n)).add (hyTend j n)).sub (ha j n)
    have hheadB : Tendsto (fun q => dsum Mm (Fb q)) atTop
        (𝓝 (dsum Mm (fun n => π n * crraUtility σ
          (cN (houseA W cT) (W.r cT z) (W.y cT z) j b n)))) := by
      unfold dsum
      refine tendsto_finsetSum _ fun t _ => tendsto_finsetSum _ fun hh _ => ?_
      exact tendsto_const_nhds.mul
        (((continuousOn_Ici hσ1).continuousAt
          (Ici_mem_nhds (hbpos ⟨t, hh⟩))).tendsto.comp (hcbTend ⟨t, hh⟩))
    have hheadA : Tendsto (fun q => dsum Mm (Fa q)) atTop
        (𝓝 (dsum Mm (fun n => π n * crraUtility σ
          (cN (houseA W cT) (W.r cT z) (W.y cT z) j (a j) n)))) := by
      unfold dsum
      refine tendsto_finsetSum _ fun t _ => tendsto_finsetSum _ fun hh _ => ?_
      exact tendsto_const_nhds.mul
        (((continuousOn_Ici hσ1).continuousAt
          (Ici_mem_nhds (hpos j ⟨t, hh⟩))).tendsto.comp (hcaTend ⟨t, hh⟩))
    refine le_of_tendsto_of_tendsto hheadB (hheadA.add tendsto_const_nhds) ?_
    have hevM : ∀ᶠ q in atTop, Mm < φ q :=
      eventually_atTop.2 ⟨Mm + 1, fun q hq =>
        lt_of_lt_of_le (show Mm < q by omega) (hφ.id_le q)⟩
    have hposHead : ∀ᶠ q in atTop, ∀ n : IHist S, n.1 < Mm →
        0 < ext (φ q) (nums (W.cut (φ q) cT) plain (zT (φ q))).1 n
          * ain (houseA W cT) j b n
          + ext (φ q) ((nums (W.cut (φ q) cT) plain (zT (φ q))).2 j) n - b n := by
      have hev := (eventually_all_finset (Finset.range Mm)).2 fun t ht =>
        (eventually_all_finset Finset.univ).2 fun hh _ =>
          (hcbTend ⟨t, hh⟩).eventually (lt_mem_nhds (hbpos ⟨t, hh⟩))
      filter_upwards [hev] with q hq n hn
      exact hq n.1 (Finset.mem_range.2 hn) n.2 (Finset.mem_univ _)
    filter_upwards [hevM, hposHead] with q hq hqpos
    set T := φ q with hTdef
    set bT : Hist S T → ℝ := fun m => stopAt Mm b (emb T m) with hbT
    have hstop : Limits (houseA W cT) j (stopAt Mm b) :=
      stop_limits rfl hF (by show (0 : ℝ) ≤ 1 - W.P.δ; linarith [hb.δ_lt_one]) hbl Mm
    have hainStop : ∀ m : Hist S T,
        ain (houseA W cT) j (stopAt Mm b) (emb T m)
          = ain (frame (W.cut T cT) fun j => crraUtility ((W.cut T cT).σ j))
            j bT m := fun m => by
      have e1 := ain_loc W cT j bT m (fun j => uE (W.σ j))
        (fun j => crraUtility ((W.cut T cT).σ j))
      rw [← e1, ain_eq rfl, ain_eq rfl]
      rcases hp : ipar (emb T m) with _ | p
      · rfl
      · have hple : p.1 ≤ T := by
          have hr : m.1.val = p.1 + 1 := by
            simpa [itree, emb] using (itree S).rank_par (emb T m) p hp
          have hmT : m.1.val ≤ T := Nat.lt_succ_iff.mp m.1.isLt
          omega
        show stopAt Mm b p = CompleteLoopTreeInf.ext T bT p
        rw [ext_cut _ hple]
        rfl
    have hconsB : ∀ m : Hist S T,
        cN (frame (W.cut T cT) fun j => crraUtility ((W.cut T cT).σ j))
            (nums (W.cut T cT) plain (zT T)).1 (nums (W.cut T cT) plain (zT T)).2
            j bT m
          = (nums (W.cut T cT) plain (zT T)).1 m
            * ain (houseA W cT) j (stopAt Mm b) (emb T m)
            + (nums (W.cut T cT) plain (zT T)).2 j m - stopAt Mm b (emb T m) :=
      fun m => by unfold cN; rw [← hainStop m]
    have hlimT : Limits (frame (W.cut T cT)
        fun j => crraUtility ((W.cut T cT).σ j)) j bT := fun m =>
      ⟨(hstop (emb T m)).1, fun hk => by
        show bT m ≤ _
        rw [show bT m = stopAt Mm b (emb T m) from rfl, ← hainStop m]
        exact (hstop (emb T m)).2 hk⟩
    have hposT : ∀ m : Hist S T,
        0 < cN (frame (W.cut T cT) fun j => crraUtility ((W.cut T cT).σ j))
          (nums (W.cut T cT) plain (zT T)).1 (nums (W.cut T cT) plain (zT T)).2
          j bT m := fun m => by
      rw [hconsB m]
      by_cases hm : m.1.val < Mm
      · rw [ain_stop rfl (show (emb T m).1 ≤ Mm from hm.le),
          show stopAt Mm b (emb T m) = b (emb T m) from ite_eq_left hm]
        have h1 := hqpos (emb T m) hm
        rwa [ext_emb, ext_emb] at h1
      · rw [show stopAt Mm b (emb T m) = 0 from ite_eq_right hm, sub_zero]
        have hy : W.lq * yLow W.toVData lbar m0 c j
            ≤ (nums (W.cut T cT) plain (zT T)).2 j m :=
          ((hT T).2.2.2 m).income j |>.1
        have hr0 : 0 ≤ (nums (W.cut T cT) plain (zT T)).1 m :=
          ((hT T).2.2.2 m).returns.1
        have hain0 : 0 ≤ ain (houseA W cT) j (stopAt Mm b) (emb T m) :=
          ain_nonneg rfl hF (fun n => (hstop n).1) _
        linarith [hyl j, mul_nonneg hr0 hain0]
    have hbestT := ((hT T).2.1.best j).2.2 bT hlimT hposT
    have huN : ∀ p : Hist S T → ℝ,
        uN (frame (W.cut T cT) fun j => crraUtility ((W.cut T cT).σ j)) σ
            (nums (W.cut T cT) plain (zT T)).1 (nums (W.cut T cT) plain (zT T)).2 j p
          = dsum (T + 1) (ext T (fun m =>
              (frame (W.cut T cT) fun j => crraUtility ((W.cut T cT).σ j)).π j m
              * crraUtility σ (cN (frame (W.cut T cT)
                  fun j => crraUtility ((W.cut T cT).σ j))
                (nums (W.cut T cT) plain (zT T)).1
                (nums (W.cut T cT) plain (zT T)).2 j p m))) := fun p => by
      rw [← sum_trunc]
      unfold uN
      exact sum_congr rfl fun m _ => by rw [ext_emb]
    have hbestT' : uN (frame (W.cut T cT)
          fun j => crraUtility ((W.cut T cT).σ j)) σ
          (nums (W.cut T cT) plain (zT T)).1 (nums (W.cut T cT) plain (zT T)).2
          j bT
        ≤ uN (frame (W.cut T cT) fun j => crraUtility ((W.cut T cT).σ j)) σ
          (nums (W.cut T cT) plain (zT T)).1 (nums (W.cut T cT) plain (zT T)).2
          j (aT T j) := hbestT
    rw [huN bT, huN (aT T j), dsum_split (by omega : Mm ≤ T + 1),
      dsum_split (by omega : Mm ≤ T + 1)] at hbestT'
    set hbestT := hbestT' with hbestTdef
    have hheadBeq : dsum Mm (ext T (fun m =>
          (frame (W.cut T cT) fun j => crraUtility ((W.cut T cT).σ j)).π j m
          * crraUtility σ (cN (frame (W.cut T cT)
              fun j => crraUtility ((W.cut T cT).σ j))
            (nums (W.cut T cT) plain (zT T)).1
            (nums (W.cut T cT) plain (zT T)).2 j bT m))) = dsum Mm (Fb q) :=
      dsum_congr fun n hn => by
        have hemb : emb T (cutN T n (hn.le.trans hq.le)) = n := rfl
        rw [ext_cut _ (hn.le.trans hq.le), hconsB, hemb, ain_stop rfl hn.le,
          show stopAt Mm b n = b n from ite_eq_left hn,
          show (frame (W.cut T cT)
              fun j => crraUtility ((W.cut T cT).σ j)).π j
              (cutN T n (hn.le.trans hq.le)) = π n from rfl,
          ← ext_cut (nums (W.cut T cT) plain (zT T)).1 (hn.le.trans hq.le),
          ← ext_cut ((nums (W.cut T cT) plain (zT T)).2 j) (hn.le.trans hq.le)]
    have hheadAeq : dsum Mm (ext T (fun m =>
          (frame (W.cut T cT) fun j => crraUtility ((W.cut T cT).σ j)).π j m
          * crraUtility σ (cN (frame (W.cut T cT)
              fun j => crraUtility ((W.cut T cT).σ j))
            (nums (W.cut T cT) plain (zT T)).1
            (nums (W.cut T cT) plain (zT T)).2 j (aT T j) m))) = dsum Mm (Fa q) :=
      dsum_congr fun n hn => by
        have hain : ain (houseA W cT) j (ext T (aT T j)) n
            = ain (frame (W.cut T cT) fun j => crraUtility ((W.cut T cT).σ j))
              j (aT T j) (cutN T n (hn.le.trans hq.le)) :=
          ain_loc W cT j (aT T j) (cutN T n (hn.le.trans hq.le)) _ _
        rw [ext_cut _ (hn.le.trans hq.le)]
        show π n * crraUtility σ (cN (frame (W.cut T cT)
            fun j => crraUtility ((W.cut T cT).σ j))
          (nums (W.cut T cT) plain (zT T)).1 (nums (W.cut T cT) plain (zT T)).2
          j (aT T j) (cutN T n (hn.le.trans hq.le))) = Fa q n
        unfold cN
        simp only [hFa]
        rw [← hain,
          ← ext_cut (nums (W.cut T cT) plain (zT T)).1 (hn.le.trans hq.le),
          ← ext_cut ((nums (W.cut T cT) plain (zT T)).2 j) (hn.le.trans hq.le),
          ← ext_cut (aT T j) (hn.le.trans hq.le)]
    have htailW : dIco Mm (T + 1) π ≤ β ^ Mm / (1 - β) :=
      tail_weight_le h hβ0 hβ1 Mm (T + 1)
    have htailB : -(1 / (1 - σ)) * (β ^ Mm / (1 - β))
        ≤ dIco Mm (T + 1) (ext T (fun m =>
          (frame (W.cut T cT) fun j => crraUtility ((W.cut T cT).σ j)).π j m
          * crraUtility σ (cN (frame (W.cut T cT)
              fun j => crraUtility ((W.cut T cT).σ j))
            (nums (W.cut T cT) plain (zT T)).1
            (nums (W.cut T cT) plain (zT T)).2 j bT m))) := by
      have h1 : dIco Mm (T + 1) (fun n => π n * (-(1 / (1 - σ))))
          ≤ dIco Mm (T + 1) (ext T (fun m =>
            (frame (W.cut T cT) fun j => crraUtility ((W.cut T cT).σ j)).π j m
            * crraUtility σ (cN (frame (W.cut T cT)
                fun j => crraUtility ((W.cut T cT).σ j))
              (nums (W.cut T cT) plain (zT T)).1
              (nums (W.cut T cT) plain (zT T)).2 j bT m))) :=
        dIco_mono (fun n => by
          by_cases hn : n.1 ≤ T
          · rw [ext_cut _ hn]
            refine mul_le_mul_of_nonneg_left ?_ (hπpos n).le
            have hfl := floor_le hσ1 (hposT (cutN T n hn)).le
            rwa [neg_div] at hfl
          · unfold CompleteLoopTreeInf.ext; rw [dite_eq_right hn]
            exact mul_nonpos_of_nonneg_of_nonpos (hπpos n).le
              (neg_nonpos.mpr (by positivity : (0:ℝ) ≤ 1 / (1 - σ)))) Mm (T + 1)
      have h2 : dIco Mm (T + 1) (fun n => π n * (-(1 / (1 - σ))))
          = -(1 / (1 - σ)) * dIco Mm (T + 1) π := by
        unfold dIco
        rw [Finset.mul_sum]
        exact sum_congr rfl fun t _ => by
          rw [Finset.mul_sum]
          exact sum_congr rfl fun hh _ => by ring
      rw [h2] at h1
      refine le_trans ?_ h1
      have hc0 : (0:ℝ) ≤ 1 / (1 - σ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left htailW hc0]
    have htailA : dIco Mm (T + 1) (ext T (fun m =>
          (frame (W.cut T cT) fun j => crraUtility ((W.cut T cT).σ j)).π j m
          * crraUtility σ (cN (frame (W.cut T cT)
              fun j => crraUtility ((W.cut T cT).σ j))
            (nums (W.cut T cT) plain (zT T)).1
            (nums (W.cut T cT) plain (zT T)).2 j (aT T j) m)))
        ≤ |crraUtility σ (gTop W.toVData M)| * (β ^ Mm / (1 - β)) := by
      have h1 : dIco Mm (T + 1) (ext T (fun m =>
            (frame (W.cut T cT) fun j => crraUtility ((W.cut T cT).σ j)).π j m
            * crraUtility σ (cN (frame (W.cut T cT)
                fun j => crraUtility ((W.cut T cT).σ j))
              (nums (W.cut T cT) plain (zT T)).1
              (nums (W.cut T cT) plain (zT T)).2 j (aT T j) m)))
          ≤ dIco Mm (T + 1) (fun n =>
            π n * |crraUtility σ (gTop W.toVData M)|) :=
        dIco_mono (fun n => by
          by_cases hn : n.1 ≤ T
          · rw [ext_cut _ hn]
            refine mul_le_mul_of_nonneg_left ?_ (hπpos n).le
            have hcons := ((hT T).2.2.2 (cutN T n hn)).consumption j
            have hposc : 0 < cN (frame (W.cut T cT)
                fun j => crraUtility ((W.cut T cT).σ j))
                (nums (W.cut T cT) plain (zT T)).1
                (nums (W.cut T cT) plain (zT T)).2 j (aT T j) (cutN T n hn) :=
              ((hT T).2.1.best j).2.1 _
            exact le_trans (monoOn hσ1 hposc.le (le_trans hposc.le hcons.2) hcons.2)
              (le_abs_self _)
          · unfold CompleteLoopTreeInf.ext; rw [dite_eq_right hn]
            exact mul_nonneg (hπpos n).le (abs_nonneg _)) Mm (T + 1)
      have h2 : dIco Mm (T + 1) (fun n =>
            π n * |crraUtility σ (gTop W.toVData M)|)
          = |crraUtility σ (gTop W.toVData M)| * dIco Mm (T + 1) π := by
        unfold dIco
        rw [Finset.mul_sum]
        exact sum_congr rfl fun t _ => by
          rw [Finset.mul_sum]
          exact sum_congr rfl fun hh _ => by ring
      rw [h2] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_left htailW (abs_nonneg _))
    rw [hheadBeq, hheadAeq] at hbestT
    have hCX : C * β ^ Mm / (1 - β)
        = |crraUtility σ (gTop W.toVData M)| * (β ^ Mm / (1 - β))
          + (1 / (1 - σ)) * (β ^ Mm / (1 - β)) := by ring
    linarith [hbestT, htailB, htailA, hCX.le]
  have htend : Tendsto (fun N => C * β ^ N / (1 - β)) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).const_mul C
    have h2 := h1.div_const (1 - β)
    simpa using h2
  filter_upwards [htend.eventually_lt_const hε] with N hN
  rw [hval b hbpos N, hval (a j) (hpos j) N]
  linarith [key N, hN.le]

/-- **The slopes pass to the limit below log (PROVED).** Shares,
marginal utilities and what investment brings move continuously
with the clamped plans (`nums_contA` and the `A` continuity
lemmas); at a fixed node they agree with the cut far enough out
(`xN_loc`, `dSplit_loc`, `dInv_loc`), where a decisive group
gaining puts the ballot at that end. -/
theorem slopesA_of_limit {zT : ∀ T, Plan (Hist S T)} {aT : ∀ T, I → Hist S T → ℝ}
    {φ : ℕ → ℕ} {z : Plan (IHist S)} {a : I → IHist S → ℝ} (hφ : StrictMono φ)
    (hT : ∀ T, VHypTA (W.cut T cT) lbar M ch (fun _ => m0) ∧
      VoteEq (W.cut T cT) plain (zT T) (aT T) ∧ Slopes (W.cut T cT) plain (zT T) (aT T) ∧
      ∀ n, NodeBoundsA (W.cut T cT) lbar m0 M c ch (zT T) (aT T) n)
    (hzext : ∀ n i, Tendsto (fun q => ext (φ q) (fun m => zT (φ q) m i) n)
      atTop (𝓝 (z n i)))
    (ha : ∀ j n, Tendsto (fun q => ext (φ q) (aT (φ q) j) n) atTop (𝓝 (a j n)))
    (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) (hzB : z ∈ ZBox (W.full cT) M ch)
    (hfull : VHypTA (W.full cT) lbar M ch (fun _ => m0))
    (hmem : ∀ T (m : Hist S T), m.1.val < T → ∀ i,
      zT T m i ∈ Set.Icc (W.zlo m0 cT (emb T m) i) (W.zhi M ch (emb T m) i))
    (hlohi : ∀ n i, W.zlo m0 cT n i ≤ W.zhi M ch n i)
    (hzbox : ∀ n i, z n i ∈ Set.Icc (W.zlo m0 cT n i) (W.zhi M ch n i))
    (hpos : ∀ j n, 0 < cN (houseA W cT) (W.r cT z) (W.y cT z) j (a j) n)
    (hm0 : 0 < m0) : W.Slopes cT z a := by
  set lo := W.zlo m0 cT
  set hi := W.zhi M ch
  set zc : ℕ → Plan (IHist S) := fun q n i =>
    clampR (lo n i) (hi n i) (ext (φ q) (fun m => zT (φ q) m i) n) with hzcdef
  set ac : ℕ → I → IHist S → ℝ := fun q j => ext (φ q) (aT (φ q) j) with hacdef
  set ρ : IHist S → ℝ → ℝ := hold (fun _ => m0) M
  have hev : ∀ (n : IHist S) (d : ℕ), ∀ᶠ q in atTop, n.1 + d < φ q := fun n d =>
    eventually_atTop.2 ⟨n.1 + d + 1, fun q hq =>
      lt_of_lt_of_le (show n.1 + d < q by omega) (hφ.id_le q)⟩
  have hzc : ∀ n i, Tendsto (fun q => zc q n i) atTop (𝓝 (z n i)) := fun n i => by
    have hcl : Continuous (clampR (lo n i) (hi n i)) :=
      continuous_const.max (continuous_id.min continuous_const)
    have h1 := (hcl.tendsto _).comp (hzext n i)
    rwa [clampR_eq (hzbox n i)] at h1
  have hzct : Tendsto zc atTop (𝓝 z) :=
    tendsto_pi_nhds.2 fun n => tendsto_pi_nhds.2 fun i => hzc n i
  have hzcB : ∀ q, zc q ∈ ZBox (W.full cT) M ch := fun q n => by
    have hb' : ∀ i, zc q n i ∈ Set.Icc (lo n i) (hi n i) :=
      fun i => clampR_mem (hlohi n i) _
    exact ⟨⟨hm0.le.trans (hb' 0).1, (hb' 0).2⟩, hb' 1, hb' 2, hb' 3⟩
  have hbandq : ∀ q n, m0 ≤ zc q n 0 ∧ zc q n 0 ≤ M := fun q n =>
    clampR_mem (hlohi n 0) _
  have hhere : ∀ q (m : Hist S (φ q)), m.1.val < φ q → ∀ i,
      zc q (emb (φ q) m) i = zT (φ q) m i := fun q m hm i => by
    show clampR (lo _ i) (hi _ i) (ext (φ q) (fun m => zT (φ q) m i) (emb (φ q) m)) = _
    rw [ext_emb, clampR_eq (hmem _ m hm i)]
  have hAg' : ∀ q (m : Hist S (φ q)), m.1.val < φ q →
      Agree (zT (φ q)) (zc q) m0 M m := fun q m hm =>
    ⟨hhere q m hm, ⟨(hmem _ m hm 0).1, (hmem _ m hm 0).2⟩, fun p hp => by
      have hr : m.1.val = p.1.val + 1 := (histTree S (φ q)).rank_par _ _ hp
      have hp' : p.1.val < φ q := by omega
      exact ⟨hhere q p hp', (hmem _ p hp' 0).1, (hmem _ p hp' 0).2⟩⟩
  have hAg : ∀ q (n : IHist S) (hq : n.1 < φ q),
      Agree (zT (φ q)) (zc q) m0 M (cutN (φ q) n hq.le) := fun q n hq =>
    hAg' q _ hq
  have hzw : Tendsto zc atTop (𝓝[ZBox (W.full cT) M ch] z) :=
    tendsto_nhdsWithin_iff.2 ⟨hzct, Eventually.of_forall hzcB⟩
  have hnums := ((nums_contA (MM := M) hfull).continuousWithinAt hzB).tendsto.comp hzw
  have hN1 : ∀ m, Tendsto (fun q => (nums (W.full cT) ρ (zc q)).1 m)
      atTop (𝓝 ((nums (W.full cT) ρ z).1 m)) := fun m =>
    tendsto_pi_nhds.1 ((continuous_fst.tendsto _).comp hnums) m
  have hN2 : ∀ j m, Tendsto (fun q => (nums (W.full cT) ρ (zc q)).2 j m)
      atTop (𝓝 ((nums (W.full cT) ρ z).2 j m)) := fun j m =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp hnums) j) m
  have hkN : ∀ m, Tendsto (fun q => kN (W.full cT) ρ (zc q) m)
      atTop (𝓝 (kN (W.full cT) ρ z m)) := fun m =>
    ((continuousOn_univ.1 (kN_contA (V := W.full cT) (ψ := fun _ => m0) (M := M) m)).tendsto
      z).comp hzct
  have hcap : ∀ m, Tendsto (fun q => cap (W.full cT) (zc q) m)
      atTop (𝓝 (cap (W.full cT) z m)) := fun m =>
    ((continuousOn_univ.1 (cap_contA (V := W.full cT) m)).tendsto z).comp hzct
  have hain : ∀ (u : I → ℝ → ℝ) j m, Tendsto
      (fun q => ain (frame (W.full cT) u) j (ac q j) m)
      atTop (𝓝 (ain (frame (W.full cT) u) j (a j) m)) := fun u j m => by
    unfold ain
    rcases (frame (W.full cT) u).tr.par m with _ | p
    · exact tendsto_const_nhds
    · exact ha j p
  have hKp : ∀ m, 0 < kN (W.full cT) ρ z m := fun m => kN_posA hfull z m
  have hCp : ∀ m, 0 < cap (W.full cT) z m := fun m => cap_posA hfull hzB m
  have hxNρ : ∀ m j, Tendsto (fun q => xN (W.full cT) ρ (zc q) (ac q) m j)
      atTop (𝓝 (xN (W.full cT) ρ z a m j)) := fun m j =>
    (hain _ j m).div (hkN m) (hKp m).ne'
  obtain ⟨ex, emu, eds,
  edi⟩ := marg_hold_plain (W := W) (c := cT) (a := a) hband
  have hxN : ∀ m j, Tendsto (fun q => xN (W.full cT) plain (zc q) (ac q) m j)
      atTop (𝓝 (xN (W.full cT) plain z a m j)) := fun m j => by
    have h1 := hxNρ m j
    rw [ex] at h1
    exact h1.congr fun q => congrArg (fun f => f m j)
      (marg_hold_plain (W := W) (c := cT) (z := zc q) (a := ac q) (hbandq q)).1
  have hcN : ∀ j m, Tendsto (fun q => cN (frame (W.full cT)
        fun j => crraUtility ((W.full cT).σ j))
        (nums (W.full cT) ρ (zc q)).1 (nums (W.full cT) ρ (zc q)).2 j (ac q j) m)
      atTop (𝓝 (cN (frame (W.full cT) fun j => crraUtility ((W.full cT).σ j))
        (nums (W.full cT) ρ z).1 (nums (W.full cT) ρ z).2 j (a j) m)) := fun j m =>
    (((hN1 m).mul (hain _ j m)).add (hN2 j m)).sub (ha j m)
  have hcNp : ∀ j m, 0 < cN (frame (W.full cT)
        fun j => crraUtility ((W.full cT).σ j))
        (nums (W.full cT) ρ z).1 (nums (W.full cT) ρ z).2 j (a j) m := fun j m => by
    rw [(nums_hold_plain (V := W.full cT) (ψ := fun _ => m0) (M := M) (z := z)
      fun n _ => hband n).1]
    exact hpos j m
  have hmu : ∀ j m, Tendsto (fun q => mu (W.full cT) plain (zc q) (ac q) j m)
      atTop (𝓝 (mu (W.full cT) plain z a j m)) := fun j m => by
    have h1 : Tendsto (fun q => mu (W.full cT) ρ (zc q) (ac q) j m)
        atTop (𝓝 (mu (W.full cT) ρ z a j m)) :=
      tendsto_const_nhds.mul ((hcN j m).rpow_const (Or.inl (hcNp j m).ne'))
    rw [emu] at h1
    exact h1.congr fun q => congrArg (fun f => f j m)
      (marg_hold_plain (W := W) (c := cT) (z := zc q) (a := ac q) (hbandq q)).2.1
  have hdS : ∀ m j, Tendsto (fun q => dSplit (W.full cT) plain (zc q) (ac q) m j)
      atTop (𝓝 (dSplit (W.full cT) plain z a m j)) := fun m j =>
    (hmu j m).mul (tendsto_const_nhds.sub (hxN m j))
  have hmpc : ∀ m, Tendsto (fun q => mpc (W.full cT) ρ (zc q) m)
      atTop (𝓝 (mpc (W.full cT) ρ z m)) := fun m =>
    tendsto_const_nhds.mul
      (((hfull.mreg.bs_cont.continuousAt (Ioi_mem_nhds (hKp m))).tendsto.comp
        (hkN m)).mul ((hcap m).rpow_const (Or.inl (hCp m).ne')))
  have hmInc : ∀ m j, Tendsto (fun q => mInc (W.full cT) plain (zc q) (ac q) m j)
      atTop (𝓝 (mInc (W.full cT) plain z a m j)) := fun m j => by
    have h1 : Tendsto (fun q => mInc (W.full cT) ρ (zc q) (ac q) m j)
        atTop (𝓝 (mInc (W.full cT) ρ z a m j)) :=
      ((hxNρ m j).mul ((((tendsto_const_nhds.sub
        ((hzc m 2).mul tendsto_const_nhds)).mul (hmpc m)).add
        ((tendsto_const_nhds.mul (hmpc m)).sub tendsto_const_nhds)))).add
        (tendsto_const_nhds.mul (((tendsto_const_nhds.sub
          ((tendsto_const_nhds.sub (hzc m 2)).mul tendsto_const_nhds)).mul (hmpc m))))
    have hp : ∀ (w : Plan (IHist S)) (bb : I → IHist S → ℝ),
        (∀ n, m0 ≤ w n 0 ∧ w n 0 ≤ M) →
        mInc (W.full cT) ρ w bb = mInc (W.full cT) plain w bb := fun w bb hw => by
      funext k j
      unfold mInc mpc
      rw [(marg_hold_plain (W := W) (c := cT) (a := bb) hw).1,
        kN_plain (V := W.full cT) fun n _ => hw n]
    simp only [hp _ _ (hbandq _), hp _ _ hband] at h1
    exact h1
  have hdI : ∀ m j, Tendsto (fun q => W.dInv cT plain (zc q) (ac q) m j)
      atTop (𝓝 (W.dInv cT plain z a m j)) := fun m j =>
    (((hmu j m).mul (hxN m j)).neg).add
      (tendsto_finsetSum _ fun s _ => ((hmu j (ich m s)).mul
        (hmInc (ich m s) j)).div_const _)
  have hwt : ∀ m j, Tendsto
      (fun q => (W.rl m).weights (xN (W.full cT) plain (zc q) (ac q) m) j)
      atTop (𝓝 ((W.rl m).weights (xN (W.full cT) plain z a m) j)) := fun m j =>
    ((W.keep.cont hfull.weights_cont m j).tendsto _).comp
      (tendsto_pi_nhds.2 fun j => hxN m j)
  have hcut : ∀ (n : IHist S) q (hq : n.1 < φ q),
      xN (W.full cT) plain (zc q) (ac q) n
        = xN (W.cut (φ q) cT) plain (zT (φ q)) (aT (φ q)) (cutN (φ q) n hq.le) ∧
      dSplit (W.full cT) plain (zc q) (ac q) n
        = dSplit (W.cut (φ q) cT) plain (zT (φ q)) (aT (φ q)) (cutN (φ q) n hq.le) :=
    fun n q hq => by
      have e1 := (marg_hold_plain (W := W) (c := cT) (a := ac q) (hbandq q)).1
      have e3 := (marg_hold_plain (W := W) (c := cT) (a := ac q) (hbandq q)).2.2.1
      exact ⟨by rw [← e1]; funext j; exact xN_loc (hAg q n hq) j,
        by rw [← e3]; funext j; exact dSplit_loc (hAg q n hq) hq j⟩
  have hcutI : ∀ (n : IHist S) q (hq : n.1 + 1 < φ q),
      W.dInv cT plain (zc q) (ac q) n
        = dInv (W.cut (φ q) cT) plain (zT (φ q)) (aT (φ q))
          (cutN (φ q) n (by omega)) := fun n q hq => by
    have e4 := (marg_hold_plain (W := W) (c := cT) (a := ac q) (hbandq q)).2.2.2
    rw [← e4]
    funext j
    exact dInv_loc (n := cutN (φ q) n (by omega)) hq
      (hAg q n (by omega))
      (fun s => hAg' q _ (by
        show (CompleteLoopRepairRisk.child (cutN (φ q) n (by omega))
          (by show n.1 < φ q; omega) s).1.val < φ q
        exact hq)) j
  refine ⟨fun n G hG hp => ?_, fun n G hG hp => ?_, fun n G hG hp => ?_,
    fun n G hG hp => ?_⟩
  · refine lim_of_ev (hzc n 2) ?_
    filter_upwards [hev n 0, decisive_ev (hwt n) hG,
      (eventually_all_finset G).2 fun i hi =>
        (hdS n i).eventually (lt_mem_nhds (hp i hi))] with q hq hd hgain
    have hq' : n.1 < φ q := by omega
    obtain ⟨e1,
  e2⟩ := hcut n q hq'
    refine Eq.trans (hhere q (cutN (φ q) n hq'.le) hq' 2) ?_
    rw [e1] at hd
    exact (hT (φ q)).2.2.1.split_up _ G hd fun i hi => by rw [← e2]; exact hgain i hi
  · refine lim_of_ev (hzc n 2) ?_
    filter_upwards [hev n 0, decisive_ev (hwt n) hG,
      (eventually_all_finset G).2 fun i hi =>
        (hdS n i).eventually (gt_mem_nhds (hp i hi))] with q hq hd hgain
    have hq' : n.1 < φ q := by omega
    obtain ⟨e1,
  e2⟩ := hcut n q hq'
    refine Eq.trans (hhere q (cutN (φ q) n hq'.le) hq' 2) ?_
    rw [e1] at hd
    exact (hT (φ q)).2.2.1.split_down _ G hd fun i hi => by rw [← e2]; exact hgain i hi
  · refine lim_of_ev (hzc n 3) ?_
    filter_upwards [hev n 1, decisive_ev (hwt n) hG,
      (eventually_all_finset G).2 fun i hi =>
        (hdI n i).eventually (lt_mem_nhds (hp i hi))] with q hq hd hgain
    have hq' : n.1 < φ q := by omega
    obtain ⟨e1, -⟩ := hcut n q hq'
    refine Eq.trans (hhere q (cutN (φ q) n hq'.le) hq' 3) ?_
    rw [e1] at hd
    exact (hT (φ q)).2.2.1.invest_up _ G hd fun i hi => by
      rw [← hcutI n q hq]; exact hgain i hi
  · refine lim_of_ev (hzc n 3) ?_
    filter_upwards [hev n 1, decisive_ev (hwt n) hG,
      (eventually_all_finset G).2 fun i hi =>
        (hdI n i).eventually (gt_mem_nhds (hp i hi))] with q hq hd hgain
    have hq' : n.1 < φ q := by omega
    obtain ⟨e1, -⟩ := hcut n q hq'
    refine Eq.trans (hhere q (cutN (φ q) n hq'.le) hq' 3) ?_
    rw [e1] at hd
    exact (hT (φ q)).2.2.1.invest_down _ G hd fun i hi => by
      rw [← hcutI n q hq]; exact hgain i hi

omit [DecidableEq S] in
/-- **From slopes to no gain below log (PROVED).** `gain_posA`
turns a gain into positive income change at marginal utility
below log; the ballot lemmas are read at curvature two with
those weights, where their standing conditions hold. -/
theorem voteEqA_of_slopes (hb : VoteBaseA W.toVData lbar) (h : InfOK W lbar k)
    {z : Plan (IHist S)} {a : I → IHist S → ℝ}
    (hfull : VHypTA (W.full cT) lbar M ch (fun _ => m0))
    (hzB : z ∈ ZBox (W.full cT) M ch) (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M)
    (hm0 : 0 < m0) (hmK : m0 ≤ W.P.K0)
    (hlim : ∀ j, Limits (houseA W cT) j (a j))
    (hpos : ∀ j n, 0 < cN (houseA W cT) (W.r cT z) (W.y cT z) j (a j) n)
    (hbest : ∀ j b, Limits (houseA W cT) j b →
      (∀ n, 0 < cN (houseA W cT) (W.r cT z) (W.y cT z) j b n) → ∀ ε > 0,
      ∀ᶠ N in atTop, valN (atNum (houseA W cT) (W.r cT z) (W.y cT z)) 0 j b N
        ≤ valN (atNum (houseA W cT) (W.r cT z) (W.y cT z)) 0 j (a j) N + ε)
    (hclear : ∀ n, z n 0 = ∑ j, a j n)
    (hbuild : ∀ n, z n 1 = capOut (W.full cT) plain z n)
    (hsplit : ∀ n, z n 2 ∈ Set.Icc (W.lo n) (W.hi n))
    (hshare : ∀ n, z n 3 ∈ Set.Icc (0 : ℝ) 1)
    (hslopes : W.Slopes cT z a) : VoteEqA W cT z a := by
  set U := sigW W (fun _ => 2) with hU
  have hfull2 := hypT_two hfull
  have hzB2 : z ∈ ZBox (U.full cT) M ch := hzB
  have hπ : ∀ j n, 0 < (houseA W cT).π j n := fun j n =>
    mul_pos (pow_pos (hb.reg.β_pos j) _) (h.pr_pos n)
  have hF : ∀ j, 0 ≤ (houseA W cT).F0 j := fun j =>
    mul_nonneg (hb.x0_nonneg j) hb.reg.K0_pos.le
  set m : I → IHist S → ℝ := mu (W.full cT) plain z a with hmdef
  have hm : ∀ j n, 0 < m j n := fun j n =>
    mul_pos (hπ j n) (Real.rpow_pos_of_pos (hpos j n) _)
  have hx0 : ∀ n j, 0 ≤ xN (W.full cT) plain z a n j := fun n j => by
    rw [← (marg_hold_plain (W := W) (c := cT) (a := a) hband).1]
    refine div_nonneg ?_ (kN_posA hfull z n).le
    exact ain_nonneg (E := houseA W cT) rfl (hF j) (fun m => (hlim j m).1) n
  have hvw : ∀ n, vw (U.full cT) plain z a n = xN (W.full cT) plain z a n :=
    fun n => funext fun j => max_eq_right (hx0 n j)
  have hgain := fun {i n y' N0} => gain_posA (W := W) (c := cT) (z := z) (a := a)
    (y' := y') (N0 := N0) (n := n) hb.σ_pos hπ h.open_or (hlim i) (hpos i)
    (hbest i)
  have hl0 : LoanOK (U.full cT) lbar M m0 4 (fun _ => m0) (fun _ _ => 0) :=
    { nonneg := fun _ _ => le_rfl
      carry := fun j n => by
        have hbef : bef (U.full cT).tr (fun (_ : I) (_ : IHist S) => (0 : ℝ)) j n
            = 0 := by unfold bef; split <;> rfl
        rw [hbef, mul_zero, mul_zero]
        exact mul_nonneg (lab_nonneg hfull2 j n) (low_pos hfull2 n).le }
  refine ⟨hlim, hpos, hbest, hclear, hbuild, hsplit, hshare, ?_, ?_⟩
  · rintro n τ hτ ⟨G, hG, hg⟩
    refine split_no_move_at (W := U) (c := cT) (a := a) hm
      (fun n G _ hG' hp => hslopes.split_up n G (by rwa [hvw] at hG')
        fun i hi => mul_pos (hm i n) (hp i hi))
      (fun n G _ hG' hp => hslopes.split_down n G (by rwa [hvw] at hG')
        fun i hi => mul_neg_of_pos_of_neg (hm i n) (hp i hi))
      hfull2 hzB2 hband n τ hτ G (by rw [hvw]; exact hG)
      fun i hi => hgain (fun k hk => ?_) (hg i hi)
    show ySplit (W.full cT) plain z a n τ i k - W.y cT z i k = 0
    unfold ySplit VInf.y
    rw [ite_eq_right fun e => by rw [e] at hk; omega]; ring
  · rintro n θ hθ ⟨G, hG, hg⟩
    refine invest_no_move_at (W := U) (c := cT) (a := a) hm hbuild
      (fun j n => by
        have hbef : bef (U.full cT).tr (fun (_ : I) (_ : IHist S) => (0 : ℝ)) j n
            = 0 := by unfold bef; split <;> rfl
        rw [hbef, neg_zero]
        exact ain_nonneg (E := houseA W cT) rfl (hF j)
          (fun m => (hlim j m).1) n)
      (fun n G _ hG' hp => hslopes.invest_up n G (by rwa [hvw] at hG')
        fun i hi => hp i hi)
      (fun n G _ hG' hp => hslopes.invest_down n G (by rwa [hvw] at hG')
        fun i hi => hp i hi)
      hfull2 hl0 hm0 hmK hzB2 hband n θ hθ G (by rw [hvw]; exact hG)
      fun i hi => hgain (fun k hk => ?_) (hg i hi)
    show yInv (W.full cT) plain z a n θ i k - W.y cT z i k = 0
    unfold yInv VInf.y
    rw [ite_eq_right fun e => by rw [e] at hk; omega,
      ite_eq_right (show ¬ (W.full cT).tr.par k = some n from fun e => by
        have hr : k.1 = n.1 + 1 := (itree S).rank_par k n e
        omega)]
    ring

variable {D : VData I κ J}

/-- **Vote equilibria below log with no last date (PROVED).**
From `VoteBaseA`, everybody working and every curvature below
one, one band for capital and one floor under compute serve
every tree with no last date within the levy and closure
limits. On each there is a vote equilibrium at `uAny`: best
plans, claims adding up to capital, compute built from the
rent, and ballots no decisive group can better. Composed from
`bandsA_of_voteBaseA`, `limitA_from`, `bestA_of_limit`,
`slopesA_of_limit` and `voteEqA_of_slopes`, by name. -/
theorem below_log_in_band [Nonempty I] (b : VoteBaseA D lbar)
    (hℓ : ∀ j, 0 < D.ℓ j) (hσ : ∀ j, D.σ j < 1) (k : ℕ) :
    ∃ m0 M cT ch, 0 < m0 ∧ 0 < cT ∧
      ∀ (S : Type u) [Fintype S] [DecidableEq S] [Nonempty S] (W : VInf S I κ J),
        W.toVData = D → InfOK W lbar k →
        ∃ z a, VoteEqA W cT z a ∧ (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
          (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧
          ∀ n, baseN (W.full cT) z n ≤ topN (W.full cT) plain z n := by
  obtain ⟨m0, M, c, cT, ch, B⟩ := bandsA_of_voteBaseA (D := D) (lbar := lbar) b hℓ hσ k
  have hm0 : 0 < m0 := B.2.2.2.1
  have hcT : 0 < cT := B.2.2.2.2.2.2.1.trans_le B.2.2.2.2.2.2.2.1
  refine ⟨m0, M, cT, ch, hm0, hcT, fun S _ _ _ W hW h => ?_⟩
  subst hW
  obtain ⟨zT, aT, φ, z, a, hφ, hT, hzext, ha, hband, hcapband, hzB, hfull,
    hmem, hlohi, hzbox, hclear, hbuild, hsplit, hshare, hrTend, hyTend,
    hlim,
  hpos⟩ := limitA_from h B
  have hyl : ∀ j, 0 < W.lq * yLow W.toVData lbar m0 c j := fun j =>
    mul_pos W.keep.lq_pos (B.2.2.2.2.2.2.2.2.1 j)
  have hbest := bestA_of_limit h b hσ hyl hφ hT hrTend hyTend ha hpos
  have hslopes := slopesA_of_limit hφ hT hzext ha hband hzB hfull hmem hlohi
    hzbox hpos hm0
  have hv := voteEqA_of_slopes b h hfull hzB hband hm0 B.2.2.2.2.1 hlim hpos
    hbest hclear hbuild hsplit hshare hslopes
  refine ⟨z, a, hv, hband, hcapband, fun n => ?_⟩
  have h1 := base_le_topA hfull hzB n
  rwa [topN_plain (V := W.full cT) (ψ := fun _ => m0) (M := M)
    (fun n _ => hband n) (inner_full n)] at h1

section Loop

open InstitutionalAccessControl CompleteLoopRepairRisk CompleteLoopRepairTree
  CompleteLoopRepairLedger CompleteLoopRepairInfinite CompleteLoopVoteTreeChain
  CompleteLoopVoteTight CompleteLoopVoteTreeOwners

variable {St : Type u} [Fintype St] {e : St → Disturbance}
  {x0 : InstitutionalState} {f : LevyRule St} {P : List St → St → ℝ}
  {u : ℝ}

/-- **The complete loop with no last date below log (PROVED).**
Everybody works and every curvature is below one. There is a
vote equilibrium with no last date in which the chain holds at
every node, output is used up by named uses, and the
settlement holds between each node and the next. Capital
carried out stays in `[m0, M]`, capacity in `[cT, ch]`. The
chain is `node_links` at curvature two joined by `node_chain`,
as in `loop_any_curvature`; the equilibrium is
`below_log_in_band`. -/
theorem loop_below_log [DecidableEq St] [Nonempty St] [Nonempty I]
    (b : VoteBaseA D lbar) (hℓ : ∀ j, 0 < D.ℓ j) (hσ : ∀ j, D.σ j < 1)
    (hu : 0 ≤ u) (hx0 : InstitutionalViability x0)
    (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hlev : ∀ n : IHist St, (levyAt e x0 f (ihl n) : ℝ) * u ≤ lbar)
    (hrow : ∀ n, row (itree St) (fun n => switchAt e x0 f (ihl n)) n ≤ k) :
    ∃ (m0 M cT ch : ℝ) (z : Plan (IHist St)) (a : I → IHist St → ℝ),
      0 < m0 ∧ 0 < cT ∧ CompleteA e x0 f P D u cT z a ∧
      (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ ∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch := by
  obtain ⟨m0, M, cT, ch, hm0, hcT, H⟩ := below_log_in_band b hℓ hσ k
  obtain ⟨z, a, hv, hband, hcap,
  hbase⟩ := H St (onTree e x0 f P D u) rfl
    (onTree_ok hu hP hP1 hlev hrow)
  set V' := voteOn (itree St) ihl e x0 f P (sigD D fun _ => 2) u fun _ => cT
  have hb2 := voteBase_two b
  have hK : ∀ n, 0 < kN V' plain z n := fun n => by
    unfold kN
    rcases V'.tr.par n with _ | p
    · show 0 < D.P.K0
      exact hb2.reg.K0_pos
    · exact hm0.trans_le (hband p).1
  have hC : ∀ n, 0 < cap V' z n := fun n => by
    unfold cap
    rcases V'.tr.par n with _ | p
    · exact CompleteLoopRationed.capTot_pos hb2.reg
    · exact hcT.trans_le (hcap p).1
  have hkept : Kept V' z a :=
    ⟨hv.limits, hv.pos, hv.clear, hv.build, hv.split_mem, hv.share_mem⟩
  have hn := node_links hb2 (fun n => mul_nonneg (Nat.cast_nonneg _) hu) hlev
    hkept hK hC fun n _ => hbase n
  obtain ⟨hch,
  hsp⟩ := node_chain (D := D) (cl := fun _ => cT)
    (infinite_follows hP) hx0
    ⟨hv.limits, hv.pos, hv.clear, hv.build, hv.split_mem, hv.share_mem⟩
    fun n => by
      obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10,
  e11⟩ := hn n
      exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩
  exact ⟨m0, M, cT, ch, z, a, hm0, hcT, ⟨hv, hch, hsp⟩, hband, hcap⟩

end Loop

section Witness

open InstitutionalAccessControl CompleteLoopRepairRisk CompleteLoopRepairTree
  CompleteLoopRepairLedger CompleteLoopRepairInfinite CompleteLoopVoteTreeChain
  CompleteLoopVoteTight CompleteLoopVoteTreeOwners CompleteLoopVoteTreeHours
  CompleteLoopTreeRangeWitness CompleteLoopVoteTreeWitness

/-- **Witness: the yearly town at curvature `1 / 2`, with no
last date (PROVED).** Both households work, votes by claims,
the tight rule, a cut with chance `1 / 4` after every history,
and every curvature set to `1 / 2`: the complete loop below
log, by `loop_below_log` applied by name. -/
theorem below_log_forever_witness :
    ∃ (m0 M cT ch : ℝ) (z : Plan (IHist Bool)) (a : Fin 2 → IHist Bool → ℝ),
      0 < m0 ∧ 0 < cT ∧
      CompleteA shock canonicalInstitutionalState
        (tightRule canonicalInstitutionalState) cutP
        (sigD workD (fun _ => 1 / 2)) (1 / 10000) cT z a ∧
      (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧
      (∀ j, (sigD workD (fun _ => 1 / 2)).σ j = 1 / 2) ∧
      ∀ j, 0 < (sigD workD (fun _ => 1 / 2)).ℓ j := by
  have hbA : VoteBaseA (sigD workD (fun _ => 1 / 2)) (1 / 50) :=
    voteBaseA_sig (VoteBaseA.of_voteBase (hours_base yearG_base))
      fun j => ⟨by norm_num, by norm_num⟩
  have hℓ : ∀ j, 0 < (sigD workD (fun _ => 1 / 2)).ℓ j := fun j =>
    div_pos (CompleteLoopHours.eff_pos yearG_base.hreg
      (by fin_cases j <;> norm_num [yearG])) (CompleteLoopHours.Th_pos yearG_base.hreg)
  obtain ⟨m0, M, cT, ch, z, a, hm0, hcT, hcomp, hband, hcap⟩ :=
    loop_below_log (St := Bool) (e := shock)
      (x0 := canonicalInstitutionalState) (P := cutP) (u := 1 / 10000)
      (k := 1) hbA hℓ (fun j => by show (1 / 2 : ℝ) < 1; norm_num) (by norm_num)
      canonical_institutional_viability
      (fun _ s => by cases s <;> norm_num [cutP])
      (fun _ => by norm_num [cutP]) tight_there.1 tight_there.2
  exact ⟨m0, M, cT, ch, z, a, hm0, hcT, hcomp, hband, hcap, fun j => rfl, hℓ⟩

end Witness

/-- **NEGATIVE: no labour, no floor.** Dropping everybody
working kills the consumption floor that limit positivity and
the stopped rival are paid by: at `ℓ j = 0` it is exactly
zero, by `nonworker_floor_zero_NEGATIVE`. A non-worker's
equilibrium below log is OPEN and not claimed. -/
theorem floor_zero_no_work_NEGATIVE {Nd : Type*} {V : VTree Nd I κ J} {j : I}
    {π : ℝ} (hσ0 : 0 < V.σ j) (hℓ : V.ℓ j = 0) :
    cLowA (V.σ j) π (KbA V lbar m0 c M j) = 0 :=
  nonworker_floor_zero_NEGATIVE hσ0 hℓ

end CoreBelowLogForever

#print axioms CoreBelowLogForever.voteBase_two
#print axioms CoreBelowLogForever.full_hypA
#print axioms CoreBelowLogForever.hypT_two
#print axioms CoreBelowLogForever.tail_weight_le
#print axioms CoreBelowLogForever.limitA_from
#print axioms CoreBelowLogForever.bestA_of_limit
#print axioms CoreBelowLogForever.slopesA_of_limit
#print axioms CoreBelowLogForever.voteEqA_of_slopes
#print axioms CoreBelowLogForever.below_log_in_band
#print axioms CoreBelowLogForever.loop_below_log
#print axioms CoreBelowLogForever.below_log_forever_witness
#print axioms CoreBelowLogForever.floor_zero_no_work_NEGATIVE
