/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopBorrowSmall

/-!
# Small limits on loans lead back to the core as they go to zero

`CompleteLoopBorrowForever.small_limit_loop` finds an equilibrium for each small limit on loans. With
the limit zero it is the core. This file asks whether the two fit: do equilibria with ever smaller
limits come near an equilibrium of the core?

**The theorem to cite is `back_to_core`.**

## PROVED

- `back_to_core`: take any limits on loans that go to zero node by node, and any vote equilibria at
  them with decisions in one band. Then a part of them converges, node by node, to a vote
  equilibrium of the core. Capital, capacity, the split, investment and every household's claims
  converge. And for limits `s / (q + 1)`, where `s` is any small limit, there are such equilibria.
- `small_limits_closed`: the same for limits that converge to any limits, not only to zero.
- `zero_witness`: the yearly economy of `CompleteLoopLoansUsed` meets all conditions, with limits above
  zero at every node.

The steps:

- `catch_closed`: best plans with no last date converge to a best plan. This is
  `CompleteLoopTreeCatch.catch_limit`, where plans were best on trees cut at a last date.
- `slopesF_of_votes`: when no ballot beats the plan in force, the slopes of the ballots are right. This
  is the converse of `split_unbeatenF` and `invest_unbeatenF`. So it is about every equilibrium
  and not only about those that `small_limit_loop` finds.
- `loans_closed`: so a limit of equilibria is an equilibrium.

## NEGATIVE

- `fixed_limit_NEGATIVE`: drop only that the limits go to zero. There are limits as small as one likes
  with an equilibrium in which a worker owes at every date. That is no equilibrium of the core.

## Limits

- The band for capital and capacity is asked of the equilibria (`InBand`). `small_limit_loop` gives one
  in it for every small limit. That every equilibrium with no last date lies in it is **OPEN**.
- A part of the sequence converges, and not all of it. If the core has more than one equilibrium,
  other parts can lead to another. Uniqueness is not claimed.
- Not every equilibrium of the core is shown to be such a limit. That is **OPEN**.
- Convergence is node by node. Nothing is said about how fast, or about all nodes at once.
- The rule that a limit wears down while financing is shut is assumed here too (`Lims.shut`).
- In `zero_witness` it is not shown that somebody owes. That is `fixed_limit_NEGATIVE`, where the
  first year's wages move with `ε`.
-/

namespace CompleteLoopBorrowZero

open Finset Filter Topology
open CompleteLoopTree CompleteLoopTreeInf CompleteLoopVoteTree CompleteLoopVoteTreeHouse CrraGeneralSigma
  CompleteLoopNodeRange CompleteLoopVoteTreeRange CompleteLoopTreeRange CompleteLoopVoteTreeCut
open CompleteLoopTreeRangeInfinite (ich ipar_ich crraE crraE_eq)
open CompleteLoopBorrowFloor CompleteLoopBorrowTree CompleteLoopBorrowForever

universe u

/-! ## Best plans with no last date have a best limit -/

section Catch

variable {S I : Type*} [Fintype S] {E : TreeEcon (IHist S) I} {j : I} {σ : ℝ}

theorem le_dsum {f : IHist S → ℝ} (hf : ∀ n, 0 ≤ f n) {n : IHist S} {N : ℕ} (hn : n.1 < N) :
    f n ≤ dsum N f := by
  unfold dsum
  exact (single_le_sum (f := fun h => f ⟨n.1, h⟩) (fun h _ => hf _) (mem_univ n.2)).trans
    (single_le_sum (f := fun t => ∑ h, f ⟨t, h⟩) (fun t _ => sum_nonneg fun h _ => hf _)
      (mem_range.2 hn))

/-- **Best plans converge to a best plan (PROVED).** This is `CompleteLoopTreeCatch.catch_limit`
where each plan is already one with no last date. The rival is the same mixture. -/
theorem catch_closed (htr : E.tr = itree S) (hσ : 1 < σ) (hπ : ∀ n, 0 < E.π j n)
    (hF : 0 ≤ E.F0 j) (hd : 0 ≤ 1 - E.dep)
    {rq : ℕ → IHist S → ℝ} {yq : ℕ → I → IHist S → ℝ} {aq : ℕ → IHist S → ℝ}
    (hr0 : ∀ q n, 0 ≤ rq q n) (hy0 : ∀ q n, 0 ≤ yq q j n)
    (hLq : ∀ q, Limits E j (aq q)) (hPq : ∀ q n, 0 < cN E (rq q) (yq q) j (aq q) n)
    (hbest : ∀ q b, Limits E j b → (∀ n, 0 < cN E (rq q) (yq q) j b n) → ∀ ε > 0, ∀ᶠ N in atTop,
      dsum N (fun n => E.π j n * crraUtility σ (cN E (rq q) (yq q) j b n))
        ≤ dsum N (fun n => E.π j n * crraUtility σ (cN E (rq q) (yq q) j (aq q) n)) + ε)
    {r : IHist S → ℝ} {y : I → IHist S → ℝ} {a : IHist S → ℝ}
    (hr : ∀ n, Tendsto (fun q => rq q n) atTop (𝓝 (r n)))
    (hy : ∀ n, Tendsto (fun q => yq q j n) atTop (𝓝 (y j n)))
    (ha : ∀ n, Tendsto (fun q => aq q n) atTop (𝓝 (a n)))
    {pl low : IHist S → ℝ} (hpl : Limits E j pl) (hl0 : ∀ n, 0 < low n)
    (hlow : ∀ q n, low n ≤ rq q n * ain E j pl n + yq q j n - pl n)
    {Q : ℝ} (hQ : Tendsto (fun N => dsum N fun n => E.π j n * low n ^ (1 - σ)) atTop (𝓝 Q)) :
    Limits E j a ∧ (∀ n, 0 < cN E r y j a n) ∧
      ∀ b, Limits E j b → (∀ n, 0 < cN E r y j b n) → ∀ ε > 0, ∀ᶠ N in atTop,
        dsum N (fun n => E.π j n * crraUtility σ (cN E r y j b n))
          ≤ dsum N (fun n => E.π j n * crraUtility σ (cN E r y j a n)) + ε := by
  have hs1 : 0 < σ - 1 := by linarith
  have hw0 : ∀ n, 0 < E.π j n * low n ^ (1 - σ) := fun n =>
    mul_pos (hπ n) (Real.rpow_pos_of_pos (hl0 n) _)
  have hsumQ : ∀ N, dsum N (fun n => E.π j n * low n ^ (1 - σ)) ≤ Q := fun N =>
    dsum_le_lim (fun n => (hw0 n).le) hQ N
  set w : ℝ → ℝ := fun c => c ^ (1 - σ) with hw
  have hw1 : ∀ {x x' : ℝ}, 0 < x → x ≤ x' → w x' ≤ w x := fun hx hxx =>
    Real.rpow_le_rpow_of_nonpos hx hxx (by linarith)
  have e : ∀ (c : IHist S → ℝ) N, dsum N (fun n => E.π j n * crraUtility σ (c n))
      = dsum N (fun n => 1 / (σ - 1) * E.π j n) - 1 / (σ - 1) * dsum N (fun n => E.π j n * w (c n)) :=
    fun c N => by
      rw [← dsum_cmul (S := S), ← dsum_sub]
      refine dsum_congr fun n _ => ?_
      simp only [hw]
      unfold crraUtility
      rw [← neg_div_neg_eq, neg_sub, neg_sub]; ring
  -- the plans in force, by what they lose
  have hbw : ∀ q b, Limits E j b → (∀ n, 0 < cN E (rq q) (yq q) j b n) → ∀ ε > 0, ∀ᶠ N in atTop,
      dsum N (fun n => E.π j n * w (cN E (rq q) (yq q) j (aq q) n))
        ≤ dsum N (fun n => E.π j n * w (cN E (rq q) (yq q) j b n)) + ε := fun q b hb hbc ε hε => by
    filter_upwards [hbest q b hb hbc (1 / (σ - 1) * ε) (by positivity)] with N hN
    rw [e, e] at hN
    have h1 : 1 / (σ - 1) * dsum N (fun n => E.π j n * w (cN E (rq q) (yq q) j (aq q) n))
      ≤ 1 / (σ - 1) * (dsum N (fun n => E.π j n * w (cN E (rq q) (yq q) j b n)) + ε) := by
      rw [mul_add]; linarith
    exact le_of_mul_le_mul_left h1 (one_div_pos.mpr hs1)
  have hQ0 : 0 < Q := by
    have n0 : IHist S := ⟨0, Fin.elim0⟩
    exact (hw0 n0).trans_le ((le_dsum (fun n => (hw0 n).le) (Nat.lt_succ_self _)).trans (hsumQ _))
  -- one floor of consumption
  have hfl : ∀ q n, (E.π j n / Q) ^ (1 / (σ - 1)) ≤ cN E (rq q) (yq q) j (aq q) n := fun q n => by
    have h1 : E.π j n * w (cN E (rq q) (yq q) j (aq q) n) ≤ Q := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨N, hN, hN2⟩ := ((hbw q pl hpl (fun n => (hl0 n).trans_le (hlow q n)) ε hε).and
        (eventually_gt_atTop n.1)).exists
      refine (le_dsum (f := fun n => E.π j n * w (cN E (rq q) (yq q) j (aq q) n)) (fun k =>
        mul_nonneg (hπ k).le (Real.rpow_nonneg (hPq q k).le _)) hN2).trans (hN.trans ?_)
      have := dsum_mono' (f := fun n => E.π j n * w (cN E (rq q) (yq q) j pl n))
        (g := fun n => E.π j n * low n ^ (1 - σ))
        (fun n => mul_le_mul_of_nonneg_left (hw1 (hl0 n) (hlow q n)) (hπ n).le) N
      linarith [hsumQ N]
    by_contra hc
    have hc := not_le.mp hc
    have h2 := Real.rpow_lt_rpow_of_neg (hPq q n) hc (show 1 - σ < 0 by linarith)
    rw [← Real.rpow_mul (div_pos (hπ n) hQ0).le, show 1 / (σ - 1) * (1 - σ) = -1 by
      field_simp; ring, Real.rpow_neg_one, inv_div] at h2
    have h3 := mul_lt_mul_of_pos_left h2 (hπ n)
    rw [mul_div_cancel₀ _ (hπ n).ne'] at h3
    exact absurd h1 (not_le.mpr h3)
  have hc : ∀ {pk : ℕ → IHist S → ℝ} {p : IHist S → ℝ},
      (∀ n, Tendsto (fun q => pk q n) atTop (𝓝 (p n))) → ∀ n,
      Tendsto (fun q => cN E (rq q) (yq q) j (pk q) n) atTop (𝓝 (cN E r y j p n)) := fun hp n =>
    (((hr n).mul (ain_tend E j n fun q _ => hp q)).add (hy n)).sub (hp n)
  have hca := hc ha
  have hpos : ∀ n, 0 < cN E r y j a n := fun n =>
    lt_of_lt_of_le (Real.rpow_pos_of_pos (div_pos (hπ n) hQ0) (1 / (σ - 1)))
      (ge_of_tendsto' (hca n) fun q => hfl q n)
  have hL : Limits E j a := fun n =>
    ⟨ge_of_tendsto' (ha n) fun q => (hLq q n).1, fun hκ => le_of_tendsto_of_tendsto' (ha n)
      ((ain_tend E j n fun q _ => ha q).const_mul (1 - E.dep)) fun q => (hLq q n).2 hκ⟩
  refine ⟨hL, hpos, fun b hb hbc ε hε => ?_⟩
  -- the safe plan in the limit
  have hcpl : ∀ n, low n ≤ cN E r y j pl n := fun n =>
    ge_of_tendsto' (hc (pk := fun _ => pl) (fun n => tendsto_const_nhds) n) fun q => hlow q n
  -- the main bound
  have key : ∀ η, 0 < η → η ≤ 1 → ∀ N,
      dsum N (fun n => E.π j n * w (cN E r y j a n))
        ≤ dsum N (fun n => E.π j n * w (cN E r y j b n)) + η * Q
          + η ^ (1 - σ) * (Q - dsum N fun n => E.π j n * low n ^ (1 - σ)) := by
    intro η hη hη1 N
    have h1η : 0 ≤ 1 - η := by linarith
    set p : IHist S → ℝ := fun n => (if n.1 < N then (1 - η) * b n else 0) + η * pl n with hp
    have hplp : ∀ n, η * pl n ≤ p n := fun n => by
      simp only [hp]
      split_ifs
      · linarith [mul_nonneg h1η (hb n).1]
      · linarith
    have hainp : ∀ n, η * ain E j pl n ≤ ain E j p n := fun n => by
      unfold ain
      rcases E.tr.par n with _ | m
      · exact mul_le_of_le_one_left hF hη1
      · exact hplp m
    have hainb : ∀ n : IHist S, n.1 < N →
        ain E j p n = (1 - η) * ain E j b n + η * ain E j pl n := fun n hn => by
      unfold ain
      rcases hm : E.tr.par n with _ | m
      · ring
      · have hr1 : n.1 = m.1 + 1 := by
          rw [htr] at hm
          exact (itree S).rank_par n m hm
        simp only [hp, show m.1 < N by omega, ↓reduceIte]
    have hpL : Limits E j p := fun n => by
      refine ⟨(mul_nonneg hη.le (hpl n).1).trans (hplp n), fun hκ => ?_⟩
      have h1 := mul_le_mul_of_nonneg_left ((hpl n).2 hκ) hη.le
      by_cases hn : n.1 < N
      · have h2 := mul_le_mul_of_nonneg_left ((hb n).2 hκ) h1η
        rw [hainb n hn]
        simp only [hp, hn, ↓reduceIte]
        linarith
      · have h2 := mul_le_mul_of_nonneg_left (hainp n) hd
        simp only [hp, hn, ↓reduceIte]
        linarith
    have hpt : ∀ q (n : IHist S), N ≤ n.1 → η * low n ≤ cN E (rq q) (yq q) j p n := fun q n hN => by
      have h1 := mul_le_mul_of_nonneg_left (hlow q n) hη.le
      have h2 := mul_le_mul_of_nonneg_right hη1 (hy0 q n)
      have h3 := mul_nonneg (hr0 q n) (sub_nonneg.mpr (hainp n))
      have h4 : p n = η * pl n := by
        simp only [hp, show ¬ n.1 < N by omega, ↓reduceIte, zero_add]
      unfold cN
      rw [h4]; linarith
    have hcp := hc (pk := fun _ => p) (fun n => tendsto_const_nhds)
    have hpb : ∀ n : IHist S, n.1 < N →
        cN E r y j p n = (1 - η) * cN E r y j b n + η * cN E r y j pl n := fun n hn => by
      unfold cN
      rw [hainb n hn]
      simp only [hp, hn, ↓reduceIte]
      ring
    have hpp : ∀ n : IHist S, n.1 < N → 0 < cN E r y j p n := fun n hn => by
      rw [hpb n hn]
      exact add_pos_of_nonneg_of_pos (mul_nonneg h1η (hbc n).le)
        (mul_pos hη ((hl0 n).trans_le (hcpl n)))
    -- on every late economy
    have hcutb : ∀ᶠ q in atTop, dsum N (fun n => E.π j n * w (cN E (rq q) (yq q) j (aq q) n))
        ≤ dsum N (fun n => E.π j n * w (cN E (rq q) (yq q) j p n))
          + η ^ (1 - σ) * (Q - dsum N fun n => E.π j n * low n ^ (1 - σ)) := by
      have hposN : ∀ᶠ q in atTop, ∀ t ∈ range N, ∀ h : Fin t → S,
          0 < cN E (rq q) (yq q) j p ⟨t, h⟩ :=
        (eventually_all_finset _).mpr fun t ht => eventually_all.mpr fun h =>
          (hcp ⟨t, h⟩).eventually_const_lt (hpp ⟨t, h⟩ (mem_range.mp ht))
      filter_upwards [hposN] with q hq
      have hall : ∀ n, 0 < cN E (rq q) (yq q) j p n := fun n => by
        by_cases hn : n.1 < N
        · exact hq _ (mem_range.mpr hn) n.2
        · exact (mul_pos hη (hl0 _)).trans_le (hpt q n (not_lt.mp hn))
      refine le_of_forall_pos_le_add fun ε' hε' => ?_
      obtain ⟨N', h1, hN'⟩ := ((hbw q p hpL hall ε' hε').and (eventually_ge_atTop N)).exists
      rw [dsum_split hN', dsum_split hN'] at h1
      have h2 : 0 ≤ dIco N N' (fun n => E.π j n * w (cN E (rq q) (yq q) j (aq q) n)) :=
        sum_nonneg fun t _ => sum_nonneg fun h _ =>
          mul_nonneg (hπ _).le (Real.rpow_nonneg (hPq q _).le _)
      have h3 : dIco N N' (fun n => E.π j n * w (cN E (rq q) (yq q) j p n))
          ≤ dIco N N' (fun n => η ^ (1 - σ) * (E.π j n * low n ^ (1 - σ))) :=
        dIco_mono_on fun n hn1 _ => by
          refine (mul_le_mul_of_nonneg_left (hw1 (mul_pos hη (hl0 n)) (hpt q n hn1)) (hπ n).le).trans
            (le_of_eq ?_)
          simp only [hw]
          rw [Real.mul_rpow hη.le (hl0 n).le]; ring
      rw [dIco_cmul] at h3
      have h4 := mul_le_mul_of_nonneg_left (dIco_le (fun n => (hw0 n).le) hQ hN')
        (Real.rpow_nonneg hη.le (1 - σ))
      linarith
    have hlimA : Tendsto (fun q => dsum N (fun n => E.π j n * w (cN E (rq q) (yq q) j (aq q) n)))
        atTop (𝓝 (dsum N fun n => E.π j n * w (cN E r y j a n))) :=
      dsum_tend fun n _ => ((hca n).rpow_const (Or.inl (hpos n).ne')).const_mul _
    have hlimP : Tendsto (fun q => dsum N (fun n => E.π j n * w (cN E (rq q) (yq q) j p n)))
        atTop (𝓝 (dsum N fun n => E.π j n * w (cN E r y j p n))) :=
      dsum_tend fun n hn => ((hcp n).rpow_const (Or.inl (hpp n hn).ne')).const_mul _
    have h1 := le_of_tendsto_of_tendsto hlimA (hlimP.add_const _) hcutb
    refine h1.trans (add_le_add_left ?_ _)
    have h2 : dsum N (fun n => E.π j n * w (cN E r y j p n))
        ≤ dsum N (fun n => E.π j n * w (cN E r y j b n) + η * (E.π j n * low n ^ (1 - σ))) := by
      unfold dsum
      refine sum_le_sum fun t ht => sum_le_sum fun h _ => ?_
      have hn : (⟨t, h⟩ : IHist S).1 < N := mem_range.mp ht
      set n : IHist S := ⟨t, h⟩
      show E.π j n * w (cN E r y j p n)
        ≤ E.π j n * w (cN E r y j b n) + η * (E.π j n * low n ^ (1 - σ))
      rw [hpb n hn]
      have h3 := CompleteLoopTreeCatch.w_mix hσ (hbc n) ((hl0 n).trans_le (hcpl n)) hη.le hη1
      have h4 := mul_le_mul_of_nonneg_left (hw1 (hl0 n) (hcpl n)) hη.le
      have h5 := mul_nonneg hη.le (Real.rpow_nonneg (hbc n).le (1 - σ))
      have h6 : w ((1 - η) * cN E r y j b n + η * cN E r y j pl n)
          ≤ w (cN E r y j b n) + η * low n ^ (1 - σ) := by
        simp only [hw] at h4 ⊢
        linarith
      have := mul_le_mul_of_nonneg_left h6 (hπ n).le
      linarith
    refine h2.trans ?_
    have h3 : dsum N (fun n => E.π j n * w (cN E r y j b n) + η * (E.π j n * low n ^ (1 - σ)))
        = dsum N (fun n => E.π j n * w (cN E r y j b n))
          + η * dsum N (fun n => E.π j n * low n ^ (1 - σ)) := by
      rw [← dsum_cmul]
      unfold dsum
      simp only [sum_add_distrib]
    rw [h3]
    linarith [mul_le_mul_of_nonneg_left (hsumQ N) hη.le]
  -- a small part, then a late date
  set ε' := ε * (σ - 1) with hε'
  have hε0 : 0 < ε' := mul_pos hε hs1
  obtain ⟨η, hη, hη1, hηQ⟩ : ∃ η, 0 < η ∧ η ≤ 1 ∧ η * Q ≤ ε' / 2 := by
    refine ⟨min 1 (ε' / 2 / Q), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
    rw [← le_div_iff₀ hQ0]; exact min_le_right _ _
  have ht : Tendsto (fun N => η ^ (1 - σ) * (Q - dsum N fun n => E.π j n * low n ^ (1 - σ))) atTop
      (𝓝 0) := by
    simpa using (hQ.const_sub Q).const_mul (η ^ (1 - σ))
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos hε0))] with N hN
  have h1 := key η hη hη1 N
  have h2 : dsum N (fun n => E.π j n * w (cN E r y j a n))
      ≤ dsum N (fun n => E.π j n * w (cN E r y j b n)) + ε' := by linarith
  rw [e, e]
  have h3 := mul_le_mul_of_nonneg_left h2 (one_div_pos.mpr hs1).le
  have h4 : 1 / (σ - 1) * ε' = ε := by rw [hε']; field_simp
  rw [mul_add, h4] at h3
  linarith

end Catch

/-! ## Unbeaten ballots have the right slopes -/

section Votes

variable {S : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  [Fintype S] {W : VInf S I κ J} {c : ℝ} {sl : I → IHist S → ℝ} {z : Plan (IHist S)}
  {a : I → IHist S → ℝ}

/-- **Who eats more with the same plan gains (PROVED).** Incomes change before depth `N0`, and the
plan in force, kept as it is, is worth more. -/
theorem gain_keep (hA : AllocF W sl c z a) {i : I} {n : IHist S} {y' : I → IHist S → ℝ} {N0 : ℕ}
    (h0 : ∀ k : IHist S, N0 ≤ k.1 → y' i k = W.y c z i k)
    (hp : ∀ k, 0 < cN (W.house c) (W.r c z) y' i (a i) k)
    (hD : dsum N0 (fun k => (W.house c).π i k * crraUtility (W.σ i)
        (cN (W.house c) (W.r c z) (W.y c z) i (a i) k))
      < dsum N0 (fun k => (W.house c).π i k * crraUtility (W.σ i)
        (cN (W.house c) (W.r c z) y' i (a i) k))) :
    GainsF W sl c z a i n y' := by
  refine ⟨a i, hA.limits i, fun _ _ => rfl, hp, _, sub_pos.mpr hD, Eventually.frequently ?_⟩
  have e : ∀ y'' : I → IHist S → ℝ, (∀ k, 0 < cN (W.house c) (W.r c z) y'' i (a i) k) → ∀ N,
      valN (W.at c z y'') 0 i (a i) N = dsum N (fun k => (W.house c).π i k * crraUtility (W.σ i)
        (cN (W.house c) (W.r c z) y'' i (a i) k)) := fun y'' hy N =>
    dsum_congr fun k _ => congrArg _ (crraE_eq (hy k))
  filter_upwards [eventually_ge_atTop N0] with N hN
  rw [e _ (hA.pos i), e _ hp, dsum_split hN, dsum_split hN]
  have h1 : dIco N0 N (fun k => (W.house c).π i k * crraUtility (W.σ i)
        (cN (W.house c) (W.r c z) (W.y c z) i (a i) k))
      ≤ dIco N0 N (fun k => (W.house c).π i k * crraUtility (W.σ i)
        (cN (W.house c) (W.r c z) y' i (a i) k)) := dIco_mono_on fun k hk _ => by
    unfold cN; rw [h0 k hk]
  linarith

theorem crra_lt {σ x y : ℝ} (hσ : 1 < σ) (hx : 0 < x) (h : x < y) :
    crraUtility σ x < crraUtility σ y := by
  have h1 := Real.rpow_lt_rpow_of_neg hx h (show 1 - σ < 0 by linarith)
  unfold crraUtility
  rw [div_lt_div_right_of_neg (by linarith)]
  linarith

omit [Fintype S] in
theorem cN_income {y' : I → IHist S → ℝ} (i : I) (k : IHist S) :
    cN (W.house c) (W.r c z) y' i (a i) k
      = cN (W.house c) (W.r c z) (W.y c z) i (a i) k + (y' i k - W.y c z i k) := by
  unfold cN; ring

variable {lbar M ch m0 : ℝ} (hA : AllocF W sl c z a)
  (hfull : VHypT (W.full c) lbar M ch (fun _ => m0)) (hzB : z ∈ ZBox (W.full c) M ch)
  (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M)
include hA hfull hzB hband

/-- A split that raises a household's income at the node is a gain to it. -/
theorem split_gain {n : IHist S} {τ : ℝ} {i : I} (hl : 0 < W.lam n)
    (h : 0 < (τ - z n 2) * dSplit (W.full c) plain z a n i) :
    GainsF W sl c z a i n (ySplit (W.full c) plain z a n τ) := by
  classical
  have hk : kN (W.full c) plain z = kN (W.full c) (hold (fun _ => m0) M) z :=
    (kN_plain (V := W.full c) fun n _ => hband n).symm
  have hy : 0 < yN (W.full c) plain z n := by
    unfold yN; rw [hk]; exact yN_pos hfull hzB n
  have hmu : 0 < mu (W.full c) plain z a i n :=
    mul_pos (mul_pos (pow_pos (hfull.reg.β_pos i) _) (hfull.pr_pos n))
      (Real.rpow_pos_of_pos (hA.pos i n) _)
  have hz0 : ∀ k, k ≠ n → ySplit (W.full c) plain z a n τ i k = W.y c z i k := fun k hkn => by
    unfold ySplit VInf.y; rw [ite_eq_right hkn]; ring
  have hn : 0 < ySplit (W.full c) plain z a n τ i n - W.y c z i n := by
    unfold dSplit at h
    have h1 : 0 < (τ - z n 2) * ((W.full c).lab i n - xN (W.full c) plain z a n i) := by
      refine (mul_pos_iff_of_pos_left hmu).mp (h.trans_le (le_of_eq ?_))
      ring
    have h2 := mul_pos (mul_pos hl hy) h1
    unfold ySplit VInf.y; rw [ite_eq_left rfl]
    refine h2.trans_le (le_of_eq ?_)
    show _ = _ + (τ - z n 2) * (W.lam n * _) * _ - _
    ring
  have hc : ∀ k, cN (W.house c) (W.r c z) (W.y c z) i (a i) k
      ≤ cN (W.house c) (W.r c z) (ySplit (W.full c) plain z a n τ) i (a i) k := fun k => by
    rw [cN_income (y' := ySplit (W.full c) plain z a n τ)]
    by_cases hkn : k = n
    · rw [hkn]; linarith
    · rw [hz0 k hkn]; linarith
  have hπ : ∀ k, 0 < (W.house c).π i k := fun k =>
    mul_pos (pow_pos (hfull.reg.β_pos i) _) (hfull.pr_pos k)
  refine gain_keep (N0 := n.1 + 1) hA (fun k hk => hz0 k fun e => by rw [e] at hk; omega)
    (fun k => (hA.pos i k).trans_le (hc k)) (sub_pos.mp ?_)
  rw [← dsum_sub, dsum_one (n := n) (by omega) _ fun k hkn => by
    unfold cN; rw [hz0 k hkn, sub_self]]
  rw [← mul_sub]
  refine mul_pos (hπ n) (sub_pos.mpr (crra_lt (hfull.σ_gt_one i) (hA.pos i n) ?_))
  rw [cN_income (y' := ySplit (W.full c) plain z a n τ)]
  linarith

/-- **A small step in investment on the right side of the slope is a gain (PROVED).** -/
theorem invest_gain [Nonempty S] {n : IHist S} {i : I}
    (hJ : 0 < topN (W.full c) plain z n - baseN (W.full c) z n) :
    ∀ᶠ t in 𝓝[≠] (z n 3), t ∈ Set.Icc (0 : ℝ) 1 → 0 < (t - z n 3) * W.dInv c plain z a n i →
      GainsF W sl c z a i n (yInv (W.full c) plain z a n t) := by
  classical
  set ρ : IHist S → ℝ → ℝ := hold (fun _ => m0) M
  have hr' : ∀ n, Inner (W.full c) n → m0 ≤ z n 0 ∧ z n 0 ≤ M := fun n _ => hband n
  have hk := kN_plain (V := W.full c) hr'
  have hsp := spN_plain (V := W.full c) hr'
  have hcpe := (nums_hold_plain (V := W.full c) hr').2
  have hcte : capTh (W.full c) ρ z = capTh (W.full c) plain z := by
    funext m t; unfold capTh; rw [hsp]
  have hin : ∀ m, Inner (W.full c) m := fun m => inner_full m
  have hte : topN (W.full c) ρ z n = topN (W.full c) plain z n := topN_plain hr' (hin n)
  have hJ' : 0 < topN (W.full c) ρ z n - baseN (W.full c) z n := by rw [hte]; exact hJ
  have hspn : ∀ t, spN (W.full c) plain z n t
      = baseN (W.full c) z n + t * (topN (W.full c) plain z n - baseN (W.full c) z n) := fun t => by
    unfold spN; exact ite_eq_left (hin n)
  set Jn := topN (W.full c) plain z n - baseN (W.full c) z n with hJn
  have hpar : ∀ k : IHist S, ipar k = some n → k.1 = n.1 + 1 := fun k e => (itree S).rank_par k n e
  -- capacity next date
  set C : ℝ → ℝ := fun t => capTh (W.full c) plain z n t with hC
  have hCl : ∀ t, C t = C (z n 3) + (t - z n 3) * (Jn / (W.full c).bc) := fun t => by
    simp only [hC]; unfold capTh; rw [hspn, hspn]; show _ + _ / (W.full c).bc = _ + _ / (W.full c).bc + _; ring
  have hCd : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < C t ∧ ∀ s, C t ≤ (W.full c).prod.D (kN (W.full c) plain z (ich n s)) :=
    fun t ht => by
      obtain ⟨h1, h2⟩ := capTh_dem hfull hzB (hin n) hJ' ht
      rw [hcte] at h1 h2
      refine ⟨h1, fun s => h2.trans (le_of_eq ?_)⟩
      rw [← hk]; unfold kN
      rw [show (W.full c).tr.par (ich n s) = some n from ipar_ich n s]
  have hz3 := (hzB n).2.2.2
  have hC0 : 0 < C (z n 3) := (hCd _ hz3).1
  have hcapc : ∀ s, cap (W.full c) z (ich n s) = C (z n 3) := fun s => by
    have e1 : cap (W.full c) z (ich n s) = z n 1 := by
      unfold cap; rw [show (W.full c).tr.par (ich n s) = some n from ipar_ich n s]
    rw [e1, hA.build n]
    unfold capOut; exact ite_eq_left (hin n)
  have hKp : ∀ m, 0 < kN (W.full c) plain z m := fun m => by rw [← hk]; exact kN_pos hfull z m
  -- incomes next date, as a function of the share
  set A : S → ℝ := fun s => xN (W.full c) plain z a (ich n s) i * (((W.full c).prod.α - z (ich n s) 2 * (W.full c).lam (ich n s))
      + (W.full c).prod.γ) + (W.full c).lab i (ich n s) * ((W.full c).prod.ω - (1 - z (ich n s) 2) * (W.full c).lam (ich n s)) with hAdef
  set f : S → ℝ → ℝ := fun s t => A s * ((W.full c).prod.bs (kN (W.full c) plain z (ich n s)) * C t ^ (W.full c).prod.g)
      - xN (W.full c) plain z a (ich n s) i * ((W.full c).prod.uc * C t) with hf
  have hinc : ∀ s, ∀ t ∈ Set.Icc (0 : ℝ) 1, incN (W.full c) plain z a i (ich n s) (C t) = f s t :=
    fun s t ht => by
      obtain ⟨h1, h2⟩ := hCd t ht
      have o1 := hfull.mreg.Y_binding h1 (hKp (ich n s)) (h2 s)
      have o2 := hfull.mreg.rn_eq h1 (hKp (ich n s))
      rw [min_eq_right (h2 s)] at o2
      unfold incN
      rw [o2, o1]
      simp only [hf, hAdef]
      show _ * (((W.full c).prod.α - _ * (W.full c).lam _) * ((W.full c).prod.bs _ * _) + ((W.full c).prod.γ * _ - (W.full c).prod.uc * _))
        + _ * (((W.full c).prod.ω - _ * (W.full c).lam _) * _) = _
      ring
  have hCder : HasDerivAt C (Jn / (W.full c).bc) (z n 3) := by
    have h1 : HasDerivAt (fun t => C (z n 3) + (t - z n 3) * (Jn / (W.full c).bc)) (1 * (Jn / (W.full c).bc)) (z n 3) :=
      (((hasDerivAt_id _).sub_const _).mul_const _).const_add _
    rw [one_mul] at h1
    exact h1.congr_of_eventuallyEq (Eventually.of_forall hCl)
  have hfder : ∀ s, HasDerivAt (f s) (mInc (W.full c) plain z a (ich n s) i * (Jn / (W.full c).bc)) (z n 3) :=
    fun s => by
      have h1 := hCder.rpow_const (p := (W.full c).prod.g) (Or.inl hC0.ne')
      have h2 := ((h1.const_mul ((W.full c).prod.bs (kN (W.full c) plain z (ich n s)))).const_mul (A s)).sub
        ((hCder.const_mul (W.full c).prod.uc).const_mul (xN (W.full c) plain z a (ich n s) i))
      refine HasDerivAt.congr_deriv (f := f s) h2 ?_
      unfold mInc mpc
      rw [hcapc s]
      simp only [hAdef]
      ring
  -- what is eaten
  set π := (W.house c).π i
  set c0 := cN (W.house c) (W.r c z) (W.y c z) i (a i) with hc0
  have hc0p : ∀ k, 0 < c0 k := hA.pos i
  set F : ℝ → ℝ := fun t => π n * crraUtility (W.σ i) (c0 n
        + xN (W.full c) plain z a n i * ((z n 3 - t) * Jn))
      + ∑ s, π (ich n s) * crraUtility (W.σ i) (c0 (ich n s) + (f s t - f s (z n 3))) with hF
  have hσ := hfull.σ_gt_one i
  have g1 : HasDerivAt (fun t => c0 n + xN (W.full c) plain z a n i * ((z n 3 - t) * Jn))
      (-(xN (W.full c) plain z a n i * Jn)) (z n 3) := by
    have := ((((hasDerivAt_id (z n 3)).const_sub (z n 3)).mul_const Jn).const_mul
      (xN (W.full c) plain z a n i)).const_add (c0 n)
    exact this.congr_deriv (by ring)
  have g2 : ∀ s, HasDerivAt (fun t => c0 (ich n s) + (f s t - f s (z n 3)))
      (mInc (W.full c) plain z a (ich n s) i * (Jn / (W.full c).bc)) (z n 3) := fun s =>
    ((hfder s).sub_const _).const_add _
  have e1 : c0 n + xN (W.full c) plain z a n i * ((z n 3 - z n 3) * Jn) = c0 n := by ring
  have e2 : ∀ s, c0 (ich n s) + (f s (z n 3) - f s (z n 3)) = c0 (ich n s) := fun s => by ring
  have hFder : HasDerivAt F (Jn * W.dInv c plain z a n i) (z n 3) := by
    have k1 := (HasDerivAt.comp (z n 3) (by
      rw [e1]; exact crra_deriv hσ.ne' (hc0p n)) g1).const_mul (π n)
    have k2 := fun s => (HasDerivAt.comp (z n 3) (by
      rw [e2 s]; exact crra_deriv hσ.ne' (hc0p (ich n s))) (g2 s)).const_mul (π (ich n s))
    have k3 := k1.add (HasDerivAt.fun_sum fun s (_ : s ∈ univ) => k2 s)
    refine HasDerivAt.congr_deriv (f := F) k3 (Eq.symm ?_)
    unfold VInf.dInv
    rw [mul_add, mul_sum]
    congr 1
    · show Jn * -(π n * c0 n ^ (-(W.full c).σ i) * _) = _
      ring
    · refine sum_congr rfl fun s _ => ?_
      show Jn * (π (ich n s) * c0 (ich n s) ^ (-(W.full c).σ i) * _ / (W.full c).bc) = _
      ring
  have p1 : ∀ᶠ t in 𝓝[≠] (z n 3), 0 < c0 n + xN (W.full c) plain z a n i * ((z n 3 - t) * Jn) :=
    (g1.continuousAt.eventually (lt_mem_nhds (by show 0 < c0 n + _; rw [e1]; exact hc0p n))).filter_mono
      nhdsWithin_le_nhds
  have p2 : ∀ᶠ t in 𝓝[≠] (z n 3), ∀ s, 0 < c0 (ich n s) + (f s t - f s (z n 3)) :=
    eventually_all.2 fun s => ((g2 s).continuousAt.eventually
      (lt_mem_nhds (by show 0 < c0 (ich n s) + _; rw [e2 s]; exact hc0p _))).filter_mono nhdsWithin_le_nhds
  have hup : ∀ᶠ t in 𝓝[≠] (z n 3), 0 < (t - z n 3) * W.dInv c plain z a n i → F (z n 3) < F t := by
    have ht := hasDerivAt_iff_tendsto_slope.mp hFder
    rcases lt_trichotomy (W.dInv c plain z a n i) 0 with hd | hd | hd
    · filter_upwards [ht.eventually (gt_mem_nhds (mul_neg_of_pos_of_neg hJ hd))] with t h1 h2
      have h3 : t - z n 3 < 0 := by
        by_contra hn
        exact absurd h2 (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (not_lt.mp hn) hd.le))
      rw [slope_def_field, div_neg_iff] at h1
      rcases h1 with h1 | h1
      · linarith [h1.1]
      · linarith [h1.2]
    · exact Eventually.of_forall fun t h => by rw [hd, mul_zero] at h; exact absurd h (lt_irrefl _)
    · filter_upwards [ht.eventually (lt_mem_nhds (mul_pos hJ hd))] with t h1 h2
      have h3 : 0 < t - z n 3 := pos_of_mul_pos_left h2 hd.le
      rw [slope_def_field, lt_div_iff₀ h3, zero_mul] at h1
      linarith
  filter_upwards [p1, p2, hup] with t h1 h2 h3 ht hd
  have h3 := h3 hd
  -- the incomes of the ballot
  set y' := yInv (W.full c) plain z a n t with hy'
  have hzero : ∀ k, k ≠ n → ipar k ≠ some n → y' i k = W.y c z i k := fun k h1 h2 => by
    simp only [hy']
    unfold yInv VInf.y
    rw [ite_eq_right h1, ite_eq_right (show ¬ (W.full c).tr.par k = some n from h2)]
    ring
  have hgn : cN (W.house c) (W.r c z) y' i (a i) n
      = c0 n + xN (W.full c) plain z a n i * ((z n 3 - t) * Jn) := by
    have h4 : y' i n - W.y c z i n = xN (W.full c) plain z a n i * ((z n 3 - t) * Jn) := by
      simp only [hy']
      unfold yInv VInf.y iN
      rw [ite_eq_left rfl, ite_eq_right (show ¬ (W.full c).tr.par n = some n from fun e => by
        have := hpar n e; omega), hspn, hspn]
      ring
    rw [cN_income, h4]
  have hgc : ∀ s, cN (W.house c) (W.r c z) y' i (a i) (ich n s)
      = c0 (ich n s) + (f s t - f s (z n 3)) := fun s => by
    have h4 : y' i (ich n s) - W.y c z i (ich n s) = f s t - f s (z n 3) := by
      rw [← hinc s t ht, ← hinc s _ hz3]
      simp only [hy']
      unfold yInv VInf.y
      rw [ite_eq_right (show ich n s ≠ n from fun e => by
          have := congrArg Sigma.fst e; simp [ich] at this),
        ite_eq_left (show (W.full c).tr.par (ich n s) = some n from ipar_ich n s)]
      ring
    rw [cN_income, h4]
  refine gain_keep (N0 := n.1 + 2) hA (fun k hk => hzero k (fun e => by rw [e] at hk; omega)
      fun e => by have := hpar k e; omega) (fun k => ?_) (sub_pos.mp ?_)
  · by_cases hkn : k = n
    · rw [hkn, hgn]; exact h1
    · by_cases hkp : ipar k = some n
      · obtain ⟨s, rfl⟩ := CompleteLoopTreeRangeInfinite.ich_of_par hkp
        rw [hgc]; exact h2 s
      · have := hA.pos i k
        unfold cN at this ⊢
        rw [hzero k hkn hkp]; exact this
  · rw [← dsum_sub, dsum_two (n := n) (by omega) _ fun k h1 h2 => by
      unfold cN; rw [hzero k h1 h2, sub_self]]
    simp only [hgn, hgc]
    simp only [hF, e1, e2] at h3
    simp only [sum_sub_distrib]
    show 0 < π n * _ - π n * crraUtility (W.σ i) (c0 n) + (∑ s, π (ich n s) * _
      - ∑ s, π (ich n s) * crraUtility (W.σ i) (c0 (ich n s)))
    linarith

/-- **Unbeaten ballots have the right slopes (PROVED).** This is the converse of
`split_unbeatenF` and `invest_unbeatenF`. -/
theorem slopesF_of_votes [Nonempty S]
    (hs : ∀ n, ∀ τ ∈ Set.Icc (W.lo n) (W.hi n),
      ¬ MovesF W sl c z a n (ySplit (W.full c) plain z a n τ))
    (hi : ∀ n, ∀ θ ∈ Set.Icc (0 : ℝ) 1, ¬ MovesF W sl c z a n (yInv (W.full c) plain z a n θ)) :
    SlopesF W c z a := by
  have hsm := hA.split_mem
  have hlh : ∀ n, W.lo n ≤ W.hi n := fun n => (hsm n).1.trans (hsm n).2
  refine ⟨fun n G hl hG hp => ?_, fun n G hl hG hp => ?_, fun n G hJ hG hp => ?_,
    fun n G hJ hG hp => ?_⟩
  · by_contra hne
    have h1 : 0 < W.hi n - z n 2 := sub_pos.mpr (lt_of_le_of_ne (hsm n).2 hne)
    exact hs n (W.hi n) ⟨hlh n, le_rfl⟩ ⟨G, hG, fun i hi =>
      split_gain hA hfull hzB hband hl (mul_pos h1 (hp i hi))⟩
  · by_contra hne
    have h1 : W.lo n - z n 2 < 0 := sub_neg.mpr (lt_of_le_of_ne (hsm n).1 (Ne.symm hne))
    exact hs n (W.lo n) ⟨le_rfl, hlh n⟩ ⟨G, hG, fun i hi =>
      split_gain hA hfull hzB hband hl (mul_pos_of_neg_of_neg h1 (hp i hi))⟩
  · by_contra hne
    have h1 : z n 3 < 1 := lt_of_le_of_ne (hA.share_mem n).2 hne
    have h2 := ((eventually_all_finset G).2 fun i _ => invest_gain (i := i) hA hfull hzB hband hJ).filter_mono
      (nhdsWithin_mono _ fun t (ht : t ∈ Set.Ioi (z n 3)) => ne_of_gt ht)
    obtain ⟨t, ht, ht2⟩ := (h2.and (Ioc_mem_nhdsGT h1)).exists
    have ht3 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨(hA.share_mem n).1.trans ht2.1.le, ht2.2⟩
    exact hi n t ht3 ⟨G, hG, fun i hi => ht i hi ht3 (mul_pos (sub_pos.mpr ht2.1) (hp i hi))⟩
  · by_contra hne
    have h1 : 0 < z n 3 := lt_of_le_of_ne (hA.share_mem n).1 (Ne.symm hne)
    have h2 := ((eventually_all_finset G).2 fun i _ => invest_gain (i := i) hA hfull hzB hband hJ).filter_mono
      (nhdsWithin_mono _ fun t (ht : t ∈ Set.Iio (z n 3)) => ne_of_lt ht)
    obtain ⟨t, ht, ht2⟩ := (h2.and (Ico_mem_nhdsLT h1)).exists
    have ht3 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht2.1, ht2.2.le.trans (hA.share_mem n).2⟩
    exact hi n t ht3 ⟨G, hG, fun i hi =>
      ht i hi ht3 (mul_pos_of_neg_of_neg (sub_neg.mpr ht2.2) (hp i hi))⟩

end Votes

/-! ## Equilibria have equilibria as limits -/

section Closed

variable {S : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  [Fintype S] {W : VInf S I κ J} {lbar M cT ch m0 : ℝ}

omit [DecidableEq I] [Fintype κ] [Fintype J] [Fintype I] [Fintype S] in
theorem bef_tend {sq : ℕ → I → IHist S → ℝ} {s : I → IHist S → ℝ}
    (hs : ∀ j n, Tendsto (fun q => sq q j n) atTop (𝓝 (s j n))) (j : I) (n : IHist S) :
    Tendsto (fun q => bef (itree S) (sq q) j n) atTop (𝓝 (bef (itree S) s j n)) := by
  unfold bef
  rcases (itree S).par n with _ | m
  · exact tendsto_const_nhds
  · exact hs j m

omit [Fintype S] in
/-- The least pay for all work, over all nodes. -/
theorem wage_floor (hfull : VHypT (W.full cT) lbar M ch (fun _ => m0)) :
    ∃ wl, 0 < wl ∧ ∀ n, wl ≤ ((W.full cT).prod.ω - (1 - (W.full cT).tlo) * lbar)
      * (W.full cT).prod.Y (cFl (W.full cT) n) (kFl (W.full cT) (fun _ => m0) n) / 2 := by
  classical
  set X : IHist S → ℝ := fun n => ((W.full cT).prod.ω - (1 - (W.full cT).tlo) * lbar)
      * (W.full cT).prod.Y (cFl (W.full cT) n) (kFl (W.full cT) (fun _ => m0) n) with hX
  have hp : ∀ n, 0 < X n := low_pos hfull
  have hc : ∀ n m, (∃ p, ipar n = some p) → (∃ p, ipar m = some p) → X n = X m := by
    rintro n m ⟨p, hp⟩ ⟨p', hp'⟩
    simp only [hX]
    unfold cFl kFl
    rw [show (W.full cT).tr.par n = some p from hp, show (W.full cT).tr.par m = some p' from hp']
    rfl
  have hr : ∀ n : IHist S, ipar n = none → X n = X ⟨0, Fin.elim0⟩ := fun n hn => by
    simp only [hX]
    unfold cFl kFl
    rw [show (W.full cT).tr.par n = none from hn,
      show (W.full cT).tr.par (⟨0, Fin.elim0⟩ : IHist S) = none from rfl]
  by_cases he : ∃ n : IHist S, ∃ p, ipar n = some p
  · obtain ⟨n1, h1⟩ := he
    refine ⟨min (X ⟨0, Fin.elim0⟩) (X n1) / 2, half_pos (lt_min (hp _) (hp _)), fun n => ?_⟩
    refine div_le_div_of_nonneg_right ?_ two_pos.le
    rcases hn : ipar n with _ | p
    · exact (min_le_left _ _).trans (hr n hn).ge
    · exact (min_le_right _ _).trans (hc n1 n h1 ⟨p, hn⟩).le
  · refine ⟨X ⟨0, Fin.elim0⟩ / 2, half_pos (hp _), fun n => ?_⟩
    refine div_le_div_of_nonneg_right ?_ two_pos.le
    rcases hn : ipar n with _ | p
    · exact (hr n hn).ge
    · exact absurd ⟨n, p, hn⟩ he

/-- **A limit of equilibria with loans is one (PROVED).** Limits on loans, decisions and claims
converge node by node. Then the limit is a vote equilibrium at the limit of the limits. -/
theorem loans_closed [DecidableEq S] [Nonempty S] [Nonempty I] {k : ℕ}
    (hb : VoteBase W.toVData lbar) (h : InfOK W lbar k)
    (hj : ∀ j, 0 < W.ℓ j ∨ W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1)
    (hfull : VHypT (W.full cT) lbar M ch (fun _ => m0)) (hm0 : 0 < m0) (hmK : m0 ≤ W.P.K0)
    {sq : ℕ → I → IHist S → ℝ} {s : I → IHist S → ℝ}
    (hl : ∀ q, LoanOK (W.full cT) lbar M m0 4 (fun _ => m0) (sq q))
    (hs : ∀ j n, Tendsto (fun q => sq q j n) atTop (𝓝 (s j n)))
    {zq : ℕ → Plan (IHist S)} {aq : ℕ → I → IHist S → ℝ}
    (hv : ∀ q, VoteEqF W (sq q) cT (zq q) (aq q))
    (hbq : ∀ q n, m0 ≤ zq q n 0 ∧ zq q n 0 ≤ M) (hBq : ∀ q, zq q ∈ ZBox (W.full cT) M ch)
    {z : Plan (IHist S)} {a : I → IHist S → ℝ}
    (hz : ∀ n i, Tendsto (fun q => zq q n i) atTop (𝓝 (z n i)))
    (ha : ∀ j n, Tendsto (fun q => aq q j n) atTop (𝓝 (a j n))) :
    VoteEqF W s cT z a := by
  have hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M := fun n =>
    ⟨ge_of_tendsto' (hz n 0) fun q => (hbq q n).1, le_of_tendsto' (hz n 0) fun q => (hbq q n).2⟩
  have hin : ∀ n i {lo hi : ℝ}, (∀ q, zq q n i ∈ Set.Icc lo hi) → z n i ∈ Set.Icc lo hi :=
    fun n i _ _ hq => isClosed_Icc.mem_of_tendsto (hz n i) (Eventually.of_forall hq)
  have hzB : z ∈ ZBox (W.full cT) M ch := fun n =>
    ⟨hin n 0 fun q => (hBq q n).1, hin n 1 fun q => (hBq q n).2.1, hin n 2 fun q => (hBq q n).2.2.1,
      hin n 3 fun q => (hBq q n).2.2.2⟩
  have hl' : LoanOK (W.full cT) lbar M m0 4 (fun _ => m0) s :=
    { nonneg := fun j n => ge_of_tendsto' (hs j n) fun q => (hl q).nonneg j n
      carry := fun j n => le_of_tendsto' (((bef_tend hs j n).const_mul _).const_mul _)
        fun q => (hl q).carry j n }
  have hzt : Tendsto zq atTop (𝓝 z) :=
    tendsto_pi_nhds.2 fun n => tendsto_pi_nhds.2 fun i => hz n i
  have hzw : Tendsto zq atTop (𝓝[ZBox (W.full cT) M ch] z) :=
    tendsto_nhdsWithin_iff.2 ⟨hzt, Eventually.of_forall hBq⟩
  have hnums := ((nums_cont (MM := M) hfull).continuousWithinAt hzB).tendsto.comp hzw
  have hpl : ∀ {w : Plan (IHist S)}, (∀ n, m0 ≤ w n 0 ∧ w n 0 ≤ M) →
      nums (W.full cT) (hold (fun _ => m0) M) w = nums (W.full cT) plain w ∧
        capOut (W.full cT) (hold (fun _ => m0) M) w = capOut (W.full cT) plain w := fun hw =>
    nums_hold_plain (V := W.full cT) fun n _ => hw n
  have hrl : ∀ n, Tendsto (fun q => W.r cT (zq q) n) atTop (𝓝 (W.r cT z n)) := fun n => by
    have t := tendsto_pi_nhds.1 ((continuous_fst.tendsto _).comp hnums) n
    simp only [Function.comp_def, (hpl (hbq _)).1, (hpl hband).1] at t
    exact t
  have hyl : ∀ j n, Tendsto (fun q => W.y cT (zq q) j n) atTop (𝓝 (W.y cT z j n)) := fun j n => by
    have t := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp hnums) j) n
    simp only [Function.comp_def, (hpl (hbq _)).1, (hpl hband).1] at t
    exact t
  have hclear : ∀ n, z n 0 = ∑ j, a j n := fun n =>
    tendsto_nhds_unique (hz n 0) ((tendsto_finsetSum _ fun j _ => ha j n).congr fun q =>
      ((hv q).clear n).symm)
  have hbuild : ∀ n, z n 1 = capOut (W.full cT) plain z n := fun n => by
    have t := ((capOut_cont (MM := M) hfull n).continuousWithinAt hzB).tendsto.comp hzw
    simp only [Function.comp_def, (hpl (hbq _)).2, (hpl hband).2] at t
    exact tendsto_nhds_unique (hz n 1) (t.congr fun q => ((hv q).build n).symm)
  -- plans stay best
  have hlq := W.keep.lq_pos
  have hmk : ∀ n, m0 ≤ kFl (W.full cT) (fun _ => m0) n := fun n => kFl_ge hfull hmK n
  have hπ : ∀ j n, 0 < (W.house cT).π j n := fun j n =>
    mul_pos (pow_pos (hb.reg.β_pos j) _) (h.pr_pos n)
  obtain ⟨wl, hwl, hwX⟩ := wage_floor hfull
  have hylow : ∀ q j n, W.lq * W.ℓ j * wl
      ≤ lift (itree S) (sq q) (W.r cT (zq q)) (W.y cT (zq q)) j n := fun q j n => by
    have h1 := lift_low hfull (hBq q) (hl q) (by norm_num) hm0 hmk j n
    rw [(hpl (hbq q)).1] at h1
    refine le_trans ?_ h1
    have h2 := mul_le_mul (W.keep.lab_low j n) (hwX n) hwl.le (lab_nonneg hfull j n)
    have h3 := (hl q).nonneg j n
    show _ ≤ W.lab j n * _ / 2 + _
    rw [mul_div_assoc]
    linarith [h2]
  have hr0 : ∀ q n, 1 - W.P.δ ≤ W.r cT (zq q) n := fun q n => by
    have h1 := (ret_mem hfull (hBq q) hm0 hmk n).1
    rw [(hpl (hbq q)).1] at h1; exact h1
  have hcl : ∀ (t : I → IHist S → ℝ) r y j (b : IHist S → ℝ) n,
      cN (W.house cT) r (lift (itree S) t r y) j (fun n => b n + t j n) n
        = cN (W.house cT) r y j b n := fun t r y j b n =>
    cN_lift (T := W.house cT) (a := fun _ => b) j n
  have hval : ∀ (w : Plan (IHist S)) (t : I → IHist S → ℝ) j (p : IHist S → ℝ),
      (∀ n, 0 < cN (W.house cT) (W.r cT w) (W.y cT w) j p n) → ∀ N,
      valN (W.at cT w (W.y cT w)) 0 j p N = dsum N fun n => (W.house cT).π j n
        * crraUtility (W.σ j) (cN (W.house cT) (W.r cT w)
          (lift (itree S) t (W.r cT w) (W.y cT w)) j (fun n => p n + t j n) n) := fun w t j p hp N =>
    dsum_congr fun n _ => by rw [hcl]; exact congrArg _ (crraE_eq (hp n))
  have hd : 0 ≤ 1 - W.P.δ := sub_nonneg.mpr hb.reg.δ_le_one
  have hplan : ∀ j, Limits (W.house cT) j (fun n => a j n + s j n) ∧
      (∀ n, 0 < cN (W.house cT) (W.r cT z) (lift (itree S) s (W.r cT z) (W.y cT z)) j
        (fun n => a j n + s j n) n) ∧
      ∀ b, Limits (W.house cT) j b → (∀ n, 0 < cN (W.house cT) (W.r cT z)
          (lift (itree S) s (W.r cT z) (W.y cT z)) j b n) →
        ∀ ε > 0, ∀ᶠ N in atTop, dsum N (fun n => (W.house cT).π j n * crraUtility (W.σ j)
            (cN (W.house cT) (W.r cT z) (lift (itree S) s (W.r cT z) (W.y cT z)) j b n))
          ≤ dsum N (fun n => (W.house cT).π j n * crraUtility (W.σ j) (cN (W.house cT) (W.r cT z)
            (lift (itree S) s (W.r cT z) (W.y cT z)) j (fun n => a j n + s j n) n)) + ε := fun j => by
    have hy0 : 0 ≤ W.lq * W.ℓ j * wl := mul_nonneg (mul_nonneg hlq.le (hb.ℓ_nonneg j)) hwl.le
    obtain ⟨pl, low, Q, hp1, hp2, hp3, hp4⟩ := safe_plan hb h cT (yl := W.lq * W.ℓ j * wl)
      (fun e => mul_pos (mul_pos hlq e) hwl) hy0 (hj j)
    exact catch_closed (E := W.house cT) (j := j) (σ := W.σ j) rfl (hb.σ_gt_one j) (hπ j)
      (mul_nonneg (hb.x0_nonneg j) hb.reg.K0_pos.le) hd
      (rq := fun q => W.r cT (zq q))
      (yq := fun q => lift (itree S) (sq q) (W.r cT (zq q)) (W.y cT (zq q)))
      (aq := fun q n => aq q j n + sq q j n)
      (fun q n => hd.trans (hr0 q n)) (fun q n => hy0.trans (hylow q j n))
      (fun q => (hv q).limits j) (fun q n => by rw [hcl]; exact (hv q).pos j n)
      (fun q b hbl hbp ε hε => by
        have e : b = fun n => (b n - sq q j n) + sq q j n := by funext n; ring
        rw [e] at hbl hbp ⊢
        have hbp' := fun n => (hbp n).trans_eq (hcl _ _ _ j _ n)
        filter_upwards [(hv q).best j _ hbl hbp' ε hε] with N hN
        rwa [hval _ (sq q) j _ hbp', hval _ (sq q) j _ ((hv q).pos j)] at hN)
      (r := W.r cT z) (y := lift (itree S) s (W.r cT z) (W.y cT z)) (a := fun n => a j n + s j n)
      hrl (fun n => ((hyl j n).sub ((hrl n).mul (bef_tend hs j n))).add (hs j n))
      (fun n => (ha j n).add (hs j n)) hp1 hp2 (fun q n => hp3 _ _ _ (hr0 q n) (hylow q j n)) hp4
  have hpos : ∀ j n, 0 < cN (W.house cT) (W.r cT z) (W.y cT z) j (a j) n := fun j n => by
    have := (hplan j).2.1 n
    rwa [hcl] at this
  have hA : AllocF W s cT z a :=
    { limits := fun j => (hplan j).1
      pos := hpos
      best := fun j b hbl hbp η hη => by
        filter_upwards [(hplan j).2.2 _ hbl (fun n => by rw [hcl]; exact hbp n) η hη] with N hN
        rw [hval _ s j b hbp, hval _ s j (a j) (hpos j)]; exact hN
      clear := hclear
      build := hbuild
      split_mem := fun n => (hzB n).2.2.1
      share_mem := fun n => (hzB n).2.2.2 }
  -- slopes
  have hsq := fun q => slopesF_of_votes (hv q).toAllocF hfull (hBq q) (hbq q) (hv q).split_unbeaten
    (hv q).invest_unbeaten
  obtain ⟨hwt, hdS, hdI⟩ := slopes_tend hz hBq ha hpos hband hzB hfull
  have hmg := fun q => marg_hold_plain (W := W) (c := cT) (a := aq q) (hbq q)
  have hvw : ∀ q, vw (W.full cT) (hold (fun _ => m0) M) (zq q) (aq q)
      = vw (W.full cT) plain (zq q) (aq q) := fun q => by
    funext n j; unfold vw; rw [(hmg q).1]
  simp only [hvw] at hwt
  simp only [(hmg _).2.2.1] at hdS
  simp only [(hmg _).2.2.2] at hdI
  have hJt : ∀ n, Tendsto (fun q => topN (W.full cT) plain (zq q) n - baseN (W.full cT) (zq q) n)
      atTop (𝓝 (topN (W.full cT) plain z n - baseN (W.full cT) z n)) := fun n => by
    have t := (((topN_cont (MM := M) hfull n).sub (baseN_cont (V := W.full cT) n)).continuousWithinAt hzB).tendsto.comp
      hzw
    have e : ∀ {w : Plan (IHist S)}, (∀ n, m0 ≤ w n 0 ∧ w n 0 ≤ M) →
        topN (W.full cT) (hold (fun _ => m0) M) w n = topN (W.full cT) plain w n := fun hw =>
      topN_plain (V := W.full cT) (fun n _ => hw n) (inner_full (W := W) (c := cT) n)
    simp only [Function.comp_def, Pi.sub_apply, e (hbq _), e hband] at t
    exact t
  have hS : SlopesF W cT z a := by
    refine ⟨fun n G hl hG hp => ?_, fun n G hl hG hp => ?_, fun n G hJ hG hp => ?_,
      fun n G hJ hG hp => ?_⟩
    · refine lim_of_ev (hz n 2) ?_
      filter_upwards [decisive_ev (hwt n) hG, (eventually_all_finset G).2 fun i hi =>
        (hdS n i).eventually (lt_mem_nhds (hp i hi))] with q h1 h2
      exact (hsq q).split_up n G hl h1 h2
    · refine lim_of_ev (hz n 2) ?_
      filter_upwards [decisive_ev (hwt n) hG, (eventually_all_finset G).2 fun i hi =>
        (hdS n i).eventually (gt_mem_nhds (hp i hi))] with q h1 h2
      exact (hsq q).split_down n G hl h1 h2
    · refine lim_of_ev (hz n 3) ?_
      filter_upwards [decisive_ev (hwt n) hG, (hJt n).eventually (lt_mem_nhds hJ),
        (eventually_all_finset G).2 fun i hi => (hdI n i).eventually (lt_mem_nhds (hp i hi))]
        with q h1 h3 h2
      exact (hsq q).invest_up n G h3 h1 h2
    · refine lim_of_ev (hz n 3) ?_
      filter_upwards [decisive_ev (hwt n) hG, (hJt n).eventually (lt_mem_nhds hJ),
        (eventually_all_finset G).2 fun i hi => (hdI n i).eventually (gt_mem_nhds (hp i hi))]
        with q h1 h3 h2
      exact (hsq q).invest_down n G h3 h1 h2
  exact
    { toAllocF := hA
      split_unbeaten := split_unbeatenF hA hS hfull hzB hband
      invest_unbeaten := invest_unbeatenF hA hS hfull hl' hm0 hmK hzB hband }

end Closed

/-! ## The headline -/

section Zero

variable {S : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- **Decisions in the band**: capital between `m0` and `M`, capacity between `cT` and `ch`. -/
def InBand (m0 M cT ch : ℝ) (z : Plan (IHist S)) : Prop :=
  ∀ n, (m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ cT ≤ z n 1 ∧ z n 1 ≤ ch

/-- Smaller limits of the same shape are small too. -/
theorem small_shrink {W : VInf S I κ J} {s : I → IHist S → ℝ} {ε θ : ℝ} (hε : 0 ≤ ε)
    (hℓ : ∀ j, 0 ≤ W.ℓ j) (l : SmallF W s ε) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    SmallF W (fun j n => θ * s j n) ε where
  lims :=
    { nonneg := fun j n => mul_nonneg h0 (l.lims.nonneg j n)
      shut := fun j n hk hc => by
        have e : bef (itree S) (fun j n => θ * s j n) j n = θ * bef (itree S) s j n := by
          unfold bef
          rcases (itree S).par n with _ | m
          · exact (mul_zero _).symm
          · rfl
        rw [e, l.lims.shut j n hk hc]; ring }
  small := fun j n => (mul_le_mul_of_nonneg_left (l.small j n) h0).trans
    (mul_le_of_le_one_left (mul_nonneg hε (mul_nonneg W.keep.lq_pos.le (hℓ j))) h1)

/-- **Equilibria with small loans stay equilibria in the limit (PROVED).** The band and `ε > 0`
come from the data of the economy and the bound `k` on closures in a row. Take any limits on
loans up to `ε` times least labour that converge node by node, and any vote equilibria at these
limits with decisions in the band. Then some of them converge node by node, and the limit is a
vote equilibrium at the limit of the limits. For each limit there is such an equilibrium. -/
theorem small_limits_closed [Nonempty I] {D : VData I κ J} {lbar : ℝ} (hb : VoteBase D lbar) (k : ℕ)
    (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1) :
    ∃ m0 M cT ch ε, 0 < m0 ∧ 0 < cT ∧ 0 < ε ∧
      ∀ (S : Type u) [Fintype S] [DecidableEq S] [Nonempty S] (W : VInf S I κ J), W.toVData = D →
      InfOK W lbar k →
        (∀ s, SmallF W s ε → ∃ z a, VoteEqF W s cT z a ∧ InBand m0 M cT ch z) ∧
        ∀ (sq : ℕ → I → IHist S → ℝ) (s : I → IHist S → ℝ), (∀ q, SmallF W (sq q) ε) →
          (∀ j n, Tendsto (fun q => sq q j n) atTop (𝓝 (s j n))) →
          ∀ (zq : ℕ → Plan (IHist S)) (aq : ℕ → I → IHist S → ℝ),
            (∀ q, VoteEqF W (sq q) cT (zq q) (aq q)) → (∀ q, InBand m0 M cT ch (zq q)) →
            ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z a, VoteEqF W s cT z a ∧ InBand m0 M cT ch z ∧
              (∀ n i, Tendsto (fun q => zq (φ q) n i) atTop (𝓝 (z n i))) ∧
              ∀ j n, Tendsto (fun q => aq (φ q) j n) atTop (𝓝 (a j n)) := by
  obtain ⟨m0, M, cT, ch, ε, h1, h2, h3, h4, h5, H⟩ := small_limit_data.{u} hb k hj
  refine ⟨m0, M, cT, ch, ε, h1, h4, h5, fun S _ _ _ W hW h => ?_⟩
  obtain ⟨hfull, H2⟩ := H S W hW h
  subst hW
  refine ⟨fun s l => ?_, fun sq s l hs zq aq hv hin => ?_⟩
  · obtain ⟨-, z, a, hv, hband, hzB⟩ := H2 s l
    exact ⟨z, a, hv, fun n => ⟨hband n, (hzB n).2.1⟩⟩
  have hBq : ∀ q, zq q ∈ ZBox (W.full cT) M ch := fun q n =>
    ⟨⟨h1.le.trans (hin q n).1.1, (hin q n).1.2⟩, (hin q n).2, (hv q).split_mem n, (hv q).share_mem n⟩
  have hℓ1 : ∀ j, W.lq * W.ℓ j ≤ W.ℓ j := fun j =>
    mul_le_of_le_one_left (hb.ℓ_nonneg j) W.keep.lq_le
  have hsum : ∀ q n, ∑ j, sq q j n ≤ ε := fun q n => by
    refine (sum_le_sum fun j _ => ((l q).small j n).trans
      (mul_le_mul_of_nonneg_left (hℓ1 j) h5.le)).trans ?_
    rw [← mul_sum, show ∑ j, W.ℓ j = 1 from hb.ℓ_sum, mul_one]
  have haq : ∀ q j n, aq q j n ∈ Set.Icc (-ε) (M + ε) := fun q j n => by
    have g1 : ∀ i, 0 ≤ aq q i n + sq q i n := fun i => ((hv q).limits i n).1
    have g2 := single_le_sum (f := fun i => aq q i n + sq q i n) (fun i _ => g1 i) (mem_univ j)
    simp only [sum_add_distrib, ← (hv q).clear n] at g2
    have g3 := single_le_sum (f := fun i => sq q i n) (fun i _ => (l q).lims.nonneg i n) (mem_univ j)
    constructor <;> linarith [g1 j, hsum q n, (hin q n).1.2, (l q).lims.nonneg j n]
  have hK : IsCompact ((Set.pi Set.univ fun _ : I => Set.pi Set.univ fun _ : IHist S =>
      Set.Icc (-ε) (M + ε)) ×ˢ Set.pi Set.univ fun n : IHist S => Set.pi Set.univ fun i : Fin 4 =>
        Set.Icc (W.zlo m0 cT n i) (W.zhi M ch n i)) :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc)
  obtain ⟨⟨a, z⟩, ⟨-, hzm⟩, φ, hφ, hl⟩ := hK.tendsto_subseq (x := fun q => (aq q, zq q))
    fun q => ⟨fun j _ n _ => haq q j n, fun n _ i _ => by
      fin_cases i
      · exact (hin q n).1
      · exact (hin q n).2
      · exact (hv q).split_mem n
      · exact (hv q).share_mem n⟩
  have ha : ∀ j n, Tendsto (fun q => aq (φ q) j n) atTop (𝓝 (a j n)) := fun j n =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ((continuous_fst.tendsto _).comp hl) j) n
  have hz : ∀ n i, Tendsto (fun q => zq (φ q) n i) atTop (𝓝 (z n i)) := fun n i =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp hl) n) i
  exact ⟨φ, hφ, z, a, loans_closed hb h hj hfull h1 h2 (fun q => (H2 _ (l (φ q))).1)
    (fun j n => (hs j n).comp hφ.tendsto_atTop) (fun q => hv (φ q)) (fun q n => (hin (φ q) n).1)
    (fun q => hBq (φ q)) hz ha, fun n => ⟨hzm n trivial 0 trivial, hzm n trivial 1 trivial⟩, hz, ha⟩

/-- **Small limits lead back to the core as they go to zero (PROVED).** Any vote equilibria with
loans in the band, at limits that go to zero node by node, have a part that converges node by
node to a vote equilibrium of the core, in which nobody may owe. And for limits `s / (q + 1)`,
where `s` is any small limit, there are such equilibria. -/
theorem back_to_core [Nonempty I] {D : VData I κ J} {lbar : ℝ} (hb : VoteBase D lbar) (k : ℕ)
    (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1) :
    ∃ m0 M cT ch ε, 0 < m0 ∧ 0 < cT ∧ 0 < ε ∧
      ∀ (S : Type u) [Fintype S] [DecidableEq S] [Nonempty S] (W : VInf S I κ J), W.toVData = D →
      InfOK W lbar k →
        (∀ (sq : ℕ → I → IHist S → ℝ), (∀ q, SmallF W (sq q) ε) →
          (∀ j n, Tendsto (fun q => sq q j n) atTop (𝓝 0)) →
          ∀ (zq : ℕ → Plan (IHist S)) (aq : ℕ → I → IHist S → ℝ),
            (∀ q, VoteEqF W (sq q) cT (zq q) (aq q)) → (∀ q, InBand m0 M cT ch (zq q)) →
            ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z a, W.VoteEq cT z a ∧ InBand m0 M cT ch z ∧
              (∀ n i, Tendsto (fun q => zq (φ q) n i) atTop (𝓝 (z n i))) ∧
              ∀ j n, Tendsto (fun q => aq (φ q) j n) atTop (𝓝 (a j n))) ∧
        ∀ s, SmallF W s ε → ∃ (zq : ℕ → Plan (IHist S)) (aq : ℕ → I → IHist S → ℝ) (z : _) (a : _),
          (∀ q : ℕ, VoteEqF W (fun j n => 1 / ((q : ℝ) + 1) * s j n) cT (zq q) (aq q)) ∧
          W.VoteEq cT z a ∧
          ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ n i, Tendsto (fun q => zq (φ q) n i) atTop (𝓝 (z n i))) ∧
            ∀ j n, Tendsto (fun q => aq (φ q) j n) atTop (𝓝 (a j n)) := by
  obtain ⟨m0, M, cT, ch, ε, h1, h4, h5, H⟩ := small_limits_closed.{u} hb k hj
  refine ⟨m0, M, cT, ch, ε, h1, h4, h5, fun S _ _ _ W hW h => ?_⟩
  obtain ⟨H1, H2⟩ := H S W hW h
  subst hW
  have key : ∀ (sq : ℕ → I → IHist S → ℝ), (∀ q, SmallF W (sq q) ε) →
      (∀ j n, Tendsto (fun q => sq q j n) atTop (𝓝 0)) →
      ∀ (zq : ℕ → Plan (IHist S)) (aq : ℕ → I → IHist S → ℝ),
        (∀ q, VoteEqF W (sq q) cT (zq q) (aq q)) → (∀ q, InBand m0 M cT ch (zq q)) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z a, W.VoteEq cT z a ∧ InBand m0 M cT ch z ∧
          (∀ n i, Tendsto (fun q => zq (φ q) n i) atTop (𝓝 (z n i))) ∧
          ∀ j n, Tendsto (fun q => aq (φ q) j n) atTop (𝓝 (a j n)) := fun sq l hs zq aq hv hin => by
    obtain ⟨φ, hφ, z, a, hva, hba, hz, ha⟩ := H2 sq (fun _ _ => 0) l hs zq aq hv hin
    refine ⟨φ, hφ, z, a, (zero_is_core_inf hb.reg.K0_pos hb.x0_nonneg fun n => ?_).mp hva, hba, hz, ha⟩
    unfold kN
    rcases (W.full cT).tr.par n with _ | m
    · exact hb.reg.K0_pos
    · exact h1.trans_le (hba m).1.1
  refine ⟨key, fun s l => ?_⟩
  have hθ : ∀ q : ℕ, 0 ≤ 1 / ((q : ℝ) + 1) ∧ 1 / ((q : ℝ) + 1) ≤ 1 := fun q =>
    ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]⟩
  have ls := fun q : ℕ => small_shrink h5.le hb.ℓ_nonneg l (hθ q).1 (hθ q).2
  choose zq aq hv hin using fun q => H1 _ (ls q)
  obtain ⟨φ, hφ, z, a, hva, -, hz, ha⟩ := key _ ls (fun j n => by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (s j n)) zq aq hv hin
  exact ⟨zq, aq, z, a, hv, hva, φ, hφ, hz, ha⟩

end Zero

/-! ## Witness and NEGATIVE -/

section Witness

open CompleteLoopBorrowSmall CompleteLoopLoansUsed CompleteLoopLongShareWorkers CompleteLoopLongShare

/-- **Witness (PROVED).** The yearly economy of `CompleteLoopLoansUsed`: a worker and an owner, with
levy, compute and votes, and no last date. It has limits above zero for everybody at every node,
and equilibria at limits that go to zero, with a limit that is an equilibrium of the core. -/
theorem zero_witness : ∃ (W : VInf Unit (Fin 2) (Fin 1) (Fin 1)) (s : Fin 2 → IHist Unit → ℝ) (c : ℝ)
    (zq : ℕ → Plan (IHist Unit)) (aq : ℕ → Fin 2 → IHist Unit → ℝ) (z : Plan (IHist Unit))
    (a : Fin 2 → IHist Unit → ℝ), VoteBase W.toVData (1 / 50) ∧ (∀ j n, 0 < s j n) ∧ 0 < c ∧
      (∀ q : ℕ, VoteEqF W (fun j n => 1 / ((q : ℝ) + 1) * s j n) c (zq q) (aq q)) ∧ W.VoteEq c z a ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ n i, Tendsto (fun q => zq (φ q) n i) atTop (𝓝 (z n i))) ∧
        ∀ j n, Tendsto (fun q => aq (φ q) j n) atTop (𝓝 (a j n)) := by
  obtain ⟨K, q, hK, hq, -, -⟩ := rest_level
  have b := lateW_base hK hq
  have hℓ : ∀ j, (lateW K q).ℓ j = 1 / 2 := fun _ => rfl
  obtain ⟨m0, M, cT, ch, ε, -, h4, h5, H⟩ := back_to_core.{0} b 0 fun j => Or.inl (by
    rw [hℓ]; norm_num)
  have l : SmallF (lateW K q) (fun _ _ => ε / 4) ε :=
    { lims := ⟨fun _ _ => by positivity, fun _ _ h2 _ => absurd h2 one_ne_zero⟩
      small := fun j _ => by
        show ε / 4 ≤ ε * (1 / 2 * (1 / 2)); linarith }
  obtain ⟨zq, aq, z, a, hv, hc, φ, hφ, hz, ha⟩ := (H Unit (lateW K q) rfl (line_ok rfl rfl rfl)).2 _ l
  exact ⟨lateW K q, fun _ _ => ε / 4, cT, zq, aq, z, a, b, fun _ _ => by positivity, h4, hv, hc, φ,
    hφ, hz, ha⟩

/-- **NEGATIVE: drop only that the limits go to zero (PROVED).** At a fixed limit, however small,
equilibria needn't lead to the core. There is a yearly economy and a limit within `ε` with a vote
equilibrium that is no equilibrium of the core, since a worker owes at every date. Taken again and
again, it converges to itself. -/
theorem fixed_limit_NEGATIVE : ∃ D : VData (Fin 2) (Fin 1) (Fin 1), VoteBase D (1 / 50) ∧ ∀ ε > 0,
    ∃ (W : VInf Unit (Fin 2) (Fin 1) (Fin 1)) (s : Fin 2 → IHist Unit → ℝ) (c : ℝ)
      (z : Plan (IHist Unit)) (a : Fin 2 → IHist Unit → ℝ),
      W.toVData = D ∧ InfOK W (1 / 50) 0 ∧ SmallF W s ε ∧ VoteEqF W s c z a ∧
        ∀ c' z', ¬ W.VoteEq c' z' a := by
  obtain ⟨D, b, H⟩ := small_limits_used
  refine ⟨D, b, fun ε hε => ?_⟩
  obtain ⟨W, s, c, z, a, h1, h2, h3, h4, h5⟩ := H ε hε
  exact ⟨W, s, c, z, a, h1, h2, h3, h4, fun c' z' h =>
    absurd (h.limits 1 ⟨0, Fin.elim0⟩).1 (not_le.mpr (h5 _))⟩

end Witness

end CompleteLoopBorrowZero

#print axioms CompleteLoopBorrowZero.le_dsum
#print axioms CompleteLoopBorrowZero.catch_closed
#print axioms CompleteLoopBorrowZero.gain_keep
#print axioms CompleteLoopBorrowZero.crra_lt
#print axioms CompleteLoopBorrowZero.cN_income
#print axioms CompleteLoopBorrowZero.split_gain
#print axioms CompleteLoopBorrowZero.invest_gain
#print axioms CompleteLoopBorrowZero.slopesF_of_votes
#print axioms CompleteLoopBorrowZero.bef_tend
#print axioms CompleteLoopBorrowZero.wage_floor
#print axioms CompleteLoopBorrowZero.loans_closed
#print axioms CompleteLoopBorrowZero.small_shrink
#print axioms CompleteLoopBorrowZero.small_limits_closed
#print axioms CompleteLoopBorrowZero.back_to_core
#print axioms CompleteLoopBorrowZero.zero_witness
#print axioms CompleteLoopBorrowZero.fixed_limit_NEGATIVE
