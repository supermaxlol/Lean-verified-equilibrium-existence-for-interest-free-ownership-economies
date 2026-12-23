import CompleteLoopRepairReserve

/-!
# Which way the vote on new compute capacity goes

People vote each date on how much of the compute rent goes into new capacity.
The equilibrium already holds that ballot. Until now nothing showed where it
ends up. This file shows it for one date before the last.

* `more_compute` (PROVED): up to demand, added capacity adds more output than it
  costs to run.
* `invest_all` (PROVED): if a decisive coalition pays nothing for capacity and
  gains from it at every next node, all useful investment is made.
* `save_by_labour` (PROVED): before a last date, a household that brings no
  claims in saves, for its labour, no more than any other household.
* `invest_before_last` (PROVED): so a decisive coalition without claims gets the
  whole useful investment one date before the last.
* `claims_rule_NEGATIVE` (NEGATIVE): if votes go by claims, people without claims
  are never decisive, so the argument stops there. It does not say what owners
  then choose.
* `invest_witness` (PROVED): the yearly economy with one vote for each person and
  the reserve levy. The equilibrium exists, compute earns a rent, and the whole
  useful investment is made.

**Scope: PARTIAL.** Still open: the direction at dates further from the end, and
who wins when owners decide. Hours are fixed here. Households share the same
patience and curvature. The coalition is assumed decisive; one vote for each
person is one rule that makes it so. In the witness the reserve is 100 and the
tree has two dates.
-/

namespace CompleteLoopVoteInvest

open Finset
open EndogenousLoopClosure CompleteLoopProduction CompleteLoopVoteTreeRange
  CompleteLoopRationed CompleteLoopTree
  CompleteLoopVoteTreeHouse CompleteLoopVoteMarket
  CompleteLoopVoteTree CompleteLoopVoteTreeChain CompleteLoopVoteTight CrraGeneralSigma

/-- **Up to the demand, more compute adds more output than it costs to run (PROVED).** -/
theorem more_compute {m : Mkt} (H : MktReg m) {C C' K : ℝ} (hC : 0 < C) (hCC : C < C')
    (hK : 0 < K) (hD : C' ≤ m.D K) : m.uc * (C' - C) < m.Y C' K - m.Y C K := by
  have hC' := hC.trans hCC
  have hg : 0 < m.g := H.γ_pos.trans_le H.γ_le_g
  have h1 := uc_le_marginal H hC' hK hD
  have h2 : C ^ m.g < C' ^ m.g + m.g * C' ^ (m.g - 1) * (C - C') := by
    have h3 := rpow_one_add_lt_one_add_mul_self (s := C / C' - 1)
      (by linarith [div_pos hC hC']) (by have := (div_lt_one hC').2 hCC; linarith) hg H.g_lt_one
    rw [add_sub_cancel, Real.div_rpow hC.le hC'.le] at h3
    have h4 := Real.rpow_pos_of_pos hC' m.g
    rw [div_lt_iff₀ h4] at h3
    rw [Real.rpow_sub_one hC'.ne']
    calc _ < _ := h3
      _ = _ := by field_simp
  have h5 : m.uc ≤ m.g / m.γ * m.uc :=
    le_mul_of_one_le_left H.uc_pos.le ((one_le_div H.γ_pos).2 H.γ_le_g)
  rw [H.Y_binding hC' hK hD, H.Y_binding hC hK (hCC.le.trans hD)]
  have h6 := mul_lt_mul_of_pos_left h2 (H.bs_pos hK)
  have h7 := mul_le_mul_of_nonneg_right (h5.trans h1) (sub_nonneg.2 hCC.le)
  linarith

variable {Nd I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] [Fintype Nd]
  {V : VTree Nd I κ J} {z : Plan Nd} {a : I → Nd → ℝ}

/-- **Household `j` gains from capacity after `n`**: it brings no claims into
`n`, so it does not pay, and at every next node its net wage share of output is
at least what its share of the claims there would earn of the rest. -/
def Worker (V : VTree Nd I κ J) (z : Plan Nd) (a : I → Nd → ℝ) (n : Nd) (j : I) : Prop :=
  xN V plain z a n j = 0 ∧ ∀ k, V.tr.par k = some n → 0 ≤ xN V plain z a k j ∧
    xN V plain z a k j * (1 - V.prod.α - V.prod.γ + z k 2 * V.lam k)
      ≤ V.ℓ j * (V.prod.ω - (1 - z k 2) * V.lam k)

/-- **Workers vote for all useful investment (PROVED).** -/
theorem invest_all (hP : MktReg V.prod) (hb : 0 < V.bc) (hσ : ∀ j, 1 < V.σ j)
    (hπ : ∀ j n, 0 < V.P.β j ^ V.tr.rank n * V.pr n)
    (hv : VoteEq V plain z a) (hat : ∀ n, VoteAt V z a n) {n : Nd}
    (hn : CompleteLoopVoteTree.Inner V n) {G : Finset I}
    (hG : VotingPower.Decisive (V.rule.weights (xN V plain z a n)) V.rule.quota G)
    (hw : ∀ i ∈ G, Worker V z a n i ∧ 0 < V.ℓ i) (hbt : baseN V z n ≤ topN V plain z n) :
    iN V plain z n = topN V plain z n := by
  classical
  have hθ := hv.share_mem n
  have es : ∀ θ, spN V plain z n θ = baseN V z n + θ * (topN V plain z n - baseN V z n) :=
    fun θ => by unfold spN; exact ite_eq_left hn
  have ei : iN V plain z n = baseN V z n + z n 3 * (topN V plain z n - baseN V z n) := es _
  by_contra hne
  have h1 : baseN V z n < topN V plain z n := by
    refine lt_of_le_of_ne hbt fun h => hne ?_
    rw [ei, ← h]; ring
  have hlt : iN V plain z n < topN V plain z n := by
    refine lt_of_le_of_ne ?_ hne
    rw [ei]; nlinarith [hθ.2]
  have e1 : spN V plain z n 1 = topN V plain z n := by rw [es]; ring
  -- capacity at the next nodes, now and with the whole investment
  set C := capTh V plain z n (z n 3) with hC
  set C' := capTh V plain z n 1 with hC'
  have hCC : C < C' := by
    rw [hC, hC']; unfold capTh; rw [e1]
    exact add_lt_add_right (div_lt_div_of_pos_right hlt hb) _
  have hpos : 0 < topN V plain z n := (hat n).capacity.1.trans_lt hlt
  have hD : C' ≤ V.prod.D (z n 0) := by
    have h2 : topN V plain z n ≤ V.bc * max 0 (V.prod.D (z n 0) - (1 - V.dc) * cap V z n) :=
      min_le_right _ _
    have h3 : 0 < max 0 (V.prod.D (z n 0) - (1 - V.dc) * cap V z n) :=
      (mul_pos_iff_of_pos_left hb).1 (hpos.trans_le h2)
    rw [max_eq_right (le_of_lt (by simpa using h3))] at h2
    have h4 : topN V plain z n / V.bc ≤ V.prod.D (z n 0) - (1 - V.dc) * cap V z n := by
      rw [div_le_iff₀ hb]; linarith
    rw [hC']; unfold capTh; rw [e1]; linarith
  have hkey : ∀ i ∈ G, ∀ k, V.tr.par k = some n →
      0 < incN V plain z a i k C' - incN V plain z a i k C := fun i hi k hk => by
    have hK : kN V plain z k = z n 0 := by unfold kN; rw [hk]; rfl
    have hK0 : 0 < z n 0 := hK ▸ (hat k).owned.1
    have hC0 : 0 < C := lt_of_lt_of_eq (hat k).room ((hat n).capacity.2.2 k hk)
    have h5 := more_compute hP hC0 hCC hK0 hD
    obtain ⟨hx, hy⟩ := (hw i hi).1.2 k hk
    have hω : 0 < V.prod.ω - (1 - z k 2) * V.lam k :=
      (mul_pos_iff_of_pos_right (hP.Y_pos (hat k).room (hat k).owned.1)).1 (hat k).covers.2
    have hΔ := (mul_pos hP.uc_pos (sub_pos.2 hCC)).trans h5
    unfold incN
    rw [hK, hP.rn_eq (hC0.trans hCC) hK0, hP.rn_eq hC0 hK0, min_eq_right hD,
      min_eq_right (hCC.le.trans hD)]
    rcases hx.eq_or_lt with h0 | h0
    · rw [← h0]
      nlinarith [mul_pos (mul_pos (hw i hi).2 hω) hΔ]
    · nlinarith [mul_le_mul_of_nonneg_right hy hΔ.le, mul_lt_mul_of_pos_left h5 h0]
  obtain ⟨k0, hk0⟩ := hn
  have hkn : ∀ k, V.tr.par k = some n → k ≠ n := fun k hk h => by
    have := V.tr.rank_par k n hk; rw [h] at this; omega
  refine hv.invest_unbeaten n 1 ⟨zero_le_one, le_rfl⟩ ⟨G, hG, fun i hi => ?_⟩
  refine gains_of_more hσ hπ hv (n0 := k0) (fun k => ?_) ?_
  · unfold yInv
    rw [(hw i hi).1.1]
    by_cases hk : V.tr.par k = some n
    · have := hkey i hi k hk
      simp only [hk, ite_true, zero_mul, ite_self]; linarith
    · simp [hk]
  · have := hkey i hi k0 hk0
    unfold yInv
    rw [(hw i hi).1.1]
    simp only [hk0, ite_true, zero_mul, ite_self]; linarith

/-! ## One date before the last -/

section TwoDates

variable {E : TreeEcon Nd I} {r : Nd → ℝ} {y : I → Nd → ℝ}

omit [Fintype I] [DecidableEq I] [Fintype Nd] in
/-- Carrying `v` out of `n` in place of `b n` moves consumption at `n` and at
the next nodes only. -/
theorem dir_update [DecidableEq Nd] (j : I) (b : Nd → ℝ) (n m : Nd) (v : ℝ) :
    dir E r j b (Function.update b n v) m
      = (v - b n) * (if m = n then -1 else if E.tr.par m = some n then r m else 0) := by
  have h0 : E.tr.par n ≠ some n := fun h => by have := E.tr.rank_par n n h; omega
  have h1 : ain E j (Function.update b n v) m
      = ain E j b m + if E.tr.par m = some n then v - b n else 0 := by
    unfold ain
    rcases hp : E.tr.par m with _ | i
    · simp
    · by_cases hi : i = n
      · subst hi; simp
      · simp [hi]
  unfold dir
  rw [h1]
  by_cases hm : m = n
  · subst hm; simp [h0]
  · rw [Function.update_of_ne hm]
    simp only [hm, ite_false]
    split_ifs <;> ring

omit [Fintype I] [DecidableEq I] in
/-- **Saving goes by labour among those who bring nothing in (PROVED).** Two
households have the same patience and curvature. All next nodes pay the same,
and nothing is carried out of them. If household `i` brings nothing in and
saves, it saves no more for its labour than household `j` does. -/
theorem save_by_labour {s R W W0 : ℝ} (hs : 0 < s) (hs1 : s ≠ 1) {i j : I} {b : I → Nd → ℝ}
    {ℓ : I → ℝ} (hπ : ∀ m, 0 < E.π i m) (hij : E.π j = E.π i) (hR : 0 < R)
    (hδ : E.dep ≤ 1) (hi : BestN E s r y i (b i)) (hj : BestN E s r y j (b j)) {n : Nd}
    (hr : 0 ≤ r n) (hin : ain E i (b i) n = 0) (hjn : 0 ≤ ain E j (b j) n)
    (hyn : y i n = ℓ i * W0 ∧ y j n = ℓ j * W0)
    (hk : ∀ k, E.tr.par k = some n → r k = R ∧ y i k = ℓ i * W ∧ y j k = ℓ j * W ∧
      b i k = 0 ∧ b j k = 0)
    (hℓ : 0 < ℓ i ∧ 0 < ℓ j) (h0 : 0 < b i n) : b i n * ℓ j ≤ b j n * ℓ i := by
  classical
  have hs0 : E.tr.par n ≠ some n := fun h => by have := E.tr.rank_par n n h; omega
  -- a plan that carries `v ≥ 0` out of `n` keeps the limits
  have hlim : ∀ {l : I} {v : ℝ}, Limits E l (b l) → (∀ k, E.tr.par k = some n → b l k = 0) →
      0 ≤ v → (E.κ n = 0 → v ≤ (1 - E.dep) * ain E l (b l) n) →
      Limits E l (Function.update (b l) n v) := fun {l v} hL hl hv hc m => by
    by_cases hm : m = n
    · subst hm
      rw [Function.update_self]
      have : ain E l (Function.update (b l) m v) m = ain E l (b l) m := by
        unfold ain
        rcases hp : E.tr.par m with _ | q
        · rfl
        · exact Function.update_of_ne (fun h : q = m => hs0 (by rw [hp, h])) _ _
      rw [this]; exact ⟨hv, hc⟩
    · rw [Function.update_of_ne hm]
      refine ⟨(hL m).1, fun hκ => ?_⟩
      by_cases hp : E.tr.par m = some n
      · have : ain E l (Function.update (b l) n v) m = v := by unfold ain; rw [hp]; simp
        rw [this, hl m hp]; exact mul_nonneg (by linarith) hv
      · have : ain E l (Function.update (b l) n v) m = ain E l (b l) m := by
          unfold ain
          rcases hq : E.tr.par m with _ | q
          · rfl
          · exact Function.update_of_ne (fun h : q = n => hp (by rw [hq, h])) _ _
        rw [this]; exact (hL m).2 hκ
  have hopen : E.κ n ≠ 0 := fun h => by
    have := (hi.1 n).2 h; rw [hin, mul_zero] at this; linarith
  set Pk := ∑ m, if E.tr.par m = some n then E.π i m else 0 with hPk
  -- the first-order sum, when all next nodes give consumption `c'`
  have hsum : ∀ {l : I} {c' v : ℝ}, E.π l = E.π i → BestN E s r y l (b l) →
      (∀ k, E.tr.par k = some n → cN E r y l (b l) k = c') → (∀ k, E.tr.par k = some n → r k = R) →
      Limits E l (Function.update (b l) n v) →
      (v - b l n) * (R * Pk * c' ^ (-s) - E.π i n * cN E r y l (b l) n ^ (-s)) ≤ 0 :=
    fun {l c' v} hl hB hc hRk hL => by
      have h1 := first_order hs hs1 (by rw [hl]; exact hπ) hB hL
      rw [hl] at h1
      simp only [dir_update] at h1
      refine le_of_eq_of_le ?_ h1
      have h2 : ∀ m, E.π i m * (cN E r y l (b l) m ^ (-s) * ((v - b l n)
          * (if m = n then -1 else if E.tr.par m = some n then r m else 0)))
          = (if m = n then -((v - b l n) * (E.π i n * cN E r y l (b l) n ^ (-s))) else 0)
            + (v - b l n) * R * c' ^ (-s) * (if E.tr.par m = some n then E.π i m else 0) :=
        fun m => by
          by_cases hm : m = n
          · subst hm; simp [hs0]; ring
          · by_cases hp : E.tr.par m = some n
            · simp only [hm, hp, ite_true, ite_false]; rw [hc m hp, hRk m hp]; ring
            · simp [hm, hp]
      simp only [h2, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ← mul_sum]
      ring
  have hci : ∀ k, E.tr.par k = some n → cN E r y i (b i) k = R * b i n + ℓ i * W := fun k hp => by
    obtain ⟨h1, h2, -, h3, -⟩ := hk k hp
    unfold cN ain; rw [hp, h1, h2, h3, sub_zero]
  have hcj : ∀ k, E.tr.par k = some n → cN E r y j (b j) k = R * b j n + ℓ j * W := fun k hp => by
    obtain ⟨h1, -, h2, -, h3⟩ := hk k hp
    unfold cN ain; rw [hp, h1, h2, h3, sub_zero]
  have h1 := hsum rfl hi hci (fun k hp => (hk k hp).1)
    (hlim hi.1 (fun k hp => (hk k hp).2.2.2.1) le_rfl fun h => absurd h hopen)
  have h2 := hsum hij hj hcj (fun k hp => (hk k hp).1)
    (hlim (v := b j n + 1) hj.1 (fun k hp => (hk k hp).2.2.2.2) (by linarith [(hj.1 n).1])
      fun h => absurd h hopen)
  have p1 := hi.2.1 n
  have p2 := hj.2.1 n
  set ci := cN E r y i (b i) n with hcin
  set cj := cN E r y j (b j) n with hcjn
  by_cases hch : ∃ k, E.tr.par k = some n
  swap
  · -- no next node: the household would not save
    have : Pk = 0 := sum_eq_zero fun m _ => ite_eq_right fun h => hch ⟨m, h⟩
    rw [this] at h1
    have := mul_pos (hπ n) (Real.rpow_pos_of_pos p1 (-s))
    nlinarith
  obtain ⟨k, hp⟩ := hch
  have p3 := hci k hp ▸ hi.2.1 k
  have p4 := hcj k hp ▸ hj.2.1 k
  set di := R * b i n + ℓ i * W with hdi
  set dj := R * b j n + ℓ j * W with hdj
  have q1 := Real.rpow_pos_of_pos p1 (-s)
  have q2 := Real.rpow_pos_of_pos p2 (-s)
  have q3 := Real.rpow_pos_of_pos p3 (-s)
  have q4 := Real.rpow_pos_of_pos p4 (-s)
  have h3 : E.π i n * ci ^ (-s) ≤ R * Pk * di ^ (-s) := by nlinarith
  have h4 : R * Pk * dj ^ (-s) ≤ E.π i n * cj ^ (-s) := by nlinarith
  have h5 : (ci * dj) ^ (-s) ≤ (di * cj) ^ (-s) := by
    rw [Real.mul_rpow p1.le p4.le, Real.mul_rpow p3.le p2.le]
    have h6 := mul_le_mul_of_nonneg_right h3 q4.le
    have h7 := mul_le_mul_of_nonneg_left h4 q3.le
    refine le_of_mul_le_mul_left ?_ (hπ n)
    linarith
  have h8 : di * cj ≤ ci * dj := by
    by_contra h
    exact absurd (Real.rpow_lt_rpow_of_neg (mul_pos p1 p4) (not_le.1 h) (neg_lt_zero.2 hs))
      (not_lt.2 h5)
  have e1 : ci = ℓ i * W0 - b i n := by rw [hcin]; unfold cN; rw [hin, hyn.1]; ring
  have e2 : ℓ j * W0 - b j n ≤ cj := by
    rw [hcjn]; unfold cN; rw [hyn.2]; linarith [mul_nonneg hr hjn]
  by_contra hlt
  have hlt := not_le.1 hlt
  have g1 : ℓ i * dj < ℓ j * di := by rw [hdi, hdj]; nlinarith
  have g2 : ℓ j * ci < ℓ i * cj := by
    have := mul_le_mul_of_nonneg_left e2 hℓ.1.le
    rw [e1]; linarith
  have g3 := mul_lt_mul'' g1 g2 (mul_pos hℓ.1 p4).le (mul_pos hℓ.2 p1).le
  have g4 := mul_le_mul_of_nonneg_left h8 (mul_pos hℓ.1 hℓ.2).le
  nlinarith

end TwoDates

/-- **Workers without claims vote for all useful investment one date before the
last (PROVED).** Hours are fixed, and households have the same patience and
curvature and some labour. All dates after `n` are last ones. A decisive
coalition brings no claims into `n`. Then the whole useful investment is made:
either all of the rent is invested, or compute is no longer scarce at the next
date. -/
theorem invest_before_last {lbar : ℝ} (b : VoteBase V.toVData lbar)
    (hω : V.prod.ω = 1 - V.prod.α - V.prod.γ) (hℓ : ∀ j, 0 < V.ℓ j)
    (hσ : ∀ i j, V.σ i = V.σ j) (hβ : ∀ i j, V.P.β i = V.P.β j) (hpr : ∀ n, 0 < V.pr n)
    (hv : VoteEq V plain z a) (hat : ∀ n, VoteAt V z a n) {n : Nd}
    (hn : CompleteLoopVoteTree.Inner V n) (hlast : ∀ k, V.tr.par k = some n → LastAt V z a k)
    {G : Finset I} (hG : VotingPower.Decisive (V.rule.weights (xN V plain z a n)) V.rule.quota G)
    (hx : ∀ i ∈ G, xN V plain z a n i = 0) (hbt : baseN V z n ≤ topN V plain z n) :
    iN V plain z n = topN V plain z n ∧ ∀ k, V.tr.par k = some n →
      iN V plain z n = rnN V plain z n ∨ V.prod.D (kN V plain z k) ≤ cap V z k := by
  have hπ : ∀ j n, 0 < V.P.β j ^ V.tr.rank n * V.pr n := fun j n =>
    mul_pos (pow_pos (b.reg.β_pos j) _) (hpr n)
  have hKk : ∀ k, V.tr.par k = some n → kN V plain z k = z n 0 := fun k hk => by
    unfold kN; rw [hk]; rfl
  obtain ⟨k0, hk0⟩ := hn
  have hz0 : 0 < z n 0 := hKk k0 hk0 ▸ (hat k0).owned.1
  -- all next dates have the same returns and wages
  have hnums : ∀ k, V.tr.par k = some n → capI V plain z k / kN V plain z k
      = capI V plain z k0 / kN V plain z k0 ∧ wgN V plain z k = wgN V plain z k0 := fun k hk => by
    obtain ⟨-, -, i1, l1, -⟩ := hlast k hk
    obtain ⟨-, -, i2, l2, -⟩ := hlast k0 hk0
    have e1 : cap V z k = cap V z k0 := by
      rw [(hat n).capacity.2.2 k hk, (hat n).capacity.2.2 k0 hk0]
    have e2 : kN V plain z k = kN V plain z k0 := by rw [hKk k hk, hKk k0 hk0]
    unfold capI wgN rnN yN
    rw [i1, i2, l1, l2, e1, e2]
    simp
  have hR : 0 < capI V plain z k0 / kN V plain z k0 := by
    refine div_pos ?_ (hat k0).owned.1
    have h1 := mul_pos (hat k0).covers.1 (b.mreg.Y_pos (hat k0).room (hat k0).owned.1)
    have h2 := (hat k0).capacity.2.1
    have h3 := mul_nonneg (sub_nonneg.2 b.reg.δ_le_one) (hat k0).owned.1.le
    unfold capI yN; linarith
  have hr : 0 ≤ capI V plain z n / kN V plain z n := by
    refine div_nonneg ?_ (hat n).owned.1.le
    have h1 := mul_pos (hat n).covers.1 (b.mreg.Y_pos (hat n).room (hat n).owned.1)
    have h2 := (hat n).capacity.2.1
    have h3 := mul_nonneg (sub_nonneg.2 b.reg.δ_le_one) (hat n).owned.1.le
    unfold capI yN; linarith
  have hsave : ∀ i ∈ G, a i n ≤ V.ℓ i * z n 0 := fun i hi => by
    rcases ((hat n).saving i).1.eq_or_lt with h0 | h0
    · rw [← h0]; exact mul_nonneg (hℓ i).le hz0.le
    have hin : ain (frame V fun j => crraUtility (V.σ j)) i (a i) n = 0 :=
      (div_eq_zero_iff.1 (hx i hi)).resolve_right (hat n).owned.1.ne'
    have hall : ∀ j, a i n * V.ℓ j ≤ a j n * V.ℓ i := fun j =>
      save_by_labour (s := V.σ i) (W0 := wgN V plain z n) (W := wgN V plain z k0)
        (E := frame V fun j => crraUtility (V.σ j)) (b := a) (ℓ := V.ℓ)
        (one_pos.trans (b.σ_gt_one i)) (b.σ_gt_one i).ne' (hπ i)
        (by funext m; show V.P.β j ^ _ * _ = V.P.β i ^ _ * _; rw [hβ j i]) hR b.reg.δ_le_one
        (hv.best i) (by have := hv.best j; rwa [hσ j i] at this) hr hin
        (by
          show 0 ≤ (match V.tr.par n with
            | none => V.x0 j * V.P.K0
            | some m => a j m)
          rcases V.tr.par n with _ | m
          · exact mul_nonneg (b.x0_nonneg j) b.reg.K0_pos.le
          · exact ((hat m).saving j).1)
        ⟨rfl, rfl⟩
        (fun k hk => ⟨(hnums k hk).1, congrArg (V.ℓ i * ·) (hnums k hk).2,
          congrArg (V.ℓ j * ·) (hnums k hk).2, (hlast k hk).1 i, (hlast k hk).1 j⟩)
        ⟨hℓ i, hℓ j⟩ h0
    have := sum_le_sum fun j (_ : j ∈ univ) => hall j
    rw [← mul_sum, b.ℓ_sum, mul_one, ← sum_mul, ← hv.clear n] at this
    linarith
  have hmain := invest_all b.mreg b.bc_pos b.σ_gt_one hπ hv hat ⟨k0, hk0⟩ hG
    (fun i hi => ⟨⟨hx i hi, fun k hk => by
      have e : xN V plain z a k i = a i n / z n 0 := by
        unfold xN ain
        rw [hKk k hk]
        have : (frame V fun j => crraUtility (V.σ j)).tr.par k = some n := hk
        rw [this]
      rw [e, (hlast k hk).2.2.2.1, mul_zero, mul_zero, add_zero, sub_zero, ← hω]
      exact ⟨div_nonneg ((hat n).saving i).1 hz0.le, mul_le_mul_of_nonneg_right
        ((div_le_iff₀ hz0).2 (hsave i hi)) b.mreg.ω_pos.le⟩⟩, hℓ i⟩) hbt
  refine ⟨hmain, fun k hk => ?_⟩
  rw [hmain, (hat n).capacity.2.2 k hk, hmain, hKk k hk]
  rcases min_choice (rnN V plain z n)
    (V.bc * max 0 (V.prod.D (z n 0) - (1 - V.dc) * cap V z n)) with h | h
  · exact .inl h
  · refine .inr ?_
    have e : topN V plain z n = V.bc * max 0 (V.prod.D (z n 0) - (1 - V.dc) * cap V z n) := h
    rw [e, mul_div_cancel_left₀ _ b.bc_pos.ne']
    linarith [le_max_right 0 (V.prod.D (z n 0) - (1 - V.dc) * cap V z n)]

/-- **NEGATIVE: with votes by claims these workers never decide.** Drop the rule that
gives them votes. When votes go by claims, a coalition that brings no claims in
is not decisive, whatever its size. -/
theorem claims_rule_NEGATIVE (hr : V.rule = VotingRulesOnMenu.majorityRule) {n : Nd}
    (h : VoteAt V z a n) {G : Finset I} (hx : ∀ i ∈ G, xN V plain z a n i = 0) :
    ¬ VotingPower.Decisive (V.rule.weights (xN V plain z a n)) V.rule.quota G := by
  have h1 : ∑ j, xN V plain z a n j = 1 := by
    unfold xN; rw [← sum_div, h.owned.2, div_self h.owned.1.ne']
  rw [hr]
  unfold VotingPower.Decisive VotingPower.weight
  show ¬ 1 / 2 * ∑ i, xN V plain z a n i < ∑ i ∈ G, xN V plain z a n i
  rw [h1, sum_eq_zero hx]
  norm_num

/-! ## Witness at yearly numbers -/

section Witness

open CompleteLoopVoteTreeWitness CompleteLoopRepairTree CompleteLoopRepairRisk
  CompleteLoopRepairReserve CompleteLoopRepairLedger CompleteLoopRepairSurge
  InstitutionalAccessControl DatedJointExistence
open CompleteLoopTreeRangeWitness (scarceP scarceP_regular)
open CompleteLoopCapitalRange (ordP)
open CompleteLoopRepairEquilibrium (year_num)

/-- **One vote for each person.** Household `i` stands for the part `h i` of all
people. Claims give no votes. -/
noncomputable def headRule (h : I → ℝ) (h0 : ∀ i, 0 ≤ h i) : VotingRulesOnMenu.VotingRule I where
  weights := fun _ => h
  quota := 1 / 2
  weights_nonneg := fun _ _ => h0

/-- The yearly economy with one vote for each person. The first household owns all
claims and is one person in four. The second has none and is the other three.
Both have patience `0.96`. -/
noncomputable def yearH : VData (Fin 2) (Fin 1) (Fin 1) :=
  { yearD with
    P := { scarceP with β := fun _ => 24 / 25 }
    rule := headRule ![1 / 4, 3 / 4] fun i => by fin_cases i <;> norm_num }

theorem yearH_base : VoteBase yearH (1 / 50) :=
  { yearD_base with
    reg := { scarceP_regular with β_pos := fun _ => by norm_num [yearH] }
    β_lt_one := fun _ => by norm_num [yearH]
    quota := le_rfl
    weights_cont := fun _ => continuous_const }

/-- **Witness (PROVED).** With one vote for each person, the people without claims
decide at the first of two dates. Compute earns a rent there, and the whole
useful investment is made: all of the rent, or as much as ends the scarcity. -/
theorem invest_witness [Fintype (RHist pP 1)] [DecidableEq (RHist pP 1)] : ∃ c z a,
    ReserveVotes eP gP canonicalInstitutionalState pP 1 100 yearH (1 / 15000) c z a ∧
    ∀ n k, (reachTree pP 1).par n = none → (reachTree pP 1).par k = some n →
      let V := reserveV eP gP canonicalInstitutionalState pP 1 100 yearH (1 / 15000) c
      0 < rnN V plain z n ∧ iN V plain z n = topN V plain z n ∧
        (iN V plain z n = rnN V plain z n ∨ V.prod.D (kN V plain z k) ≤ cap V z k) := by
  have hv := canonical_institutional_viability
  have hb : canonicalInstitutionalState.budget ≤ adminCost canonicalInstitutionalState + 100 :=
    canonical_tight.1.trans (Nat.le_add_right _ _)
  have hP0 : ∀ h s, 0 ≤ pP h s := fun h s => (pP_law.1 h s).le
  obtain ⟨m0, M, c, ch, h1, h2, h3, h4, h⟩ := votes_on_every_tree.{0} yearH_base 1
  set V := reserveV eP gP canonicalInstitutionalState pP 1 100 yearH (1 / 15000) c with hVd
  obtain ⟨hV, z, a, he, -, hr⟩ := h _ V rfl rfl (reserve_tree yearH_base (by norm_num) hv hb
    eP_passing hP0 pP_law.2 (by rw [canonical_tight.2]; norm_num))
  have hR := reserve_of_eq yearH_base.σ_gt_one yearH_base.reg.β_pos hv hb eP_passing hP0 pP_law.2
    hV he hr
  refine ⟨c, z, a, hR, fun n k hn hk => ?_⟩
  have hat := fun n => (hR.chain n).1
  have hK0 : kN V plain z n = 64 := by
    unfold kN; rw [show V.tr.par n = none from hn]; exact year_num.2
  have hC0 : cap V z n = capTot scarceP := by
    unfold cap; rw [show V.tr.par n = none from hn]; rfl
  have hrent : 0 < rnN V plain z n := by
    have := year_start.2.1
    unfold rnN; rw [hK0, hC0]; exact this
  have hx : ∀ i ∈ ({1} : Finset (Fin 2)), xN V plain z a n i = 0 := fun i hi => by
    rw [mem_singleton.1 hi, root_share (V := V) hn (by
      show yearD.P.K0 ≠ 0; rw [show yearD.P.K0 = 64 from year_num.2]; norm_num)]
    rfl
  have hG : VotingPower.Decisive (V.rule.weights (xN V plain z a n)) V.rule.quota {1} := by
    unfold VotingPower.Decisive VotingPower.weight
    show 1 / 2 * ∑ i, (![1 / 4, 3 / 4] : Fin 2 → ℝ) i < ∑ i ∈ {1}, (![1 / 4, 3 / 4] : Fin 2 → ℝ) i
    rw [Fin.sum_univ_two, sum_singleton]; norm_num
  have hlast : ∀ k, V.tr.par k = some n → LastAt V z a k := fun k hk => by
    rcases hR.last k with ⟨q, hq⟩ | hl
    · have r1 := (reachTree pP 1).rank_par q k hq
      have r2 := (reachTree pP 1).rank_par k n hk
      have r3 : (reachTree pP 1).rank q < 1 + 1 := q.1.1.2
      omega
    · exact hl
  obtain ⟨MM, hz⟩ := in_box hV ((voteEq_hold_iff hr).1.2 he)
  have hbt : baseN V z n ≤ topN V plain z n := by
    rw [← topN_plain hr ⟨k, hk⟩]; exact base_le_top hV hz n
  obtain ⟨g1, g2⟩ := invest_before_last (V := V) yearH_base rfl
    (fun j => by show (0 : ℝ) < 1 / 2; norm_num) (fun _ _ => rfl)
    (fun _ _ => rfl)
    hV.pr_pos he hat ⟨k, hk⟩ hlast hG hx hbt
  exact ⟨hrent, g1, g2 k hk⟩

end Witness

end CompleteLoopVoteInvest

#print axioms CompleteLoopVoteInvest.more_compute
#print axioms CompleteLoopVoteInvest.invest_all
#print axioms CompleteLoopVoteInvest.dir_update
#print axioms CompleteLoopVoteInvest.save_by_labour
#print axioms CompleteLoopVoteInvest.invest_before_last
#print axioms CompleteLoopVoteInvest.claims_rule_NEGATIVE
#print axioms CompleteLoopVoteInvest.yearH_base
#print axioms CompleteLoopVoteInvest.invest_witness
