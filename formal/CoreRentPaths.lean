/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopOutcomes

/-!
# What the rent of compute does to capital when new compute gets dear

One owner saves. Compute earns a rent, and doesn't wear out. A unit of new compute costs `u`, and `u` grows. Then what the rent buys goes to nothing, and what
the owner pays does not. This file is about paths of numbers. It names no household and no vote. `CoreTwoAnswersForever` uses it.

## PROVED

- `two_seconds`, the main result: as `u` grows and the claims of others at the start go to zero, capital at the second date tends to one number where the
  first rent is paid out, and to another where it is spent on compute. The second number is strictly lower. Compute is short at both, since neither is below the
  capital at the start. No size is given for the gap.
- `Path.stays`: in the limit capital never falls below its start, if the owner wants to save there (`1 < β (α Y / K + d)` at the start). If it fell, what the owner eats
  would grow by a fixed part at every later date, and capital would fall for ever. But what the owner eats is bounded. The rent may be paid out in part where
  demand is just met. Where next capital is no more than that, compute earns no rent there, so nothing is added to what the owner has.
- `no_less`, `one_second`, `more_kept`: two paths with the same first rent have the same capital at the second date, and the one that is paid more has more. A gap in what is
  eaten feeds itself, as in `CoreOneWhenUnlike.one_path`.
- `limit_path`: the paths have a limit, date by date, and in it compute stays at its first level.

## Limits

- The limit is taken date by date. Nothing is said about all dates at once.
- `two_seconds` asks that such paths exist for every large `u`. `CoreTwoAnswersForever` gives them from the core.
- What claims return has to fall with capital (`Falls`).
-/

namespace CoreRentPaths

open Filter Topology
open CompleteLoopVoteMarket CompleteLoopOutcomes

/-- What a claim returns: capital's share, the rent that is paid out, and what wear leaves. -/
noncomputable def ret (m : Mkt) (d C g K : ℝ) : ℝ := (m.α * m.Y C K + g) / K + d

/-- The numbers that the paths share. `w` is the owner's part of output from work, and `d` is the part of capital that wear leaves. -/
structure Nums (m : Mkt) (β σ w d C0 lo hi fl top : ℝ) : Prop where
  reg : MktReg m
  C0_pos : 0 < C0
  β_pos : 0 < β
  σ_pos : 0 < σ
  w_nonneg : 0 ≤ w
  d_nonneg : 0 ≤ d
  lo_pos : 0 < lo
  fl_pos : 0 < fl

/-- **A path of an owner with constant compute.** `K` is capital, `c` is what the owner eats and `g` is the rent of compute that is paid out. From the
second date on no rent is paid out where compute is short at the next date: all of it is spent on compute that is too dear to matter. -/
structure Path (m : Mkt) (β σ w d C0 lo hi fl top : ℝ) (K c g : ℕ → ℝ) : Prop where
  band : ∀ t, lo ≤ K t ∧ K t ≤ hi
  eat : ∀ t, fl ≤ c t ∧ c t ≤ top
  goods : ∀ t, K (t + 1) + c t = m.α * m.Y C0 (K t) + g t + d * K t + w * m.Y C0 (K t)
  euler : ∀ t, c t ^ (-σ) = β * ret m d C0 (g (t + 1)) (K (t + 1)) * c (t + 1) ^ (-σ)
  paid : ∀ t, 0 ≤ g t ∧ g t ≤ m.rn C0 (K t)
  spent : ∀ t, 1 ≤ t → C0 < m.D (K (t + 1)) → g t = 0

section Abstract

variable {m : Mkt} {β σ w d C0 lo hi fl top : ℝ} (N : Nums m β σ w d C0 lo hi fl top) {K c g K' c' g' : ℕ → ℝ}
include N

theorem Path.K_pos (P : Path m β σ w d C0 lo hi fl top K c g) (t : ℕ) : 0 < K t := N.lo_pos.trans_le (P.band t).1

theorem Path.c_pos (P : Path m β σ w d C0 lo hi fl top K c g) (t : ℕ) : 0 < c t := N.fl_pos.trans_le (P.eat t).1

theorem Path.u_pos (P : Path m β σ w d C0 lo hi fl top K c g) (t : ℕ) : 0 < c t ^ (-σ) := Real.rpow_pos_of_pos (P.c_pos N t) _

/-- Less capital than at the start returns more than capital's share did there. -/
theorem Path.ret_ge (P : Path m β σ w d C0 lo hi fl top K c g) {k : ℝ} {t : ℕ} (h : K t ≤ k) :
    m.α * m.Y C0 k / k + d ≤ ret m d C0 (g t) (K t) := by
  have h1 := mul_le_mul_of_nonneg_left (N.reg.Y_div_anti N.C0_pos (P.K_pos N t) h) N.reg.α_pos.le
  have h2 := div_nonneg (P.paid t).1 (P.K_pos N t).le
  unfold ret
  rw [add_div, mul_div_assoc, mul_div_assoc]
  linarith

/-- **Capital never falls below its start (PROVED)**, if the owner wants to save there. Otherwise
what the owner eats would grow by a fixed part at every later date, and it is bounded. -/
theorem Path.stays (P : Path m β σ w d C0 lo hi fl top K c g) (hq : 1 < β * (m.α * m.Y C0 (K 0) / K 0 + d)) (t : ℕ) : K 0 ≤ K t := by
  by_contra hno
  classical
  have hex : ∃ t, K t < K 0 := ⟨t, not_le.1 hno⟩
  obtain ⟨s, hs1⟩ : ∃ s, Nat.find hex = s + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
    have := Nat.find_spec hex; rw [h] at this; exact lt_irrefl _ this
  have h1 : K (s + 1) < K 0 := hs1 ▸ Nat.find_spec hex
  have h2 : K 0 ≤ K s := not_lt.1 (Nat.find_min hex (by omega))
  set q := β * (m.α * m.Y C0 (K 0) / K 0 + d) with hqd
  have hq0 : 0 < q := by linarith
  -- what one more unit is worth falls by the part `q` where capital is below the start
  have hu : ∀ i, K (i + 1) < K 0 → q * c (i + 1) ^ (-σ) ≤ c i ^ (-σ) := fun i hi => by
    rw [P.euler i]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (P.ret_ge N hi.le) N.β_pos.le) (P.u_pos N _).le
  have step : ∀ i, K (i + 1) < K 0 → K (i + 1) ≤ K i → K (i + 2) ≤ K (i + 1) := fun i hi hle => by
    by_contra hlt
    push Not at hlt
    have e1 : c i < c (i + 1) := by
      by_contra hc
      push Not at hc
      have := Real.rpow_le_rpow_of_nonpos (P.c_pos N _) hc (by linarith [N.σ_pos] : -σ ≤ 0)
      have h3 := hu i hi
      have h4 := mul_lt_mul_of_pos_right hq (P.u_pos N (i + 1))
      linarith
    have e2 : g (i + 1) = 0 := by
      by_cases h : C0 < m.D (K (i + 1))
      · exact P.spent (i + 1) (by omega) (h.trans_le (N.reg.D_mono (P.K_pos N _) hlt.le))
      · have h3 := (N.reg.rn_pos_iff N.C0_pos (P.K_pos N (i + 1))).not.2 h
        exact le_antisymm ((P.paid _).2.trans (not_lt.1 h3)) (P.paid _).1
    have e3 := P.goods i
    have e4 := P.goods (i + 1)
    rw [e2] at e4
    have e5 : m.Y C0 (K (i + 1)) ≤ m.Y C0 (K i) := N.reg.Y_mono N.C0_pos le_rfl (P.K_pos N _) hle
    have e6 := mul_le_mul_of_nonneg_left e5 N.reg.α_pos.le
    have e7 := mul_le_mul_of_nonneg_left e5 N.w_nonneg
    have e8 := mul_le_mul_of_nonneg_left hle N.d_nonneg
    have e9 := (P.paid i).1
    linarith
  have down : ∀ i, K (s + i + 1) < K 0 ∧ K (s + i + 1) ≤ K (s + i) := fun i => by
    induction i with
    | zero => exact ⟨h1, h1.le.trans h2⟩
    | succ i ih => exact ⟨(step _ ih.1 ih.2).trans_lt ih.1, step _ ih.1 ih.2⟩
  have geo : ∀ i, q ^ i * c (s + i) ^ (-σ) ≤ c s ^ (-σ) := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      have := mul_le_mul_of_nonneg_left (hu _ (down i).1) (pow_pos hq0 i).le
      calc _ = q ^ i * (q * c (s + i + 1) ^ (-σ)) := by rw [pow_succ]; ring_nf
        _ ≤ _ := this.trans ih
  have htop : 0 < top := (P.c_pos N 0).trans_le (P.eat 0).2
  have hv := Real.rpow_pos_of_pos htop (-σ)
  obtain ⟨i, hi⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hq).eventually_gt_atTop (c s ^ (-σ) / top ^ (-σ))).exists
  rw [div_lt_iff₀ hv] at hi
  have := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (P.c_pos N (s + i)) (P.eat (s + i)).2
    (by linarith [N.σ_pos] : -σ ≤ 0)) (pow_pos hq0 i).le
  linarith [geo i]

/-- From the second date on no rent is paid out. -/
theorem Path.no_rent (P : Path m β σ w d C0 lo hi fl top K c g) (hs : C0 < m.D (K 0))
    (hq : 1 < β * (m.α * m.Y C0 (K 0) / K 0 + d)) {t : ℕ} (ht : 1 ≤ t) : g t = 0 :=
  P.spent t ht (hs.trans_le (N.reg.D_mono (P.K_pos N 0) (P.stays N hq _)))

/-- More capital returns less, by at least a fixed part for a fixed gap. -/
theorem ret_part {e : ℝ} (he : 0 < e) (hF : Falls m e) (hlh : lo ≤ hi) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ k k', lo ≤ k → k + δ ≤ k' → k' ≤ hi → (1 + η) * ret m d C0 0 k' ≤ ret m d C0 0 k := by
  have hhi : 0 < hi := N.lo_pos.trans_le hlh
  have hY := N.reg.Y_pos N.C0_pos hhi
  have hYl := N.reg.Y_pos N.C0_pos N.lo_pos
  set R := m.α * m.Y C0 lo / lo + d with hR
  have hR0 : 0 < R := add_pos_of_pos_of_nonneg (div_pos (mul_pos N.reg.α_pos hYl) N.lo_pos) N.d_nonneg
  set b := m.α * m.Y C0 hi / hi * (e * (δ / hi)) with hb
  have hb0 : 0 < b := mul_pos (div_pos (mul_pos N.reg.α_pos hY) hhi) (mul_pos he (div_pos hδ hhi))
  refine ⟨b / R, div_pos hb0 hR0, fun k k' h1 h2 h3 => ?_⟩
  have hk : 0 < k := N.lo_pos.trans_le h1
  have hkk : k ≤ k' := by linarith
  have hk' : 0 < k' := hk.trans_le hkk
  have g1 := hF C0 k k' N.C0_pos hk hkk
  have g2 := N.reg.Y_div_anti N.C0_pos hk (hkk.trans h3)
  have g3 : δ / hi ≤ 1 - k / k' := by
    rw [show 1 - k / k' = (k' - k) / k' by field_simp]
    exact div_le_div₀ (by linarith) (by linarith) hk' h3
  have g4 : m.Y C0 k' / k' + m.Y C0 hi / hi * (e * (δ / hi)) ≤ m.Y C0 k / k := by
    have h4 : 0 ≤ e * (δ / hi) := (mul_pos he (div_pos hδ hhi)).le
    have h5 := mul_le_mul g2 (mul_le_mul_of_nonneg_left g3 he.le) h4 (div_pos (N.reg.Y_pos N.C0_pos hk) hk).le
    linarith
  have g5 := mul_le_mul_of_nonneg_left g4 N.reg.α_pos.le
  have g6 : ret m d C0 0 k' + b ≤ ret m d C0 0 k := by
    unfold ret; rw [add_zero, add_zero, hb, mul_div_assoc, mul_div_assoc, mul_div_assoc]; linarith
  have g7 : ret m d C0 0 k' ≤ R := by
    have := mul_le_mul_of_nonneg_left (N.reg.Y_div_anti N.C0_pos N.lo_pos (h1.trans hkk)) N.reg.α_pos.le
    unfold ret; rw [add_zero, hR, mul_div_assoc, mul_div_assoc]; linarith
  have g8 := mul_le_mul_of_nonneg_left g7 (div_pos hb0 hR0).le
  rw [div_mul_cancel₀ _ hR0.ne'] at g8
  linarith

/-- **Who holds no less cannot eat less (PROVED).** From the date `s` on the two paths are paid the same rent, and none after `s`. -/
theorem no_less {e : ℝ} (he : 0 < e) (hF : Falls m e) (P : Path m β σ w d C0 lo hi fl top K c g)
    (P' : Path m β σ w d C0 lo hi fl top K' c' g') {s : ℕ} (hg : g s = g' s) (hz : ∀ t, s < t → g t = 0 ∧ g' t = 0)
    (hK : K' s ≤ K s) : c' s ≤ c s := by
  by_contra hlt
  push Not at hlt
  have hlh : lo ≤ hi := (P.band 0).1.trans (P.band 0).2
  have hσ : -σ < 0 := by linarith [N.σ_pos]
  -- the first gap in what a unit is worth
  set q := c s ^ (-σ) / c' s ^ (-σ) with hqd
  have hu' := P'.u_pos N
  have hu := P.u_pos N
  have hq : 1 < q := (one_lt_div (hu' s)).2 (Real.rpow_lt_rpow_of_neg (P.c_pos N s) hlt hσ)
  have hq0 : 0 < q := by linarith
  set b := q ^ (-σ⁻¹) with hbd
  have hb0 : 0 < b := Real.rpow_pos_of_pos hq0 _
  have hb1 : b < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (by have := inv_pos.2 N.σ_pos; linarith)
  have hbq : b ^ (-σ) = q := by
    rw [hbd, ← Real.rpow_mul hq0.le, show -σ⁻¹ * -σ = 1 by have := N.σ_pos.ne'; field_simp, Real.rpow_one]
  have eats : ∀ t, q * c' t ^ (-σ) ≤ c t ^ (-σ) → c t + (1 - b) * fl ≤ c' t := fun t h => by
    have h1 : c t ≤ b * c' t := by
      by_contra h2
      push Not at h2
      have h3 := Real.rpow_lt_rpow_of_neg (mul_pos hb0 (P'.c_pos N t)) h2 hσ
      rw [Real.mul_rpow hb0.le (P'.c_pos N t).le, hbq] at h3
      linarith
    have := mul_le_mul_of_nonneg_left (P'.eat t).1 (by linarith : 0 ≤ 1 - b)
    linarith
  have hδ : 0 < (1 - b) * fl := mul_pos (by linarith) N.fl_pos
  obtain ⟨η, hη, hη'⟩ := ret_part (d := d) N he hF hlh hδ
  have hR : ∀ {t}, 0 < ret m d C0 0 (K t) := fun {t} => by
    unfold ret; rw [add_zero]
    exact add_pos_of_pos_of_nonneg (div_pos (mul_pos N.reg.α_pos (N.reg.Y_pos N.C0_pos (P.K_pos N t))) (P.K_pos N t)) N.d_nonneg
  have key : ∀ i, K' (s + i) ≤ K (s + i) ∧ q * (1 + η) ^ i * c' (s + i) ^ (-σ) ≤ c (s + i) ^ (-σ) := fun i => by
    induction i with
    | zero => exact ⟨hK, by rw [pow_zero, mul_one, add_zero, hqd, div_mul_cancel₀ _ (hu' s).ne']⟩
    | succ i ih =>
      have h1 : (1 : ℝ) ≤ (1 + η) ^ i := one_le_pow₀ (by linarith)
      have h2 : q * c' (s + i) ^ (-σ) ≤ c (s + i) ^ (-σ) :=
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hq0.le h1) (hu' _).le).trans ih.2
      have h3 := eats _ h2
      have h4 : g (s + i) = g' (s + i) := by
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · exact hg
        · rw [(hz _ (by omega)).1, (hz _ (by omega)).2]
      have h5 := P.goods (s + i)
      have h6 := P'.goods (s + i)
      have h7 := N.reg.Y_mono N.C0_pos le_rfl (P'.K_pos N _) ih.1
      have h8 := mul_le_mul_of_nonneg_left h7 N.reg.α_pos.le
      have h9 := mul_le_mul_of_nonneg_left h7 N.w_nonneg
      have h10 := mul_le_mul_of_nonneg_left ih.1 N.d_nonneg
      have h11 : K' (s + i + 1) + (1 - b) * fl ≤ K (s + i + 1) := by linarith
      refine ⟨by show K' (s + i + 1) ≤ K (s + i + 1); linarith, ?_⟩
      show q * (1 + η) ^ (i + 1) * c' (s + i + 1) ^ (-σ) ≤ c (s + i + 1) ^ (-σ)
      have h12 := hη' _ _ (P'.band _).1 h11 (P.band _).2
      have h13 := ih.2
      rw [P.euler, P'.euler, (hz (s + i + 1) (by omega)).1, (hz (s + i + 1) (by omega)).2] at h13
      have hR0 := hR (t := s + i + 1)
      refine le_of_mul_le_mul_left ?_ (mul_pos N.β_pos hR0)
      refine le_trans ?_ h13
      have h14 := mul_le_mul_of_nonneg_left h12 (mul_nonneg (mul_nonneg (mul_nonneg hq0.le (pow_nonneg (by linarith : 0 ≤ 1 + η) i))
        N.β_pos.le) (hu' (s + i + 1)).le)
      rw [pow_succ]
      linarith
  have htop : 0 < top := (P.c_pos N 0).trans_le (P.eat 0).2
  have hv := Real.rpow_pos_of_pos htop (-σ)
  obtain ⟨i, hi⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by linarith : 1 < 1 + η)).eventually_gt_atTop (fl ^ (-σ) / top ^ (-σ))).exists
  rw [div_lt_iff₀ hv] at hi
  have h1 := Real.rpow_le_rpow_of_nonpos (P'.c_pos N (s + i)) (P'.eat (s + i)).2 hσ.le
  have h2 := Real.rpow_le_rpow_of_nonpos N.fl_pos (P.eat (s + i)).1 hσ.le
  have h3 := (key i).2
  have h4 : (1 + η) ^ i * top ^ (-σ) ≤ q * (1 + η) ^ i * c' (s + i) ^ (-σ) := by
    have h5 := pow_pos (by linarith : 0 < 1 + η) i
    have h6 := mul_le_mul_of_nonneg_left h1 h5.le
    have h7 := mul_nonneg h5.le (hu' (s + i)).le
    have h8 := mul_le_mul_of_nonneg_right hq.le h7
    linarith
  linarith

/-- **One path for each rent paid at the first date (PROVED).** -/
theorem one_second {e : ℝ} (he : 0 < e) (hF : Falls m e) (P : Path m β σ w d C0 lo hi fl top K c g)
    (P' : Path m β σ w d C0 lo hi fl top K' c' g') (hK : K 0 = K' 0) (hs : C0 < m.D (K 0))
    (hq : 1 < β * (m.α * m.Y C0 (K 0) / K 0 + d)) (hg : g 0 = g' 0) : K 1 = K' 1 := by
  have z : ∀ t, 0 < t → g t = 0 ∧ g' t = 0 := fun t ht =>
    ⟨P.no_rent N hs hq ht, P'.no_rent N (hK ▸ hs) (hK ▸ hq) ht⟩
  have h1 := le_antisymm (no_less N he hF P' P hg.symm (fun t h => (z t h).symm) hK.le) (no_less N he hF P P' hg z hK.ge)
  have h2 := P.goods 0
  have h3 := P'.goods 0
  rw [← hK, ← hg, ← h1] at h3
  simp only [zero_add] at h2 h3
  linarith

/-- **Where the first rent is kept, more capital is carried on (PROVED).** -/
theorem more_kept {e : ℝ} (he : 0 < e) (hF : Falls m e) (P : Path m β σ w d C0 lo hi fl top K c g)
    (P' : Path m β σ w d C0 lo hi fl top K' c' g') (hK : K 0 = K' 0) (hs : C0 < m.D (K 0))
    (hq : 1 < β * (m.α * m.Y C0 (K 0) / K 0 + d)) (hg : g' 0 < g 0) : K' 1 < K 1 := by
  have z : ∀ t, 0 < t → g t = 0 ∧ g' t = 0 := fun t ht =>
    ⟨P.no_rent N hs hq ht, P'.no_rent N (hK ▸ hs) (hK ▸ hq) ht⟩
  by_contra hlt
  push Not at hlt
  have z1 := z 1 one_pos
  have h1 := no_less N he hF P' P (s := 1) (z1.2.trans z1.1.symm) (fun t h => (z t (by omega)).symm) hlt
  have h2 := Real.rpow_le_rpow_of_nonpos (P.c_pos N 1) h1 (by linarith [N.σ_pos] : -σ ≤ 0)
  have h3 : ret m d C0 0 (K' 1) ≤ ret m d C0 0 (K 1) := by
    unfold ret; rw [add_zero, add_zero, mul_div_assoc, mul_div_assoc]
    have := mul_le_mul_of_nonneg_left (N.reg.Y_div_anti N.C0_pos (P.K_pos N 1) hlt) N.reg.α_pos.le
    linarith
  have h0 : 0 ≤ ret m d C0 0 (K 1) := by
    have := P.K_pos N 1
    unfold ret; rw [add_zero]
    exact add_nonneg (div_nonneg (mul_pos N.reg.α_pos (N.reg.Y_pos N.C0_pos this)).le this.le) N.d_nonneg
  have h4 : c' 0 ^ (-σ) ≤ c 0 ^ (-σ) := by
    rw [P.euler 0, P'.euler 0]
    simp only [zero_add]
    rw [z1.1, z1.2]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h3 N.β_pos.le) h2 (P'.u_pos N 1).le (mul_nonneg N.β_pos.le h0)
  have h5 : c 0 ≤ c' 0 := by
    by_contra h6
    push Not at h6
    have := Real.rpow_lt_rpow_of_neg (P'.c_pos N 0) h6 (by linarith [N.σ_pos] : -σ < 0)
    linarith
  have h6 := P.goods 0
  have h7 := P'.goods 0
  rw [← hK] at h7
  simp only [zero_add] at h6 h7
  linarith

end Abstract

/-! ## Economies in which compute gets dearer -/

/-- **An owner's path in an economy where a unit of new compute costs `u`.** `C` is compute, which may grow, and `s` is the part of the first claims that
others hold. They get at most `s B` at the first date. What the rent does not pay out is spent on compute, up to what the next date asks for. -/
structure Near (m : Mkt) (β σ w d C0 K0 lo hi fl top B u s : ℝ) (K c g C : ℕ → ℝ) : Prop where
  start : K 0 = K0 ∧ C 0 = C0
  band : ∀ t, lo ≤ K t ∧ K t ≤ hi
  eat : ∀ t, fl ≤ c t ∧ c t ≤ top
  goods : ∀ t, |K (t + 1) + c t - (m.α * m.Y (C t) (K t) + g t + d * K t + w * m.Y (C t) (K t))| ≤ s * B
  euler : ∀ t, c t ^ (-σ) = β * ret m d (C (t + 1)) (g (t + 1)) (K (t + 1)) * c (t + 1) ^ (-σ)
  paid : ∀ t, 0 ≤ g t ∧ g t ≤ m.rn (C t) (K t)
  grows : ∀ t, C t ≤ C (t + 1) ∧ C (t + 1) ≤ C t + B / u
  spent : ∀ t, 1 ≤ t → m.rn (C t) (K t) ≤ u * (m.D (K (t + 1)) - C t) → g t = 0

section Limit

variable {m : Mkt} {β σ w d C0 K0 lo hi fl top B : ℝ} (N : Nums m β σ w d C0 lo hi fl top)
include N

/-- **A path in the limit (PROVED).** As compute gets dearer and the others' claims smaller, some of the paths settle, date by date, on a path with constant
compute. -/
theorem limit_path {u s : ℕ → ℝ} (hu : Tendsto u atTop atTop) (hs : Tendsto s atTop (𝓝 0)) {K c g C : ℕ → ℕ → ℝ}
    (P : ∀ k, Near m β σ w d C0 K0 lo hi fl top B (u k) (s k) (K k) (c k) (g k) (C k)) :
    ∃ (φ : ℕ → ℕ) (K' c' g' : ℕ → ℝ), StrictMono φ ∧ Path m β σ w d C0 lo hi fl top K' c' g' ∧ K' 0 = K0 ∧
      (∀ t, Tendsto (fun i => K (φ i) t) atTop (𝓝 (K' t))) ∧ ∀ t, Tendsto (fun i => g (φ i) t) atTop (𝓝 (g' t)) := by
  have hlh : lo ≤ hi := ((P 0).band 0).1.trans ((P 0).band 0).2
  have hhi : 0 < hi := N.lo_pos.trans_le hlh
  have hKp : ∀ k t, 0 < K k t := fun k t => N.lo_pos.trans_le ((P k).band t).1
  have hC0 : ∀ k t, C0 ≤ C k t := fun k t => by
    induction t with
    | zero => exact (P k).start.2.ge
    | succ t ih => exact ih.trans ((P k).grows t).1
  have hCp : ∀ k t, 0 < C k t := fun k t => N.C0_pos.trans_le (hC0 k t)
  have hCu : ∀ k t, C k t ≤ C0 + t * (B / u k) := fun k t => by
    induction t with
    | zero => rw [(P k).start.2]; simp
    | succ t ih => push_cast; linarith [((P k).grows t).2]
  have hBu : Tendsto (fun k => B / u k) atTop (𝓝 0) := hu.const_div_atTop B
  have hC : ∀ t, Tendsto (fun k => C k t) atTop (𝓝 C0) := fun t => by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun k => hC0 k t) fun k => hCu k t
    simpa using (hBu.const_mul (t : ℝ)).const_add C0
  set G := m.γ * m.top hi with hG
  have hg : ∀ k t, m.rn (C k t) (K k t) ≤ G := fun k t => (rn_le N.reg (hCp k t) (hKp k t)).trans
    (mul_le_mul_of_nonneg_left ((N.reg.Y_le_top (hCp k t) (hKp k t)).trans (N.reg.top_mono (hKp k t) ((P k).band t).2)) N.reg.γ_pos.le)
  have hcpt : IsCompact (Set.univ.pi fun _ : ℕ => Set.Icc lo hi ×ˢ (Set.Icc fl top ×ˢ Set.Icc 0 G)) :=
    isCompact_univ_pi fun _ => isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨x, hx, φ, hφ, hlim⟩ := hcpt.tendsto_subseq (x := fun k t => (K k t, c k t, g k t)) fun k t _ =>
    ⟨(P k).band t, (P k).eat t, ((P k).paid t).1, ((P k).paid t).2.trans (hg k t)⟩
  rw [tendsto_pi_nhds] at hlim
  have lK : ∀ t, Tendsto (fun i => K (φ i) t) atTop (𝓝 (x t).1) := fun t => (continuous_fst.tendsto _).comp (hlim t)
  have lc : ∀ t, Tendsto (fun i => c (φ i) t) atTop (𝓝 (x t).2.1) := fun t => (continuous_snd.fst.tendsto _).comp (hlim t)
  have lg : ∀ t, Tendsto (fun i => g (φ i) t) atTop (𝓝 (x t).2.2) := fun t => (continuous_snd.snd.tendsto _).comp (hlim t)
  have lC : ∀ t, Tendsto (fun i => C (φ i) t) atTop (𝓝 C0) := fun t => (hC t).comp hφ.tendsto_atTop
  have hb : ∀ t, lo ≤ (x t).1 ∧ (x t).1 ≤ hi := fun t => (hx t (Set.mem_univ t)).1
  have he : ∀ t, fl ≤ (x t).2.1 ∧ (x t).2.1 ≤ top := fun t => (hx t (Set.mem_univ t)).2.1
  have hxp : ∀ t, 0 < (x t).1 := fun t => N.lo_pos.trans_le (hb t).1
  have hcp : ∀ t, 0 < (x t).2.1 := fun t => N.fl_pos.trans_le (he t).1
  have two : ∀ {f : ℝ × ℝ → ℝ}, ContinuousOn f (Set.Ioi 0 ×ˢ Set.Ioi 0) → ∀ t,
      Tendsto (fun i => f (C (φ i) t, K (φ i) t)) atTop (𝓝 (f (C0, (x t).1))) := fun {f} hf t =>
    (hf.continuousAt ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds
      (show (C0, (x t).1) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) from ⟨N.C0_pos, hxp t⟩))).tendsto.comp ((lC t).prodMk_nhds (lK t))
  have lY := two N.reg.Y_cont
  have lrn := two (rn_cont N.reg)
  refine ⟨φ, fun t => (x t).1, fun t => (x t).2.1, fun t => (x t).2.2, hφ, ⟨hb, he, fun t => ?_, fun t => ?_, fun t => ?_, fun t ht hs1 => ?_⟩,
    tendsto_nhds_unique (lK 0) (by simp only [(P _).start.1]; exact tendsto_const_nhds), lK, lg⟩
  · have h1 := ((lK (t + 1)).add (lc t)).sub ((((lY t).const_mul m.α).add (lg t)).add ((lK t).const_mul d) |>.add ((lY t).const_mul w))
    have h2 : Tendsto (fun i => s (φ i) * B) atTop (𝓝 0) := by simpa using (hs.comp hφ.tendsto_atTop).mul_const B
    have h3 := squeeze_zero_norm (fun i => (Real.norm_eq_abs _).trans_le ((P (φ i)).goods t)) h2
    exact sub_eq_zero.1 (tendsto_nhds_unique h1 h3)
  · have h1 := (lc t).rpow_const (p := -σ) (Or.inl (hcp t).ne')
    have h2 := ((((((lY (t + 1)).const_mul m.α).add (lg (t + 1))).div (lK (t + 1)) (hxp _).ne').add_const d).const_mul β).mul
      ((lc (t + 1)).rpow_const (p := -σ) (Or.inl (hcp (t + 1)).ne'))
    exact tendsto_nhds_unique h1 (h2.congr fun i => ((P (φ i)).euler t).symm)
  · exact ⟨ge_of_tendsto' (lg t) fun i => ((P (φ i)).paid t).1, le_of_tendsto_of_tendsto' (lg t) (lrn t) fun i => ((P (φ i)).paid t).2⟩
  · have h1 := ((N.reg.D_cont.continuousAt (isOpen_Ioi.mem_nhds (hxp (t + 1)))).tendsto.comp (lK (t + 1))).sub (lC t)
    have h2 := (hu.comp hφ.tendsto_atTop).atTop_mul_pos (sub_pos.2 hs1) h1
    refine tendsto_nhds_unique (lg t) (tendsto_const_nhds.congr' ?_)
    filter_upwards [h2.eventually_ge_atTop G] with i hi'
    exact ((P (φ i)).spent t ht ((hg _ _).trans hi')).symm

/-- **Capital at the second date settles (PROVED).** `Q` is what is known of the first date: the cost of compute, capital at the second date and the rent
paid out. If in the limit it says that the rent paid out is `r`, then capital at the second date tends to one number. -/
theorem settles {e : ℝ} (he : 0 < e) (hF : Falls m e) (hs : C0 < m.D K0) (hq : 1 < β * (m.α * m.Y C0 K0 / K0 + d))
    {Q : ℝ → ℝ → ℝ → Prop} {r : ℝ}
    (hQ : ∀ (u k g : ℕ → ℝ) (k' g' : ℝ), Tendsto u atTop atTop → Tendsto k atTop (𝓝 k') → Tendsto g atTop (𝓝 g') → K0 ≤ k' →
      (∀ i, Q (u i) (k i) (g i)) → g' = r)
    (hex : ∀ U : ℝ, ∀ η > 0, ∃ u s K c g C, U ≤ u ∧ 0 ≤ s ∧ s ≤ η ∧ Near m β σ w d C0 K0 lo hi fl top B u s K c g C ∧ Q u (K 1) (g 0)) :
    ∃ K' c' g', Path m β σ w d C0 lo hi fl top K' c' g' ∧ K' 0 = K0 ∧ g' 0 = r ∧ ∀ ε > 0, ∃ U : ℝ, ∃ η > 0, ∀ u s K c g C, U ≤ u → 0 ≤ s →
      s ≤ η → Near m β σ w d C0 K0 lo hi fl top B u s K c g C → Q u (K 1) (g 0) → |K 1 - K' 1| < ε := by
  -- any run of such paths has one to settle on
  have run : ∀ (u s : ℕ → ℝ) (K c g C : ℕ → ℕ → ℝ), (∀ i : ℕ, (i : ℝ) ≤ u i) → (∀ i, 0 ≤ s i) → (∀ i : ℕ, s i ≤ 1 / ((i : ℝ) + 1)) →
      (∀ i, Near m β σ w d C0 K0 lo hi fl top B (u i) (s i) (K i) (c i) (g i) (C i)) → (∀ i, Q (u i) (K i 1) (g i 0)) →
      ∃ (φ : ℕ → ℕ) (K' c' g' : ℕ → ℝ), Path m β σ w d C0 lo hi fl top K' c' g' ∧ K' 0 = K0 ∧ g' 0 = r ∧
        Tendsto (fun i => K (φ i) 1) atTop (𝓝 (K' 1)) := fun u s K c g C h1 h2 h3 h4 h5 => by
    have hu : Tendsto u atTop atTop := tendsto_atTop_mono h1 tendsto_natCast_atTop_atTop
    obtain ⟨φ, K', c', g', hφ, hP, h0, lK, lg⟩ := limit_path N hu (squeeze_zero h2 h3 tendsto_one_div_add_atTop_nhds_zero_nat) h4
    exact ⟨φ, K', c', g', hP, h0, hQ _ _ _ _ _ (hu.comp hφ.tendsto_atTop) (lK 1) (lg 0) (h0 ▸ hP.stays N (h0.symm ▸ hq) 1) fun i => h5 (φ i), lK 1⟩
  choose u s K c g C h1 h2 h3 h4 h5 using fun i : ℕ => hex i (1 / ((i : ℝ) + 1)) (by positivity)
  obtain ⟨-, K', c', g', hP, h0, hr, -⟩ := run u s K c g C h1 h2 h3 h4 h5
  refine ⟨K', c', g', hP, h0, hr, fun ε hε => ?_⟩
  by_contra hno
  push Not at hno
  choose u s K c g C h1 h2 h3 h4 h5 h6 using fun i : ℕ => hno i (1 / ((i : ℝ) + 1)) (by positivity)
  obtain ⟨φ, K2, c2, g2, hP2, h02, hr2, hl⟩ := run u s K c g C h1 h2 h3 h4 h5
  have e1 : K' 1 = K2 1 := one_second N he hF hP hP2 (h0.trans h02.symm) (h0.symm ▸ hs) (h0.symm ▸ hq) (hr.trans hr2.symm)
  rw [← e1] at hl
  have h7 := ((hl.sub_const (K' 1)).abs)
  rw [sub_self, abs_zero] at h7
  exact absurd (ge_of_tendsto' h7 fun i => h6 (φ i)) (not_le.2 hε)

/-- What is known of the first date when nothing is spent on compute there. -/
def Kept (m : Mkt) (C0 K0 : ℝ) (_ _ g : ℝ) : Prop := g = m.rn C0 K0

/-- What is known of the first date when all of the rent is spent on compute there, up to what the next date asks for. -/
def Spent (m : Mkt) (C0 K0 : ℝ) (u k g : ℝ) : Prop := m.rn C0 K0 ≤ u * (m.D k - C0) → g = 0

/-- **Two numbers for capital at the second date (PROVED).** It tends to `kA` where the first rent is kept, to `kB` where it is spent, and `kB < kA`. Compute
is short at both. -/
theorem two_seconds {e : ℝ} (he : 0 < e) (hF : Falls m e) (hK0 : 0 < K0) (hs : C0 < m.D K0) (hq : 1 < β * (m.α * m.Y C0 K0 / K0 + d))
    (hexA : ∀ U : ℝ, ∀ η > 0, ∃ u s K c g C, U ≤ u ∧ 0 ≤ s ∧ s ≤ η ∧ Near m β σ w d C0 K0 lo hi fl top B u s K c g C ∧ Kept m C0 K0 u (K 1) (g 0))
    (hexB : ∀ U : ℝ, ∀ η > 0, ∃ u s K c g C, U ≤ u ∧ 0 ≤ s ∧ s ≤ η ∧ Near m β σ w d C0 K0 lo hi fl top B u s K c g C ∧ Spent m C0 K0 u (K 1) (g 0)) :
    ∃ kA kB, K0 ≤ kB ∧ kB < kA ∧ ∀ ε > 0, ∃ U : ℝ, ∃ η > 0, ∀ u s K c g C, U ≤ u → 0 ≤ s → s ≤ η →
      Near m β σ w d C0 K0 lo hi fl top B u s K c g C →
        (Kept m C0 K0 u (K 1) (g 0) → |K 1 - kA| < ε) ∧ (Spent m C0 K0 u (K 1) (g 0) → |K 1 - kB| < ε) := by
  obtain ⟨K1, c1, g1, P1, a1, b1, h1⟩ := settles N he hF hs hq (Q := Kept m C0 K0) (r := m.rn C0 K0)
    (fun u k g k' g' _ _ hg _ h => tendsto_nhds_unique hg (tendsto_const_nhds.congr fun i => (h i).symm)) hexA
  obtain ⟨K2, c2, g2, P2, a2, b2, h2⟩ := settles N he hF hs hq (Q := Spent m C0 K0) (r := 0)
    (fun u k g k' g' hu hk hg hk' h => by
      have l1 := ((N.reg.D_cont.continuousAt (isOpen_Ioi.mem_nhds (hK0.trans_le hk'))).tendsto.comp hk).sub_const C0
      have l2 := hu.atTop_mul_pos (sub_pos.2 (hs.trans_le (N.reg.D_mono hK0 hk'))) l1
      refine tendsto_nhds_unique hg (tendsto_const_nhds.congr' ?_)
      filter_upwards [l2.eventually_ge_atTop (m.rn C0 K0)] with i hi'
      exact (h i hi').symm) hexB
  refine ⟨K1 1, K2 1, a2 ▸ P2.stays N (a2.symm ▸ hq) 1, more_kept N he hF P1 P2 (a1.trans a2.symm) (a1.symm ▸ hs) (a1.symm ▸ hq)
    (by rw [b1, b2]; exact (N.reg.rn_pos_iff N.C0_pos hK0).2 hs), fun ε hε => ?_⟩
  obtain ⟨U1, η1, e1, f1⟩ := h1 ε hε
  obtain ⟨U2, η2, e2, f2⟩ := h2 ε hε
  exact ⟨max U1 U2, min η1 η2, lt_min e1 e2, fun u s K c g C hu hs0 hs1 hN =>
    ⟨f1 u s K c g C ((le_max_left _ _).trans hu) hs0 (hs1.trans (min_le_left _ _)) hN,
      f2 u s K c g C ((le_max_right _ _).trans hu) hs0 (hs1.trans (min_le_right _ _)) hN⟩⟩

end Limit

end CoreRentPaths

#print axioms CoreRentPaths.ret
#print axioms CoreRentPaths.Nums
#print axioms CoreRentPaths.Path
#print axioms CoreRentPaths.Path.K_pos
#print axioms CoreRentPaths.Path.c_pos
#print axioms CoreRentPaths.Path.u_pos
#print axioms CoreRentPaths.Path.ret_ge
#print axioms CoreRentPaths.Path.stays
#print axioms CoreRentPaths.Path.no_rent
#print axioms CoreRentPaths.ret_part
#print axioms CoreRentPaths.no_less
#print axioms CoreRentPaths.one_second
#print axioms CoreRentPaths.more_kept
#print axioms CoreRentPaths.Near
#print axioms CoreRentPaths.limit_path
#print axioms CoreRentPaths.settles
#print axioms CoreRentPaths.Kept
#print axioms CoreRentPaths.Spent
#print axioms CoreRentPaths.two_seconds
