/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopCRRASummable

/-!
# The capital range derived from technology and patience

**Status: PROVED.**

`CompleteLoopOneChain` joins CRRA owners and saving workers on one
capital path, but assumes the capital range (`OHyp.top`, `OHyp.bot` and
the fields of `RHyp`: the box `[m, M]`, the lower factor `ρlo` and a
bound `k < 1` on `β_j R^{1-σ_j}` at every return in the box). This file
proves the same conclusions with none of those hypotheses.

## Conditions

`Prim`: regular primitives, output positive, increasing and continuous
with output per unit of capital falling, positive curvatures other than
one, patience below one, depreciation in `[0, 1]`, labour shares, and a
levy share in `[0, lbar]` with `α + γ + lbar < 1`. Then depreciation above
zero, and output per unit of capital unbounded near zero capital and
vanishing at large capital. For rationed output (`outR`) the last two are
theorems, so `Plain` asks for none of them.

## The argument

- **Upper edge.** Goods alone give `K' ≤ f(K)`, and `f(M) ≤ M` for large
  `M` because output per unit of capital vanishes and capital wears out
  (`Psi_mem`, `edges_exist`).
- **Lower edge.** The map cuts wanted claims off below at `m`. At the last
  date where the cut binds, capital falls to `m`, and the return there is
  so high that every household would want faster consumption growth than
  the goods at `m` allow. So the cut never binds (`cut_never_binds`).
  This holds for every curvature and uses no saving bound.
- **Consumption floor.** Aggregate consumption stays above one `ε > 0` at
  every date and every horizon (`consumption_floor`). If it did not,
  capital would climb past the level `Kg` where the most patient household
  wants flat consumption, and consumption would stay near zero to the
  end. But at the last date the households consume all resources.
- **Discounting.** The floor bounds products of returns below by a
  multiple of `b^{-n}`, `b` the largest patience (`return_floor`). With
  curvature above one this makes the products of discounted factors
  summable, with one bound for every horizon. With curvature below one
  the same bound comes from the household's own consumption, which its
  budget keeps away from zero (`start_floor`, `discount_bound`). This
  replaces `k`. Single dates may have `β R^{1-σ} ≥ 1`.
- **Limit.** The finite equilibria converge along a subsequence, human
  wealth and the value coefficients by Tannery's theorem (`lim_eq`).

## Results

- `one_chain_from_edges` (**PROVED**): the single chain from `Edges`, three
  conditions at single capital levels.
- `edges_exist` (**PROVED**): technology and patience give the edges.
- `one_chain_from_primitives` (**PROVED**): both together. The path stays
  in `[m, M]` and every clause of `CompleteLoopOneChain.OneProps` holds on it.
- `milestone_from_primitives` (**PROVED**): with rationed output, the
  milestone chain at every date on that path.
- `ordinary_witness` (**PROVED**, non-vacuity): yearly numbers, capital
  share `0.33`, depreciation `0.08`, curvature two, patience `0.96` and
  `0.94`, with up to four cost surges at any dates, each of which doubles
  the levy for good. `surge_witness` states a path that has four.
- `no_debt_witness` (**PROVED**, non-vacuity): the same with patience `0.96`
  for both and labour split as the starting claims are. Both households own
  a positive amount at every date (`no_borrowing_of_start`).
- `less_patient_worker_borrows` (**PROVED**): with one curvature, a
  household with labour that is less patient than another owns negative
  claims at every date from some date on.

## NEGATIVE

- `assumed_range_empty_NEGATIVE`: on that same economy no `m`, `M`, `ρlo`,
  `k` and cap meet `CompleteLoopOneChain.OHyp`.
- `ordinary_worker_borrows_NEGATIVE`: in the ordinary economy both work and
  the less patient one ends in debt. The model lets it borrow against
  future wages, while the rival plans it is compared with may not.
- `fifth_surge_NEGATIVE`: a fifth cost surge makes net wages negative.
- `no_upper_edge_NEGATIVE`: with output `31 K`, which meets `Prim`, no path
  of the single chain stays in any range. Drops output per unit of capital
  vanishing at large capital.
- `no_lower_edge_NEGATIVE`: with output `K` the same holds from below.
  Drops high returns at low capital.

## Limits

The range is proved to exist and is not computed. The no-borrowing clause
of `OneProps` keeps its own conditions, one curvature, labour with the
most patient and a start condition written with `gmax`. The cap `s0`
behind `gmax` is also only proved to exist, and near one it asks a
household with labour to start with about its labour share of the claims,
which is strong. `no_borrowing_of_start` replaces that start condition by
`ℓ_j ≤ x0_j`. With several patience levels it still covers only the most
patient. A borrowing limit that binds is not on this path. In
`no_debt_witness` the households differ in size only. Zero depreciation is not covered. Curvature one is
excluded, as in the base. The path found is one equilibrium, and
uniqueness is not claimed.

When compute capacity binds, compute's share of output is above the cost
of the compute used. This file follows the single chain and counts the
whole share as used up, so that rent is paid to nobody.
`CompleteLoopTreeRange` pays it to the owners of capital.
-/

namespace CompleteLoopCapitalRange

open Filter Topology Finset Set
open CompleteLoopProduction CompleteLoopCRRADated CRRAValueIteration CompleteLoopCRRAGeneric
open DatedJointExistence EndogenousLoopClosure CompleteLoopOneChain CompleteLoopCRRASummable

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]

/-! ## Objects and conditions -/

section Defs

variable (E : Econ I κ J)

/-- The gross return at capital `K`. -/
noncomputable def Rk (K : ℝ) : ℝ := retG (capI E) K

/-- Resources at the largest levy share `lbar`. -/
noncomputable def flo (lbar K : ℝ) : ℝ := (1 - E.P.γ - lbar) * E.Y K + (1 - E.P.δ) * K

/-- Resources with no levy. -/
noncomputable def fhi (K : ℝ) : ℝ := (1 - E.P.γ) * E.Y K + (1 - E.P.δ) * K

/-- Net wages at date `t`. -/
noncomputable def wg (t : ℕ) (K : ℝ) : ℝ := fR E t K - capI E K

/-- The product of `n` returns after date `t`. -/
noncomputable def PR (K : ℕ → ℝ) (t n : ℕ) : ℝ := ∏ s ∈ range n, Rk E (K (t + 1 + s))

/-- Human wealth at date `t` with `n` dates to go: net wages now plus the
discounted human wealth of the next date. -/
noncomputable def HU (K : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, t => wg E t (K t)
  | n + 1, t => wg E t (K t) + HU K n (t + 1) / Rk E (K (t + 1))

end Defs

/-- **Conditions on the primitives.** No capital range, no bound on
discounted returns, and nothing about the field `shi`. -/
structure Prim (E : Econ I κ J) (lbar : ℝ) : Prop where
  reg : Regular E.P
  Y_pos : ∀ {K}, 0 < K → 0 < E.Y K
  Y_mono : ∀ {K K'}, 0 < K → K ≤ K' → E.Y K ≤ E.Y K'
  Y_cont : ContinuousOn E.Y (Ioi 0)
  /-- output per unit of capital falls with capital -/
  Y_anti : ∀ {K K'}, 0 < K → K ≤ K' → E.Y K' / K' ≤ E.Y K / K
  σ_pos : ∀ j, 0 < E.σ j
  σ_ne_one : ∀ j, E.σ j ≠ 1
  β_lt_one : ∀ j, E.P.β j < 1
  δ_nonneg : 0 ≤ E.P.δ
  ℓ_nonneg : ∀ j, 0 ≤ E.ℓ j
  ℓ_sum : ∑ j, E.ℓ j = 1
  lam_nonneg : ∀ t, 0 ≤ E.lam t
  lam_le : ∀ t, E.lam t ≤ lbar
  levy : E.P.α + E.P.γ + lbar < 1

/-- **The edges**, each a condition on technology and patience at one
capital level. `edges_exist` derives them. -/
structure Edges (E : Econ I κ J) (lbar m M Kg : ℝ) : Prop where
  m_pos : 0 < m
  m_le : m ≤ E.P.K0
  le_M : E.P.K0 ≤ M
  /-- lower edge: at `m` the return is so high that no household would let capital fall there -/
  bot : ∀ j, fhi E m ≤ (E.P.β j * Rk E m) ^ (1 / E.σ j) * (flo E lbar m - m)
  /-- upper edge: goods alone cannot push capital above `M` -/
  top : fhi E M ≤ M
  Kg_pos : 0 < Kg
  /-- at `Kg` no household wants growing consumption -/
  gold : ∀ j, E.P.β j * Rk E Kg ≤ 1
  /-- capital `Kg` can be kept and leaves goods to spare -/
  gold_lt : Kg < flo E lbar Kg

namespace Prim

variable {E : Econ I κ J} {lbar : ℝ} (p : Prim E lbar)
include p

theorem one_sub_delta : 0 ≤ 1 - E.P.δ := by linarith [p.reg.δ_le_one]

theorem lbar_nonneg : 0 ≤ lbar := le_trans (p.lam_nonneg 0) (p.lam_le 0)

theorem gap_pos (t : ℕ) : E.P.α < 1 - E.P.γ - E.lam t := by linarith [p.levy, p.lam_le t]

theorem fR_pos (t : ℕ) {K : ℝ} (hK : 0 < K) : 0 < fR E t K := by
  unfold fR
  have := mul_pos (lt_trans p.reg.α_pos (p.gap_pos t)) (p.Y_pos hK)
  have := mul_nonneg p.one_sub_delta hK.le
  linarith

theorem capI_pos {K : ℝ} (hK : 0 < K) : 0 < capI E K := by
  unfold capI
  have := mul_pos p.reg.α_pos (p.Y_pos hK)
  have := mul_nonneg p.one_sub_delta hK.le
  linarith

omit p in
theorem wg_eq (t : ℕ) (K : ℝ) : wg E t K = (1 - E.P.γ - E.lam t - E.P.α) * E.Y K := by
  unfold wg fR capI; ring

theorem wg_pos (t : ℕ) {K : ℝ} (hK : 0 < K) : 0 < wg E t K := by
  rw [wg_eq]; exact mul_pos (by linarith [p.gap_pos t]) (p.Y_pos hK)

theorem capI_lt (t : ℕ) {K : ℝ} (hK : 0 < K) : capI E K < fR E t K := by
  have := p.wg_pos t hK
  unfold wg at this
  linarith

theorem aR_pos (t : ℕ) {K : ℝ} (hK : 0 < K) : 0 < aR E t K :=
  div_pos (p.capI_pos hK) (p.fR_pos t hK)

theorem aR_lt_one (t : ℕ) {K : ℝ} (hK : 0 < K) : aR E t K < 1 := by
  unfold aR
  rw [div_lt_one (p.fR_pos t hK)]
  exact p.capI_lt t hK

theorem ret_pos {K : ℝ} (hK : 0 < K) : 0 < Rk E K := div_pos (p.capI_pos hK) hK

omit p in
theorem ret_mul {K : ℝ} (hK : 0 < K) : Rk E K * K = capI E K := by
  unfold Rk retG; field_simp

omit p in
theorem ret_eq {K : ℝ} (hK : 0 < K) : Rk E K = E.P.α * (E.Y K / K) + (1 - E.P.δ) := by
  unfold Rk retG capI; field_simp

theorem ret_anti {K K' : ℝ} (hK : 0 < K) (hKK : K ≤ K') : Rk E K' ≤ Rk E K := by
  rw [ret_eq hK, ret_eq (lt_of_lt_of_le hK hKK)]
  have := mul_le_mul_of_nonneg_left (p.Y_anti hK hKK) p.reg.α_pos.le
  linarith

theorem flo_mono {K K' : ℝ} (hK : 0 < K) (hKK : K ≤ K') : flo E lbar K ≤ flo E lbar K' := by
  unfold flo
  have h1 := mul_le_mul_of_nonneg_left (p.Y_mono hK hKK)
    (by linarith [p.levy, p.reg.α_pos] : 0 ≤ 1 - E.P.γ - lbar)
  have h2 := mul_le_mul_of_nonneg_left hKK p.one_sub_delta
  linarith

theorem fhi_mono {K K' : ℝ} (hK : 0 < K) (hKK : K ≤ K') : fhi E K ≤ fhi E K' := by
  unfold fhi
  have h1 := mul_le_mul_of_nonneg_left (p.Y_mono hK hKK)
    (by linarith [p.reg.γ_lt_one] : 0 ≤ 1 - E.P.γ)
  have h2 := mul_le_mul_of_nonneg_left hKK p.one_sub_delta
  linarith

theorem fR_le (t : ℕ) {K : ℝ} (hK : 0 < K) : fR E t K ≤ fhi E K := by
  unfold fR fhi
  have := mul_nonneg (p.lam_nonneg t) (p.Y_pos hK).le
  nlinarith

theorem fR_ge (t : ℕ) {K : ℝ} (hK : 0 < K) : flo E lbar K ≤ fR E t K := by
  unfold fR flo
  have := mul_le_mul_of_nonneg_right (p.lam_le t) (p.Y_pos hK).le
  nlinarith

theorem fhi_pos {K : ℝ} (hK : 0 < K) : 0 < fhi E K := lt_of_lt_of_le (p.fR_pos 0 hK) (p.fR_le 0 hK)

theorem capI_cont : ContinuousOn (capI E) (Ioi 0) :=
  (continuousOn_const.mul p.Y_cont).add (continuousOn_const.mul continuousOn_id)

theorem fR_cont (t : ℕ) : ContinuousOn (fR E t) (Ioi 0) :=
  (continuousOn_const.mul p.Y_cont).add (continuousOn_const.mul continuousOn_id)

theorem wg_cont (t : ℕ) : ContinuousOn (wg E t) (Ioi 0) := (p.fR_cont t).sub p.capI_cont

theorem ret_cont : ContinuousOn (Rk E) (Ioi 0) :=
  p.capI_cont.div continuousOn_id fun _ hx => ne_of_gt hx

theorem PR_pos {K : ℕ → ℝ} (hK : ∀ t, 0 < K t) (t n : ℕ) : 0 < PR E K t n :=
  Finset.prod_pos fun _ _ => p.ret_pos (hK _)

theorem HU_pos {K : ℕ → ℝ} (hK : ∀ t, 0 < K t) : ∀ n t, 0 < HU E K n t
  | 0, t => p.wg_pos t (hK t)
  | n + 1, t => add_pos (p.wg_pos t (hK t)) (div_pos (HU_pos hK n (t + 1)) (p.ret_pos (hK _)))

end Prim

theorem PR_succ' (E : Econ I κ J) (K : ℕ → ℝ) (t n : ℕ) :
    PR E K t (n + 1) = Rk E (K (t + 1)) * PR E K (t + 1) n := by
  unfold PR
  rw [prod_range_succ', mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun s _ => by rw [show t + 1 + (s + 1) = t + 1 + 1 + s by omega]

/-- Human wealth is the sum of net wages over products of returns. -/
theorem HU_eq_sum (E : Econ I κ J) (K : ℕ → ℝ) :
    ∀ n t, HU E K n t = ∑ k ∈ range (n + 1), wg E (t + k) (K (t + k)) / PR E K t k
  | 0, t => by simp [HU, PR]
  | n + 1, t => by
      rw [Finset.sum_range_succ', HU, HU_eq_sum E K n (t + 1), Finset.sum_div, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [PR_succ', show t + 1 + k = t + (k + 1) by omega, div_div, mul_comm]
      · simp [PR]

/-- `R (β R^{1-σ})^{1/σ} = (β R)^{1/σ}`. -/
theorem ret_mul_rho {σ β R : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (hR : 0 < R) :
    R * (β * R ^ (1 - σ)) ^ (1 / σ) = (β * R) ^ (1 / σ) := by
  have h1 : R = (R ^ σ) ^ (1 / σ) := by
    rw [← Real.rpow_mul hR.le, mul_one_div_cancel hσ.ne', Real.rpow_one]
  have hs := Real.rpow_pos_of_pos hR σ
  have hs' := Real.rpow_pos_of_pos hR (1 - σ)
  calc R * (β * R ^ (1 - σ)) ^ (1 / σ)
      = (R ^ σ) ^ (1 / σ) * (β * R ^ (1 - σ)) ^ (1 / σ) := by rw [← h1]
    _ = (R ^ σ * (β * R ^ (1 - σ))) ^ (1 / σ) := (Real.mul_rpow hs.le (by positivity)).symm
    _ = (β * R) ^ (1 / σ) := by
        congr 1
        have : R ^ σ * R ^ (1 - σ) = R := by
          rw [← Real.rpow_add hR, add_sub_cancel, Real.rpow_one]
        calc R ^ σ * (β * R ^ (1 - σ)) = β * (R ^ σ * R ^ (1 - σ)) := by ring
          _ = β * R := by rw [this]

/-! ## The finite-horizon map -/

section Map

variable (E : Econ I κ J) {T : ℕ} (Kv : Fin T → ℝ)

/-- Human wealth at date `t` at horizon `T`. -/
noncomputable def HT (t : ℕ) : ℝ := HU E (kPath E.P Kv) (T - t) t

/-- Total wealth. -/
noncomputable def OmU (t : ℕ) : ℝ := capI E (kPath E.P Kv t) + HT E Kv t

/-- Starting wealth shares. -/
noncomputable def u0 (j : I) : ℝ :=
  (E.P.x0 j * capI E (kPath E.P Kv 0) + E.ℓ j * HT E Kv 0) / OmU E Kv 0

/-- The normaliser. -/
noncomputable def MU (t : ℕ) : ℝ := ∑ j, u0 E Kv j * pr E Kv j t

/-- Wealth shares. -/
noncomputable def thU (j : I) (t : ℕ) : ℝ := u0 E Kv j * pr E Kv j t / MU E Kv t

/-- The wealth-weighted saved fraction. -/
noncomputable def BU (t : ℕ) : ℝ := ∑ j, thU E Kv j t * phi E Kv j t

/-- Claims the households want to carry forward. -/
noncomputable def rawU (t : ℕ) : ℝ :=
  BU E Kv t * fR E t (kPath E.P Kv t)
    - (1 - BU E Kv t) * (HT E Kv (t + 1) / Rk E (kPath E.P Kv (t + 1)))

/-- **The map**: wanted claims, cut off below at `m`. The cut never binds
at a fixed point (`cut_never_binds`). -/
noncomputable def Psi (m : ℝ) : Fin T → ℝ := fun t => max m (rawU E Kv t)

/-- Household `j`'s consumption. -/
noncomputable def cU (j : I) (t : ℕ) : ℝ :=
  thU E Kv j t * OmU E Kv t / zR E.P (capI E) E.σ Kv j (T - t) t

end Map

section MapProps

variable {E : Econ I κ J} {lbar : ℝ} (p : Prim E lbar) {T : ℕ} {Kv : Fin T → ℝ}
include p

omit p in
theorem kP_mem' {m M : ℝ} (hm : m ≤ E.P.K0) (hM : E.P.K0 ≤ M) (hKv : Kv ∈ box T m M) (t : ℕ) :
    kPath E.P Kv t ∈ Icc m M := by
  unfold kPath
  split_ifs with h
  · exact hKv _ (mem_univ _)
  · exact ⟨hm, hM⟩

variable (hK : ∀ t, 0 < kPath E.P Kv t)
include hK

theorem zR_one_le (j : I) : ∀ n t, 1 ≤ zR E.P (capI E) E.σ Kv j n t
  | 0, _ => le_rfl
  | n + 1, t => by
      have h1 := zR_one_le j n (t + 1)
      have hρ := rhoR_pos p.reg E.σ j (p.ret_pos (hK (t + 1)))
      show 1 ≤ 1 + _ * _
      unfold Rk at hρ
      nlinarith

theorem phiU_mem (j : I) (t : ℕ) : 0 < phi E Kv j t ∧ phi E Kv j t < 1 := by
  have h1 := zR_one_le p hK j (T - (t + 1)) (t + 1)
  have hρ : 0 < rhoR E.P E.σ j (retG (capI E) (kPath E.P Kv (t + 1))) :=
    rhoR_pos p.reg E.σ j (p.ret_pos (hK (t + 1)))
  have ha := mul_pos hρ (lt_of_lt_of_le one_pos h1)
  unfold phi sF
  exact ⟨div_pos ha (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

omit p hK in
/-- The saved fraction and the coefficient before the horizon. -/
theorem phiU_eq (j : I) {t : ℕ} (ht : t < T) :
    phi E Kv j t = rhoR E.P E.σ j (Rk E (kPath E.P Kv (t + 1)))
        * zR E.P (capI E) E.σ Kv j (T - (t + 1)) (t + 1) / zR E.P (capI E) E.σ Kv j (T - t) t ∧
    zR E.P (capI E) E.σ Kv j (T - t) t = 1 + rhoR E.P E.σ j (Rk E (kPath E.P Kv (t + 1)))
        * zR E.P (capI E) E.σ Kv j (T - (t + 1)) (t + 1) := by
  have hz : zR E.P (capI E) E.σ Kv j (T - t) t = 1 + rhoR E.P E.σ j (Rk E (kPath E.P Kv (t + 1)))
        * zR E.P (capI E) E.σ Kv j (T - (t + 1)) (t + 1) := by
    rw [show T - t = (T - (t + 1)) + 1 by omega]; rfl
  exact ⟨by rw [hz]; rfl, hz⟩

theorem HT_pos (t : ℕ) : 0 < HT E Kv t := p.HU_pos hK _ t

theorem OmU_pos (t : ℕ) : 0 < OmU E Kv t := add_pos (p.capI_pos (hK t)) (HT_pos p hK t)

theorem u0_pos (j : I) : 0 < u0 E Kv j :=
  div_pos (add_pos_of_pos_of_nonneg (mul_pos (p.reg.x0_pos j) (p.capI_pos (hK 0)))
    (mul_nonneg (p.ℓ_nonneg j) (HT_pos p hK 0).le)) (OmU_pos p hK 0)

theorem u0_sum : ∑ j, u0 E Kv j = 1 := by
  unfold u0
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    p.reg.x0_sum, p.ℓ_sum, one_mul, one_mul]
  exact div_self (OmU_pos p hK 0).ne'

theorem prU_pos (j : I) (t : ℕ) : 0 < pr E Kv j t :=
  Finset.prod_pos fun u _ => (phiU_mem p hK j u).1

variable [Nonempty I]

theorem MU_pos (t : ℕ) : 0 < MU E Kv t :=
  Finset.sum_pos (fun j _ => mul_pos (u0_pos p hK j) (prU_pos p hK j t)) Finset.univ_nonempty

theorem thU_pos (j : I) (t : ℕ) : 0 < thU E Kv j t :=
  div_pos (mul_pos (u0_pos p hK j) (prU_pos p hK j t)) (MU_pos p hK t)

theorem thU_sum (t : ℕ) : ∑ j, thU E Kv j t = 1 := by
  unfold thU; rw [← Finset.sum_div]; exact div_self (MU_pos p hK t).ne'

theorem BU_mem (t : ℕ) : 0 < BU E Kv t ∧ BU E Kv t < 1 := by
  constructor
  · exact Finset.sum_pos (fun j _ => mul_pos (thU_pos p hK j t) (phiU_mem p hK j t).1)
      Finset.univ_nonempty
  · rw [← thU_sum p hK t]
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => by
      have := mul_lt_mul_of_pos_left (phiU_mem p hK j t).2 (thU_pos p hK j t)
      linarith

theorem thU_succ (j : I) (t : ℕ) :
    thU E Kv j (t + 1) * BU E Kv t = thU E Kv j t * phi E Kv j t := by
  have hB : BU E Kv t = MU E Kv (t + 1) / MU E Kv t := by
    unfold BU thU MU pr
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by rw [Finset.prod_range_succ]; ring
  rw [hB]
  unfold thU pr
  have h1 := (MU_pos p hK t).ne'
  have h2 := (MU_pos p hK (t + 1)).ne'
  rw [Finset.prod_range_succ]
  field_simp

omit [Nonempty I] hK p in
theorem OmU_eq {t : ℕ} (ht : t < T) :
    OmU E Kv t = fR E t (kPath E.P Kv t) + HT E Kv (t + 1) / Rk E (kPath E.P Kv (t + 1)) := by
  have hz : HT E Kv t = wg E t (kPath E.P Kv t)
      + HT E Kv (t + 1) / Rk E (kPath E.P Kv (t + 1)) := by
    unfold HT; rw [show T - t = (T - (t + 1)) + 1 by omega]; rfl
  unfold OmU
  rw [hz]
  unfold wg
  ring

theorem cU_pos (j : I) (t : ℕ) : 0 < cU E Kv j t :=
  div_pos (mul_pos (thU_pos p hK j t) (OmU_pos p hK t))
    (lt_of_lt_of_le one_pos (zR_one_le p hK j _ _))

/-- **Goods before the horizon:** consumption and wanted claims use up the resources. -/
theorem cU_sum {t : ℕ} (ht : t < T) :
    ∑ j, cU E Kv j t = fR E t (kPath E.P Kv t) - rawU E Kv t := by
  have hterm : ∀ j, cU E Kv j t = (thU E Kv j t - thU E Kv j t * phi E Kv j t) * OmU E Kv t := by
    intro j
    obtain ⟨h1, h2⟩ := phiU_eq (E := E) (Kv := Kv) j ht
    have hz := lt_of_lt_of_le one_pos (zR_one_le p hK j (T - t) t)
    have h3 : 1 - phi E Kv j t = 1 / zR E.P (capI E) E.σ Kv j (T - t) t := by
      rw [h1, eq_div_iff hz.ne', sub_mul, div_mul_cancel₀ _ hz.ne']
      linarith
    unfold cU
    rw [div_eq_mul_one_div, ← h3]
    ring
  rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.sum_mul, Finset.sum_sub_distrib,
    thU_sum p hK t, OmU_eq ht]
  unfold rawU BU
  ring

/-- **Goods at the horizon:** everything is consumed. -/
theorem cU_last : ∑ j, cU E Kv j T = fR E T (kPath E.P Kv T) := by
  have : ∀ j, cU E Kv j T = thU E Kv j T * OmU E Kv T := fun j => by
    unfold cU; rw [Nat.sub_self]; simp [zR]
  rw [Finset.sum_congr rfl fun j _ => this j, ← Finset.sum_mul, thU_sum p hK, one_mul]
  unfold OmU HT
  rw [Nat.sub_self]
  show capI E _ + wg E T _ = _
  unfold wg
  ring

/-- Consumption growth in terms of the gap between capital and wanted claims. -/
theorem cU_step (j : I) {t : ℕ} (ht : t < T) :
    cU E Kv j (t + 1) = (E.P.β j * Rk E (kPath E.P Kv (t + 1))) ^ (1 / E.σ j) * cU E Kv j t
      * (1 + (kPath E.P Kv (t + 1) - rawU E Kv t) / (BU E Kv t * OmU E Kv t)) := by
  obtain ⟨h1, h2⟩ := phiU_eq (E := E) (Kv := Kv) j ht
  set R' := Rk E (kPath E.P Kv (t + 1)) with hR'
  have hR : 0 < R' := p.ret_pos (hK (t + 1))
  have hz := lt_of_lt_of_le one_pos (zR_one_le p hK j (T - t) t)
  have hz' := lt_of_lt_of_le one_pos (zR_one_le p hK j (T - (t + 1)) (t + 1))
  have hB := (BU_mem p hK t).1
  have hOm := OmU_pos p hK t
  have hth := thU_succ p hK j t
  have hOm' : OmU E Kv (t + 1) = R' * (kPath E.P Kv (t + 1) - rawU E Kv t + BU E Kv t * OmU E Kv t) := by
    have e1 : OmU E Kv (t + 1) = R' * (kPath E.P Kv (t + 1) + HT E Kv (t + 1) / R') := by
      unfold OmU
      rw [← Prim.ret_mul (hK (t + 1)), ← hR']
      field_simp
    rw [e1, OmU_eq ht, ← hR']
    unfold rawU
    rw [← hR']
    ring
  have hρ : R' * rhoR E.P E.σ j R' = (E.P.β j * R') ^ (1 / E.σ j) :=
    ret_mul_rho (p.σ_pos j) (p.reg.β_pos j) hR
  have hth' : thU E Kv j (t + 1) = thU E Kv j t * phi E Kv j t / BU E Kv t := by
    rw [eq_div_iff hB.ne']; exact hth
  unfold cU
  rw [← hρ, hOm', hth', h1]
  field_simp
  ring

omit [Nonempty I] in
/-- The budget at date 0 bounds consumption times the coefficient below by the value of claims. -/
theorem cU_zero (j : I) :
    E.P.x0 j * capI E E.P.K0 ≤ cU E Kv j 0 * zR E.P (capI E) E.σ Kv j T 0 := by
  have hz := lt_of_lt_of_le one_pos (zR_one_le p hK j T 0)
  have h0 : thU E Kv j 0 = u0 E Kv j := by
    unfold thU MU pr; simp [u0_sum p hK]
  have hk0 : kPath E.P Kv 0 = E.P.K0 := by simp [kPath]
  have hOm := (OmU_pos p hK 0).ne'
  have : cU E Kv j 0 * zR E.P (capI E) E.σ Kv j T 0
      = E.P.x0 j * capI E E.P.K0 + E.ℓ j * HT E Kv 0 := by
    unfold cU
    rw [Nat.sub_zero, div_mul_cancel₀ _ hz.ne', h0]
    unfold u0
    rw [div_mul_cancel₀ _ hOm, hk0]
  rw [this]
  linarith [mul_nonneg (p.ℓ_nonneg j) (HT_pos p hK 0).le]

theorem raw_lt (t : ℕ) : rawU E Kv t < fR E t (kPath E.P Kv t) := by
  obtain ⟨hB0, hB1⟩ := BU_mem p hK t
  have hf := p.fR_pos t (hK t)
  have := div_pos (HT_pos p hK (t + 1)) (p.ret_pos (hK (t + 1)))
  have h1 := mul_pos (by linarith : 0 < 1 - BU E Kv t) this
  have h2 := mul_lt_mul_of_pos_right hB1 hf
  unfold rawU
  linarith

end MapProps

/-! ## Continuity -/

section Cont

variable {E : Econ I κ J} {lbar m M Kg : ℝ} (p : Prim E lbar) (e : Edges E lbar m M Kg) {T : ℕ}
include p e

omit p in
theorem kpos {Kv : Fin T → ℝ} (hKv : Kv ∈ box T m M) (t : ℕ) : 0 < kPath E.P Kv t :=
  lt_of_lt_of_le e.m_pos (kP_mem' e.m_le e.le_M hKv t).1

omit p in
theorem comp_k {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) (t : ℕ) :
    ContinuousOn (fun Kv : Fin T → ℝ => f (kPath E.P Kv t)) (box T m M) :=
  hf.comp (kPath_cont t).continuousOn fun _ hKv => mem_Ioi.mpr (kpos e hKv t)

theorem rho_cont (j : I) (t : ℕ) :
    ContinuousOn (fun Kv : Fin T → ℝ => rhoR E.P E.σ j (retG (capI E) (kPath E.P Kv t)))
      (box T m M) :=
  (rhoR_contOn p.reg E.σ j).comp (comp_k e p.ret_cont t)
    fun _ hKv => mem_Ioi.mpr (p.ret_pos (kpos e hKv t))

theorem zR_cont (j : I) :
    ∀ n t, ContinuousOn (fun Kv : Fin T → ℝ => zR E.P (capI E) E.σ Kv j n t) (box T m M)
  | 0, _ => continuousOn_const
  | n + 1, t => continuousOn_const.add ((rho_cont p e j (t + 1)).mul (zR_cont j n (t + 1)))

theorem phi_cont (j : I) (t : ℕ) :
    ContinuousOn (fun Kv : Fin T → ℝ => phi E Kv j t) (box T m M) := by
  have h := (rho_cont (T := T) p e j (t + 1)).mul (zR_cont (T := T) p e j (T - (t + 1)) (t + 1))
  refine h.div (continuousOn_const.add h) fun Kv hKv => ?_
  have h1 := zR_one_le p (kpos e hKv) j (T - (t + 1)) (t + 1)
  have h2 : 0 < rhoR E.P E.σ j (retG (capI E) (kPath E.P Kv (t + 1))) :=
    rhoR_pos p.reg E.σ j (p.ret_pos (kpos e hKv (t + 1)))
  positivity

theorem HU_cont : ∀ n t, ContinuousOn (fun Kv : Fin T → ℝ => HU E (kPath E.P Kv) n t) (box T m M)
  | 0, t => comp_k e (p.wg_cont t) t
  | n + 1, t => (comp_k e (p.wg_cont t) t).add ((HU_cont n (t + 1)).div
      (comp_k e p.ret_cont (t + 1)) fun _ hKv => (p.ret_pos (kpos e hKv (t + 1))).ne')

theorem u0_cont (j : I) : ContinuousOn (fun Kv : Fin T → ℝ => u0 E Kv j) (box T m M) :=
  ((continuousOn_const.mul (comp_k e p.capI_cont 0)).add
    (continuousOn_const.mul (HU_cont p e _ 0))).div
    ((comp_k e p.capI_cont 0).add (HU_cont p e _ 0))
    fun _ hKv => (OmU_pos p (kpos e hKv) 0).ne'

theorem pr_cont (j : I) (t : ℕ) : ContinuousOn (fun Kv : Fin T → ℝ => pr E Kv j t) (box T m M) :=
  continuousOn_finsetProd _ fun u _ => phi_cont p e j u

variable [Nonempty I]

theorem thU_cont (j : I) (t : ℕ) :
    ContinuousOn (fun Kv : Fin T → ℝ => thU E Kv j t) (box T m M) :=
  ((u0_cont p e j).mul (pr_cont p e j t)).div
    (continuousOn_finsetSum _ fun i _ => (u0_cont p e i).mul (pr_cont p e i t))
    fun _ hKv => (MU_pos p (kpos e hKv) t).ne'

theorem Psi_cont : ContinuousOn (fun Kv : Fin T → ℝ => Psi E Kv m) (box T m M) := by
  refine continuousOn_pi.mpr fun t => ?_
  have hB : ContinuousOn (fun Kv : Fin T → ℝ => BU E Kv t) (box T m M) :=
    continuousOn_finsetSum _ fun j _ => (thU_cont p e j t).mul (phi_cont p e j t)
  exact continuousOn_const.sup ((hB.mul (comp_k e (p.fR_cont t) t)).sub
    ((continuousOn_const.sub hB).mul ((HU_cont p e _ (t + 1)).div
      (comp_k e p.ret_cont (t + 1)) fun _ hKv => (p.ret_pos (kpos e hKv (t + 1))).ne')))

/-- **Upper edge (PROVED):** goods alone keep capital below `M`. -/
theorem Psi_mem {Kv : Fin T → ℝ} (hKv : Kv ∈ box T m M) : Psi E Kv m ∈ box T m M := by
  intro t _
  have hk := kP_mem' (E := E) e.m_le e.le_M hKv t
  have hpos := kpos e hKv
  refine ⟨le_max_left _ _, max_le (le_trans e.m_le e.le_M) ?_⟩
  calc rawU E Kv t ≤ fR E t (kPath E.P Kv t) := (raw_lt p hpos t).le
    _ ≤ fhi E (kPath E.P Kv t) := p.fR_le t (hpos t)
    _ ≤ fhi E M := p.fhi_mono (hpos t) hk.2
    _ ≤ M := e.top

/-- **A fixed point at every horizon (PROVED).** -/
theorem Psi_fixed (T : ℕ) : ∃ Kv ∈ box T m M, Psi E Kv m = Kv := by
  have hmM : m ≤ M := le_trans e.m_le e.le_M
  have hcvx : Convex ℝ (box T m M) := convex_pi fun _ _ => convex_Icc m M
  have hcpt : IsCompact (box T m M) := isCompact_univ_pi fun _ => isCompact_Icc
  have hne : (box T m M).Nonempty := ⟨fun _ => m, fun _ _ => ⟨le_rfl, hmM⟩⟩
  let f : C(box T m M, box T m M) :=
    ⟨fun v => ⟨Psi E v.1 m, Psi_mem p e v.2⟩,
      ((Psi_cont p e).comp_continuous continuous_subtype_val fun v => v.2).subtype_mk _⟩
  obtain ⟨v, hv⟩ := FixedPointToolkit.brouwer_interface (box T m M) hcvx hcpt hne f
  exact ⟨v.1, v.2, congrArg Subtype.val hv⟩

end Cont

/-! ## The lower edge -/

/-- An equilibrium of the finite economy, as sequences. -/
structure FinEq (E : Econ I κ J) (m M : ℝ) (T : ℕ) (K : ℕ → ℝ) (c : I → ℕ → ℝ) : Prop where
  K_zero : K 0 = E.P.K0
  K_mem : ∀ t, K t ∈ Icc m M
  c_pos : ∀ j t, 0 < c j t
  euler : ∀ j t, t < T → c j (t + 1) = (E.P.β j * Rk E (K (t + 1))) ^ (1 / E.σ j) * c j t
  goods : ∀ t, t < T → (∑ j, c j t) + K (t + 1) = fR E t (K t)
  last : ∑ j, c j T = fR E T (K T)
  wealth : ∀ j, E.P.x0 j * capI E E.P.K0
    ≤ c j 0 * ∑ k ∈ range (T + 1), prodRho (E.σ j) (E.P.β j) (fun s => retG (capI E) (K s)) 0 k

section Lower

variable [Nonempty I] {E : Econ I κ J} {lbar m M Kg : ℝ} (p : Prim E lbar)
  (e : Edges E lbar m M Kg) {T : ℕ} {Kv : Fin T → ℝ} (hKv : Kv ∈ box T m M)
  (hfix : Psi E Kv m = Kv)
include p e hKv hfix

omit [Nonempty I] p e hKv in
theorem fix_eq {t : ℕ} (ht : t < T) : kPath E.P Kv (t + 1) = max m (rawU E Kv t) := by
  have h : kPath E.P Kv (t + 1) = Kv ⟨t, ht⟩ := by
    simp [kPath, show t + 1 ≤ T by omega]
  rw [h, ← congrFun hfix ⟨t, ht⟩]
  rfl

/-- **Lower edge (PROVED): the cut at `m` never binds.** At the last date
where it did, capital falls to `m`, consumption today is at least
`flo m - m`, consumption tomorrow at most `fhi m`, and the return at `m`
makes every household want faster growth than that. -/
theorem cut_never_binds : ∀ n t, t + n + 1 = T → m ≤ rawU E Kv t := by
  have hpos := kpos e hKv
  intro n
  induction n with
  | zero => ?_
  | succ n ih => ?_
  all_goals
    intro t ht
    by_contra hlt
    push Not at hlt
    have htT : t < T := by omega
    have hk1 : kPath E.P Kv (t + 1) = m := by
      rw [fix_eq hfix htT, max_eq_left hlt.le]
    -- consumption tomorrow
    have hnext : ∑ j, cU E Kv j (t + 1) ≤ fhi E m := by
      first
      | have h2 := ih (t + 1) (by omega)
        rw [cU_sum p hpos (by omega : t + 1 < T)]
        have := p.fR_le (t + 1) (hpos (t + 1))
        rw [hk1] at this ⊢
        linarith [e.m_pos]
      | have hT : T = t + 1 := by omega
        subst hT
        rw [cU_last p hpos, hk1]
        exact p.fR_le _ e.m_pos
    -- consumption today
    have hnow : flo E lbar m - m < ∑ j, cU E Kv j t := by
      rw [cU_sum p hpos htT]
      have h1 := p.fR_ge t (hpos t)
      have h2 := p.flo_mono e.m_pos (kP_mem' (E := E) e.m_le e.le_M hKv t).1
      linarith
    -- growth
    have hgrow : ∀ j, (E.P.β j * Rk E m) ^ (1 / E.σ j) * cU E Kv j t ≤ cU E Kv j (t + 1) := by
      intro j
      rw [cU_step p hpos j htT, hk1]
      have hc := cU_pos p hpos j t
      have ha : 0 < (E.P.β j * Rk E m) ^ (1 / E.σ j) :=
        Real.rpow_pos_of_pos (mul_pos (p.reg.β_pos j) (p.ret_pos e.m_pos)) _
      have : 0 ≤ (m - rawU E Kv t) / (BU E Kv t * OmU E Kv t) :=
        div_nonneg (by linarith) (mul_pos (BU_mem p hpos t).1 (OmU_pos p hpos t)).le
      nlinarith [mul_pos ha hc]
    obtain ⟨j0, -, hj0⟩ := Finset.exists_min_image Finset.univ
      (fun j => (E.P.β j * Rk E m) ^ (1 / E.σ j)) Finset.univ_nonempty
    have hmin : (E.P.β j0 * Rk E m) ^ (1 / E.σ j0) * ∑ j, cU E Kv j t ≤ ∑ j, cU E Kv j (t + 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => le_trans
        (mul_le_mul_of_nonneg_right (hj0 j (Finset.mem_univ j)) (cU_pos p hpos j t).le) (hgrow j)
    have ha : 0 < (E.P.β j0 * Rk E m) ^ (1 / E.σ j0) :=
      Real.rpow_pos_of_pos (mul_pos (p.reg.β_pos j0) (p.ret_pos e.m_pos)) _
    have := mul_lt_mul_of_pos_left hnow ha
    linarith [e.bot j0]

/-- **The fixed point is an equilibrium of the finite economy (PROVED).** -/
theorem finEq_of_fixed : FinEq E m M T (kPath E.P Kv) (cU E Kv) := by
  have hpos := kpos e hKv
  have hraw : ∀ t, t < T → kPath E.P Kv (t + 1) = rawU E Kv t := fun t ht => by
    rw [fix_eq hfix ht, max_eq_right (cut_never_binds p e hKv hfix (T - t - 1) t (by omega))]
  refine ⟨by simp [kPath], kP_mem' e.m_le e.le_M hKv, cU_pos p hpos, fun j t ht => ?_,
    fun t ht => ?_, cU_last p hpos, fun j => ?_⟩
  · rw [cU_step p hpos j ht, hraw t ht]; simp
  · rw [cU_sum p hpos ht, hraw t ht]; ring
  · have := cU_zero p hpos j
    rwa [zR_eq_sum] at this

end Lower

/-! ## Bounds that hold at every horizon -/

section Uniform

variable {E : Econ I κ J} {lbar m M Kg : ℝ}

namespace FinEq

variable {T : ℕ} {K : ℕ → ℝ} {c : I → ℕ → ℝ}

theorem K_pos (h : FinEq E m M T K c) (hm : 0 < m) (t : ℕ) : 0 < K t :=
  lt_of_lt_of_le hm (h.K_mem t).1

/-- Aggregate consumption never exceeds the resources at `M`. -/
theorem sum_le (h : FinEq E m M T K c) (p : Prim E lbar) (hm : 0 < m) {t : ℕ} (ht : t ≤ T) :
    ∑ j, c j t ≤ fhi E M := by
  have h1 : fR E t (K t) ≤ fhi E M :=
    le_trans (p.fR_le t (h.K_pos hm t)) (p.fhi_mono (h.K_pos hm t) (h.K_mem t).2)
  rcases ht.lt_or_eq with hlt | rfl
  · linarith [h.goods t hlt, h.K_pos hm (t + 1)]
  · rw [h.last]; exact h1

theorem c_le (h : FinEq E m M T K c) (p : Prim E lbar) (hm : 0 < m) (j : I) {t : ℕ} (ht : t ≤ T) :
    c j t ≤ fhi E M :=
  le_trans (Finset.single_le_sum (fun i _ => (h.c_pos i t).le) (Finset.mem_univ j))
    (h.sum_le p hm ht)

/-- Consumption after `n` dates. -/
theorem c_add (h : FinEq E m M T K c) (p : Prim E lbar) (hm : 0 < m) (j : I) (t : ℕ) :
    ∀ n, t + n ≤ T → c j (t + n) = (E.P.β j ^ n * PR E K t n) ^ (1 / E.σ j) * c j t
  | 0, _ => by simp [PR]
  | n + 1, hn => by
      have ih := h.c_add p hm j t n (by omega)
      have hβ := p.reg.β_pos j
      have hP := p.PR_pos (h.K_pos hm) t n
      have hR := p.ret_pos (h.K_pos hm (t + n + 1))
      rw [show t + (n + 1) = (t + n) + 1 by omega, h.euler j (t + n) (by omega), ih, ← mul_assoc,
        ← Real.mul_rpow (by positivity) (by positivity)]
      congr 2
      unfold PR
      rw [prod_range_succ, show t + 1 + n = t + n + 1 by omega]
      ring

end FinEq

/-- Resources at any capital above `m` exceed the smaller of that capital and
`Kg` by a fixed amount. -/
theorem flo_gain (p : Prim E lbar) (e : Edges E lbar m M Kg) :
    ∃ d : ℝ, 0 < d ∧ ∀ K, m ≤ K → min K Kg + d ≤ flo E lbar K := by
  have hg := e.gold_lt
  have hKg := e.Kg_pos
  set r := flo E lbar Kg / Kg - 1 with hr
  have hr0 : 0 < r := by rw [hr, sub_pos, one_lt_div hKg]; exact hg
  refine ⟨min (m * r) (flo E lbar Kg - Kg), lt_min (mul_pos e.m_pos hr0) (by linarith),
    fun K hK => ?_⟩
  have hK0 : 0 < K := lt_of_lt_of_le e.m_pos hK
  rcases le_total K Kg with h | h
  · rw [min_eq_left h]
    have hratio : flo E lbar Kg / Kg ≤ flo E lbar K / K := by
      have e1 : ∀ {x : ℝ}, 0 < x → flo E lbar x / x
          = (1 - E.P.γ - lbar) * (E.Y x / x) + (1 - E.P.δ) := by
        intro x hx; unfold flo; field_simp
      rw [e1 hKg, e1 hK0]
      have := mul_le_mul_of_nonneg_left (p.Y_anti hK0 h)
        (by linarith [p.levy, p.reg.α_pos] : 0 ≤ 1 - E.P.γ - lbar)
      linarith
    have h1 : K * (1 + r) ≤ flo E lbar K := by
      have := (le_div_iff₀ hK0).mp hratio
      rw [hr]; linarith
    have h2 : m * r ≤ K * r := mul_le_mul_of_nonneg_right hK hr0.le
    have := min_le_left (m * r) (flo E lbar Kg - Kg)
    linarith
  · rw [min_eq_right h]
    have := p.flo_mono hKg h
    have := min_le_right (m * r) (flo E lbar Kg - Kg)
    linarith

variable [Nonempty I]

omit [Nonempty I] in
/-- **Consumption never gets close to zero, whatever the horizon (PROVED).**
If it did, capital would climb past `Kg`. There no household wants
growing consumption, so consumption would stay near zero to the end. But
at the last date the households consume all resources. -/
theorem consumption_floor (p : Prim E lbar) (e : Edges E lbar m M Kg) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (T : ℕ) (K : ℕ → ℝ) (c : I → ℕ → ℝ), FinEq E m M T K c →
      ∀ t, t ≤ T → ε ≤ ∑ j, c j t := by
  obtain ⟨d, hd, hgain⟩ := flo_gain p e
  have hRm := p.ret_pos e.m_pos
  set G : ℝ := 1 + ∑ j, (E.P.β j * Rk E m) ^ (1 / E.σ j) with hG
  have hterm : ∀ j, 0 ≤ (E.P.β j * Rk E m) ^ (1 / E.σ j) := fun j =>
    Real.rpow_nonneg (mul_pos (p.reg.β_pos j) hRm).le _
  have hG1 : 1 ≤ G := by have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hterm j; linarith
  have hG0 : 0 < G := by linarith
  have hD : 0 < d / 2 := by linarith
  refine ⟨d / 2 * G ^ (-(Kg / (d / 2))), mul_pos hD (Real.rpow_pos_of_pos hG0 _),
    fun T K c h t ht => ?_⟩
  by_contra hlt
  push Not at hlt
  have hKp := h.K_pos e.m_pos
  -- the invariant
  have inv : ∀ n, t + n ≤ T →
      ∑ j, c j (t + n) ≤ d / 2 * G ^ (-(max 0 (Kg - K (t + n)) / (d / 2))) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine le_trans hlt.le (mul_le_mul_of_nonneg_left ?_ hD.le)
      refine Real.rpow_le_rpow_of_exponent_le hG1 (neg_le_neg ?_)
      exact div_le_div_of_nonneg_right (max_le e.Kg_pos.le (by linarith [hKp (t + 0)])) hD.le
    | succ n ih =>
      intro hn
      have ihn := ih (by omega)
      set s := t + n with hs
      have hsT : s < T := by omega
      rw [show t + (n + 1) = s + 1 by omega]
      have hC0 : 0 ≤ ∑ j, c j s := Finset.sum_nonneg fun j _ => (h.c_pos j s).le
      have hv0 : 0 ≤ max 0 (Kg - K s) := le_max_left _ _
      have hCd : ∑ j, c j s ≤ d / 2 := by
        refine le_trans ihn ?_
        have : G ^ (-(max 0 (Kg - K s) / (d / 2))) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hG1 (neg_nonpos.mpr (div_nonneg hv0 hD.le))
        nlinarith
      have hK1 : min (K s) Kg + d / 2 ≤ K (s + 1) := by
        have h1 := h.goods s hsT
        have h2 := p.fR_ge s (hKp s)
        have h3 := hgain (K s) (h.K_mem s).1
        linarith
      rcases le_total Kg (K (s + 1)) with hge | hle
      · -- past `Kg` consumption does not grow
        have hR : ∀ j, (E.P.β j * Rk E (K (s + 1))) ^ (1 / E.σ j) ≤ 1 := fun j => by
          refine Real.rpow_le_one (mul_pos (p.reg.β_pos j) (p.ret_pos (hKp _))).le ?_
            (one_div_pos.mpr (p.σ_pos j)).le
          exact le_trans (mul_le_mul_of_nonneg_left (p.ret_anti e.Kg_pos hge)
            (p.reg.β_pos j).le) (e.gold j)
        have h1 : ∑ j, c j (s + 1) ≤ ∑ j, c j s := Finset.sum_le_sum fun j _ => by
          rw [h.euler j s hsT]
          have := mul_le_mul_of_nonneg_right (hR j) (h.c_pos j s).le
          linarith
        rw [max_eq_left (by linarith : Kg - K (s + 1) ≤ 0)]
        simp only [zero_div, neg_zero, Real.rpow_zero, mul_one]
        linarith
      · -- below `Kg` capital gains `d/2` and consumption grows at most by `G`
        have hR : ∀ j, (E.P.β j * Rk E (K (s + 1))) ^ (1 / E.σ j) ≤ G := fun j => by
          have h1 : (E.P.β j * Rk E (K (s + 1))) ^ (1 / E.σ j) ≤ (E.P.β j * Rk E m) ^ (1 / E.σ j) :=
            Real.rpow_le_rpow (mul_pos (p.reg.β_pos j) (p.ret_pos (hKp _))).le
              (mul_le_mul_of_nonneg_left (p.ret_anti e.m_pos (h.K_mem _).1) (p.reg.β_pos j).le)
              (one_div_pos.mpr (p.σ_pos j)).le
          have h2 := Finset.single_le_sum (fun i _ => hterm i) (Finset.mem_univ j)
          linarith
        have h1 : ∑ j, c j (s + 1) ≤ G * ∑ j, c j s := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun j _ => by
            rw [h.euler j s hsT]
            exact mul_le_mul_of_nonneg_right (hR j) (h.c_pos j s).le
        have hKs : K s ≤ Kg := by
          by_contra hc
          push Not at hc
          rw [min_eq_right hc.le] at hK1
          linarith
        rw [min_eq_left hKs] at hK1
        rw [max_eq_right (by linarith : 0 ≤ Kg - K s)] at ihn
        rw [max_eq_right (by linarith : 0 ≤ Kg - K (s + 1))]
        calc ∑ j, c j (s + 1) ≤ G * ∑ j, c j s := h1
          _ ≤ G * (d / 2 * G ^ (-((Kg - K s) / (d / 2)))) := mul_le_mul_of_nonneg_left ihn hG0.le
          _ = d / 2 * G ^ (1 + -((Kg - K s) / (d / 2))) := by
              rw [Real.rpow_add hG0, Real.rpow_one]; ring
          _ ≤ d / 2 * G ^ (-((Kg - K (s + 1)) / (d / 2))) := by
              refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hG1 ?_) hD.le
              have : (Kg - K (s + 1)) / (d / 2) ≤ (Kg - K s) / (d / 2) - 1 := by
                rw [div_le_iff₀ hD, sub_mul, div_mul_cancel₀ _ hD.ne']
                linarith
              linarith
  have hT := inv (T - t) (by omega)
  rw [show t + (T - t) = T by omega, h.last] at hT
  have h1 := p.fR_ge T (hKp T)
  have h2 := hgain (K T) (h.K_mem T).1
  have h3 : 0 < min (K T) Kg := lt_min (hKp T) e.Kg_pos
  have h4 : G ^ (-(max 0 (Kg - K T) / (d / 2))) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hG1
      (neg_nonpos.mpr (div_nonneg (le_max_left _ _) hD.le))
  nlinarith

omit [Nonempty I] in
/-- **Products of returns have a floor that grows like `b^{-n}` (PROVED)**, for
any `b` above every patience. -/
theorem return_floor (p : Prim E lbar) (e : Edges E lbar m M Kg) {b : ℝ} (hb0 : 0 < b)
    (hb : ∀ j, E.P.β j ≤ b) :
    ∃ η : ℝ, 0 < η ∧ ∀ (T : ℕ) (K : ℕ → ℝ) (c : I → ℕ → ℝ), FinEq E m M T K c →
      ∀ t n, t + n ≤ T → η ≤ b ^ n * PR E K t n := by
  obtain ⟨ε, hε, hfl⟩ := consumption_floor p e
  set F := fhi E M with hF
  have hS : ContinuousAt (fun X : ℝ => ∑ j, X ^ (1 / E.σ j) * F) 0 :=
    tendsto_finsetSum _ fun j _ =>
      (Real.continuousAt_rpow_const 0 _ (Or.inr (one_div_pos.mpr (p.σ_pos j)).le)).mul_const F
  have hS0 : (∑ j, (0 : ℝ) ^ (1 / E.σ j) * F) = 0 :=
    Finset.sum_eq_zero fun j _ => by
      rw [Real.zero_rpow (one_div_pos.mpr (p.σ_pos j)).ne', zero_mul]
  have hev : ∀ᶠ X in 𝓝 (0 : ℝ), ∑ j, X ^ (1 / E.σ j) * F < ε :=
    hS.eventually_lt continuousAt_const (by rw [hS0]; exact hε)
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨η, hη, fun T K c h t n hn => ?_⟩
  by_contra hlt
  push Not at hlt
  have hP := p.PR_pos (h.K_pos e.m_pos) t n
  have hX : 0 < b ^ n * PR E K t n := by positivity
  have h1 := hball (y := b ^ n * PR E K t n) (by rw [Real.dist_eq, sub_zero, abs_of_pos hX]; exact hlt)
  have h2 := hfl T K c h (t + n) hn
  have h3 : ∑ j, c j (t + n) ≤ ∑ j, (b ^ n * PR E K t n) ^ (1 / E.σ j) * F := by
    refine Finset.sum_le_sum fun j _ => ?_
    rw [h.c_add p e.m_pos j t n hn]
    have hβ := p.reg.β_pos j
    refine mul_le_mul (Real.rpow_le_rpow (by positivity) ?_ (one_div_pos.mpr (p.σ_pos j)).le)
      (h.c_le p e.m_pos j (by omega)) (h.c_pos j t).le (Real.rpow_nonneg hX.le _)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hβ.le (hb j) n) hP.le
  linarith

omit [Nonempty I] in
/-- A product of discounted factors in terms of the product of returns. -/
theorem prodRho_eq (p : Prim E lbar) {K : ℕ → ℝ} (hK : ∀ t, 0 < K t) (j : I) (t : ℕ) :
    ∀ n, prodRho (E.σ j) (E.P.β j) (fun s => retG (capI E) (K s)) t n
      = (E.P.β j ^ n * PR E K t n ^ (1 - E.σ j)) ^ (1 / E.σ j)
  | 0 => by simp [prodRho, PR]
  | n + 1 => by
      have ih := prodRho_eq p hK j t n
      have hβ := p.reg.β_pos j
      have hP := p.PR_pos hK t n
      have hR : 0 < Rk E (K (t + 1 + n)) := p.ret_pos (hK _)
      have hP' := Real.rpow_pos_of_pos hP (1 - E.σ j)
      have hR' := Real.rpow_pos_of_pos hR (1 - E.σ j)
      have e1 : prodRho (E.σ j) (E.P.β j) (fun s => retG (capI E) (K s)) t (n + 1)
          = prodRho (E.σ j) (E.P.β j) (fun s => retG (capI E) (K s)) t n
            * rho (E.σ j) (E.P.β j) (fun s => retG (capI E) (K s)) (t + n) := by
        unfold prodRho; rw [prod_range_succ]
      rw [e1, ih, rho_eq, show t + n + 1 = t + 1 + n by omega]
      unfold rhoR
      rw [show retG (capI E) (K (t + 1 + n)) = Rk E (K (t + 1 + n)) from rfl,
        ← Real.mul_rpow (by positivity) (by positivity),
        show PR E K t (n + 1) = PR E K t n * Rk E (K (t + 1 + n)) by
          unfold PR; rw [prod_range_succ],
        Real.mul_rpow hP.le hR.le]
      congr 1
      ring

omit [Nonempty I] in
/-- If the product of returns is on the good side of `q x^{-n}`, the
discounted factors shrink like `x^n`. -/
theorem prodRho_le_of (p : Prim E lbar) {K : ℕ → ℝ} (hK : ∀ t, 0 < K t) (j : I) (t n : ℕ)
    {q x : ℝ} (hq : 0 < q) (hx : 0 < x) (hβx : E.P.β j ≤ x)
    (h : PR E K t n ^ (1 - E.σ j) ≤ (q * (x ^ n)⁻¹) ^ (1 - E.σ j)) :
    prodRho (E.σ j) (E.P.β j) (fun s => retG (capI E) (K s)) t n
      ≤ q ^ ((1 - E.σ j) / E.σ j) * x ^ n := by
  have hσ := p.σ_pos j
  have hβ := p.reg.β_pos j
  have hxn : 0 < x ^ n := pow_pos hx n
  have hP := Real.rpow_pos_of_pos (p.PR_pos hK t n) (1 - E.σ j)
  rw [prodRho_eq p hK j t n]
  have e1 : (q * (x ^ n)⁻¹) ^ (1 - E.σ j) = q ^ (1 - E.σ j) * (x ^ n)⁻¹ ^ (1 - E.σ j) :=
    Real.mul_rpow hq.le (inv_pos.mpr hxn).le
  have e2 : x ^ n * (x ^ n)⁻¹ ^ (1 - E.σ j) = (x ^ n) ^ (E.σ j) := by
    rw [Real.inv_rpow hxn.le, ← div_eq_mul_inv, pow_div_pow hxn]
  calc (E.P.β j ^ n * PR E K t n ^ (1 - E.σ j)) ^ (1 / E.σ j)
      ≤ (q ^ (1 - E.σ j) * (x ^ n) ^ (E.σ j)) ^ (1 / E.σ j) := by
        refine Real.rpow_le_rpow (by positivity) ?_ (one_div_pos.mpr hσ).le
        calc E.P.β j ^ n * PR E K t n ^ (1 - E.σ j)
            ≤ x ^ n * (q * (x ^ n)⁻¹) ^ (1 - E.σ j) :=
              mul_le_mul (pow_le_pow_left₀ hβ.le hβx n) h hP.le hxn.le
          _ = q ^ (1 - E.σ j) * (x ^ n * (x ^ n)⁻¹ ^ (1 - E.σ j)) := by rw [e1]; ring
          _ = _ := by rw [e2]
    _ = q ^ ((1 - E.σ j) / E.σ j) * x ^ n := by
        rw [Real.mul_rpow (Real.rpow_nonneg hq.le _) (Real.rpow_nonneg hxn.le _),
          pow_root hσ hxn, ← Real.rpow_mul hq.le, mul_one_div]

omit [Nonempty I] in
/-- With curvature below one, a household's own budget keeps its starting
consumption away from zero, whatever the horizon. -/
theorem start_floor (p : Prim E lbar) (e : Edges E lbar m M Kg) (j : I) (hσ1 : E.σ j < 1) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ (T : ℕ) (K : ℕ → ℝ) (c : I → ℕ → ℝ), FinEq E m M T K c → c0 ≤ c j 0 := by
  have hσ := p.σ_pos j
  have hβ := p.reg.β_pos j
  have hβ1 := p.β_lt_one j
  have hM : 0 < M := lt_of_lt_of_le p.reg.K0_pos e.le_M
  have hF : 0 < fhi E M := p.fhi_pos hM
  have hω : 0 < E.P.x0 j * capI E E.P.K0 := mul_pos (p.reg.x0_pos j) (p.capI_pos p.reg.K0_pos)
  set ω := E.P.x0 j * capI E E.P.K0
  set F := fhi E M
  have hFp := Real.rpow_pos_of_pos hF (1 - E.σ j)
  have hq : 0 < ω * (1 - E.P.β j) / F ^ (1 - E.σ j) :=
    div_pos (mul_pos hω (by linarith)) hFp
  refine ⟨(ω * (1 - E.P.β j) / F ^ (1 - E.σ j)) ^ (1 / E.σ j), Real.rpow_pos_of_pos hq _,
    fun T K c h => ?_⟩
  have hc := h.c_pos j 0
  have hKp := h.K_pos e.m_pos
  have hqc : 0 < (F / c j 0) ^ (E.σ j) := Real.rpow_pos_of_pos (div_pos hF hc) _
  have hbd : ∀ n, n ≤ T → prodRho (E.σ j) (E.P.β j) (fun s => retG (capI E) (K s)) 0 n
      ≤ (F / c j 0) ^ (1 - E.σ j) * E.P.β j ^ n := by
    intro n hn
    have h1 := prodRho_le_of p hKp j 0 n hqc hβ le_rfl (by
      refine Real.rpow_le_rpow (p.PR_pos hKp 0 n).le ?_ (by linarith)
      have h2 := h.c_add p e.m_pos j 0 n (by omega)
      have h3 := h.c_le p e.m_pos j (t := 0 + n) (by omega)
      have hX : 0 < E.P.β j ^ n * PR E K 0 n := mul_pos (pow_pos hβ n) (p.PR_pos hKp 0 n)
      have h4 : (E.P.β j ^ n * PR E K 0 n) ^ (1 / E.σ j) ≤ F / c j 0 := by
        rw [le_div_iff₀ hc, ← h2]; exact h3
      have h5 := Real.rpow_le_rpow (Real.rpow_nonneg hX.le _) h4 hσ.le
      rw [root_pow hσ hX] at h5
      rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hβ n)]
      linarith)
    rwa [← Real.rpow_mul (div_pos hF hc).le, mul_div_cancel₀ _ hσ.ne'] at h1
  have hsum : ∑ k ∈ range (T + 1), prodRho (E.σ j) (E.P.β j) (fun s => retG (capI E) (K s)) 0 k
      ≤ (F / c j 0) ^ (1 - E.σ j) * (1 - E.P.β j)⁻¹ := by
    calc _ ≤ ∑ k ∈ range (T + 1), (F / c j 0) ^ (1 - E.σ j) * E.P.β j ^ k :=
          Finset.sum_le_sum fun k hk => hbd k (by have := Finset.mem_range.mp hk; omega)
      _ ≤ _ := by
          rw [← Finset.mul_sum, ← tsum_geometric_of_lt_one hβ.le hβ1]
          exact mul_le_mul_of_nonneg_left (Summable.sum_le_tsum _
            (fun k _ => pow_nonneg hβ.le k) (summable_geometric_of_lt_one hβ.le hβ1))
            (Real.rpow_nonneg (div_pos hF hc).le _)
  have hw := le_trans (h.wealth j) (mul_le_mul_of_nonneg_left hsum hc.le)
  have hcs := Real.rpow_pos_of_pos hc (E.σ j)
  have key : ω * (1 - E.P.β j) / F ^ (1 - E.σ j) ≤ c j 0 ^ (E.σ j) := by
    rw [div_le_iff₀ hFp]
    have e1 : c j 0 * ((F / c j 0) ^ (1 - E.σ j) * (1 - E.P.β j)⁻¹)
        = c j 0 ^ (E.σ j) * F ^ (1 - E.σ j) * (1 - E.P.β j)⁻¹ := by
      rw [Real.div_rpow hF.le hc.le, ← pow_div_pow (γ := E.σ j) hc]; ring
    rw [e1, ← div_eq_mul_inv, le_div_iff₀ (by linarith)] at hw
    exact hw
  have := Real.rpow_le_rpow hq.le key (one_div_pos.mpr hσ).le
  rwa [pow_root hσ hc] at this

/-- **Each household's discounted factors have one summable bound for every
horizon (PROVED).** This replaces the assumed `k`. -/
theorem discount_bound (p : Prim E lbar) (e : Edges E lbar m M Kg) (j : I) (t : ℕ) :
    ∃ Z x : ℝ, 0 ≤ Z ∧ 0 ≤ x ∧ x < 1 ∧ ∀ (T : ℕ) (K : ℕ → ℝ) (c : I → ℕ → ℝ),
      FinEq E m M T K c → ∀ n, t + n ≤ T →
        prodRho (E.σ j) (E.P.β j) (fun s => retG (capI E) (K s)) t n ≤ Z * x ^ n := by
  have hσ := p.σ_pos j
  have hβ := p.reg.β_pos j
  rcases lt_or_gt_of_ne (p.σ_ne_one j) with hσ1 | hσ1
  · -- curvature below one: own consumption
    obtain ⟨c0, hc0, hst⟩ := start_floor p e j hσ1
    have hM : 0 < M := lt_of_lt_of_le p.reg.K0_pos e.le_M
    have hF : 0 < fhi E M := p.fhi_pos hM
    have hRM := p.ret_pos hM
    set ct : ℝ := (E.P.β j ^ t * Rk E M ^ t) ^ (1 / E.σ j) * c0 with hct
    have hct0 : 0 < ct := mul_pos (Real.rpow_pos_of_pos (by positivity) _) hc0
    have hq : 0 < (fhi E M / ct) ^ (E.σ j) := Real.rpow_pos_of_pos (div_pos hF hct0) _
    refine ⟨((fhi E M / ct) ^ (E.σ j)) ^ ((1 - E.σ j) / E.σ j), E.P.β j,
      Real.rpow_nonneg hq.le _, hβ.le, p.β_lt_one j, fun T K c h n hn => ?_⟩
    have hKp := h.K_pos e.m_pos
    refine prodRho_le_of p hKp j t n hq hβ le_rfl
      (Real.rpow_le_rpow (p.PR_pos hKp t n).le ?_ (by linarith))
    have hc := h.c_pos j t
    have hcl : ct ≤ c j t := by
      have h1 := h.c_add p e.m_pos j 0 t (by omega)
      rw [zero_add] at h1
      rw [h1, hct]
      refine mul_le_mul (Real.rpow_le_rpow (by positivity) ?_ (one_div_pos.mpr hσ).le)
        (hst T K c h) hc0.le (Real.rpow_nonneg (mul_pos (pow_pos hβ t) (p.PR_pos hKp 0 t)).le _)
      refine mul_le_mul_of_nonneg_left ?_ (pow_pos hβ t).le
      unfold PR
      calc Rk E M ^ t = ∏ _s ∈ range t, Rk E M := by rw [Finset.prod_const, Finset.card_range]
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hRM.le)
            fun s _ => p.ret_anti (hKp _) (h.K_mem _).2
    have h2 := h.c_add p e.m_pos j t n hn
    have h3 := h.c_le p e.m_pos j hn
    have hX : 0 < E.P.β j ^ n * PR E K t n := mul_pos (pow_pos hβ n) (p.PR_pos hKp t n)
    have h4 : (E.P.β j ^ n * PR E K t n) ^ (1 / E.σ j) ≤ fhi E M / ct := by
      rw [le_div_iff₀ hct0]
      calc _ ≤ (E.P.β j ^ n * PR E K t n) ^ (1 / E.σ j) * c j t :=
            mul_le_mul_of_nonneg_left hcl (Real.rpow_nonneg hX.le _)
        _ ≤ _ := by rw [← h2]; exact h3
    have h5 := Real.rpow_le_rpow (Real.rpow_nonneg hX.le _) h4 hσ.le
    rw [root_pow hσ hX] at h5
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hβ n)]
    linarith
  · -- curvature above one: the floor on returns
    obtain ⟨j0, -, hj0⟩ := Finset.exists_max_image Finset.univ E.P.β Finset.univ_nonempty
    have hb0 := p.reg.β_pos j0
    obtain ⟨η, hη, hfl⟩ := return_floor p e hb0 fun i => hj0 i (Finset.mem_univ i)
    refine ⟨η ^ ((1 - E.σ j) / E.σ j), E.P.β j0, Real.rpow_nonneg hη.le _, hb0.le, p.β_lt_one j0,
      fun T K c h n hn => ?_⟩
    have hKp := h.K_pos e.m_pos
    refine prodRho_le_of p hKp j t n hη hb0 (hj0 j (Finset.mem_univ j)) ?_
    refine Real.rpow_le_rpow_of_nonpos (mul_pos hη (inv_pos.mpr (pow_pos hb0 n))) ?_ (by linarith)
    rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos hb0 n)]
    linarith [hfl T K c h t n hn]

/-- **Human wealth has one summable bound for every horizon (PROVED).** -/
theorem wage_bound (p : Prim E lbar) (e : Edges E lbar m M Kg) :
    ∃ Z x : ℝ, 0 ≤ Z ∧ 0 ≤ x ∧ x < 1 ∧ ∀ (T : ℕ) (K : ℕ → ℝ) (c : I → ℕ → ℝ),
      FinEq E m M T K c → ∀ t n, t + n ≤ T →
        wg E (t + n) (K (t + n)) / PR E K t n ≤ Z * x ^ n := by
  obtain ⟨j0, -, hj0⟩ := Finset.exists_max_image Finset.univ E.P.β Finset.univ_nonempty
  have hb0 := p.reg.β_pos j0
  obtain ⟨η, hη, hfl⟩ := return_floor p e hb0 fun i => hj0 i (Finset.mem_univ i)
  have hM : 0 < M := lt_of_lt_of_le p.reg.K0_pos e.le_M
  have hF : 0 < fhi E M := p.fhi_pos hM
  refine ⟨fhi E M / η, E.P.β j0, (div_pos hF hη).le, hb0.le, p.β_lt_one j0,
    fun T K c h t n hn => ?_⟩
  have hKp := h.K_pos e.m_pos
  have hP := p.PR_pos hKp t n
  have hbn := pow_pos hb0 n
  have hw : wg E (t + n) (K (t + n)) ≤ fhi E M := by
    have h1 := p.fR_le (t + n) (hKp (t + n))
    have h2 := p.fhi_mono (hKp (t + n)) (h.K_mem (t + n)).2
    have h3 := p.capI_pos (hKp (t + n))
    unfold wg; linarith
  rw [div_le_iff₀ hP]
  calc wg E (t + n) (K (t + n)) ≤ fhi E M := hw
    _ = fhi E M / η * η := by field_simp
    _ ≤ fhi E M / η * (E.P.β j0 ^ n * PR E K t n) :=
        mul_le_mul_of_nonneg_left (hfl T K c h t n hn) (div_pos hF hη).le
    _ = _ := by ring

end Uniform

/-! ## The infinite horizon -/

section InfDefs

variable (E : Econ I κ J) (L : ℕ → ℝ)

/-- Human wealth along a path: the value of all future net wages. -/
noncomputable def HI (t : ℕ) : ℝ := ∑' k, wg E (t + k) (L (t + k)) / PR E L t k

/-- Starting wealth shares. -/
noncomputable def u0I (j : I) : ℝ :=
  (E.P.x0 j * capI E (L 0) + E.ℓ j * HI E L 0) / (capI E (L 0) + HI E L 0)

/-- Wealth shares. -/
noncomputable def thI (j : I) (t : ℕ) : ℝ :=
  u0I E L j * prL E L j t / ∑ i, u0I E L i * prL E L i t

/-- The wealth-weighted saved fraction. -/
noncomputable def BI (t : ℕ) : ℝ := ∑ j, thI E L j t * phiL E L j t

end InfDefs

/-- What the limit of finite equilibria satisfies. Nothing here mentions the field `shi`. -/
structure LimEq (E : Econ I κ J) (m M : ℝ) (L : ℕ → ℝ) : Prop where
  zero : L 0 = E.P.K0
  mem : ∀ t, L t ∈ Icc m M
  disc : ∀ j, SumHyp (E.σ j) (E.P.β j) (RL (capI E) L)
  hsum : ∀ t, Summable fun k => wg E (t + k) (L (t + k)) / PR E L t k
  law : ∀ t, L (t + 1)
    = BI E L t * fR E t (L t) - (1 - BI E L t) * (HI E L (t + 1) / Rk E (L (t + 1)))
  hbd : ∃ hb, 0 ≤ hb ∧ ∀ t, HI E L t ≤ hb * capI E (L t)

section Limit

variable [Nonempty I] {E : Econ I κ J} {lbar m M Kg : ℝ} (p : Prim E lbar)
  (e : Edges E lbar m M Kg)
  {T : ℕ → ℕ} (hT : Tendsto T atTop atTop) {Kv : ∀ n, Fin (T n) → ℝ}
  (hF : ∀ n, FinEq E m M (T n) (kPath E.P (Kv n)) (cU E (Kv n))) {L : ℕ → ℝ}
  (hL : ∀ t, Tendsto (fun n => kPath E.P (Kv n) t) atTop (𝓝 (L t)))
include p e hF hL

omit [Nonempty I] p e in
theorem lim_mem (t : ℕ) : L t ∈ Icc m M :=
  isClosed_Icc.mem_of_tendsto (hL t) (Eventually.of_forall fun n => (hF n).K_mem t)

omit [Nonempty I] p in
theorem lim_pos (t : ℕ) : 0 < L t := lt_of_lt_of_le e.m_pos (lim_mem hF hL t).1

omit [Nonempty I] p in
theorem tendsto_comp {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) (t : ℕ) :
    Tendsto (fun n => f (kPath E.P (Kv n) t)) atTop (𝓝 (f (L t))) :=
  ((hf.continuousAt (Ioi_mem_nhds (lim_pos e hF hL t))).tendsto).comp (hL t)

omit [Nonempty I] in
theorem tendsto_PR (t k : ℕ) :
    Tendsto (fun n => PR E (kPath E.P (Kv n)) t k) atTop (𝓝 (PR E L t k)) :=
  tendsto_finsetProd _ fun s _ => tendsto_comp e hF hL p.ret_cont (t + 1 + s)

omit [Nonempty I] in
theorem tendsto_disc (j : I) (t k : ℕ) :
    Tendsto (fun n => prodRho (E.σ j) (E.P.β j) (fun s => retG (capI E) (kPath E.P (Kv n) s)) t k)
      atTop (𝓝 (prodRho (E.σ j) (E.P.β j) (RL (capI E) L) t k)) := by
  refine tendsto_finsetProd _ fun s _ => ?_
  rw [show rho (E.σ j) (E.P.β j) (RL (capI E) L) (t + s) = rhoR E.P E.σ j (Rk E (L (t + s + 1)))
    from rho_eq L j (t + s)]
  simp only [rho_eq]
  have hc : ContinuousOn (fun K => rhoR E.P E.σ j (Rk E K)) (Ioi 0) :=
    (rhoR_contOn p.reg E.σ j).comp p.ret_cont fun K hK => mem_Ioi.mpr (p.ret_pos hK)
  exact tendsto_comp e hF hL hc (t + s + 1)

omit [Nonempty I] in
theorem tendsto_wterm (t k : ℕ) :
    Tendsto (fun n => wg E (t + k) (kPath E.P (Kv n) (t + k)) / PR E (kPath E.P (Kv n)) t k) atTop
      (𝓝 (wg E (t + k) (L (t + k)) / PR E L t k)) :=
  (tendsto_comp e hF hL (p.wg_cont (t + k)) (t + k)).div (tendsto_PR p e hF hL t k)
    (p.PR_pos (lim_pos e hF hL) t k).ne'

include hT in
/-- The discounted factors along the limit are summable. -/
theorem lim_sumHyp (j : I) : SumHyp (E.σ j) (E.P.β j) (RL (capI E) L) := by
  have hR : ∀ t, 0 < RL (capI E) L t := fun t => p.ret_pos (lim_pos e hF hL t)
  refine ⟨p.σ_pos j, p.σ_ne_one j, p.reg.β_pos j, hR, fun t => ?_⟩
  obtain ⟨Z, x, hZ, hx0, hx1, hbd⟩ := discount_bound p e j t
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    ((summable_geometric_of_lt_one hx0 hx1).mul_left Z)
  · unfold prodRho rho
    refine Finset.prod_nonneg fun s _ => Real.rpow_nonneg ?_ _
    rw [kapT_eq]
    exact (mul_pos (p.reg.β_pos j) (Real.rpow_pos_of_pos (hR _) _)).le
  · refine le_of_tendsto (tendsto_disc p e hF hL j t n) ?_
    filter_upwards [hT.eventually_ge_atTop (t + n)] with i hi
    exact hbd _ _ _ (hF i) n hi

include hT in
theorem lim_hsum (t : ℕ) : Summable fun k => wg E (t + k) (L (t + k)) / PR E L t k := by
  obtain ⟨Z, x, hZ, hx0, hx1, hbd⟩ := wage_bound p e
  have hp := lim_pos e hF hL
  refine Summable.of_nonneg_of_le
    (fun n => (div_pos (p.wg_pos _ (hp _)) (p.PR_pos hp t n)).le) (fun n => ?_)
    ((summable_geometric_of_lt_one hx0 hx1).mul_left Z)
  refine le_of_tendsto (tendsto_wterm p e hF hL t n) ?_
  filter_upwards [hT.eventually_ge_atTop (t + n)] with i hi
  exact hbd _ _ _ (hF i) t n hi

include hT in
/-- Human wealth converges (Tannery). -/
theorem tendsto_HT (t : ℕ) : Tendsto (fun n => HT E (Kv n) t) atTop (𝓝 (HI E L t)) := by
  obtain ⟨Z, x, hZ, hx0, hx1, hbd⟩ := wage_bound p e
  let f : ℕ → ℕ → ℝ := fun n k => if k < T n - t + 1 then
    wg E (t + k) (kPath E.P (Kv n) (t + k)) / PR E (kPath E.P (Kv n)) t k else 0
  have hf : ∀ᶠ n in atTop, (∑' k, f n k) = HT E (Kv n) t := by
    refine Eventually.of_forall fun n => ?_
    unfold HT
    rw [HU_eq_sum, tsum_eq_sum (s := range (T n - t + 1))]
    · exact Finset.sum_congr rfl fun k hk => ite_eq_left (Finset.mem_range.mp hk)
    · exact fun k hk => ite_eq_right fun h => hk (Finset.mem_range.mpr h)
  refine Tendsto.congr' hf (tendsto_tsum_of_dominated_convergence (bound := fun k => Z * x ^ k)
    ((summable_geometric_of_lt_one hx0 hx1).mul_left Z) (fun k => ?_) ?_)
  · refine (tendsto_wterm p e hF hL t k).congr' ?_
    filter_upwards [hT.eventually_ge_atTop (t + k)] with n hn
    exact (ite_eq_left (by omega)).symm
  · filter_upwards [hT.eventually_ge_atTop t] with n hn k
    simp only [f]
    split_ifs with h
    · have hp := (hF n).K_pos e.m_pos
      rw [Real.norm_of_nonneg (div_pos (p.wg_pos _ (hp _)) (p.PR_pos hp t k)).le]
      exact hbd _ _ _ (hF n) t k (by omega)
    · rw [norm_zero]; exact mul_nonneg hZ (pow_nonneg hx0 k)

include hT in
/-- The value coefficients converge (Tannery). -/
theorem tendsto_zU (j : I) (t : ℕ) :
    Tendsto (fun n => zR E.P (capI E) E.σ (Kv n) j (T n - t) t) atTop
      (𝓝 (z (E.σ j) (E.P.β j) (RL (capI E) L) t)) := by
  obtain ⟨Z, x, hZ, hx0, hx1, hbd⟩ := discount_bound p e j t
  let f : ℕ → ℕ → ℝ := fun n k => if k < T n - t + 1 then
    prodRho (E.σ j) (E.P.β j) (fun s => retG (capI E) (kPath E.P (Kv n) s)) t k else 0
  have hf : ∀ᶠ n in atTop, (∑' k, f n k) = zR E.P (capI E) E.σ (Kv n) j (T n - t) t := by
    refine Eventually.of_forall fun n => ?_
    rw [zR_eq_sum, tsum_eq_sum (s := range (T n - t + 1))]
    · exact Finset.sum_congr rfl fun k hk => ite_eq_left (Finset.mem_range.mp hk)
    · exact fun k hk => ite_eq_right fun h => hk (Finset.mem_range.mpr h)
  refine Tendsto.congr' hf (tendsto_tsum_of_dominated_convergence (bound := fun k => Z * x ^ k)
    ((summable_geometric_of_lt_one hx0 hx1).mul_left Z) (fun k => ?_) ?_)
  · refine (tendsto_disc p e hF hL j t k).congr' ?_
    filter_upwards [hT.eventually_ge_atTop (t + k)] with n hn
    exact (ite_eq_left (by omega)).symm
  · filter_upwards [hT.eventually_ge_atTop t] with n hn k
    simp only [f]
    split_ifs with h
    · have hp := (hF n).K_pos e.m_pos
      rw [Real.norm_of_nonneg]
      · exact hbd _ _ _ (hF n) k (by omega)
      · rw [prodRho_eq p hp]
        exact Real.rpow_nonneg (mul_pos (pow_pos (p.reg.β_pos j) _)
          (Real.rpow_pos_of_pos (p.PR_pos hp t k) _)).le _
    · rw [norm_zero]; exact mul_nonneg hZ (pow_nonneg hx0 k)

include hT in
theorem tendsto_phiU (j : I) (t : ℕ) :
    Tendsto (fun n => phi E (Kv n) j t) atTop (𝓝 (phiL E L j t)) := by
  have H := lim_sumHyp p e hT hF hL j
  have hz := tendsto_zU p e hT hF hL j t
  have hlim : phiL E L j t = 1 - 1 / z (E.σ j) (E.P.β j) (RL (capI E) L) t := H.sOpt_eq t
  rw [hlim]
  refine (tendsto_const_nhds.sub (tendsto_const_nhds.div hz (H.z_pos t).ne')).congr' ?_
  filter_upwards [hT.eventually_gt_atTop t] with n hn
  have hp := (hF n).K_pos e.m_pos
  obtain ⟨h1, h2⟩ := phiU_eq (E := E) (Kv := Kv n) j hn
  have hz0 := lt_of_lt_of_le one_pos (zR_one_le p hp j (T n - t) t)
  show 1 - 1 / zR E.P (capI E) E.σ (Kv n) j (T n - t) t = _
  rw [h1, eq_div_iff hz0.ne', sub_mul, one_mul, one_div, inv_mul_cancel₀ hz0.ne']
  linarith

include hT in
omit [Nonempty I] in
theorem HI_pos [Nonempty I] (t : ℕ) : 0 < HI E L t := by
  have hp := lim_pos e hF hL
  exact (lim_hsum p e hT hF hL t).tsum_pos
    (fun k => (div_pos (p.wg_pos _ (hp _)) (p.PR_pos hp t k)).le) 0
    (div_pos (p.wg_pos _ (hp _)) (p.PR_pos hp t 0))

include hT in
theorem lim_u0_pos (j : I) : 0 < u0I E L j := by
  have h1 := p.capI_pos (lim_pos e hF hL 0)
  have h2 := HI_pos p e hT hF hL 0
  exact div_pos (add_pos_of_pos_of_nonneg (mul_pos (p.reg.x0_pos j) h1)
    (mul_nonneg (p.ℓ_nonneg j) h2.le)) (by linarith)

include hT in
theorem tendsto_u0 (j : I) : Tendsto (fun n => u0 E (Kv n) j) atTop (𝓝 (u0I E L j)) := by
  have h1 := tendsto_comp e hF hL p.capI_cont 0
  have h2 := tendsto_HT p e hT hF hL 0
  refine ((tendsto_const_nhds.mul h1).add (tendsto_const_nhds.mul h2)).div (h1.add h2) ?_
  have := p.capI_pos (lim_pos e hF hL 0)
  have := HI_pos p e hT hF hL 0
  linarith

include hT in
theorem lim_prL_pos (j : I) (t : ℕ) : 0 < prL E L j t :=
  Finset.prod_pos fun u _ => (lim_sumHyp p e hT hF hL j).sOpt_pos u

include hT in
theorem tendsto_thU (j : I) (t : ℕ) :
    Tendsto (fun n => thU E (Kv n) j t) atTop (𝓝 (thI E L j t)) := by
  have hpr : ∀ i, Tendsto (fun n => pr E (Kv n) i t) atTop (𝓝 (prL E L i t)) := fun i =>
    tendsto_finsetProd _ fun u _ => tendsto_phiU p e hT hF hL i u
  refine ((tendsto_u0 p e hT hF hL j).mul (hpr j)).div
    (tendsto_finsetSum _ fun i _ => (tendsto_u0 p e hT hF hL i).mul (hpr i)) ?_
  exact (Finset.sum_pos (fun i _ => mul_pos (lim_u0_pos p e hT hF hL i)
    (lim_prL_pos p e hT hF hL i t)) Finset.univ_nonempty).ne'

include hT in
/-- **The limit of finite equilibria (PROVED).** -/
theorem lim_eq : LimEq E m M L := by
  have hp := lim_pos e hF hL
  refine ⟨?_, lim_mem hF hL, lim_sumHyp p e hT hF hL, lim_hsum p e hT hF hL, fun t => ?_, ?_⟩
  · exact tendsto_nhds_unique (hL 0) (by
      simp only [(hF _).K_zero]; exact tendsto_const_nhds)
  · have hB : Tendsto (fun n => BU E (Kv n) t) atTop (𝓝 (BI E L t)) :=
      tendsto_finsetSum _ fun j _ => (tendsto_thU p e hT hF hL j t).mul
        (tendsto_phiU p e hT hF hL j t)
    have hr : Tendsto (fun n => rawU E (Kv n) t) atTop
        (𝓝 (BI E L t * fR E t (L t) - (1 - BI E L t) * (HI E L (t + 1) / Rk E (L (t + 1))))) :=
      (hB.mul (tendsto_comp e hF hL (p.fR_cont t) t)).sub ((tendsto_const_nhds.sub hB).mul
        ((tendsto_HT p e hT hF hL (t + 1)).div (tendsto_comp e hF hL p.ret_cont (t + 1))
          (p.ret_pos (hp (t + 1))).ne'))
    refine tendsto_nhds_unique (hL (t + 1)) (hr.congr' ?_)
    filter_upwards [hT.eventually_gt_atTop t] with n hn
    have h1 := (hF n).goods t hn
    rw [cU_sum p ((hF n).K_pos e.m_pos) hn] at h1
    linarith
  · obtain ⟨Z, x, hZ, hx0, hx1, hbd⟩ := wage_bound p e
    have hm := p.capI_pos e.m_pos
    have hZ' : 0 ≤ Z * (1 - x)⁻¹ := mul_nonneg hZ (inv_nonneg.mpr (by linarith))
    refine ⟨Z * (1 - x)⁻¹ / capI E m, (div_nonneg hZ' hm.le), fun t => ?_⟩
    have h1 : HI E L t ≤ Z * (1 - x)⁻¹ := by
      rw [← tsum_geometric_of_lt_one hx0 hx1, ← tsum_mul_left]
      refine (lim_hsum p e hT hF hL t).tsum_le_tsum (fun n => ?_)
        ((summable_geometric_of_lt_one hx0 hx1).mul_left Z)
      refine le_of_tendsto (tendsto_wterm p e hF hL t n) ?_
      filter_upwards [hT.eventually_ge_atTop (t + n)] with i hi
      exact hbd _ _ _ (hF i) t n hi
    have h2 : capI E m ≤ capI E (L t) := by
      have h3 := (lim_mem hF hL t).1
      unfold capI
      have := mul_le_mul_of_nonneg_left (p.Y_mono e.m_pos h3) p.reg.α_pos.le
      have := mul_le_mul_of_nonneg_left h3 p.one_sub_delta
      linarith
    calc HI E L t ≤ Z * (1 - x)⁻¹ := h1
      _ = Z * (1 - x)⁻¹ / capI E m * capI E m := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (div_nonneg hZ' hm.le)

end Limit

/-- **The limit exists (PROVED)**, from the edges alone. -/
theorem limEq_exists [Nonempty I] {E : Econ I κ J} {lbar m M Kg : ℝ} (p : Prim E lbar)
    (e : Edges E lbar m M Kg) : ∃ L, LimEq E m M L := by
  choose Kv hbox hfix using Psi_fixed p e
  have hF : ∀ T, FinEq E m M T (kPath E.P (Kv T)) (cU E (Kv T)) := fun T =>
    finEq_of_fixed p e (hbox T) (hfix T)
  have hbd : ∀ T t, |kPath E.P (Kv T) t| ≤ M := fun T t => by
    have := (hF T).K_mem t
    rw [abs_le]; constructor <;> linarith [e.m_pos, this.1, this.2]
  obtain ⟨φ, L, hφ, hL⟩ := StochasticCRRAInfinite.diagonal_subsequence hbd
  exact ⟨L, lim_eq (Kv := fun n => Kv (φ n)) p e hφ.tendsto_atTop (fun n => hF (φ n)) hL⟩

/-! ## The limit path in the terms of the single chain -/

/-- An equilibrium path in the terms of `CompleteLoopOneChain`, with no range or `k`. -/
structure Good (E : Econ I κ J) (lbar : ℝ) (L : ℕ → ℝ) : Prop where
  p : Prim E lbar
  zero : L 0 = E.P.K0
  pos : ∀ t, 0 < L t
  disc : ∀ j, SumHyp (E.σ j) (E.P.β j) (RL (capI E) L)
  hh : ∀ t, 0 ≤ hI E L t
  hrec : ∀ t, hI E L t = cI E L t + L (t + 1) / capI E (L t) * hI E L (t + 1)
  law : ∀ t, L (t + 1) = BtL E L t / (1 + (1 - BtL E L t) * hI E L (t + 1)) * fL E L t

section Bridge

variable {E : Econ I κ J} {lbar m M : ℝ} {L : ℕ → ℝ}

/-- Each term of the chain's human wealth ratio is a discounted net wage over capital income. -/
theorem hI_term (p : Prim E lbar) (hp : ∀ t, 0 < L t) (t k : ℕ) :
    cI E L (t + k) * ∏ u ∈ range k, qI E L (t + u)
      = wg E (t + k) (L (t + k)) / PR E L t k / capI E (L t) := by
  have hq : ∀ u, qI E L u = L (u + 1) / capI E (L u) := by
    intro u
    have hf := p.fR_pos u (hp u)
    have hc := p.capI_pos (hp u)
    unfold qI sS fL aL aR
    field_simp
  have hprod : ∀ k, (∏ u ∈ range k, qI E L (t + u)) / capI E (L (t + k))
      = 1 / (PR E L t k * capI E (L t)) := by
    intro k
    induction k with
    | zero => simp [PR]
    | succ k ih =>
      have hc := p.capI_pos (hp (t + k))
      have hc' := p.capI_pos (hp (t + (k + 1)))
      have hR := p.ret_pos (hp (t + (k + 1)))
      have hm' := Prim.ret_mul (E := E) (hp (t + (k + 1)))
      rw [prod_range_succ, hq, show PR E L t (k + 1) = PR E L t k * Rk E (L (t + (k + 1))) by
        unfold PR; rw [prod_range_succ, show t + 1 + k = t + (k + 1) by omega]]
      calc (∏ u ∈ range k, qI E L (t + u)) * (L (t + k + 1) / capI E (L (t + k)))
            / capI E (L (t + (k + 1)))
          = (∏ u ∈ range k, qI E L (t + u)) / capI E (L (t + k))
            * (L (t + (k + 1)) / capI E (L (t + (k + 1)))) := by
              rw [show t + k + 1 = t + (k + 1) by omega]; ring
        _ = 1 / (PR E L t k * capI E (L t)) * (1 / Rk E (L (t + (k + 1)))) := by
              rw [ih]; congr 1
              rw [div_eq_div_iff hc'.ne' hR.ne', one_mul, mul_comm]; exact hm'
        _ = _ := by field_simp
  have hc := p.capI_pos (hp (t + k))
  have hf := p.fR_pos (t + k) (hp (t + k))
  have h1 : cI E L (t + k) = wg E (t + k) (L (t + k)) / capI E (L (t + k)) := by
    unfold cI aL aR wg; field_simp
  calc cI E L (t + k) * ∏ u ∈ range k, qI E L (t + u)
      = wg E (t + k) (L (t + k)) * ((∏ u ∈ range k, qI E L (t + u)) / capI E (L (t + k))) := by
        rw [h1]; ring
    _ = _ := by rw [hprod]; field_simp

/-- The chain's human wealth ratio is the value of future net wages over capital income. -/
theorem hI_eq (p : Prim E lbar) (hp : ∀ t, 0 < L t) (t : ℕ) :
    hI E L t = HI E L t / capI E (L t) := by
  unfold hI HI
  rw [← tsum_div_const]
  exact tsum_congr fun k => hI_term p hp t k

/-- Human wealth is this date's net wage plus next date's human wealth discounted. -/
theorem HI_rec (h : LimEq E m M L) (t : ℕ) :
    HI E L t = wg E t (L t) + HI E L (t + 1) / Rk E (L (t + 1)) := by
  unfold HI
  rw [(h.hsum t).tsum_eq_zero_add, ← tsum_div_const]
  congr 1
  · simp [PR]
  · refine tsum_congr fun k => ?_
    rw [PR_succ', show t + 1 + k = t + (k + 1) by omega, div_div, mul_comm]

/-- **The limit is an equilibrium path of the single chain (PROVED).** -/
theorem good_of_lim (p : Prim E lbar) (h : LimEq E m M L) (hm : 0 < m) :
    Good E lbar L := by
  have hp : ∀ t, 0 < L t := fun t => lt_of_lt_of_le hm (h.mem t).1
  have hH : ∀ t, 0 ≤ HI E L t := fun t => tsum_nonneg fun k =>
    (div_pos (p.wg_pos _ (hp _)) (p.PR_pos hp t k)).le
  have he := hI_eq p hp
  have hq : ∀ t, HI E L (t + 1) / Rk E (L (t + 1)) = L (t + 1) * hI E L (t + 1) := by
    intro t
    rw [he (t + 1), ← Prim.ret_mul (hp (t + 1))]
    have := p.ret_pos (hp (t + 1))
    have := hp (t + 1)
    field_simp
  have hu : ∀ j, u0I E L j = th0L E L j := by
    intro j
    have hc := p.capI_pos (hp 0)
    have := hH 0
    unfold u0I th0L
    rw [he 0, div_eq_div_iff (by linarith) (by positivity)]
    field_simp
  have hB : ∀ t, BI E L t = BtL E L t := by
    intro t
    unfold BI BtL thI thL MnL
    simp only [hu]
  have hh : ∀ t, 0 ≤ hI E L t := fun t => by
    rw [he]; exact div_nonneg (hH t) (p.capI_pos (hp t)).le
  refine ⟨p, h.zero, hp, h.disc, hh, fun t => ?_, fun t => ?_⟩
  · have hc := p.capI_pos (hp t)
    have hf := p.fR_pos t (hp t)
    rw [he t, HI_rec h t, hq t]
    unfold cI aL aR wg
    field_simp
  · have h1 := h.law t
    rw [hq t, hB t] at h1
    have h2 : L (t + 1) * (1 + (1 - BtL E L t) * hI E L (t + 1)) = BtL E L t * fR E t (L t) := by
      linarith
    have hne : 1 + (1 - BtL E L t) * hI E L (t + 1) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h2
      have hf := p.fR_pos t (hp t)
      have hB0 : BtL E L t = 0 := by
        rcases mul_eq_zero.mp h2.symm with h | h
        · exact h
        · exact absurd h hf.ne'
      rw [hB0] at h0
      linarith [hh (t + 1)]
    unfold fL
    rw [div_mul_eq_mul_div, eq_div_iff hne]
    exact h2

end Bridge

section House

variable {E : Econ I κ J} {lbar : ℝ} {L : ℕ → ℝ} (G : Good E lbar L)
include G

theorem fL_pos (t : ℕ) : 0 < fL E L t := G.p.fR_pos t (G.pos t)

theorem aL_pos (t : ℕ) : 0 < aL E L t := G.p.aR_pos t (G.pos t)

theorem RL1_pos (t : ℕ) : 0 < RL1 E L t := G.p.ret_pos (G.pos t)

theorem phiL_pos' (j : I) (t : ℕ) : 0 < phiL E L j t := (G.disc j).sOpt_pos t

theorem phiL_lt (j : I) (t : ℕ) : phiL E L j t < 1 := (G.disc j).sOpt_lt_one t

variable [Nonempty I]

omit [Nonempty I] in
theorem capI_eq (t : ℕ) : capI E (L t) = aL E L t * fL E L t := by
  unfold aL fL aR; field_simp [(G.p.fR_pos t (G.pos t)).ne']

omit [Nonempty I] in
theorem RL1_mul (t : ℕ) : RL1 E L t * L t = capI E (L t) := by
  unfold RL1 retG; field_simp [(G.pos t).ne']

omit [Nonempty I] in
/-- The ratio of total wealth to capital income: `g_t = (1 + s_t h_{t+1})/a_t`. -/
theorem g_rec (t : ℕ) :
    aL E L t * (1 + hI E L t) = 1 + L (t + 1) / fL E L t * hI E L (t + 1) := by
  have hf := (fL_pos G t).ne'
  have ha := (aL_pos G t).ne'
  rw [G.hrec t, capI_eq G t]
  unfold cI
  field_simp
  ring

omit [Nonempty I] in
theorem th0L_pos' (j : I) : 0 < th0L E L j := by
  have h := G.hh 0
  exact div_pos (add_pos_of_pos_of_nonneg (G.p.reg.x0_pos j) (mul_nonneg (G.p.ℓ_nonneg j) h))
    (by linarith)

omit [Nonempty I] in
theorem th0L_sum : ∑ i, th0L E L i = 1 := by
  have hh0 := G.hh 0
  unfold th0L
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul, G.p.reg.x0_sum, G.p.ℓ_sum]
  field_simp [show 1 + hI E L 0 ≠ 0 by linarith]

omit [Nonempty I] in
theorem prL_pos' (j : I) (t : ℕ) : 0 < prL E L j t :=
  Finset.prod_pos fun u _ => phiL_pos' G j u

theorem MnL_pos' (t : ℕ) : 0 < MnL E L t :=
  Finset.sum_pos (fun j _ => mul_pos (th0L_pos' G j) (prL_pos' G j t)) Finset.univ_nonempty

theorem thL_pos (j : I) (t : ℕ) : 0 < thL E L j t :=
  div_pos (mul_pos (th0L_pos' G j) (prL_pos' G j t)) (MnL_pos' G t)

theorem thL_sum (t : ℕ) : ∑ j, thL E L j t = 1 := by
  unfold thL; rw [← Finset.sum_div]; exact div_self (MnL_pos' G t).ne'

theorem thL_succ (j : I) (t : ℕ) :
    thL E L j (t + 1) * BtL E L t = thL E L j t * phiL E L j t := by
  have hB : BtL E L t = MnL E L (t + 1) / MnL E L t := by
    unfold BtL thL MnL prL
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by rw [Finset.prod_range_succ]; ring
  rw [hB]
  unfold thL prL
  have h1 := (MnL_pos' G t).ne'
  have h2 := (MnL_pos' G (t + 1)).ne'
  rw [Finset.prod_range_succ]
  field_simp

theorem BtL_mem (t : ℕ) : 0 < BtL E L t ∧ BtL E L t < 1 := by
  constructor
  · exact Finset.sum_pos (fun j _ => mul_pos (thL_pos G j t) (phiL_pos' G j t))
      Finset.univ_nonempty
  · rw [← thL_sum G t]
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => by
      have := mul_lt_mul_of_pos_left (phiL_lt G j t) (thL_pos G j t)
      linarith

theorem settle (t : ℕ) :
    L (t + 1) * (1 + hI E L (t + 1))
      = BtL E L t * (fL E L t + L (t + 1) * hI E L (t + 1)) := by
  have hB := (BtL_mem G t).2
  have hh := G.hh (t + 1)
  have hd : 0 < 1 + (1 - BtL E L t) * hI E L (t + 1) := by nlinarith
  have h := G.law t
  rw [div_mul_eq_mul_div, eq_div_iff hd.ne'] at h
  linarith

omit [Nonempty I] in
theorem OmL_eq (t : ℕ) : OmL E L t = fL E L t + L (t + 1) * hI E L (t + 1) := by
  have hg := g_rec G t
  have hf := (fL_pos G t).ne'
  unfold OmL
  calc aL E L t * fL E L t * (1 + hI E L t) = (aL E L t * (1 + hI E L t)) * fL E L t := by ring
    _ = _ := by rw [hg]; field_simp

/-- **Total wealth grows at the return times the wealth-weighted saved fraction.** -/
theorem OmL_succ (t : ℕ) : OmL E L (t + 1) = RL1 E L (t + 1) * BtL E L t * OmL E L t := by
  have e : OmL E L (t + 1) = capI E (L (t + 1)) * (1 + hI E L (t + 1)) := by
    unfold OmL; rw [capI_eq G]
  rw [e, ← RL1_mul G (t + 1), OmL_eq G t]
  have := settle G t
  calc RL1 E L (t + 1) * L (t + 1) * (1 + hI E L (t + 1))
      = RL1 E L (t + 1) * (L (t + 1) * (1 + hI E L (t + 1))) := by ring
    _ = _ := by rw [this]; ring

/-- **Each household's wealth grows at `φ_{j,t} R_{t+1}`.** -/
theorem Omj_succ (j : I) (t : ℕ) :
    thL E L j (t + 1) * OmL E L (t + 1)
      = phiL E L j t * RL1 E L (t + 1) * (thL E L j t * OmL E L t) := by
  rw [OmL_succ G t]
  calc thL E L j (t + 1) * (RL1 E L (t + 1) * BtL E L t * OmL E L t)
      = RL1 E L (t + 1) * (thL E L j (t + 1) * BtL E L t) * OmL E L t := by ring
    _ = _ := by rw [thL_succ G j t]; ring

omit [Nonempty I] in
/-- **Human wealth is the value of net wages.** -/
theorem HhL_succ (t : ℕ) : HhL E L (t + 1) = RL1 E L (t + 1) * (HhL E L t - WwL E L t) := by
  have e : HhL E L (t + 1) = capI E (L (t + 1)) * hI E L (t + 1) := by
    unfold HhL; rw [capI_eq G]
  have e2 : HhL E L t - WwL E L t = OmL E L t - fL E L t := by
    unfold HhL WwL OmL; rw [capI_eq G]; ring
  rw [e, e2, OmL_eq G t, ← RL1_mul G (t + 1)]
  ring

omit [Nonempty I] in
theorem HhL_nonneg (t : ℕ) : 0 ≤ HhL E L t :=
  mul_nonneg (mul_pos (aL_pos G t) (fL_pos G t)).le (G.hh t)

omit [Nonempty I] in
theorem RFjL (j : I) (t : ℕ) :
    RL1 E L t * FjL E L j t = thL E L j t * OmL E L t - E.ℓ j * HhL E L t := by
  unfold FjL; field_simp [(RL1_pos G t).ne']

/-- **The budget:** `c_{j,t} + F_{j,t+1} = R_t F_{j,t} + ℓ_j W_t`. -/
theorem budgetL (j : I) (t : ℕ) :
    cjL E L j t + FjL E L j (t + 1) = RL1 E L t * FjL E L j t + E.ℓ j * WwL E L t := by
  have hF : FjL E L j (t + 1)
      = phiL E L j t * (thL E L j t * OmL E L t) - E.ℓ j * (HhL E L t - WwL E L t) := by
    unfold FjL
    rw [Omj_succ G, HhL_succ G]
    field_simp [(RL1_pos G (t + 1)).ne']
  rw [hF, RFjL G]
  unfold cjL
  ring

/-- **Claims clear.** -/
theorem claimsL (t : ℕ) : ∑ j, FjL E L j t = L t := by
  unfold FjL
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    thL_sum G, G.p.ℓ_sum, div_eq_iff (RL1_pos G t).ne', mul_comm (L t), RL1_mul G,
    capI_eq G]
  unfold OmL HhL
  ring

omit [Nonempty I] in
/-- **Claims start at `x0_j K0`.** -/
theorem FjL_zero (j : I) : FjL E L j 0 = E.P.x0 j * E.P.K0 := by
  have hsum := th0L_sum G
  have hth : thL E L j 0 = th0L E L j := by simp [thL, prL, MnL, hsum]
  have hR := RL1_mul G 0
  rw [capI_eq G 0] at hR
  have hh0 := (G.hh 0)
  unfold FjL
  rw [hth, div_eq_iff (RL1_pos G 0).ne']
  unfold th0L OmL HhL
  rw [← G.zero]
  have key : (E.P.x0 j + E.ℓ j * hI E L 0) / (1 + hI E L 0)
      * (aL E L 0 * fL E L 0 * (1 + hI E L 0))
      = (E.P.x0 j + E.ℓ j * hI E L 0) * (aL E L 0 * fL E L 0) := by
    field_simp [show 1 + hI E L 0 ≠ 0 by linarith]
  rw [key]
  linear_combination (-E.P.x0 j) * hR

/-- **Consumption and new capital use up the resources.** -/
theorem goodsL (t : ℕ) : (∑ j, cjL E L j t) + L (t + 1) = fL E L t := by
  have hsum : ∑ j, cjL E L j t = (1 - BtL E L t) * OmL E L t := by
    unfold cjL BtL
    rw [show (1 - ∑ j, thL E L j t * phiL E L j t) = ∑ j, thL E L j t - ∑ j, thL E L j t * phiL E L j t
      by rw [thL_sum G], ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  have hO := OmL_eq G t
  have hs := settle G t
  rw [hO]
  nlinarith [hs]

theorem BtL_le_phi (j : I) (t : ℕ) (hj : ∀ i, phiL E L i t ≤ phiL E L j t) :
    BtL E L t ≤ phiL E L j t := by
  unfold BtL
  calc ∑ i, thL E L i t * phiL E L i t ≤ ∑ i, thL E L i t * phiL E L j t :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hj i) (thL_pos G i t).le
    _ = phiL E L j t := by rw [← Finset.sum_mul, thL_sum G, one_mul]

/-- The most patient household's wealth share never falls. -/
theorem thL_mono (j : I) (hj : ∀ t i, phiL E L i t ≤ phiL E L j t) :
    ∀ t, thL E L j 0 ≤ thL E L j t
  | 0 => le_rfl
  | t + 1 => by
      have ih := thL_mono j hj t
      have hs := thL_succ G j t
      have hBp := (BtL_mem G t).1
      have hBle := BtL_le_phi G j t (hj t)
      have hth := thL_pos G j t
      have : thL E L j t ≤ thL E L j (t + 1) := by
        by_contra hc
        push Not at hc
        have := mul_lt_mul_of_pos_right hc hBp
        nlinarith [mul_le_mul_of_nonneg_left hBle hth.le]
      linarith

omit [Nonempty I] in
/-- Claims are never negative exactly when the wealth share covers the
labour share of human wealth. -/
theorem FjL_nonneg_iff (j : I) (t : ℕ) :
    0 ≤ FjL E L j t ↔ E.ℓ j * hI E L t ≤ thL E L j t * (1 + hI E L t) := by
  unfold FjL OmL HhL
  rw [div_nonneg_iff]
  have hR := RL1_pos G t
  have haf := mul_pos (aL_pos G t) (fL_pos G t)
  constructor
  · rintro (⟨h1, -⟩ | ⟨-, h2⟩)
    · nlinarith
    · linarith
  · intro h
    left
    refine ⟨?_, hR.le⟩
    nlinarith

omit [Nonempty I] in
/-- With one curvature, a more patient household saves a larger fraction at every date. -/
theorem phiL_le_of_patient (hσ : ∀ i j, E.σ i = E.σ j) (i j : I) (hβ : E.P.β i ≤ E.P.β j) (t : ℕ) :
    phiL E L i t ≤ phiL E L j t := by
  have Hi := G.disc i
  have Hj := G.disc j
  unfold phiL sL
  rw [hσ i j] at Hi ⊢
  exact sOpt_mono_sum Hi Hj hβ t

/-- **No borrowing (PROVED)**, when all share one curvature, labour sits with
the most patient, human wealth never exceeds `hb` times capital income,
and the household starts with at least `ℓ_j hb/(1+hb)` of the claims. -/
theorem no_borrowing_of_bound (hσ : ∀ i j, E.σ i = E.σ j)
    (hPL : CompleteLoopHouseholds.PatientLabour E.P E.ℓ) {hb : ℝ} (hhb : ∀ t, hI E L t ≤ hb)
    (j : I) (hst : 0 < E.ℓ j → E.ℓ j * (hb / (1 + hb)) ≤ E.P.x0 j) (t : ℕ) :
    0 ≤ FjL E L j t := by
  rw [FjL_nonneg_iff G]
  have hth := thL_pos G j t
  have hh := G.hh t
  rcases (G.p.ℓ_nonneg j).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]; nlinarith
  · have hb0 : 0 ≤ hb := le_trans hh (hhb t)
    set c := E.ℓ j * (hb / (1 + hb)) with hc
    have hle : ∀ {h : ℝ}, 0 ≤ h → h ≤ hb → E.ℓ j * h ≤ c * (1 + h) := by
      intro h h0 h1
      rw [hc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hpos.le
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      nlinarith
    have h00 := G.hh 0
    have hfr : hb / (1 + hb) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have hc0 : c ≤ th0L E L j := by
      unfold th0L
      rw [le_div_iff₀ (by linarith)]
      have h1 : c * hI E L 0 ≤ E.ℓ j * hI E L 0 := by
        rw [hc]; nlinarith [mul_le_mul_of_nonneg_left hfr (mul_nonneg hpos.le h00)]
      linarith [hst hpos]
    have h0 : thL E L j 0 = th0L E L j := by simp [thL, prL, MnL, th0L_sum G]
    have hmono := thL_mono G j (fun t i => phiL_le_of_patient G hσ i j (hPL j hpos i) t) t
    calc E.ℓ j * hI E L t ≤ c * (1 + hI E L t) := hle hh (hhb t)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_trans hc0 (h0 ▸ hmono)) (by linarith)

/-- **No borrowing from a plain start (PROVED).** With one curvature, a
household at least as patient as every other, whose share of the starting
claims covers its share of labour, always owns a positive amount. No bound
on human wealth is used. -/
theorem no_borrowing_of_start (hσ : ∀ i j, E.σ i = E.σ j) (j : I)
    (hβ : ∀ i, E.P.β i ≤ E.P.β j) (hst : E.ℓ j ≤ E.P.x0 j) (t : ℕ) : 0 < FjL E L j t := by
  have hth := thL_pos G j t
  have hh := G.hh t
  have h00 := G.hh 0
  have h0 : thL E L j 0 = th0L E L j := by simp [thL, prL, MnL, th0L_sum G]
  have h1 : E.ℓ j ≤ thL E L j 0 := by
    rw [h0]
    unfold th0L
    rw [le_div_iff₀ (by linarith)]
    linarith
  have h2 := le_trans h1 (thL_mono G j (fun t i => phiL_le_of_patient G hσ i j (hβ i) t) t)
  have h3 := mul_le_mul_of_nonneg_right h2 hh
  unfold FjL OmL HhL
  refine div_pos ?_ (RL1_pos G t)
  have haf := mul_pos (aL_pos G t) (fL_pos G t)
  nlinarith [mul_pos (show 0 < thL E L j t * (1 + hI E L t) - E.ℓ j * hI E L t by linarith) haf]

/-! ### Who ends in debt -/

/-- With one curvature, the wealth of a less patient household relative to a
more patient one falls at least as fast as `(β_i/β_j)^{t/σ}`. -/
theorem ratio_le (hσ : ∀ i j, E.σ i = E.σ j) {i j : I} (hβ : E.P.β i ≤ E.P.β j) :
    ∃ c, 0 < c ∧ ∀ t, thL E L i t ≤ c * ((E.P.β i / E.P.β j) ^ (1 / E.σ j)) ^ t := by
  have Hi := G.disc i
  have Hj := G.disc j
  rw [hσ i j] at Hi
  set q := (E.P.β i / E.P.β j) ^ (1 / E.σ j) with hq
  set zi := z (E.σ j) (E.P.β i) (RL (capI E) L) with hzi
  set zj := z (E.σ j) (E.P.β j) (RL (capI E) L) with hzj
  have hzi0 : ∀ t, 0 < zi t := Hi.z_pos
  have hzj0 : ∀ t, 0 < zj t := Hj.z_pos
  have hle : ∀ t, zi t ≤ zj t := fun t => by
    have h1 := sOpt_mono_sum Hi Hj hβ t
    rw [Hi.sOpt_eq, Hj.sOpt_eq] at h1
    exact (one_div_le_one_div (hzj0 t) (hzi0 t)).mp (by linarith)
  have hrho : ∀ t, rho (E.σ j) (E.P.β i) (RL (capI E) L) t
      = q * rho (E.σ j) (E.P.β j) (RL (capI E) L) t := by
    intro t
    have hR := Real.rpow_pos_of_pos (Hj.R_pos (t + 1)) (1 - E.σ j)
    unfold rho
    rw [kapT_eq, kapT_eq, hq, ← Real.mul_rpow (div_pos Hi.β_pos Hj.β_pos).le
      (mul_pos Hj.β_pos hR).le]
    congr 1
    have := Hj.β_pos
    field_simp
  -- the ratio of wealth shares, weighted by the value coefficients, falls by `q` each date
  have hstep : ∀ t, thL E L i (t + 1) * zj (t + 1) * (thL E L j t * zi t)
      = q * (thL E L i t * zj t) * (thL E L j (t + 1) * zi (t + 1)) := by
    intro t
    have hB := (BtL_mem G t).1
    have e1 := thL_succ G i t
    have e2 := thL_succ G j t
    have f1 : phiL E L i t = q * rho (E.σ j) (E.P.β j) (RL (capI E) L) t * zi (t + 1) / zi t := by
      unfold phiL sL sOpt
      rw [hσ i j, hrho t]
    have f2 : phiL E L j t = rho (E.σ j) (E.P.β j) (RL (capI E) L) t * zj (t + 1) / zj t := rfl
    have hi0 := (hzi0 t).ne'
    have hj0 := (hzj0 t).ne'
    rw [f1] at e1
    rw [f2] at e2
    field_simp at e1 e2
    refine mul_right_cancel₀ hB.ne' ?_
    linear_combination zj (t + 1) * thL E L j t * e1 - q * thL E L i t * zi (t + 1) * e2
  have hind : ∀ t, thL E L i t * zj t * (thL E L j 0 * zi 0)
      = q ^ t * (thL E L i 0 * zj 0) * (thL E L j t * zi t) := by
    intro t
    induction t with
    | zero => ring
    | succ t ih =>
      have hne := (mul_pos (thL_pos G j t) (hzi0 t)).ne'
      refine mul_right_cancel₀ hne ?_
      rw [pow_succ]
      linear_combination (thL E L j 0 * zi 0) * hstep t
        + q * (thL E L j (t + 1) * zi (t + 1)) * ih
  have hq0 : 0 ≤ q := Real.rpow_nonneg (div_pos Hi.β_pos Hj.β_pos).le _
  have hD := mul_pos (thL_pos G j 0) (hzi0 0)
  have hN := mul_pos (thL_pos G i 0) (hzj0 0)
  refine ⟨thL E L i 0 * zj 0 / (thL E L j 0 * zi 0), div_pos hN hD, fun t => ?_⟩
  have hj1 : thL E L j t ≤ 1 := by
    rw [← thL_sum G t]
    exact Finset.single_le_sum (f := fun j => thL E L j t) (fun j _ => (thL_pos G j t).le)
      (Finset.mem_univ j)
  have hz : thL E L j t * zi t ≤ zj t := by
    nlinarith [hle t, mul_le_mul_of_nonneg_right hj1 (hzi0 t).le]
  rw [div_mul_eq_mul_div, le_div_iff₀ hD]
  refine le_of_mul_le_mul_right ?_ (hzj0 t)
  calc thL E L i t * (thL E L j 0 * zi 0) * zj t
      = q ^ t * (thL E L i 0 * zj 0) * (thL E L j t * zi t) := by rw [← hind t]; ring
    _ ≤ q ^ t * (thL E L i 0 * zj 0) * zj t :=
        mul_le_mul_of_nonneg_left hz (mul_nonneg (pow_nonneg hq0 t) hN.le)
    _ = thL E L i 0 * zj 0 * q ^ t * zj t := by ring

/-- **The less patient lose their share (PROVED).** With one curvature, the
wealth share of a household less patient than another tends to zero. -/
theorem thL_tendsto_zero (hσ : ∀ i j, E.σ i = E.σ j) {i j : I} (hβ : E.P.β i < E.P.β j) :
    Tendsto (thL E L i) atTop (𝓝 0) := by
  obtain ⟨c, -, hc⟩ := ratio_le G hσ hβ.le
  have h0 := div_pos (G.p.reg.β_pos i) (G.p.reg.β_pos j)
  have h1 : (E.P.β i / E.P.β j) ^ (1 / E.σ j) < 1 :=
    Real.rpow_lt_one h0.le ((div_lt_one (G.p.reg.β_pos j)).mpr hβ) (one_div_pos.mpr (G.p.σ_pos j))
  have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg h0.le _) h1).const_mul c
  rw [mul_zero] at h2
  exact squeeze_zero (fun t => (thL_pos G i t).le) hc h2

omit [Nonempty I] in
/-- In a fixed range, human wealth stays above a positive multiple of capital income. -/
theorem hI_floor {m M : ℝ} (hm : 0 < m) (hmem : ∀ t, L t ∈ Icc m M) :
    ∃ c, 0 < c ∧ ∀ t, c ≤ hI E L t := by
  have hM : 0 < M := lt_of_lt_of_le hm (le_trans (hmem 0).1 (hmem 0).2)
  have hlv := G.p.levy
  refine ⟨(1 - E.P.γ - lbar - E.P.α) * E.Y m / capI E M,
    div_pos (mul_pos (by linarith) (G.p.Y_pos hm)) (G.p.capI_pos hM), fun t => ?_⟩
  have hc := G.p.capI_pos (G.pos t)
  have hcM : capI E (L t) ≤ capI E M := by
    unfold capI
    have h1 := mul_le_mul_of_nonneg_left (G.p.Y_mono (G.pos t) (hmem t).2) G.p.reg.α_pos.le
    have h2 := mul_le_mul_of_nonneg_left (hmem t).2 G.p.one_sub_delta
    linarith
  have hY := G.p.Y_mono hm (hmem t).1
  have hw : (1 - E.P.γ - lbar - E.P.α) * E.Y m ≤ wg E t (L t) := by
    rw [Prim.wg_eq (E := E)]
    exact mul_le_mul (by linarith [G.p.lam_le t]) hY (G.p.Y_pos hm).le
      (by linarith [G.p.lam_le t])
  have e : cI E L t = wg E t (L t) / capI E (L t) := by
    have := G.p.fR_pos t (G.pos t)
    unfold cI aL aR wg
    field_simp
  have hrest : 0 ≤ L (t + 1) / capI E (L t) * hI E L (t + 1) :=
    mul_nonneg (div_pos (G.pos _) hc).le (G.hh _)
  calc _ ≤ wg E t (L t) / capI E (L t) :=
        div_le_div₀ (G.p.wg_pos t (G.pos t)).le hw hc hcM
    _ = cI E L t := e.symm
    _ ≤ hI E L t := by rw [G.hrec t]; linarith

/-- **The less patient worker ends in debt (PROVED).** One curvature, a range
for capital, and a household with labour that is less patient than another:
from some date on its claims are negative at every date. -/
theorem less_patient_worker_borrows {m M : ℝ} (hm : 0 < m) (hmem : ∀ t, L t ∈ Icc m M)
    (hσ : ∀ i j, E.σ i = E.σ j) {i j : I} (hβ : E.P.β i < E.P.β j) (hℓ : 0 < E.ℓ i) :
    ∃ T, ∀ t, T ≤ t → FjL E L i t < 0 := by
  obtain ⟨c, hc, hcl⟩ := hI_floor G hm hmem
  have hpos : 0 < E.ℓ i * (c / (1 + c)) := by positivity
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((thL_tendsto_zero G hσ hβ).eventually_lt_const hpos)
  refine ⟨T, fun t ht => ?_⟩
  by_contra hF
  have h1 := (FjL_nonneg_iff G i t).mp (not_lt.mp hF)
  have h2 := hT t ht
  have hh := hcl t
  have h3 : E.ℓ i * (c / (1 + c)) * (1 + hI E L t) ≤ E.ℓ i * hI E L t := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hℓ.le
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  have h4 := mul_lt_mul_of_pos_right h2 (show 0 < 1 + hI E L t by linarith)
  linarith

/-! ### Whole plans -/

omit [Nonempty I] in
theorem cjL_eq (j : I) (t : ℕ) :
    cjL E L j t = thL E L j t * OmL E L t / z (E.σ j) (E.P.β j) (RL (capI E) L) t := by
  unfold cjL phiL sL
  rw [(G.disc j).sOpt_eq]
  ring

theorem OmjL_pos (j : I) (t : ℕ) : 0 < thL E L j t * OmL E L t := by
  refine mul_pos (thL_pos G j t) ?_
  unfold OmL
  exact mul_pos (mul_pos (aL_pos G t) (fL_pos G t)) (by linarith [G.hh t])

/-- **Every household's plan beats every feasible plan (PROVED)**, over
any horizon, up to a tail that vanishes. -/
theorem household_plan_optimal (j : I) (T : ℕ) (c F : ℕ → ℝ) (hF0 : F 0 = FjL E L j 0)
    (hFn : ∀ t, 0 ≤ F t) (hc : ∀ t, t < T → 0 < c t)
    (hb : ∀ t, t < T → c t + F (t + 1) = RL1 E L t * F t + E.ℓ j * WwL E L t) :
    utilC (E.σ j) (E.P.β j) c T ≤ utilC (E.σ j) (E.P.β j) (cjL E L j) T + tailJ E L j T := by
  have hce : cjL E L j = fun t => thL E L j t * OmL E L t / z (E.σ j) (E.P.β j) (RL (capI E) L) t :=
    funext fun t => cjL_eq G j t
  have hbs : ∀ t, thL E L j t * OmL E L t / z (E.σ j) (E.P.β j) (RL (capI E) L) t
      + FjL E L j (t + 1) = RL (capI E) L t * FjL E L j t + E.ℓ j * WwL E L t := fun t => by
    rw [← cjL_eq G j t]; exact budgetL G j t
  have hcap : ∀ t, RL (capI E) L t * FjL E L j t ≤ thL E L j t * OmL E L t := fun t => by
    have := RFjL G j t
    have := mul_nonneg (G.p.ℓ_nonneg j) (HhL_nonneg G t)
    show RL1 E L t * FjL E L j t ≤ _
    linarith
  have := plan_optimal_sum (G.disc j) (OmjL_pos G j) (fun t => Omj_succ G j t) hbs hcap T hF0 hFn
    hc hb
  rw [hce]
  unfold tailJ
  rw [cjL_eq G j T]
  exact this

theorem tailJ_tendsto (j : I) : Tendsto (tailJ E L j) atTop (𝓝 0) := by
  refine (tail_tendsto_sum (G.disc j) (OmjL_pos G j) (fun t => Omj_succ G j t)).congr fun T => ?_
  unfold tailJ
  rw [cjL_eq G j T]

/-- **Every property of the single chain holds on the path (PROVED)**, once
the cap is large enough that `gmax` bounds the ratio of total wealth to
capital income. -/
theorem oneProps_good (hg : ∀ t, 1 + hI E L t ≤ gmax E) : OneProps E L := by
  refine ⟨fun j => FjL_zero G j,
    fun j => ⟨tailJ_tendsto G j, fun T c F hF0 hFn hc hb =>
      household_plan_optimal G j T c F hF0 hFn hc hb⟩,
    fun t => ⟨G.pos t, claimsL G t, fun j => budgetL G j t, fun j => Omj_succ G j t,
    ⟨HhL_succ G t, HhL_nonneg G t⟩, goodsL G t, fun j W hW => (G.disc j).bellman t hW,
    fun hσ hPL hst j => ?_⟩⟩
  have hg0 : 0 < gmax E := by linarith [hg 0, G.hh 0]
  refine no_borrowing_of_bound G hσ hPL (hb := gmax E - 1) (fun t => by linarith [hg t]) j
    (fun hj => ?_) t
  have e : (gmax E - 1) / (1 + (gmax E - 1)) = 1 - 1 / gmax E := by
    rw [add_sub_cancel]; field_simp
  rw [e]
  exact hst j hj

end House

/-! ## The headline -/

/-- The economy with the cap field set to `s`. The cap is a device of
`CompleteLoopOneChain`: it enters only through `gmax`, the bound used in
the no-borrowing start condition. The path itself does not depend on it. -/
def withCap (E : Econ I κ J) (s : ℝ) : Econ I κ J := { E with shi := s }

theorem Prim.withCap {E : Econ I κ J} {lbar : ℝ} (p : Prim E lbar) (s : ℝ) :
    Prim (withCap E s) lbar :=
  ⟨p.reg, p.Y_pos, p.Y_mono, p.Y_cont, p.Y_anti, p.σ_pos, p.σ_ne_one, p.β_lt_one, p.δ_nonneg,
    p.ℓ_nonneg, p.ℓ_sum, p.lam_nonneg, p.lam_le, p.levy⟩

theorem LimEq.withCap {E : Econ I κ J} {m M : ℝ} {L : ℕ → ℝ} (h : LimEq E m M L) (s : ℝ) :
    LimEq (withCap E s) m M L :=
  ⟨h.zero, h.mem, h.disc, h.hsum, h.law, h.hbd⟩

/-- **The conclusion.** The path `L` stays in `[m, M]`, solves the laws of the
infinite horizon with summable discounting and summable human wealth
(`LimEq`) and, for every cap `s` in `[s0, 1)`, is an equilibrium of the
single chain with all its properties, with total wealth at most `gmax`
times capital income. -/
def RangeClosed (E : Econ I κ J) (m M s0 : ℝ) (L : ℕ → ℝ) : Prop :=
  LimEq E m M L ∧ ∀ s, s0 ≤ s → s < 1 →
    IsOneEq (withCap E s) L m M ∧ OneProps (withCap E s) L ∧
    ∀ t, 0 ≤ hI (withCap E s) L t ∧ 1 + hI (withCap E s) L t ≤ gmax (withCap E s)

/-- **The single chain from the edges (PROVED).** -/
theorem one_chain_from_edges [Nonempty I] {E : Econ I κ J} {lbar m M Kg : ℝ} (p : Prim E lbar)
    (e : Edges E lbar m M Kg) : ∃ s0 < 1, ∃ L, RangeClosed E m M s0 L := by
  obtain ⟨L, h⟩ := limEq_exists p e
  obtain ⟨hb, hb0, hbd⟩ := h.hbd
  have ha : 0 < amin E := div_pos p.reg.α_pos (by linarith [p.reg.γ_lt_one])
  have hba : 0 < (1 + hb) * amin E := by positivity
  refine ⟨1 - 1 / ((1 + hb) * amin E), by linarith [one_div_pos.mpr hba], L, h, fun s hs hs1 => ?_⟩
  have h' := h.withCap s
  have p' := p.withCap s
  have G := good_of_lim p' h' e.m_pos
  have hg : 1 + hb ≤ gmax (withCap E s) := by
    show 1 + hb ≤ 1 / ((1 - s) * amin E)
    have h1 : 1 - s ≤ 1 / ((1 + hb) * amin E) := by linarith
    rw [le_div_iff₀ hba] at h1
    rw [le_div_iff₀ (mul_pos (by linarith) ha)]
    linarith
  have hhb : ∀ t, 1 + hI (withCap E s) L t ≤ gmax (withCap E s) := fun t => by
    have : hI (withCap E s) L t ≤ hb := by
      rw [hI_eq p' G.pos, div_le_iff₀ (p'.capI_pos (G.pos t))]
      exact hbd t
    linarith
  refine ⟨⟨h.zero, h.mem, G.law, fun t => ?_⟩, oneProps_good G hhb, fun t => ⟨G.hh t, hhb t⟩⟩
  exact ((h'.hsum t).div_const (capI (withCap E s) (L t))).congr
    fun k => (hI_term p' G.pos t k).symm

/-! ## The edges from technology and patience -/

/-- **The edges exist (PROVED)**: output per unit of capital is unbounded as
capital falls to zero and vanishes as capital grows, some capital wears
out, and households are impatient. -/
theorem edges_exist [Nonempty I] {E : Econ I κ J} {lbar : ℝ} (p : Prim E lbar) (hδ : 0 < E.P.δ)
    (h0 : Tendsto (fun K => E.Y K / K) (𝓝[>] 0) atTop)
    (hinf : Tendsto (fun K => E.Y K / K) atTop (𝓝 0)) :
    ∃ m M Kg, Edges E lbar m M Kg := by
  have hα := p.reg.α_pos
  have hl := p.lbar_nonneg
  have hlv := p.levy
  have hγ : 0 < 1 - E.P.γ := by linarith
  have hD : 0 < 1 - E.P.γ - lbar := by linarith
  have hret0 : Tendsto (Rk E) (𝓝[>] 0) atTop := by
    refine (tendsto_atTop_add_const_right _ (1 - E.P.δ) (h0.const_mul_atTop hα)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with K hK
    exact (Prim.ret_eq hK).symm
  -- upper edge
  obtain ⟨M, hM0, hMY⟩ : ∃ M, E.P.K0 ≤ M ∧ E.Y M / M < E.P.δ / (1 - E.P.γ) :=
    ((eventually_ge_atTop E.P.K0).and (hinf.eventually_lt_const (div_pos hδ hγ))).exists
  have hMpos : 0 < M := lt_of_lt_of_le p.reg.K0_pos hM0
  have htop : fhi E M ≤ M := by
    rw [div_lt_div_iff₀ hMpos hγ] at hMY
    unfold fhi
    linarith
  -- the capital level where the most patient household wants flat consumption
  obtain ⟨j0, -, hj0⟩ := Finset.exists_max_image Finset.univ E.P.β Finset.univ_nonempty
  have hb0 := p.reg.β_pos j0
  have hb1 := p.β_lt_one j0
  have hbi : 1 < 1 / E.P.β j0 := by rw [lt_div_iff₀ hb0]; linarith
  obtain ⟨x, hx, hxR⟩ : ∃ x, 0 < x ∧ 1 / E.P.β j0 < Rk E x :=
    ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      (hret0.eventually_gt_atTop _)).exists
  obtain ⟨y, hxy, hyR⟩ : ∃ y, x ≤ y ∧ Rk E y < 1 / E.P.β j0 := by
    obtain ⟨y, h1, h2⟩ := ((eventually_ge_atTop x).and
      (hinf.eventually_lt_const (div_pos hδ hα))).exists
    refine ⟨y, h1, ?_⟩
    rw [Prim.ret_eq (lt_of_lt_of_le hx h1)]
    have := (lt_div_iff₀ hα).mp h2
    linarith
  obtain ⟨Kg, hKg, hKgR⟩ := intermediate_value_Icc' hxy
    (p.ret_cont.mono fun u hu => lt_of_lt_of_le hx hu.1) ⟨hyR.le, hxR.le⟩
  have hKg0 : 0 < Kg := lt_of_lt_of_le hx hKg.1
  have hgold : Kg < flo E lbar Kg := by
    have h1 := Prim.ret_mul (E := E) hKg0
    rw [hKgR] at h1
    unfold capI at h1
    have h2 := p.Y_pos hKg0
    have h3 : Kg < 1 / E.P.β j0 * Kg := by nlinarith
    unfold flo
    nlinarith
  -- lower edge
  have hpow : ∀ j, ∀ᶠ K in 𝓝[>] (0 : ℝ),
      4 / (1 - E.P.γ - lbar) ≤ (E.P.β j * Rk E K) ^ (1 / E.σ j) := fun j =>
    ((tendsto_rpow_atTop (one_div_pos.mpr (p.σ_pos j))).comp
      (hret0.const_mul_atTop (p.reg.β_pos j))).eventually_ge_atTop _
  obtain ⟨m, hm0, hmK, hmY, hmp⟩ : ∃ m, 0 < m ∧ m ≤ E.P.K0 ∧
      max 1 (2 * E.P.δ / (1 - E.P.γ - lbar)) ≤ E.Y m / m ∧
      ∀ j, 4 / (1 - E.P.γ - lbar) ≤ (E.P.β j * Rk E m) ^ (1 / E.σ j) :=
    ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      (((eventually_le_nhds p.reg.K0_pos).filter_mono nhdsWithin_le_nhds).and
        ((h0.eventually_ge_atTop _).and (eventually_all.mpr hpow)))).exists
  have hy1 : m ≤ E.Y m := by
    have := le_trans (le_max_left _ _) hmY
    rwa [le_div_iff₀ hm0, one_mul] at this
  have hy2 : 2 * E.P.δ * m ≤ (1 - E.P.γ - lbar) * E.Y m := by
    have := le_trans (le_max_right _ _) hmY
    rw [div_le_div_iff₀ hD hm0] at this
    linarith
  refine ⟨m, M, Kg, hm0, hmK, hM0, fun j => ?_, htop, hKg0, fun j => ?_, hgold⟩
  · have hYm := p.Y_pos hm0
    have h1 : (1 - E.P.γ - lbar) / 2 * E.Y m ≤ flo E lbar m - m := by unfold flo; linarith
    have h2 : fhi E m ≤ 2 * E.Y m := by
      unfold fhi
      nlinarith [p.reg.γ_pos]
    calc fhi E m ≤ 2 * E.Y m := h2
      _ = 4 / (1 - E.P.γ - lbar) * ((1 - E.P.γ - lbar) / 2 * E.Y m) := by field_simp; ring
      _ ≤ _ := mul_le_mul (hmp j) h1 (by positivity) (le_trans (div_pos four_pos hD).le (hmp j))
  · rw [hKgR]
    have := mul_le_mul_of_nonneg_right (hj0 j (Finset.mem_univ j)) (one_div_pos.mpr hb0).le
    rwa [mul_one_div_cancel hb0.ne'] at this

/-- **The single chain from technology and patience (PROVED).** No capital
range, no saving bounds and no bound on discounted returns are assumed. -/
theorem one_chain_from_primitives [Nonempty I] {E : Econ I κ J} {lbar : ℝ} (p : Prim E lbar)
    (hδ : 0 < E.P.δ) (h0 : Tendsto (fun K => E.Y K / K) (𝓝[>] 0) atTop)
    (hinf : Tendsto (fun K => E.Y K / K) atTop (𝓝 0)) :
    ∃ m M s0 L, 0 < m ∧ m ≤ E.P.K0 ∧ E.P.K0 ≤ M ∧ s0 < 1 ∧ RangeClosed E m M s0 L := by
  obtain ⟨m, M, Kg, e⟩ := edges_exist p hδ h0 hinf
  obtain ⟨s0, hs, L, h⟩ := one_chain_from_edges p e
  exact ⟨m, M, s0, L, e.m_pos, e.m_le, e.le_M, hs, h⟩

/-! ## Rationed output and the milestone chain -/

section Rationed

open InstitutionalAccessControl EndogenousLoopGaps EndogenousLoopKappa CompleteLoopCore
  CompleteLoopRationed CompleteLoopJoins CompleteLoopSavingWorkers

theorem outR_div {P : CanonicalPrimitives I κ J} (hP : Regular P) {K : ℝ} (hK : 0 < K) :
    outR P K / K = min (Atil P * K ^ (theta P - 1))
      (P.A * P.Lbar ^ (1 - P.α - P.γ) * capTot P ^ P.γ * K ^ (P.α - 1)) := by
  unfold outR
  rw [← min_div_div_right hK.le, outY_div hP hK, capY_div hK]

theorem theta_lt_one {P : CanonicalPrimitives I κ J} (hP : Regular P) (hαγ : P.α + P.γ < 1) :
    theta P < 1 := by
  unfold theta; rw [div_lt_one (by linarith [hP.γ_lt_one])]; linarith

theorem capCoef_pos {P : CanonicalPrimitives I κ J} (hP : Regular P) :
    0 < P.A * P.Lbar ^ (1 - P.α - P.γ) * capTot P ^ P.γ :=
  mul_pos (mul_pos hP.A_pos (Real.rpow_pos_of_pos hP.Lbar_pos _))
    (Real.rpow_pos_of_pos (capTot_pos hP) _)

/-- Rationed output per unit of capital is unbounded near zero capital. -/
theorem outR_ratio_zero {P : CanonicalPrimitives I κ J} (hP : Regular P) (hαγ : P.α + P.γ < 1) :
    Tendsto (fun K => outR P K / K) (𝓝[>] 0) atTop := by
  have h1 := (tendsto_rpow_neg_nhdsGT_zero (by linarith [theta_lt_one hP hαγ] :
    theta P - 1 < 0)).const_mul_atTop (Atil_pos hP)
  have h2 := (tendsto_rpow_neg_nhdsGT_zero (by linarith [hP.α_lt_one] :
    P.α - 1 < 0)).const_mul_atTop (capCoef_pos hP)
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [h1.eventually_ge_atTop b, h2.eventually_ge_atTop b, self_mem_nhdsWithin]
    with K hK1 hK2 hK
  rw [outR_div hP hK]
  exact le_min hK1 hK2

/-- Rationed output per unit of capital vanishes as capital grows. -/
theorem outR_ratio_inf {P : CanonicalPrimitives I κ J} (hP : Regular P) (hαγ : P.α + P.γ < 1) :
    Tendsto (fun K => outR P K / K) atTop (𝓝 0) := by
  have h1 : Tendsto (fun K : ℝ => Atil P * K ^ (theta P - 1)) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (by linarith [theta_lt_one hP hαγ] :
      0 < 1 - theta P)).const_mul (Atil P)
    rw [mul_zero] at this
    exact this.congr fun K => by rw [neg_sub]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with K hK
    exact (div_pos (outR_pos hP hK) hK).le
  · filter_upwards [eventually_gt_atTop 0] with K hK
    rw [outR_div hP hK]
    exact min_le_left _ _

theorem outR_ratio_anti {P : CanonicalPrimitives I κ J} (hP : Regular P) (hαγ : P.α + P.γ < 1)
    {K K' : ℝ} (hK : 0 < K) (hKK : K ≤ K') : outR P K' / K' ≤ outR P K / K := by
  have h := resR_ratio_anti hP hαγ hK hKK
  have e : ∀ {x : ℝ}, 0 < x → resR P x / x = (1 - P.δ) + P.α * (outR P x / x) := by
    intro x hx; unfold resR; field_simp
  rw [e hK, e (lt_of_lt_of_le hK hKK)] at h
  exact le_of_mul_le_mul_left (by linarith) hP.α_pos

theorem outR_mono' {P : CanonicalPrimitives I κ J} (hP : Regular P) {K K' : ℝ} (hK : 0 < K)
    (hKK : K ≤ K') : outR P K ≤ outR P K' := by
  unfold outR capY
  exact min_le_min (outY_mono hP hK hKK) (mul_le_mul_of_nonneg_right (bse_mono hP hK hKK)
    (Real.rpow_nonneg (capTot_pos hP).le _))

/-- **Plain conditions on the rationed economy**: regular technology,
depreciation above zero, impatience, positive curvature other than one,
labour shares, and a levy that leaves positive net wages. -/
structure Plain (E : Econ I κ J) (lbar : ℝ) : Prop where
  reg : Regular E.P
  out : E.Y = outR E.P
  δ_pos : 0 < E.P.δ
  β_lt_one : ∀ j, E.P.β j < 1
  σ_pos : ∀ j, 0 < E.σ j
  σ_ne_one : ∀ j, E.σ j ≠ 1
  ℓ_nonneg : ∀ j, 0 ≤ E.ℓ j
  ℓ_sum : ∑ j, E.ℓ j = 1
  lam_nonneg : ∀ t, 0 ≤ E.lam t
  lam_le : ∀ t, E.lam t ≤ lbar
  levy : E.P.α + E.P.γ + lbar < 1

theorem Plain.shares {E : Econ I κ J} {lbar : ℝ} (h : Plain E lbar) : E.P.α + E.P.γ < 1 := by
  linarith [h.levy, h.lam_nonneg 0, h.lam_le 0]

theorem Plain.toPrim {E : Econ I κ J} {lbar : ℝ} (h : Plain E lbar) : Prim E lbar where
  reg := h.reg
  Y_pos := fun hK => by rw [h.out]; exact outR_pos h.reg hK
  Y_mono := fun hK hKK => by rw [h.out]; exact outR_mono' h.reg hK hKK
  Y_cont := by rw [h.out]; exact (outY_contOn h.reg).inf capY_contOn
  Y_anti := fun hK hKK => by rw [h.out]; exact outR_ratio_anti h.reg h.shares hK hKK
  σ_pos := h.σ_pos
  σ_ne_one := h.σ_ne_one
  β_lt_one := h.β_lt_one
  δ_nonneg := h.δ_pos.le
  ℓ_nonneg := h.ℓ_nonneg
  ℓ_sum := h.ℓ_sum
  lam_nonneg := h.lam_nonneg
  lam_le := h.lam_le
  levy := h.levy

/-- The milestone chain follows from the chain's properties, with no range hypothesis. -/
theorem chain_of_plain [DecidableEq J] {E : Econ I κ J} {lbar : ℝ} (h : Plain E lbar)
    {u : ℝ} {x0 : InstitutionalState} {d : ℕ → Disturbance} (hlam : E.lam = lamI u x0 d)
    (hx0 : InstitutionalViability x0) {L : ℕ → ℝ} (hP : OneProps E L) (t : ℕ) :
    OneChainAt E u x0 d L t := by
  obtain ⟨-, -, hall⟩ := hP
  obtain ⟨hK, hclear, -, -, -, hgoods, -, -⟩ := hall t
  have p := h.toPrim
  have hY := h.out
  obtain ⟨hc, -, -, hnn, hrent⟩ := clearing_at h.reg hK
  have hviab := instPath_viable x0 hx0 d t
  refine ⟨rfl, hviab.1, ⟨CompleteLoopChain.spec_instPath x0 d t, hviab.2.1.2.2.2.2.1⟩, ?_, ?_,
    ⟨hc, compute_share h.reg h.shares hK, hnn, hrent⟩, p.wg_pos t hK,
    ⟨hviab, viable_subset_kernel hviab⟩, ?_⟩
  · rw [← Finset.sum_mul, ← Finset.sum_div, hclear, div_self hK.ne', one_mul]
  · unfold lamI
    show u * ((4 * adminCost (instPath x0 d t) : ℕ) : ℝ) * _ = _
    ring
  · rw [compute_share h.reg h.shares hK, hgoods]
    unfold fL fR
    rw [hY, hlam]
    ring

/-- **The milestone chain with the capital range derived (PROVED).** -/
theorem milestone_from_primitives [DecidableEq J] [Nonempty I] {E : Econ I κ J} {lbar : ℝ}
    (h : Plain E lbar) {u : ℝ} {x0 : InstitutionalState} {d : ℕ → Disturbance}
    (hlam : E.lam = lamI u x0 d) (hx0 : InstitutionalViability x0) :
    ∃ m M s0 L, 0 < m ∧ m ≤ E.P.K0 ∧ E.P.K0 ≤ M ∧ s0 < 1 ∧ RangeClosed E m M s0 L ∧
      ∀ s, s0 ≤ s → s < 1 → ∀ t, OneChainAt (withCap E s) u x0 d L t := by
  obtain ⟨m, M, s0, L, h1, h2, h3, h4, hR⟩ := one_chain_from_primitives h.toPrim h.δ_pos
    (by rw [h.out]; exact outR_ratio_zero h.reg h.shares)
    (by rw [h.out]; exact outR_ratio_inf h.reg h.shares)
  refine ⟨m, M, s0, L, h1, h2, h3, h4, hR, fun s hs hs1 t => ?_⟩
  have h' : Plain (withCap E s) lbar := ⟨h.reg, h.out, h.δ_pos, h.β_lt_one, h.σ_pos, h.σ_ne_one,
    h.ℓ_nonneg, h.ℓ_sum, h.lam_nonneg, h.lam_le, h.levy⟩
  exact chain_of_plain h' hlam hx0 (hR.2 s hs hs1).2.1 t

end Rationed

/-! ## Witness: yearly numbers and ordinary patience -/

section Witness

open InstitutionalAccessControl EndogenousLoopGaps EndogenousLoopKappa CompleteLoopCore
  CompleteLoopRationed CompleteLoopJoins CompleteLoopSavingWorkers

/-- Yearly numbers: capital share `0.33`, compute share `0.05`, depreciation
`0.08`, patience `0.96` and `0.94`. The rest is `witY`. -/
noncomputable def ordP : CanonicalPrimitives (Fin 2) (Fin 1) (Fin 1) :=
  { witY with
    α := 33 / 100, γ := 1 / 20, δ := 2 / 25, β := ![24 / 25, 47 / 50], x0 := ![3 / 4, 1 / 4] }

theorem ordP_regular : Regular ordP :=
  { witY_regular with
    β_pos := fun i => by fin_cases i <;> norm_num [ordP]
    α_pos := by norm_num [ordP]
    α_lt_one := by norm_num [ordP]
    δ_le_one := by norm_num [ordP]
    x0_pos := fun i => by fin_cases i <;> norm_num [ordP]
    x0_sum := by norm_num [ordP, Fin.sum_univ_two]
    γ_pos := by norm_num [ordP]
    γ_lt_one := by norm_num [ordP] }

/-- The levy unit that makes the canonical institution's levy `1/50` of output. -/
noncomputable def uO : ℝ := 1 / 20000

/-- The number of cost surges before date `t`. -/
def surges (d : ℕ → Disturbance) (t : ℕ) : ℕ :=
  ((range t).filter fun s => d s = Disturbance.costSurge).card

/-- Each cost surge doubles administrative cost for good. -/
theorem adminCost_surges (x0 : InstitutionalState) (d : ℕ → Disturbance) (t : ℕ) :
    adminCost (instPath x0 d t) = 2 ^ surges d t * adminCost x0 := by
  induction t with
  | zero => show adminCost x0 = 2 ^ 0 * adminCost x0; simp
  | succ t ih =>
    have e : adminCost (instPath x0 d (t + 1))
        = (if d t = Disturbance.costSurge then 2 else 1) * adminCost (instPath x0 d t) := by
      show adminCost (successorState (instPath x0 d t) (maintenanceAction (instPath x0 d t)) (d t))
        = _
      by_cases h : d t = Disturbance.costSurge
      · rw [h]
        simp only [successorState, applyGovernanceAction, disturbedState, adminCost, ite_true]
        ring
      · rw [ite_eq_right h, one_mul]
        cases h' : d t <;> first | rfl | exact absurd h' h
    have hc : surges d (t + 1)
        = surges d t + if d t = Disturbance.costSurge then 1 else 0 := by
      unfold surges
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp)]
      · rfl
    rw [e, hc, ih]
    split_ifs
    · rw [pow_succ]; ring
    · simp

/-- The canonical institution's levy share: `1/50` of output, doubled by each surge so far. -/
theorem ord_lamI (d : ℕ → Disturbance) (t : ℕ) :
    lamI uO canonicalInstitutionalState d t = 1 / 50 * 2 ^ surges d t := by
  unfold lamI uO
  show (1 / 20000 : ℝ) * ((4 * adminCost (instPath canonicalInstitutionalState d t) : ℕ) : ℝ) = _
  rw [adminCost_surges]
  norm_num [adminCost, canonicalInstitutionalState]
  ring

/-- At most four cost surges in all, at any dates. -/
def FewSurges (d : ℕ → Disturbance) : Prop := ∀ t, surges d t ≤ 4

theorem ord_lam_mem {d : ℕ → Disturbance} (hd : FewSurges d) (t : ℕ) :
    0 ≤ lamI uO canonicalInstitutionalState d t ∧
      lamI uO canonicalInstitutionalState d t ≤ 8 / 25 := by
  rw [ord_lamI]
  have : (2 : ℝ) ^ surges d t ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) (hd t)
  constructor
  · positivity
  · linarith

/-- A path with surges at dates one, two, five and nine and no other disturbance. -/
def surgeD (t : ℕ) : Disturbance :=
  if t ∈ ({1, 2, 5, 9} : Finset ℕ) then Disturbance.costSurge else Disturbance.none

/-- The path meets the condition and reaches the largest number allowed. -/
theorem surgeD_few : FewSurges surgeD ∧ surges surgeD 10 = 4 := by
  refine ⟨fun t => ?_, by decide⟩
  have : ((range t).filter fun s => surgeD s = Disturbance.costSurge) ⊆ {1, 2, 5, 9} := by
    intro s hs
    have h := (Finset.mem_filter.mp hs).2
    by_contra hc
    unfold surgeD at h
    rw [ite_eq_right hc] at h
    exact absurd h (by decide)
  exact le_trans (Finset.card_le_card this) (by decide)

/-- **The ordinary economy**: curvature two, labour split evenly, rationed
output, and the canonical institution's levy. -/
noncomputable def ordE (d : ℕ → Disturbance) : Econ (Fin 2) (Fin 1) (Fin 1) where
  P := ordP
  σ := fun _ => 2
  ℓ := fun _ => 1 / 2
  Y := outR ordP
  lam := lamI uO canonicalInstitutionalState d
  shi := 0

theorem ordE_plain {d : ℕ → Disturbance} (hd : FewSurges d) : Plain (ordE d) (8 / 25) where
  reg := ordP_regular
  out := rfl
  δ_pos := by norm_num [ordE, ordP]
  β_lt_one := fun j => by fin_cases j <;> norm_num [ordE, ordP]
  σ_pos := fun _ => by norm_num [ordE]
  σ_ne_one := fun _ => by norm_num [ordE]
  ℓ_nonneg := fun _ => by norm_num [ordE]
  ℓ_sum := by simp [ordE]
  lam_nonneg := fun t => (ord_lam_mem hd t).1
  lam_le := fun t => (ord_lam_mem hd t).2
  levy := by norm_num [ordE, ordP]

/-- **NEGATIVE (a fifth surge).** After five cost surges the levy leaves less
than nothing for wages: net wages are negative at every capital level. So
the bound of four in `FewSurges` cannot be raised at this levy unit. -/
theorem fifth_surge_NEGATIVE {d : ℕ → Disturbance} {t : ℕ} (hd : 5 ≤ surges d t) {K : ℝ}
    (hK : 0 < K) : wg (ordE d) t K < 0 ∧ ¬ ∃ lbar, Plain (ordE d) lbar := by
  have h1 : (32 : ℝ) ≤ 2 ^ surges d t := by
    have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hd
    norm_num at this ⊢
    exact this
  have hl : (ordE d).lam t = 1 / 50 * 2 ^ surges d t := ord_lamI d t
  have hY : 0 < (ordE d).Y K := outR_pos ordP_regular hK
  refine ⟨?_, fun ⟨lbar, h⟩ => ?_⟩
  · rw [Prim.wg_eq, hl]
    show (1 - 1 / 20 - 1 / 50 * 2 ^ surges d t - 33 / 100) * _ < (0 : ℝ)
    exact mul_neg_of_neg_of_pos (by linarith) hY
  · have h2 := h.lam_le t
    have h3 : (33 / 100 : ℝ) + 1 / 20 + lbar < 1 := h.levy
    rw [hl] at h2
    linarith

/-- **NEGATIVE for the assumed range.** On the ordinary economy no choice of
range, saving bound, return bound `k` or cap meets
`CompleteLoopOneChain.OHyp`. At any upper edge `M`, `k < 1` needs output of
at least `0.04/0.33` per unit of capital there, and then the largest
saved fraction the condition allows for already pushes capital above `M`. -/
theorem assumed_range_empty_NEGATIVE (d : ℕ → Disturbance) (s m M ρlo k lbar : ℝ) :
    ¬ OHyp (withCap (ordE d) s) m M ρlo k lbar := by
  intro H
  have hM : 0 < M := lt_of_lt_of_le H.r.base.m_pos (le_trans H.r.base.m_le H.r.base.le_M)
  set y := outR ordP M / M with hy
  have hyM : outR ordP M = y * M := by rw [hy]; field_simp
  have hy0 : 0 < y := div_pos (outR_pos ordP_regular hM) hM
  have hR : retG (capI (withCap (ordE d) s)) M = 33 / 100 * y + 23 / 25 := by
    unfold retG capI
    show (33 / 100 * outR ordP M + (1 - 2 / 25) * M) / M = _
    rw [hyM]; field_simp; ring
  set R := 33 / 100 * y + 23 / 25 with hRd
  have hR0 : 0 < R := by positivity
  have hk := H.r.hk 0 R (by rw [hR]) (by
    rw [← hR]
    exact H.r.base.ret_anti H.r.base.m_pos (le_trans H.r.base.m_le H.r.base.le_M))
  have hk' : 24 / 25 / R ≤ k := by
    have e : (withCap (ordE d) s).P.β 0 * R ^ (1 - (withCap (ordE d) s).σ 0) = 24 / 25 / R := by
      show (24 / 25 : ℝ) * R ^ (1 - (2 : ℝ)) = _
      rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, ← div_eq_mul_inv]
    rwa [e] at hk
  have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hk'
  have hs : k ^ (1 / (2 : ℝ)) ≤ s := H.shi_ge 0
  have hsq : k ≤ s ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.rpow_nonneg hk0.le _) hs 2
    rwa [← Real.sqrt_eq_rpow, Real.sq_sqrt hk0.le] at h1
  have hs0 : 0 < s := lt_of_lt_of_le (Real.rpow_pos_of_pos hk0 _) hs
  have htop : s * (19 / 20 * y + 23 / 25) ≤ 1 := by
    have h1 := H.top
    change s * ((1 - 1 / 20) * outR ordP M + (1 - 2 / 25) * M) ≤ M at h1
    rw [hyM] at h1
    have h2 : s * (19 / 20 * y + 23 / 25) * M ≤ 1 * M := by linarith
    exact le_of_mul_le_mul_right h2 hM
  have hRk : 24 / 25 < R := by
    have h1 := lt_of_le_of_lt hk' H.r.k_lt_one
    rwa [div_lt_one hR0] at h1
  have h3 : 24 / 25 ≤ s ^ 2 * R := by
    have := le_trans hk' hsq
    rwa [div_le_iff₀ hR0] at this
  have h4 : (s * (19 / 20 * y + 23 / 25)) ^ 2 ≤ 1 := by
    have : 0 ≤ s * (19 / 20 * y + 23 / 25) := by positivity
    nlinarith
  have h5 : 24 / 25 * (19 / 20 * y + 23 / 25) ^ 2 ≤ R := by
    calc 24 / 25 * (19 / 20 * y + 23 / 25) ^ 2 ≤ s ^ 2 * R * (19 / 20 * y + 23 / 25) ^ 2 :=
          mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
      _ = (s * (19 / 20 * y + 23 / 25)) ^ 2 * R := by ring
      _ ≤ 1 * R := mul_le_mul_of_nonneg_right h4 hR0.le
      _ = R := one_mul R
  rw [hRd] at h5 hRk
  nlinarith

/-- **NEGATIVE (the impatient worker of the ordinary economy ends in debt).**
On every equilibrium path of the ordinary economy inside a range, the
household with patience `0.94` owns negative claims at every date from some
date on. So the path is an equilibrium only because the model lets
households borrow against future wages. That household's plan is compared
with rival plans whose claims are never negative, a rule it breaks itself.
The no-borrowing clause of `OneProps` does not reach this economy, because
labour is not all with the most patient. -/
theorem ordinary_worker_borrows_NEGATIVE {d : ℕ → Disturbance} (hd : FewSurges d) {m M : ℝ}
    (hm : 0 < m) {L : ℕ → ℝ} (h : LimEq (ordE d) m M L) :
    (∃ T, ∀ t, T ≤ t → FjL (ordE d) L 1 t < 0) ∧
      ¬ CompleteLoopHouseholds.PatientLabour (ordE d).P (ordE d).ℓ := by
  have G := good_of_lim (ordE_plain hd).toPrim h hm
  have hβ : (ordE d).P.β 1 < (ordE d).P.β 0 := by
    show (47 / 50 : ℝ) < 24 / 25; norm_num
  refine ⟨less_patient_worker_borrows G hm h.mem (fun _ _ => rfl) hβ
    (by show (0 : ℝ) < 1 / 2; norm_num), fun hPL => ?_⟩
  exact absurd (hPL 1 (by show (0 : ℝ) < 1 / 2; norm_num) 0) (not_le.mpr hβ)

/-- **Witness (PROVED).** On the ordinary economy, along any disturbance path
with at most four cost surges, the headline applies: a range, an
equilibrium path inside it with every property of the single chain, and
the milestone chain at every date. The assumed conditions of
`one_chain_milestone` cannot be met there by any range. The less patient
household ends in debt on that path. -/
theorem ordinary_witness {d : ℕ → Disturbance} (hd : FewSurges d) :
    (∃ m M s0 L, 0 < m ∧ m ≤ 64 ∧ 64 ≤ M ∧ s0 < 1 ∧ RangeClosed (ordE d) m M s0 L ∧
      (∀ s, s0 ≤ s → s < 1 → ∀ t,
        OneChainAt (withCap (ordE d) s) uO canonicalInstitutionalState d L t) ∧
      ∃ T, ∀ t, T ≤ t → FjL (ordE d) L 1 t < 0) ∧
    ∀ s m M ρlo k lbar, ¬ OHyp (withCap (ordE d) s) m M ρlo k lbar := by
  obtain ⟨m, M, s0, L, h1, h2, h3, h4, hR, hC⟩ :=
    milestone_from_primitives (ordE_plain hd) rfl canonical_institutional_viability
  exact ⟨⟨m, M, s0, L, h1, h2, h3, h4, hR, hC,
    (ordinary_worker_borrows_NEGATIVE hd h1 hR.1).1⟩, assumed_range_empty_NEGATIVE d⟩

/-! ### A yearly economy where nobody borrows -/

/-- `ordP` with patience `0.96` for both. -/
noncomputable def evenP : CanonicalPrimitives (Fin 2) (Fin 1) (Fin 1) :=
  { ordP with β := fun _ => 24 / 25 }

theorem evenP_regular : Regular evenP :=
  { ordP_regular with β_pos := fun _ => by norm_num [evenP] }

/-- **The even economy**: the ordinary one with equal patience, and labour
split as the starting claims are, three to one. -/
noncomputable def evenE (d : ℕ → Disturbance) : Econ (Fin 2) (Fin 1) (Fin 1) where
  P := evenP
  σ := fun _ => 2
  ℓ := ![3 / 4, 1 / 4]
  Y := outR evenP
  lam := lamI uO canonicalInstitutionalState d
  shi := 0

theorem evenE_plain {d : ℕ → Disturbance} (hd : FewSurges d) : Plain (evenE d) (8 / 25) where
  reg := evenP_regular
  out := rfl
  δ_pos := by norm_num [evenE, evenP, ordP]
  β_lt_one := fun _ => by norm_num [evenE, evenP]
  σ_pos := fun _ => by norm_num [evenE]
  σ_ne_one := fun _ => by norm_num [evenE]
  ℓ_nonneg := fun j => by fin_cases j <;> norm_num [evenE]
  ℓ_sum := by norm_num [evenE, Fin.sum_univ_two]
  lam_nonneg := fun t => (ord_lam_mem hd t).1
  lam_le := fun t => (ord_lam_mem hd t).2
  levy := by norm_num [evenE, evenP, ordP]

/-- **Witness with no debt (PROVED).** On the even economy the headline
applies along any disturbance path with at most four cost surges, and both
households own a positive amount at every date. They differ in size only:
with one patience, `ℓ_j ≤ x0_j` for both forces `ℓ = x0`. -/
theorem no_debt_witness {d : ℕ → Disturbance} (hd : FewSurges d) :
    ∃ m M s0 L, 0 < m ∧ m ≤ 64 ∧ 64 ≤ M ∧ s0 < 1 ∧ RangeClosed (evenE d) m M s0 L ∧
      (∀ s, s0 ≤ s → s < 1 → ∀ t,
        OneChainAt (withCap (evenE d) s) uO canonicalInstitutionalState d L t) ∧
      ∀ j t, 0 < FjL (evenE d) L j t := by
  obtain ⟨m, M, s0, L, h1, h2, h3, h4, hR, hC⟩ :=
    milestone_from_primitives (evenE_plain hd) rfl canonical_institutional_viability
  exact ⟨m, M, s0, L, h1, h2, h3, h4, hR, hC, fun j t =>
    no_borrowing_of_start (good_of_lim (evenE_plain hd).toPrim hR.1 h1) (fun _ _ => rfl) j
      (fun _ => le_rfl) (le_refl _) t⟩

/-- Both witnesses on a path that has four surges. -/
theorem surge_witness :
    FewSurges surgeD ∧ surges surgeD 10 = 4 ∧ (ordE surgeD).lam 10 = 8 / 25 ∧
    (∃ m M s0 L, 0 < m ∧ s0 < 1 ∧ RangeClosed (ordE surgeD) m M s0 L) ∧
    ∃ m M s0 L, 0 < m ∧ s0 < 1 ∧ RangeClosed (evenE surgeD) m M s0 L ∧
      ∀ j t, 0 < FjL (evenE surgeD) L j t := by
  obtain ⟨h1, h2⟩ := surgeD_few
  obtain ⟨⟨m, M, s0, L, a1, -, -, a4, a5, -⟩, -⟩ := ordinary_witness h1
  obtain ⟨m', M', s0', L', b1, -, -, b4, b5, -, b7⟩ := no_debt_witness h1
  refine ⟨h1, h2, ?_, ⟨m, M, s0, L, a1, a4, a5⟩, m', M', s0', L', b1, b4, b5, b7⟩
  show lamI uO canonicalInstitutionalState surgeD 10 = _
  rw [ord_lamI, h2]; norm_num

end Witness

/-! ## NEGATIVE: without diminishing returns there is no range -/

section Linear

/-- Output `y K`, linear in capital, with the primitives of `CompleteLoopOneChain.witW`:
the return is `(y+1)/2` at every capital level. -/
noncomputable def linE (y s : ℝ) : Econ (Fin 2) (Fin 1) (Fin 1) where
  P := witW
  σ := fun _ => 2
  ℓ := ![0, 1]
  Y := fun K => y * K
  lam := fun _ => 0
  shi := s

/-- Linear output meets every condition of `Prim`. Only the behaviour of
output per unit of capital at zero and at infinity fails. -/
theorem linE_prim {y : ℝ} (hy : 0 < y) (s : ℝ) : Prim (linE y s) 0 where
  reg := witW_regular
  Y_pos := fun hK => mul_pos hy hK
  Y_mono := fun _ hKK => mul_le_mul_of_nonneg_left hKK hy.le
  Y_cont := continuousOn_const.mul continuousOn_id
  Y_anti := fun {K K'} hK hKK => by
    have hK' : 0 < K' := lt_of_lt_of_le hK hKK
    show y * K' / K' ≤ y * K / K
    rw [mul_div_cancel_right₀ _ hK.ne', mul_div_cancel_right₀ _ hK'.ne']
  σ_pos := fun _ => by norm_num [linE]
  σ_ne_one := fun _ => by norm_num [linE]
  β_lt_one := fun j => by fin_cases j <;> norm_num [linE, witW]
  δ_nonneg := by norm_num [linE, witW]
  ℓ_nonneg := fun j => by fin_cases j <;> norm_num [linE]
  ℓ_sum := by simp [linE, Fin.sum_univ_two]
  lam_nonneg := fun _ => le_rfl
  lam_le := fun _ => le_rfl
  levy := by norm_num [linE, witW, witY]

variable {y s : ℝ} {L : ℕ → ℝ}

theorem linE_ret {K : ℝ} (hK : 0 < K) : retG (capI (linE y s)) K = (y + 1) / 2 := by
  unfold retG capI
  show (1 / 2 * (y * K) + (1 - 1 / 2) * K) / K = _
  field_simp
  ring

/-- At a constant return the saved fraction is `(β/R)^{1/2}`. -/
theorem linE_phi (hy : 0 < y) (hL : ∀ t, 0 < L t) (j : Fin 2) (t : ℕ) :
    phiL (linE y s) L j t = (witW.β j * ((y + 1) / 2)⁻¹) ^ (1 / (2 : ℝ)) := by
  have hR : 1 / 2 < (y + 1) / 2 := by linarith
  have hβ : 0 < witW.β j ∧ witW.β j ≤ 1 / 4 := by fin_cases j <;> norm_num [witW]
  have H : PathHyp 2 (witW.β j) (RL (capI (linE y s)) L) (1 / 2) := by
    refine ⟨by norm_num, by norm_num, hβ.1, fun t => ?_, by norm_num, fun t => ?_⟩
    · show 0 < retG (capI (linE y s)) (L t)
      rw [linE_ret (hL t)]; linarith
    · show witW.β j * retG (capI (linE y s)) (L (t + 1)) ^ (1 - (2 : ℝ)) ≤ 1 / 2
      rw [linE_ret (hL _), show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one,
        ← div_eq_mul_inv, div_le_iff₀ (by linarith)]
      linarith [hβ.2]
  have h := CompleteLoopCRRADated.sOpt_const H (R0 := (y + 1) / 2)
    (fun t => linE_ret (hL (t + 1))) t
  show sOpt 2 (witW.β j) (RL (capI (linE y s)) L) t = _
  rw [h]
  unfold CRRAComputeHouseholds.savingShare
  rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]

/-- Each household's total wealth stays positive. -/
theorem linE_wealth_pos (hy : 0 < y) (hP : OneProps (linE y s) L) (j : Fin 2) :
    ∀ t, 0 < thL (linE y s) L j t * OmL (linE y s) L t := by
  obtain ⟨h0, -, hall⟩ := hP
  have hL : ∀ t, 0 < L t := fun t => (hall t).1
  have hR : ∀ t, RL1 (linE y s) L t = (y + 1) / 2 := fun t => linE_ret (hL t)
  have hβ : 0 < witW.β j := witW_regular.β_pos j
  intro t
  induction t with
  | zero =>
    have h1 := h0 j
    unfold FjL at h1
    rw [hR 0, div_eq_iff (by linarith)] at h1
    have h2 := mul_nonneg ((linE_prim hy s).ℓ_nonneg j) (hall 0).2.2.2.2.1.2
    have h3 : 0 < (linE y s).P.x0 j * (linE y s).P.K0 * ((y + 1) / 2) :=
      mul_pos (mul_pos (witW_regular.x0_pos j) witW_regular.K0_pos) (by linarith)
    linarith
  | succ t ih =>
    rw [(hall t).2.2.2.1 j, hR, linE_phi hy hL]
    have : 0 < (witW.β j * ((y + 1) / 2)⁻¹) ^ (1 / (2 : ℝ)) :=
      Real.rpow_pos_of_pos (mul_pos hβ (inv_pos.mpr (by linarith))) _
    exact mul_pos (mul_pos this (by linarith)) ih

/-- **NEGATIVE (drops diminishing returns).** With output `31 K` the return
is `16` at every capital level. The patient household's wealth doubles at
every date, so its consumption passes the resources of any range. No
path of the single chain stays in any range `[m, M]`. -/
theorem no_upper_edge_NEGATIVE :
    ¬ ∃ s m M L, 0 < m ∧ IsOneEq (linE 31 s) L m M ∧ OneProps (linE 31 s) L := by
  rintro ⟨s, m, M, L, -, hEq, hP⟩
  have hw := linE_wealth_pos (by norm_num) hP
  obtain ⟨-, -, hall⟩ := hP
  have hL : ∀ t, 0 < L t := fun t => (hall t).1
  have hφ : ∀ t, phiL (linE 31 s) L 1 t = 1 / 8 := fun t => by
    rw [linE_phi (by norm_num) hL, show witW.β 1 = 1 / 4 by norm_num [witW],
      show (1 / 4 * ((31 + 1) / 2)⁻¹ : ℝ) = (1 / 8) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hφ0 : ∀ t, phiL (linE 31 s) L 0 t ≤ 1 := fun t => by
    rw [linE_phi (by norm_num) hL]
    exact Real.rpow_le_one (by norm_num [witW]) (by norm_num [witW]) (by norm_num)
  set w : ℕ → ℝ := fun t => thL (linE 31 s) L 1 t * OmL (linE 31 s) L t with hwd
  have hgrow : ∀ t, w t = 2 ^ t * w 0 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have h1 : w (t + 1) = 1 / 8 * ((31 + 1) / 2) * w t := by
        have h2 := (hall t).2.2.2.1 1
        rw [hφ, show RL1 (linE 31 s) L (t + 1) = (31 + 1) / 2 from linE_ret (hL (t + 1))] at h2
        exact h2
      rw [h1, ih, pow_succ]; ring
  have hbd : ∀ t, 7 / 8 * (2 ^ t * w 0) ≤ 24 * M := by
    intro t
    have hg := (hall t).2.2.2.2.2.1
    rw [Fin.sum_univ_two] at hg
    have h0 : 0 ≤ cjL (linE 31 s) L 0 t :=
      mul_nonneg (by linarith [hφ0 t]) (hw 0 t).le
    have h1 : cjL (linE 31 s) L 1 t = 7 / 8 * (2 ^ t * w 0) := by
      rw [← hgrow t]
      unfold cjL
      rw [hφ]
      norm_num [hwd]
    have h2 : fL (linE 31 s) L t = 95 / 4 * L t := by
      unfold fL fR
      show (1 - 1 / 4 - 0) * (31 * L t) + (1 - 1 / 2) * L t = _
      ring
    rw [h1, h2] at hg
    linarith [(hEq.2.1 t).2, hL t, hL (t + 1)]
  have hw0 : 0 < w 0 := hw 1 0
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (24 * M / (7 / 8 * w 0)) (one_lt_two : (1 : ℝ) < 2)
  rw [div_lt_iff₀ (by positivity)] at hn
  linarith [hbd n]

/-- **NEGATIVE (drops high returns at low capital).** With output `K` the
return is `1` at every capital level. Every household's wealth at least
halves at every date, so capital falls below any `m > 0`. No path of the
single chain stays in any range `[m, M]`. -/
theorem no_lower_edge_NEGATIVE :
    ¬ ∃ s m M L, 0 < m ∧ IsOneEq (linE 1 s) L m M ∧ OneProps (linE 1 s) L := by
  rintro ⟨s, m, M, L, hm, hEq, hP⟩
  have hw := linE_wealth_pos one_pos hP
  obtain ⟨-, -, hall⟩ := hP
  have hL : ∀ t, 0 < L t := fun t => (hall t).1
  have hR : ∀ t, RL1 (linE 1 s) L t = 1 := fun t => by
    have h : RL1 (linE 1 s) L t = (1 + 1) / 2 := linE_ret (hL t)
    rw [h]; norm_num
  have hφ : ∀ j t, phiL (linE 1 s) L j t ≤ 1 / 2 := fun j t => by
    rw [linE_phi one_pos hL]
    have hβ : 0 < witW.β j ∧ witW.β j ≤ 1 / 4 := by fin_cases j <;> norm_num [witW]
    calc (witW.β j * ((1 + 1) / 2)⁻¹) ^ (1 / (2 : ℝ)) ≤ (1 / 4) ^ (1 / (2 : ℝ)) := by
          refine Real.rpow_le_rpow ?_ ?_ (by norm_num)
          · have := hβ.1; positivity
          · norm_num; linarith [hβ.2]
      _ = 1 / 2 := by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
  have hdec : ∀ j t, thL (linE 1 s) L j t * OmL (linE 1 s) L t
      ≤ (1 / 2) ^ t * (thL (linE 1 s) L j 0 * OmL (linE 1 s) L 0) := by
    intro j t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [(hall t).2.2.2.1 j, hR, mul_one]
      calc _ ≤ 1 / 2 * (thL (linE 1 s) L j t * OmL (linE 1 s) L t) :=
            mul_le_mul_of_nonneg_right (hφ j t) (hw j t).le
        _ ≤ 1 / 2 * ((1 / 2) ^ t * (thL (linE 1 s) L j 0 * OmL (linE 1 s) L 0)) := by linarith
        _ = _ := by rw [pow_succ]; ring
  set W0 := ∑ j, thL (linE 1 s) L j 0 * OmL (linE 1 s) L 0 with hW0
  have hbd : ∀ t, m ≤ (1 / 2) ^ t * W0 := by
    intro t
    have hc := (hall t).2.1
    have hH := (hall t).2.2.2.2.1.2
    calc m ≤ L t := (hEq.2.1 t).1
      _ = ∑ j, FjL (linE 1 s) L j t := hc.symm
      _ ≤ ∑ j, (1 / 2) ^ t * (thL (linE 1 s) L j 0 * OmL (linE 1 s) L 0) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h1 := mul_nonneg ((linE_prim one_pos s).ℓ_nonneg j) hH
          have h2 := hdec j t
          unfold FjL
          rw [hR, div_one]
          linarith
      _ = _ := by rw [hW0, Finset.mul_sum]
  have hW : 0 < W0 := Finset.sum_pos (fun j _ => hw j 0) Finset.univ_nonempty
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hm hW) (by norm_num : (1 / 2 : ℝ) < 1)
  rw [lt_div_iff₀ hW] at hn
  linarith [hbd n]

end Linear

end CompleteLoopCapitalRange

#print axioms CompleteLoopCapitalRange.Prim.one_sub_delta
#print axioms CompleteLoopCapitalRange.Prim.lbar_nonneg
#print axioms CompleteLoopCapitalRange.Prim.gap_pos
#print axioms CompleteLoopCapitalRange.Prim.fR_pos
#print axioms CompleteLoopCapitalRange.Prim.capI_pos
#print axioms CompleteLoopCapitalRange.Prim.wg_eq
#print axioms CompleteLoopCapitalRange.Prim.wg_pos
#print axioms CompleteLoopCapitalRange.Prim.capI_lt
#print axioms CompleteLoopCapitalRange.Prim.aR_pos
#print axioms CompleteLoopCapitalRange.Prim.aR_lt_one
#print axioms CompleteLoopCapitalRange.Prim.ret_pos
#print axioms CompleteLoopCapitalRange.Prim.ret_mul
#print axioms CompleteLoopCapitalRange.Prim.ret_eq
#print axioms CompleteLoopCapitalRange.Prim.ret_anti
#print axioms CompleteLoopCapitalRange.Prim.flo_mono
#print axioms CompleteLoopCapitalRange.Prim.fhi_mono
#print axioms CompleteLoopCapitalRange.Prim.fR_le
#print axioms CompleteLoopCapitalRange.Prim.fR_ge
#print axioms CompleteLoopCapitalRange.Prim.fhi_pos
#print axioms CompleteLoopCapitalRange.Prim.capI_cont
#print axioms CompleteLoopCapitalRange.Prim.fR_cont
#print axioms CompleteLoopCapitalRange.Prim.wg_cont
#print axioms CompleteLoopCapitalRange.Prim.ret_cont
#print axioms CompleteLoopCapitalRange.Prim.PR_pos
#print axioms CompleteLoopCapitalRange.Prim.HU_pos
#print axioms CompleteLoopCapitalRange.PR_succ'
#print axioms CompleteLoopCapitalRange.HU_eq_sum
#print axioms CompleteLoopCapitalRange.ret_mul_rho
#print axioms CompleteLoopCapitalRange.kP_mem'
#print axioms CompleteLoopCapitalRange.zR_one_le
#print axioms CompleteLoopCapitalRange.phiU_mem
#print axioms CompleteLoopCapitalRange.phiU_eq
#print axioms CompleteLoopCapitalRange.HT_pos
#print axioms CompleteLoopCapitalRange.OmU_pos
#print axioms CompleteLoopCapitalRange.u0_pos
#print axioms CompleteLoopCapitalRange.u0_sum
#print axioms CompleteLoopCapitalRange.prU_pos
#print axioms CompleteLoopCapitalRange.MU_pos
#print axioms CompleteLoopCapitalRange.thU_pos
#print axioms CompleteLoopCapitalRange.thU_sum
#print axioms CompleteLoopCapitalRange.BU_mem
#print axioms CompleteLoopCapitalRange.thU_succ
#print axioms CompleteLoopCapitalRange.OmU_eq
#print axioms CompleteLoopCapitalRange.cU_pos
#print axioms CompleteLoopCapitalRange.cU_sum
#print axioms CompleteLoopCapitalRange.cU_last
#print axioms CompleteLoopCapitalRange.cU_step
#print axioms CompleteLoopCapitalRange.cU_zero
#print axioms CompleteLoopCapitalRange.raw_lt
#print axioms CompleteLoopCapitalRange.kpos
#print axioms CompleteLoopCapitalRange.comp_k
#print axioms CompleteLoopCapitalRange.rho_cont
#print axioms CompleteLoopCapitalRange.zR_cont
#print axioms CompleteLoopCapitalRange.phi_cont
#print axioms CompleteLoopCapitalRange.HU_cont
#print axioms CompleteLoopCapitalRange.u0_cont
#print axioms CompleteLoopCapitalRange.pr_cont
#print axioms CompleteLoopCapitalRange.thU_cont
#print axioms CompleteLoopCapitalRange.Psi_cont
#print axioms CompleteLoopCapitalRange.Psi_mem
#print axioms CompleteLoopCapitalRange.Psi_fixed
#print axioms CompleteLoopCapitalRange.fix_eq
#print axioms CompleteLoopCapitalRange.cut_never_binds
#print axioms CompleteLoopCapitalRange.finEq_of_fixed
#print axioms CompleteLoopCapitalRange.FinEq.K_pos
#print axioms CompleteLoopCapitalRange.FinEq.sum_le
#print axioms CompleteLoopCapitalRange.FinEq.c_le
#print axioms CompleteLoopCapitalRange.FinEq.c_add
#print axioms CompleteLoopCapitalRange.flo_gain
#print axioms CompleteLoopCapitalRange.consumption_floor
#print axioms CompleteLoopCapitalRange.return_floor
#print axioms CompleteLoopCapitalRange.prodRho_eq
#print axioms CompleteLoopCapitalRange.prodRho_le_of
#print axioms CompleteLoopCapitalRange.start_floor
#print axioms CompleteLoopCapitalRange.discount_bound
#print axioms CompleteLoopCapitalRange.wage_bound
#print axioms CompleteLoopCapitalRange.lim_mem
#print axioms CompleteLoopCapitalRange.lim_pos
#print axioms CompleteLoopCapitalRange.tendsto_comp
#print axioms CompleteLoopCapitalRange.tendsto_PR
#print axioms CompleteLoopCapitalRange.tendsto_disc
#print axioms CompleteLoopCapitalRange.tendsto_wterm
#print axioms CompleteLoopCapitalRange.lim_sumHyp
#print axioms CompleteLoopCapitalRange.lim_hsum
#print axioms CompleteLoopCapitalRange.tendsto_HT
#print axioms CompleteLoopCapitalRange.tendsto_zU
#print axioms CompleteLoopCapitalRange.tendsto_phiU
#print axioms CompleteLoopCapitalRange.HI_pos
#print axioms CompleteLoopCapitalRange.lim_u0_pos
#print axioms CompleteLoopCapitalRange.tendsto_u0
#print axioms CompleteLoopCapitalRange.lim_prL_pos
#print axioms CompleteLoopCapitalRange.tendsto_thU
#print axioms CompleteLoopCapitalRange.lim_eq
#print axioms CompleteLoopCapitalRange.limEq_exists
#print axioms CompleteLoopCapitalRange.hI_term
#print axioms CompleteLoopCapitalRange.hI_eq
#print axioms CompleteLoopCapitalRange.HI_rec
#print axioms CompleteLoopCapitalRange.good_of_lim
#print axioms CompleteLoopCapitalRange.fL_pos
#print axioms CompleteLoopCapitalRange.aL_pos
#print axioms CompleteLoopCapitalRange.RL1_pos
#print axioms CompleteLoopCapitalRange.phiL_pos'
#print axioms CompleteLoopCapitalRange.phiL_lt
#print axioms CompleteLoopCapitalRange.capI_eq
#print axioms CompleteLoopCapitalRange.RL1_mul
#print axioms CompleteLoopCapitalRange.g_rec
#print axioms CompleteLoopCapitalRange.th0L_pos'
#print axioms CompleteLoopCapitalRange.th0L_sum
#print axioms CompleteLoopCapitalRange.prL_pos'
#print axioms CompleteLoopCapitalRange.MnL_pos'
#print axioms CompleteLoopCapitalRange.thL_pos
#print axioms CompleteLoopCapitalRange.thL_sum
#print axioms CompleteLoopCapitalRange.thL_succ
#print axioms CompleteLoopCapitalRange.BtL_mem
#print axioms CompleteLoopCapitalRange.settle
#print axioms CompleteLoopCapitalRange.OmL_eq
#print axioms CompleteLoopCapitalRange.OmL_succ
#print axioms CompleteLoopCapitalRange.Omj_succ
#print axioms CompleteLoopCapitalRange.HhL_succ
#print axioms CompleteLoopCapitalRange.HhL_nonneg
#print axioms CompleteLoopCapitalRange.RFjL
#print axioms CompleteLoopCapitalRange.budgetL
#print axioms CompleteLoopCapitalRange.claimsL
#print axioms CompleteLoopCapitalRange.FjL_zero
#print axioms CompleteLoopCapitalRange.goodsL
#print axioms CompleteLoopCapitalRange.BtL_le_phi
#print axioms CompleteLoopCapitalRange.thL_mono
#print axioms CompleteLoopCapitalRange.FjL_nonneg_iff
#print axioms CompleteLoopCapitalRange.phiL_le_of_patient
#print axioms CompleteLoopCapitalRange.no_borrowing_of_bound
#print axioms CompleteLoopCapitalRange.no_borrowing_of_start
#print axioms CompleteLoopCapitalRange.ratio_le
#print axioms CompleteLoopCapitalRange.thL_tendsto_zero
#print axioms CompleteLoopCapitalRange.hI_floor
#print axioms CompleteLoopCapitalRange.less_patient_worker_borrows
#print axioms CompleteLoopCapitalRange.cjL_eq
#print axioms CompleteLoopCapitalRange.OmjL_pos
#print axioms CompleteLoopCapitalRange.household_plan_optimal
#print axioms CompleteLoopCapitalRange.tailJ_tendsto
#print axioms CompleteLoopCapitalRange.oneProps_good
#print axioms CompleteLoopCapitalRange.Prim.withCap
#print axioms CompleteLoopCapitalRange.LimEq.withCap
#print axioms CompleteLoopCapitalRange.one_chain_from_edges
#print axioms CompleteLoopCapitalRange.edges_exist
#print axioms CompleteLoopCapitalRange.one_chain_from_primitives
#print axioms CompleteLoopCapitalRange.outR_div
#print axioms CompleteLoopCapitalRange.theta_lt_one
#print axioms CompleteLoopCapitalRange.capCoef_pos
#print axioms CompleteLoopCapitalRange.outR_ratio_zero
#print axioms CompleteLoopCapitalRange.outR_ratio_inf
#print axioms CompleteLoopCapitalRange.outR_ratio_anti
#print axioms CompleteLoopCapitalRange.outR_mono'
#print axioms CompleteLoopCapitalRange.Plain.shares
#print axioms CompleteLoopCapitalRange.Plain.toPrim
#print axioms CompleteLoopCapitalRange.chain_of_plain
#print axioms CompleteLoopCapitalRange.milestone_from_primitives
#print axioms CompleteLoopCapitalRange.ordP_regular
#print axioms CompleteLoopCapitalRange.adminCost_surges
#print axioms CompleteLoopCapitalRange.ord_lamI
#print axioms CompleteLoopCapitalRange.ord_lam_mem
#print axioms CompleteLoopCapitalRange.surgeD_few
#print axioms CompleteLoopCapitalRange.ordE_plain
#print axioms CompleteLoopCapitalRange.fifth_surge_NEGATIVE
#print axioms CompleteLoopCapitalRange.assumed_range_empty_NEGATIVE
#print axioms CompleteLoopCapitalRange.ordinary_worker_borrows_NEGATIVE
#print axioms CompleteLoopCapitalRange.ordinary_witness
#print axioms CompleteLoopCapitalRange.evenP_regular
#print axioms CompleteLoopCapitalRange.evenE_plain
#print axioms CompleteLoopCapitalRange.no_debt_witness
#print axioms CompleteLoopCapitalRange.surge_witness
#print axioms CompleteLoopCapitalRange.linE_prim
#print axioms CompleteLoopCapitalRange.linE_ret
#print axioms CompleteLoopCapitalRange.linE_phi
#print axioms CompleteLoopCapitalRange.linE_wealth_pos
#print axioms CompleteLoopCapitalRange.no_upper_edge_NEGATIVE
#print axioms CompleteLoopCapitalRange.no_lower_edge_NEGATIVE
