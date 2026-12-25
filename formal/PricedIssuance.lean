import DynamicContribution

/-! Stage 459: ownership issued at a market price.

**Status: PROVED.**

Stage 455 issued one unit per unit contributed. Here new units are sold at a positive price
`p_s` at date `s`: household `i` contributes `c_i > 0` each date and receives `c_i / p_s`
units. With cumulative purchasing power `S_t = Σ_{s<t} 1/p_s`, it holds `u0_i + S_t c_i` of
`N0 + S_t C` units.

(i) `share_gap`: exactly, `share_i − c_i/C = (u0_i C − N0 c_i)/(C (N0 + S C))` for any `S ≥ 0`.
(ii) `slow_prices_wash_out`: if `S_t → ∞` (prices do not rise too fast, `Σ 1/p = ∞`, e.g.
     bounded prices), shares → `c_i / C`: initial endowments wash out as in 455.
(iii) `fast_prices_persist`: if `S_t → S∞` (prices rise fast enough that `Σ 1/p < ∞`), shares →
      `(u0_i + c_i S∞)/(N0 + C S∞)`: initial endowments persist.
(iv) `geometric_example`: with `p_s = 2^s`, `S_t → 2`, so shares tend to
     `(u0_i + 2 c_i)/(N0 + 2 C)`.
Rising ownership prices therefore protect incumbent owners' shares against dilution by
newcomers' contributions; whether endowments wash out depends on the price path, not only on
the rule.

Not proved: prices determined jointly with these contributions (the price path is given). -/
noncomputable section
open scoped BigOperators
open Filter Topology

namespace PricedIssuance

variable {H : Type*} [Fintype H]

def S (p : ℕ → ℝ) (t : ℕ) : ℝ := ∑ s ∈ Finset.range t, 1 / p s

def share (u0 c : H → ℝ) (x : ℝ) (i : H) : ℝ := (u0 i + x * c i) / ∑ j, (u0 j + x * c j)

theorem total_eq (u0 c : H → ℝ) (x : ℝ) :
    ∑ j, (u0 j + x * c j) = ∑ j, u0 j + x * ∑ j, c j := by
  rw [Finset.sum_add_distrib, Finset.mul_sum]

theorem share_gap {u0 c : H → ℝ} (hN : 0 < ∑ i, u0 i) (hC : 0 < ∑ i, c i) {x : ℝ} (hx : 0 ≤ x)
    (i : H) :
    share u0 c x i - c i / ∑ k, c k
      = (u0 i * ∑ k, c k - (∑ k, u0 k) * c i) / ((∑ k, c k) * (∑ k, u0 k + x * ∑ k, c k)) := by
  unfold share; rw [total_eq]
  have : 0 < ∑ k, u0 k + x * ∑ k, c k := by positivity
  field_simp; ring

theorem slow_prices_wash_out {u0 c : H → ℝ} (hN : 0 < ∑ i, u0 i) (hC : 0 < ∑ i, c i)
    {x : ℕ → ℝ} (hx0 : ∀ t, 0 ≤ x t) (hx : Tendsto x atTop atTop) (i : H) :
    Tendsto (fun t => share u0 c (x t) i) atTop (𝓝 (c i / ∑ k, c k)) := by
  set C := ∑ k, c k
  set N0 := ∑ k, u0 k
  have hg : Tendsto (fun t => C * (N0 + x t * C)) atTop atTop :=
    (tendsto_atTop_add_const_left _ N0 (hx.atTop_mul_const hC)).const_mul_atTop hC
  have hd := (tendsto_const_nhds (x := u0 i * C - N0 * c i)).div_atTop hg
  have e : ∀ t, share u0 c (x t) i
      = c i / C + (u0 i * C - N0 * c i) / (C * (N0 + x t * C)) := fun t => by
    rw [← share_gap hN hC (hx0 t) i]; ring
  simp only [e]
  simpa using (tendsto_const_nhds (x := c i / C)).add hd

theorem fast_prices_persist {u0 c : H → ℝ} (hN : 0 < ∑ i, u0 i) (hC : 0 < ∑ i, c i)
    {x : ℕ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hx : Tendsto x atTop (𝓝 L)) (i : H) :
    Tendsto (fun t => share u0 c (x t) i) atTop
      (𝓝 ((u0 i + L * c i) / (∑ j, u0 j + L * ∑ j, c j))) := by
  have hden : ∑ j, u0 j + L * ∑ j, c j ≠ 0 := by positivity
  have e : ∀ t, share u0 c (x t) i = (u0 i + x t * c i) / (∑ j, u0 j + x t * ∑ j, c j) :=
    fun t => by unfold share; rw [total_eq]
  simp only [e]
  exact ((tendsto_const_nhds.add (hx.mul tendsto_const_nhds)).div
    (tendsto_const_nhds.add (hx.mul tendsto_const_nhds)) hden)

theorem geometric_example : Tendsto (S fun s => (2 : ℝ) ^ s) atTop (𝓝 2) := by
  have h := hasSum_geometric_two.tendsto_sum_nat
  refine h.congr fun t => ?_
  unfold S
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [one_div_pow]

theorem geometric_shares {u0 c : H → ℝ} (hN : 0 < ∑ i, u0 i) (hC : 0 < ∑ i, c i) (i : H) :
    Tendsto (fun t => share u0 c (S (fun s => (2 : ℝ) ^ s) t) i) atTop
      (𝓝 ((u0 i + 2 * c i) / (∑ j, u0 j + 2 * ∑ j, c j))) :=
  fast_prices_persist hN hC (by norm_num) geometric_example i

/-- Witness: initial units `(3, 1)`, contributions `(1, 1)`. With cumulative
purchasing power `x t = t`, `slow_prices_wash_out` sends household `0`'s share
to `1/2`; with geometric prices `p s = 2^s`, `geometric_shares` sends it to
`5/8` instead — the endowment persists. -/
theorem slow_prices_wash_out_witness :
    Filter.Tendsto (fun t : ℕ => share ![3, 1] ![1, 1] t 0) Filter.atTop (nhds (1 / 2)) ∧
      Filter.Tendsto (fun t => share ![3, 1] ![1, 1] (S (fun s => (2 : ℝ) ^ s) t) 0)
        Filter.atTop (nhds (5 / 8)) := by
  have h1 := slow_prices_wash_out (u0 := ![3, 1]) (c := ![1, 1])
    (by norm_num [Fin.sum_univ_two]) (by norm_num [Fin.sum_univ_two])
    (x := fun t : ℕ => t) (fun t => Nat.cast_nonneg t)
    tendsto_natCast_atTop_atTop 0
  norm_num [Fin.sum_univ_two] at h1
  have h2 := geometric_shares (u0 := ![3, 1]) (c := ![1, 1])
    (by norm_num [Fin.sum_univ_two]) (by norm_num [Fin.sum_univ_two]) 0
  norm_num [Fin.sum_univ_two] at h2
  exact ⟨h1, h2⟩

/-- NEGATIVE: same initial units and contributions, but dropping the named
hypothesis `hx` (`Tendsto x atTop atTop`) with constant purchasing power
`x t = 0`: household `0`'s share stays at `3/4` and does not wash out to
`1/2`. -/
theorem slow_prices_wash_out_NEGATIVE :
    ¬ Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop Filter.atTop ∧
    ¬ Filter.Tendsto (fun _t : ℕ => share ![3, 1] ![1, 1] 0 0) Filter.atTop (nhds (1 / 2)) := by
  refine ⟨fun h => by
    have := (Filter.tendsto_atTop.1 h) 1
    obtain ⟨t, ht⟩ := Filter.eventually_atTop.1 this
    have := ht t le_rfl
    norm_num at this, ?_⟩
  have heq : (fun _t : ℕ => share ![3, 1] ![1, 1] 0 0) = fun _ => (3 : ℝ) / 4 := by
    funext t
    norm_num [share, Fin.sum_univ_two]
  intro h
  rw [heq] at h
  have := tendsto_nhds_unique h tendsto_const_nhds
  norm_num at this

end PricedIssuance

#print axioms PricedIssuance.total_eq
#print axioms PricedIssuance.share_gap
#print axioms PricedIssuance.slow_prices_wash_out
#print axioms PricedIssuance.fast_prices_persist
#print axioms PricedIssuance.geometric_example
#print axioms PricedIssuance.geometric_shares
#print axioms PricedIssuance.slow_prices_wash_out_witness
#print axioms PricedIssuance.slow_prices_wash_out_NEGATIVE
