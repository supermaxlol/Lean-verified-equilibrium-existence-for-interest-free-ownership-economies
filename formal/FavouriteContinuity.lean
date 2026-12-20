import ForeseenFixed

/-! Stage 554: favourites move continuously, so a foreseen median rate exists.

Stage 550 needs each household's favourite rate to be continuous in the anticipated rate. Here this is derived from
values that are jointly continuous and strictly concave in the household's own choice (Berge's maximum theorem, unique
maximiser case; the argument is that of `ConsumptionFloor.argmax_continuousAt`, repeated here to keep imports light).

(i) `argmax_continuousAt`: a unique maximiser on a fixed compact set moves continuously with the parameter.
(ii) `strict_unique`: a strictly concave function on `[0, 1]` has at most one maximiser.
(iii) `favourite_continuous`: continuous, strictly concave values give one favourite per anticipated rate, continuous
      in that rate.
(iv) `foreseen_median`: with such values, some anticipated rate `τ` is the weighted median of the favourites at `τ`.

Status: PROVED for values continuous on `ℝ × ℝ` and strictly concave on `[0, 1]` in the household's own rate. Stage
524's `VC` is shown concave (not strictly) in the rate and continuous on `[0, 1]`; showing strict concavity and joint
continuity in the anticipated rate there is OPEN, so this applies to stage 524 only once that is shown; stage 561 (`StrictPoolValue`) shows it for log utility. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Set Filter Topology

namespace FavouriteContinuity

/-- (i) Berge, unique-maximiser case. -/
theorem argmax_continuousAt {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    (K : Set X) (hK : IsCompact K) (f : P × X → ℝ) (hf : Continuous f) (g : P → X)
    (hgK : ∀ p, g p ∈ K) (hg : ∀ p, ∀ x ∈ K, f (p, x) ≤ f (p, g p))
    (huniq : ∀ p, ∀ x ∈ K, (∀ y ∈ K, f (p, y) ≤ f (p, x)) → x = g p) (p0 : P) :
    ContinuousAt g p0 := by
  refine hK.tendsto_nhds_of_unique_mapClusterPt (Filter.Eventually.of_forall hgK)
    fun x hxK hcl => ?_
  apply huniq p0 x hxK
  intro y hy
  by_contra hlt
  rw [not_le] at hlt
  have hc : Continuous fun p : P × X => f p - f (p.1, y) :=
    hf.sub (hf.comp (by fun_prop))
  have hev : ∀ᶠ p in 𝓝 (p0, x), f p - f (p.1, y) < 0 :=
    hc.continuousAt.eventually (gt_mem_nhds (show f (p0, x) - f (p0, y) < 0 by linarith))
  rw [nhds_prod_eq] at hev
  obtain ⟨pa, hpa, pb, hpb, hprod⟩ := Filter.eventually_prod_iff.1 hev
  obtain ⟨p, hpb', hpa'⟩ := ((hcl.frequently hpb).and_eventually hpa).exists
  have h1 := hprod hpa' hpb'
  have h2 := hg p y hy
  simp only at h1
  linarith

/-- (ii) At most one maximiser of a strictly concave function. -/
theorem strict_unique {φ : ℝ → ℝ} (hφ : StrictConcaveOn ℝ (Icc (0 : ℝ) 1) φ) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hxm : ∀ z ∈ Icc (0 : ℝ) 1, φ z ≤ φ x)
    (hym : ∀ z ∈ Icc (0 : ℝ) 1, φ z ≤ φ y) : x = y := by
  by_contra hne
  have hlt := hφ.2 hx hy hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ Icc (0 : ℝ) 1 :=
    (convex_Icc 0 1) hx hy (by norm_num) (by norm_num) (by norm_num)
  have h1 := hxm _ hmid
  have h2 := hym x hx
  simp only [smul_eq_mul] at hlt h1
  linarith

/-- (iii) Favourites exist, are unique and move continuously. -/
theorem favourite_continuous {V : ℝ × ℝ → ℝ} (hV : Continuous V)
    (hsc : ∀ τ, StrictConcaveOn ℝ (Icc (0 : ℝ) 1) (fun x => V (τ, x))) :
    ∃ g : ℝ → ℝ, Continuous g ∧ ∀ τ, g τ ∈ Icc (0 : ℝ) 1 ∧
      ∀ x ∈ Icc (0 : ℝ) 1, V (τ, x) ≤ V (τ, g τ) := by
  have hex : ∀ τ, ∃ x ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1, V (τ, z) ≤ V (τ, x) := fun τ => by
    obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
      (hV.comp (Continuous.prodMk_right τ)).continuousOn
    exact ⟨x, hx, fun z hz => hmax hz⟩
  choose g hgK hg using hex
  refine ⟨g, continuous_iff_continuousAt.2 fun τ0 =>
    argmax_continuousAt (Icc 0 1) isCompact_Icc V hV g hgK hg
      (fun τ x hx hxm => strict_unique (hsc τ) hx (hgK τ) hxm (hg τ)) τ0, fun τ => ⟨hgK τ, hg τ⟩⟩

/-- (iv) A foreseen median rate exists. -/
theorem foreseen_median {ι : Type*} [Fintype ι] [Nonempty ι] {w : ι → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hW : 0 < ∑ k, w k) {V : ι → ℝ × ℝ → ℝ} (hV : ∀ k, Continuous (V k))
    (hsc : ∀ k τ, StrictConcaveOn ℝ (Icc (0 : ℝ) 1) (fun x => V k (τ, x))) :
    ∃ f : ι → ℝ → ℝ, (∀ k τ, ∀ x ∈ Icc (0 : ℝ) 1, V k (τ, x) ≤ V k (τ, f k τ)) ∧
      ∃ τ ∈ Icc (0 : ℝ) 1, ForeseenFixed.lmed w (fun k => f k τ) = τ ∧
        ∑ k, w k ≤ 2 * ∑ k ∈ Finset.univ.filter (fun k => f k τ ≤ τ), w k ∧
        ∑ k, w k ≤ 2 * ∑ k ∈ Finset.univ.filter (fun k => τ ≤ f k τ), w k := by
  choose f hfc hf using fun k => favourite_continuous (hV k) (hsc k)
  refine ⟨f, fun k τ => (hf k τ).2, ?_⟩
  exact ForeseenFixed.foreseen_fixed hw hW (fun k => (hfc k).continuousOn)
    (fun k τ _ => (hf k τ).1)

/-- A quadratic is strictly concave on `[0, 1]`: the gap is `a * b * (x - y) ^ 2`. -/
theorem quad_strict (c : ℝ) : StrictConcaveOn ℝ (Icc (0 : ℝ) 1) (fun x => -(x - c) ^ 2) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x _ y _ hxy a b ha hb hab
  simp only [smul_eq_mul]
  have key : -((a * x + b * y) - c) ^ 2 - (a * (-(x - c) ^ 2) + b * (-(y - c) ^ 2))
      = a * b * (x - y) ^ 2 := by
    linear_combination -(a * x ^ 2 + b * y ^ 2 - c ^ 2) * hab
  have hpos : 0 < a * b * (x - y) ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
  linarith

/-- Concrete values for the witness: household `k` peaks at `τ / 2 + (k + 1) / 4`. -/
def witnessV (k : Fin 2) (q : ℝ × ℝ) : ℝ := -(q.2 - (q.1 / 2 + (k.val + 1) / 4)) ^ 2

/-- Values for the NEGATIVE: the peak jumps from `1` to `0` at anticipated rate `1 / 2`. -/
def stepV (_k : Fin 2) (q : ℝ × ℝ) : ℝ := -(q.2 - (if q.1 < 1 / 2 then 1 else 0)) ^ 2

/-- Witness for `foreseen_median`: two households of weight `1` with values
`witnessV`; joint continuity and strict concavity are checked and the headline applied. -/
theorem foreseen_median_witness :
    ∃ f : Fin 2 → ℝ → ℝ, (∀ k τ, ∀ x ∈ Icc (0 : ℝ) 1, witnessV k (τ, x) ≤ witnessV k (τ, f k τ)) ∧
      ∃ τ ∈ Icc (0 : ℝ) 1, ForeseenFixed.lmed ![1, 1] (fun k => f k τ) = τ ∧
        ∑ k, (![1, 1] : Fin 2 → ℝ) k
          ≤ 2 * ∑ k ∈ Finset.univ.filter (fun k => f k τ ≤ τ), (![1, 1] : Fin 2 → ℝ) k ∧
        ∑ k, (![1, 1] : Fin 2 → ℝ) k
          ≤ 2 * ∑ k ∈ Finset.univ.filter (fun k => τ ≤ f k τ), (![1, 1] : Fin 2 → ℝ) k := by
  refine foreseen_median (w := ![1, 1]) (V := witnessV) ?_ ?_ ?_ ?_
  · intro k
    fin_cases k <;> norm_num
  · norm_num [Fin.sum_univ_two]
  · intro k
    unfold witnessV
    fun_prop
  · intro k τ
    exact quad_strict (τ / 2 + (k.val + 1) / 4)

/-- NEGATIVE for `foreseen_median`, dropping the named hypothesis `hV` (joint
continuity) in the same two-household model: the values `stepV` are still strictly
concave in the own rate, so each favourite is forced to be the peak (`1` below
`1 / 2`, `0` at or above), and no anticipated rate is the median favourite. -/
theorem foreseen_median_NEGATIVE :
    (∀ k : Fin 2, ∀ τ, StrictConcaveOn ℝ (Icc (0 : ℝ) 1) (fun x => stepV k (τ, x))) ∧
      ¬ ∃ f : Fin 2 → ℝ → ℝ,
        (∀ k τ, ∀ x ∈ Icc (0 : ℝ) 1, stepV k (τ, x) ≤ stepV k (τ, f k τ)) ∧
        ∃ τ ∈ Icc (0 : ℝ) 1, ForeseenFixed.lmed ![1, 1] (fun k => f k τ) = τ := by
  constructor
  · intro k τ
    exact quad_strict (if τ < 1 / 2 then 1 else 0)
  · rintro ⟨f, hf, τ, hτ, he⟩
    have hpeak : ∀ k, f k τ = if τ < 1 / 2 then 1 else 0 := by
      intro k
      have hmem : (if τ < 1 / 2 then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := by
        split_ifs <;> constructor <;> norm_num
      have hle := hf k τ _ hmem
      unfold stepV at hle
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero] at hle
      have hsq : (f k τ - (if τ < 1 / 2 then (1 : ℝ) else 0)) ^ 2 ≤ 0 := by linarith
      have : f k τ - (if τ < 1 / 2 then (1 : ℝ) else 0) = 0 :=
        pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.1 (le_antisymm hsq (sq_nonneg _))
      linarith
    obtain ⟨i, hi⟩ := ForeseenFixed.lmed_mem (w := ![1, 1])
      (fun k => by fin_cases k <;> norm_num) (by norm_num [Fin.sum_univ_two])
      (fun k => f k τ)
    rw [hi, hpeak i] at he
    split_ifs at he <;> linarith [hτ.1, hτ.2]

end FavouriteContinuity

end

#print axioms FavouriteContinuity.argmax_continuousAt
#print axioms FavouriteContinuity.favourite_continuous
#print axioms FavouriteContinuity.foreseen_median
#print axioms FavouriteContinuity.foreseen_median_witness
#print axioms FavouriteContinuity.foreseen_median_NEGATIVE
