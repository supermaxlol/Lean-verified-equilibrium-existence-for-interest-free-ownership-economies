import ResaleUnique

/-! Stage 734: the boundary signs of resale excess demand, derived (717/727/731's open item).

Setting of 731 (quasilinear households, trade value `u k x − p · b k · x` strictly concave in `x ∈ [0, 1]`,
`b k > 0` buyers, `b k < 0` sellers; outside supply `sup` continuous and strictly increasing).
(i)   `zero_of_antitone`: a seller whose non-price value `u k` does not rise as it sells (it gets nothing from
      parting with its unit except the price) sells NOTHING at price 0.
(ii)  `excess_zero`: hence, if outside supply is zero at price zero (`sup 0 ≤ 0`), excess demand at price 0 is
      `E(0) ≥ 0`. This sign is now derived, not assumed.
(iii) `resale_regimes`: the sign at the new-unit price `q` is not an assumption but the regime split of 717:
      either `E(q) ≤ 0` and there is exactly one clearing resale price in `[0, q]` (731), or `E(q) > 0`, i.e.
      buyers still want installed units at the new-unit price, so new units are produced and 717(a) applies
      (resale price = `q`). Every case is covered.
Not claimed: that the no-production regime occurs for given primitives (it is one of the two cases).
Status: PARTIAL. Integrated and compiled in the library. -/
noncomputable section
open scoped BigOperators
open Set

namespace ResaleBoundary

/-- (i) A seller with a non-rising value of selling sells nothing at a zero price. -/
lemma zero_of_antitone {u : ℝ → ℝ} (hsc : StrictConcaveOn ℝ (Icc (0 : ℝ) 1) u)
    (ha : AntitoneOn u (Icc (0 : ℝ) 1)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hmax : u 0 ≤ u x) : x = 0 := by
  by_contra hne
  have hx0 : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hne)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hm : x / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hx.2]⟩
  have key := hsc.2 h0 hx (ne_of_lt hx0) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  simp only [smul_eq_mul, mul_zero, zero_add] at key
  have e : 1 / 2 * x = x / 2 := by ring
  rw [e] at key
  have hle : u (x / 2) ≤ u 0 := ha h0 hm (by linarith)
  linarith

/-- (ii)+(iii) Both regimes, with the sign at zero derived. -/
theorem resale_regimes {ι : Type*} [Fintype ι] {u : ι → ℝ → ℝ} (hu : ∀ k, Continuous (u k)) (b : ι → ℝ)
    (hsc : ∀ k p, StrictConcaveOn ℝ (Icc (0 : ℝ) 1) (fun x => u k x - p * b k * x))
    (hsell : ∀ k, b k < 0 → AntitoneOn (u k) (Icc (0 : ℝ) 1))
    {sup : ℝ → ℝ} (hs : Continuous sup) (hsm : StrictMono sup) (hs0 : sup 0 ≤ 0) {q : ℝ} (hq : 0 ≤ q) :
    ∃ g : ι → ℝ → ℝ, (∀ k, Continuous (g k)) ∧ 0 ≤ ∑ k, b k * g k 0 - sup 0 ∧
      ((∃ p ∈ Icc 0 q, ∑ k, b k * g k p - sup p = 0 ∧
          ∀ p' ∈ Icc 0 q, ∑ k, b k * g k p' - sup p' = 0 → p' = p) ∨
        0 < ∑ k, b k * g k q - sup q) := by
  obtain ⟨g, hgc, hg, hex⟩ := ResaleDemand.resale_clears
    (V := fun k pz => u k pz.2 - pz.1 * b k * pz.2)
    (fun k => ((hu k).comp continuous_snd).sub ((continuous_fst.mul continuous_const).mul continuous_snd))
    hsc b hs hq
  have hterm : ∀ k, 0 ≤ b k * g k 0 := by
    intro k
    rcases lt_or_ge (b k) 0 with hb | hb
    · have hsc0 : StrictConcaveOn ℝ (Icc (0 : ℝ) 1) (u k) := by simpa using hsc k 0
      have hmax : u k 0 ≤ u k (g k 0) := by
        have := (hg k 0).2 0 ⟨le_rfl, zero_le_one⟩
        simpa using this
      rw [zero_of_antitone hsc0 (hsell k hb) (hg k 0).1 hmax, mul_zero]
    · exact mul_nonneg hb (hg k 0).1.1
  have hE0 : 0 ≤ ∑ k, b k * g k 0 - sup 0 := by
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hterm k
    linarith
  refine ⟨g, hgc, hE0, ?_⟩
  by_cases hq' : ∑ k, b k * g k q - sup q ≤ 0
  · left
    obtain ⟨p, hp, hE⟩ := hex hE0 hq'
    have hanti := ResaleUnique.excess_anti (u := u) (b := b) (fun k p => (hg k p).1)
      (fun k p => (hg k p).2) hsm
    exact ⟨p, hp, hE, fun p' hp' hE' =>
      ResalePrice.clearing_unique (hanti.strictAntiOn _) hp' hp hE' hE⟩
  · right; push Not at hq'; exact hq'

/-- Witness: one seller (`Fin 1`) with value `u x = -(x ^ 2)`, trade
capacity `b = -1`, outside supply `sup p = p`, `q = 1`. The seller's value
is antitone on `Icc 0 1`, so `resale_regimes` is applied by name: the
continuous optimal-share function exists, excess demand at price `0` is
nonnegative (derived, not assumed), and either there is a unique clearing
price in `Icc 0 1` or excess demand at `q = 1` is positive. -/
theorem resale_regimes_witness :
    ∃ g : Fin 1 → ℝ → ℝ, (∀ k : Fin 1, Continuous (g k)) ∧
      (0 : ℝ) ≤ (∑ k : Fin 1, (-1 : ℝ) * g k 0) - 0 ∧
      ((∃ (p : ℝ), p ∈ Icc (0 : ℝ) 1 ∧
          (∑ k : Fin 1, (-1 : ℝ) * g k p) - p = 0 ∧
          ∀ (p' : ℝ), p' ∈ Icc (0 : ℝ) 1 →
            (∑ k : Fin 1, (-1 : ℝ) * g k p') - p' = 0 → p' = p) ∨
        0 < (∑ k : Fin 1, (-1 : ℝ) * g k 1) - 1) := by
  exact resale_regimes (ι := Fin 1)
    (u := fun (_ : Fin 1) (x : ℝ) => -(x ^ 2))
    (fun _ : Fin 1 => by fun_prop)
    (fun _ : Fin 1 => (-1 : ℝ))
    (fun (_ : Fin 1) (p : ℝ) =>
      ((FavouriteContinuity.quad_strict (p / 2)).add_const
        ((p / 2) ^ 2)).congr (fun (x : ℝ) (_hx : x ∈ Icc (0 : ℝ) 1) => by simp only [Pi.add_apply]; ring))
    (fun (_k : Fin 1) (_hb : (-1 : ℝ) < 0) => by
      intro x hx y hy hxy
      show -(y ^ 2) ≤ -(x ^ 2)
      nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (add_nonneg hx.1 hy.1)])
    (sup := fun p : ℝ => p) continuous_id strictMono_id le_rfl
    (q := (1 : ℝ)) zero_le_one

/-- NEGATIVE: dropping the named hypothesis `hsell` (a seller's non-price
value is antitone) in `resale_regimes`, in the same one-seller model
(capacity `b = -1`, supply `sup p = p`, `q = 1`) but with value
`u x = -(x - 1) ^ 2`, which rises on `Icc 0 1` and is not antitone there.
Strict concavity of the objective is retained. At price `0` the seller
optimally sells the whole unit (`x = 1` maximises `u`), so excess demand
at price `0` is `-1 - 0 = -1 < 0`: the derived sign `E 0 ≥ 0` fails.
(The headline conclusion does not tie its existential `g` to optimality,
so the failure is exhibited at the concrete optimal share `g ≡ 1`.) -/
theorem resale_regimes_without_antitone_seller_NEGATIVE :
    (∀ (p : ℝ), StrictConcaveOn ℝ (Icc (0 : ℝ) 1)
      (fun x : ℝ => -(x - 1) ^ 2 - p * (-1 : ℝ) * x)) ∧
    ¬ AntitoneOn (fun x : ℝ => -(x - 1) ^ 2) (Icc (0 : ℝ) 1) ∧
    (∀ (x : ℝ), x ∈ Icc (0 : ℝ) 1 → -(x - 1) ^ 2 ≤ -((1 : ℝ) - 1) ^ 2) ∧
    ¬ (0 : ℝ) ≤ (∑ _k : Fin 1, (-1 : ℝ) * (1 : ℝ)) - 0 := by
  refine ⟨fun (p : ℝ) =>
      ((FavouriteContinuity.quad_strict (1 + p / 2)).add_const
        ((1 + p / 2) ^ 2 - 1)).congr
        (fun (x : ℝ) (_hx : x ∈ Icc (0 : ℝ) 1) => by simp only [Pi.add_apply]; ring), ?_, ?_, ?_⟩
  · intro hanti
    have h := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    norm_num at h
  · intro x _hx
    nlinarith [sq_nonneg (x - 1)]
  · norm_num [Fin.sum_univ_one]

end ResaleBoundary

end

#print axioms ResaleBoundary.resale_regimes
#print axioms ResaleBoundary.resale_regimes_witness
#print axioms ResaleBoundary.resale_regimes_without_antitone_seller_NEGATIVE
