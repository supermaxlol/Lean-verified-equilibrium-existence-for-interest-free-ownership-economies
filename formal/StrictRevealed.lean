import ContinuousRevealed

/-! Stage 647: STRICTLY quasi-concave, strictly monotone, continuous utilities for Debreu consumers.

Stage 637 gave each Debreu consumer `x_k(p) = w(p)(e_k − p_k p)` a continuous, monotone, quasi-concave utility, but
with flat pieces (the ray through `x_k(p)` is indifferent), so choices were not unique. Gap D asked for STRICT
convexity. Here the flat pieces are bent away by a "flattening" function `h`.

Data: a compact price set `P` of unit prices with `p_k ≥ ε`, a weight `w` continuous on `P` with `ε ≤ w ≤ W`, and
`h : ℝ → ℝ` continuous, strictly convex, `h 0 = 0`, `h > 0` off `0`, with slope below one
(`h b − h a < b − a` for `a < b`), and COMPATIBLE with the trades:

  `∑_s q_s h(x_s(p) − x_s(q)) ≤ ε² (1 − q · p)`  for all `p, q ∈ P`.                      (★)

With `φ(t) = t − h(t)` (strictly concave, strictly increasing) and `ψ(t) = t/ε` for `t ≥ 0`, `t/W` for `t < 0`,

  `G(q, y) = −q_k + ψ( ∑_s q_s φ(y_s − x_s(q)) )`,   `U(y) = inf_{q ∈ P} G(q, y)`.

(i)   `U_trade`: `U(x(p)) = −p_k` (the `q`-term at `x(p)` is at least `−p_k`; this uses (★), `w ≥ ε`, `w ≤ W`).
(ii)  `rational_strict`: every OTHER bundle in the budget `p · y ≤ 0` is strictly worse: the choice is unique.
(iii) `strict_qc`: `U(t a + (1 − t) b) > min(U a, U b)` for `a ≠ b`, `0 < t < 1` (the infimum is attained on the
      compact `P`, and each `G(q, ·)` is strictly quasi-concave).
(iv)  `strict_mono`: more of some good and no less of any is strictly better.
(v)   `continuous`: `U` is continuous (infimum over a compact set of a jointly continuous function).

So Gap D is reduced to the existence of a compatible flattening `h`. The quadratic `h(t) = c t²` works only if
`w` is Lipschitz; for merely continuous `w`, `h` must be flatter than any quadratic near `0` at a rate set by the
modulus of continuity of `x`. That existence is stage 648.
Status: PARTIAL. Integrated and compiled in the library. -/
noncomputable section
open scoped BigOperators
open Finset Set

namespace StrictRevealed
open ContinuousMantel

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The kinked increasing transform. -/
def ψ (ε W t : ℝ) : ℝ := if 0 ≤ t then t / ε else t / W

/-- The strictly concave score of bundle `y` around anchor `a` at price `q`. -/
def I (h : ℝ → ℝ) (a q y : S → ℝ) : ℝ := ∑ s, q s * ((y s - a s) - h (y s - a s))

/-- The per-price utility. -/
def G (ε W : ℝ) (h : ℝ → ℝ) (k : S) (w : (S → ℝ) → ℝ) (q y : S → ℝ) : ℝ :=
  -q k + ψ ε W (I h (trade w k q) q y)

/-- The utility. -/
def U (P : Set (S → ℝ)) (ε W : ℝ) (h : ℝ → ℝ) (k : S) (w : (S → ℝ) → ℝ) (y : S → ℝ) : ℝ :=
  sInf ((fun q => G ε W h k w q y) '' P)

variable {ε W : ℝ}

lemma ψ_zero : ψ ε W 0 = 0 := by simp [ψ]

lemma ψ_lt (hε : 0 < ε) (hW : 0 < W) {a b : ℝ} (hab : a < b) : ψ ε W a < ψ ε W b := by
  unfold ψ
  split_ifs with ha hb hb
  · exact div_lt_div_of_pos_right hab hε
  · linarith
  · exact (div_neg_of_neg_of_pos (not_le.1 ha) hW).trans_le (div_nonneg hb hε.le)
  · exact div_lt_div_of_pos_right hab hW

lemma ψ_le (hε : 0 < ε) (hW : 0 < W) {a b : ℝ} (hab : a ≤ b) : ψ ε W a ≤ ψ ε W b := by
  rcases eq_or_lt_of_le hab with h | h
  · rw [h]
  · exact (ψ_lt hε hW h).le

lemma ψ_cont : Continuous (ψ ε W) := by
  unfold ψ
  refine continuous_if_le continuous_const continuous_id (continuous_id.div_const _).continuousOn
    (continuous_id.div_const _).continuousOn fun t ht => ?_
  rw [← ht]; simp

variable {h : ℝ → ℝ}

lemma phi_le (hsl : ∀ a b, a < b → h b - h a < b - a) {u v : ℝ} (huv : u ≤ v) :
    u - h u ≤ v - h v := by
  rcases eq_or_lt_of_le huv with e | l
  · rw [e]
  · linarith [hsl u v l]

omit [DecidableEq S] in
lemma I_eq (a q y : S → ℝ) : I h a q y = dot q y - dot q a - ∑ s, q s * h (y s - a s) := by
  unfold I dot
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun s _ => by ring

omit [DecidableEq S] in
/-- The score at the anchor is zero. -/
lemma I_self (h0 : h 0 = 0) (a q : S → ℝ) : I h a q a = 0 := by
  unfold I; simp [h0]

omit [DecidableEq S] in
/-- (ii) helper: off the anchor, inside the budget, the score is negative. -/
lemma I_neg (h0 : h 0 = 0) (hpos : ∀ t, t ≠ 0 → 0 < h t) {p a y : S → ℝ} (hp : ∀ s, 0 < p s) (ha : dot p a = 0)
    (hy : dot p y ≤ 0) (hne : y ≠ a) : I h a p y < 0 := by
  rw [I_eq, ha]
  obtain ⟨s0, hs0⟩ : ∃ s, y s ≠ a s := by
    by_contra hc; push Not at hc; exact hne (funext hc)
  have hh : ∀ s, 0 ≤ p s * h (y s - a s) := fun s => by
    by_cases e : y s - a s = 0
    · rw [e, h0, mul_zero]
    · exact mul_nonneg (hp s).le (hpos _ e).le
  have hlt : 0 < ∑ s, p s * h (y s - a s) :=
    lt_of_lt_of_le (mul_pos (hp s0) (hpos _ (sub_ne_zero.2 hs0)))
      (single_le_sum (f := fun s => p s * h (y s - a s)) (fun s _ => hh s) (mem_univ s0))
  linarith

/-- (i) helper: compatibility makes the `q`-term at `x(p)` at least `−p_k`. -/
lemma G_ge (hε : 0 < ε) (hW : 0 < W) {P : Set (S → ℝ)} (hP : P ⊆ Cap) (hPε : ∀ p ∈ P, ∀ s, ε ≤ p s)
    {w : (S → ℝ) → ℝ} (hwε : ∀ p ∈ P, ε ≤ w p) (hwW : ∀ p ∈ P, w p ≤ W) (k : S)
    (hcomp : ∀ p ∈ P, ∀ q ∈ P, ∑ s, q s * h (trade w k p s - trade w k q s) ≤ ε ^ 2 * (1 - dot q p))
    {p q : S → ℝ} (hp : p ∈ P) (hq : q ∈ P) :
    -p k ≤ G ε W h k w q (trade w k p) := by
  unfold G
  have hI : w p * (q k - p k) ≤ I h (trade w k q) q (trade w k p) := by
    rw [I_eq, dot_trade, budget w k q (hP hq).1]
    have h1 := hcomp p hp q hq
    have h2 := dot_le_one q p (hP hq).1 (hP hp).1
    have h3 : ε ^ 2 ≤ w p * p k := by nlinarith [hwε p hp, hPε p hp k]
    nlinarith
  set D := q k - p k
  set J := I h (trade w k q) q (trade w k p)
  rcases le_or_gt 0 D with hD | hD
  · have hJ : ε * D ≤ J := le_trans (mul_le_mul_of_nonneg_right (hwε p hp) hD) hI
    have hJ0 : 0 ≤ J := le_trans (mul_nonneg hε.le hD) hJ
    have : D ≤ J / ε := by rw [le_div_iff₀ hε]; linarith
    unfold ψ; rw [ite_eq_left hJ0]
    linarith
  · rcases le_or_gt 0 J with hJ0 | hJ0
    · have : 0 ≤ ψ ε W J := by rw [← ψ_zero (ε := ε) (W := W)]; exact ψ_le hε hW hJ0
      linarith
    · have hJW : W * D ≤ J := le_trans (mul_le_mul_of_nonpos_right (hwW p hp) hD.le) hI
      have : D ≤ J / W := by rw [le_div_iff₀ hW]; linarith
      unfold ψ; rw [ite_eq_right (not_le.2 hJ0)]
      linarith

/-- Continuity of the per-price utility, jointly in the bundle and the (subtype) price. -/
lemma G_joint (_hε : 0 < ε) (_hW : 0 < W) {P : Set (S → ℝ)} {w : (S → ℝ) → ℝ} (hw : ContinuousOn w P)
    (hh : Continuous h) (k : S) :
    Continuous (fun r : (S → ℝ) × P => G ε W h k w r.2.1 r.1) := by
  have hq : Continuous fun r : (S → ℝ) × P => r.2.1 := continuous_subtype_val.comp continuous_snd
  have hwc : Continuous fun r : (S → ℝ) × P => w r.2.1 :=
    (hw.comp_continuous continuous_subtype_val Subtype.property).comp continuous_snd
  have hx : ∀ s, Continuous fun r : (S → ℝ) × P => trade w k r.2.1 s := fun s => by
    unfold trade dirk
    exact hwc.mul (continuous_const.sub (((continuous_apply k).comp hq).mul ((continuous_apply s).comp hq)))
  have hI : Continuous fun r : (S → ℝ) × P => I h (trade w k r.2.1) r.2.1 r.1 := by
    unfold I
    refine continuous_finsetSum _ fun s _ => ((continuous_apply s).comp hq).mul ?_
    have hd := ((continuous_apply s).comp continuous_fst).sub (hx s)
    exact hd.sub (hh.comp hd)
  unfold G
  exact ((continuous_apply k).comp hq).neg.add (ψ_cont.comp hI)

variable {P : Set (S → ℝ)} {w : (S → ℝ) → ℝ}

lemma G_contOn (hε : 0 < ε) (hW : 0 < W) (hw : ContinuousOn w P) (hh : Continuous h) (k : S) (y : S → ℝ) :
    ContinuousOn (fun q => G ε W h k w q y) P := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (G_joint hε hW hw hh k).comp (Continuous.prodMk continuous_const continuous_id)

lemma bdd (hε : 0 < ε) (hW : 0 < W) (hPc : IsCompact P) (hw : ContinuousOn w P) (hh : Continuous h)
    (k : S) (y : S → ℝ) : BddBelow ((fun q => G ε W h k w q y) '' P) :=
  (hPc.image_of_continuousOn (G_contOn hε hW hw hh k y)).bddBelow

lemma U_le (hε : 0 < ε) (hW : 0 < W) (hPc : IsCompact P) (hw : ContinuousOn w P) (hh : Continuous h)
    (k : S) {q : S → ℝ} (hq : q ∈ P) (y : S → ℝ) : U P ε W h k w y ≤ G ε W h k w q y :=
  csInf_le (bdd hε hW hPc hw hh k y) ⟨q, hq, rfl⟩

/-- The infimum is attained. -/
lemma attained (hε : 0 < ε) (hW : 0 < W) (hPc : IsCompact P) (hne : P.Nonempty)
    (hw : ContinuousOn w P) (hh : Continuous h) (k : S) (y : S → ℝ) :
    ∃ q ∈ P, U P ε W h k w y = G ε W h k w q y := by
  obtain ⟨q, hq, hmin⟩ := hPc.exists_isMinOn hne (G_contOn hε hW hw hh k y)
  refine ⟨q, hq, le_antisymm (U_le hε hW hPc hw hh k hq y) ?_⟩
  exact le_csInf (hne.image _) fun _ ⟨r, hr, e⟩ => e ▸ hmin hr

/-- Hypotheses on the flattening function and the data. -/
structure Flat (P : Set (S → ℝ)) (ε W : ℝ) (h : ℝ → ℝ) (k : S) (w : (S → ℝ) → ℝ) : Prop where
  hε : 0 < ε
  hW : 0 < W
  hP : P ⊆ Cap
  hPε : ∀ p ∈ P, ∀ s, ε ≤ p s
  hPc : IsCompact P
  hne : P.Nonempty
  hw : ContinuousOn w P
  hwε : ∀ p ∈ P, ε ≤ w p
  hwW : ∀ p ∈ P, w p ≤ W
  hh : Continuous h
  h0 : h 0 = 0
  hpos : ∀ t, t ≠ 0 → 0 < h t
  hsc : StrictConvexOn ℝ univ h
  hsl : ∀ a b, a < b → h b - h a < b - a
  hcomp : ∀ p ∈ P, ∀ q ∈ P, ∑ s, q s * h (trade w k p s - trade w k q s) ≤ ε ^ 2 * (1 - dot q p)

variable {k : S}

/-- (i) The chosen trade has utility exactly `−p_k`. -/
theorem U_trade (F : Flat P ε W h k w) {p : S → ℝ} (hp : p ∈ P) : U P ε W h k w (trade w k p) = -p k := by
  apply le_antisymm
  · refine (U_le F.hε F.hW F.hPc F.hw F.hh k hp _).trans_eq ?_
    unfold G; rw [I_self F.h0, ψ_zero, add_zero]
  · exact le_csInf (F.hne.image _) fun _ ⟨q, hq, e⟩ =>
      e ▸ G_ge F.hε F.hW F.hP F.hPε F.hwε F.hwW k F.hcomp hp hq

/-- (ii) Unique choice: every other affordable bundle is strictly worse. -/
theorem rational_strict (F : Flat P ε W h k w) {p : S → ℝ} (hp : p ∈ P) {y : S → ℝ} (hy : dot p y ≤ 0)
    (hne : y ≠ trade w k p) : U P ε W h k w y < U P ε W h k w (trade w k p) := by
  rw [U_trade F hp]
  refine (U_le F.hε F.hW F.hPc F.hw F.hh k hp y).trans_lt ?_
  unfold G
  have hI := I_neg F.h0 F.hpos (F.hP hp).2 (budget w k p (F.hP hp).1) hy hne
  have : ψ ε W (I h (trade w k p) p y) < 0 := by
    rw [← ψ_zero (ε := ε) (W := W)]; exact ψ_lt F.hε F.hW hI
  linarith

/-- Strict concavity of the score in the bundle. -/
lemma I_strict (F : Flat P ε W h k w) {q a b : S → ℝ} (hq : ∀ s, 0 < q s) (c : S → ℝ) (hab : a ≠ b)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    t * I h c q a + (1 - t) * I h c q b < I h c q (t • a + (1 - t) • b) := by
  obtain ⟨s0, hs0⟩ : ∃ s, a s ≠ b s := by
    by_contra hc; push Not at hc; exact hab (funext hc)
  unfold I
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  have e : ∀ s, (t • a + (1 - t) • b) s - c s = t * (a s - c s) + (1 - t) * (b s - c s) := fun s => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hle : ∀ s, h (t * (a s - c s) + (1 - t) * (b s - c s)) ≤ t * h (a s - c s) + (1 - t) * h (b s - c s) :=
    fun s => F.hsc.convexOn.2 (mem_univ _) (mem_univ _) ht0.le (by linarith) (by ring)
  refine sum_lt_sum (fun s _ => ?_) ⟨s0, mem_univ _, ?_⟩
  · rw [e]; nlinarith [hle s, hq s]
  · rw [e]
    have hlt := F.hsc.2 (mem_univ (a s0 - c s0)) (mem_univ (b s0 - c s0)) (by intro h'; exact hs0 (by linarith))
      ht0 (by linarith : (0 : ℝ) < 1 - t) (by ring)
    simp only [smul_eq_mul] at hlt
    nlinarith [hq s0]

/-- (iii) Strict quasi-concavity. -/
theorem strict_qc (F : Flat P ε W h k w) {a b : S → ℝ} (hab : a ≠ b) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    min (U P ε W h k w a) (U P ε W h k w b) < U P ε W h k w (t • a + (1 - t) • b) := by
  obtain ⟨q, hq, hU⟩ := attained F.hε F.hW F.hPc F.hne F.hw F.hh k (t • a + (1 - t) • b)
  rw [hU]
  have hs := I_strict F (F.hP hq).2 (trade w k q) hab ht0 ht1
  set Ia := I h (trade w k q) q a
  set Ib := I h (trade w k q) q b
  unfold G
  rcases le_total Ia Ib with hle | hle
  · have : Ia < I h (trade w k q) q (t • a + (1 - t) • b) := by nlinarith
    have hψ := ψ_lt F.hε F.hW this
    have hUa := U_le F.hε F.hW F.hPc F.hw F.hh k hq a
    unfold G at hUa
    exact (min_le_left _ _).trans_lt (by linarith)
  · have : Ib < I h (trade w k q) q (t • a + (1 - t) • b) := by nlinarith
    have hψ := ψ_lt F.hε F.hW this
    have hUb := U_le F.hε F.hW F.hPc F.hw F.hh k hq b
    unfold G at hUb
    exact (min_le_right _ _).trans_lt (by linarith)

/-- (iv) Strict monotonicity. -/
theorem strict_mono (F : Flat P ε W h k w) {y y' : S → ℝ} (hle : ∀ s, y s ≤ y' s) (hne : y ≠ y') :
    U P ε W h k w y < U P ε W h k w y' := by
  obtain ⟨q, hq, hU⟩ := attained F.hε F.hW F.hPc F.hne F.hw F.hh k y'
  rw [hU]
  obtain ⟨s0, hs0⟩ : ∃ s, y s ≠ y' s := by
    by_contra hc; push Not at hc; exact hne (funext hc)
  have hI : I h (trade w k q) q y < I h (trade w k q) q y' := by
    unfold I
    refine sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left
      (phi_le F.hsl (by linarith [hle s])) ((F.hP hq).2 s).le) ⟨s0, mem_univ _, ?_⟩
    have hlt : y s0 - trade w k q s0 < y' s0 - trade w k q s0 := by
      have := lt_of_le_of_ne (hle s0) hs0; linarith
    exact mul_lt_mul_of_pos_left (by linarith [F.hsl _ _ hlt]) ((F.hP hq).2 s0)
  refine (U_le F.hε F.hW F.hPc F.hw F.hh k hq y).trans_lt ?_
  unfold G
  linarith [ψ_lt F.hε F.hW hI]

/-- (v) Continuity. -/
theorem continuous (F : Flat P ε W h k w) : Continuous (U P ε W h k w) := by
  have hK : IsCompact (univ : Set P) := isCompact_iff_isCompact_univ.1 F.hPc
  have hc := hK.continuous_sInf (f := fun y (q : P) => G ε W h k w q.1 y)
    (G_joint F.hε F.hW F.hw F.hh k)
  refine hc.congr fun y => ?_
  unfold U
  congr 1
  ext v
  simp only [mem_image, mem_univ, true_and, Subtype.exists, exists_prop]


/-! ## Concrete witness and NEGATIVE for `strict_mono`

One good (`S = Fin 1`), price set `P = {![1]}`, `ε = W = 1`,
weight `w = fun _ => 1`, `k = 0`, and flattening
`h t = (Real.sqrt (1 + t ^ 2) - 1) / 2`: continuous, `h 0 = 0`,
positive off `0`, strictly convex, and of slope below one since
`|h b - h a| ≤ |b - a| / 2`; compatibility is equality `0 ≤ 0`
because `P` is a singleton. The NEGATIVE keeps the same `P`, `ε`,
`W`, `k` and `w` but takes `h t = t ^ 2`, which satisfies every
other `Flat` field, dropping the named hypothesis
`hsl : ∀ a b, a < b → h b - h a < b - a` (it fails at `a = 0`,
`b = 2`). Strict monotonicity then fails: `U 0 = -1` while
`U (fun _ => 2) = -3`. -/

/-- Non-vacuity witness. The `Flat` hypotheses hold for the
one-good model above (checked field by field in the proof), and
`strict_mono` is applied by name to `fun _ => 0 ≤ fun _ => 1`. -/
theorem strict_mono_witness :
    U ({![1]} : Set (Fin 1 → ℝ)) 1 1 (fun t : ℝ => (Real.sqrt (1 + t ^ 2) - 1) / 2) 0 (fun _ => 1) (fun _ => 0)
      < U ({![1]} : Set (Fin 1 → ℝ)) 1 1 (fun t : ℝ => (Real.sqrt (1 + t ^ 2) - 1) / 2) 0 (fun _ => 1) (fun _ => 1) := by
  have hlip : ∀ s t : ℝ,
      |Real.sqrt (1 + s ^ 2) - Real.sqrt (1 + t ^ 2)| ≤ |s - t| := by
    intro s t
    have hA2 : Real.sqrt (1 + s ^ 2) ^ 2 = 1 + s ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hB2 : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hsA : |s| ≤ Real.sqrt (1 + s ^ 2) := Real.abs_le_sqrt (by nlinarith)
    have htB : |t| ≤ Real.sqrt (1 + t ^ 2) := Real.abs_le_sqrt (by nlinarith)
    set A := Real.sqrt (1 + s ^ 2)
    set B := Real.sqrt (1 + t ^ 2)
    have hA0 : 0 ≤ A := Real.sqrt_nonneg _
    have hB0 : 0 ≤ B := Real.sqrt_nonneg _
    have hpos : 0 < A + B := by nlinarith
    have e : (A - B) * (A + B) = (s - t) * (s + t) := by
      linear_combination hA2 - hB2
    have key : |A - B| * (A + B) ≤ |s - t| * (A + B) :=
      calc |A - B| * (A + B) = |(A - B) * (A + B)| := by
            rw [abs_mul, abs_of_pos hpos]
        _ = |s - t| * |s + t| := by rw [e, abs_mul]
        _ ≤ |s - t| * (A + B) :=
            mul_le_mul_of_nonneg_left (by linarith [abs_add_le s t])
              (abs_nonneg _)
    exact le_of_mul_le_mul_right key hpos
  have hF : Flat ({![1]} : Set (Fin 1 → ℝ)) 1 1 (fun t : ℝ => (Real.sqrt (1 + t ^ 2) - 1) / 2) 0 (fun _ => 1) := by
    refine ⟨by norm_num, by norm_num, ?_, ?_, isCompact_singleton,
      ⟨![1], by simp⟩, continuousOn_const, fun p _ => by norm_num,
      fun p _ => by norm_num, ?_, by simp, ?_, ?_, ?_, ?_⟩
    · intro p hp
      rw [Set.mem_singleton_iff] at hp
      subst hp
      exact ⟨by norm_num [dot, Fin.sum_univ_one],
        fun s => by fin_cases s <;> norm_num⟩
    · intro p hp s
      rw [Set.mem_singleton_iff] at hp
      subst hp
      fin_cases s <;> norm_num
    · exact ((Real.continuous_sqrt.comp
        (continuous_const.add (continuous_pow 2))).sub
        continuous_const).div_const _
    · intro t ht
      have h2 : (0 : ℝ) < t ^ 2 := sq_pos_of_ne_zero ht
      have hlt := Real.sqrt_lt_sqrt zero_le_one
        (show (1 : ℝ) < 1 + t ^ 2 by linarith)
      rw [Real.sqrt_one] at hlt
      show (0 : ℝ) < (Real.sqrt (1 + t ^ 2) - 1) / 2
      linarith
    · refine ⟨convex_univ, ?_⟩
      intro x _ y _ hxy a b ha hb hab
      simp only [smul_eq_mul]
      have hA2 : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 :=
        Real.sq_sqrt (by positivity)
      have hB2 : Real.sqrt (1 + y ^ 2) ^ 2 = 1 + y ^ 2 :=
        Real.sq_sqrt (by positivity)
      have hC2 : Real.sqrt (1 + (a * x + b * y) ^ 2) ^ 2
          = 1 + (a * x + b * y) ^ 2 := Real.sq_sqrt (by positivity)
      set A := Real.sqrt (1 + x ^ 2)
      set B := Real.sqrt (1 + y ^ 2)
      set C := Real.sqrt (1 + (a * x + b * y) ^ 2)
      have hA0 : 0 ≤ A := Real.sqrt_nonneg _
      have hB0 : 0 ≤ B := Real.sqrt_nonneg _
      have hd : (0 : ℝ) < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hxy)
      have hAB : 1 + x * y < A * B := by
        have h1 : (1 + x * y) ^ 2 < (A * B) ^ 2 := by
          rw [mul_pow, hA2, hB2]; nlinarith
        exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg hA0 hB0) h1
      have hab2 : (a + b) ^ 2 = 1 := by rw [hab]; norm_num
      have e : (a * A + b * B) ^ 2 - C ^ 2
          = 2 * a * b * (A * B - (1 + x * y)) := by
        rw [hC2]; linear_combination a ^ 2 * hA2 + b ^ 2 * hB2 + hab2
      have h2 : C ^ 2 < (a * A + b * B) ^ 2 := by
        have hpos := mul_pos (mul_pos (mul_pos two_pos ha) hb)
          (sub_pos.2 hAB)
        linarith
      have h3 : C < a * A + b * B :=
        lt_of_pow_lt_pow_left₀ 2 (by positivity) h2
      linarith
    · intro a b hab
      have h1 := hlip b a
      rw [abs_of_pos (sub_pos.2 hab)] at h1
      have key : Real.sqrt (1 + b ^ 2) - Real.sqrt (1 + a ^ 2) ≤ b - a :=
        (le_abs_self _).trans h1
      show (Real.sqrt (1 + b ^ 2) - 1) / 2
          - (Real.sqrt (1 + a ^ 2) - 1) / 2 < b - a
      linarith
    · intro p hp q hq
      rw [Set.mem_singleton_iff] at hp hq
      subst hp; subst hq
      norm_num [dot, Fin.sum_univ_one]
  exact strict_mono hF (fun s => by norm_num)
    (fun hcon => by
      have h := congrFun hcon 0
      norm_num at h)

/-- NEGATIVE. The same `P`, `ε`, `W`, `k` and `w` as the witness,
with `h t = t ^ 2`: every `Flat` field except `hsl` is retained
(including strict convexity and compatibility, the latter since
`P` is a singleton), but the named hypothesis
`hsl : ∀ a b, a < b → h b - h a < b - a` is dropped, failing at
`a = 0`, `b = 2`. The `strict_mono` conclusion fails:
`U (fun _ => 0) = -1` is not below `U (fun _ => 2) = -3`. -/
theorem strict_mono_hsl_drop_NEGATIVE :
    (0 < (1 : ℝ)) ∧ (0 < (1 : ℝ)) ∧ ({![1]} : Set (Fin 1 → ℝ)) ⊆ (Cap : Set (Fin 1 → ℝ)) ∧
      (∀ p ∈ ({![1]} : Set (Fin 1 → ℝ)), ∀ s, (1 : ℝ) ≤ p s) ∧ IsCompact ({![1]} : Set (Fin 1 → ℝ)) ∧ ({![1]} : Set (Fin 1 → ℝ)).Nonempty ∧
      ContinuousOn (fun _ : Fin 1 → ℝ => (1 : ℝ)) ({![1]} : Set (Fin 1 → ℝ)) ∧
      (∀ p ∈ ({![1]} : Set (Fin 1 → ℝ)), (1 : ℝ) ≤ (fun _ : Fin 1 → ℝ => (1 : ℝ)) p) ∧
      (∀ p ∈ ({![1]} : Set (Fin 1 → ℝ)), (fun _ : Fin 1 → ℝ => (1 : ℝ)) p ≤ 1) ∧
      Continuous (fun t : ℝ => t ^ 2) ∧ (fun t : ℝ => t ^ 2) 0 = 0 ∧
      (∀ t : ℝ, t ≠ 0 → 0 < (fun t : ℝ => t ^ 2) t) ∧
      StrictConvexOn ℝ univ (fun t : ℝ => t ^ 2) ∧
      (∀ p ∈ ({![1]} : Set (Fin 1 → ℝ)), ∀ q ∈ ({![1]} : Set (Fin 1 → ℝ)),
        ∑ s, q s * (fun t : ℝ => t ^ 2) (trade (fun _ => 1) 0 p s
          - trade (fun _ => 1) 0 q s)
          ≤ (1 : ℝ) ^ 2 * (1 - dot q p)) ∧
      ¬ (∀ a b : ℝ, a < b → (fun t : ℝ => t ^ 2) b - (fun t : ℝ => t ^ 2) a < b - a) ∧
      ¬ (U ({![1]} : Set (Fin 1 → ℝ)) 1 1 (fun t : ℝ => t ^ 2) 0 (fun _ => 1) (fun _ => 0)
          < U ({![1]} : Set (Fin 1 → ℝ)) 1 1 (fun t : ℝ => t ^ 2) 0 (fun _ => 1) (fun _ => 2)) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, isCompact_singleton,
    ⟨![1], by simp⟩, continuousOn_const, fun p _ => by norm_num,
    fun p _ => by norm_num, continuous_pow 2, by norm_num,
    fun t ht => sq_pos_of_ne_zero ht, ?_, ?_, fun hsl => ?_,
    fun hlt => ?_⟩
  · intro p hp
    rw [Set.mem_singleton_iff] at hp
    subst hp
    exact ⟨by norm_num [dot, Fin.sum_univ_one],
      fun s => by fin_cases s <;> norm_num⟩
  · intro p hp s
    rw [Set.mem_singleton_iff] at hp
    subst hp
    fin_cases s <;> norm_num
  · refine ⟨convex_univ, ?_⟩
    intro x _ y _ hxy a b ha hb hab
    simp only [smul_eq_mul]
    have hpos : (0 : ℝ) < a * b * (x - y) ^ 2 :=
      mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.2 hxy))
    have e : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2
        = a * b * (x - y) ^ 2 := by
      linear_combination (-(a * x ^ 2 + b * y ^ 2)) * hab
    linarith
  · intro p hp q hq
    rw [Set.mem_singleton_iff] at hp hq
    subst hp; subst hq
    norm_num [dot, Fin.sum_univ_one]
  · have h := hsl 0 2 (by norm_num)
    norm_num at h
  · have h0v : U ({![1]} : Set (Fin 1 → ℝ)) 1 1 (fun t : ℝ => t ^ 2) 0 (fun _ => 1) (fun _ => 0) = -1 := by
      norm_num [U, G, ψ, I, trade, dirk, Fin.sum_univ_one]
    have h2v : U ({![1]} : Set (Fin 1 → ℝ)) 1 1 (fun t : ℝ => t ^ 2) 0 (fun _ => 1) (fun _ => 2) = -3 := by
      norm_num [U, G, ψ, I, trade, dirk, Fin.sum_univ_one]
    rw [h0v, h2v] at hlt
    norm_num at hlt

end StrictRevealed

end

#print axioms StrictRevealed.U_trade
#print axioms StrictRevealed.rational_strict
#print axioms StrictRevealed.strict_qc
#print axioms StrictRevealed.strict_mono
#print axioms StrictRevealed.continuous
#print axioms StrictRevealed.strict_mono_witness
#print axioms StrictRevealed.strict_mono_hsl_drop_NEGATIVE
