/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopTreeRange
import CompleteLoopTreeInfinite

/-!
# Production on the infinite tree: the conditions for no last date

`CompleteLoopTreeRange` gives an equilibrium with production on every finite
tree, inside one band of capital. `CompleteLoopTreeInfinite` takes the last
date to infinity for any economy that meets its conditions `IHyp`. This file
proves that the production economy meets them, with compute rent paid to the
owners of capital, and that the cut economies stay in the band.

- `run_emb`, `lowK_emb`, `cut_data` (**PROVED**): floors, chances and switches
  on the cut tree are those of the infinite tree.
- `dat_run_succ`, `run_sum_bdd` (**PROVED**): let `G ≥ 1` and let the next node
  be closed with chance at most `q` after every history. The mean of
  `G ^ run` over a date grows at most by the factor `q G + (1-q)/G`, plus
  one. An open node takes one closure off the run, so it divides by `G`.
- `wageLow_util` (**PROVED**): utility at the wage floor of a node grows at most
  like `G ^ run` with `G = (1-δ)^{1-σ}`.
- `prod_ihyp` (**PROVED**): `IHyp` holds under `ClosureRare`, which asks that
  `β_j (q G_j + (1-q)/G_j) < 1` for every household. The weaker factor
  `1 + q (G - 1)`, which leaves recovery out, is larger.
- `infinite_conditions`, `infinite_from_plain` (**PROVED**): one `m` and one `M`
  serve every law of shocks, levy and switch. For every last date `T` and
  every bound on the utility floor there is an equilibrium of the cut economy
  in the band, node by node.

The witness at yearly numbers and the NEGATIVE are in
`CompleteLoopTreeRangeInfiniteWitness`.

## What `ClosureRare` asks, in words

Each closure in a run lowers the floor on capital by the share `δ`, and so
lowers wages at the floor. Utility at the floor then gets worse by the factor
`G`. An open node undoes one closure. So the condition has two parts.

- After every history the chance that the next node is closed is at most
  `q`. This is part of `IChance`. It is a bound after each history and not
  only on average, so a law under which closures get more and more likely
  after bad luck needs the largest such chance.
- A household's patience must outweigh how fast bad luck compounds: patience
  times the mean growth of `G ^ run` stays below one.

If closures never happen, `q = 0` and the condition holds for every patience below
one. If they always happen, it asks `β_j (1-δ)^{1-σ_j} < 1`.

## Assumptions and gaps

- This file gives the conditions and the finite equilibria. The equilibrium
  with no last date is the limit theorem of `CompleteLoopTreeInfinite`. The two
  are composed in a file of their own, not here.
- `ClosureRare` is a sufficient condition. It uses that output falls at most
  in proportion to capital. With output like `K^α` wages fall more slowly, so
  the condition could be weaker.
- The levy is at most a share of output at every capital level. A fixed
  amount of goods does not fit here, since the floors go to zero along ever
  longer runs of closures.
- Curvature above one, some labour for every household and depreciation
  strictly between zero and one, as in `CompleteLoopTreeRange`.
-/

namespace CompleteLoopTreeRangeInfinite

open Finset Filter Topology
open DatedJointExistence CompleteLoopProduction CompleteLoopOneChain CompleteLoopCapitalRange
  CompleteLoopTree CompleteLoopTreeEconomy CompleteLoopTreeRange CompleteLoopTreeInf
  CrraGeneralSigma

/-! ## Children, and sums over dates -/

section Dates

variable {S : Type*}

/-- The child of a history after shock `s`. -/
def ich (n : IHist S) (s : S) : IHist S := ⟨n.1 + 1, Fin.snoc (α := fun _ => S) n.2 s⟩

theorem ipar_ich (n : IHist S) (s : S) : ipar (ich n s) = some n := by
  unfold ipar ich
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Option.some.injEq]
  refine Sigma.ext (by simp) ?_
  rw [Fin.heq_fun_iff (by simp)]
  intro i
  have hi : (i : ℕ) < n.1 := by have := i.2; simp only [Nat.add_sub_cancel] at this; omega
  simp only [Fin.snoc, Fin.val_castLE, hi, ↓reduceDIte, cast_eq]
  exact congrArg n.snd (Fin.ext (by simp))

/-- Every history with a parent is that parent's child after its last shock. -/
theorem ich_of_par {n i : IHist S} (h : ipar n = some i) : ∃ s, n = ich i s := by
  obtain ⟨t, v⟩ := n
  cases t with
  | zero => simp [ipar] at h
  | succ t =>
    simp only [ipar, Nat.succ_ne_zero, ite_false, Option.some.injEq] at h
    subst h
    refine ⟨v (Fin.last t), Sigma.ext rfl (heq_of_eq ?_)⟩
    exact (Fin.snoc_init_self (α := fun _ => S) v).symm

variable [Fintype S]

/-- The sum of `f` over all histories of length `t`. -/
noncomputable def dat (t : ℕ) (f : IHist S → ℝ) : ℝ := ∑ h : Fin t → S, f ⟨t, h⟩

theorem dsum_eq (N : ℕ) (f : IHist S → ℝ) : dsum N f = ∑ t ∈ range N, dat t f := rfl

/-- Summing over the next date is summing over the children of this date's histories. -/
theorem dat_succ (t : ℕ) (f : IHist S → ℝ) :
    dat (t + 1) f = dat t fun n => ∑ s, f (ich n s) := by
  unfold dat
  rw [← (Fin.snocEquiv (fun _ : Fin (t + 1) => S)).sum_comp, Fintype.sum_prod_type, sum_comm]
  rfl

theorem dat_mono {t : ℕ} {f g : IHist S → ℝ} (h : ∀ n : IHist S, n.1 = t → f n ≤ g n) :
    dat t f ≤ dat t g := sum_le_sum fun _ _ => h _ rfl

theorem dat_add (t : ℕ) (f g : IHist S → ℝ) :
    dat t (fun n => f n + g n) = dat t f + dat t g := sum_add_distrib

theorem dat_mul (t : ℕ) (c : ℝ) (f : IHist S → ℝ) :
    dat t (fun n => c * f n) = c * dat t f := (mul_sum _ _ _).symm

/-- Bounded sums of a nonnegative function converge. -/
theorem dsum_tendsto {f : IHist S → ℝ} (hf : ∀ n, 0 ≤ f n) {B : ℝ} (hB : ∀ N, dsum N f ≤ B) :
    ∃ P, Tendsto (fun N => dsum N f) atTop (𝓝 P) :=
  ⟨_, tendsto_atTop_ciSup (dsum_mono hf) ⟨B, by rintro _ ⟨N, rfl⟩; exact hB N⟩⟩

end Dates

/-! ## The run of closures along random histories -/

section Runs

variable {S : Type*} [Fintype S]

open Classical in
/-- **Chances on the infinite tree.** Positive chances, one at the root, that
add up over the next shock. After every history the chance that the next
node is not open is at most `q`. -/
structure IChance (kap p : IHist S → ℝ) (q : ℝ) : Prop where
  p_pos : ∀ n, 0 < p n
  p_root : ∀ h, p ⟨0, h⟩ = 1
  p_sum : ∀ n, ∑ s, p (ich n s) = p n
  close : ∀ n, ∑ s, (if kap (ich n s) = 1 then 0 else p (ich n s)) ≤ q * p n

variable {kap p : IHist S → ℝ} {q : ℝ}

omit [Fintype S] in
theorem runBefore_ich (kap : IHist S → ℝ) (n : IHist S) (s : S) :
    runBefore (itree S) kap (ich n s) = run (itree S) kap n := by
  unfold runBefore
  rw [show (itree S).par (ich n s) = some n from ipar_ich n s]

/-- Total chance at a date is one. -/
theorem dat_p (H : IChance kap p q) : ∀ t, dat t p = 1
  | 0 => by
      unfold dat
      rw [Fintype.sum_unique]
      exact H.p_root _
  | t + 1 => by
      rw [dat_succ]
      simp only [H.p_sum]
      exact dat_p H t

/-- **The mean of `G ^ run` grows at most by the factor `q G + (1-q)/G` a date,
plus one (PROVED).** A closure multiplies by `G`. An open node divides by `G`
unless the run is already zero. -/
theorem dat_run_succ (H : IChance kap p q) {G : ℝ} (hG : 1 ≤ G) (t : ℕ) :
    dat (t + 1) (fun n => p n * G ^ run (itree S) kap n)
      ≤ (q * G + (1 - q) / G) * dat t (fun n => p n * G ^ run (itree S) kap n) + 1 := by
  classical
  have hG0 : 0 < G := by linarith
  have hone : (q * G + (1 - q) / G) * dat t (fun n => p n * G ^ run (itree S) kap n) + 1
      = dat t fun n => (q * G + (1 - q) / G) * (p n * G ^ run (itree S) kap n) + p n := by
    rw [dat_add, dat_mul, dat_p H t]
  rw [dat_succ, hone]
  refine dat_mono fun n _ => ?_
  show _ ≤ (q * G + (1 - q) / G) * (p n * G ^ run (itree S) kap n) + p n
  set r := run (itree S) kap n with hr
  have hGr : 0 < G ^ r := pow_pos hG0 r
  -- the closed part of the chance
  set x := ∑ s, (if kap (ich n s) = 1 then 0 else p (ich n s)) with hx
  have hxq : x ≤ q * p n := H.close n
  have hx0 : 0 ≤ x := sum_nonneg fun s _ => by split_ifs; exacts [le_rfl, (H.p_pos _).le]
  have hpt : ∀ s, p (ich n s) * G ^ run (itree S) kap (ich n s)
      ≤ (G ^ r / G) * p (ich n s) + p (ich n s)
        + (G ^ r * (G - 1 / G)) * (if kap (ich n s) = 1 then 0 else p (ich n s)) := fun s => by
    have hp := H.p_pos (ich n s)
    rw [run_eq, runBefore_ich, ← hr]
    by_cases hk : kap (ich n s) = 1
    · rw [ite_eq_left hk, ite_eq_left hk, mul_zero, add_zero]
      have h1 : G ^ (r - 1) ≤ G ^ r / G + 1 := by
        rcases Nat.eq_zero_or_pos r with h0 | h0
        · rw [h0]; simp; positivity
        · obtain ⟨m, hm⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
          rw [hm, Nat.add_sub_cancel, pow_succ, mul_div_assoc, div_self hG0.ne', mul_one]
          linarith
      nlinarith [mul_le_mul_of_nonneg_left h1 hp.le]
    · rw [ite_eq_right hk, ite_eq_right hk, pow_succ]
      have e : G ^ r / G * p (ich n s) + p (ich n s) + G ^ r * (G - 1 / G) * p (ich n s)
          = p (ich n s) * (G ^ r * G) + p (ich n s) := by field_simp; ring
      rw [e]; linarith
  have hsum := sum_le_sum fun s (_ : s ∈ univ) => hpt s
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, H.p_sum, ← hx] at hsum
  have hG1 : 0 ≤ G - 1 / G := by
    have : 1 / G ≤ 1 := by rw [div_le_one hG0]; exact hG
    linarith
  have h2 := mul_le_mul_of_nonneg_left hxq (mul_nonneg hGr.le hG1)
  have e : (q * G + (1 - q) / G) * (p n * G ^ r)
      = G ^ r / G * p n + G ^ r * (G - 1 / G) * (q * p n) := by field_simp; ring
  rw [e]
  linarith

/-- **Discounted sums of `G ^ run` are bounded (PROVED)**, when patience `b`
times the growth factor is below one. -/
theorem run_sum_bdd (H : IChance kap p q) {G b : ℝ} (hG : 1 ≤ G) (hb0 : 0 < b) (hb1 : b < 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hlt : b * (q * G + (1 - q) / G) < 1) :
    ∃ B, ∀ N, ∑ t ∈ range N, b ^ t * dat t (fun n => p n * G ^ run (itree S) kap n) ≤ B := by
  set R : ℕ → ℝ := fun t => dat t (fun n => p n * G ^ run (itree S) kap n) with hR
  set a := q * G + (1 - q) / G with ha
  have hG0 : 0 < G := by linarith
  have ha0 : 0 ≤ a := add_nonneg (mul_nonneg hq0 hG0.le) (div_nonneg (by linarith) hG0.le)
  have hR0 : ∀ t, 0 ≤ R t := fun t => sum_nonneg fun h _ =>
    mul_nonneg (H.p_pos _).le (pow_nonneg hG0.le _)
  have hgeo : ∀ N, ∑ t ∈ range N, b ^ t ≤ 1 / (1 - b) := fun N => by
    rw [one_div, ← tsum_geometric_of_lt_one hb0.le hb1]
    exact (summable_geometric_of_lt_one hb0.le hb1).sum_le_tsum _
      fun t _ => pow_nonneg hb0.le t
  have hd : 0 < 1 - b * a := by linarith
  refine ⟨(R 0 + 1 / (1 - b)) / (1 - b * a), fun N => ?_⟩
  have hstep : ∑ t ∈ range (N + 1), b ^ t * R t
      ≤ R 0 + b * a * ∑ t ∈ range N, b ^ t * R t + 1 / (1 - b) := by
    rw [sum_range_succ', mul_sum]
    have h1 : ∀ t ∈ range N, b ^ (t + 1) * R (t + 1) ≤ b * a * (b ^ t * R t) + b ^ t := by
      intro t _
      have h2 := mul_le_mul_of_nonneg_left (dat_run_succ H hG t) (pow_nonneg hb0.le (t + 1))
      have h3 : b ^ (t + 1) ≤ b ^ t := pow_le_pow_of_le_one hb0.le hb1.le (Nat.le_succ t)
      calc _ ≤ b ^ (t + 1) * (a * R t + 1) := h2
        _ = b * a * (b ^ t * R t) + b ^ (t + 1) := by rw [pow_succ]; ring
        _ ≤ _ := by linarith
    have h4 := sum_le_sum h1
    rw [sum_add_distrib] at h4
    have := hgeo N
    simp only [pow_zero, one_mul]
    linarith
  have hmono : ∑ t ∈ range N, b ^ t * R t ≤ ∑ t ∈ range (N + 1), b ^ t * R t := by
    rw [sum_range_succ]
    linarith [mul_nonneg (pow_nonneg hb0.le N) (hR0 N)]
  rw [le_div_iff₀ hd]
  linarith

end Runs

/-! ## The economy on the infinite tree -/

/-- CRRA utility of positive consumption. The value at zero or below plays no
part: every plan compared has positive consumption. -/
noncomputable def crraE (σ c : ℝ) : ℝ := if 0 < c then crraUtility σ c else 0

theorem crraE_eq {σ c : ℝ} (hc : 0 < c) : crraE σ c = crraUtility σ c := ite_eq_left hc

section Economy

variable {S I κ J : Type*} [Fintype S] [Fintype I] [Fintype κ] [Fintype J]

/-- **Conditions on the switch and the levy on the infinite tree**: a switch in
`[0, 1]`, and a levy in goods, continuous in capital and at most the share
`lbar` of output. -/
structure ILevy (E : Econ I κ J) (lbar : ℝ) (tx : IHist S → ℝ → ℝ) (kap : IHist S → ℝ) :
    Prop where
  kap_nonneg : ∀ n, 0 ≤ kap n
  kap_le : ∀ n, kap n ≤ 1
  tx_cont : ∀ n, ContinuousOn (tx n) (Set.Ioi 0)
  tx_nonneg : ∀ n K, 0 < K → 0 ≤ tx n K
  tx_le : ∀ n K, 0 < K → tx n K ≤ lbar * E.Y K

variable {E : Econ I κ J} {lbar m M : ℝ} {rn : ℝ → ℝ} {tx : IHist S → ℝ → ℝ}
  {kap p : IHist S → ℝ} {q : ℝ}

omit [Fintype S] in
/-- The run of closures on the cut tree is the run on the infinite tree. -/
theorem run_emb (kap : IHist S → ℝ) (T : ℕ) (n : Hist S T) :
    run (histTree S T) (fun n => kap (emb T n)) n = run (itree S) kap (emb T n) := by
  classical
  refine Tree.induction (histTree S T)
    (fun n => run (histTree S T) (fun n => kap (emb T n)) n = run (itree S) kap (emb T n))
    (fun n hn => ?_) (fun n i hni ih => ?_) n
  · have h1 : (itree S).par (emb T n) = none := by
      show ipar (emb T n) = none
      rw [emb_par, show histPar n = none from hn]; rfl
    rw [run_eq, run_eq]
    unfold runBefore
    rw [hn, h1]
  · have h1 : (itree S).par (emb T n) = some (emb T i) := by
      show ipar (emb T n) = some (emb T i)
      rw [emb_par, show histPar n = some i from hni]; rfl
    rw [run_eq, run_eq]
    unfold runBefore
    rw [hni, h1]
    simp only [ih]

omit [Fintype S] in
/-- The floor on the cut tree is the floor on the infinite tree. -/
theorem lowK_emb (kap : IHist S → ℝ) (T : ℕ) (n : Hist S T) :
    lowK E (histTree S T) (fun n => kap (emb T n)) m n = lowK E (itree S) kap m (emb T n) := by
  unfold lowK floorAt
  rcases hp : histPar n with _ | i
  · rw [show (histTree S T).par n = none from hp, show (itree S).par (emb T n) = none by
      show ipar (emb T n) = none
      rw [emb_par, hp]; rfl]
  · rw [show (histTree S T).par n = some i from hp, show (itree S).par (emb T n) = some (emb T i) by
      show ipar (emb T n) = some (emb T i)
      rw [emb_par, hp]; rfl]
    simp only [run_emb]

omit [Fintype S] in
/-- **The economy cut at date `T` is the production economy on the finite tree.** -/
theorem trunc_prod (T : ℕ) {d : ℝ} (hd : 0 < d) :
    trunc (prodTree E rn (itree S) tx kap p (fun j => crraE (E.σ j))) T d
      = prodTree E rn (histTree S T) (fun n => tx (emb T n)) (fun n => kap (emb T n))
        (fun n => p (emb T n)) (fun j => flat (E.σ j) d) := by
  have hu : (fun (j : I) (c : ℝ) => crraE (E.σ j) (max c d)) = fun j => flat (E.σ j) d := by
    funext j c
    exact crraE_eq (lt_of_lt_of_le hd (le_max_right _ _))
  unfold trunc prodTree
  simp only
  rw [hu]
  rfl

/-- The chances on the infinite tree meet the conditions on every cut tree. -/
theorem cut_data [DecidableEq S] (H : IChance kap p q) (hL : ILevy E lbar tx kap) (T : ℕ) :
    NodeData E lbar (histTree S T) (fun n => tx (emb T n)) (fun n => kap (emb T n))
      (fun n => p (emb T n)) := by
  refine ⟨fun n => H.p_pos _, fun i hi => ?_, fun n => hL.kap_nonneg _, fun n => hL.kap_le _,
    fun n => hL.tx_cont _, fun n => hL.tx_nonneg _, fun n => hL.tx_le _⟩
  obtain ⟨n0, hn0⟩ := hi
  have hiT : i.1.val < T := by
    have h1 : n0.1.val = i.1.val + 1 := (histTree S T).rank_par n0 i hn0
    have := n0.1.isLt
    omega
  -- the children of `i` are its extensions by one shock
  have hcT : ∀ s, (ich (emb T i) s).1 ≤ T := fun s => hiT
  have hpar : ∀ {n}, (histTree S T).par n = some i ↔ ipar (emb T n) = some (emb T i) := by
    intro n
    show histPar n = some i ↔ _
    rw [emb_par]
    constructor
    · intro h; rw [h]; rfl
    · intro h
      rcases hp : histPar n with _ | k
      · rw [hp] at h; simp at h
      · rw [hp] at h
        simp only [Option.map_some, Option.some.injEq] at h
        have hinj : k = i := by
          have h1 := congrArg Sigma.fst h
          obtain ⟨⟨a, ha⟩, v⟩ := k
          obtain ⟨⟨b, hb⟩, w⟩ := i
          obtain rfl : a = b := h1
          have h2 : v = w := eq_of_heq (Sigma.mk.inj h).2
          rw [h2]
        rw [hinj]
  rw [← H.p_sum (emb T i)]
  symm
  refine sum_bij (fun s _ => nodeT T (ich (emb T i) s) (hcT s)) (fun s _ => ?_)
    (fun s _ s' _ h => ?_) (fun n hn => ?_) fun s _ => rfl
  · refine mem_filter.2 ⟨mem_univ _, hpar.2 ?_⟩
    rw [emb_nodeT]; exact ipar_ich _ s
  · have h1 := congrArg (emb T) h
    rw [emb_nodeT, emb_nodeT] at h1
    have h2 : (Fin.snoc (α := fun _ => S) (emb T i).2 s : Fin ((emb T i).1 + 1) → S)
        = Fin.snoc (α := fun _ => S) (emb T i).2 s' := eq_of_heq (Sigma.mk.inj h1).2
    have h3 := congrFun h2 (Fin.last _)
    simpa using h3
  · obtain ⟨s, hs⟩ := ich_of_par (hpar.1 (mem_filter.1 hn).2)
    refine ⟨s, mem_univ _, ?_⟩
    obtain ⟨⟨a, ha⟩, v⟩ := n
    have h1 : a = (emb T i).1 + 1 := congrArg Sigma.fst hs
    subst h1
    have h2 := eq_of_heq (Sigma.mk.inj hs).2
    simp only [nodeT, ich]
    rw [show v = Fin.snoc (α := fun _ => S) (emb T i).2 s from h2]

/-! ### The wage floor and its utility -/

/-- **The wage floor of a node**: household `j`'s share of the least net wages
at the node's capital floor. -/
noncomputable def wageLow (E : Econ I κ J) (lbar m : ℝ) (kap : IHist S → ℝ) (j : I)
    (n : IHist S) : ℝ :=
  E.ℓ j * ((1 - E.P.α - E.P.γ - lbar) * E.Y (lowK E (itree S) kap m n))

/-- The bound on utility from above. -/
noncomputable def topU (σ : I → ℝ) : ℝ := ∑ j, 1 / (σ j - 1)

omit [Fintype S] in
theorem Y_scale (pr : Prim E lbar) {g K : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hK : 0 < K) :
    g * E.Y K ≤ E.Y (g * K) := by
  have hgK := mul_pos hg hK
  have h := pr.Y_anti hgK (show g * K ≤ K by nlinarith)
  rw [div_le_div_iff₀ hK hgK] at h
  refine le_of_mul_le_mul_right ?_ hK
  linarith

omit [Fintype S] in
/-- The floor of a node is at least `m` cut once for each closure in the run before it. -/
theorem lowK_ge (hmK : m ≤ E.P.K0) (n : IHist S) :
    m * (1 - E.P.δ) ^ runBefore (itree S) kap n ≤ lowK E (itree S) kap m n := by
  unfold lowK floorAt runBefore
  rcases (itree S).par n with _ | i
  · simpa using hmK
  · exact le_rfl

omit [Fintype S] in
/-- **Utility at the wage floor grows at most like `G ^ run` (PROVED)**, with
`G = (1-δ)^{1-σ}`. -/
theorem wageLow_util (pr : Prim E lbar) (hδ1 : E.P.δ < 1) (hℓ : ∀ j, 0 < E.ℓ j)
    (hσ : ∀ j, 1 < E.σ j) (hm : 0 < m) (hmK : m ≤ E.P.K0) (j : I) :
    ∃ C, 0 ≤ C ∧ ∀ n : IHist S, |crraE (E.σ j) (wageLow E lbar m kap j n)|
      ≤ C * ((1 - E.P.δ) ^ (1 - E.σ j)) ^ run (itree S) kap n := by
  classical
  have hw : 0 < 1 - E.P.α - E.P.γ - lbar := by linarith [pr.levy]
  have hg : 0 < 1 - E.P.δ := by linarith
  have hg1 : 1 - E.P.δ ≤ 1 := by linarith [pr.δ_nonneg]
  have hs : 0 < E.σ j - 1 := by linarith [hσ j]
  set c := E.ℓ j * ((1 - E.P.α - E.P.γ - lbar) * E.Y m) with hc
  have hc0 : 0 < c := mul_pos (hℓ j) (mul_pos hw (pr.Y_pos hm))
  set G := (1 - E.P.δ) ^ (1 - E.σ j) with hG
  have hG1 : 1 ≤ G := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1 (by linarith)
  have hG0 : 0 < G := by linarith
  have hcp := Real.rpow_pos_of_pos hc0 (1 - E.σ j)
  refine ⟨(1 + c ^ (1 - E.σ j) * G) / (E.σ j - 1), by positivity, fun n => ?_⟩
  set r := run (itree S) kap n with hr
  set b := runBefore (itree S) kap n with hb
  have hbr : b ≤ r + 1 := by
    rw [hr, run_eq]; split_ifs <;> omega
  -- the wage floor is at least `c (1-δ)^b`
  have hlow : c * (1 - E.P.δ) ^ b ≤ wageLow E lbar m kap j n := by
    have h1 : (1 - E.P.δ) ^ b * E.Y m ≤ E.Y (lowK E (itree S) kap m n) := by
      refine le_trans (Y_scale pr (pow_pos hg b) (pow_le_one₀ hg.le hg1) hm) ?_
      refine pr.Y_mono (mul_pos (pow_pos hg b) hm) ?_
      rw [mul_comm]; exact lowK_ge hmK n
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hw.le) (hℓ j).le
    unfold wageLow
    calc _ = E.ℓ j * ((1 - E.P.α - E.P.γ - lbar) * ((1 - E.P.δ) ^ b * E.Y m)) := by rw [hc]; ring
      _ ≤ _ := h2
  have hpos : 0 < c * (1 - E.P.δ) ^ b := mul_pos hc0 (pow_pos hg b)
  have hy := lt_of_lt_of_le hpos hlow
  have hpow : wageLow E lbar m kap j n ^ (1 - E.σ j) ≤ c ^ (1 - E.σ j) * G * G ^ r := by
    have h1 := Real.rpow_le_rpow_of_nonpos hpos hlow (by linarith : 1 - E.σ j ≤ 0)
    have h2 : (c * (1 - E.P.δ) ^ b) ^ (1 - E.σ j) = c ^ (1 - E.σ j) * G ^ b := by
      rw [Real.mul_rpow hc0.le (pow_pos hg b).le, hG, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul hg.le, ← Real.rpow_mul hg.le, mul_comm (b : ℝ)]
    have h3 : G ^ b ≤ G * G ^ r := by
      rw [← pow_succ']; exact pow_le_pow_right₀ hG1 hbr
    rw [h2] at h1
    refine le_trans h1 ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h3 hcp.le
  have hyp := Real.rpow_pos_of_pos hy (1 - E.σ j)
  have hGr : 1 ≤ G ^ r := one_le_pow₀ hG1
  rw [crraE_eq hy]
  unfold crraUtility
  rw [← neg_div_neg_eq, neg_sub, neg_sub, abs_div, abs_of_pos hs, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hs.le
  rw [abs_le]
  constructor <;> nlinarith

omit [Fintype S] in
theorem crra_low {σ : ℝ} (hσ : 1 < σ) (L : ℝ) :
    ∃ ε > 0, ∀ c, 0 < c → L ≤ crraE σ c → ε ≤ c := by
  obtain ⟨ε, hε, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((crra_bot hσ).eventually_lt_atBot L)
  refine ⟨ε, hε, fun c hc hL => ?_⟩
  by_contra hlt
  have := h ⟨hc, not_le.mp hlt⟩
  rw [crraE_eq hc] at hL
  exact absurd hL (not_le.mpr this)

/-! ### The headline -/

/-- **The growth condition.** Patience times the growth factor of `G ^ run` is
below one for every household, with `G = (1-δ)^{1-σ}`. When closures are rare
the factor is near `1/G`, and with closures certain it is `G`. -/
def ClosureRare (E : Econ I κ J) (q : ℝ) : Prop :=
  ∀ j, E.P.β j * (q * (1 - E.P.δ) ^ (1 - E.σ j) + (1 - q) / (1 - E.P.δ) ^ (1 - E.σ j)) < 1

/-- **The conditions for no last date (PROVED).** The production economy on the
infinite tree meets `IHyp`, with the floors that count closures. -/
theorem prod_ihyp (pr : Prim E lbar) (r : RentHyp E rn) (hδ1 : E.P.δ < 1)
    (hℓ : ∀ j, 0 < E.ℓ j) (hσ : ∀ j, 1 < E.σ j) (hm : 0 < m) (hmK : m ≤ E.P.K0)
    (H : IChance kap p q) (hL : ILevy E lbar tx kap) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hrare : ClosureRare E q) :
    IHyp (prodTree E rn (itree S) tx kap p (fun j => crraE (E.σ j))) (lowK E (itree S) kap m)
      (fun _ => M) (wageLow E lbar m kap) (topU E.σ) := by
  have hw : 0 < 1 - E.P.α - E.P.γ - lbar := by linarith [pr.levy]
  have hl := pr.lbar_nonneg
  have hlo : ∀ n, 0 < lowK E (itree S) kap m n := lowK_pos pr hδ1 hm
  have hK0 : ∀ {n K}, K ∈ Set.Icc (lowK E (itree S) kap m n) M → 0 < K := fun {n K} hK =>
    lt_of_lt_of_le (hlo n) hK.1
  have hsub : ∀ n, Set.Icc (lowK E (itree S) kap m n) M ⊆ Set.Ioi 0 := fun n K hK => hK0 hK
  have htop : ∀ j, 1 / (E.σ j - 1) ≤ topU E.σ := fun j =>
    single_le_sum (f := fun j => 1 / (E.σ j - 1))
      (fun i _ => (one_div_pos.mpr (by linarith [hσ i])).le) (mem_univ j)
  have htop0 : 0 ≤ topU E.σ :=
    sum_nonneg fun i _ => (one_div_pos.mpr (by linarith [hσ i])).le
  have hπ : ∀ j n, 0 < E.P.β j ^ (itree S).rank n * p n := fun j n =>
    mul_pos (pow_pos (pr.reg.β_pos j) _) (H.p_pos n)
  have hdatπ : ∀ j t (f : IHist S → ℝ), dat t (fun n => E.P.β j ^ (itree S).rank n * p n * f n)
      = E.P.β j ^ t * dat t (fun n => p n * f n) := fun j t f => by
    unfold dat
    rw [mul_sum]
    exact sum_congr rfl fun h _ => mul_assoc _ _ _
  have hK0' := pr.reg.K0_pos.le
  exact
  { tree := rfl
    π_pos := hπ
    m_pos := hlo
    R_cont := fun n => ((pr.capI_cont.add r.cont).div continuousOn_id
      fun K hK => ne_of_gt hK).mono (hsub n)
    y_cont := fun j n => (continuousOn_const.mul
      ((continuousOn_const.mul pr.Y_cont).sub (hL.tx_cont n))).mono (hsub n)
    R_nonneg := fun n K hK => le_trans (pr.ret_pos (hK0 hK)).le (Rk_le_ret r (hK0 hK))
    y_ge := fun j n K hK => by
      refine mul_le_mul_of_nonneg_left ?_ (hℓ j).le
      have h1 := hL.tx_le n K (hK0 hK)
      have h2 := mul_le_mul_of_nonneg_left (pr.Y_mono (hlo n) hK.1) hw.le
      linarith
    ybar_pos := fun j n => mul_pos (hℓ j) (mul_pos hw (pr.Y_pos (hlo n)))
    F0_nonneg := fun j => mul_nonneg (pr.reg.x0_pos j).le hK0'
    F0_sum := by
      show ∑ j, E.P.x0 j * E.P.K0 = E.P.K0
      rw [← sum_mul, pr.reg.x0_sum, one_mul]
    κ_nonneg := hL.kap_nonneg
    κ_le := hL.kap_le
    dep_nonneg := pr.δ_nonneg
    dep_le := pr.reg.δ_le_one
    Λ_nonneg := htop0
    u_le := fun j c => by
      show crraE (E.σ j) c ≤ _
      by_cases hc : 0 < c
      · have := flat_le (hσ j) hc c
        rw [flat_eq le_rfl] at this
        rw [crraE_eq hc]
        exact le_trans this (htop j)
      · unfold crraE; rw [ite_eq_right hc]; exact htop0
    u_cont := fun j => crra_cont.congr fun c hc => crraE_eq hc
    u_mono := fun j a ha b hb hab => by
      show crraE (E.σ j) a ≤ crraE (E.σ j) b
      rw [crraE_eq ha, crraE_eq hb]
      exact crra_mono (pr.σ_pos j) (pr.σ_ne_one j) ha hab
    low := fun j L => crra_low (hσ j) L
    π_sum := fun j => by
      refine dsum_tendsto (fun n => (hπ j n).le) (B := 1 / (1 - E.P.β j)) fun N => ?_
      have hb0 := pr.reg.β_pos j
      have hb1 := pr.β_lt_one j
      rw [dsum_eq, one_div, ← tsum_geometric_of_lt_one hb0.le hb1]
      refine le_trans (sum_le_sum fun t _ => ?_)
        ((summable_geometric_of_lt_one hb0.le hb1).sum_le_tsum (range N)
          fun t _ => pow_nonneg hb0.le t)
      have h1 := hdatπ j t fun _ => 1
      simp only [mul_one, dat_p H t] at h1
      exact h1.le
    u_sum := fun j => by
      obtain ⟨C, hC, hu⟩ := wageLow_util (kap := kap) pr hδ1 hℓ hσ hm hmK j
      have hG1 : 1 ≤ (1 - E.P.δ) ^ (1 - E.σ j) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith) (by linarith [pr.δ_nonneg])
          (by linarith [hσ j])
      obtain ⟨B, hB⟩ := run_sum_bdd H hG1 (pr.reg.β_pos j) (pr.β_lt_one j) hq0 hq1 (hrare j)
      refine dsum_tendsto (fun n => mul_nonneg (hπ j n).le (abs_nonneg _)) (B := C * B)
        fun N => ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hB N) hC)
      rw [dsum_eq, mul_sum]
      refine sum_le_sum fun t _ => ?_
      have h1 := hdatπ j t fun n => |crraE (E.σ j) (wageLow E lbar m kap j n)|
      refine le_trans h1.le ?_
      have h2 : dat t (fun n => p n * |crraE (E.σ j) (wageLow E lbar m kap j n)|)
          ≤ C * dat t (fun n => p n * ((1 - E.P.δ) ^ (1 - E.σ j)) ^ run (itree S) kap n) := by
        rw [← dat_mul]
        refine dat_mono fun n _ => ?_
        have := mul_le_mul_of_nonneg_left (hu n) (H.p_pos n).le
        linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (pow_pos (pr.reg.β_pos j) t).le
      linarith }

/-- **What the limit needs, from technology and patience (PROVED).** One `m`
and one `M` serve every law of shocks, levy and switch. The economy on the
infinite tree meets `IHyp`. For every date `T` and every bound `d0` on the
utility floor, the economy cut at `T` has an equilibrium with capital inside
the same band, node by node. -/
theorem infinite_conditions [DecidableEq S] [Nonempty I] (pr : Prim E lbar) (r : RentHyp E rn)
    (hδ : 0 < E.P.δ) (hδ1 : E.P.δ < 1) (hℓ : ∀ j, 0 < E.ℓ j) (hσ : ∀ j, 1 < E.σ j)
    (h0 : Tendsto (fun K => E.Y K / K) (𝓝[>] 0) atTop)
    (hinf : Tendsto (fun K => E.Y K / K) atTop (𝓝 0)) :
    ∃ m M, 0 < m ∧ m ≤ E.P.K0 ∧ E.P.K0 ≤ M ∧
      ∀ (tx : IHist S → ℝ → ℝ) (kap p : IHist S → ℝ) (q : ℝ), IChance kap p q →
        ILevy E lbar tx kap → 0 ≤ q → q ≤ 1 → ClosureRare E q →
        IHyp (prodTree E rn (itree S) tx kap p (fun j => crraE (E.σ j)))
          (lowK E (itree S) kap m) (fun _ => M) (wageLow E lbar m kap) (topU E.σ) ∧
        ∀ T d0, 0 < d0 → ∃ d, 0 < d ∧ d ≤ d0 ∧ ∃ Sp a,
          FinEq (prodTree E rn (itree S) tx kap p (fun j => crraE (E.σ j))) T d Sp a ∧
          ∀ n, Kof (trunc (prodTree E rn (itree S) tx kap p (fun j => crraE (E.σ j))) T d) Sp n
            ∈ Set.Icc (lowK E (itree S) kap m (emb T n)) M := by
  obtain ⟨m, M, h1, h2, h3, h4⟩ := tree_from_primitives pr r hδ hδ1 hℓ hσ h0 hinf
  refine ⟨m, M, h1, h2, h3, fun tx kap p q H hL hq0 hq1 hrare =>
    ⟨prod_ihyp pr r hδ1 hℓ hσ h1 h2 H hL hq0 hq1 hrare, fun T d0 hd0 => ?_⟩⟩
  obtain ⟨d, hd, hdd, Sp, a, hE, hband, -, -⟩ :=
    h4 (Hist S T) (histTree S T) _ _ _ (cut_data H hL T) d0 hd0
  refine ⟨d, hd, hdd, Sp, a, ?_, fun n => ?_⟩
  · refine ⟨?_, ?_, hE.clear⟩
    · rw [trunc_prod T hd]; exact hE.feas
    · rw [trunc_prod T hd]; exact hE.best
  · rw [trunc_prod T hd, ← lowK_emb]
    exact hband n

/-- **The same for rationed output with the core's compute rent (PROVED).** -/
theorem infinite_from_plain [DecidableEq S] [DecidableEq J] [Nonempty I] (h : Plain E lbar)
    (hδ1 : E.P.δ < 1) (hℓ : ∀ j, 0 < E.ℓ j) (hσ : ∀ j, 1 < E.σ j) :
    ∃ m M, 0 < m ∧ m ≤ E.P.K0 ∧ E.P.K0 ≤ M ∧
      ∀ (tx : IHist S → ℝ → ℝ) (kap p : IHist S → ℝ) (q : ℝ), IChance kap p q →
        ILevy E lbar tx kap → 0 ≤ q → q ≤ 1 → ClosureRare E q →
        IHyp (prodTree E (CompleteLoopJoins.rent E.P) (itree S) tx kap p
            (fun j => crraE (E.σ j)))
          (lowK E (itree S) kap m) (fun _ => M) (wageLow E lbar m kap) (topU E.σ) ∧
        ∀ T d0, 0 < d0 → ∃ d, 0 < d ∧ d ≤ d0 ∧ ∃ Sp a,
          FinEq (prodTree E (CompleteLoopJoins.rent E.P) (itree S) tx kap p
            (fun j => crraE (E.σ j))) T d Sp a ∧
          ∀ n, Kof (trunc (prodTree E (CompleteLoopJoins.rent E.P) (itree S) tx kap p
              (fun j => crraE (E.σ j))) T d) Sp n
            ∈ Set.Icc (lowK E (itree S) kap m (emb T n)) M :=
  infinite_conditions h.toPrim (rent_hyp h) h.δ_pos hδ1 hℓ hσ
    (by rw [h.out]; exact outR_ratio_zero h.reg h.shares)
    (by rw [h.out]; exact outR_ratio_inf h.reg h.shares)

end Economy

end CompleteLoopTreeRangeInfinite

#print axioms CompleteLoopTreeRangeInfinite.ipar_ich
#print axioms CompleteLoopTreeRangeInfinite.ich_of_par
#print axioms CompleteLoopTreeRangeInfinite.dsum_eq
#print axioms CompleteLoopTreeRangeInfinite.dat_succ
#print axioms CompleteLoopTreeRangeInfinite.dat_mono
#print axioms CompleteLoopTreeRangeInfinite.dat_add
#print axioms CompleteLoopTreeRangeInfinite.dat_mul
#print axioms CompleteLoopTreeRangeInfinite.dsum_tendsto
#print axioms CompleteLoopTreeRangeInfinite.runBefore_ich
#print axioms CompleteLoopTreeRangeInfinite.dat_p
#print axioms CompleteLoopTreeRangeInfinite.dat_run_succ
#print axioms CompleteLoopTreeRangeInfinite.run_sum_bdd
#print axioms CompleteLoopTreeRangeInfinite.crraE_eq
#print axioms CompleteLoopTreeRangeInfinite.run_emb
#print axioms CompleteLoopTreeRangeInfinite.lowK_emb
#print axioms CompleteLoopTreeRangeInfinite.trunc_prod
#print axioms CompleteLoopTreeRangeInfinite.cut_data
#print axioms CompleteLoopTreeRangeInfinite.Y_scale
#print axioms CompleteLoopTreeRangeInfinite.lowK_ge
#print axioms CompleteLoopTreeRangeInfinite.wageLow_util
#print axioms CompleteLoopTreeRangeInfinite.crra_low
#print axioms CompleteLoopTreeRangeInfinite.prod_ihyp
#print axioms CompleteLoopTreeRangeInfinite.infinite_conditions
#print axioms CompleteLoopTreeRangeInfinite.infinite_from_plain
