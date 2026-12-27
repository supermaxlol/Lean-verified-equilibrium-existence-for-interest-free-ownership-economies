/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreJointTuple
import CompleteLoopOneOutcome
import CompleteLoopLongShare
import ZakatLevyCoordinate
import ClimateStockCoupling

/-!
# The complete core at its edges: a pair of outcomes, floors, interest, crowds and a stock

The older capstones 1728, 1758, 1769 and 1781 end in lists of what lies beside the core:
whether its outcome is unique, whether shares have a floor, a bank that promises
interest, a foreign rate, a crowd of small households, emissions and zakat. Each is
answered here from the core's own equilibrium, or refused by a counterexample.

## Results

- `true_pair` (**PROVED**): households are of one kind, with first claims in proportion to
  labour, and the ballot leaves room. Then there are two vote equilibria with no last
  date whose splits differ at every node. So the outcome is not unique. `CompleteLoopOneOutcome.one_outcome` says when it is.
- `shares_have_no_floor` (**PROVED**): of two owners who never work, the less patient
  one's share falls below every number above zero, for good. So no floor on shares
  comes with the core.
- `floor_by_rule` (**PROVED**): a rule that takes a part `r` of all claims at each date
  and hands it out by fixed parts `e` keeps every share at `r * e` or above, and no
  smaller part does.
- `fixed_promise` (**PROVED**): take any household that carries claims at a node of the
  core with financing open. A promise of a fixed return that is above what claims
  return in some state is short in that state when claims stand behind it. A promise
  that is never above them is worth no more to the household than claims. This is a
  bank with interest beside the economy, and a foreign rate too.
- `crowd` (**PROVED**): read household `j` of the core as a crowd of any size `m`, with
  equal parts of its start and its labour. An equal part of its plan is a best plan
  for each member, at the same prices. So the core's equilibrium is already one with
  a crowd of each kind, and nothing has to be sent to a limit.
- `stock_in_band` (**PROVED**): emissions are a rate times output. Along every history
  the stock of carbon lies between two straight lines set by the core's band. When
  the lower line rises, every budget is passed by a date one can name, and when the
  upper one does not rise, none above the start is.
- `zakat_on_claims` (**PROVED**): one round of a levy of one fortieth on the core's
  shares, handed out by head, gives everybody a least share.
- `atlas_in_one_core` (**PROVED**): four negatives of Stage 1728, for one economy.

## Limits

- `floor_by_rule` and `zakat_on_claims` are about shares after a rule. A core in which
  households foresee such a rule is not built.
- `fixed_promise` is at one node. A whole economy with banks is refused here, not
  built.
- People born at each date are not in the core. Whoever will ever be there has to be
  named at the start, with labour and no claims if need be.
- The emission rate, the sink and the budget are data. The rate and the threshold of
  zakat are rules of religion.
-/

namespace CoreAtTheEdges

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopTree
  CompleteLoopTreeInf CompleteLoopVoteTreeHouse CompleteLoopVoteMarket CompleteLoopVoteTree
  CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange CompleteLoopVoteNode CompleteLoopVoteTreeCut
  CompleteLoopNodeRange CompleteLoopOneOutcome CompleteLoopLongShare CompleteLoopGroupExit
  CompleteLoopRationed CompleteLoopVoteTreeBounds CrraGeneralSigma CoreMargins CoreJointTuple
open CompleteLoopTreeRangeInfinite (ich ipar_ich crraE crraE_eq)

universe u

/-! ## Two outcomes -/

section Pair

variable {S : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  [Fintype S] [DecidableEq S] [Nonempty S] [Nonempty I]

/-- **A true pair of equilibria (PROVED).** One economy, one floor on capacity, and two
vote equilibria with no last date whose splits differ at every node. -/
theorem true_pair {W : VInf S I κ J} [W.Plain] {lbar Kb c : ℝ} {k : ℕ} (b : VoteBase W.toVData lbar)
    (ho : InfOK W lbar k)
    (hj : ∀ j, 0 < W.ℓ j ∨ W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1) (hA : InProportion W.toVData)
    (hu : W.topUp = 0) (hdc : W.dc = 0) (hY0 : ∀ C, W.prod.Y C 0 = 0) (hKb : W.P.K0 ≤ Kb)
    (htop : W.prod.top Kb ≤ W.P.δ * Kb) (hD : W.prod.D Kb ≤ capTot W.P) (hc : c ≤ capTot W.P)
    (hroom : W.tlo < W.thi) :
    ∃ (z z' : Plan (IHist S)) (a a' : I → IHist S → ℝ), W.VoteEq c z a ∧ W.VoteEq c z' a' ∧
      ∀ n, z n 2 < z' n 2 := by
  obtain ⟨z, a, h, e⟩ := every_split_one_floor b ho hj hA hu hdc hY0 hKb htop hD hc
    (Set.left_mem_Icc.2 hroom.le)
  obtain ⟨z', a', h', e'⟩ := every_split_one_floor b ho hj hA hu hdc hY0 hKb htop hD hc
    (Set.right_mem_Icc.2 hroom.le)
  exact ⟨z, z', a, a', h.votes, h'.votes, fun n => by rw [e, e']; exact hroom⟩

end Pair

/-! ## Floors on shares -/

section Floors

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  {W : VInf Unit I κ J} {lbar c : ℝ} {k : ℕ} {z : Plan (IHist Unit)} {a : I → IHist Unit → ℝ}

/-- **No floor on shares (PROVED).** Every number above zero is passed for good. -/
theorem shares_have_no_floor [W.Plain] (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hk : ∀ n, W.kap n = 1) (h : W.VoteEq c z a) {i j : I} (hi : W.ℓ i = 0) (hj : W.ℓ j = 0)
    (hσ : W.σ i = W.σ j) (hβ : W.P.β i < W.P.β j) {φ : ℝ} (hφ : 0 < φ) :
    ∃ T, ∀ t, T ≤ t → a i (at' t) / z (at' t) 0 < φ :=
  eventually_atTop.1 ((less_patient_vanishes b ho hk h hi hj hσ hβ).2.2.eventually_lt_const hφ)

/-- **A floor by rule (PROVED).** A part `r` of all claims is taken and handed out by the
parts `e`. Whatever shares `x` the market leaves, each share afterwards is at least
`φ`, exactly when `φ ≤ r * e j`. -/
theorem floor_by_rule {N : Type*} [Fintype N] [DecidableEq N] [Nontrivial N] {r φ : ℝ}
    (hr1 : r ≤ 1) (e : N → ℝ) (j : N) :
    (∀ x : N → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 → φ ≤ (1 - r) * x j + r * e j) ↔ φ ≤ r * e j := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := exists_ne j
    have := h (Pi.single i 1) (fun m => by
      by_cases hm : m = i
      · subst hm; simp
      · simp [Pi.single_eq_of_ne hm]) (by simp)
    rwa [Pi.single_eq_of_ne hi.symm, mul_zero, zero_add] at this
  · intro h x hx _
    have := mul_nonneg (sub_nonneg.2 hr1) (hx j)
    linarith

end Floors

/-! ## A fixed promise beside claims -/

section Promise

variable {S : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  [Fintype S] {W : VInf S I κ J} {c : ℝ} {z : Plan (IHist S)}
  {a : I → IHist S → ℝ} {j : I}

/-- **A bank with interest, and a foreign rate (PROVED).** Household `j` carries claims at
`n`, and financing is open here and next. Someone offers a fixed return `R` at every
next node.
- Backed by claims, the promise is short in each state where claims return less.
- If it is short in no state, it is worth no more to `j` than claims. Where claims
  return more in some state, it is worth less, and `j` holds none of it.
- If it is worth more to `j` than claims, some state has it short. -/
theorem fixed_promise (hm : Margins W c z a j) (hpos : ∀ n, 0 < margin W c z a j n)
    {n : IHist S} (hk : W.kap n = 1) (ha : 0 < a j n) (hnx : ∀ s, W.kap (ich n s) = 1) (R : ℝ) :
    ((∀ s, R ≤ W.r c z (ich n s)) → R * ∑ s, margin W c z a j (ich n s) ≤ margin W c z a j n ∧
      ((∃ s, R < W.r c z (ich n s)) →
        R * ∑ s, margin W c z a j (ich n s) < margin W c z a j n)) ∧
    (margin W c z a j n < R * ∑ s, margin W c z a j (ich n s) →
      ∃ s, W.r c z (ich n s) < R) := by
  have he := hm.equal n hk ha hnx
  refine ⟨fun h => ⟨?_, fun ⟨s, hs⟩ => ?_⟩, fun h => ?_⟩
  · rw [he, mul_sum]
    exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (h s) (hpos _).le
  · rw [he, mul_sum]
    exact sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_right (h s) (hpos _).le)
      ⟨s, mem_univ s, mul_lt_mul_of_pos_right hs (hpos _)⟩
  · by_contra hn
    push Not at hn
    rw [he, mul_sum] at h
    exact absurd h (not_lt.2 (sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (hn s) (hpos _).le))

/-- Marginal values in the core are above zero, so `fixed_promise` applies to it. -/
theorem margin_pos {lbar : ℝ} {k : ℕ} (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (h : W.VoteEq c z a) (n : IHist S) : 0 < margin W c z a j n :=
  mul_pos (mul_pos (pow_pos (b.reg.β_pos j) _) (ho.pr_pos n)) (Real.rpow_pos_of_pos (h.pos j n) _)

end Promise

/-! ## A crowd of each kind -/

section Crowd

variable {S : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  [Fintype S]

/-- One member of a crowd of size `m` that together is household `j`: the same prices,
and an equal part of the start and of income from work. -/
noncomputable def member (E : TreeEcon (IHist S) I) (m : ℝ) : TreeEcon (IHist S) I :=
  { E with F0 := fun j => E.F0 j / m }

omit [Fintype I] [DecidableEq I] in
/-- **A crowd (PROVED).** An equal part of household `j`'s best plan is a best plan for
each member of the crowd, for a crowd of any size. -/
theorem crowd {E : TreeEcon (IHist S) I} {σ m : ℝ} {r : IHist S → ℝ} {y : I → IHist S → ℝ} {j : I}
    {a : IHist S → ℝ} (hu : E.u j = crraE σ) (hσ : 1 < σ) (hm : 0 < m) (h : Best E r y j a) :
    Best (member E m) r (fun i n => y i n / m) j (fun n => a n / m) := by
  have hain : ∀ p n, ain (member E m) j (fun n => p n / m) n = ain E j p n / m := fun p n => by
    unfold ain member
    rcases E.tr.par n with _ | k <;> rfl
  have hc : ∀ p n, cN (member E m) r (fun i n => y i n / m) j (fun n => p n / m) n
      = cN E r y j p n / m := fun p n => by
    unfold cN; rw [hain]; ring
  have hlim : ∀ p, Limits (member E m) j (fun n => p n / m) ↔ Limits E j p := fun p => by
    unfold Limits
    refine forall_congr' fun n => ?_
    rw [hain, ← mul_div_assoc, div_le_div_iff_of_pos_right hm, le_div_iff₀ hm, zero_mul]
    rfl
  have hσ1 : σ ≠ 1 := by linarith
  have hu1 : ∀ x, 0 < x → crraE σ (x / m) = (1 / m) ^ (1 - σ) * crraE σ x
      + ((1 / m) ^ (1 - σ) - 1) / (1 - σ) := fun x hx => by
    rw [crraE_eq (div_pos hx hm), crraE_eq hx, div_eq_inv_mul, ← one_div,
      crra_scale hσ1 (by positivity) hx]
  refine ⟨(hlim a).2 h.limits, fun n => by rw [hc]; exact div_pos (h.pos n) hm,
    fun b hb hbp ε hε => ?_⟩
  -- a rival plan of a member, times the size, is a rival plan of the household
  set q : IHist S → ℝ := fun n => m * b n with hq
  have hbq : b = fun n => q n / m := by funext n; rw [hq]; field_simp
  rw [hbq] at hb hbp ⊢
  have hqp : ∀ n, 0 < cN E r y j q n := fun n => by
    have := hbp n; rw [hc] at this; exact (div_pos_iff_of_pos_right hm).1 this
  set g := (1 / m) ^ (1 - σ) with hg
  have hg0 : 0 < g := Real.rpow_pos_of_pos (by positivity) _
  have hval : ∀ p, (∀ n, 0 < cN E r y j p n) → ∀ N,
      valN (atNum (member E m) r fun i n => y i n / m) 0 j (fun n => p n / m) N
        = g * valN (atNum E r y) 0 j p N + dsum N fun n => E.π j n * ((g - 1) / (1 - σ)) :=
    fun p hp N => by
      have e : valN (atNum (member E m) r fun i n => y i n / m) 0 j (fun n => p n / m) N
          = dsum N fun n => g * (E.π j n * E.u j (cN E r y j p n)) + E.π j n * ((g - 1) / (1 - σ)) :=
        dsum_congr fun n _ => by
          show E.π j n * E.u j (cN (member E m) r (fun i n => y i n / m) j (fun n => p n / m) n) = _
          rw [hc, hu, hu1 _ (hp n)]; ring
      rw [e]
      have e2 : valN (atNum E r y) 0 j p N = dsum N fun n => E.π j n * E.u j (cN E r y j p n) := rfl
      rw [e2]; unfold dsum
      simp only [sum_add_distrib, mul_sum]
  filter_upwards [h.best q ((hlim q).1 hb) hqp (ε / g) (div_pos hε hg0)] with N hN
  rw [hval _ hqp, hval _ h.pos]
  have := mul_le_mul_of_nonneg_left hN hg0.le
  rw [mul_add, mul_div_cancel₀ _ hg0.ne'] at this
  linarith

end Crowd

/-! ## A stock that output feeds -/

section Stock

/-- The stock after `t` dates, when `ε` is emitted for each unit of output `y` and `q` is
taken up at each date. -/
def stock (S0 ε q : ℝ) (y : ℕ → ℝ) : ℕ → ℝ
  | 0 => S0
  | t + 1 => stock S0 ε q y t + (ε * y t - q)

/-- **The stock lies between two lines (PROVED).** Output stays between `lo` and `hi`. The
lines are the paths of `ClimateStockCoupling` at those levels. When the lower line
rises, every budget is passed at a date, and when the upper one does not, the stock
never passes its start. -/
theorem stock_in_band {S0 ε q lo hi : ℝ} (hε : 0 ≤ ε) {y : ℕ → ℝ} (hy : ∀ t, lo ≤ y t ∧ y t ≤ hi) :
    (∀ t, ClimateStockCoupling.carbonPath S0 (ε * lo) q t ≤ stock S0 ε q y t ∧
      stock S0 ε q y t ≤ ClimateStockCoupling.carbonPath S0 (ε * hi) q t) ∧
    (q < ε * lo → ∀ B, ∃ T, ∀ t, T ≤ t → B < stock S0 ε q y t) ∧
    (ε * hi ≤ q → ∀ t, stock S0 ε q y t ≤ S0) := by
  have key : ∀ t : ℕ, S0 + t * (ε * lo - q) ≤ stock S0 ε q y t ∧
      stock S0 ε q y t ≤ S0 + t * (ε * hi - q) := by
    intro t
    induction t with
    | zero => simp [stock]
    | succ t ih =>
      have h1 := mul_le_mul_of_nonneg_left (hy t).1 hε
      have h2 := mul_le_mul_of_nonneg_left (hy t).2 hε
      simp only [stock]
      push_cast
      constructor <;> linarith [ih.1, ih.2]
  refine ⟨fun t => ?_, fun h B => ?_, fun h t => ?_⟩
  · rw [ClimateStockCoupling.carbon_path_closed_form, ClimateStockCoupling.carbon_path_closed_form]
    exact key t
  · obtain ⟨T, hT⟩ := exists_nat_gt ((B - S0) / (ε * lo - q))
    refine ⟨T, fun t ht => ?_⟩
    have h0 : 0 < ε * lo - q := sub_pos.2 h
    rw [div_lt_iff₀ h0] at hT
    have : (T : ℝ) * (ε * lo - q) ≤ t * (ε * lo - q) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast ht) h0.le
    linarith [(key t).1]
  · have := mul_nonneg (Nat.cast_nonneg (α := ℝ) t) (sub_nonneg.2 h)
    linarith [(key t).2]

variable {S : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  {W : VInf S I κ J} {lbar c : ℝ} {z : Plan (IHist S)}

/-- Output in the core stays between two levels above zero, set by its band. -/
theorem output_in_band (b : VoteBase W.toVData lbar) {m0 M cl ch : ℝ} (h1 : 0 < m0) (h2 : 0 < cl)
    (hK : ∀ n, m0 ≤ kN (W.full c) plain z n ∧ kN (W.full c) plain z n ≤ M)
    (hC : ∀ n, cl ≤ cap (W.full c) z n ∧ cap (W.full c) z n ≤ ch) (n : IHist S) :
    0 < W.prod.Y cl m0 ∧ W.prod.Y cl m0 ≤ yN (W.full c) plain z n ∧
      yN (W.full c) plain z n ≤ W.prod.Y ch M :=
  ⟨b.mreg.Y_pos h2 h1, b.mreg.Y_mono h2 (hC n).1 h1 (hK n).1,
    b.mreg.Y_mono (h2.trans_le (hC n).1) (hC n).2 (h1.trans_le (hK n).1) (hK n).2⟩

end Stock

/-! ## Zakat on the core's shares, and one atlas -/

section Atlas

variable {Nd I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  {V : VTree Nd I κ J} {z : Plan Nd} {a : I → Nd → ℝ}

/-- **One round of zakat on the core's shares (PROVED).** At a node of the core shares of
claims are nonnegative and add up to one. Take one fortieth and hand it out by head.
Shares still add up, and everybody has at least a fortieth of an equal part. -/
theorem zakat_on_claims [Nonempty I] {n : Nd} (h : NodeLinks V z a n)
    (h0 : ∀ j, 0 ≤ ain (frame V fun j => crraUtility (V.σ j)) j (a j) n) :
    VotedOwnership.Simplex (LeviesAndInheritance.levyStep (1 / 40) (xN V plain z a n)) ∧
      ∀ i, 1 / (40 * (Fintype.card I : ℝ))
        ≤ LeviesAndInheritance.levyStep (1 / 40) (xN V plain z a n) i := by
  refine ZakatLevyCoordinate.zakat_share_floor ?_
  have hs : ∑ j, xN V plain z a n j = 1 := by
    unfold xN; rw [← sum_div, h.owned.2, div_self h.owned.1.ne']
  exact ⟨fun j => div_nonneg (h0 j) h.owned.1.le, hs⟩

/-- **Four negatives in one economy (PROVED).** Stage 1728 has each in a regime of its
own. Take one economy of the core with a certain future and financing open. Owners
`i`, `j` and `l` never work and have one curvature. The first two are equally patient
and start apart, and `l` is less patient. In every vote equilibrium:
- the first two never come closer in ratio, so ownership does not even out;
- the share of the third goes to zero, so no floor on shares holds;
- wherever compute is short its price is above unit cost, so a price held at unit cost
  does not clear;
- if the first starts with less, no vote ever gives it as much as the second. -/
theorem atlas_in_one_core {W : VInf Unit I κ J} [W.Plain] {lbar c : ℝ} {k : ℕ} {z : Plan (IHist Unit)}
    {a : I → IHist Unit → ℝ} (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hk : ∀ n, W.kap n = 1) (h : W.VoteEq c z a) (hn : ∀ n, NodeLinks (W.full c) z a n) {i j l : I}
    (hi : W.ℓ i = 0) (hj : W.ℓ j = 0) (hl : W.ℓ l = 0) (hβ : W.P.β i = W.P.β j)
    (hσ : W.σ i = W.σ j) (hσl : W.σ l = W.σ j) (hβl : W.P.β l < W.P.β j) (hx : W.x0 i < W.x0 j) :
    (∀ n, a i n * W.x0 j = a j n * W.x0 i) ∧
    Tendsto (fun t => a l (at' t) / z (at' t) 0) atTop (𝓝 0) ∧
    (∀ n, cap (W.full c) z n < W.prod.D (kN (W.full c) plain z n) →
      W.prod.uc < priceC (W.full c) z n) ∧
    ∀ n, 0 < a j n → a i n < a j n := by
  refine ⟨idle_ratio b ho h hi hj hβ hσ, (less_patient_vanishes b ho hk h hl hj hσl hβl).2.2,
    fun n hs => ?_, fun n hp => ?_⟩
  · have : Nonempty I := ⟨i⟩
    have hd := (derived_at (V := W.full c) b (hn n)).price
    exact lt_of_le_of_ne hd.1 fun e => absurd (hd.2.1.1 e.symm) (not_le.2 hs)
  · by_contra hle
    exact no_vote_helps_NEGATIVE b ho hi hj hβ hσ hx ⟨c, z, a, h, n, hp, not_lt.1 hle⟩

end Atlas

/-! ## Witness -/

/-- **Witness (PROVED).** The yearly economy of `CompleteLoopLongShare` with one worker and
three owners has a vote equilibrium with no last date to which the results apply.
Two owners keep a ratio of one to five for ever, and the third's share goes to zero.
At every node a fixed promise that is never above the next return on claims is worth
no more to the first owner than claims. -/
theorem edges_witness : ∃ (c : ℝ) (z : Plan (IHist Unit)) (a : Fin 4 → IHist Unit → ℝ),
    fourW.VoteEq c z a ∧ (∀ n, NodeLinks (fourW.full c) z a n) ∧ (∀ j, Margins fourW c z a j) ∧
      (∀ n, a 1 n * fourW.x0 2 = a 2 n * fourW.x0 1) ∧
      Tendsto (fun t => a 3 (at' t) / z (at' t) 0) atTop (𝓝 0) ∧
      ∀ n R, R ≤ fourW.r c z (ich n ()) →
        R * margin fourW c z a 1 (ich n ()) ≤ margin fourW c z a 1 n := by
  obtain ⟨m0, M, c, cT, ch, B⟩ := votes_consumption_floor.{0} fourD_base 0
  have h1 : 0 < m0 := B.1
  have h2 : 0 < cT := B.2.2.2.1.trans_le B.2.2.2.2.1
  obtain ⟨z, a, hv, h3, h4, hfull, hzB⟩ :=
    vote_equilibrium_in_band (W := fourW) fourD_base fourW_ok four_means B
  have hl := fun n => (CompleteLoopWitness.links_of_vote (W := fourW) fourD_base
    fourW_ok.lam_nonneg fourW_ok.lam_le hv h1 h2 h3 (fun n => (h4 n).1) hfull hzB n).1
  have hm := fun j => core_margins (W := fourW) fourD_base fourW_ok four_means h1 B.2.1 h2 hv
    (fun n => (h3 n).1) (fun n => (h4 n).1) hl j
  have hat := atlas_in_one_core (W := fourW) fourD_base fourW_ok (fun _ => rfl) hv hl (i := 1)
    (j := 2) (l := 3) (by simp [fourW, fourD]) (by simp [fourW, fourD]) (by simp [fourW, fourD])
    (by simp [fourW, fourD, fourP]) rfl rfl (by simp [fourW, fourD, fourP]; norm_num)
    (by simp [fourW, fourD]; norm_num)
  refine ⟨cT, z, a, hv, hl, hm, hat.1, hat.2.1, fun n R hR => ?_⟩
  have hp : 0 < a 1 n := by
    rw [at_eq n]
    exact (owner_carries hv (show fourD.ℓ 1 = 0 by norm_num [fourD]) _).1
  have := ((fixed_promise (hm 1) (margin_pos fourD_base fourW_ok hv) (n := n) rfl hp
    (fun _ => rfl) R).1 fun _ => hR).1
  simpa using this

end CoreAtTheEdges

#print axioms CoreAtTheEdges.true_pair
#print axioms CoreAtTheEdges.shares_have_no_floor
#print axioms CoreAtTheEdges.floor_by_rule
#print axioms CoreAtTheEdges.fixed_promise
#print axioms CoreAtTheEdges.margin_pos
#print axioms CoreAtTheEdges.crowd
#print axioms CoreAtTheEdges.stock_in_band
#print axioms CoreAtTheEdges.output_in_band
#print axioms CoreAtTheEdges.zakat_on_claims
#print axioms CoreAtTheEdges.atlas_in_one_core
#print axioms CoreAtTheEdges.edges_witness
