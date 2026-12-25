/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreAtTheEdges
import IncomeAndCapacityProof1956
import PowerDistributionViabilityCapstone2024
import WealthToInstitutionalInfluence2003

/-!
# Wealth, finance, options and influence read from the complete core

Stages 1817, 1865 to 1880, 1954 to 1960, 1969 to 1973 and 1996 to 2024 speak of wealth,
claims, income, finance, reserves and options. They take the numbers as given. Here the
numbers come from the core's vote equilibrium with no last date. A household's record in
those stages is filled from its claims, the return on them and its wages, at each node.

Whole numbers are read at a scale: `units s x` is the whole part of `s * x`.

## Results

- `claims_derived` (**PROVED**): claims brought into a node are what was saved one date
  before. They add up to capital, and what they pay is their share of capital's income.
- `means_add_up` (**PROVED**): claims and wages are all that households have, and it
  is capital's income and net wages.
- `loss_shared` (**PROVED**): when capital earns less in one state than in another, each
  holder bears its own share of the gap. Nothing is owed to a holder by promise.
- `backed` (**PROVED**): after any shock, claims are worth at least `1 - δ` of what was
  put in. So depreciation is a haircut that always suffices, and a facility within it is
  covered at every next node.
- `wait_iff`, `can_wait` (**PROVED**): how many dates a household can live from its
  claims, when returns are uncertain.
- `more_claims_more_options`, `gap_passed_on` (**PROVED**): two households with the same
  labour. The one with more claims can choose all the other can. An heir gets the gap in
  claims times their return.
- `power_filled` (**PROVED**): Stage 2013's share of a holder tends to its true share of
  claims as the scale grows, and Stage 1869's weight, after all wealth is put into
  infrastructure, ranks households by means when other stocks are alike.
- `workers_stay_in` (**PROVED**): there is one scale at which every household with
  labour can wait and invest in the sense of Stage 2024, at every node.
- `power_witness` (**PROVED**): one economy with a worker and three owners.

## NEGATIVE

- `waiting_test_NEGATIVE`: Stage 1996's test ignores the return. A household passes it for
  three dates and has run out at the third.
- `drops_out_NEGATIVE`: an owner who never works and is less patient. At every scale it
  can neither wait nor invest from some date on. So labour cannot be dropped in
  `workers_stay_in`.

## Limits

- The record's other entries are data: organisation, information, rights, health and
  schooling. So are the thresholds of 10 and 20 in Stage 2020. What they should be is a
  judgement.
- Each household has one amount of labour everywhere, and one ballot and voting rule serve
  every node (`CompleteLoopVoteTreeCut.VInf.Plain`).
- The core has no energy, land or transport apart. Stage 1969's list is wider.
- `Stage 1955` calls a claim eligible from supplied figures. `backed` supplies them for
  claims on the core's capital, and for no other asset.
-/

namespace PowerFromCore

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopTree
  CompleteLoopTreeInf CompleteLoopVoteTreeHouse CompleteLoopVoteMarket CompleteLoopVoteTree
  CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange CompleteLoopVoteNode CompleteLoopVoteTreeCut
  CompleteLoopNodeRange CompleteLoopLongShare CompleteLoopGroupExit CompleteLoopRationed
  CompleteLoopVoteTreeBounds CrraGeneralSigma
open CompleteLoopTreeRangeInfinite (ich ipar_ich)
open InstitutionalAccessControl MaterialPower PowerNetwork PowerArchitecture PowerDistribution
  SocialTemporalPower

universe u

variable {S : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ)

/-- Claims household `j` brings into a node. -/
noncomputable def held (j : I) (n : IHist S) : ℝ :=
  ain (frame (W.full c) fun j => crraUtility (W.σ j)) j (a j) n

/-- What household `j` has at a node: what its claims pay and its net wages. -/
noncomputable def means (j : I) (n : IHist S) : ℝ := W.r c z n * held W c a j n + W.y c z j n

/-- A real number read in whole units, `s` of them to one. -/
noncomputable def units (s x : ℝ) : ℕ := ⌊s * x⌋₊

theorem units_ge {s x : ℝ} {q : ℕ} (hq : q ≠ 0) : q ≤ units s x ↔ (q : ℝ) ≤ s * x :=
  Nat.le_floor_iff' hq

theorem units_mono {s x y : ℝ} (hs : 0 ≤ s) (h : x ≤ y) : units s x ≤ units s y :=
  Nat.floor_mono (mul_le_mul_of_nonneg_left h hs)

variable {W c z a}

theorem held_next (j : I) (n : IHist S) (s : S) : held W c a j (ich n s) = a j n := by
  unfold held ain
  rw [show (frame (W.full c) fun j => crraUtility (W.σ j)).tr.par (ich n s) = some n from
    ipar_ich n s]

theorem capital_next (n : IHist S) (s : S) : kN (W.full c) plain z (ich n s) = z n 0 := by
  unfold kN
  rw [show (W.full c).tr.par (ich n s) = some n from ipar_ich n s]
  rfl

/-- **Claims are derived (PROVED).** Nobody is given claims after the start. What is
brought in is what was saved, it adds up to capital, and it pays its share. -/
theorem claims_derived {n : IHist S} (h : ∀ m, NodeLinks (W.full c) z a m) (s : S) :
    (∀ j, held W c a j (ich n s) = a j n) ∧
    ∑ j, held W c a j (ich n s) = z n 0 ∧
    (∀ j, W.r c z (ich n s) * held W c a j (ich n s)
      = a j n / z n 0 * capI (W.full c) plain z (ich n s)) := by
  refine ⟨fun j => held_next j n s, ?_, fun j => ?_⟩
  · simp only [held_next]
    exact (h n).carried.symm
  · rw [held_next]
    show capI (W.full c) plain z (ich n s) / kN (W.full c) plain z (ich n s) * a j n = _
    rw [capital_next]
    ring

/-- **Means add up (PROVED).** -/
theorem means_add_up [W.Plain] {n : IHist S} (h : NodeLinks (W.full c) z a n) :
    ∑ j, means W c z a j n
      = capI (W.full c) plain z n + (∑ j, W.ℓ j) * wgN (W.full c) plain z n := by
  unfold means
  rw [sum_add_distrib, sum_mul]
  exact congrArg₂ (· + ·) h.income (sum_congr rfl fun j _ => VInf.Plain.y j n)

/-- **Losses are shared (PROVED).** Finance by claims, as in Stage 1971: whoever put in a
part of the capital bears that part of any loss, and of any gain. -/
theorem loss_shared {n : IHist S} (h : ∀ m, NodeLinks (W.full c) z a m) (s s' : S) (j : I) :
    W.r c z (ich n s) * a j n - W.r c z (ich n s') * a j n
      = a j n / z n 0 * (capI (W.full c) plain z (ich n s) - capI (W.full c) plain z (ich n s')) := by
  have h1 := (claims_derived (n := n) h s).2.2 j
  have h2 := (claims_derived (n := n) h s').2.2 j
  rw [held_next] at h1 h2
  rw [h1, h2, mul_sub]

/-- **Claims as backing (PROVED).** A facility of `L` units, no more than `1 - δ` of the
claims carried, is covered by them at every next node. -/
theorem backed {lbar s : ℝ} (b : VoteBase W.toVData lbar) (h : ∀ m, NodeLinks (W.full c) z a m)
    (hs : 0 ≤ s) {n : IHist S} {j : I} {L : ℕ} (hL : L ≤ units s ((1 - W.P.δ) * a j n)) (x : S) :
    (1 - W.P.δ) * a j n ≤ W.r c z (ich n x) * a j n ∧ L ≤ units s (W.r c z (ich n x) * a j n) := by
  have h1 := mul_le_mul_of_nonneg_right (return_left b (h (ich n x))) ((h n).saving j).1
  exact ⟨h1, hL.trans (units_mono hs h1)⟩

/-! ## Waiting -/

/-- Claims of a household that lives from them alone: returns `R`, expenses `e`. -/
def reserve (R : ℕ → ℝ) (e w : ℝ) : ℕ → ℝ
  | 0 => w
  | t + 1 => R t * reserve R e w t - e

/-- What `T` dates of expenses are worth today when a unit put aside keeps `q` a date. -/
noncomputable def need (q e : ℝ) (T : ℕ) : ℝ := ∑ i ∈ range T, e * (q⁻¹) ^ (i + 1)

theorem need_succ {q : ℝ} (hq : 0 < q) (e : ℝ) (T : ℕ) : q * need q e (T + 1) - e = need q e T := by
  unfold need
  rw [sum_range_succ', mul_add, mul_sum]
  have : q * (e * q⁻¹ ^ (0 + 1)) = e := by
    rw [zero_add, pow_one]; field_simp
  rw [this, add_sub_cancel_right]
  refine sum_congr rfl fun i _ => ?_
  rw [pow_succ q⁻¹ (i + 1)]
  field_simp

/-- **Waiting under uncertain returns (PROVED).** No return is below `q`. A household whose
claims cover `T` dates at that return never runs out within them. -/
theorem can_wait {R : ℕ → ℝ} {q e w : ℝ} (hq : 0 < q) (he : 0 ≤ e) (hR : ∀ t, q ≤ R t) {T : ℕ}
    (hw : need q e T ≤ w) : ∀ t ≤ T, 0 ≤ reserve R e w t := by
  have hn : ∀ T, 0 ≤ need q e T := fun T => sum_nonneg fun i _ => by positivity
  have key : ∀ t ≤ T, need q e (T - t) ≤ reserve R e w t := by
    intro t
    induction t with
    | zero => intro _; simpa [reserve] using hw
    | succ t ih =>
      intro ht
      have h1 := ih (by omega)
      have h2 : T - t = T - (t + 1) + 1 := by omega
      rw [h2] at h1
      show _ ≤ R t * reserve R e w t - e
      rw [← need_succ hq e]
      have h3 := (hn _).trans h1
      have := mul_le_mul (hR t) h1 (hn _) (hq.le.trans (hR t))
      linarith
  exact fun t ht => (hn _).trans (key t ht)

/-- At the lowest return the bound is exact. -/
theorem wait_iff {q e w : ℝ} (hq : 0 < q) (T : ℕ) :
    0 ≤ reserve (fun _ => q) e w T ↔ need q e T ≤ w := by
  have key : ∀ (T : ℕ) (w : ℝ), reserve (fun _ => q) e w T = q ^ T * (w - need q e T) := by
    intro T
    induction T with
    | zero => intro w; simp [reserve, need]
    | succ T ih =>
      intro w
      show q * reserve (fun _ => q) e w T - e = _
      rw [ih]
      have h1 : need q e (T + 1) = need q e T + e * (q⁻¹) ^ (T + 1) := sum_range_succ _ _
      rw [h1, pow_succ]
      have h2 : q ^ T * q * (e * (q⁻¹) ^ (T + 1)) = e := by
        rw [← pow_succ, inv_pow]; field_simp
      linear_combination h2
  rw [key, mul_nonneg_iff_of_pos_left (pow_pos hq T), sub_nonneg]

/-- **NEGATIVE: Stage 1996's test (PROVED).** It compares expenses with reserves and leaves
out what the reserves earn or lose. The stage's own household passes for three dates. When
nine tenths of what is put aside is left a date later, it is short at the third. -/
theorem waiting_test_NEGATIVE : CanWait reserveHousehold 3 ∧
    reserve (fun _ => 9 / 10) reserveHousehold.expenses reserveHousehold.reserves 3 < 0 := by
  constructor
  · unfold CanWait reserveHousehold; decide
  · norm_num [reserve, reserveHousehold]

/-! ## Options -/

/-- What can be chosen with means `m`: goods to use now and claims to carry. -/
def Choices (m : ℝ) : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ m}

theorem choices_iff {m m' : ℝ} (hm : 0 ≤ m) : Choices m ⊆ Choices m' ↔ m ≤ m' :=
  ⟨fun h => by simpa [Choices] using (h (show (m, (0 : ℝ)) ∈ Choices m from ⟨hm, le_rfl, by simp⟩)).2.2,
    fun h _ hp => ⟨hp.1, hp.2.1, hp.2.2.trans h⟩⟩

/-- The gap in means between two households with the same labour is the gap in what they
were handed on, times what claims pay. -/
theorem gap_passed_on [W.Plain] {i j : I} (hℓ : W.ℓ i = W.ℓ j) (n : IHist S) (s : S) :
    means W c z a j (ich n s) - means W c z a i (ich n s)
      = W.r c z (ich n s) * (a j n - a i n) := by
  unfold means
  have : W.y c z i (ich n s) = W.y c z j (ich n s) := by
    rw [VInf.Plain.y, VInf.Plain.y, hℓ]
  rw [held_next, held_next, this]
  ring

/-- **More claims, more options (PROVED).** With the same labour, one household can choose
all that the other can exactly when it carried at least as many claims. -/
theorem more_claims_more_options [W.Plain] {lbar : ℝ} (b : VoteBase W.toVData lbar)
    (h : ∀ m, NodeLinks (W.full c) z a m) {i j : I} (hℓ : W.ℓ i = W.ℓ j) (n : IHist S) (s : S) :
    Choices (means W c z a i (ich n s)) ⊆ Choices (means W c z a j (ich n s)) ↔ a i n ≤ a j n := by
  have hr : 0 < W.r c z (ich n s) := by
    have h1 := return_left b (h (ich n s))
    linarith [b.δ_lt_one]
  have hm : 0 ≤ means W c z a i (ich n s) := by
    have h1 := (h (ich n s)).saving i
    have h2 : 0 < means W c z a i (ich n s) - a i (ich n s) := h1.2
    linarith [h1.1]
  rw [choices_iff hm, ← sub_nonneg, gap_passed_on hℓ, mul_nonneg_iff_of_pos_left hr, sub_nonneg]

/-! ## The older records -/

/-- Holdings of claims as Stage 2013 lists them, in units. -/
noncomputable def holdings (idx : I → Institution) (x : I → ℝ) (s : ℝ) : List DomainHolding :=
  (univ : Finset I).toList.map fun j => ⟨PowerDomain.ownership, idx j, units s (x j)⟩

omit [Fintype I] [DecidableEq I] in
theorem total_map (idx : I → Institution) (q : I → ℕ) (l : List I) :
    domainTotal PowerDomain.ownership (l.map fun j => ⟨PowerDomain.ownership, idx j, q j⟩)
      = (l.map q).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [domainTotal, ih]

omit [Fintype I] in
theorem holder_map {idx : I → Institution} (hi : Function.Injective idx) (q : I → ℕ) (i : I)
    (l : List I) : holderAmount PowerDomain.ownership (idx i)
      (l.map fun j => ⟨PowerDomain.ownership, idx j, q j⟩)
      = (l.map fun j => if j = i then q j else 0).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [holderAmount, ih, hi.eq_iff]

/-- **The older records of power, filled (PROVED).** The share that Stage 2013 gives a
holder tends to the holder's share of claims. And two households with the same other stocks
who put all their wealth into infrastructure get weights in writing rules, in the sense of
Stage 1869, that differ by their wealth. -/
theorem power_filled {n : IHist S} (h : NodeLinks (W.full c) z a n) (h0 : ∀ j, 0 ≤ held W c a j n)
    {idx : I → Institution} (hi : Function.Injective idx) (i : I) :
    Tendsto (fun s : ℝ => ((domainShare PowerDomain.ownership (idx i)
        (holdings idx (fun j => held W c a j n) s) : ℚ) : ℝ)) atTop
      (𝓝 (held W c a i n / kN (W.full c) plain z n)) ∧
    ∀ (s : ℝ) (o f g : ℕ) (j : I),
      let R := fun j => (⟨units s (means W c z a j n), o, f, g⟩ : ControlResources)
      ruleWritingWeight (convertWealthToInfra (R j) (R j).wealth)
        = ruleWritingWeight (R j) + units s (means W c z a j n) := by
  constructor
  · have h1 : ∀ s : ℝ, ((domainShare PowerDomain.ownership (idx i)
        (holdings idx (fun j => held W c a j n) s) : ℚ) : ℝ)
        = (units s (held W c a i n) : ℝ) / ∑ j, (units s (held W c a j n) : ℝ) := fun s => by
      unfold domainShare holdings
      rw [total_map idx fun j => units s (held W c a j n),
        holder_map hi fun j => units s (held W c a j n)]
      rw [Finset.sum_map_toList, Finset.sum_map_toList, sum_ite_eq' univ i]
      simp
    simp only [h1]
    have h2 : ∀ j, Tendsto (fun s : ℝ => (units s (held W c a j n) : ℝ) / s) atTop
        (𝓝 (held W c a j n)) := fun j => by
      have := tendsto_nat_floor_mul_div_atTop (R := ℝ) (h0 j)
      simpa [units, mul_comm] using this
    have h3 := (h2 i).div (tendsto_finsetSum univ fun j _ => h2 j)
      (by rw [show ∑ j, held W c a j n = _ from h.owned.2]; exact h.owned.1.ne')
    rw [show ∑ j, held W c a j n = _ from h.owned.2] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    simp only [Pi.div_apply]
    rw [← sum_div, div_div_div_cancel_right₀ hs.ne']
  · intro s o f g j
    simp [convertWealthToInfra, ruleWritingWeight]
    omega

/-- A household as Stage 2017 records it, with reserves and time read from its means. The
rest is what Stage 2020 gives a household. -/
noncomputable def profile (s : ℝ) (id : Actor) (e p : ℕ) (m : ℝ) : ActorPowerProfile :=
  ⟨id, ActorKind.individual, temporalDeterminants ⟨id, units s m, e, p⟩⟩

theorem profile_viable (s : ℝ) (id : Actor) (e p : ℕ) (m : ℝ) :
    PopulationViable [profile s id e p m] ↔ (20 : ℝ) ≤ s * m := by
  have h := units_ge (s := s) (x := m) (q := 20) (by norm_num)
  push_cast at h
  rw [← h]
  simp only [PopulationViable, profile, Omega, allOptions,
    temporalDeterminants, availableBool, List.mem_filter, List.mem_cons, List.not_mem_nil]
  simp
  omega

/-- The least means a household with labour can have. -/
theorem wage_floor [Fintype S] [W.Plain] {lbar m0 cl : ℝ} {k : ℕ} (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (h : W.VoteEq c z a) (h1 : 0 < m0) (h2 : 0 < cl) (hn : ∀ m, NodeLinks (W.full c) z a m)
    (hK : ∀ n, m0 ≤ kN (W.full c) plain z n) (hC : ∀ n, cl ≤ cap (W.full c) z n) (j : I)
    (n : IHist S) : yLow W.toVData lbar m0 cl j ≤ W.y c z j n ∧ W.y c z j n ≤ means W c z a j n := by
  have hℓ := b.ℓ_nonneg j
  constructor
  · have hτ := (W.full c).wide (h.split_mem n)
    have hY : W.prod.Y cl m0 ≤ yN (W.full c) plain z n := b.mreg.Y_mono h2 (hC n) h1 (hK n)
    have hY0 := b.mreg.Y_pos h2 h1
    have hw : W.prod.ω - (1 - W.tlo) * lbar ≤ W.prod.ω - (1 - z n 2) * W.lam n := by
      have h3 := ho.lam_nonneg n
      have h4 := ho.lam_le n
      have h5 := b.thi_le_one
      have : (1 - z n 2) * W.lam n ≤ (1 - W.tlo) * lbar :=
        mul_le_mul (sub_le_sub_left hτ.1 1) h4 h3 (sub_nonneg.2 (b.tlo_le.trans h5))
      linarith
    have hw0 : 0 ≤ W.prod.ω - (1 - W.tlo) * lbar := (sub_pos.mpr b.wage_ok).le
    rw [VInf.Plain.y]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hw hY hY0.le (hw0.trans hw)) hℓ
  · have h3 : 0 ≤ held W c a j n := by
      unfold held ain
      rcases (frame (W.full c) fun j => crraUtility (W.σ j)).tr.par n with _ | m
      · exact mul_nonneg (b.x0_nonneg j) b.reg.K0_pos.le
      · exact ((hn m).saving j).1
    have h4 := return_left b (hn n)
    have h5 := mul_nonneg (by linarith [b.δ_lt_one] : 0 ≤ W.r c z n) h3
    unfold means
    linarith

/-- **Households with labour stay in (PROVED).** One scale serves every node: there, each
household with labour can wait and invest in the sense of Stage 2024. A payment and
obligations within the least wage are covered at every node, as Stage 1956 asks. -/
theorem workers_stay_in [Fintype S] [W.Plain] {lbar m0 cl s : ℝ} {k : ℕ} (b : VoteBase W.toVData lbar)
    (ho : InfOK W lbar k) (h : W.VoteEq c z a) (h1 : 0 < m0) (h2 : 0 < cl)
    (hn : ∀ m, NodeLinks (W.full c) z a m) (hK : ∀ n, m0 ≤ kN (W.full c) plain z n)
    (hC : ∀ n, cl ≤ cap (W.full c) z n) (hs0 : 0 ≤ s) {j : I}
    (hs : 20 ≤ s * yLow W.toVData lbar m0 cl j) (n : IHist S) :
    (∀ id e p, PopulationViable [profile s id e p (means W c z a j n)]) ∧
    ∀ q o : ℕ, q + o ≤ units s (yLow W.toVData lbar m0 cl j) →
      q + o ≤ units s (means W c z a j n) := by
  have hf := wage_floor b ho h h1 h2 hn hK hC j n
  have hle := hf.1.trans hf.2
  exact ⟨fun id e p => (profile_viable _ _ _ _ _).2 (hs.trans (mul_le_mul_of_nonneg_left hle hs0)),
    fun q o hq => hq.trans (units_mono hs0 hle)⟩

section Owner

variable {W : VInf Unit I κ J} {z : Plan (IHist Unit)} {a : I → IHist Unit → ℝ}

/-- **NEGATIVE: an owner who drops out (PROVED).** It never works and is less patient than
another owner. Whatever the scale, from some date on it can neither wait nor invest. -/
theorem drops_out_NEGATIVE [W.Plain] {lbar M ch : ℝ} {k : ℕ} (b : VoteBase W.toVData lbar)
    (ho : InfOK W lbar k) (hk : ∀ n, W.kap n = 1) (h : W.VoteEq c z a)
    (hn : ∀ m, NodeLinks (W.full c) z a m) (hK : ∀ n, kN (W.full c) plain z n ≤ M)
    (hC : ∀ n, cap (W.full c) z n ≤ ch) {i j : I} (hi : W.ℓ i = 0) (hj : W.ℓ j = 0)
    (hσ : W.σ i = W.σ j) (hβ : W.P.β i < W.P.β j) :
    Tendsto (fun t => means W c z a i (at' (t + 1))) atTop (𝓝 0) ∧
    ∀ s, ∀ᶠ t in atTop, ∀ id e p,
      ¬ PopulationViable [profile s id e p (means W c z a i (at' (t + 1)))] := by
  have hv := (less_patient_vanishes b ho hk h hi hj hσ hβ).2.2
  set B := W.prod.Y ch M + M with hB
  have e : ∀ t, means W c z a i (at' (t + 1))
      = a i (at' t) / z (at' t) 0 * capI (W.full c) plain z (at' (t + 1)) := fun t => by
    have h1 := (claims_derived (n := at' t) hn ()).2.2 i
    have h2 : W.y c z i (at' (t + 1)) = 0 := by
      rw [VInf.Plain.y, hi, zero_mul]
    have h3 : (at' (t + 1) : IHist Unit) = ich (at' t) () := (at_eq (ich (at' t) ())).symm
    unfold means
    rw [h2, add_zero, h3, h1]
  have hcap : ∀ n, 0 ≤ capI (W.full c) plain z n ∧ capI (W.full c) plain z n ≤ B := fun n => by
    have l := hn n
    have hkp := l.owned.1
    have hr : W.r c z n * kN (W.full c) plain z n = capI (W.full c) plain z n :=
      div_mul_cancel₀ _ hkp.ne'
    have h1 := return_left b l
    have hδ := b.δ_lt_one
    have hδ0 := b.δ_pos.le
    refine ⟨hr ▸ mul_nonneg (by linarith) hkp.le, ?_⟩
    have hY : yN (W.full c) plain z n ≤ W.prod.Y ch M := b.mreg.Y_mono l.room (hC n) hkp (hK n)
    have hY0 : 0 < yN (W.full c) plain z n := b.mreg.Y_pos l.room hkp
    have hrn : rnN (W.full c) plain z n ≤ W.prod.γ * yN (W.full c) plain z n := by
      have : rnN (W.full c) plain z n = W.prod.γ * yN (W.full c) plain z n
        - W.prod.uc * min (W.prod.D (kN (W.full c) plain z n)) (cap (W.full c) z n) :=
        b.mreg.rn_eq l.room hkp
      have := mul_pos b.mreg.uc_pos (lt_min (b.mreg.D_pos hkp) l.room)
      linarith
    have h2 : 0 ≤ z n 2 * W.lam n * yN (W.full c) plain z n :=
      mul_nonneg (mul_nonneg (b.tlo_nonneg.trans ((W.full c).wide (h.split_mem n)).1) (ho.lam_nonneg n)) hY0.le
    have h3 := b.mreg.shares
    have h4 := b.mreg.ω_pos
    have h5 := l.capacity.1
    have h6 : capI (W.full c) plain z n = (W.prod.α - z n 2 * W.lam n) * yN (W.full c) plain z n
      + (rnN (W.full c) plain z n - iN (W.full c) plain z n)
      + (1 - W.P.δ) * kN (W.full c) plain z n := rfl
    have h7 : (W.prod.α + W.prod.γ) * yN (W.full c) plain z n ≤ 1 * yN (W.full c) plain z n :=
      mul_le_mul_of_nonneg_right (by linarith) hY0.le
    have h8 : (1 - W.P.δ) * kN (W.full c) plain z n ≤ kN (W.full c) plain z n := by nlinarith
    rw [h6]
    nlinarith [hK n]
  have hpos : ∀ t, 0 ≤ a i (at' t) / z (at' t) 0 := fun t => by
    refine div_nonneg ((hn _).saving i).1 ?_
    rw [← capital_next (W := W) (c := c) (z := z) (at' t) ()]
    exact (hn _).owned.1.le
  have hlim : Tendsto (fun t => means W c z a i (at' (t + 1))) atTop (𝓝 0) := by
    refine squeeze_zero (fun t => ?_) (fun t => ?_) (by simpa using hv.mul_const B)
    · rw [e]; exact mul_nonneg (hpos t) (hcap _).1
    · rw [e]; exact mul_le_mul_of_nonneg_left (hcap _).2 (hpos t)
  refine ⟨hlim, fun s => ?_⟩
  have h9 : Tendsto (fun t => s * means W c z a i (at' (t + 1))) atTop (𝓝 0) := by
    simpa using hlim.const_mul s
  filter_upwards [h9.eventually_lt_const (show (0 : ℝ) < 20 by norm_num)] with t ht id e p
  rw [profile_viable]
  exact not_le.2 ht

end Owner

/-- **One economy (PROVED).** A worker with no claims at the start and three owners. At
one scale the worker can wait and invest at every node. The less patient owner cannot,
from some date on, at any scale. -/
theorem power_witness : ∃ (c s : ℝ) (z : Plan (IHist Unit)) (a : Fin 4 → IHist Unit → ℝ),
    0 < s ∧ fourW.VoteEq c z a ∧ (∀ n, NodeLinks (fourW.full c) z a n) ∧
      (∀ n id e p, PopulationViable [profile s id e p (means fourW c z a 0 n)]) ∧
      (∀ s', ∀ᶠ t in atTop, ∀ id e p,
        ¬ PopulationViable [profile s' id e p (means fourW c z a 3 (at' (t + 1)))]) ∧
      ∀ n x, (Choices (means fourW c z a 1 (ich n x)) ⊆ Choices (means fourW c z a 2 (ich n x)) ↔
        a 1 n ≤ a 2 n) := by
  obtain ⟨m0, M, c, cT, ch, B⟩ := votes_consumption_floor.{0} fourD_base 0
  have h1 : 0 < m0 := B.1
  have h2 : 0 < cT := B.2.2.2.1.trans_le B.2.2.2.2.1
  obtain ⟨z, a, hv, h3, h4, hfull, hzB⟩ :=
    vote_equilibrium_in_band (W := fourW) fourD_base fourW_ok four_means B
  have hl' := fun n => CompleteLoopWitness.links_of_vote (W := fourW) fourD_base
    fourW_ok.lam_nonneg fourW_ok.lam_le hv h1 h2 h3 (fun n => (h4 n).1) hfull hzB n
  have hl := fun n => (hl' n).1
  have hK : ∀ n, m0 ≤ kN (fourW.full cT) plain z n := fun n => by
    unfold kN
    rcases (fourW.full cT).tr.par n with _ | p
    · exact B.2.1
    · exact (h3 p).1
  have hC : ∀ n, min cT (capTot fourD.P) ≤ cap (fourW.full cT) z n ∧
      cap (fourW.full cT) z n ≤ max ch (capTot fourD.P) := fun n => by
    unfold cap
    rcases (fourW.full cT).tr.par n with _ | p
    · exact ⟨min_le_right _ _, le_max_right _ _⟩
    · exact ⟨(min_le_left _ _).trans (h4 p).1, (h4 p).2.trans (le_max_left _ _)⟩
  have h5 : 0 < min cT (capTot fourD.P) := lt_min h2 (capTot_pos fourD_base.reg)
  have hy : 0 < yLow fourD (1 / 50) m0 (min cT (capTot fourD.P)) 0 :=
    mul_pos (by norm_num [fourD]) (mul_pos (sub_pos.mpr fourD_base.wage_ok)
      (fourD_base.mreg.Y_pos h5 h1))
  refine ⟨cT, 20 / yLow fourD (1 / 50) m0 (min cT (capTot fourD.P)) 0, z, a, by positivity, hv, hl,
    fun n => (workers_stay_in (W := fourW) fourD_base fourW_ok hv h1 h5 hl hK (fun n => (hC n).1)
      (by positivity) (div_mul_cancel₀ _ hy.ne').ge n).1,
    (drops_out_NEGATIVE (W := fourW) fourD_base fourW_ok (fun _ => rfl) hv hl
      (fun n => (hl' n).2) (fun n => (hC n).2) (i := 3) (j := 2) (by simp [fourW, fourD])
      (by simp [fourW, fourD]) rfl (by simp [fourW, fourD, fourP]; norm_num)).2,
    fun n x => more_claims_more_options (W := fourW) fourD_base hl (by simp [fourW, fourD]) n x⟩

end PowerFromCore

#print axioms PowerFromCore.claims_derived
#print axioms PowerFromCore.means_add_up
#print axioms PowerFromCore.loss_shared
#print axioms PowerFromCore.backed
#print axioms PowerFromCore.can_wait
#print axioms PowerFromCore.wait_iff
#print axioms PowerFromCore.waiting_test_NEGATIVE
#print axioms PowerFromCore.more_claims_more_options
#print axioms PowerFromCore.gap_passed_on
#print axioms PowerFromCore.power_filled
#print axioms PowerFromCore.workers_stay_in
#print axioms PowerFromCore.drops_out_NEGATIVE
#print axioms PowerFromCore.power_witness
