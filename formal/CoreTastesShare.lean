/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreMixesTastes
import CompleteLoopOneOutcome

/-!
# The spending parts worked out, when people are in proportion

`CoreMixesTastes.tastes_loop` joins unlike input mixes and unlike tastes in
one loop with no last date, but the spending parts `s j` are given there:
household `j` spends the part `s j` of what households eat in total, and
`s j * E = eats … j n` for each household is not shown. This file works the
parts out in the case where people are in proportion
(`CompleteLoopOneOutcome.InProportion`): same patience, same curvature, and
first claims share equal to labour share for each household. Then the part
is `s j = D.ℓ j`, known before the loop runs, so there is no circularity:
build the aggregate network from `D.ℓ`, run `tastes_loop`, and at every
node every household eats exactly the part `D.ℓ j` of all that is eaten
(`eats_share_of_inProportion`, from `CompleteLoopOneOutcome.alike_share`
for the claims brought in and `CompleteLoopLongShare.scaled_ratio` for the
claims carried out). Its basket then costs exactly what it eats, household
by household (`tastes_share_loop`), not only in total.

## PROVED

- `eats_share_of_inProportion`: in any plain vote equilibrium with no last
  date whose households are in proportion and whose work costs nothing,
  household `j` eats the part `W.ℓ j` of total eating at every node. The
  same part at every node: shocks, closures, levies and votes do not move
  it.
- `tastes_share_loop`: the `tastes_loop` theorem with no `s` given. The
  aggregate basket is built from `D.ℓ`; at every node each household eats
  `D.ℓ j * E`, its basket spending that amount at the node's prices costs
  exactly what it eats and is best for its tastes among baskets costing no
  more, and all the node conclusions of `tastes_loop` hold at `s := D.ℓ`:
  baskets are the `E / Y` part of final use, together cost `E`, the uses of
  output add up to `Y`, and the rest of final use is worth `Y - E`.
- `tastes_share_witness`: yearly numbers. Two households alike in patience
  and curvature, each with half the labour and half the first claims, tastes
  `![3/4, 1/4]` and `![1/4, 3/4]`, the two unlike sectors of
  `CoreSectors.twoN`. The loop holds, each household eats half of what is
  eaten at every node, and the first cut closes financing.

## NEGATIVE

- `spending_best_not_basket_best_NEGATIVE`: two dates, two goods, tastes
  `![3/4, 1/4]`, curvature two, patience `1/4`, prices `![1, 1]` then
  `![16, 16]`, spending at most `3` over the two dates. Spending `2` then
  `1` is best for the core's utility of spending alone. It is not best for
  the utility of the basket: spending `3/2` at each date, on the same
  budget, gives strictly more basket utility, because the household's own
  price index is sixteen times higher at the second date. This is why the
  plan in `tastes_share_loop` is not shown best for baskets.

## Limits

- PARTIAL. The part `s j = D.ℓ j` is worked out only in proportion. For
  general data `s` would have to solve `s j = eats j / E` where the network
  itself is built from `s`; no such fixed point is proved here, and eating
  shares then move from node to node. The conditions `hl`, `hc`, `hw` on
  the aggregate network built from `D.ℓ` remain hypotheses, not derived.
- The plan is best for CRRA utility of scalar spending, not for CRRA
  utility of the basket composite at moving prices. With unlike tastes each
  household has its own price index, that index moves differently for
  different households, and the same plan is then not in general best, as
  the NEGATIVE shows at exact numbers. Joining the composite to the one
  utility at moving prices is OPEN.
- New capital, investment and the levy are made of the same basket. The
  rest of final use is the `1 - E / Y` part of the same aggregate basket
  `aggθ θ D.ℓ`; there are no separate capital, investment or administration
  baskets. The value is exact (`Y - E`); the composition is assumed.
- Tastes are Cobb-Douglas with every part positive, and hours are fixed.
-/

namespace CoreTastesShare

open Finset
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk
  CompleteLoopRepairTree CompleteLoopRepairLedger CompleteLoopRepairInfinite CompleteLoopNodeRange
  CompleteLoopVoteTreeHouse CompleteLoopVoteMarket CompleteLoopVoteEconomy CompleteLoopVoteTree
  CompleteLoopVoteTreeRange CompleteLoopVoteTight CompleteLoopVoteNode CompleteLoopVoteTreeChain
  CompleteLoopVoteTreeCut CompleteLoopVoteTreeJoin CrraGeneralSigma CoreSectors CoreJointTuple
  CoreMixesTastes
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par)
open CompleteLoopOneOutcome (InProportion)

universe u

variable {G I : Type*} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]

/-! ## The eating share in proportion -/

section Share

variable {S : Type u} {κ J : Type*} [Fintype S] [Fintype κ] [Fintype J] [DecidableEq J]
  {W : VInf S I κ J} {lbar c : ℝ} {k : ℕ} {z : Plan (IHist S)} {a : I → IHist S → ℝ}

omit [DecidableEq J] in
/-- **Each household eats its labour part of all that is eaten (PROVED).**
Households in proportion — same patience, same curvature, first claims share
equal to labour share — in a plain vote equilibrium with no last date, work
costing nothing. At every node household `j` eats exactly the part `W.ℓ j`
of total eating. Claims brought in are that part of capital
(`CompleteLoopOneOutcome.alike_share`), claims carried out are that part of
capital carried out (`CompleteLoopLongShare.scaled_ratio` summed over
households), and wages are that part of the wage bill, so consumption is
that part of the total. -/
theorem eats_share_of_inProportion [W.Plain] (b : VoteBase W.toVData lbar)
    (ho : InfOK W lbar k) (hA : InProportion W.toVData) (h : W.VoteEq c z a)
    (hk : ∀ n, 0 < kN (W.full c) plain z n)
    (hwork : ∀ j n, (W.full c).work j (cap (W.full c) z n) (kN (W.full c) plain z n) = 0)
    (n : IHist S) (j : I) :
    eats (W.full c) z a j n = W.ℓ j * ∑ i, eats (W.full c) z a i n := by
  have hℓ : ∀ i, 0 < W.ℓ i := fun i =>
    (b.able i).elim id fun hh => by rwa [hA.own i] at hh
  have hain : ∀ i, ain (frame (W.full c) fun j => crraUtility (W.σ j)) i (a i) n
      = W.ℓ i * kN (W.full c) plain z n := fun i =>
    CompleteLoopOneOutcome.alike_share b ho hA h n i
  have ha : ∀ i, a i n = W.ℓ i * z n 0 := by
    intro i
    have hs : ∀ m, a m n = (W.ℓ m / W.ℓ i) * a i n := fun m =>
      CompleteLoopLongShare.scaled_ratio b ho h (div_pos (hℓ m) (hℓ i))
        (div_mul_cancel₀ _ (hℓ i).ne').symm
        (by rw [hA.own m, hA.own i]; exact (div_mul_cancel₀ _ (hℓ i).ne').symm)
        (hA.β m i) (hA.σ m i) n
    have hclear := h.clear n
    rw [sum_congr rfl fun m _ => hs m, ← sum_mul, ← sum_div, b.ℓ_sum] at hclear
    rw [hclear]
    field_simp [(hℓ i).ne']
  have hcons : ∀ i, eats (W.full c) z a i n
      = W.ℓ i * (capI (W.full c) plain z n + wgN (W.full c) plain z n - z n 0) := by
    intro i
    have hlab : (W.full c).lab i n = W.ℓ i := by
      show W.lab i n = W.ℓ i
      rw [VInf.Plain.lab]
    have hcap : capI (W.full c) plain z n / kN (W.full c) plain z n
        * (W.ℓ i * kN (W.full c) plain z n)
        = W.ℓ i * capI (W.full c) plain z n := by
      field_simp [(hk n).ne']
    unfold eats
    rw [hwork i n, add_zero]
    show capI (W.full c) plain z n / kN (W.full c) plain z n
        * ain (frame (W.full c) fun j => crraUtility (W.σ j)) i (a i) n
      + (W.full c).lab i n * wgN (W.full c) plain z n - a i n = _
    rw [hain i, ha i, hlab, hcap]
    ring
  rw [hcons j, sum_congr rfl fun i _ => hcons i, ← sum_mul, b.ℓ_sum, one_mul]

end Share

/-! ## The loop with no spending parts given -/

section Loop

variable {S : Type u} {κ J : Type*} [Fintype κ] [Fintype J] [DecidableEq J]

/-- **Unlike mixes and unlike tastes, spending parts worked out (PROVED).**
Households in proportion, unlike tastes `θ j g`, unlike input mixes. No
spending parts are given: the aggregate basket is built from the labour
parts `D.ℓ`, and at every node each household eats exactly `D.ℓ j` of all
that is eaten, so its basket costs exactly what it eats. All the node
conclusions of `CoreMixesTastes.tastes_loop` hold at `s := D.ℓ`. -/
theorem tastes_share_loop [Nonempty G] [DecidableEq S] [Nonempty S] [Nonempty I] [Fintype S]
    {N : Net G} (r : NetReg N) {θ : I → G → ℝ}
    (hθ : ∀ j g, 0 < θ j g) (hθ1 : ∀ j, ∑ g, θ j g = 1)
    {D : VData I κ J} (hA : InProportion D)
    (hl : ∀ g, 0 < lam (netTastes N θ D.ℓ) g)
    {e : S → Disturbance} {x0 : InstitutionalState} {f : LevyRule S}
    {P : List S → S → ℝ} {u lbar : ℝ} {k : ℕ}
    (b : VoteBase D lbar) (hc : D.thi * lbar < sα (netTastes N θ D.ℓ))
    (hw : (1 - D.tlo) * lbar < sω (netTastes N θ D.ℓ)) (hu : 0 ≤ u)
    (hx0 : InstitutionalViability x0) (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hlev : ∀ n : IHist S, (levyAt e x0 f (ihl n) : ℝ) * u ≤ lbar)
    (hrow : ∀ n, row (itree S) (fun n => switchAt e x0 f (ihl n)) n ≤ k) :
    ∃ (m0 M cT ch : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ), 0 < m0 ∧ 0 < cT ∧
      SectorLoop (netTastes N θ D.ℓ) e x0 f P D u cT z a ∧
      (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧
      ∀ n, let V := voteOn (itree S) ihl e x0 f P (netD (netTastes N θ D.ℓ) D) u fun _ => cT
        let E := ∑ j, eats V z a j n
        (∀ j, eats V z a j n = D.ℓ j * E) ∧
        (∀ j, ∑ g, pr' (netTastes N θ D.ℓ) V z n g
            * basketAt θ (pr' (netTastes N θ D.ℓ) V z n) j (D.ℓ j * E) g
          = eats V z a j n) ∧
        (∀ j (x : G → ℝ), (∀ g, 0 ≤ x g) →
          ∑ g, pr' (netTastes N θ D.ℓ) V z n g * x g ≤ D.ℓ j * E →
          CoreGoods.comp (θ j) x
            ≤ CoreGoods.comp (θ j)
              (basketAt θ (pr' (netTastes N θ D.ℓ) V z n) j (D.ℓ j * E))) ∧
        (∀ g, ∑ j, basketAt θ (pr' (netTastes N θ D.ℓ) V z n) j (D.ℓ j * E) g
          = (E / yN V plain z n)
            * toFinal (netTastes N θ D.ℓ) (kN V plain z n) V.P.Lbar (used V z n) g) ∧
        (∑ j, ∑ g, pr' (netTastes N θ D.ℓ) V z n g
            * basketAt θ (pr' (netTastes N θ D.ℓ) V z n) j (D.ℓ j * E) g = E) ∧
        (E + (∑ g, newCap (netTastes N θ D.ℓ) V z n g) + iN V plain z n
            + V.lam n * yN V plain z n + V.prod.uc * used V z n = yN V plain z n) ∧
        ∑ g, pr' (netTastes N θ D.ℓ) V z n g
            * (toFinal (netTastes N θ D.ℓ) (kN V plain z n) V.P.Lbar (used V z n) g
              - ∑ j, basketAt θ (pr' (netTastes N θ D.ℓ) V z n) j (D.ℓ j * E) g)
          = yN V plain z n - E := by
  have hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1 := fun j =>
    Or.inl ((b.able j).elim id fun hh => by rwa [hA.own j] at hh)
  obtain ⟨m0, M, cT, ch, z, a, h1, h2, h3, h4, h5, hnode⟩ :=
    tastes_loop r hθ hθ1 b.ℓ_nonneg b.ℓ_sum hl b hc hw hj hu hx0 hP hP1 hlev hrow
  refine ⟨m0, M, cT, ch, z, a, h1, h2, h3, h4, h5, fun n => ?_⟩
  have r' := netTastes_reg r (fun j g => (hθ j g).le) hθ1 b.ℓ_nonneg b.ℓ_sum
  have hb := net_base r' hl b hc hw
  have hshare : ∀ j, eats (voteOn (itree S) ihl e x0 f P (netD (netTastes N θ D.ℓ) D) u
        fun _ => cT) z a j n
      = D.ℓ j * ∑ i, eats (voteOn (itree S) ihl e x0 f P (netD (netTastes N θ D.ℓ) D) u
        fun _ => cT) z a i n := fun j =>
    eats_share_of_inProportion (W := onTree e x0 f P (netD (netTastes N θ D.ℓ) D) u)
      hb (onTree_ok hu hP hP1 hlev hrow) ⟨hA.β, hA.σ, hA.own⟩ h3.loop.votes
      (fun m => (h3.loop.chain m).1.owned.1) (fun _ _ => rfl) n j
  have hY : 0 < yN (voteOn (itree S) ihl e x0 f P (netD (netTastes N θ D.ℓ) D) u fun _ => cT)
      plain z n :=
    hb.mreg.Y_pos (h3.loop.chain n).1.room (h3.loop.chain n).1.owned.1
  have hp : ∀ g, 0 < pr' (netTastes N θ D.ℓ)
      (voteOn (itree S) ihl e x0 f P (netD (netTastes N θ D.ℓ) D) u fun _ => cT) z n g :=
    fun g => div_pos (mul_pos (hl g) hY) (gross_pos _ _ _ _ g)
  exact ⟨hshare, fun j => basket_cost_of_eats (fun g => (hp g).ne') (hθ1 j) (hshare j),
    hnode n⟩

end Loop

/-! ## NEGATIVE: the spending plan is not best for baskets -/

/-- The composite of a basket bought at one price for every good is the
spending, scaled by the household's own index `∏ g, θ g ^ θ g`. -/
theorem comp_basketAt_const {θ : Fin 2 → ℝ} (hθ : ∀ g, 0 ≤ θ g)
    (hθ1 : ∑ g, θ g = 1) {c e : ℝ} (hc : 0 < c) (he : 0 < e) :
    CoreGoods.comp θ (basketAt (fun _ => θ) (fun _ => c) 0 e)
      = (∏ g, θ g ^ θ g) * (e / c) := by
  have hterm : ∀ g ∈ univ, (θ g * e / c) ^ θ g
      = θ g ^ θ g * (e / c) ^ θ g := fun g _ => by
    rw [show θ g * e / c = θ g * (e / c) by ring,
      Real.mul_rpow (hθ g) (div_pos he hc).le]
  unfold CoreGoods.comp basketAt
  rw [prod_congr rfl hterm, prod_mul_distrib,
    ← Real.rpow_sum_of_pos (div_pos he hc) (fun g => θ g), hθ1, Real.rpow_one]

/-- **NEGATIVE: best for spending alone is not best for the basket
(PROVED).** Two dates, two goods, tastes `![3/4, 1/4]`, curvature two,
patience `1/4`, prices `![1, 1]` at the first date and `![16, 16]` at the
second, at most `3` to spend over the two dates. Spending `2` then `1` is
best for the core's utility of spending. Spending `3/2` at each date is on
the same budget and gives strictly more utility of the basket composite,
because the household's own price index moves. So a plan shown best for
spending is not shown best for baskets at moving prices. -/
theorem spending_best_not_basket_best_NEGATIVE :
    (∀ e0 e1 : ℝ, 0 < e0 → 0 < e1 → e0 + e1 ≤ 3 →
      crraUtility 2 e0 + (1 / 4) * crraUtility 2 e1
        ≤ crraUtility 2 2 + (1 / 4) * crraUtility 2 1)
    ∧ crraUtility 2 (CoreGoods.comp ![3 / 4, 1 / 4]
          (basketAt (fun _ => ![3 / 4, 1 / 4]) ![1, 1] 0 (3 / 2)))
        + (1 / 4) * crraUtility 2 (CoreGoods.comp ![3 / 4, 1 / 4]
          (basketAt (fun _ => ![3 / 4, 1 / 4]) ![16, 16] 0 (3 / 2)))
      > crraUtility 2 (CoreGoods.comp ![3 / 4, 1 / 4]
          (basketAt (fun _ => ![3 / 4, 1 / 4]) ![1, 1] 0 2))
        + (1 / 4) * crraUtility 2 (CoreGoods.comp ![3 / 4, 1 / 4]
          (basketAt (fun _ => ![3 / 4, 1 / 4]) ![16, 16] 0 1)) := by
  have hu : ∀ x : ℝ, x ≠ 0 → crraUtility 2 x = 1 - 1 / x := fun x hx => by
    unfold crraUtility
    rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
    field_simp
    ring
  constructor
  · intro e0 e1 he0 he1 hsum
    rw [hu e0 he0.ne', hu e1 he1.ne', hu 2 (by norm_num), hu 1 (by norm_num)]
    have h1 : (4 - e0) / 4 ≤ 1 / e0 := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) he0]
      nlinarith [sq_nonneg (e0 - 2)]
    have h2 : (2 - e1) / 4 ≤ 1 / (4 * e1) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) (by positivity : (0 : ℝ) < 4 * e1)]
      nlinarith [sq_nonneg (e1 - 1)]
    have h3 : (1 : ℝ) / (4 * e1) = (1 / 4) * (1 / e1) := by ring
    linarith
  · have hθ : ∀ g, (0 : ℝ) ≤ ![3 / 4, 1 / 4] g := fun g => by
      fin_cases g <;> norm_num
    have hθ1 : ∑ g, (![3 / 4, 1 / 4] : Fin 2 → ℝ) g = 1 := by
      norm_num [Fin.sum_univ_two]
    set w : ℝ := ∏ g, (![3 / 4, 1 / 4] : Fin 2 → ℝ) g ^ ((![3 / 4, 1 / 4] : Fin 2 → ℝ) g) with hw
    have hθpos : ∀ g, (0 : ℝ) < ![3 / 4, 1 / 4] g := fun g => by
      fin_cases g <;> norm_num
    have hwpos : 0 < w := by
      rw [hw]
      exact prod_pos fun g _ => Real.rpow_pos_of_pos (hθpos g) (![3 / 4, 1 / 4] g)
    have hcomp : ∀ c e : ℝ, 0 < c → 0 < e →
        CoreGoods.comp ![3 / 4, 1 / 4]
            (basketAt (fun _ => ![3 / 4, 1 / 4]) (fun _ => c) 0 e)
          = w * (e / c) := fun c e hc he => by
      rw [hw]
      exact comp_basketAt_const hθ hθ1 hc he
    have e1 : (![1, 1] : Fin 2 → ℝ) = fun _ => 1 := by
      funext g; fin_cases g <;> norm_num
    have e16 : (![16, 16] : Fin 2 → ℝ) = fun _ => 16 := by
      funext g; fin_cases g <;> norm_num
    rw [e1, e16, hcomp 1 (3 / 2) one_pos (by norm_num),
      hcomp 16 (3 / 2) (by norm_num) (by norm_num),
      hcomp 1 2 one_pos (by norm_num),
      hcomp 16 1 (by norm_num) one_pos,
      hu _ (by positivity), hu _ (by positivity),
      hu _ (by positivity), hu _ (by positivity)]
    have hw' : w ≠ 0 := hwpos.ne'
    field_simp
    nlinarith [hwpos]

/-! ## Witness -/

section Witness

open CompleteLoopTreeRangeWitness CompleteLoopVoteTreeWitness

/-- The yearly economy with both households alike: patience `24/25` each,
half the labour and half the first claims each. -/
noncomputable def propD : VData (Fin 2) (Fin 1) (Fin 1) :=
  { yearD with P := { scarceP with β := fun _ => 24 / 25 }, x0 := ![1 / 2, 1 / 2] }

theorem propD_inProportion : InProportion propD :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun j => by
    fin_cases j <;> norm_num [propD, yearD]⟩

theorem propD_base : VoteBase propD (1 / 50) :=
  { yearD_base with
    reg := { scarceP_regular with β_pos := fun _ => by norm_num [propD] }
    β_lt_one := fun _ => by norm_num [propD]
    x0_nonneg := fun j => by fin_cases j <;> norm_num [propD]
    x0_sum := by norm_num [propD, Fin.sum_univ_two]
    able := fun _ => Or.inl (by norm_num [propD, yearD]) }

theorem propD_ℓ : propD.ℓ = spendW := by
  funext j
  fin_cases j <;> norm_num [propD, yearD, spendW]

/-- **Witness (PROVED).** Yearly numbers: the two unlike sectors of
`CoreSectors.twoN`, two households with tastes `![3/4, 1/4]` and
`![1/4, 3/4]`, alike in patience and curvature, each with half the labour
and half the first claims. No spending parts are given. The loop holds,
each household eats half of what is eaten at every node and its basket
costs what it eats, and the first cut closes financing. -/
theorem tastes_share_witness :
    ∃ (m0 M cT ch : ℝ) (z : Plan (IHist Bool)) (a : Fin 2 → IHist Bool → ℝ),
      0 < m0 ∧ 0 < cT ∧
      SectorLoop (netTastes twoN tastesW propD.ℓ) shock canonicalInstitutionalState
        (tightRule canonicalInstitutionalState) cutP propD (1 / 10000) cT z a ∧
      (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧
      (∀ n j, eats (voteOn (itree Bool) ihl shock canonicalInstitutionalState
          (tightRule canonicalInstitutionalState) cutP
          (netD (netTastes twoN tastesW propD.ℓ) propD) (1 / 10000) fun _ => cT) z a j n
        = (1 / 2) * ∑ i, eats (voteOn (itree Bool) ihl shock canonicalInstitutionalState
          (tightRule canonicalInstitutionalState) cutP
          (netD (netTastes twoN tastesW propD.ℓ) propD) (1 / 10000) fun _ => cT) z a i n) ∧
      ¬ FinancingOpen (stateAt shock canonicalInstitutionalState
        (tightRule canonicalInstitutionalState) [true]) := by
  obtain ⟨m0, M, cT, ch, z, a, h1, h2, h3, h4, h5, hnode⟩ := tastes_share_loop (S := Bool)
    (D := propD) (e := shock) (x0 := canonicalInstitutionalState)
    (f := tightRule canonicalInstitutionalState) (P := cutP) (u := 1 / 10000)
    twoN_reg tastesW_pos tastesW_sum propD_inProportion
    (by rw [propD_ℓ]; exact lamW_pos) propD_base
    (by rw [propD_ℓ, sαW]; norm_num [propD, yearD])
    (by rw [propD_ℓ, sωW]; norm_num [propD, yearD])
    (by norm_num) canonical_institutional_viability
    (fun _ s => by cases s <;> norm_num [cutP]) (fun _ => by norm_num [cutP])
    (fun n => by
      have h1 : levyAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState)
          (ihl n) ≤ 200 := by
        show (if _ then 2 * 100 else 100) ≤ 200
        split_ifs <;> norm_num
      have h2 : (levyAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState)
          (ihl n) : ℝ) ≤ 200 := by exact_mod_cast h1
      linarith)
    (raise_row_inf (P := cutP) (e := shock) (x0 := canonicalInstitutionalState)
      (fun _ s => by cases s <;> norm_num [cutP]) canonical_institutional_viability
      fun h s _ hc => ((tight_stock canonical_institutional_viability canonical_tight.1
        (fun s => by cases s <;> decide) h).2.2.2 s).2 hc)
  refine ⟨m0, M, cT, ch, z, a, h1, h2, h3, h4, h5, fun n j => ?_, first_cut_inf⟩
  have := (hnode n).1 j
  fin_cases j <;> simpa [propD, yearD] using this

end Witness

end CoreTastesShare

#print axioms CoreTastesShare.eats_share_of_inProportion
#print axioms CoreTastesShare.tastes_share_loop
#print axioms CoreTastesShare.spending_best_not_basket_best_NEGATIVE
#print axioms CoreTastesShare.tastes_share_witness
