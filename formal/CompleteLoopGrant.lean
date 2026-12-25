/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopLongShareWorkers
import CompleteLoopOutcomes
import CompleteLoopVoteTreeJoin

/-!
# An equal grant out of claims' income, when people foresee it

A part `θ` of output is taken out of what claims earn and goes to every household alike, at
every date. Everybody knows it when they plan. Does this give people a lasting part of
ownership?

**How it is built.** What claims get of output and what work gets are two numbers of the
core's production. The economy with the grant is the core with `α - θ` for claims,
`ω + θ` for people, and for each household its part of that sum: `ω` times its labour and
an equal part of `θ` (`grantD`). So `complete_no_last_date` applies as it stands. Nothing
is added to output, and the goods balance names the same uses.

## PROVED

- `grant_no_last_date`: the complete loop with no last date and with the grant foreseen, for
  every levy rule within the limits. Households that never work have income now, so no
  condition on their patience is needed.
- `grant_income`: what each household is paid: its wage, an equal part of `θ` of output, less
  its part of the levy on both.
- `everybody_eats`: one floor above zero under the consumption of every household at every
  node, also of one with neither work nor claims at the start.
- `sold_at_par`: a grant paid in claims that may be sold at book value leaves each household
  the same choices as a grant paid in goods.
- `right_floor`: an equal right to `θ` of output that **can't be sold** gives everybody at least
  the part `θ / (α N)` of what claims earn out of output, at every node, before the levy.
- `lock_floor`: when each date's grant is claims that can't be sold for `T` dates, a household
  holds at least `g (1 - (1 - δ) ^ T) / δ`, for grants of at least `g` a date. This is
  accounting along one path.
- `grant_witness`: yearly numbers. The second household never works, owns half of all claims at
  the start and is less patient. The grant is 1% of output. It eats at every date, above
  one floor, and holds no claims at dates that never stop coming.

## NEGATIVE

- `grant_eaten_NEGATIVE`: a grant that may be sold gives ownership no floor. In a certain future,
  a household less patient than another of the same curvature holds no claims at dates that
  never stop coming, whatever the grant is and whatever the household started with. It
  eats the grant. So consumption has a floor and ownership has none.
- `no_lock_NEGATIVE`: with a lock of no dates the floor of `lock_floor` is zero.

## What this says

A grant puts a floor under what people use. It puts one under what they own only when the
thing granted can't be sold. `right_floor` and `grant_eaten_NEGATIVE` hold in the same
equilibrium: the goods and the plans are the same, and the right to sell is the difference.

## Limits

- The grant is out of claims' share of output, `θ < α - thi * lbar`. It lowers the return on saving,
  and people count that.
- The part of the levy that falls on wages falls on the grant too.
- `grant_eaten_NEGATIVE` needs a certain future, open financing and equal curvature. With real risk
  the less patient household may save against it: OPEN.
- For `lock_floor` no equilibrium is given. With a lock people carry claims that they did not
  choose, and capital is more than the claims they chose. That economy is OPEN.
- The grant is a given number here. Nobody votes on it.
-/

namespace CompleteLoopGrant

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk CompleteLoopRepairTree
  CompleteLoopRepairInfinite CompleteLoopVoteTreeHouse CompleteLoopVoteMarket CompleteLoopVoteTree
  CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange CompleteLoopVoteNode CompleteLoopVoteTreeCut
  CompleteLoopNodeRange CompleteLoopVoteTreeJoin CompleteLoopLongShare CompleteLoopLongShareWorkers
  CompleteLoopOneOutcome CompleteLoopWitness CrraGeneralSigma

universe u

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-! ## The economy with the grant -/

/-- Production in which claims get `θ` of output less and people get it. -/
def grantMkt (m : Mkt) (θ : ℝ) : Mkt := { m with α := m.α - θ, ω := m.ω + θ }

theorem grantMkt_reg {m : Mkt} (H : MktReg m) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < m.α) :
    MktReg (grantMkt m θ) :=
  { H with
    α_pos := by show 0 < m.α - θ; linarith
    ω_pos := by show 0 < m.ω + θ; linarith [H.ω_pos]
    shares := by show m.α - θ + m.γ + (m.ω + θ) ≤ 1; linarith [H.shares] }

/-- **The economy with an equal grant of `θ` of output**, out of what claims get. A household's
part of what people get is made of its labour and an equal part of the grant. -/
noncomputable def grantD (D : VData I κ J) (θ : ℝ) : VData I κ J :=
  { D with
    prod := grantMkt D.prod θ
    ℓ := fun j => (D.prod.ω * D.ℓ j + θ / (Fintype.card I : ℝ)) / (D.prod.ω + θ) }

section Grant

variable {D : VData I κ J} {lbar θ : ℝ}

theorem grant_part_pos [Nonempty I] (hω : 0 < D.prod.ω) (hℓ : ∀ j, 0 ≤ D.ℓ j) (hθ : 0 < θ) (j : I) :
    0 < (grantD D θ).ℓ j := by
  have h1 : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  exact div_pos (add_pos_of_nonneg_of_pos (mul_nonneg hω.le (hℓ j)) (div_pos hθ h1)) (by linarith)

/-- What the base asks of the economy without the grant, less the condition that each
household has means of its own. The grant is a means for everybody. -/
structure GrantBase (D : VData I κ J) (lbar θ : ℝ) : Prop extends Base D lbar where
  x0_nonneg : ∀ j, 0 ≤ D.x0 j
  x0_sum : ∑ j, D.x0 j = 1
  work_nonneg : ∀ j C K, 0 < C → 0 < K → 0 ≤ D.work j C K
  work_sum : ∀ C K, 0 < C → 0 < K →
    ∑ j, D.work j C K = (1 - D.prod.α - D.prod.γ - D.prod.ω) * D.prod.Y C K
  dc_nonneg : 0 ≤ D.dc
  dc_lt_one : D.dc < 1
  bc_pos : 0 < D.bc
  quota : 1 / 2 ≤ D.rule.quota
  weights_cont : ∀ j, Continuous fun x => D.rule.weights x j
  grant_pos : 0 < θ
  /-- claims keep something after the grant and the largest levy on them -/
  grant_ok : D.thi * lbar < D.prod.α - θ

/-- An economy of the core takes a grant. -/
theorem GrantBase.of_vote (b : VoteBase D lbar) (h0 : 0 < θ) (h1 : D.thi * lbar < D.prod.α - θ) :
    GrantBase D lbar θ :=
  { b with grant_pos := h0, grant_ok := h1 }

/-- **With the grant the economy meets the conditions of the core (PROVED).** -/
theorem grant_base [Nonempty I] (b : GrantBase D lbar θ) : VoteBase (grantD D θ) lbar := by
  have hω := b.mreg.ω_pos
  have hθ := b.grant_pos
  have hN : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hα : θ < D.prod.α := by
    linarith [b.grant_ok, mul_nonneg (b.tlo_nonneg.trans b.tlo_le) b.lbar_nonneg]
  have hp := fun j => grant_part_pos hω b.ℓ_nonneg hθ j
  exact
    { reg := b.reg
      mreg := grantMkt_reg b.mreg hθ.le hα
      top := ⟨b.top.full, b.top.zero, b.top.inf⟩
      β_lt_one := b.β_lt_one
      σ_gt_one := b.σ_gt_one
      ℓ_nonneg := fun j => (hp j).le
      ℓ_sum := by
        show ∑ j, (D.prod.ω * D.ℓ j + θ / (Fintype.card I : ℝ)) / (D.prod.ω + θ) = 1
        rw [← sum_div, sum_add_distrib, ← mul_sum, b.ℓ_sum, sum_const, card_univ, nsmul_eq_mul,
          mul_div_cancel₀ _ hN.ne', mul_one]
        exact div_self (by linarith)
      δ_pos := b.δ_pos
      δ_lt_one := b.δ_lt_one
      lbar_nonneg := b.lbar_nonneg
      tlo_nonneg := b.tlo_nonneg
      tlo_le := b.tlo_le
      thi_le_one := b.thi_le_one
      cap_ok := b.grant_ok
      wage_ok := by show (1 - D.tlo) * lbar < D.prod.ω + θ; linarith [b.wage_ok]
      x0_nonneg := b.x0_nonneg
      able := fun j => Or.inl (hp j)
      x0_sum := b.x0_sum
      work_nonneg := b.work_nonneg
      work_sum := fun C K hC hK => (b.work_sum C K hC hK).trans (by
        show _ = (1 - (D.prod.α - θ) - D.prod.γ - (D.prod.ω + θ)) * D.prod.Y C K; ring)
      dc_nonneg := b.dc_nonneg
      dc_lt_one := b.dc_lt_one
      bc_pos := b.bc_pos
      quota := b.quota
      weights_cont := b.weights_cont }

/-- **What each household is paid at a node (PROVED)**: its wage, an equal part of the grant, less
its part of the levy that falls on people's side. Claims get `α - θ` of output less their
part of the levy. -/
theorem grant_income {Nd : Type*} {V : VTree Nd I κ J} (hω : 0 < D.prod.ω + θ)
    (hV : V.toVData = grantD D θ) (z : Plan Nd) (n : Nd) (j : I) :
    (nums V plain z).2 j n = D.ℓ j * (D.prod.ω * yN V plain z n)
        + θ * yN V plain z n / (Fintype.card I : ℝ)
        - (grantD D θ).ℓ j * ((1 - z n 2) * V.lam n * yN V plain z n) ∧
      capI V plain z n = (D.prod.α - θ - z n 2 * V.lam n) * yN V plain z n
        + (rnN V plain z n - iN V plain z n) + (1 - D.P.δ) * kN V plain z n := by
  obtain ⟨D', tr, lam, kap, pr, cl⟩ := V
  obtain rfl : D' = _ := hV
  refine ⟨?_, rfl⟩
  set V : VTree Nd I κ J := ⟨grantD D θ, tr, lam, kap, pr, cl⟩
  show (grantD D θ).ℓ j * ((D.prod.ω + θ - (1 - z n 2) * lam n) * yN V plain z n) = _
  have h1 : (grantD D θ).ℓ j * (D.prod.ω + θ) = D.prod.ω * D.ℓ j + θ / (Fintype.card I : ℝ) :=
    div_mul_cancel₀ _ hω.ne'
  calc _ = (grantD D θ).ℓ j * (D.prod.ω + θ) * yN V plain z n
        - (grantD D θ).ℓ j * ((1 - z n 2) * lam n * yN V plain z n) := by ring
    _ = _ := by rw [h1]; ring

/-- **A grant in claims that may be sold is a grant in goods (PROVED).** A household has `m` in goods
and gets claims worth `g`. It sells what it likes of them, or buys more, at book value.
What it can use and carry is what it could with `m + g` in goods. -/
theorem sold_at_par (m g use carry : ℝ) :
    (∃ sold, use = m + sold ∧ carry = g - sold) ↔ use + carry = m + g :=
  ⟨fun ⟨s, h1, h2⟩ => by rw [h1, h2]; ring, fun h => ⟨use - m, by ring, by linarith⟩⟩

omit [DecidableEq I] in
/-- **A right that can't be sold gives a floor (PROVED).** At any node, let `xj` be a household's part of
all claims. Of the part `α` of output that claims earn, before the levy, `α - θ` goes to
claims and `θ` to everybody alike. Then the household gets at least the part `θ / (α N)`. -/
theorem right_floor [Nonempty I] {α y xj : ℝ} (hθ : 0 ≤ θ) (hα : θ < α) (hy : 0 < y) (hx : 0 ≤ xj) :
    θ / (α * Fintype.card I) ≤ (xj * ((α - θ) * y) + θ * y / Fintype.card I) / (α * y) := by
  have hN : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hα0 : 0 < α := hθ.trans_lt hα
  rw [le_div_iff₀ (mul_pos hα0 hy)]
  have h1 : θ / (α * Fintype.card I) * (α * y) = θ * y / Fintype.card I := by field_simp
  rw [h1]
  linarith [mul_nonneg hx (mul_pos (sub_pos.2 hα) hy).le]

end Grant

/-! ## The complete loop with the grant -/

section Loop

variable {St : Type u} {e : St → Disturbance} {x0 : InstitutionalState} {f : LevyRule St}
  {P : List St → St → ℝ} {D : VData I κ J} {u lbar θ : ℝ} {k : ℕ}

/-- **The complete loop with no last date and an equal grant that people foresee (PROVED).** The
conditions are those of the core, less the ones on means: a household may have neither
work nor claims at the start. Everybody consumes at least one floor above zero at every
node. -/
theorem grant_no_last_date [Fintype St] [DecidableEq St] [Nonempty St] [Nonempty I]
    (b : GrantBase D lbar θ) (hu : 0 ≤ u) (hx0 : InstitutionalViability x0)
    (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hlev : ∀ n : IHist St, (levyAt e x0 f (ihl n) : ℝ) * u ≤ lbar)
    (hrow : ∀ n, row (itree St) (fun n => switchAt e x0 f (ihl n)) n ≤ k) :
    ∃ (m0 M cT ch : ℝ) (z : Plan (IHist St)) (a : I → IHist St → ℝ), 0 < m0 ∧ 0 < cT ∧
      Complete e x0 f P (grantD D θ) u cT z a ∧ (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
      (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧
      ∀ j, ∃ fl > 0, ∀ n, fl ≤ cN ((onTree e x0 f P (grantD D θ) u).house cT)
        ((onTree e x0 f P (grantD D θ) u).r cT z) ((onTree e x0 f P (grantD D θ) u).y cT z) j (a j) n := by
  have hB := grant_base b
  have hp := fun j => grant_part_pos b.mreg.ω_pos b.ℓ_nonneg b.grant_pos j
  obtain ⟨m0, M, cT, ch, z, a, h1, h2, h3, h4, h5⟩ :=
    complete_no_last_date (e := e) (f := f) hB (fun j => Or.inl (hp j)) hu hx0 hP hP1 hlev hrow
  refine ⟨m0, M, cT, ch, z, a, h1, h2, h3, h4, h5, fun j => ?_⟩
  have hok : InfOK (onTree e x0 f P (grantD D θ) u) lbar k := onTree_ok hu hP hP1 hlev hrow
  obtain ⟨yl, hy0, hy⟩ := CompleteLoopAmendForever.income_floor hB hok h1 h2 h3.votes.split_mem
    (fun n => (h4 n).1) (fun n => (h5 n).1) j (hp j)
  have hr : ∀ n, 0 ≤ (onTree e x0 f P (grantD D θ) u).r cT z n := fun n => by
    have hl : NodeLinks ((onTree e x0 f P (grantD D θ) u).full cT) z a n := (h3.chain n).1
    have hK := hl.owned.1
    have hY : 0 < yN ((onTree e x0 f P (grantD D θ) u).full cT) plain z n := hB.mreg.Y_pos hl.room hK
    refine div_nonneg ?_ hK.le
    have h6 := mul_pos hl.covers.1 hY
    have h7 := hl.capacity.2.1
    have h8 := mul_nonneg (sub_nonneg.2 b.δ_lt_one.le) hK.le
    show 0 ≤ (_ - z n 2 * _) * yN _ plain z n + (rnN _ plain z n - iN _ plain z n)
      + (1 - D.P.δ) * kN _ plain z n
    linarith
  exact ⟨_, mul_pos hy0 (Real.rpow_pos_of_pos (sub_pos.2 (b.β_lt_one j)) _),
    fun n => CompleteLoopOutcomes.even_floor hB hok h3.votes hr hy0 hy n⟩

end Loop

/-! ## A grant that may be sold is eaten -/

section Line

variable {D : VData I κ J} {W : VInf Unit I κ J} {lbar θ c : ℝ} {k : ℕ} {z : Plan (IHist Unit)}
  {a : I → IHist Unit → ℝ}

/-- **NEGATIVE: an equal grant that may be sold gives ownership no floor.** A certain future with
open financing. Take any vote equilibrium of the economy with the grant, in a band above
zero. A household that is less patient than another of the same curvature holds none of
all claims at dates that never stop coming, whatever the grant, its labour and its first
claims are. -/
theorem grant_eaten_NEGATIVE [Nonempty I] (b : GrantBase D lbar θ) (hW : W.toVData = grantD D θ)
    (ho : InfOK W lbar k) (hk : ∀ n, W.kap n = 1) {m0 M : ℝ} (h : W.VoteEq c z a) (h1 : 0 < m0)
    (h2 : 0 < c) (h3 : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) (h4 : ∀ n, c ≤ z n 1)
    (hl : ∀ n, NodeLinks (W.full c) z a n) (hK : ∀ n, kN (W.full c) plain z n ≤ M)
    {i j : I} (hσ : D.σ i = D.σ j) (hβ : D.P.β i < D.P.β j) :
    ∃ᶠ t in atTop, a i (at' t) / z (at' t) 0 = 0 := by
  obtain ⟨D', lam, kap, pr⟩ := W
  obtain rfl : D' = _ := hW
  exact less_patient_worker (grant_base b) ho hk h h1 h2 h3 h4 hl hK
    (grant_part_pos b.mreg.ω_pos b.ℓ_nonneg b.grant_pos i) hσ hβ

/-! ## Grants that can't be sold for some dates -/

/-- What is still locked after date `t`: the grants of the last `T` dates, each worn. -/
noncomputable def locked (δ : ℝ) (g : ℕ → ℝ) (T t : ℕ) : ℝ := ∑ s ∈ range T, (1 - δ) ^ s * g (t - s)

/-- **The floor that a lock gives (PROVED).** Every grant is at least `g0`. Claims granted at a date
can't be sold for `T` dates, and they wear out at the rate `δ`. Then from date `T` on a
household holds at least `g0 (1 - (1 - δ) ^ T) / δ` in claims, and at least that over `M`
of all claims when capital is at most `M`. -/
theorem lock_floor {δ g0 M : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {g hold cap : ℕ → ℝ} {T : ℕ}
    (hg0 : 0 ≤ g0) (hg : ∀ t, g0 ≤ g t) (hhold : ∀ t, locked δ g T t ≤ hold t)
    (hc : ∀ t, 0 < cap t ∧ cap t ≤ M) (t : ℕ) :
    g0 * ((1 - (1 - δ) ^ T) / δ) ≤ hold t ∧ g0 * ((1 - (1 - δ) ^ T) / δ) / M ≤ hold t / cap t := by
  have hq : 0 ≤ 1 - δ := by linarith
  have h1 : ∑ s ∈ range T, (1 - δ) ^ s = (1 - (1 - δ) ^ T) / δ := by
    rw [geom_sum_eq (by linarith), ← neg_div_neg_eq]; congr 1 <;> ring
  have h2 : g0 * ((1 - (1 - δ) ^ T) / δ) ≤ locked δ g T t := by
    rw [← h1, mul_comm, sum_mul]
    exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hg _) (pow_nonneg hq s)
  have h3 : 0 ≤ g0 * ((1 - (1 - δ) ^ T) / δ) := by
    rw [← h1]; exact mul_nonneg hg0 (sum_nonneg fun s _ => pow_nonneg hq s)
  have h4 := h2.trans (hhold t)
  exact ⟨h4, div_le_div₀ (h3.trans h4) h4 (hc t).1 (hc t).2⟩

/-- **NEGATIVE: with no lock the floor is zero.** -/
theorem no_lock_NEGATIVE (δ g0 : ℝ) : g0 * ((1 - (1 - δ) ^ 0) / δ) = 0 := by simp

end Line

/-! ## Witness at yearly numbers -/

section Witness

/-- Two households with half of all claims each at the start. The second never works and is
less patient, `0.94` against `0.96`. -/
noncomputable def idleD : VData (Fin 2) (Fin 1) (Fin 1) := { pairW.toVData with ℓ := ![1, 0] }

theorem idleD_grant : GrantBase idleD (1 / 50) (1 / 100) :=
  { pairW_base with
    ℓ_nonneg := fun j => by fin_cases j <;> norm_num [idleD]
    ℓ_sum := by simp [idleD, Fin.sum_univ_two]
    grant_pos := by norm_num
    grant_ok := by
      show (1 : ℝ) * (1 / 50) < 33 / 100 - 1 / 100
      norm_num }

/-- The economy with a grant of 1% of output, a steady levy of 1%, and open financing. -/
noncomputable def idleW : VInf Unit (Fin 2) (Fin 1) (Fin 1) :=
  { grantD idleD (1 / 100) with lam := fun _ => 1 / 100, kap := fun _ => 1, pr := fun _ => 1 }

/-- **Witness (PROVED).** Yearly numbers. The second household never works, holds half of all claims at
the start and is less patient. It gets half of a grant of 1% of output. There is a vote
equilibrium with no last date. In it the household consumes at least one amount above zero at
every date, and it holds none of all claims at dates that never stop coming. -/
theorem grant_witness : ∃ (c fl : ℝ) (z : Plan (IHist Unit)) (a : Fin 2 → IHist Unit → ℝ),
    idleW.VoteEq c z a ∧ idleD.ℓ 1 = 0 ∧ idleD.x0 1 = 1 / 2 ∧ 0 < fl ∧ (∀ t, fl ≤ eat idleW c z a 1 t) ∧
      (∀ n, 0 < z n 0) ∧ ∃ᶠ t in atTop, a 1 (at' t) / z (at' t) 0 = 0 := by
  have b := grant_base idleD_grant
  have ho : InfOK idleW (1 / 50) 0 := line_ok rfl rfl rfl
  have hℓ : ∀ j, 0 < idleW.ℓ j := fun j =>
    grant_part_pos idleD_grant.mreg.ω_pos idleD_grant.ℓ_nonneg idleD_grant.grant_pos j
  obtain ⟨m0, M, c, ch, z, a, h1, h2, hv, h3, h4, hfull, hzB⟩ :=
    vote_equilibrium_no_last_date (W := idleW) b ho fun j => Or.inl (hℓ j)
  have hl := fun n => links_of_vote (W := idleW) b ho.lam_nonneg ho.lam_le hv h1 h2 h3
    (fun n => (h4 n).1) hfull hzB n
  obtain ⟨yl, hy0, hy⟩ := CompleteLoopAmendForever.income_floor (W := idleW) b ho h1 h2 hv.split_mem
    (fun n => (h3 n).1) (fun n => (h4 n).1) 1 (hℓ 1)
  have hr : ∀ n, 0 ≤ idleW.r c z n := fun n => by
    have hK := (hl n).1.owned.1
    have hY : 0 < yN (idleW.full c) plain z n := b.mreg.Y_pos (hl n).1.room hK
    refine div_nonneg ?_ hK.le
    have h6 := mul_pos (hl n).1.covers.1 hY
    have h7 := (hl n).1.capacity.2.1
    have h8 := mul_nonneg (sub_nonneg.2 idleD_grant.δ_lt_one.le) hK.le
    show 0 ≤ (_ - z n 2 * _) * yN _ plain z n + (rnN _ plain z n - iN _ plain z n)
      + (1 - idleD.P.δ) * kN _ plain z n
    linarith
  refine ⟨c, _, z, a, hv, rfl, rfl, mul_pos hy0 (Real.rpow_pos_of_pos
      (sub_pos.2 (idleD_grant.β_lt_one 1) : (0 : ℝ) < 1 - idleW.P.β 1) (1 / (idleW.σ 1 - 1))),
    fun t => CompleteLoopOutcomes.even_floor (W := idleW) b ho hv hr hy0 hy (at' t),
    fun n => h1.trans_le (h3 n).1, ?_⟩
  exact grant_eaten_NEGATIVE (W := idleW) idleD_grant rfl ho (fun _ => rfl) hv h1 h2 h3
    (fun n => (h4 n).1) (fun n => (hl n).1) (fun n => (hl n).2) (i := 1) (j := 0) rfl
    (by show pairP.β 1 < pairP.β 0; norm_num [pairP])

end Witness

end CompleteLoopGrant

#print axioms CompleteLoopGrant.grantMkt_reg
#print axioms CompleteLoopGrant.grant_part_pos
#print axioms CompleteLoopGrant.GrantBase.of_vote
#print axioms CompleteLoopGrant.grant_base
#print axioms CompleteLoopGrant.grant_income
#print axioms CompleteLoopGrant.sold_at_par
#print axioms CompleteLoopGrant.right_floor
#print axioms CompleteLoopGrant.grant_no_last_date
#print axioms CompleteLoopGrant.grant_eaten_NEGATIVE
#print axioms CompleteLoopGrant.lock_floor
#print axioms CompleteLoopGrant.no_lock_NEGATIVE
#print axioms CompleteLoopGrant.idleD_grant
#print axioms CompleteLoopGrant.grant_witness
