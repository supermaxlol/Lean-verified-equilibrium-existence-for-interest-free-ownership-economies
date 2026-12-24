/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopJoins
import CRRAOwnershipLimit

/-!
# B2's last step: each date's claim market as a two-date exchange

**Status: PROVED.**

`CompleteLoopJoins.b2_claim_price` shows book value is the only claim
price at which issuing claims is optimal. This file reads each date's
market for existing claims as an instance of the two-date existence
result E1 (`OwnershipLimit.nonnegative_initial_ownership_equilibrium`,
Stages 575-586): owners hold their claims, consume their current
goods, and value next-date receipts with log utility at the weight of
their own continuation value, `β/(1-β)`, and the claim pays `g`.

- `date_market_exists` (**PROVED**): at every date of the complete core
  the owners' claim market, read this way, has an E1 equilibrium.
- `one_owner_price` (**PROVED**): with one owner, every E1 equilibrium
  has claim price `g β W/(ι + g β W)`, where `ι > 0` is the next-date
  income floor that E1 requires (`Data.income_pos`).
- `price_tendsto_book_value` (**PROVED**): as the floor goes to zero the
  E1 price goes to book value `1`, the complete core's price.
- `exchange_not_book_value_NEGATIVE`: at every positive floor the E1
  price is strictly below `1`. E1 never returns book value exactly; what
  blocks it is E1's positive next-date income. The complete core's owner
  has no income at the next date beyond the claims, and there book
  value is set by the issuer (`b2_claim_price`), not by exchange.
- `book_value_exact` (**PROVED**): the exact case, at the boundary that
  E1 excludes. With no outside income each owner's two-date optimum is
  `(1-β)Y` now and `βY/q` claims (`owner_optimum`, from Stage 258's
  `log_split`). The date market, each owner holding the complete core's
  allocation, clears at book value and at no other price, and there every
  owner's optimum is the complete core's own plan.
-/

namespace CompleteLoopClaims

open Filter Topology Finset OwnershipCRRA OwnershipPositive OwnershipMarginal

/-- The two-date data for an owner with patience `β`, claim payoff `g`
and next-date income floor `ι`. -/
noncomputable def ownerData (β g ι : ℝ) (hβ : 0 < β) (hβ1 : β < 1) (hg : 0 < g) (hι : 0 < ι) :
    Data Unit Unit where
  delta := 1
  gamma := 1
  eta := fun _ => 1
  income := fun _ => ι
  weight := fun _ => β / (1 - β)
  payoff := fun _ _ => g
  delta_pos := one_pos
  gamma_pos := one_pos
  eta_pos := fun _ => one_pos
  income_pos := fun _ => hι
  weight_pos := fun _ => div_pos hβ (by linarith)
  payoff_nonneg := fun _ _ => hg.le
  payoff_injective := by
    intro a b h
    funext j
    have := congrFun h ()
    simp only [Finset.univ_unique, Finset.sum_singleton] at this
    cases j
    exact mul_left_cancel₀ hg.ne' this

/-- **The date market exists (PROVED).** Any finite set of owners with
patience in `(0,1)`, positive wealth, payoff `g > 0` and floor `ι > 0`,
each consuming `(1-β_i) W_i` and holding `β_i W_i` claims, has an E1
equilibrium of the claim market. -/
theorem date_market_exists {H : Type*} [Fintype H] [Nonempty H] (β W : H → ℝ) (g ι : ℝ)
    (hβ : ∀ i, 0 < β i) (hβ1 : ∀ i, β i < 1) (hW : ∀ i, 0 < W i) (hg : 0 < g) (hι : 0 < ι) :
    ∃ q : Unit → ℝ, ∃ c : H → ℝ, ∃ a : H → Unit → ℝ,
      IsEquilibrium (fun i => ownerData (β i) g ι (hβ i) (hβ1 i) hg hι)
        (fun i => (1 - β i) * W i) (fun i _ => β i * W i) (fun _ => ∑ i, β i * W i) q c a :=
  OwnershipLimit.nonnegative_initial_ownership_equilibrium _ _ _ _
    (fun i => mul_pos (by linarith [hβ1 i]) (hW i)) (fun i _ => (mul_pos (hβ i) (hW i)).le)
    (fun _ => Finset.sum_pos (fun i _ => mul_pos (hβ i) (hW i)) Finset.univ_nonempty)
    (fun _ => rfl)

/-- **The one-owner price (PROVED).** Every E1 equilibrium of one owner's
market has price `g β W/(ι + g β W)`. -/
theorem one_owner_price {β g ι W : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hg : 0 < g) (hι : 0 < ι)
    (hW : 0 < W) {q : Unit → ℝ} {c : Unit → ℝ} {a : Unit → Unit → ℝ}
    (hE : IsEquilibrium (fun _ => ownerData β g ι hβ hβ1 hg hι) (fun _ => (1 - β) * W)
      (fun _ _ => β * W) (fun _ => β * W) q c a) :
    q () = g * β * W / (ι + g * β * W) := by
  have hc : c () = (1 - β) * W := by
    simpa [Finset.univ_unique, Finset.sum_singleton] using hE.consumption_clears
  have ha : a () () = β * W := by
    simpa [Finset.univ_unique, Finset.sum_singleton] using hE.ownership_clears ()
  have hcorner := (hE.corner_conditions () ()).2
  have h1β : 0 < 1 - β := by linarith
  have hcpos : 0 < (1 - β) * W := mul_pos h1β hW
  have hapos : 0 < β * W := mul_pos hβ hW
  have hden : 0 < ι + g * (β * W) := by nlinarith
  rw [ha] at hcorner
  have heq : q () * (c ()) ^ (-(1 : ℝ)) = marginal (ownerData β g ι hβ hβ1 hg hι) (a ()) () := by
    have := (mul_eq_zero.mp hcorner).resolve_left hapos.ne'
    simpa [ownerData] using (sub_eq_zero.mp this)
  simp only [marginal, consumption, ownerData, Finset.univ_unique, Finset.sum_singleton, ha,
    hc] at heq
  rw [Real.rpow_neg_one, Real.rpow_neg_one] at heq
  field_simp at heq
  rw [show g * β * W = g * (β * W) by ring]
  field_simp
  nlinarith [heq]

/-- The E1 price at floor `ι`. -/
noncomputable def e1Price (β g W ι : ℝ) : ℝ := g * β * W / (ι + g * β * W)

/-- **The E1 price goes to book value as the floor vanishes (PROVED).** -/
theorem price_tendsto_book_value {β g W : ℝ} (hβ : 0 < β) (hg : 0 < g) (hW : 0 < W) :
    Tendsto (e1Price β g W) (𝓝[>] 0) (𝓝 1) := by
  have hx : 0 < g * β * W := mul_pos (mul_pos hg hβ) hW
  have hc : ContinuousAt (fun ι : ℝ => g * β * W / (ι + g * β * W)) 0 :=
    continuousAt_const.div (continuousAt_id.add continuousAt_const) (by simpa using hx.ne')
  have : (fun ι : ℝ => g * β * W / (ι + g * β * W)) 0 = 1 := by simp [hx.ne']
  rw [← this]
  exact hc.tendsto.mono_left nhdsWithin_le_nhds

/-- **NEGATIVE: E1 never returns book value.** At every positive floor
the E1 price of one owner's market is strictly below `1`. -/
theorem exchange_not_book_value_NEGATIVE {β g ι W : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hg : 0 < g)
    (hι : 0 < ι) (hW : 0 < W) {q : Unit → ℝ} {c : Unit → ℝ} {a : Unit → Unit → ℝ}
    (hE : IsEquilibrium (fun _ => ownerData β g ι hβ hβ1 hg hι) (fun _ => (1 - β) * W)
      (fun _ _ => β * W) (fun _ => β * W) q c a) :
    q () < 1 := by
  rw [one_owner_price hβ hβ1 hg hι hW hE]
  have hx : 0 < g * β * W := mul_pos (mul_pos hg hβ) hW
  rw [div_lt_one (by linarith)]
  linarith

/-- **Witness on the complete core.** On `shrinkPar` at date zero, owner
zero (patience `1/4`, wealth `g x0 K0 = 5000`) with floor `ι = 1` has an
E1 market equilibrium, and its price is `1250/1251`. -/
theorem claims_witness :
    ∃ q : Unit → ℝ, ∃ c : Unit → ℝ, ∃ a : Unit → Unit → ℝ,
      IsEquilibrium (fun _ => ownerData (1 / 4) 1 1 (by norm_num) (by norm_num) one_pos one_pos)
        (fun _ => (1 - 1 / 4) * 5000) (fun _ _ => 1 / 4 * 5000) (fun _ => 1 / 4 * 5000) q c a ∧
      q () = 1250 / 1251 := by
  obtain ⟨q, c, a, hE⟩ := date_market_exists (H := Unit) (fun _ => (1 / 4 : ℝ)) (fun _ => 5000)
    1 1 (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) one_pos one_pos
  have hE' : IsEquilibrium (fun _ => ownerData (1 / 4) 1 1 (by norm_num) (by norm_num) one_pos
      one_pos) (fun _ => (1 - 1 / 4) * 5000) (fun _ _ => 1 / 4 * 5000) (fun _ => 1 / 4 * 5000)
      q c a := by
    simpa [Finset.univ_unique, Finset.sum_singleton] using hE
  refine ⟨q, c, a, hE', ?_⟩
  rw [one_owner_price (by norm_num) (by norm_num) one_pos one_pos (by norm_num) hE']
  norm_num

/-! ## The exact case: no outside income -/

/-- An owner's two-date value: log consumption now plus the log value of
next-date receipts `g a` at the continuation weight `β/(1-β)`, with no
outside income. -/
noncomputable def twoValue (β g c a : ℝ) : ℝ := Real.log c + β / (1 - β) * Real.log (g * a)

/-- **The owner's two-date optimum (PROVED).** At claim price `q > 0` and
budget `Y`, consuming `(1-β) Y` and holding `β Y/q` claims beats every
affordable plan. -/
theorem owner_optimum {β g q Y : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hg : 0 < g) (hq : 0 < q)
    (hY : 0 < Y) {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (hbud : c + q * a ≤ Y) :
    twoValue β g c a ≤ twoValue β g ((1 - β) * Y) (β * Y / q) := by
  have hB : 0 < β / (1 - β) := div_pos hβ (by linarith)
  have hcY : c < Y := by nlinarith
  have haY : a ≤ (Y - c) / q := by rw [le_div_iff₀ hq]; linarith
  have hYc : 0 < Y - c := by linarith
  have hlog : Real.log (g * a) ≤ Real.log (g * ((Y - c) / q)) :=
    Real.log_le_log (mul_pos hg ha) (mul_le_mul_of_nonneg_left haY hg.le)
  have hsplit := BellmanContraction.log_split β c Y hβ hβ1 hc hcY
  have e1 : Real.log (g * ((Y - c) / q)) = Real.log (Y - c) + Real.log (g / q) := by
    rw [show g * ((Y - c) / q) = (Y - c) * (g / q) by ring,
      Real.log_mul hYc.ne' (div_pos hg hq).ne']
  have e2 : Real.log (g * (β * Y / q)) = Real.log (β * Y) + Real.log (g / q) := by
    rw [show g * (β * Y / q) = (β * Y) * (g / q) by ring,
      Real.log_mul (mul_pos hβ hY).ne' (div_pos hg hq).ne']
  unfold twoValue
  rw [e2]
  calc Real.log c + β / (1 - β) * Real.log (g * a)
      ≤ Real.log c + β / (1 - β) * Real.log (g * ((Y - c) / q)) := by nlinarith
    _ = (Real.log c + β / (1 - β) * Real.log (Y - c)) + β / (1 - β) * Real.log (g / q) := by
        rw [e1]; ring
    _ ≤ (Real.log ((1 - β) * Y) + β / (1 - β) * Real.log (β * Y))
          + β / (1 - β) * Real.log (g / q) := by linarith
    _ = _ := by ring

/-- Owner `i`'s claim demand at price `q`, holding the complete core's
allocation: consumption goods `(1-β_i) W_i` and claims `β_i W_i`. -/
noncomputable def demand {H : Type*} (β W : H → ℝ) (q : ℝ) (i : H) : ℝ :=
  β i * ((1 - β i) * W i + q * (β i * W i)) / q

/-- **B2 exact (PROVED).** With no outside income, the date market for
claims, where each owner holds the complete core's allocation, clears
exactly at book value and at no other price; at book value every owner's
optimal plan is the complete core's own (consume `(1-β_i) W_i`, hold
`β_i W_i`). -/
theorem book_value_exact {H : Type*} [Fintype H] [Nonempty H] (β W : H → ℝ) (g : ℝ)
    (hβ : ∀ i, 0 < β i) (hβ1 : ∀ i, β i < 1) (hW : ∀ i, 0 < W i) (hg : 0 < g) :
    (∀ q, 0 < q → ((∑ i, demand β W q i = ∑ i, β i * W i) ↔ q = 1)) ∧
    (∀ i, demand β W 1 i = β i * W i) ∧
    (∀ i c a, 0 < c → 0 < a → c + 1 * a ≤ (1 - β i) * W i + 1 * (β i * W i) →
      twoValue (β i) g c a ≤ twoValue (β i) g ((1 - β i) * W i) (β i * W i)) := by
  have hdem1 : ∀ i, demand β W 1 i = β i * W i := fun i => by unfold demand; ring
  refine ⟨fun q hq => ⟨fun hsum => ?_, fun h => by subst h; simp [hdem1]⟩, hdem1,
    fun i c a hc ha hbud => ?_⟩
  · have hgap : ∀ i, demand β W q i - β i * W i = β i * (1 - β i) * W i * (1 / q - 1) := by
      intro i; unfold demand; field_simp; ring
    have hsum0 : ∑ i, β i * (1 - β i) * W i * (1 / q - 1) = 0 := by
      rw [← sum_congr rfl fun i _ => hgap i, sum_sub_distrib, hsum, sub_self]
    rw [← sum_mul] at hsum0
    have hpos : 0 < ∑ i, β i * (1 - β i) * W i :=
      sum_pos (fun i _ => mul_pos (mul_pos (hβ i) (by linarith [hβ1 i])) (hW i)) univ_nonempty
    have : 1 / q - 1 = 0 := (mul_eq_zero.mp hsum0).resolve_left hpos.ne'
    have : 1 / q = 1 := by linarith
    rw [one_div, inv_eq_one] at this
    exact this
  · have hY : 0 < (1 - β i) * W i + 1 * (β i * W i) := by nlinarith [hβ i, hβ1 i, hW i]
    have h := owner_optimum (hβ i) (hβ1 i) hg one_pos hY hc ha hbud
    have e1 : (1 - β i) * ((1 - β i) * W i + 1 * (β i * W i)) = (1 - β i) * W i := by ring
    have e2 : β i * ((1 - β i) * W i + 1 * (β i * W i)) / 1 = β i * W i := by ring
    rwa [e1, e2] at h

end CompleteLoopClaims

#print axioms CompleteLoopClaims.date_market_exists
#print axioms CompleteLoopClaims.one_owner_price
#print axioms CompleteLoopClaims.price_tendsto_book_value
#print axioms CompleteLoopClaims.exchange_not_book_value_NEGATIVE
#print axioms CompleteLoopClaims.claims_witness
#print axioms CompleteLoopClaims.owner_optimum
#print axioms CompleteLoopClaims.book_value_exact
