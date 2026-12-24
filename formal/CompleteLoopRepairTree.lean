/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopRepairRisk
import CompleteLoopTreeEconomy
import CompleteLoopComputeRent

/-!
# Repair that can fail, in an economy where households see the risk

**Status: PARTIAL.**

`CompleteLoopRepairRisk` has the institution on the tree of shock histories.
`CompleteLoopTreeEconomy` has production and the households' own choice on a
tree. This file puts the two together (`instTree`). Households choose claims
at every history, knowing the chances of each shock, the levy that will be
set there and whether a failed repair will have closed financing. They cannot
borrow. The rent of scarce compute goes to the owners.

The levy at a node is what the levy rule sets there, so it can react to past
shocks. A unit of funding costs `w K` goods. In the core it costs a share of
output (`shareCost`). A fixed amount of goods (`goodsCost`) is a variant.

## Results

- `tree_chain` (**PARTIAL**): take any equilibrium on the tree with capital
  above a positive floor at each node, and a levy that wages cover at the
  floor. Then every plan is best against the risk, the economy's links hold
  at every node, every node follows from its parent by one shock and one try
  at repair, the institution's links hold where financing is open, and claims
  fall and capital wears out where it is closed. The equilibrium and the
  floors are assumed here.
- `chain_on` (**PROVED**): the chain at a node, on a tree of any size, for
  feasible plans that clear the market with capital above a floor. Nothing
  about the best plan enters.
- `full_chain_iff` (**PARTIAL**, same assumptions): the full milestone chain
  holds at a node exactly when financing is open there.
- `covers_up` (**PROVED**): wages that cover the levy at the floor cover it
  above the floor, for both unit costs.
- `raise_reopens`, `raise_run` (**PROVED**): a rule that raises the levy
  after a failure, to an amount that covers the next shock, never has two
  failures in a row.

## How many failures in a row a levy survives

- **A share of output** (`share_covers_iff`, **PROVED**): any number. Wages
  cover the levy at one capital exactly when they cover it at every capital.
  Failures lower capital and output, and the levy falls with them.
- **A fixed amount of goods** (`goods_survives`, `tree_survives`, **PROVED**):
  `k` failures, if `lev * c < q ^ k * (labour's share of output at the start)`,
  where `q` is the part of capital that households keep at a closed node.
- **A fixed amount of goods, too many failures** (`fixed_cost_NEGATIVE`):
  while financing is closed capital cannot be rebuilt. So after `runBound`
  failures in a row a levy of at least `c0` goods is more than all there is,
  and no equilibrium exists. `runBound` is a formula in technology, `c0` and
  the capital at the start. `fixed_levy_NEGATIVE`: if one shock is always
  possible and never covered, a tree with more dates than that has no
  equilibrium at all.

## Remaining gaps

- **Existence and the floors are assumed in `tree_chain`.**
  `CompleteLoopRepairEquilibrium` supplies both for the core's own
  households, and has the witnesses for this file.
- **The horizon is finite in `tree_chain`.** After the last date nothing
  follows. Households need not save there, and the levy set there buys no
  repair. `CompleteLoopRepairInfinite` has no last date.
- **The levy rule and the unit cost are given.** Votes are to set the levy.
  When the levy is a share of output, nothing in the economy changes it.
- **Where the levy goes.** Settlement here books the whole levy as used up. The
  institution uses only its administrative costs, and any surplus stays in its
  budget until a cut destroys it. `CompleteLoopRepairLedger` splits the levy by
  use at every node, and gives the rule under which nothing piles up.
- **Compute capacity is free.** It is the same at every node, costs nothing and
  never wears out. Votes on investment, paid from the rent, are to close this.
- **`q` in `tree_survives` is assumed.** It is the households' choice, and is
  at most `1 - δ`.
- **No trade in old claims at a closed node.** The limit is on each
  household, as in `CompleteLoopRepairRisk`.
- **Depreciation below one.** With full depreciation a closed node leaves no
  capital, so the floors cannot hold after it.
-/

namespace CompleteLoopRepairTree

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure
  CompleteLoopProduction CompleteLoopRationed CompleteLoopJoins CompleteLoopOneChain
  CompleteLoopCapitalRange CompleteLoopTree CompleteLoopTreeEconomy CompleteLoopRepairRisk

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]

/-- **Conditions on the data that the chain uses.** All are about technology
and labour shares. None is about prices, capital or an equilibrium. -/
structure Tech (E : Econ I κ J) : Prop where
  reg : Regular E.P
  out : E.Y = outR E.P
  shares : E.P.α + E.P.γ < 1
  ℓ_nonneg : ∀ j, 0 ≤ E.ℓ j
  ℓ_sum : ∑ j, E.ℓ j = 1

theorem Tech.of_plain {E : Econ I κ J} {lbar : ℝ} (H : Plain E lbar) : Tech E :=
  ⟨H.reg, H.out, H.shares, H.ℓ_nonneg, H.ℓ_sum⟩

/-! ## What a unit of funding costs, and when wages cover the levy -/

/-- Wages cover a levy of `lev` units at capital `K`, when a unit costs
`w K` in goods. -/
def Covers (E : Econ I κ J) (w : ℝ → ℝ) (lev : ℕ) (K : ℝ) : Prop :=
  lev * w K < (1 - E.P.α - E.P.γ) * E.Y K

/-- The core's reading: a unit of funding costs the share `u` of output. -/
noncomputable def shareCost (E : Econ I κ J) (u : ℝ) (K : ℝ) : ℝ := u * E.Y K

/-- The variant: a unit of funding costs `c` goods whatever output is. -/
def goodsCost (c : ℝ) (_ : ℝ) : ℝ := c

/-- A unit cost that is never negative and never grows faster than output. -/
structure UnitCost (E : Econ I κ J) (w : ℝ → ℝ) : Prop where
  nonneg : ∀ {K}, 0 < K → 0 ≤ w K
  slow : ∀ {K K'}, 0 < K → K ≤ K' → w K' * E.Y K ≤ w K * E.Y K'

section Cost

variable {E : Econ I κ J} (H : Tech E)
include H

theorem Y_pos {K : ℝ} (hK : 0 < K) : 0 < E.Y K := by rw [H.out]; exact outR_pos H.reg hK

theorem shareCost_ok {u : ℝ} (hu : 0 ≤ u) : UnitCost E (shareCost E u) :=
  ⟨fun hK => mul_nonneg hu (Y_pos H hK).le,
    fun _ _ => by unfold shareCost; exact le_of_eq (by ring)⟩

theorem goodsCost_ok {c : ℝ} (hc : 0 ≤ c) : UnitCost E (goodsCost c) :=
  ⟨fun _ => hc, fun hK hKK => by
    unfold goodsCost
    rw [H.out]
    exact mul_le_mul_of_nonneg_left (outR_mono' H.reg hK hKK) hc⟩

/-- **If wages cover the levy at the floor, they cover it at any capital
above it (PROVED).** So the condition needs checking at `m n` alone. -/
theorem covers_up {w : ℝ → ℝ} (hw : UnitCost E w) {lev : ℕ} {m K : ℝ} (hm : 0 < m)
    (hmK : m ≤ K) (h : Covers E w lev m) : Covers E w lev K := by
  unfold Covers at h ⊢
  have hYm := Y_pos H hm
  have hYK := Y_pos H (hm.trans_le hmK)
  have h1 := mul_le_mul_of_nonneg_left (hw.slow hm hmK) (Nat.cast_nonneg (α := ℝ) lev)
  have h2 := mul_lt_mul_of_pos_right h hYK
  refine lt_of_mul_lt_mul_right (a := E.Y m) ?_ hYm.le
  calc lev * w K * E.Y m = lev * (w K * E.Y m) := by ring
    _ ≤ lev * (w m * E.Y K) := h1
    _ = lev * w m * E.Y K := by ring
    _ < (1 - E.P.α - E.P.γ) * E.Y m * E.Y K := h2
    _ = _ := by ring

/-- **A levy that is a share of output (PROVED).** Wages cover it at some
capital exactly when they cover it at every capital: the levy's share has to
be below labour's. Failures lower capital, so they never make this levy
unaffordable. -/
theorem share_covers_iff {u : ℝ} {lev : ℕ} {K : ℝ} (hK : 0 < K) :
    Covers E (shareCost E u) lev K ↔ lev * u < 1 - E.P.α - E.P.γ := by
  unfold Covers shareCost
  rw [← mul_assoc]
  exact mul_lt_mul_iff_left₀ (Y_pos H hK)

/-- Output at a fraction `q` of capital is at least the fraction `q` of output. -/
theorem Y_scale {q K : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hK : 0 < K) : q * E.Y K ≤ E.Y (q * K) := by
  have hqK : 0 < q * K := mul_pos hq hK
  have h := outR_ratio_anti H.reg H.shares hqK (by nlinarith : q * K ≤ K)
  rw [← H.out, div_le_div_iff₀ hK hqK] at h
  refine le_of_mul_le_mul_right (a := K) ?_ hK
  linarith

/-- **How many failures in a row a fixed cost survives (PROVED).** When each
failure leaves at least the fraction `q` of capital, wages cover `lev` units
at `c` goods each after `k` failures in a row, if they cover
`lev * c < q ^ k * (labour's share of output at the start)`. -/
theorem goods_survives {c q K0 K : ℝ} {lev k : ℕ} (hc : 0 ≤ c) (hq : 0 < q) (hq1 : q ≤ 1)
    (hK0 : 0 < K0) (hK : q ^ k * K0 ≤ K)
    (h : lev * c < q ^ k * ((1 - E.P.α - E.P.γ) * E.Y K0)) : Covers E (goodsCost c) lev K := by
  have hqk := pow_pos hq k
  refine covers_up H (goodsCost_ok H hc) (mul_pos hqk hK0) hK ?_
  unfold Covers goodsCost
  have h1 := mul_le_mul_of_nonneg_left (Y_scale H hqk (pow_le_one₀ hq.le hq1) hK0)
    (by linarith [H.shares] : 0 ≤ 1 - E.P.α - E.P.γ)
  linarith

end Cost

/-! ## No equilibrium when failures run too long at a fixed cost -/

/-- The scale of output with compute at total capacity. -/
noncomputable def capScale (P : CanonicalPrimitives I κ J) : ℝ :=
  P.A * P.Lbar ^ (1 - P.α - P.γ) * capTot P ^ P.γ

/-- Output is at most a power of capital. -/
theorem Y_le {E : Econ I κ J} (H : Tech E) (K : ℝ) : E.Y K ≤ capScale E.P * K ^ E.P.α := by
  rw [H.out]
  refine (min_le_right _ _).trans (le_of_eq ?_)
  unfold capY bse FirmOptimalComputeDemand.base capScale
  ring

/-- What a node with capital `K` can pay at most: output, and the
undepreciated capital. -/
noncomputable def resTop (E : Econ I κ J) (K : ℝ) : ℝ :=
  capScale E.P * K ^ E.P.α + (1 - E.P.δ) * K

theorem resTop_mono {E : Econ I κ J} (H : Tech E) {K K' : ℝ} (hK : 0 ≤ K) (hKK : K ≤ K') :
    resTop E K ≤ resTop E K' := by
  have hs : 0 ≤ capScale E.P := (capCoef_pos H.reg).le
  have h1 := Real.rpow_le_rpow hK hKK H.reg.α_pos.le
  have hδ : 0 ≤ 1 - E.P.δ := by linarith [H.reg.δ_le_one]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 hs)
    (mul_le_mul_of_nonneg_left hKK hδ)

/-- Capital this small cannot pay `c0` goods. -/
noncomputable def smallCap (E : Econ I κ J) (c0 : ℝ) : ℝ :=
  min 1 ((c0 / (capScale E.P + 1)) ^ (1 / E.P.α))

/-- **The number of failures in a row** after which capital that started at
`Kbar` cannot pay `c0` goods, from technology alone. -/
noncomputable def runBound (E : Econ I κ J) (c0 Kbar : ℝ) : ℕ :=
  ⌊Real.log (Kbar / smallCap E c0) / E.P.δ⌋₊ + 1

theorem resTop_small {E : Econ I κ J} (H : Tech E) (hδ : 0 < E.P.δ) {c0 Kbar : ℝ} (hc : 0 < c0)
    (hKb : 0 < Kbar) {k : ℕ} (hk : runBound E c0 Kbar ≤ k) :
    resTop E ((1 - E.P.δ) ^ k * Kbar) < c0 := by
  have hs : 0 < capScale E.P := capCoef_pos H.reg
  have hα := H.reg.α_pos
  have hq : 0 < c0 / (capScale E.P + 1) := div_pos hc (by linarith)
  have hz : 0 < smallCap E c0 := lt_min one_pos (Real.rpow_pos_of_pos hq _)
  have hδ0 : 0 ≤ 1 - E.P.δ := by linarith [H.reg.δ_le_one]
  set x := (1 - E.P.δ) ^ k * Kbar with hx
  have hx0 : 0 ≤ x := mul_nonneg (pow_nonneg hδ0 k) hKb.le
  have hxz : x < smallCap E c0 := by
    have h1 : Real.log (Kbar / smallCap E c0) / E.P.δ < k := by
      refine (Nat.lt_floor_add_one _).trans_le ?_
      exact_mod_cast hk
    rw [div_lt_iff₀ hδ, Real.log_lt_iff_lt_exp (div_pos hKb hz), div_lt_iff₀ hz] at h1
    have h2 : (1 - E.P.δ) ^ k ≤ Real.exp (-(k * E.P.δ)) := by
      have := pow_le_pow_left₀ hδ0 (Real.one_sub_le_exp_neg E.P.δ) k
      rwa [← Real.exp_nat_mul, mul_neg] at this
    calc x ≤ Real.exp (-(k * E.P.δ)) * Kbar := mul_le_mul_of_nonneg_right h2 hKb.le
      _ < Real.exp (-(k * E.P.δ)) * (Real.exp (k * E.P.δ) * smallCap E c0) :=
          mul_lt_mul_of_pos_left h1 (Real.exp_pos _)
      _ = smallCap E c0 := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hx1 : x ≤ 1 := hxz.le.trans (min_le_left _ _)
  have h3 : x ≤ x ^ E.P.α := by
    rcases hx0.eq_or_lt with h | h
    · rw [← h, Real.zero_rpow hα.ne']
    · simpa using Real.rpow_le_rpow_of_exponent_ge h hx1 H.reg.α_lt_one.le
  have h4 : x ^ E.P.α < c0 / (capScale E.P + 1) := by
    have := Real.rpow_lt_rpow hx0 (hxz.trans_le (min_le_right _ _)) hα
    rwa [← Real.rpow_mul hq.le, one_div_mul_cancel hα.ne', Real.rpow_one] at this
  rw [lt_div_iff₀ (by linarith)] at h4
  have h5 : (1 - E.P.δ) * x ≤ x := by nlinarith
  unfold resTop
  linarith

/-- A run of closed nodes: `n` comes `k` dates after `r`, and every node from
`r` up to the parent of `n` is closed. -/
inductive ClosedRun {Nd : Type*} (tr : CompleteLoopTree.Tree Nd) (kap : Nd → ℝ) (r : Nd) :
    ℕ → Nd → Prop
  | start : ClosedRun tr kap r 0 r
  | step {k : ℕ} {m n : Nd} : ClosedRun tr kap r k m → kap m = 0 → tr.par n = some m →
      ClosedRun tr kap r (k + 1) n

section Run

variable {Nd : Type*} {E : Econ I κ J} {rn : ℝ → ℝ}
  {tr : CompleteLoopTree.Tree Nd} {tx : Nd → ℝ → ℝ} {kap p : Nd → ℝ} {ut : I → ℝ → ℝ}
  {S : Nd → ℝ} {a : I → Nd → ℝ}

omit [Fintype I] in
theorem Kof_some {T : TreeEcon Nd I} {m n : Nd} (h : T.tr.par n = some m) : Kof T S n = S m := by
  unfold Kof; rw [h]

theorem S_nonneg {T : TreeEcon Nd I} (h : Plans T S a) (n : Nd) : 0 ≤ S n := by
  rw [h.clear n]; exact sum_nonneg fun j _ => (h.feas j n).1

theorem Kof_nonneg {T : TreeEcon Nd I} (h0 : 0 ≤ T.K0) (h : Plans T S a) (n : Nd) :
    0 ≤ Kof T S n := by
  unfold Kof
  rcases T.tr.par n with _ | m
  · exact h0
  · exact S_nonneg h m

/-- **The levy is paid out of what is there (PROVED).** In any equilibrium
on a tree the levy at a node is at most what the node can pay. This holds at
zero capital too. The rent is at most compute's share. -/
theorem levy_le (H : Tech E) (hrn : ∀ {K}, 0 < K → rn K ≤ E.P.γ * E.Y K)
    (h : Plans (prodTree E rn tr tx kap p ut) S a) (n : Nd) :
    tx n (Kof (prodTree E rn tr tx kap p ut) S n)
      ≤ resTop E (Kof (prodTree E rn tr tx kap p ut) S n) := by
  have hin := plan_ain_total H.reg.x0_sum h n
  have hK := Kof_nonneg (T := prodTree E rn tr tx kap p ut) H.reg.K0_pos.le h n
  set K := Kof (prodTree E rn tr tx kap p ut) S n with hKd
  have hV : 0 ≤ ∑ j, VA (prodTree E rn tr tx kap p ut) S j (a j) n :=
    sum_nonneg fun j _ => (h.feas j n).1.trans ((h.feas j n).2.trans (min_le_right _ _))
  have hV' : ∑ j, VA (prodTree E rn tr tx kap p ut) S j (a j) n
      = retN E rn K * K + ((1 - E.P.α - E.P.γ) * E.Y K - tx n K) := by
    show ∑ j, (retN E rn K * ain (prodTree E rn tr tx kap p ut) j (a j) n
      + E.ℓ j * ((1 - E.P.α - E.P.γ) * E.Y K - tx n K)) = _
    rw [sum_add_distrib, ← mul_sum, hin, ← sum_mul, H.ℓ_sum, one_mul]
  rw [hV'] at hV
  have hY := Y_le H K
  unfold resTop
  rcases hK.eq_or_lt with h0 | hpos
  · rw [← h0] at hV ⊢
    have hY0 : E.Y 0 ≤ 0 := by
      have := Y_le H 0
      rwa [Real.zero_rpow H.reg.α_pos.ne', mul_zero] at this
    rw [Real.zero_rpow H.reg.α_pos.ne'] at *
    have hs : 0 ≤ 1 - E.P.α - E.P.γ := by linarith [H.shares]
    nlinarith
  · have hret : retN E rn K * K = E.P.α * E.Y K + (1 - E.P.δ) * K + rn K := by
      unfold retN capI
      field_simp
    rw [hret] at hV
    linarith [hrn hpos]

/-- **Along a run of failures capital wears out (PROVED).** -/
theorem run_capital (H : Tech E) (h : Plans (prodTree E rn tr tx kap p ut) S a) {r n : Nd}
    {k : ℕ}
    (hr : ClosedRun tr kap r k n) :
    Kof (prodTree E rn tr tx kap p ut) S n
      ≤ (1 - E.P.δ) ^ k * Kof (prodTree E rn tr tx kap p ut) S r := by
  induction hr with
  | start => simp
  | @step k m n _ hm hn ih =>
    rw [Kof_some (T := prodTree E rn tr tx kap p ut) hn]
    have h1 := plan_closed_capital H.reg.x0_sum h hm
    have h2 := mul_le_mul_of_nonneg_left ih (by linarith [H.reg.δ_le_one] : 0 ≤ 1 - E.P.δ)
    rw [pow_succ', mul_assoc]
    exact h1.trans h2

omit [Fintype I] in
/-- The other side: when every closed node keeps the fraction `q` of its
capital, a run of `k` failures leaves at least `q ^ k` of it. -/
theorem run_floor {T : TreeEcon Nd I} {q : ℝ} (hq : 0 ≤ q) {r n : Nd} {k : ℕ}
    (hkeep : ∀ m, T.κ m = 0 → q * Kof T S m ≤ S m)
    (hr : ClosedRun T.tr T.κ r k n) : q ^ k * Kof T S r ≤ Kof T S n := by
  induction hr with
  | start => simp
  | @step k m n _ hm hn ih =>
    rw [Kof_some hn, pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih hq).trans (hkeep m hm)

/-- **NEGATIVE: the longest run of failures a fixed cost allows.** With
depreciation, and a levy of at least `c0 > 0` goods, no equilibrium on any
tree, finite or infinite, has a run of `runBound E c0 Kbar` closed nodes or more that starts with
capital at most `Kbar`. There are not even feasible plans that clear the market.
This holds whatever the chances, the utilities and the rent, as long as the
rent is at most compute's share. Capital cannot be rebuilt while financing is
closed, so in the end the levy is more than all there is. -/
theorem fixed_cost_NEGATIVE (H : Tech E) (hδ : 0 < E.P.δ)
    (hrn : ∀ {K}, 0 < K → rn K ≤ E.P.γ * E.Y K) {c0 Kbar : ℝ} (hc : 0 < c0) (hKb : 0 < Kbar)
    {k : ℕ} (hk : runBound E c0 Kbar ≤ k) {r n : Nd} (hr : ClosedRun tr kap r k n)
    (hKr : Kof (prodTree E rn tr tx kap p ut) S r ≤ Kbar) (htx : ∀ K, c0 ≤ tx n K) :
    ¬ Plans (prodTree E rn tr tx kap p ut) S a := by
  intro h
  have hδ0 : 0 ≤ 1 - E.P.δ := by linarith [H.reg.δ_le_one]
  have h3 := (run_capital H h hr).trans (mul_le_mul_of_nonneg_left hKr (pow_nonneg hδ0 k))
  have h4 := resTop_mono H (Kof_nonneg (T := prodTree E rn tr tx kap p ut) H.reg.K0_pos.le h n) h3
  linarith [levy_le H hrn h n, htx (Kof (prodTree E rn tr tx kap p ut) S n),
    resTop_small H hδ hc hKb hk]

/-- Capital carried out of a node is at most what the node can pay. -/
theorem S_le (H : Tech E) (hrn : ∀ {K}, 0 < K → rn K ≤ E.P.γ * E.Y K)
    (htx : ∀ n K, 0 ≤ tx n K) (h : Plans (prodTree E rn tr tx kap p ut) S a) (n : Nd)
    (hK : 0 < Kof (prodTree E rn tr tx kap p ut) S n) :
    S n ≤ resTop E (Kof (prodTree E rn tr tx kap p ut) S n) := by
  have hg := plan_goods_node H.reg.x0_sum H.ℓ_sum h n hK
  have hc : 0 ≤ ∑ j, cnsA (prodTree E rn tr tx kap p ut) S j (a j) n :=
    sum_nonneg fun j _ => sub_nonneg.2 ((h.feas j n).2.trans (min_le_right _ _))
  have hY := Y_le H (Kof (prodTree E rn tr tx kap p ut) S n)
  unfold resTop
  linarith [hrn hK, htx n (Kof (prodTree E rn tr tx kap p ut) S n)]

end Run

/-! ## The institution on the production tree -/

section On

variable [DecidableEq J] {St Nd : Type*} (tr : CompleteLoopTree.Tree Nd) (hl : Nd → List St)
  (e : St → Disturbance) (x0 : InstitutionalState) (f : LevyRule St) (P : List St → St → ℝ)

/-- The levy the rule sets after history `h`. -/
def levyAt (h : List St) : ℕ := f h (stateAt e x0 f h)

open Classical in
/-- The switch after history `h`: one where financing is open, zero where a
failed repair has closed it. -/
noncomputable def switchAt (h : List St) : ℝ := if FinancingOpen (stateAt e x0 f h) then 1 else 0

/-- **The economy with the institution in it**, on a tree of any size whose
nodes stand for histories of shocks, `hl n` for node `n`. The levy at a node
is the one the rule sets there, from the history and the institution's state.
A unit costs `w K` goods. Financing is open or closed as the last repair
worked or failed. Compute's rent goes to the owners. -/
noncomputable def instOn (E : Econ I κ J) (w : ℝ → ℝ) (ut : I → ℝ → ℝ) : TreeEcon Nd I :=
  prodTree E (rent E.P) tr (fun n K => levyAt e x0 f (hl n) * w K)
    (fun n => switchAt e x0 f (hl n)) (fun n => histProb P (hl n)) ut

/-- **The nodes follow the histories.** The root has no shock behind it, and
a child has one shock more than its parent. Every node can be reached. -/
structure Follows : Prop where
  root : ∀ n, tr.par n = none → hl n = []
  step : ∀ n m, tr.par n = some m → ∃ s, hl n = s :: hl m
  reach : ∀ n, Reach P (hl n)

/-- What household `j` owes: its labour share of the levy. -/
noncomputable def due (E : Econ I κ J) (w : ℝ → ℝ) (lev : ℕ) (K : ℝ) (j : I) : ℝ :=
  E.ℓ j * (lev * w K)

omit [DecidableEq J] in
/-- At the core's unit cost the dues are the single chain's. -/
theorem due_share {E : Econ I κ J} (hY : E.Y = outR E.P) (u : ℝ) (lev : ℕ) (L : ℕ → ℝ) (j : I)
    (t : ℕ) : due E (shareCost E u) lev (L t) j = owedL E u lev L j t := by
  unfold due shareCost owedL; rw [hY]; ring

/-- **The economy's links at a node.** -/
structure EconOn (E : Econ I κ J) (w : ℝ → ℝ) (ut : I → ℝ → ℝ) (S : Nd → ℝ)
    (a : I → Nd → ℝ) (n : Nd) : Prop where
  /-- Capital is owned: the claims brought in add up to it. -/
  owned : 0 < Kof (instOn tr hl e x0 f P E w ut) S n ∧
    ∑ j, ain (instOn tr hl e x0 f P E w ut) j (a j) n = Kof (instOn tr hl e x0 f P E w ut) S n
  /-- Contracts: what each owes, adding up to the levy, out of gross wages. -/
  dues : (∀ j, 0 ≤ due E w (levyAt e x0 f (hl n)) (Kof (instOn tr hl e x0 f P E w ut) S n) j) ∧
    ∑ j, due E w (levyAt e x0 f (hl n)) (Kof (instOn tr hl e x0 f P E w ut) S n) j
      = levyAt e x0 f (hl n) * w (Kof (instOn tr hl e x0 f P E w ut) S n) ∧
    ∀ j, (instOn tr hl e x0 f P E w ut).y j n (Kof (instOn tr hl e x0 f P E w ut) S n)
      = E.ℓ j * ((1 - E.P.α - E.P.γ) * outR E.P (Kof (instOn tr hl e x0 f P E w ut) S n))
        - due E w (levyAt e x0 f (hl n)) (Kof (instOn tr hl e x0 f P E w ut) S n) j
  /-- Wages cover the levy. -/
  covers : Covers E w (levyAt e x0 f (hl n)) (Kof (instOn tr hl e x0 f P E w ut) S n)
  /-- Production: compute clears, is paid its share, and earns a rent exactly
  when capacity is short. -/
  compute : ClearsAt E.P (Kof (instOn tr hl e x0 f P E w ut) S n)
      (clearPC E.P (Kof (instOn tr hl e x0 f P E w ut) S n)).1
      (clearPC E.P (Kof (instOn tr hl e x0 f P E w ut) S n)).2 ∧
    (clearPC E.P (Kof (instOn tr hl e x0 f P E w ut) S n)).1
        * (clearPC E.P (Kof (instOn tr hl e x0 f P E w ut) S n)).2
      = E.P.γ * outR E.P (Kof (instOn tr hl e x0 f P E w ut) S n) ∧
    0 ≤ rent E.P (Kof (instOn tr hl e x0 f P E w ut) S n) ∧
    (0 < rent E.P (Kof (instOn tr hl e x0 f P E w ut) S n) ↔
      ¬ computeAt E.P (Kof (instOn tr hl e x0 f P E w ut) S n) ≤ capTot E.P)
  /-- Income: claims earn capital income and the rent, all of it. -/
  income : ∑ j, (instOn tr hl e x0 f P E w ut).R n (Kof (instOn tr hl e x0 f P E w ut) S n)
        * ain (instOn tr hl e x0 f P E w ut) j (a j) n
      = capI E (Kof (instOn tr hl e x0 f P E w ut) S n)
        + rent E.P (Kof (instOn tr hl e x0 f P E w ut) S n)
  /-- Saving: no debt, and consumption is never negative. -/
  saving : ∀ j, 0 ≤ a j n ∧ 0 ≤ cnsA (instOn tr hl e x0 f P E w ut) S j (a j) n
  /-- Ownership passes on: capital carried out is the claims carried out. -/
  carried : S n = ∑ j, a j n
  /-- Settlement: goods balance, with compute using up its running cost. -/
  goods : ∑ j, cnsA (instOn tr hl e x0 f P E w ut) S j (a j) n + S n
      + levyAt e x0 f (hl n) * w (Kof (instOn tr hl e x0 f P E w ut) S n)
      + uc E.P * (clearPC E.P (Kof (instOn tr hl e x0 f P E w ut) S n)).2
    = outR E.P (Kof (instOn tr hl e x0 f P E w ut) S n)
      + (1 - E.P.δ) * Kof (instOn tr hl e x0 f P E w ut) S n

/-- **The event at a node.** The root has the starting institution. Any other
node comes from its parent by one shock with positive chance and one try at
repair with the parent's levy. Financing is open exactly when that levy
covered the cost. -/
def EventOn (n : Nd) : Prop :=
  (tr.par n = none → stateAt e x0 f (hl n) = x0) ∧
  ∀ m, tr.par n = some m → ∃ s, hl n = s :: hl m ∧
    0 < P (hl m) s ∧ histProb P (hl n) = P (hl m) s * histProb P (hl m) ∧
    stateAt e x0 f (hl n)
      = riskStep x0 (stateAt e x0 f (hl m)) (levyAt e x0 f (hl m)) (e s) ∧
    (FinancingOpen (stateAt e x0 f (hl n)) ↔
      repairCost (stateAt e x0 f (hl m)) (e s) ≤ levyAt e x0 f (hl m))

/-- **The institution's links in a state**: evidence, recognition, open
financing, and governance inside the viable set and the OWRV kernel. -/
def InstAt (x : InstitutionalState) : Prop :=
  KEvidence x ∧ (x.spec = x0.spec ∧ InteroperableUnder x.standard x.spec x.financingSpec) ∧
  FinancingOpen x ∧
  (InstitutionalViability x ∧ x ∈ OWRV.RecursiveViability.Kern institutionalSys)

/-- **What a failed repair leaves.** The institution is outside its viable
set. No household carries out more than the worn part of what it brought in,
and capital wears out. -/
def ClosedOn (E : Econ I κ J) (w : ℝ → ℝ) (ut : I → ℝ → ℝ) (S : Nd → ℝ)
    (a : I → Nd → ℝ) (n : Nd) : Prop :=
  ¬ InstitutionalViability (stateAt e x0 f (hl n)) ∧
  (∀ j, a j n ≤ (1 - E.P.δ) * ain (instOn tr hl e x0 f P E w ut) j (a j) n) ∧
  S n ≤ (1 - E.P.δ) * Kof (instOn tr hl e x0 f P E w ut) S n

variable {tr hl e x0 f P}

theorem viable_iff_open (hx0 : InstitutionalViability x0) (h : List St) :
    InstitutionalViability (stateAt e x0 f h) ↔ FinancingOpen (stateAt e x0 f h) := by
  cases h with
  | nil => exact iff_of_true hx0 (viable_open hx0)
  | cons s h => rw [(viable_cons_iff hx0 h s).1, (viable_cons_iff hx0 h s).2]

theorem instAt_iff (hx0 : InstitutionalViability x0) (h : List St) :
    InstAt x0 (stateAt e x0 f h) ↔ FinancingOpen (stateAt e x0 f h) := by
  refine ⟨fun hi => hi.2.2.1, fun ho => ?_⟩
  have hv := (viable_iff_open hx0 h).2 ho
  refine ⟨hv.1, ⟨?_, hv.2.1.2.2.2.2.1⟩, ho, hv, viable_subset_kernel hv⟩
  obtain ⟨t', g, i, v, o, sa, st, F, b, cv, ca, cp, cm, hx⟩ :=
    stateAt_charter (e := e) (x0 := x0) (f := f) h
  rw [hx]

theorem event_on (hf : Follows tr hl P) (hx0 : InstitutionalViability x0) (n : Nd) :
    EventOn tr hl e x0 f P n := by
  constructor
  · intro hn; rw [hf.root n hn]; rfl
  · intro m hm
    obtain ⟨s, hs⟩ := hf.step n m hm
    have hr := hf.reach n
    rw [hs] at hr
    refine ⟨s, hs, hr.1, by rw [hs]; rfl, by rw [hs]; rfl, ?_⟩
    rw [hs]
    exact (viable_cons_iff hx0 _ s).2

/-- Compute's rent is at most its share of output. -/
theorem rent_share {E : Econ I κ J} (H : Tech E) {K : ℝ} (hK : 0 < K) :
    rent E.P K ≤ E.P.γ * E.Y K := by
  rw [H.out]; exact CompleteLoopComputeRent.rent_le H.reg H.shares hK

/-- **The chain at every node, on a tree of any size (PROVED).** It needs
feasible plans that clear the market, a floor of capital at each node, and
wages that cover the levy at the floor. Nothing about the best plan enters. -/
theorem chain_on (hf : Follows tr hl P) {E : Econ I κ J} (H : Tech E)
    (hx0 : InstitutionalViability x0) {w : ℝ → ℝ} (hw : UnitCost E w) {ut : I → ℝ → ℝ}
    {S : Nd → ℝ} {a : I → Nd → ℝ} (h : Plans (instOn tr hl e x0 f P E w ut) S a) {n : Nd} {m : ℝ}
    (hm : 0 < m) (hmS : m ≤ Kof (instOn tr hl e x0 f P E w ut) S n)
    (hcov : Covers E w (levyAt e x0 f (hl n)) m) :
    EconOn tr hl e x0 f P E w ut S a n ∧ EventOn tr hl e x0 f P n ∧
      (FinancingOpen (stateAt e x0 f (hl n)) ↔ InstAt x0 (stateAt e x0 f (hl n))) ∧
      (¬ FinancingOpen (stateAt e x0 f (hl n)) → ClosedOn tr hl e x0 f P E w ut S a n) := by
  have hK := hm.trans_le hmS
  have hin := plan_ain_total H.reg.x0_sum h n
  obtain ⟨hc, -, -, hnn, hrent⟩ := clearing_at H.reg hK
  refine ⟨⟨⟨hK, hin⟩, ⟨fun j => ?_, ?_, fun j => ?_⟩, covers_up H hw hm hmS hcov,
    ⟨hc, compute_share H.reg H.shares hK, hnn, hrent⟩, ?_, fun j => ⟨(h.feas j n).1,
      sub_nonneg.2 ((h.feas j n).2.trans (min_le_right _ _))⟩, h.clear n,
    plan_goods_core H.reg H.shares H.out H.ℓ_sum h n hK⟩, event_on hf hx0 n,
    (instAt_iff hx0 _).symm,
    fun hn => ⟨fun hv => hn ((viable_iff_open hx0 _).1 hv), fun j => ?_, ?_⟩⟩
  · exact mul_nonneg (H.ℓ_nonneg j) (mul_nonneg (Nat.cast_nonneg _) (hw.nonneg hK))
  · unfold due; rw [← sum_mul, H.ℓ_sum, one_mul]
  · show E.ℓ j * ((1 - E.P.α - E.P.γ) * E.Y _ - _) = _
    rw [H.out]; unfold due; ring
  · rw [← mul_sum, show ∑ j, ain (instOn tr hl e x0 f P E w ut) j (a j) n = _ from hin]
    show retN E (rent E.P) _ * _ = _
    unfold retN
    exact div_mul_cancel₀ _ hK.ne'
  · exact claims_of_closed (h.feas j) (ite_eq_right hn)
  · exact plan_closed_capital H.reg.x0_sum h (ite_eq_right hn)

end On

section Tree

variable [DecidableEq J] {St : Type*} (e : St → Disturbance) (x0 : InstitutionalState)
  (f : LevyRule St) (P : List St → St → ℝ) (T : ℕ)

/-- **The economy with the institution in it, up to date `T`.** Its nodes are
the histories the law can produce. -/
noncomputable def instTree (E : Econ I κ J) (w : ℝ → ℝ) (ut : I → ℝ → ℝ) :
    TreeEcon (RHist P T) I :=
  instOn (reachTree P T) (fun n => nodeList n.1) e x0 f P E w ut

/-- The economy's links at a node of the tree up to date `T`. -/
abbrev EconAt (E : Econ I κ J) (w : ℝ → ℝ) (ut : I → ℝ → ℝ) (S : RHist P T → ℝ)
    (a : I → RHist P T → ℝ) (n : RHist P T) : Prop :=
  EconOn (reachTree P T) (fun n => nodeList n.1) e x0 f P E w ut S a n

/-- The event at a node of the tree up to date `T`. -/
abbrev EventAt (n : RHist P T) : Prop :=
  EventOn (reachTree P T) (fun n => nodeList n.1) e x0 f P n

/-- What a failed repair leaves, at a node of the tree up to date `T`. -/
abbrev ClosedAt (E : Econ I κ J) (w : ℝ → ℝ) (ut : I → ℝ → ℝ) (S : RHist P T → ℝ)
    (a : I → RHist P T → ℝ) (n : RHist P T) : Prop :=
  ClosedOn (reachTree P T) (fun n => nodeList n.1) e x0 f P E w ut S a n

variable {e x0 f P T}

theorem reach_follows : Follows (reachTree P T) (fun n => nodeList n.1) P where
  root := fun n hn => List.length_eq_zero_iff.1
    ((nodeList_length n.1).trans ((reachTree P T).rank_root n hn))
  step := fun _ _ hm => nodeList_par (reachTree_par.1 hm)
  reach := fun n => n.2

/-- **The milestone chain at every node (PARTIAL).** Take any equilibrium of
the production economy on the tree of shocks, with capital at each node at
least `m n > 0`. If wages cover the levy at `m n`, then:

- households do best against the chances of failure, with the law's weights;
- the economy's links hold at every node, open or closed;
- the shock, the levy and the repair link every node to its parent;
- where financing is open, the institution's links hold too;
- where it is closed, claims fall and capital wears out.

An equilibrium and the floors `m n` are assumed. That is what keeps this
result partial. -/
theorem tree_chain [Fintype St] [Fintype (RHist P T)] [DecidableEq (RHist P T)]
    {E : Econ I κ J} (H : Tech E) (hx0 : InstitutionalViability x0)
    (hP0 : ∀ h s, 0 ≤ P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    {w : ℝ → ℝ} (hw : UnitCost E w) {ut : I → ℝ → ℝ} {S : RHist P T → ℝ} {a : I → RHist P T → ℝ}
    (h : TreeEq (instTree e x0 f P T E w ut) S a) {m : RHist P T → ℝ} (hm : ∀ n, 0 < m n)
    (hmS : ∀ n, m n ≤ Kof (instTree e x0 f P T E w ut) S n)
    (hcov : ∀ n, Covers E w (nodeLevy e x0 f n.1) (m n)) :
    ProbWeights (instTree e x0 f P T E w ut) E.P.β (fun n => nodeProb P n.1) ∧
    (∀ j b, Feasible (instTree e x0 f P T E w ut) S j b →
      valA (instTree e x0 f P T E w ut) S j b ≤ valA (instTree e x0 f P T E w ut) S j (a j)) ∧
    ∀ n, EconAt e x0 f P T E w ut S a n ∧ EventAt e x0 f P T n ∧
      (NodeOpen e x0 f n.1 ↔ InstAt x0 (stateAt e x0 f (nodeList n.1))) ∧
      (¬ NodeOpen e x0 f n.1 → ClosedAt e x0 f P T E w ut S a n) := by
  refine ⟨reach_weights hP0 hP1 rfl H.reg.β_pos fun j n => rfl, h.best, fun n => ?_⟩
  exact chain_on reach_follows H hx0 hw h.plans (hm n) (hmS n) (hcov n)

/-- **The full chain holds at a node exactly when financing is open there
(PROVED, under the same assumptions).** -/
theorem full_chain_iff [Fintype St] [Fintype (RHist P T)] [DecidableEq (RHist P T)]
    {E : Econ I κ J} (H : Tech E) (hx0 : InstitutionalViability x0)
    (hP0 : ∀ h s, 0 ≤ P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    {w : ℝ → ℝ} (hw : UnitCost E w) {ut : I → ℝ → ℝ} {S : RHist P T → ℝ} {a : I → RHist P T → ℝ}
    (h : TreeEq (instTree e x0 f P T E w ut) S a) {m : RHist P T → ℝ} (hm : ∀ n, 0 < m n)
    (hmS : ∀ n, m n ≤ Kof (instTree e x0 f P T E w ut) S n)
    (hcov : ∀ n, Covers E w (nodeLevy e x0 f n.1) (m n)) (n : RHist P T) :
    (EconAt e x0 f P T E w ut S a n ∧ EventAt e x0 f P T n ∧
      InstAt x0 (stateAt e x0 f (nodeList n.1))) ↔ NodeOpen e x0 f n.1 := by
  have hc := (tree_chain H hx0 hP0 hP1 hw h hm hmS hcov).2.2 n
  exact ⟨fun hx => hc.2.2.1.2 hx.2.2, fun ho => ⟨hc.1, hc.2.1, hc.2.2.1.1 ho⟩⟩

/-! ## Failures in a row, on the institution's tree -/

/-- Every reachable history of at most `T` shocks is a node. -/
theorem node_exists : ∀ (h : List St), Reach P h → h.length ≤ T → ∃ n : RHist P T, nodeList n.1 = h
  | [], _, _ => ⟨⟨⟨⟨0, Nat.succ_pos T⟩, Fin.elim0⟩, trivial⟩, rfl⟩
  | s :: h, hr, hl => by
      obtain ⟨n, hn⟩ := node_exists h hr.2 ((Nat.le_succ _).trans hl)
      have hlen := nodeList_length n.1
      rw [hn] at hlen
      have hT : n.1.1.val < T := by rw [← hlen]; exact hl
      have hc : nodeList (child n.1 hT s) = s :: h := by rw [nodeList_child, hn]
      exact ⟨⟨child n.1 hT s, by rw [hc]; exact hr⟩, hc⟩

theorem par_of_cons {n m : RHist P T} {s : St} (h : nodeList n.1 = s :: nodeList m.1) :
    (reachTree P T).par n = some m := by
  rcases hp : (reachTree P T).par n with _ | m'
  · have h0 := (reachTree P T).rank_root n hp
    have hl := (nodeList_length n.1).trans h0
    rw [h] at hl
    simp at hl
  · obtain ⟨s', hs'⟩ := nodeList_par (reachTree_par.1 hp)
    rw [h] at hs'
    exact congrArg some (Subtype.ext (nodeList_injective (List.cons.inj hs').2)).symm

/-- When shock `s` is never covered after itself, repeating it gives a run of
closed nodes. -/
theorem repeat_run (hx0 : InstitutionalViability x0) {s : St}
    (hs : ∀ k, 0 < P (List.replicate k s) s)
    (hfail : ∀ k, ¬ Covered e x0 f (List.replicate k s) s) {r : RHist P T}
    (hr : nodeList r.1 = [s]) :
    ∀ k, k + 1 ≤ T → ∃ n : RHist P T, nodeList n.1 = List.replicate (k + 1) s ∧
      ClosedRun (reachTree P T) (fun n => nodeKappa e x0 f n.1) r k n
  | 0, _ => ⟨r, hr, .start⟩
  | k + 1, hk => by
      obtain ⟨m, hm, hrun⟩ := repeat_run hx0 hs hfail hr k ((Nat.le_succ _).trans hk)
      have hreach : ∀ i, Reach P (List.replicate i s) := by
        intro i
        induction i with
        | zero => trivial
        | succ i ih => exact ⟨hs i, ih⟩
      obtain ⟨n, hn⟩ := node_exists (P := P) (T := T) _ (hreach (k + 2))
        (by rw [List.length_replicate]; exact hk)
      refine ⟨n, hn, hrun.step (ite_eq_right ?_) (par_of_cons (s := s) (by rw [hn, hm]; rfl))⟩
      unfold NodeOpen
      rw [hm]
      exact fun ho => hfail k ((viable_cons_iff hx0 _ s).2.1 ho)

/-- **NEGATIVE: a fixed cost, and a levy that never covers the worst shock.**
Suppose a unit of funding costs `c > 0` goods, some levy is always set, and
one shock that is always possible is never covered. Then on a tree with more
dates than `runBound` there is no equilibrium at all, whatever the
utilities. The history on which that shock keeps coming has positive chance,
and on it the levy is in the end more than all there is. The number of dates
comes from technology, the first capital and `c`. -/
theorem fixed_levy_NEGATIVE [Fintype (RHist P T)] {E : Econ I κ J} (H : Tech E) (hδ : 0 < E.P.δ)
    (hx0 : InstitutionalViability x0) {c : ℝ} (hc : 0 < c) {s : St}
    (hs : ∀ k, 0 < P (List.replicate k s) s)
    (hlev : ∀ k, 1 ≤ f (List.replicate k s) (stateAt e x0 f (List.replicate k s)))
    (hfail : ∀ k, ¬ Covered e x0 f (List.replicate k s) s)
    (hT : runBound E c (resTop E E.P.K0) < T) (ut : I → ℝ → ℝ) (S : RHist P T → ℝ)
    (a : I → RHist P T → ℝ) : ¬ TreeEq (instTree e x0 f P T E (goodsCost c) ut) S a := by
  intro h
  obtain ⟨o, ho⟩ := node_exists (P := P) (T := T) [] trivial (Nat.zero_le _)
  obtain ⟨r, hr⟩ := node_exists (P := P) (T := T) [s] ⟨hs 0, trivial⟩
    (by simpa using Nat.one_le_of_lt hT)
  obtain ⟨n, hn, hrun⟩ := repeat_run hx0 hs hfail hr _ (Nat.succ_le_of_lt hT)
  have hpr : (instTree e x0 f P T E (goodsCost c) ut).tr.par r = some o :=
    par_of_cons (s := s) (by rw [hr, ho])
  have hpo : (reachTree P T).par o = none := by
    rcases hp : (reachTree P T).par o with _ | m
    · rfl
    · obtain ⟨s', hs'⟩ := nodeList_par (reachTree_par.1 hp)
      rw [ho] at hs'
      exact absurd hs' (by simp)
  have hKo : Kof (instTree e x0 f P T E (goodsCost c) ut) S o = E.P.K0 := by
    unfold Kof
    rw [show (instTree e x0 f P T E (goodsCost c) ut).tr.par o = none from hpo]
    rfl
  have hKr : Kof (instTree e x0 f P T E (goodsCost c) ut) S r ≤ resTop E E.P.K0 := by
    rw [Kof_some hpr, ← hKo]
    exact S_le H (rent_share H) (fun n K => mul_nonneg (Nat.cast_nonneg _) hc.le) h.plans o
      (by show 0 < Kof (instTree e x0 f P T E (goodsCost c) ut) S o
          rw [hKo]; exact H.reg.K0_pos)
  have hbar : 0 < resTop E E.P.K0 := by
    have h1 := mul_pos (capCoef_pos H.reg) (Real.rpow_pos_of_pos H.reg.K0_pos E.P.α)
    have h2 := mul_nonneg (by linarith [H.reg.δ_le_one] : 0 ≤ 1 - E.P.δ) H.reg.K0_pos.le
    exact add_pos_of_pos_of_nonneg h1 h2
  refine fixed_cost_NEGATIVE H hδ (rent_share H) hc hbar le_rfl hrun hKr (fun K => ?_) h.plans
  have h1 : (1 : ℝ) ≤ nodeLevy e x0 f n.1 := by
    unfold nodeLevy
    rw [hn]
    exact_mod_cast hlev _
  show c ≤ nodeLevy e x0 f n.1 * c
  nlinarith

omit [DecidableEq J] in
/-- **How many failures in a row a levy at a fixed cost survives, on the tree
(PROVED).** Suppose households keep at least the fraction `q` of capital at
every closed node. After `k` failures in a row, wages cover the levy if
`lev * c < q ^ k * (labour's share of output at the start)`. -/
theorem tree_survives [Fintype (RHist P T)] {E : Econ I κ J} (H : Tech E) {c q : ℝ} (hc : 0 ≤ c)
    (hq : 0 < q) (hq1 : q ≤ 1) {ut : I → ℝ → ℝ} {S : RHist P T → ℝ}
    (hkeep : ∀ m : RHist P T, nodeKappa e x0 f m.1 = 0 →
      q * Kof (instTree e x0 f P T E (goodsCost c) ut) S m ≤ S m) {r n : RHist P T} {k : ℕ}
    (hrun : ClosedRun (reachTree P T) (fun n => nodeKappa e x0 f n.1) r k n)
    (hr : 0 < Kof (instTree e x0 f P T E (goodsCost c) ut) S r)
    (h : nodeLevy e x0 f n.1 * c < q ^ k * ((1 - E.P.α - E.P.γ)
      * E.Y (Kof (instTree e x0 f P T E (goodsCost c) ut) S r))) :
    Covers E (goodsCost c) (nodeLevy e x0 f n.1)
      (Kof (instTree e x0 f P T E (goodsCost c) ut) S n) :=
  goods_survives H hc hq hq1 hr
    (run_floor (T := instTree e x0 f P T E (goodsCost c) ut) hq.le hkeep hrun) h

end Tree

/-! ## A levy that reacts to a failure -/

/-- The levy `lo` while the last repair worked, and `hi` after one that
failed. The rule reads the failure off the institution's own books: too
little budget for the next date's administration. -/
def raiseRule {St : Type*} (lo hi : ℕ) : LevyRule St :=
  fun _ x => if x.budget < adminCost x then hi else lo

section Raise

variable {St : Type*} {e : St → Disturbance} {x0 : InstitutionalState}

/-- The books show a failure exactly when financing is closed. -/
theorem short_iff (hx0 : InstitutionalViability x0) {f : LevyRule St} (h : List St) :
    (stateAt e x0 f h).budget < adminCost (stateAt e x0 f h) ↔
      ¬ FinancingOpen (stateAt e x0 f h) := by
  constructor
  · intro hs ho
    have hb : adminCost (stateAt e x0 f h) ≤ (stateAt e x0 f h).budget :=
      ((viable_iff_open hx0 h).2 ho).2.1.2.2.2.2.2.2
    omega
  · intro hc
    cases h with
    | nil => exact absurd (viable_open hx0) hc
    | cons s h =>
      have hf : ¬ repairCost (stateAt e x0 f h) (e s) ≤ f h (stateAt e x0 f h) :=
        fun hcov => hc ((viable_cons_iff hx0 h s).2.2 hcov)
      have hst : stateAt e x0 f (s :: h)
          = failedStep (stateAt e x0 f h) (f h (stateAt e x0 f h)) (e s) := ite_eq_right hf
      rw [hst]
      exact failed_budget hf

/-- What the reacting rule sets at a history. -/
theorem raise_levy (hx0 : InstitutionalViability x0) (lo hi : ℕ) (h : List St) :
    (FinancingOpen (stateAt e x0 (raiseRule lo hi) h) →
      raiseRule lo hi h (stateAt e x0 (raiseRule lo hi) h) = lo) ∧
    (¬ FinancingOpen (stateAt e x0 (raiseRule lo hi) h) →
      raiseRule lo hi h (stateAt e x0 (raiseRule lo hi) h) = hi) :=
  ⟨fun ho => ite_eq_right fun hs => (short_iff hx0 h).1 hs ho,
    fun hc => ite_eq_left ((short_iff hx0 h).2 hc)⟩

/-- **A higher levy after a failure reopens financing (PROVED).** When `hi`
covers every shock that can come after a failure, no two failures come in a
row, whatever the law and the size of the tree: each child of a closed node
is open. -/
theorem raise_reopens_on {Nd : Type*} {tr : CompleteLoopTree.Tree Nd} {hl : Nd → List St}
    {P : List St → St → ℝ} (hf : Follows tr hl P) (hx0 : InstitutionalViability x0) {lo hi : ℕ}
    (hcost : ∀ h s, Reach P (s :: h) → ¬ FinancingOpen (stateAt e x0 (raiseRule lo hi) h) →
      repairCost (stateAt e x0 (raiseRule lo hi) h) (e s) ≤ hi)
    {m n : Nd} (hp : tr.par n = some m)
    (hm : ¬ FinancingOpen (stateAt e x0 (raiseRule lo hi) (hl m))) :
    FinancingOpen (stateAt e x0 (raiseRule lo hi) (hl n)) := by
  obtain ⟨s, hs⟩ := hf.step n m hp
  have hr := hf.reach n
  rw [hs] at hr
  rw [hs]
  refine (viable_cons_iff hx0 _ s).2.2 ?_
  unfold Covered
  rw [(raise_levy hx0 lo hi _).2 hm]
  exact hcost _ s hr hm

/-- The same on the tree up to date `T`. -/
theorem raise_reopens (hx0 : InstitutionalViability x0) {P : List St → St → ℝ} {T lo hi : ℕ}
    (hcost : ∀ h s, Reach P (s :: h) → ¬ FinancingOpen (stateAt e x0 (raiseRule lo hi) h) →
      repairCost (stateAt e x0 (raiseRule lo hi) h) (e s) ≤ hi)
    {m n : RHist P T} (hp : (reachTree P T).par n = some m)
    (hm : ¬ NodeOpen e x0 (raiseRule lo hi) m.1) : NodeOpen e x0 (raiseRule lo hi) n.1 :=
  raise_reopens_on reach_follows hx0 hcost hp hm

/-- So a run of closed nodes under that rule has at most one step. -/
theorem raise_run (hx0 : InstitutionalViability x0) {P : List St → St → ℝ} {T lo hi : ℕ}
    (hcost : ∀ h s, Reach P (s :: h) → ¬ FinancingOpen (stateAt e x0 (raiseRule lo hi) h) →
      repairCost (stateAt e x0 (raiseRule lo hi) h) (e s) ≤ hi) {r n : RHist P T} {k : ℕ}
    (hrun : ClosedRun (reachTree P T) (fun n => nodeKappa e x0 (raiseRule lo hi) n.1) r k n) :
    k ≤ 1 := by
  have hz : ∀ m : RHist P T, nodeKappa e x0 (raiseRule lo hi) m.1 = 0 →
      ¬ NodeOpen e x0 (raiseRule lo hi) m.1 := fun m h0 ho => by
    unfold nodeKappa at h0
    rw [ite_eq_left ho] at h0
    exact one_ne_zero h0
  cases hrun with
  | start => exact Nat.zero_le _
  | step h1 h0 hp =>
    cases h1 with
    | start => exact le_rfl
    | step h1' h0' hp' => exact absurd (raise_reopens hx0 hcost hp' (hz _ h0')) (hz _ h0)

end Raise

end CompleteLoopRepairTree

#print axioms CompleteLoopRepairTree.Tech.of_plain
#print axioms CompleteLoopRepairTree.Y_pos
#print axioms CompleteLoopRepairTree.shareCost_ok
#print axioms CompleteLoopRepairTree.goodsCost_ok
#print axioms CompleteLoopRepairTree.covers_up
#print axioms CompleteLoopRepairTree.share_covers_iff
#print axioms CompleteLoopRepairTree.Y_scale
#print axioms CompleteLoopRepairTree.goods_survives
#print axioms CompleteLoopRepairTree.Y_le
#print axioms CompleteLoopRepairTree.resTop_mono
#print axioms CompleteLoopRepairTree.resTop_small
#print axioms CompleteLoopRepairTree.Kof_some
#print axioms CompleteLoopRepairTree.S_nonneg
#print axioms CompleteLoopRepairTree.Kof_nonneg
#print axioms CompleteLoopRepairTree.levy_le
#print axioms CompleteLoopRepairTree.run_capital
#print axioms CompleteLoopRepairTree.run_floor
#print axioms CompleteLoopRepairTree.fixed_cost_NEGATIVE
#print axioms CompleteLoopRepairTree.S_le
#print axioms CompleteLoopRepairTree.due_share
#print axioms CompleteLoopRepairTree.viable_iff_open
#print axioms CompleteLoopRepairTree.instAt_iff
#print axioms CompleteLoopRepairTree.event_on
#print axioms CompleteLoopRepairTree.rent_share
#print axioms CompleteLoopRepairTree.chain_on
#print axioms CompleteLoopRepairTree.reach_follows
#print axioms CompleteLoopRepairTree.tree_chain
#print axioms CompleteLoopRepairTree.full_chain_iff
#print axioms CompleteLoopRepairTree.node_exists
#print axioms CompleteLoopRepairTree.par_of_cons
#print axioms CompleteLoopRepairTree.repeat_run
#print axioms CompleteLoopRepairTree.fixed_levy_NEGATIVE
#print axioms CompleteLoopRepairTree.tree_survives
#print axioms CompleteLoopRepairTree.short_iff
#print axioms CompleteLoopRepairTree.raise_levy
#print axioms CompleteLoopRepairTree.raise_reopens_on
#print axioms CompleteLoopRepairTree.raise_reopens
#print axioms CompleteLoopRepairTree.raise_run
