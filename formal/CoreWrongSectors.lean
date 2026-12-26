/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreHits

/-!
# Capital that starts in the wrong sectors

`CoreSectors.sector_loop` starts with every sector's stock in the best proportions. Here the first stocks are any stocks above zero.

What a wrong start does: at the first date each sector works with the stock it has, and less is made than with the best stocks. At the
end of the date the next stocks are put together, and the core turns capital and the final good into each other one for one. So the
wrong start lasts one date. From the second date on every sector has its best stock.

## PROVED

- `left_le`: with stocks `k` that add up to `K`, output is the part `left` of what the best stocks would give. That is at most
  one, and below one as soon as one stock is not the best.
- `wrong_date`: the date with the wrong stocks. Each sector makes its good from its own stock, goods are used up by name, each stock is
  paid its own rate (`hire`), no firm of any size makes a profit, and all stocks together get capital's part of output.
- `wrong_loop`: the complete loop with no last date from such a start. `WrongStart` says what holds at the first date: output, the
  sectors, what each household has, and every use of output.
- `wrong_witness`: yearly numbers. Each of two sectors has half of all capital, where two thirds and one third would be best. At most 5% of the first
  date's output is lost.
- `mended_by_wear`: when only new capital can be placed and old stocks stay where they are, new capital in the best proportions leaves
  the part `(1 - δ) ^ t` of each gap after `t` dates.

## NEGATIVE

- `unlike_pay_NEGATIVE`: at the first date a unit of one stock is not paid what a unit of another is. Whoever holds claims on one
  sector alone is paid more or less than the others.
- `by_share_NEGATIVE`: when each stock grows in the same proportion as all capital, no wrong share is ever mended.

## Limits

- **Everybody holds the same part of every stock at the start.** Otherwise `unlike_pay_NEGATIVE` gives people unlike incomes at the
  first date, and that economy is **OPEN**.
- **A stock that is too large is turned back into the final good at its worth**, as everywhere in the core. If it can't be, the way
  back can take many dates (`mended_by_wear`), and prices, claims and votes on that way are **OPEN**.
- What is lost at the first date, with the institution's levy, stays within the core's bound on levies `lbar`. A start that loses more is not covered.
- At the first date the split of the institution's levy is given and not voted: claims bear capital's and compute's parts of output, and work
  bears its own.
- The core pays for new compute out of its rent, reckoned here at the output of the best stocks. At the first date the rent that is
  really earned is lower, so a part of new compute may be paid out of other income from claims.
- All stocks wear at one rate.

**Built on.** `CoreHits.hit_loop` with what the first date lacks in place of damage, and `CoreSectors.gross_made`, `final_gross` and
`no_sector_profit`. In `hit_loop` a loss is taken out of what the best stocks would make. `income_eq` shows that incomes come out as they do when
output is lower.
-/

namespace CoreWrongSectors

open Finset hiding mk
open CoreSectors CoreHits CoreFirms
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk
  CompleteLoopRepairTree CompleteLoopRepairInfinite CompleteLoopNodeRange
  CompleteLoopVoteTreeHouse CompleteLoopVoteTree CompleteLoopVoteTreeRange
  CompleteLoopVoteNode CompleteLoopVoteTreeChain CompleteLoopVoteTreeCut CompleteLoopVoteTreeJoin
  CompleteLoopVoteMarket CoreJointTuple
open CompleteLoopTreeRangeInfinite (ich ipar_ich)
open VotingRulesOnMenu (VotingRule)

variable {G : Type*} [Fintype G] [DecidableEq G]

/-! ## Sectors with the wrong stocks -/

section Net

variable (N : Net G) (k : G → ℝ) (K : ℝ)

/-- How much of its best stock sector `h` has, when all stocks add up to `K`. -/
noncomputable def fit (h : G) : ℝ := k h / (pK N h * K)

/-- **The network as it works with the stocks `k`.** A sector with the part `fit` of its best stock makes what one with its best
stock and a lower level would. -/
noncomputable def atStocks : Net G := { N with A := fun h => N.A h * fit N k K h ^ N.α h }

/-- **What wrong stocks leave of output**: one when each stock is the best one. -/
noncomputable def left : ℝ := Real.exp (∑ h, lam N h * N.α h * Real.log (fit N k K h))

variable {N k K}

theorem fit_pos [Nonempty G] (r : NetReg N) (hl : ∀ g, 0 < lam N g) (hK : 0 < K) (hk : ∀ h, 0 < k h) (h : G) :
    0 < fit N k K h := div_pos (hk h) (mul_pos ((parts r hl).1 h) hK)

theorem atStocks_reg [Nonempty G] (r : NetReg N) (hl : ∀ g, 0 < lam N g) (hK : 0 < K) (hk : ∀ h, 0 < k h) :
    NetReg (atStocks N k K) :=
  { r with A_pos := fun h => mul_pos (r.A_pos h) (Real.rpow_pos_of_pos (fit_pos r hl hK hk h) _) }

/-- A sector with the best stock at the lower level is the sector with its own stock. -/
theorem mk_atStocks [Nonempty G] (r : NetReg N) (hl : ∀ g, 0 < lam N g) (hK : 0 < K) (hk : ∀ h, 0 < k h) (h : G)
    {x : ℝ} (hx : 0 ≤ x) (l c : ℝ) (y : G → ℝ) :
    mk (atStocks N k K) h x l c y = mk N h (fit N k K h * x) l c y := by
  show N.A h * fit N k K h ^ N.α h * (x ^ N.α h * l ^ N.ω h * c ^ N.γ h * ∏ g, y g ^ N.M g h) = _
  unfold mk
  rw [Real.mul_rpow (fit_pos r hl hK hk h).le hx]; ring

theorem lvl_atStocks [Nonempty G] (r : NetReg N) (hl : ∀ g, 0 < lam N g) (hK : 0 < K) (hk : ∀ h, 0 < k h) :
    lvl (atStocks N k K) = left N k K * lvl N := by
  have h1 : ∀ h, uu (atStocks N k K) 1 1 1 h = uu N 1 1 1 h + N.α h * Real.log (fit N k K h) := fun h => by
    have hf := fit_pos r hl hK hk h
    have e : Real.log (N.A h * fit N k K h ^ N.α h) = Real.log (N.A h) + N.α h * Real.log (fit N k K h) := by
      rw [Real.log_mul (r.A_pos h).ne' (Real.rpow_pos_of_pos hf _).ne', Real.log_rpow hf]
    show Real.log (N.A h * fit N k K h ^ N.α h) + N.α h * Real.log (pK N h * 1) + N.ω h * Real.log (pL N h * 1)
      + N.γ h * Real.log (pC N h * 1) + ∑ g, N.M g h * Real.log (pM N g h) = _
    rw [e]; unfold uu; ring
  unfold left
  show Real.exp (∑ g, N.θ g * Real.log (N.θ g / lam N g) + ∑ h, lam N h * uu (atStocks N k K) 1 1 1 h) = _
  unfold lvl
  rw [← Real.exp_add]
  congr 1
  simp only [h1, mul_add]
  rw [sum_add_distrib, ← add_assoc, add_comm]
  congr 1
  exact sum_congr rfl fun h _ => by ring

/-- **Wrong stocks make less (PROVED).** With the same capital in all, output is at most what the best stocks give, and
less if any stock is not the best one. -/
theorem left_le [Nonempty G] (r : NetReg N) (hl : ∀ g, 0 < lam N g) (hK : 0 < K) (hk : ∀ h, 0 < k h)
    (hs : ∑ h, k h = K) : 0 < left N k K ∧ left N k K ≤ 1 ∧
      ((∃ h, k h ≠ pK N h * K) → left N k K < 1) := by
  have hp := (parts r hl).1
  have hf := fit_pos r hl hK hk
  have hw : ∀ h, 0 < lam N h * N.α h := fun h => mul_pos (hl h) (r.α_pos h)
  have h0 : ∑ h, lam N h * N.α h * (fit N k K h - 1) = 0 := by
    have e : ∀ h, lam N h * N.α h * (fit N k K h - 1) = sα N * (k h / K) - lam N h * N.α h := fun h => by
      have h1 := sα_pos r hl
      have h2 := hw h
      have h3 : lam N h ≠ 0 := (hl h).ne'
      have h4 : N.α h ≠ 0 := (r.α_pos h).ne'
      unfold fit pK
      field_simp
    simp only [e]
    rw [sum_sub_distrib, ← mul_sum, ← sum_div, hs, div_self hK.ne', mul_one]
    exact sub_self _
  have hle : ∀ h, lam N h * N.α h * Real.log (fit N k K h) ≤ lam N h * N.α h * (fit N k K h - 1) :=
    fun h => mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (hf h)) (hw h).le
  refine ⟨Real.exp_pos _, ?_, fun ⟨h, hne⟩ => ?_⟩
  · unfold left
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.2 ((sum_le_sum fun h _ => hle h).trans h0.le)
  · unfold left
    rw [← Real.exp_zero]
    refine Real.exp_lt_exp.2 (lt_of_lt_of_eq (sum_lt_sum (fun h _ => hle h) ⟨h, mem_univ h, ?_⟩) h0)
    refine mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (hf h) fun e => hne ?_) (hw h)
    exact (div_eq_one_iff_eq (mul_pos (hp h) hK).ne').1 e

/-- What a unit of the stock of sector `g` is paid when output is `Y`. -/
noncomputable def hire (N : Net G) (k : G → ℝ) (Y : ℝ) (g : G) : ℝ := sα N * pK N g * Y / k g

/-- **NEGATIVE: claims on single stocks don't pay the same (PROVED).** When one sector has more of its best stock than another, a unit of the
one's stock is paid less than a unit of the other's. -/
theorem unlike_pay_NEGATIVE [Nonempty G] (r : NetReg N) (hl : ∀ g, 0 < lam N g) (hK : 0 < K) (hk : ∀ h, 0 < k h)
    {Y : ℝ} (hY : 0 < Y) {g g' : G} (h : fit N k K g' < fit N k K g) : hire N k Y g < hire N k Y g' := by
  have hp := (parts r hl).1
  have e : ∀ i, hire N k Y i = sα N * Y / K / fit N k K i := fun i => by
    have := (hp i).ne'
    have := (hk i).ne'
    unfold hire fit; field_simp
  rw [e, e]
  exact div_lt_div_of_pos_left (div_pos (mul_pos (sα_pos r hl) hY) hK) (fit_pos r hl hK hk g') h

/-- **The date with the wrong stocks**: sectors with stocks `k`, labour `L`, compute `C`, and output `Y` of the final good. -/
structure WrongDate (N : Net G) (k : G → ℝ) (K L C Y : ℝ) : Prop where
  /-- each sector makes its good from its own stock -/
  makes : ∀ g, gross (atStocks N k K) K L C g = mk N g (k g) (pL N g * L) (pC N g * C)
    fun h => inter (atStocks N k K) K L C h g
  /-- each good is used up in making goods and in the final good -/
  goods : ∀ g, gross (atStocks N k K) K L C g
    = ∑ h, inter (atStocks N k K) K L C g h + toFinal (atStocks N k K) K L C g
  /-- the final good put together from them is `Y` -/
  output : final N.θ (toFinal (atStocks N k K) K L C) = Y
  /-- each stock is paid its own rate, and no firm of any size makes a profit -/
  firms : ∀ g (x l c : ℝ) (y : G → ℝ), 0 ≤ x → 0 ≤ l → 0 ≤ c → (∀ h, 0 ≤ y h) →
    price (atStocks N k K) Y K L C g * mk N g x l c y ≤ hire N k Y g * x + sω N * Y / L * l + sγ N * Y / C * c
      + ∑ h, price (atStocks N k K) Y K L C h * y h
  /-- all stocks together are paid capital's part of output -/
  paid : ∑ g, hire N k Y g * k g = sα N * Y

/-- **A date with the wrong stocks (PROVED).** -/
theorem wrong_date [Nonempty G] (r : NetReg N) (hl : ∀ g, 0 < lam N g) {L C : ℝ} (hK : 0 < K) (hL : 0 < L)
    (hC : 0 < C) (hk : ∀ h, 0 < k h) :
    WrongDate N k K L C (left N k K * make (lvl N) (sα N) (sω N) (sγ N) K L C) := by
  have r' := atStocks_reg r hl hK hk
  have hp := (parts r hl).1
  have hY : final N.θ (toFinal (atStocks N k K) K L C)
      = left N k K * make (lvl N) (sα N) (sω N) (sγ N) K L C := by
    rw [show final N.θ (toFinal (atStocks N k K) K L C)
      = make (lvl (atStocks N k K)) (sα N) (sω N) (sγ N) K L C from final_gross r' hl hK hL hC,
      lvl_atStocks r hl hK hk]
    unfold make; ring
  have hY0 : 0 < left N k K * make (lvl N) (sα N) (sω N) (sγ N) K L C :=
    mul_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) (mul_pos (mul_pos (Real.rpow_pos_of_pos hK _)
      (Real.rpow_pos_of_pos hL _)) (Real.rpow_pos_of_pos hC _)))
  refine ⟨fun g => ?_, fun g => gross_used r' hl K L C g, hY, fun g x l c y hx hl' hc hy => ?_, ?_⟩
  · have h1 := gross_made r' hl hK hL hC g
    rw [show pK (atStocks N k K) g = pK N g from rfl, mk_atStocks r hl hK hk g (mul_pos (hp g) hK).le,
      show fit N k K g * (pK N g * K) = k g from div_mul_cancel₀ _ (mul_pos (hp g) hK).ne'] at h1
    exact h1
  · have hf := fit_pos r hl hK hk g
    have h1 := (no_sector_profit r' hl hY0 hK hL hC g).1 (x / fit N k K g) l c y (div_nonneg hx hf.le) hl' hc hy
    rw [mk_atStocks r hl hK hk g (div_nonneg hx hf.le), mul_div_cancel₀ _ hf.ne'] at h1
    refine h1.trans (le_of_eq ?_)
    have e : sα (atStocks N k K) * (left N k K * make (lvl N) (sα N) (sω N) (sγ N) K L C) / K * (x / fit N k K g)
        = hire N k (left N k K * make (lvl N) (sα N) (sω N) (sγ N) K L C) g * x := by
      show sα N * _ / K * _ = _
      have := (hp g).ne'
      have := (hk g).ne'
      unfold hire fit; field_simp
    rw [e]; rfl
  · have e : ∀ g, hire N k (left N k K * make (lvl N) (sα N) (sω N) (sγ N) K L C) g * k g
        = pK N g * (sα N * (left N k K * make (lvl N) (sα N) (sω N) (sγ N) K L C)) := fun g => by
      unfold hire; rw [div_mul_cancel₀ _ (hk g).ne']; ring
    simp only [e]
    rw [← sum_mul, (parts r hl).2.2.2.1, one_mul]

/-! ### Stocks that can't be moved -/

section Stay

variable {x : ℕ → G → ℝ} {Kt It : ℕ → ℝ} {δ : ℝ}

omit [Fintype G] [DecidableEq G] in
/-- **Wear mends a wrong start slowly (PROVED).** Old stocks stay where they are and wear at the rate `δ`, and sector `g` gets the part `p g`
of each date's new capital. After `t` dates the gap between its stock and that part of all capital is `(1 - δ) ^ t` times the
first one. -/
theorem mended_by_wear {p : G → ℝ} (hx : ∀ t g, x (t + 1) g = (1 - δ) * x t g + p g * It t)
    (hK : ∀ t, Kt (t + 1) = (1 - δ) * Kt t + It t) (t : ℕ) (g : G) :
    x t g - p g * Kt t = (1 - δ) ^ t * (x 0 g - p g * Kt 0) := by
  induction t with
  | zero => simp
  | succ t ih => rw [hx, hK, pow_succ]; linear_combination (1 - δ) * ih

omit [Fintype G] [DecidableEq G] in
/-- **NEGATIVE: growth by present shares mends nothing (PROVED).** -/
theorem by_share_NEGATIVE (hx : ∀ t g, x (t + 1) g = Kt (t + 1) / Kt t * x t g) (hK : ∀ t, Kt t ≠ 0) (t : ℕ) (g : G) :
    x t g / Kt t = x 0 g / Kt 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← ih, hx]
    have := hK t
    have := hK (t + 1)
    field_simp

end Stay

end Net

/-! ## The loop from a wrong start -/

section Loop

universe u

variable {S : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  [DecidableEq J] {e : S → Disturbance} {x0 : InstitutionalState} {f : LevyRule S}
  {P : List S → S → ℝ} {D : VData I κ J} {u lbar : ℝ} {n : ℕ} {N : Net G} {k0 : G → ℝ}

/-- The first date. -/
def start : IHist S := ⟨0, Fin.elim0⟩

/-- **What the first date lacks**, as a part of what the best stocks would give: one less `left`, given to the sectors by their parts.
After the first date nothing is lacking. -/
noncomputable def lack (N : Net G) (k0 : G → ℝ) (K0 : ℝ) (m : IHist S) (g : G) : ℝ :=
  if m.1 = 0 then pK N g * (1 - left N k0 K0) else 0

/-- **The ballot**: at the first date it leaves one split, `t`, and at every other date it is that of the core. -/
def atFirst (t v : ℝ) (m : IHist S) : ℝ := if m.1 = 0 then t else v

/-- The core with that ballot at the first date. -/
theorem first_data {ℓ : I → ℝ} {tlo thi t : ℝ} {R : VotingRule I} {kap : IHist S → ℝ} (ht : t ∈ Set.Icc tlo thi) :
    NodeData ℓ tlo thi R (itree S) kap 1 (fun j _ => ℓ j) (atFirst t tlo) (atFirst t thi) fun _ => R where
  lq_pos := one_pos
  lq_le := le_rfl
  lab_low := fun _ _ => (one_mul _).le
  lab_sum := fun h _ => h
  lab_shut := fun _ _ _ _ _ => le_rfl
  lo_ge := fun m => by unfold atFirst; split_ifs; exacts [ht.1, le_rfl]
  lo_le := fun h m => by unfold atFirst; split_ifs; exacts [le_rfl, h]
  hi_le := fun m => by unfold atFirst; split_ifs; exacts [ht.2, le_rfl]
  quota := fun h _ => h
  cont := fun h _ j => h j

/-- **The first date, with capital in the wrong sectors.** `V` is the core that the proof uses, `Y` the output there is, `C` the
compute that is used and `ℓ` the institution's levy, as a part of what the best stocks would give. -/
structure WrongStart (N : Net G) (k0 : G → ℝ) (V : VTree (IHist S) I κ J) (z : Plan (IHist S)) (a : I → IHist S → ℝ)
    (Y C lev : ℝ) : Prop where
  /-- output is the part `left` of what the best stocks would give, with the same labour and compute -/
  output : 0 < Y ∧ Y = left N k0 V.P.K0 * yN V plain z start
  /-- what each sector does with the stock it has -/
  sectors : WrongDate N k0 V.P.K0 V.P.Lbar C Y
  /-- firms want all the compute that is used: it earns at least its running cost -/
  compute : 0 ≤ sγ N * Y - V.prod.uc * C
  /-- what a household has: its part of all claims in what capital and compute earn, less what is invested, with the
  capital that wear leaves, and its wages, less its part of the levy -/
  income : ∀ j, (nums V plain z).1 start * (V.x0 j * V.P.K0) + (nums V plain z).2 j start
    = V.x0 j * (sα N * Y + (sγ N * Y - V.prod.uc * C) - iN V plain z start + (1 - V.P.δ) * V.P.K0)
      + V.ℓ j * (sω N * Y)
      - ((sα N + sγ N) * V.x0 j + sω N * V.ℓ j) * (lev * yN V plain z start)
  /-- output is used up by named uses. What a sector gets new is its best stock of the next date's capital, less what wear
  leaves of the stock it has. -/
  uses : ∑ j, eats V z a j start + ∑ g, (pK N g * z start 0 - (1 - V.P.δ) * k0 g) + iN V plain z start
    + lev * yN V plain z start + V.prod.uc * C = Y

theorem income_eq (x l α γ ω Y q lev R i K : ℝ) (h : ω = 1 - α - γ) :
    x * (α * Y + (γ * Y - R - i) + K) + l * ((1 - α - γ) * Y)
        - (x * ((α + γ) * ((lev + (1 - q)) * Y)) + l * ((1 - (α + γ)) * ((lev + (1 - q)) * Y)))
      = x * (α * (q * Y) + (γ * (q * Y) - R) - i + K) + l * (ω * (q * Y))
        - ((α + γ) * x + ω * l) * (lev * Y) := by
  rw [h]; ring

/-- When firms want compute `C`, they want less of it too. -/
theorem less_compute {q γ α ω A K L c C uc : ℝ} (hq : 0 < q) (hγ : 0 < γ) (hγ1 : γ < 1) (hA : 0 < A) (hK : 0 < K)
    (hL : 0 < L) (hc : 0 < c) (hcC : c ≤ C) (h : uc * C ≤ γ * (q * make A α ω γ K L C)) :
    uc * c ≤ γ * (q * make A α ω γ K L c) := by
  have hC := hc.trans_le hcC
  have e : ∀ x, 0 < x → γ * (q * make A α ω γ K L x) = γ * (q * (A * (K ^ α * L ^ ω))) * x ^ (γ - 1) * x :=
    fun x hx => by
      have h1 : x ^ γ = x ^ (γ - 1) * x := by rw [← Real.rpow_add_one hx.ne', sub_add_cancel]
      unfold make; rw [h1]; ring
  rw [e C hC] at h
  rw [e c hc]
  have h1 := le_of_mul_le_mul_right h hC
  have h2 : 0 ≤ γ * (q * (A * (K ^ α * L ^ ω))) := by positivity
  exact mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hc hcC (by linarith)) h2)) hc.le

/-- **The loop with capital in the wrong sectors at the start.** -/
structure WrongLoop (N : Net G) (k0 : G → ℝ) (e : S → Disturbance) (x0 : InstitutionalState) (f : LevyRule S)
    (P : List S → S → ℝ) (u : ℝ) (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ) [Fintype S] :
    Prop where
  votes : W.VoteEq c z a
  chain : ∀ m, NodeChain (itree S) ihl e x0 f P (W.full c) z a m
  first : WrongStart N k0 (W.full c) z a (left N k0 W.P.K0 * yN (W.full c) plain z start) (used (W.full c) z start)
    (levyAt e x0 f (ihl (start (S := S))) * u)
  /-- from the second date on every sector has its best stock -/
  later : ∀ m : IHist S, m.1 ≠ 0 → SectorNode N (W.full c) z a m

variable [Fintype S]

/-- **The complete loop from a wrong start (PROVED).** Take the conditions of `CoreSectors.sector_loop`, any first stocks `k0` above
zero that add up to the first capital, and three more conditions. What the first date lacks, with the levy, is within `lbar`. The ballot
allows the split that the first date has. Firms want all the compute there is at the start. Then there is a vote equilibrium with
no last date in which the first date is `WrongStart` and from the second date on every sector has its best stock. -/
theorem wrong_loop [Nonempty G] [DecidableEq S] [Nonempty S] [Nonempty I]
    (r : NetReg N) (hl : ∀ g, 0 < lam N g) (b : VoteBase D lbar) (hc : D.thi * lbar < sα N)
    (hw : (1 - D.tlo) * lbar < sω N)
    (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1) (hu : 0 ≤ u)
    (hx0 : InstitutionalViability x0) (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hrow : ∀ m, row (itree S) (fun m => switchAt e x0 f (ihl m)) m ≤ n)
    (hk : ∀ g, 0 < k0 g) (hs : ∑ g, k0 g = D.P.K0) (ht : sα N + sγ N ∈ Set.Icc D.tlo D.thi)
    (hfirst : (levyAt e x0 f (ihl (start (S := S))) : ℝ) * u + (1 - left N k0 D.P.K0) ≤ lbar)
    (hlev : ∀ m : IHist S, (levyAt e x0 f (ihl m) : ℝ) * u ≤ lbar)
    (hcomp : (netD N D).prod.uc * capTot D.P
      ≤ sγ N * (left N k0 D.P.K0 * make (lvl N) (sα N) (sω N) (sγ N) D.P.K0 D.P.Lbar (capTot D.P))) :
    ∃ (m0 M cT ch : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ), 0 < m0 ∧ 0 < cT ∧
      WrongLoop N k0 e x0 f P u (hitOn e x0 f P (netD N D) u (lack N k0 D.P.K0)
        (first_data (ℓ := (netD N D).ℓ) (R := (netD N D).rule) ht)) cT z a ∧
      (∀ m, m0 ≤ z m 0 ∧ z m 0 ≤ M) ∧ ∀ m, cT ≤ z m 1 ∧ z m 1 ≤ ch := by
  have hK0 : 0 < D.P.K0 := b.reg.K0_pos
  obtain ⟨p1, -, -, p4, -, -⟩ := parts r hl
  obtain ⟨hq0, hq1, -⟩ := left_le r hl hK0 hk hs
  obtain ⟨m0, M, cT, ch, s, h1, h2, -, H⟩ := hit_loop (e := e) (f := f) (P := P) r hl b hc hw hj hu hx0 hP hP1 hrow
    (first_data (ℓ := (netD N D).ℓ) (R := (netD N D).rule) (kap := fun m => switchAt e x0 f (ihl m)) ht)
  have hsum : ∀ m : IHist S, ∑ g, lack N k0 D.P.K0 m g = if m.1 = 0 then 1 - left N k0 D.P.K0 else 0 := fun m => by
    unfold lack
    split_ifs
    · rw [← sum_mul, p4, one_mul]
    · exact sum_const_zero
  obtain ⟨z, a, hL, hb1, hb2, -⟩ := H (lack N k0 D.P.K0) (fun m g => by
      unfold lack; split_ifs
      · exact mul_nonneg (p1 g).le (sub_nonneg.2 hq1)
      · exact le_rfl) (fun m => by
      rw [hsum]; split_ifs with h0
      · have : m = start := by
          obtain ⟨t, h⟩ := m; obtain rfl : t = 0 := h0
          unfold start; congr 1; funext i; exact i.elim0
        rw [this]; exact hfirst
      · rw [add_zero]; exact hlev m)
  refine ⟨m0, M, cT, ch, z, a, h1, h2, ⟨hL.votes, hL.chain, ?_, fun m _ => (hL.hits m).sectors⟩, hb1, hb2⟩
  set W := hitOn e x0 f P (netD N D) u (lack N k0 D.P.K0)
    (first_data (ℓ := (netD N D).ℓ) (R := (netD N D).rule) (kap := fun m => switchAt e x0 f (ihl m)) ht) with hW
  set V := W.full cT with hV
  have hb := net_base r hl b hc hw
  have hn := (hL.chain start).1
  have hsec := (hL.hits start).sectors
  have hK : kN V plain z start = D.P.K0 := rfl
  have hu0 : 0 < used V z start := lt_min (hb.mreg.D_pos hn.owned.1) hn.room
  have hY : 0 < yN V plain z start := hb.mreg.Y_pos hn.room hn.owned.1
  have hlam : V.lam start = levyAt e x0 f (ihl (start (S := S))) * u + (1 - left N k0 D.P.K0) := by
    show _ + ∑ g, lack N k0 D.P.K0 start g = _
    rw [hsum]; rfl
  have hτ : z start 2 = sα N + sγ N := by
    have h3 := hL.votes.split_mem start
    exact le_antisymm h3.2 h3.1
  have hso := shares_one r
  have hmake : make (lvl N) (sα N) (sω N) (sγ N) D.P.K0 D.P.Lbar (used V z start) = yN V plain z start := by
    rw [← final_gross r hl hK0 b.reg.Lbar_pos hu0]; exact hsec.output
  have hrn : rnN V plain z start = sγ N * yN V plain z start - V.prod.uc * used V z start :=
    hb.mreg.rn_eq hn.room hn.owned.1
  have hx : ∀ j, xN V plain z a start j = D.x0 j := fun j => mul_div_cancel_right₀ _ hK0.ne'
  refine ⟨⟨mul_pos hq0 hY, rfl⟩, ?_, ?_, fun j => ?_, ?_⟩
  · have h3 := wrong_date r hl hK0 b.reg.Lbar_pos hu0 hk
    rw [hmake] at h3
    exact h3
  · rw [← hmake]
    exact sub_nonneg.2 (less_compute hq0 (sγ_pos r hl) (by linarith [sα_pos r hl, sω_pos r hl]) (Real.exp_pos _) hK0
      b.reg.Lbar_pos hu0 (min_le_right _ _) hcomp)
  · have h3 := hn.dues.2.2 j
    refine h3.trans ?_
    unfold CompleteLoopVoteTreeChain.gross owes
    rw [hx, hlam, hτ, hrn, hK]
    exact income_eq (D.x0 j) (D.ℓ j) (sα N) (sγ N) (sω N) (yN V plain z start) (left N k0 D.P.K0) _ _ _ _ (by linarith)
  · have h3 := hn.goods
    rw [hlam, hK] at h3
    have h4 : ∑ g, (pK N g * z start 0 - (1 - V.P.δ) * k0 g) = z start 0 - (1 - V.P.δ) * D.P.K0 := by
      rw [sum_sub_distrib, ← sum_mul, p4, ← mul_sum, hs, one_mul]
    rw [h4]
    change _ = left N k0 D.P.K0 * _
    unfold used
    change _ + V.prod.uc * min (V.prod.D D.P.K0) (cap V z start) = _
    linarith

end Loop

/-! ## Witness at yearly numbers -/

section Witness

open CompleteLoopTreeRangeWitness CompleteLoopVoteTreeWitness CompleteLoopCapitalRange CompleteLoopRepairLedger
  CompleteLoopVoteTight

/-- Half of all capital in each sector. The best stocks are two thirds and one third. -/
noncomputable def evenK : Fin 2 → ℝ := fun _ => ownD.P.K0 / 2

theorem even_fit : fit twoN evenK ownD.P.K0 0 = 3 / 4 ∧ fit twoN evenK ownD.P.K0 1 = 3 / 2 := by
  obtain ⟨-, -, -, h4, h5⟩ := twoN_parts
  have hK : ownD.P.K0 ≠ 0 := ownD_base.reg.K0_pos.ne'
  constructor
  · unfold fit evenK; rw [h4]; field_simp; norm_num
  · unfold fit evenK; rw [h5]; field_simp

/-- At most 5% of output is lost. -/
theorem even_left : 19 / 20 ≤ left twoN evenK ownD.P.K0 := by
  have h1 : (1 : ℝ) - (3 / 4)⁻¹ ≤ Real.log (3 / 4) := Real.one_sub_inv_le_log_of_pos (by norm_num)
  have h2 : (1 : ℝ) - (3 / 2)⁻¹ ≤ Real.log (3 / 2) := Real.one_sub_inv_le_log_of_pos (by norm_num)
  have h3 : -(1 / 24 : ℝ) ≤ ∑ h, lam twoN h * twoN.α h * Real.log (fit twoN evenK ownD.P.K0 h) := by
    rw [Fin.sum_univ_two, even_fit.1, even_fit.2, twoN_lam]
    norm_num [twoN] at h1 h2 ⊢
    linarith
  unfold left
  linarith [Real.add_one_le_exp (∑ h, lam twoN h * twoN.α h * Real.log (fit twoN evenK ownD.P.K0 h))]

theorem twoN_lvl : 32 / 3 ≤ lvl twoN := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := twoN_parts
  have a0 : pL twoN 0 = 4 / 5 := by unfold pL; rw [h2, twoN_lam]; norm_num [twoN]
  have a1 : pL twoN 1 = 1 / 5 := by unfold pL; rw [h2, twoN_lam]; norm_num [twoN]
  have b0 : pC twoN 0 = 4 / 5 := by unfold pC; rw [h3, twoN_lam]; norm_num [twoN]
  have b1 : pC twoN 1 = 1 / 5 := by unfold pC; rw [h3, twoN_lam]; norm_num [twoN]
  have m1 : pM twoN 1 0 = 1 := by unfold pM; rw [twoN_lam]; norm_num [twoN]
  have l1 : (1 : ℝ) - (2 / 3)⁻¹ ≤ Real.log (2 / 3) := Real.one_sub_inv_le_log_of_pos (by norm_num)
  have l2 : (1 : ℝ) - (1 / 3)⁻¹ ≤ Real.log (1 / 3) := Real.one_sub_inv_le_log_of_pos (by norm_num)
  have l3 : (1 : ℝ) - (4 / 5)⁻¹ ≤ Real.log (4 / 5) := Real.one_sub_inv_le_log_of_pos (by norm_num)
  have l4 : (1 : ℝ) - (1 / 5)⁻¹ ≤ Real.log (1 / 5) := Real.one_sub_inv_le_log_of_pos (by norm_num)
  have e16 : Real.log 16 * (5 / 4) = Real.log 32 := by
    rw [show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow, Real.log_pow]
    push_cast; ring
  have key : Real.log 32 - 1 ≤ ∑ g, twoN.θ g * Real.log (twoN.θ g / lam twoN g)
      + ∑ h, lam twoN h * uu twoN 1 1 1 h := by
    unfold uu
    simp only [Fin.sum_univ_two, h4, h5, a0, a1, b0, b1, m1, twoN_lam]
    norm_num [twoN] at l1 l2 l3 l4 e16 ⊢
    linarith
  have h32 : Real.exp (Real.log 32 - 1) = 32 / Real.exp 1 := by
    rw [Real.exp_sub, Real.exp_log (by norm_num)]
  refine le_trans ?_ (Real.exp_le_exp.2 key)
  rw [h32]
  exact div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])

/-- Firms want all the compute there is at the start. -/
theorem even_compute : (netD twoN ownD).prod.uc * capTot ownD.P ≤ sγ twoN * (left twoN evenK ownD.P.K0
    * make (lvl twoN) (sα twoN) (sω twoN) (sγ twoN) ownD.P.K0 ownD.P.Lbar (capTot ownD.P)) := by
  obtain ⟨h1, h2, h3, -⟩ := twoN_parts
  have hu : (netD twoN ownD).prod.uc = 4 := by
    simp [netD, netP, fixedL, uc, JointComputeFactorChoice.unitCost, ownD, yearD, scarceP, ordP, witY]
  have hc : capTot ownD.P = 1 / 4 := year_start.1
  have hK : ownD.P.K0 = 64 := rfl
  have hL : ownD.P.Lbar = 1 := rfl
  have k1 : (4 : ℝ) ≤ (64 : ℝ) ^ (3 / 8 : ℝ) := by
    calc (4 : ℝ) = (64 : ℝ) ^ (1 / 3 : ℝ) := by
          rw [show (64 : ℝ) = 4 ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have k2 : (1 / 2 : ℝ) ≤ (1 / 4 : ℝ) ^ (5 / 64 : ℝ) := by
    calc (1 / 2 : ℝ) = (1 / 4 : ℝ) ^ (1 / 2 : ℝ) := by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
  rw [hu, hc, hK, hL, h1, h2, h3]
  unfold make
  rw [Real.one_rpow, mul_one]
  have m1 : (4 * (1 / 2) : ℝ) ≤ (64 : ℝ) ^ (3 / 8 : ℝ) * (1 / 4 : ℝ) ^ (5 / 64 : ℝ) :=
    mul_le_mul k1 k2 (by norm_num) (by positivity)
  have m2 : (32 / 3 * (4 * (1 / 2)) : ℝ) ≤ lvl twoN * ((64 : ℝ) ^ (3 / 8 : ℝ) * (1 / 4 : ℝ) ^ (5 / 64 : ℝ)) :=
    mul_le_mul twoN_lvl m1 (by norm_num) (Real.exp_pos _).le
  have m3 : (19 / 20 * (32 / 3 * (4 * (1 / 2))) : ℝ) ≤ left twoN evenK 64
      * (lvl twoN * ((64 : ℝ) ^ (3 / 8 : ℝ) * (1 / 4 : ℝ) ^ (5 / 64 : ℝ))) :=
    mul_le_mul even_left m2 (by norm_num) (Real.exp_pos _).le
  linarith

theorem ownD_wide : VoteBase ownD (3 / 25) :=
  { ownD_base with
    lbar_nonneg := by norm_num
    cap_ok := by norm_num [ownD, yearD, fixedL, scarceP, ordP]
    wage_ok := by norm_num [ownD, yearD, fixedL, scarceP, ordP] }

/-- **Witness (PROVED).** Yearly numbers. Two sectors start with half of all capital each, where two thirds and one third would be best. At
the first date less is made than with the best stocks, but at least 95% of it. The loop goes on from there with no last date, and
from the second date on both sectors have their best stock. A shock that takes the institution's money has chance
`1/4` after every history. -/
theorem wrong_witness : ∃ (t : (sα twoN + sγ twoN) ∈ Set.Icc (netD twoN ownD).tlo (netD twoN ownD).thi)
    (cT : ℝ) (z : Plan (IHist Bool)) (a : Fin 2 → IHist Bool → ℝ),
    WrongLoop twoN evenK shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP (1 / 10000)
      (hitOn shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP (netD twoN ownD) (1 / 10000)
        (lack twoN evenK ownD.P.K0) (first_data (ℓ := (netD twoN ownD).ℓ) (R := (netD twoN ownD).rule) t)) cT z a ∧
    19 / 20 ≤ left twoN evenK ownD.P.K0 ∧ left twoN evenK ownD.P.K0 < 1 := by
  obtain ⟨h1, h2, h3, h4, -⟩ := twoN_parts
  have hv := canonical_institutional_viability
  have hP : ∀ (h : List Bool) (s : Bool), 0 < cutP h s := fun _ s => by cases s <;> norm_num [cutP]
  have hk : ∀ g, 0 < evenK g := fun _ => half_pos ownD_base.reg.K0_pos
  have hs : ∑ g, evenK g = ownD.P.K0 := by rw [Fin.sum_univ_two]; unfold evenK; ring
  have ht : sα twoN + sγ twoN ∈ Set.Icc ownD.tlo ownD.thi := by
    rw [h1, h3]; constructor <;> norm_num [ownD, yearD]
  have hlev : ∀ m : IHist Bool, (levyAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState)
      (ihl m) : ℝ) * (1 / 10000) ≤ 1 / 50 := fun m => by
    have h1 : levyAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) (ihl m) ≤ 200 := by
      show (if _ then 2 * 100 else 100) ≤ 200
      split_ifs <;> norm_num
    have h2 : (levyAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) (ihl m) : ℝ) ≤ 200 := by
      exact_mod_cast h1
    linarith
  obtain ⟨m0, M, cT, ch, z, a, -, -, hW, -⟩ := wrong_loop (S := Bool) (e := shock) (x0 := canonicalInstitutionalState)
    (P := cutP) (u := 1 / 10000) (f := tightRule canonicalInstitutionalState) (n := 1) (lbar := 3 / 25) twoN_reg twoN_pos
    ownD_wide (by rw [h1]; norm_num [ownD, yearD]) (by rw [h2]; norm_num [ownD, yearD])
    (fun j => Or.inl (by show (0 : ℝ) < 1 / 2; norm_num)) (by norm_num) hv hP (fun _ => by norm_num [cutP])
    (raise_row_inf hP hv fun h s _ hc => ((tight_stock hv canonical_tight.1
      (fun s => by cases s <;> decide) h).2.2.2 s).2 hc) hk hs ht
    (by linarith [hlev start, even_left]) (fun m => (hlev m).trans (by norm_num)) even_compute
  refine ⟨ht, cT, z, a, hW, even_left, (left_le twoN_reg twoN_pos ownD_base.reg.K0_pos hk hs).2.2 ⟨0, ?_⟩⟩
  intro h
  have h5 := even_fit.1
  unfold fit at h5
  rw [h, div_self (mul_pos ((parts twoN_reg twoN_pos).1 0) ownD_base.reg.K0_pos).ne'] at h5
  norm_num at h5

end Witness

end CoreWrongSectors

#print axioms CoreWrongSectors.fit_pos
#print axioms CoreWrongSectors.atStocks_reg
#print axioms CoreWrongSectors.mk_atStocks
#print axioms CoreWrongSectors.lvl_atStocks
#print axioms CoreWrongSectors.left_le
#print axioms CoreWrongSectors.unlike_pay_NEGATIVE
#print axioms CoreWrongSectors.wrong_date
#print axioms CoreWrongSectors.mended_by_wear
#print axioms CoreWrongSectors.by_share_NEGATIVE
#print axioms CoreWrongSectors.first_data
#print axioms CoreWrongSectors.income_eq
#print axioms CoreWrongSectors.less_compute
#print axioms CoreWrongSectors.wrong_loop
#print axioms CoreWrongSectors.even_fit
#print axioms CoreWrongSectors.even_left
#print axioms CoreWrongSectors.twoN_lvl
#print axioms CoreWrongSectors.even_compute
#print axioms CoreWrongSectors.ownD_wide
#print axioms CoreWrongSectors.wrong_witness
