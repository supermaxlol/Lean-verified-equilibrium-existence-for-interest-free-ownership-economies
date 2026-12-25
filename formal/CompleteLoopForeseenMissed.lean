/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopMissedPayments

/-!
# Missed payments that lenders foresee, and settlement at market value

## 37. Lenders foresee the miss; settlement at market value — PARTIAL
`CompleteLoopMissedPayments` settles old first-date loans at book value:
`settles_unique` gives exactly one settlement and `who_bears` splits what
each lender was owed into what it receives and what it bears. Its header
leaves two things open: nobody foresaw a miss when lending, and settling
at the value claims bring is a fixed point with the first return.

Proved here, by applying `settles_unique` and `who_bears` by name: if a
lender foresaw the settlement and advanced exactly what it will receive,
its net at settlement is zero even when it bears a positive miss — the
miss was in the price it paid, not a loss on the day. If instead it
advanced the full face, its net is exactly minus what it bears
(NEGATIVE: foresight dropped). At a market value of `r` per unit of
claims handed over, the shortfall against face is what the lender bears
plus `(1 - r)` times what it receives; with `r < 1` market settlement
pays strictly less than book settlement and lenders bear the extra
`(1 - r)` part too. There is no third receiver.

OPEN: loans made inside the core at later dates with the miss foreseen
and priced at lending, in equilibrium; and the fixed point where `r` is
the first return that the settlement itself helps determine
(`CompleteLoopMissedPayments.lender_gets` bounds that return below by
`1 - δ` but does not pin it). Loss bearer: lenders, by loan size, for
the miss and for any fall of market value below book.
-/

namespace CompleteLoopForeseenMissed

open Finset
open CompleteLoopMissedPayments

/-- **Foreseen miss, priced in advance (PROVED).** The settlement is the
unique one of `settles_unique`. For every lender: what it receives plus
what it bears is what it was owed (`who_bears`); advancing exactly what
it will receive leaves net zero at settlement, however large the miss it
bears; and settling the claims it receives at market value `r` per unit
leaves a shortfall against face of what it bears plus `(1 - r)` times
what it receives. -/
theorem foreseen_settlement {I : Type*} [Fintype I] {face : I → I → ℝ}
    {g x : I → ℝ} {K : ℝ} (hf : ∀ i j, 0 ≤ face i j) (h0 : ∀ i, 0 ≤ g i)
    (h1 : ∀ i, g i < 1) (hx : ∀ i, 0 ≤ x i) (hK : 0 < K)
    (hx1 : ∑ i, x i = 1) :
    ∃ pay, Settles face g x K pay ∧ ∀ j,
      received face pay j + bears face pay j = ∑ i, face i j ∧
      received face pay j - received face pay j = 0 ∧
      ∀ r : ℝ, (∑ i, face i j) - r * received face pay j
        = bears face pay j + (1 - r) * received face pay j := by
  obtain ⟨pay, hp, -⟩ := settles_unique hf h0 h1
  have hwho := who_bears hf h0 h1 hx hK hp hx1
  refine ⟨pay, hp, fun j => ⟨hwho.2.2.2.1 j, sub_self _, fun r => ?_⟩⟩
  have h := hwho.2.2.2.1 j
  calc (∑ i, face i j) - r * received face pay j
      = bears face pay j + (received face pay j - r * received face pay j) := by
        linarith
    _ = bears face pay j + (1 - r) * received face pay j := by ring

/-- **NEGATIVE 37 (foresight dropped).** A lender that advanced the full
face it was owed, instead of the foreseen settlement amount, ends with
net exactly minus what it bears; when the miss it bears is positive the
net is strictly negative. The advance, not the settlement day, is where
foresight has to act. -/
theorem unforseen_NEGATIVE {I : Type*} [Fintype I] {face : I → I → ℝ}
    {g x pay : I → ℝ} {K : ℝ} (hf : ∀ i j, 0 ≤ face i j) (h0 : ∀ i, 0 ≤ g i)
    (h1 : ∀ i, g i < 1) (hx : ∀ i, 0 ≤ x i) (hK : 0 < K)
    (hp : Settles face g x K pay) (hx1 : ∑ i, x i = 1) (j : I) :
    received face pay j - (∑ i, face i j) = -bears face pay j ∧
    (0 < bears face pay j →
      received face pay j - (∑ i, face i j) < 0) := by
  have h := (who_bears hf h0 h1 hx hK hp hx1).2.2.2.1 j
  constructor <;> linarith

/-- **Market settlement below book (PROVED).** At market value `r < 1`
per unit, a lender that receives a positive amount is paid strictly
less than book settlement, and its shortfall against face is strictly
more than the miss it bears at book value. The extra part has no other
receiver. -/
theorem market_below_book {I : Type*} [Fintype I] {face : I → I → ℝ}
    {g x pay : I → ℝ} {K r : ℝ} (hf : ∀ i j, 0 ≤ face i j)
    (h0 : ∀ i, 0 ≤ g i) (h1 : ∀ i, g i < 1) (hx : ∀ i, 0 ≤ x i)
    (hK : 0 < K) (hp : Settles face g x K pay) (hx1 : ∑ i, x i = 1)
    (j : I) (hr : r < 1) (hrecv : 0 < received face pay j) :
    r * received face pay j < received face pay j ∧
    bears face pay j < (∑ i, face i j) - r * received face pay j := by
  have h := (who_bears hf h0 h1 hx hK hp hx1).2.2.2.1 j
  constructor
  · nlinarith
  · nlinarith

/-- Witness 37: two households, one loan of 10 goods from household 1 to
household 0, half of claims pledged, first capital 8. The headline is
applied at these numbers: the lender is owed 10, what it receives plus
what it bears is 10, advancing the foreseen receipt nets zero, and at
market value one half the shortfall is the miss borne plus half the
receipt. -/
theorem foreseen_witness :
    ∃ pay, Settles (fun i j : Fin 2 => if i = 0 ∧ j = 1 then 10 else 0)
        (fun _ => 1 / 2) (fun _ => 1 / 2) 8 pay ∧
      received (fun i j : Fin 2 => if i = 0 ∧ j = 1 then 10 else 0) pay 1
        + bears (fun i j : Fin 2 => if i = 0 ∧ j = 1 then 10 else 0) pay 1
        = 10 ∧
      (10 : ℝ) - (1 / 2) *
          received (fun i j : Fin 2 => if i = 0 ∧ j = 1 then 10 else 0) pay 1
        = bears (fun i j : Fin 2 => if i = 0 ∧ j = 1 then 10 else 0) pay 1
          + (1 / 2) *
            received (fun i j : Fin 2 => if i = 0 ∧ j = 1 then 10 else 0)
              pay 1 := by
  obtain ⟨pay, hp, h⟩ := foreseen_settlement
    (face := fun i j : Fin 2 => if i = 0 ∧ j = 1 then 10 else 0)
    (g := fun _ => 1 / 2) (x := fun _ => 1 / 2) (K := 8)
    (fun i j => by split_ifs <;> norm_num) (fun _ => by norm_num)
    (fun _ => by norm_num) (fun _ => by norm_num) (by norm_num)
    (by simp [Fin.sum_univ_two])
  have owed : (∑ i : Fin 2, (if i = 0 ∧ (1 : Fin 2) = 1 then 10 else 0 : ℝ))
      = 10 := by simp [Fin.sum_univ_two]
  refine ⟨pay, hp, ?_, ?_⟩
  · have h1 := (h 1).1
    rw [owed] at h1
    exact h1
  · have h2 := (h 1).2.2 (1 / 2)
    rw [owed] at h2
    convert h2 using 2 <;> ring

end CompleteLoopForeseenMissed

#print axioms CompleteLoopForeseenMissed.foreseen_settlement
#print axioms CompleteLoopForeseenMissed.unforseen_NEGATIVE
#print axioms CompleteLoopForeseenMissed.market_below_book
#print axioms CompleteLoopForeseenMissed.foreseen_witness
