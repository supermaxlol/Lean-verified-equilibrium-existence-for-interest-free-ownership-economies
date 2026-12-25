/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopBorrowForever
import CompleteLoopLoansUsed

/-!
# Small loans in the core, and somebody uses them

`CompleteLoopBorrowForever.small_limit_loop` finds an equilibrium with loans for every economy of
the core and all small limits. This file says that it is about the same loans as
`CompleteLoopBorrowLimit`, and that such limits are used.

## PROVED

- `open_same`: with financing open everywhere and a limit `b j` that is the same at every node, the
  equilibrium of `CompleteLoopBorrowForever` is the one of `CompleteLoopBorrowLimit`.
- `fixed_limit_loop`: so for every economy of the core, with shocks and votes and no last date, there
  is an equilibrium with a small fixed limit. One `ε > 0` serves all of them with the same data, whatever
  the finite set of shocks.
- `small_limits_used`: one yearly economy. For every `ε > 0` there are limits within `ε` and a vote
  equilibrium with no last date in which a worker owes at every date. So also at limits that
  `small_limit_loop` allows, somebody can really owe.

## NEGATIVE

- `large_limit_NEGATIVE`: the step that fails when a limit is large. Who comes to a node with a debt
  at the limit, and earns less than what that debt brings its lenders, can't eat. The proof of
  `small_limit_loop` needs that everybody can eat from any debt within the limit.

## Limits

- The numbers of `small_limits_used` are yearly: the return is about 4% a year and capital wears by
  8%. The debt is small: it is at most a small part of a year's wages, as small as `ε` asks.
  `CompleteLoopLoansUsed.loans_witness` has a debt of `6/25` of a year's wages. That is not shown to
  be within the `ε` of `small_limit_loop`, since `ε` is proved to exist and not computed.
- The equilibrium of `small_limits_used` is the closed form of `CompleteLoopLoansUsed`, with its own
  least capacity. It is not said to be the one that `small_limit_loop` finds.
- There are no shocks in `small_limits_used`, and the split of the levy is fixed.
- Whether an economy of the core has an equilibrium for every limit, also a large one, is **OPEN**.
  The step above fails, but that doesn't show that there is none. In `CompleteLoopLoansUsed` there is
  one for every limit that is high enough.
-/

namespace CompleteLoopBorrowSmall

open Finset Filter Topology
open CompleteLoopTree CompleteLoopTreeInf CompleteLoopVoteTree CompleteLoopVoteTreeHouse CrraGeneralSigma
  CompleteLoopNodeRange CompleteLoopVoteTreeRange CompleteLoopVoteTreeCut CompleteLoopVoteEconomy
  CompleteLoopVoteMarket CompleteLoopRationed CompleteLoopWitness CompleteLoopOneOutcome CompleteLoopVoteNode
  EndogenousLoopClosure CompleteLoopProduction DatedJointExistence
open CompleteLoopBorrowFloor CompleteLoopBorrowTree CompleteLoopBorrowForever CompleteLoopBorrowLimit
  CompleteLoopLoansUsed CompleteLoopLongShareWorkers CompleteLoopLongShare
open CompleteLoopTreeRangeWitness (scarceP)
open CompleteLoopCapitalRange (ordP)

universe u

section Same

variable {S : Type u} [Fintype S] {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  {W : VInf S I κ J} {c : ℝ} {z : Plan (IHist S)} {a : I → IHist S → ℝ} {b : I → ℝ}

/-- **One idea of a loan (PROVED).** With financing open everywhere, the equilibrium of
`CompleteLoopBorrowForever` with the limit `b j` at every node is the one of
`CompleteLoopBorrowLimit`. -/
theorem open_same (ho : ∀ n, W.kap n = 1) :
    VoteEqF W (fun j _ => b j) c z a ↔ VoteEqB W b c z a := by
  have hl : ∀ j (p : IHist S → ℝ), Limits (W.house c) j (fun n => p n + b j)
      ↔ LimitsB (W.house c) (b j) j p := fun j p => by
    refine forall_congr' fun n => ?_
    have h1 : (W.house c).κ n ≠ 0 := by show W.kap n ≠ 0; rw [ho]; exact one_ne_zero
    exact ⟨fun h => ⟨by linarith [h.1], fun e => absurd e h1⟩,
      fun h => ⟨by linarith [h.1], fun e => absurd e h1⟩⟩
  have hm : ∀ n y', MovesF W (fun j _ => b j) c z a n y' ↔ MovesB W b c z a n y' := fun n y' => by
    unfold MovesF MovesB GainsF GainsB
    simp only [hl]; rfl
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8, h9⟩
    exact ⟨fun j => (hl j _).mp (h1 j), h2, fun j p hp => h3 j p ((hl j p).mpr hp), h4, h5, h6, h7,
      fun n τ hτ h => h8 n τ hτ ((hm _ _).mpr h), fun n τ hτ h => h9 n τ hτ ((hm _ _).mpr h)⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨⟨fun j => (hl j _).mpr (h1 j), h2, fun j p hp => h3 j p ((hl j p).mp hp), h4, h5, h6, h7⟩,
      fun n τ hτ h => h8 n τ hτ ((hm _ _).mp h), fun n τ hτ h => h9 n τ hτ ((hm _ _).mp h)⟩

/-- **A small fixed limit on loans, in every economy of the core with financing open (PROVED).**
One band for capital and one `ε > 0` serve every levy, all chances and all limits `b j` up to
`ε` times a household's least labour. -/
theorem fixed_limit_loop [Nonempty I] {D : VData I κ J} {lbar : ℝ}
    (hb : VoteBase D lbar) (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1) :
    ∃ m0 M cT ε, 0 < m0 ∧ 0 < cT ∧ 0 < ε ∧
      ∀ (S : Type u) [Fintype S] [DecidableEq S] [Nonempty S] (W : VInf S I κ J), W.toVData = D →
      InfOK W lbar 0 → (∀ n, W.kap n = 1) → ∀ b : I → ℝ, (∀ j, 0 ≤ b j ∧ b j ≤ ε * (W.lq * W.ℓ j)) →
        ∃ z a, VoteEqB W b cT z a ∧ (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ ∀ j n, -b j ≤ a j n := by
  obtain ⟨m0, M, cT, ch, ε, h1, h2, h3, H⟩ := small_limit_loop.{u} hb 0 hj
  refine ⟨m0, M, cT, ε, h1, h2, h3, fun S _ _ _ W hW h ho b hbl => ?_⟩
  obtain ⟨z, a, hv, hz, -, ha⟩ := H S W hW h (fun j _ => b j)
    { lims := ⟨fun j _ => (hbl j).1, fun j n h0 _ => absurd (h0.symm.trans (ho n)) zero_ne_one⟩
      small := fun j _ => (hbl j).2 }
  exact ⟨z, a, (open_same ho).mp hv, hz, ha⟩

end Same

/-! ## Somebody uses a small limit -/

section Used

/-- Parts of all wages in the first year, when the second household earns `g` less than half. -/
noncomputable def lessFirst (g : ℝ) : Fin 2 → ℝ := ![1 / 2 + g, 1 / 2 - g]

/-- Parts of all wages: a half each, but for the first year. -/
noncomputable def gapLab (g : ℝ) (j : Fin 2) (n : IHist Unit) : ℝ :=
  if n.1 = 0 then lessFirst g j else 1 / 2

/-- The yearly economy of `CompleteLoopLoansUsed`, with a gap `g` in the first year's wages. -/
noncomputable def gapW (K q g : ℝ) (h0 : 0 ≤ g) (h1 : g ≤ 1 / 4) :
    VInf Unit (Fin 2) (Fin 1) (Fin 1) :=
  { lateW K q with
    lab := gapLab g
    keep :=
      { (lateW K q).keep with
        lab_low := fun j n => by
          show 1 / 2 * (1 / 2 : ℝ) ≤ _
          unfold gapLab lessFirst
          split_ifs <;> fin_cases j <;> norm_num <;> linarith
        lab_sum := fun _ n => by
          unfold gapLab lessFirst
          split_ifs <;> norm_num [Fin.sum_univ_two]
        lab_shut := fun _ _ _ h0 _ => absurd h0 one_ne_zero } }

/-- **Small limits are used (PROVED).** One yearly economy, `VoteBase` with the same data, works
for every `ε > 0`. In the first year the worker earns a little less than half of all wages. Then
there are limits as small as `small_limit_loop` asks for that `ε`, and a vote equilibrium in which
the worker owes at every date. -/
theorem small_limits_used : ∃ D : VData (Fin 2) (Fin 1) (Fin 1), VoteBase D (1 / 50) ∧ ∀ ε > 0,
    ∃ (W : VInf Unit (Fin 2) (Fin 1) (Fin 1)) (s : Fin 2 → IHist Unit → ℝ) (c : ℝ)
      (z : Plan (IHist Unit)) (a : Fin 2 → IHist Unit → ℝ),
      W.toVData = D ∧ InfOK W (1 / 50) 0 ∧ SmallF W s ε ∧ VoteEqF W s c z a ∧ ∀ n, a 1 n < 0 := by
  obtain ⟨K, q, hK, hq, hD, hR⟩ := rest_level
  have b := lateW_base hK hq
  refine ⟨(lateW K q).toVData, b, fun ε hε => ?_⟩
  have hcq : capTot (lateW K q).P = q := by show ∑ _j : Fin 1, q = q; simp
  have eα : (lateW K q).prod.α = 33 / 100 := by show (twinP q).α = _; norm_num [twinP, scarceP, ordP]
  have eδ : (lateW K q).P.δ = 2 / 25 := by show (twinP q).δ = _; norm_num [twinP, scarceP, ordP]
  set w := wages (lateW K q) (1 / 100) with hw
  have hw0 : 0 < w := by
    have eω : (lateW K q).prod.ω = 62 / 100 := by
      show 1 - (twinP q).α - (twinP q).γ = _; norm_num [twinP, scarceP, ordP]
    refine mul_pos ?_ (b.mreg.Y_pos (capTot_pos b.reg) hK)
    rw [eω]; show (0 : ℝ) < 62 / 100 - (1 - 0) * (1 / 100); norm_num
  set g := min (1 / 4) (ε / (4 * w)) with hg
  have hg0 : 0 < g := lt_min (by norm_num) (by positivity)
  have hg1 : g ≤ 1 / 4 := min_le_left _ _
  have hgw : g * w ≤ ε / 4 := by
    have h1 : g ≤ ε / (4 * w) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  set W := gapW K q g hg0.le hg1 with hWd
  have bW : VoteBase W.toVData (1 / 50) := b
  have ho : InfOK W (1 / 50) 0 := line_ok rfl rfl rfl
  have h : Rests W q (1 / 100) (lessFirst g) :=
    { opened := fun _ => rfl, levy := fun _ => rfl, wear := rfl
      plenty := by show _ ≤ capTot (lateW K q).P; rw [hcq]; exact hD.le
      floor := hcq.ge
      split := rfl
      patience := fun j => by
        show (lateW K q).P.β j * rate (lateW K q) (1 / 100) = 1
        unfold rate
        rw [hcq, eα, eδ]
        show 24 / 25 * ((33 / 100 - 0 * (1 / 100)) * (fixedL (restP K q)).Y q K / K + (1 - 2 / 25)) = 1
        linear_combination hR
      first := fun j => by
        show gapLab g j (at' 0) = _; unfold gapLab; exact ite_eq_left rfl
      later := fun j t => by
        show gapLab g j (at' (t + 1)) = _; unfold gapLab; exact ite_eq_right (Nat.succ_ne_zero t) }
  have h1 : held W (1 / 100) (lessFirst g) 1 = -(24 / 25 * (g * w)) := by
    show 0 * K - (1 / 2 - (1 / 2 - g)) * (24 / 25 * w) = _; ring
  have h0 : held W (1 / 100) (lessFirst g) 0 = K + 24 / 25 * (g * w) := by
    show 1 * K - (1 / 2 - (1 / 2 + g)) * (24 / 25 * w) = _; ring
  have hgw0 := mul_pos hg0 hw0
  refine ⟨W, fun _ _ => ε / 4, q, _, _, rfl, ho,
    { lims := ⟨fun _ _ => by positivity, fun _ _ h2 _ => absurd h2 one_ne_zero⟩
      small := fun j _ => by
        show ε / 4 ≤ ε * (1 / 2 * (1 / 2)); linarith },
    (open_same (b := fun _ => ε / 4) fun _ => rfl).mpr
      (loans_used bW ho h (b := fun _ => ε / 4) fun j => ?_), fun n => ?_⟩
  · fin_cases j
    · show _ ≤ held W (1 / 100) (lessFirst g) 0
      rw [h0]; linarith
    · show _ ≤ held W (1 / 100) (lessFirst g) 1
      rw [h1]; linarith
  · show held W (1 / 100) (lessFirst g) 1 < 0
    rw [h1]; linarith

end Used

/-! ## NEGATIVE: where a large limit breaks the proof -/

/-- **NEGATIVE: drop only that a limit is small beside wages (PROVED).** A household comes to node
`n` with all the debt that the old limit allows. What it earns there, with a new loan up to the
new limit, is no more than what the old debt brings its lenders. Then it has nothing to eat, in
any plan within the limits. So the step that gives everybody a least consumption fails there. -/
theorem large_limit_NEGATIVE {Nd I : Type*} {T : TreeEcon Nd I} {s : I → Nd → ℝ} {r : Nd → ℝ}
    {y : I → Nd → ℝ} {j : I} {p : Nd → ℝ} (hl : Limits T j fun n => p n + s j n) {m n : Nd}
    (hm : T.tr.par n = some m) (hp : p m = -s j m) (hy : y j n + s j n ≤ r n * s j m) :
    ¬ 0 < cN T r y j p n := by
  have h1 : ain T j p n = p m := by unfold ain; rw [hm]
  have h2 := (hl n).1
  unfold cN
  rw [h1, hp]
  intro h3
  linarith

end CompleteLoopBorrowSmall

#print axioms CompleteLoopBorrowSmall.open_same
#print axioms CompleteLoopBorrowSmall.fixed_limit_loop
#print axioms CompleteLoopBorrowSmall.small_limits_used
#print axioms CompleteLoopBorrowSmall.large_limit_NEGATIVE
