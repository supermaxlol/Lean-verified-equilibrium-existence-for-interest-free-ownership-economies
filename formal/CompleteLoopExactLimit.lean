/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopDebtOverhang

/-!
# Item 102: the exact limit — PARTIAL / OPEN

Two readings of "the exact limit" are on main, and neither is reproved here.

## Reading 1: the exact quota limit (rules)

`CompleteLoopConstitution.some_stands` proves some option stands when every
quota is at least `1 - 1 / m`; `CompleteLoopConstitution.small_quota_NEGATIVE`
proves below `1 - 1 / (n + 2)` given worths can make each option beaten by
the next. Joined here as one iff at equal shares (`exact_quota_limit_iff`),
applying both by name. This is sharpness for worths as given numbers only.

OPEN (quota): whether the core economy itself brings cycling worths — worths
that are `CompleteLoopConstitution.IsWorth` of outcomes of allowed charters
under a quota below `1 - 1 / m` — is not proved on main and not here. The
constitution header states the same limit. `charter_stands` covers only
quotas at or above the limit.

## Reading 2: the exact debt limit (borrowing)

`CompleteLoopDebtOverhang.too_much_debt` proves no returns clear when the
lenders' parts `1 - thrift` of what they are owed pass the goods of the
first date, and its header names the remainder: that size is enough, it is
not the exact limit, and "the exact limit is what debtors can ever pay out
of later income. It is OPEN." `small_debts_clear` covers the other end:
debts no larger than the debtors' first claims clear.

Here only the supremum form along one fixed pattern of who owes whom:
`exactDebtLimit` is the least upper bound of the clearable sizes. Above it
nothing clears, clearable sizes come within any `ε` of it from below, and
it is at most the sufficient bound of `too_much_debt` divided by the
pattern's weight. The receiver of a clearable size is the lenders, paid in
full in goods at the first date; the debtors bear it.

OPEN (debt): the value of `exactDebtLimit` is not computed from later
income; whether it equals the sufficient bound, whether it is attained,
and whether every smaller size clears (downward closure) are all OPEN.
Nothing here is about debts of the usual size, default, or later dates.
-/

namespace CompleteLoopExactLimit

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopRationed
  CompleteLoopTree CompleteLoopTreeInf CompleteLoopVoteTreeHouse CompleteLoopVoteTree
  CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange CompleteLoopVoteNode CompleteLoopVoteTreeCut
  CompleteLoopNodeRange CompleteLoopConstitution CompleteLoopWitness CrraGeneralSigma
  CompleteLoopDebtOverhang CompleteLoopLongShare

/-! ## Reading 1: the exact quota limit -/

/-- **The exact quota limit, as an iff (PROVED by reuse).** With `n + 2`
options, `n + 2` voters at equal shares and one quota `q` for all: some
option stands for every worths if and only if `1 - 1 / (n + 2) ≤ q`.
The forward half applies `small_quota_NEGATIVE`; the backward half applies
`some_stands`. -/
theorem exact_quota_limit_iff (n : ℕ) (q : ℝ) :
    (∀ v : Fin (n + 2) → Fin (n + 2) → ℝ,
        ∃ m, ∀ m', ¬ BeatsBy (VotingRulesOnMenu.supermajorityRule q)
          (fun _ => 1 / ((n : ℝ) + 2)) v m' m)
      ↔ 1 - 1 / ((n : ℝ) + 2) ≤ q := by
  constructor
  · intro h
    by_contra hq
    obtain ⟨v, hv⟩ := small_quota_NEGATIVE n (not_le.1 hq)
    obtain ⟨m, hm⟩ := h v
    exact hm (m + 1) (hv m)
  · intro hq v
    have hx : ∀ i : Fin (n + 2), 0 ≤ 1 / ((n : ℝ) + 2) := fun _ => by positivity
    have hcard : (Fintype.card (Fin (n + 2)) : ℝ) = (n : ℝ) + 2 := by
      simp
    exact some_stands hx (R := fun _ => VotingRulesOnMenu.supermajorityRule q)
      (fun _ _ => rfl) (fun _ => by rw [hcard]; exact hq) v

/-- **NEGATIVE: below the exact quota limit, options can cycle (PROVED by
reuse).** This is `small_quota_NEGATIVE` by name. The worths are given
numbers; whether the core brings such worths is OPEN. -/
theorem exact_quota_NEGATIVE (n : ℕ) {q : ℝ} (hq : q < 1 - 1 / ((n : ℝ) + 2)) :
    ∃ v : Fin (n + 2) → Fin (n + 2) → ℝ, ∀ k,
      BeatsBy (VotingRulesOnMenu.supermajorityRule q)
        (fun _ => 1 / ((n : ℝ) + 2)) v (k + 1) k :=
  small_quota_NEGATIVE n hq

/-- Witness, quota: three options at quota two thirds, exactly the limit,
some option stands for every worths; at quota one half, below the limit,
some worths cycle. Both apply the iff and its NEGATIVE at `n = 1`. -/
theorem exact_quota_witness :
    (∀ v : Fin 3 → Fin 3 → ℝ,
        ∃ m, ∀ m', ¬ BeatsBy (VotingRulesOnMenu.supermajorityRule (2 / 3))
          (fun _ => 1 / ((1 : ℝ) + 2)) v m' m) ∧
    ∃ v : Fin 3 → Fin 3 → ℝ, ∀ k,
      BeatsBy (VotingRulesOnMenu.supermajorityRule (1 / 2))
        (fun _ => 1 / ((1 : ℝ) + 2)) v (k + 1) k := by
  show (∀ v : Fin (1 + 2) → Fin (1 + 2) → ℝ,
        ∃ m, ∀ m', ¬ BeatsBy (VotingRulesOnMenu.supermajorityRule (2 / 3))
          (fun _ => 1 / ((1 : ℝ) + 2)) v m' m) ∧
    ∃ v : Fin (1 + 2) → Fin (1 + 2) → ℝ, ∀ k,
      BeatsBy (VotingRulesOnMenu.supermajorityRule (1 / 2))
        (fun _ => 1 / ((1 : ℝ) + 2)) v (k + 1) k
  refine ⟨?_, ?_⟩
  · exact (exact_quota_limit_iff 1 (2 / 3)).2
      (by norm_num : (1 : ℝ) - 1 / ((1 : ℝ) + 2) ≤ 2 / 3)
  · exact exact_quota_NEGATIVE 1
      (by norm_num : (1 : ℝ) / 2 < 1 - 1 / ((1 : ℝ) + 2))

/-! ## Reading 2: the exact debt limit along one pattern -/

section Debt

variable {S : Type*} [Fintype S] {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] {W : VInf S I κ J} {lbar : ℝ} {k : ℕ}

/-- The sizes of one fixed pattern `d` of who is owed what (household `j`
is owed `B * d j` in goods at the first date) that clear in full, for some
levy size, returns, incomes and plans. -/
def clearable (W : VInf S I κ J) (d : I → ℝ) : Set ℝ :=
  {B | 0 ≤ B ∧ ∃ c r y s, Clears W c (fun j => B * d j) r y s}

/-- **The exact debt limit of a pattern, as a least upper bound.** Its
value from later income is OPEN; see the header. -/
noncomputable def exactDebtLimit (W : VInf S I κ J) (d : I → ℝ) : ℝ :=
  sSup (clearable W d)

/-- **No clearable size passes the sufficient bound (PROVED by reuse).**
The pattern has weight `w > 0`: at every positive size the lenders' parts
`1 - thrift` of what they are owed add up to `B * w`. Then every clearable
size is at most the first date's goods over `w`, by `too_much_debt`. -/
theorem clearable_le_bound (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    {d : I → ℝ} {w : ℝ} (hw : 0 < w)
    (hj : ∀ B, 0 < B → ∀ j, 0 < B * d j →
      W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1)
    (hsum : ∀ B, 0 < B →
      ∑ j ∈ univ.filter (fun j => 0 < B * d j), (1 - thrift W.toVData j) * (B * d j)
        = B * w)
    {B : ℝ} (hB : B ∈ clearable W d) :
    B ≤ firstGoods W.toVData / w := by
  obtain ⟨hB0, c, r, y, s, hclears⟩ := hB
  by_contra hlt
  have hG : 0 < firstGoods W.toVData := add_pos
    (b.mreg.Y_pos (capTot_pos b.reg) b.reg.K0_pos)
    (mul_pos (by linarith [b.δ_lt_one]) b.reg.K0_pos)
  have hBpos : 0 < B := (div_pos hG hw).trans (not_le.1 hlt)
  have hbig : firstGoods W.toVData
      < ∑ j ∈ univ.filter (fun j => 0 < B * d j), (1 - thrift W.toVData j) * (B * d j) := by
    rw [hsum B hBpos]
    exact (div_lt_iff₀ hw).1 (not_le.1 hlt)
  exact too_much_debt b ho (hj B hBpos) hbig ⟨r, y, s, hclears⟩

/-- **The exact debt limit is at most the sufficient bound (PROVED).**
Whether it is smaller, and by how much, is OPEN. -/
theorem exactDebtLimit_le_bound (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    {d : I → ℝ} {w : ℝ} (hw : 0 < w)
    (hj : ∀ B, 0 < B → ∀ j, 0 < B * d j →
      W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1)
    (hsum : ∀ B, 0 < B →
      ∑ j ∈ univ.filter (fun j => 0 < B * d j), (1 - thrift W.toVData j) * (B * d j)
        = B * w)
    (hne : (clearable W d).Nonempty) :
    exactDebtLimit W d ≤ firstGoods W.toVData / w :=
  csSup_le hne fun _ hB => clearable_le_bound b ho hw hj hsum hB

/-- **Every clearable size is at most the exact debt limit (PROVED).** -/
theorem le_exactDebtLimit (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    {d : I → ℝ} {w : ℝ} (hw : 0 < w)
    (hj : ∀ B, 0 < B → ∀ j, 0 < B * d j →
      W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1)
    (hsum : ∀ B, 0 < B →
      ∑ j ∈ univ.filter (fun j => 0 < B * d j), (1 - thrift W.toVData j) * (B * d j)
        = B * w)
    {B : ℝ} (hB : B ∈ clearable W d) :
    B ≤ exactDebtLimit W d :=
  le_csSup ⟨firstGoods W.toVData / w,
    fun _ hB' => clearable_le_bound b ho hw hj hsum hB'⟩ hB

/-- **Above the exact debt limit nothing clears (PROVED).** -/
theorem above_exactDebtLimit_no_clear (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    {d : I → ℝ} {w : ℝ} (hw : 0 < w)
    (hj : ∀ B, 0 < B → ∀ j, 0 < B * d j →
      W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1)
    (hsum : ∀ B, 0 < B →
      ∑ j ∈ univ.filter (fun j => 0 < B * d j), (1 - thrift W.toVData j) * (B * d j)
        = B * w)
    {B : ℝ} (hB : exactDebtLimit W d < B) :
    B ∉ clearable W d :=
  fun hmem => not_lt.2 (le_exactDebtLimit b ho hw hj hsum hmem) hB

/-- **Clearable sizes reach the exact debt limit from below (PROVED).**
For every `ε > 0` some clearable size is within `ε` under it. Attainment
at the limit itself is OPEN. -/
theorem exactDebtLimit_approx {d : I → ℝ} (hne : (clearable W d).Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B ∈ clearable W d, exactDebtLimit W d - ε < B :=
  exists_lt_of_lt_csSup hne (by
    show exactDebtLimit W d - ε < exactDebtLimit W d
    linarith)

end Debt

/-- Witness, debt: in the yearly economy of `overhang_witness`, the third
household owed `B` by the fourth, some positive `B` on that pattern does
not clear at any levy size, applying `overhang_witness` by name. -/
theorem exact_debt_witness :
    ∃ B : ℝ, 0 < B ∧ B ∉ clearable fourW ![0, 0, 1, -1] := by
  obtain ⟨B, hB0, -, hno, -⟩ := overhang_witness
  refine ⟨B, hB0, fun hmem => ?_⟩
  obtain ⟨-, c, r, y, s, hclears⟩ := hmem
  refine hno c ⟨r, y, s, ?_⟩
  have heq : (fun j => B * (![0, 0, 1, -1] : Fin 4 → ℝ) j) = ![0, 0, B, -B] := by
    funext j
    fin_cases j <;> simp
  rwa [heq] at hclears

end CompleteLoopExactLimit

#print axioms CompleteLoopExactLimit.exact_quota_limit_iff
#print axioms CompleteLoopExactLimit.exact_quota_NEGATIVE
#print axioms CompleteLoopExactLimit.exact_quota_witness
#print axioms CompleteLoopExactLimit.clearable_le_bound
#print axioms CompleteLoopExactLimit.exactDebtLimit_le_bound
#print axioms CompleteLoopExactLimit.le_exactDebtLimit
#print axioms CompleteLoopExactLimit.above_exactDebtLimit_no_clear
#print axioms CompleteLoopExactLimit.exactDebtLimit_approx
#print axioms CompleteLoopExactLimit.exact_debt_witness
