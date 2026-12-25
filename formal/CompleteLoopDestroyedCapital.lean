/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopReplan

/-!
# A surprise that destroys capital

## 46. Surprise destroys capital — PARTIAL
`CompleteLoopReplan` plans again after a surprise that is a bill fitting
in the reserve; its header states plainly that a surprise there does not
destroy capital, claims or compute. Here the surprise destroys `D`
units of capital itself, leaving capacity, shares and the institution
as they were.

Proved here: the start after destruction is inside the same band
exactly when the capital left is still at or above the floor `m0`
(the top of the band is automatic, since destruction only lowers
capital); each household bears the part of the destruction given by
its share of claims, and those parts add up to the whole `D` — there
is no other receiver. When the capital left is in the band, a vote
equilibrium starts again from the destroyed start on every finite
tree, by `CompleteLoopVoteTreeRange.votes_from_every_start` applied by
name. NEGATIVE: destruction taking capital below the floor leaves no
start in the same band, however large the reserve for bills is; the
reserve pays bills, it does not replace destroyed capital.

OPEN: destruction of claims or compute as well as capital; a start
below the floor (whether a lower floor serves, and who pays to rebuild
capital back into the band); and destruction arriving inside a dated
plan rather than between starts. Loss bearer: claim holders, in
proportion to their shares.
-/

namespace CompleteLoopDestroyedCapital

open Finset
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure
  CompleteLoopProduction CompleteLoopRationed CompleteLoopTree
  CompleteLoopRepairRisk CompleteLoopRepairTree CompleteLoopRepairLedger
  CompleteLoopRepairSurge CompleteLoopRepairReserve CompleteLoopSurprise
  CompleteLoopVoteTreeHouse CompleteLoopVoteMarket CompleteLoopVoteTree
  CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange CompleteLoopVoteTight
  CompleteLoopVoteNode CrraGeneralSigma CompleteLoopReplan
  CompleteLoopVoteTreeWitness

universe w

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- **Where people stand after a surprise destroys `D` of capital**:
capital lowered by `D`; capacity, shares and the institution unchanged. -/
def destroyed (s : Start I) (D : ℝ) : Start I :=
  { s with K := s.K - D }

/-- **Destruction inside the band (PROVED).** From a start in the band,
destroying `D ≥ 0` of capital leaves a start in the same band exactly
when the capital left is at or above the floor. Capacity, shares,
viability, administration cost and stock are unchanged, so the floor
on capital is the only condition that can fail. -/
theorem destroyed_in_band_iff {D : VData I κ J} {m0 M c ch : ℝ} {A R : ℕ}
    {s : Start I} {d : ℝ} (h0 : InBand D m0 M c ch A R s) (hd : 0 ≤ d) :
    InBand D m0 M c ch A R (destroyed s d) ↔ m0 ≤ s.K - d := by
  constructor
  · intro h
    exact h.K_mem.1
  · intro h
    exact ⟨⟨h, by have := h0.K_mem.2; linarith⟩, h0.C_mem, h0.shares,
      h0.viable, h0.cost, h0.stock⟩

/-- **Who bears the destruction (PROVED).** Each household bears its
share of claims times the capital destroyed, and the parts add up to
the whole destruction. Shares are those of the start in the band. -/
theorem destroyed_who_bears {D : VData I κ J} {m0 M c ch : ℝ} {A R : ℕ}
    {s : Start I} (h0 : InBand D m0 M c ch A R s) (d : ℝ) :
    (∀ j, 0 ≤ s.x j * d → s.x j * d ≤ d ∨ d ≤ 0) ∧
    ∑ j, s.x j * d = d := by
  refine ⟨fun j _ => ?_, ?_⟩
  · by_cases hd : 0 ≤ d
    · left
      have hxj : s.x j ≤ 1 := by
        have hsum := h0.shares.sum
        have hle : s.x j ≤ ∑ i, s.x i :=
          Finset.single_le_sum (fun i _ => h0.shares.nonneg i) (Finset.mem_univ j)
        linarith
      nlinarith [h0.shares.nonneg j]
    · right
      linarith
  · rw [← Finset.sum_mul, h0.shares.sum, one_mul]

/-- **NEGATIVE 46.** Destruction taking capital below the floor leaves
no start in the same band. The bill reserve does not enter: it pays
bills, it does not replace destroyed capital. -/
theorem destroyed_below_floor_NEGATIVE {D : VData I κ J} {m0 M c ch : ℝ}
    {A R : ℕ} {s : Start I} {d : ℝ} (h0 : InBand D m0 M c ch A R s)
    (hd : 0 ≤ d) (hbelow : s.K - d < m0) :
    ¬ InBand D m0 M c ch A R (destroyed s d) :=
  fun h => absurd ((destroyed_in_band_iff h0 hd).1 h) (not_le_of_gt hbelow)

/-- **Planning again after destruction inside the band (PROVED).** One
floor and top for capital and capacity serve every destroyed start
whose capital left is inside them: on every finite tree there is a
vote equilibrium from the destroyed start, with capital carried out
inside the same band, by
`CompleteLoopVoteTreeRange.votes_from_every_start` applied by name to
the capital left, the unchanged capacity and the unchanged shares. -/
theorem destroyed_restart [Nonempty I] {D : VData I κ J} {lbar : ℝ}
    (b : VoteBase D lbar) (k : ℕ) :
    ∃ m0 M c ch, 0 < m0 ∧ m0 ≤ D.P.K0 ∧ D.P.K0 ≤ M ∧ 0 < c ∧
      c ≤ capTot D.P ∧ capTot D.P ≤ ch ∧
      ∀ (K C d : ℝ) (x : I → ℝ), 0 ≤ d → m0 ≤ K - d → K - d ≤ M →
        c ≤ C → C ≤ ch → Shares D x →
        ∀ (Nd : Type w) [Fintype Nd] [DecidableEq Nd] (V : VTree Nd I κ J),
          V.toVData = startV D (K - d) C x → V.cl = (fun _ => c) →
          TreeOK V.tr V.lam V.kap V.pr lbar k →
          (∀ n, V.tr.par n = none → V.kap n = 1) →
          VHypT V lbar M ch (fun _ => m0) ∧ ∃ z a, VoteEq V plain z a ∧
            Slopes V plain z a ∧
            ∀ n, CompleteLoopVoteTree.Inner V n → m0 ≤ z n 0 ∧ z n 0 ≤ M := by
  obtain ⟨m0, M, c, ch, h1, h2, h3, h4, h5, h6, h⟩ :=
    CompleteLoopVoteTreeRange.votes_from_every_start.{w} b k
  exact ⟨m0, M, c, ch, h1, h2, h3, h4, h5, h6,
    fun K C d x _ hd1 hd2 hC1 hC2 hx Nd _ _ V hV hcl hT hroot =>
      h (K - d) C x hd1 hd2 hC1 hC2 hx Nd V hV hcl hT hroot⟩

/-- Witness 46: the yearly economy of `CompleteLoopReplan.replan_witness`
at a start in its band. Destroying all capital above the floor leaves
exactly the floor and stays in the band; destroying one unit more
leaves the band; the shares bear the first destruction in full. The
witness applies the headlines at that start. -/
theorem destroyed_witness :
    ∃ (m0 M c ch : ℝ) (s : Start (Fin 2)), 0 < m0 ∧
      InBand yearD m0 M c ch 100 100 s ∧
      InBand yearD m0 M c ch 100 100 (destroyed s (s.K - m0)) ∧
      ¬ InBand yearD m0 M c ch 100 100 (destroyed s (s.K - m0 + 1)) ∧
      ∑ j, s.x j * (s.K - m0) = s.K - m0 := by
  obtain ⟨m0, M, c, ch, hm0, -, h⟩ := replan_witness
  obtain ⟨s, -, hs, -⟩ := h 0
  have hd : 0 ≤ s.K - m0 := sub_nonneg.2 hs.K_mem.1
  refine ⟨m0, M, c, ch, s, hm0, hs, ?_, ?_, (destroyed_who_bears hs _).2⟩
  · exact (destroyed_in_band_iff hs hd).2 (by linarith)
  · exact destroyed_below_floor_NEGATIVE hs (by linarith) (by linarith)

end CompleteLoopDestroyedCapital

#print axioms CompleteLoopDestroyedCapital.destroyed_in_band_iff
#print axioms CompleteLoopDestroyedCapital.destroyed_who_bears
#print axioms CompleteLoopDestroyedCapital.destroyed_below_floor_NEGATIVE
#print axioms CompleteLoopDestroyedCapital.destroyed_restart
#print axioms CompleteLoopDestroyedCapital.destroyed_witness
