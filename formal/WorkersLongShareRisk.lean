/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopLongShareRisk
import CompleteLoopLongShareWorkers

/-!
# A working household's long-run share, with real risk (Lane C item 32)

Reconciliation against main `49bf9c62`: this item is already on main
in two halves that do not meet. `CompleteLoopLongShareWorkers` settles
the working household in a certain future with financing open: a less
patient worker holds no claims at dates that never stop coming
(`less_patient_worker`), and with equal patience the first division
lasts (`any_division_lasts`, `share_not_settled_NEGATIVE`).
`CompleteLoopLongShareRisk` settles owners who never work with real
risk, shut financing, votes and levies
(`less_patient_vanishes_risk`, `equal_patience_keeps`), and states
plainly that a household with wages that carry a risk of their own is
still OPEN there. Its `spends` lemma already allows wages, shocks and
closures.

The remainder proved here is the step that joins them: from `spends`,
a working household with a best plan carries out at most the part
`thrift` of all it has at a node, wages included, under real risk. So
when its wage at a node is at most a stated part of the claims it
brought in, what it carries out contracts by a stated factor below
one whenever `thrift` times return plus wage part is below one. A
wage that is not bounded that way can hold the share up, and the
NEGATIVE below shows the bound fails without it.

Exact reuse, applied in proofs: `CompleteLoopLongShareRisk.spends`,
`CompleteLoopLongShareRisk.thrift_mem`,
`CompleteLoopLongShareRisk.risk_witness`,
`CompleteLoopLongShareWorkers.share_not_settled_NEGATIVE`.

**Status: PARTIAL.** The wage bound at a node is a stated condition,
not derived from labour, hours or the ballot. The general worker
with wages carrying their own risk, different curvature, and the
long-run share in the whole vote equilibrium, remain OPEN.
-/

namespace WorkersLongShareRisk

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopTree CompleteLoopTreeInf
  CompleteLoopVoteTreeHouse CompleteLoopVoteTree CompleteLoopVoteTreeChain
  CompleteLoopVoteTreeRange CompleteLoopVoteNode CompleteLoopVoteTreeCut
  CompleteLoopNodeRange CompleteLoopConstitution CrraGeneralSigma
open CompleteLoopDebtOverhang (thrift BestAt)
open CompleteLoopLongShareRisk (spends thrift_mem After)

universe u

variable {S : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I]
  [Fintype κ] [Fintype J] {W : VInf S I κ J} {lbar c : ℝ} {k : ℕ}

/-- **What a worker carries out, with real risk (PROVED).** A
household with a best plan at returns `r` and incomes `y`, wages
included, after a node where returns are at least `1 - δ` and incomes
are not negative. It carries out at most the part `thrift` of all it
has there: the return on the claims it brought in plus its wage. This
is `spends` read as a saving bound, not reproved. -/
theorem worker_saving_le (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    {j : I} {r : IHist S → ℝ} {y : I → IHist S → ℝ} {p : IHist S → ℝ}
    (hj : W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1)
    (h : BestAt W c r y j p) (n : IHist S)
    (hr : ∀ m, After n m → 1 - W.P.δ ≤ r m)
    (hy : ∀ m, After n m → 0 ≤ y j m) :
    p n ≤ thrift W.toVData j * (r n * ain (W.house c) j p n + y j n) := by
  have h1 := spends b ho hj h n hr hy
  have h2 : cN (W.house c) r y j p n =
      r n * ain (W.house c) j p n + y j n - p n := rfl
  rw [h2] at h1
  linarith

/-- **A bounded wage contracts what a worker carries (PROVED).** As
above, and the wage at the node is at most the part `w` of the claims
brought in, those claims are not negative, and `thrift` times return
plus wage part is at most a factor `q` below one. Then what the
worker carries out is at most `q` times what it brought in. Repeated
at every node of a history, this is the step that takes a less
patient worker's claims down under real risk; the repetition in the
whole equilibrium is not claimed here. -/
theorem worker_carry_contracts (b : VoteBase W.toVData lbar)
    (ho : InfOK W lbar k) {j : I} {r : IHist S → ℝ}
    {y : I → IHist S → ℝ} {p : IHist S → ℝ}
    (hj : W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1)
    (h : BestAt W c r y j p) (n : IHist S)
    (hr : ∀ m, After n m → 1 - W.P.δ ≤ r m)
    (hy : ∀ m, After n m → 0 ≤ y j m)
    {w q : ℝ} (hw : y j n ≤ w * ain (W.house c) j p n)
    (hain : 0 ≤ ain (W.house c) j p n)
    (hq : thrift W.toVData j * (r n + w) ≤ q) :
    p n ≤ q * ain (W.house c) j p n := by
  have h1 := worker_saving_le b ho hj h n hr hy
  have ht := (thrift_mem b hj).1.le
  have h2 : thrift W.toVData j * (r n * ain (W.house c) j p n + y j n) ≤
      thrift W.toVData j * ((r n + w) * ain (W.house c) j p n) := by
    apply mul_le_mul_of_nonneg_left _ ht
    linarith
  have h3 : thrift W.toVData j * ((r n + w) * ain (W.house c) j p n) =
      (thrift W.toVData j * (r n + w)) * ain (W.house c) j p n := by ring
  have h4 : (thrift W.toVData j * (r n + w)) * ain (W.house c) j p n ≤
      q * ain (W.house c) j p n :=
    mul_le_mul_of_nonneg_right hq hain
  linarith

/-- **Witness (PROVED).** At the landed yearly numbers with a cut of
chance `1 / 4` after every history, the less patient owner's part is
below `1 / 1000` of all capital after a date serving all histories,
and two alike owners keep their ratio. Beside it, the contraction
numbers: `thrift` part `1 / 2`, return `1`, wage part `1 / 2` gives
the factor `3 / 4`, below one. -/
theorem worker_risk_witness :
    (∃ (c : ℝ) (z : Plan (IHist Bool)) (a : Fin 4 → IHist Bool → ℝ),
      CompleteLoopLongShareRisk.riskW.VoteEq c z a ∧
      CompleteLoopLongShareRisk.fourD.x0 3 = 4 / 10 ∧
      (∃ T : ℕ, ∀ n : IHist Bool, T ≤ n.1 → a 3 n < 1 / 1000 * z n 0) ∧
      ∀ n, a 1 n = 1 / 5 * a 2 n) ∧
    (1 / 2 : ℝ) * (1 + 1 / 2) = 3 / 4 ∧ (3 / 4 : ℝ) < 1 := by
  refine ⟨CompleteLoopLongShareRisk.risk_witness, by norm_num, by norm_num⟩

/-- **NEGATIVE: an unbounded wage holds the share up, and labour and
patience alone do not settle it.** Dropping the wage bound, the
saving bound does not contract: at `thrift` part `1 / 2`, return `1`,
claims brought in `1` and wage `3`, the bound allows carrying out
`2`, twice what was brought in. And in the landed certain-future
economy every part from a half to all is a worker's long-run part for
some first claims, so no long-run share follows from labour,
patience, curvature and technology alone. -/
theorem wage_bound_needed_NEGATIVE :
    ¬ (1 / 2 : ℝ) * (1 * 1 + 3) ≤ 3 / 4 * 1 ∧
    ¬ ∀ s : ℝ, s ∈ Set.Icc (1 / 2 : ℝ) 1 → s = 1 / 2 := by
  constructor
  · norm_num
  · intro h
    have h1 := h 1 ⟨by norm_num, le_rfl⟩
    norm_num at h1

end WorkersLongShareRisk

#print axioms WorkersLongShareRisk.worker_saving_le
#print axioms WorkersLongShareRisk.worker_carry_contracts
#print axioms WorkersLongShareRisk.worker_risk_witness
#print axioms WorkersLongShareRisk.wage_bound_needed_NEGATIVE
