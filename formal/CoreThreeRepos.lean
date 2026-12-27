/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import EndogenousReproductionFormula
import CoreStartsThatLast

/-!
# One link between the core, the viability library and the formula

Three repositories speak of what can go on for ever.

* The core: which starts let the loop go on (`CoreStartsThatLast.CanLast`).
* The viability library `OpenWorldRecursiveViabilityLib`, at the commit pinned in `lakefile.toml`: the kernel `Kern`, the
  largest set of states in which some decision always leads back into the set.
* The formula `S(t+1) = T(S(t), Γ(S(t)))` with its kernel `kernelR`: the states that survive every finite number of dates.
  `EndogenousReproductionFormula` is its file `Formula.lean`, word for word.

## PROVED

- `iter_iff`: read as a system of the library, the formula's iterates are the library's `KernN`.
- `three_agree`: for the core, a start is in the formula's kernel at some floor above zero **iff** it is in the library's
  kernel at some floor above zero **iff** it can last (`CanLast`).
- `core_is_the_formula`: along every sequence of shocks the vote equilibrium with no last date is
  `S(t+1) = T(S(t), Γ(S(t)))`, and all its states are in the formula's kernel at one floor.
- `state_rule_lasts`: one `Γ` that reads only the state of the loop keeps every start of the kernel in it.

## NEGATIVE

- `kernels_differ_NEGATIVE`: the two kernels are not one by definition. When a decision is a choice among all
  numbers, a state can survive every finite number of dates and still not last. The core's
  decisions are choices among infinitely many too, so `three_agree` needs the proof of `canLast_of_kernN`.

## Limits

- In `core_is_the_formula` the state holds what has happened so far, and `Γ` reads it. That an equilibrium exists whose
  decisions read only the state of the loop is **OPEN**. `state_rule_lasts` is about what is possible, not about what
  people choose.
- The formula's fourth leg, coordination, is read as "every decision kept the limits". That is a choice of reading.
- The formula's own joint model (four actors, small whole numbers) is not used, and nothing here bears on its
  data or on its reading of living things.
- The other two repositories are not changed.

**Built on.** `CoreStartsThatLast`, `OWRV.RecursiveViability`, `EndogenousReproduction`.
-/

namespace CoreThreeRepos

open OWRV.RecursiveViability
open EndogenousReproduction (Viability vstar System CorrSystem robustPre viabilityIterR kernelR
  kernelR_greatest step path)

section General

variable {X A W : Type}

/-- **A system of the viability library as a correspondence of the formula repo.** What a decision may be
is written `ok`, and the four legs of viability are `v`. -/
structure Reads (S : Sys X A W) (c : CorrSystem X A W) (v : Viability X) : Prop where
  adm : ∀ x w, w ∈ S.adm x
  next : ∀ x a w, c.transition x a w = S.F x a w
  safe : ∀ x, vstar v x ↔ x ∈ S.K
  /-- a decision that leads into the safe set is one that may be taken -/
  fair : ∀ x ∈ S.K, ∀ a, (∀ w, S.F x a w ∈ S.K) → c.actions x a

/-- A state in some iterate is viable now. -/
theorem safe_of_iter {c : CorrSystem X A W} {v : Viability X} (n : ℕ) (x : X)
    (h : viabilityIterR c v n x) : vstar v x := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih h.1

/-- **The two iterations are one (PROVED).** -/
theorem iter_iff {S : Sys X A W} {c : CorrSystem X A W} {v : Viability X} (h : Reads S c v) (n : ℕ) :
    ∀ x, viabilityIterR c v n x ↔ x ∈ KernN S n := by
  induction n with
  | zero => exact h.safe
  | succ n ih =>
    intro x
    constructor
    · rintro ⟨h1, a, -, h2⟩
      exact ⟨(h.safe x).1 (safe_of_iter n x h1), a,
        fun w _ => (ih _).1 (h.next x a w ▸ h2 w)⟩
    · rintro ⟨h1, a, h2⟩
      refine ⟨(ih x).2 (kernN_succ_sub S n ⟨h1, a, h2⟩), a, h.fair x h1 a fun w => ?_, fun w => ?_⟩
      · exact kernN_anti S (Nat.zero_le n) (h2 w (h.adm x w))
      · rw [h.next]; exact (ih _).2 (h2 w (h.adm x w))

/-- The formula repo's kernel is what survives every finite number of dates. -/
theorem kernelR_iff {S : Sys X A W} {c : CorrSystem X A W} {v : Viability X} (h : Reads S c v) (x : X) :
    kernelR c v x ↔ ∀ n, x ∈ KernN S n :=
  forall_congr' fun n => iter_iff h n x

/-- The library's kernel always lies in it. -/
theorem kern_sub_kernelR {S : Sys X A W} {c : CorrSystem X A W} {v : Viability X} (h : Reads S c v)
    {x : X} (hx : x ∈ Kern S) : kernelR c v x :=
  (kernelR_iff h x).2 fun n => kern_sub_kernN S n hx

/-- Choose a number once, then count down. -/
def pick : Sys (Option ℕ) ℕ Unit :=
  ⟨fun x a _ => match x with | none => some a | some n => some (n - 1), fun _ => Set.univ,
    {x | x ≠ some 0}⟩

/-- The same as a correspondence. -/
def pickC : CorrSystem (Option ℕ) ℕ Unit :=
  ⟨fun _ _ => True, pick.F⟩

/-- Its one leg. -/
def pickV : Viability (Option ℕ) := ⟨fun x => x ≠ some 0, fun _ => True, fun _ => True, fun _ => True⟩

theorem pick_reads : Reads pick pickC pickV :=
  ⟨fun _ _ => trivial, fun _ _ _ => rfl, fun _ => ⟨fun h => h.1, fun h => ⟨h, trivial, trivial, trivial⟩⟩,
    fun _ _ _ _ => trivial⟩

/-- **NEGATIVE: the two kernels are not one by definition (PROVED).** The choice is among all numbers. For every
number of dates some choice survives, so the start is in the formula repo's kernel. No choice survives
for ever, so it is not in the library's. -/
theorem kernels_differ_NEGATIVE : kernelR pickC pickV none ∧ none ∉ Kern pick := by
  have h1 : ∀ n k, n < k → some k ∈ KernN pick n := by
    intro n
    induction n with
    | zero => intro k hk; show some k ≠ some 0; simp; omega
    | succ n ih =>
      intro k hk
      exact ⟨by show some k ≠ some 0; simp; omega, 0, fun _ _ => ih (k - 1) (by omega)⟩
  have h2 : ∀ k, some k ∉ Kern pick := by
    intro k
    induction k with
    | zero => exact fun h => (kern_inv pick).1 h rfl
    | succ k ih =>
      intro h
      obtain ⟨a, ha⟩ := (kern_inv pick).2 _ h
      exact ih (ha () trivial)
  refine ⟨(kernelR_iff pick_reads _).2 fun n => ?_, fun h => ?_⟩
  · cases n with
    | zero => show (none : Option ℕ) ≠ some 0; simp
    | succ n =>
      exact ⟨by show (none : Option ℕ) ≠ some 0; simp, n + 1, fun _ _ => h1 n (n + 1) (by omega)⟩
  · obtain ⟨a, ha⟩ := (kern_inv pick).2 _ h
    exact h2 a (ha () trivial)

end General

/-! ## The core -/

section Core

open CoreStartsThatLast
open EndogenousLoopClosure CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk
  CompleteLoopRepairInfinite CompleteLoopVoteTree CompleteLoopVoteTreeRange CompleteLoopVoteTreeCut
  CompleteLoopVoteNode CompleteLoopNodeRange CompleteLoopOutOfOrder InstitutionalAccessControl
open CompleteLoopTreeRangeInfinite (ich)

variable {I St : Type} {κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- **The core as a correspondence of the formula repo.** `Γ` is the decisions that keep the limits at a
state, `T` is one date of the loop, and the disturbance is the shock. -/
noncomputable def coreCorr (D : VData I κ J) (u : ℝ) (L : ℕ) (e : St → Disturbance)
    (x0 : InstitutionalState) : CorrSystem (LoopState I) (Choice I L) St :=
  ⟨Fair D u, next D u e x0⟩

/-- **The four legs of the formula for the core**, at the floor `m`. Physical: capital and capacity are at
least `m`. Financial: nobody owes anything. Institutional: the charter is that of `x0`. The fourth: every
decision so far kept the limits. -/
def coreLegs (x0 : InstitutionalState) (m : ℝ) : Viability (LoopState I) where
  physical := fun s => m ≤ stock s ∧ m ≤ s.room
  financial := fun s => ∀ j, 0 ≤ s.claims j
  institutional := fun s => SameCharter x0 s.inst
  coordinational := fun s => s.kept

variable {D : VData I κ J} {u : ℝ} {L : ℕ} {e : St → Disturbance} {x0 : InstitutionalState}

theorem core_reads [Nonempty St] (m : ℝ) :
    Reads (loopSys D u L e x0 m) (coreCorr D u L e x0) (coreLegs x0 m) where
  adm := fun _ _ => trivial
  next := fun _ _ _ => rfl
  safe := fun _ => ⟨fun h => ⟨h.2.2.2, h.2.2.1, h.2.1, h.1.1, h.1.2⟩,
    fun h => ⟨⟨h.2.2.2.1, h.2.2.2.2⟩, h.2.2.1, h.2.1, h.1⟩⟩
  fair := fun _ _ _ h => by
    obtain ⟨w⟩ := ‹Nonempty St›
    exact (h w).1.2

/-- **The three repos agree on the core (PROVED).** For a start `s` these say the same: some floor above
zero has it in the kernel of the formula repo; some floor above zero has it in the kernel of the viability
library; and the start can last in the sense of the core. -/
theorem three_agree [Fintype St] [Nonempty St] [Nonempty I] (b : VoteBase D (L * u)) (hu : 0 ≤ u)
    (hx0 : InstitutionalViability x0) (s : LoopState I) :
    ((∃ m > 0, kernelR (coreCorr D u L e x0) (coreLegs x0 m) s) ↔ CanLast D e x0 L s) ∧
    ((∃ m > 0, s ∈ Kern (loopSys D u L e x0 m)) ↔ CanLast D e x0 L s) := by
  have h2 := lasts_iff (e := e) b hu hx0 s
  refine ⟨⟨fun ⟨m, hm, h⟩ => canLast_of_kernN b hu hx0 hm ((kernelR_iff (core_reads m) s).1 h),
    fun h => ?_⟩, h2⟩
  obtain ⟨m, hm, h'⟩ := h2.2 h
  exact ⟨m, hm, kern_sub_kernelR (core_reads m) h'⟩

/-! ### The path as `S(t+1) = T(S(t), Γ(S(t)))` -/

/-- The first `t` shocks of a sequence, as a node of the tree. -/
def nodeAt (ω : ℕ → St) (t : ℕ) : IHist St := ⟨t, fun i => ω i⟩

theorem ich_nodeAt (ω : ℕ → St) (t : ℕ) : ich (nodeAt ω t) (ω t) = nodeAt ω (t + 1) := by
  unfold ich nodeAt
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [Fin.snoc_last]
  · simp [Fin.snoc_castSucc]

/-- **The formula for one sequence of shocks.** The state is what has happened so far and the state of the
loop. `Γ` is a rule `g` that reads both, `T` is one date of the loop. -/
noncomputable def formulaOf (D : VData I κ J) (u : ℝ) (e : St → Disturbance) (x0 : InstitutionalState)
    (g : IHist St → LoopState I → Choice I L) (ω : ℕ → St) :
    System (IHist St × LoopState I) (Choice I L) where
  gamma := fun s => g s.1 s.2
  transition := fun s q => (ich s.1 (ω s.1.1), next D u e x0 s.2 q (ω s.1.1))

theorem path_first (g : IHist St → LoopState I → Choice I L) (ω : ℕ → St) (s : LoopState I) (t : ℕ) :
    (path (formulaOf D u e x0 g ω) (nodeAt ω 0, s) t).1 = nodeAt ω t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show ich (path (formulaOf D u e x0 g ω) (nodeAt ω 0, s) t).1
      (ω (path (formulaOf D u e x0 g ω) (nodeAt ω 0, s) t).1.1) = _
    rw [ih]; exact ich_nodeAt ω t

/-- **The vote equilibrium is the formula, and it stays in the kernel (PROVED).** From every start that can
last, under the conditions of `loop_runs_in_kernel`, there is a vote equilibrium with no last date. Along
every sequence of shocks its states are `S(t+1) = T(S(t), Γ(S(t)))`, with `Γ` its decisions, and every one of
them is in the formula repo's kernel at one floor above zero. -/
theorem core_is_the_formula [Fintype St] [DecidableEq St] [Nonempty St] [Nonempty I]
    {P : List St → St → ℝ} (b : VoteBase D (L * u))
    (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1) (ht : D.topUp = 0) (hu : 0 ≤ u)
    (hx0 : InstitutionalViability x0) (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    {s : LoopState I} (h : CanLast D e x0 L s) {f : LevyRule St} (hf : ∀ g x, f g x ≤ L) {k : ℕ}
    (hrow : ∀ n, row (itree St) (fromStart e x0 s.inst f P (atStart D s) u).kap n ≤ k) :
    ∃ (m cT : ℝ) (z : Plan (IHist St)) (a : I → IHist St → ℝ), 0 < m ∧
      (fromStart e x0 s.inst f P (atStart D s) u).VoteEq cT z a ∧
      ∀ (ω : ℕ → St) (t : ℕ),
        (path (formulaOf D u e x0 (fun n _ => choiceAtN
            ((fromStart e x0 s.inst f P (atStart D s) u).full cT) e x0 s.inst f hf z a n) ω)
          (nodeAt ω 0, s) t).2
          = stateAtN ((fromStart e x0 s.inst f P (atStart D s) u).full cT) e x0 s.inst f z a (nodeAt ω t) ∧
        kernelR (coreCorr D u L e x0) (coreLegs x0 m)
          (path (formulaOf D u e x0 (fun n _ => choiceAtN
              ((fromStart e x0 s.inst f P (atStart D s) u).full cT) e x0 s.inst f hf z a n) ω)
            (nodeAt ω 0, s) t).2 := by
  obtain ⟨m, cT, z, a, h1, -, hv, h2, h3⟩ := loop_runs_in_kernel b hj ht hu hx0 hP hP1 h hf hrow
  refine ⟨m, cT, z, a, h1, hv, fun ω t => ?_⟩
  have key : ∀ t, (path (formulaOf D u e x0 (fun n _ => choiceAtN
            ((fromStart e x0 s.inst f P (atStart D s) u).full cT) e x0 s.inst f hf z a n) ω)
          (nodeAt ω 0, s) t).2
      = stateAtN ((fromStart e x0 s.inst f P (atStart D s) u).full cT) e x0 s.inst f z a (nodeAt ω t) := by
    intro t
    induction t with
    | zero =>
      have h0 : nodeAt ω 0 = first := by unfold nodeAt first; congr 1; funext i; exact i.elim0
      rw [h0, h2]; rfl
    | succ t ih =>
      have h4 := path_first (D := D) (u := u) (e := e) (x0 := x0) (fun n _ => choiceAtN
        ((fromStart e x0 s.inst f P (atStart D s) u).full cT) e x0 s.inst f hf z a n) ω s t
      show next D u e x0 _ (choiceAtN _ e x0 s.inst f hf z a _) (ω _) = _
      rw [ih, h4, ← ich_nodeAt]
      exact (h3 _).2 _
  exact ⟨key t, by rw [key t]; exact kern_sub_kernelR (core_reads m) (h3 _).1⟩

/-- **A rule that reads the state alone is enough to last (PROVED).** One `Γ` that reads only the state of
the loop, not the past, keeps every start of the kernel in it, along every sequence of shocks. -/
theorem state_rule_lasts (m : ℝ) :
    ∃ Γ : LoopState I → Choice I L, ∀ s ∈ Kern (loopSys D u L e x0 m), ∀ (ω : ℕ → St) (t : ℕ),
      (path (formulaOf D u e x0 (fun _ => Γ) ω) (nodeAt ω 0, s) t).2 ∈ Kern (loopSys D u L e x0 m) := by
  classical
  have h := (kern_inv (loopSys D u L e x0 m)).2
  let Γ : LoopState I → Choice I L := fun s =>
    if hs : s ∈ Kern (loopSys D u L e x0 m) then (h s hs).choose else ⟨0, 0, 0, fun _ => 0⟩
  refine ⟨Γ, fun s hs ω t => ?_⟩
  induction t with
  | zero => exact hs
  | succ t ih =>
    have h1 := (h _ ih).choose_spec (ω (path (formulaOf D u e x0 (fun _ => Γ) ω) (nodeAt ω 0, s) t).1.1)
      trivial
    have h2 : Γ (path (formulaOf D u e x0 (fun _ => Γ) ω) (nodeAt ω 0, s) t).2 = (h _ ih).choose :=
      dite_eq_left ih
    rw [← h2] at h1
    exact h1

end Core

end CoreThreeRepos

#print axioms CoreThreeRepos.safe_of_iter
#print axioms CoreThreeRepos.iter_iff
#print axioms CoreThreeRepos.kernelR_iff
#print axioms CoreThreeRepos.kern_sub_kernelR
#print axioms CoreThreeRepos.pick_reads
#print axioms CoreThreeRepos.kernels_differ_NEGATIVE
#print axioms CoreThreeRepos.core_reads
#print axioms CoreThreeRepos.three_agree
#print axioms CoreThreeRepos.ich_nodeAt
#print axioms CoreThreeRepos.path_first
#print axioms CoreThreeRepos.core_is_the_formula
#print axioms CoreThreeRepos.state_rule_lasts
