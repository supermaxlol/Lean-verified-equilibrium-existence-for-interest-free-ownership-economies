/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopOutOfOrder

/-!
# Which starts let the loop go on for ever

The start is what a date hands on: the claims of each household, the compute capacity, and the institution with
its money and its yearly cost. Two questions are kept apart.

* **What is possible** (`lasts_iff`). Somebody picks everybody's decisions, inside the limits of the core, and
  shocks from a given list do their worst. From which starts can the loop go on for ever? This is a
  viability kernel of the library (`OWRV.RecursiveViability.Kern`).
* **What happens** (`loop_runs_in_kernel`). In the core people choose for themselves and vote. From each of these
  starts there is a vote equilibrium with no last date, and it stays in the kernel.

## PROVED

- `lasts_iff`: some floor `m > 0` has the start in its kernel **if and only if** (`CanLast`)
  1. the limits were kept, the charter is that of `x0`, and no claim is negative;
  2. capital and capacity are above zero;
  3. every household has work or claims;
  4. a shock that doubles the costs is on the list only if there are no costs;
  5. if the money can be taken, the cap `L` on the levy covers two years of costs, `2 A ≤ L`. If not, `A < L`, or
     `A = L` with a year of costs in stock.
  Patience is not in the list, nor the size of first capital, claims or capacity.
- `canLast_of_kernN`: a start that survives every finite number of dates is in the set. So a start outside fails by
  some date, at every floor.
- `no_rescue`: outside the set nobody can rescue the start: every strategy, also one that remembers every shock, fails at
  some horizon.
- `loop_runs_in_kernel`: from every start in the set, for every levy rule under the cap whose failures come at most
  `k` in a row, there is a vote equilibrium with no last date whose first state is the start. Its states follow the
  system's step and are in the kernel at one floor. `rule_of_repairable` gives such a levy rule.
- `starts_witness`: yearly numbers.

That the institution has to be in order is not put into the safe set. It comes out (`back_in_order`): while it is out of
order nobody adds to claims, so capital wears out and passes any floor.

When the money can be taken, `2 A ≤ L` lets the levy `2 A` cover every repair. So financing is shut at most at the first date,
and claims that wear out in a shut date don't have to be won back again and again. That is why no
condition on the size of capacity or on wear is needed.

`loop_runs_in_kernel` needs conditions that `lasts_iff` doesn't:
- a household that never works is impatient enough, `β (1 - δ) ^ (1 - σ) < 1`;
- every shock on the list has a chance above zero, and there are finitely many;
- a levy rule is given, with a bound on failures in a row.
Both use the conditions of the core on technology and on the levy, `VoteBase` at the cap `L u`.

## NEGATIVE

- `short_levy_NEGATIVE`: with the cap equal to the cost and one year of costs in stock, one first levy below the cost
  can't be made good later.
- `starts_NEGATIVE`: at yearly numbers, starts that can't last: one unit of money missing at a cap equal to the cost; money
  that can be taken with a cap one unit below two years of costs; no capital.
- `no_means_NEGATIVE`: a household with neither work nor claims.

## Limits

- For ever means on every history, not with chance one. The floor is one number for all histories, and it depends on the start.
- Shocks that double the costs do so for good. With a bound on their number
  (`CompleteLoopRepairLasting.lasting_no_last_date`) more starts last. That case is not covered: here a shock on the list can
  come again and again.
- An institution with another charter fails condition 1 by definition. A change of charter before the first date
  repairs that (`CompleteLoopOutOfOrder.refound_first`).
- Shocks hit the institution only. Labour and the ballot are the same at all dates. There is one good, and the levy rule is given.
- The kernel of one given floor is not described. Only the union over all floors above zero is.

**Built on.** `CompleteLoopOutOfOrder.repair_first` and `capped_in_order`, `CompleteLoopVoteTreeCut`, and the library's
`Kern`, `KernN`, `strategy_preserves` and `recursive_sub_kern`.
-/

namespace CoreStartsThatLast

open Finset
open OWRV.RecursiveViability
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk CompleteLoopRepairTree
  CompleteLoopRepairLedger CompleteLoopRepairInfinite CompleteLoopVoteTreeHouse CompleteLoopVoteTree
  CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange CompleteLoopVoteNode CompleteLoopVoteTreeCut
  CompleteLoopNodeRange CompleteLoopOutOfOrder CompleteLoopRationed CompleteLoopVoteMarket
  CrraGeneralSigma
open CompleteLoopTreeRangeInfinite (ich ipar_ich)

universe u

/-! ## The state, the decisions and the step -/

/-- **What a date hands on.** The claims of each household, the compute capacity, the institution
with its money and its costs, and whether every decision so far kept the limits. -/
structure LoopState (I : Type*) where
  claims : I → ℝ
  room : ℝ
  inst : InstitutionalState
  kept : Prop

/-- **What is decided at a date.** The levy, at most the cap `L`, how it is split between claims and
work, how much new compute is built, and the claims each household carries out. -/
structure Choice (I : Type*) (L : ℕ) where
  levy : Fin (L + 1)
  split : ℝ
  invest : ℝ
  save : I → ℝ

section Defs

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] {St : Type*}

/-- Capital is the sum of claims. -/
def stock (s : LoopState I) : ℝ := ∑ j, s.claims j

variable (D : VData I κ J) (u : ℝ) {L : ℕ}

/-- Output at a state. -/
noncomputable def out (s : LoopState I) : ℝ := D.prod.Y s.room (stock s)

/-- What claims earn together: capital's share less its part of the levy, the rent that is not
invested, and undepreciated capital. -/
noncomputable def capPay (s : LoopState I) (q : Choice I L) : ℝ :=
  (D.prod.α - q.split * ((q.levy : ℕ) * u)) * out D s + (D.prod.rn s.room (stock s) - q.invest)
    + (1 - D.P.δ) * stock s

/-- Wages together, less labour's part of the levy. -/
noncomputable def workPay (s : LoopState I) (q : Choice I L) : ℝ :=
  (D.prod.ω - (1 - q.split) * ((q.levy : ℕ) * u)) * out D s

/-- What household `j` consumes. -/
noncomputable def eat (s : LoopState I) (q : Choice I L) (j : I) : ℝ :=
  capPay D u s q / stock s * s.claims j + D.ℓ j * workPay D u s q - q.save j

/-- **The decision keeps the limits**: the split is on the ballot, new compute is paid from the rent,
nobody borrows, everybody consumes, and nobody adds to claims while the institution is
out of order. -/
structure Fair (s : LoopState I) (q : Choice I L) : Prop where
  split_mem : q.split ∈ Set.Icc D.tlo D.thi
  invest_mem : 0 ≤ q.invest ∧ q.invest ≤ D.prod.rn s.room (stock s)
  save_nonneg : ∀ j, 0 ≤ q.save j
  eat_pos : ∀ j, 0 < eat D u s q j
  shut : ¬ InstitutionalViability s.inst → ∀ j, q.save j ≤ (1 - D.P.δ) * s.claims j

/-- **One date of the loop.** -/
noncomputable def next (e : St → Disturbance) (x0 : InstitutionalState) (s : LoopState I)
    (q : Choice I L) (w : St) : LoopState I where
  claims := q.save
  room := (1 - D.dc) * s.room + q.invest / D.bc
  inst := riskStep x0 s.inst q.levy (e w)
  kept := s.kept ∧ Fair D u s q

/-- **Safe at the floor `m`**: the limits were kept, the charter is that of `x0`, no claim is negative,
and capital and capacity are at least `m`. That the institution is in order is not asked. -/
def Safe (x0 : InstitutionalState) (m : ℝ) : Set (LoopState I) :=
  {s | s.kept ∧ SameCharter x0 s.inst ∧ (∀ j, 0 ≤ s.claims j) ∧ m ≤ stock s ∧ m ≤ s.room}

/-- **The loop as a system of the viability library.** -/
noncomputable def loopSys (L : ℕ) (e : St → Disturbance) (x0 : InstitutionalState) (m : ℝ) :
    Sys (LoopState I) (Choice I L) St :=
  ⟨next D u e x0, fun _ => Set.univ, Safe x0 m⟩

/-- **The institution can be kept in order for good** under the cap `L`, whatever comes from the list
`e`. A shock that doubles the costs is on the list only if there are no costs. If the money
can be taken, the cap covers two years of costs. If it can't, the cap is above the cost, or equal to it with a
year of costs in stock. -/
def Repairable (e : St → Disturbance) (L : ℕ) (y : InstitutionalState) : Prop :=
  ((∃ w, e w = Disturbance.costSurge) → adminCost y = 0) ∧
  ((∃ w, e w = Disturbance.budgetCut) → 2 * adminCost y ≤ L) ∧
  (adminCost y < L ∨ (adminCost y = L ∧ adminCost y ≤ y.budget))

/-- **The starts that last.** -/
structure CanLast (e : St → Disturbance) (x0 : InstitutionalState) (L : ℕ) (s : LoopState I) :
    Prop where
  kept : s.kept
  charter : SameCharter x0 s.inst
  claims_nonneg : ∀ j, 0 ≤ s.claims j
  stock_pos : 0 < stock s
  room_pos : 0 < s.room
  /-- everybody has work or claims -/
  means : ∀ j, 0 < D.ℓ j ∨ 0 < s.claims j
  order : Repairable e L s.inst

end Defs

/-- The step reads technology, work, wear, the ballot and what capacity costs, and nothing else. -/
theorem next_same {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] {St : Type*}
    {D D' : VData I κ J} (h1 : D'.prod = D.prod) (h2 : D'.ℓ = D.ℓ) (h3 : D'.P.δ = D.P.δ)
    (h4 : D'.tlo = D.tlo) (h5 : D'.thi = D.thi) (h6 : D'.dc = D.dc) (h7 : D'.bc = D.bc) (u : ℝ) {L : ℕ}
    (e : St → Disturbance) (x0 : InstitutionalState) :
    next (L := L) D' u e x0 = next D u e x0 := by
  have hc : ∀ (s : LoopState I) (q : Choice I L), eat D' u s q = eat D u s q := fun s q => by
    funext j
    unfold eat capPay workPay out
    rw [h1, h2, h3]
  have hf : ∀ (s : LoopState I) (q : Choice I L), Fair D' u s q ↔ Fair D u s q := fun s q =>
    ⟨fun h => ⟨by rw [← h4, ← h5]; exact h.split_mem, by rw [← h1]; exact h.invest_mem, h.save_nonneg,
      by rw [← hc]; exact h.eat_pos, by rw [← h3]; exact h.shut⟩,
     fun h => ⟨by rw [h4, h5]; exact h.split_mem, by rw [h1]; exact h.invest_mem, h.save_nonneg,
      by rw [hc]; exact h.eat_pos, by rw [h3]; exact h.shut⟩⟩
  funext s q w
  unfold next
  rw [h6, h7, propext (hf s q)]

/-! ## Outside the set nobody can rescue the start -/

section Runs

variable {X A W : Type*} (S : Sys X A W)

/-- From a state in the `n`th iterate there is a run of `n` dates against one shock repeated. -/
theorem run_of_kernN {w : W} (hw : ∀ x, w ∈ S.adm x) (a0 : A) (n : ℕ) :
    ∀ x ∈ KernN S n, ∃ (p : ℕ → X) (q : ℕ → A), p 0 = x ∧ (∀ t < n, p (t + 1) = S.F (p t) (q t) w) ∧
      ∀ t ≤ n, p t ∈ S.K := by
  induction n with
  | zero =>
    intro x hx
    exact ⟨fun _ => x, fun _ => a0, rfl, fun t ht => absurd ht (Nat.not_lt_zero _), fun t _ => hx⟩
  | succ n ih =>
    rintro x ⟨hx, a, ha⟩
    obtain ⟨p, q, h0, h1, h2⟩ := ih _ (ha w (hw x))
    refine ⟨fun t => Nat.casesOn t x p, fun t => Nat.casesOn t a q, rfl, fun t ht => ?_, fun t ht => ?_⟩
    · cases t with
      | zero => exact h0
      | succ t => exact h1 t (by omega)
    · cases t with
      | zero => exact hx
      | succ t => exact h2 t (by omega)

end Runs

section Only

variable {St : Type*} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  {D : VData I κ J} {u : ℝ} {L : ℕ} {e : St → Disturbance} {x0 : InstitutionalState}

/-- The most that capital can be a date later. -/
noncomputable def grow (D : VData I κ J) (K : ℝ) : ℝ := D.prod.top K + (1 - D.P.δ) * K

theorem grow_mono (b : VoteBase D (L * u)) {K K' : ℝ} (hK : 0 < K) (h : K ≤ K') :
    grow D K ≤ grow D K' :=
  add_le_add (b.mreg.top_mono hK h)
    (mul_le_mul_of_nonneg_left h (by linarith [b.δ_lt_one]))

/-- What everybody eats and saves is no more than output and what is left of capital. -/
theorem save_le [Nonempty I] (b : VoteBase D (L * u)) (hu : 0 ≤ u) {s : LoopState I} {q : Choice I L}
    (hK : 0 < stock s) (hC : 0 < s.room) (h : Fair D u s q) : ∑ j, q.save j ≤ grow D (stock s) := by
  have hY : 0 < out D s := b.mreg.Y_pos hC hK
  have h1 : ∑ j, eat D u s q j = capPay D u s q + workPay D u s q - ∑ j, q.save j := by
    unfold eat
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, b.ℓ_sum, one_mul]
    congr 2
    exact div_mul_cancel₀ _ hK.ne'
  have h2 : 0 ≤ ∑ j, eat D u s q j := sum_nonneg fun j _ => (h.eat_pos j).le
  have h3 := rn_le b.mreg hC hK
  have h4 : 0 ≤ ((q.levy : ℕ) : ℝ) * u * out D s := by positivity
  have h5 := b.mreg.shares
  have h6 : (D.prod.α + D.prod.γ + D.prod.ω) * out D s ≤ 1 * out D s :=
    mul_le_mul_of_nonneg_right h5 hY.le
  have h7 : out D s ≤ D.prod.top (stock s) := b.mreg.Y_le_top hC hK
  have h8 := h.invest_mem.1
  have h9 : D.prod.rn s.room (stock s) ≤ D.prod.γ * out D s := h3
  unfold grow
  unfold capPay workPay at h1
  nlinarith

variable {m : ℝ} {n : ℕ} {p : ℕ → LoopState I} {q : ℕ → Choice I L} {w : St}

/-- What a run of `n` dates in the safe set, against one shock repeated, has at each date. -/
structure Run (D : VData I κ J) (u : ℝ) (e : St → Disturbance) (x0 : InstitutionalState) (m : ℝ)
    (w : St) (n : ℕ) (p : ℕ → LoopState I) (q : ℕ → Choice I L) : Prop where
  step : ∀ t < n, p (t + 1) = next D u e x0 (p t) (q t) w
  safe : ∀ t ≤ n, p t ∈ Safe (I := I) x0 m

theorem Run.fair (r : Run D u e x0 m w n p q) {t : ℕ} (ht : t < n) : Fair D u (p t) (q t) := by
  have := (r.safe (t + 1) ht).1
  rw [r.step t ht] at this
  exact this.2

theorem Run.inst (r : Run D u e x0 m w n p q) {t : ℕ} (ht : t < n) :
    (p (t + 1)).inst = riskStep x0 (p t).inst (q t).levy (e w) := by rw [r.step t ht]; rfl

theorem Run.stock (r : Run D u e x0 m w n p q) {t : ℕ} (ht : t < n) :
    stock (p (t + 1)) = ∑ j, (q t).save j := by rw [r.step t ht]; rfl

/-- Capital along a run stays below a bound that depends on the start and the date only. -/
theorem Run.le_grow [Nonempty I] (r : Run D u e x0 m w n p q) (b : VoteBase D (L * u)) (hu : 0 ≤ u)
    (hm : 0 < m) {t : ℕ} (ht : t ≤ n) :
    CoreStartsThatLast.stock (p t) ≤ (grow D)^[t] (CoreStartsThatLast.stock (p 0)) := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    have h1 := r.safe t (by omega)
    rw [r.stock ht, Function.iterate_succ_apply']
    exact (save_le b hu (hm.trans_le h1.2.2.2.1) (hm.trans_le h1.2.2.2.2) (r.fair ht)).trans
      (grow_mono b (hm.trans_le h1.2.2.2.1) (ih (by omega)))

/-- **A run that is long enough has the institution in order again (PROVED).** While it is out of order
nobody adds to claims, so capital wears out and passes the floor. The length depends on the start and
the date only. -/
theorem back_in_order [Nonempty I] (b : VoteBase D (L * u)) (hu : 0 ≤ u) (hm : 0 < m)
    (K0 : ℝ) (N : ℕ) :
    ∃ M, N ≤ M ∧ ∀ (w : St) (p : ℕ → LoopState I) (q : ℕ → Choice I L), stock (p 0) = K0 →
      Run D u e x0 m w M p q → ∃ t, N ≤ t ∧ t < M ∧ InstitutionalViability (p t).inst := by
  have hd0 : 0 ≤ 1 - D.P.δ := by linarith [b.δ_lt_one]
  have hd1 : 1 - D.P.δ < 1 := by linarith [b.δ_pos]
  obtain ⟨i, hi⟩ : ∃ i : ℕ, (1 - D.P.δ) ^ i * (grow D)^[N] K0 < m := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hd0 hd1).mul_const ((grow D)^[N] K0)
    rw [zero_mul] at h
    exact (h.eventually (gt_mem_nhds hm)).exists
  refine ⟨N + i, Nat.le_add_right _ _, fun w p q h0 r => ?_⟩
  by_contra hno
  push Not at hno
  have key : ∀ k ≤ i, stock (p (N + k)) ≤ (1 - D.P.δ) ^ k * (grow D)^[N] K0 := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [pow_zero, one_mul, ← h0]
      exact r.le_grow b hu hm (by omega)
    | succ k ih =>
      intro hk
      have ht : N + k < N + i := by omega
      rw [show N + (k + 1) = N + k + 1 from rfl, r.stock ht, pow_succ', mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih (by omega)) hd0)
      unfold stock
      rw [mul_sum]
      exact sum_le_sum fun j _ => (r.fair ht).shut (hno _ (by omega) ht) j
  exact absurd ((r.safe (N + i) le_rfl).2.2.2.1.trans (key i le_rfl)) (not_le.2 hi)

/-- In order after a date: the levy covered the cost, and the levy is at most the cap. -/
theorem Run.covered (r : Run D u e x0 m w n p q) (hx0 : InstitutionalViability x0) {t : ℕ} (ht : t < n)
    (hv : InstitutionalViability (p (t + 1)).inst) :
    2 * adminCost (disturbedState (p t).inst (e w)) ≤ (disturbedState (p t).inst (e w)).budget + L := by
  rw [r.inst ht, (repair_iff hx0 (r.safe t ht.le).2.1 _ _).1] at hv
  have := (q t).levy.2
  unfold repairCost at hv
  omega

theorem Run.cost (r : Run D u e x0 m w n p q) {t : ℕ} (ht : t < n) :
    adminCost (p (t + 1)).inst
      = if e w = Disturbance.costSurge then 2 * adminCost (p t).inst else adminCost (p t).inst := by
  rw [r.inst ht, adminCost_riskStep, adminCost_disturbed]

theorem Run.money (r : Run D u e x0 m w n p q) {t : ℕ} (ht : t < n) :
    (p (t + 1)).inst.budget ≤ (p t).inst.budget + L - adminCost (p (t + 1)).inst := by
  rw [r.cost ht, r.inst ht, budget_riskStep, adminCost_disturbed, budget_disturbed]
  have := (q t).levy.2
  split_ifs <;> omega

/-- **What survives every finite number of dates can last (PROVED).** The start is in every iterate of
the library at a floor `m` above zero. Then it is in the set. -/
theorem canLast_of_kernN [Nonempty St] [Nonempty I] (b : VoteBase D (L * u)) (hu : 0 ≤ u)
    (hx0 : InstitutionalViability x0) (hm : 0 < m) {s : LoopState I}
    (h : ∀ n, s ∈ KernN (loopSys D u L e x0 m) n) : CanLast D e x0 L s := by
  have a0 : Choice I L := ⟨0, 0, 0, fun _ => 0⟩
  have hrun : ∀ (w : St) (n : ℕ), ∃ p q, p 0 = s ∧ Run (L := L) D u e x0 m w n p q := fun w n => by
    obtain ⟨p, q, h0, h1, h2⟩ := run_of_kernN (loopSys D u L e x0 m) (w := w) (fun _ => trivial) a0 n s (h n)
    exact ⟨p, q, h0, h1, h2⟩
  obtain ⟨w0⟩ := ‹Nonempty St›
  have hs := h 0
  -- a date `t` past `N` after which the institution is in order
  have hback : ∀ (w : St) (N : ℕ), ∃ n p q t, p 0 = s ∧ Run (L := L) D u e x0 m w n p q ∧ N ≤ t ∧ t < n ∧
      InstitutionalViability (p (t + 1)).inst := fun w N => by
    obtain ⟨M, hM, hb⟩ := back_in_order (e := e) (x0 := x0) (L := L) b hu hm (stock s) (N + 1)
    obtain ⟨p, q, h0, r⟩ := hrun w M
    obtain ⟨t, h1, h2, h3⟩ := hb w p q (by rw [h0]) r
    obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    exact ⟨M, p, q, t, h0, r, by omega, by omega, h3⟩
  have hsurge : (∃ w, e w = Disturbance.costSurge) → adminCost s.inst = 0 := by
    rintro ⟨w, hw⟩
    by_contra hA
    obtain ⟨n, p, q, t, h0, r, h1, h2, h3⟩ := hback w (s.inst.budget + L * L + L)
    have key : ∀ t ≤ n, t + 1 ≤ adminCost (p t).inst ∧
        (p t).inst.budget ≤ s.inst.budget + min t L * L := by
      intro t
      induction t with
      | zero => intro _; rw [h0]; exact ⟨by omega, by simp⟩
      | succ t ih =>
        intro ht
        obtain ⟨i1, i2⟩ := ih (by omega)
        have h4 := r.cost (t := t) ht
        have h5 := r.money (t := t) ht
        rw [ite_eq_left hw] at h4
        refine ⟨by omega, ?_⟩
        rcases lt_or_ge t L with h6 | h6
        · rw [min_eq_left h6.le] at i2
          rw [min_eq_left (by omega : t + 1 ≤ L), Nat.succ_mul]
          omega
        · rw [min_eq_right h6] at i2
          rw [min_eq_right (by omega : L ≤ t + 1)]
          omega
    obtain ⟨i1, i2⟩ := key t h2.le
    have h4 := r.covered hx0 h2 h3
    rw [adminCost_disturbed, budget_disturbed, ite_eq_left hw, ite_eq_right (by rw [hw]; decide)] at h4
    have h5 : min t L * L ≤ L * L := Nat.mul_le_mul_right _ (min_le_right _ _)
    omega
  have hcut : (∃ w, e w = Disturbance.budgetCut) → 2 * adminCost s.inst ≤ L := by
    rintro ⟨w, hw⟩
    obtain ⟨n, p, q, t, h0, r, -, h2, h3⟩ := hback w 0
    have key : ∀ t ≤ n, adminCost (p t).inst = adminCost s.inst := by
      intro t
      induction t with
      | zero => intro _; rw [h0]
      | succ t ih =>
        intro ht
        rw [r.cost ht, ite_eq_right (by rw [hw]; decide), ih (by omega)]
    have h4 := r.covered hx0 h2 h3
    rw [adminCost_disturbed, budget_disturbed, ite_eq_left hw, ite_eq_right (by rw [hw]; decide),
      key t h2.le] at h4
    omega
  refine ⟨hs.1, hs.2.1, hs.2.2.1, hm.trans_le hs.2.2.2.1, hm.trans_le hs.2.2.2.2, fun j => ?_,
    hsurge, hcut, ?_⟩
  · -- no work and no claims: nothing to eat
    by_contra hno
    push Not at hno
    obtain ⟨p, q, h0, r⟩ := hrun w0 1
    have h1 := r.fair (t := 0) one_pos
    have h2 := h1.eat_pos j
    have h3 := h1.save_nonneg j
    unfold eat at h2
    rw [h0, le_antisymm hno.2 (hs.2.2.1 j), le_antisymm hno.1 (b.ℓ_nonneg j)] at h2
    linarith
  · by_contra hno
    push Not at hno
    obtain ⟨h1, h2⟩ := hno
    by_cases hw : e w0 = Disturbance.costSurge
    · have h3 := hsurge ⟨w0, hw⟩
      have := h2 (by omega)
      omega
    obtain ⟨n, p, q, t, h0, r, h3, h4, h5⟩ := hback w0 s.inst.budget
    have key : ∀ t ≤ n, adminCost (p t).inst = adminCost s.inst ∧
        (p t).inst.budget ≤ s.inst.budget - (if L < adminCost s.inst then t else 0) := by
      intro t
      induction t with
      | zero => intro _; rw [h0]; exact ⟨rfl, by split_ifs <;> omega⟩
      | succ t ih =>
        intro ht
        obtain ⟨i1, i2⟩ := ih (by omega)
        have h6 := r.cost (t := t) ht
        have h7 := r.money (t := t) ht
        rw [ite_eq_right hw, i1] at h6
        refine ⟨h6, ?_⟩
        split_ifs at i2 ⊢ <;> omega
    obtain ⟨i1, i2⟩ := key t h4.le
    have h6 := r.covered hx0 h4 h5
    rw [adminCost_disturbed, budget_disturbed, ite_eq_right hw, i1] at h6
    split_ifs at h6 i2 <;> omega

end Only

/-! ## Inside the set the loop runs for ever -/

section Rule

variable {St : Type*} {e : St → Disturbance} {x0 y : InstitutionalState} {L : ℕ}

/-- **A rule that keeps order (PROVED).** Under the cap, and from some date on for good. -/
theorem rule_of_repairable (hx0 : InstitutionalViability x0) (hy : SameCharter x0 y)
    (h : Repairable e L y) :
    ∃ f : LevyRule St, (∀ g x, f g x ≤ L) ∧
      ∃ T, ∀ g : List St, T < g.length → InstitutionalViability (startAt e x0 y f g) := by
  classical
  obtain ⟨h1, h2, h3⟩ := h
  by_cases hs : ∀ s, e s ≠ Disturbance.budgetCut ∧ e s ≠ Disturbance.costSurge
  · refine ⟨capped L, fun _ _ => min_le_left _ _, 2 * adminCost y, fun g hg =>
      capped_in_order hx0 hy hs (by omega) ?_ hg⟩
    rcases h3 with h | ⟨h, h'⟩
    · have : 2 * adminCost y * 1 ≤ 2 * adminCost y * (L - adminCost y) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    · omega
  · have h4 : 2 * adminCost y ≤ L := by
      push Not at hs
      obtain ⟨s, hs⟩ := hs
      by_cases hc : e s = Disturbance.budgetCut
      · exact h2 ⟨s, hc⟩
      · rw [h1 ⟨s, hs hc⟩]; exact Nat.zero_le _
    refine ⟨fun _ _ => 2 * adminCost y, fun _ _ => h4, 0, fun g hg => ?_⟩
    have key : ∀ g : List St, adminCost (startAt e x0 y (fun _ _ => 2 * adminCost y) g) = adminCost y := by
      intro g
      induction g with
      | nil => rfl
      | cons s g ih =>
        show adminCost (riskStep _ _ _ _) = _
        rw [adminCost_riskStep, adminCost_disturbed, ih]
        split_ifs with hc
        · rw [h1 ⟨s, hc⟩]
        · rfl
    rcases g with _ | ⟨s, g⟩
    · exact absurd hg (Nat.lt_irrefl _)
    · rw [(in_order_iff hx0 hy g s).1]
      unfold repairCost
      rw [adminCost_disturbed, key]
      split_ifs with hc
      · rw [h1 ⟨s, hc⟩]; omega
      · omega

end Rule

section Inside

variable {St : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  {D : VData I κ J} {u : ℝ} {L : ℕ} {e : St → Disturbance} {x0 : InstitutionalState}

/-- **The economy that starts at `s`**: first capital, first shares and first capacity are those of `s`. The
rest is `D`. -/
noncomputable def atStart (D : VData I κ J) (s : LoopState I) : VData I κ J :=
  { D with
    P := { D.P with K0 := stock s, cap := fun _ => s.room / Fintype.card J }
    x0 := fun j => s.claims j / stock s }

theorem atStart_base (b : VoteBase D (L * u)) {s : LoopState I} (h : CanLast D e x0 L s) :
    VoteBase (atStart D s) (L * u) ∧ capTot (atStart D s).P = s.room := by
  have hJ : (0 : ℝ) < Fintype.card J := by
    rcases isEmpty_or_nonempty J with hJ | hJ
    · have := b.reg.cap_pos; simp at this
    · exact_mod_cast Fintype.card_pos
  have hc : capTot (atStart D s).P = s.room := by
    show ∑ _j : J, s.room / Fintype.card J = _
    rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hJ.ne']
  refine ⟨{ b with
    reg := { b.reg with
      K0_pos := h.stock_pos
      cap_nonneg := fun _ => div_nonneg h.room_pos.le hJ.le
      cap_pos := by have := h.room_pos; rw [← hc] at this; exact this }
    x0_nonneg := fun j => div_nonneg (h.claims_nonneg j) h.stock_pos.le
    able := fun j => (h.means j).imp_right fun h' => div_pos h' h.stock_pos
    x0_sum := by
      show ∑ j, s.claims j / stock s = 1
      rw [← sum_div]; exact div_self h.stock_pos.ne' }, hc⟩

section Tree

variable {P : List St → St → ℝ} {y : InstitutionalState} {f : LevyRule St}

/-- The state of the loop at a node of the tree. -/
noncomputable def stateAtN (V : VTree (IHist St) I κ J) (e : St → Disturbance)
    (x0 y : InstitutionalState) (f : LevyRule St) (z : Plan (IHist St)) (a : I → IHist St → ℝ)
    (n : IHist St) : LoopState I where
  claims := fun j => ain (frame V fun j => crraUtility (V.σ j)) j (a j) n
  room := cap V z n
  inst := startAt e x0 y f (ihl n)
  kept := True

/-- What is decided at a node. -/
noncomputable def choiceAtN (V : VTree (IHist St) I κ J) (e : St → Disturbance)
    (x0 y : InstitutionalState) (f : LevyRule St) (hf : ∀ h x, f h x ≤ L) (z : Plan (IHist St))
    (a : I → IHist St → ℝ) (n : IHist St) : Choice I L where
  levy := ⟨f (ihl n) (startAt e x0 y f (ihl n)), Nat.lt_succ_of_le (hf _ _)⟩
  split := z n 2
  invest := iN V plain z n
  save := fun j => a j n

variable {cT : ℝ} {z : Plan (IHist St)} {a : I → IHist St → ℝ}

/-- **The equilibrium is a path of the system (PROVED).** At every node the decisions keep the limits,
and the next state is the system's step. -/
theorem node_step [Fintype St] (hu : D.topUp = 0) (hf : ∀ h x, f h x ≤ L)
    (hv : (fromStart e x0 y f P D u).VoteEq cT z a) (n : IHist St)
    (hl : NodeLinks ((fromStart e x0 y f P D u).full cT) z a n) :
    Fair D u (stateAtN ((fromStart e x0 y f P D u).full cT) e x0 y f z a n)
      (choiceAtN ((fromStart e x0 y f P D u).full cT) e x0 y f hf z a n) ∧
    ∀ s, next D u e x0 (stateAtN ((fromStart e x0 y f P D u).full cT) e x0 y f z a n)
        (choiceAtN ((fromStart e x0 y f P D u).full cT) e x0 y f hf z a n) s
      = stateAtN ((fromStart e x0 y f P D u).full cT) e x0 y f z a (ich n s) := by
  classical
  set V := (fromStart e x0 y f P D u).full cT with hV
  have hst : stock (stateAtN V e x0 y f z a n) = kN V plain z n := hl.owned.2
  have hfair : Fair D u (stateAtN V e x0 y f z a n) (choiceAtN V e x0 y f hf z a n) :=
    { split_mem := hv.split_mem n
      invest_mem := by rw [hst]; exact ⟨hl.capacity.1, hl.capacity.2.1.trans_eq (by rw [topUpN_zero _ _ _ hu, add_zero]; rfl)⟩
      save_nonneg := fun j => (hl.saving j).1
      eat_pos := fun j => by
        have h1 := (hl.saving j).2
        unfold eat capPay workPay out
        rw [hst]
        exact h1
      shut := fun hc j => (hv.limits j n).2 (ite_eq_right hc) }
  refine ⟨hfair, fun s => ?_⟩
  have hp : V.tr.par (ich n s) = some n := ipar_ich n s
  unfold next stateAtN choiceAtN
  congr 1
  · funext j
    show a j n = match V.tr.par (ich n s) with | none => V.x0 j * V.P.K0 | some m => a j m
    rw [hp]
  · exact (hl.capacity.2.2 _ hp).symm
  · rw [ihl_ich]; rfl
  · exact propext ⟨fun _ => trivial, fun _ => ⟨trivial, hfair⟩⟩

/-- **The equilibrium stays in the kernel (PROVED).** -/
theorem nodes_in_kern [Fintype St] (hu : D.topUp = 0) (hf : ∀ h x, f h x ≤ L) (hy : SameCharter x0 y)
    (b : VoteBase D (L * u)) (hv : (fromStart e x0 y f P D u).VoteEq cT z a)
    (hl : ∀ n, NodeLinks ((fromStart e x0 y f P D u).full cT) z a n) {m0 : ℝ}
    (h3 : ∀ n, m0 ≤ z n 0) (h4 : ∀ n, cT ≤ z n 1) (n : IHist St) :
    stateAtN ((fromStart e x0 y f P D u).full cT) e x0 y f z a n
      ∈ Kern (loopSys D u L e x0 (min (min m0 D.P.K0) (min cT (capTot D.P)))) := by
  classical
  set V := (fromStart e x0 y f P D u).full cT with hV
  refine ⟨Set.range (stateAtN V e x0 y f z a), ⟨?_, ?_⟩, n, rfl⟩
  · rintro _ ⟨n, rfl⟩
    refine ⟨trivial, startAt_charter hy _, fun j => ?_, ?_, ?_⟩
    · show 0 ≤ ain _ j (a j) n
      unfold ain
      split
      · exact mul_nonneg (b.x0_nonneg j) b.reg.K0_pos.le
      · exact (hv.limits j _).1
    · refine (min_le_left _ _).trans ?_
      rw [show stock (stateAtN V e x0 y f z a n) = kN V plain z n from (hl n).owned.2]
      unfold kN
      split
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h3 _)
    · refine (min_le_right _ _).trans ?_
      show _ ≤ cap V z n
      unfold cap
      split
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h4 _)
  · rintro _ ⟨n, rfl⟩
    exact ⟨choiceAtN V e x0 y f hf z a n, fun s _ => ⟨ich n s, ((node_step hu hf hv n (hl n)).2 s).symm⟩⟩

end Tree

theorem next_start (s : LoopState I) :
    next (L := L) (atStart D s) u e x0 = next D u e x0 :=
  next_same (D := D) (D' := atStart D s) rfl rfl rfl rfl rfl rfl rfl u e x0

/-- **The loop runs in the kernel (PROVED).** The start `s` can last. Take any levy rule under the cap whose
failures, those at the start included, come at most `k` in a row. Households that never work are impatient
enough (`hj`). There is a vote equilibrium with no last date from `s`, its state at the first date is `s`, and at
every node its state is in the kernel at one floor above zero. -/
theorem loop_runs_in_kernel [Fintype St] [DecidableEq St] [Nonempty St] [Nonempty I]
    {P : List St → St → ℝ} (b : VoteBase D (L * u))
    (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1) (ht : D.topUp = 0) (hu : 0 ≤ u)
    (hx0 : InstitutionalViability x0) (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    {s : LoopState I} (h : CanLast D e x0 L s) {f : LevyRule St} (hf : ∀ g x, f g x ≤ L) {k : ℕ}
    (hrow : ∀ n, row (itree St) (fromStart e x0 s.inst f P (atStart D s) u).kap n ≤ k) :
    ∃ (m cT : ℝ) (z : Plan (IHist St)) (a : I → IHist St → ℝ), 0 < m ∧ 0 < cT ∧
      (fromStart e x0 s.inst f P (atStart D s) u).VoteEq cT z a ∧
      stateAtN ((fromStart e x0 s.inst f P (atStart D s) u).full cT) e x0 s.inst f z a first = s ∧
      ∀ n, stateAtN ((fromStart e x0 s.inst f P (atStart D s) u).full cT) e x0 s.inst f z a n
        ∈ Kern (loopSys D u L e x0 m) ∧
      ∀ w, next D u e x0 (stateAtN ((fromStart e x0 s.inst f P (atStart D s) u).full cT) e x0 s.inst f z a n)
          (choiceAtN ((fromStart e x0 s.inst f P (atStart D s) u).full cT) e x0 s.inst f hf z a n) w
        = stateAtN ((fromStart e x0 s.inst f P (atStart D s) u).full cT) e x0 s.inst f z a (ich n w) := by
  classical
  obtain ⟨b', hc⟩ := atStart_base b h
  obtain ⟨m0, M, cT, ch, z, a, h1, h2, hv, h3, h4, h5⟩ := repair_first (P := P) (e := e) b' hj hu hx0
    h.charter hP hP1 (fun n => mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hf _ _)) hu) hrow
  have hk := fun n => nodes_in_kern (D := atStart D s) ht hf h.charter b' hv
    (fun n => (h5 n).links) (fun n => (h3 n).1) (fun n => (h4 n).1) n
  have hs := fun n => (node_step (D := atStart D s) ht hf hv n (h5 n).links).2
  unfold loopSys at hk
  rw [next_start] at hk hs
  refine ⟨_, cT, z, a, ?_, h2, hv, ?_, fun n => ⟨hk n, hs n⟩⟩
  · rw [hc]; exact lt_min (lt_min h1 h.stock_pos) (lt_min h2 h.room_pos)
  · obtain ⟨cl, rm, y, kp⟩ := s
    unfold stateAtN
    congr 1
    · funext j
      show cl j / stock _ * stock _ = cl j
      exact div_mul_cancel₀ _ h.stock_pos.ne'
    · exact propext ⟨fun _ => h.kept, fun _ => trivial⟩

/-- The same people, less patient, with only the rent paying for compute. The system reads neither. -/
noncomputable def hasty (D : VData I κ J) : VData I κ J :=
  { D with P := { D.P with β := fun j => min (D.P.β j) (1 / (2 * (1 - D.P.δ) ^ (1 - D.σ j))) }, topUp := 0, topUp_ok := ⟨le_rfl, one_pos⟩ }

theorem hasty_base (b : VoteBase D (L * u)) : VoteBase (hasty D) (L * u) ∧
    ∀ j, (hasty D).P.β j * (1 - (hasty D).P.δ) ^ (1 - (hasty D).σ j) < 1 := by
  have hp : ∀ j, 0 < (1 - D.P.δ) ^ (1 - D.σ j) := fun j =>
    Real.rpow_pos_of_pos (by linarith [b.δ_lt_one]) _
  refine ⟨{ b with
    reg := { b.reg with β_pos := fun j => lt_min (b.reg.β_pos j) (by have := hp j; positivity) }
    β_lt_one := fun j => (min_le_left _ _).trans_lt (b.β_lt_one j) }, fun j => ?_⟩
  show min _ _ * (1 - D.P.δ) ^ (1 - D.σ j) < 1
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (hp j).le).trans_lt ?_
  rw [div_mul_eq_mul_div, one_mul, div_lt_one (by have := hp j; positivity)]
  linarith [hp j]

/-- **A start that can last is in the kernel (PROVED)**, whatever the patience of anybody. -/
theorem kern_of_canLast [Fintype St] [Nonempty St] [Nonempty I] (b : VoteBase D (L * u)) (hu : 0 ≤ u)
    (hx0 : InstitutionalViability x0) {s : LoopState I} (h : CanLast D e x0 L s) :
    ∃ m > 0, s ∈ Kern (loopSys D u L e x0 m) := by
  classical
  obtain ⟨f, hf, T, hT⟩ := rule_of_repairable hx0 h.charter h.order
  obtain ⟨b', hj⟩ := hasty_base b
  have hc : (0 : ℝ) < Fintype.card St := by exact_mod_cast Fintype.card_pos
  obtain ⟨m, cT, z, a, h1, -, -, h2, h3⟩ := loop_runs_in_kernel (D := hasty D) (s := s)
    (P := fun _ _ => 1 / (Fintype.card St : ℝ)) (k := T + 1) b' (fun j => .inr (hj j)) rfl hu hx0
    (fun _ _ => by positivity) (fun _ => by simp) ⟨h.kept, h.charter, h.claims_nonneg, h.stock_pos,
      h.room_pos, h.means, h.order⟩ hf
    (row_early fun n hn => ite_eq_left (hT _ (by rw [ihl_length]; exact hn)))
  have h4 := (h3 first).1
  rw [h2] at h4
  unfold loopSys at h4 ⊢
  rw [next_same (D := D) (D' := hasty D) rfl rfl rfl rfl rfl rfl rfl] at h4
  exact ⟨m, h1, h4⟩

/-- **Which starts let the loop go on for ever (PROVED).** Some floor above zero has the start in its
viability kernel exactly when the start can last. -/
theorem lasts_iff [Fintype St] [Nonempty St] [Nonempty I] (b : VoteBase D (L * u)) (hu : 0 ≤ u)
    (hx0 : InstitutionalViability x0) (s : LoopState I) :
    (∃ m > 0, s ∈ Kern (loopSys D u L e x0 m)) ↔ CanLast D e x0 L s :=
  ⟨fun ⟨_, hm, h⟩ => canLast_of_kernN b hu hx0 hm fun n => kern_sub_kernN _ n h,
    kern_of_canLast b hu hx0⟩

/-- **Nobody can rescue a start outside the set (PROVED).** At any floor above zero, no strategy keeps the
loop going at every horizon, even one that remembers every shock. -/
theorem no_rescue [Fintype St] [Nonempty St] [Nonempty I] (b : VoteBase D (L * u)) (hu : 0 ≤ u)
    (hx0 : InstitutionalViability x0) {s : LoopState I} (h : ¬ CanLast D e x0 L s) {m : ℝ}
    (hm : 0 < m) (g : Strat (Choice I L) St) :
    ∃ n, ¬ SafeFor (loopSys D u L e x0 m) n s g := by
  by_contra hno
  push Not at hno
  exact h ((lasts_iff b hu hx0 s).1 ⟨m, hm, recursive_sub_kern _ ⟨g, hno⟩⟩)

/-- **NEGATIVE: one levy too low can't be made good (PROVED).** The cap is equal to the cost and the stock is
exactly one year of costs. The start can last. A strategy whose first levy is below the cost doesn't, at any
floor, whatever it does later. -/
theorem short_levy_NEGATIVE [Fintype St] [Nonempty St] [Nonempty I] (b : VoteBase D (L * u)) (hu : 0 ≤ u)
    (hx0 : InstitutionalViability x0) {s : LoopState I} (hA : adminCost s.inst = L)
    (hb : s.inst.budget = L) (g : Strat (Choice I L) St) (hg : ((g []).levy : ℕ) < L) {m : ℝ}
    (hm : 0 < m) : ∃ n, ¬ SafeFor (loopSys D u L e x0 m) n s g := by
  by_contra hno
  push Not at hno
  obtain ⟨w⟩ := ‹Nonempty St›
  have h1 := (lasts_iff b hu hx0 s).1 ⟨m, hm, recursive_sub_kern _ ⟨g, hno⟩⟩
  have h2 := (lasts_iff b hu hx0 _).1 ⟨m, hm, recursive_sub_kern _
    (strategy_preserves (loopSys D u L e x0 m) hno w trivial)⟩
  obtain ⟨h3, h4, -⟩ := h1.order
  have h5 := h2.order.2.2
  have hs : e w ≠ Disturbance.costSurge := fun hc => by have := h3 ⟨w, hc⟩; omega
  have hc : e w ≠ Disturbance.budgetCut := fun hc => by have := h4 ⟨w, hc⟩; omega
  change adminCost (riskStep _ _ _ _) < L ∨ adminCost (riskStep _ _ _ _) = L ∧
    adminCost (riskStep _ _ _ _) ≤ (riskStep _ _ _ _).budget at h5
  rw [adminCost_riskStep, budget_riskStep, adminCost_disturbed, budget_disturbed, ite_eq_right hs,
    ite_eq_right hc] at h5
  omega

end Inside

/-! ## Yearly numbers -/

section Witness

open CompleteLoopVoteTight CompleteLoopAmendValue CompleteLoopVoteTreeWitness

/-- The institution of Stage 1861 with money `b`. It costs 100 a year. -/
def withMoney (b : ℕ) : InstitutionalState := { canonicalInstitutionalState with budget := b }

/-- A start: capital 64 held as `x`, a quarter unit of compute, money `b`. -/
noncomputable def startOf (x : Fin 2 → ℝ) (b : ℕ) : LoopState (Fin 2) := ⟨x, 1 / 4, withMoney b, True⟩

/-- One unit of levy is `1 / 10000` of output. The levy may be `L` units, and `L` is at most 200. -/
theorem yearF_cap {L : ℕ} (hL : L ≤ 200) : VoteBase yearF ((L : ℝ) * (1 / 10000)) := by
  have h : ((L : ℕ) : ℝ) ≤ 200 := by exact_mod_cast hL
  have h0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  exact { yearF_base with
    lbar_nonneg := by positivity
    cap_ok := by
      have h1 := yearF_base.cap_ok
      have h2 := yearF_base.tlo_nonneg.trans yearF_base.tlo_le
      nlinarith
    wage_ok := by
      have h1 := yearF_base.wage_ok
      have h2 : 0 ≤ 1 - yearF.tlo := by linarith [yearF_base.tlo_le, yearF_base.thi_le_one]
      nlinarith }

/-- **Witness (PROVED).** Costs are 1% of output a year and the levy may take 1.5%. One household holds all claims, the other
works and holds none. There is no money at the start. One shock captures the reviewer. The start can last, and it is in
the kernel at some floor above zero. -/
theorem starts_witness :
    CanLast yearF reviewer canonicalInstitutionalState 150 (startOf ![64, 0] 0) ∧
    ∃ m > 0, startOf ![64, 0] 0 ∈ Kern (loopSys yearF (1 / 10000) 150 reviewer canonicalInstitutionalState m) := by
  have hA : adminCost (withMoney 0) = 100 := rfl
  have h : CanLast yearF reviewer canonicalInstitutionalState 150 (startOf ![64, 0] 0) :=
    { kept := trivial
      charter := ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
      claims_nonneg := fun j => by fin_cases j <;> norm_num [startOf]
      stock_pos := by norm_num [stock, startOf, Fin.sum_univ_two]
      room_pos := by norm_num [startOf]
      means := fun _ => .inl (by norm_num [yearF, yearD])
      order := ⟨fun ⟨w, hw⟩ => by cases w <;> simp [reviewer] at hw,
        fun ⟨w, hw⟩ => by cases w <;> simp [reviewer] at hw, .inl (by
          show adminCost (withMoney 0) < 150
          rw [hA]; norm_num)⟩ }
  exact ⟨h, (lasts_iff (by exact_mod_cast yearF_cap (L := 150) (by norm_num)) (by norm_num)
    canonical_institutional_viability _).2 h⟩

/-- A shock that takes the money, or none. -/
def cuts (s : Bool) : Disturbance := if s then Disturbance.budgetCut else Disturbance.none

/-- **NEGATIVE (PROVED).** Three starts at yearly numbers that nobody can keep going, at any floor above zero.
* The cap is equal to the cost, 100, and there are 99 units of money in place of 100.
* The money can be taken and the cap is 199, one below two years of costs, however much money there is.
* There is no capital. -/
theorem starts_NEGATIVE :
    (∀ m > 0, startOf ![64, 0] 99 ∉
      Kern (loopSys yearF (1 / 10000) 100 reviewer canonicalInstitutionalState m)) ∧
    (∃ m > 0, startOf ![64, 0] 100 ∈
      Kern (loopSys yearF (1 / 10000) 100 reviewer canonicalInstitutionalState m)) ∧
    (∀ b, ∀ m > 0, startOf ![64, 0] b ∉
      Kern (loopSys yearF (1 / 10000) 199 cuts canonicalInstitutionalState m)) ∧
    ∀ m > 0, startOf ![0, 0] 100 ∉
      Kern (loopSys yearF (1 / 10000) 150 reviewer canonicalInstitutionalState m) := by
  have hA : ∀ b, adminCost (withMoney b) = 100 := fun _ => rfl
  have hv := canonical_institutional_viability
  refine ⟨fun m hm h => ?_, ?_, fun b m hm h => ?_, fun m hm h => ?_⟩
  · have h1 := ((lasts_iff (by exact_mod_cast yearF_cap (L := 100) (by norm_num)) (by norm_num) hv _).1
      ⟨m, hm, h⟩).order.2.2
    change adminCost (withMoney 99) < 100 ∨ adminCost (withMoney 99) = 100 ∧ adminCost (withMoney 99) ≤ 99 at h1
    rw [hA] at h1; omega
  · refine (lasts_iff (by exact_mod_cast yearF_cap (L := 100) (by norm_num)) (by norm_num) hv _).2
      { kept := trivial
        charter := ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
        claims_nonneg := fun j => by fin_cases j <;> norm_num [startOf]
        stock_pos := by norm_num [stock, startOf, Fin.sum_univ_two]
        room_pos := by norm_num [startOf]
        means := fun _ => .inl (by norm_num [yearF, yearD])
        order := ⟨fun ⟨w, hw⟩ => by cases w <;> simp [reviewer] at hw,
          fun ⟨w, hw⟩ => by cases w <;> simp [reviewer] at hw, .inr ⟨rfl, le_refl 100⟩⟩ }
  · have h1 := ((lasts_iff (by exact_mod_cast yearF_cap (L := 199) (by norm_num)) (by norm_num) hv _).1
      ⟨m, hm, h⟩).order.2.1 ⟨true, rfl⟩
    change 2 * adminCost (withMoney b) ≤ 199 at h1
    rw [hA] at h1; omega
  · have h1 := ((lasts_iff (by exact_mod_cast yearF_cap (L := 150) (by norm_num)) (by norm_num) hv _).1
      ⟨m, hm, h⟩).stock_pos
    norm_num [stock, startOf, Fin.sum_univ_two] at h1

/-- **NEGATIVE: a household with neither work nor claims (PROVED).** In any economy of the core, such a start can't last. -/
theorem no_means_NEGATIVE {St : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
    [Fintype St] [Nonempty St] [Nonempty I] {D : VData I κ J} {u : ℝ} {L : ℕ} {e : St → Disturbance}
    {x0 : InstitutionalState} (b : VoteBase D (L * u)) (hu : 0 ≤ u) (hx0 : InstitutionalViability x0)
    {s : LoopState I} {j : I} (h1 : D.ℓ j = 0) (h2 : s.claims j = 0) {m : ℝ} (hm : 0 < m) :
    s ∉ Kern (loopSys D u L e x0 m) := fun h => by
  have := ((lasts_iff b hu hx0 s).1 ⟨m, hm, h⟩).means j
  rw [h1, h2] at this
  exact this.elim (lt_irrefl _) (lt_irrefl _)

end Witness

end CoreStartsThatLast

#print axioms CoreStartsThatLast.next_same
#print axioms CoreStartsThatLast.run_of_kernN
#print axioms CoreStartsThatLast.grow_mono
#print axioms CoreStartsThatLast.save_le
#print axioms CoreStartsThatLast.Run.fair
#print axioms CoreStartsThatLast.Run.inst
#print axioms CoreStartsThatLast.Run.stock
#print axioms CoreStartsThatLast.Run.le_grow
#print axioms CoreStartsThatLast.back_in_order
#print axioms CoreStartsThatLast.Run.covered
#print axioms CoreStartsThatLast.Run.cost
#print axioms CoreStartsThatLast.Run.money
#print axioms CoreStartsThatLast.canLast_of_kernN
#print axioms CoreStartsThatLast.rule_of_repairable
#print axioms CoreStartsThatLast.atStart_base
#print axioms CoreStartsThatLast.node_step
#print axioms CoreStartsThatLast.nodes_in_kern
#print axioms CoreStartsThatLast.next_start
#print axioms CoreStartsThatLast.loop_runs_in_kernel
#print axioms CoreStartsThatLast.hasty_base
#print axioms CoreStartsThatLast.kern_of_canLast
#print axioms CoreStartsThatLast.lasts_iff
#print axioms CoreStartsThatLast.no_rescue
#print axioms CoreStartsThatLast.short_levy_NEGATIVE
#print axioms CoreStartsThatLast.yearF_cap
#print axioms CoreStartsThatLast.starts_witness
#print axioms CoreStartsThatLast.starts_NEGATIVE
#print axioms CoreStartsThatLast.no_means_NEGATIVE
