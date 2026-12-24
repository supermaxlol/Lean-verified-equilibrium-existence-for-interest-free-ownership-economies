/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteTreeJoin
import MeasurementErrorIdentification

/-!
# The Witness: payouts from a measured output

In the complete loop with no last date, output at a node was known to whoever
hands out the goods. Here it is not. The payer sees readings of output, one for
each reader, and hands out goods from the readings alone.

## The rule

- A reading is `Near` when it is within `ε` of the truth, relative to the truth.
- Readings are `Calm` when no two of them differ by more than two near readings
  can. The payer can check this without the truth (`calm_scale`).
- When they are calm, the lowest reading over `1 + ε` is confirmed.
- When they are not, payments of that date wait for a recount. The recount
  costs a share `w` of output, charged with the levy, and it takes the place of
  the readings.
- The payer hands out at most the confirmed output and the capital that is left.

## Results

- PROVED `confirmed_safe`, `confirmed_low`: one near reader is enough, and the
  payer need not know which. What is confirmed never exceeds true output, and
  falls short of it by at most the factor `((1 - ε) / (1 + ε)) ^ 2`.
- PROVED `best_safe_rule`: with a near reader, readings that are not negative and no
  recount, no safe rule pays more than the lowest reading over `1 + ε`.
- PROVED `served_iff`: every order at a node is met exactly when the output that
  is not confirmed is at most the capital carried out.
- PROVED `witness_no_last_date`: the headline. One bound `ε0 > 0` and one band
  serve every `ε` up to `ε0` and every pattern of readings that has a near reader at
  each node and a near recount wherever there is a pause, any levy rule
  within the limits, and any run of pauses. For each there is a vote equilibrium
  with no last date in which, at every node: what is confirmed is at most what
  was produced; every order is met from what is confirmed and the old capital;
  every unit of output has a named use, the recount included; the output that is
  not confirmed is part of the capital carried out, held as part of the claims
  of those who save; claims add up to capital; and the institution's chain and
  settlement hold.
- PROVED `witness_economy`: the yearly economy with chosen hours, real risk, and
  two readers. One of them reads zero after every history that starts with a
  cut, so payments pause at every date for ever along such a history.

## NEGATIVE

- `unbounded_error_NEGATIVE`: with no bound on the error, a safe rule pays
  nothing.
- `no_pause_NEGATIVE`: with no recount, one reader who reads zero stops every
  payment from output, at a node where the other reader is exact.
- `agree_wrong_NEGATIVE`: when all readings are wrong together they agree, no
  pause comes, and more is confirmed than was made. `no_rule_sees_it`: whatever
  a rule pays on agreed readings, some true output is below it.
  `loss_on_claims`: what is overpaid is exactly what claims exceed capital by.
  A count of the capital that is left finds it, one date later.
- `last_date_NEGATIVE`: at a last date nothing is carried out, so any output
  that is not confirmed leaves an order unmet. The Witness needs a next date.

## Limits

- **The main one.** A household's income is its share of true output, not of the
  reading. Households know the economy, and only the payer works from readings. The reading decides what is
  handed out now and what stays in the store as part of claims, and a
  disagreement costs a recount.
- What each reader will read after each history is given before the equilibrium. So
  households know after which histories a pause comes.
- A pause is a recount at the same date, with a cost. Payment is not moved to a later
  date.
- The recount is assumed near. Nothing here makes a reader honest, and who
  reads is not chosen.
- `ε0` comes from the band of the core, which is not computed here.
- The cost of a recount is given, and nobody votes on `ε`.
-/

namespace CompleteLoopWitness

open Finset Filter
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk CompleteLoopRepairTree
  CompleteLoopRepairLedger CompleteLoopRepairInfinite CompleteLoopVoteTreeHouse CompleteLoopVoteTree
  CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange CompleteLoopVoteTight CompleteLoopVoteNode
  CompleteLoopVoteTreeCut CompleteLoopNodeRange CompleteLoopVoteTreeJoin CompleteLoopVoteTreeBounds
  CrraGeneralSigma

universe u

/-! ## What the payer can know -/

section Rule

variable {R : Type*} [Fintype R] [Nonempty R] {ε Y : ℝ} {m : R → ℝ} {m' : ℝ}

/-- A reading `x` of output `Y` is within `ε`, relative to `Y`. -/
def Near (ε Y x : ℝ) : Prop := |x - Y| ≤ ε * Y

/-- No two readings differ by more than two near readings can. -/
def Calm (ε : ℝ) (m : R → ℝ) : Prop := ∀ i k, (1 - ε) * m i ≤ (1 + ε) * m k

/-- The lowest reading. -/
noncomputable def low (m : R → ℝ) : ℝ := univ.inf' univ_nonempty m

open Classical in
/-- **Confirmed output**: from the lowest reading when the readings are calm, and
from the recount `m'` when they are not. -/
noncomputable def confirmed (ε : ℝ) (m : R → ℝ) (m' : ℝ) : ℝ :=
  (if Calm ε m then low m else m') / (1 + ε)

/-- The bounds of a near reading, from the base's error interval. -/
theorem near_bounds {x : ℝ} (h : Near ε Y x) : (1 - ε) * Y ≤ x ∧ x ≤ (1 + ε) * Y := by
  have := MeasurementErrorIdentification.bounded_error_interval h
  constructor <;> linarith [this.1, this.2]

omit [Fintype R] [Nonempty R] in
/-- **The payer can check calm without the truth (PROVED)**: it is a matter of the
readings' ratios. -/
theorem calm_scale (hY : 0 < Y) : Calm ε (fun i => m i * Y) ↔ Calm ε m := by
  refine forall_congr' fun i => forall_congr' fun k => ?_
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_iff_left₀ hY

omit [Fintype R] [Nonempty R] in
/-- Near readings are calm: a pause shows that some reading is not near. -/
theorem calm_of_near (h0 : 0 ≤ ε) (h1 : ε < 1) (h : ∀ i, Near ε Y (m i)) : Calm ε m := fun i k => by
  have a := mul_le_mul_of_nonneg_left (near_bounds (h i)).2 (by linarith : 0 ≤ 1 - ε)
  have b := mul_le_mul_of_nonneg_left (near_bounds (h k)).1 (by linarith : 0 ≤ 1 + ε)
  linarith

/-- **What is paid never exceeds what was produced (PROVED).** One near reader is
enough when the readings are calm or not, with a near recount when they are
not. -/
theorem confirmed_safe (h0 : 0 ≤ ε) (h : ∃ i, Near ε Y (m i)) (h' : ¬ Calm ε m → Near ε Y m') :
    confirmed ε m m' ≤ Y := by
  have he : 0 < 1 + ε := by linarith
  unfold confirmed
  rw [div_le_iff₀ he, mul_comm]
  split_ifs with hc
  · obtain ⟨i, hi⟩ := h
    exact (inf'_le m (mem_univ i)).trans (near_bounds hi).2
  · exact (near_bounds (h' hc)).2

/-- **How far it can fall short (PROVED).** -/
theorem confirmed_low (h0 : 0 ≤ ε) (h1 : ε < 1) (hY : 0 ≤ Y) (h : ∃ i, Near ε Y (m i))
    (h' : ¬ Calm ε m → Near ε Y m') : ((1 - ε) / (1 + ε)) ^ 2 * Y ≤ confirmed ε m m' := by
  have he : 0 < 1 + ε := by linarith
  have h2 : 0 ≤ 1 - ε := by linarith
  have key : (1 - ε) ^ 2 * Y ≤ (1 + ε) * ((1 + ε) * confirmed ε m m') := by
    unfold confirmed
    rw [mul_div_cancel₀ _ he.ne']
    split_ifs with hc
    · obtain ⟨i, hi⟩ := h
      obtain ⟨k, -, hk⟩ := exists_mem_eq_inf' univ_nonempty m
      have a := hc i k
      have b := mul_le_mul_of_nonneg_left (near_bounds hi).1 h2
      unfold low; rw [hk]; linarith
    · have b := (near_bounds (h' hc)).1
      have c := mul_le_mul_of_nonneg_left b he.le
      have d := mul_nonneg (mul_nonneg h2 hY) h0
      nlinarith
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

/-- What is not confirmed, as a share of output, is at most `4 ε`. -/
theorem gap_le (h0 : 0 ≤ ε) : 1 - ((1 - ε) / (1 + ε)) ^ 2 ≤ 4 * ε := by
  have he : 0 < 1 + ε := by linarith
  have h : 1 - ((1 - ε) / (1 + ε)) ^ 2 = 4 * ε / (1 + ε) ^ 2 := by field_simp; ring
  rw [h, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) h0]

/-- **No safe rule pays more from the readings (PROVED).** Take a rule that sees
only the readings and never pays more than true output as long as one reading is
near. It pays at most the lowest reading over `1 + ε`. So the rule above pays the
most that is safe while the readings are calm. -/
theorem best_safe_rule (h0 : 0 ≤ ε) {φ : (R → ℝ) → ℝ}
    (hφ : ∀ (Y : ℝ) (m : R → ℝ), 0 ≤ Y → (∃ i, Near ε Y (m i)) → φ m ≤ Y) (hm : ∀ i, 0 ≤ m i) :
    φ m ≤ low m / (1 + ε) := by
  have he : 0 < 1 + ε := by linarith
  obtain ⟨k, -, hk⟩ := exists_mem_eq_inf' univ_nonempty m
  unfold low; rw [hk]
  refine hφ _ m (div_nonneg (hm k) he.le) ⟨k, ?_⟩
  have e : m k - m k / (1 + ε) = ε * (m k / (1 + ε)) := by field_simp; ring
  unfold Near
  rw [e, abs_of_nonneg (mul_nonneg h0 (div_nonneg (hm k) he.le))]

/-- **NEGATIVE: no bound on the error (PROVED).** A rule that pays at most true
output whatever the reading pays nothing. -/
theorem unbounded_error_NEGATIVE {φ : ℝ → ℝ} (h : ∀ Y x : ℝ, 0 < Y → φ x ≤ Y) (x : ℝ) : φ x ≤ 0 :=
  le_of_forall_pos_le_add fun Y hY => by linarith [h Y x hY]

/-- **NEGATIVE: no recount (PROVED).** Two readers, one of them near, nobody knows
which. The first is exact and the second reads zero. Every safe rule pays
nothing, though output is `Y`. -/
theorem no_pause_NEGATIVE (h0 : 0 ≤ ε) {φ : (Fin 2 → ℝ) → ℝ}
    (hφ : ∀ (Y : ℝ) (m : Fin 2 → ℝ), 0 ≤ Y → (∃ i, Near ε Y (m i)) → φ m ≤ Y) (hY : 0 < Y) :
    φ ![Y, 0] ≤ 0 ∧ Near ε Y ((![Y, 0] : Fin 2 → ℝ) 0) := by
  refine ⟨hφ 0 _ le_rfl ⟨1, by simp [Near]⟩, ?_⟩
  simpa [Near] using mul_nonneg h0 hY.le

/-- **NEGATIVE: all readings wrong together (PROVED).** Every reader reads `c`
times output, with `c > 1 + ε`. The readings agree, so no pause comes, and more
is confirmed than was produced. -/
theorem agree_wrong_NEGATIVE (h0 : 0 ≤ ε) (hY : 0 < Y) {c : ℝ} (hc : 1 + ε < c) :
    Calm ε (fun _ : R => c * Y) ∧ Y < confirmed ε (fun _ : R => c * Y) m' := by
  have he : 0 < 1 + ε := by linarith
  have hcal : Calm ε (fun _ : R => c * Y) := fun _ _ => by
    have : 0 ≤ c * Y := by nlinarith
    nlinarith
  refine ⟨hcal, ?_⟩
  unfold confirmed low
  rw [ite_eq_left hcal, inf'_const, lt_div_iff₀ he]
  nlinarith

omit [Fintype R] [Nonempty R] in
/-- **No rule on readings can tell (PROVED).** If a rule pays anything on readings
that all agree at `x`, some true output is below what it pays, with the same
readings. -/
theorem no_rule_sees_it {φ : (R → ℝ) → ℝ} {x : ℝ} (h : 0 < φ fun _ => x) :
    ∃ Y, 0 < Y ∧ Y < φ fun _ => x := ⟨_, half_pos h, half_lt_self h⟩

end Rule

/-! ## Orders at a node of the core -/

section Orders

variable {Nd I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- **What leaves the store at a node**: what households use, the investment in
compute capacity, the levy (with the recount), and the running cost of compute. -/
noncomputable def orders (V : VTree Nd I κ J) (z : Plan Nd) (a : I → Nd → ℝ) (n : Nd) : ℝ :=
  ∑ j, eats V z a j n + iN V plain z n + V.lam n * yN V plain z n
    + V.prod.uc * min (V.prod.D (kN V plain z n)) (cap V z n)

/-- The capital that is left of what was brought in. -/
noncomputable def old (V : VTree Nd I κ J) (z : Plan Nd) (n : Nd) : ℝ :=
  (1 - V.P.δ) * kN V plain z n

/-- The part of household `j`'s claims that stands on output not confirmed yet,
when `q` is confirmed: its share of the capital carried out. -/
noncomputable def held (V : VTree Nd I κ J) (z : Plan Nd) (a : I → Nd → ℝ) (q : ℝ) (n : Nd)
    (j : I) : ℝ := a j n / z n 0 * (yN V plain z n - q)

variable {V : VTree Nd I κ J} {z : Plan Nd} {a : I → Nd → ℝ} {n : Nd} {q : ℝ}

/-- Orders and capital carried out use up output and the old capital. -/
theorem orders_add (h : NodeLinks V z a n) :
    orders V z a n + z n 0 = yN V plain z n + old V z n := by
  have := h.goods
  unfold orders old; linarith

/-- **When every order is met (PROVED).** The payer hands out at most the confirmed
output `q` and the old capital. Every order is met exactly when what is not
confirmed is at most the capital carried out. -/
theorem served_iff (h : NodeLinks V z a n) :
    orders V z a n ≤ q + old V z n ↔ yN V plain z n - q ≤ z n 0 := by
  have := orders_add h
  constructor <;> intro <;> linarith

/-- **NEGATIVE: what an overpayment does (PROVED).** Let the payer hand out `x` more
than the orders, because the readings are too high. The capital that is left is
below the claims carried out by exactly `x`. Whoever counts it at the next date
finds the gap. -/
theorem loss_on_claims (h : NodeLinks V z a n) (x : ℝ) :
    yN V plain z n + old V z n - (orders V z a n + x) = ∑ j, a j n - x := by
  have := orders_add h
  rw [← h.carried]; linarith

/-- **NEGATIVE: a last date (PROVED).** At a last date of a finite tree nothing is
carried out. If any output is not confirmed, some order is not met. -/
theorem last_date_NEGATIVE (h : LastAt V z a n) (hq : q < yN V plain z n) :
    q + old V z n < orders V z a n := by
  obtain ⟨-, -, h2, h3, h4⟩ := h
  unfold orders old
  rw [h2, h3]; linarith

/-- **The Witness at a node.** `q` is what is confirmed there. -/
structure Witnessed (V : VTree Nd I κ J) (z : Plan Nd) (a : I → Nd → ℝ) (ε q : ℝ) (n : Nd) :
    Prop where
  /-- no more is confirmed than was produced -/
  safe : q ≤ yN V plain z n
  /-- and the shortfall is bounded -/
  short : ((1 - ε) / (1 + ε)) ^ 2 * yN V plain z n ≤ q
  /-- every order is met from what is confirmed and the old capital -/
  served : orders V z a n ≤ q + old V z n
  /-- orders and claims carried out use up output and the old capital -/
  named : orders V z a n + ∑ j, a j n = yN V plain z n + old V z n
  /-- what is not confirmed is part of the claims carried out -/
  kept : (∀ j, 0 ≤ held V z a q n j ∧ held V z a q n j ≤ a j n) ∧
    ∑ j, held V z a q n j = yN V plain z n - q

theorem witnessed_of {ε : ℝ} (h : NodeLinks V z a n) (hz : 0 < z n 0) (h1 : q ≤ yN V plain z n)
    (h2 : ((1 - ε) / (1 + ε)) ^ 2 * yN V plain z n ≤ q) (h3 : yN V plain z n - q ≤ z n 0) :
    Witnessed V z a ε q n where
  safe := h1
  short := h2
  served := (served_iff h).2 h3
  named := by rw [← h.carried]; exact orders_add h
  kept := by
    have h4 : 0 ≤ yN V plain z n - q := sub_nonneg.2 h1
    refine ⟨fun j => ⟨mul_nonneg (div_nonneg (h.saving j).1 hz.le) h4, ?_⟩, ?_⟩
    · unfold held
      rw [div_mul_eq_mul_div, div_le_iff₀ hz]
      exact mul_le_mul_of_nonneg_left h3 (h.saving j).1
    · unfold held
      rw [← sum_mul, ← sum_div, ← h.carried, div_self hz.ne', one_mul]

end Orders

/-! ## The core with a payer who sees readings -/

section Core

variable {St : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- **The links at every node of a vote equilibrium in the band (PROVED)**, for any
levies, closures and chances. -/
theorem links_of_vote [Fintype St] [Nonempty St] {W : VInf St I κ J} {lbar m0 M cT ch : ℝ}
    (b : VoteBase W.toVData lbar) (hl0 : ∀ n, 0 ≤ W.lam n) (hl : ∀ n, W.lam n ≤ lbar)
    {z : Plan (IHist St)} {a : I → IHist St → ℝ} (hv : W.VoteEq cT z a) (h1 : 0 < m0) (h2 : 0 < cT)
    (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) (hcap : ∀ n, cT ≤ z n 1)
    (hfull : VHypT (W.full cT) lbar M ch fun _ => m0) (hzB : z ∈ ZBox (W.full cT) M ch)
    (n : IHist St) : NodeLinks (W.full cT) z a n ∧ kN (W.full cT) plain z n ≤ M := by
  have hK : ∀ n, 0 < kN (W.full cT) plain z n ∧ kN (W.full cT) plain z n ≤ M := fun n => by
    unfold kN
    rcases (W.full cT).tr.par n with _ | p
    · exact ⟨b.reg.K0_pos, hfull.K0_le⟩
    · exact ⟨h1.trans_le (hband p).1, (hband p).2⟩
  have hC : ∀ n, 0 < cap (W.full cT) z n := fun n => by
    unfold cap
    rcases (W.full cT).tr.par n with _ | p
    · exact CompleteLoopRationed.capTot_pos b.reg
    · exact h2.trans_le (hcap p)
  have hf : ∀ n, Inner (W.full cT) n → baseN (W.full cT) z n ≤ topN (W.full cT) plain z n :=
    fun n hi => by
      have := base_le_top hfull hzB n
      rwa [topN_plain (V := W.full cT) (ψ := fun _ => m0) (M := M) (fun n _ => hband n) hi] at this
  exact ⟨node_links (V := W.full cT) b hl0 hl
    ⟨hv.limits, hv.pos, hv.clear, hv.build, hv.split_mem, hv.share_mem⟩ (fun n => (hK n).1) hC hf n,
    (hK n).2⟩

variable {R : Type*} [Fintype R] [Nonempty R]

open Classical in
/-- **The core with recounts**: at a node where the readings are not calm a share
`w` of output is charged for the recount, on top of the levy. `r i n` is what
reader `i` reads at node `n` for each unit of true output. -/
noncomputable def watched (e : St → Disturbance) (x0 : InstitutionalState) (f : LevyRule St)
    (P : List St → St → ℝ) (D : VData I κ J) (v w ε : ℝ) (r : R → IHist St → ℝ) : VInf St I κ J :=
  { onTree e x0 f P D v with
    lam := fun n => levyAt e x0 f (ihl n) * v + if Calm ε (fun i => r i n) then 0 else w }

open Classical in
/-- What the recount uses at a node. -/
noncomputable def recount (w ε Y : ℝ) (r : R → IHist St → ℝ) (n : IHist St) : ℝ :=
  (if Calm ε (fun i => r i n) then 0 else w) * Y

/-- **The loop at a node when the payer sees readings.** -/
structure WitnessAt [Fintype St] (e : St → Disturbance) (x0 : InstitutionalState) (f : LevyRule St)
    (P : List St → St → ℝ) (V : VTree (IHist St) I κ J) (v w ε : ℝ) (r : R → IHist St → ℝ)
    (r' : IHist St → ℝ) (z : Plan (IHist St)) (a : I → IHist St → ℝ) (n : IHist St) : Prop where
  /-- ownership, dues, rent, income, saving, capacity and goods -/
  links : NodeLinks V z a n
  /-- payouts, from the readings the payer sees -/
  witness : Witnessed V z a ε
    (confirmed ε (fun i => r i n * yN V plain z n) (r' n * yN V plain z n)) n
  /-- the institution -/
  event : EventOn (itree St) ihl e x0 f P n
  inst : FinancingOpen (stateAt e x0 f (ihl n)) ↔ InstAt x0 (stateAt e x0 f (ihl n))
  closed : ¬ FinancingOpen (stateAt e x0 f (ihl n)) → VoteClosed x0 e f ihl V z a n
  /-- settlement with every use of the levy named, whichever shock comes next -/
  settle : ∀ s, ∑ j, eats V z a j n + ∑ j, a j n + iN V plain z n
        + V.prod.uc * min (V.prod.D (kN V plain z n)) (cap V z n)
        + recount w ε (yN V plain z n) r n
        + paidAdmin (stateAt e x0 f (ihl n)) (levyAt e x0 f (ihl n)) (e s) * (v * yN V plain z n)
        + (stateAt e x0 f (s :: ihl n)).budget * (v * yN V plain z n)
        + cutLoss (stateAt e x0 f (ihl n)) (e s) * (v * yN V plain z n)
      = yN V plain z n + (1 - V.P.δ) * kN V plain z n
        + (stateAt e x0 f (ihl n)).budget * (v * yN V plain z n)

/-- **The Witness on the complete loop with no last date (PROVED).** Take a levy
rule whose levies, with a recount, cost at most `lbar` of output and whose
closures come at most `k` in a row, and chances that are positive and add up.
There are one error bound `ε0 > 0` and one band that serve everything below. Let
the error be at most `ε0`, let any readings come at any node with a near reader
among them, not known which, and let the recount be near where the readings are
not calm. Then there is a vote equilibrium with no last date in which every node
satisfies `WitnessAt`. There is no limit on how many pauses come, or how many in
a row. -/
theorem witness_no_last_date [Fintype St] [DecidableEq St] [Nonempty St] [Nonempty I]
    {e : St → Disturbance} {x0 : InstitutionalState} {f : LevyRule St} {P : List St → St → ℝ}
    {D : VData I κ J} {v w lbar : ℝ} {k : ℕ}
    (b : VoteBase D lbar) (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1)
    (hv0 : 0 ≤ v) (hw : 0 ≤ w) (hx0 : InstitutionalViability x0)
    (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hlev : ∀ n : IHist St, (levyAt e x0 f (ihl n) : ℝ) * v + w ≤ lbar)
    (hrow : ∀ n, row (itree St) (fun n => switchAt e x0 f (ihl n)) n ≤ k) :
    ∃ ε0 m0 M cT ch : ℝ, 0 < ε0 ∧ ε0 < 1 ∧ 0 < m0 ∧ 0 < cT ∧
      ∀ (ε : ℝ) (r : R → IHist St → ℝ) (r' : IHist St → ℝ), 0 ≤ ε → ε ≤ ε0 →
        (∀ n, ∃ i, Near ε 1 (r i n)) →
        (∀ n, ¬ Calm ε (fun i => r i n) → Near ε 1 (r' n)) →
        ∃ (z : Plan (IHist St)) (a : I → IHist St → ℝ),
          (watched e x0 f P D v w ε r).VoteEq cT z a ∧
          (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧
          ∀ n, WitnessAt e x0 f P ((watched e x0 f P D v w ε r).full cT) v w ε r r' z a n := by
  obtain ⟨m0, M, c, cT, ch, B⟩ := votes_consumption_floor.{u} b k
  have h1 := B.1
  have h2 : 0 < cT := B.2.2.2.1.trans_le B.2.2.2.2.1
  have hM : 0 < M := b.reg.K0_pos.trans_le B.2.2.1
  have htop : 0 < D.prod.top M :=
    (b.mreg.Y_pos one_pos hM).trans_le (b.mreg.Y_le_top one_pos hM)
  refine ⟨min (1 / 2) (m0 / (4 * D.prod.top M)), m0, M, cT, ch,
    lt_min (by norm_num) (by positivity), (min_le_left _ _).trans_lt (by norm_num), h1, h2,
    fun ε r r' he0 he hr hr' => ?_⟩
  have he1 : ε < 1 := he.trans_lt ((min_le_left _ _).trans_lt (by norm_num))
  have heM : 4 * ε * D.prod.top M ≤ m0 := by
    have := he.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  set W := watched e x0 f P D v w ε r with hW
  have hl0 : ∀ n, 0 ≤ W.lam n := fun n =>
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) hv0) (by split_ifs; exacts [le_rfl, hw])
  have hl : ∀ n, W.lam n ≤ lbar := fun n => by
    refine le_trans (add_le_add_right ?_ _) (hlev n)
    split_ifs; exacts [hw, le_rfl]
  have hbase := onTree_ok (e := e) (x0 := x0) (f := f) (P := P) (D := D) (lbar := lbar) (k := k)
    hv0 hP hP1 (fun n => by linarith [hlev n]) hrow
  have hok : InfOK W lbar k :=
    { lam_nonneg := hl0
      lam_le := hl
      open_or := hbase.open_or
      rows := hbase.rows
      pr_pos := hbase.pr_pos
      pr_root := hbase.pr_root
      pr_sum := hbase.pr_sum }
  obtain ⟨z, a, hv, hband, hcap, hfull, hzB⟩ :=
    vote_equilibrium_in_band (W := W) (lbar := lbar) (k := k) b hok hj B
  refine ⟨z, a, hv, hband, hcap, fun n => ?_⟩
  obtain ⟨hn, hKM⟩ := links_of_vote (W := W) b hl0 hl hv h1 h2 hband (fun n => (hcap n).1) hfull hzB n
  have hfol := infinite_follows (St := St) hP
  have hY : 0 < yN (W.full cT) plain z n := b.mreg.Y_pos hn.room hn.owned.1
  have hYM : yN (W.full cT) plain z n ≤ D.prod.top M :=
    (b.mreg.Y_le_top hn.room hn.owned.1).trans (b.mreg.top_mono hn.owned.1 hKM)
  have scale : ∀ x, Near ε 1 x → Near ε (yN (W.full cT) plain z n) (x * yN (W.full cT) plain z n) :=
    fun x hx => by
      unfold Near at hx ⊢
      rw [show x * yN (W.full cT) plain z n - yN (W.full cT) plain z n
        = (x - 1) * yN (W.full cT) plain z n by ring, abs_mul, abs_of_pos hY]
      have := mul_le_mul_of_nonneg_right hx hY.le
      rwa [mul_one] at this
  have hne : ∃ i, Near ε (yN (W.full cT) plain z n) (r i n * yN (W.full cT) plain z n) :=
    (hr n).imp fun i hi => scale _ hi
  have hre : ¬ Calm ε (fun i => r i n * yN (W.full cT) plain z n) →
      Near ε (yN (W.full cT) plain z n) (r' n * yN (W.full cT) plain z n) := fun hc =>
    scale _ (hr' n fun h => hc ((calm_scale hY).2 h))
  have hsafe := confirmed_safe he0 hne hre
  have hlow := confirmed_low he0 he1 hY.le hne hre
  refine ⟨hn, witnessed_of hn (h1.trans_le (hband n).1) hsafe hlow ?_, event_on hfol hx0 n,
    (instAt_iff hx0 _).symm, fun hc => ?_, fun s => ?_⟩
  · have h3 := mul_le_mul_of_nonneg_right (gap_le he0) hY.le
    have h4 := mul_le_mul_of_nonneg_left hYM (by linarith : 0 ≤ 4 * ε)
    have h5 := (hband n).1
    linarith
  · have h0 : (W.full cT).kap n = 0 := ite_eq_right hc
    have h3 := fun j => (hv.limits j n).2 h0
    refine ⟨fun hv => hc ((viable_iff_open hx0 _).1 hv), h3, ?_⟩
    rw [hn.carried, ← hn.owned.2, mul_sum]
    exact sum_le_sum fun j _ => h3 j
  · obtain ⟨s', hs, h3⟩ := levy_split (e := e) (x0 := x0) (f := f) hfol
      (v * yN (W.full cT) plain z n) (show (itree St).par (CompleteLoopTreeRangeInfinite.ich n s) = some n
        from CompleteLoopTreeRangeInfinite.ipar_ich n s)
    have hs' : s' = s := by rw [ihl_ich] at hs; exact (List.cons.inj hs).1.symm
    subst hs'
    rw [ihl_ich] at h3
    have h4 := hn.goods
    have h5 : (W.full cT).lam n * yN (W.full cT) plain z n
        = levyAt e x0 f (ihl n) * (v * yN (W.full cT) plain z n)
          + recount w ε (yN (W.full cT) plain z n) r n := by
      show (_ + _) * _ = _
      unfold recount; ring
    rw [h5] at h4
    rw [← hn.carried]
    linarith

end Core

/-! ## Witness -/

section Example

open CompleteLoopTreeRangeWitness CompleteLoopVoteTreeHours

open Classical in
/-- Two readers. The first is exact. The second is exact too, but reads zero after
every history whose newest shock is a cut. -/
noncomputable def twoReaders : Fin 2 → IHist Bool → ℝ := fun i n =>
  if i = 1 ∧ ∃ h, ihl n = true :: h then 0 else 1

/-- The readings are calm exactly when the newest shock is not a cut. -/
theorem two_pause {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) (n : IHist Bool) :
    ¬ Calm ε (fun i => twoReaders i n) ↔ ∃ h, ihl n = true :: h := by
  constructor
  · intro h
    by_contra hn
    refine h fun i k => ?_
    have e : ∀ i, twoReaders i n = 1 := fun i => ite_eq_right fun h => hn h.2
    show (1 - ε) * twoReaders i n ≤ (1 + ε) * twoReaders k n
    rw [e, e]; linarith
  · intro hn h
    have h2 : (1 - ε) * twoReaders 0 n ≤ (1 + ε) * twoReaders 1 n := h 0 1
    have e0 : twoReaders 0 n = 1 := ite_eq_right fun h => absurd h.1 (by decide)
    have e1 : twoReaders 1 n = 0 := ite_eq_left ⟨rfl, hn⟩
    rw [e0, e1] at h2
    linarith

/-- **The Witness in the yearly economy (PROVED).** Chosen hours, votes by claims,
the tight levy, a cut with chance `1/4` after every history, and a recount that
costs one per cent of output. For small enough errors the loop holds at every
node with the two readers above, and payments pause after every cut, so at every
date of the history of cuts only. -/
theorem witness_economy : ∃ ε0 m0 M cT ch : ℝ, 0 < ε0 ∧ 0 < m0 ∧ 0 < cT ∧
    ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∃ (z : Plan (IHist Bool)) (a : Fin 2 → IHist Bool → ℝ),
      (watched shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP
        (hoursD yearG ![1, 0] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule)
        (1 / 20000) (1 / 100) ε twoReaders).VoteEq cT z a ∧
      (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧
      (∀ n, WitnessAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP
        ((watched shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP
          (hoursD yearG ![1, 0] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule)
          (1 / 20000) (1 / 100) ε twoReaders).full cT)
        (1 / 20000) (1 / 100) ε twoReaders (fun _ => 1) z a n) ∧
      ∀ n, (¬ Calm ε fun i => twoReaders i n) ↔ ∃ h, ihl n = true :: h := by
  have hb := hours_base yearG_base
  have hℓ : ∀ j, 0 < (hoursD yearG ![1, 0] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule).ℓ j :=
    fun j => div_pos (CompleteLoopHours.eff_pos yearG_base.hreg (by fin_cases j <;> norm_num [yearG]))
      (CompleteLoopHours.Th_pos yearG_base.hreg)
  have hv := canonical_institutional_viability
  have hP : ∀ (h : List Bool) (s : Bool), 0 < cutP h s := fun _ s => by cases s <;> norm_num [cutP]
  obtain ⟨ε0, m0, M, cT, ch, h1, h2, h3, h4, h⟩ := witness_no_last_date (R := Fin 2) (St := Bool)
    (e := shock) (x0 := canonicalInstitutionalState) (P := cutP)
    (f := tightRule canonicalInstitutionalState) (v := 1 / 20000) (w := 1 / 100) (k := 1) hb
    (fun j => Or.inl (hℓ j)) (by norm_num) (by norm_num) hv hP (fun _ => by norm_num [cutP])
    (fun n => by
      have h1 : levyAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState)
          (ihl n) ≤ 200 := by
        show (if _ then 2 * 100 else 100) ≤ 200
        split_ifs <;> norm_num
      have h2 : (levyAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState)
          (ihl n) : ℝ) ≤ 200 := by exact_mod_cast h1
      linarith)
    (raise_row_inf hP hv fun h s _ hc => ((tight_stock hv canonical_tight.1
      (fun s => by cases s <;> decide) h).2.2.2 s).2 hc)
  refine ⟨ε0, m0, M, cT, ch, h1, h3, h4, fun ε he0 he => ?_⟩
  obtain ⟨z, a, e0, e1, e2, e3⟩ := h ε twoReaders (fun _ => 1) he0 he
    (fun n => ⟨0, by
      have e0 : twoReaders 0 n = 1 := ite_eq_right fun h => absurd h.1 (by decide)
      rw [e0]; simpa [Near] using he0⟩)
    (fun n _ => by simpa [Near] using he0)
  exact ⟨z, a, e0, e1, e2, e3, two_pause he0 (he.trans_lt h2)⟩

end Example

end CompleteLoopWitness

#print axioms CompleteLoopWitness.near_bounds
#print axioms CompleteLoopWitness.calm_scale
#print axioms CompleteLoopWitness.calm_of_near
#print axioms CompleteLoopWitness.confirmed_safe
#print axioms CompleteLoopWitness.confirmed_low
#print axioms CompleteLoopWitness.gap_le
#print axioms CompleteLoopWitness.best_safe_rule
#print axioms CompleteLoopWitness.unbounded_error_NEGATIVE
#print axioms CompleteLoopWitness.no_pause_NEGATIVE
#print axioms CompleteLoopWitness.agree_wrong_NEGATIVE
#print axioms CompleteLoopWitness.no_rule_sees_it
#print axioms CompleteLoopWitness.orders_add
#print axioms CompleteLoopWitness.served_iff
#print axioms CompleteLoopWitness.loss_on_claims
#print axioms CompleteLoopWitness.last_date_NEGATIVE
#print axioms CompleteLoopWitness.witnessed_of
#print axioms CompleteLoopWitness.links_of_vote
#print axioms CompleteLoopWitness.witness_no_last_date
#print axioms CompleteLoopWitness.two_pause
#print axioms CompleteLoopWitness.witness_economy
