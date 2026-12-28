/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopWitness
import CompleteLoopLongShareRisk
import CompleteLoopRepairReserveInfinite
import CoreNoSurvivor

/-!
WIP
-/

namespace CorePayFromReading

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopRationed CompleteLoopVoteMarket
open CompleteLoopTree CompleteLoopTreeInf CompleteLoopVoteTree CompleteLoopVoteTreeHouse CrraGeneralSigma
  CompleteLoopNodeRange CompleteLoopVoteTreeRange CompleteLoopVoteTreeCut CompleteLoopVoteNode CompleteLoopVoteTreeChain
open CompleteLoopDebtOverhang
open CompleteLoopTreeRangeInfinite (ich ipar_ich)

universe u

variable {S : Type u} [Fintype S] {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-! ## Pay from a reading -/

section Rule

variable (W : VInf S I κ J) (e : IHist S → ℝ) (c : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ)

/-- What a household earns from its work: its labour times labour's part of the **reading** `(1 + e) Y`, less work's part of the levy. -/
noncomputable def payR (j : I) (n : IHist S) : ℝ :=
  W.lab j n * ((W.prod.ω * (1 + e n) - (1 - z n 2) * W.lam n) * yN (W.full c) plain z n)

/-- What is left for all claims together, out of the output that is **there**. -/
noncomputable def leftR (n : IHist S) : ℝ :=
  (W.prod.α - z n 2 * W.lam n) * yN (W.full c) plain z n - W.prod.ω * e n * yN (W.full c) plain z n
    + (rnN (W.full c) plain z n - iN (W.full c) plain z n) + (1 - W.P.δ) * kN (W.full c) plain z n

/-- The return on a claim. -/
noncomputable def retR (n : IHist S) : ℝ := leftR W e c z n / kN (W.full c) plain z n

open Classical in
/-- Incomes when a ballot sets the split at `n` to `τ`. -/
noncomputable def splitR (n : IHist S) (τ : ℝ) (j : I) (k : IHist S) : ℝ :=
  payR W e c z j k
    + if k = n then (τ - z n 2) * (W.lam n * yN (W.full c) plain z n) * (W.lab j n - xN (W.full c) plain z a n j) else 0

/-- A household's income from output and rent at `k`, if there were `C` compute there. The error stays the same part of output. -/
noncomputable def earnR (j : I) (k : IHist S) (C : ℝ) : ℝ :=
  xN (W.full c) plain z a k j * ((W.prod.α - z k 2 * W.lam k - W.prod.ω * e k) * W.prod.Y C (kN (W.full c) plain z k)
      + W.prod.rn C (kN (W.full c) plain z k))
    + W.lab j k * ((W.prod.ω * (1 + e k) - (1 - z k 2) * W.lam k) * W.prod.Y C (kN (W.full c) plain z k))

open Classical in
/-- Incomes when a ballot sets the share of investment at `n` to `θ`. -/
noncomputable def investR (n : IHist S) (θ : ℝ) (j : I) (k : IHist S) : ℝ :=
  payR W e c z j k
    + ((if k = n then xN (W.full c) plain z a n j * (iN (W.full c) plain z n - spN (W.full c) plain z n θ) else 0)
      + if (itree S).par k = some n then
          earnR W e c z a j k (capTh (W.full c) plain z n θ) - earnR W e c z a j k (capTh (W.full c) plain z n (z n 3)) else 0)

/-- A household gains when its incomes become `y'`, at the returns and pay of the reading. As `VInf.Gains`. -/
def GainsR (j : I) (n : IHist S) (y' : I → IHist S → ℝ) : Prop :=
  ∃ b, Limits (W.house c) j b ∧ (∀ k, ¬ Below (itree S) n k → b k = a j k) ∧
    (∀ k, 0 < cN (W.house c) (retR W e c z) y' j b k) ∧
    ∃ η > 0, ∃ᶠ N in atTop, valN (atNum (W.house c) (retR W e c z) (payR W e c z)) 0 j (a j) N + η
      ≤ valN (atNum (W.house c) (retR W e c z) y') 0 j b N

/-- A group carries a change. As `VInf.Moves`. -/
def MovesR (n : IHist S) (y' : I → IHist S → ℝ) : Prop :=
  ∃ G : Finset I, VotingPower.Decisive ((W.rl n).weights (xN (W.full c) plain z a n)) (W.rl n).quota G ∧
    ∀ i ∈ G, GainsR W e c z a i n y'

/-- **A vote equilibrium with no last date in which wages are paid on the reading.** As `VInf.VoteEq`, and with no error it is that. -/
structure ReadingEq : Prop where
  best : ∀ j, BestAt W c (retR W e c z) (payR W e c z) j (a j)
  clear : ∀ n, z n 0 = ∑ j, a j n
  build : ∀ n, z n 1 = capOut (W.full c) plain z n
  split_mem : ∀ n, z n 2 ∈ Set.Icc (W.lo n) (W.hi n)
  share_mem : ∀ n, z n 3 ∈ Set.Icc (0 : ℝ) 1
  split_unbeaten : ∀ n, ∀ τ ∈ Set.Icc (W.lo n) (W.hi n), ¬ MovesR W e c z a n (splitR W e c z a n τ)
  invest_unbeaten : ∀ n, ∀ θ ∈ Set.Icc (0 : ℝ) 1, ¬ MovesR W e c z a n (investR W e c z a n θ)

end Rule

/-! ## A wrong reading is a shift of the levy -/

section Shift

variable {W : VInf S I κ J} {e : IHist S → ℝ} {c : ℝ} {z : Plan (IHist S)} {a : I → IHist S → ℝ}

/-- How far an error at a node moves the split of the levy. -/
noncomputable def shift (W : VInf S I κ J) (e : IHist S → ℝ) (n : IHist S) : ℝ := W.prod.ω * e n / W.lam n

/-- The same plan, with the split moved by `s`. -/
def moveP (s : IHist S → ℝ) (z : Plan (IHist S)) : Plan (IHist S) := fun n => ![z n 0, z n 1, z n 2 + s n, z n 3]

/-- **What is asked of the errors.** They come only where there is a levy, and they are small next to it: with the split moved, every ballot stays inside the limits `tlo` and `thi` of the economy. -/
structure Small (W : VInf S I κ J) (e : IHist S → ℝ) : Prop where
  levy : ∀ n, W.lam n = 0 → e n = 0
  low : ∀ n, W.tlo ≤ W.lo n + shift W e n
  high : ∀ n, W.hi n + shift W e n ≤ W.thi

/-- The core's economy with the ballot's range moved at each node by the error there. Readings are true in it. -/
noncomputable def moved (W : VInf S I κ J) (e : IHist S → ℝ) (h : Small W e) : VInf S I κ J :=
  { W with
    lo := fun n => W.lo n + shift W e n
    hi := fun n => W.hi n + shift W e n
    keep := { W.keep with
      lo_ge := h.low
      lo_le := fun h1 n => by linarith [W.keep.lo_le h1 n]
      hi_le := h.high } }

omit [Fintype S] in
theorem shift_levy (h : ∀ n, W.lam n = 0 → e n = 0) (n : IHist S) : shift W e n * W.lam n = W.prod.ω * e n := by
  unfold shift
  rcases eq_or_ne (W.lam n) 0 with h0 | h0
  · rw [h0, h n h0]; ring
  · exact div_mul_cancel₀ _ h0

variable (h : Small W e)

omit [Fintype S] in
theorem kN_move (n : IHist S) : kN ((moved W e h).full c) plain (moveP (shift W e) z) n = kN (W.full c) plain z n := rfl

omit [Fintype S] in
theorem ret_move : (moved W e h).r c (moveP (shift W e) z) = retR W e c z := by
  funext n
  show ((W.prod.α - (z n 2 + shift W e n) * W.lam n) * yN (W.full c) plain z n
    + (rnN (W.full c) plain z n - iN (W.full c) plain z n) + (1 - W.P.δ) * kN (W.full c) plain z n) / kN (W.full c) plain z n = _
  unfold retR leftR
  congr 1
  have := shift_levy h.levy n
  linear_combination (-(yN (W.full c) plain z n)) * this

omit [Fintype S] in
theorem pay_move : (moved W e h).y c (moveP (shift W e) z) = payR W e c z := by
  funext j n
  show W.lab j n * ((W.prod.ω - (1 - (z n 2 + shift W e n)) * W.lam n) * yN (W.full c) plain z n) = _
  unfold payR
  have := shift_levy h.levy n
  linear_combination (W.lab j n * yN (W.full c) plain z n) * this

omit [Fintype S] in
theorem split_move (n : IHist S) (τ : ℝ) :
    ySplit ((moved W e h).full c) plain (moveP (shift W e) z) a n (τ + shift W e n) = splitR W e c z a n τ := by
  funext j k
  have h1 := congrFun (congrFun (pay_move (c := c) (z := z) h) j) k
  unfold ySplit splitR
  rw [← h1]
  congr 1
  split_ifs
  · show (τ + shift W e n - (z n 2 + shift W e n)) * _ * _ = _
    rw [add_sub_add_right_eq_sub]; rfl
  · rfl

omit [Fintype S] in
theorem earn_move (j : I) (k : IHist S) (C : ℝ) :
    incN ((moved W e h).full c) plain (moveP (shift W e) z) a j k C = earnR W e c z a j k C := by
  show xN (W.full c) plain z a k j * ((W.prod.α - (z k 2 + shift W e k) * W.lam k) * W.prod.Y C (kN (W.full c) plain z k)
      + W.prod.rn C (kN (W.full c) plain z k))
    + W.lab j k * ((W.prod.ω - (1 - (z k 2 + shift W e k)) * W.lam k) * W.prod.Y C (kN (W.full c) plain z k)) = _
  unfold earnR
  have := shift_levy h.levy k
  linear_combination ((W.lab j k - xN (W.full c) plain z a k j) * W.prod.Y C (kN (W.full c) plain z k)) * this

omit [Fintype S] in
theorem invest_move (n : IHist S) (θ : ℝ) :
    yInv ((moved W e h).full c) plain (moveP (shift W e) z) a n θ = investR W e c z a n θ := by
  funext j k
  have h1 := congrFun (congrFun (pay_move (c := c) (z := z) h) j) k
  unfold yInv investR
  rw [← h1, earn_move h, earn_move h]
  refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) ?_ ?_)
  · split_ifs <;> rfl
  · by_cases hk : (itree S).par k = some n
    · exact (ite_eq_left hk).trans (ite_eq_left hk).symm
    · exact (ite_eq_right hk).trans (ite_eq_right hk).symm

theorem gains_move (j : I) (n : IHist S) (y' : I → IHist S → ℝ) :
    (moved W e h).Gains c (moveP (shift W e) z) a j n y' ↔ GainsR W e c z a j n y' := by
  unfold VInf.Gains VInf.at GainsR
  rw [ret_move h, pay_move h]; rfl

theorem moves_move (n : IHist S) (y' : I → IHist S → ℝ) :
    (moved W e h).Moves c (moveP (shift W e) z) a n y' ↔ MovesR W e c z a n y' := by
  unfold VInf.Moves MovesR
  exact exists_congr fun G => and_congr Iff.rfl (forall₂_congr fun i _ => gains_move h i n y')

/-- **The two economies have the same outcomes (PROVED).** A plan is an outcome with wages paid on the reading exactly when the same plan, with the split of the levy moved by `ω e / λ` at each node, is an outcome of the core
with the ballot's range moved as far. Claims, capital, compute, investment and what everybody eats are the same. -/
theorem same_economy : ReadingEq W e c z a ↔ (moved W e h).VoteEq c (moveP (shift W e) z) a := by
  constructor
  · intro H
    exact
      { limits := fun j => (H.best j).limits
        pos := fun j n => by rw [ret_move h, pay_move h]; exact (H.best j).pos n
        best := fun j => by unfold VInf.at; rw [ret_move h, pay_move h]; exact (H.best j).best
        clear := H.clear
        build := H.build
        split_mem := fun n => ⟨add_le_add_left (H.split_mem n).1 _, add_le_add_left (H.split_mem n).2 _⟩
        share_mem := H.share_mem
        split_unbeaten := fun n τ hτ hm => by
          refine H.split_unbeaten n (τ - shift W e n) ⟨by linarith [show W.lo n + shift W e n ≤ τ from hτ.1],
            by linarith [show τ ≤ W.hi n + shift W e n from hτ.2]⟩ ((moves_move h n _).1 ?_)
          rw [← split_move h, sub_add_cancel]; exact hm
        invest_unbeaten := fun n θ hθ hm => H.invest_unbeaten n θ hθ ((moves_move h n _).1 (invest_move (c := c) (z := z) (a := a) h n θ ▸ hm)) }
  · intro H
    exact
      { best := fun j => ⟨H.limits j, fun n => by have := H.pos j n; rwa [ret_move h, pay_move h] at this,
          by have := H.best j; unfold VInf.at at this; rwa [ret_move h, pay_move h] at this⟩
        clear := H.clear
        build := H.build
        split_mem := fun n => ⟨le_of_add_le_add_right (H.split_mem n).1, le_of_add_le_add_right (H.split_mem n).2⟩
        share_mem := H.share_mem
        split_unbeaten := fun n τ hτ hm => H.split_unbeaten n (τ + shift W e n)
          ⟨add_le_add_left hτ.1 _, add_le_add_left hτ.2 _⟩ (by rw [split_move h]; exact (moves_move h n _).2 hm)
        invest_unbeaten := fun n θ hθ hm => H.invest_unbeaten n θ hθ (by rw [invest_move h]; exact (moves_move h n _).2 hm) }

/-- With no errors nothing is new. -/
theorem no_error : ReadingEq W (fun _ => 0) c z a ↔ W.VoteEq c z a := by
  have s0 : shift W (fun _ => 0) = fun _ => 0 := by funext n; unfold shift; rw [mul_zero, zero_div]
  have h0 : Small W (fun _ => 0) := ⟨fun _ _ => rfl, fun n => by rw [s0, add_zero]; exact W.keep.lo_ge n, fun n => by rw [s0, add_zero]; exact W.keep.hi_le n⟩
  rw [same_economy h0]
  have e1 : moveP (shift W fun _ => 0) z = z := by
    rw [s0]; funext n i; fin_cases i <;> simp [moveP]
  have e2 : moved W (fun _ => 0) h0 = W := by
    unfold moved; simp only [s0, add_zero]
  rw [e1, e2]

omit [Fintype S] in
/-- **When a ballot can undo an error (PROVED).** Take the split `t` that would be in force with a true reading. Some split in the ballot's range gives the same incomes at the wrong reading exactly when `t`, less the shift, is in the range. So where `t` is at the end
that the error pushes against, no ballot undoes it. -/
theorem undo_iff (hs : ∀ n, W.lam n = 0 → e n = 0) {n : IHist S} (hl : 0 < W.lam n) (t : ℝ) :
    (∃ τ ∈ Set.Icc (W.lo n) (W.hi n), W.prod.ω * (1 + e n) - (1 - τ) * W.lam n = W.prod.ω - (1 - t) * W.lam n ∧
      W.prod.α - τ * W.lam n - W.prod.ω * e n = W.prod.α - t * W.lam n) ↔ t - shift W e n ∈ Set.Icc (W.lo n) (W.hi n) := by
  have h1 := shift_levy hs n
  constructor
  · rintro ⟨τ, hτ, h2, -⟩
    have : τ = t - shift W e n := mul_right_cancel₀ hl.ne' (by linarith)
    exact this ▸ hτ
  · exact fun h2 => ⟨_, h2, by linarith, by linarith⟩

end Shift

/-! ## There is an equilibrium, and every good has a name -/

section Exist

variable {W : VInf S I κ J} {e : IHist S → ℝ} {lbar : ℝ} {k : ℕ}

/-- What household `j` uses at a node: what it eats, and what its work costs it. -/
noncomputable def eatsR (W : VInf S I κ J) (e : IHist S → ℝ) (c : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ) (j : I) (n : IHist S) : ℝ :=
  cN (W.house c) (retR W e c z) (payR W e c z) j (a j) n + W.work j (cap (W.full c) z n) (kN (W.full c) plain z n)

/-- **The accounts at a node where wages are paid on the reading.** -/
structure Books (W : VInf S I κ J) (e : IHist S → ℝ) (c : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ) (n : IHist S) : Prop where
  /-- What all eat, what is carried out, new compute, the levy and running cost add up to the output that is there and the capital that is left. The reading is not in it. -/
  goods : ∑ j, eatsR W e c z a j n + z n 0 + iN (W.full c) plain z n + W.lam n * yN (W.full c) plain z n
      + W.prod.uc * min (W.prod.D (kN (W.full c) plain z n)) (cap (W.full c) z n)
    = yN (W.full c) plain z n + (1 - W.P.δ) * kN (W.full c) plain z n
  /-- All pay together, on the reading. -/
  wages : ∑ j, payR W e c z j n = (W.prod.ω * (1 + e n) - (1 - z n 2) * W.lam n) * yN (W.full c) plain z n
  /-- Claims get what is left, and it is above zero. -/
  left_pos : 0 < leftR W e c z n
  /-- Work is paid, too. -/
  work_pos : 0 < W.prod.ω * (1 + e n) - (1 - z n 2) * W.lam n
  /-- Each claim carried out has capital behind it. -/
  backed : ∑ j, a j n = z n 0
  eats_pos : ∀ j, 0 < cN (W.house c) (retR W e c z) (payR W e c z) j (a j) n

/-- **An equilibrium with wages paid on a reading (PROVED)**: with votes on the split and on compute, shocks, closures and no last date, for every pattern of small errors. -/
theorem pay_from_reading [DecidableEq S] [Nonempty S] [Nonempty I] (hb : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hj : ∀ j, 0 < W.ℓ j ∨ W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1) (h : Small W e) :
    ∃ (m0 M cT ch : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ), 0 < m0 ∧ 0 < cT ∧ ReadingEq W e cT z a ∧
      (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧ (∀ n, Books W e cT z a n) ∧
      ∀ n, baseN (W.full cT) z n ≤ topN (W.full cT) plain z n := by
  have ho' : InfOK (moved W e h) lbar k := ⟨ho.lam_nonneg, ho.lam_le, ho.open_or, ho.rows, ho.pr_pos, ho.pr_root, ho.pr_sum⟩
  obtain ⟨m0, M, cT, ch, z', a, hm, hc, hv, hK, hC, hf, hz⟩ := vote_equilibrium_no_last_date (W := moved W e h) hb ho' hj
  have hl := fun n => (CompleteLoopWitness.links_of_vote (W := moved W e h) hb ho.lam_nonneg ho.lam_le hv hm hc hK (fun n => (hC n).1) hf hz n).1
  set z : Plan (IHist S) := moveP (fun n => -shift W e n) z' with hzd
  have hback : moveP (shift W e) z = z' := by
    funext n i; fin_cases i <;> simp [moveP, hzd]
  rw [← hback] at hv hl
  have hR := (same_economy h).2 hv
  refine ⟨m0, M, cT, ch, z, a, hm, hc, hR, hK, hC, fun n => ?_, fun n => ?_⟩
  swap
  · have h1 := base_le_top hf hz n
    rwa [topN_plain (V := (moved W e h).full cT) (ψ := fun _ => m0) (M := M) (fun n _ => hK n) (inner_full n)] at h1
  have hlev := shift_levy h.levy n
  have hret : retR W e cT z n = (moved W e h).r cT (moveP (shift W e) z) n := (congrFun (ret_move h) n).symm
  have hKp : 0 < kN (W.full cT) plain z n := (hl n).owned.1
  exact
    { goods := by
        have h1 : ∀ j, eatsR W e cT z a j n = eats ((moved W e h).full cT) (moveP (shift W e) z) a j n := fun j => by
          unfold eatsR; rw [← ret_move h, ← pay_move h]; rfl
        rw [sum_congr rfl fun j _ => h1 j]; exact (hl n).goods
      wages := by unfold payR; rw [← sum_mul, W.keep.lab_sum hb.ℓ_sum, one_mul]
      left_pos := by
        have h1 := (hl n).pays
        have h2 : (0 : ℝ) < 1 - W.P.δ := by linarith [hb.δ_lt_one]
        have h3 : 0 < (W.prod.α - (z n 2 + shift W e n) * W.lam n) * yN (W.full cT) plain z n
          + (rnN (W.full cT) plain z n - iN (W.full cT) plain z n) := h1
        have h4 := mul_pos h2 hKp
        have h5 : (W.prod.α - (z n 2 + shift W e n) * W.lam n) * yN (W.full cT) plain z n
            = (W.prod.α - z n 2 * W.lam n) * yN (W.full cT) plain z n - W.prod.ω * e n * yN (W.full cT) plain z n := by
          linear_combination (-(yN (W.full cT) plain z n)) * hlev
        unfold leftR; rw [h5] at h3; linarith
      work_pos := by
        have hsm : W.tlo ≤ z n 2 + shift W e n := (h.low n).trans (hv.split_mem n).1
        have h2 := ho.lam_nonneg n
        have h3 := ho.lam_le n
        have h4 : (1 - (z n 2 + shift W e n)) * W.lam n ≤ (1 - W.tlo) * lbar :=
          mul_le_mul (by linarith) h3 h2 (by linarith [hb.tlo_le, hb.thi_le_one])
        have := hb.wage_ok
        linarith
      backed := (hR.clear n).symm
      eats_pos := fun j => (hR.best j).pos n }

end Exist

/-! ## Who bears a safe reading -/

section Bears

open CompleteLoopWitness

variable {R : Type*} [Fintype R] [Nonempty R] {ε : ℝ}

/-- The error that the Witness's rule makes, when the readers read `m i` times output and a recount would read `m'` times output. -/
noncomputable def safeErr (ε : ℝ) (m : R → ℝ) (m' : ℝ) : ℝ := confirmed ε m m' - 1

/-- **A safe reading is never too high, and by at most `4 ε` too low (PROVED).** -/
theorem safe_err (h0 : 0 ≤ ε) (h1 : ε < 1) {m : R → ℝ} {m' : ℝ} (h : ∃ i, Near ε 1 (m i)) (h' : ¬ Calm ε m → Near ε 1 m') :
    -(4 * ε) ≤ safeErr ε m m' ∧ safeErr ε m m' ≤ 0 := by
  have a1 := confirmed_safe h0 h h'
  have a2 := confirmed_low h0 h1 zero_le_one h h'
  have a3 := gap_le h0
  unfold safeErr
  constructor <;> linarith

/-- **It does not depend on how much output there is (PROVED)**: what is confirmed out of readings of `Y` is `1 + safeErr` times `Y`. -/
theorem safe_scale {Y : ℝ} (hY : 0 < Y) (m : R → ℝ) (m' : ℝ) :
    confirmed ε (fun i => m i * Y) (m' * Y) = (1 + safeErr ε m m') * Y := by
  unfold safeErr
  rw [add_sub_cancel]
  unfold confirmed
  have e1 : low (fun i => m i * Y) = low m * Y := by
    unfold low
    refine le_antisymm ?_ ?_
    · obtain ⟨k, -, hk⟩ := exists_mem_eq_inf' univ_nonempty m
      rw [hk]; exact inf'_le _ (mem_univ k)
    · exact le_inf' _ _ fun i _ => mul_le_mul_of_nonneg_right (inf'_le _ (mem_univ i)) hY.le
  by_cases hc : Calm ε m
  · rw [ite_eq_left ((calm_scale hY).2 hc), ite_eq_left hc, e1]; ring
  · rw [ite_eq_right fun h => hc ((calm_scale hY).1 h), ite_eq_right hc]; ring

omit [Fintype S] in
/-- **Wages paid on the Witness's safe reading (PROVED).** It fits where `4 ε ω` is at most the room between the ballot's low end and `tlo`, times the levy. Here claims get what is left, so it is work that bears the shortfall, up to `4 ε` of
labour's part. -/
theorem confirmed_pay {W : VInf S I κ J} (hb : 0 < W.prod.ω) (h0 : 0 ≤ ε) (h1 : ε < 1) (hl : ∀ n, 0 < W.lam n)
    {m : IHist S → R → ℝ} {m' : IHist S → ℝ} (h : ∀ n, ∃ i, Near ε 1 (m n i)) (h' : ∀ n, ¬ Calm ε (m n) → Near ε 1 (m' n))
    (hroom : ∀ n, 4 * ε * W.prod.ω ≤ (W.lo n - W.tlo) * W.lam n) :
    Small W (fun n => safeErr ε (m n) (m' n)) ∧ ∀ n, shift W (fun n => safeErr ε (m n) (m' n)) n ≤ 0 := by
  have hs : ∀ n, shift W (fun n => safeErr ε (m n) (m' n)) n ≤ 0 := fun n =>
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hb.le (safe_err h0 h1 (h n) (h' n)).2) (hl n).le
  refine ⟨⟨fun n h2 => absurd h2 (hl n).ne', fun n => ?_, fun n => by linarith [hs n, W.keep.hi_le n]⟩, hs⟩
  have h3 := mul_le_mul_of_nonneg_left (safe_err h0 h1 (h n) (h' n)).1 hb.le
  have h4 : -(W.lo n - W.tlo) ≤ shift W (fun n => safeErr ε (m n) (m' n)) n := by
    unfold shift; rw [le_div_iff₀ (hl n)]; linarith [hroom n]
  linarith

/-- **The mirror (PROVED).** Pay claims on the reading and let work have what is left. Then the parts of output are those of the core with the split moved the other way, by `α e / λ`. So a safe reading, which is never too high, puts the shortfall on claims.
Who bears a wrong reading is whoever is paid on it. -/
theorem mirror {α ω l e t : ℝ} (hl : 0 < l) :
    α * (1 + e) - t * l = α - (t - α * e / l) * l ∧ ω - (1 - t) * l - α * e = ω - (1 - (t - α * e / l)) * l ∧
      (0 ≤ α → e ≤ 0 → α * (1 + e) - t * l ≤ α - t * l) := by
  have h1 : α * e / l * l = α * e := div_mul_cancel₀ _ hl.ne'
  refine ⟨by linear_combination (-1 : ℝ) * h1, by linear_combination (1 : ℝ) * h1, fun h2 he => ?_⟩
  linarith [mul_nonpos_of_nonneg_of_nonpos h2 he]

end Bears

/-! ## Too large an error -/

section Large

variable {W : VInf S I κ J} {e : IHist S → ℝ} {c : ℝ} {z : Plan (IHist S)} {a : I → IHist S → ℝ}

/-- **When claims can get anything at all (PROVED).** Some split in the range and some investment that is not negative leave claims a sum above zero exactly when the overpaid wages are below capital's part at the lowest split, the rent and what is left of capital. -/
theorem left_pos_iff {α ω l Y r e old lo hi : ℝ} (hl : 0 ≤ l) (hY : 0 ≤ Y) (hlo : lo ≤ hi) :
    (∃ τ ∈ Set.Icc lo hi, ∃ i, 0 ≤ i ∧ 0 < (α - τ * l) * Y - ω * e * Y + (r - i) + old) ↔
      ω * e * Y < (α - lo * l) * Y + r + old := by
  constructor
  · rintro ⟨τ, hτ, i, hi, h⟩
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hτ.1 hl) hY
    linarith
  · exact fun h => ⟨lo, ⟨le_rfl, hlo⟩, 0, le_rfl, by linarith⟩

/-- **NEGATIVE: too large an error at the first date.** One person only owns. The first capital and compute are known, so output, the rent and the capital that is left are known too. If the overpaid wages are not below the sum of these for claims, there is no
equilibrium, whatever is voted: claims get nothing, and who only owns can't eat. -/
theorem too_large_NEGATIVE {lbar : ℝ} (hb : VoteBase W.toVData lbar) {n : IHist S} (hn : (itree S).par n = none) (hl : 0 ≤ W.lam n)
    {j : I} (hj : W.lab j n = 0)
    (hbig : (W.prod.α - W.lo n * W.lam n) * W.prod.Y (capTot W.P) W.P.K0 + W.prod.rn (capTot W.P) W.P.K0 + (1 - W.P.δ) * W.P.K0
      ≤ W.prod.ω * e n * W.prod.Y (capTot W.P) W.P.K0) : ¬ ReadingEq W e c z a := fun H => by
  have k0 : kN (W.full c) plain z n = W.P.K0 := by unfold kN; rw [show (W.full c).tr.par n = none from hn]; rfl
  have c0 : cap (W.full c) z n = capTot W.P := by unfold cap; rw [show (W.full c).tr.par n = none from hn]; rfl
  have y0 : yN (W.full c) plain z n = W.prod.Y (capTot W.P) W.P.K0 := by unfold yN; rw [k0, c0]; rfl
  have r0 : rnN (W.full c) plain z n = W.prod.rn (capTot W.P) W.P.K0 := by unfold rnN; rw [k0, c0]; rfl
  have hK : 0 < W.P.K0 := hb.reg.K0_pos
  have hC := capTot_pos hb.reg
  have hY : 0 ≤ W.prod.Y (capTot W.P) W.P.K0 := (hb.mreg.Y_pos hC hK).le
  have hx := hb.x0_nonneg j
  have hi : 0 ≤ iN (W.full c) plain z n := by
    have hθ := H.share_mem n
    have h1 : 0 ≤ baseN (W.full c) z n := mul_nonneg hb.bc_pos.le (le_max_left _ _)
    have h2 : 0 ≤ topN (W.full c) plain z n := by
      refine le_min (add_nonneg ?_ (mul_nonneg W.topUp_ok.1 (mul_nonneg (le_max_left _ _) ?_))) (mul_nonneg hb.bc_pos.le (le_max_left _ _))
      · rw [r0]; exact hb.mreg.rn_nonneg hC hK
      · rw [y0]; exact hY
    unfold iN spN
    split_ifs
    · have := mul_nonneg (sub_nonneg.2 hθ.2) h1
      linarith [mul_nonneg hθ.1 h2]
    · exact le_rfl
  have hleft : leftR W e c z n ≤ 0 := by
    unfold leftR
    rw [k0, y0, r0]
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (H.split_mem n).1 hl) hY
    linarith [hi]
  have h1 := (H.best j).pos n
  have hain : ain (W.house c) j (a j) n = W.x0 j * W.P.K0 := by unfold ain; rw [show (W.house c).tr.par n = none from hn]; rfl
  have h2 : cN (W.house c) (retR W e c z) (payR W e c z) j (a j) n = retR W e c z n * ain (W.house c) j (a j) n + payR W e c z j n - a j n := rfl
  rw [h2, hain, show payR W e c z j n = 0 by unfold payR; rw [hj, zero_mul]] at h1
  have h3 : retR W e c z n ≤ 0 := div_nonpos_of_nonpos_of_nonneg hleft (by rw [k0]; exact hK.le)
  linarith [mul_nonpos_of_nonpos_of_nonneg h3 (mul_nonneg hx hK.le), ((H.best j).limits n).1]

end Large

/-! ## With the institution's bills and its reserve -/

section Bills

open CompleteLoopRepairInfinite InstitutionalAccessControl CompleteLoopRepairRisk CompleteLoopRepairTree CompleteLoopRepairLedger CompleteLoopRepairSurge CompleteLoopRepairReserve CompleteLoopRepairReserveInfinite

variable {St : Type} [Fintype St] {ev : St → Disturbance} {g : St → ℕ} {x0 : InstitutionalState} {P : List St → St → ℝ} {R : ℕ} {D : VData I κ J} {u lbar lo hi : ℝ}

/-- The economy with bills and a reserve, where the ballot may put between `lo` and `hi` of the levy on claims. -/
noncomputable def billR (ev : St → Disturbance) (g : St → ℕ) (x0 : InstitutionalState) (P : List St → St → ℝ) (R : ℕ) (D : VData I κ J) (u lo hi : ℝ)
    (h1 : D.tlo ≤ lo) (h2 : lo ≤ hi) (h3 : hi ≤ D.thi) : VInf St I κ J :=
  { billInf ev g x0 P R D u with
    lo := fun _ => lo
    hi := fun _ => hi
    keep := { (billInf ev g x0 P R D u).keep with
      lo_ge := fun _ => h1
      lo_le := fun _ _ => h2
      hi_le := fun _ => h3 } }

omit [Fintype St] in
/-- The levy is never below one administration, so there is always a levy for an error to move. -/
theorem bill_levy_low (hx0 : InstitutionalViability x0) (hb : x0.budget ≤ adminCost x0 + R) (hs : ∀ s, ev s ≠ Disturbance.costSurge) (h : List St) :
    adminCost x0 ≤ billLevy ev g x0 (refill R) h := by
  have h1 := (reserve_ceiling (g := g) hx0 hb hs h).1
  have h2 : billLevy ev g x0 (refill R) h = 2 * adminCost x0 + R - (billAt ev g x0 (refill R) h).budget := by
    unfold billLevy; show 2 * adminCost _ + R - _ = _; rw [bill_cost hs]
  omega

/-- **Wages paid on a reading, with bills, cuts and a reserve (PROVED).** One bound on the errors serves every node: `ω |e|` is at most the part `ρ` of the least levy, and `ρ` is the room the ballot leaves on both sides. The levy is paid in true goods, so the
institution's path, its stock and its closures are what they were, and every unit of output still has a name. -/
theorem pay_with_bills [DecidableEq St] [Nonempty St] [Nonempty I] (hb : VoteBase D lbar) (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1)
    (hu : 0 < u) (hx0 : InstitutionalViability x0) (hA : 0 < adminCost x0) (hbud : x0.budget ≤ adminCost x0 + R) (hS : Passing ev g R)
    (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1) (hl : ((2 * adminCost x0 + R : ℕ) : ℝ) * u ≤ lbar)
    (h1 : D.tlo ≤ lo) (h2 : lo ≤ hi) (h3 : hi ≤ D.thi) {ρ : ℝ} (r1 : ρ ≤ lo - D.tlo) (r2 : ρ ≤ D.thi - hi)
    {e : IHist St → ℝ} (he : ∀ n, D.prod.ω * |e n| ≤ ρ * (adminCost x0 * u)) :
    ∃ (m0 M cT ch : ℝ) (z : Plan (IHist St)) (a : I → IHist St → ℝ), 0 < m0 ∧ 0 < cT ∧
      ReadingEq (billR ev g x0 P R D u lo hi h1 h2 h3) e cT z a ∧
      (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧ (∀ n, Books (billR ev g x0 P R D u lo hi h1 h2 h3) e cT z a n) ∧
      (∀ h, (billAt ev g x0 (refill R) h).budget ≤ adminCost x0 + R) ∧
      (∀ h s, ¬ FinancingOpen (billAt ev g x0 (refill R) (s :: h)) → ev s = Disturbance.budgetCut ∧ FinancingOpen (billAt ev g x0 (refill R) h)) ∧
      ∀ n s, BillSplit ihl ev g x0 (refill R) u (billOn (itree St) ihl ev g x0 (refill R) P D u fun _ => cT)
        (moveP (shift (billR ev g x0 P R D u lo hi h1 h2 h3) e) z) a n (ich n s) := by
  set W := billR ev g x0 P R D u lo hi h1 h2 h3 with hW
  have hA' : (0 : ℝ) < adminCost x0 := by exact_mod_cast hA
  have hAu : 0 < (adminCost x0 : ℝ) * u := mul_pos hA' hu
  have hlam : ∀ n, (adminCost x0 : ℝ) * u ≤ W.lam n := fun n =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast bill_levy_low (g := g) hx0 hbud hS.no_lasting (ihl n)) hu.le
  have hω : 0 < D.prod.ω := hb.mreg.ω_pos
  have hsh : ∀ n, |shift W e n| ≤ ρ := fun n => by
    have hln := hAu.trans_le (hlam n)
    have hρ : 0 ≤ ρ := nonneg_of_mul_nonneg_left ((mul_nonneg hω.le (abs_nonneg (e n))).trans (he n)) hAu
    show |D.prod.ω * e n / W.lam n| ≤ ρ
    rw [abs_div, abs_mul, abs_of_pos hω, abs_of_pos hln, div_le_iff₀ hln]
    exact (he n).trans (mul_le_mul_of_nonneg_left (hlam n) hρ)
  have hsm : Small W e := ⟨fun n h0 => absurd h0 (hAu.trans_le (hlam n)).ne',
    fun n => by show D.tlo ≤ lo + _; linarith [(abs_le.1 (hsh n)).1], fun n => by show hi + _ ≤ D.thi; linarith [(abs_le.1 (hsh n)).2]⟩
  have hok := billInf_ok (D := D) hu.le hx0 hbud hS hP hP1 hl
  have hok' : InfOK W lbar 1 := ⟨hok.lam_nonneg, hok.lam_le, hok.open_or, hok.rows, hok.pr_pos, hok.pr_root, hok.pr_sum⟩
  obtain ⟨m0, M, cT, ch, z, a, hm, hc, hR, hK, hC, hB, hf⟩ := pay_from_reading (W := W) (e := e) hb hok' hj hsm
  have hv := (same_economy hsm).1 hR
  have hkept : Kept (billOn (itree St) ihl ev g x0 (refill R) P D u fun _ => cT) (moveP (shift W e) z) a :=
    ⟨hv.limits, hv.pos, hv.clear, hv.build, fun n => ⟨(hsm.low n).trans (hv.split_mem n).1, (hv.split_mem n).2.trans (hsm.high n)⟩, hv.share_mem⟩
  obtain ⟨-, i2, i3, i4⟩ := infinite_reserve hb hu.le hx0 hbud hS hP hl hkept
    (fun n => by
      unfold kN
      rcases (billOn (itree St) ihl ev g x0 (refill R) P D u fun _ => cT).tr.par n with _ | p
      · exact hb.reg.K0_pos
      · exact hm.trans_le (hK p).1)
    (fun n => by
      unfold cap
      rcases (billOn (itree St) ihl ev g x0 (refill R) P D u fun _ => cT).tr.par n with _ | p
      · exact capTot_pos hb.reg
      · exact hc.trans_le (hC p).1) hf
  exact ⟨m0, M, cT, ch, z, a, hm, hc, hR, hK, hC, hB, i2, i3, i4⟩

end Bills

/-! ## Yearly numbers -/

section Numbers

open CompleteLoopWitness CoreNoSurvivor

/-- The economy of `CoreNoSurvivor.triD` with compute that costs `4/5` a unit and yearly patience for all, on a tree with two shocks. The levy is 2% of output, and the ballot may put between a quarter and three quarters of it on claims. -/
noncomputable def pairW : VInf (Fin 2) (Fin 3) (Fin 1) (Fin 1) :=
  { triD 1 (4 / 5) (9 / 10) with
    lam := fun _ => 1 / 50
    kap := fun _ => 1
    pr := fun n => (1 / 2) ^ n.1
    lo := fun _ => 1 / 4
    hi := fun _ => 3 / 4
    keep :=
      { nodeData_same (triD 1 (4 / 5) (9 / 10)).ℓ 0 1 CoreTwoAnswers.oneVote (itree (Fin 2)) (fun _ => 1) with
        lo_ge := fun _ => by show (0 : ℝ) ≤ 1 / 4; norm_num
        lo_le := fun _ _ => by norm_num
        hi_le := fun _ => by show (3 / 4 : ℝ) ≤ 1; norm_num } }

theorem pair_ok : InfOK pairW (1 / 50) 0 where
  lam_nonneg := fun _ => by show (0 : ℝ) ≤ 1 / 50; norm_num
  lam_le := fun _ => le_rfl
  open_or := fun _ => Or.inr rfl
  rows := fun n => by show row _ (fun _ => 1) n ≤ 0; rw [row_eq]; simp
  pr_pos := fun _ => by show (0 : ℝ) < (1 / 2) ^ _; positivity
  pr_root := fun _ => pow_zero _
  pr_sum := fun n => by
    show ∑ _s : Fin 2, (1 / 2 : ℝ) ^ (n.1 + 1) = (1 / 2) ^ n.1
    rw [sum_const, card_univ, Fintype.card_fin, pow_succ, nsmul_eq_mul]; norm_num; ring

/-- **Witness (PROVED).** Every pattern of readings that are at most 0.8% wrong, too high or too low, at every date and after every history, has an equilibrium with votes and no last date. -/
theorem small_errors_witness {e : IHist (Fin 2) → ℝ} (he : ∀ n, |e n| ≤ 1 / 125) :
    ∃ (m0 M cT ch : ℝ) (z : Plan (IHist (Fin 2))) (a : Fin 3 → IHist (Fin 2) → ℝ), 0 < m0 ∧ 0 < cT ∧ ReadingEq pairW e cT z a ∧
      (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧ ∀ n, Books pairW e cT z a n := by
  have hs : ∀ n, shift pairW e n = 31 * e n := fun n => by
    show (1 - 33 / 100 - 1 / 20 : ℝ) * e n / (1 / 50) = _; ring
  obtain ⟨m0, M, cT, ch, z, a, h1, h2, h3, h4, h5, h6, -⟩ := pay_from_reading (tri_base one_pos (by norm_num) (by norm_num) (by norm_num)) pair_ok (tri_means (C := 1) (b := 4 / 5) (β := 9 / 10))
    (W := pairW) (e := e) ⟨fun n h => absurd h (by show (1 / 50 : ℝ) ≠ 0; norm_num),
      fun n => by rw [hs]; show (0 : ℝ) ≤ 1 / 4 + _; linarith [(abs_le.1 (he n)).1],
      fun n => by rw [hs]; show (3 / 4 : ℝ) + _ ≤ 1; linarith [(abs_le.1 (he n)).2]⟩
  exact ⟨m0, M, cT, ch, z, a, h1, h2, h3, h4, h5, h6⟩

/-- The same economy when it starts with one unit of capital and one of compute, all the compute that is asked for. Output is then 16. -/
noncomputable def youngW : VInf (Fin 2) (Fin 3) (Fin 1) (Fin 1) :=
  { pairW with P := { triP 1 (9 / 10) with K0 := 1 } }

theorem young_base : VoteBase youngW.toVData (1 / 50) :=
  { tri_base (C := 1) (b := 4 / 5) (β := 9 / 10) one_pos (by norm_num) (by norm_num) (by norm_num) with
    reg := { triP_regular (C := 1) (β := 9 / 10) one_pos (by norm_num) with K0_pos := one_pos } }

/-- What there is at its first date. -/
theorem young_out : youngW.prod.Y (capTot youngW.P) youngW.P.K0 = 16 ∧ youngW.prod.rn (capTot youngW.P) youngW.P.K0 = 0 := by
  have H := young_base.mreg
  have hC : capTot youngW.P = 1 := tri_cap (C := 1) (β := 9 / 10)
  have hu : youngW.prod.uc = 4 / 5 := by
    show CompleteLoopProduction.uc (triP 1 (9 / 10)) = _
    simp [CompleteLoopProduction.uc, triP, JointComputeFactorChoice.unitCost]
  have hbs : youngW.prod.bs 1 = 16 := by
    show (16 : ℝ) * 1 ^ (33 / 100 : ℝ) * 1 ^ (1 - 33 / 100 - 1 / 20 : ℝ) = 16
    rw [Real.one_rpow, Real.one_rpow]; norm_num
  have hD : (1 : ℝ) ≤ youngW.prod.D 1 := CoreTwoAnswers.below_demand H one_pos one_pos (by
    rw [hu, hbs, Real.one_rpow]; show (4 / 5 : ℝ) * 1 ≤ 1 / 20 * (16 * 1); norm_num)
  have hY : youngW.prod.Y 1 1 = 16 := by rw [H.Y_binding one_pos one_pos hD, hbs, Real.one_rpow, mul_one]
  rw [hC, show youngW.P.K0 = 1 from rfl]
  refine ⟨hY, ?_⟩
  rw [H.rn_eq one_pos one_pos, min_eq_right hD, hY, hu]
  show (1 / 20 : ℝ) * 16 - 4 / 5 * 1 = 0; norm_num

/-- **NEGATIVE, in numbers.** In that economy a first reading that is too high by `153/248` of output or more, about 62%, leaves no equilibrium. Below that number something can be left for claims at that date (`left_pos_iff`). -/
theorem young_NEGATIVE {e : IHist (Fin 2) → ℝ} {n : IHist (Fin 2)} (hn : (itree (Fin 2)).par n = none) (he : 153 / 248 ≤ e n) (c : ℝ) (z : Plan (IHist (Fin 2)))
    (a : Fin 3 → IHist (Fin 2) → ℝ) : ¬ ReadingEq youngW e c z a := by
  refine too_large_NEGATIVE young_base hn (by show (0 : ℝ) ≤ 1 / 50; norm_num) (j := 0) rfl ?_
  rw [young_out.1, young_out.2]
  show (33 / 100 - 1 / 4 * (1 / 50) : ℝ) * 16 + 0 + (1 - 2 / 25) * 1 ≤ (1 - 33 / 100 - 1 / 20) * e n * 16
  linarith

/-- The number is exact for that date: with a smaller error some split in the range leaves claims a sum above zero. -/
theorem young_exact (x : ℝ) : (∃ τ ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), ∃ i, 0 ≤ i ∧
      0 < (33 / 100 - τ * (1 / 50)) * 16 - 62 / 100 * x * 16 + (0 - i) + (1 - 2 / 25) * 1) ↔ x < 153 / 248 := by
  rw [left_pos_iff (by norm_num) (by norm_num) (by norm_num)]
  constructor <;> intro h <;> linarith

end Numbers

end CorePayFromReading
