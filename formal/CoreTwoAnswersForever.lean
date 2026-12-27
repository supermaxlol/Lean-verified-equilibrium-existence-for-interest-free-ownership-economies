/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreRentPaths
import CoreOneWhenUnlike

/-!
# With no last date the vote on new compute can end in two ways

## NEGATIVE

- `two_answers_for_ever_NEGATIVE`: an economy of the core with no last date has two vote equilibria. In one nothing is spent on new compute at the first date. In the other
  the whole rent of compute is, and less capital is carried to the second date. It holds for a class of economies, whenever new compute is dear enough and the workers' first
  claims are small in proportion.
- `two_answers_yearly_witness`, `town_yearly`: the givens hold for the core's yearly technology, with patience `0.96` and curvature 2 for the owner and curvature 3 for the workers.

## The economy

Four people with one vote each, so three are needed. Person 0 is the owner, who also works. Persons 1 and 2 are alike and hold a small part of the first claims. Person 3
starts with nothing. No levy, no risk, financing open. Compute earns a rent at the start and doesn't wear out. New compute is paid from its rent and from nothing else: `topUp` is zero.

## Why

New compute is dear, so the rent buys nearly none of it. But the owner pays the rent all the same, and carries less capital on. Then pay at the second date is lower. A worker with curvature
above one who eats less values an addition to pay more. So where the rent is spent, workers 1 and 2 want it spent, and where it is kept they want it kept. Every group of three has one of
them in it.

## How

1. `Town.band`, `low_level`: a band for capital that is found first, from technology, the start and the owner alone. The owner's own pay keeps capital up. It doesn't know the cost of compute, the
   first claims of the workers or their patience.
2. `Town.numbers`: then the patience below which the three workers never save, the first date included.
3. `Town.runs`: two helper economies with the same four people. In one the owner decides at the first date, in the other person 3 does. After it everybody has one vote.
   `first_none`, `first_all`, `later_all` say what each spends.
4. `Town.near` and `CoreRentPaths.two_seconds`: as compute gets dearer, capital at the second date tends to one number in the first helper and to a lower one in the second.
5. `gain_falls`: so there is a holding of first claims between the two, `ξ / u`, at which workers 1 and 2 want nothing spent in the first and all in the second.
6. `votes_of_line`: then both are outcomes with one vote each at the first date too.

## Limits

- **The workers' patience is not yearly.** It is some number above zero, and it can be far below any yearly number. In rounded numbers two outcomes also turn up at patience 0.9, with one owner and two workers. That is a guide only and is not proved.
- **Compute has to be dear.** No size is given for how dear, or for the gap between the outcomes.
- **The outcomes differ in the first vote only.** After it the workers hold no claims, and the vote goes one way. Whether a vote can go two ways again and again is **OPEN**.
- What people eat is not compared. On two dates everybody eats less where the rent is spent (`CoreTwoAnswers`).
- Voters take capital and returns as given, as everywhere in the core (`yInv`).
- Compute doesn't wear out, and everybody works.
- No levy and no risk. The split of the levy is fixed, since it says nothing.
- `Town.more` asks that more capital makes more at the first level of compute. `MktReg` alone does not say so.
-/

namespace CoreTwoAnswersForever

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopRationed
  CompleteLoopTree CompleteLoopTreeInf CompleteLoopNodeRange CompleteLoopVoteTreeHouse
  CompleteLoopVoteTree CompleteLoopVoteTreeRange CompleteLoopVoteNode CompleteLoopVoteTreeCut CompleteLoopVoteTreeBounds
  CompleteLoopVoteMarket CompleteLoopOneOutcome CompleteLoopOutcomes CrraGeneralSigma CoreOneWhenUnlike CompleteLoopLongShare CompleteLoopWitness
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par dat dat_succ dat_mono dat_add dat_mul dsum_eq crraE crraE_eq)
open CoreForgetsStart (kN_ich)

universe w

/-! ## Existence, with the slopes of the ballots kept -/

section Exist

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- **Constants that serve every tree, with a floor on compute that the start meets (PROVED).** `votes_consumption_floor` with one more fact. -/
theorem bands_low [Nonempty I] {D : VData I κ J} {lbar : ℝ} (b : VoteBase D lbar) (k : ℕ) :
    ∃ m0 M c cT ch, Bands.{w} D lbar k m0 M c cT ch ∧ cT ≤ capTot D.P := by
  have hd : 0 < 1 - D.P.δ := by linarith [b.δ_lt_one]
  have hs := pow_pos hd k
  have hs1 : (1 - D.P.δ) ^ k ≤ 1 := pow_le_one₀ hd.le (by linarith [b.δ_pos])
  have hK0 := b.reg.K0_pos
  have hD0 := b.mreg.D_pos hK0
  have hct := capTot_pos b.reg
  obtain ⟨q0, h1, h2, hq⟩ := CompleteLoopVoteTreeChain.floor_share b.mreg b.dc_nonneg b.dc_lt_one b.bc_pos
  set q := min q0 (capTot D.P / D.prod.D D.P.K0) with hqd
  have hq0 : 0 < q := lt_min h1 (div_pos hct hD0)
  have hq1 : q ≤ 1 := (min_le_left _ _).trans h2
  obtain ⟨m, M, e, h4⟩ := votes_edges b.toBase hq0 hq1 k
  have h3 := e.m_pos
  have h5 := e.le_M
  set m0 := m * (1 - D.P.δ) ^ k with hm0
  have hm : 0 < m0 := mul_pos h3 hs
  have hmK : m0 ≤ D.P.K0 := (mul_le_of_le_one_right h3.le hs1).trans h4
  have hDm := b.mreg.D_pos hm
  set c := q * D.prod.D m0 with hc
  have hc0 : 0 < c := mul_pos hq0 hDm
  have hcq : c ≤ q0 * D.prod.D m0 := mul_le_mul_of_nonneg_right (min_le_left _ _) hDm.le
  obtain ⟨hcD, hrent⟩ := hq m0 hm c hc0 hcq
  have hcT : c ≤ capTot D.P := by
    have h6 := mul_le_mul_of_nonneg_left (b.mreg.D_mono hm hmK) hq0.le
    have h7 := mul_le_mul_of_nonneg_right (min_le_right q0 (capTot D.P / D.prod.D D.P.K0)) hD0.le
    rw [div_mul_cancel₀ _ hD0.ne'] at h7
    exact h6.trans h7
  refine ⟨m0, M, c, c, max (capTot D.P) (D.prod.D M), ⟨hm, hmK, h5, hc0, le_rfl, fun j hj =>
    mul_pos hj (mul_pos (sub_pos.mpr b.wage_ok) (b.mreg.Y_pos hc0 hm)), fun Nd _ _ V hV hcl t hroot => ?_⟩, hcT⟩
  subst hV
  have h : VHypT V lbar M (max (capTot V.P) (V.prod.D M)) (fun _ => m0) :=
    hyp_of_base b t hcl hm hmK h5 hc0 hcT (le_max_left _ _) (le_max_right _ _) hcD hrent
  refine ⟨h, vote_equilibrium_on_tree h (ballot_range_from (V := V) b.toBase le_rfl le_rfl b.cap_ok b.wage_ok
    hq0 hq1 e h3 le_rfl h (fun _ _ => .inl h4) t.rows t.pr_sum hcT fun n => by rw [hcl]), fun z a hv hr n => ?_⟩
  exact node_bounds h hm hmK (fun _ => le_rfl) hc0 hcT (fun n => by rw [hcl]) b.β_lt_one t.pr_sum hroot hv hr n

/-- **What the existence proof gives for an economy without a last date.** -/
structure Run {S : Type w} [Fintype S] (W : VInf S I κ J) (lbar m0 M cT ch : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ) : Prop where
  alloc : W.Alloc cT z a
  slopes : W.Slopes cT z a
  m0_pos : 0 < m0
  cT_pos : 0 < cT
  cT_le : cT ≤ capTot W.P
  band : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M
  cap : ∀ n, cT ≤ z n 1
  full : VHypT (W.full cT) lbar M ch fun _ => m0
  box : z ∈ ZBox (W.full cT) M ch

/-- The slopes and the node laws make a vote equilibrium. -/
theorem Run.votes {S : Type w} [Fintype S] [Nonempty S] {W : VInf S I κ J} {lbar m0 M cT ch : ℝ} {z : Plan (IHist S)} {a : I → IHist S → ℝ}
    (h : Run W lbar m0 M cT ch z a) : W.VoteEq cT z a :=
  { toAlloc := h.alloc
    split_unbeaten := split_unbeaten_inf h.alloc h.slopes h.full h.box h.band
    invest_unbeaten := invest_unbeaten_inf h.alloc h.slopes h.full h.box h.band }

theorem run_exists {S : Type w} [Fintype S] [DecidableEq S] [Nonempty S] [Nonempty I] {W : VInf S I κ J} {lbar : ℝ} {k : ℕ}
    (hb : VoteBase W.toVData lbar) (h : InfOK W lbar k) (hj : ∀ j, 0 < W.ℓ j ∨ W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1) {m0 M c cT ch : ℝ}
    (B : Bands.{w} W.toVData lbar k m0 M c cT ch) (hcT : cT ≤ capTot W.P) : ∃ z a, Run W lbar m0 M cT ch z a := by
  obtain ⟨zT, aT, φ, z, a, h1, -, h4, h5, hφ, hT, hzl, hal, hA, hband, hmem, hlohi, hzB, hfull, hzbox⟩ := limit_core_from hb h hj B
  exact ⟨z, a, hA, slopes_of_limit h1 hφ hT hzl hal hA hband hmem hlohi hzB hfull hzbox, h1, h4.trans_le h5, hcT, hband,
    fun n => (hzbox n 1).1, hfull, hzB⟩

end Exist

/-! ## The economy -/

section Economy

variable {κ J : Type*} [Fintype κ] [Fintype J]

/-- Who decides at a date: everybody with one vote each, or one person alone. More than half of the votes carry a change. -/
noncomputable def voice (o : Option (Fin 4)) : VotingRulesOnMenu.VotingRule (Fin 4) where
  weights := fun _ j => match o with
    | none => 1
    | some i => if j = i then 1 else 0
  quota := 1 / 2
  weights_nonneg := fun _ _ j => by
    rcases o with _ | i
    · exact zero_le_one
    · dsimp only; split_ifs <;> norm_num

/-- **Four people.** Person 0 is the owner, who also works. Persons 1 and 2 hold the part `x` of the first claims each, and person 3 holds none. The three
have patience `b`. A unit of new compute costs `u`. There is no levy in this file, so its split says nothing, and it is fixed. Everything else is as in `D`. -/
noncomputable def dearD (D : VData (Fin 4) κ J) (b u x : ℝ) : VData (Fin 4) κ J :=
  { D with
    P := { D.P with β := ![D.P.β 0, b, b, b] }
    x0 := ![1 - 2 * x, x, x, 0]
    bc := u
    thi := D.tlo
    rule := voice none }

/-- The economy on the line of dates: no levy, no risk, financing open. `o` decides at the first date, and everybody has one vote later. -/
noncomputable def lineW (D : VData (Fin 4) κ J) (b u x : ℝ) (o : Option (Fin 4)) : VInf Unit (Fin 4) κ J :=
  { dearD D b u x with
    lam := fun _ => 0
    kap := fun _ => 1
    pr := fun _ => 1
    rl := fun n => if n.1 = 0 then voice o else voice none
    keep :=
      { nodeData_same (dearD D b u x).ℓ (dearD D b u x).tlo (dearD D b u x).thi (dearD D b u x).rule (itree Unit) (fun _ => 1) with
        quota := fun _ n => by split_ifs <;> exact le_rfl
        cont := fun _ n j => by split_ifs <;> exact continuous_const } }

/-- **The economy of the result**: everybody has one vote at every date. -/
noncomputable def ecoW (D : VData (Fin 4) κ J) (b u x : ℝ) : VInf Unit (Fin 4) κ J :=
  { dearD D b u x with lam := fun _ => 0, kap := fun _ => 1, pr := fun _ => 1 }

instance (D : VData (Fin 4) κ J) (b u x : ℝ) : (ecoW D b u x).Plain := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **The givens.** Everybody works. Compute doesn't wear out and is short at the start, and the owner wants to save there. Persons 1 and 2 are alike. -/
structure Town (D : VData (Fin 4) κ J) (e : ℝ) : Prop where
  base : VoteBase D 0
  works : ∀ j, 0 < D.ℓ j
  lasts : D.dc = 0
  rent_only : D.topUp = 0
  alike : D.σ 2 = D.σ 1 ∧ D.ℓ 2 = D.ℓ 1
  e_pos : 0 < e
  falls : Falls D.prod e
  short : capTot D.P < D.prod.D D.P.K0
  more : ∀ K K', D.P.K0 ≤ K → K < K' → D.prod.Y (capTot D.P) K < D.prod.Y (capTot D.P) K'
  wants : 1 < D.P.β 0 * (D.prod.α * D.prod.Y (capTot D.P) D.P.K0 / D.P.K0 + (1 - D.P.δ))

variable {D : VData (Fin 4) κ J} {e b u x : ℝ} {o : Option (Fin 4)}

theorem Town.dear_base (T : Town D e) (hb : 0 < b) (hb1 : b < 1) (hu : 0 < u) (hx : 0 ≤ x) (hx1 : 2 * x ≤ 1) : VoteBase (dearD D b u x) 0 :=
  { T.base with
    reg :=
      { T.base.reg with
        β_pos := fun j => by
          show 0 < (![D.P.β 0, b, b, b] : Fin 4 → ℝ) j
          fin_cases j
          · exact T.base.reg.β_pos 0
          all_goals exact hb }
    β_lt_one := fun j => by
      show (![D.P.β 0, b, b, b] : Fin 4 → ℝ) j < 1
      fin_cases j
      · exact T.base.β_lt_one 0
      all_goals exact hb1
    x0_nonneg := fun j => by
      show 0 ≤ (![1 - 2 * x, x, x, 0] : Fin 4 → ℝ) j
      fin_cases j
      · show 0 ≤ 1 - 2 * x; linarith
      · exact hx
      · exact hx
      · exact le_rfl
    able := fun j => Or.inl (T.works j)
    x0_sum := by
      show ∑ j, (![1 - 2 * x, x, x, 0] : Fin 4 → ℝ) j = 1
      rw [Fin.sum_univ_four]
      show 1 - 2 * x + x + x + 0 = 1
      ring
    bc_pos := hu
    tlo_le := le_rfl
    thi_le_one := T.base.tlo_le.trans T.base.thi_le_one
    cap_ok := by show D.tlo * 0 < _; rw [mul_zero]; exact T.base.mreg.α_pos
    quota := le_rfl
    weights_cont := fun _ => continuous_const }

theorem line_ok : InfOK (lineW D b u x o) 0 0 where
  lam_nonneg := fun _ => le_rfl
  lam_le := fun _ => le_rfl
  open_or := fun _ => Or.inr rfl
  rows := fun n => by rw [row_eq]; simp [lineW]
  pr_pos := fun _ => one_pos
  pr_root := fun _ => rfl
  pr_sum := fun _ => by simp [lineW]

/-- **Outcomes of the helper economies (PROVED).** One band and one floor on compute serve every choice of who decides first. -/
theorem Town.runs (T : Town D e) (hb : 0 < b) (hb1 : b < 1) (hu : 0 < u) (hx : 0 ≤ x) (hx1 : 2 * x ≤ 1) :
    ∃ m0 M cT ch, ∀ o, ∃ z a, Run (lineW D b u x o) 0 m0 M cT ch z a := by
  have hB := T.dear_base hb hb1 hu hx hx1
  obtain ⟨m0, M, c, cT, ch, B, hcT⟩ := bands_low.{0} hB 0
  exact ⟨m0, M, cT, ch, fun o => run_exists (W := lineW D b u x o) hB line_ok (fun j => Or.inl (T.works j)) B hcT⟩

/-! ## The numbers of an outcome, date by date -/

/-- Capital at date `t`. -/
noncomputable def capK (W : VInf Unit (Fin 4) κ J) (c : ℝ) (z : Plan (IHist Unit)) (t : ℕ) : ℝ := kN (W.full c) plain z (at' t)
/-- Compute at date `t`. -/
noncomputable def capC (W : VInf Unit (Fin 4) κ J) (c : ℝ) (z : Plan (IHist Unit)) (t : ℕ) : ℝ := CompleteLoopVoteTree.cap (W.full c) z (at' t)
/-- What is spent on new compute at date `t`. -/
noncomputable def inv (W : VInf Unit (Fin 4) κ J) (c : ℝ) (z : Plan (IHist Unit)) (t : ℕ) : ℝ := iN (W.full c) plain z (at' t)

/-- **The accounts of an outcome**, in numbers. `K` is capital, `C` compute, `I` what is spent on new compute, `R` what a claim returns, and `A j`, `c j` are what
person `j` carries out of a date and eats there. -/
structure Facts (D : VData (Fin 4) κ J) (b u x : ℝ) (K C I R : ℕ → ℝ) (A c : Fin 4 → ℕ → ℝ) : Prop where
  K_start : K 0 = D.P.K0
  C_start : C 0 = capTot D.P
  K_pos : ∀ t, 0 < K t
  C_next : ∀ t, C (t + 1) = C t + I t / u
  I_mem : ∀ t, 0 ≤ I t ∧ I t ≤ D.prod.rn (C t) (K t)
  ret : ∀ t, R t * K t = D.prod.α * D.prod.Y (C t) (K t) + (D.prod.rn (C t) (K t) - I t) + (1 - D.P.δ) * K t
  clear : ∀ t, K (t + 1) = ∑ j, A j t
  A_nonneg : ∀ j t, 0 ≤ A j t
  c_pos : ∀ j t, 0 < c j t
  eat_first : ∀ j, c j 0 = R 0 * ((dearD D b u x).x0 j * K 0) + D.ℓ j * (D.prod.ω * D.prod.Y (C 0) (K 0)) - A j 0
  eat_next : ∀ j t, c j (t + 1) = R (t + 1) * A j t + D.ℓ j * (D.prod.ω * D.prod.Y (C (t + 1)) (K (t + 1))) - A j (t + 1)
  euler_ge : ∀ j t, (dearD D b u x).P.β j * R (t + 1) * c j (t + 1) ^ (-D.σ j) ≤ c j t ^ (-D.σ j)
  euler : ∀ j t, 0 < A j t → c j t ^ (-D.σ j) = (dearD D b u x).P.β j * R (t + 1) * c j (t + 1) ^ (-D.σ j)

variable {m0 M cT ch : ℝ} {z : Plan (IHist Unit)} {a : Fin 4 → IHist Unit → ℝ}

theorem capK_succ (W : VInf Unit (Fin 4) κ J) (c : ℝ) (z : Plan (IHist Unit)) (t : ℕ) : capK W c z (t + 1) = z (at' t) 0 := by
  unfold capK; rw [← at_succ, kN_ich]

theorem capC_succ (W : VInf Unit (Fin 4) κ J) (c : ℝ) (z : Plan (IHist Unit)) (t : ℕ) : capC W c z (t + 1) = z (at' t) 1 := by
  unfold capC CompleteLoopVoteTree.cap; rw [show (W.full c).tr.par (at' (t + 1)) = some (at' t) from par_succ t]

theorem Town.facts (T : Town D e) (hb : 0 < b) (hb1 : b < 1) (hu : 0 < u) (hx : 0 ≤ x) (hx1 : 2 * x ≤ 1)
    (h : Run (lineW D b u x o) 0 m0 M cT ch z a) :
    Facts D b u x (capK (lineW D b u x o) cT z) (capC (lineW D b u x o) cT z) (inv (lineW D b u x o) cT z)
      (fun t => (lineW D b u x o).r cT z (at' t)) (fun j t => a j (at' t)) (fun j t => eat (lineW D b u x o) cT z a j t) := by
  have hB : VoteBase (lineW D b u x o).toVData 0 := T.dear_base hb hb1 hu hx hx1
  have hv := h.votes
  have hl := fun n => links_of_vote hB line_ok.lam_nonneg line_ok.lam_le hv h.m0_pos h.cT_pos h.band h.cap h.full h.box n
  have hy : ∀ j n, (lineW D b u x o).y cT z j n = D.ℓ j * (D.prod.ω * yN ((lineW D b u x o).full cT) plain z n) := fun j n => by
    show D.ℓ j * ((D.prod.ω - (1 - z n 2) * 0) * yN ((lineW D b u x o).full cT) plain z n) = _
    rw [mul_zero, sub_zero]
  have htop : ∀ n, topUpN ((lineW D b u x o).full cT) plain z n = 0 := fun n => topUpN_zero _ _ _ T.rent_only n
  exact
    { K_start := rfl
      C_start := rfl
      K_pos := fun t => (hl (at' t)).1.owned.1
      C_next := fun t => by
        have h1 := (hl (at' t)).1.capacity.2.2 (at' (t + 1)) (par_succ t)
        have h2 : ((lineW D b u x o).full cT).dc = 0 := T.lasts
        rw [h2, sub_zero, one_mul] at h1
        exact h1
      I_mem := fun t => by
        have h1 := (hl (at' t)).1.capacity
        rw [htop, add_zero] at h1
        exact ⟨h1.1, h1.2.1⟩
      ret := fun t => by
        have h1 := all_ret (hl (at' t)).1
        have h2 : (lineW D b u x o).lam (at' t) = 0 := rfl
        rw [h2, mul_zero, sub_zero] at h1
        exact h1
      clear := fun t => by rw [capK_succ]; exact hv.clear _
      A_nonneg := fun j t => (hv.limits j _).1
      c_pos := fun j t => hv.pos j _
      eat_first := fun j => by
        show _ * ain _ j (a j) (at' 0) + (lineW D b u x o).y cT z j (at' 0) - _ = _
        rw [ain_zero, hy]; rfl
      eat_next := fun j t => by
        show _ * ain _ j (a j) (at' (t + 1)) + (lineW D b u x o).y cT z j (at' (t + 1)) - _ = _
        rw [ain_succ, hy]; rfl
      euler_ge := fun j t => euler_ge hB line_ok (fun _ => rfl) hv j t
      euler := fun j t hA => euler_line hB line_ok (fun _ => rfl) hv hA }

end Economy

/-! ## Floors that know only the owner -/

/-- **Low capital cannot come from an owner who works (PROVED).** Below some level the owner's pay alone is more than what the owner would carry on and eat, if
capital at the next date were as low. The level comes from technology, the start and the owner. -/
theorem low_level {m : Mkt} (H : MktReg m) (T : TopReg m) {C0 K0 β σ l : ℝ} (hC : 0 < C0) (hK : 0 < K0) (hβ : 0 < β) (hσ : 0 < σ) (hl : 0 < l) :
    ∃ lo, 0 < lo ∧ lo ≤ K0 ∧ ∀ k, 0 < k → k ≤ lo →
      k + (β * (m.α * m.Y C0 k / k)) ^ (-σ⁻¹) * (m.top k + k) < l * (m.ω * m.Y C0 k) := by
  set q := min 1 (C0 / m.D K0) with hq
  have hD := H.D_pos hK
  have hq0 : 0 < q := lt_min one_pos (div_pos hC hD)
  set θ := q ^ m.g with hθd
  have hθ : 0 < θ := Real.rpow_pos_of_pos hq0 _
  have hθY : ∀ k, 0 < k → k ≤ K0 → θ * m.top k ≤ m.Y C0 k := fun k h1 h2 => by
    have h3 := least_output H T (C := C0) (K := k) (x := k) (m := K0) (q := q) (s := 1) h1 le_rfl h2 hq0 (min_le_left _ _) one_pos le_rfl (by
      rw [one_mul]
      have := mul_le_mul_of_nonneg_right (min_le_right 1 (C0 / m.D K0)) hD.le
      rwa [div_mul_cancel₀ _ hD.ne'] at this)
    rwa [mul_one] at h3
  have hs : 0 < β * m.α * θ := mul_pos (mul_pos hβ H.α_pos) hθ
  have hlim : Tendsto (fun y : ℝ => y⁻¹ + (β * m.α * θ * y) ^ (-σ⁻¹) * (1 + y⁻¹)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ => y⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have h2 : Tendsto (fun y : ℝ => (β * m.α * θ * y) ^ (-σ⁻¹)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (inv_pos.2 hσ)).comp (tendsto_id.const_mul_atTop hs)
    simpa using h1.add (h2.mul (h1.const_add 1))
  have h1 := T.zero.eventually ((hlim.eventually_lt_const (show 0 < l * m.ω * θ from mul_pos (mul_pos hl H.ω_pos) hθ)).and (eventually_gt_atTop 0))
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
  have hδ : 0 < δ := hδ
  refine ⟨min (δ / 2) K0, lt_min (by linarith) hK, min_le_right _ _, fun k h2 h3 => ?_⟩
  obtain ⟨h4, h5⟩ := hsub (show k ∈ Set.Ioo 0 δ from ⟨h2, by have := h3.trans (min_le_left _ _); linarith⟩)
  have hY := hθY k h2 (h3.trans (min_le_right _ _))
  set y := m.top k / k with hy
  have ey : m.top k = y * k := (div_mul_cancel₀ _ h2.ne').symm
  have hy0 : 0 < y := h5
  have h6 : (β * (m.α * m.Y C0 k / k)) ^ (-σ⁻¹) ≤ (β * m.α * θ * y) ^ (-σ⁻¹) := by
    refine Real.rpow_le_rpow_of_nonpos (mul_pos hs hy0) ?_ (by have := inv_pos.2 hσ; linarith)
    have h7 : θ * y ≤ m.Y C0 k / k := by rw [hy, ← mul_div_assoc]; exact div_le_div_of_nonneg_right hY h2.le
    have h8 := mul_le_mul_of_nonneg_left h7 (mul_pos hβ H.α_pos).le
    rw [mul_div_assoc]; linarith
  have h7 := mul_lt_mul_of_pos_right h4 (mul_pos hy0 h2)
  have e1 : (y⁻¹ + (β * m.α * θ * y) ^ (-σ⁻¹) * (1 + y⁻¹)) * (y * k) = k + (β * m.α * θ * y) ^ (-σ⁻¹) * (m.top k + k) := by
    rw [ey]; field_simp
  rw [e1] at h7
  have h8 := mul_le_mul_of_nonneg_right h6 (show 0 ≤ m.top k + k by rw [ey]; have := mul_pos hy0 h2; linarith)
  have h9 := mul_le_mul_of_nonneg_left hY (mul_pos hl H.ω_pos).le
  rw [ey] at h9
  linarith

section Bounds

variable {κ J : Type*} [Fintype κ] [Fintype J] {D : VData (Fin 4) κ J} {e b u x : ℝ} {K C I R : ℕ → ℝ} {A c : Fin 4 → ℕ → ℝ}

theorem Facts.C_ge (F : Facts D b u x K C I R A c) (hu : 0 < u) (t : ℕ) : capTot D.P ≤ C t := by
  induction t with
  | zero => exact F.C_start.ge
  | succ t ih => rw [F.C_next]; exact ih.trans (le_add_of_nonneg_right (div_nonneg (F.I_mem t).1 hu.le))

theorem Facts.C_pos (F : Facts D b u x K C I R A c) (T : Town D e) (hu : 0 < u) (t : ℕ) : 0 < C t :=
  (capTot_pos T.base.reg).trans_le (F.C_ge hu t)

/-- What everybody eats together, and what is carried on. -/
theorem Facts.together (F : Facts D b u x K C I R A c) (T : Town D e) (t : ℕ) :
    ∑ j, c j t + K (t + 1) = R t * K t + D.prod.ω * D.prod.Y (C t) (K t) := by
  have hx0 : ∑ j, (dearD D b u x).x0 j = 1 := by
    show ∑ j, (![1 - 2 * x, x, x, 0] : Fin 4 → ℝ) j = 1
    rw [Fin.sum_univ_four]
    show 1 - 2 * x + x + x + 0 = 1
    ring
  rw [F.clear t, ← sum_add_distrib]
  rcases t with _ | t
  · simp only [F.eat_first, sub_add_cancel]
    rw [sum_add_distrib, ← mul_sum, ← sum_mul, ← sum_mul, hx0, T.base.ℓ_sum]; ring
  · simp only [F.eat_next, sub_add_cancel]
    rw [sum_add_distrib, ← mul_sum, ← sum_mul, T.base.ℓ_sum, ← F.clear t]; ring

/-- What there is at a date is no more than full output and capital. -/
theorem Facts.goods_le (F : Facts D b u x K C I R A c) (T : Town D e) (hu : 0 < u) (t : ℕ) :
    R t * K t + D.prod.ω * D.prod.Y (C t) (K t) ≤ D.prod.top (K t) + (1 - D.P.δ) * K t := by
  have H := T.base.mreg
  have hC := F.C_pos T hu t
  have hK := F.K_pos t
  rw [F.ret t]
  have h1 := rn_le H hC hK
  have h2 := (F.I_mem t).1
  have h3 := mul_le_mul_of_nonneg_right H.shares (H.Y_pos hC hK).le
  have h4 := H.Y_le_top hC hK
  linarith

/-- **A band for capital that comes before everything else (PROVED).** It is found from technology, the start and the owner. It serves every cost of compute, every first
claim of the workers and every patience of theirs. -/
theorem Town.band (T : Town D e) : ∃ lo hi, 0 < lo ∧ lo ≤ D.P.K0 ∧ D.P.K0 ≤ hi ∧
    ∀ {b u x : ℝ} {K C I R : ℕ → ℝ} {A c : Fin 4 → ℕ → ℝ}, 0 < u → 0 ≤ x → 2 * x ≤ 1 → Facts D b u x K C I R A c → ∀ t, lo ≤ K t ∧ K t ≤ hi := by
  have H := T.base.mreg
  have hK0 := T.base.reg.K0_pos
  have hσ : 0 < D.σ 0 := by linarith [T.base.σ_gt_one 0]
  have hβ := T.base.reg.β_pos 0
  have hd : 0 ≤ 1 - D.P.δ := by linarith [T.base.δ_lt_one]
  obtain ⟨lo, h1, h2, h3⟩ := low_level H T.base.top (capTot_pos T.base.reg) hK0 hβ hσ (T.works 0)
  obtain ⟨hi, h4, h5⟩ : ∃ M, D.P.K0 ≤ M ∧ D.prod.top M / M < D.P.δ :=
    ((eventually_ge_atTop D.P.K0).and (T.base.top.inf.eventually_lt_const T.base.δ_pos)).exists
  have hhi := hK0.trans_le h4
  rw [div_lt_iff₀ hhi] at h5
  refine ⟨lo, hi, h1, h2, h4, fun {b u x K C I R A c} hu hx hx1 F t => ?_⟩
  have hC := F.C_pos T hu
  have hY := fun t => H.Y_pos (hC t) (F.K_pos t)
  have hR : ∀ t, D.prod.α * D.prod.Y (C t) (K t) / K t ≤ R t := fun t => by
    rw [div_le_iff₀ (F.K_pos t), F.ret t]
    have := mul_nonneg hd (F.K_pos t).le
    linarith [(F.I_mem t).2]
  have hR0 : ∀ t, 0 < R t := fun t => (div_pos (mul_pos H.α_pos (hY t)) (F.K_pos t)).trans_le (hR t)
  constructor
  · induction t with
    | zero => rw [F.K_start]; exact h2
    | succ t ih =>
      by_contra hlt
      push Not at hlt
      set k := K (t + 1) with hk
      have hk0 : 0 < k := F.K_pos _
      have g0 := h3 k hk0 hlt.le
      have hYk := H.Y_pos (capTot_pos T.base.reg) hk0
      set p := D.P.β 0 * (D.prod.α * D.prod.Y (capTot D.P) k / k) with hp
      have hp0 : 0 < p := mul_pos hβ (div_pos (mul_pos H.α_pos hYk) hk0)
      have g1 : p ≤ D.P.β 0 * R (t + 1) := mul_le_mul_of_nonneg_left (le_trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (H.Y_mono (capTot_pos T.base.reg) (F.C_ge hu _) hk0 le_rfl) H.α_pos.le) hk0.le) (hR (t + 1))) hβ.le
      have hA : A 0 t ≤ k := by rw [hk, F.clear]; exact single_le_sum (fun j _ => F.A_nonneg j t) (mem_univ 0)
      -- what the owner eats now, from what the owner eats next
      have g2 : c 0 t ≤ p ^ (-(D.σ 0)⁻¹) * c 0 (t + 1) := by
        have g3 : p * c 0 (t + 1) ^ (-D.σ 0) ≤ c 0 t ^ (-D.σ 0) :=
          (mul_le_mul_of_nonneg_right g1 (Real.rpow_pos_of_pos (F.c_pos 0 (t + 1)) _).le).trans (F.euler_ge 0 t)
        have hq := Real.rpow_pos_of_pos hp0 (-(D.σ 0)⁻¹)
        by_contra g4
        push Not at g4
        have g5 := Real.rpow_lt_rpow_of_neg (mul_pos hq (F.c_pos 0 (t + 1))) g4 (by linarith : -D.σ 0 < 0)
        rw [Real.mul_rpow hq.le (F.c_pos 0 (t + 1)).le, ← Real.rpow_mul hp0.le, show -(D.σ 0)⁻¹ * -D.σ 0 = 1 by field_simp, Real.rpow_one] at g5
        linarith
      have g3 : c 0 (t + 1) ≤ D.prod.top k + k := by
        have g4 := F.together T (t + 1)
        have g5 := F.goods_le T hu (t + 1)
        have g6 := single_le_sum (f := fun j => c j (t + 1)) (fun j _ => (F.c_pos j (t + 1)).le) (mem_univ 0)
        have g7 := F.K_pos (t + 1 + 1)
        have g8 : (1 - D.P.δ) * k ≤ k := mul_le_of_le_one_left hk0.le (by linarith [T.base.δ_pos])
        linarith
      have g4 : D.ℓ 0 * (D.prod.ω * D.prod.Y (C t) (K t)) - k ≤ c 0 t := by
        rcases t with _ | t
        · rw [F.eat_first]
          have : 0 ≤ R 0 * ((dearD D b u x).x0 0 * K 0) := mul_nonneg (hR0 0).le (mul_nonneg (show 0 ≤ 1 - 2 * x by linarith) (F.K_pos 0).le)
          linarith
        · rw [F.eat_next]
          have := mul_nonneg (hR0 (t + 1)).le (F.A_nonneg 0 t)
          linarith
      have g5 := mul_le_mul_of_nonneg_left g3 (Real.rpow_pos_of_pos hp0 (-(D.σ 0)⁻¹)).le
      have g6 : D.ℓ 0 * (D.prod.ω * D.prod.Y (capTot D.P) k) ≤ D.ℓ 0 * (D.prod.ω * D.prod.Y (C t) (K t)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (H.Y_mono (capTot_pos T.base.reg) (F.C_ge hu t) hk0 (hlt.le.trans ih)) H.ω_pos.le)
          (T.works 0).le
      linarith
  · induction t with
    | zero => rw [F.K_start]; exact h4
    | succ t ih =>
      have g1 := F.together T t
      have g2 := F.goods_le T hu t
      have g3 := H.top_mono (F.K_pos t) ih
      have g4 := mul_le_mul_of_nonneg_left ih hd
      have g5 : 0 ≤ ∑ j, c j t := sum_nonneg fun j _ => (F.c_pos j t).le
      linarith

/-- A return is no more than all there is, for each unit of capital. -/
theorem Facts.ret_le (F : Facts D b u x K C I R A c) (T : Town D e) (hu : 0 < u) {lo hi : ℝ} (hlo : 0 < lo) (hK : ∀ t, lo ≤ K t ∧ K t ≤ hi) (t : ℕ) :
    0 < R t ∧ R t * K t + D.prod.ω * D.prod.Y (C t) (K t) ≤ D.prod.top hi + hi ∧ R t ≤ (D.prod.top hi + hi) / lo := by
  have H := T.base.mreg
  have h1 := F.goods_le T hu t
  have h2 := H.top_mono (F.K_pos t) (hK t).2
  have h3 : (1 - D.P.δ) * K t ≤ hi := (mul_le_of_le_one_left (F.K_pos t).le (by linarith [T.base.δ_pos])).trans (hK t).2
  have hY := H.Y_pos (F.C_pos T hu t) (F.K_pos t)
  have h4 := mul_pos H.ω_pos hY
  have h5 : 0 < R t := by
    refine pos_of_mul_pos_left (b := K t) ?_ (F.K_pos t).le
    rw [F.ret t]
    have h6 := mul_pos H.α_pos hY
    have h7 := mul_nonneg (show 0 ≤ 1 - D.P.δ by linarith [T.base.δ_lt_one]) (F.K_pos t).le
    linarith [(F.I_mem t).2]
  refine ⟨h5, by linarith, ?_⟩
  rw [le_div_iff₀ hlo]
  have := mul_le_mul_of_nonneg_left (hK t).1 h5.le
  linarith

/-- **All bounds, before the cost of compute and the first claims are chosen (PROVED).** First comes the band for capital, from the owner alone. Then the bounds on what
the owner eats. Then the patience `b0` below which the others never save, **the first date included**. They serve every cost of compute `u`, all first claims `x`, and
whoever decides first. -/
theorem Town.numbers (T : Town D e) : ∃ lo hi fl tp b0, 0 < lo ∧ lo ≤ D.P.K0 ∧ D.P.K0 ≤ hi ∧ 0 < fl ∧ 0 < tp ∧ 0 < b0 ∧ b0 < 1 ∧
    ∀ {b u x : ℝ} {o : Option (Fin 4)} {m0 M cT ch : ℝ} {z : Plan (IHist Unit)} {a : Fin 4 → IHist Unit → ℝ}, 0 < b → b ≤ b0 → 0 < u → 0 ≤ x →
      2 * x ≤ 1 → Run (lineW D b u x o) 0 m0 M cT ch z a →
        (∀ t, lo ≤ capK (lineW D b u x o) cT z t ∧ capK (lineW D b u x o) cT z t ≤ hi) ∧
        (∀ t, fl ≤ eat (lineW D b u x o) cT z a 0 t ∧ eat (lineW D b u x o) cT z a 0 t ≤ tp) ∧ ∀ j, j ≠ 0 → ∀ t, a j (at' t) = 0 := by
  obtain ⟨lo, hi, h1, h2, h3, h4⟩ := T.band
  have H := T.base.mreg
  have hC0 := capTot_pos T.base.reg
  have hhi := h1.trans_le (h2.trans h3)
  have hY := mul_pos H.ω_pos (H.Y_pos hC0 h1)
  have hv : 0 < D.prod.top hi + hi := by linarith [(H.Y_pos hC0 hhi).trans_le (H.Y_le_top hC0 hhi)]
  set v := D.prod.top hi + hi with hvd
  -- a floor under what each of the others eats, when their patience is at most one half
  set f : Fin 4 → ℝ := fun j => D.ℓ j * (D.prod.ω * D.prod.Y (capTot D.P) lo) * (1 / 2) ^ (1 / (D.σ j - 1)) with hf
  have hf0 : ∀ j, 0 < f j := fun j => mul_pos (mul_pos (T.works j) hY) (Real.rpow_pos_of_pos (by norm_num) _)
  obtain ⟨b0, hb0, hb1, hb2⟩ : ∃ b0 : ℝ, 0 < b0 ∧ b0 ≤ 1 / 2 ∧ ∀ j, b0 * (v / lo) * f j ^ (-D.σ j) < v ^ (-D.σ j) := by
    have h5 : ∀ᶠ b : ℝ in 𝓝[>] 0, ∀ j, b * (v / lo) * f j ^ (-D.σ j) < v ^ (-D.σ j) := by
      refine eventually_all.2 fun j => nhdsWithin_le_nhds ?_
      have h6 : Continuous fun b : ℝ => b * (v / lo) * f j ^ (-D.σ j) := by fun_prop
      exact (h6.tendsto 0).eventually_lt_const (by rw [zero_mul, zero_mul]; exact Real.rpow_pos_of_pos hv _)
    obtain ⟨b0, h6, h7, h8⟩ := (h5.and (((eventually_le_nhds (show (0 : ℝ) < 1 / 2 by norm_num)).filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin)).exists
    exact ⟨b0, h8, h7, h6⟩
  have hβ0 : 0 < 1 - D.P.β 0 := by linarith [T.base.β_lt_one 0]
  refine ⟨lo, hi, D.ℓ 0 * (D.prod.ω * D.prod.Y (capTot D.P) lo) * (1 - D.P.β 0) ^ (1 / (D.σ 0 - 1)), v, b0, h1, h2, h3,
    mul_pos (mul_pos (T.works 0) hY) (Real.rpow_pos_of_pos hβ0 _), hv, hb0, by linarith, fun {b u x o m0 M cT ch z a} hb hbb hu hx hx1 h => ?_⟩
  have hbh : b ≤ 1 / 2 := hbb.trans hb1
  have hB : VoteBase (lineW D b u x o).toVData 0 := T.dear_base hb (by linarith) hu hx hx1
  have F := T.facts hb (by linarith) hu hx hx1 h
  have hK := h4 hu hx hx1 F
  have hR := F.ret_le T hu h1 hK
  have hfl : ∀ j t, D.ℓ j * (D.prod.ω * D.prod.Y (capTot D.P) lo) * (1 - (dearD D b u x).P.β j) ^ (1 / (D.σ j - 1))
      ≤ eat (lineW D b u x o) cT z a j t := fun j t => even_floor hB line_ok h.votes (fun n => by rw [at_eq n]; exact (hR _).1.le)
    (mul_pos (T.works j) hY) (fun n => by
      rw [at_eq n]
      show _ ≤ D.ℓ j * ((D.prod.ω - (1 - z (at' n.1) 2) * 0) * D.prod.Y (capC (lineW D b u x o) cT z n.1) (capK (lineW D b u x o) cT z n.1))
      rw [mul_zero, sub_zero]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (H.Y_mono hC0 (F.C_ge hu _) h1 (hK _).1) H.ω_pos.le) (T.works j).le) (at' t)
  have htp : ∀ j t, eat (lineW D b u x o) cT z a j t ≤ v := fun j t => by
    have g1 := F.together T t
    have g2 := single_le_sum (f := fun j => eat (lineW D b u x o) cT z a j t) (fun j _ => (F.c_pos j t).le) (mem_univ j)
    have g3 := F.K_pos (t + 1)
    have g4 := (hR t).2.1
    linarith
  refine ⟨hK, fun t => ⟨hfl 0 t, htp 0 t⟩, fun j hj t => ?_⟩
  by_contra hne
  have hA := lt_of_le_of_ne (F.A_nonneg j t) (Ne.symm hne)
  have hβj : (dearD D b u x).P.β j = b := by
    show (![D.P.β 0, b, b, b] : Fin 4 → ℝ) j = b
    fin_cases j
    · exact absurd rfl hj
    all_goals rfl
  have g1 := F.euler j t hA
  have hσ : 0 < D.σ j - 1 := by linarith [T.base.σ_gt_one j]
  have g2 : f j ≤ eat (lineW D b u x o) cT z a j (t + 1) := by
    refine le_trans ?_ (hfl j (t + 1))
    rw [hβj]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by norm_num) (by linarith) (by positivity)) (mul_pos (T.works j) hY).le
  have g3 := Real.rpow_le_rpow_of_nonpos (hf0 j) g2 (by linarith : -D.σ j ≤ 0)
  have g4 := Real.rpow_le_rpow_of_nonpos (F.c_pos j t) (htp j t) (by linarith : -D.σ j ≤ 0)
  have g5 : b * (lineW D b u x o).r cT z (at' (t + 1)) ≤ b0 * (v / lo) := mul_le_mul hbb (hR (t + 1)).2.2 (hR (t + 1)).1.le hb0.le
  have g6 := mul_le_mul g5 g3 (Real.rpow_pos_of_pos (F.c_pos j (t + 1)) _).le (mul_pos hb0 (div_pos hv h1)).le
  rw [hβj] at g1
  have g7 := hb2 j
  linarith

end Bounds

/-! ## Who votes for what -/

section Votes

variable {κ J : Type*} [Fintype κ] [Fintype J] {D : VData (Fin 4) κ J} {e b u x : ℝ} {o : Option (Fin 4)} {m0 M cT ch : ℝ}
  {z : Plan (IHist Unit)} {a : Fin 4 → IHist Unit → ℝ}

/-- What one more unit of compute adds to output. -/
noncomputable def adds (D : VData (Fin 4) κ J) (C K : ℝ) : ℝ := D.prod.g * (D.prod.bs K * C ^ (D.prod.g - 1))

theorem Town.adds_pos (T : Town D e) {C K : ℝ} (hC : 0 < C) (hK : 0 < K) : 0 < adds D C K :=
  mul_pos (T.base.mreg.γ_pos.trans_le T.base.mreg.γ_le_g) (mul_pos (T.base.mreg.bs_pos hK) (Real.rpow_pos_of_pos hC _))

/-- **What is spent on compute (PROVED)**: the voted part of the rent, or of what the next date asks for if that is less. -/
theorem Town.inv_eq (T : Town D e) (hb : 0 < b) (hb1 : b < 1) (hu : 0 < u) (hx : 0 ≤ x) (hx1 : 2 * x ≤ 1)
    (h : Run (lineW D b u x o) 0 m0 M cT ch z a) (t : ℕ) :
    inv (lineW D b u x o) cT z t = z (at' t) 3 * min (D.prod.rn (capC (lineW D b u x o) cT z t) (capK (lineW D b u x o) cT z t))
      (u * max 0 (D.prod.D (capK (lineW D b u x o) cT z (t + 1)) - capC (lineW D b u x o) cT z t)) := by
  have F := T.facts hb hb1 hu hx hx1 h
  have e1 : baseN ((lineW D b u x o).full cT) z (at' t) = 0 := by
    show u * max 0 (cT - (1 - D.dc) * capC (lineW D b u x o) cT z t) = 0
    rw [T.lasts, sub_zero, one_mul, max_eq_left (by linarith [h.cT_le.trans (F.C_ge hu t)]), mul_zero]
  have e2 : topN ((lineW D b u x o).full cT) plain z (at' t) = min (D.prod.rn (capC (lineW D b u x o) cT z t) (capK (lineW D b u x o) cT z t))
      (u * max 0 (D.prod.D (capK (lineW D b u x o) cT z (t + 1)) - capC (lineW D b u x o) cT z t)) := by
    unfold topN
    rw [topUpN_zero _ _ _ T.rent_only, add_zero, capK_succ]
    show min _ (u * max 0 (D.prod.D (z (at' t) 0) - (1 - D.dc) * capC (lineW D b u x o) cT z t)) = _
    rw [T.lasts, sub_zero, one_mul]; rfl
  unfold inv iN spN
  rw [ite_eq_left (inner_full _), e1, e2]; ring

/-- **What one more unit spent on compute is worth to a person (PROVED)**, date by date. -/
theorem slope_eq (j : Fin 4) (t : ℕ) : (lineW D b u x o).dInv cT plain z a (at' t) j
    = -((dearD D b u x).P.β j ^ t * eat (lineW D b u x o) cT z a j t ^ (-D.σ j) * xN ((lineW D b u x o).full cT) plain z a (at' t) j)
      + (dearD D b u x).P.β j ^ (t + 1) * eat (lineW D b u x o) cT z a j (t + 1) ^ (-D.σ j)
        * (xN ((lineW D b u x o).full cT) plain z a (at' (t + 1)) j
            * (D.prod.α * adds D (capC (lineW D b u x o) cT z (t + 1)) (capK (lineW D b u x o) cT z (t + 1))
              + (D.prod.γ * adds D (capC (lineW D b u x o) cT z (t + 1)) (capK (lineW D b u x o) cT z (t + 1)) - D.prod.uc))
          + D.ℓ j * (D.prod.ω * adds D (capC (lineW D b u x o) cT z (t + 1)) (capK (lineW D b u x o) cT z (t + 1)))) / u := by
  have m : ∀ s, mu ((lineW D b u x o).full cT) plain z a j (at' s)
      = (dearD D b u x).P.β j ^ s * eat (lineW D b u x o) cT z a j s ^ (-D.σ j) := fun s => by
    show (dearD D b u x).P.β j ^ s * 1 * _ = _
    rw [mul_one]; rfl
  unfold VInf.dInv
  rw [Fintype.sum_unique, show ich (at' t) default = at' (t + 1) from at_succ t, m, m]
  unfold mInc
  show _ + _ * (_ * ((D.prod.α - z (at' (t + 1)) 2 * 0) * _ + (D.prod.γ * _ - D.prod.uc))
    + D.ℓ j * ((D.prod.ω - (1 - z (at' (t + 1)) 2) * 0) * _)) / u = _
  rw [mul_zero, mul_zero, sub_zero, sub_zero]; rfl

theorem part_first (T : Town D e) (j : Fin 4) : xN ((lineW D b u x o).full cT) plain z a (at' 0) j = (dearD D b u x).x0 j := by
  show ain ((lineW D b u x o).house cT) j (a j) (at' 0) / D.P.K0 = _
  rw [ain_zero]; exact mul_div_cancel_right₀ _ T.base.reg.K0_pos.ne'

theorem part_next (j : Fin 4) (t : ℕ) : xN ((lineW D b u x o).full cT) plain z a (at' (t + 1)) j
    = a j (at' t) / capK (lineW D b u x o) cT z (t + 1) := by
  show ain ((lineW D b u x o).house cT) j (a j) (at' (t + 1)) / _ = _
  rw [ain_succ]; rfl

/-- **Somebody who holds no claims and saves nothing wants all of the rent spent on compute (PROVED).** -/
theorem Town.wants_all (T : Town D e) (hb : 0 < b) (hb1 : b < 1) (hu : 0 < u) (hx : 0 ≤ x) (hx1 : 2 * x ≤ 1)
    (h : Run (lineW D b u x o) 0 m0 M cT ch z a) {j : Fin 4} {t : ℕ} (h0 : xN ((lineW D b u x o).full cT) plain z a (at' t) j = 0)
    (h1 : a j (at' t) = 0) : 0 < (lineW D b u x o).dInv cT plain z a (at' t) j := by
  have F := T.facts hb hb1 hu hx hx1 h
  have hB := T.dear_base hb hb1 hu hx hx1
  rw [slope_eq, h0, part_next, h1, zero_div, mul_zero, zero_mul, neg_zero, zero_add, zero_add]
  exact div_pos (mul_pos (mul_pos (pow_pos (hB.reg.β_pos j) _) (Real.rpow_pos_of_pos (F.c_pos j _) _))
    (mul_pos (T.works j) (mul_pos T.base.mreg.ω_pos (T.adds_pos (F.C_pos T hu _) (F.K_pos _))))) hu

/-- Three people carry a change under one vote each. -/
theorem three_decide (y : Fin 4 → ℝ) : VotingPower.Decisive ((voice none).weights y) (voice none).quota {1, 2, 3} := by
  show 1 / 2 * ∑ i, (1 : ℝ) < ∑ i ∈ ({1, 2, 3} : Finset (Fin 4)), (1 : ℝ)
  simp; norm_num

/-- One person alone carries a change where that person decides. -/
theorem one_decides (i : Fin 4) (y : Fin 4 → ℝ) : VotingPower.Decisive ((voice (some i)).weights y) (voice (some i)).quota {i} := by
  show 1 / 2 * ∑ j, (if j = i then (1 : ℝ) else 0) < ∑ j ∈ ({i} : Finset (Fin 4)), (if j = i then (1 : ℝ) else 0)
  simp; norm_num

/-- **After the first date all of the rent goes to compute (PROVED)**, up to what the next date asks for. Three people hold no claims, and they carry the vote. -/
theorem Town.later_all (T : Town D e) (hb : 0 < b) (hb1 : b < 1) (hu : 0 < u) (hx : 0 ≤ x) (hx1 : 2 * x ≤ 1)
    (h : Run (lineW D b u x o) 0 m0 M cT ch z a) (hz : ∀ j, j ≠ 0 → ∀ t, a j (at' t) = 0) (t : ℕ) : z (at' (t + 1)) 3 = 1 := by
  refine h.slopes.invest_up (at' (t + 1)) {1, 2, 3} (three_decide _) fun i hi => ?_
  have hi0 : i ≠ 0 := by rintro rfl; simp at hi
  exact T.wants_all hb hb1 hu hx hx1 h (by rw [part_next, hz i hi0, zero_div]) (hz i hi0 _)

/-- Person 3, who starts with nothing, has all of the first rent spent on compute. -/
theorem Town.first_all (T : Town D e) (hb : 0 < b) (hb1 : b < 1) (hu : 0 < u) (hx : 0 ≤ x) (hx1 : 2 * x ≤ 1)
    (h : Run (lineW D b u x (some 3)) 0 m0 M cT ch z a) (hz : ∀ j, j ≠ 0 → ∀ t, a j (at' t) = 0) : z (at' 0) 3 = 1 := by
  refine h.slopes.invest_up (at' 0) {3} (one_decides 3 _) fun i hi => ?_
  rw [mem_singleton.1 hi]
  exact T.wants_all hb hb1 hu hx hx1 h (by rw [part_first T]; rfl) (hz 3 (by decide) _)

end Votes

/-! ## From an outcome to a path, and back to the vote -/

section Join

open CoreRentPaths

variable {κ J : Type*} [Fintype κ] [Fintype J] {D : VData (Fin 4) κ J} {e b u x : ℝ} {o : Option (Fin 4)} {m0 M cT ch lo hi fl tp : ℝ}
  {z : Plan (IHist Unit)} {a : Fin 4 → IHist Unit → ℝ}

/-- The rent that is paid out at date `t`. -/
noncomputable def left (W : VInf Unit (Fin 4) κ J) (c : ℝ) (z : Plan (IHist Unit)) (t : ℕ) : ℝ :=
  W.prod.rn (capC W c z t) (capK W c z t) - inv W c z t

theorem Town.nums (T : Town D e) (h1 : 0 < lo) (h2 : 0 < fl) :
    Nums D.prod (D.P.β 0) (D.σ 0) (D.ℓ 0 * D.prod.ω) (1 - D.P.δ) (capTot D.P) lo hi fl tp :=
  ⟨T.base.mreg, capTot_pos T.base.reg, T.base.reg.β_pos 0, by linarith [T.base.σ_gt_one 0], (mul_pos (T.works 0) T.base.mreg.ω_pos).le,
    by linarith [T.base.δ_lt_one], h1, h2⟩

/-- **An outcome is a path of `CoreRentPaths` (PROVED)**, when only the owner saves. From the second date on the others eat exactly their pay. At the first date they also get
what their first claims bring, which is at most the part `2 x` of all there is. All of the rent is spent from the second date on, up to what the next date asks for. Where
more compute is no use to the next date, that is less than the rent, and nothing is claimed. -/
theorem Town.near (T : Town D e) (hb : 0 < b) (hb1 : b < 1) (hu : 0 < u) (hx : 0 ≤ x) (hx1 : 2 * x ≤ 1) (h : Run (lineW D b u x o) 0 m0 M cT ch z a)
    (hlo : 0 < lo) (hK : ∀ t, lo ≤ capK (lineW D b u x o) cT z t ∧ capK (lineW D b u x o) cT z t ≤ hi)
    (he : ∀ t, fl ≤ eat (lineW D b u x o) cT z a 0 t ∧ eat (lineW D b u x o) cT z a 0 t ≤ tp) (hz : ∀ j, j ≠ 0 → ∀ t, a j (at' t) = 0) :
    Near D.prod (D.P.β 0) (D.σ 0) (D.ℓ 0 * D.prod.ω) (1 - D.P.δ) (capTot D.P) D.P.K0 lo hi fl tp (D.prod.top hi + hi) u (2 * x)
      (capK (lineW D b u x o) cT z) (eat (lineW D b u x o) cT z a 0) (left (lineW D b u x o) cT z) (capC (lineW D b u x o) cT z) := by
  have F := T.facts hb hb1 hu hx hx1 h
  have hR := F.ret_le T hu hlo hK
  have H := T.base.mreg
  have hA : ∀ t, a 0 (at' t) = capK (lineW D b u x o) cT z (t + 1) := fun t => by
    rw [F.clear t]
    exact (sum_eq_single 0 (fun j _ hj => hz j hj t) fun h => absurd (mem_univ _) h).symm
  have hY := fun t => H.Y_pos (F.C_pos T hu t) (F.K_pos t)
  have hv : 0 ≤ D.prod.top hi + hi := by
    have g1 := (hR 0).2.1
    have g2 := mul_pos (hR 0).1 (F.K_pos 0)
    have g3 := mul_pos H.ω_pos (hY 0)
    linarith
  have hr : ∀ t, (lineW D b u x o).r cT z (at' t) = ret D.prod (1 - D.P.δ) (capC (lineW D b u x o) cT z t)
      (left (lineW D b u x o) cT z t) (capK (lineW D b u x o) cT z t) := fun t => by
    have g1 := F.ret t
    have g2 := (F.K_pos t).ne'
    unfold ret
    rw [← mul_left_inj' g2, g1, add_mul, div_mul_cancel₀ _ g2]; rfl
  exact
    { start := ⟨F.K_start, F.C_start⟩
      band := hK
      eat := he
      goods := fun t => by
        have g1 := F.ret t
        have g0 : left (lineW D b u x o) cT z t = D.prod.rn (capC (lineW D b u x o) cT z t) (capK (lineW D b u x o) cT z t)
          - inv (lineW D b u x o) cT z t := rfl
        rcases t with _ | t
        · have g2 := F.eat_first 0
          have g3 : (dearD D b u x).x0 0 = 1 - 2 * x := rfl
          rw [g3, hA 0] at g2
          have g4 : capK (lineW D b u x o) cT z (0 + 1) + eat (lineW D b u x o) cT z a 0 0
              - (D.prod.α * D.prod.Y (capC (lineW D b u x o) cT z 0) (capK (lineW D b u x o) cT z 0) + left (lineW D b u x o) cT z 0
                + (1 - D.P.δ) * capK (lineW D b u x o) cT z 0
                + D.ℓ 0 * D.prod.ω * D.prod.Y (capC (lineW D b u x o) cT z 0) (capK (lineW D b u x o) cT z 0))
              = -(2 * x * ((lineW D b u x o).r cT z (at' 0) * capK (lineW D b u x o) cT z 0)) := by
            rw [g2, g0]; linear_combination g1
          have g5 := mul_pos (hR 0).1 (F.K_pos 0)
          rw [g4, abs_neg, abs_of_nonneg (mul_nonneg (by linarith) g5.le)]
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          linarith [(hR 0).2.1, mul_pos H.ω_pos (hY 0)]
        · have g2 := F.eat_next 0 t
          rw [hA t, hA (t + 1)] at g2
          have g4 : capK (lineW D b u x o) cT z (t + 1 + 1) + eat (lineW D b u x o) cT z a 0 (t + 1)
              - (D.prod.α * D.prod.Y (capC (lineW D b u x o) cT z (t + 1)) (capK (lineW D b u x o) cT z (t + 1)) + left (lineW D b u x o) cT z (t + 1)
                + (1 - D.P.δ) * capK (lineW D b u x o) cT z (t + 1)
                + D.ℓ 0 * D.prod.ω * D.prod.Y (capC (lineW D b u x o) cT z (t + 1)) (capK (lineW D b u x o) cT z (t + 1))) = 0 := by
            rw [g2, g0]; linear_combination g1
          rw [g4, abs_zero]
          exact mul_nonneg (by linarith) hv
      euler := fun t => by
        have g1 := F.euler 0 t (by rw [hA]; exact F.K_pos _)
        rw [hr] at g1
        exact g1
      paid := fun t => ⟨sub_nonneg.2 (F.I_mem t).2, sub_le_self _ (F.I_mem t).1⟩
      grows := fun t => by
        rw [F.C_next]
        have g1 := F.I_mem t
        have g2 := rn_le H (F.C_pos T hu t) (F.K_pos t)
        have g3 := H.Y_le_top (F.C_pos T hu t) (F.K_pos t)
        have g4 := H.top_mono (F.K_pos t) (hK t).2
        have g5 : D.prod.γ * D.prod.Y (capC (lineW D b u x o) cT z t) (capK (lineW D b u x o) cT z t)
            ≤ D.prod.Y (capC (lineW D b u x o) cT z t) (capK (lineW D b u x o) cT z t) :=
          mul_le_of_le_one_left (hY t).le (by linarith [H.shares, H.α_pos, H.ω_pos])
        have g6 := (F.K_pos t).le.trans (hK t).2
        exact ⟨le_add_of_nonneg_right (div_nonneg g1.1 hu.le), add_le_add_right (div_le_div_of_nonneg_right (by linarith) hu.le) _⟩
      spent := fun t ht hs => by
        obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
        unfold left
        rw [T.inv_eq hb hb1 hu hx hx1 h, T.later_all hb hb1 hu hx hx1 h hz s, one_mul]
        exact sub_eq_zero.2 (min_eq_left (hs.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hu.le))).symm }

/-- **The owner alone has nothing spent on compute at the first date (PROVED)**, once compute costs more than a level found from the givens. -/
theorem Town.first_none (T : Town D e) (hlo : 0 < lo) (hhi : 0 < hi) : ∃ U : ℝ, ∀ {b u x m0 M cT ch : ℝ} {z : Plan (IHist Unit)} {a : Fin 4 → IHist Unit → ℝ},
    0 < b → b < 1 → 0 < u → U ≤ u → 0 ≤ x → 4 * x ≤ 1 → Run (lineW D b u x (some 0)) 0 m0 M cT ch z a →
      (∀ t, lo ≤ capK (lineW D b u x (some 0)) cT z t ∧ capK (lineW D b u x (some 0)) cT z t ≤ hi) → (∀ j, j ≠ 0 → ∀ t, a j (at' t) = 0) →
        z (at' 0) 3 = 0 := by
  have H := T.base.mreg
  have hC0 := capTot_pos T.base.reg
  have hg : 0 < D.prod.g := H.γ_pos.trans_le H.γ_le_g
  set r := D.prod.α * D.prod.Y (capTot D.P) lo / hi with hr
  have hr0 : 0 < r := div_pos (mul_pos H.α_pos (H.Y_pos hC0 hlo)) hhi
  refine ⟨2 * adds D (capTot D.P) hi / r + 1, fun {b u x m0 M cT ch z a} hb hb1 hu hU hx hx1 h hK hz => ?_⟩
  have hx2 : 2 * x ≤ 1 := by linarith
  have F := T.facts hb hb1 hu hx hx2 h
  refine h.slopes.invest_down (at' 0) {0} (one_decides 0 _) fun i hi' => ?_
  obtain rfl := mem_singleton.1 hi'
  set K1 := capK (lineW D b u x (some 0)) cT z (0 + 1) with hK1
  set C1 := capC (lineW D b u x (some 0)) cT z (0 + 1) with hC1
  have hKp : 0 < K1 := F.K_pos _
  have hCp : 0 < C1 := F.C_pos T hu _
  have hA : a 0 (at' 0) = K1 := by
    rw [hK1, F.clear 0]
    exact (sum_eq_single 0 (fun j _ hj => hz j hj 0) fun h => absurd (mem_univ _) h).symm
  rw [slope_eq, part_first T, part_next, hA, ← hK1, ← hC1, div_self hKp.ne', one_mul, pow_zero, one_mul]
  have e1 : (dearD D b u x).x0 0 = 1 - 2 * x := rfl
  have e2 : (dearD D b u x).P.β 0 = D.P.β 0 := rfl
  rw [e1, e2]
  have g1 := F.euler_ge 0 0
  rw [e2] at g1
  have hu1 := Real.rpow_pos_of_pos (F.c_pos 0 (0 + 1)) (-D.σ 0)
  have hβ := T.base.reg.β_pos 0
  -- what a claim returns at the second date, from below
  have g2 : r ≤ (lineW D b u x (some 0)).r cT z (at' (0 + 1)) := by
    refine le_of_mul_le_mul_right ?_ hKp
    rw [F.ret (0 + 1)]
    have g3 : r * K1 ≤ D.prod.α * D.prod.Y (capTot D.P) lo := by
      have := mul_le_mul_of_nonneg_left (hK (0 + 1)).2 hr0.le
      rwa [hr, div_mul_cancel₀ _ hhi.ne', ← hr] at this
    have g4 := mul_le_mul_of_nonneg_left (H.Y_mono hC0 (F.C_ge hu (0 + 1)) hlo (hK (0 + 1)).1) H.α_pos.le
    have g5 := mul_nonneg (show 0 ≤ 1 - D.P.δ by linarith [T.base.δ_lt_one]) hKp.le
    linarith [(F.I_mem (0 + 1)).2]
  -- what more compute adds there, from above
  have g3 : adds D C1 K1 ≤ adds D (capTot D.P) hi := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul (H.bs_mono hKp (hK (0 + 1)).2)
      (Real.rpow_le_rpow_of_nonpos hC0 (F.C_ge hu (0 + 1)) (by linarith [H.g_lt_one])) (Real.rpow_nonneg hCp.le _) (H.bs_pos hhi).le) hg.le
  have g4 := T.adds_pos hCp hKp
  have g5 : D.prod.α * adds D C1 K1 + (D.prod.γ * adds D C1 K1 - D.prod.uc) + D.ℓ 0 * (D.prod.ω * adds D C1 K1) ≤ adds D (capTot D.P) hi := by
    have g6 : D.ℓ 0 ≤ 1 := by rw [← T.base.ℓ_sum]; exact single_le_sum (fun j _ => (T.works j).le) (mem_univ 0)
    have g7 := mul_le_mul_of_nonneg_right g6 (mul_pos H.ω_pos g4).le
    have g8 := mul_le_mul_of_nonneg_right H.shares g4.le
    linarith [H.uc_pos]
  have g6 : 2 * adds D (capTot D.P) hi < r * u := by
    have : 2 * adds D (capTot D.P) hi / r < u := by linarith
    rw [div_lt_iff₀ hr0] at this
    linarith
  set q := D.P.β 0 * eat (lineW D b u x (some 0)) cT z a 0 (0 + 1) ^ (-D.σ 0) with hq
  have hq0 : 0 < q := mul_pos hβ hu1
  have g7 : q * r ≤ eat (lineW D b u x (some 0)) cT z a 0 0 ^ (-D.σ 0) := by
    have := mul_le_mul_of_nonneg_left g2 hq0.le
    linarith
  have g8 : D.P.β 0 ^ (0 + 1) * eat (lineW D b u x (some 0)) cT z a 0 (0 + 1) ^ (-D.σ 0)
      * (D.prod.α * adds D C1 K1 + (D.prod.γ * adds D C1 K1 - D.prod.uc) + D.ℓ 0 * (D.prod.ω * adds D C1 K1)) / u < q * r / 2 := by
    rw [div_lt_iff₀ hu, zero_add, pow_one]
    have h1 := mul_le_mul_of_nonneg_left g5 hq0.le
    have h2 := mul_lt_mul_of_pos_left g6 hq0
    linarith
  have g9 := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ 1 - 2 * x by linarith) (Real.rpow_pos_of_pos (F.c_pos 0 0) (-D.σ 0)).le
  linarith

/-- Whoever decides first, the outcome keeps the accounts of the economy with one vote each at every date. If the first vote stands there too, it is an outcome of that
economy (PROVED). -/
theorem votes_of_line (h : Run (lineW D b u x o) 0 m0 M cT ch z a)
    (hup : ((lineW D b u x o).dInv cT plain z a (at' 0) 1 < 0 ∧ (lineW D b u x o).dInv cT plain z a (at' 0) 2 < 0) ∨ z (at' 0) 3 = 1)
    (hdown : (0 < (lineW D b u x o).dInv cT plain z a (at' 0) 1 ∧ 0 < (lineW D b u x o).dInv cT plain z a (at' 0) 2) ∨ z (at' 0) 3 = 0) :
    (ecoW D b u x).VoteEq cT z a := by
  have hA : (ecoW D b u x).Alloc cT z a :=
    ⟨h.alloc.limits, h.alloc.pos, h.alloc.best, h.alloc.clear, h.alloc.build, h.alloc.split_mem, h.alloc.share_mem⟩
  -- every group that carries a change has person 1 or person 2 in it
  have hG : ∀ (y : Fin 4 → ℝ) (G : Finset (Fin 4)), VotingPower.Decisive ((voice none).weights y) (voice none).quota G → 1 ∈ G ∨ 2 ∈ G :=
    fun y G hG => by
      by_contra hno
      push Not at hno
      have h1 : G ⊆ {0, 3} := fun i hi => by
        fin_cases i
        · simp
        · exact absurd hi hno.1
        · exact absurd hi hno.2
        · simp
      have h2 := card_le_card h1
      have h3 : 1 / 2 * ∑ _i : Fin 4, (1 : ℝ) < ∑ _i ∈ G, (1 : ℝ) := hG
      rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one] at h3
      have h4 : G.card ≤ 2 := h2.trans (by decide)
      simp only [card_univ, Fintype.card_fin] at h3
      norm_num at h3
      omega
  have hrl : ∀ n : IHist Unit, n.1 ≠ 0 → (lineW D b u x o).rl n = voice none := fun n hn => ite_eq_right hn
  have hS : (ecoW D b u x).Slopes cT z a :=
    { split_up := fun n _ _ _ => le_antisymm (h.alloc.split_mem n).2 (h.alloc.split_mem n).1
      split_down := fun n _ _ _ => le_antisymm (h.alloc.split_mem n).2 (h.alloc.split_mem n).1
      invest_up := fun n G hd hg => by
        by_cases hn : n.1 = 0
        · obtain rfl : n = at' 0 := by rw [at_eq n, hn]
          rcases hup with hs | hs
          · rcases hG _ G hd with hi | hi
            · exact absurd (hg 1 hi) (not_lt.2 hs.1.le)
            · exact absurd (hg 2 hi) (not_lt.2 hs.2.le)
          · exact hs
        · exact h.slopes.invest_up n G (by rw [hrl n hn]; exact hd) hg
      invest_down := fun n G hd hg => by
        by_cases hn : n.1 = 0
        · obtain rfl : n = at' 0 := by rw [at_eq n, hn]
          rcases hdown with hs | hs
          · rcases hG _ G hd with hi | hi
            · exact absurd (hg 1 hi) (not_lt.2 hs.1.le)
            · exact absurd (hg 2 hi) (not_lt.2 hs.2.le)
          · exact hs
        · exact h.slopes.invest_down n G (by rw [hrl n hn]; exact hd) hg }
  have hf : VHypT ((ecoW D b u x).full cT) 0 M ch fun _ => m0 := { h.full with }
  have hR : Run (ecoW D b u x) 0 m0 M cT ch z a := ⟨hA, hS, h.m0_pos, h.cT_pos, h.cT_le, h.band, h.cap, hf, h.box⟩
  exact hR.votes

/-- What the vote of a worker with first claims weighs: what one more unit of compute adds to pay at the next date, valued there. -/
noncomputable def gain (D : VData (Fin 4) κ J) (b C K : ℝ) : ℝ :=
  b * (D.ℓ 1 * (D.prod.ω * D.prod.Y C K)) ^ (-D.σ 1) * (D.ℓ 1 * (D.prod.ω * adds D C K))

/-- **The first vote of the two workers with claims (PROVED)**, in numbers. -/
theorem Town.first_vote (T : Town D e) (hb : 0 < b) (hb1 : b < 1) (hu : 0 < u) (hx : 0 ≤ x) (hx1 : 2 * x ≤ 1)
    (h : Run (lineW D b u x o) 0 m0 M cT ch z a) (hz : ∀ j, j ≠ 0 → ∀ t, a j (at' t) = 0) {i : Fin 4} (hi : i = 1 ∨ i = 2) :
    u * (lineW D b u x o).dInv cT plain z a (at' 0) i
      = gain D b (capC (lineW D b u x o) cT z 1) (capK (lineW D b u x o) cT z 1)
        - u * x * ((lineW D b u x o).r cT z (at' 0) * (x * D.P.K0) + D.ℓ 1 * (D.prod.ω * D.prod.Y (capTot D.P) D.P.K0)) ^ (-D.σ 1) := by
  have F := T.facts hb hb1 hu hx hx1 h
  have hi0 : i ≠ 0 := by rcases hi with rfl | rfl <;> decide
  have e1 : (dearD D b u x).x0 i = x := by rcases hi with rfl | rfl <;> rfl
  have e2 : (dearD D b u x).P.β i = b := by rcases hi with rfl | rfl <;> rfl
  have e3 : D.σ i = D.σ 1 ∧ D.ℓ i = D.ℓ 1 := by
    rcases hi with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · exact T.alike
  have g1 := F.eat_first i
  have g2 := F.eat_next i 0
  rw [hz i hi0, sub_zero, e1, e3.2, F.K_start, F.C_start] at g1
  rw [hz i hi0, hz i hi0, mul_zero, zero_add, sub_zero, e3.2] at g2
  rw [slope_eq, part_first T, part_next, hz i hi0, zero_div, zero_mul, zero_add, e1, e2, e3.1, e3.2, g1, g2, pow_zero, zero_add, pow_one, one_mul]
  unfold gain
  field_simp
  ring

/-- Where more capital is carried on, one more unit of compute is worth less to a worker (PROVED). It uses curvature above one. -/
theorem Town.gain_falls (T : Town D e) (hb : 0 < b) {k k' : ℝ} (h1 : D.P.K0 ≤ k) (h2 : k < k') :
    gain D b (capTot D.P) k' < gain D b (capTot D.P) k := by
  have H := T.base.mreg
  have hC := capTot_pos T.base.reg
  have hK := T.base.reg.K0_pos
  have hl := mul_pos (T.works 1) H.ω_pos
  have hg : 0 < D.prod.g := H.γ_pos.trans_le H.γ_le_g
  have form : ∀ {q}, D.P.K0 ≤ q → gain D b (capTot D.P) q
      = b * D.prod.g / capTot D.P * (D.ℓ 1 * (D.prod.ω * D.prod.Y (capTot D.P) q)) ^ (1 - D.σ 1) := fun {q} hq => by
    have hq0 := hK.trans_le hq
    have g1 := H.Y_binding hC hq0 (T.short.le.trans (H.D_mono hK hq))
    have g2 : adds D (capTot D.P) q = D.prod.g * D.prod.Y (capTot D.P) q / capTot D.P := by
      unfold adds; rw [g1, Real.rpow_sub_one hC.ne']; ring
    have g3 : 0 < D.ℓ 1 * (D.prod.ω * D.prod.Y (capTot D.P) q) := mul_pos (T.works 1) (mul_pos H.ω_pos (H.Y_pos hC hq0))
    unfold gain
    rw [g2, show 1 - D.σ 1 = -D.σ 1 + 1 by ring, Real.rpow_add_one g3.ne']
    ring
  rw [form h1, form (h1.trans h2.le)]
  refine mul_lt_mul_of_pos_left ?_ (div_pos (mul_pos hb hg) hC)
  exact Real.rpow_lt_rpow_of_neg (mul_pos (T.works 1) (mul_pos H.ω_pos (H.Y_pos hC (hK.trans_le h1))))
    (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (T.more _ _ h1 h2) H.ω_pos) (T.works 1)) (by linarith [T.base.σ_gt_one 1])

theorem Town.gain_cont (T : Town D e) {k : ℝ} (hk : 0 < k) :
    ContinuousAt (fun p : ℝ × ℝ => gain D b p.1 p.2) (capTot D.P, k) := by
  have H := T.base.mreg
  have hC := capTot_pos T.base.reg
  have hY : ContinuousAt (fun p : ℝ × ℝ => D.prod.Y p.1 p.2) (capTot D.P, k) :=
    H.Y_cont.continuousAt ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds (show (capTot D.P, k) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) from ⟨hC, hk⟩))
  have hbs : ContinuousAt (fun p : ℝ × ℝ => D.prod.bs p.2) (capTot D.P, k) :=
    ContinuousAt.comp (f := Prod.snd) (g := D.prod.bs) (H.bs_cont.continuousAt (isOpen_Ioi.mem_nhds hk)) continuousAt_snd
  have hc : ContinuousAt (fun p : ℝ × ℝ => p.1 ^ (D.prod.g - 1)) (capTot D.P, k) := continuousAt_fst.rpow_const (Or.inl hC.ne')
  unfold gain adds
  exact (continuousAt_const.mul ((continuousAt_const.mul (continuousAt_const.mul hY)).rpow_const
    (Or.inl (mul_pos (T.works 1) (mul_pos H.ω_pos (H.Y_pos hC hk))).ne'))).mul
      (continuousAt_const.mul (continuousAt_const.mul (continuousAt_const.mul (hbs.mul hc))))

/-- **With no last date the vote on new compute can end in two ways (PROVED, NEGATIVE).** Take the givens of `Town`. There is a patience `b0` such that for every patience
`b ≤ b0` of the three workers there is a `ξ`, and then a cost `U`, such that whenever a unit of new compute costs `u ≥ U` and two workers hold the part `ξ / u` of the first
claims each, the economy has two vote equilibria, with one vote for each person at every date:

- in the first, nothing is spent on new compute at the first date;
- in the second, the whole rent of compute is, and **less capital is carried to the second date**.

`c` is the floor on compute that `VoteEq` takes. It is the same in both outcomes and no higher than the first compute, so it forces no spending.

In both the three workers never save, and from the second date on they vote for all of the rent to go to compute, up to what the next date asks for.

The order of the choices is `b0`, then `ξ`, then `U`. `U` may depend on `ξ`, and `ξ` on `b`. `b0` is some number above zero, and it can be far below any yearly number.
No size is given for `U`, for `ξ` or for the gap in capital. What people eat is not compared. The two outcomes differ in the first vote, and later votes are the same. -/
theorem two_answers_for_ever_NEGATIVE (T : Town D e) : ∃ b0, 0 < b0 ∧ b0 < 1 ∧ ∀ b, 0 < b → b ≤ b0 → ∃ ξ > 0, ∃ U : ℝ, ∀ u, U ≤ u →
    0 < u ∧ 2 * (ξ / u) < 1 ∧ ∃ (c : ℝ) (z z' : Plan (IHist Unit)) (a a' : Fin 4 → IHist Unit → ℝ), 0 < c ∧ c ≤ capTot D.P ∧
      (ecoW D b u (ξ / u)).VoteEq c z a ∧ (ecoW D b u (ξ / u)).VoteEq c z' a' ∧
      inv (ecoW D b u (ξ / u)) c z 0 = 0 ∧ inv (ecoW D b u (ξ / u)) c z' 0 = D.prod.rn (capTot D.P) D.P.K0 ∧ 0 < D.prod.rn (capTot D.P) D.P.K0 ∧
      capK (ecoW D b u (ξ / u)) c z' 1 < capK (ecoW D b u (ξ / u)) c z 1 ∧
      (∀ t, z (at' (t + 1)) 3 = 1 ∧ z' (at' (t + 1)) 3 = 1) ∧ ∀ j, j ≠ 0 → ∀ t, a j (at' t) = 0 ∧ a' j (at' t) = 0 := by
  have H := T.base.mreg
  have hC := capTot_pos T.base.reg
  have hK0 := T.base.reg.K0_pos
  -- first the bounds, from the owner; then how impatient the others are
  obtain ⟨lo, hi, fl, tp, b0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := T.numbers
  have hhi := hK0.trans_le h3
  refine ⟨b0, h6, h7, fun b hb hbb => ?_⟩
  have hb1 := hbb.trans_lt h7
  obtain ⟨U0, hU0⟩ := T.first_none h1 hhi
  have N := T.nums (hi := hi) (tp := tp) h1 h4
  -- the two helpers, for every large cost of compute and small first claims
  have both : ∀ {u x : ℝ}, 0 < u → U0 ≤ u → 0 ≤ x → 4 * x ≤ 1 → ∃ m0 M cT ch z a z' a',
      Run (lineW D b u x (some 0)) 0 m0 M cT ch z a ∧ Run (lineW D b u x (some 3)) 0 m0 M cT ch z' a' ∧ z (at' 0) 3 = 0 ∧ z' (at' 0) 3 = 1 :=
    fun {u x} hu hU hx hx1 => by
      obtain ⟨m0, M, cT, ch, hr⟩ := T.runs hb hb1 hu hx (by linarith)
      obtain ⟨z, a, r⟩ := hr (some 0)
      obtain ⟨z', a', r'⟩ := hr (some 3)
      obtain ⟨g1, -, g3⟩ := h8 hb hbb hu hx (by linarith) r
      obtain ⟨-, -, g6⟩ := h8 hb hbb hu hx (by linarith) r'
      exact ⟨m0, M, cT, ch, z, a, z', a', r, r', hU0 hb hb1 hu hU hx hx1 r g1 g3, T.first_all hb hb1 hu hx (by linarith) r' g6⟩
  have near : ∀ {o u x m0 M cT ch} {z : Plan (IHist Unit)} {a : Fin 4 → IHist Unit → ℝ}, 0 < u → 0 ≤ x → 2 * x ≤ 1 →
      Run (lineW D b u x o) 0 m0 M cT ch z a → Near D.prod (D.P.β 0) (D.σ 0) (D.ℓ 0 * D.prod.ω) (1 - D.P.δ) (capTot D.P) D.P.K0 lo hi fl tp
        (D.prod.top hi + hi) u (2 * x) (capK (lineW D b u x o) cT z) (eat (lineW D b u x o) cT z a 0) (left (lineW D b u x o) cT z)
        (capC (lineW D b u x o) cT z) := fun hu hx hx1 r => by
    obtain ⟨g1, g2, g3⟩ := h8 hb hbb hu hx hx1 r
    exact T.near hb hb1 hu hx hx1 r h1 g1 g2 g3
  have kept : ∀ {o u x m0 M cT ch} {z : Plan (IHist Unit)} {a : Fin 4 → IHist Unit → ℝ}, 0 < u → 0 ≤ x → 2 * x ≤ 1 →
      Run (lineW D b u x o) 0 m0 M cT ch z a → z (at' 0) 3 = 0 →
        Kept D.prod (capTot D.P) D.P.K0 u (capK (lineW D b u x o) cT z 1) (left (lineW D b u x o) cT z 0) := fun hu hx hx1 r h0 => by
    show _ - _ = _
    rw [T.inv_eq hb hb1 hu hx hx1 r, h0, zero_mul, sub_zero]; rfl
  have spent : ∀ {o u x m0 M cT ch} {z : Plan (IHist Unit)} {a : Fin 4 → IHist Unit → ℝ}, 0 < u → 0 ≤ x → 2 * x ≤ 1 →
      Run (lineW D b u x o) 0 m0 M cT ch z a → z (at' 0) 3 = 1 → D.prod.rn (capTot D.P) D.P.K0 ≤ u * (D.prod.D (capK (lineW D b u x o) cT z 1) - capTot D.P) →
        inv (lineW D b u x o) cT z 0 = D.prod.rn (capTot D.P) D.P.K0 := fun hu hx hx1 r h0 hs => by
    rw [T.inv_eq hb hb1 hu hx hx1 r, h0, one_mul]
    exact min_eq_left (hs.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hu.le))
  -- the two numbers for capital at the second date
  obtain ⟨kA, kB, k1, k2, k3⟩ := two_seconds (B := D.prod.top hi + hi) N T.e_pos T.falls hK0 T.short T.wants
    (fun U η hη => by
      have hu : 0 < max U (max U0 1) := one_pos.trans_le ((le_max_right _ _).trans (le_max_right _ _))
      obtain ⟨m0, M, cT, ch, z, a, z', a', r, r', e1, e2⟩ := both (x := 0) hu ((le_max_left _ _).trans (le_max_right _ _)) le_rfl (by norm_num)
      exact ⟨_, _, _, _, _, _, le_max_left _ _, by norm_num, by simpa using hη.le, near hu le_rfl (by norm_num) r, kept hu le_rfl (by norm_num) r e1⟩)
    (fun U η hη => by
      have hu : 0 < max U (max U0 1) := one_pos.trans_le ((le_max_right _ _).trans (le_max_right _ _))
      obtain ⟨m0, M, cT, ch, z, a, z', a', r, r', e1, e2⟩ := both (x := 0) hu ((le_max_left _ _).trans (le_max_right _ _)) le_rfl (by norm_num)
      refine ⟨_, _, _, _, _, _, le_max_left _ _, by norm_num, by simpa using hη.le, near hu le_rfl (by norm_num) r', fun hs => ?_⟩
      show D.prod.rn (capTot D.P) D.P.K0 - _ = 0
      rw [spent hu le_rfl (by norm_num) r' e2 hs, sub_self])
  -- the first claims, between the two
  set y0 := D.ℓ 1 * (D.prod.ω * D.prod.Y (capTot D.P) D.P.K0) with hy0
  have hy : 0 < y0 := mul_pos (T.works 1) (mul_pos H.ω_pos (H.Y_pos hC hK0))
  have hy' := Real.rpow_pos_of_pos hy (-D.σ 1)
  have hσ : -D.σ 1 ≤ 0 := by linarith [T.base.σ_gt_one 1]
  have g1 := T.gain_falls hb k1 k2
  set GA := gain D b (capTot D.P) kA with hGA
  set GB := gain D b (capTot D.P) kB with hGB
  have hGA0 : 0 < GA := by
    have hk := hK0.trans_le (k1.trans k2.le)
    exact mul_pos (mul_pos hb (Real.rpow_pos_of_pos (mul_pos (T.works 1) (mul_pos H.ω_pos (H.Y_pos hC hk))) _))
      (mul_pos (T.works 1) (mul_pos H.ω_pos (T.adds_pos hC hk)))
  set ξ := (GA + GB) / 2 / y0 ^ (-D.σ 1) with hξ
  have hξ0 : 0 < ξ := div_pos (by linarith) hy'
  have eξ : ξ * y0 ^ (-D.σ 1) = (GA + GB) / 2 := div_mul_cancel₀ _ hy'.ne'
  have hA : GA < ξ * y0 ^ (-D.σ 1) := by rw [eξ]; linarith
  have hB : ξ * y0 ^ (-D.σ 1) < GB := by rw [eξ]; linarith
  refine ⟨ξ, hξ0, ?_⟩
  set v := D.prod.top hi + hi with hvd
  -- near the first number the workers want nothing spent, near the second they want all
  obtain ⟨p, hp1, hp2⟩ := exists_between hA
  obtain ⟨ε1, he1, f1⟩ := Metric.eventually_nhds_iff.1 ((T.gain_cont (b := b) (hK0.trans_le (k1.trans k2.le))).eventually_lt_const hp1)
  obtain ⟨ε2, he2, f2⟩ := Metric.eventually_nhds_iff.1 ((T.gain_cont (b := b) (hK0.trans_le k1)).eventually_const_lt hB)
  have hDB : capTot D.P < D.prod.D kB := T.short.trans_le (H.D_mono hK0 k1)
  obtain ⟨q, hq1, hq2⟩ := exists_between hDB
  obtain ⟨ε3, he3, f3⟩ := Metric.eventually_nhds_iff.1 ((H.D_cont.continuousAt (isOpen_Ioi.mem_nhds (hK0.trans_le k1))).eventually_const_lt hq2)
  set ε := min (min ε1 ε2) (min ε3 ((kA - kB) / 2)) with hε
  have hε0 : 0 < ε := lt_min (lt_min he1 he2) (lt_min he3 (by linarith))
  obtain ⟨U1, η, hη, f4⟩ := k3 ε hε0
  have lx : Tendsto (fun u : ℝ => ξ / u) atTop (𝓝 0) := tendsto_id.const_div_atTop ξ
  have lv : Tendsto (fun u : ℝ => v / u) atTop (𝓝 0) := tendsto_id.const_div_atTop v
  have lp : Tendsto (fun u : ℝ => ξ * (y0 + ξ / u * v) ^ (-D.σ 1)) atTop (𝓝 (ξ * y0 ^ (-D.σ 1))) := by
    have : Tendsto (fun u : ℝ => y0 + ξ / u * v) atTop (𝓝 y0) := by simpa using (lx.mul_const v).const_add y0
    exact (this.rpow_const (Or.inl hy.ne')).const_mul ξ
  have lq : Tendsto (fun u : ℝ => u * (q - capTot D.P)) atTop atTop := tendsto_id.atTop_mul_const (sub_pos.2 hq1)
  have ev := (eventually_ge_atTop (max U1 (max U0 1))).and ((lx.eventually_lt_const (show 0 < min (1 / 4) (η / 2) from lt_min (by norm_num) (by linarith))).and
    ((lv.eventually_lt_const hε0).and ((lp.eventually_const_lt hp2).and (lq.eventually_ge_atTop (D.prod.rn (capTot D.P) D.P.K0)))))
  obtain ⟨U, hU⟩ := eventually_atTop.1 ev
  refine ⟨U, fun u huU => ?_⟩
  obtain ⟨w1, w2, w3, w4, w5⟩ := hU u huU
  have hu : 0 < u := one_pos.trans_le (((le_max_right _ _).trans (le_max_right _ _)).trans w1)
  have hx : 0 ≤ ξ / u := (div_pos hξ0 hu).le
  have hx4 : ξ / u < 1 / 4 := w2.trans_le (min_le_left _ _)
  have hxη : ξ / u < η / 2 := w2.trans_le (min_le_right _ _)
  have hx2 : 2 * (ξ / u) ≤ 1 := by linarith
  obtain ⟨m0, M, cT, ch, z, a, z', a', r, r', e1, e2⟩ := both hu (((le_max_left _ _).trans (le_max_right _ _)).trans w1) hx (by linarith)
  obtain ⟨n1, -, n3⟩ := h8 hb hbb hu hx hx2 r
  obtain ⟨n4, -, n6⟩ := h8 hb hbb hu hx hx2 r'
  have F := T.facts hb hb1 hu hx hx2 r
  have F' := T.facts hb hb1 hu hx hx2 r'
  have dA := (f4 u _ _ _ _ _ ((le_max_left _ _).trans w1) (by linarith) (by linarith) (near hu hx hx2 r)).1 (kept hu hx hx2 r e1)
  have dB := (f4 u _ _ _ _ _ ((le_max_left _ _).trans w1) (by linarith) (by linarith) (near hu hx hx2 r')).2 fun hs => by
    show D.prod.rn (capTot D.P) D.P.K0 - _ = 0
    rw [spent hu hx hx2 r' e2 hs, sub_self]
  -- the first vote where nothing is spent
  have uξ : u * (ξ / u) = ξ := mul_div_cancel₀ ξ hu.ne'
  have I0 : inv (lineW D b u (ξ / u) (some 0)) cT z 0 = 0 := by rw [T.inv_eq hb hb1 hu hx hx2 r, e1, zero_mul]
  have cA : capC (lineW D b u (ξ / u) (some 0)) cT z 1 = capTot D.P := by
    have := F.C_next 0
    rwa [I0, zero_div, add_zero, F.C_start] at this
  have sA : ∀ i : Fin 4, i = 1 ∨ i = 2 → (lineW D b u (ξ / u) (some 0)).dInv cT plain z a (at' 0) i < 0 := fun i hi => by
    refine neg_of_mul_neg_right (a := u) ?_ hu.le
    rw [T.first_vote hb hb1 hu hx hx2 r n3 hi, cA, uξ, ← hy0]
    have d1 : gain D b (capTot D.P) (capK (lineW D b u (ξ / u) (some 0)) cT z 1) < p :=
      f1 (y := (capTot D.P, capK (lineW D b u (ξ / u) (some 0)) cT z 1)) (by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
        exact dA.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have d2 := (F.ret_le T hu h1 n1 0)
    rw [F.K_start] at d2
    have d3 : (lineW D b u (ξ / u) (some 0)).r cT z (at' 0) * (ξ / u * D.P.K0) ≤ ξ / u * v := by
      have d4 := mul_pos H.ω_pos (H.Y_pos (F.C_pos T hu 0) hK0)
      have d5 := mul_le_mul_of_nonneg_left (show (lineW D b u (ξ / u) (some 0)).r cT z (at' 0) * D.P.K0 ≤ v by linarith [d2.2.1]) hx
      linarith
    have d6 : 0 ≤ (lineW D b u (ξ / u) (some 0)).r cT z (at' 0) * (ξ / u * D.P.K0) := mul_nonneg d2.1.le (mul_nonneg hx hK0.le)
    have d7 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith)
      (show (lineW D b u (ξ / u) (some 0)).r cT z (at' 0) * (ξ / u * D.P.K0) + y0 ≤ y0 + ξ / u * v by linarith) hσ) hξ0.le
    linarith
  -- and where all of the rent is
  have I1 : inv (lineW D b u (ξ / u) (some 3)) cT z' 0 = D.prod.rn (capTot D.P) D.P.K0 := by
    refine spent hu hx hx2 r' e2 (w5.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right (le_of_lt ?_) _) hu.le))
    exact f3 (by rw [Real.dist_eq]; exact dB.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have sB : ∀ i : Fin 4, i = 1 ∨ i = 2 → 0 < (lineW D b u (ξ / u) (some 3)).dInv cT plain z' a' (at' 0) i := fun i hi => by
    refine pos_of_mul_pos_right (a := u) ?_ hu.le
    rw [T.first_vote hb hb1 hu hx hx2 r' n6 hi, uξ, ← hy0]
    have c1 := (near hu hx hx2 r').grows 0
    rw [F'.C_start, zero_add] at c1
    have d1 : ξ * y0 ^ (-D.σ 1) < gain D b (capC (lineW D b u (ξ / u) (some 3)) cT z' 1) (capK (lineW D b u (ξ / u) (some 3)) cT z' 1) :=
      f2 (y := (capC (lineW D b u (ξ / u) (some 3)) cT z' 1, capK (lineW D b u (ξ / u) (some 3)) cT z' 1)) (by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        refine max_lt ?_ (dB.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
        rw [abs_of_nonneg (by linarith)]
        exact lt_of_le_of_lt (by linarith) (w3.trans_le ((min_le_left _ _).trans (min_le_right _ _))))
    have d2 := (F'.ret_le T hu h1 n4 0).1
    have d6 : 0 ≤ (lineW D b u (ξ / u) (some 3)).r cT z' (at' 0) * (ξ / u * D.P.K0) := mul_nonneg d2.le (mul_nonneg hx hK0.le)
    have d7 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hy
      (show y0 ≤ (lineW D b u (ξ / u) (some 3)).r cT z' (at' 0) * (ξ / u * D.P.K0) + y0 by linarith) hσ) hξ0.le
    linarith
  refine ⟨hu, by linarith, cT, z, z', a, a', r.cT_pos, r.cT_le,
    votes_of_line r (Or.inl ⟨sA 1 (Or.inl rfl), sA 2 (Or.inr rfl)⟩) (Or.inr e1),
    votes_of_line r' (Or.inr e2) (Or.inl ⟨sB 1 (Or.inl rfl), sB 2 (Or.inr rfl)⟩), I0, I1,
    (H.rn_pos_iff hC hK0).2 T.short, ?_, fun t => ⟨T.later_all hb hb1 hu hx hx2 r n3 t, T.later_all hb hb1 hu hx hx2 r' n6 t⟩,
    fun j hj t => ⟨n3 j hj t, n6 j hj t⟩⟩
  show capK (lineW D b u (ξ / u) (some 3)) cT z' 1 < capK (lineW D b u (ξ / u) (some 0)) cT z 1
  have t1 := (abs_lt.1 dA).1
  have t2 := (abs_lt.1 dB).2
  have t3 : ε ≤ (kA - kB) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  linarith

end Join

/-! ## The givens at yearly numbers -/

section Example

/-- The core's yearly technology. The owner has patience `0.96`. The patience of the others is chosen later. -/
noncomputable def townP : CanonicalPrimitives (Fin 4) (Fin 1) (Fin 1) :=
  { fourP with β := ![24 / 25, 1 / 2, 1 / 2, 1 / 2] }

theorem townP_regular : Regular townP :=
  { fourP_regular with β_pos := fun i => by fin_cases i <;> norm_num [townP] }

/-- An owner who does one part in a hundred of the work, and three workers who share the rest. The owner has curvature 2, the workers 3. Compute doesn't wear out.
The first claims, the cost of compute and the rule are those of `dearD`. -/
noncomputable def townD : VData (Fin 4) (Fin 1) (Fin 1) where
  P := townP
  x0 := ![1, 0, 0, 0]
  σ := ![2, 3, 3, 3]
  ℓ := ![1 / 100, 33 / 100, 33 / 100, 33 / 100]
  prod := fixedL townP
  work := fun _ _ _ => 0
  dc := 0
  bc := 100
  tlo := 0
  thi := 1
  rule := voice none

theorem townP_num : townP.A = 16 ∧ townP.α = 33 / 100 ∧ townP.γ = 1 / 20 ∧ townP.δ = 2 / 25 ∧ townP.Lbar = 1 ∧ townP.K0 = 64 ∧ capTot townP = 1 / 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [townP, fourP, capTot, CompleteLoopTreeRangeWitness.scarceP, CompleteLoopCapitalRange.ordP, witY]

theorem townP_lt : townP.α + townP.γ < 1 := by rw [townP_num.2.1, townP_num.2.2.1]; norm_num

theorem townD_base : VoteBase townD 0 where
  reg := townP_regular
  mreg := fixedL_reg townP_regular townP_lt
  top := fixedL_top townP_regular townP_lt
  β_lt_one := fun j => by fin_cases j <;> norm_num [townD, townP]
  σ_gt_one := fun j => by fin_cases j <;> norm_num [townD]
  ℓ_nonneg := fun j => by fin_cases j <;> norm_num [townD]
  ℓ_sum := by norm_num [townD, Fin.sum_univ_four]
  δ_pos := by show 0 < townP.δ; rw [townP_num.2.2.2.1]; norm_num
  δ_lt_one := by show townP.δ < 1; rw [townP_num.2.2.2.1]; norm_num
  lbar_nonneg := le_rfl
  tlo_nonneg := le_rfl
  tlo_le := by norm_num [townD]
  thi_le_one := le_rfl
  cap_ok := by rw [mul_zero]; exact townP_regular.α_pos
  wage_ok := by rw [mul_zero]; exact sub_pos.2 (by linarith [townP_lt])
  x0_nonneg := fun j => by fin_cases j <;> norm_num [townD]
  x0_sum := by norm_num [townD, Fin.sum_univ_four]
  able := fun j => by fin_cases j <;> norm_num [townD]
  work_nonneg := fun _ _ _ _ _ => le_rfl
  work_sum := fun C K _ _ => by
    show ∑ _j : Fin 4, (0 : ℝ) = (1 - townP.α - townP.γ - (1 - townP.α - townP.γ)) * _
    simp
  dc_nonneg := le_rfl
  dc_lt_one := one_pos
  bc_pos := by norm_num [townD]
  quota := le_rfl
  weights_cont := fun _ => continuous_const

theorem townP_bse (K : ℝ) : bse townP K = 16 * K ^ (33 / 100 : ℝ) := by
  unfold bse FirmOptimalComputeDemand.base
  rw [townP_num.1, townP_num.2.1, townP_num.2.2.2.2.1]; simp

/-- **The givens hold at yearly numbers (PROVED, non-vacuity).** -/
theorem town_yearly : Town townD (1 - CompleteLoopJoins.theta townP) := by
  have H : MktReg (fixedL townP) := townD_base.mreg
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := townP_num
  have hC : (0 : ℝ) < 1 / 4 := by norm_num
  have h64 : (0 : ℝ) < 64 := by norm_num
  have hs : (1 / 4 : ℝ) < (fixedL townP).D 64 := by
    refine (H.rn_pos_iff hC h64).1 ?_
    have h1 := CompleteLoopVoteTreeWitness.year_start
    have h2 := h1.2.1
    rw [h1.1] at h2
    exact h2
  have hY : ∀ K, 64 ≤ K → (fixedL townP).Y (1 / 4) K = 16 * K ^ (33 / 100 : ℝ) * (1 / 4 : ℝ) ^ (1 / 20 : ℝ) := fun K hK => by
    have h1 := H.Y_binding hC (h64.trans_le hK) (hs.le.trans (H.D_mono h64 hK))
    rw [h1]
    show bse townP K * (1 / 4 : ℝ) ^ townP.γ = _
    rw [townP_bse, e3]
  have hq : (0 : ℝ) < (1 / 4 : ℝ) ^ (1 / 20 : ℝ) := Real.rpow_pos_of_pos hC _
  exact
    { base := townD_base
      works := fun j => by fin_cases j <;> norm_num [townD]
      lasts := rfl
      rent_only := rfl
      alike := ⟨rfl, rfl⟩
      e_pos := by unfold CompleteLoopJoins.theta; rw [e2, e3]; norm_num
      falls := fixedL_falls townP_regular townP_lt
      short := by
        show capTot townP < (fixedL townP).D townP.K0
        rw [e6, e7]; exact hs
      more := fun K K' h1 h2 => by
        have h1 : 64 ≤ K := e6 ▸ h1
        show (fixedL townP).Y (capTot townP) K < (fixedL townP).Y (capTot townP) K'
        rw [e7, hY K h1, hY K' (h1.trans h2.le)]
        exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (by linarith) h2 (by norm_num)) (by norm_num)) hq
      wants := by
        show 1 < townP.β 0 * (townP.α * (fixedL townP).Y (capTot townP) townP.K0 / townP.K0 + (1 - townP.δ))
        rw [e2, e4, e6, e7, hY 64 le_rfl, show townP.β 0 = 24 / 25 from rfl]
        have h1 : (2 : ℝ) ≤ (64 : ℝ) ^ (33 / 100 : ℝ) * (1 / 4 : ℝ) ^ (1 / 20 : ℝ) := by
          rw [show (64 : ℝ) = 2 ^ (6 : ℝ) by norm_num, show (1 / 4 : ℝ) = 2 ^ (-2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
          calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
            _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        linarith }

/-- **Two outcomes with the yearly technology and a yearly owner, with no last date (PROVED, non-vacuity).** The technology, the owner's patience and the curvatures are yearly. The rest is not: the workers'
patience is some number `b` above zero, which can be far below any yearly number, and the cost of compute is some number `u`, which can be far above the core's usual one. -/
theorem two_answers_yearly_witness : ∃ b ξ u : ℝ, 0 < b ∧ b < 1 ∧ 0 < ξ ∧ 0 < u ∧ 2 * (ξ / u) < 1 ∧
    ∃ (c : ℝ) (z z' : Plan (IHist Unit)) (a a' : Fin 4 → IHist Unit → ℝ), 0 < c ∧
      (ecoW townD b u (ξ / u)).VoteEq c z a ∧ (ecoW townD b u (ξ / u)).VoteEq c z' a' ∧
      inv (ecoW townD b u (ξ / u)) c z 0 = 0 ∧ 0 < inv (ecoW townD b u (ξ / u)) c z' 0 ∧
      capK (ecoW townD b u (ξ / u)) c z' 1 < capK (ecoW townD b u (ξ / u)) c z 1 := by
  obtain ⟨b, h1, h2, h3⟩ := two_answers_for_ever_NEGATIVE town_yearly
  obtain ⟨ξ, h4, U, h5⟩ := h3 b h1 le_rfl
  obtain ⟨h6, h7, c, z, z', a, a', h8, -, h9, h10, h11, h12, h13, h14, -, -⟩ := h5 U le_rfl
  exact ⟨b, ξ, U, h1, h2, h4, h6, h7, c, z, z', a, a', h8, h9, h10, h11, h12 ▸ h13, h14⟩

end Example

end CoreTwoAnswersForever

#print axioms CoreTwoAnswersForever.bands_low
#print axioms CoreTwoAnswersForever.Run
#print axioms CoreTwoAnswersForever.Run.votes
#print axioms CoreTwoAnswersForever.run_exists
#print axioms CoreTwoAnswersForever.voice
#print axioms CoreTwoAnswersForever.dearD
#print axioms CoreTwoAnswersForever.lineW
#print axioms CoreTwoAnswersForever.ecoW
#print axioms CoreTwoAnswersForever.Town
#print axioms CoreTwoAnswersForever.Town.dear_base
#print axioms CoreTwoAnswersForever.line_ok
#print axioms CoreTwoAnswersForever.Town.runs
#print axioms CoreTwoAnswersForever.capK
#print axioms CoreTwoAnswersForever.capC
#print axioms CoreTwoAnswersForever.inv
#print axioms CoreTwoAnswersForever.Facts
#print axioms CoreTwoAnswersForever.capK_succ
#print axioms CoreTwoAnswersForever.capC_succ
#print axioms CoreTwoAnswersForever.Town.facts
#print axioms CoreTwoAnswersForever.low_level
#print axioms CoreTwoAnswersForever.Facts.C_ge
#print axioms CoreTwoAnswersForever.Facts.C_pos
#print axioms CoreTwoAnswersForever.Facts.together
#print axioms CoreTwoAnswersForever.Facts.goods_le
#print axioms CoreTwoAnswersForever.Town.band
#print axioms CoreTwoAnswersForever.Facts.ret_le
#print axioms CoreTwoAnswersForever.Town.numbers
#print axioms CoreTwoAnswersForever.adds
#print axioms CoreTwoAnswersForever.Town.adds_pos
#print axioms CoreTwoAnswersForever.Town.inv_eq
#print axioms CoreTwoAnswersForever.slope_eq
#print axioms CoreTwoAnswersForever.part_first
#print axioms CoreTwoAnswersForever.part_next
#print axioms CoreTwoAnswersForever.Town.wants_all
#print axioms CoreTwoAnswersForever.three_decide
#print axioms CoreTwoAnswersForever.one_decides
#print axioms CoreTwoAnswersForever.Town.later_all
#print axioms CoreTwoAnswersForever.Town.first_all
#print axioms CoreTwoAnswersForever.left
#print axioms CoreTwoAnswersForever.Town.nums
#print axioms CoreTwoAnswersForever.Town.near
#print axioms CoreTwoAnswersForever.Town.first_none
#print axioms CoreTwoAnswersForever.votes_of_line
#print axioms CoreTwoAnswersForever.gain
#print axioms CoreTwoAnswersForever.Town.first_vote
#print axioms CoreTwoAnswersForever.Town.gain_falls
#print axioms CoreTwoAnswersForever.Town.gain_cont
#print axioms CoreTwoAnswersForever.two_answers_for_ever_NEGATIVE
#print axioms CoreTwoAnswersForever.townP
#print axioms CoreTwoAnswersForever.townP_regular
#print axioms CoreTwoAnswersForever.townD
#print axioms CoreTwoAnswersForever.townP_num
#print axioms CoreTwoAnswersForever.townP_lt
#print axioms CoreTwoAnswersForever.townD_base
#print axioms CoreTwoAnswersForever.townP_bse
#print axioms CoreTwoAnswersForever.town_yearly
#print axioms CoreTwoAnswersForever.two_answers_yearly_witness
