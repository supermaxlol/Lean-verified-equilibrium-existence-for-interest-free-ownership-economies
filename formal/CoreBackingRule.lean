/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopOutOfOrder

/-!
# A rule on what counts as good backing, revised by what it brings

Nobody borrows in the core, so nothing is pledged. **Backing** here is capital that the rule in force recognises as a
thing new claims may be issued against. Where the rule recognises nothing, nobody can add to claims.

The circle: the rule names a kind of capital, that kind is financed, it shows a loss that is taken out of output,
the rule reads the loss, and it moves to its next state (`BackRule`, `ruleAt`). A kind that was not financed shows nothing.
**The circle is closed along histories, not through people's choices**: how much a kind loses is data, and the rule reads
only that. A rule that reads how much is made, which people do choose, is in `low_standard` and in
`CoreSharpRule.sharp_rule_NEGATIVE`.

## PROVED

- `backing_loop`: with room for the levy and the loss of every kind the rule may name, the worst included, and
  nothing recognised at most `k` dates in a row, there is a vote equilibrium with no last date in a band above
  zero. `BackNode` names, at every node, the links of the core, what goes into mending, and what the next rule reads.
- `backing_iff`: with room, there is an equilibrium with capital in a band above zero **iff** the dates in a row with nothing
  recognised have one bound for all histories.
- `low_standard`: let the rule also ask for output of at least `s`. One `y0 > 0` serves every rule: for `s ≤ y0` the standard
  never binds and the loop lasts. A standard in the middle can leave no equilibrium: `CoreSharpRule`.
- `lock_out`: what a rule stops financing it never sees again. After one bad reading a kind is out for good, whatever
  it would have lost later.
- `in_turn`: a rule that names each kind in turn reads all of them again and again and never shuts. It needs room for the loss of
  the worst kind.
- `backing_witness`: yearly numbers. One bad date, and the rule keeps the kind that loses 0.5% a year for ever in place of
  the one that would lose nothing.

## NEGATIVE

- `one_strike_NEGATIVE`: a rule that strikes a kind off for good after one bad loss, when any kind can show one at any date.
  On some history all kinds are out, and there is no equilibrium with capital in a band above zero. `strike_witness` has an
  economy at yearly numbers that meets all of its conditions.

## Limits

- The kinds are one good. They differ only by what they lose. The loss is a part of all output at the date.
- The rule and how it is revised are given. They are not voted on here.
- "In a band above zero" is for one band on every history. An equilibrium in which capital falls towards zero is not ruled out.
- A gate that reads people's choices smoothly, or by chance, is **OPEN**: the core takes the gate and the chances as
  functions of the history, so its fixed point would have to carry them.

**Built on.** `CompleteLoopVoteTreeCut.vote_equilibrium_no_last_date` and `vote_equilibrium_in_band`,
`CompleteLoopWitness.links_of_vote`. Stages 1853 to 1859 have a loop of classification for one actor with given steps.
They are not used.
-/

namespace CoreBackingRule

open Finset Filter
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopTree
  CompleteLoopTreeInf CompleteLoopRepairRisk CompleteLoopRepairInfinite CompleteLoopVoteTreeHouse
  CompleteLoopVoteTree CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange CompleteLoopVoteNode
  CompleteLoopVoteTreeCut CompleteLoopVoteTreeBounds CompleteLoopNodeRange CompleteLoopRationed
  CompleteLoopVoteMarket CrraGeneralSigma
open CompleteLoopTreeRangeInfinite (ich ipar_ich)
open CompleteLoopOutOfOrder (first)
open CompleteLoopWitness (links_of_vote)

universe u

/-! ## The rule and what it reads -/

/-- **A rule on what counts as good backing.** In state `q` it names one kind of capital that new claims may
be issued against, or none. It then reads the loss of the kind that was financed, if any was, and
moves to its next state. -/
structure BackRule (Q Kd : Type*) where
  start : Q
  names : Q → Option Kd
  revise : Q → Option (Kd × ℝ) → Q

section Rule

variable {St : Type u} {Q Kd : Type*} (R : BackRule Q Kd) (loss : Kd → List St → ℝ)

/-- **What the date shows**: the kind that was financed and its loss. A kind that was not financed shows
nothing. -/
def seen (q : Q) (h : List St) : Option (Kd × ℝ) := (R.names q).map fun k => (k, loss k h)

/-- **The rule in force after a history.** -/
def ruleAt : List St → Q
  | [] => R.start
  | _ :: h => R.revise (ruleAt h) (seen R loss (ruleAt h) h)

/-- The kind that new claims may finance after a history. -/
def named (h : List St) : Option Kd := R.names (ruleAt R loss h)

/-- The part of output that goes into mending what was financed. -/
def lost (h : List St) : ℝ := ((named R loss h).map fun k => loss k h).getD 0

/-- The rule in force doesn't depend on the last shock: it is set before that shock comes. -/
theorem ruleAt_cons (s s' : St) (h : List St) : ruleAt R loss (s :: h) = ruleAt R loss (s' :: h) := rfl

end Rule

/-! ## The economy -/

section Loop

variable {St : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  {Q Kd : Type*}

/-- **The economy under the rule.** At each node the levy `dues` and the loss of the kind financed are taken
out of output. Nobody can add to claims where the rule names nothing. -/
noncomputable def underRule (R : BackRule Q Kd) (loss : Kd → List St → ℝ) (dues : List St → ℝ)
    (P : List St → St → ℝ) (D : VData I κ J) : VInf St I κ J :=
  { D with
    lam := fun n => dues (ihl n) + lost R loss (ihl n)
    kap := fun n => if (named R loss (ihl n)).isSome then 1 else 0
    pr := fun n => histProb P (ihl n) }

variable {R : BackRule Q Kd} {loss : Kd → List St → ℝ} {dues : List St → ℝ} {P : List St → St → ℝ}
  {D : VData I κ J} {lbar : ℝ} {k : ℕ}

/-- **Room.** The levy, with the loss of any kind the rule may name, stays between zero and `lbar`. -/
structure Room (R : BackRule Q Kd) (loss : Kd → List St → ℝ) (dues : List St → ℝ) (lbar : ℝ) :
    Prop where
  low : ∀ h, 0 ≤ dues h ∧ dues h ≤ lbar
  with_loss : ∀ q k, R.names q = some k → ∀ h, 0 ≤ loss k h ∧ dues h + loss k h ≤ lbar

theorem Room.lost (r : Room R loss dues lbar) (h : List St) :
    0 ≤ CoreBackingRule.lost R loss h ∧ dues h + CoreBackingRule.lost R loss h ≤ lbar := by
  unfold CoreBackingRule.lost
  rcases hk : named R loss h with _ | k
  · simpa using (r.low h).2
  · exact r.with_loss _ k hk h

theorem underRule_ok [Fintype St] (r : Room R loss dues lbar) (hP : ∀ h s, 0 < P h s)
    (hP1 : ∀ h, ∑ s, P h s = 1) (hrow : ∀ n, row (itree St) (underRule R loss dues P D).kap n ≤ k) :
    InfOK (underRule R loss dues P D) lbar k where
  lam_nonneg := fun n => add_nonneg (r.low _).1 (r.lost _).1
  lam_le := fun n => (r.lost _).2
  open_or := fun n => by
    show (if _ then (1 : ℝ) else 0) = 0 ∨ (if _ then (1 : ℝ) else 0) = 1
    split_ifs <;> simp
  rows := hrow
  pr_pos := fun n => (histProb_pos_iff (fun h s => (hP h s).le) _).2 (reach_all hP _)
  pr_root := fun h => by simp [underRule, ihl, histProb]
  pr_sum := fun n => by
    show ∑ s, histProb P (ihl (ich n s)) = histProb P (ihl n)
    simp only [ihl_ich]; exact histProb_sum hP1 _

/-- **What holds at a node under the rule.** -/
structure BackNode (R : BackRule Q Kd) (loss : Kd → List St → ℝ) (dues : List St → ℝ)
    (V : VTree (IHist St) I κ J) (z : Plan (IHist St)) (a : I → IHist St → ℝ) (n : IHist St) : Prop where
  /-- ownership, dues, rent, income, saving, capacity and goods -/
  links : NodeLinks V z a n
  /-- where nothing is recognised nobody adds to claims -/
  shut : named R loss (ihl n) = none →
    ∀ j, a j n ≤ (1 - V.P.δ) * ain (frame V fun j => crraUtility (V.σ j)) j (a j) n
  /-- goods, with what goes into mending named -/
  goods : ∑ j, eats V z a j n + z n 0 + iN V plain z n + dues (ihl n) * yN V plain z n
      + lost R loss (ihl n) * yN V plain z n + V.prod.uc * min (V.prod.D (kN V plain z n)) (cap V z n)
    = yN V plain z n + (1 - V.P.δ) * kN V plain z n
  /-- the next rule reads the loss of what was financed here, and nothing else -/
  revised : ∀ s, ruleAt R loss (s :: ihl n)
    = R.revise (ruleAt R loss (ihl n)) ((named R loss (ihl n)).map fun k => (k, loss k (ihl n)))

/-- **An equilibrium with capital in a band above zero.** -/
def Lasts [Fintype St] (W : VInf St I κ J) : Prop :=
  ∃ (m0 M cT : ℝ) (z : Plan (IHist St)) (a : I → IHist St → ℝ), 0 < m0 ∧ 0 < cT ∧ W.VoteEq cT z a ∧
    ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M

/-- **The loop under a rule that is revised by what it brings (PROVED).** There is room for the levy and the
loss of every kind the rule may name, and nothing is recognised at most `k` dates in a row. Then there
is a vote equilibrium with no last date in a band above zero, with `BackNode` at every node. -/
theorem backing_loop [Fintype St] [DecidableEq St] [Nonempty St] [Nonempty I] (b : VoteBase D lbar)
    (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1) (r : Room R loss dues lbar)
    (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hrow : ∀ n, row (itree St) (underRule R loss dues P D).kap n ≤ k) :
    ∃ (m0 M cT ch : ℝ) (z : Plan (IHist St)) (a : I → IHist St → ℝ), 0 < m0 ∧ 0 < cT ∧
      (underRule R loss dues P D).VoteEq cT z a ∧ (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
      (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧
      ∀ n, BackNode R loss dues ((underRule R loss dues P D).full cT) z a n := by
  have hok := underRule_ok (D := D) r hP hP1 hrow
  obtain ⟨m0, M, cT, ch, z, a, h1, h2, hv, h3, h4, hfull, hzB⟩ :=
    vote_equilibrium_no_last_date (W := underRule R loss dues P D) b hok hj
  refine ⟨m0, M, cT, ch, z, a, h1, h2, hv, h3, h4, fun n => ?_⟩
  have hl := (links_of_vote (W := underRule R loss dues P D) b hok.lam_nonneg hok.lam_le hv h1 h2 h3
    (fun n => (h4 n).1) hfull hzB n).1
  refine ⟨hl, fun hn j => (hv.limits j n).2 ?_, ?_, fun s => rfl⟩
  · show (if (named R loss (ihl n)).isSome then (1 : ℝ) else 0) = 0
    rw [hn]; rfl
  · have h5 := hl.goods
    have h6 : ((underRule R loss dues P D).full cT).lam n = dues (ihl n) + lost R loss (ihl n) := rfl
    rw [h6] at h5
    linear_combination h5

/-- Capital wears out along a run of dates with financing shut, whatever people do. -/
theorem wears_out [Fintype St] {W : VInf St I κ J} (b : VoteBase W.toVData lbar) {c : ℝ}
    {z : Plan (IHist St)} {a : I → IHist St → ℝ} (hA : W.Alloc c z a)
    (hk : ∀ n, W.kap n = 0 ∨ W.kap n = 1) {M : ℝ} (hM : ∀ n, z n 0 ≤ M) (n : IHist St) :
    z n 0 ≤ (1 - W.P.δ) ^ row (itree St) W.kap n * max M W.P.K0 := by
  classical
  have hd : 0 ≤ 1 - W.P.δ := by linarith [b.δ_lt_one]
  have hz : ∀ n, W.kap n = 0 → z n 0 ≤ (1 - W.P.δ)
      * ∑ j, ain (W.house c) j (a j) n := fun n h => by
    rw [hA.clear n, mul_sum]
    exact sum_le_sum fun j _ => (hA.limits j n).2 h
  have hx : ∑ j, W.x0 j * W.P.K0 = W.P.K0 := by rw [← sum_mul, b.x0_sum, one_mul]
  refine Tree.induction (itree St) (fun n => z n 0 ≤ (1 - W.P.δ) ^ row (itree St) W.kap n
    * max M W.P.K0) (fun n hn => ?_) (fun n i hn ih => ?_) n
  · rw [row_eq]
    split_ifs with h1
    · rw [pow_zero, one_mul]; exact (hM n).trans (le_max_left _ _)
    · have h2 : ∑ j, ain (W.house c) j (a j) n = W.P.K0 := by
        rw [← hx]
        refine sum_congr rfl fun j _ => ?_
        unfold ain
        split
        · rfl
        · rename_i m hm
          exact absurd ((show (itree St).par n = some m from hm).symm.trans hn) (by simp)
      have h3 : rowBefore (itree St) W.kap n = 0 := by unfold rowBefore; rw [hn]
      rw [h3, zero_add, pow_one]
      refine (hz n ((hk n).resolve_right h1)).trans ?_
      rw [h2]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) hd
  · rw [row_eq]
    split_ifs with h1
    · rw [pow_zero, one_mul]; exact (hM n).trans (le_max_left _ _)
    · have h2 : ∑ j, ain (W.house c) j (a j) n = z i 0 := by
        rw [hA.clear i]
        refine sum_congr rfl fun j _ => ?_
        unfold ain
        split
        · rename_i hm
          exact absurd (hn.symm.trans (show (itree St).par n = none from hm)) (by simp)
        · rename_i m hm
          rw [Option.some.inj (hn.symm.trans (show (itree St).par n = some m from hm))]
      have h3 : rowBefore (itree St) W.kap n = row (itree St) W.kap i := by unfold rowBefore; rw [hn]
      refine (hz n ((hk n).resolve_right h1)).trans ?_
      rw [h2, h3, pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left ih hd

/-- **Which rules let the economy last (PROVED).** There is room. Then there is an equilibrium with capital in
a band above zero exactly when, on all histories together, the dates in a row with nothing recognised have a
bound. -/
theorem backing_iff [Fintype St] [DecidableEq St] [Nonempty St] [Nonempty I] (b : VoteBase D lbar)
    (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1) (r : Room R loss dues lbar)
    (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1) :
    Lasts (underRule R loss dues P D) ↔
      ∃ k, ∀ n, row (itree St) (underRule R loss dues P D).kap n ≤ k := by
  constructor
  · rintro ⟨m0, M, cT, z, a, h1, -, hv, h3⟩
    have hd0 : 0 ≤ 1 - D.P.δ := by linarith [b.δ_lt_one]
    have hd1 : 1 - D.P.δ < 1 := by linarith [b.δ_pos]
    obtain ⟨i, hi⟩ : ∃ i : ℕ, (1 - D.P.δ) ^ i * max M D.P.K0 < m0 := by
      have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hd0 hd1).mul_const (max M D.P.K0)
      rw [zero_mul] at h
      exact (h.eventually (gt_mem_nhds h1)).exists
    refine ⟨i, fun n => ?_⟩
    by_contra hno
    push Not at hno
    have h4 := wears_out (W := underRule R loss dues P D) b hv.toAlloc (fun n => by
      show (if _ then (1 : ℝ) else 0) = 0 ∨ (if _ then (1 : ℝ) else 0) = 1
      split_ifs <;> simp) (fun n => (h3 n).2) n
    have h5 : (1 - D.P.δ) ^ row (itree St) (underRule R loss dues P D).kap n * max M D.P.K0
        ≤ (1 - D.P.δ) ^ i * max M D.P.K0 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hd0 hd1.le hno.le)
        (b.reg.K0_pos.le.trans (le_max_right _ _))
    exact absurd ((h3 n).1.trans (h4.trans h5)) (not_le.2 hi)
  · rintro ⟨k, hrow⟩
    obtain ⟨m0, M, cT, ch, z, a, h1, h2, hv, h3, -⟩ := backing_loop b hj r hP hP1 hrow
    exact ⟨m0, M, cT, z, a, h1, h2, hv, h3⟩

/-! ## Evidence about amounts: a standard that is low enough -/

/-- **The gate also asks for output**: financing is open at a node exactly when the rule names a kind and output
there is at least `s`. -/
def AlsoReads (R : BackRule Q Kd) (loss : Kd → List St → ℝ) (s : ℝ) (V : VTree (IHist St) I κ J)
    (z : Plan (IHist St)) : Prop :=
  ∀ n, V.kap n = 1 ↔ (named R loss (ihl n)).isSome ∧ s ≤ yN V plain z n

/-- **A low standard on output never binds (PROVED).** One output `y0 > 0` serves every rule, every loss, every
chance and every number of states, as long as there is room and nothing is recognised at most `k` dates in a
row. With a standard of at most `y0` the rule that also reads output has an equilibrium in a band above
zero, and it recognises the same as without the standard. -/
theorem low_standard [Fintype St] [DecidableEq St] [Nonempty St] [Nonempty I] (b : VoteBase D lbar)
    (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1) (k : ℕ) :
    ∃ y0 m0 M cT : ℝ, 0 < y0 ∧ 0 < m0 ∧ 0 < cT ∧
      ∀ (Q Kd : Type) (R : BackRule Q Kd) (loss : Kd → List St → ℝ) (dues : List St → ℝ)
        (P : List St → St → ℝ), Room R loss dues lbar → (∀ h s, 0 < P h s) →
        (∀ h, ∑ s, P h s = 1) →
        (∀ n, row (itree St) (underRule R loss dues P D).kap n ≤ k) → ∀ s ≤ y0,
        ∃ (z : Plan (IHist St)) (a : I → IHist St → ℝ), (underRule R loss dues P D).VoteEq cT z a ∧
          (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
          AlsoReads R loss s ((underRule R loss dues P D).full cT) z := by
  obtain ⟨m0, M, c, cT, ch, B⟩ := votes_consumption_floor.{u} b k
  have hm : 0 < m0 := B.1
  have hcT : 0 < cT := B.2.2.2.1.trans_le B.2.2.2.2.1
  have hC0 : 0 < min cT (capTot D.P) := lt_min hcT (capTot_pos b.reg)
  refine ⟨D.prod.Y (min cT (capTot D.P)) m0, m0, M, cT, b.mreg.Y_pos hC0 hm, hm, hcT, ?_⟩
  intro Q Kd R loss dues P r hP hP1 hrow s hs
  obtain ⟨z, a, hv, h3, h4, -⟩ := vote_equilibrium_in_band (W := underRule R loss dues P D) b
    (underRule_ok r hP hP1 hrow) hj B
  refine ⟨z, a, hv, h3, fun n => ?_⟩
  have hY : s ≤ yN ((underRule R loss dues P D).full cT) plain z n := by
    refine hs.trans (b.mreg.Y_mono hC0 ?_ hm ?_)
    · unfold cap
      split
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h4 _).1
    · unfold kN
      split
      · exact B.2.1
      · exact (h3 _).1
  show (if (named R loss (ihl n)).isSome then (1 : ℝ) else 0) = 1 ↔ _
  split_ifs with h
  · exact iff_of_true rfl ⟨h, hY⟩
  · exact iff_of_false zero_ne_one fun h' => h h'.1

end Loop

/-! ## Three rules -/

section Rules

variable {St : Type u}

/-- **One strike.** The kinds are in order of preference. The rule names the first that is still in, and
strikes it off for good when its loss passes `tol`. -/
noncomputable def oneStrike (N : ℕ) (tol : ℝ) : BackRule ℕ (Fin N) where
  start := 0
  names := fun i => if h : i < N then some ⟨i, h⟩ else none
  revise := fun i e => open Classical in
    match e with
    | none => i
    | some (_, l) => if tol < l then i + 1 else i

/-- **One strike, but never the last.** As `oneStrike`, and the last kind of `N + 1` stays in. -/
noncomputable def keepLast (N : ℕ) (tol : ℝ) : BackRule ℕ (Fin (N + 1)) where
  start := 0
  names := fun i => some ⟨min i N, by omega⟩
  revise := fun i e => open Classical in
    match e with
    | none => i
    | some (_, l) => if tol < l then i + 1 else i

/-- **Each kind in turn.** The next date names the next kind, whatever was read. -/
def eachInTurn (N : ℕ) : BackRule ℕ (Fin (N + 1)) where
  start := 0
  names := fun i => some ⟨i % (N + 1), Nat.mod_lt _ N.succ_pos⟩
  revise := fun i _ => i + 1

/-- A bad loss strikes the kind off. -/
theorem struck {N : ℕ} {tol : ℝ} {loss : Fin N → List St → ℝ} {q : ℕ} (hq : q < N) {h : List St}
    (hs : tol < loss ⟨q, hq⟩ h) :
    (oneStrike N tol).revise q (seen (oneStrike N tol) loss q h) = q + 1 := by
  have h1 : (oneStrike N tol).names q = some ⟨q, hq⟩ := dite_eq_left hq
  unfold seen
  rw [h1]
  exact ite_eq_left hs

/-- No kind comes back. -/
theorem never_back (N : ℕ) (tol : ℝ) (q : ℕ) (e : Option (Fin N × ℝ)) :
    q ≤ (oneStrike N tol).revise q e := by
  rcases e with _ | ⟨k, l⟩
  · exact le_rfl
  · show q ≤ if tol < l then q + 1 else q
    split_ifs <;> omega

theorem never_back' (N : ℕ) (tol : ℝ) (q : ℕ) (e : Option (Fin (N + 1) × ℝ)) :
    q ≤ (keepLast N tol).revise q e := by
  rcases e with _ | ⟨k, l⟩
  · exact le_rfl
  · show q ≤ if tol < l then q + 1 else q
    split_ifs <;> omega

/-- The node of a history. -/
def nodeOf : List St → IHist St
  | [] => first
  | s :: h => ich (nodeOf h) s

theorem ihl_nodeOf (h : List St) : ihl (nodeOf h) = h := by
  induction h with
  | nil => simp [nodeOf, first, ihl]
  | cons s h ih => rw [nodeOf, ihl_ich, ih]

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] {D : VData I κ J}
  {lbar : ℝ} {P : List St → St → ℝ} {dues : List St → ℝ}

/-- A rule that always names something never shuts. -/
theorem never_shut {Q Kd : Type*} {R : BackRule Q Kd} (hR : ∀ q, (R.names q).isSome)
    (loss : Kd → List St → ℝ) (n : IHist St) :
    row (itree St) (underRule R loss dues P D).kap n ≤ 0 := by
  have h : (underRule R loss dues P D).kap n = 1 := ite_eq_left (hR _)
  rw [row_eq, ite_eq_left h]

/-- **NEGATIVE: one strike and out (PROVED).** There are finitely many kinds, and whatever has happened, any kind
may show a bad loss at the next date. Then there is no equilibrium with capital in a band above zero:
on some history every kind is struck off. -/
theorem one_strike_NEGATIVE [Fintype St] [DecidableEq St] [Nonempty St] [Nonempty I] {N : ℕ} {tol : ℝ}
    {loss : Fin N → List St → ℝ} (b : VoteBase D lbar)
    (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1)
    (r : Room (oneStrike N tol) loss dues lbar)
    (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hbad : ∀ k h, ∃ s, tol < loss k (s :: h)) :
    ¬ Lasts (underRule (oneStrike N tol) loss dues P D) := by
  classical
  rw [backing_iff b hj r hP hP1]
  rintro ⟨k, hk⟩
  obtain ⟨s0⟩ := ‹Nonempty St›
  -- after `i + 1` dates of bad luck at least `i` kinds are out
  have key : ∀ i, ∃ h : List St, h ≠ [] ∧ min i N ≤ ruleAt (oneStrike N tol) loss h := by
    intro i
    induction i with
    | zero => exact ⟨[s0], by simp, by simp⟩
    | succ i ih =>
      obtain ⟨h, hne, hi⟩ := ih
      obtain ⟨s1, h, rfl⟩ := List.exists_cons_of_ne_nil hne
      by_cases hq : ruleAt (oneStrike N tol) loss (s1 :: h) < N
      · obtain ⟨s, hs⟩ := hbad ⟨_, hq⟩ h
        refine ⟨s0 :: s :: h, by simp, ?_⟩
        have h1 : ruleAt (oneStrike N tol) loss (s :: h) = ruleAt (oneStrike N tol) loss (s1 :: h) := rfl
        have h2 : ruleAt (oneStrike N tol) loss (s0 :: s :: h)
            = ruleAt (oneStrike N tol) loss (s1 :: h) + 1 := by
          show (oneStrike N tol).revise (ruleAt (oneStrike N tol) loss (s :: h))
            (seen (oneStrike N tol) loss (ruleAt (oneStrike N tol) loss (s :: h)) (s :: h)) = _
          rw [h1]
          exact struck hq hs
        rw [h2]; omega
      · exact ⟨s1 :: h, by simp, by omega⟩
  obtain ⟨h, hne, hN⟩ := key N
  rw [min_self] at hN
  -- from there on nothing is recognised
  have hout : ∀ i, N ≤ ruleAt (oneStrike N tol) loss (List.replicate i s0 ++ h) := by
    intro i
    induction i with
    | zero => exact hN
    | succ i ih =>
      exact ih.trans (never_back N tol _ _)
  have hrow : ∀ i, i ≤ row (itree St) (underRule (oneStrike N tol) loss dues P D).kap
      (nodeOf (List.replicate i s0 ++ h)) := by
    intro i
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have h1 : named (oneStrike N tol) loss (ihl (nodeOf (List.replicate (i + 1) s0 ++ h))) = none := by
        rw [ihl_nodeOf]
        exact dite_eq_right (not_lt.2 (hout (i + 1)))
      have h2 : (underRule (oneStrike N tol) loss dues P D).kap (nodeOf (List.replicate (i + 1) s0 ++ h))
          = 0 := by
        show (if _ then (1 : ℝ) else 0) = 0
        rw [h1]; rfl
      rw [row_eq, h2, ite_eq_right zero_ne_one]
      refine Nat.succ_le_succ (ih.trans (le_of_eq ?_))
      unfold rowBefore
      rw [show (itree St).par (nodeOf (List.replicate (i + 1) s0 ++ h))
        = some (nodeOf (List.replicate i s0 ++ h)) from ipar_ich _ _]
  exact absurd (hk (nodeOf (List.replicate (k + 1) s0 ++ h))) (not_le.2 (hrow (k + 1)))

/-- **What a rule does not finance it never sees again (PROVED).** Under `keepLast` with two kinds, once the first
kind has shown one loss above `tol` the rule names the second at every later date, on every history, whatever
the first kind would have lost from then on. -/
theorem lock_out {tol : ℝ} {loss : Fin 2 → List St → ℝ} {h : List St}
    (hq : ruleAt (keepLast 1 tol) loss h = 0) (hbad : tol < loss 0 h) (g : List St) (s : St) :
    named (keepLast 1 tol) loss (g ++ s :: h) = some 1 := by
  classical
  have key : 1 ≤ ruleAt (keepLast 1 tol) loss (g ++ s :: h) := by
    induction g with
    | nil =>
      show 1 ≤ (keepLast 1 tol).revise (ruleAt (keepLast 1 tol) loss h)
        (seen (keepLast 1 tol) loss (ruleAt (keepLast 1 tol) loss h) h)
      rw [hq]
      show 1 ≤ (if tol < loss 0 h then 0 + 1 else 0)
      rw [ite_eq_left hbad]
    | cons s' g ih =>
      exact ih.trans (never_back' 1 tol _ _)
  unfold named keepLast
  simp only
  congr 1
  exact Fin.ext (min_eq_right key)

/-- **Each kind in turn is read again and again (PROVED)**: after `t` dates the rule names kind `t` modulo their
number, whatever was read. -/
theorem in_turn (N : ℕ) (loss : Fin (N + 1) → List St → ℝ) (h : List St) :
    named (eachInTurn N) loss h = some ⟨h.length % (N + 1), Nat.mod_lt _ N.succ_pos⟩ := by
  have key : ruleAt (eachInTurn N) loss h = h.length := by
    induction h with
    | nil => rfl
    | cons s h ih =>
      show ruleAt (eachInTurn N) loss h + 1 = _
      rw [ih]; rfl
  unfold named; rw [key]; rfl

end Rules

/-! ## Witness -/

section Witness

open CompleteLoopVoteTight CompleteLoopAmendValue CompleteLoopVoteTreeWitness

/-- `true` is a bad first date. The first kind loses 1.5% of output after a bad first shock and nothing at any
other time. The second always loses 0.5%. -/
noncomputable def twoLosses (k : Fin 2) (h : List Bool) : ℝ :=
  if k = 0 then (if h = [true] then 3 / 200 else 0) else 1 / 200

/-- Both shocks have chance one half. -/
noncomputable def half : List Bool → Bool → ℝ := fun _ _ => 1 / 2

/-- **Witness (PROVED).** Yearly numbers: wear `0.08`, patience `0.96` and `0.94`, curvature four, a levy of 0.5% of
output. The rule strikes a kind off after a loss above 1%, and keeps the last. The economy lasts. After a
bad first date it finances the second kind for ever and loses 0.5% of output a year, although the first
would never lose anything again. With each kind in turn it lasts too. -/
theorem backing_witness :
    Lasts (underRule (keepLast 1 (1 / 100)) twoLosses (fun _ => 1 / 200) half yearF) ∧
    (∀ g : List Bool, ∀ s, lost (keepLast 1 (1 / 100)) twoLosses (g ++ [s, true]) = 1 / 200 ∧
      twoLosses 0 (g ++ [s, true]) = 0) ∧
    Lasts (underRule (eachInTurn 1) twoLosses (fun _ => 1 / 200) half yearF) := by
  classical
  have hℓ : ∀ j, 0 < yearF.ℓ j := fun _ => by norm_num [yearF, yearD]
  have hl : ∀ k h, 0 ≤ twoLosses k h ∧ (1 / 200 : ℝ) + twoLosses k h ≤ 1 / 50 := fun k h => by
    unfold twoLosses; split_ifs <;> norm_num
  have hroom : ∀ R : BackRule ℕ (Fin 2), Room R twoLosses (fun _ => 1 / 200) (1 / 50) := fun R =>
    ⟨fun _ => by norm_num, fun _ k _ h => hl k h⟩
  have h1 : ∀ h (s : Bool), 0 < half h s := fun _ _ => by norm_num [half]
  have h2 : ∀ h : List Bool, ∑ s, half h s = 1 := fun _ => by norm_num [half]
  refine ⟨(backing_iff yearF_base (fun j => .inl (hℓ j)) (hroom _) h1 h2).2
      ⟨0, never_shut (fun _ => rfl) _⟩, fun g s => ⟨?_, ?_⟩,
    (backing_iff yearF_base (fun j => .inl (hℓ j)) (hroom _) h1 h2).2 ⟨0, never_shut (fun _ => rfl) _⟩⟩
  · have h3 : ruleAt (keepLast 1 (1 / 100)) twoLosses [true] = 0 := by
      show (if (1 / 100 : ℝ) < twoLosses 0 [] then 0 + 1 else 0) = 0
      rw [ite_eq_right (by norm_num [twoLosses])]
    have h4 := lock_out (tol := 1 / 100) (loss := twoLosses) h3 (by norm_num [twoLosses]) g s
    unfold lost
    rw [h4]
    norm_num [twoLosses]
  · unfold twoLosses
    rw [ite_eq_left rfl, ite_eq_right]
    intro h
    have := congrArg List.length h
    simp at this

/-- Each kind loses 1.5% of output when the last shock was bad, and nothing otherwise. -/
noncomputable def badLuck (_ : Fin 2) : List Bool → ℝ
  | true :: _ => 3 / 200
  | _ => 0

/-- **The conditions of `one_strike_NEGATIVE` hold together (PROVED).** Yearly numbers, two kinds and a levy of 0.5% of output. A kind is
struck off after a loss above 1%. There is room for every loss, and there is no equilibrium with capital in a band
above zero. If the last kind is kept instead, there is one. -/
theorem strike_witness :
    Room (oneStrike 2 (1 / 100)) badLuck (fun _ => 1 / 200) (1 / 50) ∧
    ¬ Lasts (underRule (oneStrike 2 (1 / 100)) badLuck (fun _ => 1 / 200) half yearF) ∧
    Lasts (underRule (keepLast 1 (1 / 100)) badLuck (fun _ => 1 / 200) half yearF) := by
  classical
  have hℓ : ∀ j, 0 < yearF.ℓ j := fun _ => by norm_num [yearF, yearD]
  have hl : ∀ k h, 0 ≤ badLuck k h ∧ (1 / 200 : ℝ) + badLuck k h ≤ 1 / 50 := fun k h => by
    unfold badLuck; split <;> norm_num
  have h1 : ∀ h (s : Bool), 0 < half h s := fun _ _ => by norm_num [half]
  have h2 : ∀ h : List Bool, ∑ s, half h s = 1 := fun _ => by norm_num [half]
  have r : Room (oneStrike 2 (1 / 100)) badLuck (fun _ => 1 / 200) (1 / 50) :=
    ⟨fun _ => by norm_num, fun _ k _ h => hl k h⟩
  refine ⟨r, one_strike_NEGATIVE yearF_base (fun j => .inl (hℓ j)) r h1 h2 fun _ _ => ⟨true, ?_⟩,
    (backing_iff yearF_base (fun j => .inl (hℓ j)) ⟨fun _ => by norm_num, fun _ k _ h => hl k h⟩ h1 h2).2
      ⟨0, never_shut (fun _ => rfl) _⟩⟩
  show (1 / 100 : ℝ) < 3 / 200
  norm_num

end Witness

end CoreBackingRule

#print axioms CoreBackingRule.ruleAt_cons
#print axioms CoreBackingRule.Room.lost
#print axioms CoreBackingRule.underRule_ok
#print axioms CoreBackingRule.backing_loop
#print axioms CoreBackingRule.wears_out
#print axioms CoreBackingRule.backing_iff
#print axioms CoreBackingRule.low_standard
#print axioms CoreBackingRule.struck
#print axioms CoreBackingRule.never_back
#print axioms CoreBackingRule.never_back'
#print axioms CoreBackingRule.ihl_nodeOf
#print axioms CoreBackingRule.never_shut
#print axioms CoreBackingRule.one_strike_NEGATIVE
#print axioms CoreBackingRule.lock_out
#print axioms CoreBackingRule.in_turn
#print axioms CoreBackingRule.backing_witness
#print axioms CoreBackingRule.strike_witness
