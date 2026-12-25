/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteTreeJoin

/-!
# Own history: a true record is enough to prove a claim

What a household can see on its own path: its first claims, and at each date
on the path what it consumed, its labour, and the public return, wage and
levy rates. The claims it carried out are not in the record, since they are
the answer. Neither are the total dues, the split or the capital: the two
public levy rates, per claim and per unit of labour, are what its own dues
are made from.

## Results

- PROVED `own_history`: two economies that agree on a household's record up
  to a node give it the same claims brought in, the same claims carried out,
  the same dues and the same income at that node, whatever other households
  did. The claims carried out are recovered date by date from
  `a = ret * ain + labour * wage - consumed`, starting from the first claims.
  No equilibrium is assumed: this is the accounting of
  `CompleteLoopVoteTreeChain.owes` and `CompleteLoopVoteTreeHouse.cN` on the
  infinite tree of `CompleteLoopVoteTreeCut`.
- PROVED `own_history_witness`: the same on the economy of
  `CompleteLoopVoteTreeJoin.risk_witness`, the yearly economy with chosen
  hours, votes by claims, the tight rule and a cut with chance `1/4` after
  every history. The other household carries one more claim out of the root
  in the second allocation. That second allocation obeys the accounting; it
  is not claimed to be an equilibrium.
- NEGATIVE `own_history_drop_NEGATIVE`: leave one date's consumption out of
  the record, and two different claims brought in at the next node fit what
  remains, on the same economy.

## Limits

The record is assumed true. This shows a true record is enough to prove a
claim. It does not show that a record is true: nothing here measures output,
attests a reading, or stops a false record being written. That is the
Witness gap, not this file.

Every date on the path is needed, as the NEGATIVE shows. Income is net
income, return on claims brought in plus wages net of labour's part of the
levy; gross income is net plus dues only under positive capital
(`CompleteLoopVoteTreeChain.net_income`). No ballot, optimality or
equilibrium is used or claimed in `own_history`.
-/

namespace CompleteLoopOwnHistory

open CompleteLoopTree CompleteLoopTreeInf CompleteLoopVoteTree
  CompleteLoopVoteTreeHouse CompleteLoopVoteTreeChain CompleteLoopVoteTreeCut
  CompleteLoopVoteTreeJoin DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure
  CompleteLoopRepairRisk CompleteLoopRepairTree CompleteLoopRepairLedger CompleteLoopVoteTight
  CompleteLoopVoteTreeRange CompleteLoopVoteNode CrraGeneralSigma

variable {St I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- The public levy rate per claim brought in at a node: the voted part of
the levy that falls on claims, per unit of capital there. -/
noncomputable def qk (W : VInf St I κ J) (c : ℝ) (z : Plan (IHist St))
    (n : IHist St) : ℝ :=
  z n 2 * (W.lam n * yN (W.full c) plain z n) / kN (W.full c) plain z n

/-- The public levy rate per unit of labour at a node: the rest of the levy,
per unit of labour share. -/
noncomputable def ql (W : VInf St I κ J) (c : ℝ) (z : Plan (IHist St))
    (n : IHist St) : ℝ :=
  (1 - z n 2) * (W.lam n * yN (W.full c) plain z n)

/-- What a household owes is the levy rate per claim times the claims it
brought in, plus the levy rate per unit of labour times its labour share
(PROVED). This is `CompleteLoopVoteTreeChain.owes` with the two rates named. -/
theorem owes_eq (W : VInf St I κ J) (c : ℝ) (z : Plan (IHist St))
    (a : I → IHist St → ℝ) (j : I) (n : IHist St) :
    owes (W.full c) z a n j
      = qk W c z n * ain (W.house c) j (a j) n + ql W c z n * W.lab j n := by
  have hain : ain (frame (W.full c) fun j => crraUtility ((W.full c).σ j)) j (a j) n
      = ain (W.house c) j (a j) n := rfl
  unfold owes qk ql xN
  rw [hain]
  show _ / _ * (z n 2 * (W.lam n * _)) + W.lab j n * ((1 - z n 2) * (W.lam n * _)) = _
  ring

/-- Net income at a node: return on the claims brought in, plus wages. -/
noncomputable def income (W : VInf St I κ J) (c : ℝ) (z : Plan (IHist St))
    (a : I → IHist St → ℝ) (j : I) (n : IHist St) : ℝ :=
  W.r c z n * ain (W.house c) j (a j) n + W.lab j n * wgN (W.full c) plain z n

/-- What a household can see at one date on its path: what it consumed, its
labour, and the public return, wage and levy rates. The claims it carried
out are not here, since they are the answer. -/
@[ext]
structure OwnEntry where
  consumed : ℝ
  labour : ℝ
  ret : ℝ
  wage : ℝ
  qk : ℝ
  ql : ℝ

/-- A household's own record at a node of date `t`: its first claims and one
entry for each date on the path. -/
@[ext]
structure OwnRecord (t : ℕ) where
  start : ℝ
  entry : Fin (t + 1) → OwnEntry

/-- The ancestor of a history at an earlier date. -/
def anc (n : IHist St) (t : ℕ) (ht : t ≤ n.1) : IHist St :=
  ⟨t, fun i => n.2 ⟨i.1, lt_of_lt_of_le i.2 ht⟩⟩

theorem anc_self (n : IHist St) (ht : n.1 ≤ n.1) : anc n n.1 ht = n := by
  obtain ⟨t, v⟩ := n
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext i
  exact congrArg v (Fin.ext rfl)

theorem anc_zero (n : IHist St) (ht : 0 ≤ n.1) :
    anc n 0 ht = ⟨0, Fin.elim0⟩ := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext i
  exact i.elim0

theorem ipar_anc_succ (n : IHist St) (t : ℕ) (ht : t + 1 ≤ n.1)
    (ht' : t ≤ n.1) : ipar (anc n (t + 1) ht) = some (anc n t ht') := by
  unfold anc ipar
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  rfl

/-- The entry a household sees at one node. -/
noncomputable def ownEntry (W : VInf St I κ J) (c : ℝ) (z : Plan (IHist St))
    (a : I → IHist St → ℝ) (j : I) (m : IHist St) : OwnEntry where
  consumed := cN (W.house c) (W.r c z) (W.y c z) j (a j) m
  labour := W.lab j m
  ret := W.r c z m
  wage := wgN (W.full c) plain z m
  qk := qk W c z m
  ql := ql W c z m

/-- A household's own record at a node. -/
noncomputable def ownRecord (W : VInf St I κ J) (c : ℝ) (z : Plan (IHist St))
    (a : I → IHist St → ℝ) (j : I) (n : IHist St) : OwnRecord n.1 where
  start := W.x0 j * W.P.K0
  entry := fun s => ownEntry W c z a j (anc n s.1 (Nat.lt_succ_iff.1 s.2))

theorem ain_root (W : VInf St I κ J) (c : ℝ) (j : I) (b : IHist St → ℝ)
    (h : Fin 0 → St) :
    ain (W.house c) j b ⟨0, h⟩ = W.x0 j * W.P.K0 := by
  show (match ipar (⟨0, h⟩ : IHist St) with
    | none => W.x0 j * W.P.K0
    | some m => b m) = W.x0 j * W.P.K0
  simp [ipar]

theorem ain_anc_succ (W : VInf St I κ J) (c : ℝ) (j : I) (b : IHist St → ℝ)
    (n : IHist St) (t : ℕ) (ht : t + 1 ≤ n.1) (ht' : t ≤ n.1) :
    ain (W.house c) j b (anc n (t + 1) ht) = b (anc n t ht') := by
  show (match ipar (anc n (t + 1) ht) with
    | none => W.x0 j * W.P.K0
    | some m => b m) = b (anc n t ht')
  rw [ipar_anc_succ n t ht ht']

/-- Consumption is return on claims brought in, plus labour times the wage,
less the claims carried out (PROVED). -/
theorem consumed_eq (W : VInf St I κ J) (c : ℝ) (z : Plan (IHist St))
    (a : I → IHist St → ℝ) (j : I) (m : IHist St) :
    (ownEntry W c z a j m).consumed
      = (ownEntry W c z a j m).ret * ain (W.house c) j (a j) m
        + (ownEntry W c z a j m).labour * (ownEntry W c z a j m).wage
        - a j m := by
  show cN (W.house c) (W.r c z) (W.y c z) j (a j) m
      = W.r c z m * ain (W.house c) j (a j) m + W.lab j m * wgN (W.full c) plain z m
        - a j m
  unfold cN
  rfl

/-- **Own history (PROVED).** Two economies that agree on a household's own
record up to a node give it the same claims brought in, the same claims
carried out, the same dues and the same income at that node, whatever other
households did. The claims carried out are recovered date by date along the
path from the first claims and each date's consumption, return, labour and
wage. -/
theorem own_history {W W' : VInf St I κ J} {c c' : ℝ}
    {z z' : Plan (IHist St)} {a a' : I → IHist St → ℝ} (j : I) (n : IHist St)
    (h : ownRecord W c z a j n = ownRecord W' c' z' a' j n) :
    ain (W.house c) j (a j) n = ain (W'.house c') j (a' j) n ∧
    a j n = a' j n ∧
    owes (W.full c) z a n j = owes (W'.full c') z' a' n j ∧
    income W c z a j n = income W' c' z' a' j n := by
  have hstart : W.x0 j * W.P.K0 = W'.x0 j * W'.P.K0 :=
    congrArg OwnRecord.start h
  have hentry : ∀ t (ht : t ≤ n.1),
      ownEntry W c z a j (anc n t ht) = ownEntry W' c' z' a' j (anc n t ht) :=
    fun t ht => congrArg (fun R => R.entry ⟨t, Nat.lt_succ_of_le ht⟩) h
  have key : ∀ t (ht : t ≤ n.1),
      ain (W.house c) j (a j) (anc n t ht)
          = ain (W'.house c') j (a' j) (anc n t ht)
        ∧ a j (anc n t ht) = a' j (anc n t ht) := by
    intro t
    induction t with
    | zero =>
      intro ht
      have hain : ain (W.house c) j (a j) (anc n 0 ht)
          = ain (W'.house c') j (a' j) (anc n 0 ht) := by
        rw [anc_zero n ht, ain_root, ain_root]
        exact hstart
      refine ⟨hain, ?_⟩
      have he := hentry 0 ht
      have hc := congrArg OwnEntry.consumed he
      have hl := congrArg OwnEntry.labour he
      have hr := congrArg OwnEntry.ret he
      have hw := congrArg OwnEntry.wage he
      rw [consumed_eq, consumed_eq, hain, hl, hr, hw] at hc
      linarith
    | succ t ih =>
      intro ht
      have ht' : t ≤ n.1 := Nat.le_of_succ_le ht
      obtain ⟨-, ha_t⟩ := ih ht'
      have hain : ain (W.house c) j (a j) (anc n (t + 1) ht)
          = ain (W'.house c') j (a' j) (anc n (t + 1) ht) := by
        rw [ain_anc_succ W c j (a j) n t ht ht',
          ain_anc_succ W' c' j (a' j) n t ht ht']
        exact ha_t
      refine ⟨hain, ?_⟩
      have he := hentry (t + 1) ht
      have hc := congrArg OwnEntry.consumed he
      have hl := congrArg OwnEntry.labour he
      have hr := congrArg OwnEntry.ret he
      have hw := congrArg OwnEntry.wage he
      rw [consumed_eq, consumed_eq, hain, hl, hr, hw] at hc
      linarith
  obtain ⟨hain, ha⟩ := key n.1 le_rfl
  rw [anc_self n le_rfl] at hain ha
  have he := hentry n.1 le_rfl
  rw [anc_self n le_rfl] at he
  have hl := congrArg OwnEntry.labour he
  have hr := congrArg OwnEntry.ret he
  have hw := congrArg OwnEntry.wage he
  have hqk := congrArg OwnEntry.qk he
  have hql := congrArg OwnEntry.ql he
  refine ⟨hain, ha, ?_, ?_⟩
  · rw [owes_eq, owes_eq, hain]
    show qk W c z n * ain (W'.house c') j (a' j) n + ql W c z n * W.lab j n
        = qk W' c' z' n * ain (W'.house c') j (a' j) n + ql W' c' z' n * W'.lab j n
    rw [show qk W c z n = qk W' c' z' n from hqk,
      show ql W c z n = ql W' c' z' n from hql,
      show W.lab j n = W'.lab j n from hl]
  · unfold income
    show W.r c z n * ain (W.house c) j (a j) n + W.lab j n * wgN (W.full c) plain z n
        = W'.r c' z' n * ain (W'.house c') j (a' j) n
          + W'.lab j n * wgN (W'.full c') plain z' n
    rw [hain, show W.r c z n = W'.r c' z' n from hr,
      show W.lab j n = W'.lab j n from hl,
      show wgN (W.full c) plain z n = wgN (W'.full c') plain z' n from hw]

section Witness

open CompleteLoopTreeRangeWitness CompleteLoopRepairInfinite
  CompleteLoopVoteTreeHours

/-- **Witness on the core economy (PROVED).** On the economy of
`risk_witness`, the yearly economy with chosen hours, votes by claims, the
tight rule and a cut with chance `1/4` after every history, household `0`'s
record at the node after a first cut is the same in the equilibrium and in
the allocation where household `1` carries one more claim out of the root.
So household `0` brings in, carries out, owes and earns the same at that
node in both, whatever household `1` did. The second allocation obeys the
accounting; it is not claimed to be an equilibrium. -/
theorem own_history_witness :
    ∃ (m0 cT : ℝ) (z : Plan (IHist Bool))
      (a a' : Fin 2 → IHist Bool → ℝ),
      0 < m0 ∧ 0 < cT ∧
      Complete shock canonicalInstitutionalState
        (tightRule canonicalInstitutionalState) cutP
        (hoursD yearG ![1, 0] (1 / 5) 100 0 1
          VotingRulesOnMenu.majorityRule) (1 / 10000) cT z a ∧
      a' 1 ⟨0, Fin.elim0⟩ = a 1 ⟨0, Fin.elim0⟩ + 1 ∧
      ownRecord (onTree shock canonicalInstitutionalState
          (tightRule canonicalInstitutionalState) cutP
          (hoursD yearG ![1, 0] (1 / 5) 100 0 1
            VotingRulesOnMenu.majorityRule) (1 / 10000)) cT z a 0
          ⟨1, fun _ => true⟩
        = ownRecord (onTree shock canonicalInstitutionalState
          (tightRule canonicalInstitutionalState) cutP
          (hoursD yearG ![1, 0] (1 / 5) 100 0 1
            VotingRulesOnMenu.majorityRule) (1 / 10000)) cT z a' 0
          ⟨1, fun _ => true⟩ ∧
      ain ((onTree shock canonicalInstitutionalState
          (tightRule canonicalInstitutionalState) cutP
          (hoursD yearG ![1, 0] (1 / 5) 100 0 1
            VotingRulesOnMenu.majorityRule) (1 / 10000)).house cT) 0 (a 0)
          ⟨1, fun _ => true⟩
        = ain ((onTree shock canonicalInstitutionalState
          (tightRule canonicalInstitutionalState) cutP
          (hoursD yearG ![1, 0] (1 / 5) 100 0 1
            VotingRulesOnMenu.majorityRule) (1 / 10000)).house cT) 0 (a' 0)
          ⟨1, fun _ => true⟩ ∧
      a 0 ⟨1, fun _ => true⟩ = a' 0 ⟨1, fun _ => true⟩ ∧
      owes ((onTree shock canonicalInstitutionalState
          (tightRule canonicalInstitutionalState) cutP
          (hoursD yearG ![1, 0] (1 / 5) 100 0 1
            VotingRulesOnMenu.majorityRule) (1 / 10000)).full cT) z a
          ⟨1, fun _ => true⟩ 0
        = owes ((onTree shock canonicalInstitutionalState
          (tightRule canonicalInstitutionalState) cutP
          (hoursD yearG ![1, 0] (1 / 5) 100 0 1
            VotingRulesOnMenu.majorityRule) (1 / 10000)).full cT) z a'
          ⟨1, fun _ => true⟩ 0 ∧
      income (onTree shock canonicalInstitutionalState
          (tightRule canonicalInstitutionalState) cutP
          (hoursD yearG ![1, 0] (1 / 5) 100 0 1
            VotingRulesOnMenu.majorityRule) (1 / 10000)) cT z a 0
          ⟨1, fun _ => true⟩
        = income (onTree shock canonicalInstitutionalState
          (tightRule canonicalInstitutionalState) cutP
          (hoursD yearG ![1, 0] (1 / 5) 100 0 1
            VotingRulesOnMenu.majorityRule) (1 / 10000)) cT z a' 0
          ⟨1, fun _ => true⟩ ∧
      ¬ FinancingOpen (stateAt shock canonicalInstitutionalState
        (tightRule canonicalInstitutionalState) [true]) := by
  obtain ⟨m0, -, cT, -, z, a, h1, h2, hc, -, -, -, hcut⟩ := CompleteLoopVoteTreeJoin.risk_witness
  set W := onTree shock canonicalInstitutionalState
    (tightRule canonicalInstitutionalState) cutP
    (hoursD yearG ![1, 0] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule)
    (1 / 10000) with hW
  set a' : Fin 2 → IHist Bool → ℝ := fun i m =>
    if i = 1 ∧ m = ⟨0, Fin.elim0⟩ then a i m + 1 else a i m with ha'
  have ha'0 : a' 0 = a 0 := by
    funext m
    simp [ha']
  have hrec : ownRecord W cT z a 0 ⟨1, fun _ => true⟩
      = ownRecord W cT z a' 0 ⟨1, fun _ => true⟩ := by
    apply OwnRecord.ext
    · rfl
    · funext s
      apply OwnEntry.ext
      · show cN (W.house cT) (W.r cT z) (W.y cT z) 0 (a 0) _
            = cN (W.house cT) (W.r cT z) (W.y cT z) 0 (a' 0) _
        rw [ha'0]
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
  obtain ⟨hain, ha, howes, hinc⟩ := own_history 0 ⟨1, fun _ => true⟩ hrec
  refine ⟨m0, cT, z, a, a', h1, h2, hc, ?_, hrec, hain, ha, howes,
    hinc, hcut⟩
  simp [ha']

/-- **NEGATIVE: one date's consumption left out (PROVED).** On the same
economy, leave the root date's consumption out of household `0`'s record at
the node after a first cut. What remains, the first claims, every other
field at the root and the whole entry at the next node, fits two allocations
in which household `0` brings different claims into that node. Every date's
consumption is needed. -/
theorem own_history_drop_NEGATIVE :
    ∃ (cT : ℝ) (z : Plan (IHist Bool)) (a a' : Fin 2 → IHist Bool → ℝ),
      Complete shock canonicalInstitutionalState
        (tightRule canonicalInstitutionalState) cutP
        (hoursD yearG ![1, 0] (1 / 5) 100 0 1
          VotingRulesOnMenu.majorityRule) (1 / 10000) cT z a ∧
      (ownRecord (onTree shock canonicalInstitutionalState
          (tightRule canonicalInstitutionalState) cutP
          (hoursD yearG ![1, 0] (1 / 5) 100 0 1
            VotingRulesOnMenu.majorityRule) (1 / 10000)) cT z a 0
          ⟨1, fun _ => true⟩).start
        = (ownRecord (onTree shock canonicalInstitutionalState
          (tightRule canonicalInstitutionalState) cutP
          (hoursD yearG ![1, 0] (1 / 5) 100 0 1
            VotingRulesOnMenu.majorityRule) (1 / 10000)) cT z a' 0
          ⟨1, fun _ => true⟩).start ∧
      (∀ s : Fin 2, s ≠ 0 →
        (ownRecord (onTree shock canonicalInstitutionalState
            (tightRule canonicalInstitutionalState) cutP
            (hoursD yearG ![1, 0] (1 / 5) 100 0 1
              VotingRulesOnMenu.majorityRule) (1 / 10000)) cT z a 0
            ⟨1, fun _ => true⟩).entry s
          = (ownRecord (onTree shock canonicalInstitutionalState
            (tightRule canonicalInstitutionalState) cutP
            (hoursD yearG ![1, 0] (1 / 5) 100 0 1
              VotingRulesOnMenu.majorityRule) (1 / 10000)) cT z a' 0
            ⟨1, fun _ => true⟩).entry s) ∧
      ((ownRecord (onTree shock canonicalInstitutionalState
          (tightRule canonicalInstitutionalState) cutP
          (hoursD yearG ![1, 0] (1 / 5) 100 0 1
            VotingRulesOnMenu.majorityRule) (1 / 10000)) cT z a 0
          ⟨1, fun _ => true⟩).entry 0).labour
        = ((ownRecord (onTree shock canonicalInstitutionalState
          (tightRule canonicalInstitutionalState) cutP
          (hoursD yearG ![1, 0] (1 / 5) 100 0 1
            VotingRulesOnMenu.majorityRule) (1 / 10000)) cT z a' 0
          ⟨1, fun _ => true⟩).entry 0).labour ∧
      ((ownRecord (onTree shock canonicalInstitutionalState
          (tightRule canonicalInstitutionalState) cutP
          (hoursD yearG ![1, 0] (1 / 5) 100 0 1
            VotingRulesOnMenu.majorityRule) (1 / 10000)) cT z a 0
          ⟨1, fun _ => true⟩).entry 0).ret
        = ((ownRecord (onTree shock canonicalInstitutionalState
          (tightRule canonicalInstitutionalState) cutP
          (hoursD yearG ![1, 0] (1 / 5) 100 0 1
            VotingRulesOnMenu.majorityRule) (1 / 10000)) cT z a' 0
          ⟨1, fun _ => true⟩).entry 0).ret ∧
      ((ownRecord (onTree shock canonicalInstitutionalState
          (tightRule canonicalInstitutionalState) cutP
          (hoursD yearG ![1, 0] (1 / 5) 100 0 1
            VotingRulesOnMenu.majorityRule) (1 / 10000)) cT z a 0
          ⟨1, fun _ => true⟩).entry 0).wage
        = ((ownRecord (onTree shock canonicalInstitutionalState
          (tightRule canonicalInstitutionalState) cutP
          (hoursD yearG ![1, 0] (1 / 5) 100 0 1
            VotingRulesOnMenu.majorityRule) (1 / 10000)) cT z a' 0
          ⟨1, fun _ => true⟩).entry 0).wage ∧
      ((ownRecord (onTree shock canonicalInstitutionalState
          (tightRule canonicalInstitutionalState) cutP
          (hoursD yearG ![1, 0] (1 / 5) 100 0 1
            VotingRulesOnMenu.majorityRule) (1 / 10000)) cT z a 0
          ⟨1, fun _ => true⟩).entry 0).qk
        = ((ownRecord (onTree shock canonicalInstitutionalState
          (tightRule canonicalInstitutionalState) cutP
          (hoursD yearG ![1, 0] (1 / 5) 100 0 1
            VotingRulesOnMenu.majorityRule) (1 / 10000)) cT z a' 0
          ⟨1, fun _ => true⟩).entry 0).qk ∧
      ((ownRecord (onTree shock canonicalInstitutionalState
          (tightRule canonicalInstitutionalState) cutP
          (hoursD yearG ![1, 0] (1 / 5) 100 0 1
            VotingRulesOnMenu.majorityRule) (1 / 10000)) cT z a 0
          ⟨1, fun _ => true⟩).entry 0).ql
        = ((ownRecord (onTree shock canonicalInstitutionalState
          (tightRule canonicalInstitutionalState) cutP
          (hoursD yearG ![1, 0] (1 / 5) 100 0 1
            VotingRulesOnMenu.majorityRule) (1 / 10000)) cT z a' 0
          ⟨1, fun _ => true⟩).entry 0).ql ∧
      ain ((onTree shock canonicalInstitutionalState
          (tightRule canonicalInstitutionalState) cutP
          (hoursD yearG ![1, 0] (1 / 5) 100 0 1
            VotingRulesOnMenu.majorityRule) (1 / 10000)).house cT) 0 (a 0)
          ⟨1, fun _ => true⟩
        ≠ ain ((onTree shock canonicalInstitutionalState
          (tightRule canonicalInstitutionalState) cutP
          (hoursD yearG ![1, 0] (1 / 5) 100 0 1
            VotingRulesOnMenu.majorityRule) (1 / 10000)).house cT) 0 (a' 0)
          ⟨1, fun _ => true⟩ := by
  obtain ⟨-, -, cT, -, z, a, -, -, hc, -, -, -, -⟩ := CompleteLoopVoteTreeJoin.risk_witness
  set W := onTree shock canonicalInstitutionalState
    (tightRule canonicalInstitutionalState) cutP
    (hoursD yearG ![1, 0] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule)
    (1 / 10000) with hW
  set root : IHist Bool := ⟨0, Fin.elim0⟩ with hroot
  set node : IHist Bool := ⟨1, fun _ => true⟩ with hnode
  set a' : Fin 2 → IHist Bool → ℝ := fun i m =>
    if i = 0 ∧ m = root then a i m + 1
    else if i = 0 ∧ m = node then a i m + W.r cT z node
    else a i m with ha'
  have hroot_node : root ≠ node := by
    intro hcon
    have := congrArg Sigma.fst hcon
    simp [hroot, hnode] at this
  have ha'root : a' 0 root = a 0 root + 1 := by simp [ha']
  have ha'node : a' 0 node = a 0 node + W.r cT z node := by
    simp [ha', hroot_node.symm]
  have hain : ain (W.house cT) 0 (a 0) node = a 0 root := by
    have h := ain_anc_succ W cT 0 (a 0) node 0 (by simp [hnode])
      (by simp [hnode])
    rwa [anc_self node le_rfl, anc_zero node (by simp [hnode])] at h
  have hain' : ain (W.house cT) 0 (a' 0) node = a 0 root + 1 := by
    have h := ain_anc_succ W cT 0 (a' 0) node 0 (by simp [hnode])
      (by simp [hnode])
    rw [anc_self node le_rfl, anc_zero node (by simp [hnode])] at h
    rw [h, ha'root]
  refine ⟨cT, z, a, a', hc, rfl, ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · intro s hs
    have hs1 : s = 1 := by
      apply Fin.ext
      have h2 := s.2
      have hne : s.1 ≠ 0 := fun hh => hs (Fin.ext hh)
      simp at h2 ⊢
      omega
    subst hs1
    show ownEntry W cT z a 0 (anc node 1 (by simp [hnode]))
        = ownEntry W cT z a' 0 (anc node 1 (by simp [hnode]))
    rw [anc_self node le_rfl]
    apply OwnEntry.ext
    · rw [consumed_eq, consumed_eq, hain, hain', ha'node]
      show (ownEntry W cT z a 0 node).ret * a 0 root
          + (ownEntry W cT z a 0 node).labour * (ownEntry W cT z a 0 node).wage
          - a 0 node
        = (ownEntry W cT z a' 0 node).ret * (a 0 root + 1)
          + (ownEntry W cT z a' 0 node).labour
            * (ownEntry W cT z a' 0 node).wage
          - (a 0 node + W.r cT z node)
      show W.r cT z node * a 0 root
          + W.ℓ 0 * wgN (W.full cT) plain z node - a 0 node
        = W.r cT z node * (a 0 root + 1)
          + W.ℓ 0 * wgN (W.full cT) plain z node
          - (a 0 node + W.r cT z node)
      ring
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  · rw [hain, hain']
    exact fun hcon => by linarith

end Witness

end CompleteLoopOwnHistory

#print axioms CompleteLoopOwnHistory.owes_eq
#print axioms CompleteLoopOwnHistory.anc_self
#print axioms CompleteLoopOwnHistory.anc_zero
#print axioms CompleteLoopOwnHistory.ipar_anc_succ
#print axioms CompleteLoopOwnHistory.ain_root
#print axioms CompleteLoopOwnHistory.ain_anc_succ
#print axioms CompleteLoopOwnHistory.consumed_eq
#print axioms CompleteLoopOwnHistory.own_history
#print axioms CompleteLoopOwnHistory.own_history_witness
#print axioms CompleteLoopOwnHistory.own_history_drop_NEGATIVE
