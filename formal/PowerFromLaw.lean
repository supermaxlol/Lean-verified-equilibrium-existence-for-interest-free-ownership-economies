/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import DelegatedAndJurisdictionalAuthority1989
import CredentialValidity1886

/-!
# Powers traced to law: delegation chains, registry entries and suspension

Stage 1845 assigns powers by hand. Stage 1989 allows one step of delegation, with no
date. Stage 1883 checks that a delegated registry entry has a source, and Stage 1886
has a date of suspension with no one who suspends. This file derives all four from a
law and a list of dated grants. The matrix, the validity test and the registry are
those of the stages.

## Results

- `held_traces` (**PROVED**): whoever holds a power holds it by law, or at the end of a
  chain of live grants that starts at a holder by law.
- `cut_off` (**PROVED**): when no live grant leads into a group, and the law gives the
  group nothing, nobody in it holds the power. So ending the grants at the start of a
  chain ends every power further down.
- `matrix_controls` (**PROVED**): the matrix of Stage 1845 is an output of the law and
  the grants.
- `rooted_authorised` (**PROVED**): a registry entry whose sources end at an entry
  without a source rests on that entry, with the same scope and no longer a term.
- `standing_window` (**PROVED**): a suspension counts only when made by a holder of
  the power, and a later act by a holder ends it.

## Witness and NEGATIVE

- `chain_witness`: law to registry to bank to auditor, and the end of the first grant
  takes the power from both.
- `one_step_NEGATIVE`: under the one step test of Stage 1989, the last delegate keeps
  the power after the first grant ends.
- `self_source_NEGATIVE`: `DelegationSound` of Stage 1883 accepts an entry that names
  itself as its source. The chain must end.
- `no_return_NEGATIVE`: under the window of Stage 1886 a suspended credential is never
  valid again, whoever suspended it.

## Limits

- What the law says is given.
- A power held here is a power on paper. `AuthorityFromTies` treats who stands behind
  the holder.
-/

namespace PowerFromLaw

open InstitutionalAccessControl InstitutionalPower

/-- A dated grant of a power. It is live from `start` until just before `stop`, if it
has an end. `onward` says that the receiver may grant it further. -/
structure Grant where
  giver : Institution
  receiver : Institution
  power : Power
  start : ℕ
  stop : Option ℕ
  onward : Bool
  deriving DecidableEq

/-- The grant is live at date `t`. -/
def Live (g : Grant) (t : ℕ) : Prop := g.start ≤ t ∧ ∀ s, g.stop = some s → t < s

variable (law : Institution → Power → Prop) (G : List Grant) (t : ℕ)

/-- Who may pass the power on: holders by law, and receivers of a live onward grant from
someone who may pass it on. -/
inductive May : Institution → Power → Prop
  | law {i p} : law i p → May i p
  | grant {g : Grant} : g ∈ G → Live g t → g.onward = true → May g.giver g.power →
      May g.receiver g.power

/-- Who holds the power: those who may pass it on, and receivers of a live grant from
one of them. -/
def Held (i : Institution) (p : Power) : Prop :=
  May law G t i p ∨ ∃ g ∈ G, Live g t ∧ g.receiver = i ∧ g.power = p ∧ May law G t g.giver p

variable {law G t}

/-- One live step of power `p` from `a` to `b`. -/
def Step (G : List Grant) (t : ℕ) (p : Power) (a b : Institution) : Prop :=
  ∃ g ∈ G, Live g t ∧ g.giver = a ∧ g.receiver = b ∧ g.power = p

theorem may_traces {i : Institution} {p : Power} (h : May law G t i p) :
    ∃ o, law o p ∧ Relation.ReflTransGen (Step G t p) o i := by
  induction h with
  | law h => exact ⟨_, h, .refl⟩
  | @grant g hg hl _ _ ih =>
    obtain ⟨o, ho, hc⟩ := ih
    exact ⟨o, ho, hc.tail ⟨g, hg, hl, rfl, rfl, rfl⟩⟩

/-- **Every power traces to law (PROVED).** -/
theorem held_traces {i : Institution} {p : Power} (h : Held law G t i p) :
    ∃ o, law o p ∧ Relation.ReflTransGen (Step G t p) o i := by
  rcases h with h | ⟨g, hg, hl, rfl, rfl, h⟩
  · exact may_traces h
  · obtain ⟨o, ho, hc⟩ := may_traces h
    exact ⟨o, ho, hc.tail ⟨g, hg, hl, rfl, rfl, rfl⟩⟩

/-- **A cut at the start ends everything after it (PROVED).** Take a group `S` to whom the
law gives nothing. If no live grant leads from outside into the group, nobody in the
group holds the power, whatever grants they made to each other. -/
theorem cut_off {S : Institution → Prop} {p : Power} (hlaw : ∀ i, S i → ¬ law i p)
    (hin : ∀ g ∈ G, Live g t → g.power = p → S g.receiver → S g.giver) {i : Institution}
    (hi : S i) : ¬ Held law G t i p := by
  intro h
  obtain ⟨o, ho, hc⟩ := held_traces h
  have : S o := by
    clear ho h
    induction hc using Relation.ReflTransGen.head_induction_on with
    | refl => exact hi
    | head hs _ ih => obtain ⟨g, hg, hl, rfl, rfl, hp⟩ := hs; exact hin g hg hl hp ih
  exact hlaw o this ho

open Classical in
/-- The matrix of Stage 1845, worked out from the law and the grants among `who`. -/
noncomputable def matrixAt (law : Institution → Power → Prop) (G : List Grant) (t : ℕ)
    (who : List Institution) : AuthorityMatrix where
  assignments := (who ×ˢ allPowers).filter fun a => Held law G t a.1 a.2

/-- **The matrix is an output (PROVED).** -/
theorem matrix_controls (law : Institution → Power → Prop) (G : List Grant) (t : ℕ)
    (who : List Institution) (i : Institution) (p : Power) :
    Controls (matrixAt law G t who) i p ↔ i ∈ who ∧ Held law G t i p := by
  have hp : p ∈ allPowers := by cases p <;> simp [allPowers]
  simp [Controls, matrixAt, List.mem_filter, hp]

/-! ## The issuer registry of Stage 1883 -/

/-- The entry rests on `r` after `n` sources: each source has the scope and a term that
covers the entry's term, and `r` has no source. -/
inductive Rests (reg : IssuerRegistry) (scope : EvidenceScope) :
    ℕ → IssuerEntry → IssuerEntry → Prop
  | root {r} : r ∈ reg.entries → scope ∈ r.scopes → r.delegatedBy = none → Rests reg scope 0 r r
  | step {n e d r} : e ∈ reg.entries → scope ∈ e.scopes → e.delegatedBy = some d.issuer →
      d.validFrom ≤ e.validFrom → e.validUntil ≤ d.validUntil → Rests reg scope n d r →
      Rests reg scope (n + 1) e r

/-- **An entry with an end to its sources is as good as its root (PROVED).** Whenever
the entry gives authority, its root does too, for the same scope, and the root needs
no source. -/
theorem rooted_authorised {reg : IssuerRegistry} {scope : EvidenceScope} {n : ℕ}
    {e r : IssuerEntry} (h : Rests reg scope n e r) {t : Time} (h1 : e.validFrom ≤ t)
    (h2 : t ≤ e.validUntil) : AuthorisedIssuer reg e.issuer scope t ∧
      AuthorisedIssuer reg r.issuer scope t ∧ r.delegatedBy = none := by
  induction h with
  | root hr hs hn => exact ⟨⟨_, hr, rfl, hs, h1, h2⟩, ⟨_, hr, rfl, hs, h1, h2⟩, hn⟩
  | step he hs _ hf hu _ ih =>
    have := ih (hf.trans h1) (h2.trans hu)
    exact ⟨⟨_, he, rfl, hs, h1, h2⟩, this.2⟩

/-- A registry with a single entry that names itself as its source. -/
def selfRegistry : IssuerRegistry := ⟨[⟨bank, [EvidenceScope.ownership], 0, 100, some bank⟩]⟩

/-- **NEGATIVE: a source must not be the entry itself (PROVED).** Stage 1883 calls this
registry sound and the bank an issuer of ownership evidence. But no chain of sources
ends, so nobody stands behind the entry. -/
theorem self_source_NEGATIVE : DelegationSound selfRegistry ∧
    AuthorisedIssuer selfRegistry bank EvidenceScope.ownership 10 ∧
    ∀ n e r, ¬ Rests selfRegistry EvidenceScope.ownership n e r := by
  refine ⟨?_, by decide, ?_⟩
  · intro e he s hs d hd
    refine ⟨e, he, ?_, hs, le_rfl, le_rfl⟩
    simp only [selfRegistry, List.mem_singleton] at he
    subst he
    simpa using hd
  · intro n e r h
    induction h with
    | root hr _ hn =>
      simp only [selfRegistry, List.mem_singleton] at hr
      subst hr
      simp at hn
    | step _ _ _ _ _ _ ih => exact ih

/-! ## Suspension and return of a credential, Stage 1886 -/

/-- An act on a credential: who acts, when, and whether it suspends or restores. -/
structure Act where
  by_ : Institution
  at_ : ℕ
  suspends : Bool
  deriving DecidableEq

/-- Whether the credential stands suspended at `t`: go through the acts in order, take
those made by holders of the power at the time, and keep the last one. -/
noncomputable def suspendedAt (may : Institution → ℕ → Prop) (acts : List Act) (t : ℕ) : Bool :=
  open Classical in
  acts.foldl (fun b a => if a.at_ ≤ t ∧ may a.by_ a.at_ then a.suspends else b) false

/-- The credential is valid at `t`: inside its term, and not suspended by a holder. -/
def StandsAt (may : Institution → ℕ → Prop) (cred : Credential) (acts : List Act) (t : ℕ) :
    Prop :=
  cred.issuedAt ≤ t ∧ t ≤ cred.expiresAt ∧ suspendedAt may acts t = false

/-- **Who may suspend, and return (PROVED).** Acts by those who do not hold the power
change nothing. The last act by a holder decides. So a restoring act by a holder
brings the credential back, inside its term. With no acts the test is that of Stage
1886 with no suspension. -/
theorem standing_window (may : Institution → ℕ → Prop) (cred : Credential) (acts : List Act)
    (a : Act) (t : ℕ) :
    (¬ may a.by_ a.at_ → (StandsAt may cred (acts ++ [a]) t ↔ StandsAt may cred acts t)) ∧
    (may a.by_ a.at_ → a.at_ ≤ t → (StandsAt may cred (acts ++ [a]) t ↔
      cred.issuedAt ≤ t ∧ t ≤ cred.expiresAt ∧ a.suspends = false)) ∧
    (StandsAt may cred [] t ↔
      CredentialValidAt cred ⟨cred.issuedAt, cred.expiresAt, none⟩ t) := by
  refine ⟨fun h => ?_, fun h ht => ?_, ?_⟩
  · simp [StandsAt, suspendedAt, List.foldl_append, h]
  · simp [StandsAt, suspendedAt, List.foldl_append, h, ht]
  · simp [StandsAt, suspendedAt, CredentialValidAt]

/-- **NEGATIVE: no way back in Stage 1886 (PROVED).** A credential suspended at 20 and
restored by a holder at 30 stands at 35. The window of Stage 1886 with that date of
suspension calls it invalid at every date from 20 on. -/
theorem no_return_NEGATIVE :
    StandsAt (fun i _ => i = registry) canonicalCredential
      [⟨registry, 20, true⟩, ⟨registry, 30, false⟩] 35 ∧
    ∀ t, 20 ≤ t → ¬ CredentialValidAt canonicalCredential suspendedValidityWindow t := by
  refine ⟨⟨by decide, by decide, by simp [suspendedAt]⟩, fun t ht h => ?_⟩
  exact absurd (h.2.2.2.2 20 rfl) (Nat.not_lt.2 ht)

/-! ## Chains: witness and NEGATIVE -/

/-- The law gives observation to the registry alone. -/
def regLaw (i : Institution) (p : Power) : Prop := i = registry ∧ p = Power.observation

/-- The registry grants observation to the bank from date 0, to pass on, and ends it at
50. The bank grants it to the auditor from date 10, with no end. -/
def chain : List Grant :=
  [⟨registry, bank, Power.observation, 0, some 50, true⟩,
    ⟨bank, auditorInst, Power.observation, 10, none, false⟩]

/-- **Witness (PROVED).** At date 20 the auditor holds the power, two steps from the law.
At date 60 neither the bank nor the auditor does, though the bank never took its grant
back. -/
theorem chain_witness : Held regLaw chain 20 auditorInst Power.observation ∧
    ¬ Held regLaw chain 60 bank Power.observation ∧
    ¬ Held regLaw chain 60 auditorInst Power.observation := by
  have cut : ∀ i, i ≠ registry → ¬ Held regLaw chain 60 i Power.observation := by
    intro i hi
    refine cut_off (S := fun i => i ≠ registry) (fun i h h' => h h'.1) ?_ hi
    intro g hg hl _ _
    simp only [chain, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact absurd (hl.2 50 rfl) (by norm_num)
    · decide
  refine ⟨Or.inr ⟨⟨bank, auditorInst, Power.observation, 10, none, false⟩, by simp [chain],
    ⟨by norm_num, by simp⟩, rfl, rfl, ?_⟩, cut _ (by decide), cut _ (by decide)⟩
  exact May.grant (g := ⟨registry, bank, Power.observation, 0, some 50, true⟩) (by simp [chain])
    ⟨by norm_num, by simp⟩ rfl (May.law ⟨rfl, rfl⟩)

/-- The matrix of Stage 1845 with observation added at the bank, as a one step
delegation leaves it. -/
def afterStep : AuthorityMatrix := ⟨(bank, Power.observation) :: canonicalMatrix.assignments⟩

/-- **NEGATIVE: one step at a time loses the chain (PROVED).** Stage 1989 allows the
registry to delegate observation to the bank. Write that into the matrix. Then the
bank may delegate it to the rule authority, and that test never asks for the first
grant again. With dated grants, the same chain gives the last receiver nothing once
the first grant has ended. -/
theorem one_step_NEGATIVE :
    ValidDelegation canonicalMatrix ⟨registry, bank, Power.observation⟩ ∧
      ValidDelegation afterStep ⟨bank, ruleAuthority, Power.observation⟩ ∧
      ¬ Held regLaw [⟨registry, bank, Power.observation, 0, some 50, true⟩,
        ⟨bank, ruleAuthority, Power.observation, 10, none, false⟩] 60 ruleAuthority
        Power.observation := by
  refine ⟨delegation_not_supplied_hollow.1, ⟨by decide, by decide, ?_⟩, ?_⟩
  · rintro ⟨q, hq, hi⟩
    have : q = Power.amendment := by
      cases q <;> first | rfl | exact absurd hq (by decide)
    subst this
    exact absurd hi (by decide)
  · refine cut_off (S := fun i => i ≠ registry) (fun i h h' => h h'.1) ?_ (by decide)
    intro g hg hl _ _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact absurd (hl.2 50 rfl) (by norm_num)
    · decide

end PowerFromLaw

#print axioms PowerFromLaw.held_traces
#print axioms PowerFromLaw.cut_off
#print axioms PowerFromLaw.matrix_controls
#print axioms PowerFromLaw.rooted_authorised
#print axioms PowerFromLaw.standing_window
#print axioms PowerFromLaw.chain_witness
#print axioms PowerFromLaw.one_step_NEGATIVE
#print axioms PowerFromLaw.self_source_NEGATIVE
#print axioms PowerFromLaw.no_return_NEGATIVE
