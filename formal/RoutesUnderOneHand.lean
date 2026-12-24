/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import InstitutionalChokepointsAndCutSets2012

/-!
# Routes, required gates and joint control in any access network

Stages 1830 to 1836 and 2010 to 2012 study one drawn network, take the list of
required gates as given, and remove one gate at a time. This file states the same
things for every network, of any size, and for gates that fail together because one
institution stands behind them.

It uses the network, routes, cut sets and eligibility of Stages 1829, 1833 and 2012,
and the governance of Stage 1839. Only sets of gates and their controller are new.

## Results

- `cut_iff_blocks` (**PROVED**): a set of gates is a cut exactly when no route is
  eligible once all of them withhold approval.
- `required_iff` (**PROVED**): the required gates are not a list one must supply.
  They are exactly the gates that separate the start from the goal.
- `controller_blocks_iff` (**PROVED**): an institution can shut access exactly when
  the gates it is behind form a cut.
- `apart_not_cut` (**PROVED**): when two routes share no gate under the same
  controller, no single controller can shut access.
- `edges_say_nothing` (**PROVED**): for every number `n` there is a network where a
  gate with `n` ways out is not critical and a gate with one way out is.

## Witness and NEGATIVE

- `two_verifiers_witness`: two verifiers with separate controllers, no controller can
  shut access.
- `one_parent_NEGATIVE`: the same network under one parent. The parent can.
- `one_operator_NEGATIVE`: in the network of Stage 1829 no verifier is critical, but
  one institution runs all three, and it can shut access alone. So the removal of
  one gate, as in Stage 1835, does not show that access survives a refusal.

## Limits

- Who controls whom is given here. `AuthorityFromTies` derives it.
- The converse of `apart_not_cut` for single gates is Menger's theorem and is not
  proved.
- A network is a map of rules. That a real network looks like it is a matter of
  evidence.
-/

namespace RoutesUnderOneHand

open InstitutionalAccessControl PowerNetwork

variable {Node : Type*}

/-- The network left when a list of gates is gone keeps the edges that avoid it. -/
theorem removeNodes_edge (net : GateNetwork Node) (L : List Node) (a b : Node) (k : EdgeKind) :
    (removeNodes net L).edge a b k ↔ net.edge a b k ∧ a ∉ L ∧ b ∉ L := by
  induction L generalizing net with
  | nil => simp [removeNodes]
  | cons v L ih =>
    rw [removeNodes, ih]
    simp only [removeNode, List.mem_cons, not_or]
    tauto

/-- An eligible route avoids every gate that withholds approval. -/
theorem avoids {net : GateNetwork Node} {outcome : Node → GateOutcome} {L : List Node}
    (hL : ∀ v ∈ L, outcome v ≠ GateOutcome.approved) {s t : Node}
    (h : PathEligible net outcome s t) : NetReach (removeNodes net L) s t := by
  unfold PathEligible at h
  induction h with
  | refl _ => exact NetReach.refl _
  | @step a b c k ha he hr ih =>
    exact NetReach.step ((removeNodes_edge net L a b k).2 ⟨he, fun h => hL a h ha,
      fun h => hL b h (approvedReach_source_approved hr)⟩) ih

/-- A route that avoids the list is eligible when all other gates approve. -/
theorem eligible_of_avoids {net : GateNetwork Node} {outcome : Node → GateOutcome}
    {L : List Node} (hL : ∀ v, v ∉ L → outcome v = GateOutcome.approved) {s t : Node}
    (ht : t ∉ L) (h : NetReach (removeNodes net L) s t) : PathEligible net outcome s t := by
  unfold PathEligible
  revert ht
  induction h with
  | refl _ => exact fun ht => ApprovedReach.refl (hL _ ht)
  | @step a b c k he _ ih =>
    have := (removeNodes_edge net L a b k).1 he
    exact fun ht => ApprovedReach.step (hL a this.2.1) this.1 (ih ht)

/-- **Joint failure (PROVED).** A set of gates cuts the goal off exactly when no route is
eligible once all gates of the set withhold approval, whatever the others do. -/
theorem cut_iff_blocks {net : GateNetwork Node} {L : List Node} {s t : Node} (ht : t ∉ L) :
    IsCutSet net L s t ↔ NetReach net s t ∧ ∀ outcome : Node → GateOutcome,
      (∀ v ∈ L, outcome v ≠ GateOutcome.approved) → ¬ PathEligible net outcome s t := by
  classical
  refine and_congr_right fun _ => ⟨fun h o ho hp => h (avoids ho hp), fun h hr => ?_⟩
  refine h (fun v => if v ∈ L then GateOutcome.denied else GateOutcome.approved)
    (fun v hv => by simp [hv]) (eligible_of_avoids (L := L) (fun v hv => by simp [hv]) ht hr)

/-- **The required gates are found, not supplied (PROVED).** Say a gate is required when
every eligible route has its approval. For a goal that can be reached, the required
gates are exactly those that separate the start from the goal. So an eligible route
meets the sequential test of Stage 1830 for any list of such gates. -/
theorem required_iff {net : GateNetwork Node} {s t : Node} (hr : NetReach net s t) :
    (∀ v, t ≠ v → (Separates net v s t ↔ ∀ outcome : Node → GateOutcome,
      PathEligible net outcome s t → outcome v = GateOutcome.approved)) ∧
    ∀ (L : List Node) (outcome : Node → GateOutcome), (∀ v ∈ L, Separates net v s t) →
      PathEligible net outcome s t → SequentialAccess outcome L := by
  classical
  refine ⟨fun v hv => ?_, fun L o hL hp v hv => ?_⟩
  · rw [separates_iff_eligible_requires hv]
    exact ⟨fun h => h.2, fun h => ⟨hr, h⟩⟩
  · by_contra hn
    exact (hL v hv).2 (approvedReach_avoids_unapproved hn hp)

/-- The gates behind which institution `c` stands: gates run by an institution that
`c` controls. -/
def Behind (net : GateNetwork Node) (gov : Governance) (c : Institution) (v : Node) : Prop :=
  ∃ g, net.gateOf v = some g ∧ gov.controller g.institution = c

/-- Institution `c` can shut access: when it withholds approval at every gate behind
which it stands, no route is eligible, whatever everyone else does. -/
def CanShut (net : GateNetwork Node) (gov : Governance) (c : Institution) (s t : Node) : Prop :=
  ∀ outcome : Node → GateOutcome,
    (∀ v, Behind net gov c v → outcome v ≠ GateOutcome.approved) → ¬ PathEligible net outcome s t

/-- **Who can shut access (PROVED).** An institution can shut access exactly when the
gates behind which it stands form a cut. No count of gates and no score of influence
enters. -/
theorem controller_blocks_iff {net : GateNetwork Node} {gov : Governance} {c : Institution}
    {s t : Node} (hr : NetReach net s t) {L : List Node} (hL : ∀ v, v ∈ L ↔ Behind net gov c v)
    (ht : t ∉ L) : CanShut net gov c s t ↔ IsCutSet net L s t := by
  rw [cut_iff_blocks ht]
  unfold CanShut
  simp only [hL]
  exact ⟨fun h => ⟨hr, h⟩, fun h => h.2⟩

/-- The network kept to the nodes in `P`. -/
def keep (net : GateNetwork Node) (P : Node → Prop) : GateNetwork Node where
  edge a b k := net.edge a b k ∧ P a ∧ P b
  roleOf := net.roleOf
  gateOf := net.gateOf

/-- **Routes under separate hands (PROVED).** Let there be one route inside `P` and one
inside `Q`. If no institution stands behind a gate in `P` and also behind a gate in
`Q`, then no institution can shut access. This is the independence of alternatives
that Stage 1831 leaves open: different gates are not enough, different controllers
are. -/
theorem apart_not_cut {net : GateNetwork Node} {gov : Governance} {P Q : Node → Prop}
    {s t : Node} (hPt : P t) (hQt : Q t) (hP : NetReach (keep net P) s t)
    (hQ : NetReach (keep net Q) s t)
    (hap : ∀ c v w, P v → Q w → Behind net gov c v → ¬ Behind net gov c w) (c : Institution) :
    ¬ CanShut net gov c s t := by
  classical
  have key : ∀ R : Node → Prop, R t → NetReach (keep net R) s t →
      (∀ v, R v → ¬ Behind net gov c v) → ¬ CanShut net gov c s t := by
    intro R hRt hR hn hs
    refine hs (fun v => if R v then GateOutcome.approved else GateOutcome.denied)
      (fun v hv => by rw [ite_eq_right (fun h => hn v h hv)]; decide) ?_
    unfold PathEligible
    clear hs hPt hQt hP hQ
    revert hRt
    induction hR with
    | refl _ => exact fun h => ApprovedReach.refl (by simp [h])
    | step he _ ih' => exact fun h => ApprovedReach.step (by simp [he.2.1]) he.1 (ih' h)
  by_cases h : ∃ v, P v ∧ Behind net gov c v
  · obtain ⟨v, hv, hb⟩ := h
    exact key Q hQt hQ fun w hw => hap c v w hv hw hb
  · exact key P hPt hP fun v hv hb => h ⟨v, hv, hb⟩

/-- A network with one narrow gate and one wide one: 0 leads to gate 1 and to gate 3,
gate 1 leads to the goal 2, gate 3 leads to `n` other places. -/
def wide (n : ℕ) : GateNetwork ℕ where
  edge a b _ := (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨
    (a = 3 ∧ 4 ≤ b ∧ b < 4 + n)
  roleOf _ := NodeRole.gate
  gateOf _ := some financingGateSpec

/-- **The number of ways out says nothing about control (PROVED).** For every `n` there
is a network in which a gate with `n` ways out is not critical, and a gate with one way
out is. So the two facts that Stage 2011 finds in one network do not hang on it. -/
theorem edges_say_nothing (n : ℕ) :
    (∀ b, (wide n).edge 3 b EdgeKind.referral ↔ b ∈ Finset.Ico 4 (4 + n)) ∧
      (∀ b, (wide n).edge 1 b EdgeKind.referral ↔ b = 2) ∧
      CriticalGate (wide n) 1 0 2 ∧ ¬ CriticalGate (wide n) 3 0 2 := by
  have k := EdgeKind.referral
  refine ⟨fun b => by simp [wide], fun b => by simp [wide], ⟨⟨?_, ?_⟩, by simp [wide]⟩, ?_⟩
  · exact NetReach.step (k := k) (b := 1) (Or.inl ⟨rfl, rfl⟩)
      (netReach_of_edge (k := k) (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  · intro h
    refine netReach_preserves (P := fun v => v ≠ 2) ?_ h (by norm_num) rfl
    rintro x y _ hx ⟨he, hx1, hy1⟩ rfl
    rcases he with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h, _⟩ <;> omega
  · rintro ⟨⟨-, h⟩, -⟩
    exact h (NetReach.step (k := k) (b := 1) ⟨Or.inl ⟨rfl, rfl⟩, by norm_num, by norm_num⟩
      (netReach_of_edge (k := k) ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), by norm_num, by norm_num⟩))

/-! ## Witness and NEGATIVE -/

/-- Two verifiers side by side: 0 leads to gates 1 and 2, both lead to the goal 3. The
registry runs gate 1 and the verifier institution runs gate 2. -/
def pair : GateNetwork ℕ where
  edge a b _ := (a = 0 ∧ (b = 1 ∨ b = 2)) ∨ ((a = 1 ∨ a = 2) ∧ b = 3)
  roleOf _ := NodeRole.gate
  gateOf v := if v = 1 then some registrationGateSpec
    else if v = 2 then some verifierAGateSpec else none

theorem behind_pair (gov : Governance) (c : Institution) (v : ℕ) : Behind pair gov c v ↔
    (v = 1 ∧ gov.controller registry = c) ∨ (v = 2 ∧ gov.controller verifierInst = c) := by
  unfold Behind pair
  by_cases h1 : v = 1
  · subst h1; simp [registrationGateSpec]
  · by_cases h2 : v = 2
    · subst h2; simp [verifierAGateSpec]
    · simp [h1, h2]

/-- **Witness (PROVED).** With each institution its own controller, nobody can shut
access: the two routes are under separate hands. -/
theorem two_verifiers_witness (c : Institution) : ¬ CanShut pair canonicalGovernance c 0 3 := by
  have k := EdgeKind.referral
  refine apart_not_cut (P := fun v => v ≠ 2) (Q := fun v => v ≠ 1) (by norm_num) (by norm_num)
    (NetReach.step (k := k) (b := 1) ⟨Or.inl ⟨rfl, Or.inl rfl⟩, by norm_num, by norm_num⟩
      (netReach_of_edge (k := k) ⟨Or.inr ⟨Or.inl rfl, rfl⟩, by norm_num, by norm_num⟩))
    (NetReach.step (k := k) (b := 2) ⟨Or.inl ⟨rfl, Or.inr rfl⟩, by norm_num, by norm_num⟩
      (netReach_of_edge (k := k) ⟨Or.inr ⟨Or.inr rfl, rfl⟩, by norm_num, by norm_num⟩)) ?_ c
  intro c v w hv hw hb hb'
  rw [behind_pair] at hb hb'
  rcases hb with ⟨_, h⟩ | ⟨h, _⟩
  · rcases hb' with ⟨h', _⟩ | ⟨_, h'⟩
    · exact hw h'
    · exact canonical_institutions_distinct.2.1 (h.trans h'.symm)
  · exact hv h

/-- **NEGATIVE: separate controllers are needed (PROVED).** The same network, the same
two gates, but both institutions answer to one parent. No single gate is critical, and
still the parent can shut access. -/
theorem one_parent_NEGATIVE : ¬ CriticalGate pair 1 0 3 ∧ ¬ CriticalGate pair 2 0 3 ∧
    CanShut pair capturedGovernance ⟨9⟩ 0 3 := by
  have k := EdgeKind.referral
  refine ⟨fun h => h.1.2 ?_, fun h => h.1.2 ?_, fun o ho h => ?_⟩
  · exact NetReach.step (k := k) (b := 2)
      ⟨Or.inl ⟨rfl, Or.inr rfl⟩, by norm_num, by norm_num⟩
      (netReach_of_edge (k := k) ⟨Or.inr ⟨Or.inr rfl, rfl⟩, by norm_num, by norm_num⟩)
  · exact NetReach.step (k := k) (b := 1)
      ⟨Or.inl ⟨rfl, Or.inl rfl⟩, by norm_num, by norm_num⟩
      (netReach_of_edge (k := k) ⟨Or.inr ⟨Or.inl rfl, rfl⟩, by norm_num, by norm_num⟩)
  · have h1 := ho 1 ((behind_pair _ _ _).2 (Or.inl ⟨rfl, rfl⟩))
    have h2 := ho 2 ((behind_pair _ _ _).2 (Or.inr ⟨rfl, rfl⟩))
    have := approvedReach_preserves (P := fun v => v = 0) ?_ h rfl
    · norm_num at this
    · rintro x y _ rfl _ hy (⟨_, rfl | rfl⟩ | ⟨h | h, _⟩)
      · exact absurd hy h1
      · exact absurd hy h2
      · norm_num at h
      · norm_num at h

/-- **NEGATIVE: three gates, one operator (PROVED).** In the network of Stage 1829 no
verifier is critical, which is what Stage 1835 calls resilience. But the verifier
institution runs all three verifiers, each institution being its own controller. When
it withholds approval, no route is eligible. -/
theorem one_operator_NEGATIVE : ¬ CriticalGate canonicalNetwork 3 0 8 ∧
    CanShut canonicalNetwork canonicalGovernance verifierInst 0 8 := by
  refine ⟨verifier_not_critical, fun o ho h => ?_⟩
  have h2 := ho 2 ⟨verifierAGateSpec, rfl, rfl⟩
  have h3 := ho 3 ⟨verifierBGateSpec, rfl, rfl⟩
  have h4 := ho 4 ⟨verifierCGateSpec, rfl, rfl⟩
  have := approvedReach_preserves (P := fun v => v = 0 ∨ v = 1) ?_ h (Or.inl rfl)
  · norm_num at this
  · rintro x y k hx _ hy he
    have he' : (x, y, k) ∈ canonicalEdges := he
    rcases hx with rfl | rfl <;>
      simp [canonicalEdges] at he'
    · exact Or.inr he'.1
    · rcases he' with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact absurd hy h2
      · exact absurd hy h3
      · exact absurd hy h4

end RoutesUnderOneHand

#print axioms RoutesUnderOneHand.cut_iff_blocks
#print axioms RoutesUnderOneHand.required_iff
#print axioms RoutesUnderOneHand.controller_blocks_iff
#print axioms RoutesUnderOneHand.apart_not_cut
#print axioms RoutesUnderOneHand.edges_say_nothing
#print axioms RoutesUnderOneHand.two_verifiers_witness
#print axioms RoutesUnderOneHand.one_parent_NEGATIVE
#print axioms RoutesUnderOneHand.one_operator_NEGATIVE
