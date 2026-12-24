/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import IndependentAuditAndVerificationCapacity2028

/-!
# Independence found from ownership, appointment, funding and information

Stages 1839, 1846, 1847, 1950, 1990 and 2028 say when a reviewer, a verifier or an
auditor is independent. Each takes as given who controls whom, or who funds and
appoints whom. This file starts from the ties themselves: the part of each
institution's shares, seats, budget and information that comes from each other one.
Control, and so independence, is worked out from them. `IndependentOf` (1839),
`EffectivelySeparated` (1846) and `SubstantivelyIndependent` (1990) are used as they
stand.

## Results

- `one_holder` (**PROVED**): in each kind of tie at most one institution holds more
  than half.
- `top_exists` (**PROVED**): when holding never runs in a circle, everyone has someone
  at the top of the chain above them, or stands alone.
- `free_independent` (**PROVED**): when no institution is above both, along chains of
  any length and any mix of ties, the two are independent in the sense of 1839 and
  1990, whichever top is read as the controller.
- `independent_iff_free` (**PROVED**): when nobody has two holders, the two notions are
  the same.
- `separated_from_ties` (**PROVED**): a table of powers is separated in effect when
  holders of incompatible powers have nobody above both.

## Witness and NEGATIVE

- `ties_witness`: a ministry owns most of the registry, a foundation pays most of the
  verifier's budget, and the two are independent.
- `mixed_ties_NEGATIVE`: one institution owns most of the registry and pays most of the
  verifier's budget. Every test of Stage 1990 passes, tie by tie. Yet one institution
  is above both. So the test of 1990 must be read along mixed chains.
- `two_holders_NEGATIVE`: with two holders over one institution, the choice of one of
  them as the controller hides the other.

## Limits

- Holding means more than half. Control with less, by agreement or custom, is not
  seen.
- The parts are data. What they are for a real institution is a matter of evidence.
-/

namespace AuthorityFromTies

open InstitutionalAccessControl InstitutionalPower CountervailingPower

/-- The kinds of tie. -/
inductive Tie
  | ownership
  | appointment
  | funding
  | information
  deriving DecidableEq

/-- The part of what `b` has, in each kind of tie, that comes from `a`: its shares, its
seats, its budget, its information. The parts of one institution add up to at most
one. -/
structure Ties where
  who : Finset Institution
  part : Tie → Institution → Institution → ℚ
  nonneg : ∀ k a b, 0 ≤ part k a b
  whole : ∀ k b, ∑ a ∈ who, part k a b ≤ 1
  outside : ∀ k a b, a ∉ who → part k a b = 0

variable (T : Ties)

/-- `a` holds `b`: more than half of some tie. -/
def Holds (a b : Institution) : Prop := ∃ k, 1 / 2 < T.part k a b

/-- `a` is above `b`: a chain of holdings, of any length and any mix of ties, or none. -/
def Over (a b : Institution) : Prop := Relation.ReflTransGen (Holds T) a b

/-- Nobody is above both. -/
def Free (r d : Institution) : Prop := ¬ ∃ c, Over T c r ∧ Over T c d

/-- `t` is above `i`, and nobody else holds `t`. -/
def Top (t i : Institution) : Prop := Over T t i ∧ ∀ a, Holds T a t → a = t

variable {T}

/-- **One holder in each kind of tie (PROVED).** -/
theorem one_holder {k : Tie} {a a' b : Institution} (h : 1 / 2 < T.part k a b)
    (h' : 1 / 2 < T.part k a' b) : a = a' := by
  by_contra hne
  have ha : a ∈ T.who := by
    by_contra hn; rw [T.outside k a b hn] at h; norm_num at h
  have ha' : a' ∈ T.who := by
    by_contra hn; rw [T.outside k a' b hn] at h'; norm_num at h'
  have h2 : T.part k a b + T.part k a' b ≤ ∑ c ∈ T.who, T.part k c b := by
    rw [← Finset.sum_pair (f := fun c => T.part k c b) hne]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
      (fun c _ _ => T.nonneg k c b)
  linarith [T.whole k b]

/-- **Everyone has a top (PROVED).** When holding of others never runs in a circle, there
is a top above each institution. An institution nobody else holds is its own top. -/
theorem top_exists (hw : WellFounded fun a b => Holds T a b ∧ a ≠ b) (i : Institution) :
    ∃ t, Top T t i := by
  induction i using hw.induction with
  | _ i ih =>
    by_cases h : ∃ a, Holds T a i ∧ a ≠ i
    · obtain ⟨a, ha, hne⟩ := h
      obtain ⟨t, ht, htop⟩ := ih a ⟨ha, hne⟩
      exact ⟨t, ht.tail ha, htop⟩
    · exact ⟨i, Relation.ReflTransGen.refl, fun a ha => by
        by_contra hne; exact h ⟨a, ha, hne⟩⟩

/-- Nobody else is above an institution that nobody else holds. -/
theorem over_top {x z : Institution} (hx : ∀ a, Holds T a x → a = x) (hz : Over T z x) :
    z = x := by
  induction hz using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head h _ ih => subst ih; exact hx _ h

/-- When nobody has two holders, there is one top above each institution. -/
theorem top_unique (one : ∀ a a' b, Holds T a b → Holds T a' b → a = a') {t t' i : Institution}
    (h : Top T t i) (h' : Top T t' i) : t = t' := by
  obtain ⟨h, ht⟩ := h
  obtain ⟨h', ht'⟩ := h'
  induction h with
  | refl => exact (over_top ht h').symm
  | @tail b c hxb hbc ih =>
    rcases Relation.ReflTransGen.cases_tail h' with e | ⟨w, hzw, hw⟩
    · subst e
      have := ht' b hbc
      subst this
      exact ih .refl
    · have := one b w c hbc hw
      subst this
      exact ih hzw

/-- A governance (Stage 1839) read from the ties: the controller of each institution is
a top above it. -/
def ReadFrom (T : Ties) (gov : Governance) : Prop := ∀ i, Top T (gov.controller i) i

/-- Such a governance exists when holding never runs in a circle. -/
theorem read_exists (hw : WellFounded fun a b => Holds T a b ∧ a ≠ b) :
    ∃ gov, ReadFrom T gov :=
  ⟨⟨fun i => (top_exists hw i).choose⟩, fun i => (top_exists hw i).choose_spec⟩

/-- The channels of Stage 1990 read from the ties: whoever holds an institution in that
kind of tie, and the institution itself when nobody does. -/
structure ChannelsFrom (T : Ties) (dep : DependenceChannels) : Prop where
  funder : ∀ i, dep.funder i = i ∨ 1 / 2 < T.part Tie.funding (dep.funder i) i
  appointer : ∀ i, dep.appointer i = i ∨ 1 / 2 < T.part Tie.appointment (dep.appointer i) i
  info : ∀ i, dep.infoProvider i = i ∨ 1 / 2 < T.part Tie.information (dep.infoProvider i) i

/-- Such channels always exist. -/
theorem channels_exist (T : Ties) : ∃ dep, ChannelsFrom T dep := by
  classical
  have h : ∀ k i, ∃ a, a = i ∨ 1 / 2 < T.part k a i := fun k i => ⟨i, Or.inl rfl⟩
  exact ⟨⟨fun i => (h Tie.funding i).choose, fun i => (h Tie.appointment i).choose,
    fun i => (h Tie.information i).choose⟩, fun i => (h _ i).choose_spec,
    fun i => (h _ i).choose_spec, fun i => (h _ i).choose_spec⟩

/-- **Independence found from the ties (PROVED).** When nobody is above both, the two are
independent as Stages 1839 and 1990 ask, for every governance and every channels read
from the ties. -/
theorem free_independent {gov : Governance} {dep : DependenceChannels} (hg : ReadFrom T gov)
    (hd : ChannelsFrom T dep) {r d : Institution} (h : Free T r d) :
    SubstantivelyIndependent dep gov r d := by
  have o : ∀ {a b : Institution}, (a = b ∨ ∃ k, 1 / 2 < T.part k a b) → Over T a b := by
    rintro a b (rfl | hk)
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single hk
  have two : ∀ {x y}, Over T x r → Over T y d → x ≠ y := fun hx hy e => h ⟨_, hx, e ▸ hy⟩
  refine ⟨⟨two .refl .refl, two (hg r).1 (hg d).1, two .refl (hg d).1, ?_⟩, ?_, ?_, ?_⟩
  · exact (two (hg r).1 .refl).symm
  · exact two (o ((hd.funder r).imp_right fun h => ⟨_, h⟩))
      (o ((hd.funder d).imp_right fun h => ⟨_, h⟩))
  · exact two (o ((hd.appointer r).imp_right fun h => ⟨_, h⟩))
      (o ((hd.appointer d).imp_right fun h => ⟨_, h⟩))
  · exact two (o ((hd.info r).imp_right fun h => ⟨_, h⟩))
      (o ((hd.info d).imp_right fun h => ⟨_, h⟩))

/-- **With one holder each, the two notions are one (PROVED).** -/
theorem independent_iff_free (one : ∀ a a' b, Holds T a b → Holds T a' b → a = a')
    (hw : WellFounded fun a b => Holds T a b ∧ a ≠ b) {gov : Governance} (hg : ReadFrom T gov)
    (r d : Institution) : IndependentOf gov r d ↔ Free T r d := by
  constructor
  · rintro ⟨-, h, -, -⟩ ⟨c, hr, hd⟩
    obtain ⟨t, ht, htop⟩ := top_exists hw c
    exact h ((top_unique one (hg r) ⟨ht.trans hr, htop⟩).trans
      (top_unique one (hg d) ⟨ht.trans hd, htop⟩).symm)
  · intro h
    obtain ⟨dep, hdep⟩ := channels_exist T
    exact (free_independent hg hdep h).1

/-- **Powers separated in effect, found from the ties (PROVED).** Let nobody be above two
holders of incompatible powers. Then the table of powers is separated in effect, as
Stage 1846 asks, for every governance read from the ties. -/
theorem separated_from_ties {gov : Governance} (hg : ReadFrom T gov) {m : AuthorityMatrix}
    (h : ∀ i j p q, Controls m i p → Controls m j q → Incompatible p q → Free T i j) :
    EffectivelySeparated gov m := by
  rintro c p q hpq ⟨⟨i, hi, hci⟩, j, hj, hcj⟩
  exact h i j p q hi hj hpq ⟨c, hci ▸ (hg i).1, hcj ▸ (hg j).1⟩

/-- **An auditor that can act, found from the ties (PROVED).** The test of Stage 2028. -/
theorem audit_from_ties {gov : Governance} {dep : DependenceChannels} (hg : ReadFrom T gov)
    (hd : ChannelsFrom T dep) {r d : Institution} (h : Free T r d) {cost budget : ℕ}
    (hb : cost ≤ budget) : EffectiveAudit ⟨r, d, dep, gov, cost, budget⟩ :=
  ⟨free_independent hg hd h, hb⟩

/-! ## Witness and NEGATIVE -/

/-- Ties with two entries: `a` owns three fifths of the registry, and `b` pays three
fifths of the verifier's budget. -/
def two (a b : Institution) : Ties where
  who := {a, b}
  part k x y := if (k = Tie.ownership ∧ x = a ∧ y = registry) ∨
    (k = Tie.funding ∧ x = b ∧ y = verifierInst) then 3 / 5 else 0
  nonneg k x y := by split_ifs <;> norm_num
  whole k y := by
    have h1 : ∀ x, (if (k = Tie.ownership ∧ x = a ∧ y = registry) ∨
        (k = Tie.funding ∧ x = b ∧ y = verifierInst) then (3 / 5 : ℚ) else 0)
        ≤ if x = (if k = Tie.ownership then a else b) then 3 / 5 else 0 := by
      intro x
      by_cases hk : k = Tie.ownership
      · subst hk
        by_cases hx : x = a
        · simp only [hx, ite_true]; split_ifs <;> norm_num
        · simp [hx]
      · by_cases hx : x = b
        · simp only [hk, hx, ite_false, ite_true]; split_ifs <;> norm_num
        · simp [hk, hx]
    refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
    rw [Finset.sum_ite_eq']
    split_ifs <;> norm_num
  outside k x y hx := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    simp [hx.1, hx.2]

theorem holds_two (a b x y : Institution) : Holds (two a b) x y ↔
    (x = a ∧ y = registry) ∨ (x = b ∧ y = verifierInst) := by
  constructor
  · rintro ⟨k, hk⟩
    simp only [two] at hk
    split_ifs at hk with h
    · exact h.imp (fun h => h.2) (fun h => h.2)
    · norm_num at hk
  · rintro (h | h)
    · exact ⟨Tie.ownership, by simp [two, h.1, h.2]; norm_num⟩
    · exact ⟨Tie.funding, by simp [two, h.1, h.2]; norm_num⟩

/-- Who is above whom there, when `a` and `b` are nobody's. -/
theorem over_two {a b : Institution} (ha : a ≠ registry ∧ a ≠ verifierInst)
    (hb : b ≠ registry ∧ b ≠ verifierInst) {x y : Institution} (h : Over (two a b) x y) :
    x = y ∨ (x = a ∧ y = registry) ∨ (x = b ∧ y = verifierInst) := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hs ih =>
    rw [holds_two] at hs
    rcases ih with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Or.inr hs
    · rcases hs with ⟨h, _⟩ | ⟨h, _⟩
      · exact absurd h.symm ha.1
      · exact absurd h.symm hb.1
    · rcases hs with ⟨h, _⟩ | ⟨h, _⟩
      · exact absurd h.symm ha.2
      · exact absurd h.symm hb.2

theorem wf_two {a b : Institution} (ha : a ≠ registry ∧ a ≠ verifierInst)
    (hb : b ≠ registry ∧ b ≠ verifierInst) :
    WellFounded fun x y => Holds (two a b) x y ∧ x ≠ y := by
  have base : ∀ x, x ≠ registry → x ≠ verifierInst →
      Acc (fun x y => Holds (two a b) x y ∧ x ≠ y) x := fun x h1 h2 =>
    Acc.intro x fun y hy => by
      rcases (holds_two a b y x).1 hy.1 with ⟨_, h⟩ | ⟨_, h⟩
      · exact absurd h h1
      · exact absurd h h2
  refine ⟨fun x => Acc.intro x fun y hy => ?_⟩
  rcases (holds_two a b y x).1 hy.1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact base y ha.1 ha.2
  · exact base y hb.1 hb.2

/-- **Witness (PROVED).** A ministry, 8, owns three fifths of the registry. A foundation,
10, pays three fifths of the verifier's budget. Neither body stands alone, and still
nobody is above both. So the verifier is independent of the registry under every
governance read from the ties, and one exists. -/
theorem ties_witness : (∃ gov, ReadFrom (two ⟨8⟩ ⟨10⟩) gov) ∧
    Holds (two ⟨8⟩ ⟨10⟩) ⟨8⟩ registry ∧ Holds (two ⟨8⟩ ⟨10⟩) ⟨10⟩ verifierInst ∧
    Free (two ⟨8⟩ ⟨10⟩) verifierInst registry ∧
    ∀ gov dep, ReadFrom (two ⟨8⟩ ⟨10⟩) gov → ChannelsFrom (two ⟨8⟩ ⟨10⟩) dep →
      SubstantivelyIndependent dep gov verifierInst registry := by
  have ha : (⟨8⟩ : Institution) ≠ registry ∧ (⟨8⟩ : Institution) ≠ verifierInst := by decide
  have hb : (⟨10⟩ : Institution) ≠ registry ∧ (⟨10⟩ : Institution) ≠ verifierInst := by decide
  have hf : Free (two ⟨8⟩ ⟨10⟩) verifierInst registry := by
    rintro ⟨c, h1, h2⟩
    rcases over_two ha hb h1 with h1 | ⟨_, h1⟩ | ⟨h1, _⟩
    · subst h1
      rcases over_two ha hb h2 with h | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
    · exact absurd h1 (by decide)
    · subst h1
      rcases over_two ha hb h2 with h | ⟨h, _⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
  exact ⟨read_exists (wf_two ha hb), (holds_two _ _ _ _).2 (Or.inl ⟨rfl, rfl⟩),
    (holds_two _ _ _ _).2 (Or.inr ⟨rfl, rfl⟩), hf, fun gov dep hg hd => free_independent hg hd hf⟩

/-- **NEGATIVE: one kind of tie at a time is not enough (PROVED).** Institution 9 owns
three fifths of the registry and pays three fifths of the verifier's budget. Read
ownership as control, as Stage 1839 does, and the other ties as Stage 1990 does. Then
every test of Stage 1990 passes. But institution 9 is above both. -/
theorem mixed_ties_NEGATIVE :
    let gov : Governance := ⟨fun i => if i = registry then ⟨9⟩ else i⟩
    let dep : DependenceChannels := ⟨fun i => if i = verifierInst then ⟨9⟩ else i, id, id⟩
    ChannelsFrom (two ⟨9⟩ ⟨9⟩) dep ∧ SubstantivelyIndependent dep gov verifierInst registry ∧
      ¬ Free (two ⟨9⟩ ⟨9⟩) verifierInst registry := by
  refine ⟨⟨fun i => ?_, fun i => Or.inl rfl, fun i => Or.inl rfl⟩,
    ⟨⟨by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide⟩, fun h => ?_⟩
  · by_cases hi : i = verifierInst
    · right
      simp only [hi, ite_true, two]
      norm_num
    · left; simp [hi]
  · exact h ⟨⟨9⟩, .single ((holds_two _ _ _ _).2 (Or.inr ⟨rfl, rfl⟩)),
      .single ((holds_two _ _ _ _).2 (Or.inl ⟨rfl, rfl⟩))⟩

/-- Ties where the verifier has two holders: 8 owns it and 9 pays it. Institution 9 also
owns the registry. -/
def torn : Ties where
  who := {⟨8⟩, ⟨9⟩}
  part k x y := if (k = Tie.ownership ∧ x = ⟨8⟩ ∧ y = verifierInst) ∨
    (k = Tie.funding ∧ x = ⟨9⟩ ∧ y = verifierInst) ∨
    (k = Tie.ownership ∧ x = ⟨9⟩ ∧ y = registry) then 3 / 5 else 0
  nonneg k x y := by split_ifs <;> norm_num
  whole k y := by
    rw [Finset.sum_pair (by decide)]
    by_cases h1 : y = verifierInst
    · subst h1
      have : verifierInst ≠ registry := by decide
      cases k <;> simp [this]
      all_goals norm_num
    · have : ∀ x, x = (⟨8⟩ : Institution) ∨ x = ⟨9⟩ → (if (k = Tie.ownership ∧ x = ⟨8⟩ ∧
          y = verifierInst) ∨ (k = Tie.funding ∧ x = ⟨9⟩ ∧ y = verifierInst) ∨
          (k = Tie.ownership ∧ x = ⟨9⟩ ∧ y = registry) then (3 / 5 : ℚ) else 0)
          ≤ if x = ⟨9⟩ then 3 / 5 else 0 := by
        rintro x (rfl | rfl)
        · simp [h1]
        · rw [ite_eq_left (rfl : (⟨9⟩ : Institution) = ⟨9⟩)]; split_ifs <;> norm_num
      refine (add_le_add (this _ (Or.inl rfl)) (this _ (Or.inr rfl))).trans ?_
      norm_num
  outside k x y hx := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    simp [hx.1, hx.2]

/-- **NEGATIVE: one holder each is needed (PROVED).** Institution 8 owns the verifier and
institution 9 pays it. Institution 9 also owns the registry. A governance may name 8
as the verifier's controller. It is read from the ties, and it calls the verifier
independent of the registry. But 9 is above both. -/
theorem two_holders_NEGATIVE :
    let gov : Governance := ⟨fun i => if i = registry then ⟨9⟩ else
      if i = verifierInst then ⟨8⟩ else i⟩
    ReadFrom torn gov ∧ IndependentOf gov verifierInst registry ∧
      ¬ Free torn verifierInst registry := by
  have hh : ∀ x y, Holds torn x y → y = verifierInst ∨ y = registry := by
    rintro x y ⟨k, hk⟩
    simp only [torn] at hk
    split_ifs at hk with h
    · rcases h with h | h | h
      exacts [Or.inl h.2.2, Or.inl h.2.2, Or.inr h.2.2]
    · norm_num at hk
  have h8 : Holds torn ⟨8⟩ verifierInst := ⟨Tie.ownership, by simp [torn]; norm_num⟩
  have h9 : Holds torn ⟨9⟩ verifierInst := ⟨Tie.funding, by simp [torn]; norm_num⟩
  have h9' : Holds torn ⟨9⟩ registry := ⟨Tie.ownership, by simp [torn]; norm_num⟩
  refine ⟨fun i => ?_, ⟨by decide, by decide, by decide, by decide⟩, fun h => ?_⟩
  · by_cases h1 : i = registry
    · subst h1
      refine ⟨by simpa [Over] using Relation.ReflTransGen.single h9', fun a ha => ?_⟩
      rcases hh _ _ ha with h | h <;> exact absurd h (by decide)
    · by_cases h2 : i = verifierInst
      · subst h2
        refine ⟨by simpa [Over, h1] using Relation.ReflTransGen.single h8, fun a ha => ?_⟩
        rcases hh _ _ ha with h | h <;> exact absurd h (by decide)
      · refine ⟨by simpa [Over, h1, h2] using Relation.ReflTransGen.refl, fun a ha => ?_⟩
        simp only [h1, h2, ite_false] at ha
        rcases hh _ _ ha with h | h
        · exact absurd h h2
        · exact absurd h h1
  · exact h ⟨⟨9⟩, .single h9, .single h9'⟩

end AuthorityFromTies

#print axioms AuthorityFromTies.one_holder
#print axioms AuthorityFromTies.top_exists
#print axioms AuthorityFromTies.free_independent
#print axioms AuthorityFromTies.independent_iff_free
#print axioms AuthorityFromTies.separated_from_ties
#print axioms AuthorityFromTies.audit_from_ties
#print axioms AuthorityFromTies.ties_witness
#print axioms AuthorityFromTies.mixed_ties_NEGATIVE
#print axioms AuthorityFromTies.two_holders_NEGATIVE
