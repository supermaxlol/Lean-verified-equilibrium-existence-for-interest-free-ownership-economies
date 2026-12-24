/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CommonStandardsInteroperability1850
import StateChangeVsClassification1856
import CredentialSchemaVersioning1882
import OutputTranscriptBinding1926
import CrossDomainPowerConcentration2014

/-!
# Many items, gates, versions, people and holders at once

Stages 1818 to 1856, 1881, 1882, 1926 and 2014 prove their points for one item of evidence,
two gates, two rule versions, one person, one token or three holders. Here each is proved
for any number, with the stages' own functions.

## Results

- `many_items` (**PROVED**): a gate with a list of evidence approves exactly when some item
  alone would be approved. More evidence never loses an approval, and one item gives back
  Stage 1818.
- `owed_act_clears` (**PROVED**): after each outcome that is not final, one named party owes
  one act. Once it is done that outcome does not come back.
- `series_iff`, `parallel_iff` (**PROVED**): any number of gates in a row, or side by side.
- `versions_nested` (**PROVED**): any number of rule versions. A stricter version accepts a
  part of whom a laxer one accepts.
- `all_interoperable` (**PROVED**): any number of institutions with one standard.
- `everybody_coherent`, `change_splits` (**PROVED**): a population of any size. The change in
  how many are accepted is the part due to people plus the part due to the rule.
- `compound_checked` (**PROVED**): claims made of others with "and" and "or" are true when
  the accepted parts that prove them are.
- `convert_back` (**PROVED**): units convert and convert back without loss as fractions.
- `chain_binds` (**PROVED**): a running commitment to a list of tokens fixes every token and
  the order, at every length.
- `incomparable_iff` (**PROVED**): any number of domains. Neither of two holders leads in all
  exactly when some weights rank one first and other weights rank the other first.

## NEGATIVE

- `order_matters_NEGATIVE`: the two parts of `change_splits` depend on which is counted
  first. So no split of a change into people and rule is the only right one.
- `not_from_silence_NEGATIVE`: "not" is left out of `compound_checked` for a reason. A claim
  that nobody proved can be true.
- `whole_units_NEGATIVE`: conversion in whole numbers loses what does not divide.
- `transcript_NEGATIVE`: Stage 1926 packs a transcript into one number by a fixed base. Two
  different transcripts get the same number, so that packing does not bind at any length.
  `chain_binds` does.

## Limits

- `chain_binds` commits in the open, with no secrecy. That a short digest binds is an
  assumption about a hash and is not made here.
- Who may adopt a version, set a standard or give the weights is a judgement.
-/

namespace ManyAtATime

open Finset InstitutionalAccessControl

/-! ## Evidence and what is owed -/

section Evidence

variable (spec : GateSpec) (c : Claim) (fac : List Facility) (t : Time)

/-- The outcome on a list of evidence: approved when an item is, and otherwise what the first
item gets. With no evidence the case waits for verification. -/
def outcomeOf : List EvidenceRecord → GateOutcome
  | [] => GateOutcome.pending
  | ev :: l =>
    if (evaluate spec c ev fac t).outcome = GateOutcome.approved then GateOutcome.approved
    else if outcomeOf l = GateOutcome.approved then GateOutcome.approved
    else (evaluate spec c ev fac t).outcome

/-- **Many items (PROVED).** -/
theorem many_items (l : List EvidenceRecord) :
    (outcomeOf spec c fac t l = GateOutcome.approved ↔
      ∃ ev ∈ l, (evaluate spec c ev fac t).outcome = GateOutcome.approved) ∧
    (∀ l', l ⊆ l' → outcomeOf spec c fac t l = GateOutcome.approved →
      outcomeOf spec c fac t l' = GateOutcome.approved) ∧
    ∀ ev, outcomeOf spec c fac t [ev] = (evaluate spec c ev fac t).outcome := by
  have key : ∀ l, outcomeOf spec c fac t l = GateOutcome.approved ↔
      ∃ ev ∈ l, (evaluate spec c ev fac t).outcome = GateOutcome.approved := by
    intro l
    induction l with
    | nil => simp [outcomeOf]
    | cons ev l ih =>
      unfold outcomeOf
      split_ifs with h1 h2
      · simp [h1]
      · simpa [h1] using ih.1 h2
      · simpa [h1] using fun x hx hy => h2 (ih.2 ⟨x, hx, hy⟩)
  refine ⟨key l, fun l' hl h => ?_, fun ev => ?_⟩
  · obtain ⟨ev, h1, h2⟩ := (key l).1 h
    exact (key l').2 ⟨ev, hl h1, h2⟩
  · by_cases h : (evaluate spec c ev fac t).outcome = GateOutcome.approved <;>
      simp [outcomeOf, h]

/-- **What is owed (PROVED).** Referred: evidence with the scope of the rules is owed, from the
one who has it. Pending: the verifier owes its check. Conditional: a financing institution
owes a facility with room, and then the claim is approved. -/
theorem owed_act_clears (ev : EvidenceRecord) :
    ((evaluate spec c { ev with scope := spec.rulebook.requiredScope } fac t).outcome
      ≠ GateOutcome.referred) ∧
    ((evaluate spec c { ev with verification := VerificationStatus.verified } fac t).outcome
      ≠ GateOutcome.pending) ∧
    ((evaluate spec c ev fac t).outcome = GateOutcome.conditional →
      ∀ i q, 0 < q → (evaluate spec c ev (⟨i, c, q⟩ :: fac) t).outcome = GateOutcome.approved) := by
  refine ⟨?_, ?_, fun h i q hq => ?_⟩
  · simp only [evaluate]; split_ifs <;> simp_all
  · simp only [evaluate]; split_ifs <;> simp_all
  · have hf : FinancingAuthorized (⟨i, c, q⟩ :: fac) c := ⟨_, List.mem_cons_self, rfl, hq⟩
    simp only [evaluate] at h ⊢
    split_ifs at h ⊢ <;> simp_all

end Evidence

/-! ## Gates, versions and standards -/

/-- Gates in a row: the first that does not approve decides. -/
def seriesAll (l : List GateOutcome) : GateOutcome := l.foldr seriesOutcome GateOutcome.approved

/-- Gates side by side: one approval is enough. -/
def parallelAll (l : List GateOutcome) : GateOutcome := l.foldr parallelOutcome GateOutcome.denied

/-- **Gates in a row (PROVED).** Approved exactly when all approve. Otherwise the outcome is one
that a gate gave, so its reason is on record. -/
theorem series_iff (l : List GateOutcome) :
    (seriesAll l = GateOutcome.approved ↔ ∀ o ∈ l, o = GateOutcome.approved) ∧
      (seriesAll l ≠ GateOutcome.approved → seriesAll l ∈ l) := by
  induction l with
  | nil => simp [seriesAll]
  | cons o l ih =>
    have e : seriesAll (o :: l) = seriesOutcome o (seriesAll l) := rfl
    rw [e]
    unfold seriesOutcome
    split_ifs with h
    · subst h; simpa using ⟨ih.1, fun h => Or.inr (ih.2 h)⟩
    · simp [h]

/-- **Gates side by side (PROVED).** -/
theorem parallel_iff (l : List GateOutcome) :
    parallelAll l = GateOutcome.approved ↔ ∃ o ∈ l, o = GateOutcome.approved := by
  induction l with
  | nil => simp [parallelAll]
  | cons o l ih =>
    have e : parallelAll (o :: l) = parallelOutcome o (parallelAll l) := rfl
    rw [e]
    unfold parallelOutcome
    split_ifs with h
    · simp [h]
    · simpa [h, Ne.symm h] using ih

/-- **Many versions (PROVED).** Rank any number of versions by threshold. Whom a stricter one
accepts, every laxer one accepts too. And somebody is accepted by all exactly when accepted
by the strictest. -/
theorem versions_nested {ι : Type*} [Fintype ι] [Nonempty ι] (C : ι → ThresholdCriteria) (v : ℕ) :
    (∀ i j, (C i).threshold ≤ (C j).threshold → thresholdClassify (C j) v = Classification.eligible →
      thresholdClassify (C i) v = Classification.eligible) ∧
    ((∀ i, thresholdClassify (C i) v = Classification.eligible) ↔
      univ.sup' univ_nonempty (fun i => (C i).threshold) ≤ v) := by
  have e : ∀ i, thresholdClassify (C i) v = Classification.eligible ↔ (C i).threshold ≤ v := by
    intro i; unfold thresholdClassify; split_ifs with h <;> simp [h]
  simp only [e, sup'_le_iff, mem_univ, true_implies]
  exact ⟨fun i j h1 h2 => h1.trans h2, trivial⟩

/-- **One standard for many (PROVED).** Any number of gates of different institutions adopt a
standard. Then every two are interoperable. And one gate that leaves it is interoperable
with none of the others under it. -/
theorem all_interoperable {ι : Type*} (g : ι → GateSpec) (std : CommonStandard)
    (hi : Function.Injective fun i => (g i).institution) :
    ((∀ i, AdoptsStandard (g i) std) → ∀ i j, i ≠ j → InteroperableUnder std (g i) (g j)) ∧
      ∀ i, ¬ AdoptsStandard (g i) std → ∀ j, ¬ InteroperableUnder std (g i) (g j) :=
  ⟨fun h i j hij => ⟨fun e => hij (hi e), h i, h j⟩, fun _ h _ hj => h hj.2.1⟩

/-! ## A population -/

/-- **Everybody (PROVED).** Each person with an own classifier, gate, claim and evidence. The
state of all is coherent when each claim is the person's own. -/
theorem everybody_coherent {ι : Type*} (t : Time) (d : ι → ActorData) (k : ι → Classifier)
    (g : ι → GateSpec) (c : ι → Claim) (ev : ι → EvidenceRecord) (fac : ι → List Facility)
    (h : ∀ i, (d i).actor = (c i).claimant) (i : ι) :
    CoherentState (mkDynamicState t (d i) (k i) (g i) (c i) (ev i) (fac i)) :=
  ⟨rfl, rfl, rfl, h i, rfl⟩

/-- How many of a population a rule accepts. -/
def accepted {ι : Type*} [Fintype ι] (k : ThresholdCriteria) (d : ι → ActorData) : ℤ :=
  (univ.filter fun i => classifyBy k (d i) = Classification.eligible).card

/-- **Where a change comes from (PROVED).** People change from `d` to `d'` and the rule from `k`
to `k'`. The change in the number accepted is what people changed under the old rule and
what the rule changed for people as they are now. -/
theorem change_splits {ι : Type*} [Fintype ι] (k k' : ThresholdCriteria) (d d' : ι → ActorData) :
    accepted k' d' - accepted k d
      = (accepted k d' - accepted k d) + (accepted k' d' - accepted k d') := by ring

/-- One person with a repayment record of `r`. -/
def one (r : ℕ) : Fin 1 → ActorData := fun _ => { farmerData with repayment := r }

/-- **NEGATIVE: the order (PROVED).** One person goes from 5 to 10 and the threshold from 5 to
10. Counted after the rule, the person brought a gain of one. Counted before it, none. -/
theorem order_matters_NEGATIVE :
    accepted repaymentCriteriaV1 (one 10) - accepted repaymentCriteriaV1 (one 5) = 0 ∧
      accepted repaymentCriteriaV2 (one 10) - accepted repaymentCriteriaV2 (one 5) = 1 := by
  decide

/-! ## Compound claims and units -/

/-- Claims made of others. -/
inductive Compound where
  | just (c : VerifiableClaim)
  | both (a b : Compound)
  | either (a b : Compound)

/-- Whether a compound claim holds when the single claims in `T` do. -/
def Compound.Holds (T : VerifiableClaim → Prop) : Compound → Prop
  | just c => T c
  | both a b => a.Holds T ∧ b.Holds T
  | either a b => a.Holds T ∨ b.Holds T

/-- **Compound claims (PROVED).** What the accepted single claims prove is true when each of
them is. And a compound that is proved stays proved when more is accepted. -/
theorem compound_checked {A T : VerifiableClaim → Prop} (h : ∀ c, A c → T c) (k : Compound)
    (hk : k.Holds A) : k.Holds T := by
  induction k with
  | just c => exact h c hk
  | both a b iha ihb => exact ⟨iha hk.1, ihb hk.2⟩
  | either a b iha ihb => exact hk.imp iha ihb

/-- **NEGATIVE: silence (PROVED).** Nothing was accepted, and yet the claim is true. So "not
accepted" does not prove "not so". -/
theorem not_from_silence_NEGATIVE : ∃ A T : VerifiableClaim → Prop, (∀ c, A c → T c) ∧
    ¬ (Compound.just canonicalVerifiableClaim).Holds A ∧
      (Compound.just canonicalVerifiableClaim).Holds T :=
  ⟨fun _ => False, fun _ => True, fun _ => False.elim, id, trivial⟩

/-- `x` of a unit worth `p`, in a unit worth `q`. -/
def convert (p q x : ℚ) : ℚ := x * p / q

/-- **Units (PROVED).** Converting there and back changes nothing, a detour through a third unit
changes nothing, and order is kept. -/
theorem convert_back {p q r : ℚ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (x y : ℚ) :
    convert q p (convert p q x) = x ∧ convert q r (convert p q x) = convert p r x ∧
      (convert p q x ≤ convert p q y ↔ x ≤ y) := by
  unfold convert
  refine ⟨by field_simp, by field_simp, ?_⟩
  rw [div_le_div_iff_of_pos_right hq, mul_le_mul_iff_left₀ hp]

/-- **NEGATIVE: whole units (PROVED).** Seven months are no whole number of years. In whole
numbers they become no year, and then no month. -/
theorem whole_units_NEGATIVE : (7 / 12) * 12 ≠ 7 ∧ convert 12 1 (convert 1 12 7) = 7 := by
  constructor
  · decide
  · norm_num [convert]

/-! ## Transcripts of any length -/

/-- A running commitment. Each new token is paired with the commitment so far, so a stream
can be checked as it comes. The newest token is first in the list. -/
def chain : List ℕ → ℕ
  | [] => 0
  | x :: l => Nat.pair x (chain l) + 1

/-- **A running commitment binds (PROVED).** Equal commitments mean equal transcripts, of
whatever length. And each step needs only the last commitment and the new token. -/
theorem chain_binds : Function.Injective chain ∧
    ∀ x l, chain (x :: l) = Nat.pair x (chain l) + 1 := by
  refine ⟨fun l => ?_, fun _ _ => rfl⟩
  induction l with
  | nil => intro l' h; cases l' with
    | nil => rfl
    | cons y l' => exact absurd h (Nat.succ_ne_zero _).symm
  | cons x l ih => intro l' h; cases l' with
    | nil => exact absurd h (Nat.succ_ne_zero _)
    | cons y l' =>
      obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.1 (Nat.succ_injective h)
      rw [h1, ih h2]

/-- **NEGATIVE: Stage 1926's packing (PROVED).** Two transcripts with the same number of steps
and different tokens have one commitment, and the check opens it to both. -/
theorem transcript_NEGATIVE : ∃ s s' : VerifiableAI.OutputTranscript, s ≠ s' ∧ s.steps = s'.steps ∧
    VerifiableAI.verifyTranscriptOpening (VerifiableAI.transcriptCommitment s) s' = true :=
  ⟨⟨[0, 100], 2⟩, ⟨[1, 0], 2⟩, by decide, rfl, by decide⟩

/-! ## Any number of domains -/

section Domains

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `b` is nowhere ahead of `a`. -/
def Leads (a b : ι → ℝ) : Prop := ∀ i, b i ≤ a i

/-- A ranking by weights on the domains, none negative. -/
def score (w a : ι → ℝ) : ℝ := ∑ i, w i * a i

/-- **Leading in all domains (PROVED).** One holder leads another in every domain exactly when
every ranking by weights puts it at least as high. -/
theorem leads_iff (a b : ι → ℝ) : Leads a b ↔ ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → score w b ≤ score w a := by
  refine ⟨fun h w hw => sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i), fun h i => ?_⟩
  have := h (fun j => if j = i then 1 else 0) fun j => by split_ifs <;> norm_num
  simpa [score] using this

/-- **Neither leads (PROVED).** Exactly then two rankings, with every weight above zero,
disagree about who comes first. So an index of power for such holders is a choice. -/
theorem incomparable_iff (a b : ι → ℝ) : (¬ Leads a b ∧ ¬ Leads b a) ↔
    ∃ w w' : ι → ℝ, (∀ i, 0 < w i) ∧ (∀ i, 0 < w' i) ∧ score w a < score w b ∧
      score w' b < score w' a := by
  have key : ∀ a b : ι → ℝ, ¬ Leads a b → ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ score w a < score w b := by
    intro a b h
    unfold Leads at h
    push Not at h
    obtain ⟨i, hi⟩ := h
    set R := ∑ j, |a j - b j| with hR
    have hR0 : 0 ≤ R := sum_nonneg fun j _ => abs_nonneg _
    set δ := (b i - a i) / (R + 1) with hδ
    have hδ0 : 0 < δ := div_pos (sub_pos.2 hi) (by linarith)
    refine ⟨fun j => δ + if j = i then 1 else 0, fun j => by dsimp only; split_ifs <;> linarith, ?_⟩
    have e : ∀ c : ι → ℝ, score (fun j => δ + if j = i then 1 else 0) c = δ * ∑ j, c j + c i := by
      intro c
      unfold score
      simp [add_mul, sum_add_distrib, mul_sum]
    rw [e, e]
    have h1 : ∑ j, a j - ∑ j, b j ≤ R := by
      rw [← sum_sub_distrib]
      exact sum_le_sum fun j _ => le_abs_self _
    have h2 : δ * (R + 1) = b i - a i := div_mul_cancel₀ _ (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h1 hδ0.le]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨w, hw, h⟩ := key a b h1
    obtain ⟨w', hw', h'⟩ := key b a h2
    exact ⟨w, w', hw, hw', h, h'⟩
  · rintro ⟨w, w', hw, hw', h, h'⟩
    exact ⟨fun hl => absurd ((leads_iff a b).1 hl w fun i => (hw i).le) (not_le.2 h),
      fun hl => absurd ((leads_iff b a).1 hl w' fun i => (hw' i).le) (not_le.2 h')⟩

end Domains

/-- **Witness (PROVED).** Stage 2014's bank and rule authority: neither leads, so weights rank
them both ways. -/
theorem holders_witness : ∃ w w' : Fin 3 → ℝ, (∀ i, 0 < w i) ∧ (∀ i, 0 < w' i) ∧
    score w ![3 / 5, 1 / 5, 1 / 5] < score w ![0, 0, 4 / 5] ∧
      score w' ![0, 0, 4 / 5] < score w' ![3 / 5, 1 / 5, 1 / 5] := by
  refine (incomparable_iff _ _).1 ⟨fun h => ?_, fun h => ?_⟩
  · have := h 2; norm_num at this
  · have := h 0; norm_num at this

end ManyAtATime

#print axioms ManyAtATime.many_items
#print axioms ManyAtATime.owed_act_clears
#print axioms ManyAtATime.series_iff
#print axioms ManyAtATime.parallel_iff
#print axioms ManyAtATime.versions_nested
#print axioms ManyAtATime.all_interoperable
#print axioms ManyAtATime.everybody_coherent
#print axioms ManyAtATime.change_splits
#print axioms ManyAtATime.order_matters_NEGATIVE
#print axioms ManyAtATime.compound_checked
#print axioms ManyAtATime.not_from_silence_NEGATIVE
#print axioms ManyAtATime.convert_back
#print axioms ManyAtATime.whole_units_NEGATIVE
#print axioms ManyAtATime.chain_binds
#print axioms ManyAtATime.transcript_NEGATIVE
#print axioms ManyAtATime.leads_iff
#print axioms ManyAtATime.incomparable_iff
#print axioms ManyAtATime.holders_witness
