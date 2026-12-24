/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import PrivateProofNoAssumption

/-!
# Private proofs for any finite statement, and for many proofs at once

`PrivateProofNoAssumption` proves one kind of statement: a sealed number is above a
threshold. Stages 1898, 1899, 1904, 1905, 1912, 1921 to 1928, 1944 and 1952 to 1960 need others:
parts of a credential, eligibility, a run of a model, ownership, a payment. All of them are
yes-or-no conditions on finitely many bits. This file covers them all with the same rounds,
and adds what Stage 1895 leaves open about many proofs at once.

## Results

- `any_statement` (**PROVED**): seal `k` bits, one seal for each. For every condition `φ` that
  some bits meet, there is a three-move round for "the sealed bits meet `φ`", with an honest
  prover for everybody who has such bits. So `sound_n` and `private_any` hold for it: a false
  statement passes `n` questions with chance at most `1 / 2 ^ n`, and a checker sees nothing
  it could not make itself.
- `seal_hides` (**PROVED**): a seal of one number looks exactly like a seal of any other, when
  the map has everything in its range. This holds for weights, inputs and outputs too.
- `many_at_once` (**PROVED**): `m` proofs of `n` questions each, run in any order. The cheat may
  let each message depend on every question of every other proof. The chance that some false
  statement passes is at most `m / 2 ^ n`.

## NEGATIVE

- `one_question_NEGATIVE`: the same question used for two false statements. The bound for two
  proofs with own questions fails: a cheat passes both with chance one half, not one quarter.
  So `many_at_once` bounds the sum and no product may be used.

## Limits

- `any_statement` lists all bits that meet the condition, so its length grows like `2 ^ k`. It
  shows that a proof exists, and it is not a short one. Short proofs need an assumption, and
  so do proofs in one message.
- Privacy of many proofs run at once against a dishonest checker is not proved. `private_any`
  is for one round.
- That the seals hold true figures is about the world, and stays open.
-/

namespace PrivateProofsForStages

open Finset PrivateProofNoAssumption InstitutionalAccessControl

variable {P Q : Prop} {A Z R R' : Type}

/-- A round for `P` serves for whatever follows from `P`. -/
def weaken (T : Round P A Z R) (h : P → Q) : Round Q A Z R :=
  { T with sound := fun a z z' h1 h2 => h (T.sound a z z' h1 h2) }

/-- And its honest prover too. -/
def weakenHonest {T : Round P A Z R} (H : Honest T R') (h : P → Q) : Honest (weaken T h) R' :=
  { H with eq := H.eq }

section Statement

variable {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype G] [DecidableEq G] [Fintype H]
  [DecidableEq H]

/-- The seals `C` open to the bits `b`. -/
def Opens (f : G →+ H) (h : H) {k : ℕ} (C : Fin k → H) (b : Fin k → Bool) : Prop :=
  ∃ v : Fin k → G, ∀ i, C i = sealed f h (b i).toNat (v i)

omit [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H] in
theorem opens_of (f : G →+ H) (h : H) {k : ℕ} (C : Fin k → H) (b : Fin k → Bool)
    (hb : ∀ i, ∃ w, f w = C i - (b i).toNat • h) : Opens f h C b := by
  choose v hv using hb
  exact ⟨v, fun i => by unfold sealed; rw [hv]; abel⟩

omit [Fintype H] in
/-- One of the listed openings. -/
theorem any_of (f : G →+ H) (h : H) {k : ℕ} (C : Fin k → H) (b₀ : Fin k → Bool)
    (L : List (Fin k → Bool)) : ∃ (A Z R : Type) (_ : Fintype R) (_ : DecidableEq A)
      (_ : DecidableEq Z) (_ : DecidableEq R) (T : Round (∃ b ∈ b₀ :: L, Opens f h C b) A Z R),
      ∀ b ∈ b₀ :: L, Opens f h C b → ∃ (R' : Type) (_ : Fintype R'), Nonempty (Honest T R') := by
  have hon : ∀ b : Fin k → Bool, Opens f h C b →
      ∀ i, ∃ w, f w = C i - (b i).toNat • h := fun b ⟨v, hv⟩ i => ⟨v i, by
    rw [hv]; unfold sealed; abel⟩
  induction L generalizing b₀ with
  | nil =>
    refine ⟨_, _, _, inferInstance, inferInstance, inferInstance, inferInstance,
      weaken (all fun i => linear f (C i - (b₀ i).toNat • h))
        fun hb => ⟨b₀, List.mem_cons_self, opens_of f h C b₀ hb⟩, fun b hb ho => ?_⟩
    obtain rfl : b = b₀ := by simpa using hb
    choose w hw using hon b ho
    exact ⟨_, inferInstance, ⟨weakenHonest (allHonest fun i => linearHonest f (hw i)) _⟩⟩
  | cons b₁ L ih =>
    obtain ⟨A, Z, R, _, _, _, _, T, hT⟩ := ih b₁
    refine ⟨_, _, _, inferInstance, inferInstance, inferInstance, inferInstance,
      weaken (either (all fun i => linear f (C i - (b₀ i).toNat • h)) T) ?_, fun b hb ho => ?_⟩
    · rintro (hb | ⟨b, hb, ho⟩)
      · exact ⟨b₀, List.mem_cons_self, opens_of f h C b₀ hb⟩
      · exact ⟨b, List.mem_cons_of_mem _ hb, ho⟩
    · rcases List.mem_cons.1 hb with rfl | hb
      · choose w hw using hon b ho
        exact ⟨_, inferInstance,
          ⟨weakenHonest (eitherLeft T (allHonest fun i => linearHonest f (hw i))) _⟩⟩
      · obtain ⟨R', _, ⟨H'⟩⟩ := hT b hb ho
        exact ⟨_, inferInstance, ⟨weakenHonest (eitherRight _ H') _⟩⟩

omit [Fintype H] in
/-- **Any finite statement (PROVED).** The round is fixed by the seals and the condition. Who
has bits that open the seals and meet the condition can follow it. A false statement is
caught, and what a checker sees has the law of what it can make by itself. -/
theorem any_statement (f : G →+ H) (h : H) {k : ℕ} (C : Fin k → H) (φ : (Fin k → Bool) → Prop)
    [DecidablePred φ] (hφ : ∃ b, φ b) :
    ∃ (A Z R : Type) (_ : Fintype R) (_ : DecidableEq A) (_ : DecidableEq Z) (_ : DecidableEq R)
      (T : Round (∃ b, φ b ∧ Opens f h C b) A Z R),
      (∀ b, φ b → Opens f h C b → ∃ (R' : Type) (_ : Fintype R') (H' : Honest T R'),
        (∀ r c, T.ok (H'.com r) c (H'.ans r c) = true) ∧
        ∀ (v : A → Bool) (D : A × Bool × Z → Bool),
          (univ.filter fun r => D (seen H' v r) = true).card
            = ((right T v).filter fun s => D (made T s) = true).card) ∧
      ((¬ ∃ b, φ b ∧ Opens f h C b) → ∀ (p : Prover A Z) (n : ℕ),
        probEvent (runs n) (accepted T p) ≤ 1 / 2 ^ n) := by
  have hmem : ∀ b, b ∈ (univ.filter φ).toList ↔ φ b := fun b => by simp
  rcases hL : (univ.filter φ).toList with _ | ⟨b₀, L⟩
  · obtain ⟨b, hb⟩ := hφ
    exact absurd ((hmem b).2 hb) (by simp [hL])
  rw [hL] at hmem
  obtain ⟨A, Z, R, i1, i2, i3, i4, T, hT⟩ := any_of f h C b₀ L
  refine ⟨A, Z, R, i1, i2, i3, i4, weaken T fun ⟨b, hb, ho⟩ => ⟨b, (hmem b).1 hb, ho⟩,
    fun b hb ho => ?_, fun hn p n => sound_n _ hn p n⟩
  obtain ⟨R', i, ⟨H'⟩⟩ := hT b ((hmem b).2 hb) ho
  exact ⟨R', i, weakenHonest H' _, fun r c => complete _ r c, fun v D => private_any _ v D⟩

omit [Fintype H] [DecidableEq G] in
/-- **A seal hides (PROVED).** As many random parts give the seal `C` for one number as for any
other. -/
theorem seal_hides {f : G →+ H} (hf : Function.Surjective f) (h C : H) (q q' : ℕ) :
    (univ.filter fun r => sealed f h q r = C).card
      = (univ.filter fun r => sealed f h q' r = C).card := by
  obtain ⟨w, hw⟩ := hf (q • h - q' • h)
  refine card_equiv (Equiv.addRight w) fun r => ?_
  have e : sealed f h q' (r + w) = sealed f h q r := by
    unfold sealed; rw [map_add, hw]; abel
  rw [mem_filter, mem_filter, Equiv.coe_addRight, e]
  simp

end Statement

/-! ## Many proofs at once -/

section Many

variable {m : ℕ} {S : Fin m → Prop}

/-- **Many proofs at once (PROVED).** In proof `j` the cheat is `p j o`, where `o` are all the
questions of the other proofs. Count the ways to ask all questions. Those in which a false
statement passes are at most a part `m / 2 ^ n` of them. -/
theorem many_at_once (n : ℕ) (T : ∀ j, Round (S j) A Z R)
    (p : ∀ j, ({i // i ≠ j} → Fin n → Bool) → Prover A Z) [∀ j, Decidable (S j)] :
    (univ.filter fun q : Fin m → Fin n → Bool => ∃ j, ¬ S j ∧
        accepted (T j) (p j fun i => q i) (List.ofFn (q j)) = true).card * 2 ^ n
      ≤ m * Fintype.card (Fin m → Fin n → Bool) := by
  have key : ∀ j, ¬ S j → (univ.filter fun q : Fin m → Fin n → Bool =>
      accepted (T j) (p j fun i => q i) (List.ofFn (q j)) = true).card * 2 ^ n
        ≤ Fintype.card (Fin m → Fin n → Bool) := by
    intro j hj
    have h1 : (univ.filter fun q : Fin m → Fin n → Bool =>
        accepted (T j) (p j fun i => q i) (List.ofFn (q j)) = true).card
          ≤ Fintype.card ({i // i ≠ j} → Fin n → Bool) := by
      refine card_le_card_of_injOn (fun q i => q i) (fun _ _ => mem_univ _) ?_
      intro q hq q' hq' e
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hq hq'
      have e' : (fun i : {i // i ≠ j} => q i) = fun i : {i // i ≠ j} => q' i := e
      rw [← e'] at hq'
      have h2 := List.ofFn_injective (at_most_one (T j) hj _ (by simp) hq hq')
      funext i
      by_cases hi : i = j
      · subst hi; exact h2
      · exact congrFun e' ⟨i, hi⟩
    have h3 : Fintype.card (Fin m → Fin n → Bool)
        = 2 ^ n * Fintype.card ({i // i ≠ j} → Fin n → Bool) := by
      rw [Fintype.card_congr (Equiv.funSplitAt j (Fin n → Bool)), Fintype.card_prod]
      simp
    rw [h3, mul_comm]
    exact Nat.mul_le_mul_left _ h1
  have h4 : (univ.filter fun q : Fin m → Fin n → Bool => ∃ j, ¬ S j ∧
      accepted (T j) (p j fun i => q i) (List.ofFn (q j)) = true)
        ⊆ (univ.filter fun j => ¬ S j).biUnion fun j => univ.filter fun q : Fin m → Fin n → Bool =>
          accepted (T j) (p j fun i => q i) (List.ofFn (q j)) = true := by
    intro q hq
    simp only [mem_filter, mem_univ, true_and, mem_biUnion] at hq ⊢
    exact hq
  calc _ ≤ (∑ j ∈ univ.filter (fun j => ¬ S j), (univ.filter fun q : Fin m → Fin n → Bool =>
          accepted (T j) (p j fun i => q i) (List.ofFn (q j)) = true).card) * 2 ^ n :=
        Nat.mul_le_mul_right _ ((card_le_card h4).trans card_biUnion_le)
    _ ≤ ∑ j ∈ univ.filter (fun j => ¬ S j), Fintype.card (Fin m → Fin n → Bool) := by
        rw [sum_mul]
        exact sum_le_sum fun j hj => key j (mem_filter.1 hj).2
    _ ≤ m * Fintype.card (Fin m → Fin n → Bool) := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (by simp))

/-- **NEGATIVE: one question for two proofs (PROVED).** A round for a false statement: the
answer must be the question, and the first message says which question is expected. A
cheat who guesses passes for one question in two. Two proofs that share the question pass
together for one in two as well, and not for one in four. -/
theorem one_question_NEGATIVE : ∃ T : Round False Bool Unit Unit, ∃ p : Prover Bool Unit,
    Fintype.card Bool <
      (univ.filter fun c : Bool => accepted T p [c] = true ∧ accepted T p [c] = true).card * 4 := by
  let T : Round False Bool Unit Unit :=
    { ok := fun a c _ => a == c
      sound := fun a _ _ h h' => by cases a <;> simp at h h'
      sim := fun _ c => (c, ())
      sim_ok := fun _ c => by simp }
  exact ⟨T, ⟨fun _ => true, fun _ _ => ()⟩, by decide⟩

end Many

end PrivateProofsForStages

#print axioms PrivateProofsForStages.any_of
#print axioms PrivateProofsForStages.any_statement
#print axioms PrivateProofsForStages.seal_hides
#print axioms PrivateProofsForStages.many_at_once
#print axioms PrivateProofsForStages.one_question_NEGATIVE
