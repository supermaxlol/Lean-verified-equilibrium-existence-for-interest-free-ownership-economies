/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CryptographicAssumptionRegistry1896

/-!
# A concrete private proof that needs no assumption

Stages 1889 to 1896 define what a private proof should do, and say that no
concrete one is given there. Their toy systems are either not private or not
sound. This file gives one, in three moves and with no unproved assumption.

A person has put a number in a sealed form: `C = q • h + f r`, where `f` is an
additive map of finite groups, `h` a public element and `r` a random seal. They
prove that the number in it is at least a threshold, and show nothing else.

## Results

- `at_most_one` (**PROVED**): if the statement is false, then of all runs of `n`
  questions at most one is accepted, whatever the prover does, with unlimited
  computing power and seeing earlier questions. So the chance is at most
  `1 / 2 ^ n` (`sound_n`).
- `two_runs_tell` (**PROVED**): whoever could pass two different runs has shown
  the statement true.
- `private_any` (**PROVED**): for any checker, honest or not, what it sees in a
  round has exactly the law of what it can make by itself with one guess. The
  guess is right with chance one half (`guess_half`).
- `range_true`, `rangeP`, `rangeHonest` (**PROVED**): all of this for the statement
  "the sealed number is the threshold plus a number below `2 ^ k`".
- `seal_opens_twice` (**PROVED**): two openings of one seal to different numbers
  solve a named equation in the group. So sealing is as firm as that equation is
  hard. That it is hard is an assumption, and is not proved here.

## NEGATIVE

- `hide_not_bind_NEGATIVE`: no scheme hides perfectly and binds at the same time.
  The gap named at Stage 1890 can't be closed without an assumption.
- `known_question_NEGATIVE`: a prover who knows the question beforehand passes for
  a false statement.
- `interface_trivial_NEGATIVE`: the relation of Stage 1891 lets the prover choose
  the evidence. A statement is valid there exactly when the checker has access. So
  an empty proof is complete, sound and private in the sense of Stages 1892 to
  1894, and those three together do not say that the evidence exists.

## Limits

- The proof is a conversation. Making it one message needs an assumption about a
  hash function.
- Nothing says that the sealed number is true of the world, or who sealed it.
- Groups in which the equation is hard are not given. Privacy and soundness do
  not need one. Only the firmness of the seal does.
-/

namespace PrivateProofNoAssumption

open Finset InstitutionalAccessControl

/-! ## Three-move proofs -/

/-- **One round for the statement `P`**: the prover sends `a`, the checker asks a
yes-or-no question, the prover answers. Answers to both questions after one first
message show that `P` is true. `sim` makes a round from a guess of the question,
with no secret. -/
structure Round (P : Prop) (A Z R : Type) where
  ok : A → Bool → Z → Bool
  sound : ∀ a z z', ok a false z = true → ok a true z' = true → P
  sim : R → Bool → A × Z
  sim_ok : ∀ s c, ok (sim s c).1 c (sim s c).2 = true

/-- **An honest prover**: its first message and its answers, and for each question a
matching of its random choices with those of `sim` under which both make the same
round. -/
structure Honest {P : Prop} {A Z R : Type} (T : Round P A Z R) (R' : Type) where
  com : R' → A
  ans : R' → Bool → Z
  same : Bool → R' ≃ R
  eq : ∀ r c, T.sim (same c r) c = (com r, ans r c)

variable {P : Prop} {A Z R R' : Type}

/-- **An honest prover is always accepted (PROVED).** -/
theorem complete {T : Round P A Z R} (H : Honest T R') (r : R') (c : Bool) :
    T.ok (H.com r) c (H.ans r c) = true := by
  have := T.sim_ok (H.same c r) c
  rwa [H.eq] at this

/-! ## Many rounds against any prover -/

/-- A prover, honest or not: its next message and answer may depend on all earlier
questions. -/
structure Prover (A Z : Type) where
  com : List Bool → A
  ans : List Bool → Bool → Z

/-- The run with these questions is accepted. The last question comes first. -/
def accepted (T : Round P A Z R) (p : Prover A Z) : List Bool → Bool
  | [] => true
  | c :: l => T.ok (p.com l) c (p.ans l c) && accepted T p l

/-- **Two different accepted runs of the same length show the statement (PROVED).** -/
theorem two_runs_tell (T : Round P A Z R) (p : Prover A Z) : ∀ l l' : List Bool,
    l.length = l'.length → accepted T p l = true → accepted T p l' = true → l ≠ l' → P
  | [], [], _, _, _, hne => absurd rfl hne
  | [], _ :: _, h, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _ => by simp at h
  | c :: l, c' :: l', h, h1, h2, hne => by
    simp only [accepted, Bool.and_eq_true] at h1 h2
    by_cases hl : l = l'
    · subst hl
      cases c <;> cases c'
      · exact absurd rfl hne
      · exact T.sound _ _ _ h1.1 h2.1
      · exact T.sound _ _ _ h2.1 h1.1
      · exact absurd rfl hne
    · exact two_runs_tell T p l l' (by simpa using h) h1.2 h2.2 hl

/-- **A false statement passes at most one run of questions (PROVED).** -/
theorem at_most_one (T : Round P A Z R) (hP : ¬ P) (p : Prover A Z) {l l' : List Bool}
    (h : l.length = l'.length) (h1 : accepted T p l = true) (h2 : accepted T p l' = true) :
    l = l' := by
  by_contra hne
  exact hP (two_runs_tell T p l l' h h1 h2 hne)

/-- All runs of `n` questions. -/
def runs : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (runs n).map (false :: ·) ++ (runs n).map (true :: ·)

theorem runs_length : ∀ n, (runs n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by simp only [runs, List.length_append, List.length_map, runs_length n]; ring

theorem mem_runs : ∀ {n : ℕ} {l : List Bool}, l ∈ runs n → l.length = n
  | 0, l, h => by simp [runs] at h; simp [h]
  | n + 1, l, h => by
    simp only [runs, List.mem_append, List.mem_map] at h
    rcases h with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩ <;> simp [mem_runs hm]

theorem runs_nodup : ∀ n, (runs n).Nodup
  | 0 => by simp [runs]
  | n + 1 => by
    refine List.Nodup.append ((runs_nodup n).map fun _ _ h => (List.cons.inj h).2)
      ((runs_nodup n).map fun _ _ h => (List.cons.inj h).2) ?_
    intro l h1 h2
    simp only [List.mem_map] at h1 h2
    obtain ⟨m, -, rfl⟩ := h1
    obtain ⟨m', -, h⟩ := h2
    exact absurd (List.cons.inj h).1 (by decide)

/-- **The chance that a false statement passes `n` rounds is at most `1 / 2 ^ n`
(PROVED)**, against any prover. Chances are counted as at Stage 1889. -/
theorem sound_n (T : Round P A Z R) (hP : ¬ P) (p : Prover A Z) (n : ℕ) :
    probEvent (runs n) (accepted T p) ≤ 1 / 2 ^ n := by
  unfold probEvent
  rw [runs_length]
  have h1 : ((runs n).filter (accepted T p)).length ≤ 1 := by
    rcases hl : (runs n).filter (accepted T p) with _ | ⟨x, _ | ⟨y, t⟩⟩
    · simp
    · simp
    · exfalso
      have hx : x ∈ (runs n).filter (accepted T p) := by rw [hl]; simp
      have hy : y ∈ (runs n).filter (accepted T p) := by rw [hl]; simp
      have hnd := (runs_nodup n).filter (accepted T p)
      rw [hl] at hnd
      rw [List.mem_filter] at hx hy
      have := at_most_one T hP p ((mem_runs hx.1).trans (mem_runs hy.1).symm) hx.2 hy.2
      rw [this] at hnd
      simp at hnd
  have h2 : (((runs n).filter (accepted T p)).length : Rat) ≤ 1 := by exact_mod_cast h1
  push_cast
  gcongr

/-! ## Privacy against any checker -/

section Privacy

variable [Fintype R] [Fintype R'] [DecidableEq R] [DecidableEq A] [DecidableEq Z]

/-- What a checker with question rule `v` sees of an honest prover. -/
def seen {T : Round P A Z R} (H : Honest T R') (v : A → Bool) (r : R') : A × Bool × Z :=
  (H.com r, v (H.com r), H.ans r (v (H.com r)))

/-- The guesses that turn out right. -/
def right (T : Round P A Z R) (v : A → Bool) : Finset (R × Bool) :=
  univ.filter fun s => v (T.sim s.1 s.2).1 = s.2

/-- What a checker makes by itself: it guesses the question and uses `sim`. -/
def made (T : Round P A Z R) (s : R × Bool) : A × Bool × Z :=
  ((T.sim s.1 s.2).1, s.2, (T.sim s.1 s.2).2)

omit [DecidableEq R] [DecidableEq A] [DecidableEq Z] [Fintype R'] in
/-- **Privacy against any checker (PROVED).** The rounds an honest prover shows
correspond one to one with the right guesses, and each looks exactly the same. So
whatever set of rounds one asks about, the two counts are equal. No secret enters
`made`. -/
theorem private_any [Fintype R'] {T : Round P A Z R} (H : Honest T R') (v : A → Bool)
    (D : A × Bool × Z → Bool) :
    (univ.filter fun r => D (seen H v r) = true).card
      = ((right T v).filter fun s => D (made T s) = true).card := by
  have key : ∀ r, made T (H.same (v (H.com r)) r, v (H.com r)) = seen H v r := fun r => by
    unfold made seen; simp only [H.eq]
  refine card_bij (fun r _ => (H.same (v (H.com r)) r, v (H.com r))) (fun r hr => ?_)
    (fun r _ r' _ h => ?_) fun s hs => ?_
  · rw [mem_filter] at hr ⊢
    refine ⟨?_, by rw [key]; exact hr.2⟩
    unfold right
    rw [mem_filter]
    exact ⟨mem_univ _, by simp only [H.eq]⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [← h2] at h1
    exact (H.same _).injective h1
  · unfold right at hs
    rw [mem_filter, mem_filter] at hs
    have h1 := H.eq ((H.same s.2).symm s.1) s.2
    rw [Equiv.apply_symm_apply] at h1
    have h2 : v (H.com ((H.same s.2).symm s.1)) = s.2 := by
      have := hs.1.2; rw [h1] at this; exact this
    refine ⟨(H.same s.2).symm s.1, ?_, ?_⟩
    · rw [mem_filter, ← key, h2, Equiv.apply_symm_apply]
      exact ⟨mem_univ _, hs.2⟩
    · rw [h2, Equiv.apply_symm_apply]

omit [DecidableEq R] [DecidableEq A] [DecidableEq Z] in
/-- **One guess in two is right (PROVED)**, whatever the checker's rule, so it makes
such a round in two tries on average. -/
theorem guess_half {T : Round P A Z R} (H : Honest T R') (v : A → Bool) :
    2 * (right T v).card = Fintype.card (R × Bool) := by
  have h := private_any H v fun _ => true
  simp only [filter_true, card_univ] at h
  rw [← h, Fintype.card_congr (H.same true), Fintype.card_prod, Fintype.card_bool, mul_comm]

end Privacy

/-! ## The basic round: a secret behind an additive map -/

section Linear

variable {G H : Type} [AddCommGroup G] [AddCommGroup H] [DecidableEq H]

/-- `c` times `x`, for a question `c`. -/
def times {M : Type} [AddCommGroup M] (c : Bool) (x : M) : M := if c then x else 0

/-- **"I know a `w` with `f w = x`."** -/
def linear (f : G →+ H) (x : H) : Round (∃ w, f w = x) H G G where
  ok a c z := f z == a + times c x
  sound a z z' h h' := ⟨z' - z, by
    simp only [times, beq_iff_eq] at h h'
    rw [map_sub, h, h']; simp⟩
  sim z c := (f z - times c x, z)
  sim_ok z c := by simp

/-- The honest prover, from the secret. -/
def linearHonest (f : G →+ H) {x : H} {w : G} (hw : f w = x) : Honest (linear f x) G where
  com r := f r
  ans r c := r + times c w
  same c := Equiv.addRight (times c w)
  eq r c := by
    subst hw
    cases c <;> simp [linear, times]

end Linear

/-! ## Either, and all -/

section Either

variable {P₀ P₁ : Prop} {A₀ A₁ Z₀ Z₁ R₀ R₁ : Type}

/-- **"One of the two holds"**, without saying which. The prover splits the
question in two parts and answers each. -/
def either (T₀ : Round P₀ A₀ Z₀ R₀) (T₁ : Round P₁ A₁ Z₁ R₁) :
    Round (P₀ ∨ P₁) (A₀ × A₁) (Bool × Z₀ × Z₁) (Bool × R₀ × R₁) where
  ok a c z := T₀.ok a.1 z.1 z.2.1 && T₁.ok a.2 (xor c z.1) z.2.2
  sound := by
    rintro a ⟨b, z₀, z₁⟩ ⟨b', z₀', z₁'⟩ h h'
    simp only [Bool.and_eq_true] at h h'
    cases b <;> cases b' <;> simp only [Bool.xor_false, Bool.xor_true, Bool.not_false,
      Bool.not_true] at h h'
    · exact Or.inr (T₁.sound _ _ _ h.2 h'.2)
    · exact Or.inl (T₀.sound _ _ _ h.1 h'.1)
    · exact Or.inl (T₀.sound _ _ _ h'.1 h.1)
    · exact Or.inr (T₁.sound _ _ _ h'.2 h.2)
  sim s c := (((T₀.sim s.2.1 s.1).1, (T₁.sim s.2.2 (xor c s.1)).1),
    (s.1, (T₀.sim s.2.1 s.1).2, (T₁.sim s.2.2 (xor c s.1)).2))
  sim_ok s c := by simp [T₀.sim_ok, T₁.sim_ok]

/-- The prover who knows the first. It picks the second part of the question. -/
def eitherLeft {T₀ : Round P₀ A₀ Z₀ R₀} (T₁ : Round P₁ A₁ Z₁ R₁) {R' : Type}
    (H : Honest T₀ R') : Honest (either T₀ T₁) (Bool × R' × R₁) where
  com r := (H.com r.2.1, (T₁.sim r.2.2 r.1).1)
  ans r c := (xor c r.1, H.ans r.2.1 (xor c r.1), (T₁.sim r.2.2 r.1).2)
  same c :=
    { toFun := fun r => (xor c r.1, H.same (xor c r.1) r.2.1, r.2.2)
      invFun := fun s => (xor c s.1, (H.same s.1).symm s.2.1, s.2.2)
      left_inv := fun r => by simp
      right_inv := fun s => by simp }
  eq r c := by
    simp only [either, Equiv.coe_fn_mk, H.eq, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

/-- The prover who knows the second. It picks the first part of the question. -/
def eitherRight (T₀ : Round P₀ A₀ Z₀ R₀) {T₁ : Round P₁ A₁ Z₁ R₁} {R' : Type}
    (H : Honest T₁ R') : Honest (either T₀ T₁) (Bool × R₀ × R') where
  com r := ((T₀.sim r.2.1 r.1).1, H.com r.2.2)
  ans r c := (r.1, (T₀.sim r.2.1 r.1).2, H.ans r.2.2 (xor c r.1))
  same c :=
    { toFun := fun r => (r.1, r.2.1, H.same (xor c r.1) r.2.2)
      invFun := fun s => (s.1, s.2.1, (H.same (xor c s.1)).symm s.2.2)
      left_inv := fun r => by simp
      right_inv := fun s => by simp }
  eq r c := by simp only [either, Equiv.coe_fn_mk, H.eq]

end Either

section All

variable {k : ℕ} {Q : Fin k → Prop}

/-- **"All of these hold"**, with one question for all. -/
def all (T : ∀ i, Round (Q i) A Z R) : Round (∀ i, Q i) (Fin k → A) (Fin k → Z) (Fin k → R) where
  ok a c z := decide (∀ i, (T i).ok (a i) c (z i) = true)
  sound _ _ _ h h' i := (T i).sound _ _ _ (of_decide_eq_true h i) (of_decide_eq_true h' i)
  sim s c := (fun i => ((T i).sim (s i) c).1, fun i => ((T i).sim (s i) c).2)
  sim_ok _ _ := decide_eq_true fun i => (T i).sim_ok _ _

/-- The honest prover of all, from one for each. -/
def allHonest {T : ∀ i, Round (Q i) A Z R} (H : ∀ i, Honest (T i) R') :
    Honest (all T) (Fin k → R') where
  com r i := (H i).com (r i)
  ans r c i := (H i).ans (r i) c
  same c := Equiv.piCongrRight fun i => (H i).same c
  eq r c := by
    simp only [all, Equiv.piCongrRight_apply, Pi.map_apply, (H _).eq]

/-- **Two statements together**, with one question. -/
def both {P₀ P₁ : Prop} {A₀ A₁ Z₀ Z₁ R₀ R₁ : Type} (T₀ : Round P₀ A₀ Z₀ R₀)
    (T₁ : Round P₁ A₁ Z₁ R₁) : Round (P₀ ∧ P₁) (A₀ × A₁) (Z₀ × Z₁) (R₀ × R₁) where
  ok a c z := T₀.ok a.1 c z.1 && T₁.ok a.2 c z.2
  sound a z z' h h' := by
    simp only [Bool.and_eq_true] at h h'
    exact ⟨T₀.sound _ _ _ h.1 h'.1, T₁.sound _ _ _ h.2 h'.2⟩
  sim s c := (((T₀.sim s.1 c).1, (T₁.sim s.2 c).1), ((T₀.sim s.1 c).2, (T₁.sim s.2 c).2))
  sim_ok s c := by simp [T₀.sim_ok, T₁.sim_ok]

/-- The honest prover of both. -/
def bothHonest {P₀ P₁ : Prop} {A₀ A₁ Z₀ Z₁ R₀ R₁ R₀' R₁' : Type} {T₀ : Round P₀ A₀ Z₀ R₀}
    {T₁ : Round P₁ A₁ Z₁ R₁} (H₀ : Honest T₀ R₀') (H₁ : Honest T₁ R₁') :
    Honest (both T₀ T₁) (R₀' × R₁') where
  com r := (H₀.com r.1, H₁.com r.2)
  ans r c := (H₀.ans r.1 c, H₁.ans r.2 c)
  same c := (H₀.same c).prodCongr (H₁.same c)
  eq r c := by simp [both, H₀.eq, H₁.eq]

/-- The same round for a statement that follows. -/
def Round.weaken {P P' : Prop} (T : Round P A Z R) (h : P → P') : Round P' A Z R where
  ok := T.ok
  sound a z z' h1 h2 := h (T.sound a z z' h1 h2)
  sim := T.sim
  sim_ok := T.sim_ok

/-- An honest prover serves the weaker statement too. -/
def Honest.weaken {P P' : Prop} {T : Round P A Z R} (H : Honest T R') (h : P → P') :
    Honest (T.weaken h) R' := ⟨H.com, H.ans, H.same, H.eq⟩

end All

/-! ## A sealed number is at least a threshold -/

section Range

variable {G H : Type} [AddCommGroup G] [AddCommGroup H] [DecidableEq H] {k : ℕ}

/-- The seal: number `q` with random part `r`. -/
def sealed (f : G →+ H) (h : H) (q : ℕ) (r : G) : H := q • h + f r

/-- The number with these binary digits. -/
def number (b : Fin k → Bool) : ℕ := ∑ i : Fin k, 2 ^ (i : ℕ) * (b i).toNat

theorem number_lt : ∀ {k : ℕ} (b : Fin k → Bool), number b < 2 ^ k
  | 0, b => by simp [number]
  | k + 1, b => by
    have h1 := number_lt fun i : Fin k => b i.castSucc
    unfold number at h1 ⊢
    dsimp only at h1
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have : (b (Fin.last k)).toNat ≤ 1 := Bool.toNat_le _
    have := Nat.mul_le_mul_left (2 ^ k) this
    rw [pow_succ]; omega

/-- What each digit's seal says: it holds a zero or a one. And the digits' seals,
weighted, are the seal of the number less the threshold. -/
def Says (f : G →+ H) (h : H) (t : ℕ) (C : H) (D : Fin k → H) : Prop :=
  (∀ i, (∃ w, f w = D i) ∨ ∃ w, f w = D i - h) ∧
    ∃ w, f w = C - t • h - ∑ i : Fin k, 2 ^ (i : ℕ) • D i

omit [DecidableEq H] in
/-- **What is proved about the number (PROVED).** The seal opens to the threshold
plus a number below `2 ^ k`. -/
theorem range_true {f : G →+ H} {h : H} {t : ℕ} {C : H} {D : Fin k → H} (hs : Says f h t C D) :
    ∃ q r, t ≤ q ∧ q < t + 2 ^ k ∧ C = sealed f h q r := by
  classical
  obtain ⟨hd, w, hw⟩ := hs
  have h1 : ∀ i, ∃ (b : Bool) (v : G), D i = b.toNat • h + f v := fun i => by
    rcases hd i with ⟨v, hv⟩ | ⟨v, hv⟩
    · exact ⟨false, v, by simp [hv]⟩
    · exact ⟨true, v, by simp [hv]⟩
  choose b v hb using h1
  refine ⟨t + number b, w + ∑ i : Fin k, 2 ^ (i : ℕ) • v i, Nat.le_add_right _ _,
    Nat.add_lt_add_left (number_lt b) _, ?_⟩
  have e : ∑ i : Fin k, 2 ^ (i : ℕ) • D i = number b • h + f (∑ i : Fin k, 2 ^ (i : ℕ) • v i) := by
    unfold number
    rw [sum_smul, map_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [hb i, smul_add, map_nsmul, mul_smul]
  unfold sealed
  rw [map_add, hw, e, add_smul]; abel

/-- The first messages of the proof. -/
abbrev Msg (H : Type) (k : ℕ) := (Fin k → H × H) × H
/-- The answers of the proof. -/
abbrev Ans (G : Type) (k : ℕ) := (Fin k → Bool × G × G) × G

/-- **The round for "the sealed number is at least `t`"**, given the digits' seals. -/
def rangeP (f : G →+ H) (h : H) (t : ℕ) (C : H) (D : Fin k → H) :
    Round (∃ q r, t ≤ q ∧ q < t + 2 ^ k ∧ C = sealed f h q r) (Msg H k) (Ans G k) (Ans G k) :=
  (both (all fun i => either (linear f (D i)) (linear f (D i - h)))
    (linear f (C - t • h - ∑ i : Fin k, 2 ^ (i : ℕ) • D i))).weaken range_true

/-- **The honest prover (PROVED)**: from the digits of the number less the threshold and
the seals' random parts it makes the digits' seals and passes every round. -/
def rangeHonest (f : G →+ H) (h : H) (t : ℕ) (b : Fin k → Bool) (r : G) (v : Fin k → G) :
    Honest (rangeP f h t (sealed f h (t + number b) r) fun i => sealed f h (b i).toNat (v i))
      (Ans G k) := by
  refine Honest.weaken (bothHonest (allHonest fun i => ?_)
    (linearHonest f (w := r - ∑ i : Fin k, 2 ^ (i : ℕ) • v i) ?_)) range_true
  · by_cases hb : b i = true
    · exact eitherRight _ (linearHonest f (w := v i) (by simp [sealed, hb]))
    · exact eitherLeft _ (linearHonest f (w := v i) (by simp [sealed, Bool.eq_false_iff.2 hb]))
  · have e : ∑ i : Fin k, 2 ^ (i : ℕ) • sealed f h (b i).toNat (v i)
        = number b • h + f (∑ i : Fin k, 2 ^ (i : ℕ) • v i) := by
      unfold number sealed
      rw [sum_smul, map_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by rw [smul_add, map_nsmul, mul_smul]
    rw [e, map_sub]
    unfold sealed
    rw [add_smul]; abel

omit [DecidableEq H] in
/-- **Two openings of one seal solve an equation (PROVED).** If a seal opens to two
numbers, then their difference times `h` is an image under `f`, and the difference
of the random parts is a solution. -/
theorem seal_opens_twice {f : G →+ H} {h : H} {q q' : ℕ} {r r' : G}
    (e : sealed f h q r = sealed f h q' r') : f (r - r') = (q' : ℤ) • h - (q : ℤ) • h := by
  unfold sealed at e
  rw [map_sub, natCast_zsmul, natCast_zsmul]
  have : f r = q' • h + f r' - q • h := by rw [← e]; abel
  rw [this]; abel

end Range

/-! ## Witness -/

/-- **Witness (PROVED).** Numbers modulo 15, the map "times three", `h = 1`, and a
herd of twelve against a threshold of ten. The prover passes every round. With the
threshold of the same seal raised above what it holds, no honest digits exist: a
seal of twelve can't be shown to hold thirteen or fourteen, and a cheat passes ten
rounds with chance below one in a thousand. -/
theorem range_witness :
    (∀ r c, (rangeP (k := 2) (AddMonoidHom.mulLeft (3 : ZMod 15)) 1 10
        (sealed (AddMonoidHom.mulLeft (3 : ZMod 15)) 1 (10 + number ![false, true]) 4)
        fun i => sealed (AddMonoidHom.mulLeft (3 : ZMod 15)) 1 (![false, true] i).toNat (![5, 7] i)).ok
      ((rangeHonest (AddMonoidHom.mulLeft (3 : ZMod 15)) 1 10 ![false, true] 4 ![5, 7]).com r) c
      ((rangeHonest (AddMonoidHom.mulLeft (3 : ZMod 15)) 1 10 ![false, true] 4 ![5, 7]).ans r c)
        = true) ∧
    10 + number ![false, true] = 12 ∧
    ∀ (D : Fin 1 → ZMod 15) (p : Prover (Msg (ZMod 15) 1) (Ans (ZMod 15) 1)),
      probEvent (runs 10) (accepted (rangeP (AddMonoidHom.mulLeft (3 : ZMod 15)) 1 13
        (sealed (AddMonoidHom.mulLeft (3 : ZMod 15)) 1 12 4) D) p) < 1 / 1000 := by
  refine ⟨fun r c => complete _ r c, by decide, fun D p => ?_⟩
  refine (sound_n _ ?_ p 10).trans_lt (by norm_num)
  rintro ⟨q, r, h1, h2, h3⟩
  have hq : q = 13 ∨ q = 14 := by omega
  revert h3
  rcases hq with rfl | rfl
  · revert r; decide
  · revert r; decide

/-! ## NEGATIVE -/

/-- **NEGATIVE: nothing hides perfectly and binds (PROVED).** Take any scheme of Stage
1890 whose honest openings verify and that hides perfectly over its random choices.
Then every seal made from those choices opens to every other message too, so the
scheme is not binding once there are two messages. -/
theorem hide_not_bind_NEGATIVE {Msg Rand Com : Type} [DecidableEq Com]
    (s : CommitmentScheme Msg Rand Com) (hc : CommitmentCorrect s) {rands : List Rand}
    (hr : rands ≠ []) (hh : HidingBound s rands 0) {m₀ m₁ : Msg} (hm : m₀ ≠ m₁) :
    ¬ PerfectlyBinding s := by
  intro hb
  obtain ⟨r₀, hr₀⟩ := List.exists_mem_of_ne_nil _ hr
  have h := hh m₀ m₁ fun c => decide (c = s.commit m₀ r₀)
  have h' : probEvent rands (fun r => decide (s.commit m₀ r = s.commit m₀ r₀))
      = probEvent rands (fun r => decide (s.commit m₁ r = s.commit m₀ r₀)) :=
    sub_eq_zero.1 (abs_nonpos_iff.1 h)
  have hpos : 0 < probEvent rands (fun r => decide (s.commit m₀ r = s.commit m₀ r₀)) := by
    unfold probEvent
    have : r₀ ∈ rands.filter (fun r => decide (s.commit m₀ r = s.commit m₀ r₀)) :=
      List.mem_filter.2 ⟨hr₀, by simp⟩
    exact div_pos (by exact_mod_cast List.length_pos_of_mem this)
      (by exact_mod_cast List.length_pos_of_mem hr₀)
  rw [h'] at hpos
  obtain ⟨r₁, -, h1⟩ := exists_of_probEvent_pos _ _ hpos
  have e := of_decide_eq_true h1
  have v0 := hc m₀ r₀
  have v1 := hc m₁ r₁
  rw [e] at v1
  exact hm (hb _ _ _ _ _ v0 v1)

/-- **NEGATIVE: a question known beforehand proves nothing (PROVED).** Drop that the
prover speaks before it hears the question. Then `sim` passes for every statement,
true or false. Here the statement is that one is three times something modulo 15. -/
theorem known_question_NEGATIVE :
    (¬ ∃ w : ZMod 15, AddMonoidHom.mulLeft (3 : ZMod 15) w = 1) ∧
      ∀ c, ∃ a z, (linear (AddMonoidHom.mulLeft (3 : ZMod 15)) 1).ok a c z = true :=
  ⟨by decide, fun c => ⟨_, _, (linear _ _).sim_ok 0 c⟩⟩

/-- **NEGATIVE: the older relation says nothing about evidence (PROVED).** In Stage 1891
the prover chooses the evidence record, so a statement is valid exactly when the
checker has access to the field. -/
theorem valid_iff_access (x : PublicStatement) :
    ValidStatement x ↔ CanAccess x.verifier DataField.herdOwnership x.purpose ∧
      DataField.herdOwnership ∈ allowedFields x.purpose :=
  ⟨fun ⟨_, h⟩ => ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩, fun h =>
    ⟨⟨x.claim.claimant, { canonicalEvidence with event := x.claim.event, statedQuantity := x.threshold },
      x.threshold, 0⟩, rfl, rfl, rfl, le_rfl, h.1, h.2⟩⟩

/-- The empty proof: the checker looks at its own access. -/
noncomputable def emptyProof : ProofSystem Unit Unit where
  prove _ _ _ := ()
  verify x _ := by classical exact decide (ValidStatement x)
  coins := [()]
  coins_nonempty := by decide

/-- **NEGATIVE: an empty proof meets all three conditions (PROVED).** It is complete and
sound with no error, and private. So Stages 1892 to 1894 together do not say that
the evidence exists. The statement has to be about something sealed, as above. -/
theorem interface_trivial_NEGATIVE :
    Completeness emptyProof 0 ∧ Soundness emptyProof 1000000 [] (fun _ => True) 0 ∧
      ZeroKnowledge constantTokenView emptyProof.coins constantTokenSimulator 0 := by
  classical
  refine ⟨fun x w h => ?_, fun _ adv _ x hx => ?_, constantToken_zeroKnowledge⟩
  · rw [probEvent_eq_one_of_all _ _ emptyProof.coins_nonempty]
    · norm_num
    · exact fun _ _ => decide_eq_true ⟨w, h⟩
  · exact (probEvent_eq_zero_of_none _ _ fun _ _ => decide_eq_false hx).le

end PrivateProofNoAssumption

#print axioms PrivateProofNoAssumption.sound_n
#print axioms PrivateProofNoAssumption.two_runs_tell
#print axioms PrivateProofNoAssumption.private_any
#print axioms PrivateProofNoAssumption.guess_half
#print axioms PrivateProofNoAssumption.range_true
#print axioms PrivateProofNoAssumption.seal_opens_twice
#print axioms PrivateProofNoAssumption.range_witness
#print axioms PrivateProofNoAssumption.hide_not_bind_NEGATIVE
#print axioms PrivateProofNoAssumption.known_question_NEGATIVE
#print axioms PrivateProofNoAssumption.valid_iff_access
#print axioms PrivateProofNoAssumption.interface_trivial_NEGATIVE
