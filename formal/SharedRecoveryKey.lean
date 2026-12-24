/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CredentialRecoveryAndKeyRotation1918
import Mathlib.LinearAlgebra.Lagrange

/-!
# Sharing out a recovery key

Stage 1918 hands a recovery key to guardians as parts that add up. It leaves open how to
share a key so that some of the guardians are enough, and what those who are too few learn.
Shamir's method answers both. The key is the value at zero of a polynomial, and each
guardian holds its value at a point of their own. Mathlib has interpolation, and nothing in
the library shares a secret, so the two facts are proved here.

## Results

- `enough_rebuild` (**PROVED**): any `k` guardians rebuild the key, whoever they are and
  however many there are.
- `too_few_learn_nothing` (**PROVED**): fewer than `k` guardians. For each key at all there
  are polynomials that give them just the parts they hold. With `k - 1` guardians there is
  exactly one for each key, so all keys are equally likely when the polynomial is drawn
  evenly.
- `lost_and_added` (**PROVED**): with `n` guardians the key survives the loss of any `n - k`.
- `new_parts` (**PROVED**): parts of a second polynomial with zero at zero can be added to
  every part. The key stays, so old parts can be replaced without rebuilding it.

## Witness and NEGATIVE

- `three_guardians`: two of three over the field with 101 elements, for the key 42.
- `sum_NEGATIVE`: Stage 1918's parts add up to the key. Lose one and the others fit any
  key, so nobody can recover. And all but one can be sure the key is no less than their sum.
- `false_part_NEGATIVE`: one guardian who gives a false part changes the key that is rebuilt,
  and nothing in the parts shows it. So honest guardians, or more than `k`, are needed.

## Limits

- What `k` should be and who is trusted are choices of the holder.
- The polynomial has to be drawn evenly and in secret. That is practice, not proved here.
-/

namespace SharedRecoveryKey

open Polynomial Finset

variable {K : Type*} [Field K] {ι : Type*} [DecidableEq ι]

/-- **Enough guardians (PROVED).** Two polynomials of degree below `k` that agree on the parts of
`k` guardians are the same. So those parts fix the key, and interpolation finds it. -/
theorem enough_rebuild {k : ℕ} {f : K[X]} (hf : f.degree < k) {x : ι → K} {s : Finset ι}
    (hx : Set.InjOn x s) (hs : k ≤ s.card) :
    (Lagrange.interpolate s x fun i => f.eval (x i)).eval 0 = f.eval 0 := by
  rw [← Lagrange.eq_interpolate hx (hf.trans_le (by exact_mod_cast hs))]

/-- **Too few guardians (PROVED).** They hold parts `v` at points other than zero. Whatever key
`m` one thinks of, some polynomial of degree below `k` has that key and those parts. With
exactly `k - 1` of them it is the only one. -/
theorem too_few_learn_nothing {k : ℕ} {x : ι → K} {s : Finset ι} (hx : Set.InjOn x s)
    (h0 : ∀ i ∈ s, x i ≠ 0) (hs : s.card < k) (v : ι → K) (m : K) :
    (∃ f : K[X], f.degree < k ∧ f.eval 0 = m ∧ ∀ i ∈ s, f.eval (x i) = v i) ∧
      (s.card + 1 = k → ∀ f g : K[X], f.degree < k → g.degree < k → f.eval 0 = g.eval 0 →
        (∀ i ∈ s, f.eval (x i) = g.eval (x i)) → f = g) := by
  classical
  let y : Option ι → K := fun o => o.elim 0 x
  let w : Option ι → K := fun o => o.elim m v
  let S : Finset (Option ι) := insertNone s
  have hy : Set.InjOn y S := by
    intro a ha b hb hab
    cases a with
    | none => cases b with
      | none => rfl
      | some b => exact absurd hab.symm (h0 b (by simpa [S] using hb))
    | some a => cases b with
      | none => exact absurd hab (h0 a (by simpa [S] using ha))
      | some b => exact congrArg some (hx (by simpa [S] using ha) (by simpa [S] using hb) hab)
  have hc : S.card = s.card + 1 := card_insertNone s
  refine ⟨⟨Lagrange.interpolate S y w, ?_, ?_, fun i hi => ?_⟩, fun hk f g hf hg h1 h2 => ?_⟩
  · refine (Lagrange.degree_interpolate_lt w hy).trans_le ?_
    rw [hc]; exact_mod_cast hs
  · exact Lagrange.eval_interpolate_at_node w hy (i := none) (by simp [S])
  · exact Lagrange.eval_interpolate_at_node w hy (i := some i) (by simpa [S] using hi)
  · refine eq_of_degrees_lt_of_eval_index_eq S hy (by rwa [hc, hk]) (by rwa [hc, hk]) ?_
    intro o ho
    cases o with
    | none => exact h1
    | some i => exact h2 i (by simpa [S] using ho)

/-- **Losing guardians (PROVED).** Of the guardians `s` any set `l` is lost. When `k` are left
the key is still found. -/
theorem lost_and_added {k : ℕ} {f : K[X]} (hf : f.degree < k) {x : ι → K} {s l : Finset ι}
    (hx : Set.InjOn x s) (hs : k + l.card ≤ s.card) :
    (Lagrange.interpolate (s \ l) x fun i => f.eval (x i)).eval 0 = f.eval 0 :=
  enough_rebuild hf (hx.mono (by simp))
    (by have := le_card_sdiff l s; omega)

/-- **New parts for old (PROVED).** Add to each part the value of a second polynomial that is
zero at zero. The key is the one it was. -/
theorem new_parts {k : ℕ} {f g : K[X]} (hf : f.degree < k) (hg : g.degree < k) (h0 : g.eval 0 = 0)
    {x : ι → K} {s : Finset ι} (hx : Set.InjOn x s) (hs : k ≤ s.card) :
    (Lagrange.interpolate s x fun i => f.eval (x i) + g.eval (x i)).eval 0 = f.eval 0 := by
  have h := enough_rebuild (f := f + g) ((degree_add_le f g).trans_lt (max_lt hf hg)) hx hs
  simpa [h0] using h

instance : Fact (Nat.Prime 101) := ⟨by norm_num⟩

/-- **Witness (PROVED).** The key 42, the line `42 + 7 X` over 101 elements and guardians at 1,
2 and 3. Any two rebuild it. -/
theorem three_guardians (s : Finset (Fin 3)) (hs : 2 ≤ s.card) :
    (Lagrange.interpolate s ![(1 : ZMod 101), 2, 3] ![49, 56, 63]).eval 0 = 42 := by
  have hx : Function.Injective ![(1 : ZMod 101), 2, 3] := by decide
  have h := enough_rebuild (k := 2) (f := C (42 : ZMod 101) + C 7 * X) (x := ![(1 : ZMod 101), 2, 3])
    (s := s) (by
      refine (degree_add_le _ _).trans_lt (max_lt (degree_C_le.trans_lt (by norm_num)) ?_)
      exact (degree_C_mul_X_le _).trans_lt (by norm_num)) hx.injOn hs
  have e : (fun i => (C (42 : ZMod 101) + C 7 * X).eval (![(1 : ZMod 101), 2, 3] i))
      = ![49, 56, 63] := by
    funext i
    simp only [eval_add, eval_C, eval_mul, eval_X]
    revert i; decide
  rw [e] at h
  rw [h]; simp

/-- **NEGATIVE: parts that add up (PROVED).** Stage 1918's parts. One of them is lost. The rest
fit every key from their sum on, so they do not find it. And no key below their sum fits,
so they do learn something. -/
theorem sum_NEGATIVE (l : List ℕ) (hl : l ≠ []) (m : ℕ) :
    (∃ p, CrossInstitutionPrivacy.recoveryAccepted (p :: l) m = true) ↔
      CrossInstitutionPrivacy.shareSum l ≤ m := by
  have h1 : 1 ≤ l.length := List.length_pos_iff.2 hl
  simp only [CrossInstitutionPrivacy.recoveryAccepted, CrossInstitutionPrivacy.shareSum,
    List.length_cons, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨fun ⟨p, _, h⟩ => by omega, fun h => ⟨m - _, by omega, Nat.sub_add_cancel h⟩⟩

/-- **NEGATIVE: a false part (PROVED).** The guardian at 2 says 57 in place of 56. The two
parts rebuild another key, and they fit a line as true parts do. -/
theorem false_part_NEGATIVE : ∃ f : (ZMod 101)[X], f.degree < 2 ∧ f.eval 1 = 49 ∧ f.eval 2 = 57 ∧
    f.eval 0 ≠ 42 := by
  refine ⟨C 41 + C 8 * X, ?_, ?_, ?_, ?_⟩
  · refine (degree_add_le _ _).trans_lt (max_lt (degree_C_le.trans_lt (by norm_num)) ?_)
    exact (degree_C_mul_X_le _).trans_lt (by norm_num)
  · simp only [eval_add, eval_C, eval_mul, eval_X]; decide
  · simp only [eval_add, eval_C, eval_mul, eval_X]; decide
  · simp only [eval_add, eval_C, eval_mul, eval_X]; decide

end SharedRecoveryKey

#print axioms SharedRecoveryKey.enough_rebuild
#print axioms SharedRecoveryKey.too_few_learn_nothing
#print axioms SharedRecoveryKey.lost_and_added
#print axioms SharedRecoveryKey.new_parts
#print axioms SharedRecoveryKey.three_guardians
#print axioms SharedRecoveryKey.sum_NEGATIVE
#print axioms SharedRecoveryKey.false_part_NEGATIVE
