/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreByPlace

/-!
# People who join the economy with nothing

In the core everybody is there from the first date. `CoreFamilies` lets people be born
into families that are already there. Here somebody joins who has no family in the
economy and brings no claims. Before that this person earns, uses, holds and owes nothing, and
has no vote. From then on the person works, saves, owns and votes like everybody else.
A newcomer lives on the net wages of the node where it joins, and can save from them.

`A j n` says that person `j` is there at node `n`, so who joins, and when, may depend on
what has happened. `Joins` holds the conditions on `A` and on labour.

## Results

- `births_loop` (**PROVED**): the complete loop with no last date when people join. Every
  link of the core holds at every node, and those who have not joined have no part in any
  of them (`JoinBooks.away`). No coalition of people who are there gains from another
  split or another investment.
- `joins_equilibrium` (**PROVED**): the vote equilibrium alone, for any shocks and levies in
  the core's limits. A person's plan is judged from the node where the person joins.
- `join_limit` (**PROVED**): the step behind it. On the way to the limit everybody works a
  little before joining. That part goes to zero, and what was saved from it goes with it.
- `births_witness` (**PROVED**): one person starts alone and owns everything. If the first
  shock is no cut, a second joins with nothing. From then on each does half of the work,
  both earn the same from it, and neither carries a ballot alone.

## NEGATIVE

- `born_with_nothing_NEGATIVE`: somebody who joins at a node with no claims and no labour
  there can't live. It needs three things: the person is there at the node, has no labour
  at that node, and was not there just before (or owns nothing, at the first node). Then
  no plans, claims and capacity keep the conditions, whatever labour comes later. So a
  newcomer needs work from its first date, or a gift, and gifts to newcomers are not in
  this file.

## Limits

- Finitely many people ever join, on the whole tree. Endlessly many newcomers stay
  **OPEN**. The band for capital and the voters' weights use a finite list of people.
- Nobody joins, and nobody's labour rises, at a node right after one with financing closed
  (`Joins.shut`). Only the proof stands behind this. No counterexample is known. At a
  closed node no capital can be added beyond what is left of the old, and the proof's
  floor for capital uses that nobody expects more work next.
- Labour adds up to one at every node. A newcomer takes over a part of the work, and the
  total does not grow. Steady growth is in `CoreGrowth` and is not joined to this file.
- Whoever has joined stays for ever and keeps at least a fixed amount of labour, or is an
  owner who is there from the start, never works and is not too patient. Death is
  in `CoreFamilies`, inside a family.
- Who joins, when, and how much each works are data. Nobody chooses them. Nobody votes or
  plans for those who have not joined.
- Arrivals are known in advance in one sense. After every history everybody knows who
  joins, and what each history's chance is. So an arrival is a surprise only as far as the
  shocks are. An arrival that nobody thought possible is not here.
- The voting rule at a node must give no weight to somebody who is not there and owns
  nothing (`Joins.no_vote`). Votes by claims do so. Votes by heads have to count only the
  heads that are there.
- `D.ℓ`, the first amounts of labour in the core's conditions, is used in the proof only.
  It has to be positive for each newcomer. The economy with the newcomers does not contain
  it.
-/

namespace CoreNewcomers

open Finset Filter Topology
open CompleteLoopTree CompleteLoopTreeInf CompleteLoopVoteTreeHouse CompleteLoopTreeCatch
  CrraGeneralSigma

universe u

/-! ## One household that joins later -/

section House

variable {S : Type u} {I : Type*}

/-- **Where a household can hold no claim**: before it joins, and after that as long as
financing has been closed since. Closed financing lets nobody take up new claims, and
the newcomer brings none. -/
inductive Bare (kap : IHist S → ℝ) (A : IHist S → Prop) : IHist S → Prop
  | out {n : IHist S} : ¬ A n → Bare kap A n
  | shut {n m : IHist S} : kap n = 0 → ipar n = some m → Bare kap A m → Bare kap A n

variable {kap : IHist S → ℝ} {A : IHist S → Prop}

theorem Bare.par (stay : ∀ n k, ipar k = some n → A n → A k) {n m : IHist S}
    (h : Bare kap A n) (hm : ipar n = some m) : Bare kap A m := by
  cases h with
  | out h => exact .out fun ha => h (stay _ _ hm ha)
  | shut h1 h2 h3 => rw [hm] at h2; cases h2; exact h3

open Classical in
/-- The household's side when it may hold nothing at its bare nodes. -/
noncomputable def later (E : TreeEcon (IHist S) I) (A : IHist S → Prop) : TreeEcon (IHist S) I :=
  { E with κ := fun n => if Bare E.κ A n then 0 else E.κ n }

variable {E : TreeEcon (IHist S) I} {j : I}

theorem par_date {n m : IHist S} (h : ipar n = some m) : m.1 < n.1 := by
  have := (itree S).rank_par n m h
  change n.1 = m.1 + 1 at this
  omega

/-- What is held at bare nodes is nothing, and nothing comes into them. -/
theorem bare_in (htr : E.tr = itree S) (stay : ∀ n k, ipar k = some n → A n → A k)
    (root : ∀ n, ipar n = none → ¬ A n → E.F0 j = 0) {b : IHist S → ℝ}
    (hb : ∀ n, Bare E.κ A n → b n = 0) {n : IHist S} (h : Bare E.κ A n) : ain E j b n = 0 := by
  unfold ain
  rw [htr, show (itree S).par n = ipar n from rfl]
  rcases hp : ipar n with _ | m
  · cases h with
    | out h => exact root n hp h
    | shut _ h2 _ => rw [hp] at h2; cases h2
  · exact hb m (h.par stay hp)

/-- **The limits of the household that joins later** are the economy's own, with nothing
held before it joins. -/
theorem later_limits (htr : E.tr = itree S) (stay : ∀ n k, ipar k = some n → A n → A k)
    (root : ∀ n, ipar n = none → ¬ A n → E.F0 j = 0) {b : IHist S → ℝ} :
    Limits (later E A) j b ↔ Limits E j b ∧ ∀ n, Bare E.κ A n → b n = 0 := by
  classical
  constructor
  · intro h
    have key : ∀ t, ∀ n : IHist S, n.1 = t → Bare E.κ A n → b n = 0 := by
      intro t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        intro n hn hB
        have h1 := (h n).2 (ite_eq_left hB)
        have h2 : ain E j b n = 0 := by
          unfold ain
          rw [htr, show (itree S).par n = ipar n from rfl]
          rcases hp : ipar n with _ | m
          · cases hB with
            | out h => exact root n hp h
            | shut _ h2 _ => rw [hp] at h2; cases h2
          · exact ih m.1 (hn ▸ par_date hp) m rfl (hB.par stay hp)
        have h3 : b n ≤ (1 - E.dep) * ain E j b n := h1
        rw [h2, mul_zero] at h3
        exact le_antisymm h3 (h n).1
    have hz : ∀ n, Bare E.κ A n → b n = 0 := fun n => key _ n rfl
    refine ⟨fun n => ⟨(h n).1, fun hk => ?_⟩, hz⟩
    exact (h n).2 (by show (if _ then _ else _) = _; rw [hk]; exact ite_self _)
  · rintro ⟨h, hz⟩ n
    refine ⟨(h n).1, fun hk => ?_⟩
    show b n ≤ (1 - E.dep) * ain E j b n
    by_cases hB : Bare E.κ A n
    · rw [hz n hB, bare_in htr stay root hz hB, mul_zero]
    · exact (h n).2 (by rw [← hk]; exact (ite_eq_right hB).symm)

/-- Nothing held before joining gives nothing held at any bare node. -/
theorem bare_zero (htr : E.tr = itree S) {b : IHist S → ℝ} (h : Limits E j b)
    (h0 : ∀ n, ¬ A n → b n = 0) : ∀ n, Bare E.κ A n → b n = 0 := by
  intro n hB
  induction hB with
  | out h => exact h0 _ h
  | @shut n m hk hp _ ih =>
    refine le_antisymm (((h n).2 hk).trans (le_of_eq ?_)) (h n).1
    unfold ain
    rw [htr, show (itree S).par n = ipar n from rfl, hp]
    show (1 - E.dep) * b m = 0
    rw [ih, mul_zero]

variable [Fintype S] {σ : ℝ}

open Classical in
/-- What a plan is worth to depth `N`, counted from the date the household joins. -/
noncomputable def worthFrom (E : TreeEcon (IHist S) I) (A : IHist S → Prop) (σ : ℝ)
    (r : IHist S → ℝ) (y : I → IHist S → ℝ) (j : I) (b : IHist S → ℝ) (N : ℕ) : ℝ :=
  dsum N fun n => if A n then E.π j n * crraUtility σ (cN E r y j b n) else 0

/-- **Best plans of a household whose work before joining goes to zero (PROVED).** On the
cut at `T` the household has a best plan at returns `rT` and incomes `yT`. Its
income before it joins tends to zero, and from then on it stays above a floor. The
plans, returns and incomes converge node by node. Then the limit plan keeps the limits,
holds and consumes nothing before joining, consumes a positive amount at every node from
then on, and catches up with every such plan. -/
theorem join_limit (htr : E.tr = itree S) (hσ : 1 < σ) (hπ : ∀ n, 0 < E.π j n)
    (hF : 0 ≤ E.F0 j) (hd : 0 ≤ 1 - E.dep) (stay : ∀ n k, ipar k = some n → A n → A k)
    (root : ∀ n, ipar n = none → ¬ A n → E.F0 j = 0) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {rT : ∀ T, Hist S T → ℝ} {yT : ∀ T, I → Hist S T → ℝ} {aT : ∀ T, Hist S T → ℝ}
    (hr1 : ∀ T n, 1 - E.dep ≤ rT T n) (hy0 : ∀ T n, 0 ≤ yT T j n)
    (hbest : ∀ T, BestN (trunc E T 0) σ (rT T) (yT T) j (aT T))
    {r : IHist S → ℝ} {y : I → IHist S → ℝ} {a : IHist S → ℝ}
    (hr : ∀ n, Tendsto (fun q => ext (φ q) (rT (φ q)) n) atTop (𝓝 (r n)))
    (hy : ∀ n, Tendsto (fun q => ext (φ q) (yT (φ q) j) n) atTop (𝓝 (y j n)))
    (hyA : ∀ n, ¬ A n → y j n = 0)
    (ha : ∀ n, Tendsto (fun q => ext (φ q) (aT (φ q)) n) atTop (𝓝 (a n)))
    {pl low : IHist S → ℝ} (hpl : Limits (later E A) j pl) (hl0 : ∀ n, 0 < low n)
    (hl1 : ∀ n, ¬ A n → low n ≤ 1)
    (hlow : ∀ T n, A (emb T n) → low (emb T n)
      ≤ rT T n * ain E j pl (emb T n) + yT T j n - pl (emb T n))
    {Q : ℝ} (hQ : Tendsto (fun N => dsum N fun n => E.π j n * low n ^ (1 - σ)) atTop (𝓝 Q)) :
    Limits E j a ∧ (∀ n, ¬ A n → a n = 0 ∧ cN E r y j a n = 0) ∧ (∀ n, A n → 0 < cN E r y j a n) ∧
      ∀ b, Limits E j b → (∀ n, ¬ A n → b n = 0) → (∀ n, A n → 0 < cN E r y j b n) →
        ∀ ε > 0, ∀ᶠ N in atTop, worthFrom E A σ r y j b N ≤ worthFrom E A σ r y j a N + ε := by
  classical
  have hr0 : ∀ T n, 0 ≤ rT T n := fun T n => hd.trans (hr1 T n)
  have hev : ∀ n : IHist S, ∀ᶠ q in atTop, n.1 ≤ φ q := fun n =>
    hφ.tendsto_atTop.eventually_ge_atTop n.1
  have hext : ∀ (T : ℕ) (f : Hist S T → ℝ) (n : IHist S) (h : n.1 ≤ T),
      ext T f n = f (nodeT T n h) := fun T f n h => ext_emb T f (nodeT T n h)
  -- the limit plan keeps the limits and holds nothing before joining
  have hLa : Limits E j a := fun n => by
    refine ⟨ge_of_tendsto (ha n) ?_, fun hκ => le_of_tendsto_of_tendsto (ha n)
      ((ain_tend E j n fun q _ => ha q).const_mul (1 - E.dep)) ?_⟩
    · filter_upwards [hev n] with q hq
      rw [hext _ _ n hq]; exact ((hbest _).1 _).1
    · filter_upwards [hev n] with q hq
      have := ((hbest (φ q)).1 (nodeT _ n hq)).2 hκ
      rw [ain_trunc E htr] at this
      rw [hext _ _ n hq]; exact this
  have hle : ∀ n, a n ≤ r n * ain E j a n + y j n := fun n => by
    refine le_of_tendsto_of_tendsto (ha n)
      (((hr n).mul (ain_tend E j n fun q _ => ha q)).add (hy n)) ?_
    filter_upwards [hev n] with q hq
    have := (hbest (φ q)).2.1 (nodeT _ n hq)
    unfold cN at this
    rw [ain_trunc E htr] at this
    rw [hext _ _ n hq, hext _ _ n hq, hext _ _ n hq]
    have e : emb (φ q) (nodeT (φ q) n hq) = n := rfl
    rw [e] at this
    linarith
  have hin0 : ∀ n, ¬ A n → a n = 0 ∧ ain E j a n = 0 := by
    have key : ∀ t, ∀ n : IHist S, n.1 = t → ¬ A n → a n = 0 ∧ ain E j a n = 0 := by
      intro t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        intro n hn hA
        have h2 : ain E j a n = 0 := by
          unfold ain
          rw [htr, show (itree S).par n = ipar n from rfl]
          rcases hp : ipar n with _ | m
          · exact root n hp hA
          · exact (ih m.1 (hn ▸ par_date hp) m rfl fun h => hA (stay _ _ hp h)).1
        have h3 := hle n
        rw [h2, hyA n hA, mul_zero, add_zero] at h3
        exact ⟨le_antisymm h3 (hLa n).1, h2⟩
    exact fun n => key _ n rfl
  have haB : ∀ n, Bare E.κ A n → a n = 0 := bare_zero htr hLa fun n h => (hin0 n h).1
  -- the same plans, read as those of a household that holds nothing at bare nodes
  set F := later E A with hFdef
  have hainF : ∀ (p : IHist S → ℝ) n, ain F j p n = ain E j p n := fun _ _ => rfl
  set cT : ∀ T, Hist S T → ℝ := fun T m => cN (trunc E T 0) (rT T) (yT T) j (aT T) m
  set bT : ∀ T, Hist S T → ℝ := fun T m => if Bare E.κ A (emb T m) then 0 else aT T m with hbT
  set wT : ∀ T, I → Hist S T → ℝ := fun T _ m =>
    if A (emb T m) then cT T m + bT T m - rT T m * ain (trunc E T 0) j (bT T) m else 1 with hwT
  have hparT : ∀ T (m : Hist S T), (trunc E T 0).tr.par m = histPar m := fun T m => rfl
  -- at a node: what comes in is what came in, less what bare nodes held
  have hinB : ∀ T (m : Hist S T), Bare E.κ A (emb T m) → ain (trunc E T 0) j (bT T) m = 0 := by
    intro T m hB
    unfold ain
    rw [hparT]
    rcases hp : histPar m with _ | i
    · have h0 : ipar (emb T m) = none := by rw [emb_par, hp]; rfl
      cases hB with
      | out h => exact root _ h0 h
      | shut _ h2 _ => rw [h0] at h2; cases h2
    · have h0 : ipar (emb T m) = some (emb T i) := by rw [emb_par, hp]; rfl
      exact ite_eq_left (hB.par stay h0)
  have hinN : ∀ T (m : Hist S T), E.κ (emb T m) = 0 → ¬ Bare E.κ A (emb T m) →
      ain (trunc E T 0) j (bT T) m = ain (trunc E T 0) j (aT T) m := by
    intro T m hk hB
    unfold ain
    rw [hparT]
    rcases hp : histPar m with _ | i
    · rfl
    · have h0 : ipar (emb T m) = some (emb T i) := by rw [emb_par, hp]; rfl
      exact ite_eq_right fun h => hB (.shut hk h0 h)
  have hain0 : ∀ T (m : Hist S T), 0 ≤ ain (trunc E T 0) j (aT T) m := fun T m => by
    unfold ain
    rcases (trunc E T 0).tr.par m with _ | i
    · exact hF
    · exact ((hbest T).1 i).1
  have hinle : ∀ T (m : Hist S T), ain (trunc E T 0) j (bT T) m
      ≤ ain (trunc E T 0) j (aT T) m := fun T m => by
    unfold ain
    rcases (trunc E T 0).tr.par m with _ | i
    · exact le_rfl
    · show (if Bare E.κ A (emb T i) then (0 : ℝ) else aT T i) ≤ aT T i
      split_ifs
      · exact ((hbest T).1 i).1
      · exact le_rfl
  have hinb0 : ∀ T (m : Hist S T), 0 ≤ ain (trunc E T 0) j (bT T) m := fun T m => by
    unfold ain
    rcases (trunc E T 0).tr.par m with _ | i
    · exact hF
    · show (0 : ℝ) ≤ (if Bare E.κ A (emb T i) then (0 : ℝ) else aT T i)
      split_ifs
      · exact le_rfl
      · exact ((hbest T).1 i).1
  -- incomes read this way are no lower
  have hwy : ∀ T (m : Hist S T), A (emb T m) → yT T j m ≤ wT T j m := fun T m hA => by
    show _ ≤ (if _ then _ else _)
    rw [ite_eq_left hA]
    show _ ≤ rT T m * ain (trunc E T 0) j (aT T) m + yT T j m - aT T m + _ - _
    by_cases hB : Bare E.κ A (emb T m)
    · rw [hinB T m hB, show bT T m = 0 from ite_eq_left hB]
      have hk : E.κ (emb T m) = 0 := by
        cases hB with
        | out h => exact absurd hA h
        | shut h _ _ => exact h
      have h1 := ((hbest T).1 m).2 hk
      have h2 := mul_le_mul_of_nonneg_right (hr1 T m) (hain0 T m)
      have h3 : (trunc E T 0).dep = E.dep := rfl
      rw [h3] at h1
      linarith
    · rw [show bT T m = aT T m from ite_eq_right hB]
      have := mul_le_mul_of_nonneg_left (hinle T m) (hr0 T m)
      linarith
  have hw0 : ∀ T m, 0 ≤ wT T j m := fun T m => by
    by_cases hA : A (emb T m)
    · exact (hy0 T m).trans (hwy T m hA)
    · have h1 : wT T j m = 1 := ite_eq_right hA
      rw [h1]; exact zero_le_one
  -- a plan that holds nothing at bare nodes, next to the plan in force
  have hcF : ∀ T (p : Hist S T → ℝ) m, A (emb T m) → cN (trunc F T 0) (rT T) (wT T) j p m
      = rT T m * ain (trunc E T 0) j p m + (cT T m + bT T m
        - rT T m * ain (trunc E T 0) j (bT T) m) - p m := fun T p m hA => by
    show rT T m * ain (trunc E T 0) j p m + (if _ then _ else _) - p m = _
    rw [ite_eq_left hA]
  have hcB : ∀ T m, A (emb T m) → cN (trunc F T 0) (rT T) (wT T) j (bT T) m = cT T m :=
    fun T m hA => by rw [hcF T _ m hA]; ring
  have hcO : ∀ T (p : Hist S T → ℝ) m, ¬ A (emb T m) → p m = 0 → ain (trunc E T 0) j p m = 0 →
      cN (trunc F T 0) (rT T) (wT T) j p m = 1 := fun T p m hA h1 h2 => by
    show rT T m * ain (trunc E T 0) j p m + (if _ then _ else _) - p m = _
    rw [ite_eq_right hA, h1, h2]; ring
  have hbF : ∀ T, BestN (trunc F T 0) σ (rT T) (wT T) j (bT T) := by
    intro T
    have hLb : Limits (trunc F T 0) j (bT T) := fun m => by
      constructor
      · show (0 : ℝ) ≤ (if Bare E.κ A (emb T m) then (0 : ℝ) else aT T m)
        split_ifs
        · exact le_rfl
        · exact ((hbest T).1 m).1
      · intro hk
        show bT T m ≤ (1 - E.dep) * ain (trunc E T 0) j (bT T) m
        by_cases hB : Bare E.κ A (emb T m)
        · rw [show bT T m = 0 from ite_eq_left hB]; exact mul_nonneg hd (hinb0 T m)
        · have hk' : E.κ (emb T m) = 0 := by rw [← hk]; exact (ite_eq_right hB).symm
          rw [hinN T m hk' hB, show bT T m = aT T m from ite_eq_right hB]
          exact ((hbest T).1 m).2 hk'
    have hposb : ∀ m, 0 < cN (trunc F T 0) (rT T) (wT T) j (bT T) m := fun m => by
      by_cases hA : A (emb T m)
      · rw [hcB T m hA]; exact (hbest T).2.1 m
      · rw [hcO T _ m hA (ite_eq_left (.out hA)) (hinB T m (.out hA))]; exact one_pos
    refine ⟨hLb, hposb, fun p hp hpc => ?_⟩
    -- a rival holds nothing at bare nodes
    have hp0 : ∀ t, ∀ m : Hist S T, m.1.val = t → Bare E.κ A (emb T m) →
        p m = 0 ∧ ain (trunc E T 0) j p m = 0 := by
      intro t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        intro m hm hB
        have h2 : ain (trunc E T 0) j p m = 0 := by
          unfold ain
          rw [hparT]
          rcases hq : histPar m with _ | i
          · have h0 : ipar (emb T m) = none := by rw [emb_par, hq]; rfl
            cases hB with
            | out h => exact root _ h0 h
            | shut _ h2 _ => rw [h0] at h2; cases h2
          · have h0 : ipar (emb T m) = some (emb T i) := by rw [emb_par, hq]; rfl
            exact (ih i.1.val (hm ▸ par_date h0) i rfl (hB.par stay h0)).1
        have h1 : p m ≤ (1 - E.dep) * ain (trunc E T 0) j p m := (hp m).2 (ite_eq_left hB)
        rw [h2, mul_zero] at h1
        exact ⟨le_antisymm h1 (hp m).1, h2⟩
    have hpB := fun m => hp0 _ m rfl
    -- with what the plan in force held there, it is a rival in the economy itself
    set g : Hist S T → ℝ := fun m => p m + (aT T m - bT T m) with hg
    have hab : ∀ m, 0 ≤ aT T m - bT T m := fun m => by
      show 0 ≤ aT T m - (if _ then _ else _)
      split_ifs
      · rw [sub_zero]; exact ((hbest T).1 m).1
      · rw [sub_self]
    have hing : ∀ m, ain (trunc E T 0) j g m = ain (trunc E T 0) j p m
        + (ain (trunc E T 0) j (aT T) m - ain (trunc E T 0) j (bT T) m) := fun m => by
      unfold ain
      rcases (trunc E T 0).tr.par m with _ | i
      · show E.F0 j = E.F0 j + (E.F0 j - E.F0 j); ring
      · rfl
    have hgL : Limits (trunc E T 0) j g := fun m => by
      refine ⟨add_nonneg (hp m).1 (hab m), fun hk => ?_⟩
      show p m + (aT T m - bT T m) ≤ (1 - E.dep) * ain (trunc E T 0) j g m
      rw [hing]
      have hk' : E.κ (emb T m) = 0 := hk
      by_cases hB : Bare E.κ A (emb T m)
      · rw [(hpB m hB).1, (hpB m hB).2, hinB T m hB, show bT T m = 0 from ite_eq_left hB]
        have := ((hbest T).1 m).2 hk
        have h3 : (trunc E T 0).dep = E.dep := rfl
        rw [h3] at this
        linarith
      · rw [hinN T m hk' hB, show bT T m = aT T m from ite_eq_right hB]
        have h1 : p m ≤ (1 - E.dep) * ain (trunc E T 0) j p m :=
          (hp m).2 (by show (if _ then _ else _) = _; rw [ite_eq_right hB]; exact hk')
        linarith
    have hgc : ∀ m, cN (trunc E T 0) (rT T) (yT T) j g m
        = rT T m * ain (trunc E T 0) j p m + (cT T m + bT T m
          - rT T m * ain (trunc E T 0) j (bT T) m) - p m := fun m => by
      show rT T m * ain (trunc E T 0) j g m + yT T j m - (p m + (aT T m - bT T m)) = _
      rw [hing]
      show _ = _ + (rT T m * ain (trunc E T 0) j (aT T) m + yT T j m - aT T m + _ - _) - _
      ring
    have hgO : ∀ m, ¬ A (emb T m) → cN (trunc E T 0) (rT T) (yT T) j g m = cT T m := fun m hA => by
      rw [hgc, (hpB m (.out hA)).1, (hpB m (.out hA)).2, hinB T m (.out hA),
        show bT T m = 0 from ite_eq_left (.out hA)]
      ring
    have hgp : ∀ m, 0 < cN (trunc E T 0) (rT T) (yT T) j g m := fun m => by
      by_cases hA : A (emb T m)
      · rw [hgc, ← hcF T p m hA]; exact hpc m
      · rw [hgO m hA]; exact (hbest T).2.1 m
    have hopt := (hbest T).2.2 g hgL hgp
    have hterm : ∀ m, (trunc F T 0).π j m * crraUtility σ (cN (trunc F T 0) (rT T) (wT T) j p m)
          - (trunc F T 0).π j m * crraUtility σ (cN (trunc F T 0) (rT T) (wT T) j (bT T) m)
        = (trunc E T 0).π j m * crraUtility σ (cN (trunc E T 0) (rT T) (yT T) j g m)
          - (trunc E T 0).π j m * crraUtility σ (cN (trunc E T 0) (rT T) (yT T) j (aT T) m) :=
      fun m => by
        by_cases hA : A (emb T m)
        · rw [hcB T m hA, hcF T p m hA, hgc m]; rfl
        · rw [hcO T p m hA (hpB m (.out hA)).1 (hpB m (.out hA)).2,
            hcO T _ m hA (ite_eq_left (.out hA)) (hinB T m (.out hA)), hgO m hA, sub_self]
          exact (sub_self _).symm
    unfold uN at hopt ⊢
    have h1 := sum_congr rfl fun m (_ : m ∈ univ) => hterm m
    rw [sum_sub_distrib, sum_sub_distrib] at h1
    linarith
  -- they converge
  set w : I → IHist S → ℝ := fun _ n => if A n then y j n else 1 with hwdef
  have hextb : ∀ q (n : IHist S), n.1 ≤ φ q → ext (φ q) (bT (φ q)) n
      = if Bare E.κ A n then 0 else ext (φ q) (aT (φ q)) n := fun q n hq => by
    rw [hext _ _ n hq, hext _ _ n hq]; rfl
  have hbl : ∀ n, Tendsto (fun q => ext (φ q) (bT (φ q)) n) atTop (𝓝 (a n)) := fun n => by
    by_cases hB : Bare E.κ A n
    · rw [haB n hB]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev n] with q hq
      rw [hextb q n hq, ite_eq_left hB]
    · refine (ha n).congr' ?_
      filter_upwards [hev n] with q hq
      rw [hextb q n hq, ite_eq_right hB]
  have hwl : ∀ n, Tendsto (fun q => ext (φ q) (wT (φ q) j) n) atTop (𝓝 (w j n)) := fun n => by
    by_cases hA : A n
    · have h1 := (((((hr n).mul (ain_tend E j n fun q _ => ha q)).add (hy n)).sub (ha n)).add
        (hbl n)).sub ((hr n).mul (ain_tend E j n fun q _ => hbl q))
      have e : r n * ain E j a n + y j n - a n + a n - r n * ain E j a n = w j n := by
        show _ = if _ then _ else _
        rw [ite_eq_left hA]; ring
      rw [e] at h1
      refine h1.congr' ?_
      filter_upwards [hev n] with q hq
      rw [hext _ (wT (φ q) j) n hq]
      show _ = if _ then _ else _
      rw [ite_eq_left (show A (emb (φ q) (nodeT (φ q) n hq)) from hA)]
      show _ = cN _ _ _ _ _ _ + _ - _
      unfold cN
      rw [ain_trunc E htr, ain_trunc E htr, hext _ _ n hq, hext _ _ n hq, hext _ _ n hq,
        hext _ (bT (φ q)) n hq]
      rfl
    · have e : w j n = 1 := ite_eq_right hA
      rw [e]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev n] with q hq
      rw [hext _ (wT (φ q) j) n hq]
      exact (ite_eq_right hA).symm
  have hplz := ((later_limits htr stay root).1 hpl).2
  obtain ⟨-, hpos, hcatch⟩ := catch_limit (E := F) (j := j) (σ := σ) htr hσ hπ hF hd hφ
    (rT := rT) (yT := wT) (aT := bT) hr0 hw0 hbF (r := r) (y := w) (a := a) hr hwl hbl hpl hl0
    (fun T m => by
      by_cases hA : A (emb T m)
      · have h1 := hlow T m hA
        have h2 := hwy T m hA
        show _ ≤ rT T m * ain E j pl (emb T m) + wT T j m - pl (emb T m)
        linarith
      · have h1 : wT T j m = 1 := ite_eq_right hA
        show _ ≤ rT T m * ain E j pl (emb T m) + wT T j m - pl (emb T m)
        rw [h1, hplz _ (.out hA), bare_in htr stay root hplz (.out hA)]
        linarith [hl1 _ hA]) hQ
  have hcA : ∀ (p : IHist S → ℝ) n, A n → cN F r w j p n = cN E r y j p n := fun p n hA => by
    show _ + (if _ then _ else _) - _ = _
    rw [ite_eq_left hA]; rfl
  refine ⟨hLa, fun n hA => ⟨(hin0 n hA).1, ?_⟩, fun n hA => ?_, fun b hb hb0 hbc ε hε => ?_⟩
  · unfold cN; rw [(hin0 n hA).1, (hin0 n hA).2, hyA n hA]; ring
  · rw [← hcA a n hA]; exact hpos n
  · have hbB := bare_zero htr hb hb0
    have hO : ∀ (p : IHist S → ℝ), (∀ n, Bare E.κ A n → p n = 0) → ∀ n, ¬ A n →
        cN F r w j p n = 1 := fun p hp n hA => by
      show r n * ain E j p n + (if _ then _ else _) - p n = _
      rw [ite_eq_right hA, hp n (.out hA), bare_in htr stay root hp (.out hA)]; ring
    have hv : ∀ (p : IHist S → ℝ), (∀ n, Bare E.κ A n → p n = 0) → ∀ N,
        dsum N (fun n => F.π j n * crraUtility σ (cN F r w j p n)) = worthFrom E A σ r y j p N
          + dsum N fun n => if A n then 0 else E.π j n * crraUtility σ 1 := fun p hp N => by
      unfold worthFrom dsum
      rw [← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun h _ => ?_
      beta_reduce
      by_cases hA : A ⟨t, h⟩
      · rw [ite_eq_left hA, ite_eq_left hA, add_zero, hcA p _ hA]; rfl
      · rw [ite_eq_right hA, ite_eq_right hA, zero_add, hO p hp _ hA]; rfl
    filter_upwards [hcatch b ((later_limits htr stay root).2 ⟨hb, hbB⟩) (fun n => by
      by_cases hA : A n
      · rw [hcA b n hA]; exact hbc n hA
      · rw [hO b hbB n hA]; exact one_pos) ε hε] with N hN
    rw [hv b hbB, hv a haB] at hN
    linarith

/-- The household's incomes, with one unit to eat at the nodes before it joins. Nobody
gets it. It makes every sum below finite, and it is the same under every plan. -/
noncomputable def withOne (A : IHist S → Prop) (y : I → IHist S → ℝ) : I → IHist S → ℝ :=
  open Classical in fun i n => if A n then y i n else 1

omit [Fintype S] in
theorem one_eats {r : IHist S → ℝ} {y : I → IHist S → ℝ} (htr : E.tr = itree S)
    (stay : ∀ n k, ipar k = some n → A n → A k)
    (root : ∀ n, ipar n = none → ¬ A n → E.F0 j = 0) {p : IHist S → ℝ}
    (hp : ∀ n, Bare E.κ A n → p n = 0) (n : IHist S) :
    (A n → cN (later E A) r (withOne A y) j p n = cN E r y j p n) ∧
      (¬ A n → cN (later E A) r (withOne A y) j p n = 1) := by
  classical
  constructor <;> intro hA
  · show r n * ain E j p n + (if A n then y j n else 1) - p n = _
    rw [ite_eq_left hA]; rfl
  · show r n * ain E j p n + (if A n then y j n else 1) - p n = _
    rw [ite_eq_right hA, hp n (.out hA), bare_in htr stay root hp (.out hA)]; ring

open Classical in
/-- The two ways to count a plan's worth differ by the same amount for every plan. -/
theorem one_worth {r : IHist S → ℝ} {y : I → IHist S → ℝ} (htr : E.tr = itree S)
    (stay : ∀ n k, ipar k = some n → A n → A k)
    (root : ∀ n, ipar n = none → ¬ A n → E.F0 j = 0) {p : IHist S → ℝ}
    (hp : ∀ n, Bare E.κ A n → p n = 0) (N : ℕ) :
    dsum N (fun n => E.π j n * crraUtility σ (cN (later E A) r (withOne A y) j p n))
      = worthFrom E A σ r y j p N + dsum N fun n => if A n then 0 else E.π j n * crraUtility σ 1 := by
  unfold worthFrom dsum
  rw [← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  beta_reduce
  by_cases hA : A ⟨t, h⟩
  · rw [ite_eq_left hA, ite_eq_left hA, add_zero, (one_eats htr stay root hp _).1 hA]
  · rw [ite_eq_right hA, ite_eq_right hA, zero_add, (one_eats htr stay root hp _).2 hA]

open CompleteLoopTreeGain CompleteLoopTreeRangeInfinite in
/-- **A household that has joined and gains has a gain in income at its own marginal
utility (PROVED).** The incomes change only at nodes where it has joined, before date
`N0`. -/
theorem gain_from {r : IHist S → ℝ} {y y' : I → IHist S → ℝ} {a : IHist S → ℝ}
    (htr : E.tr = itree S) (hσ : 1 < σ) (hπ : ∀ n, 0 < E.π j n)
    (hκ : ∀ n, E.κ n = 0 ∨ E.κ n = 1) (stay : ∀ n k, ipar k = some n → A n → A k)
    (root : ∀ n, ipar n = none → ¬ A n → E.F0 j = 0) (hL : Limits E j a)
    (h0 : ∀ n, ¬ A n → a n = 0) (hpos : ∀ n, A n → 0 < cN E r y j a n)
    (hbest : ∀ b, Limits E j b → (∀ n, ¬ A n → b n = 0) → (∀ n, A n → 0 < cN E r y j b n) →
        ∀ ε > 0, ∀ᶠ N in atTop, worthFrom E A σ r y j b N ≤ worthFrom E A σ r y j a N + ε)
    {N0 : ℕ} (hg0 : ∀ k : IHist S, N0 ≤ k.1 → y' j k - y j k = 0)
    (hgA : ∀ k, ¬ A k → y' j k - y j k = 0) {b : IHist S → ℝ} (hb : Limits E j b)
    (hb0 : ∀ n, ¬ A n → b n = 0) (hbp : ∀ n, A n → 0 < cN E r y' j b n) {η : ℝ} (hη : 0 < η)
    (hfr : ∃ᶠ N in atTop, worthFrom E A σ r y j a N + η ≤ worthFrom E A σ r y' j b N) :
    0 < dsum N0 fun k => E.π j k * cN E r y j a k ^ (-σ) * (y' j k - y j k) := by
  classical
  have haB := bare_zero htr hL h0
  have hbB := bare_zero htr hb hb0
  set F : TreeEcon (IHist S) I := { later E A with u := fun _ => crraE σ } with hF
  have hκF : ∀ n, F.κ n = 0 ∨ F.κ n = 1 := fun n => by
    show (if Bare E.κ A n then (0 : ℝ) else E.κ n) = 0 ∨ (if Bare E.κ A n then (0 : ℝ) else E.κ n) = 1
    split_ifs
    · exact Or.inl rfl
    · exact hκ n
  set g : IHist S → ℝ := fun k => y' j k - y j k with hg
  set E1 := atNum F r (withOne A y) with hE1
  have hcF : ∀ (yy : I → IHist S → ℝ) (p : IHist S → ℝ) n, cN F r yy j p n = cN (later E A) r yy j p n :=
    fun _ _ _ => rfl
  have hLF : ∀ p : IHist S → ℝ, Limits F j p ↔ Limits (later E A) j p := fun _ => Iff.rfl
  have hup : ∀ (p : IHist S → ℝ) n, cnsA (incomeUp E1 j g) 0 j p n
      = cN (later E A) r (withOne A y') j p n := fun p n => by
    show r n * ain E j p n + ((if A n then y j n else 1) + if j = j then g n else 0) - p n
      = r n * ain E j p n + (if A n then y' j n else 1) - p n
    rw [ite_eq_left rfl]
    by_cases hA : A n
    · rw [ite_eq_left hA, ite_eq_left hA]; simp only [hg]; ring
    · rw [ite_eq_right hA, ite_eq_right hA, show g n = 0 from hgA n hA, add_zero]
  have hpF : ∀ {yy : I → IHist S → ℝ} {p : IHist S → ℝ}, (∀ n, Bare E.κ A n → p n = 0) →
      (∀ n, A n → 0 < cN E r yy j p n) → ∀ n, 0 < cN (later E A) r (withOne A yy) j p n :=
    fun {yy p} hp h n => by
      by_cases hA : A n
      · rw [(one_eats htr stay root hp n).1 hA]; exact h n hA
      · rw [(one_eats htr stay root hp n).2 hA]; exact one_pos
  have hva : ∀ (p : IHist S → ℝ), (∀ n, Bare E.κ A n → p n = 0) → (∀ n, A n → 0 < cN E r y j p n) →
      ∀ N, valN E1 0 j p N = worthFrom E A σ r y j p N
        + dsum N fun n => if A n then 0 else E.π j n * crraUtility σ 1 := fun p hp h N => by
    rw [← one_worth htr stay root hp N]
    refine dsum_congr fun n _ => ?_
    show E.π j n * crraE σ (cN (later E A) r (withOne A y) j p n) = _
    rw [crraE_eq (hpF hp h n)]
  have hvb : ∀ N, valN (incomeUp E1 j g) 0 j b N = worthFrom E A σ r y' j b N
        + dsum N fun n => if A n then 0 else E.π j n * crraUtility σ 1 := fun N => by
    rw [← one_worth htr stay root hbB N]
    refine dsum_congr fun n _ => ?_
    show E.π j n * crraE σ (cnsA (incomeUp E1 j g) 0 j b n) = _
    rw [hup, crraE_eq (hpF hbB hbp n)]
  have hσ0 : 0 < σ := by linarith
  have hbpos : ∀ n, 0 < cnsA (incomeUp E1 j g) 0 j b n := fun n => by
    rw [hup]; exact hpF hbB hbp n
  have hbf : Feasible (incomeUp E1 j g) 0 j b := by
    have e : incomeUp E1 j g = atNum F r (fun i k => withOne A y i k + if i = j then g k else 0) := rfl
    rw [e]
    refine (feasible_iff hκF fun n => ?_).2 ((hLF b).2 ((later_limits htr stay root).2 ⟨hb, hbB⟩))
    exact hbpos n
  have hgb := gain_bound (E := E1) (X := 0) (j := j) (a := a) (g := g) (N0 := N0)
    (du := fun x => x ^ (-σ)) hπ
    (fun k => by show 0 ≤ F.κ k; rcases hκF k with e | e <;> simp [e])
    (fun x hx y hy => by
      show crraE σ y ≤ crraE σ x + x ^ (-σ) * (y - x)
      rw [crraE_eq hx, crraE_eq hy]
      exact (crra_supergradient_general hσ0 (by linarith) hx).2 y hy)
    (fun k _ => Real.continuousAt_rpow_const _ _ (Or.inl (hpF haB hpos k).ne'))
    hg0 (fun k _ => hκF k)
    ((feasible_iff hκF (hpF haB hpos)).2 ((hLF a).2 ((later_limits htr stay root).2 ⟨hL, haB⟩)))
    (hpF haB hpos)
    (fun b' hb' hbp' ε hε => by
      have h1 := (later_limits htr stay root).1 ((hLF b').1 ((feasible_iff (E := F) (r := r) (y := withOne A y)
        (S := 0) (j := j) (a := b') hκF hbp').1 hb'))
      have h2 : ∀ n, A n → 0 < cN E r y j b' n := fun n hA => by
        rw [← (one_eats htr stay root h1.2 n).1 hA]; exact hbp' n
      filter_upwards [hbest b' h1.1 (fun n h => h1.2 n (.out h)) h2 ε hε] with N hN
      rw [hva b' h1.2 h2, hva a haB hpos]
      linarith) hbf hbpos
  obtain ⟨N, h1, h2⟩ := (hfr.and_eventually (hgb (η / 2) (half_pos hη))).exists
  rw [hvb, hva a haB hpos] at h2
  have hD : dsum N0 (fun k => E1.π j k * ((fun x => x ^ (-σ)) (cnsA E1 0 j a k) * g k))
      = dsum N0 fun k => E.π j k * cN E r y j a k ^ (-σ) * (y' j k - y j k) :=
    dsum_congr fun k _ => by
      show E.π j k * (cN (later E A) r (withOne A y) j a k ^ (-σ) * g k) = _
      by_cases hA : A k
      · rw [(one_eats htr stay root haB k).1 hA]; ring
      · rw [show g k = 0 from hgA k hA, show y' j k - y j k = 0 from hgA k hA]; ring
  rw [hD] at h2
  linarith

end House

/-! ## The economy that people join -/

section Economy

open DatedJointExistence CompleteLoopProduction CompleteLoopRationed CompleteLoopVoteTree
  CompleteLoopVoteTreeRange CompleteLoopVoteTreeBounds CompleteLoopVoteTreeCut CompleteLoopVoteMarket
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par IChance)

variable {S : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- **Who is in the economy, and how much each works.** `A j n` says that household `j` is
in the economy at node `n`. Before it joins it has no labour and owns nothing. From then on
it stays and has at least some fixed amount of labour, or it is there from the start, owns
claims and need not work. Labour adds up to one at every node. After a node with
financing closed nobody's labour is larger than it was there. Whoever is not there has no
cost of work and no vote. -/
structure Joins (W : VInf S I κ J) (A : I → IHist S → Prop) (lab : I → IHist S → ℝ) : Prop where
  stay : ∀ j n k, ipar k = some n → A j n → A j k
  nothing : ∀ j n, ipar n = none → ¬ A j n → W.x0 j = 0
  none_yet : ∀ j n, ¬ A j n → lab j n = 0
  nonneg : ∀ j n, 0 ≤ lab j n
  sum : ∀ n, ∑ j, lab j n = 1
  shut : ∀ j n k, W.kap n = 0 → ipar k = some n → lab j k ≤ lab j n
  /-- work costs somebody who is not there nothing -/
  no_cost : ∀ j n, ¬ A j n → ∀ C K, W.work j C K = 0
  /-- somebody who is not there, and so owns nothing, has no vote -/
  no_vote : ∀ j n, ¬ A j n → ∀ x : I → ℝ, x j = 0 → (W.rl n).weights x j = 0
  able : ∀ j, (∃ l > 0, ∀ n, A j n → l ≤ lab j n) ∨
    ((∀ n, A j n) ∧ W.ℓ j = 0 ∧ W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1)

variable {W : VInf S I κ J} {A : I → IHist S → Prop} {lab : I → IHist S → ℝ}

/-- **The economy with the people who join it.** Everything is `W`'s, and labour is `lab`.
Nobody's labour has a least amount that holds at all nodes, so `ℓ` is zero. -/
noncomputable def joined (W : VInf S I κ J) (P : Joins W A lab) : VInf S I κ J :=
  { W with
    ℓ := fun _ => 0
    lq := 1
    lab := lab
    keep :=
      { lq_pos := one_pos
        lq_le := le_rfl
        lab_low := fun j n => by rw [mul_zero]; exact P.nonneg j n
        lab_sum := fun _ n => P.sum n
        lab_shut := P.shut
        lo_ge := W.keep.lo_ge
        lo_le := W.keep.lo_le
        hi_le := W.keep.hi_le
        quota := W.keep.quota
        cont := W.keep.cont } }

/-- The economy in which everybody works a little from the start. It is used in the proof
only. -/
noncomputable def near (W : VInf S I κ J) (P : Joins W A lab) (hℓ : ∑ j, W.ℓ j = 1)
    (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1) : VInf S I κ J :=
  { W with
    lq := ε * W.lq
    lab := fun j n => (1 - ε) * lab j n + ε * W.lab j n
    keep :=
      { lq_pos := mul_pos h0 W.keep.lq_pos
        lq_le := (mul_le_of_le_one_left W.keep.lq_pos.le h1).trans W.keep.lq_le
        lab_low := fun j n => by
          have := mul_le_mul_of_nonneg_left (W.keep.lab_low j n) h0.le
          have := mul_nonneg (sub_nonneg.2 h1) (P.nonneg j n)
          linarith
        lab_sum := fun _ n => by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum, P.sum, W.keep.lab_sum hℓ]; ring
        lab_shut := fun j n k hk hp => add_le_add
          (mul_le_mul_of_nonneg_left (P.shut j n k hk hp) (sub_nonneg.2 h1))
          (mul_le_mul_of_nonneg_left (W.keep.lab_shut j n k hk hp) h0.le)
        lo_ge := W.keep.lo_ge
        lo_le := W.keep.lo_le
        hi_le := W.keep.hi_le
        quota := W.keep.quota
        cont := W.keep.cont } }

variable [Fintype S]

/-- **Household `j` is in the economy at `n` and gains when its incomes become `y'`.** It
has another plan from `n` on that keeps the limits, holds nothing before the household joins,
consumes a positive amount from then on, and is worth more by some `η` to infinitely many
depths. -/
def GainsIn (W : VInf S I κ J) (A : I → IHist S → Prop) (c : ℝ) (z : Plan (IHist S))
    (a : I → IHist S → ℝ) (j : I) (n : IHist S) (y' : I → IHist S → ℝ) : Prop :=
  A j n ∧ ∃ b, Limits (W.house c) j b ∧ (∀ k, ¬ Below (itree S) n k → b k = a j k) ∧
    (∀ k, ¬ A j k → b k = 0) ∧ (∀ k, A j k → 0 < cN (W.house c) (W.r c z) y' j b k) ∧
    ∃ η > 0, ∃ᶠ N in atTop, worthFrom (W.house c) (A j) (W.σ j) (W.r c z) (W.y c z) j (a j) N + η
      ≤ worthFrom (W.house c) (A j) (W.σ j) (W.r c z) y' j b N

/-- A coalition of people who are there carries a change: it is decisive under the node's
rule and every member gains. -/
def MovesIn (W : VInf S I κ J) (A : I → IHist S → Prop) (c : ℝ) (z : Plan (IHist S))
    (a : I → IHist S → ℝ) (n : IHist S) (y' : I → IHist S → ℝ) : Prop :=
  ∃ G : Finset I, VotingPower.Decisive ((W.rl n).weights (xN (W.full c) plain z a n)) (W.rl n).quota G ∧
    ∀ i ∈ G, GainsIn W A c z a i n y'

/-- **Plans, claims and capacity in an economy that people join.** Each household keeps the
limits. Before it joins it holds nothing and consumes nothing. From then on it consumes
a positive amount at every node, and its plan catches up with every other such plan.
Claims add up to capital, and capacity is what the voted investment builds. -/
structure JoinAlloc (W : VInf S I κ J) (A : I → IHist S → Prop) (c : ℝ) (z : Plan (IHist S))
    (a : I → IHist S → ℝ) : Prop where
  limits : ∀ j, Limits (W.house c) j (a j)
  before : ∀ j n, ¬ A j n → a j n = 0 ∧ cN (W.house c) (W.r c z) (W.y c z) j (a j) n = 0
  pos : ∀ j n, A j n → 0 < cN (W.house c) (W.r c z) (W.y c z) j (a j) n
  best : ∀ j b, Limits (W.house c) j b → (∀ n, ¬ A j n → b n = 0) →
    (∀ n, A j n → 0 < cN (W.house c) (W.r c z) (W.y c z) j b n) → ∀ ε > 0, ∀ᶠ N in atTop,
      worthFrom (W.house c) (A j) (W.σ j) (W.r c z) (W.y c z) j b N
        ≤ worthFrom (W.house c) (A j) (W.σ j) (W.r c z) (W.y c z) j (a j) N + ε
  clear : ∀ n, z n 0 = ∑ j, a j n
  build : ∀ n, z n 1 = capOut (W.full c) plain z n
  split_mem : ∀ n, z n 2 ∈ Set.Icc (W.lo n) (W.hi n)
  share_mem : ∀ n, z n 3 ∈ Set.Icc (0 : ℝ) 1

/-- **A vote equilibrium of an economy that people join.** `JoinAlloc` holds, and no
decisive coalition of people who are there gains from another split or another investment. -/
structure JoinEq (W : VInf S I κ J) (A : I → IHist S → Prop) (c : ℝ) (z : Plan (IHist S))
    (a : I → IHist S → ℝ) : Prop extends JoinAlloc W A c z a where
  split_unbeaten : ∀ n, ∀ τ ∈ Set.Icc (W.lo n) (W.hi n),
    ¬ MovesIn W A c z a n (ySplit (W.full c) plain z a n τ)
  invest_unbeaten : ∀ n, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
    ¬ MovesIn W A c z a n (yInv (W.full c) plain z a n θ)

/-- The ballots' slopes, for coalitions of people who are there. -/
structure SlopesIn (W : VInf S I κ J) (A : I → IHist S → Prop) (c : ℝ) (z : Plan (IHist S))
    (a : I → IHist S → ℝ) : Prop where
  split_up : ∀ n G, VotingPower.Decisive ((W.rl n).weights (xN (W.full c) plain z a n))
    (W.rl n).quota G → (∀ i ∈ G, A i n) → (∀ i ∈ G, 0 < dSplit (W.full c) plain z a n i) →
      z n 2 = W.hi n
  split_down : ∀ n G, VotingPower.Decisive ((W.rl n).weights (xN (W.full c) plain z a n))
    (W.rl n).quota G → (∀ i ∈ G, A i n) → (∀ i ∈ G, dSplit (W.full c) plain z a n i < 0) →
      z n 2 = W.lo n
  invest_up : ∀ n G, VotingPower.Decisive ((W.rl n).weights (xN (W.full c) plain z a n))
    (W.rl n).quota G → (∀ i ∈ G, A i n) → (∀ i ∈ G, 0 < W.dInv c plain z a n i) → z n 3 = 1
  invest_down : ∀ n G, VotingPower.Decisive ((W.rl n).weights (xN (W.full c) plain z a n))
    (W.rl n).quota G → (∀ i ∈ G, A i n) → (∀ i ∈ G, W.dInv c plain z a n i < 0) → z n 3 = 0

variable {lbar : ℝ} {k : ℕ}

theorem near_ok (h : InfOK W lbar k) (P : Joins W A lab) (hℓ : ∑ j, W.ℓ j = 1)
    (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1) :
    InfOK (near W P hℓ ε h0 h1) lbar k :=
  ⟨h.lam_nonneg, h.lam_le, h.open_or, h.rows, h.pr_pos, h.pr_root, h.pr_sum⟩

/-- The part of its later labour that the proof lends everybody on the cut at `T`. -/
noncomputable def lend (T : ℕ) : ℝ := 1 / ((T : ℝ) + 2)

theorem lend_pos (T : ℕ) : 0 < lend T := by unfold lend; positivity

theorem lend_half (T : ℕ) : lend T ≤ 1 / 2 := by
  unfold lend
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T)])

theorem lend_one (T : ℕ) : lend T ≤ 1 := (lend_half T).trans (by norm_num)

theorem lend_tend {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Tendsto (fun q => lend (φ q)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun T : ℕ => lend T) atTop (𝓝 0) := by
    unfold lend
    have := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 2)
    refine this.congr fun T => ?_
    show 1 / ((T + 2 : ℕ) : ℝ) = _
    push_cast; rfl
  exact h1.comp hφ.tendsto_atTop

omit [Fintype S] in
/-- The net wage never falls below one level, whoever works. -/
theorem wage_low {Nd : Type*} [Fintype Nd] {V : VTree Nd I κ J} {ψ : Nd → ℝ} {M ch m0 c : ℝ}
    (h : VHypT V lbar M ch ψ) (hm : 0 < m0) (hc : 0 < c) {z : Plan Nd} {a : I → Nd → ℝ}
    (hv : VoteEq V plain z a) {n : Nd} (hn : NodeBounds V lbar m0 M c ch z a n) :
    (V.prod.ω - (1 - V.tlo) * lbar) * V.prod.Y c m0 ≤ wgN V plain z n := by
  have h1 : V.tlo ≤ z n 2 := (V.keep.lo_ge n).trans (hv.split_mem n).1
  have h2 : (1 - z n 2) * V.lam n ≤ (1 - V.tlo) * lbar :=
    (mul_le_mul_of_nonneg_right (by linarith) (h.lam_nonneg n)).trans
      (mul_le_mul_of_nonneg_left (h.lam_le n) (by linarith [h.tlo_le, h.thi_le_one]))
  have h3 := h.wage_ok
  exact mul_le_mul (by linarith) (h.mreg.Y_mono hc hn.capacity.1 hm hn.capital.1)
    (h.mreg.Y_pos hc hm).le (by linarith)

set_option maxHeartbeats 1600000 in
/-- **The limit for an economy that people join (PROVED).** On the cut at `T` everybody
works a little, `lend T` of their labour in `W`. That part goes to zero as `T` grows. The
plans of a subsequence converge at every node to plans of the economy with the newcomers. -/
theorem join_core [DecidableEq S] [Nonempty S] [Nonempty I] (hb : VoteBase W.toVData lbar)
    (h : InfOK W lbar k) (P : Joins W A lab) {m0 M c cT ch : ℝ}
    (B : Bands.{u} W.toVData lbar k m0 M c cT ch) :
    ∃ (z : Plan (IHist S)) (a : I → IHist S → ℝ), JoinAlloc (joined W P) A cT z a ∧
      SlopesIn (joined W P) A cT z a ∧ (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
      (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧ z ∈ ZBox (W.full cT) M ch := by
  have hℓ := hb.ℓ_sum
  obtain ⟨h1, h2, h3, h4, h5, h6, hV⟩ := B
  have hfull : VHypT (W.full cT) lbar M ch (fun _ => m0) := full_hyp h fun T =>
    (hV (Hist S T) (W.cut T cT) rfl rfl (cut_ok h T cT) (root_sum h T cT)).1
  set U : ℕ → VInf S I κ J := fun T => near W P hℓ (lend T) (lend_pos T) (lend_one T) with hU
  have hT := fun T => hV (Hist S T) ((U T).cut T cT) rfl rfl
    (cut_ok (near_ok h P hℓ _ (lend_pos T) (lend_one T)) T cT)
    (root_sum (near_ok h P hℓ _ (lend_pos T) (lend_one T)) T cT)
  have hyp := fun T => (hT T).1
  choose zT aT hv hs hbd using fun T => (hT T).2.1
  have hnb := fun T => (hT T).2.2 (zT T) (aT T) (hv T) (hbd T)
  set lo := W.zlo m0 cT
  set hi := W.zhi M ch
  set ρ : IHist S → ℝ → ℝ := hold (fun _ => m0) M with hρ
  let r0 : Hist S 0 := ⟨⟨0, Nat.succ_pos 0⟩, Fin.elim0⟩
  have hcch : cT ≤ ch := (hyp 0).cl_le r0
  have hmM : m0 ≤ M := h2.trans h3
  have hlohi : ∀ n i, lo n i ≤ hi n i := by
    intro n i
    fin_cases i
    · exact hmM
    · exact hcch
    · exact W.keep.lo_le hb.tlo_le n
    · show (0 : ℝ) ≤ 1; norm_num
  have hg0 : 0 ≤ gTop W.toVData M := by
    obtain ⟨e1, e2⟩ := (hnb 0 r0).claims (Classical.arbitrary I)
    exact e1.trans e2
  have hab : ∀ T j n, CompleteLoopTreeInf.ext T (aT T j) n ∈ Set.Icc 0 (gTop W.toVData M) :=
      fun T j n => by
    unfold CompleteLoopTreeInf.ext
    split_ifs
    · exact (hnb T _).claims j
    · exact ⟨le_rfl, hg0⟩
  set v : ℕ → IHist S → Fin 4 → ℝ := fun T n i =>
    clampR (lo n i) (hi n i) (CompleteLoopTreeInf.ext T (fun m => zT T m i) n) with hvdef
  -- plans and decisions converge at every node along one subsequence of dates
  obtain ⟨φ, hφ, a, z, hzbox, hla, hzc⟩ : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (a : I → IHist S → ℝ) (z : Plan (IHist S)), (∀ n i, z n i ∈ Set.Icc (lo n i) (hi n i)) ∧
        (∀ j n, Tendsto (fun q => CompleteLoopTreeInf.ext (φ q) (aT (φ q) j) n) atTop
          (𝓝 (a j n))) ∧ ∀ n i, Tendsto (fun q => v (φ q) n i) atTop (𝓝 (z n i)) := by
    have hK : IsCompact ((Set.pi Set.univ fun _ : I => Set.pi Set.univ fun _ : IHist S =>
        Set.Icc 0 (gTop W.toVData M)) ×ˢ Set.pi Set.univ fun n : IHist S =>
          Set.pi Set.univ fun i : Fin 4 => Set.Icc (lo n i) (hi n i)) :=
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).prod
        (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc)
    obtain ⟨⟨a, vs⟩, ⟨-, hvs⟩, φ, hφ, hl⟩ := hK.tendsto_subseq
      (x := fun T => (fun j => CompleteLoopTreeInf.ext T (aT T j), v T))
      fun T => ⟨fun j _ n _ => hab T j n, fun n _ i _ => clampR_mem (hlohi n i) _⟩
    exact ⟨φ, hφ, a, vs, fun n i => hvs n trivial i trivial, fun j n =>
      tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ((continuous_fst.tendsto _).comp hl) j) n,
      fun n i => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp hl) n) i⟩
  set zc : ℕ → Plan (IHist S) := fun q => v (φ q) with hzcdef
  set ac : ℕ → I → IHist S → ℝ := fun q j => CompleteLoopTreeInf.ext (φ q) (aT (φ q) j) with hacdef
  have hin : ∀ T (m : Hist S T), Inner ((U T).cut T cT) m →
      m0 ≤ zT T m 0 ∧ zT T m 0 ≤ M ∧ zT T m 1 ≤ ch := by
    rintro T m ⟨kk, hkk⟩
    have e1 : kN ((U T).cut T cT) plain (zT T) kk = zT T m 0 := by unfold kN; rw [hkk]; rfl
    have e2 : cap ((U T).cut T cT) (zT T) kk = zT T m 1 := by unfold cap; rw [hkk]
    exact ⟨e1 ▸ (hnb T kk).capital.1, e1 ▸ (hnb T kk).capital.2, e2 ▸ (hnb T kk).capacity.2⟩
  have hmem : ∀ T (m : Hist S T), m.1.val < T → ∀ i, zT T m i ∈
      Set.Icc (lo (emb T m) i) (hi (emb T m) i) := by
    intro T m hm i
    have hi' := hin T m (inner_cut hm)
    fin_cases i
    · exact ⟨hi'.1, hi'.2.1⟩
    · exact ⟨build_ge (hyp T) (hv T) (fun n hn => ⟨(hin T n hn).1, (hin T n hn).2.1⟩)
        (fun n => (hnb T n).capacity.2) m, hi'.2.2⟩
    · exact (hv T).split_mem m
    · exact (hv T).share_mem m
  have hev : ∀ (n : IHist S) (d : ℕ), ∀ᶠ q in atTop, n.1 + d < φ q := fun n d =>
    eventually_atTop.2 ⟨n.1 + d + 1, fun q hq => lt_of_lt_of_le (show n.1 + d < q by omega)
      (hφ.id_le q)⟩
  have hhere : ∀ q (m : Hist S (φ q)), m.1.val < φ q → ∀ i,
      zc q (emb (φ q) m) i = zT (φ q) m i := by
    intro q m hm i
    show clampR (lo _ i) (hi _ i) (CompleteLoopTreeInf.ext (φ q) (fun m => zT (φ q) m i)
      (emb (φ q) m)) = _
    rw [ext_emb, clampR_eq (hmem _ m hm i)]
  have hAg : ∀ q (m : Hist S (φ q)), m.1.val < φ q → Agree (zT (φ q)) (zc q) m0 M m := by
    intro q m hq
    refine ⟨hhere q m hq, ⟨(hmem _ m hq 0).1, (hmem _ m hq 0).2⟩, fun p hp => ?_⟩
    have hr : m.1.val = p.1.val + 1 := (histTree S (φ q)).rank_par _ _ hp
    have hp' : p.1.val < φ q := by omega
    exact ⟨hhere q p hp', (hmem _ p hp' 0).1, (hmem _ p hp' 0).2⟩
  have hzct : Tendsto zc atTop (𝓝 z) :=
    tendsto_pi_nhds.2 fun n => tendsto_pi_nhds.2 fun i => hzc n i
  have hzcB : ∀ q, zc q ∈ ZBox (W.full cT) M ch := fun q n => by
    have hb' : ∀ i, zc q n i ∈ Set.Icc (lo n i) (hi n i) := fun i => clampR_mem (hlohi n i) _
    exact ⟨⟨h1.le.trans (hb' 0).1, (hb' 0).2⟩, hb' 1, hb' 2, hb' 3⟩
  have hzB : z ∈ ZBox (W.full cT) M ch := fun n =>
    ⟨⟨h1.le.trans (hzbox n 0).1, (hzbox n 0).2⟩, hzbox n 1, hzbox n 2, hzbox n 3⟩
  have hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M := fun n => hzbox n 0
  have hzw : Tendsto zc atTop (𝓝[ZBox (W.full cT) M ch] z) :=
    tendsto_nhdsWithin_iff.2 ⟨hzct, Eventually.of_forall hzcB⟩
  -- returns, wages and labour converge
  have hN1 : ∀ m, Tendsto (fun q => (nums ((U (φ q)).full cT) ρ (zc q)).1 m) atTop
      (𝓝 ((nums ((joined W P).full cT) ρ z).1 m)) := fun m =>
    tendsto_pi_nhds.1 ((continuous_fst.tendsto _).comp
      (((nums_cont (MM := M) hfull).continuousWithinAt hzB).tendsto.comp hzw)) m
  have hwg : ∀ m, Tendsto (fun q => wgN (W.full cT) ρ (zc q) m) atTop
      (𝓝 (wgN (W.full cT) ρ z m)) := fun m =>
    ((wgN_cont (MM := M) hfull m).continuousWithinAt hzB).tendsto.comp hzw
  have hlab : ∀ j m, Tendsto (fun q => (U (φ q)).lab j m) atTop (𝓝 (lab j m)) := fun j m => by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub (lend_tend hφ)).mul_const (lab j m) |>.add
      ((lend_tend hφ).mul_const (W.lab j m))
    rwa [sub_zero, one_mul, zero_mul, add_zero] at this
  have hN2 : ∀ j m, Tendsto (fun q => (nums ((U (φ q)).full cT) ρ (zc q)).2 j m) atTop
      (𝓝 ((nums ((joined W P).full cT) ρ z).2 j m)) := fun j m => (hlab j m).mul (hwg m)
  obtain ⟨hnp, hcp⟩ := nums_hold_plain (V := (joined W P).full cT) (ψ := fun _ => m0) (M := M)
    (z := z) fun n _ => hband n
  have hclear : ∀ n, z n 0 = ∑ j, a j n := by
    intro n
    have t2 : Tendsto (fun q => ∑ j, ac q j n) atTop (𝓝 (∑ j, a j n)) :=
      tendsto_finsetSum _ fun j _ => hla j n
    have t3 : ∀ᶠ q in atTop, zc q n 0 = ∑ j, ac q j n := by
      filter_upwards [hev n 0] with q hq
      have hq' : n.1 < φ q := by omega
      refine (hhere q (cutN (φ q) n hq'.le) hq' 0).trans ?_
      rw [(hv _).clear]
      exact sum_congr rfl fun j _ => (ext_cut _ hq'.le).symm
    exact tendsto_nhds_unique (hzc n 0) (t2.congr' (t3.mono fun q e => e.symm))
  have hbuild : ∀ n, z n 1 = capOut ((joined W P).full cT) plain z n := by
    intro n
    have hco := ((capOut_cont (MM := M) hfull n).continuousWithinAt hzB).tendsto.comp hzw
    have t3 : ∀ᶠ q in atTop, zc q n 1 = capOut (W.full cT) ρ (zc q) n := by
      filter_upwards [hev n 0] with q hq
      have hq' : n.1 < φ q := by omega
      refine (hhere q (cutN (φ q) n hq'.le) hq' 1).trans ?_
      rw [(hv _).build]
      exact (capOut_loc (hAg q (cutN (φ q) n hq'.le) hq') hq').symm
    have := tendsto_nhds_unique (hzc n 1) (hco.congr' (t3.mono fun q e => e.symm))
    rw [this, ← hcp]; rfl
  -- the household that joins
  set w0 := (W.prod.ω - (1 - W.tlo) * lbar) * W.prod.Y c m0 with hw0
  have hw0p : 0 < w0 := mul_pos (sub_pos.2 hfull.wage_ok) (hfull.mreg.Y_pos h4 h1)
  have hd : 0 ≤ 1 - W.P.δ := sub_nonneg.mpr hb.reg.δ_le_one
  have hplan : ∀ j, Limits ((joined W P).house cT) j (a j) ∧
      (∀ n, ¬ A j n → a j n = 0 ∧ cN ((joined W P).house cT) ((joined W P).r cT z)
        ((joined W P).y cT z) j (a j) n = 0) ∧
      (∀ n, A j n → 0 < cN ((joined W P).house cT) ((joined W P).r cT z)
        ((joined W P).y cT z) j (a j) n) ∧
      ∀ b, Limits ((joined W P).house cT) j b → (∀ n, ¬ A j n → b n = 0) →
        (∀ n, A j n → 0 < cN ((joined W P).house cT) ((joined W P).r cT z)
          ((joined W P).y cT z) j b n) → ∀ ε > 0, ∀ᶠ N in atTop,
        worthFrom ((joined W P).house cT) (A j) (W.σ j) ((joined W P).r cT z)
            ((joined W P).y cT z) j b N
          ≤ worthFrom ((joined W P).house cT) (A j) (W.σ j) ((joined W P).r cT z)
            ((joined W P).y cT z) j (a j) N + ε := fun j => by
    have hF0 : 0 ≤ W.x0 j * W.P.K0 := mul_nonneg (hb.x0_nonneg j) hb.reg.K0_pos.le
    have hrt : ∀ n, ipar n = none → ¬ A j n → ((joined W P).house cT).F0 j = 0 := fun n h7 h8 => by
      show W.x0 j * W.P.K0 = 0
      rw [P.nothing j n h7 h8, zero_mul]
    have hy0 : ∀ T n, 0 ≤ (nums ((U T).cut T cT) plain (zT T)).2 j n := fun T n =>
      (mul_nonneg (U T).keep.lq_pos.le (mul_nonneg (hb.ℓ_nonneg j) hw0p.le)).trans
        ((hnb T n).income j).1
    obtain ⟨pl, low, Q, hp1, hp2, hp2', hp3, hp4⟩ : ∃ (pl low : IHist S → ℝ) (Q : ℝ),
        Limits (later ((joined W P).house cT) (A j)) j pl ∧ (∀ n, 0 < low n) ∧
        (∀ n, ¬ A j n → low n ≤ 1) ∧
        (∀ T (n : Hist S T), A j (emb T n) → low (emb T n)
          ≤ (nums ((U T).cut T cT) plain (zT T)).1 n * ain ((joined W P).house cT) j pl (emb T n)
            + (nums ((U T).cut T cT) plain (zT T)).2 j n - pl (emb T n)) ∧
        Tendsto (fun N => dsum N fun n => ((joined W P).house cT).π j n
          * low n ^ (1 - W.σ j)) atTop (𝓝 Q) := by
      rcases P.able j with ⟨l, hl0, hl⟩ | ⟨hA, hlz, hβ⟩
      · have hx : ∀ n, 0 ≤ ain ((joined W P).house cT) j (fun _ => (0 : ℝ)) n := fun n => by
          unfold ain
          rcases ((joined W P).house cT).tr.par n with _ | m
          · exact hF0
          · exact le_rfl
        have hlp : 0 < min 1 (l / 2 * w0) := lt_min one_pos (mul_pos (half_pos hl0) hw0p)
        obtain ⟨Q, hQ⟩ := disc_sum (chance_of h) (hb.reg.β_pos j) (hb.β_lt_one j)
        refine ⟨fun _ => 0, fun _ => min 1 (l / 2 * w0), min 1 (l / 2 * w0) ^ (1 - W.σ j) * Q,
          (later_limits rfl (P.stay j) hrt).2
            ⟨fun n => ⟨le_rfl, fun _ => mul_nonneg hd (hx n)⟩, fun _ _ => rfl⟩,
          fun _ => hlp, fun _ _ => min_le_left _ _, fun T n hA => ?_, ?_⟩
        · have e1 := mul_nonneg (hnb T n).returns.1 (hx (emb T n))
          have e2 : l / 2 ≤ (U T).lab j (emb T n) := by
            show _ ≤ (1 - lend T) * lab j (emb T n) + lend T * W.lab j (emb T n)
            have e3 := mul_le_mul_of_nonneg_left (hl _ hA) (sub_nonneg.2 (lend_one T))
            have e4 := mul_nonneg (lend_pos T).le
              ((mul_nonneg W.keep.lq_pos.le (hb.ℓ_nonneg j)).trans (W.keep.lab_low j (emb T n)))
            have e5 := mul_le_mul_of_nonneg_right (lend_half T) hl0.le
            linarith
          have e6 : l / 2 * w0 ≤ (nums ((U T).cut T cT) plain (zT T)).2 j n :=
            mul_le_mul e2 (wage_low (hyp T) h1 h4 (hv T) (hnb T n)) hw0p.le
              ((half_pos hl0).le.trans e2)
          have e7 := min_le_right 1 (l / 2 * w0)
          linarith
        · refine (hQ.const_mul _).congr fun N => ?_
          rw [← dsum_cmul]
          exact dsum_congr fun n _ => mul_comm _ _
      · obtain ⟨pl, low, Q, hp1, hp2, hp3, hp4⟩ := safe_plan (yl := 0) hb h cT (j := j)
          (fun e => absurd hlz e.ne') le_rfl (Or.inr hβ)
        have hno : ∀ n, ¬ Bare ((joined W P).house cT).κ (A j) n := fun n hB => by
          induction hB with
          | out h => exact h (hA _)
          | shut _ _ _ ih => exact ih
        exact ⟨pl, low, Q, (later_limits rfl (P.stay j) hrt).2
          ⟨hp1, fun n hB => absurd hB (hno n)⟩, hp2, fun n h7 => absurd (hA n) h7,
          fun T n _ => hp3 _ _ _ (return_ge (hyp T) (hv T) (hbd T) n) (hy0 T n), hp4⟩
    refine join_limit (E := (joined W P).house cT) (j := j) (σ := W.σ j) rfl
      (hb.σ_gt_one j) (fun n => mul_pos (pow_pos (hb.reg.β_pos j) _) (h.pr_pos n))
      hF0 hd (P.stay j) hrt hφ
      (rT := fun T => (nums ((U T).cut T cT) plain (zT T)).1)
      (yT := fun T => (nums ((U T).cut T cT) plain (zT T)).2) (aT := fun T => aT T j)
      (fun T n => return_ge (hyp T) (hv T) (hbd T) n) hy0
      (fun T => (hv T).best j) (r := (joined W P).r cT z) (y := (joined W P).y cT z) (a := a j)
      (fun n => ?_) (fun n => ?_) (fun n hA => ?_) (hla j) hp1 hp2 hp2' hp3 hp4
    · have := hN1 n
      rw [hnp] at this
      refine this.congr' ?_
      filter_upwards [hev n 0] with q hq
      have hq' : n.1 < φ q := by omega
      rw [ext_cut _ hq'.le]
      exact (nums_loc (hAg q (cutN (φ q) n hq'.le) hq') hq').1
    · have := hN2 j n
      rw [hnp] at this
      refine this.congr' ?_
      filter_upwards [hev n 0] with q hq
      have hq' : n.1 < φ q := by omega
      rw [ext_cut _ hq'.le]
      exact (nums_loc (hAg q (cutN (φ q) n hq'.le) hq') hq').2 j
    · show lab j n * _ = 0
      rw [P.none_yet j n hA, zero_mul]
  have hAl : JoinAlloc (joined W P) A cT z a :=
    { limits := fun j => (hplan j).1
      before := fun j => (hplan j).2.1
      pos := fun j => (hplan j).2.2.1
      best := fun j => (hplan j).2.2.2
      clear := hclear
      build := hbuild
      split_mem := fun n => hzbox n 2
      share_mem := fun n => hzbox n 3 }
  refine ⟨z, a, hAl, ?_, hband, fun n => hzbox n 1, hzB⟩
  -- the ballots' slopes converge where people are there
  have hkN : ∀ m, Tendsto (fun q => kN (W.full cT) ρ (zc q) m) atTop
      (𝓝 (kN (W.full cT) ρ z m)) := fun m =>
    ((continuousOn_univ.1 (kN_cont (V := W.full cT) (ψ := fun _ => m0) (M := M) m)).tendsto z).comp
      hzct
  have hcap : ∀ m, Tendsto (fun q => cap (W.full cT) (zc q) m) atTop (𝓝 (cap (W.full cT) z m)) :=
    fun m => ((continuousOn_univ.1 (cap_cont (V := W.full cT) m)).tendsto z).comp hzct
  have hain : ∀ (u : I → ℝ → ℝ) j m, Tendsto (fun q => ain (frame (W.full cT) u) j (ac q j) m)
      atTop (𝓝 (ain (frame (W.full cT) u) j (a j) m)) := by
    intro u j m
    unfold ain
    rcases (frame (W.full cT) u).tr.par m with _ | p
    · exact tendsto_const_nhds
    · exact hla j p
  have hKp : ∀ m, 0 < kN (W.full cT) ρ z m := fun m => kN_pos hfull z m
  have hCp : ∀ m, 0 < cap (W.full cT) z m := fun m => cap_pos hfull hzB m
  have hxN : ∀ m j, Tendsto (fun q => xN ((U (φ q)).full cT) ρ (zc q) (ac q) m j) atTop
      (𝓝 (xN ((joined W P).full cT) ρ z a m j)) := fun m j =>
    (hain (fun j => crraUtility (W.σ j)) j m).div (hkN m) (hKp m).ne'
  obtain ⟨ex, emu, eds, edi⟩ := marg_hold_plain (W := joined W P) (c := cT) (a := a) hband
  have hcN : ∀ j m, Tendsto (fun q => cN (frame (W.full cT) fun j => crraUtility (W.σ j))
      (nums ((U (φ q)).full cT) ρ (zc q)).1 (nums ((U (φ q)).full cT) ρ (zc q)).2 j (ac q j) m) atTop
      (𝓝 (cN (frame (W.full cT) fun j => crraUtility (W.σ j))
        (nums ((joined W P).full cT) ρ z).1 (nums ((joined W P).full cT) ρ z).2 j (a j) m)) :=
    fun j m => (((hN1 m).mul (hain _ j m)).add (hN2 j m)).sub (hla j m)
  have hcNp : ∀ j m, A j m → 0 < cN (frame (W.full cT) fun j => crraUtility (W.σ j))
      (nums ((joined W P).full cT) ρ z).1 (nums ((joined W P).full cT) ρ z).2 j (a j) m :=
    fun j m hA => by rw [hnp]; exact hAl.pos j m hA
  have hmu : ∀ j m, A j m → Tendsto (fun q => mu ((U (φ q)).full cT) ρ (zc q) (ac q) j m) atTop
      (𝓝 (mu ((joined W P).full cT) ρ z a j m)) := fun j m hA =>
    tendsto_const_nhds.mul ((hcN j m).rpow_const (Or.inl (hcNp j m hA).ne'))
  have hdS : ∀ m j, A j m → Tendsto (fun q => dSplit ((U (φ q)).full cT) ρ (zc q) (ac q) m j) atTop
      (𝓝 (dSplit ((joined W P).full cT) ρ z a m j)) := fun m j hA =>
    (hmu j m hA).mul ((hlab j m).sub (hxN m j))
  have hmpc : ∀ m, Tendsto (fun q => mpc (W.full cT) ρ (zc q) m) atTop
      (𝓝 (mpc (W.full cT) ρ z m)) := fun m =>
    tendsto_const_nhds.mul
      (((hfull.mreg.bs_cont.continuousAt (Ioi_mem_nhds (hKp m))).tendsto.comp (hkN m)).mul
        ((hcap m).rpow_const (Or.inl (hCp m).ne')))
  have hmInc : ∀ m j, Tendsto (fun q => mInc ((U (φ q)).full cT) ρ (zc q) (ac q) m j) atTop
      (𝓝 (mInc ((joined W P).full cT) ρ z a m j)) := fun m j =>
    ((hxN m j).mul ((((tendsto_const_nhds.sub ((hzc m 2).mul tendsto_const_nhds)).mul (hmpc m)).add
      ((tendsto_const_nhds.mul (hmpc m)).sub tendsto_const_nhds)))).add
      ((hlab j m).mul (((tendsto_const_nhds.sub ((tendsto_const_nhds.sub (hzc m 2)).mul
        tendsto_const_nhds)).mul (hmpc m))))
  have hdI : ∀ m j, A j m → Tendsto (fun q => (U (φ q)).dInv cT ρ (zc q) (ac q) m j) atTop
      (𝓝 ((joined W P).dInv cT ρ z a m j)) := fun m j hA =>
    (((hmu j m hA).mul (hxN m j)).neg).add
      (tendsto_finsetSum _ fun s _ => ((hmu j (ich m s) (P.stay j _ _ (ipar_ich m s) hA)).mul
        (hmInc (ich m s) j)).div_const _)
  have hwt : ∀ m j, Tendsto (fun q => (W.rl m).weights (xN ((U (φ q)).full cT) ρ (zc q) (ac q) m) j)
      atTop (𝓝 ((W.rl m).weights (xN ((joined W P).full cT) ρ z a m) j)) := fun m j =>
    ((W.keep.cont hfull.weights_cont m j).tendsto _).comp (tendsto_pi_nhds.2 fun j => hxN m j)
  have hcut : ∀ (n : IHist S) q (hq : n.1 < φ q),
      xN ((U (φ q)).full cT) ρ (zc q) (ac q) n = xN ((U (φ q)).cut (φ q) cT) plain (zT (φ q))
        (aT (φ q)) (cutN (φ q) n hq.le) ∧
      dSplit ((U (φ q)).full cT) ρ (zc q) (ac q) n
        = dSplit ((U (φ q)).cut (φ q) cT) plain (zT (φ q)) (aT (φ q)) (cutN (φ q) n hq.le) := by
    intro n q hq
    exact ⟨funext fun j => xN_loc (hAg q (cutN (φ q) n hq.le) hq) j,
      funext fun j => dSplit_loc (hAg q (cutN (φ q) n hq.le) hq) hq j⟩
  have hcutI : ∀ (n : IHist S) q (hq : n.1 + 1 < φ q),
      (U (φ q)).dInv cT ρ (zc q) (ac q) n
        = dInv ((U (φ q)).cut (φ q) cT) plain (zT (φ q)) (aT (φ q)) (cutN (φ q) n (by omega)) := by
    intro n q hq
    exact funext fun j => dInv_loc (n := cutN (φ q) n (by omega)) hq
      (hAg q (cutN (φ q) n (by omega)) (by show n.1 < φ q; omega))
      (fun s => hAg q (CompleteLoopRepairRisk.child (cutN (φ q) n (by omega)) (by
        show n.1 < φ q; omega) s) (by show n.1 + 1 < φ q; exact hq)) j
  refine ⟨fun n G hG hA hp => ?_, fun n G hG hA hp => ?_, fun n G hG hA hp => ?_,
    fun n G hG hA hp => ?_⟩
  all_goals rw [← ex] at hG
  · rw [← eds] at hp
    refine lim_of_ev (hzc n 2) ?_
    filter_upwards [hev n 0, decisive_ev (hwt n) hG, (eventually_all_finset G).2 fun i hi =>
      (hdS n i (hA i hi)).eventually (lt_mem_nhds (hp i hi))] with q hq hd hgain
    have hq' : n.1 < φ q := by omega
    obtain ⟨e1, e2⟩ := hcut n q hq'
    refine Eq.trans (hhere q (cutN (φ q) n hq'.le) hq' 2) ?_
    rw [e1] at hd
    exact (hs (φ q)).split_up _ G hd fun i hi => by rw [← e2]; exact hgain i hi
  · rw [← eds] at hp
    refine lim_of_ev (hzc n 2) ?_
    filter_upwards [hev n 0, decisive_ev (hwt n) hG, (eventually_all_finset G).2 fun i hi =>
      (hdS n i (hA i hi)).eventually (gt_mem_nhds (hp i hi))] with q hq hd hgain
    have hq' : n.1 < φ q := by omega
    obtain ⟨e1, e2⟩ := hcut n q hq'
    refine Eq.trans (hhere q (cutN (φ q) n hq'.le) hq' 2) ?_
    rw [e1] at hd
    exact (hs (φ q)).split_down _ G hd fun i hi => by rw [← e2]; exact hgain i hi
  · rw [← edi] at hp
    refine lim_of_ev (hzc n 3) ?_
    filter_upwards [hev n 1, decisive_ev (hwt n) hG, (eventually_all_finset G).2 fun i hi =>
      (hdI n i (hA i hi)).eventually (lt_mem_nhds (hp i hi))] with q hq hd hgain
    have hq' : n.1 < φ q := by omega
    obtain ⟨e1, -⟩ := hcut n q hq'
    refine Eq.trans (hhere q (cutN (φ q) n hq'.le) hq' 3) ?_
    rw [e1] at hd
    exact (hs (φ q)).invest_up _ G hd fun i hi => by
      rw [← hcutI n q hq]; exact hgain i hi
  · rw [← edi] at hp
    refine lim_of_ev (hzc n 3) ?_
    filter_upwards [hev n 1, decisive_ev (hwt n) hG, (eventually_all_finset G).2 fun i hi =>
      (hdI n i (hA i hi)).eventually (gt_mem_nhds (hp i hi))] with q hq hd hgain
    have hq' : n.1 < φ q := by omega
    obtain ⟨e1, -⟩ := hcut n q hq'
    refine Eq.trans (hhere q (cutN (φ q) n hq'.le) hq' 3) ?_
    rw [e1] at hd
    exact (hs (φ q)).invest_down _ G hd fun i hi => by
      rw [← hcutI n q hq]; exact hgain i hi

/-! ## No coalition of people who are there gains -/

/-- **Somebody who is there and gains has a positive income gain (PROVED).** `gain_from`
read on the voting economy. -/
theorem gain_in {W : VInf S I κ J} {c : ℝ} {z : Plan (IHist S)} {a : I → IHist S → ℝ}
    (hA : JoinAlloc W A c z a) (stay : ∀ j n k, ipar k = some n → A j n → A j k)
    (nothing : ∀ j n, ipar n = none → ¬ A j n → W.x0 j = 0) (hσ : ∀ j, 1 < W.σ j)
    (hπ : ∀ j n, 0 < (W.house c).π j n) (hκ : ∀ n, W.kap n = 0 ∨ W.kap n = 1) {j : I}
    {n : IHist S} {y' : I → IHist S → ℝ} {N0 : ℕ}
    (hg0 : ∀ k : IHist S, N0 ≤ k.1 → y' j k - W.y c z j k = 0)
    (hgA : ∀ k, ¬ A j k → y' j k - W.y c z j k = 0) (hG : GainsIn W A c z a j n y') :
    0 < dsum N0 (fun k => mu (W.full c) plain z a j k * (y' j k - W.y c z j k)) := by
  obtain ⟨-, b, hbl, -, hb0, hbp, η, hη, hfr⟩ := hG
  exact gain_from (E := W.house c) (j := j) (r := W.r c z) (y := W.y c z) (y' := y') rfl (hσ j)
    (hπ j) hκ (stay j)
    (fun n h7 h8 => by show W.x0 j * W.P.K0 = 0; rw [nothing j n h7 h8, zero_mul]) (hA.limits j)
    (fun n h => (hA.before j n h).1) (hA.pos j) (hA.best j) hg0 hgA hbl hb0 hbp hη hfr

/-- **No split beats the one in force (PROVED).** -/
theorem split_in {W0 : VInf S I κ J} (P : Joins W0 A lab) {c M ch m0 : ℝ} {z : Plan (IHist S)}
    {a : I → IHist S → ℝ} (hA : JoinAlloc (joined W0 P) A c z a)
    (hs : SlopesIn (joined W0 P) A c z a) (hfull : VHypT (W0.full c) lbar M ch (fun _ => m0))
    (hzB : z ∈ ZBox (W0.full c) M ch) (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) :
    ∀ n, ∀ τ ∈ Set.Icc (W0.lo n) (W0.hi n),
      ¬ MovesIn (joined W0 P) A c z a n (ySplit ((joined W0 P).full c) plain z a n τ) := by
  classical
  rintro n τ hτ ⟨G, hG, hgain⟩
  set W := joined W0 P with hW
  have hk : kN (W0.full c) plain z = kN (W0.full c) (hold (fun _ => m0) M) z :=
    (kN_plain (V := W0.full c) fun n _ => hband n).symm
  have hKp : 0 < kN (W0.full c) plain z n := by rw [hk]; exact kN_pos hfull z n
  have hx : ∀ j, 0 ≤ xN (W.full c) plain z a n j := fun j => by
    refine div_nonneg ?_ hKp.le
    unfold ain
    rcases (frame (W.full c) fun j => crraUtility ((W.full c).σ j)).tr.par n with _ | p
    · exact mul_nonneg (hfull.x0_nonneg j) hfull.reg.K0_pos.le
    · exact (hA.limits j p).1
  have hy : 0 < yN (W0.full c) plain z n := by
    unfold yN; rw [hk]; exact yN_pos hfull hzB n
  have hin : ∀ i ∈ G, A i n := fun i hi => (hgain i hi).1
  refine ballot_of_slopes (decisive_nonempty (W0.keep.quota hfull.quota n) hx hG) hτ
    (mul_nonneg (hfull.lam_nonneg n) hy.le) (hs.split_up n G hG hin) (hs.split_down n G hG hin)
    fun i hi => ?_
  have hz0 : ∀ k, k ≠ n → ySplit (W.full c) plain z a n τ i k - W.y c z i k = 0 := fun k hkn => by
    unfold ySplit VInf.y; rw [ite_eq_right hkn]; ring
  have h1 := gain_in (N0 := n.1 + 1) hA P.stay P.nothing hfull.σ_gt_one
    (fun j k => mul_pos (pow_pos (hfull.reg.β_pos j) _) (hfull.pr_pos k)) hfull.kap_open
    (fun (k : IHist S) (hk' : n.1 + 1 ≤ k.1) => hz0 k fun e => by rw [e] at hk'; omega)
    (fun k hk' => hz0 k fun e => hk' (e ▸ hin i hi)) (hgain i hi)
  rw [dsum_one (n := n) (by omega) _ fun k hkn => by rw [hz0 k hkn, mul_zero]] at h1
  refine h1.trans_le (le_of_eq ?_)
  unfold ySplit VInf.y dSplit; rw [ite_eq_left rfl]
  show _ = (τ - z n 2) * (W0.lam n * yN (W.full c) plain z n * _)
  show mu (W.full c) plain z a i n * (_ + (τ - z n 2) * (W0.lam n * _) * _ - _) = _
  ring

omit [Fintype S] in
/-- **More capacity at a next node adds at most its marginal income there (PROVED)**, in the
economy with the newcomers. It holds when everybody works a little from the start, and both
sides are linear in labour. -/
theorem inc_in {W0 : VInf S I κ J} (P : Joins W0 A lab) {c M ch m0 : ℝ} {z : Plan (IHist S)}
    {a : I → IHist S → ℝ} (hfull : VHypT (W0.full c) lbar M ch (fun _ => m0))
    (hzB : z ∈ ZBox (W0.full c) M ch)
    (hcap : ∀ n, z n 1 = capOut (W0.full c) (hold (fun _ => m0) M) z n) {n k : IHist S}
    (hk : ipar k = some n)
    (hJ : 0 < topN (W0.full c) (hold (fun _ => m0) M) z n - baseN (W0.full c) z n) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (j : I)
    (hx : 0 ≤ xN ((joined W0 P).full c) (hold (fun _ => m0) M) z a k j) :
    incN ((joined W0 P).full c) (hold (fun _ => m0) M) z a j k
          (capTh ((joined W0 P).full c) (hold (fun _ => m0) M) z n θ)
        - incN ((joined W0 P).full c) (hold (fun _ => m0) M) z a j k
          (capTh ((joined W0 P).full c) (hold (fun _ => m0) M) z n (z n 3))
      ≤ mInc ((joined W0 P).full c) (hold (fun _ => m0) M) z a k j
        * ((θ - z n 3) * (topN (W0.full c) (hold (fun _ => m0) M) z n - baseN (W0.full c) z n)
          / W0.bc) := by
  set ρ : IHist S → ℝ → ℝ := hold (fun _ => m0) M
  have hU : ∀ T : ℕ, VHypT ((near W0 P hfull.ℓ_sum (lend T) (lend_pos T) (lend_one T)).full c)
      lbar M ch (fun _ => m0) := fun T => { hfull with }
  have key := fun T : ℕ => inc_le' (hU T) (z := z) hzB (a := a) hcap (n := n) (k := k) hk hJ hθ j hx
  have hl : Tendsto (fun T : ℕ => (1 - lend T) * lab j k + lend T * W0.lab j k) atTop
      (𝓝 (lab j k)) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub (lend_tend strictMono_id)).mul_const (lab j k)
      |>.add ((lend_tend strictMono_id).mul_const (W0.lab j k))
    rwa [sub_zero, one_mul, zero_mul, add_zero] at this
  refine le_of_tendsto_of_tendsto' (b := (atTop : Filter ℕ)) ?_ ?_ key
  · exact (tendsto_const_nhds.add (hl.mul_const _)).sub (tendsto_const_nhds.add (hl.mul_const _))
  · exact (tendsto_const_nhds.add (hl.mul_const _)).mul_const _

/-- **No investment beats the one in force (PROVED).** -/
theorem invest_in [Nonempty S] {W0 : VInf S I κ J} (P : Joins W0 A lab) {c M ch m0 : ℝ}
    {z : Plan (IHist S)} {a : I → IHist S → ℝ} (hA : JoinAlloc (joined W0 P) A c z a)
    (hs : SlopesIn (joined W0 P) A c z a) (hfull : VHypT (W0.full c) lbar M ch (fun _ => m0))
    (hzB : z ∈ ZBox (W0.full c) M ch) (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) :
    ∀ n, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ¬ MovesIn (joined W0 P) A c z a n (yInv ((joined W0 P).full c) plain z a n θ) := by
  classical
  rintro n θ hθ ⟨G, hG, hgain⟩
  set W := joined W0 P with hW
  set ρ : IHist S → ℝ → ℝ := hold (fun _ => m0) M
  have hr' : ∀ n, Inner (W.full c) n → m0 ≤ z n 0 ∧ z n 0 ≤ M := fun n _ => hband n
  have hk := kN_plain (V := W.full c) hr'
  have hsp := spN_plain (V := W.full c) hr'
  obtain ⟨hxe, -, -, -⟩ := marg_hold_plain (W := W) (c := c) (a := a) hband
  have hcpe := (nums_hold_plain (V := W.full c) hr').2
  have hcte : capTh (W.full c) ρ z = capTh (W.full c) plain z := by
    funext m t; unfold capTh; rw [hsp]
  have hince : incN (W.full c) ρ z a = incN (W.full c) plain z a := by
    funext j k C; unfold incN; rw [hxe, hk]
  have hmpe : mpc (W.full c) ρ z = mpc (W.full c) plain z := by funext k; unfold mpc; rw [hk]
  have hmie : mInc (W.full c) ρ z a = mInc (W.full c) plain z a := by
    funext k j; unfold mInc; rw [hxe, hmpe]
  have hin : ∀ m, Inner (W.full c) m := fun m => inner_full m
  have hte : topN (W.full c) ρ z n = topN (W.full c) plain z n := topN_plain hr' (hin n)
  have hKp : ∀ m, 0 < kN (W.full c) plain z m := fun m => by rw [← hk]; exact kN_pos hfull z m
  have hx : ∀ m j, 0 ≤ xN (W.full c) plain z a m j := fun m j => by
    refine div_nonneg ?_ (hKp m).le
    unfold ain
    rcases (frame (W.full c) fun j => crraUtility ((W.full c).σ j)).tr.par m with _ | p
    · exact mul_nonneg (hfull.x0_nonneg j) hfull.reg.K0_pos.le
    · exact (hA.limits j p).1
  have hJ0 : 0 ≤ topN (W.full c) plain z n - baseN (W.full c) z n := by
    rw [← hte]; exact sub_nonneg.mpr (base_le_top hfull hzB n)
  have hcap : ∀ m, z m 1 = capOut (W.full c) ρ z m := fun m => by rw [hcpe]; exact hA.build m
  have hspn : ∀ t, spN (W.full c) plain z n t
      = baseN (W.full c) z n + t * (topN (W.full c) plain z n - baseN (W.full c) z n) := fun t => by
    unfold spN; exact ite_eq_left (hin n)
  have hAG : ∀ i ∈ G, A i n := fun i hi => (hgain i hi).1
  refine ballot_of_slopes (decisive_nonempty (W0.keep.quota hfull.quota n) (hx n) hG) hθ
    (le_max_left 0 (topN (W.full c) plain z n - baseN (W.full c) z n)) (hs.invest_up n G hG hAG)
    (hs.invest_down n G hG hAG) fun i hi => ?_
  set g : IHist S → ℝ := fun k => yInv (W.full c) plain z a n θ i k - W.y c z i k with hgdef
  have hpar : ∀ k : IHist S, ipar k = some n → k.1 = n.1 + 1 := fun k e => (itree S).rank_par k n e
  have hzero : ∀ k, k ≠ n → ipar k ≠ some n → g k = 0 := fun k h1 h2 => by
    simp only [hgdef]
    unfold yInv VInf.y
    rw [ite_eq_right h1, ite_eq_right (show ¬ (W.full c).tr.par k = some n from h2)]
    ring
  have h1 := gain_in (N0 := n.1 + 2) hA P.stay P.nothing hfull.σ_gt_one
    (fun j k => mul_pos (pow_pos (hfull.reg.β_pos j) _) (hfull.pr_pos k)) hfull.kap_open
    (fun (k : IHist S) (hk' : n.1 + 2 ≤ k.1) => hzero k (fun e => by rw [e] at hk'; omega)
      fun e => by have := hpar k e; omega)
    (fun k hk' => hzero k (fun e => hk' (e ▸ hAG i hi)) fun e => hk' (P.stay i n k e (hAG i hi)))
    (hgain i hi)
  rw [dsum_two (n := n) (by omega) _ fun k h1 h2 => by
    show _ * g k = 0
    rw [hzero k h1 h2, mul_zero]] at h1
  change 0 < mu (W.full c) plain z a i n * g n
    + ∑ s, mu (W.full c) plain z a i (ich n s) * g (ich n s) at h1
  have hgn : g n = xN (W.full c) plain z a n i
      * (iN (W.full c) plain z n - spN (W.full c) plain z n θ) := by
    simp only [hgdef]
    unfold yInv VInf.y
    rw [ite_eq_left rfl, ite_eq_right (show ¬ (W.full c).tr.par n = some n from fun e => by
      have := hpar n e; omega)]
    ring
  have hgc : ∀ s, g (ich n s) = incN (W.full c) plain z a i (ich n s) (capTh (W.full c) plain z n θ)
      - incN (W.full c) plain z a i (ich n s) (capTh (W.full c) plain z n (z n 3)) := fun s => by
    simp only [hgdef]
    unfold yInv VInf.y
    rw [ite_eq_right (show ich n s ≠ n from fun e => by
        have := congrArg Sigma.fst e; simp [ich] at this),
      ite_eq_left (show (W.full c).tr.par (ich n s) = some n from ipar_ich n s)]
    ring
  have hmu : ∀ m, A i m → 0 < mu (W.full c) plain z a i m := fun m hm =>
    mul_pos (mul_pos (pow_pos (hfull.reg.β_pos i) _) (hfull.pr_pos m))
      (Real.rpow_pos_of_pos (hA.pos i m hm) _)
  set Jn := topN (W.full c) plain z n - baseN (W.full c) z n with hJn
  have hiN : iN (W.full c) plain z n - spN (W.full c) plain z n θ = (z n 3 - θ) * Jn := by
    unfold iN; rw [hspn, hspn]; ring
  rcases hJ0.eq_or_lt with hJ | hJ
  · exfalso
    have hct : capTh (W.full c) plain z n θ = capTh (W.full c) plain z n (z n 3) := by
      unfold capTh; rw [hspn, hspn, ← hJ]; ring
    rw [hgn, hiN, ← hJ] at h1
    simp only [hgc, hct, sub_self, mul_zero, sum_const_zero, add_zero] at h1
    exact lt_irrefl _ h1
  · rw [max_eq_right hJ.le]
    have hle : ∀ s, mu (W.full c) plain z a i (ich n s) * g (ich n s)
        ≤ mu (W.full c) plain z a i (ich n s)
          * (mInc (W.full c) plain z a (ich n s) i * ((θ - z n 3) * Jn / W.bc)) := fun s => by
      refine mul_le_mul_of_nonneg_left ?_ (hmu _ (P.stay i _ _ (ipar_ich n s) (hAG i hi))).le
      have := inc_in P hfull hzB hcap (a := a) (ipar_ich n s)
        (show 0 < topN (W.full c) ρ z n - baseN (W.full c) z n by rw [hte]; exact hJ) hθ i
        (by rw [hxe]; exact hx _ i)
      change incN (W.full c) ρ z a i (ich n s) (capTh (W.full c) ρ z n θ)
        - incN (W.full c) ρ z a i (ich n s) (capTh (W.full c) ρ z n (z n 3))
        ≤ mInc (W.full c) ρ z a (ich n s) i
          * ((θ - z n 3) * (topN (W.full c) ρ z n - baseN (W.full c) z n) / W.bc) at this
      rw [hcte, hince, hmie, hte] at this
      rw [hgc]; exact this
    have h2 := h1.trans_le (add_le_add le_rfl (sum_le_sum fun s _ => hle s))
    rw [hgn, hiN] at h2
    refine h2.trans_le (le_of_eq ?_)
    unfold VInf.dInv
    rw [mul_add, mul_add, mul_sum, mul_sum]
    congr 1
    · ring
    · refine sum_congr rfl fun s _ => ?_
      show _ = _ * (Jn * (mu (W.full c) plain z a i (ich n s)
        * mInc (W.full c) plain z a (ich n s) i / W.bc))
      ring

/-- **A vote equilibrium with no last date in an economy that people join (PROVED).** -/
theorem joins_equilibrium [DecidableEq S] [Nonempty S] [Nonempty I] (hb : VoteBase W.toVData lbar)
    (h : InfOK W lbar k) (P : Joins W A lab) :
    ∃ (m0 M cT ch : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ), 0 < m0 ∧ 0 < cT ∧
      JoinEq (joined W P) A cT z a ∧ (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
      (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧ VHypT (W.full cT) lbar M ch (fun _ => m0) ∧
      z ∈ ZBox (W.full cT) M ch := by
  obtain ⟨m0, M, c, cT, ch, B⟩ := votes_consumption_floor.{u} hb k
  have hfull : VHypT (W.full cT) lbar M ch (fun _ => m0) := full_hyp h fun T =>
    (B.2.2.2.2.2.2 (Hist S T) (W.cut T cT) rfl rfl (cut_ok h T cT) (root_sum h T cT)).1
  obtain ⟨z, a, hA, hs, hband, hcap, hzB⟩ := join_core hb h P B
  exact ⟨m0, M, cT, ch, z, a, B.1, B.2.2.2.1.trans_le B.2.2.2.2.1,
    { toJoinAlloc := hA
      split_unbeaten := split_in P hA hs hfull hzB hband
      invest_unbeaten := invest_in P hA hs hfull hzB hband }, hband, hcap, hfull, hzB⟩

/-! ## The books at a node -/

open CompleteLoopVoteTreeChain

/-- **The accounts at a node of an economy that people join.** They are those of
`CompleteLoopVoteNode.NodeLinks`, and whoever has not joined has no part in any of them. -/
structure JoinBooks (V : VTree (IHist S) I κ J) (A : I → IHist S → Prop) (z : Plan (IHist S))
    (a : I → IHist S → ℝ) (n : IHist S) : Prop where
  /-- Capital is owned. -/
  owned : 0 < kN V plain z n ∧
    ∑ j, ain (frame V fun j => crraUtility (V.σ j)) j (a j) n = kN V plain z n
  /-- There is compute capacity. -/
  room : 0 < cap V z n
  /-- What each household owes, adding up to the levy, out of its gross income. -/
  dues : (∀ j, 0 ≤ owes V z a n j) ∧ ∑ j, owes V z a n j = V.lam n * yN V plain z n ∧
    ∀ j, (nums V plain z).1 n * ain (frame V fun j => crraUtility (V.σ j)) j (a j) n
      + (nums V plain z).2 j n = gross V z a n j - owes V z a n j
  /-- What is left of capital's part and of wages is positive. -/
  covers : 0 < V.prod.α - z n 2 * V.lam n ∧ 0 < wgN V plain z n
  /-- Compute earns a rent exactly when capacity is short. -/
  compute : 0 ≤ rnN V plain z n ∧
    (0 < rnN V plain z n ↔ cap V z n < V.prod.D (kN V plain z n))
  /-- Claims earn capital income and the rent that is not invested. -/
  income : ∑ j, (nums V plain z).1 n * ain (frame V fun j => crraUtility (V.σ j)) j (a j) n
      = capI V plain z n
  /-- No debt, and whoever is there consumes. -/
  saving : ∀ j, 0 ≤ a j n ∧ (A j n → 0 < cons V z a j n)
  /-- Whoever has not joined earns, uses, holds and owes nothing, and has no vote. -/
  away : ∀ j, ¬ A j n → (nums V plain z).2 j n = 0 ∧ eats V z a j n = 0 ∧ a j n = 0 ∧
    owes V z a n j = 0 ∧ (V.rl n).weights (xN V plain z a n) j = 0
  /-- Capital carried out is the claims carried out. -/
  carried : z n 0 = ∑ j, a j n
  /-- Investment is paid from the rent and from the part of claims' earnings that may be added to it (`topUp`, zero unless an
  economy says otherwise). It builds the next nodes' capacity. -/
  capacity : 0 ≤ iN V plain z n ∧ iN V plain z n ≤ rnN V plain z n + topUpN V plain z n ∧
    ∀ k, V.tr.par k = some n → cap V z k = (1 - V.dc) * cap V z n + iN V plain z n / V.bc
  /-- Whatever is built, claims still get something out of output. -/
  pays : 0 < (V.prod.α - z n 2 * V.lam n) * yN V plain z n + (rnN V plain z n - iN V plain z n)
  /-- Goods balance, and no term is left over. -/
  goods : ∑ j, eats V z a j n + z n 0 + iN V plain z n + V.lam n * yN V plain z n
      + V.prod.uc * min (V.prod.D (kN V plain z n)) (cap V z n)
    = yN V plain z n + (1 - V.P.δ) * kN V plain z n

/-- **The accounts hold at every node (PROVED).** -/
theorem join_books {W0 : VInf S I κ J} (P : Joins W0 A lab) (b : VoteBase W0.toVData lbar)
    (h : InfOK W0 lbar k) {c : ℝ} {z : Plan (IHist S)} {a : I → IHist S → ℝ}
    (hA : JoinAlloc (joined W0 P) A c z a) (hK : ∀ n, 0 < kN (W0.full c) plain z n)
    (hC : ∀ n, 0 < cap (W0.full c) z n)
    (hf : ∀ n, baseN (W0.full c) z n ≤ topN (W0.full c) plain z n)
    (hin : ∀ n, Inner (W0.full c) n) (n : IHist S) :
    JoinBooks ((joined W0 P).full c) A z a n := by
  set V := (joined W0 P).full c with hV
  have hK' : 0 < kN V plain z n := hK n
  have hC' : 0 < cap V z n := hC n
  have ho : ∑ j, ain (frame V fun j => crraUtility (V.σ j)) j (a j) n = kN V plain z n :=
    CompleteLoopVoteNode.owned_sum b.x0_sum hA.clear n
  have hls : ∑ j, V.lab j n = 1 := P.sum n
  have hY : 0 < yN V plain z n := b.mreg.Y_pos hC' hK'
  have hl0 : 0 ≤ V.lam n := h.lam_nonneg n
  have hl : V.lam n ≤ lbar := h.lam_le n
  have hτ : z n 2 ∈ Set.Icc W0.tlo W0.thi := V.wide (hA.split_mem n)
  have hθ := hA.share_mem n
  have hthi : 0 ≤ W0.thi := b.tlo_nonneg.trans b.tlo_le
  have h1 : z n 2 * V.lam n ≤ W0.thi * lbar := mul_le_mul hτ.2 hl hl0 hthi
  have h2 : (1 - z n 2) * V.lam n ≤ (1 - W0.tlo) * lbar :=
    mul_le_mul (by linarith [hτ.1]) hl hl0 (by linarith [b.tlo_le, b.thi_le_one])
  have hrn : 0 ≤ rnN V plain z n := b.mreg.rn_nonneg hC' hK'
  have hb0 : 0 ≤ baseN V z n := mul_nonneg b.bc_pos.le (le_max_left _ _)
  obtain ⟨hu0, hu1⟩ := CompleteLoopVoteNode.topUp_mem (V := W0.full c) (z := z) b hl hl0 hτ.2 hY
  have hi : 0 ≤ iN V plain z n ∧ iN V plain z n ≤ rnN V plain z n + topUpN V plain z n := by
    have e : iN V plain z n = baseN V z n + z n 3 * (topN V plain z n - baseN V z n) :=
      ite_eq_left (hin n)
    have h3 : baseN V z n ≤ topN V plain z n := hf n
    have h4 : topN V plain z n ≤ rnN V plain z n + topUpN V plain z n := min_le_left _ _
    have h5 := mul_nonneg hθ.1 (sub_nonneg.2 h3)
    have h6 := mul_le_mul_of_nonneg_right hθ.2 (sub_nonneg.2 h3)
    rw [e]; constructor <;> linarith
  have hx : ∑ j, xN V plain z a n j = 1 := by
    unfold xN; rw [← sum_div, ho, div_self hK'.ne']
  have hx0 : ∀ j, 0 ≤ xN V plain z a n j := fun j => by
    refine div_nonneg ?_ hK'.le
    unfold ain
    rcases (frame V fun j => crraUtility (V.σ j)).tr.par n with _ | m
    · exact mul_nonneg (b.x0_nonneg j) b.reg.K0_pos.le
    · exact (hA.limits j m).1
  have hL : 0 ≤ V.lam n * yN V plain z n := mul_nonneg hl0 hY.le
  -- whoever has not joined
  have hxa : ∀ j, ¬ A j n → xN V plain z a n j = 0 := fun j hj => by
    have e : ain (frame V fun j => crraUtility (V.σ j)) j (a j) n = 0 := by
      unfold ain
      rw [show (frame V fun j => crraUtility (V.σ j)).tr.par n = ipar n from rfl]
      rcases hp : ipar n with _ | m
      · show W0.x0 j * W0.P.K0 = 0
        rw [P.nothing j n hp hj, zero_mul]
      · exact (hA.before j m fun hm => hj (P.stay j m n hp hm)).1
    unfold xN; rw [e, zero_div]
  have hla : ∀ j, ¬ A j n → V.lab j n = 0 := fun j hj => P.none_yet j n hj
  have h7 : ∑ j, cons V z a j n = capI V plain z n + wgN V plain z n - ∑ j, a j n := by
    show ∑ j, (capI V plain z n / kN V plain z n
      * ain (frame V fun j => crraUtility (V.σ j)) j (a j) n + V.lab j n * wgN V plain z n - a j n) = _
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ho, ← sum_mul, hls, one_mul,
      div_mul_cancel₀ _ hK'.ne']
  have h8 : rnN V plain z n = V.prod.γ * yN V plain z n
      - V.prod.uc * min (V.prod.D (kN V plain z n)) (cap V z n) := b.mreg.rn_eq hC' hK'
  have h9 : ∑ j, V.work j (cap V z n) (kN V plain z n)
      = (1 - V.prod.α - V.prod.γ - V.prod.ω) * yN V plain z n := b.work_sum _ _ hC' hK'
  refine ⟨⟨hK', ho⟩, hC', ⟨fun j => ?_, ?_, fun j => net_income hK' j⟩,
    ⟨sub_pos.2 (h1.trans_lt b.cap_ok), mul_pos (sub_pos.2 (h2.trans_lt b.wage_ok)) hY⟩,
    ⟨hrn, b.mreg.rn_pos_iff hC' hK'⟩, ?_, fun j => ⟨(hA.limits j n).1, hA.pos j n⟩,
    fun j hj => ⟨?_, ?_, (hA.before j n hj).1, ?_, P.no_vote j n hj _ (hxa j hj)⟩, hA.clear n,
    ⟨hi.1, hi.2, fun k hk => ?_⟩, ?_, ?_⟩
  · exact add_nonneg (mul_nonneg (hx0 j) (mul_nonneg (b.tlo_nonneg.trans hτ.1) hL))
      (mul_nonneg (P.nonneg j n) (mul_nonneg (sub_nonneg.2 (hτ.2.trans b.thi_le_one)) hL))
  · unfold owes
    rw [sum_add_distrib, ← sum_mul, ← sum_mul, hx, hls]; ring
  · rw [← mul_sum, ho]
    exact div_mul_cancel₀ _ hK'.ne'
  · show V.lab j n * _ = 0
    rw [hla j hj, zero_mul]
  · show cons V z a j n + W0.work j _ _ = 0
    rw [P.no_cost j n hj, add_zero]; exact (hA.before j n hj).2
  · unfold owes; rw [hxa j hj, hla j hj]; ring
  · have e1 : cap V z k = z n 1 := by unfold cap; rw [hk]
    rw [e1, hA.build n]
    exact ite_eq_left ⟨k, hk⟩
  · have hu2 : topUpN V plain z n < (V.prod.α - z n 2 * V.lam n) * yN V plain z n := hu1
    linarith [hi.2]
  · unfold eats
    rw [sum_add_distrib, h9, h7, hA.clear n]
    unfold capI wgN
    rw [h8]; ring

/-- **NEGATIVE: joining with nothing at all (PROVED).** Somebody is in the economy at a node
with no labour there, and brings no claims. There is no allocation in which this person
consumes a positive amount there, so there is no equilibrium. -/
theorem born_with_nothing_NEGATIVE {W : VInf S I κ J} {j : I} {n : IHist S} (hin : A j n)
    (hl : W.lab j n = 0) (hx : ipar n = none → W.x0 j = 0)
    (hp : ∀ m, ipar n = some m → ¬ A j m) : ¬ ∃ c z a, JoinAlloc W A c z a := by
  rintro ⟨c, z, a, h⟩
  have e : ain (W.house c) j (a j) n = 0 := by
    unfold ain
    rw [show (W.house c).tr.par n = ipar n from rfl]
    rcases hq : ipar n with _ | m
    · show W.x0 j * W.P.K0 = 0
      rw [hx hq, zero_mul]
    · exact (h.before j m (hp m hq)).1
  have h1 := h.pos j n hin
  have h2 := (h.limits j n).1
  unfold cN at h1
  rw [e, show W.y c z j n = 0 from by show W.lab j n * _ = 0; rw [hl, zero_mul]] at h1
  linarith

end Economy

/-! ## The complete loop with newcomers -/

section Whole

open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRepairRisk CompleteLoopRepairTree CompleteLoopRepairLedger CompleteLoopRepairInfinite
  CompleteLoopVoteTree CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange CompleteLoopVoteTight
  CompleteLoopVoteTreeCut CompleteLoopNodeRange CoreByPlace CompleteLoopVoteTreeJoin
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par)
open VotingRulesOnMenu (VotingRule)

variable {St : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  {e : St → Disturbance} {x0 : InstitutionalState} {f : LevyRule St} {P : List St → St → ℝ}
  {D : VData I κ J} {u lbar : ℝ} {k : ℕ} {lq : ℝ} {lab0 : I → IHist St → ℝ} {lo hi : IHist St → ℝ}
  {rl : IHist St → VotingRule I} {A : I → IHist St → Prop} {lab : I → IHist St → ℝ}

/-- **Everything the loop says at every node, when people join.** The vote equilibrium, the
accounts, the events and the institution's state, what a closed node forbids, and the
settlement between a node and the next. -/
structure JoinLoop [Fintype St] (e : St → Disturbance) (x0 : InstitutionalState) (f : LevyRule St)
    (P : List St → St → ℝ) (u : ℝ) (W : VInf St I κ J) (A : I → IHist St → Prop) (c : ℝ)
    (z : Plan (IHist St)) (a : I → IHist St → ℝ) : Prop where
  votes : JoinEq W A c z a
  books : ∀ n, JoinBooks (W.full c) A z a n
  events : ∀ n, EventOn (itree St) ihl e x0 f P n
  gate : ∀ n, FinancingOpen (stateAt e x0 f (ihl n)) ↔ InstAt x0 (stateAt e x0 f (ihl n))
  closed : ∀ n, ¬ FinancingOpen (stateAt e x0 f (ihl n)) →
    VoteClosed x0 e f ihl (W.full c) z a n
  split : ∀ m n, ipar n = some m → VoteSplit ihl e x0 f u (W.full c) z a m n

/-- **The complete loop when people join the economy with nothing (PROVED).** Take the
conditions of `CoreByPlace.by_place`. `A` says who is there at each node, and `lab` how much
each works. Whoever joins brings no claims and has labour from that node on. There is a
vote equilibrium with no last date. At every node those who have not joined earn, use,
hold and owe nothing, and have no vote. Whoever is there consumes a positive amount, votes,
and plans as well as it can from the node where it joined. Every link of the core's
chain holds, the goods and the settlement included. Capital and capacity stay in one
band. -/
theorem births_loop [Fintype St] [DecidableEq St] [Nonempty St] [Nonempty I]
    (b : VoteBase D lbar) (hu : 0 ≤ u) (hx0 : InstitutionalViability x0)
    (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hlev : ∀ n : IHist St, (levyAt e x0 f (ihl n) : ℝ) * u ≤ lbar)
    (hrow : ∀ n, row (itree St) (fun n => switchAt e x0 f (ihl n)) n ≤ k)
    (hN : NodeData D.ℓ D.tlo D.thi D.rule (itree St) (fun n => switchAt e x0 f (ihl n)) lq lab0 lo
      hi rl) (hJ : Joins (placed e x0 f P D u hN) A lab) :
    ∃ (m0 M cT ch : ℝ) (z : Plan (IHist St)) (a : I → IHist St → ℝ), 0 < m0 ∧ 0 < cT ∧
      JoinLoop e x0 f P u (joined (placed e x0 f P D u hN) hJ) A cT z a ∧
      (∀ j n, (joined (placed e x0 f P D u hN) hJ).y cT z j n
        = lab j n * wgN ((joined (placed e x0 f P D u hN) hJ).full cT) plain z n) ∧
      (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) := by
  have hok := onTree_ok (D := D) hu hP hP1 hlev hrow
  have ho : InfOK (placed e x0 f P D u hN) lbar k :=
    ⟨hok.lam_nonneg, hok.lam_le, hok.open_or, hok.rows, hok.pr_pos, hok.pr_root, hok.pr_sum⟩
  obtain ⟨m0, M, cT, ch, z, a, h1, h2, hv, hband, hcap, hfull, hzB⟩ :=
    joins_equilibrium (W := placed e x0 f P D u hN) b ho hJ
  set V := (placed e x0 f P D u hN).full cT with hV
  have hin : ∀ n, Inner V n := fun n => inner_full n
  have hK : ∀ n, 0 < kN V plain z n := fun n => by
    unfold kN
    rcases V.tr.par n with _ | p
    · exact b.reg.K0_pos
    · exact h1.trans_le (hband p).1
  have hC : ∀ n, 0 < cap V z n := fun n => by
    unfold cap
    rcases V.tr.par n with _ | p
    · exact CompleteLoopRationed.capTot_pos b.reg
    · exact h2.trans_le (hcap p).1
  have hf : ∀ n, baseN V z n ≤ topN V plain z n := fun n => by
    have := base_le_top hfull hzB n
    rwa [topN_plain (V := V) (ψ := fun _ => m0) (M := M) (fun n _ => hband n) (hin n)] at this
  have hn := join_books hJ b ho hv.toJoinAlloc hK hC hf hin
  have hF : Follows (itree St) ihl P := infinite_follows hP
  refine ⟨m0, M, cT, ch, z, a, h1, h2, ⟨hv, hn, fun n => event_on hF hx0 n,
    fun n => (instAt_iff hx0 _).symm, fun n hc => ?_, fun m n hp => ?_⟩, fun _ _ => rfl,
    hband, hcap⟩
  · have h0 : V.kap n = 0 := ite_eq_right hc
    have h3 := fun j => (hv.limits j n).2 h0
    refine ⟨fun hv => hc ((viable_iff_open hx0 _).1 hv), h3, ?_⟩
    rw [hv.clear n, ← (hn n).owned.2, mul_sum]
    exact sum_le_sum fun j _ => h3 j
  · obtain ⟨s, hs, h3⟩ := levy_split (e := e) (x0 := x0) (f := f) hF
      (u * yN ((joined (placed e x0 f P D u hN) hJ).full cT) plain z m) hp
    have h4 := (hn m).goods
    have h5 : ((joined (placed e x0 f P D u hN) hJ).full cT).lam m = levyAt e x0 f (ihl m) * u := rfl
    rw [h5, mul_assoc] at h4
    exact ⟨s, hs, by linarith⟩

end Whole

/-! ## Witness -/

section Witness

open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRepairRisk CompleteLoopRepairTree CompleteLoopRepairLedger CompleteLoopRepairInfinite
  CompleteLoopVoteTree CompleteLoopVoteTreeRange CompleteLoopVoteTight CompleteLoopVoteTreeCut
  CompleteLoopVoteTreeJoin CompleteLoopNodeRange
  CoreByPlace CompleteLoopTreeRangeWitness CompleteLoopVoteTreeWitness CoreSectors CompleteLoopOutcomes
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par)
open VotingRulesOnMenu (VotingRule)

/-- Person `0` is there from the start. Person `1` joins at the second date if the first
shock is no cut, and never joins if it is one. -/
def here (j : Fin 2) (n : IHist Bool) : Prop := j = 0 ∨ (ihl n).getLast? = some false

instance : ∀ (j : Fin 2) (n : IHist Bool), Decidable (here j n) := fun _ _ => by
  unfold here; infer_instance

/-- Whoever is alone does all the work. Two people do half of it each. -/
noncomputable def labN (j : Fin 2) (n : IHist Bool) : ℝ :=
  if (ihl n).getLast? = some false then 1 / 2 else ![1, 0] j

/-- One vote for each person who is there. -/
noncomputable def presentRule (n : IHist Bool) : VotingRule (Fin 2) where
  weights := fun _ j => if here j n then 1 else 0
  quota := 1 / 2
  weights_nonneg := fun _ _ j => by split_ifs <;> norm_num

theorem data_present : NodeData yearD.ℓ yearD.tlo yearD.thi yearD.rule (itree Bool)
    (fun n => switchAt shock canonicalInstitutionalState
      (tightRule canonicalInstitutionalState) (ihl n)) 1 (fun j _ => yearD.ℓ j) (fun _ => 0)
      (fun _ => 1) presentRule where
  lq_pos := one_pos
  lq_le := le_rfl
  lab_low := fun _ _ => (one_mul _).le
  lab_sum := fun h _ => h
  lab_shut := fun _ _ _ _ _ => le_rfl
  lo_ge := fun _ => le_rfl
  lo_le := fun _ _ => zero_le_one
  hi_le := fun _ => le_rfl
  quota := fun _ _ => le_rfl
  cont := fun _ _ _ => continuous_const

/-- After the first date nobody joins any more, and nobody leaves. -/
theorem last_step {n k : IHist Bool} (hk : ipar k = some n) (hn : ihl n ≠ []) :
    (ihl k).getLast? = (ihl n).getLast? := by
  obtain ⟨s, rfl⟩ := ich_of_par hk
  rw [ihl_ich, List.getLast?_cons_of_ne_nil hn]

theorem joins_present : Joins (placed shock canonicalInstitutionalState
    (tightRule canonicalInstitutionalState) cutP yearD (1 / 10000) data_present) here labN where
  stay := fun j n k hk h => h.imp_right fun h => by
    rw [last_step hk fun e => by rw [e] at h; exact absurd h (by decide)]; exact h
  nothing := fun j n _ h => by
    fin_cases j
    · exact absurd (Or.inl rfl) h
    · rfl
  none_yet := fun j n h => by
    fin_cases j
    · exact absurd (Or.inl rfl) h
    · exact ite_eq_right fun e => h (Or.inr e)
  nonneg := fun j n => by
    unfold labN
    split_ifs
    · norm_num
    · fin_cases j <;> norm_num
  sum := fun n => by unfold labN; split_ifs <;> norm_num [Fin.sum_univ_two]
  shut := fun j n k h0 hk => by
    have hne : ihl n ≠ [] := fun h => by
      have h1 : switchAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState)
          (ihl n) = 0 := h0
      rw [h, show switchAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState)
        [] = 1 from ite_eq_left ((viable_iff_open canonical_institutional_viability []).1
          canonical_institutional_viability)] at h1
      exact one_ne_zero h1
    unfold labN; rw [last_step hk hne]
  no_cost := fun _ _ _ _ _ => rfl
  no_vote := fun j n h _ _ => ite_eq_right h
  able := fun j => Or.inl ⟨1 / 2, by norm_num, fun n h => by
    unfold labN
    split_ifs with e
    · exact le_rfl
    · rcases h with rfl | h
      · norm_num
      · exact absurd h e⟩

/-- **Witness (PROVED).** Yearly numbers, and a cut with chance `1/4` after every history.
Person `0` starts alone, owns everything, does all the work and has the only vote. If the
first shock is no cut, person `1` joins at the second date with no claims. From then on
each does half of the work, both earn the same from it, both consume, and neither
carries a ballot alone. If the first shock is a cut, person `1` is not there. -/
theorem births_witness : ∃ (cT : ℝ) (z : Plan (IHist Bool)) (a : Fin 2 → IHist Bool → ℝ),
    let W := joined (placed shock canonicalInstitutionalState
      (tightRule canonicalInstitutionalState) cutP yearD (1 / 10000) data_present) joins_present
    let r0 : IHist Bool := ⟨0, Fin.elim0⟩
    let n1 := ich r0 false
    JoinLoop shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP
      (1 / 10000) W here cT z a ∧
    ¬ here 1 r0 ∧ here 1 n1 ∧ ¬ here 1 (ich r0 true) ∧
    W.y cT z 1 r0 = 0 ∧ 0 < W.y cT z 1 n1 ∧ W.y cT z 0 n1 = W.y cT z 1 n1 ∧
    VotingPower.Decisive ((W.rl r0).weights (xN (W.full cT) plain z a r0)) (W.rl r0).quota {0} ∧
    ∀ j, ¬ VotingPower.Decisive ((W.rl n1).weights (xN (W.full cT) plain z a n1))
      (W.rl n1).quota {j} := by
  have hv := canonical_institutional_viability
  have hP : ∀ (h : List Bool) (s : Bool), 0 < cutP h s := fun _ s => by cases s <;> norm_num [cutP]
  obtain ⟨m0, M, cT, ch, z, a, -, -, hL, hy, -, -⟩ := births_loop (St := Bool) (e := shock)
    (x0 := canonicalInstitutionalState) (P := cutP) (u := 1 / 10000)
    (f := tightRule canonicalInstitutionalState) (k := 1) yearD_base
    (by norm_num) hv hP (fun _ => by norm_num [cutP])
    (fun n => by
      have h1 : levyAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState)
          (ihl n) ≤ 200 := by
        show (if _ then 2 * 100 else 100) ≤ 200
        split_ifs <;> norm_num
      have h2 : (levyAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState)
          (ihl n) : ℝ) ≤ 200 := by exact_mod_cast h1
      linarith)
    (raise_row_inf hP hv fun h s _ hc => ((tight_stock hv canonical_tight.1
      (fun s => by cases s <;> decide) h).2.2.2 s).2 hc) data_present joins_present
  have l1 : ∀ s, (ihl (ich (⟨0, Fin.elim0⟩ : IHist Bool) s)).getLast? = some s := fun s => by
    rw [ihl_ich]; simp [ihl]
  have h0 : ¬ here 1 (⟨0, Fin.elim0⟩ : IHist Bool) := by simp [here, ihl]
  have h1 : here 1 (ich (⟨0, Fin.elim0⟩ : IHist Bool) false) := Or.inr (l1 false)
  have h2 : ¬ here 1 (ich (⟨0, Fin.elim0⟩ : IHist Bool) true) := by
    unfold here; rw [l1]; simp
  have e1 : ∀ j, labN j (ich (⟨0, Fin.elim0⟩ : IHist Bool) false) = 1 / 2 := fun j =>
    ite_eq_left (l1 false)
  have hw := (hL.books (ich ⟨0, Fin.elim0⟩ false)).covers.2
  refine ⟨cT, z, a, hL, h0, h1, h2, ((hL.books _).away 1 h0).1, ?_, ?_, ?_, fun j => ?_⟩
  · rw [hy, e1]; exact mul_pos (by norm_num) hw
  · rw [hy, hy, e1, e1]
  · show (1 / 2 : ℝ) * ∑ i : Fin 2, (if here i ⟨0, Fin.elim0⟩ then (1 : ℝ) else 0)
      < ∑ i ∈ {(0 : Fin 2)}, (if here i ⟨0, Fin.elim0⟩ then (1 : ℝ) else 0)
    rw [Fin.sum_univ_two, sum_singleton, ite_eq_left (show here 0 _ from Or.inl rfl),
      ite_eq_right h0]
    norm_num
  · show ¬ (1 / 2 : ℝ) * ∑ i : Fin 2, (if here i (ich ⟨0, Fin.elim0⟩ false) then (1 : ℝ) else 0)
      < ∑ i ∈ {j}, (if here i (ich ⟨0, Fin.elim0⟩ false) then (1 : ℝ) else 0)
    have ha : ∀ i, here i (ich (⟨0, Fin.elim0⟩ : IHist Bool) false) := fun i => Or.inr (l1 false)
    simp only [ha, ite_true, sum_singleton, Fin.sum_univ_two]
    norm_num

end Witness

end CoreNewcomers

#print axioms CoreNewcomers.later_limits
#print axioms CoreNewcomers.join_limit
#print axioms CoreNewcomers.gain_from
#print axioms CoreNewcomers.join_core
#print axioms CoreNewcomers.inc_in
#print axioms CoreNewcomers.split_in
#print axioms CoreNewcomers.invest_in
#print axioms CoreNewcomers.joins_equilibrium
#print axioms CoreNewcomers.join_books
#print axioms CoreNewcomers.born_with_nothing_NEGATIVE
#print axioms CoreNewcomers.births_loop
#print axioms CoreNewcomers.births_witness
