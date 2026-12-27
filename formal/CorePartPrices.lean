/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreHits
import CompleteLoopOutcomes

/-!
# What a claim on one sector's stock is worth against a claim on another's

This gives prices at which nobody trades in the end, because people are alike in proportion. It is not a
theory of a stock market.

In the core one claim shares in every stock and is worth one unit of the good, since a unit of the good can
be put into any stock and capital moves freely at the start of a date. When a shock damages one
stock and only its holders bear that damage, claims on the stocks no longer return the same
(`CoreHits.alone_NEGATIVE`), and `CoreHits` leaves their prices open. Here they are found.

## The market for parts

A claim on the whole can be split into **parts**, one for each stock. Holding the whole is holding each part
in the sectors' own proportions `pK N g`, and those add up to the sectors' stocks. A part bought at a node
pays at the next node what its stock pays. The vote's split stays as it is: work pays the same
part of the total damage as before. Of the rest, which falls on claims, each part
bears its own stock's damage alone and nothing of the others' (`partRet`). Nobody sells what they do not have.

## Results

- `part_eq`, `parts_make_whole` (**PROVED**): what a part returns, and that the parts together
  return what the whole does.
- `same_price` (**PROVED**): everybody puts the same worth on a part (`partPrice`): the mean of what it
  returns, weighed by how much a unit is worth to them after each shock.
- `whole_is_one` (**PROVED**): the parts of one claim on the whole cost one unit together. So nobody gains by
  splitting claims or joining them.
- `parts_best` (**PROVED**): at these prices no plan of separate parts, for ever, does better than holding the
  whole.
- `parts_clear` (**PROVED**): with everybody holding the whole, what all hold of a part is that sector's stock at the next date.
  So each part's market clears, and the core's equilibrium stays as it is.
- `dearer_if_safer` (**PROVED**): per unit of stock, and with the same return before damage, a stock that
  is never hit harder than another costs at least as much, and more if it is spared at some next node where
  claims pay.
- `price_pos` (**PROVED**): a part costs more than zero when damage never exceeds what wear leaves of a stock.
- `part_witness` (**PROVED**, non-vacuity): yearly numbers, two sectors, two households in proportion. A bad
  year damages the second stock only. The first part costs more than one unit and the second less, both above
  zero, at every node.

## NEGATIVE

- `one_price_NEGATIVE`: if every part cost one unit, and one stock is hit harder than another after every
  shock, then holding the whole is not best. Moving to the other part gives more at every next node and
  costs nothing.

## Limits

- **People are alike in proportion**: the same patience and curvature, and claims in proportion to
  labour. People who differ would trade risk with each other, and that changes the core. **OPEN**.
- Financing is open at every node.
- A price holds for one date ahead. At the start of the next date a unit of any stock is worth one unit of the
  good again, because capital moves freely. Where financing is shut a gain on a claim lasts
  (`CorePriceWhenShut`). For parts of a claim, capital that can't be turned back into goods
  is **OPEN**. For the whole claim see `CoreClaimsForever`.
- Unlike wear with age stays **OPEN**. The damage is data, as in `CoreHits`.
-/

namespace CorePartPrices

open Finset Filter Topology CoreSectors CoreHits
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopRationed
  CompleteLoopTree CompleteLoopTreeInf CompleteLoopNodeRange CompleteLoopVoteTreeHouse
  CompleteLoopVoteTree CompleteLoopVoteTreeRange CompleteLoopVoteNode CompleteLoopVoteTreeCut
  CompleteLoopVoteMarket CompleteLoopOneOutcome CrraGeneralSigma
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par dat dat_succ dsum_eq crraE crraE_eq)

variable {G : Type*} [Fintype G] [DecidableEq G]

/-! ## What a part returns -/

section Node

variable {Nd I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- **What a part of stock `g` returns** when its holders bear, of the damage that falls on claims, their own
stock's and no other. It is the stock's return in the core, with its share of the claims' part of all damage
handed back, less the claims' part of its own. -/
noncomputable def partRet (N : Net G) (V : VTree Nd I κ J) (z : Plan Nd) (x : G → ℝ) (n : Nd) (g : G) : ℝ :=
  retS N V z n g + pK N g * (z n 2 * ∑ i, loss V z x n i) / stock N V z n g
    - z n 2 * loss V z x n g / stock N V z n g

variable {N : Net G} {V : VTree Nd I κ J} {z : Plan Nd} {a : I → Nd → ℝ} {x : G → ℝ} {L : ℝ}

/-- A part returns what the whole does, and the claims' part of the average damage less that of its own. -/
theorem part_eq [Nonempty G] (r : NetReg N) (hl : ∀ g, 0 < lam N g) {n : Nd} (hK : 0 < kN V plain z n)
    (hn : HitNode N V z a x L n) (g : G) :
    partRet N V z x n g = (nums V plain z).1 n
      + z n 2 * (yN V plain z n / kN V plain z n) * (∑ i, x i - x g / pK N g) := by
  have := ((parts r hl).1 g).ne'
  have := hK.ne'
  unfold partRet
  rw [hn.returns g, show stock N V z n g = pK N g * kN V plain z n from rfl]
  unfold loss
  rw [← sum_mul]
  field_simp
  ring

/-- **The parts together return what the whole does (PROVED).** -/
theorem parts_make_whole [Nonempty G] (r : NetReg N) (hl : ∀ g, 0 < lam N g) {n : Nd}
    (hK : 0 < kN V plain z n) (hn : HitNode N V z a x L n) :
    ∑ g, pK N g * partRet N V z x n g = (nums V plain z).1 n := by
  obtain ⟨a1, -, -, s1, -, -⟩ := parts r hl
  have e : ∀ g, pK N g * partRet N V z x n g
      = pK N g * ((nums V plain z).1 n + z n 2 * (yN V plain z n / kN V plain z n) * ∑ i, x i)
        - x g * (z n 2 * (yN V plain z n / kN V plain z n)) := fun g => by
    rw [part_eq r hl hK hn]
    have := (a1 g).ne'
    field_simp
    ring
  rw [sum_congr rfl fun g _ => e g, sum_sub_distrib, ← sum_mul, ← sum_mul, s1]
  ring

end Node

/-! ## Prices -/

section Prices

universe u

variable {S : Type u} [Fintype S] {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  (N : Net G) (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ) (x : IHist S → G → ℝ)

/-- What household `j` eats at a node in the core. -/
noncomputable def eatN (j : I) (n : IHist S) : ℝ := cN (W.house c) (W.r c z) (W.y c z) j (a j) n

/-- **What a part of stock `g` bought at `n` is worth to household `j`.** -/
noncomputable def partPrice (j : I) (n : IHist S) (g : G) : ℝ :=
  W.P.β j * ∑ s, W.pr (ich n s) / W.pr n * (eatN W c z a j (ich n s) / eatN W c z a j n) ^ (-W.σ j)
    * partRet N (W.full c) z (x (ich n s)) (ich n s) g

/-- The parts that a household brings into a node under a plan `b`. At the start they are
its part of each stock. -/
noncomputable def inP (j : I) (b : IHist S → G → ℝ) (n : IHist S) (g : G) : ℝ :=
  match ipar n with
  | none => pK N g * (W.x0 j * W.P.K0)
  | some m => b m g

/-- What is left to eat under a plan of separate parts at prices `q`. -/
noncomputable def eatP (q : IHist S → G → ℝ) (j : I) (b : IHist S → G → ℝ) (n : IHist S) : ℝ :=
  ∑ g, partRet N (W.full c) z (x n) n g * inP N W j b n g + W.y c z j n - ∑ g, q n g * b n g

/-- The value of eating `e` to depth `T`. -/
noncomputable def worthP (j : I) (e : IHist S → ℝ) (T : ℕ) : ℝ :=
  dsum T fun n => W.P.β j ^ n.1 * W.pr n * crraUtility (W.σ j) (e n)

variable {N W c z a x}

/-- **The setting**: an equilibrium of the core with damage at every node, in a band, with financing
open and people in proportion. -/
structure Setting (N : Net G) (W : VInf S I κ J) (lbar c : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ)
    (x : IHist S → G → ℝ) (L : IHist S → ℝ) (m0 M cT : ℝ) : Prop where
  net : NetReg N
  used : ∀ g, 0 < lam N g
  base : VoteBase W.toVData lbar
  ok : InfOK W lbar 0
  alike : InProportion W.toVData
  votes : W.VoteEq c z a
  links : ∀ n, NodeLinks (W.full c) z a n
  hits : ∀ n, HitNode N (W.full c) z a (x n) (L n) n
  m0_pos : 0 < m0
  cT_pos : 0 < cT
  band : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M
  cap : ∀ n, cT ≤ z n 1
  /-- damage never exceeds what wear leaves of a stock -/
  mild : ∀ n g, loss (W.full c) z (x n) n g ≤ (1 - W.P.δ) * stock N (W.full c) z n g

variable {lbar m0 M cT : ℝ} {L : IHist S → ℝ}

theorem Setting.opened (h : Setting N W lbar c z a x L m0 M cT) (n : IHist S) : W.kap n = 1 := by
  by_contra hne
  have := h.ok.rows n
  rw [row_eq, ite_eq_right hne] at this
  omega

theorem Setting.ℓ_pos (h : Setting N W lbar c z a x L m0 M cT) (j : I) : 0 < W.ℓ j :=
  (h.base.able j).elim id fun h' => by rwa [h.alike.own j] at h'

/-- What a part returns is always above zero. -/
theorem Setting.ret_pos [Nonempty G] (h : Setting N W lbar c z a x L m0 M cT) (n : IHist S) (g : G) :
    0 < partRet N (W.full c) z (x n) n g := by
  have hn := h.links n
  have hK := hn.owned.1
  have hs : 0 < stock N (W.full c) z n g := mul_pos ((parts h.net h.used).1 g) hK
  have hτ := (W.full c).wide (h.votes.split_mem n)
  have h0 : 0 ≤ z n 2 := h.base.tlo_nonneg.trans hτ.1
  have h1 : z n 2 ≤ 1 := hτ.2.trans h.base.thi_le_one
  have h2 : 1 - W.P.δ < (nums (W.full c) plain z).1 n := by
    show _ < capI (W.full c) plain z n / kN (W.full c) plain z n
    rw [lt_div_iff₀ hK]
    have h3 := mul_pos hn.covers.1 (h.base.mreg.Y_pos hn.room hK)
    have h4 := hn.capacity.2.1
    have e : capI (W.full c) plain z n = (W.prod.α - z n 2 * W.lam n) * W.prod.Y (CompleteLoopVoteTree.cap (W.full c) z n)
        (kN (W.full c) plain z n) + (rnN (W.full c) plain z n - iN (W.full c) plain z n)
        + (1 - W.P.δ) * kN (W.full c) plain z n := rfl
    rw [e]
    have h3' : 0 < (W.prod.α - z n 2 * W.lam n) * W.prod.Y (CompleteLoopVoteTree.cap (W.full c) z n)
        (kN (W.full c) plain z n) := h3
    linarith
  have hd : 0 < 1 - W.P.δ := by linarith [h.base.δ_lt_one]
  have h5 : z n 2 * loss (W.full c) z (x n) n g / stock N (W.full c) z n g ≤ 1 - W.P.δ := by
    rw [div_le_iff₀ hs]
    have h6 := mul_le_mul_of_nonneg_left (h.mild n g) h0
    have h7 := mul_le_mul_of_nonneg_right h1 (mul_pos hd hs).le
    linarith
  have h8 : 0 ≤ pK N g * (z n 2 * ∑ i, loss (W.full c) z (x n) n i) / stock N (W.full c) z n g :=
    div_nonneg (mul_nonneg ((parts h.net h.used).1 g).le (mul_nonneg h0
      (sum_nonneg fun i _ => (h.hits n).damage i))) hs.le
  unfold partRet
  rw [(h.hits n).returns g]
  linarith

/-- **A part costs more than zero (PROVED).** -/
theorem price_pos [Nonempty G] [Nonempty S] (h : Setting N W lbar c z a x L m0 M cT) (j : I) (n : IHist S)
    (g : G) : 0 < partPrice N W c z a x j n g :=
  mul_pos (h.base.reg.β_pos j) (sum_pos (fun _ _ => mul_pos (mul_pos
    (div_pos (h.ok.pr_pos _) (h.ok.pr_pos _)) (Real.rpow_pos_of_pos
      (div_pos (h.votes.pos j _) (h.votes.pos j _)) _)) (h.ret_pos _ g)) univ_nonempty)

/-- **The safer part is dearer (PROVED).** Per unit of stock, and with the same return before damage: if after
every shock stock `g` is hit no harder than `g'` for its size, a part of `g` costs at least as much. -/
theorem dearer_if_safer [Nonempty G] (h : Setting N W lbar c z a x L m0 M cT) (j : I) {n : IHist S} {g g' : G}
    (hx : ∀ s, x (ich n s) g / pK N g ≤ x (ich n s) g' / pK N g') :
    partPrice N W c z a x j n g' ≤ partPrice N W c z a x j n g ∧
      ∀ s, x (ich n s) g / pK N g < x (ich n s) g' / pK N g' → 0 < z (ich n s) 2 →
        partPrice N W c z a x j n g' < partPrice N W c z a x j n g := by
  have hw : ∀ s, 0 < W.pr (ich n s) / W.pr n * (eatN W c z a j (ich n s) / eatN W c z a j n) ^ (-W.σ j) :=
    fun s => mul_pos (div_pos (h.ok.pr_pos _) (h.ok.pr_pos _)) (Real.rpow_pos_of_pos
      (div_pos (h.votes.pos j _) (h.votes.pos j _)) _)
  have hy : ∀ m, 0 < yN (W.full c) plain z m / kN (W.full c) plain z m := fun m =>
    div_pos (h.base.mreg.Y_pos (h.links m).room (h.links m).owned.1) (h.links m).owned.1
  have h0 : ∀ m, 0 ≤ z m 2 := fun m =>
    h.base.tlo_nonneg.trans ((W.full c).wide (h.votes.split_mem m)).1
  have hr : ∀ s, partRet N (W.full c) z (x (ich n s)) (ich n s) g'
      ≤ partRet N (W.full c) z (x (ich n s)) (ich n s) g := fun s => by
    rw [part_eq h.net h.used (h.links _).owned.1 (h.hits _), part_eq h.net h.used (h.links _).owned.1 (h.hits _)]
    have := mul_le_mul_of_nonneg_left (hx s) (mul_nonneg (h0 (ich n s)) (hy (ich n s)).le)
    linarith
  have hβ := h.base.reg.β_pos j
  refine ⟨mul_le_mul_of_nonneg_left (sum_le_sum fun s _ =>
    mul_le_mul_of_nonneg_left (hr s) (hw s).le) hβ.le, fun s hs hz => mul_lt_mul_of_pos_left
      (sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hr i) (hw i).le) ⟨s, mem_univ s,
        mul_lt_mul_of_pos_left ?_ (hw s)⟩) hβ⟩
  rw [part_eq h.net h.used (h.links _).owned.1 (h.hits _), part_eq h.net h.used (h.links _).owned.1 (h.hits _)]
  have := mul_lt_mul_of_pos_left hs (mul_pos hz (hy (ich n s)))
  linarith

variable [W.Plain] [Nonempty S]

theorem Setting.holds (h : Setting N W lbar c z a x L m0 M cT) (j : I) (n : IHist S) :
    a j n = W.ℓ j * z n 0 := by
  obtain ⟨s⟩ := ‹Nonempty S›
  have h3 := alike_share h.base h.ok h.alike h.votes (ich n s) j
  rw [CoreReads.ain_next (ipar_ich n s)] at h3
  have h5 : kN (W.full c) plain z (ich n s) = z n 0 := by
    unfold kN; rw [show (W.full c).tr.par (ich n s) = some n from ipar_ich n s]; rfl
  rwa [h5] at h3

/-- Everybody eats in proportion. -/
theorem Setting.eats (h : Setting N W lbar c z a x L m0 M cT) (j : I) (n : IHist S) :
    eatN W c z a j n = W.ℓ j * (W.r c z n * kN (W.full c) plain z n + wgN (W.full c) plain z n - z n 0) := by
  show W.r c z n * ain (W.house c) j (a j) n + W.y c z j n - a j n = _
  rw [alike_share h.base h.ok h.alike h.votes n j, h.holds j n, VInf.Plain.y]
  ring

/-- **Everybody puts the same worth on a part (PROVED).** -/
theorem same_price (h : Setting N W lbar c z a x L m0 M cT) (i j : I) (n : IHist S) (g : G) :
    partPrice N W c z a x i n g = partPrice N W c z a x j n g := by
  unfold partPrice
  rw [h.alike.β i j, h.alike.σ i j]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  rw [h.eats i, h.eats i, h.eats j, h.eats j, mul_div_mul_left _ _ (h.ℓ_pos i).ne',
    mul_div_mul_left _ _ (h.ℓ_pos j).ne']

omit [W.Plain] [Nonempty S] in
/-- A price times what a unit is worth now is the mean of what the part gives later. -/
theorem price_now (h : Setting N W lbar c z a x L m0 M cT) (j : I) (n : IHist S) (g : G) :
    W.pr n * eatN W c z a j n ^ (-W.σ j) * partPrice N W c z a x j n g
      = W.P.β j * ∑ s, W.pr (ich n s) * eatN W c z a j (ich n s) ^ (-W.σ j)
        * partRet N (W.full c) z (x (ich n s)) (ich n s) g := by
  have hp := h.ok.pr_pos n
  have hc : ∀ m, 0 < eatN W c z a j m := h.votes.pos j
  unfold partPrice
  rw [mul_left_comm, mul_sum]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  rw [Real.div_rpow (hc _).le (hc _).le]
  have := (Real.rpow_pos_of_pos (hc n) (-W.σ j)).ne'
  field_simp

/-- **The parts of one claim on the whole cost one unit together (PROVED).** -/
theorem whole_is_one [Nonempty G] (h : Setting N W lbar c z a x L m0 M cT) (j : I) (n : IHist S) :
    ∑ g, pK N g * partPrice N W c z a x j n g = 1 := by
  have hp := h.ok.pr_pos n
  have hc : ∀ m, 0 < eatN W c z a j m := h.votes.pos j
  have ha : 0 < a j n := by
    rw [h.holds j n]; exact mul_pos (h.ℓ_pos j) (h.m0_pos.trans_le (h.band n).1)
  have hE := CompleteLoopOutcomes.euler_tree h.base h.opened h.votes ha
  have hw := mul_pos hp (Real.rpow_pos_of_pos (hc n) (-W.σ j))
  refine mul_left_cancel₀ hw.ne' ?_
  rw [mul_one, mul_sum]
  have e : ∀ g, W.pr n * eatN W c z a j n ^ (-W.σ j) * (pK N g * partPrice N W c z a x j n g)
      = W.P.β j * ∑ s, W.pr (ich n s) * eatN W c z a j (ich n s) ^ (-W.σ j)
        * (pK N g * partRet N (W.full c) z (x (ich n s)) (ich n s) g) := fun g => by
    rw [mul_left_comm, price_now h, mul_left_comm, mul_sum]
    congr 1
    exact sum_congr rfl fun s _ => by ring
  rw [sum_congr rfl fun g _ => e g, ← mul_sum, sum_comm]
  refine Eq.trans ?_ hE.symm
  congr 1
  refine sum_congr rfl fun s _ => ?_
  rw [← mul_sum, parts_make_whole h.net h.used (h.links _).owned.1 (h.hits _)]
  show _ * _ * W.r c z _ = _ * W.r c z _ * _
  unfold eatN; ring

omit [W.Plain] [Nonempty S] in
/-- Holding the whole, in parts, is eating as in the core. -/
theorem own_eats [Nonempty G] (h : Setting N W lbar c z a x L m0 M cT) {q : IHist S → G → ℝ}
    (hq : ∀ n, ∑ g, pK N g * q n g = 1) (j : I) (n : IHist S) :
    eatP N W c z x q j (fun n g => pK N g * a j n) n = eatN W c z a j n := by
  have e : ∀ g, inP N W j (fun n g => pK N g * a j n) n g = pK N g * ain (W.house c) j (a j) n := fun g => by
    unfold inP
    rcases h0 : ipar n with _ | m
    · rw [CoreReads.ain_root h0]
    · rw [CoreReads.ain_next h0]
  unfold eatP
  rw [sum_congr rfl fun g _ => show partRet N (W.full c) z (x n) n g * inP N W j _ n g
      = pK N g * partRet N (W.full c) z (x n) n g * ain (W.house c) j (a j) n by rw [e]; ring,
    ← sum_mul, parts_make_whole h.net h.used (h.links _).owned.1 (h.hits _),
    sum_congr rfl fun g _ => show q n g * (pK N g * a j n) = pK N g * q n g * a j n by ring, ← sum_mul, hq,
    one_mul]
  rfl

omit [Fintype S] [W.Plain] [Nonempty S] in
/-- **Each part's market clears (PROVED).** With everybody holding the whole, what all households carry of the part of stock `g` is that
sector's stock at every next node. -/
theorem parts_clear [Fintype S] (h : Setting N W lbar c z a x L m0 M cT) (n : IHist S) (s : S) (g : G) :
    ∑ j, pK N g * a j n = stock N (W.full c) z (ich n s) g := by
  rw [← mul_sum, ← h.votes.clear n]
  show _ = pK N g * kN (W.full c) plain z (ich n s)
  congr 1
  unfold kN
  rw [show (W.full c).tr.par (ich n s) = some n from ipar_ich n s]; rfl

/-- **No plan of separate parts does better than the whole (PROVED).** At the prices of `partPrice` take any
plan of separate parts, none below zero, that always leaves something to eat. Holding the whole catches up with it. -/
theorem parts_best [Nonempty G] (h : Setting N W lbar c z a x L m0 M cT) (i j : I) {b : IHist S → G → ℝ}
    (hb : ∀ n g, 0 ≤ b n g) (hpos : ∀ n, 0 < eatP N W c z x (partPrice N W c z a x i) j b n) :
    ∀ ε > 0, ∀ᶠ T in atTop, worthP W j (eatP N W c z x (partPrice N W c z a x i) j b) T
      ≤ worthP W j (eatP N W c z x (partPrice N W c z a x i) j fun n g => pK N g * a j n) T + ε := by
  have hqi : partPrice N W c z a x i = partPrice N W c z a x j :=
    funext fun n => funext fun g => same_price h i j n g
  rw [hqi] at hpos ⊢
  set q := partPrice N W c z a x j with hq
  have hone : ∀ n, ∑ g, pK N g * q n g = 1 := whole_is_one h j
  set e := eatN W c z a j with he
  set d := eatP N W c z x q j b with hd
  have hown : eatP N W c z x q j (fun n g => pK N g * a j n) = e := funext (own_eats h hone j)
  rw [hown]
  have hc : ∀ m, 0 < e m := h.votes.pos j
  have hβ := h.base.reg.β_pos j
  have hσ := h.base.σ_gt_one j
  -- the weight of a unit at a node
  set μ : IHist S → ℝ := fun n => W.P.β j ^ n.1 * W.pr n * e n ^ (-W.σ j) with hμ
  have hμ0 : ∀ n, 0 < μ n := fun n =>
    mul_pos (mul_pos (pow_pos hβ _) (h.ok.pr_pos n)) (Real.rpow_pos_of_pos (hc n) _)
  have hμq : ∀ n g, μ n * q n g
      = ∑ s, μ (ich n s) * partRet N (W.full c) z (x (ich n s)) (ich n s) g := fun n g => by
    have h1 := price_now h j n g
    show W.P.β j ^ n.1 * W.pr n * e n ^ (-W.σ j) * q n g = _
    rw [mul_assoc, mul_assoc, ← mul_assoc (W.pr n)]
    rw [h1, ← mul_assoc, ← pow_succ, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    show _ = W.P.β j ^ (n.1 + 1) * W.pr (ich n s) * e (ich n s) ^ (-W.σ j) * _
    ring
  -- how much more is held than in the whole
  set w : IHist S → ℝ := fun n => ∑ g, q n g * (b n g - pK N g * a j n) with hw
  have hdiff : ∀ n, d n - e n = (∑ g, partRet N (W.full c) z (x n) n g
      * (inP N W j b n g - inP N W j (fun n g => pK N g * a j n) n g)) - w n := fun n => by
    rw [← congrFun hown n, hd, hw]
    unfold eatP
    simp only [mul_sub, sum_sub_distrib]
    ring
  have hstep : ∀ n, ∑ s, μ (ich n s) * (d (ich n s) - e (ich n s))
      = μ n * w n - ∑ s, μ (ich n s) * w (ich n s) := fun n => by
    have hin : ∀ (p : IHist S → G → ℝ) s g, inP N W j p (ich n s) g = p n g := fun p s g => by
      unfold inP; rw [ipar_ich]
    have e1 : ∀ s, μ (ich n s) * (d (ich n s) - e (ich n s))
        = (∑ g, μ (ich n s) * partRet N (W.full c) z (x (ich n s)) (ich n s) g * (b n g - pK N g * a j n))
          - μ (ich n s) * w (ich n s) := fun s => by
      rw [hdiff, mul_sub, mul_sum]
      simp only [hin]
      congr 1
      exact sum_congr rfl fun g _ => by ring
    rw [sum_congr rfl fun s _ => e1 s, sum_sub_distrib, sum_comm]
    congr 1
    show _ = μ n * ∑ g, q n g * (b n g - pK N g * a j n)
    rw [mul_sum]
    refine sum_congr rfl fun g _ => ?_
    rw [← sum_mul, ← hμq]
    ring
  have htele : ∀ T, dsum (T + 1) (fun n => μ n * (d n - e n)) = -dat T fun n => μ n * w n := by
    intro T
    induction T with
    | zero =>
      rw [dsum_eq, sum_range_one]
      unfold dat
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun v _ => ?_
      have h0 : ipar (⟨0, v⟩ : IHist S) = none := by unfold ipar; simp
      show μ _ * (d _ - e _) = -(μ _ * w _)
      rw [hdiff]
      unfold inP
      rw [h0]
      simp
    | succ T ih =>
      rw [dsum_eq, sum_range_succ, ← dsum_eq, ih, dat_succ]
      simp only [hstep]
      rw [dat_succ]
      unfold dat
      rw [sum_sub_distrib]
      ring
  -- consumption has one floor, so what is held in the end weighs little
  obtain ⟨yl, hyl, hyl'⟩ := CompleteLoopAmendForever.income_floor h.base h.ok h.m0_pos h.cT_pos
    h.votes.split_mem (fun n => (h.band n).1) h.cap j (h.ℓ_pos j) (c := c)
  have hR : ∀ n, 0 ≤ W.r c z n := fun n =>
    (by linarith [h.base.δ_lt_one] : (0 : ℝ) ≤ 1 - W.P.δ).trans
      (CompleteLoopGroupExit.return_left h.base (h.links n))
  have hfl := CompleteLoopOutcomes.even_floor h.base h.ok h.votes hR hyl hyl'
  set fl := yl * (1 - W.P.β j) ^ (1 / (W.σ j - 1)) with hfld
  have hfl0 : 0 < fl := mul_pos hyl (Real.rpow_pos_of_pos (by linarith [h.base.β_lt_one j]) _)
  have hprsum : ∀ T, dat T W.pr = 1 := fun T => by
    induction T with
    | zero =>
      unfold dat
      rw [sum_congr rfl fun v _ => h.ok.pr_root v]; simp
    | succ T ih => rw [dat_succ]; simpa only [h.ok.pr_sum] using ih
  have hM : 0 ≤ M := (h.m0_pos.le.trans (h.band ⟨0, Fin.elim0⟩).1).trans (h.band ⟨0, Fin.elim0⟩).2
  have hend : ∀ T, -dat T (fun n => μ n * w n) ≤ W.P.β j ^ T * (fl ^ (-W.σ j) * (W.ℓ j * M)) := fun T => by
    have h1 : ∀ n : IHist S, n.1 = T → -(μ n * w n) ≤ W.P.β j ^ T * (fl ^ (-W.σ j) * (W.ℓ j * M)) * W.pr n := by
      intro n hn
      have h2 : -w n ≤ W.ℓ j * M := by
        have h3 : w n = (∑ g, q n g * b n g) - a j n := by
          rw [hw]
          simp only [mul_sub, sum_sub_distrib]
          rw [sum_congr rfl fun g _ => show q n g * (pK N g * a j n) = pK N g * q n g * a j n by ring,
            ← sum_mul, hone, one_mul]
        have h4 : 0 ≤ ∑ g, q n g * b n g :=
          sum_nonneg fun g _ => mul_nonneg (price_pos h j n g).le (hb n g)
        have h5 : a j n ≤ W.ℓ j * M := by
          rw [h.holds j n]; exact mul_le_mul_of_nonneg_left (h.band n).2 (h.ℓ_pos j).le
        linarith
      have h5 : e n ^ (-W.σ j) ≤ fl ^ (-W.σ j) :=
        Real.rpow_le_rpow_of_nonpos hfl0 (hfl n) (by linarith)
      have h6 := mul_le_mul_of_nonneg_left h2 (hμ0 n).le
      have h7 : μ n ≤ W.P.β j ^ T * W.pr n * fl ^ (-W.σ j) := by
        rw [hμ]; dsimp only; rw [hn]
        exact mul_le_mul_of_nonneg_left h5 (mul_pos (pow_pos hβ _) (h.ok.pr_pos n)).le
      have h8 := mul_le_mul_of_nonneg_right h7 (mul_nonneg (h.ℓ_pos j).le hM)
      calc -(μ n * w n) = μ n * -w n := by ring
        _ ≤ _ := h6.trans h8
        _ = _ := by ring
    have h9 := CompleteLoopTreeRangeInfinite.dat_mono (t := T) h1
    rw [show -dat T (fun n => μ n * w n) = dat T fun n => -(μ n * w n) by
      unfold dat; rw [sum_neg_distrib]]
    refine h9.trans (le_of_eq ?_)
    unfold dat
    rw [← mul_sum]
    have := hprsum T
    unfold dat at this
    rw [this, mul_one]
  intro ε hε
  have hlim : Tendsto (fun T => W.P.β j ^ T * (fl ^ (-W.σ j) * (W.ℓ j * M))) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hβ.le (h.base.β_lt_one j)).mul_const
      (fl ^ (-W.σ j) * (W.ℓ j * M))
    rwa [zero_mul] at this
  obtain ⟨T0, hT0⟩ := eventually_atTop.1 (hlim.eventually_lt_const hε)
  refine eventually_atTop.2 ⟨T0 + 1, fun T hT => ?_⟩
  obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
  have h1 : worthP W j d (T' + 1) ≤ worthP W j e (T' + 1) + dsum (T' + 1) fun n => μ n * (d n - e n) := by
    unfold worthP dsum
    rw [← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    have h2 := (crra_supergradient_general (one_pos.trans hσ) hσ.ne' (hc ⟨t, v⟩)).2 _ (hpos ⟨t, v⟩)
    have h3 := mul_le_mul_of_nonneg_left h2
      (mul_pos (pow_pos hβ t) (h.ok.pr_pos ⟨t, v⟩)).le
    have e1 : W.P.β j ^ t * W.pr ⟨t, v⟩ * (crraUtility (W.σ j) (e ⟨t, v⟩)
        + e ⟨t, v⟩ ^ (-W.σ j) * (d ⟨t, v⟩ - e ⟨t, v⟩))
      = W.P.β j ^ t * W.pr ⟨t, v⟩ * crraUtility (W.σ j) (e ⟨t, v⟩)
        + W.P.β j ^ t * W.pr ⟨t, v⟩ * e ⟨t, v⟩ ^ (-W.σ j) * (d ⟨t, v⟩ - e ⟨t, v⟩) := by ring
    have h4 : W.P.β j ^ t * W.pr ⟨t, v⟩ * crraUtility (W.σ j) (d ⟨t, v⟩)
      ≤ W.P.β j ^ t * W.pr ⟨t, v⟩ * (crraUtility (W.σ j) (e ⟨t, v⟩)
        + e ⟨t, v⟩ ^ (-W.σ j) * (d ⟨t, v⟩ - e ⟨t, v⟩)) := by
      exact h3
    exact h4.trans e1.le
  rw [htele] at h1
  linarith [hend T', hT0 T' (by omega)]

/-- **NEGATIVE: one unit for every part is not a price (PROVED).** Let every part cost one unit, and let stock
`g'` be hit harder than `g` for its size after every shock that may follow `n`, where claims pay. Then
holding the whole is not best. Moving the part of `g'` bought at `n` to `g` costs nothing, keeps every part at
zero or more, never lowers what is eaten and raises it after every next shock. -/
theorem one_price_NEGATIVE [Nonempty G] (h : Setting N W lbar c z a x L m0 M cT) (j : I) {n0 : IHist S} {g g' : G}
    (hx : ∀ s, x (ich n0 s) g / pK N g < x (ich n0 s) g' / pK N g') (hz : ∀ s, 0 < z (ich n0 s) 2) :
    ∃ b : IHist S → G → ℝ, (∀ n g, 0 ≤ b n g) ∧
      (∀ n, eatP N W c z x (fun _ _ => 1) j (fun n g => pK N g * a j n) n
        ≤ eatP N W c z x (fun _ _ => 1) j b n) ∧
      ∀ s, eatP N W c z x (fun _ _ => 1) j (fun n g => pK N g * a j n) (ich n0 s)
        < eatP N W c z x (fun _ _ => 1) j b (ich n0 s) := by
  classical
  obtain ⟨a1, -, -, -, -, -⟩ := parts h.net h.used
  obtain ⟨s0⟩ := ‹Nonempty S›
  have hne : g ≠ g' := fun e => by rw [e] at hx; exact lt_irrefl _ (hx s0)
  have haj : ∀ n, 0 ≤ a j n := fun n => (h.votes.limits j n).1
  have ha0 : 0 < a j n0 := by
    rw [h.holds j n0]; exact mul_pos (h.ℓ_pos j) (h.m0_pos.trans_le (h.band n0).1)
  set t := pK N g' * a j n0 with ht
  have ht0 : 0 < t := mul_pos (a1 g') ha0
  set f : G → ℝ := fun i => (if i = g then t else 0) - (if i = g' then t else 0) with hf
  set b : IHist S → G → ℝ := fun n i => pK N i * a j n + if n = n0 then f i else 0 with hb
  have hsum : ∀ n, ∑ i, 1 * b n i = ∑ i, 1 * (pK N i * a j n) := fun n => by
    simp only [hb, one_mul, sum_add_distrib]
    by_cases hn : n = n0
    · simp [hn, hf, sum_sub_distrib]
    · simp [hn]
  have hin : ∀ n i, inP N W j b n i = inP N W j (fun n g => pK N g * a j n) n i
      + if ipar n = some n0 then f i else 0 := fun n i => by
    unfold inP
    rcases hp : ipar n with _ | m
    · simp
    · simp only [hb, Option.some.injEq]
  have hret : ∀ s, partRet N (W.full c) z (x (ich n0 s)) (ich n0 s) g'
      < partRet N (W.full c) z (x (ich n0 s)) (ich n0 s) g := fun s => by
    rw [part_eq h.net h.used (h.links _).owned.1 (h.hits _), part_eq h.net h.used (h.links _).owned.1 (h.hits _)]
    have hy : 0 < yN (W.full c) plain z (ich n0 s) / kN (W.full c) plain z (ich n0 s) :=
      div_pos (h.base.mreg.Y_pos (h.links _).room (h.links _).owned.1) (h.links _).owned.1
    have := mul_lt_mul_of_pos_left (hx s) (mul_pos (hz s) hy)
    linarith
  have hcons : ∀ n, eatP N W c z x (fun _ _ => 1) j b n
      = eatP N W c z x (fun _ _ => 1) j (fun n g => pK N g * a j n) n
        + if ipar n = some n0 then t * (partRet N (W.full c) z (x n) n g - partRet N (W.full c) z (x n) n g') else 0 :=
    fun n => by
      unfold eatP
      rw [hsum]
      simp only [hin, mul_add, sum_add_distrib]
      by_cases hp : ipar n = some n0
      · simp only [hp, ite_true, hf, mul_sub, sum_sub_distrib, mul_ite, mul_zero, sum_ite_eq', mem_univ]
        ring
      · simp [hp]
  refine ⟨b, fun n i => ?_, fun n => ?_, fun s => ?_⟩
  · have h0 := mul_nonneg (a1 i).le (haj n)
    simp only [hb, hf]
    by_cases hn : n = n0
    · subst hn
      by_cases h1 : i = g'
      · subst h1; simp [hne.symm, ht]
      · by_cases h2 : i = g
        · simp only [h2, hne, ite_true, ite_false]; rw [h2] at h0; linarith
        · simp [h1, h2, h0]
    · simp [hn, h0]
  · rw [hcons]
    split_ifs with hp
    · obtain ⟨s, rfl⟩ := ich_of_par hp
      linarith [mul_pos ht0 (sub_pos.2 (hret s))]
    · linarith
  · rw [hcons, ite_eq_left (ipar_ich n0 s)]
    linarith [mul_pos ht0 (sub_pos.2 (hret s))]

end Prices

/-! ## Witness -/

section Witness

open CompleteLoopTreeRangeWitness CompleteLoopVoteTreeWitness CompleteLoopCapitalRange

/-- Yearly numbers and two households, both with patience `0.96`. The first has three quarters of the claims
and of the labour. At least half of what is levied falls on claims. -/
noncomputable def alikeD : VData (Fin 2) (Fin 1) (Fin 1) :=
  { yearD with P := { yearD.P with β := fun _ => 24 / 25 }, x0 := ![3 / 4, 1 / 4], ℓ := ![3 / 4, 1 / 4]
               tlo := 1 / 2 }

theorem alikeD_base : VoteBase alikeD (1 / 50) :=
  { yearD_base with
    reg := { yearD_base.reg with β_pos := fun _ => by show (0 : ℝ) < 24 / 25; norm_num }
    β_lt_one := fun _ => by show (24 / 25 : ℝ) < 1; norm_num
    ℓ_nonneg := fun j => by fin_cases j <;> norm_num [alikeD]
    ℓ_sum := by simp [alikeD, Fin.sum_univ_two]; norm_num
    x0_nonneg := fun j => by fin_cases j <;> norm_num [alikeD]
    x0_sum := by simp [alikeD, Fin.sum_univ_two]; norm_num
    able := fun j => Or.inl (by fin_cases j <;> norm_num [alikeD])
    tlo_nonneg := by norm_num [alikeD]
    tlo_le := by norm_num [alikeD, yearD]
    wage_ok := by norm_num [alikeD, yearD, fixedL, scarceP, ordP] }

/-- A bad year destroys the worth of the part `s` of output in the second stock. The first is never hit. -/
noncomputable def badY (s : ℝ) (n : IHist Bool) (g : Fin 2) : ℝ :=
  if (∃ h : 0 < n.1, n.2 ⟨n.1 - 1, by omega⟩ = true) ∧ g = 1 then s else 0

/-- Good and bad years, each with chance one half. The institution takes 1% of output, and the damage is
levied on top. Financing is never shut. -/
noncomputable def partW (s : ℝ) : VInf Bool (Fin 2) (Fin 1) (Fin 1) :=
  { netD twoN alikeD with
    lam := fun n => 1 / 100 + ∑ g, badY s n g
    kap := fun _ => 1
    pr := fun n => (1 / 2) ^ n.1 }

instance (s : ℝ) : (partW s).Plain := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem badY_ich (s : ℝ) (n : IHist Bool) (t : Bool) :
    badY s (ich n t) 0 = 0 ∧ badY s (ich n t) 1 = if t = true then s else 0 := by
  refine ⟨ite_eq_right (by simp), ?_⟩
  show (if _ then s else 0) = _
  refine if_congr ⟨fun ⟨⟨_, h⟩, _⟩ => ?_, fun h => ⟨⟨Nat.succ_pos _, ?_⟩, rfl⟩⟩ rfl rfl
  · simpa [ich, Fin.snoc] using h
  · simpa [ich, Fin.snoc] using h

/-- **Witness at yearly numbers (PROVED, non-vacuity).** There is an equilibrium with no last date in which, at every
node and for everybody, a part of the stock that bad years spare costs more than one unit, a part of the
stock they damage costs less than one unit and more than zero, and the parts of one claim cost one unit together. No
plan of separate parts does better than holding the whole. -/
theorem part_witness : ∃ (s c : ℝ) (z : Plan (IHist Bool)) (a : Fin 2 → IHist Bool → ℝ), 0 < s ∧
    (partW s).VoteEq c z a ∧
    ∀ j n, let q := partPrice twoN (partW s) c z a (badY s) j n
      1 < q 0 ∧ q 1 < 1 ∧ 0 < q 1 ∧ pK twoN 0 * q 0 + pK twoN 1 * q 1 = 1 := by
  obtain ⟨h1, h2, -⟩ := twoN_parts
  have hc : alikeD.thi * (1 / 50) < sα twoN := by rw [h1]; norm_num [alikeD, yearD]
  have hw : (1 - alikeD.tlo) * (1 / 50) < sω twoN := by rw [h2]; norm_num [alikeD, yearD]
  have hb := net_base twoN_reg twoN_pos alikeD_base hc hw
  obtain ⟨m0, M, c, cT, ch, B⟩ := CompleteLoopVoteTreeBounds.votes_consumption_floor.{0} hb 0
  have h1 : 0 < m0 := B.1
  have hmK : m0 ≤ (netD twoN alikeD).P.K0 := B.2.1
  have hKM : (netD twoN alikeD).P.K0 ≤ M := B.2.2.1
  have h2 : 0 < cT := B.2.2.2.1.trans_le B.2.2.2.2.1
  have hT : 0 < (netD twoN alikeD).prod.top M :=
    (hb.mreg.Y_pos one_pos (h1.trans_le (hmK.trans hKM))).trans_le
      (hb.mreg.Y_le_top one_pos (h1.trans_le (hmK.trans hKM)))
  obtain ⟨p1, -, -, p2, -, -⟩ := parts twoN_reg twoN_pos
  have hδ : 0 < 1 - (netD twoN alikeD).P.δ := by linarith [hb.δ_lt_one]
  -- damage small enough for the stock that is there
  set s := min (1 / 100) ((1 - (netD twoN alikeD).P.δ) * (pK twoN 1 * m0) / (netD twoN alikeD).prod.top M) with hs
  have hs0 : 0 < s := lt_min (by norm_num) (div_pos (mul_pos hδ (mul_pos (p1 1) h1)) hT)
  have hs1 : s ≤ 1 / 100 := min_le_left _ _
  have hs2 : s * (netD twoN alikeD).prod.top M ≤ (1 - (netD twoN alikeD).P.δ) * (pK twoN 1 * m0) :=
    (le_div_iff₀ hT).1 (min_le_right _ _)
  have hx : ∀ n g, 0 ≤ badY s n g ∧ badY s n g ≤ s := fun n g => by
    unfold badY; split_ifs
    · exact ⟨hs0.le, le_rfl⟩
    · exact ⟨le_rfl, hs0.le⟩
  have hx0 : ∀ n, badY s n 0 = 0 := fun n => ite_eq_right (by simp)
  have hsum : ∀ n, ∑ g, badY s n g = badY s n 1 := fun n => by rw [Fin.sum_univ_two, hx0, zero_add]
  have ho : InfOK (partW s) (1 / 50) 0 :=
    { lam_nonneg := fun n => by
        show (0 : ℝ) ≤ 1 / 100 + ∑ g, badY s n g
        rw [hsum]; linarith [(hx n 1).1]
      lam_le := fun n => by
        show (1 / 100 : ℝ) + ∑ g, badY s n g ≤ 1 / 50
        rw [hsum]; linarith [(hx n 1).2]
      open_or := fun _ => Or.inr rfl
      rows := fun n => by rw [row_eq]; simp [partW]
      pr_pos := fun n => by show (0 : ℝ) < (1 / 2) ^ n.1; positivity
      pr_root := fun _ => rfl
      pr_sum := fun n => by
        show ∑ _s : Bool, (1 / 2 : ℝ) ^ (n.1 + 1) = (1 / 2) ^ n.1
        rw [Fintype.sum_bool, pow_succ]; ring }
  obtain ⟨z, a, hv, hband, hcap, hfull, hzB⟩ := vote_equilibrium_in_band (W := partW s) hb ho
    (fun j => Or.inl (by fin_cases j <;> norm_num [partW, netD, alikeD])) B
  have hn := fun n => CompleteLoopWitness.links_of_vote (W := partW s) hb ho.lam_nonneg ho.lam_le hv h1 h2 hband
    (fun n => (hcap n).1) hfull hzB n
  have hh : ∀ n, HitNode twoN ((partW s).full cT) z a (badY s n) (1 / 100) n := fun n =>
    hit_node twoN_reg twoN_pos hb rfl rfl rfl rfl (hn n).1 (fun j => hv.limits j) (hv.split_mem n)
      (fun g => (hx n g).1) rfl
  have hset : Setting twoN (partW s) (1 / 50) cT z a (badY s) (fun _ => 1 / 100) m0 M cT :=
    { net := twoN_reg, used := twoN_pos, base := hb, ok := ho, votes := hv, links := fun n => (hn n).1
      hits := hh, m0_pos := h1, cT_pos := h2, band := hband, cap := fun n => (hcap n).1
      alike := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
      mild := fun n g => by
        have hK := (hn n).1.owned.1
        have hKm : m0 ≤ kN ((partW s).full cT) plain z n := by
          unfold kN
          rcases ((partW s).full cT).tr.par n with _ | p
          · exact hmK
          · exact (hband p).1
        have hY : 0 < yN ((partW s).full cT) plain z n := hb.mreg.Y_pos (hn n).1.room hK
        have hYt : yN ((partW s).full cT) plain z n ≤ (netD twoN alikeD).prod.top M :=
          (hb.mreg.Y_le_top (hn n).1.room hK).trans (hb.mreg.top_mono hK (hn n).2)
        have hst : 0 ≤ (1 - (netD twoN alikeD).P.δ) * stock twoN ((partW s).full cT) z n g :=
          mul_nonneg hδ.le (mul_pos (p1 g) hK).le
        fin_cases g
        · show badY s n 0 * _ ≤ _
          rw [hx0, zero_mul]; exact hst
        · show badY s n 1 * yN ((partW s).full cT) plain z n
            ≤ (1 - (netD twoN alikeD).P.δ) * (pK twoN 1 * kN ((partW s).full cT) plain z n)
          have i1 := mul_le_mul (hx n 1).2 hYt hY.le hs0.le
          have i2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hKm (p1 1).le) hδ.le
          linarith }
  refine ⟨s, cT, z, a, hs0, hv, fun j n => ?_⟩
  have hpos := price_pos hset j n 1
  have hsum1 := whole_is_one hset j n
  rw [Fin.sum_univ_two] at hsum1 p2
  have hle : ∀ t, badY s (ich n t) 0 / pK twoN 0 ≤ badY s (ich n t) 1 / pK twoN 1 := fun t => by
    rw [hx0, zero_div]; exact div_nonneg (hx _ 1).1 (p1 1).le
  have hlt := (dearer_if_safer hset j hle).2 true
    (by rw [hx0, zero_div, (badY_ich s n true).2, ite_eq_left rfl]; exact div_pos hs0 (p1 1))
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (show (1 / 2 : ℝ) ≤ z (ich n true) 2 from
      (hv.split_mem (ich n true)).1))
  have q0 := p1 0
  have q1 := p1 1
  refine ⟨?_, ?_, hpos, hsum1⟩
  · nlinarith
  · nlinarith

end Witness

end CorePartPrices

#print axioms CorePartPrices.part_eq
#print axioms CorePartPrices.parts_make_whole
#print axioms CorePartPrices.same_price
#print axioms CorePartPrices.whole_is_one
#print axioms CorePartPrices.parts_clear
#print axioms CorePartPrices.parts_best
#print axioms CorePartPrices.price_pos
#print axioms CorePartPrices.dearer_if_safer
#print axioms CorePartPrices.one_price_NEGATIVE
#print axioms CorePartPrices.alikeD_base
#print axioms CorePartPrices.part_witness
