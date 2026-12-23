/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteLevyTree

/-!
# Finite-tree existence assembly when the levy moves hours

**Status: PARTIAL / OPEN.** This file is the assembly skeleton for
finite-tree vote existence with split-dependent production. It does not
prove existence. It states the three lane inputs, defines the equilibrium
target, proves the ballot step from slope conditions, and isolates the
one gap that the old fixed-output proof does not cover.

## The lanes

- **Lane A (market regularity).** `mktAt_reg`, `mktAt_out`, `mktAt_rent`:
  production at wage levy rate `τ` meets the votes' conditions and its
  output and rent are the cleared labour and compute market values.
  Stated here as `LaneA`, to be filled by that lane's theorems on merge.
- **Lane B (floors uniform in the split).** `output_rent_uniform`,
  `capital_floor_le`, `capacity_floor_le`, `floors_uniform_split`:
  output, rent, capital income and capacity floors read at the worst
  split `tlo` for wages and `thi` for capital's levy share. Stated here
  as `LaneB`.
- **Lane C (slopes and investment).** The exact corrected slope
  (`nodeRes_slope`), hours optimality at split-dependent wages, the
  gain factorisations for both ballots, and split-dependent investment
  bounds. Stated here as `LaneC`, with the diagonal split slope `d` and
  the investment slope `e` as the functions that lane must supply,
  together with their continuity in the plan.

Lanes A and B are not used in the final ballot step below. They are used
one step earlier: regularity and floors are what keep the plan box
closed under the smoothed-majority fixed point map and keep capital and
capacity in range along it. That fixed point step is an input here
(`hfix`), not a theorem.

## The diagonal slope gap, exactly

In the fixed-output tree, a split gain factors as
`(τ - z n 2) * (lam n * yN * dSplit)`: one slope `dSplit`, read at the
split in force, signs every finite counterfactual. The smoothed ballot
step and `slopes_limit` therefore deliver endpoint conditions on that
one slope, and `voteEq_of_slopes` turns them into unbeaten ballots.

Here the counterfactual recomputes the node, so a gain factors through
the **secant slope** `secSlope V z a n j s'`, which depends on both the
split in force and the counterfactual split `s'`. Its exact form
(`secSlope_eq`) is the old slope term plus output and rent corrections
divided by `s' - z n 2`. A smoothed step can only be driven by a slope
read at the current plan, the diagonal slope `d z a n j`, and its limit
delivers endpoint conditions on `d` alone. Those conditions rule out a
finite counterfactual only if the diagonal slope's sign agrees with
every finite secant slope's sign. That agreement is `DiagGap` below.
It is not a consequence of continuity: `diagonal_NEGATIVE` gives a
function whose diagonal slope is `1` while its secant slope to a finite
counterfactual is negative. Closing the gap needs a sign condition on
the corrected slope over the whole ballot interval, for example the
sufficient condition of lane C holding at every split in `[tlo, thi]`
with the claim share and labour share of each coalition member, or a
monotonicity statement for `nodeRes` in the split on each side of the
split in force. Until one of those is proved, finite-tree existence
stays OPEN even with lanes A, B and C in hand.

## What is proved here

- `secSlope_eq` (**PROVED**): the secant slope in exact corrected form.
- `ySplitS_diff` (**PROVED**): the split counterfactual income change is
  `(s' - z n 2) * secSlope`, with no fixed-output term left over.
- `voteEqS_of_slopes` (**PROVED**): best plans, clearing, the capacity
  build, slope endpoint conditions, lane C gain factorisations and
  `DiagGap` give a vote equilibrium `VoteEqS`.
- `finite_tree_assembly` (**PROVED**, conditional): lanes A, B, C,
  `DiagGap` and the fixed point input give existence. The fixed point
  input is exactly what remains owed: a Brouwer fixed point of the
  smoothed steps driven by `d` and `e`, best plans at the fixed point,
  and the box and range facts from lanes A and B that keep the map
  inside the box.
- `diagonal_NEGATIVE` (**PROVED**): diagonal slope sign does not sign
  finite secants in general.
-/

namespace CompleteLoopVoteLevyAssembly

open Finset
open CompleteLoopHours CompleteLoopHoursMarket CompleteLoopVoteHours
  CompleteLoopVoteLevyHours CompleteLoopVoteLevyTree CompleteLoopVoteTree
  CompleteLoopTree CompleteLoopVoteTreeHouse CrraGeneralSigma

variable {I κ J Nd : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] [Fintype Nd]

section Target

variable (V : STree Nd I κ J) (z : Plan Nd) (a : I → Nd → ℝ)

/-- Another date can follow the node. -/
def InnerS (n : Nd) : Prop := ∃ k, V.tr.par k = some n

/-- The households' side of the split-dependent tree economy. -/
noncomputable def frameS (ut : I → ℝ → ℝ) : TreeEcon Nd I where
  tr := V.tr
  K0 := V.G.P.K0
  R := fun _ _ => 0
  y := fun _ _ _ => 0
  F0 := fun j => V.x0 j * V.G.P.K0
  π := fun j n => V.G.P.β j ^ V.tr.rank n * V.pr n
  u := ut
  κ := V.kap
  dep := V.G.P.δ

open Classical in
/-- Capacity carried out under the split-dependent investment rule. -/
noncomputable def capOutS (n : Nd) : ℝ :=
  if InnerS V n then (1 - V.dc) * capS V z n + investS V z n / V.bc
  else V.cl n

/-- Household `j` gains when its incomes become `y'`, under recomputed
split-dependent returns and incomes. -/
def GainsS (j : I) (n : Nd) (y' : I → Nd → ℝ) : Prop :=
  ∃ b, Limits (frameS V fun j => crraUtility (V.G.σ j)) j b ∧
    (∀ k, ¬ Below V.tr n k → b k = a j k) ∧
    (∀ k, 0 < cN (frameS V fun j => crraUtility (V.G.σ j)) (numsS V z).1
      y' j b k) ∧
    uN (frameS V fun j => crraUtility (V.G.σ j)) (V.G.σ j) (numsS V z).1
        (numsS V z).2 j (a j)
      < uN (frameS V fun j => crraUtility (V.G.σ j)) (V.G.σ j) (numsS V z).1
        y' j b

/-- A decisive coalition carries a change when every member gains. -/
def MovesGainS (n : Nd) (y' : I → Nd → ℝ) : Prop :=
  ∃ G : Finset I,
    VotingPower.Decisive (V.rule.weights (xS V z a n)) V.rule.quota G ∧
    ∀ i ∈ G, GainsS V z a i n y'

/-- **The finite-tree equilibrium target (OPEN: existence not proved).**
Best plans, clearing, split-dependent capacity build, ranges, and no
decisive coalition gains from another split or investment share. The
investment counterfactual family `yInv` is lane C's to define, with
output, rent and hours at child nodes recomputed at their own splits. -/
structure VoteEqS (yInv : Nd → ℝ → I → Nd → ℝ) : Prop where
  best : ∀ j, BestN (frameS V fun j => crraUtility (V.G.σ j)) (V.G.σ j)
    (numsS V z).1 (numsS V z).2 j (a j)
  clear : ∀ n, z n 0 = ∑ j, a j n
  build : ∀ n, z n 1 = capOutS V z n
  split_mem : ∀ n, z n 2 ∈ Set.Icc V.tlo V.thi
  share_mem : ∀ n, z n 3 ∈ Set.Icc (0 : ℝ) 1
  split_unbeaten : ∀ n, ∀ s' ∈ Set.Icc V.tlo V.thi,
    ¬ MovesGainS V z a n (ySplitS V z a n s')
  invest_unbeaten : ∀ n, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
    ¬ MovesGainS V z a n (yInv n θ)

end Target

section Secant

variable (V : STree Nd I κ J) (z : Plan Nd) (a : I → Nd → ℝ)

/-- **The secant slope of the split ballot.** Household `j`'s node
resources at counterfactual split `s'` less those at the split in force,
divided by the split change. Unlike the fixed-output `dSplit`, this
depends on `s'` as well as on the split in force, through the output
and rent the counterfactual split induces. -/
noncomputable def secSlope (n : Nd) (j : I) (s' : ℝ) : ℝ :=
  (nodeRes V.G (kS V z n) (capS V z n) (V.lam n) s' (xS V z a n j)
      (ell V.G j) (investS V z n)
    - nodeRes V.G (kS V z n) (capS V z n) (V.lam n) (z n 2) (xS V z a n j)
      (ell V.G j) (investS V z n)) / (s' - z n 2)

/-- **The counterfactual income change factors through the secant slope
(PROVED).** -/
theorem ySplitS_diff (n : Nd) (j : I) {s' : ℝ} (hs' : s' ≠ z n 2) :
    ySplitS V z a n s' j n - (numsS V z).2 j n
      = (s' - z n 2) * secSlope V z a n j s' := by
  have hne : s' - z n 2 ≠ 0 := sub_ne_zero.mpr hs'
  unfold ySplitS secSlope
  rw [ite_eq_left rfl]
  field_simp
  ring

/-- **The secant slope in exact corrected form (PROVED).** The first
term is the old fixed-output slope, read at the counterfactual output.
The other two are the output and rent corrections, as difference
quotients between the two splits. Both corrections move with `s'`,
which is the diagonal slope gap. -/
theorem secSlope_eq (H : HReg V.G) (n : Nd) (j : I) {s' : ℝ}
    (hK : 0 < kS V z n) (hC : 0 < capS V z n)
    (h0 : 0 ≤ tau (V.lam n) (z n 2))
    (hroom : tau (V.lam n) (z n 2) < 1 - V.G.P.α - V.G.P.γ)
    (h0' : 0 ≤ tau (V.lam n) s')
    (hroom' : tau (V.lam n) s' < 1 - V.G.P.α - V.G.P.γ)
    (hs' : s' ≠ z n 2) :
    secSlope V z a n j s'
      = V.lam n * (ell V.G j / (1 + V.G.ψ) - xS V z a n j)
          * out V.G (kS V z n) (capS V z n) (V.lam n) s'
        + (xS V z a n j * V.G.P.α
            + ell V.G j * (1 - V.G.P.α - V.G.P.γ) / (1 + V.G.ψ)
            - V.lam n * (xS V z a n j * z n 2
              + ell V.G j * (1 - z n 2) / (1 + V.G.ψ)))
          * ((out V.G (kS V z n) (capS V z n) (V.lam n) s'
              - out V.G (kS V z n) (capS V z n) (V.lam n) (z n 2))
            / (s' - z n 2))
        + xS V z a n j
          * ((rentAt V.G (kS V z n) (capS V z n) (V.lam n) s'
              - rentAt V.G (kS V z n) (capS V z n) (V.lam n) (z n 2))
            / (s' - z n 2)) := by
  have hne : s' - z n 2 ≠ 0 := sub_ne_zero.mpr hs'
  unfold secSlope
  rw [nodeRes_sub H hK hC h0 hroom h0' hroom']
  field_simp

end Secant

/-- **NEGATIVE: diagonal slope sign does not sign finite secants.** A
function can have diagonal slope `1` at the split in force and a
negative secant slope to a finite counterfactual. So endpoint
conditions on the diagonal slope, which is all a smoothed ballot step
delivers, do not by themselves make the split unbeaten. -/
theorem diagonal_NEGATIVE :
    ∃ f : ℝ → ℝ, HasDerivAt f 1 0 ∧ (f 1 - f 0) / (1 - 0) < 0 := by
  refine ⟨fun s => s - 2 * s ^ 2, ?_, by norm_num⟩
  have h : HasDerivAt (fun s : ℝ => s - 2 * s ^ 2)
      (1 - 2 * ((2 : ℝ) * (0 : ℝ) ^ (2 - 1))) 0 :=
    HasDerivAt.fun_sub (hasDerivAt_id' (0 : ℝ))
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 2)
  exact HasDerivAt.congr_deriv h (by norm_num)

section Lanes

variable (V : STree Nd I κ J) (lbar : ℝ)

/-- **Lane A input: market regularity at every wage levy rate.** To be
filled by `mktAt_reg`, `mktAt_out` and `mktAt_rent` on merge. -/
structure LaneA : Prop where
  reg : ∀ τ, 0 ≤ τ → τ < 1 - V.G.P.α - V.G.P.γ → CompleteLoopVoteMarket.MktReg (mktAt V.G τ)
  out_eq : ∀ τ, 0 ≤ τ → τ < 1 - V.G.P.α - V.G.P.γ →
    ∀ {K C : ℝ}, 0 < K → 0 < C → (mktAt V.G τ).Y C K = YM V.G K C τ
  rent_eq : ∀ τ, 0 ≤ τ → τ < 1 - V.G.P.α - V.G.P.γ →
    ∀ {K C : ℝ}, 0 < K → 0 < C → (mktAt V.G τ).rn C K = rentM V.G K C τ

/-- **Lane B input: floors uniform in the split.** Output and rent are
least at the worst wage rate `(1 - tlo) * lbar`; capital income keeps
`α - thi * lbar` of that output plus undepreciated least capital, for
investment no larger than rent; investment at least the floor call
carries capacity out at or above its floor. To be filled by
`floors_uniform_split` and its parts on merge. -/
structure LaneB : Prop where
  floors : ∃ klo clo khi chi : ℝ, 0 < klo ∧ 0 < clo ∧
    ∀ {K C lam s invest : ℝ}, K ∈ Set.Icc klo khi → C ∈ Set.Icc clo chi →
      lam ∈ Set.Icc 0 lbar → s ∈ Set.Icc V.tlo V.thi →
      invest ≤ rentM V.G K C ((1 - s) * lam) →
      YM V.G klo clo ((1 - V.tlo) * lbar) ≤ YM V.G K C ((1 - s) * lam) ∧
        rentM V.G K C ((1 - V.tlo) * lbar)
          ≤ rentM V.G K C ((1 - s) * lam) ∧
        (V.G.P.α - V.thi * lbar)
            * YM V.G klo clo ((1 - V.tlo) * lbar) + (1 - V.G.P.δ) * klo
          ≤ (V.G.P.α - s * lam) * YM V.G K C ((1 - s) * lam)
            + (rentM V.G K C ((1 - s) * lam) - invest)
            + (1 - V.G.P.δ) * K
  capacity : ∀ {bc dc C cl invest : ℝ}, 0 < bc →
    bc * max 0 (cl - (1 - dc) * C) ≤ invest →
    cl ≤ (1 - dc) * C + invest / bc

/-- **Lane C input: hours optimality and gain factorisations.** The
split gain of a household that gains factors through the secant slope;
the investment gain factors through the investment slope `e` that lane
C supplies. The diagonal split slope `d` is the slope a smoothed step
can be driven by; lane C also owes continuity of `d` and `e` in the
plan, which the fixed point step needs and which is not stated here. -/
structure LaneC (yInv : Nd → ℝ → I → Nd → ℝ)
    (e : Plan Nd → (I → Nd → ℝ) → Nd → I → ℝ) : Prop where
  hours_best : ∀ {K C lam s : ℝ}, 0 < K → 0 < C →
    0 ≤ tau lam s → tau lam s < 1 - V.G.P.α - V.G.P.γ → ∀ j : I,
    ∀ n : ℝ, 0 ≤ n →
      wM V.G K C (tau lam s) * V.G.e j * n - cost V.G.ψ (V.G.χ j) n
        ≤ wM V.G K C (tau lam s) * V.G.e j * hoursAt V.G K C lam s j
          - cost V.G.ψ (V.G.χ j) (hoursAt V.G K C lam s j)
  split_gain : ∀ (z : Plan Nd) (a : I → Nd → ℝ),
    (∀ j, BestN (frameS V fun j => crraUtility (V.G.σ j)) (V.G.σ j)
      (numsS V z).1 (numsS V z).2 j (a j)) →
    ∀ (j : I) (n : Nd) (s' : ℝ),
      GainsS V z a j n (ySplitS V z a n s') →
      0 < (s' - z n 2) * secSlope V z a n j s'
  invest_gain : ∀ (z : Plan Nd) (a : I → Nd → ℝ),
    (∀ j, BestN (frameS V fun j => crraUtility (V.G.σ j)) (V.G.σ j)
      (numsS V z).1 (numsS V z).2 j (a j)) →
    (∀ n, z n 1 = capOutS V z n) →
    ∀ (j : I) (n : Nd) (θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 →
      GainsS V z a j n (yInv n θ) → 0 < (θ - z n 3) * e z a n j

/-- **The diagonal slope gap, as one named condition.** The diagonal
slope `d` at the split in force has the sign of every finite secant
slope to a counterfactual in the ballot interval. This is the exact
point where the fixed-output proof breaks: there the secant slope is
the diagonal slope, here it is not. -/
def DiagGap (d : Plan Nd → (I → Nd → ℝ) → Nd → I → ℝ) : Prop :=
  ∀ (z : Plan Nd) (a : I → Nd → ℝ) (n : Nd) (j : I) (s' : ℝ),
    s' ∈ Set.Icc V.tlo V.thi → s' ≠ z n 2 →
    (0 < secSlope V z a n j s' → 0 < d z a n j) ∧
      (secSlope V z a n j s' < 0 → d z a n j < 0)

/-- **The ballots through their diagonal slopes.** What the smoothed
majority limit delivers, in the form of `Slopes` in the fixed-output
tree. -/
structure SlopesS (z : Plan Nd) (a : I → Nd → ℝ)
    (d e : Plan Nd → (I → Nd → ℝ) → Nd → I → ℝ) : Prop where
  split_up : ∀ n G,
    VotingPower.Decisive (V.rule.weights (xS V z a n)) V.rule.quota G →
    (∀ i ∈ G, 0 < d z a n i) → z n 2 = V.thi
  split_down : ∀ n G,
    VotingPower.Decisive (V.rule.weights (xS V z a n)) V.rule.quota G →
    (∀ i ∈ G, d z a n i < 0) → z n 2 = V.tlo
  invest_up : ∀ n G,
    VotingPower.Decisive (V.rule.weights (xS V z a n)) V.rule.quota G →
    (∀ i ∈ G, 0 < e z a n i) → z n 3 = 1
  invest_down : ∀ n G,
    VotingPower.Decisive (V.rule.weights (xS V z a n)) V.rule.quota G →
    (∀ i ∈ G, e z a n i < 0) → z n 3 = 0

end Lanes

section Assembly

variable {V : STree Nd I κ J} {lbar : ℝ}
  {yInv : Nd → ℝ → I → Nd → ℝ}
  {d e : Plan Nd → (I → Nd → ℝ) → Nd → I → ℝ}

/-- **From slopes to ballots, with the diagonal gap named (PROVED).**
Best plans, clearing, the capacity build, ranges, diagonal slope
endpoint conditions, lane C gain factorisations and `DiagGap` make a
vote equilibrium. The split ballot step is where `DiagGap` is used:
a gaining coalition signs every member's secant slope, `DiagGap`
transfers the sign to the diagonal slope, and the endpoint condition
then contradicts the counterfactual being in range. -/
theorem voteEqS_of_slopes (hC : LaneC V yInv e) (hgap : DiagGap V d)
    {z : Plan Nd} {a : I → Nd → ℝ}
    (hb : ∀ j, BestN (frameS V fun j => crraUtility (V.G.σ j)) (V.G.σ j)
      (numsS V z).1 (numsS V z).2 j (a j))
    (hc : ∀ n, z n 0 = ∑ j, a j n)
    (hbuild : ∀ n, z n 1 = capOutS V z n)
    (hsplit : ∀ n, z n 2 ∈ Set.Icc V.tlo V.thi)
    (hshare : ∀ n, z n 3 ∈ Set.Icc (0 : ℝ) 1)
    (hs : SlopesS V z a d e)
    (hne : ∀ (n : Nd) (G : Finset I),
      VotingPower.Decisive (V.rule.weights (xS V z a n)) V.rule.quota G →
      G.Nonempty) :
    VoteEqS V z a yInv := by
  refine ⟨hb, hc, hbuild, hsplit, hshare, fun n s' hs' => ?_,
    fun n θ hθ => ?_⟩
  · rintro ⟨G, hG, hg⟩
    have hsign : ∀ i ∈ G, 0 < (s' - z n 2) * secSlope V z a n i s' :=
      fun i hi => hC.split_gain z a hb i n s' (hg i hi)
    rcases lt_trichotomy s' (z n 2) with h | h | h
    · have hsec : ∀ i ∈ G, secSlope V z a n i s' < 0 := fun i hi => by
        by_contra hle
        push Not at hle
        have hnonpos := mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr h.le) hle
        linarith [hsign i hi]
      have hd : ∀ i ∈ G, d z a n i < 0 := fun i hi =>
        (hgap z a n i s' hs' (ne_of_lt h)).2 (hsec i hi)
      have htop := hs.split_down n G hG hd
      linarith [hs'.1, (hsplit n).1]
    · subst h
      obtain ⟨i, hi⟩ := hne n G hG
      have := hsign i hi
      simp at this
    · have hsec : ∀ i ∈ G, 0 < secSlope V z a n i s' := fun i hi => by
        by_contra hle
        push Not at hle
        have hnonpos := mul_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.mpr h.le) hle
        linarith [hsign i hi]
      have hd : ∀ i ∈ G, 0 < d z a n i := fun i hi =>
        (hgap z a n i s' hs' (ne_of_gt h)).1 (hsec i hi)
      have htop := hs.split_up n G hG hd
      linarith [hs'.2]
  · rintro ⟨G, hG, hg⟩
    have hsign : ∀ i ∈ G, 0 < (θ - z n 3) * e z a n i :=
      fun i hi => hC.invest_gain z a hb hbuild i n θ hθ (hg i hi)
    rcases lt_trichotomy θ (z n 3) with h | h | h
    · have he : ∀ i ∈ G, e z a n i < 0 := fun i hi => by
        by_contra hle
        push Not at hle
        have hnonpos := mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr h.le) hle
        linarith [hsign i hi]
      have hbot := hs.invest_down n G hG he
      linarith [hθ.1, (hshare n).1]
    · subst h
      obtain ⟨i, hi⟩ := hne n G hG
      have := hsign i hi
      simp at this
    · have he : ∀ i ∈ G, 0 < e z a n i := fun i hi => by
        by_contra hle
        push Not at hle
        have hnonpos := mul_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.mpr h.le) hle
        linarith [hsign i hi]
      have htop := hs.invest_up n G hG he
      linarith [hθ.2]

/-- **Finite-tree assembly (PROVED, conditional).** Lanes A, B and C,
`DiagGap`, and the fixed point input give a vote equilibrium. Lanes A
and B enter through the fixed point input: regularity and split-uniform
floors keep the smoothed-step map inside the plan box and capital and
capacity in range, and best plans at the fixed point come from the
household side. None of that is proved here; `hfix` is the exact
remaining obligation, together with `DiagGap`. -/
theorem finite_tree_assembly (_h : SHypS V lbar) (_hA : LaneA V)
    (_hB : LaneB V lbar) (hC : LaneC V yInv e) (hgap : DiagGap V d)
    (hfix : ∃ z a,
      (∀ n, z n 2 ∈ Set.Icc V.tlo V.thi) ∧
      (∀ n, z n 3 ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ j, BestN (frameS V fun j => crraUtility (V.G.σ j)) (V.G.σ j)
        (numsS V z).1 (numsS V z).2 j (a j)) ∧
      (∀ n, z n 0 = ∑ j, a j n) ∧
      (∀ n, z n 1 = capOutS V z n) ∧
      SlopesS V z a d e ∧
      ∀ (n : Nd) (G : Finset I),
        VotingPower.Decisive (V.rule.weights (xS V z a n)) V.rule.quota G →
        G.Nonempty) :
    ∃ z a, VoteEqS V z a yInv := by
  obtain ⟨z, a, hsplit, hshare, hb, hc, hbuild, hs, hne⟩ := hfix
  exact ⟨z, a, voteEqS_of_slopes hC hgap hb hc hbuild hsplit hshare hs hne⟩

end Assembly

end CompleteLoopVoteLevyAssembly

#print axioms CompleteLoopVoteLevyAssembly.ySplitS_diff
#print axioms CompleteLoopVoteLevyAssembly.secSlope_eq
#print axioms CompleteLoopVoteLevyAssembly.diagonal_NEGATIVE
#print axioms CompleteLoopVoteLevyAssembly.voteEqS_of_slopes
#print axioms CompleteLoopVoteLevyAssembly.finite_tree_assembly
