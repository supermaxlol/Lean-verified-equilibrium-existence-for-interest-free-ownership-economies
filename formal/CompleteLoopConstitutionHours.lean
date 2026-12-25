/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopConstitution
import CompleteLoopHoursVoteLasting

/-!
# The rules and the reserve chosen before the first date, where the levy moves hours

**Status: PROVED.**

`CompleteLoopConstitution` lets people choose the voting rule, the range of the ballot and
the levy rule before the first date, in the economy where a vote on the levy leaves hours
alone. Here the vote moves hours, and jumps in the cost of the institution come, both the
ones that last and the ones that pass. What people choose is a **package**: a voting rule,
the range of the split of the levy, and the reserve that the levy refills to. A larger
reserve means a larger levy, fewer closures, and less output from work.

At a node, voters who look at that node only always cut the reserve
(`CompleteLoopAmendSizeHours.reserve_cut_NEGATIVE`). Here voters compare whole economies, so
the closures that a reserve prevents count too.

## PROVED

- `package_outcome`: every package within the fixed limits has an outcome: the loop with
  bills, votes that move hours, and no last date (`BillLoop`), with investment in compute
  paid out of its rent.
- `package_worth`: every household's worth in every outcome is a finite number.
- `package_stands`: with `m` packages and a first constitution with a quota of at least
  `1 - 1 / m`, some package is beaten by no other, whatever outcome is picked for each.
- `package_witness`: yearly numbers, with a cut, a jump that passes and jumps that last. The
  packages are votes by claims with a reserve of 100 units, votes by claims with a reserve
  of 300, and one household, one vote with a reserve of 100. Two thirds decide.

## Limits

- The choice is made once, before the first date, by a first constitution that is given.
- Which package stands is not computed, and it may depend on which outcome is picked.
- Every reserve on the menu covers every jump that passes. A smaller one is outside the
  limits here.
- The other limits are those of `CompleteLoopHoursVoteLasting.lasting_hours_loop`.
-/

namespace CompleteLoopConstitutionHours

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk
  CompleteLoopRepairTree CompleteLoopRepairLedger CompleteLoopRepairInfinite CompleteLoopRepairSurge
  CompleteLoopRepairReserve CompleteLoopRepairLasting CompleteLoopNodeRange
  CompleteLoopVoteTreeHouse CompleteLoopVoteTree CompleteLoopVoteTreeChain CompleteLoopVoteTreeCut
  CompleteLoopVoteTreeJoin CrraGeneralSigma
open CompleteLoopHours CompleteLoopHoursMarket CompleteLoopHoursTree CompleteLoopHoursVoteTree
  CompleteLoopHoursVoteTight CompleteLoopHoursVoteCut CompleteLoopHoursVoteJoin
  CompleteLoopHoursVoteLasting CompleteLoopConstitution
open VotingRulesOnMenu (VotingRule)
open CompleteLoopTreeRangeInfinite (ich ipar_ich)
open CompleteLoopHoursLasts (Ls)
open CompleteLoopHoursScarce (demS demS_mono)

universe w

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J]

/-- **A package**: who votes with what weight and how many carry, the range of the split of
the levy, and the reserve that the levy refills to. -/
structure Package (I : Type*) [Fintype I] [DecidableEq I] where
  rule : VotingRule I
  tlo : ℝ
  thi : ℝ
  reserve : ℕ

section Defs

variable (E : HEcon I κ J) (x : I → ℝ) (dc bc lbar : ℝ) {St : Type w} [Fintype St]
  (H : List St → St → Disturbance) (g : St × Disturbance → ℕ) (x0 : InstitutionalState)
  (P : List St → St → ℝ) (u : ℝ) (N : ℕ) (p : Package I)

/-- **The fixed limits that every package keeps.** -/
structure PackageOK : Prop where
  core : SplitCore E x dc bc p.tlo p.thi p.rule lbar
  shocks : Lasting H g p.reserve N
  stock : x0.budget ≤ adminCost x0 + p.reserve
  levy : ((2 ^ (N + 1) * adminCost x0 + p.reserve : ℕ) : ℝ) * u ≤ lbar

/-- The economy under a package. -/
noncomputable abbrev packW : VInf St I κ J :=
  bothInf H g x0 P p.reserve (splitD E x dc bc p.tlo p.thi p.rule lbar) u

/-- Production under a package: the labour market that clears at the levy on wages, with the
rule on the use of compute. -/
noncomputable abbrev packF : Tech := idleMarket E ((1 - p.tlo) * lbar)

/-- **An outcome of a package.** -/
structure PackageOutcome (c : ℝ) (z : Plan (IHist St)) (a : I → IHist St → ℝ) : Prop where
  loop : BillLoop (packF E lbar p) E
    (usedN E ((1 - p.tlo) * lbar) ((packW E x dc bc lbar H g x0 P u p).full c) z) (lhl H)
    Prod.snd g x0 (refill p.reserve) (labP H P) (splitD E x dc bc p.tlo p.thi p.rule lbar) u c z a
  book : JumpBook H g x0 p.reserve
  /-- investment in compute is paid out of its rent -/
  paid : ∀ n, iT (packF E lbar p) ((packW E x dc bc lbar H g x0 P u p).full c) plain z n
    ≤ rT (packF E lbar p) ((packW E x dc bc lbar H g x0 P u p).full c) plain z n
  floor : 0 < c
  capital : ∃ m0 M, 0 < m0 ∧ ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M
  compute : ∃ ch, ∀ n, c ≤ z n 1 ∧ z n 1 ≤ ch

/-- Household `j`'s discounted expected utility to depth `T` under a package. Utility is of
consumption less the cost of work. -/
noncomputable def packValue (c : ℝ) (z : Plan (IHist St)) (a : I → IHist St → ℝ) (j : I) (T : ℕ) : ℝ :=
  worth (packW E x dc bc lbar H g x0 P u p) c
    (rI (packF E lbar p) (omE E) (packW E x dc bc lbar H g x0 P u p) c z)
    (yI (packF E lbar p) (omE E) (packW E x dc bc lbar H g x0 P u p) c z) j (a j) T

end Defs

variable {E : HEcon I κ J} {x : I → ℝ} {dc bc lbar : ℝ} {St : Type w} [Fintype St]
  {H : List St → St → Disturbance} {g : St × Disturbance → ℕ} {x0 : InstitutionalState}
  {P : List St → St → ℝ} {u : ℝ} {N : ℕ} {p : Package I} {c : ℝ} {z : Plan (IHist St)}
  {a : I → IHist St → ℝ}

/-- **Every package within the limits has an outcome (PROVED).** -/
theorem package_outcome [DecidableEq St] [Nonempty St] [Nonempty I]
    (hp : PackageOK E x dc bc lbar H g x0 u N p)
    (hj : ∀ j, 0 < E.e j ∨ E.P.β j * (1 - E.P.δ) ^ (1 - E.σ j) < 1) (hu : 0 ≤ u)
    (hx0 : InstitutionalViability x0) (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1) :
    ∃ c z a, PackageOutcome E x dc bc lbar H g x0 P u p c z a := by
  have b := hp.core
  have hok : InfOK (packW E x dc bc lbar H g x0 P u p) lbar (N + 1) :=
    bothInf_ok hu hx0 hp.stock hp.shocks hP hP1 hp.levy
  obtain ⟨m0, M, c, ch, h1, -, -, h4, hall⟩ := hours_limit.{w} b hj (N + 1)
  obtain ⟨z, a, hv, hB, hf, gg, hz, -⟩ := hall St _ rfl hok
  obtain ⟨hv1, hpay⟩ := idle_of_sim b rfl hok hv hB hf gg hz
  have hD0 : ∀ n, 0 < demS E (kN ((packW E x dc bc lbar H g x0 P u p).full c) plain z n)
      ((1 - p.tlo) * lbar) := fun n => by
    rw [← CompleteLoopHoursLasts.low_D b.hreg b.tau0 b.wage_ok (hB.K_pos n)]
    exact (CompleteLoopHoursLasts.low_reg b.hreg b.wage_ok).D_pos (hB.K_pos n)
  refine ⟨c, z, a, bill_loop_of b (lab_follows hP) hx0 hok hv1 fun n => ?_,
    jump_book hx0 hp.stock hp.shocks, hpay, h4, ⟨m0, M, h1, hB.capital⟩, ⟨ch, hB.compute⟩⟩
  exact node_at b rfl rfl hv1.toAllocI (hok.lam_nonneg n) (hok.lam_le n) (hB.K_pos n)
    (lt_min (hB.C_pos n) (hD0 n)) (min_le_left _ _) (fun τ _ _ => ⟨rfl, rfl⟩) (min_le_right _ _)

/-- **Every household's worth under a package is a finite number (PROVED).** -/
theorem package_worth (hp : PackageOK E x dc bc lbar H g x0 u N p)
    (hj : ∀ j, 0 < E.e j ∨ E.P.β j * (1 - E.P.δ) ^ (1 - E.σ j) < 1) (hu : 0 ≤ u)
    (hx0 : InstitutionalViability x0) (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (h : PackageOutcome E x dc bc lbar H g x0 P u p c z a) :
    ∃ v : I → ℝ, ∀ j, Tendsto (packValue E x dc bc lbar H g x0 P u p c z a j) atTop (𝓝 (v j)) := by
  have b := hp.core
  have HR := b.hreg
  set W := packW E x dc bc lbar H g x0 P u p with hW
  have hok : InfOK W lbar (N + 1) := bothInf_ok hu hx0 hp.stock hp.shocks hP hP1 hp.levy
  have hv : VoteEqI (packF E lbar p) (omE E) W c z a := h.loop.votes
  have hn : ∀ n, NodeAt (packF E lbar p) E (usedN E ((1 - p.tlo) * lbar) (W.full c) z n)
      (W.full c) z a n := fun n => h.loop.node n
  obtain ⟨m0, M, hm, hK⟩ := h.capital
  obtain ⟨ch, hC⟩ := h.compute
  have hτ1 : (1 - p.tlo) * lbar < 1 - E.P.α - E.P.γ := b.wage_ok
  have hτ : ∀ n, 0 ≤ tauN (W.full c) z n ∧ tauN (W.full c) z n ≤ (1 - p.tlo) * lbar := fun n =>
    levy_between b (hok.lam_nonneg n) (hok.lam_le n) (hv.split_mem n)
  -- one floor under output
  set m1 := min m0 E.P.K0 with hm1
  set M1 := max M E.P.K0 with hM1
  have hm1p : 0 < m1 := lt_min hm HR.reg.K0_pos
  have hKb : ∀ n, kN (W.full c) plain z n ∈ Set.Icc m1 M1 := fun n => by
    unfold kN
    rcases (W.full c).tr.par n with _ | i
    · exact ⟨min_le_right _ _, le_max_right _ _⟩
    · exact ⟨(min_le_left _ _).trans (hK i).1, (hK i).2.trans (le_max_left _ _)⟩
  set c1 := min c (capTot E.P) with hc1
  have hc1p : 0 < c1 := lt_min h.floor (capTot_pos HR.reg)
  have hcap : ∀ n, c1 ≤ cap (W.full c) z n := fun n => by
    unfold cap
    rcases (W.full c).tr.par n with _ | i
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hC i).1
  have hdem : 0 < demS E m1 ((1 - p.tlo) * lbar) := by
    rw [← CompleteLoopHoursLasts.low_D HR b.tau0 b.wage_ok hm1p]
    exact (CompleteLoopHoursLasts.low_reg HR b.wage_ok).D_pos hm1p
  set C1 := min c1 (demS E m1 ((1 - p.tlo) * lbar)) with hC1
  have hC1p : 0 < C1 := lt_min hc1p hdem
  set y0 := YM E m1 C1 ((1 - p.tlo) * lbar) with hy0
  have hy : 0 < y0 ∧ ∀ n, y0 ≤ yT (packF E lbar p) (W.full c) plain z n := by
    have key : ∀ n, 0 < y0 ∧ y0 ≤ yT (packF E lbar p) (W.full c) plain z n := fun n => by
      have h1 : C1 ≤ usedN E ((1 - p.tlo) * lbar) (W.full c) z n :=
        min_le_min (hcap n) (demS_mono HR hm1p (hKb n).1 b.tau0 le_rfl hτ1)
      have h2 := YM_corners HR hm1p hC1p le_rfl hτ1 (hKb n) ⟨h1, le_rfl⟩ (hτ n)
      rw [(hn n).makes]
      exact ⟨h2.1, h2.2.1⟩
    exact ⟨(key ⟨0, Fin.elim0⟩).1, fun n => (key n).2⟩
  have hom : 0 < omE E := one_div_pos.mpr (by linarith [HR.ψ_pos])
  have hwage : ∀ n, omE E * ((Ls E - (1 - p.tlo) * lbar) * y0)
      ≤ wgT (packF E lbar p) (omE E) (W.full c) plain z n := fun n => by
    show _ ≤ omE E * ((Ls E - tauN (W.full c) z n) * yT (packF E lbar p) (W.full c) plain z n)
    refine mul_le_mul_of_nonneg_left (mul_le_mul (by linarith [(hτ n).2]) (hy.2 n) hy.1.le ?_) hom.le
    have : Ls E = 1 - E.P.α - E.P.γ := rfl
    linarith [(hτ n).2]
  have hw0 : 0 < omE E * ((Ls E - (1 - p.tlo) * lbar) * y0) :=
    mul_pos hom (mul_pos (sub_pos.2 hτ1) hy.1)
  have hr : ∀ n, 1 - E.P.δ ≤ rI (packF E lbar p) (omE E) W c z n := fun n => by
    have hK0 := (hn n).room.1
    show _ ≤ capT (packF E lbar p) (W.full c) plain z n / kN (W.full c) plain z n
    rw [le_div_iff₀ hK0]
    have h1 : 0 < E.P.α - z n 2 * W.lam n := by
      have h2 : z n 2 * W.lam n ≤ p.thi * lbar := mul_le_mul (hv.split_mem n).2 (hok.lam_le n)
        (hok.lam_nonneg n) (b.tlo_nonneg.trans b.tlo_le)
      linarith [b.cap_ok]
    have h3 := mul_pos h1 (hy.1.trans_le (hy.2 n))
    have h4 := h.paid n
    show _ ≤ (E.P.α - z n 2 * W.lam n) * yT (packF E lbar p) (W.full c) plain z n
      + (rT (packF E lbar p) (W.full c) plain z n - iT (packF E lbar p) (W.full c) plain z n)
      + (1 - E.P.δ) * kN (W.full c) plain z n
    linarith
  have key : ∀ j, ∃ v, Tendsto (packValue E x dc bc lbar H g x0 P u p c z a j) atTop (𝓝 v) :=
    fun j => by
      have hℓ : 0 ≤ ell E j := div_nonneg (eff_nonneg HR j) (Th_pos HR).le
      exact worth_of_best (W := W) (yl := ell E j * (omE E * ((Ls E - (1 - p.tlo) * lbar) * y0)))
        b.voteBase hok (fun hl => mul_pos hl hw0) (mul_nonneg hℓ hw0.le)
        ((hj j).imp_left fun he => div_pos (eff_pos HR he) (Th_pos HR)) hr
        (fun n => mul_le_mul_of_nonneg_left (hwage n) hℓ) (hv.pos j) (hv.best j)
  choose v hv' using key
  exact ⟨v, hv'⟩

/-- **Some package stands (PROVED).** A finite menu of `m` packages within the fixed limits, each with
its own voting rule, range of the split, and reserve. Each has an outcome in which votes
move hours. Pick any outcome for each. Every household's worth there is a finite number.
The first constitution `R`, with a quota of at least `1 - 1 / m`, compares them at the first
shares. Then some package is beaten by no other. -/
theorem package_stands {M : Type*} [Fintype M] [Nonempty M] [DecidableEq St] [Nonempty St]
    [Nonempty I] {p : M → Package I} (hp : ∀ m, PackageOK E x dc bc lbar H g x0 u N (p m))
    (hj : ∀ j, 0 < E.e j ∨ E.P.β j * (1 - E.P.δ) ^ (1 - E.σ j) < 1) (hu : 0 ≤ u)
    (hx0 : InstitutionalViability x0) (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    {R : VotingRule I} (hR : 1 - 1 / (Fintype.card M : ℝ) ≤ R.quota) :
    (∀ m, ∃ c z a, PackageOutcome E x dc bc lbar H g x0 P u (p m) c z a) ∧
    ∀ (c : M → ℝ) (z : M → Plan (IHist St)) (a : M → I → IHist St → ℝ),
      (∀ m, PackageOutcome E x dc bc lbar H g x0 P u (p m) (c m) (z m) (a m)) →
      ∃ v : M → I → ℝ, (∀ m j, Tendsto (packValue E x dc bc lbar H g x0 P u (p m) (c m) (z m) (a m) j)
          atTop (𝓝 (v m j))) ∧
        ∃ m, ∀ m', ¬ BeatsBy R x v m' m := by
  refine ⟨fun m => package_outcome (hp m) hj hu hx0 hP hP1, fun c z a ho => ?_⟩
  choose v hv using fun m => package_worth (hp m) hj hu hx0 hP hP1 (ho m)
  obtain ⟨m0⟩ := ‹Nonempty M›
  have : Nonempty M := ⟨m0⟩
  exact ⟨v, hv, some_stands (hp m0).core.x0_nonneg (R := fun _ => R) (fun _ _ => rfl)
    (fun _ => hR) v⟩

/-! ## Witness at yearly numbers -/

section Witness

/-- Votes by claims with a reserve of 100 units, votes by claims with a reserve of 300, and
one household, one vote, with a reserve of 100. The whole split is on the ballot. -/
noncomputable def threePackages : Fin 3 → Package (Fin 2) :=
  ![⟨VotingRulesOnMenu.majorityRule, 0, 1, 100⟩, ⟨VotingRulesOnMenu.majorityRule, 0, 1, 300⟩,
    ⟨headRule, 0, 1, 100⟩]

theorem packages_ok {dc : ℝ} (h0 : 0 ≤ dc) (h1 : dc < 1) (m : Fin 3) :
    PackageOK yearH ![3 / 4, 1 / 4] dc 100 (1 / 50) (upTo 2 four) fourG
      canonicalInstitutionalState (1 / 100000) 2 (threePackages m) := by
  have hb := canonical_tight.1
  have hA := canonical_tight.2
  have hS : ∀ R, 100 ≤ R → Lasting (upTo 2 four) fourG R 2 := fun R hR =>
    { four_lasting 2 with small := fun q => ((four_lasting 2).small q).trans hR }
  fin_cases m
  · exact ⟨yearS_core h0 h1, hS 100 le_rfl, hb.trans (Nat.le_add_right _ _), by
      rw [hA]; norm_num [threePackages]⟩
  · exact ⟨yearS_core h0 h1, hS 300 (by norm_num), hb.trans (Nat.le_add_right _ _), by
      rw [hA]; norm_num [threePackages]⟩
  · exact ⟨{ yearS_core h0 h1 with
      quota := by show (1 : ℝ) / 2 ≤ 2 / 3; norm_num
      weights_cont := fun _ => continuous_const }, hS 100 le_rfl, hb.trans (Nat.le_add_right _ _), by
      rw [hA]; norm_num [threePackages]⟩

/-- **Witness (PROVED).** Yearly numbers. After every history a cut, a jump that passes and a jump
that lasts have chance `1/8` each, and two jumps last. The levy is at most 1.1% of output.
Each of the three packages has an outcome in which votes move hours. Whatever outcome is
picked for each, worths are finite numbers, and one package is beaten by no other when
each household has one vote and more than two thirds carry. -/
theorem package_witness {dc : ℝ} (h0 : 0 ≤ dc) (h1 : dc < 1) :
    (∀ m, ∃ c z a, PackageOutcome yearH ![3 / 4, 1 / 4] dc 100 (1 / 50) (upTo 2 four) fourG
      canonicalInstitutionalState fourP (1 / 100000) (threePackages m) c z a) ∧
    ∀ (c : Fin 3 → ℝ) (z : Fin 3 → Plan (IHist (Fin 4))) (a : Fin 3 → Fin 2 → IHist (Fin 4) → ℝ),
      (∀ m, PackageOutcome yearH ![3 / 4, 1 / 4] dc 100 (1 / 50) (upTo 2 four) fourG
        canonicalInstitutionalState fourP (1 / 100000) (threePackages m) (c m) (z m) (a m)) →
      ∃ v : Fin 3 → Fin 2 → ℝ, (∀ m j, Tendsto (packValue yearH ![3 / 4, 1 / 4] dc 100 (1 / 50)
          (upTo 2 four) fourG canonicalInstitutionalState fourP (1 / 100000) (threePackages m)
          (c m) (z m) (a m) j) atTop (𝓝 (v m j))) ∧
        ∃ m, ∀ m', ¬ BeatsBy headRule ![3 / 4, 1 / 4] v m' m :=
  package_stands (packages_ok h0 h1) (fun j => Or.inl (by fin_cases j <;> norm_num [yearH]))
    (by norm_num) canonical_institutional_viability fourP_law.1 fourP_law.2 (R := headRule)
    (by norm_num [headRule])

end Witness

end CompleteLoopConstitutionHours

#print axioms CompleteLoopConstitutionHours.package_outcome
#print axioms CompleteLoopConstitutionHours.package_worth
#print axioms CompleteLoopConstitutionHours.package_stands
#print axioms CompleteLoopConstitutionHours.packages_ok
#print axioms CompleteLoopConstitutionHours.package_witness
