/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopAmendSizeExact
import CompleteLoopHoursVoteLasting

/-!
# The size of the levy on the ballot, where the levy moves hours

`CompleteLoopAmendSizeExact` has a vote on the size of the levy in which voters look at
their dues only. In `CompleteLoopHoursVoteJoin.hours_loop` a levy on wages moves hours,
output and compute rent, so such voters miss something. Here they count it.

**The reading.** At a node, a voter who thinks about another size counts all that the size
does at that node: its own dues, and hours, output and rent at the new levy on wages.
Capital, compute, the split, investment, the gates and all later nodes are taken as
they are. This is how `hours_loop` reads a vote on the split.

## PROVED

- `size_change`: a smaller size raises the income of every household that holds claims,
  whoever bears the levy, and of every household that works when part of the levy falls
  on wages. A larger size raises nobody's income.
- `size_ballot_hours`: so the levy in force at a node stands against a menu of sizes exactly
  when no size on the menu is smaller. It is enough that the holders of claims can carry
  a vote together. Nobody needs labour.
- `size_hours_equilibrium`: from primitives, the loop with no last date in which people vote
  on who pays and on investment, and hours move with each. At each node every smaller size
  beats the levy in force, and no other size does. Those smaller sizes are exactly the ones
  that shut financing after a quiet date. So the tight levy stands only on a ballot that
  leaves them out.
- `size_hours_witness`: yearly numbers. At the first date the sizes that win are those below
  100 units, 1% of output.

## NEGATIVE

- `reserve_cut_NEGATIVE`: voters who look at one node never keep a reserve. Under the rule that
  refills the stock to one administration and a reserve `R > 0`, the size without the reserve
  beats the levy in force at every node. A reserve has to be chosen by voters who compare
  whole economies, as in `CompleteLoopConstitutionHours`, or be a fixed limit.

## Limits

- Labour, the ballot's limits and the voting rule are the same at every node here (`VInf.Plain`).
- Later nodes and the gates are taken as given in this vote. A voter here does not count
  that a smaller size may shut financing.
- Sizes on the menu are at most `lbar` of output.
- The other limits are those of `hours_loop`.
-/

namespace CompleteLoopAmendSizeHours

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk
  CompleteLoopRepairTree CompleteLoopRepairLedger CompleteLoopRepairInfinite
  CompleteLoopRepairReserve CompleteLoopNodeRange CompleteLoopVoteTreeHouse CompleteLoopVoteTree
  CompleteLoopVoteTreeChain CompleteLoopVoteTreeCut CompleteLoopVoteTreeJoin CrraGeneralSigma
open CompleteLoopHours CompleteLoopHoursMarket CompleteLoopHoursTree CompleteLoopHoursVoteTree
  CompleteLoopHoursVoteTight CompleteLoopHoursVoteCut CompleteLoopHoursVoteJoin
  CompleteLoopHoursVoteLasting
open CompleteLoopTreeRangeInfinite (ich ipar_ich crraE crraE_eq)
open CompleteLoopHoursLasts (Ls)
open CompleteLoopHoursScarce (demS)

universe w

/-! ## More income is a gain -/

section Gain

variable {S : Type w} [Fintype S] {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] {W : VInf S I κ J} {c : ℝ}

/-- **More income at one node and no less elsewhere is worth a fixed amount (PROVED)**, at the
same plan and any returns. -/
theorem more_income {r : IHist S → ℝ} {y y' : I → IHist S → ℝ} {j : I} {p : IHist S → ℝ}
    (hσ : 1 < W.σ j) (hβ : 0 < W.P.β j) (hp : ∀ k, 0 < W.pr k)
    (hpos : ∀ k, 0 < cN (W.house c) r y j p k) {n : IHist S} (hle : ∀ k, y j k ≤ y' j k)
    (hlt : y j n < y' j n) : (∀ k, 0 < cN (W.house c) r y' j p k) ∧
      ∃ η > 0, ∀ᶠ N in atTop, valN (atNum (W.house c) r y) 0 j p N + η
        ≤ valN (atNum (W.house c) r y') 0 j p N := by
  classical
  have hab : ∀ k, cN (W.house c) r y' j p k = cN (W.house c) r y j p k + (y' j k - y j k) :=
    fun k => by unfold cN; ring
  have hle' : ∀ k, cN (W.house c) r y j p k ≤ cN (W.house c) r y' j p k := fun k => by
    rw [hab]; linarith [hle k]
  have hpos' : ∀ k, 0 < cN (W.house c) r y' j p k := fun k => (hpos k).trans_le (hle' k)
  have hπ : ∀ k, 0 < (W.house c).π j k := fun k => mul_pos (pow_pos hβ _) (hp k)
  set f : IHist S → ℝ := fun k => (W.house c).π j k * crraE (W.σ j) (cN (W.house c) r y j p k)
  set g : IHist S → ℝ := fun k => (W.house c).π j k * crraE (W.σ j) (cN (W.house c) r y' j p k)
  have hfg : ∀ k, f k ≤ g k := fun k => mul_le_mul_of_nonneg_left (by
    rw [crraE_eq (hpos k), crraE_eq (hpos' k)]
    exact CompleteLoopTreeRange.crra_mono (by linarith) (by linarith) (hpos k) (hle' k)) (hπ k).le
  have hfn : f n < g n := by
    refine mul_lt_mul_of_pos_left ?_ (hπ n)
    rw [crraE_eq (hpos n), crraE_eq (hpos' n)]
    have h1 := Real.rpow_lt_rpow_of_neg (hpos n)
      (show cN (W.house c) r y j p n < cN (W.house c) r y' j p n by rw [hab]; linarith)
      (by linarith : 1 - W.σ j < 0)
    exact div_lt_div_of_neg_of_lt (by linarith) (sub_lt_sub_right h1 1)
  refine ⟨hpos', g n - f n, sub_pos.2 hfn, ?_⟩
  filter_upwards [eventually_gt_atTop n.1] with N hN
  have h1 : dsum N (fun k => if k = n then g n - f n else 0) = g n - f n := by
    rw [dsum_one hN _ fun m hm => ite_eq_right hm, ite_eq_left rfl]
  have h2 : dsum N (fun k => f k + if k = n then g n - f n else 0) ≤ dsum N g :=
    dsum_mono' (fun k => by
      split_ifs with hk
      · rw [hk]; linarith
      · rw [add_zero]; exact hfg k) N
  have h3 : dsum N (fun k => f k + if k = n then g n - f n else 0)
      = dsum N f + dsum N fun k => if k = n then g n - f n else 0 := by
    unfold dsum
    rw [← sum_add_distrib]
    exact sum_congr rfl fun t _ => sum_add_distrib
  rw [h3, h1] at h2
  exact h2

end Gain

/-! ## Incomes under another size -/

section Size

variable {S : Type w} [Fintype S] {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] [DecidableEq J]

/-- Household `j`'s income at node `n`, from claims brought in and from work net of its
cost, if the size of the levy there were `l`. Output, hours and rent follow the size. -/
noncomputable def incL (F : Tech) (om : ℝ) (V : VTree (IHist S) I κ J) (z : Plan (IHist S))
    (a : I → IHist S → ℝ) (j : I) (n : IHist S) (l : ℝ) : ℝ :=
  xN V plain z a n j * ((V.prod.α - z n 2 * l) * F.Y ((1 - z n 2) * l) (cap V z n) (kN V plain z n)
      + F.rn ((1 - z n 2) * l) (cap V z n) (kN V plain z n))
    + V.lab j n * (om * ((V.prod.ω - (1 - z n 2) * l)
      * F.Y ((1 - z n 2) * l) (cap V z n) (kN V plain z n)))

open Classical in
/-- **Incomes when the size of the levy at node `n` becomes `l`**, with hours, output and rent
counted. -/
noncomputable def ySizeT (F : Tech) (om : ℝ) (V : VTree (IHist S) I κ J) (z : Plan (IHist S))
    (a : I → IHist S → ℝ) (n : IHist S) (l : ℝ) (j : I) (k : IHist S) : ℝ :=
  (numsT F om V plain z).2 j k
    + if k = n then incL F om V z a j n l - incL F om V z a j n (V.lam n) else 0

/-- **What the technology does at a node when the levy on wages changes**: output is that of
the labour market that clears with compute `C` in use, and so is the rent. -/
def ReadsMarket (E : HEcon I κ J) (F : Tech) (V : VTree (IHist S) I κ J) (z : Plan (IHist S))
    (n : IHist S) (C τb : ℝ) : Prop :=
  0 < C ∧ ∀ τ, 0 ≤ τ → τ ≤ τb →
    F.Y τ (cap V z n) (kN V plain z n) = YM E (kN V plain z n) C τ ∧
    F.rn τ (cap V z n) (kN V plain z n) = rentM E (kN V plain z n) C τ

variable {E : HEcon I κ J} {W : VInf S I κ J} {x0 : I → ℝ} {dc bc tlo thi lbar c : ℝ}
  {r : VotingRulesOnMenu.VotingRule I} {z : Plan (IHist S)} {a : I → IHist S → ℝ} {F : Tech}

omit [Fintype S] in
/-- **What another size does to incomes at the node (PROVED).** Take `l ≤ l'`, both at most
`lbar`. Nobody with claims and labour from zero up has less income at `l`. If `l < l'`,
everybody with claims has more, and so has everybody who can work when part of the levy
falls on wages. -/
theorem size_change [W.Plain] (b : SplitCore E x0 dc bc tlo thi r lbar)
    (hW : W.toVData = splitD E x0 dc bc tlo thi r lbar) {n : IHist S} {C : ℝ}
    (hK : 0 < kN (W.full c) plain z n)
    (hF : ReadsMarket E F (W.full c) z n C ((1 - tlo) * lbar)) (hz : z n 2 ∈ Set.Icc tlo thi)
    {j : I} (hx : 0 ≤ xN (W.full c) plain z a n j) {l l' : ℝ} (h0 : 0 ≤ l) (hl : l ≤ l')
    (hl' : l' ≤ lbar) :
    incL F (omE E) (W.full c) z a j n l' ≤ incL F (omE E) (W.full c) z a j n l ∧
      (l < l' → 0 < xN (W.full c) plain z a n j ∨ (0 < E.e j ∧ z n 2 < 1) →
        incL F (omE E) (W.full c) z a j n l' < incL F (omE E) (W.full c) z a j n l) := by
  obtain ⟨D', lam, kap, pr, rfl⟩ := VInf.Plain.out W
  obtain rfl : D' = _ := hW
  set W : VInf S I κ J :=
    { splitD E x0 dc bc tlo thi r lbar with lam := lam, kap := kap, pr := pr } with hWd
  have H := b.hreg
  obtain ⟨hC, hF⟩ := hF
  set K := kN (W.full c) plain z n with hKd
  set s := z n 2 with hs
  have hs0 : 0 ≤ s := b.tlo_nonneg.trans hz.1
  have hs1 : s ≤ 1 := hz.2.trans b.thi_le_one
  have h0' : 0 ≤ l' := h0.trans hl
  obtain ⟨t0, t1⟩ := levy_between b h0 (hl.trans hl') hz
  obtain ⟨t0', t1'⟩ := levy_between b h0' hl' hz
  have hτ : (1 - s) * l ≤ (1 - s) * l' := mul_le_mul_of_nonneg_left hl (by linarith)
  have hwb : (1 - tlo) * lbar < 1 - E.P.α - E.P.γ := b.wage_ok
  have hY' : 0 < YM E K C ((1 - s) * l') := YM_pos H hK hC t0' (t1'.trans_lt hwb)
  have hYle : YM E K C ((1 - s) * l') ≤ YM E K C ((1 - s) * l) :=
    YM_anti_levy H hK hC t0 hτ (t1'.trans_lt hwb)
  have hRle : rentM E K C ((1 - s) * l') ≤ rentM E K C ((1 - s) * l) := by
    rcases hτ.eq_or_lt with he | hlt
    · rw [he]
    · exact (levy_moves_hours H hK hC t0 hlt (t1'.trans_lt hwb)).2.2.2
  have hcap : 0 < E.P.α - s * l := by
    have : s * l ≤ thi * lbar := mul_le_mul hz.2 (hl.trans hl') h0 (hs0.trans hz.2)
    linarith [b.cap_ok]
  have hwg : 0 < Ls E - (1 - s) * l := by
    show 0 < 1 - E.P.α - E.P.γ - _; linarith
  have hom : 0 < omE E := one_div_pos.mpr (by linarith [H.ψ_pos])
  have hℓ : 0 ≤ ell E j := div_nonneg (eff_nonneg H j) (Th_pos H).le
  have hsl : s * l ≤ s * l' := mul_le_mul_of_nonneg_left hl hs0
  -- claims' part and labour's part
  have hA : (E.P.α - s * l') * YM E K C ((1 - s) * l') + rentM E K C ((1 - s) * l')
      ≤ (E.P.α - s * l) * YM E K C ((1 - s) * l) + rentM E K C ((1 - s) * l) := by
    nlinarith [mul_le_mul_of_nonneg_right hsl hY'.le, mul_le_mul_of_nonneg_left hYle hcap.le]
  have hB : (Ls E - (1 - s) * l') * YM E K C ((1 - s) * l')
      ≤ (Ls E - (1 - s) * l) * YM E K C ((1 - s) * l) := by
    nlinarith [mul_le_mul_of_nonneg_right hτ hY'.le, mul_le_mul_of_nonneg_left hYle hwg.le]
  have e : ∀ t, 0 ≤ (1 - s) * t → (1 - s) * t ≤ (1 - tlo) * lbar →
      incL F (omE E) (W.full c) z a j n t = xN (W.full c) plain z a n j
          * ((E.P.α - s * t) * YM E K C ((1 - s) * t) + rentM E K C ((1 - s) * t))
        + ell E j * (omE E * ((Ls E - (1 - s) * t) * YM E K C ((1 - s) * t))) := fun t h1 h2 => by
    unfold incL
    rw [(hF _ h1 h2).1, (hF _ h1 h2).2]
    rfl
  rw [e l t0 t1, e l' t0' t1']
  have h3 := mul_le_mul_of_nonneg_left hA hx
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB hom.le) hℓ
  refine ⟨add_le_add h3 h4, fun hlt hwho => ?_⟩
  have hstrict : s < 1 → YM E K C ((1 - s) * l') < YM E K C ((1 - s) * l) := fun h1 =>
    (levy_moves_hours H hK hC t0 (mul_lt_mul_of_pos_left hlt (by linarith)) (t1'.trans_lt hwb)).2.1
  rcases hwho with hx' | ⟨he, h1⟩
  · refine add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ?_ hx') h4
    rcases hs1.lt_or_eq with h1 | h1
    · nlinarith [mul_le_mul_of_nonneg_right hsl hY'.le, mul_lt_mul_of_pos_left (hstrict h1) hcap]
    · have h5 : s * l < s * l' := by rw [h1]; linarith
      nlinarith [mul_lt_mul_of_pos_right h5 hY', mul_le_mul_of_nonneg_left hYle hcap.le]
  · refine add_lt_add_of_le_of_lt h3 (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left ?_ hom)
      (div_pos (eff_pos H he) (Th_pos H)))
    nlinarith [mul_le_mul_of_nonneg_right hτ hY'.le, mul_lt_mul_of_pos_left (hstrict h1) hwg]

/-- **The vote on the size, with hours counted, picks the least size on the menu (PROVED).** Plans
are best and claims add up. The households that hold claims can carry a vote together. Then
the levy in force at a node stands against every size on a menu of sizes between zero and
`lbar` exactly when no size on the menu is smaller. -/
theorem size_ballot_hours [W.Plain] {k : ℕ} (b : SplitCore E x0 dc bc tlo thi r lbar)
    (hW : W.toVData = splitD E x0 dc bc tlo thi r lbar) (ho : InfOK W lbar k)
    (hA : AllocI F (omE E) W c z a) {n : IHist S} {C : ℝ} (hK : 0 < kN (W.full c) plain z n)
    (hF : ReadsMarket E F (W.full c) z n C ((1 - tlo) * lbar))
    (hx : ∀ j, 0 ≤ xN (W.full c) plain z a n j)
    (hown : VotingPower.Decisive (W.rule.weights (xN (W.full c) plain z a n)) W.rule.quota
      (univ.filter fun j => 0 < xN (W.full c) plain z a n j))
    {menu : Set ℝ} (hm : ∀ l ∈ menu, 0 ≤ l ∧ l ≤ lbar) :
    (∀ l ∈ menu, ¬ MovesI F (omE E) W c z a n (ySizeT F (omE E) (W.full c) z a n l)) ↔
      ∀ l ∈ menu, W.lam n ≤ l := by
  classical
  obtain ⟨D', lam, kap, pr, rfl⟩ := VInf.Plain.out W
  obtain rfl : D' = _ := hW
  set W : VInf S I κ J :=
    { splitD E x0 dc bc tlo thi r lbar with lam := lam, kap := kap, pr := pr } with hWd
  have hW : W.toVData = splitD E x0 dc bc tlo thi r lbar := rfl
  have hDe : W.P = E.P ∧ W.σ = E.σ := by rw [hW]; exact ⟨rfl, rfl⟩
  have hσ : ∀ j, 1 < W.σ j := fun j => by rw [hDe.2]; exact b.σ_gt_one j
  have hβ : ∀ j, 0 < W.P.β j := fun j => by rw [hDe.1]; exact b.hreg.reg.β_pos j
  have hz : z n 2 ∈ Set.Icc tlo thi := hA.split_mem n
  have hq : 0 ≤ W.rule.quota := by rw [hW]; exact le_trans (by norm_num) b.quota
  have hyn : ∀ (l : ℝ) j, ySizeT F (omE E) (W.full c) z a n l j n = yI F (omE E) W c z j n
      + (incL F (omE E) (W.full c) z a j n l - incL F (omE E) (W.full c) z a j n (W.lam n)) :=
    fun l j => by unfold ySizeT; rw [ite_eq_left rfl]; rfl
  have hyo : ∀ (l : ℝ) j k, k ≠ n → ySizeT F (omE E) (W.full c) z a n l j k
      = yI F (omE E) W c z j k := fun l j k hk => by
    unfold ySizeT; rw [ite_eq_right hk, add_zero]; rfl
  refine forall₂_congr fun l hl => ⟨fun hn => ?_, fun hle => ?_⟩
  · by_contra hlt
    refine hn ⟨_, hown, fun i hi => ?_⟩
    have h1 := (size_change (a := a) b hW hK hF hz (hx i) (hm l hl).1 (not_le.1 hlt).le
      (ho.lam_le n)).2 (not_le.1 hlt) (Or.inl (mem_filter.1 hi).2)
    obtain ⟨h2, η, hη, h3⟩ := more_income (W := W) (c := c) (r := rI F (omE E) W c z)
      (y := yI F (omE E) W c z) (y' := ySizeT F (omE E) (W.full c) z a n l) (hσ i) (hβ i) ho.pr_pos
      (hA.pos i) (n := n) (fun k => by
        by_cases hk : k = n
        · rw [hk, hyn]; linarith
        · rw [hyo l i k hk]) (by rw [hyn]; linarith)
    exact ⟨a i, hA.limits i, fun _ _ => rfl, h2, η, hη, h3.frequently⟩
  · rintro ⟨G, hG, hg⟩
    obtain ⟨i, hi⟩ : G.Nonempty := by
      by_contra he
      rw [not_nonempty_iff_eq_empty] at he
      rw [he] at hG
      have h1 : W.rule.quota * ∑ i, W.rule.weights (xN (W.full c) plain z a n) i < 0 := by
        simpa [VotingPower.Decisive, VotingPower.weight] using hG
      have h2 := mul_nonneg hq (sum_nonneg fun i (_ : i ∈ univ) => W.rule.weights_nonneg _ hx i)
      linarith
    have h1 := (size_change (a := a) b hW hK hF hz (hx i) (ho.lam_nonneg n) hle (hm l hl).2).1
    have h2 := gainI_pos (N0 := n.1 + 1) hA hσ (fun j m => mul_pos (pow_pos (hβ j) _) (ho.pr_pos m))
      ho.open_or (fun m hm' => by
        rw [hyo l i m fun e => by rw [e] at hm'; omega]; exact sub_self _) (hg i hi)
    rw [dsum_one (Nat.lt_succ_self n.1) _ fun m hm' => by
      rw [hyo l i m hm', sub_self, mul_zero], hyn] at h2
    refine absurd h2 (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos ?_ (by linarith)))
    exact mul_nonneg (mul_pos (pow_pos (hβ i) _) (ho.pr_pos n)).le
      (Real.rpow_nonneg (hA.pos i n).le _)

omit [Fintype S] [DecidableEq J] in
/-- With votes by claims, the holders of claims carry a vote together. -/
theorem owners_carry (hr : W.rule = VotingRulesOnMenu.majorityRule) {n : IHist S}
    (hx : ∀ j, 0 ≤ xN (W.full c) plain z a n j) (h1 : ∑ j, xN (W.full c) plain z a n j = 1) :
    VotingPower.Decisive (W.rule.weights (xN (W.full c) plain z a n)) W.rule.quota
      (univ.filter fun j => 0 < xN (W.full c) plain z a n j) := by
  classical
  rw [hr]
  show 1 / 2 * ∑ j, xN (W.full c) plain z a n j
    < ∑ j ∈ univ.filter fun j => 0 < xN (W.full c) plain z a n j, xN (W.full c) plain z a n j
  have h2 : ∑ j ∈ univ.filter fun j => 0 < xN (W.full c) plain z a n j, xN (W.full c) plain z a n j
      = 1 := by
    rw [← h1, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rfl
    · exact le_antisymm (hx j) (not_lt.1 h)
  rw [h1, h2]; norm_num

end Size

/-! ## From primitives -/

section Main

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J]
  {E : HEcon I κ J} {x : I → ℝ} {dc bc tlo thi lbar u c : ℝ} {r : VotingRulesOnMenu.VotingRule I}

/-- What the size vote needs of a node, from the accounts of the node. -/
theorem node_reads {S : Type w} [Fintype S] {W : VInf S I κ J} {z : Plan (IHist S)}
    {a : I → IHist S → ℝ} (b : SplitCore E x dc bc tlo thi r lbar)
    (hW : W.toVData = splitD E x dc bc tlo thi r lbar) {n : IHist S}
    (hn : NodeAt (idleMarket E ((1 - tlo) * lbar)) E (usedN E ((1 - tlo) * lbar) (W.full c) z n)
      (W.full c) z a n)
    (hA : AllocI (idleMarket E ((1 - tlo) * lbar)) (omE E) W c z a) :
    ReadsMarket E (idleMarket E ((1 - tlo) * lbar)) (W.full c) z n
        (usedN E ((1 - tlo) * lbar) (W.full c) z n) ((1 - tlo) * lbar) ∧
      (∀ j, 0 ≤ xN (W.full c) plain z a n j) ∧ ∑ j, xN (W.full c) plain z a n j = 1 := by
  refine ⟨⟨hn.room.2.1, fun τ _ _ => ⟨rfl, rfl⟩⟩, fun j => div_nonneg ?_ hn.room.1.le, ?_⟩
  · unfold ain
    rcases h : (frame (W.full c) fun j => crraUtility ((W.full c).σ j)).tr.par n with _ | m
    · show 0 ≤ W.x0 j * W.P.K0
      rw [hW]; exact mul_nonneg (b.x0_nonneg j) b.hreg.reg.K0_pos.le
    · exact (hA.limits j m).1
  · unfold xN; rw [← sum_div]
    exact (congrArg (· / _) hn.owned).trans (div_self hn.room.1.ne')

/-- **The loop with the size of the levy on the ballot, where each vote moves hours (PROVED).**
From primitives, with no last date and votes by claims. At every node people vote on who
pays, on investment, and on the size of the levy, and count hours, output and rent at
each. The tight levy is in force. A whole number of units within `lbar` beats it exactly
when it is below the repair cost, and then it shuts financing after a quiet date. Owners
who never work may take part. -/
theorem size_hours_equilibrium [Nonempty I]
    (b : SplitCore E x dc bc tlo thi VotingRulesOnMenu.majorityRule lbar)
    (hj : ∀ j, 0 < E.e j ∨ E.P.β j * (1 - E.P.δ) ^ (1 - E.σ j) < 1) (hu : 0 < u) :
    ∃ m0 M c ch, 0 < m0 ∧ m0 ≤ E.P.K0 ∧ E.P.K0 ≤ M ∧ 0 < c ∧
      ∀ (St : Type w) [Fintype St] [DecidableEq St] [Nonempty St] (e : St → Disturbance)
        (x0 : InstitutionalState) (P : List St → St → ℝ),
        InstitutionalViability x0 → x0.budget ≤ adminCost x0 →
        (∀ s, e s ≠ Disturbance.costSurge) → (∀ h s, 0 < P h s) → (∀ h, ∑ s, P h s = 1) →
        2 * adminCost x0 * u ≤ lbar →
        ∃ z a, LoopI (idleMarket E ((1 - tlo) * lbar)) E
            (usedN E ((1 - tlo) * lbar) ((onTree e x0 (tightRule x0) P
              (splitD E x dc bc tlo thi VotingRulesOnMenu.majorityRule lbar) u).full c) z)
            e x0 (tightRule x0) P (splitD E x dc bc tlo thi VotingRulesOnMenu.majorityRule lbar)
            u c z a ∧
          (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, c ≤ z n 1 ∧ z n 1 ≤ ch) ∧
          ∀ (n : IHist St) (g : ℕ), (g : ℝ) * u ≤ lbar →
            (MovesI (idleMarket E ((1 - tlo) * lbar)) (omE E) (onTree e x0 (tightRule x0) P
                (splitD E x dc bc tlo thi VotingRulesOnMenu.majorityRule lbar) u) c z a n
                (ySizeT (idleMarket E ((1 - tlo) * lbar)) (omE E) ((onTree e x0 (tightRule x0) P
                  (splitD E x dc bc tlo thi VotingRulesOnMenu.majorityRule lbar) u).full c) z a n
                  (g * u)) ↔
              g < repairCost (stateAt e x0 (tightRule x0) (ihl n)) Disturbance.none) ∧
            (g < repairCost (stateAt e x0 (tightRule x0) (ihl n)) Disturbance.none →
              ¬ FinancingOpen
                (riskStep x0 (stateAt e x0 (tightRule x0) (ihl n)) g Disturbance.none)) := by
  obtain ⟨m0, M, c, ch, h1, h2, h3, h4, hall⟩ := tight_loop.{w} b hj hu.le
  refine ⟨m0, M, c, ch, h1, h2, h3, h4, fun St _ _ _ e x0 P hx0 hb hs hP hP1 hl => ?_⟩
  obtain ⟨z, a, hL, hK, hC, -, -⟩ := hall St e x0 P hx0 hb hs hP hP1 hl
  refine ⟨z, a, hL, hK, hC, fun n g hg => ⟨?_, fun hlt ho => ?_⟩⟩
  · set D := splitD E x dc bc tlo thi VotingRulesOnMenu.majorityRule lbar with hD
    have hlev : ∀ n : IHist St, (levyAt e x0 (tightRule x0) (ihl n) : ℝ) * u ≤ lbar := fun n => by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hu.le) hl
      have : levyAt e x0 (tightRule x0) (ihl n) ≤ 2 * adminCost x0 := by
        unfold levyAt tightRule raiseRule
        split_ifs <;> omega
      exact_mod_cast this
    have hok : InfOK (onTree e x0 (tightRule x0) P D u) lbar 1 := onTree_ok hu.le hP hP1 hlev
      (raise_row_inf hP hx0 fun h s _ hc => ((tight_stock hx0 hb hs h).2.2.2 s).2 hc)
    obtain ⟨hF, hx, hx1⟩ := node_reads (W := onTree e x0 (tightRule x0) P D u) b rfl (hL.node n)
      hL.votes.toAllocI
    have key := size_ballot_hours (W := onTree e x0 (tightRule x0) P D u) b rfl hok
      hL.votes.toAllocI (hL.node n).room.1 hF hx (owners_carry rfl hx hx1) (menu := {(g : ℝ) * u})
      (fun l hl' => by rw [Set.mem_singleton_iff.1 hl']; exact ⟨by positivity, hg⟩)
    simp only [Set.mem_singleton_iff, forall_eq] at key
    rw [← not_iff_not, key, ← CompleteLoopAmendSize.tight_least hx0 hb hs, not_lt]
    show (levyAt e x0 (tightRule x0) (ihl n) : ℝ) * u ≤ g * u ↔ _
    rw [mul_le_mul_iff_left₀ hu, Nat.cast_le]
  · have := (repair_iff hx0 (stateAt_charter (e := e) (f := tightRule x0) (ihl n)) g
      Disturbance.none).2.1 ho
    omega

/-- **NEGATIVE: voters who look at one node cut the reserve.** Under the rule that refills the stock
to one administration at the cost in force and a reserve of `R > 0`, take any loop, with bills
and jumps of any kind. At every node with claims in capital, the size that leaves the
reserve out beats the levy in force, when votes go by claims. -/
theorem reserve_cut_NEGATIVE {St : Type w} [Fintype St] {L : Type*} {hl : IHist St → List L}
    {e : L → Disturbance} {g : L → ℕ} {x0 : InstitutionalState} {P : List L → L → ℝ} {R k : ℕ}
    {z : Plan (IHist St)} {a : I → IHist St → ℝ}
    (b : SplitCore E x dc bc tlo thi VotingRulesOnMenu.majorityRule lbar) (hu : 0 < u) (hR : 0 < R)
    (hok : InfOK (billInf hl e g x0 (CompleteLoopRepairSurge.refill R) P
      (splitD E x dc bc tlo thi VotingRulesOnMenu.majorityRule lbar) u) lbar k)
    (h : BillLoop (idleMarket E ((1 - tlo) * lbar)) E
      (usedN E ((1 - tlo) * lbar) ((billInf hl e g x0 (CompleteLoopRepairSurge.refill R) P
        (splitD E x dc bc tlo thi VotingRulesOnMenu.majorityRule lbar) u).full c) z)
      hl e g x0 (CompleteLoopRepairSurge.refill R) P
      (splitD E x dc bc tlo thi VotingRulesOnMenu.majorityRule lbar) u c z a)
    (n : IHist St)
    (hst : (billAt e g x0 (CompleteLoopRepairSurge.refill R) (hl n)).budget
      < 2 * adminCost (billAt e g x0 (CompleteLoopRepairSurge.refill R) (hl n)) + R) :
    MovesI (idleMarket E ((1 - tlo) * lbar)) (omE E)
      (billInf hl e g x0 (CompleteLoopRepairSurge.refill R) P
        (splitD E x dc bc tlo thi VotingRulesOnMenu.majorityRule lbar) u) c z a n
      (ySizeT (idleMarket E ((1 - tlo) * lbar)) (omE E)
        ((billInf hl e g x0 (CompleteLoopRepairSurge.refill R) P
          (splitD E x dc bc tlo thi VotingRulesOnMenu.majorityRule lbar) u).full c) z a n
        (((2 * adminCost (billAt e g x0 (CompleteLoopRepairSurge.refill R) (hl n))
          - (billAt e g x0 (CompleteLoopRepairSurge.refill R) (hl n)).budget : ℕ) : ℝ) * u)) := by
  set W := billInf hl e g x0 (CompleteLoopRepairSurge.refill R) P
    (splitD E x dc bc tlo thi VotingRulesOnMenu.majorityRule lbar) u with hW
  have : W.Plain := ⟨rfl, rfl, rfl, rfl, rfl⟩
  set A := adminCost (billAt e g x0 (CompleteLoopRepairSurge.refill R) (hl n)) with hA
  set B := (billAt e g x0 (CompleteLoopRepairSurge.refill R) (hl n)).budget with hB
  have hlam : W.lam n = ((2 * A + R - B : ℕ) : ℝ) * u := rfl
  have hlt : ((2 * A - B : ℕ) : ℝ) * u < W.lam n := by
    rw [hlam]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : 2 * A - B < 2 * A + R - B)) hu
  obtain ⟨hF, hx, hx1⟩ := node_reads (W := W) b rfl (h.node n) h.votes.toAllocI
  have key := size_ballot_hours (W := W) b rfl hok h.votes.toAllocI (h.node n).room.1 hF hx
    (owners_carry rfl hx hx1) (menu := {((2 * A - B : ℕ) : ℝ) * u})
    (fun l hl' => by
      rw [Set.mem_singleton_iff.1 hl']; exact ⟨by positivity, hlt.le.trans (hok.lam_le n)⟩)
  simp only [Set.mem_singleton_iff, forall_eq] at key
  by_contra hno
  exact absurd (key.1 hno) (not_le.2 hlt)

end Main

/-! ## Numbers -/

section Witness

open CompleteLoopTreeRangeWitness (shock cutP)

/-- **Witness (PROVED).** The yearly economy with chosen hours, votes by claims, the tight levy
and a cut with chance `1/4` a year. At the first date the levy is 100 units, 1% of output.
Counting hours, output and rent, the sizes up to 2% of output that beat it are exactly those
below 100 units. -/
theorem size_hours_witness {dc : ℝ} (h0 : 0 ≤ dc) (h1 : dc < 1) :
    ∃ (m0 c : ℝ) (z : Plan (IHist Bool)) (a : Fin 2 → IHist Bool → ℝ) (C : IHist Bool → ℝ),
      0 < m0 ∧ 0 < c ∧
      LoopI (idleMarket yearH ((1 - 0) * (1 / 50))) yearH C shock canonicalInstitutionalState
        (tightRule canonicalInstitutionalState) cutP
        (splitD yearH ![3 / 4, 1 / 4] dc 100 0 1 VotingRulesOnMenu.majorityRule (1 / 50))
        (1 / 10000) c z a ∧ (∀ n, m0 ≤ z n 0) ∧
      ∀ g : ℕ, g ≤ 200 → (MovesI (idleMarket yearH ((1 - 0) * (1 / 50))) (omE yearH) (yearT dc) c z a
        ⟨0, Fin.elim0⟩ (ySizeT (idleMarket yearH ((1 - 0) * (1 / 50))) (omE yearH)
          ((yearT dc).full c) z a ⟨0, Fin.elim0⟩ (g * (1 / 10000))) ↔ g < 100) := by
  obtain ⟨m0, M, c, ch, h2, -, -, h5, hall⟩ :=
    size_hours_equilibrium.{0} (u := 1 / 10000) (yearS_core h0 h1)
      (fun j => Or.inl (by fin_cases j <;> norm_num [yearH])) (by norm_num)
  obtain ⟨z, a, hL, hK, -, hS⟩ := hall Bool shock canonicalInstitutionalState cutP
    canonical_institutional_viability canonical_tight.1 (fun s => by cases s <;> decide)
    (fun _ s => by cases s <;> norm_num [cutP]) (fun _ => by norm_num [cutP])
    (by rw [canonical_tight.2]; norm_num)
  refine ⟨m0, c, z, a, _, h2, h5, hL, fun n => (hK n).1, fun g hg => ?_⟩
  have h6 : (g : ℝ) ≤ 200 := by exact_mod_cast hg
  have h7 : repairCost (stateAt shock canonicalInstitutionalState
      (tightRule canonicalInstitutionalState) (ihl (⟨0, Fin.elim0⟩ : IHist Bool))) Disturbance.none
      = 100 := by
    show repairCost canonicalInstitutionalState Disturbance.none = 100
    decide
  have := (hS ⟨0, Fin.elim0⟩ g (by linarith)).1
  rw [h7] at this
  exact this

end Witness

end CompleteLoopAmendSizeHours

#print axioms CompleteLoopAmendSizeHours.more_income
#print axioms CompleteLoopAmendSizeHours.size_change
#print axioms CompleteLoopAmendSizeHours.size_ballot_hours
#print axioms CompleteLoopAmendSizeHours.owners_carry
#print axioms CompleteLoopAmendSizeHours.node_reads
#print axioms CompleteLoopAmendSizeHours.size_hours_equilibrium
#print axioms CompleteLoopAmendSizeHours.reserve_cut_NEGATIVE
#print axioms CompleteLoopAmendSizeHours.size_hours_witness
