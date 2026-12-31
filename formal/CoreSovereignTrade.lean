/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreMixedRegime
import CoreStartsThatLast
import CoreLaterVotes
import CompleteLoopDebtOverhang

/-!
# Sovereign productive-ownership trade in a mixed-regime world

`CoreMixedRegime` analyses a two-stock partner cutoff and reserve-backed exchange-rate default in isolation from households, capital accumulation, and domestic voting. A real productive-ownership economy must trade and settle alongside outside economies that are **not** ownership economies (foreign-currency creditors, state-capitalist suppliers, and chokepoint-controlling partners) without losing practical viability or domestic constitutional autonomy.

This module couples the domestic infinite-horizon productive-ownership economy (`VInf`), its recursive viability kernel (`CoreStartsThatLast`), and its node-varying constitutional governance (`CoreLaterVotes`) to external non-ownership partner supply, chokepoint cutoffs, and foreign-currency liabilities (`CoreMixedRegime`, `CompleteLoopDebtOverhang`).

## Main results

- `sovereign_indefinite_cutoff_iff`: a domestic start `s` coupled to external cutoff stocks `c` belongs to the domestic recursive viability kernel `Kern` and survives every finite cutoff horizon `T` if and only if domestic viability `CanLast` holds, domestic substitution covers the essential-input floor (`drainH c ≤ 0`), and third-market exports cover fixed foreign debt service plus essential imports (`drainR c ≤ 0`).
- `sovereign_partner_deterrence_iff`: joint domestic kernel membership and existence of a nonnegative price deterring an outside non-ownership partner `π` indefinitely hold if and only if `CanLast` holds and the partner's minimum deterring bill `π.k * π.q + π.alt` fits inside the domestic foreign-exchange surplus `-drainR c`.
- `sovereign_trade_loop`: for any stochastic tree of external partner states (normal trade openings and chokepoint cutoffs), any node-varying domestic charter schedule `rl`, and any revenue-bounded domestic upkeep `lam_dom` plus external trade settlement `lam_ext` (`lam_dom n + lam_ext n ≤ lbar`, with `lam_ext n = 0` at cutoff nodes where the partner supplies nothing and receives nothing):
  1. An infinite-horizon stochastic vote equilibrium `VoteEq` exists with positive capital and compute bands and `NodeLinks` at every node.
  2. `sovereign_goods_account`: at every node, household consumption, carried capital, compute investment, compute operating cost, domestic institutional funding `lam_dom n * Y`, and external partner settlement `lam_ext n * Y` exhaust gross output plus undepreciated capital, paid directly out of household dues (`owes`) with zero missing or unpaid goods.
  3. `sovereign_charter_autonomy`: external trade shocks and partner cutoffs never invert domestic class ownership ordering (`above_stays_withRules`), and never transfer decisive voting weight away from the domestic charter majority under either `majorityRule` or `headsRule`.
- `foreign_currency_debt_overhang_NEGATIVE` and `equity_conversion_restores_sovereignty`: when reserve drawdown depreciates the exchange rate `rate M κ0 (reserveAt c 0)` so that fixed foreign-currency debt obligations `Dx` exceed domestic first-date capacity (`firstGoods`), **no** returns, incomes, and plans clear the domestic economy under full fixed-debt enforcement (`too_much_debt`); converting those liabilities into any domestic ownership-share vector `x` on the same technology and shocks restores an infinite-horizon `VoteEq` equilibrium (`as_ownership`).
- `positive_external_drain_exits_NEGATIVE`: even when a domestic start satisfies `CanLast` internally, any positive essential-input stockpile drain or foreign-currency debt reserve drain breaks joint survival in finite time.
- `sovereign_trade_witness`: concrete yearly three-household economy on an infinite `Bool` tree of normal partner supply and partner cutoffs (`1/2` branch probabilities), paired with `CoreMixedRegime.witnessX`, applying `sovereign_trade_loop`, `sovereign_goods_account`, and `sovereign_charter_autonomy` by name.

## Scope boundaries

- External settlement in `openEconomy` enters as a state-contingent output share `lam_ext n * Y` paid out of domestic household gross incomes; endogenous multi-good terms-of-trade pricing across `G` commodities is treated in the general multi-good theory (`GeneralOpenWorldSovereignty`).
- During a cutoff (`lam_ext n = 0`), domestic production uses the fallback technology in `VData`; endogenous domestic R&D that raises `sbar` over time remains open.
-/

namespace CoreSovereignTrade

open Finset
open OWRV.RecursiveViability
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopTree CompleteLoopTreeInf CompleteLoopNodeRange
  CompleteLoopVoteTreeHouse CompleteLoopVoteTree CompleteLoopVoteTreeChain
  CompleteLoopVoteTreeRange CompleteLoopVoteNode CompleteLoopVoteTreeCut CompleteLoopWitness
  CrraGeneralSigma CoreRuleKeepsItself CoreFirstCharter CoreAboveStays CoreBothKeep CoreLockCost
  CoreLaterVotes CoreStartsThatLast CoreMixedRegime CompleteLoopDebtOverhang
open CompleteLoopTreeRangeInfinite (ich)
open VotingRulesOnMenu (VotingRule majorityRule)

universe u

/-! ## Joint domestic kernel and external cutoff characterization -/

section KernelCoupling

variable {St : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- **Necessary and sufficient conditions for joint domestic kernel viability and indefinite cutoff survival (PROVED).** -/
theorem sovereign_indefinite_cutoff_iff [Fintype St] [Nonempty St] [Nonempty I]
    {D : VData I κ J} {u : ℝ} {L : ℕ} {e : St → Disturbance} {x0 : InstitutionalState}
    (b : VoteBase D (L * u)) (hu : 0 ≤ u) (hx0 : InstitutionalViability x0)
    (s : LoopState I) {c : Cutoff} (hH : 0 ≤ c.H0) (hR : 0 ≤ c.R0) :
    ((∃ m > 0, s ∈ Kern (loopSys D u L e x0 m)) ∧ ∀ T, survives c T) ↔
      CanLast D e x0 L s ∧ drainH c ≤ 0 ∧ drainR c ≤ 0 := by
  rw [CoreStartsThatLast.lasts_iff b hu hx0 s, CoreMixedRegime.indefinite_iff hH hR]

/-- **Necessary and sufficient conditions for domestic kernel viability and indefinite partner deterrence (PROVED).** -/
theorem sovereign_partner_deterrence_iff [Fintype St] [Nonempty St] [Nonempty I]
    {D : VData I κ J} {u : ℝ} {L : ℕ} {e : St → Disturbance} {x0 : InstitutionalState}
    (b : VoteBase D (L * u)) (hu : 0 ≤ u) (hx0 : InstitutionalViability x0)
    (s : LoopState I) {c : Cutoff} {π : Partner}
    (hH : 0 ≤ c.H0) (hR : 0 ≤ c.R0) (hq : 0 < π.q)
    (hk : 0 ≤ π.k) (halt : 0 ≤ π.alt) (hcov : drainH c ≤ π.q) :
    ((∃ m > 0, s ∈ Kern (loopSys D u L e x0 m)) ∧ ∃ p, 0 ≤ p ∧ ExtViable c { π with p := p }) ↔
      CanLast D e x0 L s ∧ π.k * π.q + π.alt + drainR c ≤ 0 := by
  rw [CoreStartsThatLast.lasts_iff b hu hx0 s,
    CoreMixedRegime.deterrence_window_indefinite hH hR hq hk halt hcov]

/-- **Positive external input or debt drain breaks joint survival even when the domestic start is internally viable (NEGATIVE).** -/
theorem positive_external_drain_exits_NEGATIVE [Fintype St] [Nonempty St] [Nonempty I]
    {D : VData I κ J} {u : ℝ} {L : ℕ} {e : St → Disturbance} {x0 : InstitutionalState}
    (b : VoteBase D (L * u)) (hu : 0 ≤ u) (hx0 : InstitutionalViability x0)
    {s : LoopState I} (hdom : CanLast D e x0 L s)
    {c : Cutoff} (hH : 0 ≤ c.H0) (hR : 0 ≤ c.R0) (hdrain : 0 < drainH c ∨ 0 < drainR c) :
    (∃ m > 0, s ∈ Kern (loopSys D u L e x0 m)) ∧ ∃ T, ¬ survives c T := by
  refine ⟨(CoreStartsThatLast.lasts_iff b hu hx0 s).2 hdom, ?_⟩
  by_contra hall
  push Not at hall
  obtain ⟨hdH, hdR⟩ := (CoreMixedRegime.indefinite_iff hH hR).1 hall
  rcases hdrain with h1 | h2 <;> linarith

end KernelCoupling

/-! ## Infinite-horizon `VInf` equilibrium and constitutional autonomy under external partner shocks -/

section OpenLoop

variable {St : Type u} [Fintype St] {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- A domestic `VInf` productive-ownership economy paying domestic institutional upkeep `lam_dom` and state-contingent external trade settlement `lam_ext` (`0` during partner cutoffs), governed by domestic charter schedule `rl`. -/
def openEconomy (W : VInf St I κ J) (lam_dom lam_ext : IHist St → ℝ)
    (rl : IHist St → VotingRule I)
    (hq : ∀ n, 1 / 2 ≤ (rl n).quota)
    (hc : ∀ n j, Continuous fun x => (rl n).weights x j) : VInf St I κ J :=
  withRules { W.toVData with lam := fun n => lam_dom n + lam_ext n, kap := W.kap, pr := W.pr } rl hq hc

theorem openEconomy_ok {W : VInf St I κ J} {lbar0 lbar : ℝ} {k : ℕ}
    (ho : InfOK W lbar0 k)
    {lam_dom lam_ext : IHist St → ℝ}
    (hdom : ∀ n, 0 ≤ lam_dom n) (hext : ∀ n, 0 ≤ lam_ext n)
    (hcap : ∀ n, lam_dom n + lam_ext n ≤ lbar)
    (rl : IHist St → VotingRule I)
    (hq : ∀ n, 1 / 2 ≤ (rl n).quota)
    (hc : ∀ n j, Continuous fun x => (rl n).weights x j) :
    InfOK (openEconomy W lam_dom lam_ext rl hq hc) lbar k :=
  ⟨fun n => add_nonneg (hdom n) (hext n), hcap, ho.open_or, ho.rows, ho.pr_pos, ho.pr_root, ho.pr_sum⟩

omit [Fintype St] in
/-- **Exact open-economy goods and dues accounting (PROVED).**
Every unit of domestic institutional upkeep `lam_dom n * Y` and external trade settlement `lam_ext n * Y` is paid out of household dues, and total uses of output equal gross output plus undepreciated capital. -/
theorem sovereign_goods_account {W : VInf St I κ J} {lam_dom lam_ext : IHist St → ℝ}
    {rl : IHist St → VotingRule I} {hq : ∀ n, 1 / 2 ≤ (rl n).quota}
    {hc : ∀ n j, Continuous fun x => (rl n).weights x j}
    {c : ℝ} {z : Plan (IHist St)} {a : I → IHist St → ℝ} {n : IHist St}
    (hl : NodeLinks ((openEconomy W lam_dom lam_ext rl hq hc).full c) z a n) :
    let V := (openEconomy W lam_dom lam_ext rl hq hc).full c
    ∑ j, owes V z a n j = lam_dom n * yN V plain z n + lam_ext n * yN V plain z n ∧
      ∑ j, eats V z a j n + z n 0 + iN V plain z n
        + lam_dom n * yN V plain z n + lam_ext n * yN V plain z n
        + V.prod.uc * min (V.prod.D (kN V plain z n)) (cap V z n)
      = yN V plain z n + (1 - V.P.δ) * kN V plain z n := by
  intro V
  have hd := hl.dues.2.1
  have hg := hl.goods
  have hlam : V.lam n * yN V plain z n = lam_dom n * yN V plain z n + lam_ext n * yN V plain z n := by
    show (lam_dom n + lam_ext n) * yN V plain z n = _
    ring
  exact ⟨by linarith, by linarith⟩

/-- **Sovereign infinite-horizon productive-ownership equilibrium across external supply and cutoff shocks (PROVED).** -/
theorem sovereign_trade_loop [Nonempty St] [DecidableEq St] [Nonempty I]
    {W : VInf St I κ J} {lbar0 lbar : ℝ} {k : ℕ}
    (b : VoteBase W.toVData lbar) (ho : InfOK W lbar0 k)
    (hj : ∀ j, 0 < W.ℓ j ∨ W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1)
    {lam_dom lam_ext : IHist St → ℝ}
    (hdom : ∀ n, 0 ≤ lam_dom n) (hext : ∀ n, 0 ≤ lam_ext n)
    (hcap : ∀ n, lam_dom n + lam_ext n ≤ lbar)
    (rl : IHist St → VotingRule I)
    (hq : ∀ n, 1 / 2 ≤ (rl n).quota)
    (hc : ∀ n j, Continuous fun x => (rl n).weights x j) :
    ∃ (m0 M c : ℝ) (z : Plan (IHist St)) (a : I → IHist St → ℝ),
      0 < m0 ∧ 0 < c ∧
      (openEconomy W lam_dom lam_ext rl hq hc).VoteEq c z a ∧
      (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
      ∀ n, NodeLinks ((openEconomy W lam_dom lam_ext rl hq hc).full c) z a n := by
  set W' := openEconomy W lam_dom lam_ext rl hq hc
  have ho' : InfOK W' lbar k := openEconomy_ok ho hdom hext hcap rl hq hc
  obtain ⟨m0, M, cT, ch, z, a, h1, h2, hv, h3, h4, hfull, hzB⟩ :=
    vote_equilibrium_no_last_date (W := W') b ho' hj
  exact ⟨m0, M, cT, z, a, h1, h2, hv, h3,
    fun n => (CompleteLoopWitness.links_of_vote (W := W') b ho'.lam_nonneg ho'.lam_le hv h1 h2 h3
      (fun n => (h4 n).1) hfull hzB n).1⟩

/-- **Domestic constitutional autonomy under arbitrary external trade and cutoff histories (PROVED).**
Across every shock history `n` of external supply or cutoff, domestic class ownership ordering holds, and domestic decisive coalitions cannot be captured or overturned. -/
theorem sovereign_charter_autonomy [Nonempty St]
    {W : VInf St I κ J} {lbar0 lbar c : ℝ} {k : ℕ} {G : Finset I}
    {lam_dom lam_ext : IHist St → ℝ}
    {rl : IHist St → VotingRule I}
    {hq : ∀ n, 1 / 2 ≤ (rl n).quota}
    {hc : ∀ n j, Continuous fun x => (rl n).weights x j}
    {z : Plan (IHist St)} {a : I → IHist St → ℝ}
    (b : VoteBase W.toVData lbar) (ho : InfOK W lbar0 k)
    (hdom : ∀ n, 0 ≤ lam_dom n) (hext : ∀ n, 0 ≤ lam_ext n)
    (hcap : ∀ n, lam_dom n + lam_ext n ≤ lbar)
    (hv : (openEconomy W lam_dom lam_ext rl hq hc).VoteEq c z a)
    (hl : ∀ n, NodeLinks ((openEconomy W lam_dom lam_ext rl hq hc).full c) z a n)
    (hC : Classes W.toVData G) (n : IHist St) :
    let V := (openEconomy W lam_dom lam_ext rl hq hc).full c
    ((∀ i ∈ G, W.ℓ i < xN V plain z a n i) ∧ ∀ j ∉ G, xN V plain z a n j < W.ℓ j) ∧
      (1 / 2 ≤ ∑ i ∈ G, W.ℓ i → rl n = majorityRule →
        1 / 2 < ∑ i ∈ G, xN V plain z a n i ∧
        ∀ H : Finset I, Disjoint H G → ¬ VotingPower.Decisive ((rl n).weights (xN V plain z a n)) (rl n).quota H) ∧
      (2 * G.card < Fintype.card I → rl n = headsRule I →
        ∀ H : Finset I, H ⊆ G → ¬ VotingPower.Decisive ((rl n).weights (xN V plain z a n)) (rl n).quota H) := by
  set W0 : VInf St I κ J := { W.toVData with lam := fun m => lam_dom m + lam_ext m, kap := W.kap, pr := W.pr }
  have ho0 : InfOK W0 lbar k := ⟨fun m => add_nonneg (hdom m) (hext m), hcap, ho.open_or, ho.rows, ho.pr_pos, ho.pr_root, ho.pr_sum⟩
  refine ⟨above_stays_withRules (W := W0) b ho0 hv hl hC n, fun hw hmaj => ?_, fun hm hhd => ?_⟩
  · obtain ⟨h1, -, h3⟩ := claims_at_node (W := W0) b ho0 hv hl hC hw hmaj
    exact ⟨h1, h3⟩
  · exact (heads_at_node (W := W0) b ho0 hv hl hC hm hhd).2

/-! ## Foreign-currency fixed debt overhang vs. productive-ownership conversion -/

/-- **Unhedged foreign-currency fixed debt breaks equilibrium when reserve depreciation inflates domestic debt claims above first-date capacity (NEGATIVE).** -/
theorem foreign_currency_debt_overhang_NEGATIVE
    {W : VInf St I κ J} {lbar c_cap : ℝ} {k : ℕ}
    (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    {c : Cutoff} {M κ0 : ℝ} {Dx : I → ℝ}
    (hj : ∀ j, 0 < rate M κ0 (reserveAt c 0) * Dx j → W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1)
    (hbig : firstGoods W.toVData
      < ∑ j ∈ univ.filter (fun j => 0 < rate M κ0 (reserveAt c 0) * Dx j),
          (1 - thrift W.toVData j) * (rate M κ0 (reserveAt c 0) * Dx j)) :
    ¬ ∃ r y s, Clears W c_cap (fun j => rate M κ0 (reserveAt c 0) * Dx j) r y s :=
  too_much_debt b ho hj hbig

/-- **Replacing foreign-currency fixed debt by productive-ownership shares on the same technology and shocks restores infinite-horizon equilibrium (PROVED).** -/
theorem equity_conversion_restores_sovereignty [DecidableEq St] [Nonempty St] [Nonempty I]
    {W : VInf St I κ J} {lbar : ℝ} {k : ℕ}
    (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hj : ∀ j, 0 < W.ℓ j ∨ W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1)
    {x : I → ℝ} (h0 : ∀ j, 0 ≤ x j) (h1 : ∑ j, x j = 1) (ha : ∀ j, 0 < W.ℓ j ∨ 0 < x j) :
    ∃ (m0 M c' : ℝ) (z : Plan (IHist St)) (a : I → IHist St → ℝ),
      0 < m0 ∧ 0 < c' ∧ (shared W x).VoteEq c' z a ∧
      (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
      ∀ n, NodeLinks ((shared W x).full c') z a n :=
  as_ownership b ho hj h0 h1 ha

end OpenLoop

/-! ## Concrete yearly mixed-regime witness -/

section Witness

/-- Most recent external partner realization on an infinite `Bool` tree (`false` = partner supplies, `true` = partner cuts off). -/
def partnerCutoff (n : IHist Bool) : Bool :=
  if h : 0 < n.1 then n.2 ⟨n.1 - 1, Nat.sub_lt h zero_lt_one⟩ else false

/-- Yearly three-household base economy on an infinite `Bool` tree of external supply and cutoff shocks (`1/2` branch probabilities). -/
noncomputable def yearlyWorld (r : VotingRule (Fin 3)) : VInf Bool (Fin 3) (Fin 1) (Fin 1) :=
  { (townW r 1 1).toVData with
    lam := fun _ => 1 / 100
    kap := fun _ => 1
    pr := fun n => (1 / 2 : ℝ) ^ n.1 }

theorem yearlyWorld_ok (r : VotingRule (Fin 3)) : InfOK (yearlyWorld r) (1 / 50) 0 where
  lam_nonneg := fun _ => by show (0 : ℝ) ≤ 1 / 100; norm_num
  lam_le := fun _ => by show (1 / 100 : ℝ) ≤ 1 / 50; norm_num
  open_or := fun _ => Or.inr rfl
  rows := fun n => by rw [row_eq]; simp [yearlyWorld]
  pr_pos := fun n => pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n.1
  pr_root := fun _ => by show (1 / 2 : ℝ) ^ 0 = 1; norm_num
  pr_sum := fun n => by
    rw [Fintype.sum_bool]
    show (1 / 2 : ℝ) ^ (n.1 + 1) + (1 / 2 : ℝ) ^ (n.1 + 1) = (1 / 2 : ℝ) ^ n.1
    rw [pow_succ]
    ring

/-- **Witness: yearly productive-ownership economy trading and surviving stochastic external cutoffs forever while keeping its domestic charter (PROVED).**
Applies `ExtViable` (`witnessX_extViable`), `sovereign_trade_loop`, `sovereign_goods_account`, and `sovereign_charter_autonomy` by name. -/
theorem sovereign_trade_witness :
    ExtViable witnessX partnerW ∧
    let W := yearlyWorld (headsRule (Fin 3))
    let lam_dom : IHist Bool → ℝ := fun _ => 1 / 100
    let lam_ext : IHist Bool → ℝ := fun n => if partnerCutoff n then 0 else 1 / 200
    let rl : IHist Bool → VotingRule (Fin 3) := fun _ => headsRule (Fin 3)
    ∃ (m0 M c : ℝ) (z : Plan (IHist Bool)) (a : Fin 3 → IHist Bool → ℝ),
      0 < m0 ∧ 0 < c ∧
      (openEconomy W lam_dom lam_ext rl (fun _ => le_rfl) (fun _ _ => continuous_const)).VoteEq c z a ∧
      (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
      (∀ n,
        let V := (openEconomy W lam_dom lam_ext rl (fun _ => le_rfl) (fun _ _ => continuous_const)).full c
        ∑ j, owes V z a n j = lam_dom n * yN V plain z n + lam_ext n * yN V plain z n ∧
        ∑ j, eats V z a j n + z n 0 + iN V plain z n
          + lam_dom n * yN V plain z n + lam_ext n * yN V plain z n
          + V.prod.uc * min (V.prod.D (kN V plain z n)) (cap V z n)
        = yN V plain z n + (1 - V.P.δ) * kN V plain z n) ∧
      ∀ n,
        let V := (openEconomy W lam_dom lam_ext rl (fun _ => le_rfl) (fun _ _ => continuous_const)).full c
        ¬ VotingPower.Decisive ((headsRule (Fin 3)).weights (xN V plain z a n)) (headsRule (Fin 3)).quota ({0} : Finset (Fin 3)) := by
  refine ⟨witnessX_extViable, ?_⟩
  set W := yearlyWorld (headsRule (Fin 3))
  set lam_dom : IHist Bool → ℝ := fun _ => 1 / 100
  set lam_ext : IHist Bool → ℝ := fun n => if partnerCutoff n then 0 else 1 / 200
  set rl : IHist Bool → VotingRule (Fin 3) := fun _ => headsRule (Fin 3)
  have hb : VoteBase W.toVData (1 / 50) := townW_base one_pos one_pos le_rfl (fun _ => continuous_const)
  have ho : InfOK W (1 / 50) 0 := yearlyWorld_ok (headsRule (Fin 3))
  have hC : Classes W.toVData ({0} : Finset (Fin 3)) := CoreForesight.small_classes (headsRule (Fin 3)) 1 1 (1 / 100)
  have hdom : ∀ n, 0 ≤ lam_dom n := fun _ => by norm_num [lam_dom]
  have hext : ∀ n, 0 ≤ lam_ext n := fun n => by unfold lam_ext; split_ifs <;> norm_num
  have hcap : ∀ n, lam_dom n + lam_ext n ≤ 1 / 50 := fun n => by
    unfold lam_dom lam_ext; split_ifs <;> norm_num
  obtain ⟨m0, M, c, z, a, hm0, hc0, hv, hband, hl⟩ :=
    sovereign_trade_loop hb ho (fun j => Or.inl (hC.works j)) hdom hext hcap rl
      (fun _ => le_rfl) (fun _ _ => continuous_const)
  refine ⟨m0, M, c, z, a, hm0, hc0, hv, hband, fun n => sovereign_goods_account (hl n), fun n => ?_⟩
  have haut := sovereign_charter_autonomy hb ho hdom hext hcap hv hl hC n
  exact haut.2.2 (by simp) rfl ({0} : Finset (Fin 3)) (Subset.refl _)

end Witness

end CoreSovereignTrade

#print axioms CoreSovereignTrade.sovereign_indefinite_cutoff_iff
#print axioms CoreSovereignTrade.sovereign_partner_deterrence_iff
#print axioms CoreSovereignTrade.positive_external_drain_exits_NEGATIVE
#print axioms CoreSovereignTrade.openEconomy
#print axioms CoreSovereignTrade.openEconomy_ok
#print axioms CoreSovereignTrade.sovereign_goods_account
#print axioms CoreSovereignTrade.sovereign_trade_loop
#print axioms CoreSovereignTrade.sovereign_charter_autonomy
#print axioms CoreSovereignTrade.foreign_currency_debt_overhang_NEGATIVE
#print axioms CoreSovereignTrade.equity_conversion_restores_sovereignty
#print axioms CoreSovereignTrade.partnerCutoff
#print axioms CoreSovereignTrade.yearlyWorld
#print axioms CoreSovereignTrade.yearlyWorld_ok
#print axioms CoreSovereignTrade.sovereign_trade_witness
