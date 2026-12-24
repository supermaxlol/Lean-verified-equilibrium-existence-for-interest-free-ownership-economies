import DisputedFund
import FormedCycle

/-! Stage 793: 790 and 791 in one theorem. The system starts from voluntary formation, and the claims
register runs inside the funded cycle.

**Status: PROVED.**

Date 0 is the accepted formation (399/404) and its seeded fund (791). The claims register starts empty: every
household's claim is `none` with amount 0. From then on each date runs 790's whole-system step: the funded
productive date of 788, with admitted claims supplied by the register, and every claim updated through filing,
attestation, dispute and ruling.

(i)   `empty_ok`: the empty register meets 790's invariant, so the formed start is admissible for the whole system.
(ii)  `formed_dispute`: from a formation equilibrium there is exactly one evidence-gated path of the whole system.
      At every date the state is admissible (savings > 0, capacity ≥ 0, contract values > 0, fund > 0, claims
      invariant). A claim paid at any date was attested and either undisputed or upheld. No filed claim is ever
      overpaid. A rejected claim stays rejected and is never paid.
(iii) `formation_dispute`: the same from primitives only: the cost-demand condition and the loss bound.

Not claimed: that the evidence is true in the world (532); joint simultaneous equilibrium of formation and the
cycle (794). -/
noncomputable section
open scoped BigOperators
open Set Finset
open scoped Classical

namespace FormedDispute
open OverlapUniqueness OverlapHeteroExistence IncomeMultiplier ReserveLoop ReserveMaster ReserveNetMaster
  FundedCycle FundedReturn DisputedFund FormedCycle PrimaryCRRA VoluntaryPrimaryMarket PrimaryCRRAFormation

variable {I S Sx J Ξ : Type*} [Fintype I] [Fintype S] [Fintype Sx] [Fintype J]

/-- The empty claims register. -/
def empty : I → Claim := fun _ => ⟨Cs.none, 0, false⟩

omit [Fintype I] in
/-- (i) The empty register meets the claims invariant. -/
theorem empty_ok (h : I) : COk1 (empty h) :=
  ⟨le_refl 0, fun hne => absurd rfl hne⟩

/-- The formed start of the whole system. -/
def start (Pl : Plan) (E : Economy I S) (a : I → ℝ) (s : S) (L τ0 : ℝ) (X0 m0 : J → ℝ) : CSt I J :=
  (seed Pl E a s L τ0 X0 m0, empty)

omit [Fintype J] in
theorem start_ok [Nonempty I] (Pl : Plan) (E : Economy I S) {q : ℝ} {a : I → ℝ} (he : Equilibrium Pl E q a)
    (s : S) {L : ℝ} (hL : max (L - Pl.buffer) 0 ≤ supply Pl * E.output s) {τ0 : ℝ} (hτ0 : 0 < τ0)
    (hτ1 : τ0 < 1) {X0 m0 : J → ℝ} (hX : ∀ j, 0 ≤ X0 j) (hm : ∀ j, 0 < m0 j) :
    COk (start Pl E a s L τ0 X0 m0) :=
  ⟨seed_ok Pl E he s hL hτ0 hτ1 hX hm, empty_ok⟩

omit [Fintype J] in
/-- (ii) From a formation equilibrium: one gated path of the whole system, with due process at every date. -/
theorem formed_dispute [Nonempty I] {Av : (J → ℝ) → Finset J} (hAv : ∀ X, (Av X).Nonempty)
    (P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) I) {r : Rules Sx J I Ξ} (hr : Ok r)
    {g : FSt I J → Ξ → J → ℝ} (hg : ∀ p ξ j, 0 ≤ g p ξ j) (ev : Ξ → Ev I)
    (Pl : Plan) (E : Economy I S) {q : ℝ} {a : I → ℝ} (he : Equilibrium Pl E q a)
    (s : S) {L : ℝ} (hL : max (L - Pl.buffer) 0 ≤ supply Pl * E.output s) {τ0 : ℝ} (hτ0 : 0 < τ0)
    (hτ1 : τ0 < 1) {X0 m0 : J → ℝ} (hX : ∀ j, 0 ≤ X0 j) (hm : ∀ j, 0 < m0 j)
    (cert : CSt I J → Ξ → Sx → Prop) (ξ : ℕ → Ξ) (σ : ℕ → Sx) :
    (∀ t, COk (GatedPath.gpath (CStep Av P r g ev) cert (start Pl E a s L τ0 X0 m0) ξ σ t)) ∧
    (∀ t, GatedPath.Gated (CStep Av P r g ev) cert
      (GatedPath.gpath (CStep Av P r g ev) cert (start Pl E a s L τ0 X0 m0) ξ σ t) (ξ t) (σ t)
      (GatedPath.gpath (CStep Av P r g ev) cert (start Pl E a s L τ0 X0 m0) ξ σ (t + 1))) ∧
    (∀ Qa : ℕ → CSt I J, Qa 0 = start Pl E a s L τ0 X0 m0 →
      (∀ t, GatedPath.Gated (CStep Av P r g ev) cert (Qa t) (ξ t) (σ t) (Qa (t + 1))) →
      Qa = GatedPath.gpath (CStep Av P r g ev) cert (start Pl E a s L τ0 X0 m0) ξ σ) ∧
    (∀ t (e : Ev I) (h : I),
      0 < paidC r (GatedPath.gpath (CStep Av P r g ev) cert (start Pl E a s L τ0 X0 m0) ξ σ t) e h →
      ((GatedPath.gpath (CStep Av P r g ev) cert (start Pl E a s L τ0 X0 m0) ξ σ t).2 h).att = true ∧
      ((((GatedPath.gpath (CStep Av P r g ev) cert (start Pl E a s L τ0 X0 m0) ξ σ t).2 h).st = Cs.attested ∧
          ¬ e.dispute h) ∨
        ((GatedPath.gpath (CStep Av P r g ev) cert (start Pl E a s L τ0 X0 m0) ξ σ t).2 h).st = Cs.upheld)) ∧
    (∀ t (e : Ev I) (h : I),
      ((GatedPath.gpath (CStep Av P r g ev) cert (start Pl E a s L τ0 X0 m0) ξ σ t).2 h).st ≠ Cs.none →
      paidC r (GatedPath.gpath (CStep Av P r g ev) cert (start Pl E a s L τ0 X0 m0) ξ σ t) e h +
        (upd1 ((GatedPath.gpath (CStep Av P r g ev) cert (start Pl E a s L τ0 X0 m0) ξ σ t).2 h) (e.file h)
          (e.attest h) (e.dispute h) (e.ruling h)
          (paidC r (GatedPath.gpath (CStep Av P r g ev) cert (start Pl E a s L τ0 X0 m0) ξ σ t) e h)).amt
        ≤ ((GatedPath.gpath (CStep Av P r g ev) cert (start Pl E a s L τ0 X0 m0) ξ σ t).2 h).amt) ∧
    ∀ t (h : I),
      ((GatedPath.gpath (CStep Av P r g ev) cert (start Pl E a s L τ0 X0 m0) ξ σ t).2 h).st = Cs.rejected →
      ∀ k (e : Ev I),
        ((GatedPath.gpath (CStep Av P r g ev) cert (start Pl E a s L τ0 X0 m0) ξ σ (t + k)).2 h).st
          = Cs.rejected ∧
        paidC r (GatedPath.gpath (CStep Av P r g ev) cert (start Pl E a s L τ0 X0 m0) ξ σ (t + k)) e h = 0 := by
  have h0 := start_ok Pl E he s hL hτ0 hτ1 hX hm
  obtain ⟨h1, h2, h3⟩ := cpath_exists_unique (ev := ev) hAv P hr hg cert h0 ξ σ
  refine ⟨h1, h2, h3, fun t e h hp => paid_due_process (h1 t) hp,
    fun t e h hne => no_overpay (h1 t) (h1 t).1.2 hr e hne, fun t h hrej k e => ⟨?_, ?_⟩⟩
  · exact rejected_stays hAv P hr hg cert h0 ξ σ hrej k
  · exact rejected_never_paid hAv P hr hg cert h0 ξ σ hrej k e

omit [Fintype J] in
/-- (iii) From primitives: formation exists and starts the whole system on a unique, admissible gated path. -/
theorem formation_dispute [Nonempty I] {Av : (J → ℝ) → Finset J} (hAv : ∀ X, (Av X).Nonempty)
    (P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) I) {r : Rules Sx J I Ξ} (hr : Ok r)
    {g : FSt I J → Ξ → J → ℝ} (hg : ∀ p ξ j, 0 ≤ g p ξ j) (ev : Ξ → Ev I)
    (Pl : Plan) (E : Economy I S) (hc : supply Pl ≤ aggregate E (floorPrice Pl))
    (s : S) {L : ℝ} (hL : max (L - Pl.buffer) 0 ≤ supply Pl * E.output s) {τ0 : ℝ} (hτ0 : 0 < τ0)
    (hτ1 : τ0 < 1) {X0 m0 : J → ℝ} (hX : ∀ j, 0 ≤ X0 j) (hm : ∀ j, 0 < m0 j)
    (cert : CSt I J → Ξ → Sx → Prop) (ξ : ℕ → Ξ) (σ : ℕ → Sx) :
    ∃ q a, Equilibrium Pl E q a ∧
      (∀ t, COk (GatedPath.gpath (CStep Av P r g ev) cert (start Pl E a s L τ0 X0 m0) ξ σ t)) ∧
      ∀ Qa : ℕ → CSt I J, Qa 0 = start Pl E a s L τ0 X0 m0 →
        (∀ t, GatedPath.Gated (CStep Av P r g ev) cert (Qa t) (ξ t) (σ t) (Qa (t + 1))) →
        Qa = GatedPath.gpath (CStep Av P r g ev) cert (start Pl E a s L τ0 X0 m0) ξ σ := by
  obtain ⟨q, a, he⟩ := voluntary_formation_exists Pl E hc
  obtain ⟨h1, -, h3, -⟩ := formed_dispute hAv P hr hg ev Pl E he s hL hτ0 hτ1 hX hm cert ξ σ
  exact ⟨q, a, he, h1, h3⟩

/-! ### Concrete witness and NEGATIVE (backfill) -/

/-- Concrete plan: capacity `10`, physical cost, buffer and outside option each `1`. -/
def witnessPlan793 : Plan :=
  ⟨(10 : ℕ), (1 : ℝ), (1 : ℝ), (1 : ℝ), by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩

/-- Concrete one-buyer, one-state economy with income and output each `1`. -/
def witnessEconomy793 : Economy (Fin 1) (Fin 1) where
  buyers := fun _ : Fin 1 =>
    ⟨(1 : ℝ), (1 : ℝ), fun _ : Fin 1 => (1 : ℝ), fun _ : Fin 1 => (1 : ℝ),
      fun _ : Fin 1 => (1 : ℝ), fun _ : Fin 1 => (1 : ℝ), by norm_num, by norm_num,
      fun _ : Fin 1 => by norm_num, fun _ : Fin 1 => by norm_num,
      fun _ : Fin 1 => by norm_num, fun _ : Fin 1 => by norm_num⟩
  output := fun _ : Fin 1 => (1 : ℝ)
  output_nonneg := fun _ : Fin 1 => by norm_num
  commonOutput := fun (_ : Fin 1) (_ : Fin 1) => rfl

/-- Witness: `empty_ok` and the admissibility component of the headline `formed_dispute` applied
by name to the concrete plan and economy, loss `2`, seed contribution `1 / 2`. The cycle system
(`Av`, `P`, `r`, `g`, `ev`, `cert`, `ξ`, `σ`) and the formation equilibrium are supplied as the
named hypotheses, as in `formed_dispute` itself. -/
theorem witness_793 {Av : (Fin 1 → ℝ) → Finset (Fin 1)}
    (hAv : ∀ X : Fin 1 → ℝ, (Av X).Nonempty)
    (P : ∀ X : Fin 1 → ℝ, Fin 1 → (Fin 1 → ℝ) → RSetup (Fin 1) (Av X) (Fin 1))
    {r : Rules (Fin 1) (Fin 1) (Fin 1) (Fin 1)} (hr : Ok r)
    {g : FSt (Fin 1) (Fin 1) → Fin 1 → Fin 1 → ℝ}
    (hg : ∀ (p : FSt (Fin 1) (Fin 1)) (ξ : Fin 1) (j : Fin 1), 0 ≤ g p ξ j)
    (ev : Fin 1 → Ev (Fin 1)) (q : ℝ) (a : Fin 1 → ℝ)
    (he : Equilibrium witnessPlan793 witnessEconomy793 q a)
    (cert : CSt (Fin 1) (Fin 1) → Fin 1 → Fin 1 → Prop) (ξ : ℕ → Fin 1) (σ : ℕ → Fin 1) :
    COk1 (empty (0 : Fin 1)) ∧
      ∀ t : ℕ, COk (GatedPath.gpath (CStep Av P r g ev) cert
        (start witnessPlan793 witnessEconomy793 a (0 : Fin 1) (2 : ℝ) (1 / 2 : ℝ)
          (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))) ξ σ t) :=
  ⟨empty_ok (0 : Fin 1),
    (formed_dispute hAv P hr hg ev witnessPlan793 witnessEconomy793 he (0 : Fin 1)
      (by norm_num [supply, witnessPlan793, witnessEconomy793]) (by norm_num) (by norm_num)
      (fun _ : Fin 1 => by norm_num) (fun _ : Fin 1 => by norm_num) cert ξ σ).1⟩

/-- NEGATIVE: same plan, economy, equilibrium hypothesis and loss `2`, seed contribution `0`,
dropping `formed_dispute`'s named hypothesis `hτ0 : 0 < τ0`. The buffer is exhausted
(`max (1 - 2) 0 = 0`), so the seeded fund is `0` and the formed start is not admissible. -/
theorem negative_793_drop_seed_contribution_pos (q : ℝ) (a : Fin 1 → ℝ)
    (_he : Equilibrium witnessPlan793 witnessEconomy793 q a) :
    ¬ COk (start witnessPlan793 witnessEconomy793 a (0 : Fin 1) (2 : ℝ) (0 : ℝ)
        (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))) := by
  intro h
  have hfund := h.1.2
  norm_num [start, seed, witnessPlan793] at hfund

#print axioms FormedDispute.witness_793
#print axioms FormedDispute.negative_793_drop_seed_contribution_pos
#print axioms FormedDispute.empty_ok
#print axioms FormedDispute.start_ok
#print axioms FormedDispute.formed_dispute
#print axioms FormedDispute.formation_dispute

end FormedDispute

end
