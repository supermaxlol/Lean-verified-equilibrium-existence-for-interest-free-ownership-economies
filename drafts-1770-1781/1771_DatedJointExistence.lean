/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ConstrainedShares
import EndogenousFactorPriceClearing
import OwnerSavingPath

/-!
# Dated joint existence on the canonical tuple (Stage 1771)

Separate draft in `drafts-1770-residual-closure/`; not integrated
into the formal library and not published. This stage attacks
residual 1 of `RESIDUAL_FEASIBILITY_AUDIT.md` (dated-share path
identification, class B) at its first half: existence of a dated
path on a canonical joint tuple. Stage 1770
(`CanonicalJointTuple`) is being drafted in parallel, so this file
carries the audit's canonical specification itself, in its own
namespace: `Primitives` contains supplied objects only, and every
outcome coordinate is a field of `JointState` constrained by the
`JointEquilibrium` predicate, never a primitive field. Identification
of this specification with the Stage 1770 module is an integration
step and is not claimed here.

**Results.** `dated_joint_existence_PARTIAL`: from primitives alone
(patience profile, technology, depreciation, issuance and
retained/floor rule parameters, compute technology and capacity,
initial capital and ownership endowment) there exists a dated path
`z : ℕ → JointState` satisfying `JointEquilibrium`, constructed by
iterating the successor map the predicate itself imposes: capital
accumulates at the dated derived saving share `sOf` (the Stage
1117/1177 share form at distribution-weighted aggregate patience),
ownership shares move by the Stage 909 saving step at the derived
fractions `kappa = β`, and every other coordinate (`s`, `kappa`,
`m`, `p`, `w`, `ph`, `retained`, `floor`, `ballot`, `esc`,
`sector`, `Kc`) is read off the state legs at each date. No dated
sequence `s_t` is supplied, and the initial state is the primitive
endowment, not a kernel-selected state. `equilibrium_path_unique`:
any two equilibrium paths for the same primitives agree in every
coordinate at every date, so the constructed path is the path.

**Built on.** Stage 909 `ConstrainedShares.saveStep` (ownership
successor, in the predicate and the construction); Stage 1117
`OwnerSavingPath.constant_share_negative` (NEGATIVE); the dated
share form `sOf` is the Stage 1117 `saving_share` / Stage 1177
`saveShare` expression at aggregate patience, as isolated in
Stage 1670; `JointComputeFactorChoice.unitCost` (slack price leg,
Stage 1320 object). Stage 1708's kernel-selected existence
(Stage 1321 `deterministic_exists`) is deliberately not composed:
its parameter record carries supplied outcome coordinates and its
initial state is kernel-selected, both of which the audit's kill
criterion excludes from closure.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| `Primitives`: patience `β`, technology `A α γ`, depreciation `δ`, issuance rule `lam`, labour endowment `Lbar`, initial `K0 x0`, compute technology `q a`, capacity `cap`, retained/floor rule rates | Supplied; primitives only, no outcome fields |
| Path `z`, dated `s_t = sOf`, `kappa_t = β`, `m_t`, `w_t`, `ph_t`, `retained_t`, `floor_t`, `ballot_t = x_t`, `esc_t`, `sector_t`, `Kc_t`, successor shares and capital | Derived in-proof by construction from primitives |
| Slack price leg `p_t = unitCost q a` | Derived as stated; binding scarcity price is Stage 1773, not claimed here |
| Household Euler/envelope optimality, firm compute demand, governance ballot equilibrium, viability-kernel membership, transversality | Not in this predicate; not claimed |
| Identification with Stage 1770 module, with Stage 1038/1117/1179 paths, with compute-augmented output | Not claimed; Stage 1772 and integration |

**NEGATIVE.** `constant_share_NEGATIVE`: one constant saving share
cannot satisfy the owner saving rule at two dates with different
capital-output ratios (Stage 1117 composed). The dated share in
the headline is therefore necessary, not a modelling taste: any
tuple carrying a constant supplied `s` in place of `sOf` fails
exactly here.

**Non-vacuity.** `witness_concrete`: concrete primitives
(`β = 1/2`, `A = 2`, `α = δ = 1/2`, `K0 = 1`, one agent) admit an
equilibrium path with `(z 0).K = 1` and derived `(z 0).s = 1/8`.

**Status: PARTIAL.** Dated existence and uniqueness are proved for
the canonical predicate as stated, from primitives only, with no
supplied `s_t` sequence and no kernel selection, so the audit's
kill criterion for this stage is not triggered. The hard core that
remains is that this predicate is weaker than the full joint
equilibrium: optimality legs (household Euler/envelope, firm
demand at a binding price), governance equilibrium, viability and
transversality are not yet legs of it, output is the reduced form
`A * K` rather than compute-augmented production, and the
specification still has to be identified with Stage 1770's module
at integration. Quoting this as existence of the full joint fixed
point would overclaim by exactly those legs.

**Not claimed.** Full joint fixed point existence; binding price
in tuple (1773); path identification with 1038/1117/1179 (1772);
stochastic, entry/exit, or scope legs.

**Kill criterion.** If closing the remaining legs requires a new
supplied outcome field in `Primitives`, or existence only from a
kernel-selected initial state, or a supplied dated `s_t` sequence,
this stage stays PARTIAL and the residual is restated, not closed.
-/

namespace DatedJointExistence

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]
  [Nonempty I]

/-- Supplied primitives only: patience, technology, depreciation,
institutional rule parameters, endowments, compute technology and
capacity. No outcome coordinate (`s`, `kappa`, `m`, `p`, `w`, `ph`,
successor shares, ballot, retained, floor, ESC balances, sector
allocations) is a field of this record. -/
structure Primitives (I κ J : Type*) where
  β : I → ℝ
  A : ℝ
  α : ℝ
  γ : ℝ
  δ : ℝ
  lam : ℝ
  Lbar : ℝ
  K0 : ℝ
  x0 : I → ℝ
  q : κ → ℝ
  a : κ → ℝ
  cap : J → ℝ
  retainedRate : ℝ
  floorRate : ℝ

/-- Canonical dated joint state. Every outcome is a coordinate
here, constrained by `JointEquilibrium`, never supplied through
`Primitives`. -/
structure JointState (I κ J : Type*) where
  K : ℝ
  Kc : ℝ
  x : I → ℝ
  s : ℝ
  kappa : I → ℝ
  m : I → ℝ
  p : κ → ℝ
  w : ℝ
  ph : ℝ
  retained : ℝ
  floor : ℝ
  ballot : I → ℝ
  esc : I → ℝ
  sector : J → ℝ

/-- Distribution-weighted aggregate patience at shares `x`. -/
def aggPatience (par : Primitives I κ J) (x : I → ℝ) : ℝ :=
  ∑ i, x i * par.β i

/-- The dated derived aggregate saving share: the Stage 1117/1177
share form at aggregate patience. A function of the current
distribution and capital, not a supplied constant. -/
noncomputable def sOf (par : Primitives I κ J) (K : ℝ) (x : I → ℝ) : ℝ :=
  par.α * aggPatience par x
    - (1 - aggPatience par x) * (1 - par.δ) * K / (par.A * K)

/-- Dividend pool at capital `K`: the capital share of output,
distributed by ownership shares into the `m` coordinate. -/
def dividendPool (par : Primitives I κ J) (K : ℝ) : ℝ :=
  par.α * (par.A * K)

/-- State legs at one date: every outcome coordinate is pinned by
primitives and the current `(K, x)`; nothing is free. The price
leg is the slack unit-cost pin; the binding price is Stage 1773. -/
def StateLegs (par : Primitives I κ J) (z : JointState I κ J) :
    Prop :=
  0 < z.K ∧
  (∀ i, 0 < z.x i) ∧
  (∑ i, z.x i) = 1 ∧
  z.ballot = z.x ∧
  z.kappa = par.β ∧
  z.s = sOf par z.K z.x ∧
  (∀ i, z.m i = z.x i * dividendPool par z.K) ∧
  z.w = (1 - par.α) * (par.A * z.K) / par.Lbar ∧
  (∀ k, z.p k = JointComputeFactorChoice.unitCost par.q par.a) ∧
  z.ph = dividendPool par z.K ∧
  z.retained = par.retainedRate * dividendPool par z.K ∧
  z.floor = par.floorRate * (par.A * z.K) ∧
  (∀ i, z.esc i = z.x i * z.retained) ∧
  z.Kc = ∑ j, par.cap j ∧
  z.sector = par.cap

/-- Canonical dated joint equilibrium: state legs at every date,
capital accumulation at the dated derived share, ownership
successor by the saving step at the derived fractions, and the
primitive endowment as initial state. -/
def JointEquilibrium (par : Primitives I κ J)
    (z : ℕ → JointState I κ J) : Prop :=
  (∀ t, StateLegs par (z t)) ∧
  (∀ t, (z (t + 1)).K
    = (1 - par.δ) * (z t).K + (z t).s * (par.A * (z t).K)) ∧
  (∀ t, (z (t + 1)).x
    = ConstrainedShares.saveStep (z t).kappa (z t).x) ∧
  (z 0).K = par.K0 ∧
  (z 0).x = par.x0

/-- The state the legs force at `(K, x)`: the construction reads
every coordinate off the legs, so no coordinate is chosen. -/
noncomputable def stateOf (par : Primitives I κ J) (u : ℝ × (I → ℝ)) :
    JointState I κ J where
  K := u.1
  Kc := ∑ j, par.cap j
  x := u.2
  s := sOf par u.1 u.2
  kappa := par.β
  m := fun i => u.2 i * dividendPool par u.1
  p := fun _ => JointComputeFactorChoice.unitCost par.q par.a
  w := (1 - par.α) * (par.A * u.1) / par.Lbar
  ph := dividendPool par u.1
  retained := par.retainedRate * dividendPool par u.1
  floor := par.floorRate * (par.A * u.1)
  ballot := u.2
  esc := fun i =>
    u.2 i * (par.retainedRate * dividendPool par u.1)
  sector := par.cap

/-- Successor `(K, x)` pair imposed by the equilibrium predicate. -/
noncomputable def stepPair (par : Primitives I κ J) (u : ℝ × (I → ℝ)) :
    ℝ × (I → ℝ) :=
  ((1 - par.δ) * u.1 + sOf par u.1 u.2 * (par.A * u.1),
    ConstrainedShares.saveStep par.β u.2)

/-- The constructed dated `(K, x)` path from the endowment. -/
noncomputable def pairPath (par : Primitives I κ J) : ℕ → ℝ × (I → ℝ)
  | 0 => (par.K0, par.x0)
  | t + 1 => stepPair par (pairPath par t)

omit [Fintype κ] [Fintype J] in
theorem aggPatience_pos (par : Primitives I κ J)
    (hβ : ∀ i, 0 < par.β i) {x : I → ℝ} (hx : ∀ i, 0 < x i) :
    0 < aggPatience par x :=
  Finset.sum_pos (fun i _ => mul_pos (hx i) (hβ i))
    Finset.univ_nonempty

omit [Fintype κ] [Fintype J] [Nonempty I] in
/-- Investment at the dated share, expanded: the share form makes
next capital a positive combination of output and surviving
capital, which is what keeps the constructed path positive. -/
theorem sOf_mul_output (par : Primitives I κ J)
    (hA : 0 < par.A) {K : ℝ} (hK : 0 < K) (x : I → ℝ) :
    sOf par K x * (par.A * K)
      = par.α * aggPatience par x * (par.A * K)
        - (1 - aggPatience par x) * (1 - par.δ) * K := by
  unfold sOf
  field_simp

omit [Fintype κ] [Fintype J] in
theorem pairPath_spec (par : Primitives I κ J)
    (hβ : ∀ i, 0 < par.β i) (hA : 0 < par.A) (hα : 0 < par.α)
    (hδ : par.δ ≤ 1) (hK0 : 0 < par.K0)
    (hx0 : ∀ i, 0 < par.x0 i) (hx0sum : (∑ i, par.x0 i) = 1) :
    ∀ t, 0 < (pairPath par t).1
      ∧ (∀ i, 0 < (pairPath par t).2 i)
      ∧ (∑ i, (pairPath par t).2 i) = 1 := by
  intro t
  induction t with
  | zero => exact ⟨hK0, hx0, hx0sum⟩
  | succ t ih =>
    obtain ⟨hK, hx, -⟩ := ih
    have hβbar : 0 < aggPatience par (pairPath par t).2 :=
      aggPatience_pos par hβ hx
    have hden : 0 < ∑ j, par.β j * (pairPath par t).2 j :=
      Finset.sum_pos (fun j _ => mul_pos (hβ j) (hx j))
        Finset.univ_nonempty
    refine ⟨?_, ?_, ?_⟩
    · have hstep : (pairPath par (t + 1)).1
          = par.α * aggPatience par (pairPath par t).2
              * (par.A * (pairPath par t).1)
            + aggPatience par (pairPath par t).2
              * (1 - par.δ) * (pairPath par t).1 := by
        show (stepPair par (pairPath par t)).1 = _
        unfold stepPair
        rw [sOf_mul_output par hA hK]
        ring
      rw [hstep]
      have h1 : 0 < par.α * aggPatience par (pairPath par t).2
          * (par.A * (pairPath par t).1) :=
        mul_pos (mul_pos hα hβbar) (mul_pos hA hK)
      have h2 : 0 ≤ aggPatience par (pairPath par t).2
          * (1 - par.δ) * (pairPath par t).1 :=
        mul_nonneg (mul_nonneg hβbar.le (by linarith)) hK.le
      linarith
    · intro i
      show 0 < ConstrainedShares.saveStep par.β
        (pairPath par t).2 i
      unfold ConstrainedShares.saveStep
      exact div_pos (mul_pos (hβ i) (hx i)) hden
    · show (∑ i, ConstrainedShares.saveStep par.β
        (pairPath par t).2 i) = 1
      unfold ConstrainedShares.saveStep
      rw [← Finset.sum_div]
      exact div_self hden.ne'

/-- **Headline (PARTIAL).** Dated joint equilibrium exists from
primitives only: no supplied `s_t` sequence, no kernel-selected
initial state, every outcome coordinate derived at each date. -/
theorem dated_joint_existence_PARTIAL (par : Primitives I κ J)
    (hβ : ∀ i, 0 < par.β i) (hA : 0 < par.A) (hα : 0 < par.α)
    (hδ : par.δ ≤ 1) (hK0 : 0 < par.K0)
    (hx0 : ∀ i, 0 < par.x0 i) (hx0sum : (∑ i, par.x0 i) = 1) :
    ∃ z : ℕ → JointState I κ J, JointEquilibrium par z ∧
      (∀ t, (z t).s = sOf par (z t).K (z t).x) ∧
      (∀ t, (z t).kappa = par.β) ∧
      (∀ t, (z t).ballot = (z t).x) ∧
      (∀ t i, (z t).m i = (z t).x i * dividendPool par (z t).K) ∧
      (∀ t, 0 < (z t).K) := by
  refine ⟨fun t => stateOf par (pairPath par t), ⟨?_, ?_, ?_, rfl,
    rfl⟩, fun t => rfl, fun t => rfl, fun t => rfl, fun t i => rfl,
    fun t => (pairPath_spec par hβ hA hα hδ hK0 hx0 hx0sum t).1⟩
  · intro t
    obtain ⟨hK, hx, hxsum⟩ :=
      pairPath_spec par hβ hA hα hδ hK0 hx0 hx0sum t
    exact ⟨hK, hx, hxsum, rfl, rfl, rfl, fun i => rfl, rfl,
      fun k => rfl, rfl, rfl, rfl, fun i => rfl, rfl, rfl⟩
  · intro t
    rfl
  · intro t
    rfl

omit [Nonempty I] in
/-- **Uniqueness on the tuple.** Any two equilibrium paths for the
same primitives agree in capital, shares and every derived
coordinate at every date: the legs leave no coordinate free. -/
theorem equilibrium_path_unique (par : Primitives I κ J)
    {z z' : ℕ → JointState I κ J}
    (hz : JointEquilibrium par z) (hz' : JointEquilibrium par z') :
    ∀ t, (z t).K = (z' t).K ∧ (z t).x = (z' t).x
      ∧ (z t).s = (z' t).s ∧ (z t).kappa = (z' t).kappa
      ∧ (z t).m = (z' t).m ∧ (z t).ballot = (z' t).ballot
      ∧ (z t).ph = (z' t).ph ∧ (z t).w = (z' t).w
      ∧ (z t).retained = (z' t).retained
      ∧ (z t).floor = (z' t).floor ∧ (z t).esc = (z' t).esc
      ∧ (z t).p = (z' t).p ∧ (z t).Kc = (z' t).Kc
      ∧ (z t).sector = (z' t).sector := by
  have hKx : ∀ t, (z t).K = (z' t).K ∧ (z t).x = (z' t).x := by
    intro t
    induction t with
    | zero => exact ⟨by rw [hz.2.2.2.1, hz'.2.2.2.1],
        by rw [hz.2.2.2.2, hz'.2.2.2.2]⟩
    | succ t ih =>
      obtain ⟨hK, hx⟩ := ih
      have hs : (z t).s = (z' t).s := by
        rw [(hz.1 t).2.2.2.2.2.1, (hz'.1 t).2.2.2.2.2.1, hK, hx]
      refine ⟨?_, ?_⟩
      · rw [hz.2.1 t, hz'.2.1 t, hK, hs]
      · rw [hz.2.2.1 t, hz'.2.2.1 t,
          (hz.1 t).2.2.2.2.1, (hz'.1 t).2.2.2.2.1, hx]
  intro t
  obtain ⟨hK, hx⟩ := hKx t
  obtain ⟨-, -, -, hbal, hkap, hs, hm, hw, hp, hph, hret, hfloor,
    hesc, hKc, hsec⟩ := hz.1 t
  obtain ⟨-, -, -, hbal', hkap', hs', hm', hw', hp', hph', hret',
    hfloor', hesc', hKc', hsec'⟩ := hz'.1 t
  refine ⟨hK, hx, by rw [hs, hs', hK, hx], by rw [hkap, hkap'],
    ?_, by rw [hbal, hbal', hx], by rw [hph, hph', hK],
    by rw [hw, hw', hK], by rw [hret, hret', hK],
    by rw [hfloor, hfloor', hK], ?_, funext fun k => by
      rw [hp k, hp' k], by rw [hKc, hKc'], by rw [hsec, hsec']⟩
  · funext i
    rw [hm i, hm' i, hx, hK]
  · funext i
    rw [hesc i, hesc' i, hx, hret, hret', hK]

/-- **NEGATIVE.** A constant supplied share cannot be the dated
share: the owner rule at two different capital-output ratios
forces the ratios equal (Stage 1117 composed). -/
theorem constant_share_NEGATIVE
    {α s β δ K1 Y1 r1 K2 Y2 r2 : ℝ} (hβ1 : β < 1) (hδ1 : δ < 1)
    (hY1 : 0 < Y1) (hY2 : 0 < Y2) (h1 : r1 * K1 = α * Y1)
    (h2 : r2 * K2 = α * Y2) (hne : K1 / Y1 ≠ K2 / Y2) :
    ¬ (s * Y1 + (1 - δ) * K1 = β * (1 - δ + r1) * K1 ∧
      s * Y2 + (1 - δ) * K2 = β * (1 - δ + r2) * K2) := by
  rintro ⟨e1, e2⟩
  exact hne (OwnerSavingPath.constant_share_negative hβ1 hδ1 hY1 hY2
    h1 h2 e1 e2)

/-- **Non-vacuity witness.** Concrete primitives admit the path,
with derived initial share `1/8`. -/
theorem witness_concrete :
    ∃ z : ℕ → JointState (Fin 1) (Fin 1) (Fin 1),
      JointEquilibrium
        { β := fun _ => 1 / 2, A := 2, α := 1 / 2, γ := 1 / 2,
          δ := 1 / 2, lam := 1, Lbar := 1, K0 := 1,
          x0 := fun _ => 1, q := fun _ => 1, a := fun _ => 1,
          cap := fun _ => 1 / 4, retainedRate := 1 / 4,
          floorRate := 1 / 8 } z
      ∧ (z 0).K = 1 ∧ (z 0).s = 1 / 8 := by
  obtain ⟨z, hz, hs, -, -, -, -⟩ := dated_joint_existence_PARTIAL
    (I := Fin 1) (κ := Fin 1) (J := Fin 1)
    { β := fun _ => 1 / 2, A := 2, α := 1 / 2, γ := 1 / 2,
      δ := 1 / 2, lam := 1, Lbar := 1, K0 := 1, x0 := fun _ => 1,
      q := fun _ => 1, a := fun _ => 1, cap := fun _ => 1 / 4,
      retainedRate := 1 / 4, floorRate := 1 / 8 }
    (fun _ => by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun _ => by norm_num)
    (by simp)
  refine ⟨z, hz, hz.2.2.2.1, ?_⟩
  rw [hs 0, hz.2.2.2.1, hz.2.2.2.2]
  norm_num [sOf, aggPatience]

end DatedJointExistence

#print axioms DatedJointExistence.dated_joint_existence_PARTIAL
#print axioms DatedJointExistence.equilibrium_path_unique
#print axioms DatedJointExistence.constant_share_NEGATIVE
#print axioms DatedJointExistence.witness_concrete
