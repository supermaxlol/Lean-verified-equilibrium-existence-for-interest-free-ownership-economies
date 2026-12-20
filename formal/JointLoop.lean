import FullCycle
import InstalledCapital

/-! Stage 679: production, financing, protection and governance jointly determine the next state.

Stage 507 (`FullCycle`) runs one full period: managers' effort under the preferred contract, financing at the
stage-490 equilibrium, project-by-project control votes, the claims pool for private losses, the voted income pool,
and saving. But it re-forms the economy each period, and its setup is fixed. Stage 678 carries installed capital but
runs on the bare 491 period. Here they are joined.

State: savings `S h > 0` and installed holdings `H h j ≥ 0`, installed capacity `X = Xc H`.
- The date's whole setup is `P X` (technology, effort costs and contract value, claims and adjudication rules,
  alternative designs, patience): any family of 507 setups indexed by installed capacity.
- The 507 period of `P X` runs: effort, financing, votes, claims pool, income pool.
- Installed units pay their owners the date's net payoff under the VOTED design, `netT`, so the governance vote
  governs installed capacity as well as new issues.
- Next savings: `γ/(1+γ)` of resources after both pools plus installed output (507's log saving rule).
- Next holdings: `H' = (1 − d)(H + u)`, `u` the new units bought in the period's equilibrium.

So the next state (savings and installed holdings, hence next technology and setup) is a function of this period's
productive, financing, protection and governance outcomes; none of those are supplied from outside after the
initial state.

(i)   `jstep_exists`, `jstep_pos`: a next state exists, with positive savings and nonnegative holdings.
(ii)  `jstep_unique`: it is unique (under 507's `hinj` for every setup in the family; votes are 507's undefeated
      choices, `votes_undefeated`).
(iii) `jpath_exists_unique`: exactly one path for every sequence of realised states.
(iv)  `jcapacity_law`: installed capacity follows `X' = (1 − d)(X + new capacity)`.

Not claimed: installed units' output passing through the claims and income pools (here it is paid after them);
the manager's contract value `m` responding to equilibrium prices within the period (given per state; a later
stage); a resale market for installed units; forward-looking saving (676/677; stage 684); failure and wind-down of
installed capacity (681); uniqueness without `hinj`.
Status: PARTIAL. Integrated and compiled in the library. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Set

namespace JointLoop
open OverlapUniqueness OverlapHeteroExistence EndogenousCycle EffortCycle ControlCycle ClaimsCycle
  FullCycle InstalledCapital

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- Output of installed units under the voted designs. -/
def instOut (Q : Setup Sx J Hh) (H : Hh → J → ℝ) (q : J → ℝ) (u : Hh → J → ℝ) (h : Hh) (s : Sx) : ℝ :=
  ∑ j, netT Q q u s j * H h j

/-- One period of the joint loop. -/
def JStep (P : (J → ℝ) → Setup Sx J Hh) (d : J → ℝ) (p : (Hh → ℝ) × (Hh → J → ℝ)) (s : Sx)
    (p' : (Hh → ℝ) × (Hh → J → ℝ)) : Prop :=
  ∃ q u, Eqm (eco (P (Xc p.2))) p.1 q u ∧
    (∀ h, p'.1 h = (P (Xc p.2)).γ h *
      (final (P (Xc p.2)) q u h s + instOut (P (Xc p.2)) p.2 q u h s) / (1 + (P (Xc p.2)).γ h)) ∧
    ∀ h j, p'.2 h j = (1 - d j) * (p.2 h j + u h j)

lemma instOut_nonneg (Q : Setup Sx J Hh) {H : Hh → J → ℝ} (hH : ∀ h j, 0 ≤ H h j) (q : J → ℝ)
    (u : Hh → J → ℝ) (h : Hh) (s : Sx) : 0 ≤ instOut Q H q u h s :=
  Finset.sum_nonneg fun j _ =>
    mul_nonneg (tilt_nonneg (eco Q).hR (altNet_nonneg Q) (votes_mem Q q u) s j) (hH h j)

/-- (i) A next state exists. -/
theorem jstep_exists [Nonempty Hh] (P : (J → ℝ) → Setup Sx J Hh) (d : J → ℝ)
    {p : (Hh → ℝ) × (Hh → J → ℝ)} (hS : ∀ h, 0 < p.1 h) (s : Sx) : ∃ p', JStep P d p s p' := by
  set Q := P (Xc p.2)
  obtain ⟨q, u, e⟩ := sel_exists (eco Q).hθ (eco Q).hc (eco Q).hK hS (eco Q).hπ (eco Q).hπ1
    (eco Q).hR (eco Q).hcov (eco Q).hpay
  exact ⟨(fun h => Q.γ h * (final Q q u h s + instOut Q p.2 q u h s) / (1 + Q.γ h),
    fun h j => (1 - d j) * (p.2 h j + u h j)), q, u, e, fun _ => rfl, fun _ _ => rfl⟩

/-- (i) Savings stay positive and holdings nonnegative. -/
theorem jstep_pos [Nonempty Hh] {P : (J → ℝ) → Setup Sx J Hh} {d : J → ℝ} (hd1 : ∀ j, d j ≤ 1)
    {p p' : (Hh → ℝ) × (Hh → J → ℝ)} {s : Sx} (hH : ∀ h j, 0 ≤ p.2 h j) (hs : JStep P d p s p') :
    (∀ h, 0 < p'.1 h) ∧ ∀ h j, 0 ≤ p'.2 h j := by
  obtain ⟨q, u, e, hn, hm⟩ := hs
  refine ⟨fun h => ?_, fun h j => ?_⟩
  · rw [hn h]
    have hγ := (P (Xc p.2)).hγ h
    exact div_pos (mul_pos hγ (add_pos_of_pos_of_nonneg (final_pos (P := P (Xc p.2)) e h s)
      (instOut_nonneg _ hH q u h s))) (by linarith)
  · rw [hm h j]
    exact mul_nonneg (by linarith [hd1 j]) (add_nonneg (hH h j) ((e.kelly h).nonneg j))

/-- (ii) The next state is unique. -/
theorem jstep_unique {P : (J → ℝ) → Setup Sx J Hh} {d : J → ℝ}
    {p : (Hh → ℝ) × (Hh → J → ℝ)} (hS : ∀ h, 0 < p.1 h) {s : Sx}
    {p1 p2 : (Hh → ℝ) × (Hh → J → ℝ)} (h1 : JStep P d p s p1) (h2 : JStep P d p s p2) :
    p1 = p2 := by
  obtain ⟨q, u, e, hn, hm⟩ := h1
  obtain ⟨q', u', e', hn', hm'⟩ := h2
  set Q := P (Xc p.2) with hQ
  have hu : u = u' := funext fun h =>
    Q.hinj _ _ ((sel_unique (eco Q).hθ hS (eco Q).hπ (eco Q).hπ1 e e').1 h)
  subst hu
  have hsur := VotedCycle.surplus_unique (eco Q) hS e e'
  have hinc : VotedCycle.inc (eco Q) Q.C.z q u = VotedCycle.inc (eco Q) Q.C.z q' u := by
    funext h t; unfold VotedCycle.inc; rw [hsur]
  have halt : alt (eco Q) (altNet Q) Q.C.z q u = alt (eco Q) (altNet Q) Q.C.z q' u := by
    funext j h t; unfold alt; rw [hsur]
  have hcon : control (eco Q) (altNet Q) Q.C.z q u = control (eco Q) (altNet Q) Q.C.z q' u := by
    funext j; unfold ControlCycle.control; rw [hinc, halt]
  have hv : votes Q q u = votes Q q' u := hcon
  have hf : finc Q q u = finc Q q' u := by
    funext h t; unfold finc cinc paidT; rw [hcon, hsur, hv]
  have ha : fallowed Q q u = fallowed Q q' u := by
    funext h t; unfold fallowed netT; rw [hv]
  have hs : fsettled Q q u = fsettled Q q' u := by
    funext h t; unfold fsettled ffund; rw [hf, ha]
  have hfin : final Q q u = final Q q' u := by
    funext h t; unfold final; rw [hs]
  have hins : instOut Q p.2 q u = instOut Q p.2 q' u := by
    funext h t; unfold instOut netT; rw [hv]
  refine Prod.ext (funext fun h => ?_) (funext fun h => funext fun j => ?_)
  · rw [hn h, hn' h, hfin, hins]
  · rw [hm h j, hm' h j]

/-- (iii) Exactly one path for every sequence of states. -/
theorem jpath_exists_unique [Nonempty Hh] {P : (J → ℝ) → Setup Sx J Hh} {d : J → ℝ}
    (hd1 : ∀ j, d j ≤ 1)
    {p0 : (Hh → ℝ) × (Hh → J → ℝ)} (hp0 : (∀ h, 0 < p0.1 h) ∧ ∀ h j, 0 ≤ p0.2 h j)
    (ω : ℕ → Sx) :
    ∃ Pa : ℕ → (Hh → ℝ) × (Hh → J → ℝ), (Pa 0 = p0 ∧ ∀ t, JStep P d (Pa t) (ω t) (Pa (t + 1))) ∧
      (∀ t, (∀ h, 0 < (Pa t).1 h) ∧ ∀ h j, 0 ≤ (Pa t).2 h j) ∧
      ∀ Qa : ℕ → (Hh → ℝ) × (Hh → J → ℝ),
        (Qa 0 = p0 ∧ ∀ t, JStep P d (Qa t) (ω t) (Qa (t + 1))) → Qa = Pa := by
  choose f hf using fun (p : Adm Hh J) (s : Sx) => jstep_exists P d p.2.1 s
  let g : ℕ → Adm Hh J := fun t =>
    Nat.rec ⟨p0, hp0⟩ (fun n p => ⟨f p (ω n), jstep_pos hd1 p.2.2 (hf p (ω n))⟩) t
  have hstep : ∀ t, JStep P d (g t).1 (ω t) (g (t + 1)).1 := fun t => hf (g t) (ω t)
  refine ⟨fun t => (g t).1, ⟨rfl, hstep⟩, fun t => (g t).2, fun Qa hQ => ?_⟩
  funext t
  induction t with
  | zero => exact hQ.1
  | succ n ih =>
      have h1 := hQ.2 n
      rw [ih] at h1
      exact jstep_unique (g n).2.1 h1 (hstep n)

/-- (iv) Installed capacity follows the period's financing. -/
theorem jcapacity_law {P : (J → ℝ) → Setup Sx J Hh} {d : J → ℝ}
    {p p' : (Hh → ℝ) × (Hh → J → ℝ)} {s : Sx} (hs : JStep P d p s p') :
    ∃ q u, Eqm (eco (P (Xc p.2))) p.1 q u ∧
      ∀ j, Xc p'.2 j = (1 - d j) * (Xc p.2 j + ∑ h, u h j) := by
  obtain ⟨q, u, e, _, hm⟩ := hs
  exact ⟨q, u, e, fun j => capacity_law hm j⟩

/-! ## Concrete witness and NEGATIVE for `jpath_exists_unique`

One state, one project, one household (`Fin 1` throughout): the
constant setup family `fun _ => unitSetup` below, built on 678's
`unitEconomy` (effort `κ = 1`, contract value `m = 8`, alternative
payoff `B = 2`, patience `γ = 1`, claims `D = φ = d = ρ = 1`,
`z = 1 / 2`, pool rate `τ = 1 / 10`, as in `setup_exists`),
initial savings and installed holdings both `1`, shock sequence
`fun _ => 0`. The witness takes depreciation `d = fun _ => 1 / 2`.
The NEGATIVE keeps the same setup family, initial state and
shocks, retains `hp0`, but takes `d = fun _ => 2`, dropping the
named hypothesis `hd1 : ∀ j, d j ≤ 1`; the first step then forces
next holdings `(1 - 2) * (1 + u 0 0) ≤ -1`, contradicting
admissibility, so no path as in the conclusion exists. -/

/-- Claims of the unit setup. -/
def unitClaims : Claims (Fin 1) (Fin 1) (Fin 1) where
  D := fun _ _ => 1
  φ := fun _ _ => 1
  z := fun _ _ => 1 / 2
  d := fun _ _ => 1
  ρ := fun _ => 1
  τ := 1 / 10
  hD := fun _ _ => zero_le_one
  hφ := fun _ _ => zero_le_one
  hz := fun _ _ => by norm_num
  hz1 := fun _ _ => by norm_num
  hd := fun _ _ => zero_le_one
  hρ := fun _ => zero_le_one
  hρ1 := by simp [Fin.sum_univ_one]
  hτ0 := by norm_num
  hτ1 := by norm_num

/-- Owners' payoff in the unit setup, as in `setup_exists`. -/
lemma owners_unit (r : Fin 1 → Fin 1 → ℝ) (s j : Fin 1) :
    owners (fun _ => (1 : ℝ)) (fun _ => 8) r s j = 2 * r s j := by
  unfold owners
  rw [EffortContract.pay_half (fun _ => one_pos)]
  norm_num

/-- Net payoff of the unit economy under the unit claims. -/
lemma net_unit :
    net unitClaims (owners (fun _ => (1 : ℝ)) (fun _ => 8) unitEconomy.R) =
      fun _ _ => 1 := by
  funext s j
  change max (owners (fun _ => (1 : ℝ)) (fun _ => 8) unitEconomy.R s j - 1 * 1) 0 = 1
  rw [owners_unit]
  show max (2 * (1 : ℝ) - 1 * 1) 0 = 1
  norm_num

/-- The one-state, one-project, one-household setup used below
and in stage 680. -/
def unitSetup : Setup (Fin 1) (Fin 1) (Fin 1) where
  E := unitEconomy
  κ := fun _ => 1
  m := fun _ => 8
  C := unitClaims
  B := fun _ _ => 2
  γ := fun _ => 1
  hκ := fun _ => one_pos
  hm := fun _ => by norm_num
  hB := fun _ _ => by norm_num
  hγ := fun _ => one_pos
  hcov := fun _ => ⟨0, by rw [net_unit]; exact one_pos⟩
  hpay := fun _ => ⟨0, by rw [net_unit]; exact one_pos⟩
  hnet := fun s j _ => by
    change 0 < max (owners (fun _ => (1 : ℝ)) (fun _ => 8)
      (fun _ _ => (2 : ℝ)) s j - 1 * 1) 0
    rw [owners_unit]
    norm_num
  hinj := fun x y h => by
    funext j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    have h0 := h 0
    rw [net_unit] at h0
    simpa [W, Fin.sum_univ_one] using h0

/-- Non-vacuity witness: `jpath_exists_unique` applied by name to
the unit setup with depreciation `1 / 2`. -/
theorem jpath_exists_unique_witness :
    ∃ Pa : ℕ → (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ),
      (Pa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1) ∧
        ∀ t, JStep (fun _ => unitSetup) (fun _ => 1 / 2) (Pa t) 0 (Pa (t + 1))) ∧
      (∀ t, (∀ h, 0 < (Pa t).1 h) ∧ ∀ h j, 0 ≤ (Pa t).2 h j) ∧
      ∀ Qa : ℕ → (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ),
        (Qa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1) ∧
          ∀ t, JStep (fun _ => unitSetup) (fun _ => 1 / 2) (Qa t) 0 (Qa (t + 1))) →
        Qa = Pa :=
  jpath_exists_unique (P := fun _ => unitSetup) (d := fun _ => 1 / 2)
    (p0 := ((fun _ => (1 : ℝ)), fun _ _ => 1)) (ω := fun _ => 0)
    (fun _ => by norm_num)
    ⟨fun _ => one_pos, fun _ _ => zero_le_one⟩ (fun _ => 0)

/-- NEGATIVE: the same unit setup, initial state and shocks with
depreciation `d = fun _ => 2`. `hp0` is retained, the named
hypothesis `hd1` is dropped, and the conclusion fails: any first
step gives next holdings `(1 - 2) * (1 + u 0 0) ≤ -1`. -/
theorem jpath_exists_unique_hd1_drop_NEGATIVE :
    ((∀ _h : Fin 1, (0 : ℝ) < 1) ∧ ∀ _h _j : Fin 1, (0 : ℝ) ≤ 1) ∧
    ¬ (∀ j : Fin 1, (2 : ℝ) ≤ 1) ∧
    ¬ ∃ Pa : ℕ → (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ),
      (Pa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1) ∧
        ∀ t, JStep (fun _ => unitSetup) (fun _ => 2) (Pa t) 0 (Pa (t + 1))) ∧
      (∀ t, (∀ h, 0 < (Pa t).1 h) ∧ ∀ h j, 0 ≤ (Pa t).2 h j) ∧
      ∀ Qa : ℕ → (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ),
        (Qa 0 = ((fun _ => (1 : ℝ)), fun _ _ => 1) ∧
          ∀ t, JStep (fun _ => unitSetup) (fun _ => 2) (Qa t) 0 (Qa (t + 1))) →
        Qa = Pa := by
  refine ⟨⟨fun _ => one_pos, fun _ _ => zero_le_one⟩,
    fun hd1 => by norm_num [hd1 0], fun hP => ?_⟩
  obtain ⟨Pa, hstep, hadm, _huniq⟩ := hP
  obtain ⟨_q, u, e, _hn, hm⟩ := hstep.2 0
  have hm0 := hm 0 0
  dsimp only at hm0
  have hhold : (Pa 0).2 0 0 = 1 := by rw [hstep.1]
  rw [hhold] at hm0
  have hu : 0 ≤ u 0 0 := (e.kelly 0).nonneg 0
  have hadm1 : 0 ≤ (Pa (0 + 1)).2 0 0 := (hadm (0 + 1)).2 0 0
  linarith

end JointLoop

end

#print axioms JointLoop.jpath_exists_unique
#print axioms JointLoop.jcapacity_law
#print axioms JointLoop.jpath_exists_unique_witness
#print axioms JointLoop.jpath_exists_unique_hd1_drop_NEGATIVE
