import EndogenousCycle

/-! Stage 600: joint failure of every risky project inside the recurring cycle, via a storage project.

Stage 491's economy (`EndogenousCycle.Economy`, the base of stages 507–524) assumes `hcov`: in every state some project
pays. It is there because the economy has no cash, so a state where everything fails would leave nothing to consume.
Here the risky projects may all fail together (no `hcov`), and a storage project is added: one unit of it pays one
in every state, at unit cost `cs` and with capacity parameters `θs, Ks > 0` like any other project. Storage pays
no interest: it returns the unit stored, nothing more. Storage is owned, not lent: the holder gets back its own unit,
so it is not a debt.

No riba condition: storage is supplied only at a price above its unit cost (stage 490 `supplyC`), so with `cs ≥ 1`
anyone holding storage paid more than the one unit it returns (`no_excess_storage`). The difference is a safekeeping
fee earned by the provider, never a fixed gain to the holder. With `cs < 1` the price could fall below one, which
would be a fixed, predetermined excess (money for more money): that case is excluded.

(i)   `withStorage`: the risky projects plus storage form a stage-491 economy; its `hcov` holds because storage pays
      in every state, and its `hpay` holds for storage in any state.
(ii)  `joint_failure_allowed`: this holds even when the risky projects all pay zero in some state.
(iii) `storage_path_exists_unique`: from positive savings there is exactly one path of savings, all positive, for every
      sequence of realised states, joint-failure states included (stage 491 `path_exists_unique`).
(v)   `no_excess`, `no_excess_storage`: any project actually held sells above its unit cost; with `cs ≥ 1`, storage
      held sells above one, its payoff in every state, so the holder never receives more than it paid.
(iv)  `storage_floor`: in a joint-failure state every household's income is its holding of storage plus its share of
      the surplus; nothing is created or owed.

Status: PARTIAL. Integrated and compiled in the library. This removes `hcov` from the stage-491 cycle. Carrying storage
through stage 507's claims and effort (`FullCycle.Setup`, whose `hcov` concerns payoffs net of claims) up to stage 524
remains OPEN; it needs storage to carry no claims and no effort, which is a modelling choice, not a new argument. -/
noncomputable section
open scoped BigOperators

namespace StorageCycle
open EndogenousCycle OverlapHeteroExistence

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- The economy with a storage project, indexed by `none`. -/
def withStorage [Nonempty Sx] (θ K c : J → ℝ) (R : Sx → J → ℝ) (π : Hh → Sx → ℝ) (ς β : Hh → ℝ) (τ b : ℝ)
    (θs Ks cs : ℝ) (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j) (hc : ∀ j, 0 ≤ c j) (hR : ∀ s j, 0 ≤ R s j)
    (hpay : ∀ j, ∃ s, 0 < R s j) (hθs : 0 < θs) (hKs : 0 < Ks) (hcs : 0 ≤ cs)
    (hπ : ∀ h s, 0 < π h s) (hπ1 : ∀ h, ∑ s, π h s = 1) (hς : ∀ h, 0 ≤ ς h) (hς1 : ∑ h, ς h = 1)
    (hβ : ∀ h, 0 < β h) (hβb : ∀ h, β h ≤ b) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) : Economy Sx (Option J) Hh where
  θ := fun o => o.elim θs θ
  K := fun o => o.elim Ks K
  c := fun o => o.elim cs c
  R := fun s o => o.elim 1 (R s)
  π := π
  ς := ς
  β := β
  τ := τ
  b := b
  hθ := fun o => by cases o with | none => exact hθs | some j => exact hθ j
  hK := fun o => by cases o with | none => exact hKs | some j => exact hK j
  hc := fun o => by cases o with | none => exact hcs | some j => exact hc j
  hR := fun s o => by cases o with | none => exact zero_le_one | some j => exact hR s j
  hcov := fun _ => ⟨none, one_pos⟩
  hpay := fun o => by
    cases o with
    | none => exact ⟨Classical.arbitrary Sx, one_pos⟩
    | some j => exact hpay j
  hπ := hπ
  hπ1 := hπ1
  hς := hς
  hς1 := hς1
  hβ := hβ
  hβb := hβb
  hτ0 := hτ0
  hτ1 := hτ1

/-- (ii) Storage pays in a state where every risky project fails. -/
theorem joint_failure_allowed [Nonempty Sx] {θ K c : J → ℝ} {R : Sx → J → ℝ} {π : Hh → Sx → ℝ} {ς β : Hh → ℝ}
    {τ b θs Ks cs : ℝ} {hθ hK hc hR hpay hθs hKs hcs hπ hπ1 hς hς1 hβ hβb hτ0 hτ1} {s : Sx}
    (_hfail : ∀ j, R s j = 0) :
    (withStorage θ K c R π ς β τ b θs Ks cs hθ hK hc hR hpay hθs hKs hcs hπ hπ1 hς hς1 hβ hβb hτ0 hτ1).R s none
      = 1 ∧
    ∀ j, (withStorage θ K c R π ς β τ b θs Ks cs hθ hK hc hR hpay hθs hKs hcs hπ hπ1 hς hς1 hβ hβb hτ0 hτ1).R s
      (some j) = 0 :=
  ⟨rfl, fun j => _hfail j⟩

/-- (iii) Exactly one positive savings path, joint-failure states included. -/
theorem storage_path_exists_unique [Nonempty Sx] [Nonempty Hh] {θ K c : J → ℝ} {R : Sx → J → ℝ}
    {π : Hh → Sx → ℝ} {ς β : Hh → ℝ} {τ b θs Ks cs : ℝ} (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j)
    (hc : ∀ j, 0 ≤ c j) (hR : ∀ s j, 0 ≤ R s j) (hpay : ∀ j, ∃ s, 0 < R s j) (hθs : 0 < θs) (hKs : 0 < Ks)
    (hcs : 0 ≤ cs) (hπ : ∀ h s, 0 < π h s) (hπ1 : ∀ h, ∑ s, π h s = 1) (hς : ∀ h, 0 ≤ ς h)
    (hς1 : ∑ h, ς h = 1) (hβ : ∀ h, 0 < β h) (hβb : ∀ h, β h ≤ b) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    {S0 : Hh → ℝ} (hS0 : ∀ h, 0 < S0 h) (ω : ℕ → Sx) :
    let E := withStorage θ K c R π ς β τ b θs Ks cs hθ hK hc hR hpay hθs hKs hcs hπ hπ1 hς hς1 hβ hβb hτ0 hτ1
    ∃ S : ℕ → Hh → ℝ, (S 0 = S0 ∧ ∀ t, Step E (S t) (ω t) (S (t + 1))) ∧
      (∀ t h, 0 < S t h) ∧
      ∀ T : ℕ → Hh → ℝ, (T 0 = S0 ∧ ∀ t, Step E (T t) (ω t) (T (t + 1))) → T = S :=
  path_exists_unique _ hS0 ω

/-- (iv) In a joint-failure state, gross payoff of any holding is its storage holding. -/
theorem storage_floor [Nonempty Sx] {θ K c : J → ℝ} {R : Sx → J → ℝ} {π : Hh → Sx → ℝ} {ς β : Hh → ℝ}
    {τ b θs Ks cs : ℝ} {hθ hK hc hR hpay hθs hKs hcs hπ hπ1 hς hς1 hβ hβb hτ0 hτ1} {s : Sx}
    (hfail : ∀ j, R s j = 0) (x : Option J → ℝ) :
    ∑ o, x o * (withStorage θ K c R π ς β τ b θs Ks cs hθ hK hc hR hpay hθs hKs hcs hπ hπ1 hς hς1 hβ hβb hτ0
      hτ1).R s o = x none := by
  rw [Fintype.sum_option]
  simp [withStorage, hfail]

/-- (v) Any project held in equilibrium sells above its unit cost. -/
theorem no_excess {Jx : Type*} [Fintype Jx] {E : Economy Sx Jx Hh} {S : Hh → ℝ} {q : Jx → ℝ} {u : Hh → Jx → ℝ}
    (e : Eqm E S q u) {j : Jx} (hj : 0 < ∑ h, u h j) : E.c j < q j := by
  rw [e.clears j] at hj
  unfold supplyC at hj
  by_contra hle
  push Not at hle
  rw [max_eq_right (by linarith : q j - E.c j ≤ 0), mul_zero] at hj
  linarith [min_le_left (0 : ℝ) (E.K j)]

/-- (v) With `cs ≥ 1`, storage that is held cost more than the one unit it returns in every state: no fixed excess. -/
theorem no_excess_storage [Nonempty Sx] {θ K c : J → ℝ} {R : Sx → J → ℝ} {π : Hh → Sx → ℝ} {ς β : Hh → ℝ}
    {τ b θs Ks cs : ℝ} {hθ hK hc hR hpay hθs hKs hcs hπ hπ1 hς hς1 hβ hβb hτ0 hτ1}
    (hcs1 : 1 ≤ cs) {S : Hh → ℝ} {q : Option J → ℝ} {u : Hh → Option J → ℝ}
    (e : Eqm (withStorage θ K c R π ς β τ b θs Ks cs hθ hK hc hR hpay hθs hKs hcs hπ hπ1 hς hς1 hβ hβb hτ0 hτ1)
      S q u)
    (hheld : 0 < ∑ h, u h none) (s : Sx) :
    (withStorage θ K c R π ς β τ b θs Ks cs hθ hK hc hR hpay hθs hKs hcs hπ hπ1 hς hς1 hβ hβb hτ0 hτ1).R s none
      < q none := by
  have := no_excess e hheld
  change 1 < q none
  change cs < q none at this
  linarith

/-! ## Concrete witness and NEGATIVE

Two states, one risky project paying `![0, 2]` (joint failure in
state `0`), one household, storage with `θs = Ks = cs = 1`. The
NEGATIVE keeps every parameter but the risky project pays `0` in
both states, dropping the named hypothesis
`hpay : ∀ j, ∃ s, 0 < R s j` of `withStorage`. -/

/-- Non-vacuity witness. Every hypothesis of `withStorage` and of
`storage_path_exists_unique` holds for the concrete model;
`withStorage`, `joint_failure_allowed`, `storage_path_exists_unique`
and `storage_floor` are all applied by name. -/
theorem storage_path_exists_unique_witness :
    ∃ E : Economy (Fin 2) (Option (Fin 1)) (Fin 1),
      (∀ s, E.R s none = 1) ∧
      (∀ s (j : Fin 1), E.R s (some j) = ![(0 : ℝ), 2] s) ∧
      E.R 0 none = 1 ∧ (∀ j : Fin 1, E.R 0 (some j) = 0) ∧
      (∃ S : ℕ → Fin 1 → ℝ,
        (S 0 = (fun _ => 1) ∧ ∀ t, Step E (S t) 0 (S (t + 1))) ∧
        (∀ t h, 0 < S t h) ∧
        ∀ T : ℕ → Fin 1 → ℝ,
          (T 0 = (fun _ => 1) ∧ ∀ t, Step E (T t) 0 (T (t + 1))) → T = S) ∧
      ∀ x : Option (Fin 1) → ℝ, (∑ o, x o * E.R 0 o) = x none := by
  have hθ : ∀ j : Fin 1, (0 : ℝ) < (fun _ => (1 : ℝ)) j := fun j => one_pos
  have hK : ∀ j : Fin 1, (0 : ℝ) < (fun _ => (1 : ℝ)) j := fun j => one_pos
  have hc : ∀ j : Fin 1, (0 : ℝ) ≤ (fun _ => (1 : ℝ)) j :=
    fun j => zero_le_one
  have hR : ∀ (s : Fin 2) (j : Fin 1),
      (0 : ℝ) ≤ ((fun s _ => ![(0 : ℝ), 2] s) : Fin 2 → Fin 1 → ℝ) s j :=
    fun s j => by fin_cases s <;> norm_num
  have hpay : ∀ j : Fin 1,
      ∃ s, (0 : ℝ) < ((fun s _ => ![(0 : ℝ), 2] s) : Fin 2 → Fin 1 → ℝ) s j :=
    fun j => ⟨1, by norm_num⟩
  have hπ : ∀ (h : Fin 1) (s : Fin 2),
      (0 : ℝ) < ((fun _ _ => (1 / 2 : ℝ)) : Fin 1 → Fin 2 → ℝ) h s :=
    fun h s => by norm_num
  have hπ1 : ∀ h : Fin 1,
      (∑ s, ((fun _ _ => (1 / 2 : ℝ)) : Fin 1 → Fin 2 → ℝ) h s) = 1 :=
    fun h => by simp
  have hς : ∀ h : Fin 1, (0 : ℝ) ≤ (fun _ => (1 : ℝ)) h :=
    fun h => zero_le_one
  have hς1 : (∑ h : Fin 1, (fun _ => (1 : ℝ)) h) = 1 := by simp
  have hβ : ∀ h : Fin 1, (0 : ℝ) < (fun _ => (1 / 2 : ℝ)) h :=
    fun h => by norm_num
  have hβb : ∀ h : Fin 1, (fun _ => (1 / 2 : ℝ)) h ≤ 1 :=
    fun h => by norm_num
  refine ⟨withStorage (fun _ => 1) (fun _ => 1) (fun _ => 1)
      ((fun s _ => ![(0 : ℝ), 2] s) : Fin 2 → Fin 1 → ℝ)
      ((fun _ _ => (1 / 2 : ℝ)) : Fin 1 → Fin 2 → ℝ)
      (fun _ => 1) (fun _ => 1 / 2) 0 1 1 1 1
      hθ hK hc hR hpay one_pos one_pos zero_le_one hπ hπ1 hς hς1 hβ hβb
      le_rfl zero_le_one,
    fun s => rfl, fun s j => rfl,
    (joint_failure_allowed (s := (0 : Fin 2))
      (fun j => by norm_num)).1,
    (joint_failure_allowed (s := (0 : Fin 2))
      (fun j => by norm_num)).2,
    storage_path_exists_unique hθ hK hc hR hpay one_pos one_pos zero_le_one
      hπ hπ1 hς hς1 hβ hβb le_rfl zero_le_one
      (S0 := fun _ => 1) (fun h => one_pos) (fun _ => 0),
    fun x => storage_floor (s := (0 : Fin 2)) (fun j => by norm_num) x⟩

/-- NEGATIVE. The same parameters but the risky project pays `0` in
both states, dropping the named hypothesis
`hpay : ∀ j, ∃ s, 0 < R s j` of `withStorage`; every other
hypothesis is retained. No stage-491 economy has storage paying
`1` and this risky project paying `0` everywhere, since its `hpay`
field would require a state where the risky project pays. -/
theorem withStorage_hpay_drop_NEGATIVE :
    (∀ j : Fin 1, (0 : ℝ) < (fun _ => (1 : ℝ)) j) ∧
      (∀ j : Fin 1, (0 : ℝ) < (fun _ => (1 : ℝ)) j) ∧
      (∀ j : Fin 1, (0 : ℝ) ≤ (fun _ => (1 : ℝ)) j) ∧
      (∀ (s : Fin 2) (j : Fin 1),
        (0 : ℝ) ≤ ((fun _ _ => (0 : ℝ)) : Fin 2 → Fin 1 → ℝ) s j) ∧
      (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 1 ∧
      (∀ (h : Fin 1) (s : Fin 2),
        (0 : ℝ) < ((fun _ _ => (1 / 2 : ℝ)) : Fin 1 → Fin 2 → ℝ) h s) ∧
      (∀ h : Fin 1,
        (∑ s, ((fun _ _ => (1 / 2 : ℝ)) : Fin 1 → Fin 2 → ℝ) h s) = 1) ∧
      (∀ h : Fin 1, (0 : ℝ) ≤ (fun _ => (1 : ℝ)) h) ∧
      ((∑ h : Fin 1, (fun _ => (1 : ℝ)) h) = 1) ∧
      (∀ h : Fin 1, (0 : ℝ) < (fun _ => (1 / 2 : ℝ)) h) ∧
      (∀ h : Fin 1, (fun _ => (1 / 2 : ℝ)) h ≤ 1) ∧
      (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 ∧
      ¬ (∀ j : Fin 1,
        ∃ s, (0 : ℝ) < ((fun _ _ => (0 : ℝ)) : Fin 2 → Fin 1 → ℝ) s j) ∧
      ¬ ∃ E : Economy (Fin 2) (Option (Fin 1)) (Fin 1),
        (∀ s, E.R s none = 1) ∧
        (∀ s (j : Fin 1), E.R s (some j) = 0) := by
  refine ⟨fun j => one_pos, fun j => one_pos, fun j => zero_le_one,
    fun s j => le_rfl, one_pos, one_pos, zero_le_one,
    fun h s => by norm_num,
    fun h => by simp,
    fun h => zero_le_one, by simp, fun h => by norm_num,
    fun h => by norm_num, le_rfl, zero_le_one,
    fun h => by obtain ⟨s, hs⟩ := h 0; exact lt_irrefl 0 hs, ?_⟩
  rintro ⟨E, -, hzero⟩
  obtain ⟨s, hs⟩ := E.hpay (some 0)
  rw [hzero s 0] at hs
  exact lt_irrefl 0 hs

end StorageCycle

end

#print axioms StorageCycle.withStorage
#print axioms StorageCycle.storage_path_exists_unique
#print axioms StorageCycle.storage_floor
#print axioms StorageCycle.no_excess
#print axioms StorageCycle.no_excess_storage
#print axioms StorageCycle.storage_path_exists_unique_witness
#print axioms StorageCycle.withStorage_hpay_drop_NEGATIVE
