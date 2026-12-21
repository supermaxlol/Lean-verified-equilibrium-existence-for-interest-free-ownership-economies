import CombinedCycle
import StorageCycle

/-! Stage 601: joint failure of every risky project inside the full cycle of stage 524, via storage.

Stage 600 removes `hcov` from the base cycle by adding a storage project. Stage 524's cycle runs on a stage-507
`FullCycle.Setup`, whose own `hcov` asks that in every state some project pays its owners something after effort and
after allowed claims. Here storage (index `none` of `Option J`) is carried through that layer: it has no claims
against it (`φ = 0`, `D = 0`) and the effort contract leaves its payoff unchanged (`κ = 1`, `m = 4`, so the owners'
factor `m / (4 κ)` is one). The risky projects keep their own effort contracts, claims and benchmark payoffs, and may
all pay nothing in the same state.

(i)   `storageSetup`: the risky setup plus storage is a stage-507 setup; its `hcov` holds because storage pays its
      owners exactly one in every state (`storage_net`).
(ii)  `storage_xpath`: stage 524's result applies: for any risk aversions `1 + δ_h > 0`, exactly one positive savings
      path for every sequence of states, joint failure of all risky projects included.
(iii) `storage_no_excess`: in stage 524's equilibrium, storage that is held sells above its unit cost; with unit cost
      at least one, its price exceeds the one unit it returns in every state. The holder pays a safekeeping fee and
      never receives a fixed gain (no riba), as in stage 600.

Assumed, not derived: the payoff columns including storage are independent (`hinj`, as stage 507 requires of any
setup). Status: PARTIAL. Integrated and compiled in the library. -/
noncomputable section
open scoped BigOperators
open scoped Classical

namespace StorageSetup
open OverlapUniqueness OverlapHeteroExistence EndogenousCycle ClaimsCycle FullCycle

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- Effort parameters with storage: `κ = 1`, `m = 4`. -/
def κS (κ : J → ℝ) : Option J → ℝ := fun o => o.elim 1 κ
def mS (m : J → ℝ) : Option J → ℝ := fun o => o.elim 4 m

/-- Claims with none against storage. -/
def claimsS (C : Claims Sx J Hh) : Claims Sx (Option J) Hh where
  D := fun s o => o.elim 0 (C.D s)
  φ := fun s o => o.elim 0 (C.φ s)
  z := C.z
  d := C.d
  ρ := C.ρ
  τ := C.τ
  hD := fun s o => by cases o with | none => exact le_refl 0 | some j => exact C.hD s j
  hφ := fun s o => by cases o with | none => exact le_refl 0 | some j => exact C.hφ s j
  hz := C.hz
  hz1 := C.hz1
  hd := C.hd
  hρ := C.hρ
  hρ1 := C.hρ1
  hτ0 := C.hτ0
  hτ1 := C.hτ1

/-- Benchmark payoffs with storage paying one. -/
def BS (B : Sx → J → ℝ) : Sx → Option J → ℝ := fun s o => o.elim 1 (B s)

omit [Fintype J] in
theorem κS_pos {κ : J → ℝ} (hκ : ∀ j, 0 < κ j) : ∀ o, 0 < κS κ o := fun o => by
  cases o with | none => exact one_pos | some j => exact hκ j

omit [Fintype J] in
theorem mS_pos {m : J → ℝ} (hm : ∀ j, 0 < m j) : ∀ o, 0 < mS m o := fun o => by
  cases o with | none => norm_num [mS] | some j => exact hm j

omit [Fintype Sx] in
omit [Fintype J] in
/-- Owners receive the whole storage payoff. -/
theorem owners_none {κ m : J → ℝ} (hκ : ∀ j, 0 < κ j) (r : Sx → Option J → ℝ) (s : Sx) :
    owners (κS κ) (mS m) r s none = r s none := by
  unfold owners
  rw [EffortContract.pay_half (κS_pos hκ)]
  norm_num [κS, mS]

/-- After effort and claims, storage pays its owners exactly its payoff. -/
theorem storage_net {κ m : J → ℝ} (hκ : ∀ j, 0 < κ j) (C : Claims Sx J Hh) {r : Sx → Option J → ℝ}
    (hr : ∀ s, 0 ≤ r s none) (s : Sx) :
    net (claimsS C) (owners (κS κ) (mS m) r) s none = r s none := by
  unfold net
  rw [owners_none hκ]
  change max (r s none - 0 * 0) 0 = r s none
  rw [mul_zero, sub_zero, max_eq_left (hr s)]

/-- Risky projects see their own effort contract and claims. -/
theorem net_some (κ m : J → ℝ) (C : Claims Sx J Hh) (r : Sx → Option J → ℝ) (s : Sx) (j : J) :
    net (claimsS C) (owners (κS κ) (mS m) r) s (some j) = net C (owners κ m fun s j => r s (some j)) s j :=
  rfl

/-- (i) The risky setup plus storage is a stage-507 setup. -/
def storageSetup [Nonempty Sx] (E : Economy Sx (Option J) Hh) (hS : ∀ s, E.R s none = 1) (κ m : J → ℝ)
    (C : Claims Sx J Hh) (B : Sx → J → ℝ) (γ : Hh → ℝ) (hκ : ∀ j, 0 < κ j) (hm : ∀ j, 0 < m j)
    (hB : ∀ s j, 0 ≤ B s j) (hγ : ∀ h, 0 < γ h)
    (hpay : ∀ j, ∃ s, 0 < net C (owners κ m fun s j => E.R s (some j)) s j)
    (hnet : ∀ s j, 0 < net C (owners κ m fun s j => E.R s (some j)) s j → 0 < net C (owners κ m B) s j)
    (hinj : ∀ x y : Option J → ℝ, (∀ s, W (net (claimsS C) (owners (κS κ) (mS m) E.R)) x s
      = W (net (claimsS C) (owners (κS κ) (mS m) E.R)) y s) → x = y) :
    Setup Sx (Option J) Hh where
  E := E
  κ := κS κ
  m := mS m
  C := claimsS C
  B := BS B
  γ := γ
  hκ := κS_pos hκ
  hm := mS_pos hm
  hB := fun s o => by cases o with | none => exact zero_le_one | some j => exact hB s j
  hγ := hγ
  hcov := fun s => ⟨none, by
    rw [storage_net hκ C (fun s => by rw [hS]; exact zero_le_one), hS]; exact one_pos⟩
  hpay := fun o => by
    cases o with
    | none =>
      refine ⟨Classical.arbitrary Sx, ?_⟩
      rw [storage_net hκ C (fun s => by rw [hS]; exact zero_le_one), hS]; exact one_pos
    | some j => exact hpay j
  hnet := fun s o h => by
    cases o with
    | none =>
      rw [storage_net hκ C (fun _ => zero_le_one)]
      exact one_pos
    | some j =>
      rw [net_some] at h ⊢
      exact hnet s j h
  hinj := hinj

/-- (ii) Stage 524's unique path, with joint failure of every risky project allowed. -/
theorem storage_xpath [Nonempty Sx] [Nonempty Hh] (P : Setup Sx (Option J) Hh) {δ : Hh → ℝ}
    (hδ : ∀ h, -1 < δ h) {S0 : Hh → ℝ} (hS0 : ∀ h, 0 < S0 h) (ω : ℕ → Sx) :
    ∃ S : ℕ → Hh → ℝ, (S 0 = S0 ∧ ∀ t, CombinedCycle.XStep P δ (S t) (ω t) (S (t + 1))) ∧
      (∀ t h, 0 < S t h) ∧
      ∀ T : ℕ → Hh → ℝ, (T 0 = S0 ∧ ∀ t, CombinedCycle.XStep P δ (T t) (ω t) (T (t + 1))) → T = S :=
  CombinedCycle.xpath_exists_unique P hδ hS0 ω

/-- (iii) In stage 524's equilibrium, any project held sells above its unit cost. -/
theorem no_excess_x {Jx : Type*} [Fintype Jx] (P : Setup Sx Jx Hh) {δ S : Hh → ℝ} {q : Jx → ℝ}
    {u : Hh → Jx → ℝ} (e : CombinedCycle.XEq P δ S q u) {j : Jx} (hj : 0 < ∑ h, u h j) :
    (eco P).c j < q j := by
  rw [e.clears j] at hj
  unfold supplyC at hj
  by_contra hle
  push Not at hle
  rw [max_eq_right (by linarith : q j - (eco P).c j ≤ 0), mul_zero] at hj
  linarith [min_le_left (0 : ℝ) ((eco P).K j)]

/-- (iii) With storage unit cost at least one, held storage costs more than the one unit it returns. -/
theorem storage_no_excess [Nonempty Sx] (P : Setup Sx (Option J) Hh) (hc1 : 1 ≤ P.E.c none) {δ S : Hh → ℝ}
    {q : Option J → ℝ} {u : Hh → Option J → ℝ} (e : CombinedCycle.XEq P δ S q u) (hheld : 0 < ∑ h, u h none) :
    1 < q none := by
  have := no_excess_x P e hheld
  change P.E.c none < q none at this
  linarith

/-! ## Concrete witness and NEGATIVE

Two states, one risky project paying `![0, 2]` (joint failure in
state `0`), one household, zero claims, effort parameters
`κ = 1`, `m = 4` for the risky project. The NEGATIVE keeps the
claims and effort parameters but storage pays `1/2` instead of `1`,
dropping the named hypothesis `hS : ∀ s, E.R s none = 1` of
`storageSetup`; the risky project then pays `2` in both states so
the economy itself still satisfies `hcov`. -/

/-- Zero claims for the concrete witness. -/
def witnessClaims : Claims (Fin 2) (Fin 1) (Fin 1) where
  D := fun _ _ => 0
  φ := fun _ _ => 0
  z := fun _ _ => 1 / 2
  d := fun _ _ => 0
  ρ := fun _ => 1
  τ := 0
  hD := fun s j => le_rfl
  hφ := fun s j => le_rfl
  hz := fun h s => by norm_num
  hz1 := fun h s => by norm_num
  hd := fun h s => le_rfl
  hρ := fun h => zero_le_one
  hρ1 := by simp
  hτ0 := le_rfl
  hτ1 := by norm_num

/-- The stage-600 storage economy for the concrete witness. -/
def witnessEconomy : Economy (Fin 2) (Option (Fin 1)) (Fin 1) :=
  StorageCycle.withStorage (fun _ => 1) (fun _ => 1) (fun _ => 1)
    ((fun s _ => ![(0 : ℝ), 2] s) : Fin 2 → Fin 1 → ℝ)
    ((fun _ _ => (1 / 2 : ℝ)) : Fin 1 → Fin 2 → ℝ)
    (fun _ => 1) (fun _ => 1 / 2) 0 1 1 1 1
    (fun j => one_pos) (fun j => one_pos) (fun j => zero_le_one)
    (fun s j => by fin_cases s <;> norm_num)
    (fun j => ⟨1, by norm_num⟩) one_pos one_pos zero_le_one
    (fun h s => by norm_num) (fun h => by simp)
    (fun h => zero_le_one) (by simp) (fun h => by norm_num)
    (fun h => by norm_num) le_rfl zero_le_one

/-- An economy where storage pays `1/2` and the risky project pays
`2` in both states, for the NEGATIVE. -/
def negativeEconomy : Economy (Fin 2) (Option (Fin 1)) (Fin 1) where
  θ := fun _ => 1
  K := fun _ => 1
  c := fun _ => 1
  R := fun s o => o.elim (1 / 2) (fun _ => 2)
  π := fun _ _ => 1 / 2
  ς := fun _ => 1
  β := fun _ => 1 / 2
  τ := 0
  b := 1
  hθ := fun o => one_pos
  hK := fun o => one_pos
  hc := fun o => zero_le_one
  hR := fun s o => by cases o with
    | none => norm_num
    | some j => norm_num
  hcov := fun s => ⟨some 0, by norm_num⟩
  hpay := fun o => by
    cases o with
    | none => exact ⟨0, by norm_num⟩
    | some j => exact ⟨0, by norm_num⟩
  hπ := fun h s => by norm_num
  hπ1 := fun h => by simp
  hς := fun h => zero_le_one
  hς1 := by simp
  hβ := fun h => by norm_num
  hβb := fun h => by norm_num
  hτ0 := le_rfl
  hτ1 := zero_le_one

/-- With `κ = 1`, `m = 4` the owners' payoff is the payoff itself. -/
theorem owners_one (r : Fin 2 → Fin 1 → ℝ) (s : Fin 2) (j : Fin 1) :
    owners (fun _ => (1 : ℝ)) (fun _ => (4 : ℝ)) r s j = r s j := by
  unfold owners
  rw [EffortContract.pay_half (fun _ => one_pos)]
  norm_num

/-- With zero claims and `κ = 1`, `m = 4`, net payoff is the payoff
truncated at zero. -/
theorem net_witness (r : Fin 2 → Fin 1 → ℝ) (s : Fin 2) (j : Fin 1) :
    net witnessClaims (owners (fun _ => (1 : ℝ)) (fun _ => (4 : ℝ)) r) s j
      = max (r s j) 0 := by
  unfold net witnessClaims
  rw [owners_one]
  simp

/-- Net payoff in the witness economy: storage pays its owners `1`,
the risky project pays `![0, 2]`. -/
theorem net_witnessEconomy (s : Fin 2) (o : Option (Fin 1)) :
    net (claimsS witnessClaims)
        (owners (κS (fun _ => (1 : ℝ))) (mS (fun _ => (4 : ℝ)))
          witnessEconomy.R) s o
      = o.elim 1 (fun _ => ![(0 : ℝ), 2] s) := by
  cases o with
  | none =>
    rw [storage_net (fun _ => one_pos) witnessClaims
      (fun s => by show (0 : ℝ) ≤ 1; exact zero_le_one) s]
    rfl
  | some j =>
    rw [net_some, net_witness]
    fin_cases s <;> norm_num [witnessEconomy, StorageCycle.withStorage]

/-- Non-vacuity witness. Every hypothesis of `storageSetup` holds
for the concrete model, including `hinj`; `storageSetup`,
`storage_xpath` and `storage_net` are applied by name. -/
theorem storage_xpath_witness :
    ∃ P : Setup (Fin 2) (Option (Fin 1)) (Fin 1),
      P.E = witnessEconomy ∧
      (∀ s, P.E.R s none = 1) ∧
      (∃ S : ℕ → Fin 1 → ℝ,
        (S 0 = (fun _ => 1) ∧
          ∀ t, CombinedCycle.XStep P (fun _ => 0) (S t) 0 (S (t + 1))) ∧
        (∀ t h, 0 < S t h) ∧
        ∀ T : ℕ → Fin 1 → ℝ,
          (T 0 = (fun _ => 1) ∧
            ∀ t, CombinedCycle.XStep P (fun _ => 0) (T t) 0 (T (t + 1))) →
          T = S) ∧
      net (claimsS witnessClaims)
          (owners (κS (fun _ => (1 : ℝ))) (mS (fun _ => (4 : ℝ)))
            witnessEconomy.R) 0 none = 1 := by
  have hpay : ∀ j : Fin 1, ∃ s, (0 : ℝ) < net witnessClaims
      (owners (fun _ => (1 : ℝ)) (fun _ => (4 : ℝ))
        fun s j => witnessEconomy.R s (some j)) s j :=
    fun j => ⟨1, by
      rw [net_witness]
      norm_num [witnessEconomy, StorageCycle.withStorage]⟩
  have hnet : ∀ (s : Fin 2) (j : Fin 1), (0 : ℝ) < net witnessClaims
        (owners (fun _ => (1 : ℝ)) (fun _ => (4 : ℝ))
          fun s j => witnessEconomy.R s (some j)) s j →
      (0 : ℝ) < net witnessClaims
        (owners (fun _ => (1 : ℝ)) (fun _ => (4 : ℝ))
          ((fun s _ => ![(0 : ℝ), 2] s) : Fin 2 → Fin 1 → ℝ)) s j :=
    fun s j h => h
  have hinj : ∀ x y : Option (Fin 1) → ℝ,
      (∀ s, W (net (claimsS witnessClaims)
          (owners (κS (fun _ => (1 : ℝ))) (mS (fun _ => (4 : ℝ)))
            witnessEconomy.R)) x s
        = W (net (claimsS witnessClaims)
          (owners (κS (fun _ => (1 : ℝ))) (mS (fun _ => (4 : ℝ)))
            witnessEconomy.R)) y s) → x = y := by
    intro x y h
    have hW : ∀ (z : Option (Fin 1) → ℝ) (s : Fin 2),
        W (net (claimsS witnessClaims)
            (owners (κS (fun _ => (1 : ℝ))) (mS (fun _ => (4 : ℝ)))
              witnessEconomy.R)) z s
          = z none + ![(0 : ℝ), 2] s * z (some 0) := by
      intro z s
      unfold W
      rw [Fintype.sum_option, Fin.sum_univ_one]
      simp only [net_witnessEconomy]
      change (1 : ℝ) * z none + ![(0 : ℝ), 2] s * z (some 0)
        = z none + ![(0 : ℝ), 2] s * z (some 0)
      ring
    have h0 := h 0
    have h1 := h 1
    rw [hW x 0, hW y 0] at h0
    rw [hW x 1, hW y 1] at h1
    norm_num at h0 h1
    funext o
    cases o with
    | none => linarith
    | some j =>
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      linarith
  let P : Setup (Fin 2) (Option (Fin 1)) (Fin 1) :=
    storageSetup witnessEconomy (fun s => rfl) (fun _ => 1) (fun _ => 4)
      witnessClaims ((fun s _ => ![(0 : ℝ), 2] s) : Fin 2 → Fin 1 → ℝ)
      (fun _ => 1) (fun j => one_pos) (fun j => by norm_num)
      (fun s j => by fin_cases s <;> norm_num) (fun h => one_pos)
      hpay hnet hinj
  refine ⟨P, rfl, fun s => rfl,
    storage_xpath P (δ := fun _ => 0) (fun h => by norm_num)
      (S0 := fun _ => 1) (fun h => one_pos) (fun _ => 0),
    net_witnessEconomy 0 none⟩

/-- NEGATIVE. The same claims and effort parameters, but storage
pays `1/2` in every state, dropping the named hypothesis
`hS : ∀ s, E.R s none = 1` of `storageSetup`; the `hκ`, `hm`, `hB`,
`hγ`, `hpay` and `hnet` hypotheses are retained (the risky project
pays `2` in both states, so the economy still satisfies `hcov`).
Storage then pays its owners `1/2`, not `1`: the exact-one leg of
`storageSetup`'s `hcov`/`hpay` argument fails. This does not claim
no setup exists for this economy by another route. -/
theorem storageSetup_hS_drop_NEGATIVE :
    (∀ j : Fin 1, (0 : ℝ) < (fun _ => (1 : ℝ)) j) ∧
      (∀ j : Fin 1, (0 : ℝ) < (fun _ => (4 : ℝ)) j) ∧
      (∀ (s : Fin 2) (j : Fin 1),
        (0 : ℝ) ≤ ((fun _ _ => (2 : ℝ)) : Fin 2 → Fin 1 → ℝ) s j) ∧
      (∀ h : Fin 1, (0 : ℝ) < (fun _ => (1 : ℝ)) h) ∧
      (∀ j : Fin 1, ∃ s, (0 : ℝ) < net witnessClaims
        (owners (fun _ => (1 : ℝ)) (fun _ => (4 : ℝ))
          fun s j => negativeEconomy.R s (some j)) s j) ∧
      (∀ (s : Fin 2) (j : Fin 1), (0 : ℝ) < net witnessClaims
          (owners (fun _ => (1 : ℝ)) (fun _ => (4 : ℝ))
            fun s j => negativeEconomy.R s (some j)) s j →
        (0 : ℝ) < net witnessClaims
          (owners (fun _ => (1 : ℝ)) (fun _ => (4 : ℝ))
            ((fun _ _ => (2 : ℝ)) : Fin 2 → Fin 1 → ℝ)) s j) ∧
      ¬ (∀ s, negativeEconomy.R s none = 1) ∧
      net (claimsS witnessClaims)
          (owners (κS (fun _ => (1 : ℝ))) (mS (fun _ => (4 : ℝ)))
            negativeEconomy.R) 0 none = 1 / 2 ∧
      ¬ net (claimsS witnessClaims)
          (owners (κS (fun _ => (1 : ℝ))) (mS (fun _ => (4 : ℝ)))
            negativeEconomy.R) 0 none = 1 := by
  have hnet0 : net (claimsS witnessClaims)
        (owners (κS (fun _ => (1 : ℝ))) (mS (fun _ => (4 : ℝ)))
          negativeEconomy.R) 0 none = 1 / 2 := by
    rw [storage_net (fun _ => one_pos) witnessClaims
      (fun s => by show (0 : ℝ) ≤ 1 / 2; norm_num) 0]
    rfl
  refine ⟨fun j => one_pos, fun j => by norm_num,
    fun s j => by norm_num, fun h => one_pos,
    fun j => ⟨0, by rw [net_witness]; norm_num [negativeEconomy]⟩,
    fun s j h => h, fun h => by
      have := h 0
      norm_num [negativeEconomy] at this,
    hnet0, by rw [hnet0]; norm_num⟩

end StorageSetup

end

#print axioms StorageSetup.storageSetup
#print axioms StorageSetup.storage_net
#print axioms StorageSetup.storage_xpath
#print axioms StorageSetup.storage_no_excess
#print axioms StorageSetup.storage_xpath_witness
#print axioms StorageSetup.storageSetup_hS_drop_NEGATIVE
