# Proof specs, 2026-12-21

Source branch: `closure-fix-readd-2040`.
Source head: `c340ac6`.
Scope: the 17 PROOF entries in `weak-piece-ledger-2026-12-21.md`.
Result: exactly 12 still weak.
No count discrepancy.

## Not weak at c340ac6 (5)

- Stage 1161. `negative1161_dropping_hn` states retained `hM` and `hw`.
  It states the dropped `hn` failure. It refutes `InvestNash` at `Fin 1`.
- Stage 924. `witness_holders_are_top` applies `holders_are_top` by name.
  The model has positive holdings. It is not vacuous.
- Stage 980. `optimal_witness` applies `optimal` by name.
  It discharges Euler, transversality and both utility limits.
- Stage 1099. `witness_n22_no_dominance` applies `n22_no_dominance` by name.
  That alias is `ConstitutionComparison.no_dominance`.
  The statement carries the hypotheses and the conclusion.
- Stage 571. `floor_log_witness` applies `floor_log` and `marg_le_log` by name.
  It discharges `hpr`, `hE`, `hc` and `hU` on the two node model.

## Still weak (12)

Stages: 792, 854, 796, 806, 1231, 1061, 823, 1046, 794, 798, 799, 760.

Standard for every spec below: a NEGATIVE quantifies over the headline parameters.
It retains every headline hypothesis except one named dropped hypothesis.
Its conclusion is the full headline conclusion.
A witness states the headline conclusion at concrete values.
Its proof applies the headline by name.
A component leg alone does not count.
A rename alone does not count.

---

## Stage 792, DividendFloor

File line: `formal/DividendFloor.lean:239`.
Current statement: `negative_792_drop_yield_pos : ¬ (0:ℝ) < 1 * 0 * min 2 (2 / 2)`.
Weakness: no retained hypothesis is stated.
Weakness: no parameter is quantified.
Note: `primitive_floor` at line 146 has only `hg0 : 0 ≤ g0` and `hr0 : 0 ≤ r0`.
It has no yield positivity hypothesis to drop.
Its floor conclusion can hold at zero yield.
The strict leg is `primitive_d_pos` at line 204.
Target that theorem. Do not claim a `primitive_floor` NEGATIVE.

Honest target:

```lean
theorem negative_792_drop_hr0 :
    ¬ ∀ k0 Qb g0 r0 m : ℝ,
      0 < k0 → 0 < Qb → 0 < g0 → 0 < m →
      0 < g0 * r0 * min k0 (m / Qb)
```

Dropped hypothesis: `hr0 : 0 < r0` of `primitive_d_pos`.
Retained: `hk0`, `hQ`, `hg0`, `hm`.
Counterexample: `k0 = Qb = m = 2`, `g0 = 1`, `r0 = 0`.
Reuse by name: `primitive_d_pos` in `witness_792`.
Reuse by name: `dividend_lower` in `witness_792`.
Proof route: specialise the universal claim at the counterexample.
Then `norm_num`.

## Stage 854, EndogenousEntryScale

File line: `formal/EndogenousEntryScale.lean:864`.
Current statement: `scaleTech_entry_exit_opt_negative_drop_hT : ¬ (0:ℝ) < -1 ∧ ¬ (0 < min (-1) (max 0 ((4 - 1 * 1) / (1 * 1))) ↔ 1 * 1 < 4)`.
Weakness: no retained hypothesis is stated.
Weakness: only the entry equivalence leg is refuted.
Weakness: the quantified headline form is absent.
Headline: `scaleTech_entry_exit_opt` at line 198.

Honest target, with the headline lets and five leg conclusion copied verbatim:

```lean
theorem scaleTech_entry_exit_opt_negative_drop_hT :
    ¬ ∀ (D G : Type*) [Fintype D] [Fintype G] [DecidableEq D] [DecidableEq G]
        (d₀ : D) (kIn : G → ℝ) (qOut : D → G → ℝ) (a b T : ℝ) (p : D × G → ℝ),
      (∀ g, 0 ≤ kIn g) → (∀ d g, 0 ≤ qOut d g) →
      0 < a → 0 < b → (∀ dg, 0 ≤ p dg) →
      0 < ∑ g, p (d₀, g) * kIn g →
      -- full let bound conclusion of scaleTech_entry_exit_opt
      HeadlineConclusion854 d₀ kIn qOut a b T p
```

`HeadlineConclusion854` is not a new definition.
It marks the exact copied conclusion text in this spec.
Dropped hypothesis: `hT : 0 < T`.
Retained: `_hk`, `hq`, `ha`, `hb`, `hp`, `hC`.
Counterexample: the witness model at line 822, with `T = -1`.
Values: `D = Bool`, `G = Unit`, `d₀ = false`, `kIn = 1`, `a = b = 1`, `p = 1`.
Output is `4` at `true` and `0` at `false`.
Then `C = 1`, `R = 4`, `tstar = -1`.
The leg `0 < tstar ↔ a * C < R` fails.
Reuse by name: `scaleTech_entry_exit_opt` in the witness proof.
Reuse by name: `val_scalePlan` if a value leg needs unfolding.
Proof route: specialise, unfold the lets, project the equivalence leg, `norm_num`.

## Stage 796, RecurrentFloor

File line: `formal/RecurrentFloor.lean:289`.
Current statement: `negative_796_drop_recurrence : ¬ (1/2:ℝ) ^ (2 - 1) * min (2 * (1/2) ^ 0) 1 ≤ 2 * (1/2) ^ 3`.
Weakness: no retained hypothesis is stated.
Weakness: no parameter is quantified.
Headline used by the witness: `seq_floor` at line 52.
Note: `recurrent_floor` at line 85 is the assembly form.
A `seq_floor` NEGATIVE must be labelled as the sequence leg.
It must not be sold as a `recurrent_floor` NEGATIVE.

Honest target:

```lean
theorem negative_796_drop_hhit :
    ¬ ∀ (B : ℕ → ℝ) (c d : ℝ) (k t : ℕ),
      0 < k → 0 ≤ c → c ≤ 1 → 0 ≤ d →
      (∀ n, 0 ≤ B n) → (∀ n, c * B n ≤ B (n + 1)) →
      c ^ (k - 1) * min (B 0) d ≤ B t
```

Dropped hypothesis: `hhit` of `seq_floor`.
Retained: `hk`, `hc0`, `hc1`, `hd`, `hB`, `hkeep`.
Counterexample: `B n = 2 * (1/2) ^ n`, `c = 1/2`, `d = 1`, `k = 2`, `t = 3`.
Retained facts need `pow_nonneg` and one ring step.
The conclusion is `1/2 ≤ 1/4`. It fails.
Reuse by name: `seq_floor` in `witness_796`.
Reuse by name: `seq_keep` inside `seq_floor`.
Reuse by name: `least_seed_floor` stays in the witness. It is not part of this NEGATIVE.

## Stage 806, ConstitutionEquilibrium

File line: `formal/ConstitutionEquilibrium.lean:150`.
Current statement: `negative_806_drop_hE : ¬ (0:ℝ) < kh 0 4`.
Weakness: no retained hypothesis is stated.
Weakness: only the `0 < kh E T` leg is refuted.
Headline: `constitution_exists` at line 82.

Honest target, with the headline let and eight leg conclusion copied verbatim:

```lean
theorem negative_806_drop_hE :
    ¬ ∀ (H : Type*) [Fintype H] (τ : H → ℝ) (D E T : ℝ),
      0 < ∑ k, τ k → 0 ≤ D → 0 < T → E < ∑ k, τ k + D →
      -- full let bound conclusion of constitution_exists
      HeadlineConclusion806 τ D E T
```

`HeadlineConclusion806` marks copied text only.
Dropped hypothesis: `hE : 0 < E`.
Retained: `hS`, `hD`, `hT`, `hEI`.
Counterexample: `H = Fin 2`, `τ = (1, 3)`, `D = 2`, `E = 0`, `T = 4`.
Retained sums discharge by `norm_num [Fin.sum_univ_two]`.
The leg `0 < kh 0 4` fails.
Reuse by name: `constitution_exists` in `witness_806`.
Reuse by name: `kh_mem` names the failed leg in the headline proof.
Proof route: specialise, project the `kh` leg, unfold `kh`, `norm_num`.

## Stage 1231, DynamicOwnershipVoteCaps

File line: `formal/DynamicOwnershipVoteCaps.lean:992`.
Current statement: `splitting_evades_cap_negative_without_hx : ¬ cappedWeights (4/5) ![3/5, 1/5, 1/5] 0 = 4/5`.
Weakness: retained `hκ` and `hn` are not stated.
Weakness: only the last leg is refuted.
Weakness: no parameter is quantified.
Headline: `splitting_evades_cap` at line 550.

Honest target, with the four leg conclusion copied verbatim:

```lean
theorem splitting_evades_cap_negative_without_hx :
    ¬ ∀ (I : Type*) [Fintype I] [DecidableEq I] (x : I → ℝ) (i : I) (κ : ℝ) (n : ℕ),
      0 < κ → 0 < n →
      -- full four leg conclusion of splitting_evades_cap
      HeadlineConclusion1231 x i κ n
```

`HeadlineConclusion1231` marks copied text only.
Dropped hypothesis: `hx : κ < x i`.
Retained: `hκ`, `hn`.
Counterexample: `I = Fin 3`, `x = ![3/5, 1/5, 1/5]`, `i = 0`, `κ = 4/5`, `n = 4`.
The last leg claims `cappedWeights (4/5) x 0 = 4/5`.
The capped weight is the share `3/5`. It fails.
Reuse by name: `splitting_evades_cap` in `splitting_evades_cap_witness` at line 958.
Reuse by name: `UnilateralControl.capped` in the current computation.
Proof route: specialise, project leg four, `norm_num [cappedWeights, UnilateralControl.capped]`.

## Stage 1061, EventHistory

File line: `formal/EventHistory.lean:118`.
Current statement: `wf_stored_composition_NEGATIVE : ¬ WF [⟨1, 0, ()⟩, ⟨1, 1, ()⟩]`.
Weakness: `wf_stored_composition` at line 105 has no hypothesis.
Weakness: it only states the empty history case.
Weakness: no general headline exists to drop a hypothesis from.
Fix order: state the general headline first.
Then state the witness and NEGATIVE against it.

Honest general headline:

```lean
theorem wf_stored_general {K : Type*} {n : ℕ} (h : List (Event K))
    (hid : (h.map Event.id).Nodup)
    (htime : h.Pairwise fun a b => a.time ≤ b.time) :
    WF h ∧ Function.Injective (@AtomicEscrow.eventRow n)
```

Proof route: `WF` unfolds to the pair `⟨hid, htime⟩`.
Second leg is `stored_event_identity` by name.
Optional stronger route: induction with `wf_nil` and `wf_append`.
Witness target: apply `wf_stored_general` at `h = [⟨1, 0, ()⟩]`, `K = Unit`, `n = 1`.
State `WF [⟨1, 0, ()⟩] ∧ Function.Injective (@AtomicEscrow.eventRow 1)`.

Honest NEGATIVE:

```lean
theorem wf_stored_general_NEGATIVE :
    ¬ ∀ (K : Type*) (n : ℕ) (h : List (Event K)),
      h.Pairwise fun a b => a.time ≤ b.time →
      WF h ∧ Function.Injective (@AtomicEscrow.eventRow n)
```

Dropped hypothesis: `hid`, distinct identifiers.
Retained: `htime`, nondecreasing dates.
Counterexample: `K = Unit`, `n = 1`, `h = [⟨1, 0, ()⟩, ⟨1, 1, ()⟩]`.
Dates satisfy `0 ≤ 1`. Identifiers repeat. `WF h` fails.
Reuse by name: `wf_nil`, `wf_append`, `id_determines`, `stored_event_identity`.
Reuse by name: `AtomicEscrow.eventRow_injective` through the alias.

## Stage 823, ProductiveConstitution

File line: `formal/ProductiveConstitution.lean:280`.
Current statement: `constitution_from_primitives_NEGATIVE : ¬ TrancheFromProduction.val (1/2) (TrancheFromProduction.D (1/2) 3 1) < TrancheFromProduction.val 0 (TrancheFromProduction.D (1/2) 3 1)`.
Weakness: no retained hypothesis is stated.
Weakness: only the `vs < vf` leg is refuted.
Headline: `constitution_from_primitives` at line 47.
Witness: `constitution_from_primitives_witness` at line 138.
The witness already applies the headline by name. Keep it.

Honest target, with all headline lets, antecedents and legs copied verbatim:

```lean
theorem constitution_from_primitives_NEGATIVE :
    ¬ ∀ (H Ω : Type*) [Fintype H] [Nonempty H] [Fintype Ω] [Nonempty Ω]
        (δ wv : H → ℝ) (g A c δs δf πp wf a b B k C T : ℝ) (π L : Ω → ℝ),
      -- every headline hypothesis except hsf, in headline order
      Retained823 δ wv g A c δs δf πp wf a b B k π L →
      -- headline antecedents, then the full headline conjunction
      HeadlineConclusion823 δ wv g A c δs δf πp wf a b B k π L C T
```

`Retained823` and `HeadlineConclusion823` mark copied text only.
They are not new definitions.
Dropped hypothesis: `hsf : δs < δf`.
Retained: `hδ`, `hw`, `hg`, `hAc`, `hs0`, `hf1`, `hcap`.
Retained: `_hπp0`, `_hπp1`, `hwf`, `ha`, `_ha1`, `hb`, `hb1`, `hB`, `hk`.
Retained: `hR`, `hn`, `hπ`, `hL`.
Counterexample: the witness model with patiences swapped.
Values: `H = Ω = Bool`, `δ = 1`, `wv = 6`, `g = 1/2`, `A = 3`, `c = 1`.
Values: `δs = 1/2`, `δf = 0`, `πp = 1/2`, `wf = 1`, `a = b = 1/2`, `B = 2`, `k = 1`.
Values: `π = 1/2`, `L = 1`, `C = 2`, `T = 1`.
Then `S = 6`, `D = 1`, `vs = 2`, `vf = 1`.
The leg `vs < vf` is `2 < 1`. It fails.
Check `hcap` again at the swap: `val (1/2) D = 2 ≤ 6 = S`. It holds.
Check `hR` and `hn` again at the swap.
They do not mention `δs` or `δf`. The witness discharges carry over.
Check the four antecedents at the swap.
They do not mention `δs` or `δf`. The witness discharges carry over.
Reuse by name: `constitution_from_primitives` in the witness proof.
Reuse by name: `consistent_E` for the mean leg inside the headline.
Proof route: specialise, feed antecedents, project `vs < vf`, unfold `val`, `D`, `pistar`, `norm_num`.

## Stage 1046, StochasticExistence

File line: `formal/StochasticExistence.lean:144`.
Current statement: `efficient_a3_composition_NEGATIVE : ¬ ∑ i : Fin 1, (fun _ => (2:ℝ)) i * 3 = 3`.
Weakness: no retained hypothesis is stated.
Weakness: it refutes a `clears` arithmetic identity.
Weakness: it does not refute the composition conclusion.
Headline: `efficient_a3_composition` at line 71.
Witness at line 95 already applies it by name. Keep it.
Note: dropping `hθ` at `θ = 2` may leave both conclusion legs true.
Do not reuse that counterexample for the full conclusion.
Drop `hY` instead. It breaks the log leg directly.

Honest target, with the two leg conclusion copied verbatim:

```lean
theorem efficient_a3_composition_NEGATIVE :
    ¬ ∀ (Hh J Sx I S : Type*) [Fintype Hh] [Fintype J] [Fintype Sx]
        [Nonempty Hh] [Nonempty J]
        (θA KA cA : J → ℝ) (πA : Hh → Sx → ℝ) (RA : Sx → J → ℝ)
        (yA SA : Hh → ℝ) (θ : I → ℝ) (π Y : S → ℝ) (c : S → I → ℝ),
      -- every headline hypothesis except hY, in headline order
      Retained1046 θA KA πA RA yA SA θ π Y c →
      -- full two leg conclusion of efficient_a3_composition
      HeadlineConclusion1046 θA KA cA πA RA yA SA θ π Y c
```

`Retained1046` and `HeadlineConclusion1046` mark copied text only.
Dropped hypothesis: `hY : ∀ s, ∑ i, c s i = Y s`.
Retained: `hθA`, `hKA`, `hπA`, `hπA1`, `hRA`, `hpayA`, `hyA`, `hSA`.
Retained: `hθ0`, `hθ`, `hπ`, `hY0`, `hc`.
Counterexample: every type is `Fin 1`.
Values: `θA = KA = cA = 1`, `πA = 1`, `RA = 1`, `yA = SA = 1`.
Values: `θ = 1`, `π = 1`, `Y = 2`, `c = 8`.
Then `hY` would need `8 = 2`. It is the dropped hypothesis.
The log leg is `Real.log 8 ≤ Real.log 2`. It fails.
Reuse by name: `efficient_a3_composition` in the witness proof.
Reuse by name: `equilibrium_efficient` and `a3_hetero_749` inside the headline.
Proof route: specialise, project leg two, simplify sums, use `Real.log_lt_log`.

## Stage 794, AnticipatedCycle

File line: `formal/AnticipatedCycle.lean:201`.
Current statement: `witness_794` states `FOk (seed ...)` and one `future` identity.
Weakness: it applies `seed_ok'` and `future_eq` only.
Weakness: the assembly headline is not instantiated.
Headline: `joint_exists` at line 156.
Equivalent headline: `joint_iff` at line 171.

Honest witness target:

```lean
theorem witness_794_joint :
    ∃ q a path,
      Joint Av794 P794 r794 g794 witnessPlan794 witnessEconomy794
        (fun _ : Fin 1 => (2 : ℝ)) hτ1_794 hL_794
        (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))
        cert794 ξ794 σ794 q a path
```

Model to build: `I = S = Sx = J = Ξ = Fin 1`.
Model to build: `Av794 = fun _ => {0}`.
Model to build: `P794` constant at one explicit `RSetup`.
Use `θ = K = c = π = R = 1` in that setup.
Model to build: `r794` with `ρ = κ = τ = 1/2`, `ω = 1`, `Lam = 1`, `Inc = 1`, `adm = 0`, `F = fun _ _ => False`, `dS = 0`, `lr = 0`.
Model to build: `g794 = fun _ _ _ => 1`, `cert794 = fun _ _ _ => True`.
Model to build: `ξ794` and `σ794` constant.
Values: `τ0 = 1/2`, `Lm = fun _ => 2`, `X0 = m0 = fun _ => 1`.
Discharge by name in the proof: `hAv`, `hr : Ok r794`, `hg`, `hτ0`, `hX`, `hm`.
Hard input: `hc : supply witnessPlan794 ≤ aggregate (antEconomy ...) (floorPrice witnessPlan794)`.
Try to discharge `hc` by computation on the concrete plan and economy.
If that computation fails, state `hc` as an explicit hypothesis of the witness.
Do not hide `hc`. Do not weaken the conclusion.
Proof route: one application of `joint_exists` by name.
Reuse by name: `joint_exists`, `joint_iff`, `seed_ok'`, `future_eq`, `joint_consistent`.

Companion NEGATIVE, component form, labelled as such:

```lean
theorem negative_794_drop_hτ0 :
    ¬ ∀ (I S J : Type*) [Fintype I] [Fintype S] [Fintype J] [Nonempty I]
        (Pl : Plan) (E : Economy I S) (a : I → ℝ) (s : S) (L τ0 : ℝ)
        (X0 m0 : J → ℝ),
      (∀ i, 0 ≤ a i) → max (L - Pl.buffer) 0 ≤ supply Pl * E.output s →
      τ0 < 1 → (∀ j, 0 ≤ X0 j) → (∀ j, 0 < m0 j) →
      FOk (seed Pl E a s L τ0 X0 m0)
```

Dropped hypothesis: `hτ0 : 0 < τ0` of `seed_ok'`.
Retained: `ha`, `hL`, `hτ1`, `hX`, `hm`.
Counterexample: `witnessPlan794`, `witnessEconomy794`, `a = 1`, `L = 2`, `τ0 = 0`, `X0 = m0 = 1`.
Seed fund is `0`. `FOk` fails.
Current line 225 already has this counterexample value.
It lacks the quantified retained form. Restate it.
This NEGATIVE targets `seed_ok'`. It does not refute `joint_exists` without `hτ0`.
Say so in the docstring.

## Stage 798, ExpectedFloor

File line: `formal/ExpectedFloor.lean:148`.
Current statement: `witness_798` states one Dirac integral inequality.
Weakness: it applies `exp_floor` only.
Weakness: the docstring admits `expected_floor` is not instantiated.
Headline: `expected_floor` at line 108.

Honest witness target:

```lean
theorem witness_798_expected :
    min (∫ ω : Unit, (GatedPath.gpath (RStep Av798 P798 r798 g798)
            cert798 p0_798 (ξ798 ω) (σ798 ω) 0).2 ∂(Measure.dirac ()))
        ((1 : ℝ) * (1 * 1 * min 1 (1 / 1)) / (1 - (1 - 1/2) * (1 - 1/2)))
      ≤ ∫ ω : Unit, (GatedPath.gpath (RStep Av798 P798 r798 g798)
            cert798 p0_798 (ξ798 ω) (σ798 ω) 3).2 ∂(Measure.dirac ())
```

Model to build: `Sx = J = Hh = Ξ = Fin 1`, `Ω = Unit`, `μ = Measure.dirac ()`.
Model to build: `Av798`, `P798`, `r798`, `g798` as in the Stage 794 model.
Use the same unit values. Use `ρ = κ = 1/2` in `r798`.
Model to build: `cert798 = fun _ _ _ => True`.
Model to build: `ξ798` and `σ798` constant in `ω` and `t`.
Model to build: `p0_798` with savings `1`, capacity `1`, values `1`, fund `1`.
Values: `k0 = Qb = g0 = rbar = ι = lam0 = m = p = 1`, `r0 = fun _ => 1`, `t = 3`.
Discharge: `hk00`, `hQ`, `hg0`, `hrbar`, `hr0`, `hι`, `hlam` by `norm_num`.
Discharge: `hk`, `hQb`, `hRf`, `hgf`, `hInc`, `hLam` from the unit model values.
Check `hm : m ≤ lam0 * ((1 - r.τ) * ι)` before fixing values.
With `τ = 1/2` it reads `1 ≤ 1/2`. That fails.
Fix it by value choice, not by weakening.
Use `m = 1/2`, or use `ι = 2`, or use `lam0 = 2`.
Then update the floor term in the statement to match.
Discharge: `hp0 : FOk p0_798` and `hS0` from the unit state.
Discharge `hint`: the integrand is constant in `ω`.
Rewrite it as a constant function. Then use `integrable_const`.
Discharge `hG`: the event set is `Set.univ`.
Use `rbar ≤ r0` and `cert798 = True`. Then use `MeasurableSet.univ`.
Discharge `hp`: `(Measure.dirac ()).real Set.univ = 1`.
Use `measureReal_def`, `measure_univ`, `ENNReal.toReal_one`.
Proof route: one application of `expected_floor` by name.
Reuse by name: `expected_floor`, `path_step`, `exp_floor`.

Companion NEGATIVE, component form, labelled as such:

```lean
theorem negative_798_drop_hstep :
    ¬ ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (B : ℕ → Ω → ℝ) (G : ℕ → Set Ω) (c d p : ℝ) (t : ℕ),
      0 ≤ c → c < 1 → 0 ≤ d →
      (∀ t, Integrable (B t) μ) → (∀ t, MeasurableSet (G t)) →
      (∀ t, p ≤ μ.real (G t)) →
      min (∫ ω, B 0 ω ∂μ) (p * d / (1 - c)) ≤ ∫ ω, B t ω ∂μ
```

Dropped hypothesis: `hstep` of `exp_floor`.
Retained: `hc0`, `hc1`, `hd`, `hint`, `hG`, `hp`.
Counterexample: `Ω = Unit`, Dirac measure, `B t _ = 8 * (1/2) ^ t`.
Values: `G t = Set.univ`, `c = 1/2`, `d = 2`, `p = 1`, `t = 3`.
Floor is `min 8 4 = 4`. Value at `t = 3` is `1`. It fails.
Current line 180 already has these values.
It lacks the quantified retained form. Restate it.
This NEGATIVE targets `exp_floor`. Say so in the docstring.

## Stage 799, LaterClaims

File line: `formal/LaterClaims.lean:210`.
Current statement: `witness_799` states continuity of a toy gated path.
Weakness: it applies `gpath_cont` only.
Weakness: the docstring admits `later_forward` is not instantiated.
Headline: `later_forward` at line 163.

Honest witness target:

```lean
theorem witness_799_forward
    (hT : ∀ a b, ContinuousOn
      (fun p => GatedPath.gnext (RStep Av799 P799 r799 g799) p a b) {p | FOk p})
    (hA : ForwardFormation.FormationAdmits witnessPlan799 witnessEconomy799
      (r799.ρ * max 1 (Bbar r799 1 1 1 1) / supply witnessPlan799 / (1 - 1/2))) :
    ∃ V q a, ForwardFormation.Forward witnessPlan799 witnessEconomy799
      (r799.ρ * max 1 (Bbar r799 1 1 1 1) / supply witnessPlan799 / (1 - 1/2))
      (ForwardFormation.pv (1/2) (fun t a s =>
        r799.ρ * (GatedPath.gpath (RStep Av799 P799 r799 g799)
          (fun _ a b => True) (φ799 a s) (ξ799 s) (σ799 s) t).2
          / supply witnessPlan799)) V q a
```

Model to build: `I = S = Sx = J = Hh = Ξ = Fin 1`.
Model to build: `Av799`, `P799`, `r799`, `g799` as in the Stage 794 model.
Model to build: `witnessPlan799` and `witnessEconomy799` on `Fin 1`.
Reuse the `witnessPlan794` and `witnessEconomy794` values if types line up.
Model to build: `φ799 = fun _ _ => p0_799`, a constant admissible state.
Use savings `1`, capacity `1`, values `1`, fund `1` in `p0_799`.
Model to build: `c = fun _ _ => True`, `ξ799` and `σ799` constant.
Values: `Ib = gb = Rb = Kb = B0 = 1`, `β = 1/2`.
Discharge: `hgb`, `hRb`, `hKb`, `hB0`, `hβ0`, `hβ1` by `norm_num`.
Discharge: `hg0`, `hgu`, `hInc`, `hRu`, `hKu` from the unit model values.
Discharge: `hφ` by `continuous_const`.
Discharge: `hφok` and `hφB` from `p0_799`.
Hard inputs: `hT` and `hA` stay explicit hypotheses.
`hT` is the open G1 G2 continuity input. Do not claim it.
`hA` is the formation admissibility input. Do not claim it.
Proof route: one application of `later_forward` by name.
Reuse by name: `later_forward`, `fund_path_upper`, `gpath_cont`, `fund_upper`, `div_le`.

Companion NEGATIVE, component form, labelled as such:

```lean
theorem negative_799_drop_hT :
    ¬ ∀ (St Ξ Sx : Type*) [TopologicalSpace St]
        (Step : St → Ξ → Sx → St → Prop) (c : Ξ → Sx → Prop)
        (ξ : ℕ → Ξ) (σ : ℕ → Sx) (U : Set St) (t : ℕ),
      (∀ p ∈ U, ∀ a b, GatedPath.gnext Step p a b ∈ U) →
      ContinuousOn (fun p0 => GatedPath.gpath Step (fun _ a b => c a b) p0 ξ σ t) U ∧
        ∀ p0 ∈ U, GatedPath.gpath Step (fun _ a b => c a b) p0 ξ σ t ∈ U
```

Check the exact `gpath_cont` signature at line 45 before writing this.
Copy its retained hypothesis and conclusion shape verbatim.
Dropped hypothesis: `hT`, continuity of the date map.
Retained: the invariant set hypothesis of `gpath_cont`.
Counterexample: `St = ℝ`, `Ξ = Sx = Unit`, `U = Set.univ`, `t = 1`.
Step: `p' = if 0 ≤ p then p + 1 else p`. Certificate always true.
The date one map jumps at `0`. It is not continuous.
Current line 244 already proves this jump.
It lacks the quantified retained form. Restate it.
This NEGATIVE targets `gpath_cont`. It does not refute `later_forward` without `hT`.
Say so in the docstring.
Reuse by name: `gpath_cont`, `GatedPath.gnext_spec`, `GatedPath.gpath_succ`.

## Stage 760, LemonsLoop

File line: `formal/LemonsLoop.lean:67`.
Current statement: `no_trade_witness : (∅ : Finset Unit) = ∅`.
Weakness: the sold set is empty.
Weakness: `hw`, `hsell` and `hprice` hold vacuously.
Weakness: the witness shows no nonvacuous model.
Headline: `lemons_loop` at line 41.
Component: `no_trade` at line 29.

Honest witness target, with the headline conclusion copied verbatim:

```lean
theorem lemons_loop_witness :
    (∀ t (A : Finset Unit) (w v : Unit → ℝ) (p : ℝ),
        (∀ k ∈ A, 0 < w k) → 0 < p →
        (∀ k ∈ A, v k < (1 - (0 : ℝ)) * p) →
        p * ∑ k ∈ A, w k = (1 : ℝ) * ∑ k ∈ A, w k * v k → A = ∅) ∧
    ∃ P : ℕ → (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ),
      (P 0 = p0_760 ∧ ∀ t, LStep E760 d760 (P t) (ω760 t) (P (t + 1))) ∧
      (∀ t, (∀ h, 0 < (P t).1 h) ∧ ∀ h j, 0 ≤ (P t).2 h j) ∧
      ∀ Q : ℕ → (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ),
        (Q 0 = p0_760 ∧ ∀ t, LStep E760 d760 (Q t) (ω760 t) (Q (t + 1))) → Q = P
```

Model to build: `Sx = J = Hh = Fin 1`, `ι = Unit`.
Model to build: `E760 = fun _ =>` one explicit `Economy (Fin 1) (Fin 1)`.
Use unit buyer values. Use output `1`.
Check the `Economy` field order before writing it.
Values: `d760 = fun _ => 1`, `p0_760 = (fun _ => 1, fun _ _ => 1)`.
Values: `ω760 = fun _ => 0`, `f = fun _ => 0`, `g = fun _ => 1`.
Discharge: `hd1` by `norm_num`.
Discharge: `hp0` by `norm_num`.
Discharge: `hg0` and `hgf` by `norm_num`. Note `g * (1 - f) = 1`.
Hard input: `hinj`.
It needs `W (E760 X).R` to separate points of `Fin 1 → ℝ`.
Choose `R` values so `W` is injective on that one dimensional space.
Prove `hinj` by function extensionality at `0`.
If unit `R` does not separate, change `R`. Do not assume `hinj` silently.
If `hinj` must stay an assumption, state it explicitly in the witness.
Proof route: one application of `lemons_loop` by name.
Reuse by name: `lemons_loop`, `no_trade`, `InstalledCapital.lpath_exists_unique`.

Companion NEGATIVE:

```lean
theorem no_trade_without_gains_bound_NEGATIVE :
    ¬ ∀ (ι : Type*) (A : Finset ι) (w v : ι → ℝ) (p f g : ℝ),
      (∀ k ∈ A, 0 < w k) → 0 < p → 0 ≤ g →
      (∀ k ∈ A, v k < (1 - f) * p) →
      p * ∑ k ∈ A, w k = g * ∑ k ∈ A, w k * v k →
      A = ∅
```

Dropped hypothesis: `hgf : g * (1 - f) ≤ 1` of `no_trade`.
Retained: `hw`, `hp`, `hg0`, `hsell`, `hprice`.
Counterexample: `ι = Unit`, `A = {()}`, `w = v = 1`, `p = 2`, `f = 0`, `g = 2`.
Seller leg: `1 < 2`. Price leg: `2 * 1 = 2 * (1 * 1)`.
Conclusion `A = ∅` fails.
Current line 85 already has these values as a conjunction.
It lacks the quantified retained form. Restate it.
Reuse by name: `no_trade`, `one_unit_trades`, `Lemons.trade_needs_gains`.

---

## Order of work

Batch 1, restatements with values already in file: 792, 796, 806, 1231, 760 NEGATIVE.
Batch 2, full conclusion restatements: 854, 823, 1046.
Batch 3, new general headline: 1061.
Batch 4, model building witnesses: 794, 798, 799, 760 witness.
Each batch needs its own compile and axiom check.
No label change is earned by a restatement alone.
