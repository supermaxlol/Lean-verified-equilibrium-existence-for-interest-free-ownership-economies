# Supplied-vs-derived boundary audit: viable trajectory existence is not endogenous equilibrium selection

## 1. Verdict

A viable trajectory, a stationary state, an optimal plan at supplied prices or
returns, and a decentralisation conditional on supplied Euler supergradients are
four different statements. None of them, alone or by mere conjunction of their
statements as currently quantified, is the statement that an endogenous
equilibrium chooses that trajectory.

The exact boundary is this. In the published base, the integrated economy of
Stage 1028 takes the aggregate saving share `s`, the household saving fractions
`κ_i`, and the non-labour incomes `m_i` as fields of the economy object.
Stage 1106 derives `s = s*` only at a stationary state and explicitly does not
pin `κ_i`. Stage 1107 derives `m_i` as dividend income only at that stationary
state, at `s = s*`, with `κ_i` still supplied. Stage 1116 derives the log
owner's rule for an arbitrary supplied positive return sequence. Stage 1117
feeds the economy-generated return path into that rule for aggregate owners,
but still takes `m_i` as supplied, lets workers consume their pay, does not
carry the share-and-issuance mechanics along the path, and does not prove
convergence for partial depreciation. Stage 1118 is Markov and
full-depreciation. Stage 1119 decentralises a representative path only when
Euler supergradients and transversality are supplied as hypotheses; existence
of those supergradients for the general planner optimum is explicitly open.

In drafts 1417–1616, none of the seven base results below is directly imported
or composed. The drafts are, by their own headers, separate stated-number or
bridge/interface layers with neighbouring draft stages prose-cited only. A small
number touch the boundary indirectly through a neighbouring landed result.
The rest drop these theorems and supply, in their place, shares, prices,
profit or surplus pools, consumption shares, demands and supplies, allocations,
buffers, or viability margins as stated numbers. Consequently the joint
endogenous fixed point formulated in §6 is not presently discharged by
1417–1616, and no draft capstone in 1499–1516 or 1587–1596 may be read as
proving it.

Status of this audit: **PARTIAL as economics, exact as a boundary statement.**
Every base theorem named below is proved as stated in its file. The open part
is composition: one object at which household choice, firm choice, issuance,
ownership transition, derived dividends and wages, market clearing,
finance/institution consistency, and infinite viability hold simultaneously,
with the quantities that are currently supplied becoming outputs of that same
object.

## 2. Exact base theorems, signatures, and supplied parameters

File paths are relative to the published formal library. Signatures are given
with implicit binders shown where they carry supplied quantities.

### 2.1 Stage 1028 — `EndToEnd.lean`

```lean
theorem EndToEnd.productive_ownership (V : e.Valid) (hl : e.lam < 1) :
    OutputDerived e ∧ UniqueEquilibrium e ∧ IssuanceFinances e ∧
      StationaryUnique e ∧ GlobalConvergence e ∧ ShareFloor e ∧
      PatientRamsey e ∧ BalancedGrowth e ∧ StationaryPlanner e ∧
      RepresentativePlanner e
```

The ten components are the definitions `EndToEnd.OutputDerived`,
`UniqueEquilibrium`, `IssuanceFinances`, `StationaryUnique`,
`GlobalConvergence`, `ShareFloor`, `PatientRamsey`, `BalancedGrowth`,
`StationaryPlanner`, and `RepresentativePlanner`, proved respectively by
`outputDerived`, `uniqueEquilibrium`, `issuanceFinances`, `stationaryUnique`,
`globalConvergence`, `shareFloor`, `patientRamsey`, `balancedGrowth`,
`stationaryPlanner`, and `representativePlanner` in the same file.

The economy `e : ProductiveOwnershipEconomy I` (Stage 1024,
`ProductiveOwnershipEconomy.lean`) has fields

```lean
μ φ m κ : I → ℝ;  i0 : I;  A α δ s lam g K0 : ℝ;  x0 : I → ℝ
```

and `e.Valid` imposes only bounds and sign conditions, including
`0 < e.κ i`, `0 ≤ e.m i`, `e.m e.i0 = 0`, `0 < e.s < 1`, `0 < e.δ < 1`,
`0 ≤ e.lam ≤ 1`, `0 < e.K0`, and `Simplex e.x0`. Validity does not make `s`,
`κ_i`, or `m_i` optimal, derived, or consistent with household intertemporal
choice. The file header states this without qualification: saving is the
constant share `s`, and the fractions `κ_i` and incomes `m_i` are given
numbers; the fixed point that makes them the outcome of the households'
intertemporal problems at equilibrium prices is not built.

Two of the ten components are additionally conditional in a way that matters
for the boundary. `PatientRamsey e` and `StationaryPlanner e` are quantified
over `β` with the hypothesis `e.s = LabourConverge.sstar e.α β e.δ`; they do
not derive that equality inside Stage 1028. `RepresentativePlanner e` is
quantified over a representative path `k` satisfying its Euler equation and
transversality condition as hypotheses. `UniqueEquilibrium e` is uniqueness of
the equilibrium of the supplied-parameter economy, not uniqueness of an
equilibrium in which `s`, `κ`, and `m` are themselves chosen. The
`λ = 1` boundary is negative: the transfer-free case loses the share floor and
the unique split.

### 2.2 Stage 1106 — `HouseholdSaving.lean`

```lean
theorem HouseholdSaving.saving_pinned
    {μ m φ κ : I → ℝ} {A α s δ lam K L w r γ : ℝ} {ℓ x : I → ℝ}
    (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) (hs : 0 < s)
    {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ) :
    β * (1 - δ + r) = 1 ↔ s = LabourConverge.sstar α β δ
```

where `LabourConverge.sstar α β δ = α * β * δ / (1 - β * (1 - δ))`
(`LabourConverge.lean`). Companion results are
`HouseholdSaving.stationary_rent` (`r = α * δ / s` at a stationary state),
`HouseholdSaving.constant_plan_optimal` (at constant `R, w` with `β * R = 1`,
the constant-holdings plan with hours `hoursAt R w φ a0` is optimal among
no-borrowing plans from `a0`), and `HouseholdSaving.aggregate_consumption`
(`(r - δ) * K + w * L = (1 - s) * output A α K L` at a stationary state).

Supplied: the whole stationary object `S`, including `s`, `κ`, and `m`; the
discount factor `β`; and, in `constant_plan_optimal`, constant prices `R, w`
with `β * R = 1` assumed. Derived: the equivalence between the household
Euler condition at the stationary state and `s = s*`. Not derived: saving
along a non-stationary transition; the fractions `κ_i`, which the header
states are not pinned because at `β * R = 1` every constant holding is
optimal, so any stationary split is consistent with choice; and `m_i`, which
enters `S` as an argument. Stage 1106 is therefore a stationary pinning of
`s`, not a derivation of the ownership split or of dividend income in hours.

### 2.3 Stage 1107 — `DividendHours.lean`

```lean
theorem DividendHours.labour_fixed [Nonempty I] {w : ℝ} (hw : 0 < w)
    {μ φ θ : I → ℝ} (hμ : ∀ i, 0 < μ i) (hφ : ∀ i, 0 < φ i)
    (hθ : ∀ i, 0 ≤ θ i) :
    ∃! L : ℝ, 0 < L ∧ supply w μ φ θ L = L

theorem DividendHours.dividend_equilibrium [Nonempty I]
    {μ φ κ : I → ℝ} {A α δ lam β : ℝ}
    (hμ : ∀ i, 0 < μ i) (hφ : ∀ i, 0 < φ i) (hκ : ∀ i, 0 < κ i)
    (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ K L w r γ : ℝ, ∃ ℓ x m : I → ℝ,
      IsStationary μ m φ κ A α (LabourConverge.sstar α β δ) δ lam K L w r γ ℓ x ∧
      (∀ i, m i = (r - δ) * (x i * K) / μ i) ∧
      (∀ i, ℓ i = lopt w (m i) (φ i)) ∧
      β * (1 - δ + r) = 1
```

Supplied: masses, leisure weights, saving fractions `κ_i > 0`, technology,
depreciation with `0 < δ < 1`, sold fraction `λ < 1`, and a common discount
factor `β`; the saving share is set to `s*` in the statement, not chosen by a
further fixed point. Derived: existence of a stationary equilibrium in which
`m_i` is exactly type `i`'s dividend income, hours are optimal at that
income, labour is the unique fixed point of `supply`, and the Euler condition
holds. Not derived: dividend income in the hours decision along the
transition; the `κ_i` themselves; heterogeneous patience; and any
non-stationary ownership transition. The wage-only type with `m_i0 = 0` from
the Stage 1024 economy is dropped here, since with `λ < 1` every type holds a
positive share and therefore has dividend income. That is a change of regime
between Stage 1028's economy object and Stage 1107's stationary object, and a
joint capstone must state which regime it is in rather than silently
identifying the two.

### 2.4 Stage 1116 — `OwnerTransition.lean`

```lean
theorem OwnerTransition.policy_optimal {R : ℕ → ℝ} (hR : ∀ t, 0 < R t)
    {β W0 : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hW0 : 0 < W0)
    {W c : ℕ → ℝ} (P : Plan R W0 W c) {U U' : ℝ}
    (hU : Tendsto (fun n => ∑ t ∈ range n, β ^ t * Real.log (polC β W0 R t))
            atTop (𝓝 U))
    (hU' : Tendsto (fun n => ∑ t ∈ range n, β ^ t * Real.log (c t))
            atTop (𝓝 U')) :
    U' ≤ U
```

with `Plan R W0 W c` requiring `W 0 = W0`,
`W (t+1) = R (t+1) * (W t - c t)`, `0 < c t`, and `c t ≤ W t`;
`polW β W0 R t = β ^ t * D R t * W0`; and
`polC β W0 R t = (1 - β) * polW β W0 R t`. Companion results are
`policy_plan`, `policy_euler`, `budget`, and `gain_bound`.

Supplied: the entire gross return sequence `R`, required only to be positive;
initial wealth `W0`; and `β`. There is no labour income, no wage, no firm, no
issuance, no ownership split, and no market clearing in this statement.
Derived: for log utility and no borrowing, consuming `1 - β` of wealth and
carrying `β` of wealth is optimal against every feasible plan, for every
positive return path. This is optimality *at* supplied returns. It does not
show that the returns an economy generates are the returns at which the
resulting saving finances that economy's investment and next ownership split;
that consistency is a separate fixed-point condition.

### 2.5 Stage 1117 — `OwnerSavingPath.lean`

The owner path and its return path are

```lean
Ko μ m φ A α β δ K0 0 = K0
Ko μ m φ A α β δ K0 (t+1) =
  β * (1 - δ + rk μ m φ A α (Ko μ m φ A α β δ K0 t)) * Ko μ m φ A α β δ K0 t
Rk μ m φ A α β δ K0 t = 1 - δ + rk μ m φ A α (Ko μ m φ A α β δ K0 t)
```

where `rk` and `Yk` use labour `Leq μ m φ A α K`. The headline results are
`owner_wealth` and `owner_cons` (the path is the Stage 1116 rule at the
generated return path `Rk`), `owner_optimal` (no owner plan beats it at that
return path), `saving_share`

```lean
Ko … (t+1) = (α * β - (1 - β) * (1 - δ) * K / Y) * Y + (1 - δ) * K,
```

`full_depreciation` (at `δ = 1`, next capital is `α * β * Y`),
`share_eq_sstar_iff` (for `δ < 1`, the implied share equals `s*` exactly at
the stationary capital–output ratio), and `rule_iff` with
`constant_share_negative` (a constant saving share agrees with the owners'
rule at two dates only if the capital–output ratio is the same at both).

Supplied: `μ, m, φ` through the standing hypothesis
`Hyp μ m φ A α i0` and through `Leq μ m φ A α K`; technology `A, α`;
patience `β`; depreciation `δ ≤ 1`; and `K0 > 0`. In particular `m_i` remains
supplied along the whole transition, so dividend income inside the hours
decision along the path is not derived here; the header lists linking `m_i`
to owners' dividends along the path as not claimed. Workers consume their
pay: there is no worker saving and no derivation of `κ_i`. The share and
issuance mechanics of the integrated economy are not carried along this path,
investment can be negative when capital starts high, and convergence of the
owner path to the stationary state for `δ < 1` is not claimed. The saving
share is non-constant in transition whenever `δ < 1` and `K / Y` moves, which
is exactly why Stage 1028's constant `s` cannot be identified with chosen
saving off the stationary state. Stage 1117 is the closest base result to an
endogenous transition, and its own header marks it **PARTIAL** for precisely
the reasons above.

### 2.6 Stage 1118 — `StochasticOptimal.lean`

Setting: finitely many Markov states with kernel `P`, productivity `Z s > 0`,
output `Yo Z α s k = Z s * k ^ α`, log utility, and a history-dependent saving
fraction `σ h ∈ (0, 1)`. Headline results are `B_exists` (the state part `B`
of the value exists uniquely), `bellman_le` and `bellman_eq`, `val_le`,
`limit_le`, and `policy_attains` (the constant fraction `α * β` meets
transversality and attains the value `V α β B s k`).

Supplied: the kernel `P` with `Stochastic P`, productivity `Z`, `α`, `β`, and
in `bellman_eq`, `val_le`, `limit_le`, and `policy_attains` the hypothesis
`hB : TB P Z α β B = B`, which `B_exists` can discharge but which is a
hypothesis of those theorems as stated. Depreciation is full by construction:
next capital is the saved fraction of current output, with no surviving
capital term. There is no labour, wage, dividend, ownership split, issuance,
firm investment choice separate from the saving fraction, or market clearing.
Optimality is against plans meeting transversality; plans violating
transversality, partial depreciation `δ < 1`, and other utility levels are
explicitly not claimed. Stage 1118 therefore does not supply a stochastic
joint equilibrium, and its constant share `α * β` must not be carried into a
partial-depreciation transition, where Stage 1117 shows the chosen share
moves with `K / Y`.

### 2.7 Stage 1119 — `ConcaveDecentral.lean`

```lean
theorem ConcaveDecentral.household_optimal (β : ℝ) (hβ : 0 ≤ β)
    (u : ℝ → ℝ) (R w a a' d c' : ℕ → ℝ)
    (h0 : a' 0 = a 0) (ha' : ∀ t, 0 ≤ a' t)
    (hle : ∀ t, c' t ≤ hcons R w a' t)
    (hsg : ∀ t, u (c' t) ≤ u (hcons R w a t) + d t * (c' t - hcons R w a t))
    (hd : ∀ t, 0 ≤ d t) (heu : ∀ t, d t = β * R (t+1) * d (t+1))
    (htvc : Tendsto (fun T : ℕ => β ^ T * d T * a (T+1)) atTop (𝓝 0))
    (U U' : ℝ) (hU : …) (hU' : …) : U' ≤ U

theorem ConcaveDecentral.planner_is_equilibrium {α A δ β : ℝ} (hβ : 0 ≤ β)
    (u : ℝ → ℝ) {k d : ℕ → ℝ} (hk : ∀ t, 0 < k t)
    (hsg : ∀ t x, 0 ≤ x → u x ≤ u (cons α A δ k t) + d t * (x - cons α A δ k t))
    (hd : ∀ t, 0 ≤ d t)
    (heu : ∀ t, d t = β * Rp α A δ k (t+1) * d (t+1))
    (htvc : Tendsto (fun T : ℕ => β ^ T * d T * k (T+1)) atTop (𝓝 0)) … :
    U' ≤ U ∧ ∀ t, hcons (Rp α A δ k) (wp α A k) k t = cons α A δ k t

theorem ConcaveDecentral.equilibrium_is_planner … (same hsg, hd, heu, htvc) … :
    U' ≤ U

theorem ConcaveDecentral.equilibrium_is_optimum (P : Model) …
    {k d : ℕ → ℝ} (hkf : k ∈ feasibleInf P.α P.A P.δ P.K0) (hk : ∀ t, 0 < k t)
    (hsg : …) (hd : …) (heu : …) (htvc : …) :
    (k is optimal among feasibleInf) ∧ (the optimum is unique) ∧
      ((¬ ∀ t, k t = P.K0) ↔ pol P (proj P.K0) ≠ P.K0)
```

Supplied: the utility `u`, the path `k` (or holdings `a`), the supergradient
sequence `d`, and the three hypotheses that do the work — `hsg`
(supergradient inequality at the path's consumption), `heu` (Euler equation
for the supergradients at the path's own prices `Rp`, `wp`), and `htvc`
(transversality). Prices are derived from the supplied path `k`, which is a
genuine advance over supplied prices, but the path and its supporting
supergradients are not derived. The header is explicit: status **PARTIAL**;
that the bounded strictly concave optimum has such supergradients, an
envelope theorem at an interior optimum, is not proved; existence of Euler
supergradients and interiority are not claimed; and the endogenous labour and
share dynamics of the integrated economy are not claimed. Stage 1119 is a
conditional decentralisation theorem for a representative economy. It is not
an existence theorem for a many-household equilibrium with derived `κ_i`,
`m_i`, issuance, and ownership transition.

## 3. Supplied-vs-derived table

| Quantity | Stage 1028 | 1106 | 1107 | 1116 | 1117 | 1118 | 1119 | Joint capstone must |
|---|---|---|---|---|---|---|---|---|
| Aggregate saving share `s` / `s_t` | Supplied field `e.s`, constant | Pinned: Euler at stationary state iff `s = s*` | Set to `s*` in statement | Implied by `β` carry rule at supplied `R` | Derived path share `αβ − (1−β)(1−δ)K/Y`, non-constant if `δ<1` | Derived constant `αβ`, full depreciation only | Not present; representative path supplied | Derive `s_t` from household choice at equilibrium prices every date; recover `s*` only at stationary state |
| Household fractions `κ_i` | Supplied field `e.κ`, `κ_i > 0` | Supplied; explicitly not pinned | Supplied `κ_i > 0` | Absent (one owner) | Absent (aggregate owners; workers consume pay) | Absent | Absent | Derive ownership transition from household portfolio/saving choices, or prove the `κ` mechanism is the reduced form of those choices; state heterogeneity assumptions |
| Non-labour income `m_i` / `m_{i,t}` | Supplied field `e.m`, `m_i0 = 0` | Supplied in `IsStationary` | Derived at stationary state: `m_i = (r−δ)x_iK/μ_i` | Absent (no labour income) | Supplied through `Hyp μ m φ` and `Leq μ m φ` along transition | Absent | Absent (wage `wp` only, representative) | Derive `m_{i,t}` as dividends (and any transfers) at every date and feed it into hours |
| Return sequence `R_t` | Derived rent path at supplied `s, κ, m` | Stationary `R = 1−δ+r`, Euler assumed for pinning | Stationary, `β(1−δ+r)=1` derived | Supplied arbitrary positive `R` | Generated `Rk` from owner path, at supplied `m` | Implicit in production, full depreciation | Derived from supplied path `k` via `Rp` | Derive `R_t = 1−δ+r_t` from firm/technology/market clearing at the same state households optimise against |
| Wages `w_t`, dividends | Derived at supplied parameters; dividends plus wages exhaust output | Stationary aggregate consumption identity | Stationary wage and dividend income consistent | Absent | Wage inside `Leq` at supplied `m`; dividends not fed to hours | Absent | Wage `wp` from supplied `k`; no dividend split | Derive both from production and ownership at every date; income exhaustion as a conclusion, not an input |
| Labour / hours `ℓ_{i,t}`, `L_t` | Optimal at supplied `m_i` | Constant-plan hours at `βR=1` | Optimal at derived stationary `m_i`; unique `L` fixed point | Absent | `Leq` at supplied `m` | Absent | Absent | Derive from household problem with derived dividend income, jointly with `L_t` clearing |
| Ownership shares `x_{i,t}` | Derived transition at supplied `κ, λ, s`; floor if `λ<1` | Stationary split consistent with any `κ` at `βR=1` | Stationary split from supplied `κ` mechanism | Absent | Absent | Absent | Absent | Derive next shares from issuance, grants, purchases/saving choices; floor and ordering as conclusions under stated `λ` regime |
| Issuance `γ_t`, unit price, investment finance | Derived: price `(1−δ)K_t`, `p_tγ_t` = investment, at supplied `s` | Stationary only | Stationary `γ` in `IsStationary` | Absent | Not carried; investment can be negative | Absent | Absent | Derive issuance from firm investment and household demand for units; non-negative investment or explicit disposal regime; price consistency |
| Firm production / investment | Technology and factor prices at supplied parameters; zero profit | Rent identity | Stationary consistency | Absent | Capital law defined by owner rule, not a separate firm optimum | Saving fraction is the investment decision | Planner feasibility only | Derive production, factor demand, and investment from firm optimisation at equilibrium prices, or prove the reduced form equals that optimum |
| Supergradients `d_t`, Euler, transversality | Representative Euler + transversality hypothesised in `RepresentativePlanner` | Euler equivalence at stationary state | Euler at stationary state derived | Euler for log policy derived at supplied `R` | Euler inherited from 1116 at generated `Rk` | Bellman/transversality for `αβ` rule | `d`, `hsg`, `heu`, `htvc` supplied as hypotheses | Derive supergradients from interior optimum (envelope) or restrict to log/CRRA where they are explicit; transversality as conclusion under stated conditions |
| Viability / infinite horizon | Unique infinite equilibrium and convergence at supplied parameters | Stationary | Stationary | Infinite-horizon optimality at supplied `R` | Infinite owner path; convergence for `δ<1` open | Infinite-horizon value under shocks, full depreciation | Infinite representative path, conditional | Show the equilibrium path itself lies in the viability kernel and stays there; viability of some other trajectory does not suffice |
| Uniqueness | Unique at supplied `s, κ, m`, `λ<1`; fails at `λ=1` | `s` unique given `β`; split not unique | Unique stationary `L`; split from supplied `κ` | Unique log policy at supplied `R` | Path defined recursively; no joint uniqueness | Unique value state part `B`; optimal fraction `αβ` | Unique planner optimum conditional on `d` hypotheses | State the exact hypotheses under which the joint fixed point is unique; unconditional uniqueness is false (see §7) |

## 4. Mapping into drafts 1417–1616: compose, bridge, or drop

### 4.1 Direct composition: none

Across the 197 draft Lean files in `drafts-1417-1466` (47),
`drafts-1467-1516` (50), and `drafts-1517-1616` (100), there is no import of
`EndToEnd`, `HouseholdSaving`, `DividendHours`, `OwnerTransition`,
`OwnerSavingPath`, `StochasticOptimal`, or `ConcaveDecentral`, and no citation
of `productive_ownership`, `saving_pinned`, `dividend_equilibrium`,
`labour_fixed`, `policy_optimal`, `owner_optimal`, `saving_share`,
`constant_share_negative`, `policy_attains`, `planner_is_equilibrium`,
`equilibrium_is_planner`, or `equilibrium_is_optimum`. The single textual
mention of any of the seven modules is in the overlap paragraph of Stage 1557,
which names `HouseholdSaving` as landed work that already derives household
decisions; the result actually cited whole in that file is
`HouseholdPlan.cons_eq`, and its supplied quantities are income, saving, and
the return, wage, hours, and asset paths in the cited leg. A prose mention in
an overlap paragraph is not composition, and it does not discharge any part of
the boundary.

This is consistent with the draft headers themselves: neighbouring draft
stages are prose-cited only and not imported, each file is a separate draft not
integrated into the formal library, and the standard status paragraph states
that derivation of the supplied quantities from earlier stages and integration
with neighbouring stages are not yet joined. The audit finding is therefore
not that the drafts claim the joint fixed point and fail; it is that they do
not claim it, and must not be cited as if the conjunction of their stated
layers were that fixed point.

### 4.2 Indirect bridges: four files touch the boundary, none crosses it

* **Stage 1573** (`1573_RetainedEarningsAndDistributionChoice.lean`) imports
  `StationaryDividendEquilibrium` and cites `equilibrium_exists_unique` whole
  as its `cited_leg`. That landed result packages Stage 1107's stationary
  dividend equilibrium with Stage 1106's pinning. But Stage 1573's own layer
  supplies surplus and its retained, distributed, and reserve allocations, and
  derives only the allocation residual and exhaustion. It does not feed the
  stationary `s*`, `m_i`, or `κ_i` into a transition, and its header states
  that the supplied allocation is not claimed optimal or an equilibrium
  choice. Classification: **bridge to 1106/1107 at the stationary state;
  supplied allocation layer on top.**
* **Stage 1593** (`1593_StationaryReproductiveEquilibrium.lean`) imports
  `ReproductionEquilibrium` and cites `ReproductionEquilibrium.sstar_lt_one`.
  Supplied: `α, β, δ` in range and stationary capacity quantities. Derived:
  the stationary saving share is below one and a capacity threshold. Its
  header explicitly does not claim existence or uniqueness of a full
  stationary reproductive equilibrium of the joint system. Classification:
  **bridge to the `s*` bound only; `saving_pinned` and `dividend_equilibrium`
  dropped.**
* **Stages 1560 and 1566** (`1560_DecentralisedPriceCoordination.lean`,
  `1566_CoordinationCompatibilityTheorem.lean`) import
  `DecentralisedEquilibriumImplementation`, citing
  `implementing_price_exists_unique` and `clearing_price_compatibility`
  respectively. That landed module in turn rests in part on Stage 1119's
  `ConcaveDecentral.equilibrium_is_planner`. But neither draft supplies or
  derives Euler supergradients, an interior optimum, household saving, or
  ownership transition: Stage 1560 supplies demand and supply and derives
  excess-demand accounting; Stage 1566 supplies household consumption, firm
  investment, and available output and derives joint-feasibility slack, with
  its own NEGATIVE that individually feasible choices need not be jointly
  feasible. Classification: **indirect bridge toward 1119's implementation
  neighbourhood; the supergradient hypotheses of 1119 remain exactly as
  supplied there and are not discharged.**
* **Stages 1557 and 1565** cite `HouseholdPlan.cons_eq` and
  `HouseholdBestResponseCorrespondence.portfolioBR_interval`. Stage 1557
  supplies income and saving; Stage 1565 supplies the chosen value, the best
  attainable value, and portfolio returns and funds. Neither derives saving
  from preferences at equilibrium returns, and Stage 1565 explicitly does not
  claim uniqueness of equilibrium. Classification: **household-accounting and
  best-response-gap bridges; 1116/1117 dropped.**

No draft imports a stochastic-optimality result: Stage 1601 imports
`StochasticEconomy` and supplies a transition kernel and ordered
state-contingent quantities. Stage 1118's `policy_attains` is therefore
dropped everywhere in 1417–1616, including in the stochastic Formula and TEER
stages (1500, 1601).

### 4.3 Post-wage drafts 1417–1466: supplied shares, prices, pools, and saving rate

The post-wage layer repeatedly supplies exactly the quantities the boundary
requires to be derived. Stage 1427 supplies wage, dividends, rent, transfers,
consumption, and saving. Stage 1430 supplies taste weights, prices, ownership
share, profit, and a **saving rate**, and derives a one-period budget split;
its header states that optimisation deriving the demand form and the
intertemporal saving motive are not yet joined. Stage 1431 supplies shares,
profit, taste weights, and prices, with supply defined as aggregate demand for
the clearing statement, and explicitly does not claim that clearing prices
exist. Stages 1437–1441 supply output, dividend/rent/transfer pools,
consumption and investment shares, price and physical supply, and household
floors; Stage 1441 states that no prices, preferences, technology, or firm
problem is supplied in that layer. Stages 1447–1451 supply distributable
surplus, owner shares, group sizes, floors, administration costs, and sector
shares. Stages 1452–1462 supply recognised value, claimant shares, escrow
balances, voting weights, thresholds, losses, and transmission coefficients.
The capstones 1446 and 1465 supply the union of these stated quantities.

Classification for 1417–1466 as a whole: **all seven base theorems dropped.**
There is no `s_t` derived from household choice (the Stage 1430 saving rate is
an input, and no draft distinguishes the constant `s` of Stage 1028 from the
moving share of Stage 1117), no `κ_i` mechanism, no `m_{i,t}` derived from
dividends in hours, no return sequence generated by the economy and fed back
into saving, and no supergradient or transversality condition anywhere in the
range. Post-wage viability in these drafts is viability of stated pools and
floors, not equilibrium selection.

### 4.4 Full Formula drafts 1467–1516: supplied margins, buffers, and inclusions

Stages 1467–1498 supply measured component values, layer error magnitudes,
domain/successor/floor margins, buffers and thresholds, regime margins at
matched primitives, valuations and reconciled values, detachment rates and
delays, organ weights, ownership shares and shocks, power levels, and
prediction errors. Stage 1497 supplies canonical state components through
landed accessors and derives a component total. Stage 1498 supplies the
ownership dividend, a stated floor, and zero wage income. Stage 1499 supplies
stated output, stated upkeep, and the regime kernel inclusion, and derives
surplus threshold and membership transport; its header states that nesting is
the supplied inclusion transported, not a derived nesting in a measured
economy. Stages 1500–1510 supply survival probabilities, governance menus as
stated sets, stated capital and compute capacity, buffer sequences, redesign
maps, emergence indices, valuation factors, and ledger scores. Capstones
1511, 1512, and 1516 supply finite-horizon buffers, detachment bounds, kernel
inclusion legs, an all-horizons non-negative buffer sequence, state buffer,
decision-architecture enlargement, and transition drift.

Classification for 1467–1516 as a whole: **all seven base theorems dropped.**
Kernel non-emptiness, buffer positivity, and inclusion transport are
statements about supplied sets, margins, and sequences. They show that a
viable region or trajectory can be described; they do not show that household
and firm choices at derived prices generate a transition staying in that
region. In the language of the formula, `Γ(S_t)` is supplied as margins,
weights, scores, or a stated redesign map, not derived as the joint best
response of households, firms, issuers, and institutions at `p*(S_t)`. The
economic content of `Γ` is precisely the missing fixed point.

### 4.5 TEER drafts 1517–1616: supplied totals, allocations, demands, and margins

Stages 1517–1536 supply typed totals by actor, asset, rights, claim, rule, and
financial-stock kind; successor totals and upkeep; sector outputs, owner
shares, and needs; technical coefficients, gross output, and final demand;
capacity totals; gross outputs and uses; depreciation by cause and
investment; maintenance inputs and free cash; conversion totals; sector
stocks and replacements; reproduction quantities; and physical buffers.
Stage 1543, the issuance stage, supplies existing units, newly issued units,
and the issuance parameters in its cited leg, and derives old/new fractions
and dilution; its header does not claim issuance is priced fairly, that new
units correspond to real capital formation, or that dilution is compensated.
That is the exact point at which Stage 1028's `IssuanceFinances` and Stage
1117's missing issuance mechanics would have to be composed, and they are not.
Stages 1544–1556 supply initial shares, recognised quantities, unit prices,
claim amounts, asset values, produced quantities, evidence counts, admission
quantities, contestation factors, contract shares and payoffs, waterfall
capacities, dispute amounts, and owed/settled amounts.

Stages 1557–1566 are the coordination milestone and are covered in §4.2;
additionally Stage 1558 supplies profit, investment, depreciation, and capital
rather than deriving firm investment from prices and technology, Stage 1563
supplies sector demands and supplies and derives clearing accounting, and
Stage 1564 supplies deviation benefit and penalty. Stages 1567–1586 supply
account inflows/outflows, balance-sheet components, payment instruments,
liquidity needs and reserves, present values, finance raised against a funding
requirement, surplus allocations (1573, §4.2), claim amounts, resolution
costs, required finance, rule quality, enforcement capacity, legitimacy
margins, institutional budgets and costs, sanctions, voting shares, payoff
comparisons, ownership shares and thresholds, capture shares, and recovery
quantities. Stage 1571 is the only draft in the range whose text touches
transversality, through its cited intertemporal-budget leg; it supplies
initial wealth and present values of income and spending and does not derive
supergradients or an Euler equation for a planner optimum.

Stages 1587–1596 supply physical, financial, institutional, and coordination
margins; successor margins; current and successor margins with shock size;
candidate, kernel, and outside margins; margins at a candidate state; a dated
net-flow sequence, reserve, and all-horizon cumulative non-negativity;
stationary parameters and capacity quantities (1593, §4.2); a gap sequence and
contraction bound; leg margins; and two leg-margin states with dominance.
Stage 1592's cited leg is a reserve criterion, and its header does not claim
that physical, financial, institutional, and coordination legs are jointly
discharged. Stage 1596 composes joint-leg transport under margin dominance
and does not claim the joint propositions are proved in a fully specified
reference economy. Stages 1597–1616 supply sector networks, ownership weights,
formation costs and returns, technology parameters, stochastic kernels,
natural-capital stocks, wage and ownership shares, architecture systems,
dependency relations, calibration observables, experiment specifications,
sensitivity parameters, and release evidence.

Classification for 1517–1616 as a whole: **1028, 1116, 1117, and 1118 dropped;
1106/1107 bridged only at the stationary state through 1573 and the `s*` bound
through 1593; 1119 touched only indirectly through 1560/1566, with its
supergradient hypotheses undischarged.** Nowhere in the range is `s_t` derived
along a transition, `κ_i` derived from household choices, `m_{i,t}` derived
from dividends and fed into hours off the stationary state, a generated return
sequence fed back into saving and issuance, or a supergradient sequence derived
from an interior optimum.

## 5. Where the supplied quantities remain supplied in the drafts

For direct use in revision, the residual supplied quantities are:

* **`s` / saving rate:** supplied as a saving rate in Stage 1430; as
  consumption and investment shares in Stages 1437, 1438, 1441, and 1446; as
  retained/distributed/reserve allocations of supplied surplus in Stage 1573.
  The moving share `αβ − (1−β)(1−δ)K/Y` of Stage 1117 appears nowhere, so no
  draft can distinguish stationary pinning from transition choice.
* **`κ_i` / ownership fractions:** supplied as ownership shares, owner shares,
  sector shares, claimant shares, voting weights, and ownership weights
  throughout 1417–1466 and 1517–1616 (for example Stages 1431, 1447–1451,
  1453, 1456, 1457, 1526, 1537, 1542–1546, 1563, 1582, 1598, 1603, 1604).
  No draft derives the transition of shares from household saving or portfolio
  choice; Stage 1543 derives dilution fractions from supplied unit counts.
* **`m_i` / dividend income in hours:** supplied as dividend, rent, and
  transfer pools or amounts in Stages 1427, 1437–1441, 1446, 1465, and 1498,
  and as entitlements by source in Stage 1540. No draft states
  `m_{i,t} = (r_t − δ) x_{i,t} K_t / μ_i` off the stationary state or feeds it
  into an hours decision; Stage 1107's stationary identity is not composed.
* **Returns `R_t`:** supplied as portfolio returns and funds in Stage 1565 and
  as return/wage/hours/asset paths in Stage 1557's cited leg; elsewhere
  returns appear as stated rates or not at all. No draft generates `R_t` from
  technology, labour, and capital and then proves household saving optimal at
  that same sequence while issuance finances the implied investment.
* **Supergradients `d_t`, Euler, transversality:** absent from 1417–1516
  entirely; present in 1517–1616 only through cited legs (1571) and the
  implementation neighbourhood of 1560/1566. No draft states `hsg`, `heu`, or
  `htvc` for its own economy, and none derives `d_t` from an interior optimum.
  Any decentralisation language in the drafts is therefore conditional in
  exactly Stage 1119's sense, whether or not the condition is repeated.
* **Prices:** supplied in Stages 1430, 1431, 1438, 1452–1454, 1544, 1547, and
  as demand/supply pairs in Stages 1560 and 1563. Clearing at supplied prices,
  or with supply defined as aggregate demand, is accounting, not price
  existence.
* **Viability margins and buffers:** supplied throughout 1467–1516 and
  1587–1596. Positive supplied margins derive a positive weakest margin; they
  do not derive that equilibrium choices keep margins positive.

## 6. Joint endogenous fixed-point capstone requirement

The requirement below is to be discharged inside the existing numbering, in
the Formula capstone range 1499–1516 and the TEER capstone range 1587–1596,
using the existing TEER legs 1543 (issuance), 1557–1566 (coordination),
1571–1573 (intertemporal budget and distribution), and 1587–1596 (viability)
as the places where the corresponding equations are stated. No new stage
numbers are introduced. The base theorems of §2 are to be composed or bridged
by exact name; the reduced forms they already prove are not to be re-derived,
and no parallel definition of the economy, kernel, or transition is to be
introduced.

### 6.1 Statement required

Fix primitives only: household types with masses `μ_i`, leisure weights
`φ_i`, discount factors `β_i` (with the common-`β` case stated as a special
case, since Stages 1106, 1107, and 1117 use a common `β`), utility class,
technology, depreciation `δ`, sold fraction `λ` with its regime stated
(`λ < 1` for floor and uniqueness claims; `λ = 1` treated by the negative
results), institutional and finance rules, and initial state
`S_0 = (K_0, x_0, institutional/financial state)`. The quantities `s_t`,
`κ_{i,t}` or their reduced-form successors, `m_{i,t}`, `R_t`, `w_t`, `r_t`,
dividends, issuance, and supergradients are **not** primitives of the
capstone.

Required: under hypotheses stated in the theorem (see §6.3), there exists a
unique triple `(S*, a*, p*)` — a state path `S* = (S*_t)`, an action path
`a* = (a*_t)`, and a price path `p* = (p*_t)` — such that at every date `t`:

1. **Household optimality.** Each type's consumption, hours, saving, and
   ownership/portfolio choice in `a*_t` solves its intertemporal problem at
   prices `p*`, with non-labour income derived in clause 5, no-borrowing or
   the stated borrowing regime, Euler equation, and transversality. In the
   log case this clause is discharged by composing
   `OwnerTransition.policy_optimal` at the equilibrium return sequence and
   the hours optimality used in `DividendHours.dividend_equilibrium`,
   generalised to dated `m_{i,t}`; in the general concave case by
   `ConcaveDecentral.household_optimal` together with derived supergradients
   (clause 9).
2. **Firm optimality.** Production, labour and capital demand, maintenance,
   and investment in `a*_t` solve the firm problem at `p*`, or the reduced
   form used is proved equal to that optimum. Factor prices satisfy the
   technology's marginal conditions, of which
   `HouseholdSaving.rent_capital` and the wage/rent definitions behind
   `OwnerSavingPath.rk` and `Yk` are the existing instances.
3. **Issuance finances investment and next ownership.** New units issued,
   their unit price, grants under the stated `λ` regime, and household
   purchases of units satisfy: issuance proceeds plus retained funds equal
   investment expenditure; next ownership shares `x*_{t+1}` are exactly the
   shares resulting from prior holdings, purchases implied by clause 1,
   issuance, and grants; and investment is non-negative or the disposal
   regime for negative investment is stated and priced. This clause composes
   `EndToEnd.IssuanceFinances` at the equilibrium parameters and closes the
   gap Stage 1117 leaves open, where share and issuance mechanics are not
   carried along the owner path. Stage 1543's dilution accounting is the
   interface, with unit counts now derived rather than supplied.
4. **Saving consistency.** The aggregate saving share implied by clause 1
   equals the share financing clause 3 at every date. Off the stationary
   state with `δ < 1` this share is the moving share of
   `OwnerSavingPath.saving_share`, not a constant; `constant_share_negative`
   is the NEGATIVE forbidding a constant-share restatement in transition. At
   a stationary state the clause reduces to `HouseholdSaving.saving_pinned`
   and `s = s*`.
5. **Derived dividends and wages.** `w*_t` and `r*_t` are the factor prices of
   clause 2; dividend income is `m*_{i,t} = (r*_t − δ) x*_{i,t} K*_t / μ_i`
   plus any explicitly modelled transfers, at every date, and is the income
   entering clause 1's hours decision. At a stationary state this reduces to
   `DividendHours.dividend_equilibrium`, including `labour_fixed` uniqueness
   of `L`. Income exhaustion, dividends plus wages equal output, is a
   conclusion in the form of `EndToEnd.IssuanceFinances` and
   `HouseholdSaving.aggregate_consumption`.
6. **Market clearing.** Goods, labour, capital services, ownership units, and
   any modelled input, compute, energy, or settlement markets clear at `p*_t`:
   demands from clauses 1–3 equal supplies from clause 2 and the state.
   Clearing with supply defined as aggregate demand, or at supplied prices,
   does not discharge this clause.
7. **Finance and institution consistency.** Claims, escrow/settlement,
   payment, solvency, recognition, enforcement, and governance states in
   `S*_t` are exactly those generated by the actions `a*_t` under the stated
   rules, with no double counting of claims on the same cash flow and with
   institutional maintenance costs financed inside the budget constraints of
   clauses 1–3. Supplied margins do not discharge this clause; the margins of
   Stages 1587–1596 must be computed from `(S*, a*, p*)`.
8. **Infinite viability of the equilibrium path.** `S*_0` lies in the
   viability kernel and `S*_{t+1} = T(S*_t, Γ(S*_t))` with
   `Γ(S*_t) = a*_t` the joint best response at `p*_t`, so the equilibrium
   path itself remains viable at every horizon. Existence of a different
   viable trajectory, a non-empty kernel, or all-horizon non-negativity of a
   supplied buffer sequence does not discharge this clause. Convergence to
   the stationary state, if claimed, must be proved for the equilibrium path
   with `δ < 1`; Stage 1117 does not supply it, and Stage 1028's
   `GlobalConvergence` is at supplied constant `s, κ, m`.
9. **Supporting prices / supergradients.** Either the utility class is
   restricted so supporting supergradients are explicit (log, and any CRRA
   case actually proved), or existence of `d_t` satisfying `hsg`, `heu`, and
   `htvc` at the equilibrium path is proved from interiority and concavity.
   Until one of these is done, every decentralisation conclusion carries
   Stage 1119's hypotheses verbatim and is labelled conditional:
   `ConcaveDecentral.planner_is_equilibrium`,
   `equilibrium_is_planner`, and `equilibrium_is_optimum` may be composed,
   but their `hsg`, `heu`, `htvc` arguments may not be dropped.
10. **Stochastic form, if claimed.** With shocks, clauses 1–8 hold state by
    state under the stated kernel, with partial depreciation handled
    explicitly. `StochasticOptimal.policy_attains` discharges only the
    full-depreciation log case with saving fraction `αβ`; it may not be cited
    for `δ < 1`, for labour/dividend/ownership dynamics, or for plans
    violating transversality.

Uniqueness in the statement is uniqueness of `(S*, a*, p*)` given the
primitives and initial state, up to any stated normalisation. It is not
uniqueness at supplied `s, κ, m`, and it requires the hypotheses of §6.3.

### 6.2 How the existing theorems enter, without reinvention

* Stage 1028 `EndToEnd.productive_ownership` is the supplied-parameter
  skeleton: output derivation, issuance financing, stationary uniqueness,
  share floor, and convergence are composed at the equilibrium values of
  `s_t, κ, m` once clauses 1–6 have derived those values, with the
  constant-share components restricted to the stationary state or replaced by
  their dated counterparts. Its `PatientRamsey`, `StationaryPlanner`, and
  `RepresentativePlanner` components keep their `s = s*` and Euler/
  transversality hypotheses until clauses 4 and 9 discharge them.
* Stage 1106 `saving_pinned`, `constant_plan_optimal`, and
  `aggregate_consumption` discharge the stationary saving and consumption
  legs of clauses 4 and 5. They do not discharge the transition or the split.
* Stage 1107 `dividend_equilibrium` and `labour_fixed` discharge the
  stationary dividend-in-hours leg of clauses 1, 5, and 6. The dated
  generalisation to `m_{i,t}` along the transition is new work inside the
  existing coordination stages, bridging `DividendHours.supply` date by date;
  it is not already proved.
* Stage 1116 `policy_optimal`, `policy_plan`, `policy_euler`, and
  `gain_bound` discharge log-owner optimality at whatever return sequence the
  fixed point generates. They do not generate that sequence.
* Stage 1117 `owner_optimal`, `saving_share`, `share_eq_sstar_iff`,
  `rule_iff`, and `constant_share_negative` discharge aggregate owner saving
  along the transition at supplied `m`, and supply the NEGATIVE against
  constant saving in transition. Clauses 1, 3, 5, and 8 must remove the
  supplied-`m`, workers-consume-pay, no-issuance-mechanics, and
  no-convergence qualifications in its header.
* Stage 1118 `B_exists`, `bellman_eq`, `val_le`, `limit_le`, and
  `policy_attains` discharge only the full-depreciation stochastic log leg of
  clause 10, with `hB` discharged by `B_exists` where cited.
* Stage 1119 `household_optimal`, `planner_budget`,
  `planner_is_equilibrium`, `equilibrium_is_planner`, and
  `equilibrium_is_optimum` discharge conditional decentralisation. Clause 9
  is the remaining obligation: derive `d_t`, or restrict the utility class.

### 6.3 Hypotheses that must be stated, because unconditional claims are false

The capstone theorem must carry, as explicit hypotheses or proved
restrictions, at least: the `λ` regime (`λ < 1` for floor and split
uniqueness; `λ = 1` is a proved failure case); interiority and concavity
conditions sufficient for clause 9, or the log/CRRA restriction; heterogeneity
assumptions sufficient to pin the ownership split, since at `βR = 1` with a
common `β` every constant holding is optimal and the split is not pinned by
choice alone; non-negative investment or a priced disposal regime, since the
Stage 1117 owner path can imply negative investment from high initial
capital; regularity (continuity, compactness or contraction, monotonicity) of
the joint best-response correspondence sufficient for existence and for the
claimed uniqueness; and, for stochastic claims, the depreciation regime.
A statement omitting these and asserting existence and uniqueness outright is
not a strengthening of the base; it contradicts the base's negative results.

## 7. NEGATIVE: subsystem solutions need not compose; the common fixed point can fail

**Finite counterexample.** Let the state be `x ∈ {0, 1}`. Suppose the household
subsystem, at supplied price `p ∈ {0, 1}`, has the unique optimal action
`a = 1 − p`, and the market/firm subsystem, at supplied action `a ∈ {0, 1}`,
has the unique clearing price `p = a`. Each subsystem is solvable for every
supplied input, each solution is unique, and each subsystem map is a perfectly
well-defined function. The joint equilibrium requires a common fixed point
`p = a` and `a = 1 − p`, i.e. `p = 1 − p`, which has no solution in `{0, 1}`.
Subsystem existence, subsystem uniqueness, and even exact knowledge of both
subsystem maps therefore do not imply joint existence. Composition is a
fixed-point theorem, not a conjunction of subsystem theorems. The same point
in continuous form: without continuity, compactness, monotonicity, or
contraction hypotheses on the composed correspondence, best responses can
cycle or jump over the clearing condition.

**Economic instance inside the present boundary.** Take `α = β = δ = 1/2`.
Then `s* = αβδ / (1 − β(1−δ)) = (1/8) / (3/4) = 1/6`, so by
`HouseholdSaving.saving_pinned` a stationary state is consistent with
household choice only at saving share `1/6`. Stationary capital replacement at
a supplied capital–output ratio `K/Y = 1` requires saving share
`δK/Y = 1/2`. A viable trajectory exists in abundance: save `1/2` and replace
capital at that ratio, or save `1/6` and converge toward the patient
stationary ratio. But there is no stationary joint equilibrium at `K/Y = 1`
that simultaneously satisfies household optimality and stationary replacement,
because `1/6 ≠ 1/2`. Viability of each subsystem's trajectory does not select,
and at that state cannot be reconciled into, an endogenous equilibrium. Any
capstone that conjoins a viability statement with a household-optimality
statement without the consistency clauses of §6.1 would assert a conjunction
that this example refutes at the stated state.

**Uniqueness failures already in the base.** At `λ = 1` the stationary split
is not unique and the share floor fails (Stage 1028 negative results). At
`βR = 1` with common patience, every constant holding is optimal, so the
ownership split is not pinned by household choice (Stage 1106). With
`δ < 1` off the stationary state, no constant saving share equals chosen
saving at two dates with different capital–output ratios
(`OwnerSavingPath.constant_share_negative`). Each of these is a proved
obstruction to an unconditional exists-unique statement, and each must appear
as a NEGATIVE or as an explicit hypothesis restriction in the capstone range,
with a concrete non-vacuity witness for the positive statement under its
stated hypotheses.

## 8. Consequences for labelling

Until §6 is discharged inside 1499–1516 and 1587–1596 with the bridges of
§6.2, the honest labels are: Stage 1028 **PARTIAL** (supplied `s, κ_i, m_i`);
Stage 1106 **PROVED** as stationary pinning, **PARTIAL** as endogenous saving;
Stage 1107 **PROVED** as stationary dividend-in-hours at supplied `κ` and
`s = s*`; Stage 1116 **PROVED** at supplied returns; Stage 1117 **PARTIAL**
(supplied `m`, aggregate owners, no issuance mechanics, no convergence for
`δ < 1`); Stage 1118 **PROVED** for full-depreciation Markov log saving under
transversality; Stage 1119 **PARTIAL** (conditional on supplied Euler
supergradients and transversality, existence open). Drafts 1417–1616 are
**PARTIAL** stated-number and bridge layers with respect to endogenous
equilibrium selection, whatever their status as stated: they neither compose
the seven base theorems nor derive the quantities those theorems leave
supplied. A viable trajectory has been shown to exist in several senses. That
an endogenous equilibrium chooses it has not.
