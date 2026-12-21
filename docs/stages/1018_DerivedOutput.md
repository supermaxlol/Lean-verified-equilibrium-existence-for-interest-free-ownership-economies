# Stage 1018: DerivedOutput (output derived from technology and labour)

Status: PARTIAL (supplied inputs; see scope below).

File: [`formal/DerivedOutput.lean`](../../formal/DerivedOutput.lean) (26 audited declarations; imports Mathlib, `ClosedProducedPath`, `IntegratedFinite`). Result: **PARTIAL** (see label mismatch flagged below). The witness/NEGATIVE backfill below is not compiled in this round and has no CI verdict in evidence.

## The Stage 874 gap

Stage 874 (`closed_equilibrium_exists`) proves that a closed produced-capital economy has a
perfect-foresight equilibrium. Its only primitive inflow is enterprise operating capacity
`Y t j`: a given compact, convex, non-negative set of output bundles containing `0`. On top of
that it assumes survival (`hsurv`: at every date some enterprise can produce a strictly positive
amount of every good). Stages 874 and 877 both list "`Y` is still a primitive" as not claimed.

## Construction

Take a positive capital path `K_t` and the labour market of Stages 1006-1007. Derived output is

  `Ȳ_t = Yd(K_t) = A K_t^α (Leq K_t)^(1-α)`,

with `Leq K` the unique clearing labour at capital `K` (`LabourCorners.Leq`). A `Recipe` splits
it: enterprise shares `σ j ≥ 0` with `Σ σ = 1`, and a goods composition `v g > 0` with
`Σ v = 1`. Enterprise `j`'s capacity is the box `cap R Ȳ_t j = {y | 0 ≤ y ≤ σ j Ȳ_t v}`.
`derived E R Yb` is the Stage 874 economy `E` with `Y` replaced by these boxes and every other
primitive unchanged.

## Proved

* `Yd_pos`, `Yd_mono`, `Yd_strictMono`, `Yd_continuousAt`, `Yd_continuousOn`: derived output
  is positive, strictly increasing and continuous in capital (through both `K` and `Leq K`).
* `Yd_euler`: `wage · Leq K + rent · K = Yd K` (Stage 1005's Euler identity at equilibrium
  labour). `Yd_labour_clears`: the labour behind it clears the labour market.
* `cap_compact`, `cap_convex`, `zero_mem_cap`, `cap_nonneg`: the derived sets meet Stage 874's
  `Y_compact`, `Y_convex`, `Y_zero`, `Y_nonneg`.
* `survival`, `derived_survival`: Stage 874's `hsurv` holds whenever `Ȳ_t > 0`.
* `capacity_total`: summed over enterprises and goods, capacity is exactly `Ȳ_t`.
* `level_equilibrium_exists`: for any positive levels `Yb t`, Stage 874's equilibrium exists for
  the derived economy, with the single remaining hypothesis `hss`; in addition every enterprise
  produces to capacity in value, `p_t · y_{tj} = σ j Ȳ_t (p_t · v)` (`val_le_top`, `val_top`).
* `derived_equilibrium_exists`: the same with `Yb t = Yd(K_t)` for any positive capital path.
* `integrated_equilibrium_exists`: the same with `K_t = Kp K0 t`, the capital of Stage 1014's
  unique finite equilibrium.

## Which Stage 874 assumptions are discharged, and which remain

Discharged: `Y_compact`, `Y_convex`, `Y_zero`, `Y_nonneg` (the capacity sets are now built from
technology `A K^α L^(1-α)` and equilibrium labour), and the survival hypothesis `hsurv`.

Remain: the preference conditions `U_cont`, `U_qc` and `hss`; founding stakes `θ₀ > 0` summing
to one; the float `μ ∈ (0, 1)`; non-negative endowments `ω`; the input-output matrix `A ≥ 0`.

Status: **PARTIAL** (relabelled from PROVED: capacity comes from a supplied capital path, and the fixed point is not built).

**Label mismatch flagged:** the formal header says **PROVED**; this note retains **PARTIAL**
(capacity from a supplied capital path, fixed point not built) and is not upgraded.

**Backfill witness and NEGATIVE** (not compiled, no CI verdict in evidence).

* `witness_survival`: `survival` applied by name at one enterprise and one good, recipe
  `σ = 1`, `v = 1`, aggregate derived output `Yb = 2`.
* `survival_NEGATIVE_dropping_hYb`: same recipe with `Yb = 0`, dropping the named hypothesis
  `hYb` (`0 < Yb`); every capacity bundle then has every component at most `0`, so no
  enterprise can produce a strictly positive amount of the good.

## Not claimed

(1) The capital path `K_t` that sets capacity is given, or taken from Stage 1014. It is not the
capital households produce inside the Stage 874 equilibrium through the matrix `A`; the fixed
point making the two the same is not built. (2) Stage 874 has no labour market: enterprise value
goes to shareholders in full, so the wage bill `wage · Leq K` identified by `Yd_euler` is not paid
to workers inside the Stage 874 budgets. (3) The recipe `(σ, v)` that splits one aggregate good
into many goods and enterprises is given, not derived.
