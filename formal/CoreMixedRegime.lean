/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CurrencyMismatch
import NetFX

/-!
# A partner cutoff: how long the stockpile and the reserves last, and when the rate defaults anyway

Level 3 is the mixed regime. The domestic economy keeps its own rules, but it still
trades with a partner and still owes foreign currency. This file takes the partner
cutoff as given: from the first cutoff date the partner supplies nothing and lends
nothing. What is left is domestic substitution, a stockpile of the essential input,
third-market exports, and foreign-exchange reserves. The question is exact and
finite: for how many dates can the domestic output floor be held, what pays for it,
and does holding the floor also keep the foreign-currency debt from defaulting?

The primitives are given, not derived. Each date the output floor `y` needs `a * y`
of the essential input. Domestic substitution supplies at most `sbar` a date, so the
stockpile is drawn at `drainH = a * y - sbar` a date from an initial stock `H0`. Each
date foreign creditors are owed fixed service `F` and essential imports cost `o`,
while third-market exports earn at most `xbar`, so reserves are drawn at
`drainR = F + o - xbar` a date from initial reserves `R0`. During the cutoff the
partner is in neither account: it supplies no input and receives no payment. The
account identities below name every receiver that is paid instead.

## PROVED (finite, exact)

- `cover_iff`: with nonnegative initial stocks, the floor is held for `L` dates
  (`survives c L`, stockpile and reserves nonnegative at every date up to `L`) if and
  only if `L * drainH ≤ H0` and `L * drainR ≤ R0`. Both directions. The endpoint
  conditions are the whole story because the drawdown is linear.
- `max_survived`: when both drains are positive, `survives c L` if and only if
  `L ≤ min ⌊H0 / drainH⌋₊ ⌊R0 / drainR⌋₊`. The longest survivable cutoff is the
  smaller of the two covers, and `max_survived_attained` says that length is itself
  survived and no longer one is.
- `indefinite_iff`: an indefinite cutoff is viable, `∀ L, survives c L`, if and only
  if both drains are non-positive. Any positive drain exhausts its stock in finite
  time, however large the stock. This is a projection statement about the two
  stocks only. It is not a viability-kernel statement about households, and no such
  coupling is claimed here.
- `input_account`, `fx_account`: who pays, exactly. Over `L` dates the input need
  `L * (a * y)` is paid by domestic substitution suppliers `L * sbar` and by the
  stockpile draw `H0 - stockAt L`. Foreign outflows `L * F + L * o` go to foreign
  creditors and essential-import suppliers, paid by third-market export buyers
  `L * xbar` and by the reserve draw `R0 - reserveAt L`. Nothing is left over and
  nothing is missing. `drainR_eq_neg_nfxDebt` ties the reserve drain to
  `NetFX.nfxDebt`: the drain is the negative of the net foreign exchange the debt
  regime contributes.
- The rate can default while cover holds. With a reserve-backed rate
  `e = M / (R + κ0)`, falling reserves depreciate the currency (`rate_antitone`).
  Foreign-currency debt `Dx` serviced from domestic resources `r` defaults exactly
  when reserves fall below the critical level `M * Dx / r - κ0`
  (`default_iff_reserve_below`), and the unpaid part is the positive shortfall of
  `ShockIncidence.shortfall` (`default_shortfall_pos`, through
  `CurrencyMismatch.fx_default_iff`), borne by the foreign creditor.
- `cover_and_no_default_iff`: cover plus no default through date `L` holds if and
  only if the stockpile cover holds, the reserve cover holds, and reserves also
  carry the extra premium `L * drainR + criticalReserve ≤ R0`. When the critical
  reserve is positive, avoiding default needs strictly more reserves than cover
  alone (`extra_reserve_premium`): the premium over the cover requirement is at
  least the critical reserve itself.

## Witness and NEGATIVE

One economy carries all the numbers. Output floor `y = 10`, input coefficient
`a = 1`, so the need is 10 a date. Substitution cap `sbar = 4`, stockpile
`H0 = 30`, so the stockpile drain is 6 a date. Debt service `F = 3`, essential
imports `o = 2`, third-market exports `xbar = 3`, so the reserve drain is 2 a date.

- `witness_survives_five`, `witness_stock_exact`: with reserves `R0 = 24` the floor
  is held for 5 dates and the stockpile is exactly exhausted at date 5. Five is the
  longest survivable cutoff (`witness_five_is_longest`).
- `stockpile_29_fails_NEGATIVE`: with stockpile 29 instead of 30 the same economy
  fails at date 5. The cover bound is sharp, not slack.
- `cover_does_not_prevent_default_NEGATIVE`: with `M = 100`, `κ0 = 4`, foreign debt
  `Dx = 2` and domestic resources `r = 10`, reserves 24 are cover-feasible for 5
  dates, yet the rate defaults at date 5, and at no earlier date
  (`witness_no_default_before_five`). Cover is not solvency.
- `witness26_no_default_through_five`, `witness26_exact`: reserves 26 instead of 24
  avoid default through date 5, exactly: at date 5 reserves are 16, the critical
  level, and the debt service at the rate equals domestic resources to the unit.
  The extra 2 of reserves is the premium the cover calculation does not ask for.
- `witness_not_indefinite_NEGATIVE`: this economy cannot survive an indefinite
  cutoff. Both drains are positive, so some finite length breaks it.

## What is reused, and what was audited and not reused

Reused by name: `CurrencyMismatch.fx_default_iff` and
`ShockIncidence.shortfall_pos_iff` for the default/shortfall equivalence, and
`NetFX.nfxDebt` for the reserve drain identity. Audited and not reused:
`EnergyAllocation.Q` is a static bottleneck minimum over given caps, and
`ObsolescenceReserve` is a capital-retention recursion. Neither is a cutoff
drawdown of two stocks against fixed per-date drains, and composing with them here
would be decoration, not proof. No viability-kernel (`VInf`) result is used or
claimed.

## Limits

- PARTIAL, finite and exact: everything above is about a cutoff of stated length
  `L` with the primitives held fixed. The partner's decision to cut off, its
  motive, and any partner equilibrium are OPEN. The cutoff is assumed, not derived.
- The rate rule `e = M / (R + κ0)` is assumed. A general endogenous exchange rate,
  with prices responding to the cutoff, substitution expanding as the input price
  rises, or exports responding to depreciation, is OPEN. Here `sbar`, `xbar`, `o`
  and `F` do not move.
- Replenishment is OPEN: no restocking of the stockpile, no reserve rebuilding, no
  new credit during or after the cutoff, and no statement about recovery when the
  partner returns.
- Distribution is OPEN: the accounts name aggregate receivers (substitution
  suppliers, the stockpile, foreign creditors, import suppliers, export buyers),
  not which households bear the draw. Coupling to household viability is OPEN.
- NOWHERE in this file: how the initial stockpile and reserves were accumulated and
  who paid for that, the opportunity cost of holding reserves instead of investing
  them, the partner's motive, and price responses. Those costs are real and are not
  counted here, so cover in this file is cheaper than cover in the economy.
- The output floor `y` is held or it is not. Partial output loss, rationing of the
  essential input across uses, and substitution above the cap at higher cost are
  not modelled.
-/

namespace CoreMixedRegime

/-- The cutoff primitives, all given. `y` is the domestic output floor per date,
`a` the essential-input coefficient, `sbar` the domestic substitution cap per date,
`H0` the initial stockpile, `R0` initial foreign-exchange reserves, `F` fixed
foreign debt service per date, `o` the essential-import bill per date, and `xbar`
the third-market export cap per date. The partner supplies nothing and lends
nothing during the cutoff, so no partner term appears. -/
structure Cutoff where
  y : ℝ
  a : ℝ
  sbar : ℝ
  H0 : ℝ
  R0 : ℝ
  F : ℝ
  o : ℝ
  xbar : ℝ

/-- Essential input needed per date to hold the output floor. -/
def need (c : Cutoff) : ℝ := c.a * c.y

/-- Stockpile drain per date: need minus what substitution supplies. -/
def drainH (c : Cutoff) : ℝ := need c - c.sbar

/-- Reserve drain per date: debt service plus essential imports minus
third-market export earnings. -/
def drainR (c : Cutoff) : ℝ := c.F + c.o - c.xbar

/-- Stockpile remaining after `t` cutoff dates. -/
def stockAt (c : Cutoff) (t : ℕ) : ℝ := c.H0 - t * drainH c

/-- Reserves remaining after `t` cutoff dates. -/
def reserveAt (c : Cutoff) (t : ℕ) : ℝ := c.R0 - t * drainR c

/-- The output floor is held for `L` cutoff dates: neither stock goes negative at
any date up to `L`. -/
def survives (c : Cutoff) (L : ℕ) : Prop :=
  ∀ t ≤ L, 0 ≤ stockAt c t ∧ 0 ≤ reserveAt c t

/-- The reserve-backed exchange rate: domestic units per foreign unit, with money
stock `M`, reserves `R` and baseline backing `κ0`. Falling reserves depreciate. -/
def rate (M κ0 R : ℝ) : ℝ := M / (R + κ0)

/-- Default at date `t`: domestic resources `r` do not cover foreign-currency
debt `Dx` at the reserve-backed rate. -/
def defaultsAt (c : Cutoff) (M κ0 Dx r : ℝ) (t : ℕ) : Prop :=
  r < rate M κ0 (reserveAt c t) * Dx

/-- The critical reserve level: below it the rate has depreciated enough that
domestic resources `r` no longer cover the debt `Dx`. -/
def criticalReserve (M κ0 Dx r : ℝ) : ℝ := M * Dx / r - κ0

/-! ## The accounts: every receiver named -/

/-- The reserve drain is the negative of the net foreign exchange contributed
under the debt regime, `NetFX.nfxDebt`. Debt drains reserves exactly when that
contribution is negative. -/
theorem drainR_eq_neg_nfxDebt (c : Cutoff) :
    drainR c = -NetFX.nfxDebt c.F c.xbar c.o := by
  unfold drainR NetFX.nfxDebt
  ring

/-- Per date, the input need is paid by substitution suppliers and the stockpile
draw. The partner pays nothing. -/
theorem need_paid (c : Cutoff) : need c = c.sbar + drainH c := by
  unfold drainH
  ring

/-- Per date, foreign outflows to creditors and import suppliers are paid by
third-market export buyers and the reserve draw. -/
theorem fx_paid (c : Cutoff) : c.F + c.o = c.xbar + drainR c := by
  unfold drainR
  ring

/-- Over `L` dates the whole input need is accounted for: substitution suppliers
receive `L * sbar` of the need and the stockpile supplies the rest, exactly its
draw `H0 - stockAt c L`. -/
theorem input_account (c : Cutoff) (L : ℕ) :
    L * need c = L * c.sbar + (c.H0 - stockAt c L) := by
  unfold stockAt drainH
  ring

/-- Over `L` dates foreign creditors receive `L * F` and essential-import
suppliers receive `L * o`, paid by third-market export buyers `L * xbar` and the
reserve draw `R0 - reserveAt c L`. No other receiver, no other payer. -/
theorem fx_account (c : Cutoff) (L : ℕ) :
    L * c.F + L * c.o = L * c.xbar + (c.R0 - reserveAt c L) := by
  unfold reserveAt drainR
  ring

/-! ## Exact cover -/

/-- One linear stock: nonnegative at every date up to `L` if and only if the
endpoint draw fits in the initial stock. -/
theorem stock_nonneg_iff {S d : ℝ} (hS : 0 ≤ S) (L : ℕ) :
    (∀ t ≤ L, 0 ≤ S - t * d) ↔ L * d ≤ S := by
  constructor
  · intro h
    have := h L le_rfl
    linarith
  · intro h t ht
    have htL : (t : ℝ) ≤ L := by exact_mod_cast ht
    rcases le_or_lt 0 d with hd | hd
    · have : (t : ℝ) * d ≤ L * d := mul_le_mul_of_nonneg_right htL hd
      linarith
    · have : (t : ℝ) * d ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hd.le
      linarith

/-- **Exact cover.** With nonnegative initial stocks, the floor is held for `L`
dates if and only if both cumulative drains fit in their stocks:
`L * drainH ≤ H0` and `L * drainR ≤ R0`. -/
theorem cover_iff {c : Cutoff} (hH : 0 ≤ c.H0) (hR : 0 ≤ c.R0) (L : ℕ) :
    survives c L ↔ L * drainH c ≤ c.H0 ∧ L * drainR c ≤ c.R0 := by
  unfold survives stockAt reserveAt
  rw [← stock_nonneg_iff hH L, ← stock_nonneg_iff hR L]
  constructor
  · intro h
    exact ⟨fun t ht => (h t ht).1, fun t ht => (h t ht).2⟩
  · rintro ⟨h1, h2⟩ t ht
    exact ⟨h1 t ht, h2 t ht⟩

/-- **Longest survivable cutoff.** When both drains are positive, `L` dates are
survived if and only if `L` is at most the smaller of the two covers,
`min ⌊H0 / drainH⌋₊ ⌊R0 / drainR⌋₊`. -/
theorem max_survived {c : Cutoff} (hH : 0 ≤ c.H0) (hR : 0 ≤ c.R0)
    (hdH : 0 < drainH c) (hdR : 0 < drainR c) (L : ℕ) :
    survives c L ↔
      L ≤ min ⌊c.H0 / drainH c⌋₊ ⌊c.R0 / drainR c⌋₊ := by
  rw [cover_iff hH hR, le_min_iff,
    Nat.le_floor_iff (div_nonneg hH hdH.le),
    Nat.le_floor_iff (div_nonneg hR hdR.le),
    le_div_iff₀ hdH, le_div_iff₀ hdR]

/-- The longest survivable cutoff is attained, and nothing longer is survived. -/
theorem max_survived_attained {c : Cutoff} (hH : 0 ≤ c.H0) (hR : 0 ≤ c.R0)
    (hdH : 0 < drainH c) (hdR : 0 < drainR c) :
    survives c (min ⌊c.H0 / drainH c⌋₊ ⌊c.R0 / drainR c⌋₊) ∧
      ∀ L, survives c L →
        L ≤ min ⌊c.H0 / drainH c⌋₊ ⌊c.R0 / drainR c⌋₊ := by
  constructor
  · rw [max_survived hH hR hdH hdR]
  · intro L hL
    rwa [max_survived hH hR hdH hdR] at hL

/-- **Indefinite cutoff dichotomy (projection).** Every finite cutoff length is
survived if and only if both drains are non-positive: substitution covers the
need and third-market exports cover debt service plus essential imports. Any
positive drain breaks some finite length. This is about the two stocks only; it
is not a household viability-kernel statement. -/
theorem indefinite_iff {c : Cutoff} (hH : 0 ≤ c.H0) (hR : 0 ≤ c.R0) :
    (∀ L, survives c L) ↔ drainH c ≤ 0 ∧ drainR c ≤ 0 := by
  constructor
  · intro h
    constructor
    · by_contra hd
      push_neg at hd
      obtain ⟨L, hL⟩ := exists_nat_gt (c.H0 / drainH c)
      have hcover := ((cover_iff hH hR L).mp (h L)).1
      rw [div_lt_iff₀ hd] at hL
      linarith
    · by_contra hd
      push_neg at hd
      obtain ⟨L, hL⟩ := exists_nat_gt (c.R0 / drainR c)
      have hcover := ((cover_iff hH hR L).mp (h L)).2
      rw [div_lt_iff₀ hd] at hL
      linarith
  · rintro ⟨hdH, hdR⟩ L
    rw [cover_iff hH hR]
    constructor
    · have : (L : ℝ) * drainH c ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hdH
      linarith
    · have : (L : ℝ) * drainR c ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hdR
      linarith

/-- If substitution covers the whole need and third-market exports cover debt
service plus essential imports, the cutoff can last forever on these two stocks.
Neither stock is drawn. -/
theorem substitution_and_exports_cover_forever {c : Cutoff}
    (hH : 0 ≤ c.H0) (hR : 0 ≤ c.R0)
    (hsub : need c ≤ c.sbar) (hexp : c.F + c.o ≤ c.xbar) :
    ∀ L, survives c L := by
  rw [indefinite_iff hH hR]
  unfold drainH drainR
  constructor <;> linarith

/-! ## The rate defaults while cover holds -/

/-- Falling reserves depreciate the reserve-backed rate. -/
theorem rate_antitone {M κ0 R R' : ℝ} (hM : 0 ≤ M)
    (hden : 0 < R' + κ0) (h : R' ≤ R) :
    rate M κ0 R ≤ rate M κ0 R' :=
  div_le_div_of_nonneg_left hM hden (by linarith)

/-- Default is a positive shortfall, borne by the foreign creditor. This is
`CurrencyMismatch.fx_default_iff` at the reserve-backed rate. -/
theorem default_shortfall_pos (c : Cutoff) (M κ0 Dx r : ℝ) (t : ℕ) :
    defaultsAt c M κ0 Dx r t ↔
      0 < ShockIncidence.shortfall (rate M κ0 (reserveAt c t) * Dx) r :=
  (CurrencyMismatch.fx_default_iff _ _ _).symm

/-- **Default threshold.** With positive money stock, baseline backing, debt and
domestic resources, and reserves above the point where backing vanishes, default
at date `t` holds if and only if reserves at `t` are below the critical level
`M * Dx / r - κ0`. Cover does not enter this condition. -/
theorem default_iff_reserve_below {c : Cutoff} {M κ0 Dx r : ℝ} {t : ℕ}
    (hr : 0 < r) (hden : 0 < reserveAt c t + κ0) :
    defaultsAt c M κ0 Dx r t ↔
      reserveAt c t < criticalReserve M κ0 Dx r := by
  unfold defaultsAt rate criticalReserve
  rw [div_mul_eq_mul_div, lt_div_iff₀ hden, lt_sub_iff_add_lt,
    lt_div_iff₀ hr]
  constructor <;> intro h <;> linarith [h]

/-- No default through date `L`, when reserves only fall, is decided at the last
date: reserves there must still be at or above the critical level. -/
theorem no_default_through_iff {c : Cutoff} {M κ0 Dx r : ℝ} {L : ℕ}
    (hM : 0 < M) (hDx : 0 < Dx) (hr : 0 < r)
    (hdR : 0 ≤ drainR c) (hdenL : 0 < reserveAt c L + κ0) :
    (∀ t ≤ L, ¬defaultsAt c M κ0 Dx r t) ↔
      criticalReserve M κ0 Dx r ≤ reserveAt c L := by
  have hmono : ∀ t ≤ L, reserveAt c L ≤ reserveAt c t := by
    intro t ht
    unfold reserveAt
    have htL : (t : ℝ) ≤ L := by exact_mod_cast ht
    have : (t : ℝ) * drainR c ≤ L * drainR c :=
      mul_le_mul_of_nonneg_right htL hdR
    linarith
  constructor
  · intro h
    by_contra hlt
    push_neg at hlt
    exact h L le_rfl ((default_iff_reserve_below hr hdenL).mpr hlt)
  · intro hcrit t ht hdef
    have hden : 0 < reserveAt c t + κ0 := by
      have := hmono t ht
      linarith
    have hbelow := (default_iff_reserve_below hr hden).mp hdef
    have := hmono t ht
    linarith

/-- **Cover plus no default, exact.** Both together hold if and only if the
stockpile cover holds, the reserve cover holds, and initial reserves also carry
the critical level on top of the cumulative reserve drain. The third condition
is the one a cover calculation alone does not impose. -/
theorem cover_and_no_default_iff {c : Cutoff} {M κ0 Dx r : ℝ} {L : ℕ}
    (hH : 0 ≤ c.H0) (hR : 0 ≤ c.R0)
    (hM : 0 < M) (hDx : 0 < Dx) (hr : 0 < r)
    (hdR : 0 ≤ drainR c) (hdenL : 0 < reserveAt c L + κ0) :
    (survives c L ∧ ∀ t ≤ L, ¬defaultsAt c M κ0 Dx r t) ↔
      L * drainH c ≤ c.H0 ∧ L * drainR c ≤ c.R0 ∧
        L * drainR c + criticalReserve M κ0 Dx r ≤ c.R0 := by
  rw [cover_iff hH hR, no_default_through_iff hM hDx hr hdR hdenL]
  unfold reserveAt criticalReserve
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, h2, ?_⟩
    linarith
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    linarith

/-- **Extra reserve premium.** If the critical reserve is positive, then no
default through date `L` forces initial reserves strictly above the cover
requirement `L * drainR`, by at least the critical reserve. Reserves that
merely cover the drain are not enough to keep the rate from defaulting. -/
theorem extra_reserve_premium {c : Cutoff} {M κ0 Dx r : ℝ} {L : ℕ}
    (hM : 0 < M) (hDx : 0 < Dx) (hr : 0 < r)
    (hdR : 0 ≤ drainR c) (hdenL : 0 < reserveAt c L + κ0)
    (hcrit : 0 < criticalReserve M κ0 Dx r)
    (hnodef : ∀ t ≤ L, ¬defaultsAt c M κ0 Dx r t) :
    L * drainR c + criticalReserve M κ0 Dx r ≤ c.R0 ∧
      L * drainR c < c.R0 := by
  have h := (no_default_through_iff hM hDx hr hdR hdenL).mp hnodef
  unfold reserveAt at h
  constructor <;> linarith

/-! ## The witness economy -/

/-- Need 10 a date, substitution 4, stockpile 30, reserves 24, debt service 3,
essential imports 2, third-market exports 3. Stockpile drain 6, reserve drain 2. -/
def witness : Cutoff := ⟨10, 1, 4, 30, 24, 3, 2, 3⟩

/-- The same economy with reserves 26 instead of 24. -/
def witness26 : Cutoff := ⟨10, 1, 4, 30, 26, 3, 2, 3⟩

/-- The same economy with stockpile 29 instead of 30. -/
def witness29 : Cutoff := ⟨10, 1, 4, 29, 24, 3, 2, 3⟩

theorem witness_drains :
    need witness = 10 ∧ drainH witness = 6 ∧ drainR witness = 2 := by
  norm_num [witness, need, drainH, drainR]

/-- The floor is held for 5 dates: cumulative stockpile drain 30 fits the
stockpile 30, cumulative reserve drain 10 fits reserves 24. -/
theorem witness_survives_five : survives witness 5 := by
  rw [cover_iff (by norm_num [witness]) (by norm_num [witness])]
  norm_num [witness, drainH, drainR, need]

/-- At date 5 the stockpile is exactly exhausted. The bound binds. -/
theorem witness_stock_exact : stockAt witness 5 = 0 := by
  norm_num [witness, stockAt, drainH, need]

/-- Five is the longest survivable cutoff for the witness: 6 dates are not
survived, because the stockpile cover `6 * 6 = 36` exceeds the stockpile 30. -/
theorem witness_five_is_longest :
    survives witness 5 ∧ ¬survives witness 6 := by
  refine ⟨witness_survives_five, ?_⟩
  rw [cover_iff (by norm_num [witness]) (by norm_num [witness])]
  norm_num [witness, drainH, drainR, need]

/-- **NEGATIVE.** Stockpile 29, one unit less, fails at date 5. The cover bound
is sharp. -/
theorem stockpile_29_fails_NEGATIVE : ¬survives witness29 5 := by
  rw [cover_iff (by norm_num [witness29]) (by norm_num [witness29])]
  norm_num [witness29, drainH, drainR, need]

/-- **NEGATIVE.** Cover holds for 5 dates and the debt still defaults at date 5.
With `M = 100`, `κ0 = 4`, debt `Dx = 2`, domestic resources `r = 10`: reserves
at date 5 are 14, the rate is `100 / 18`, debt service at the rate is `100 / 9`,
above resources 10. Cover is not solvency. -/
theorem cover_does_not_prevent_default_NEGATIVE :
    survives witness 5 ∧ defaultsAt witness 100 4 2 10 5 := by
  refine ⟨witness_survives_five, ?_⟩
  norm_num [defaultsAt, rate, reserveAt, drainR, witness]

/-- The default date is exactly 5: no default at any earlier date, because
reserves are still at or above the critical level 16 through date 4. -/
theorem witness_no_default_before_five :
    ∀ t ≤ 4, ¬defaultsAt witness 100 4 2 10 t := by
  intro t ht hdef
  have ht' : (t : ℝ) ≤ 4 := by exact_mod_cast ht
  have hres : reserveAt witness t = 24 - 2 * t := by
    norm_num [reserveAt, drainR, witness]
    ring
  have hden : 0 < reserveAt witness t + 4 := by
    rw [hres]
    linarith
  have hbelow :=
    (default_iff_reserve_below (by norm_num) hden).mp hdef
  rw [hres] at hbelow
  norm_num [criticalReserve] at hbelow
  linarith

/-- Reserves 26 avoid default through date 5. -/
theorem witness26_no_default_through_five :
    ∀ t ≤ 5, ¬defaultsAt witness26 100 4 2 10 t := by
  have h := (no_default_through_iff (c := witness26) (M := 100) (κ0 := 4)
    (Dx := 2) (r := 10) (L := 5) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [witness26, drainR])
    (by norm_num [witness26, reserveAt, drainR])).mpr
  apply h
  norm_num [witness26, reserveAt, drainR, criticalReserve]

/-- Reserves 26 are exact: at date 5 reserves are 16, the critical level, and
debt service at the rate equals domestic resources to the unit. One unit less
of reserves and date 5 defaults. -/
theorem witness26_exact :
    reserveAt witness26 5 = criticalReserve 100 4 2 10 ∧
      rate 100 4 (reserveAt witness26 5) * 2 = 10 := by
  norm_num [witness26, reserveAt, drainR, criticalReserve, rate]

/-- **NEGATIVE.** The witness cannot survive an indefinite cutoff. Both drains
are positive, so some finite length breaks it, whatever the stocks. -/
theorem witness_not_indefinite_NEGATIVE :
    ¬∀ L, survives witness L := by
  rw [indefinite_iff (by norm_num [witness]) (by norm_num [witness])]
  norm_num [witness, drainH, drainR, need]

end CoreMixedRegime

#print axioms CoreMixedRegime.cover_iff
#print axioms CoreMixedRegime.max_survived
#print axioms CoreMixedRegime.max_survived_attained
#print axioms CoreMixedRegime.indefinite_iff
#print axioms CoreMixedRegime.input_account
#print axioms CoreMixedRegime.fx_account
#print axioms CoreMixedRegime.default_iff_reserve_below
#print axioms CoreMixedRegime.cover_and_no_default_iff
#print axioms CoreMixedRegime.extra_reserve_premium
#print axioms CoreMixedRegime.cover_does_not_prevent_default_NEGATIVE
#print axioms CoreMixedRegime.stockpile_29_fails_NEGATIVE
#print axioms CoreMixedRegime.witness26_exact
#print axioms CoreMixedRegime.witness_not_indefinite_NEGATIVE
