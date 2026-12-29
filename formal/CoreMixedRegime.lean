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

## The partner chooses (PARTIAL, product/projection)

The second half derives the cutoff instead of assuming it. The partner supplies
`q` a date at offered price `p`, margin `(p - k) * q` over its unit cost `k`, or
cuts off for outside option `alt` a date from alternative buyers; ties go to
supply. Supply is a best response exactly when `k + alt / q ≤ p`
(`supplyEq_iff_price`), and the minimum deterring bill is `k * q + alt` a date,
paid to the partner out of reserves. The partner is not the foreign creditor:
`F` goes to third-party creditors, the partner is paid only for input supplied,
and debt stock `Dx` is unconnected to service flow `F` in this file. Supply
lowers the stockpile drain by `q` and raises the reserve drain by `p * q`, so
deterrence is a window: `extViable_iff` (equilibrium plus every length survived
under supply, exactly), `deterrence_window_indefinite` (some price deters
forever exactly when the minimum bill fits the reserve surplus) and
`deterrence_finite_iff` (some price deters `L` dates with cover and no default
exactly when reserves carry `L` minimum bills plus the critical reserve).
Witness: `q = 6`, `k = 1/4`, `alt = 3/2`, minimum price `1/2`, bill 3 a date;
in `witness26` deterrence with no default is exact at `L = 2`
(`2 * 5 + 16 = 26`) and impossible at `L = 3`. NEGATIVEs: reserves 25 supply in
equilibrium and default at date 2; `alt = 4` makes cutoff the unique best
response and the stockpile exits at date 6 with no default through date 5; no
price deters indefinitely in `witness26`. This extended viability is a product
of partner equilibrium and the two stocks only. It is not coupled to the
household loop kernel `Kern (loopSys ...)` or `CanLast` in
`CoreStartsThatLast`, and `VInf` is a vote-economy structure, not a viability
kernel. Joint household-and-partner equilibrium is OPEN.

## Limits

- PARTIAL, finite and exact: everything above is about a cutoff of stated length
  `L` with the primitives held fixed. The partner's payoff primitives `q`, `k`
  and `alt` are given, not derived; its equilibrium action is derived from
  them. Where `alt` comes from, partner capacity to supply `q`, and any
  strategic or political gain beyond `alt` are OPEN/NOWHERE.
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
  them, who pays domestic substitution suppliers and third-market export
  producers (the caps `sbar` and `xbar` are quantities attained exactly, not
  payments; no levy receiver or payer is in the equations), the domestic
  willingness to pay for the floor against reserves, reserve freezing by a
  custodian (not modelled; reserves here are spendable), the link between debt
  stock `Dx` and service `F`, and price responses beyond the offered partner
  price. Those costs are real and are not counted here, so cover in this file
  is cheaper than cover in the economy.
- `survives` is stock nonnegativity at every date up to `L`, used as the proxy
  for the output floor being held. It does not by itself prove households eat,
  claims are paid, or output is produced; that household coupling is OPEN.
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
noncomputable def rate (M κ0 R : ℝ) : ℝ := M / (R + κ0)

/-- Default at date `t`: domestic resources `r` do not cover foreign-currency
debt `Dx` at the reserve-backed rate. -/
def defaultsAt (c : Cutoff) (M κ0 Dx r : ℝ) (t : ℕ) : Prop :=
  r < rate M κ0 (reserveAt c t) * Dx

/-- The critical reserve level: below it the rate has depreciated enough that
domestic resources `r` no longer cover the debt `Dx`. -/
noncomputable def criticalReserve (M κ0 Dx r : ℝ) : ℝ := M * Dx / r - κ0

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
    rcases le_or_gt 0 d with hd | hd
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
      push Not at hd
      obtain ⟨L, hL⟩ := exists_nat_gt (c.H0 / drainH c)
      have hcover := ((cover_iff hH hR L).mp (h L)).1
      rw [div_lt_iff₀ hd] at hL
      linarith
    · by_contra hd
      push Not at hd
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

/-- **Default threshold.** With positive domestic resources, and reserves above
the point where backing vanishes, default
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
    (hr : 0 < r)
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
    push Not at hlt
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
    (hr : 0 < r)
    (hdR : 0 ≤ drainR c) (hdenL : 0 < reserveAt c L + κ0) :
    (survives c L ∧ ∀ t ≤ L, ¬defaultsAt c M κ0 Dx r t) ↔
      L * drainH c ≤ c.H0 ∧ L * drainR c ≤ c.R0 ∧
        L * drainR c + criticalReserve M κ0 Dx r ≤ c.R0 := by
  rw [cover_iff hH hR, no_default_through_iff hr hdR hdenL]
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
    (hr : 0 < r)
    (hdR : 0 ≤ drainR c) (hdenL : 0 < reserveAt c L + κ0)
    (hcrit : 0 < criticalReserve M κ0 Dx r)
    (hnodef : ∀ t ≤ L, ¬defaultsAt c M κ0 Dx r t) :
    L * drainR c + criticalReserve M κ0 Dx r ≤ c.R0 ∧
      L * drainR c < c.R0 := by
  have h := (no_default_through_iff hr hdR hdenL).mp hnodef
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
    (Dx := 2) (r := 10) (L := 5) (by norm_num)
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

/-! ## The partner chooses: supply at a price, or cutoff

The cutoff above was assumed. Here the partner is a strategic agent with two
actions. It can supply `q` units of the essential input a date at price `p` a
unit, paid in foreign exchange out of reserves, or it can cut the domestic
economy off and take its outside option instead. The partner is not the
foreign creditor: debt service `F` is paid to third-party creditors, the
partner is paid only for input it actually supplies, and the debt stock `Dx`
in the default section is a separate primitive from the service flow `F`.
Nothing in this file connects `Dx` to `F`, and the accounts state required
payments: when the rate defaults, the shortfall part of the required payment
is exactly what the creditor does not receive.

Partner payoff primitives, given before any witness: supplying earns the
margin `(p - k) * q` a date, where `k` is the partner's unit cost paid to its
own input suppliers and `p * q` is received from the domestic economy.
Cutting off earns `alt` a date, received from alternative buyers outside this
economy. Supply is a best response when the margin covers the outside option,
cutoff is a best response when it does not, and ties go to supply. The
equilibrium action is derived from these payoffs, not assumed.

Supplying changes both drains. The stockpile drain falls by `q`, because
partner input replaces stockpile draw unit for unit. The reserve drain rises
by the bill `p * q`, because the partner is paid in foreign exchange. That is
the whole coupling, and it cuts both ways: a price high enough to keep the
partner supplying is a price that drains reserves faster, possibly into the
default region. Deterring the cutoff is therefore a window, not a direction.

This is a product/projection coupling, labelled PARTIAL. The extended
viability below is the product of a partner-equilibrium component and the
two-stock component above. It is not coupled to the household loop: the exact
object not coupled here is `CoreStartsThatLast`'s kernel
`Kern (loopSys ...)` and its `CanLast` characterisation, and `VInf` is a
vote-economy structure, not a viability kernel. There is no map in this file
from cutoff stocks to household claims and capacity, the household production
and choice objects carry no imported-input or foreign-exchange term to attach
the partner bill to, and importing that cone into this file would add
hundreds of modules. A joint household-and-partner equilibrium is OPEN. -/

/-- Partner primitives, all given. `q` is the input quantity supplied a date
under supply, `p` the price a unit the domestic economy offers, `k` the
partner's unit cost paid to its own suppliers, and `alt` the outside-option
receipt a date from alternative buyers under cutoff. The partner is distinct
from the third-party foreign creditors who receive `F`. -/
structure Partner where
  q : ℝ
  p : ℝ
  k : ℝ
  alt : ℝ

/-- Partner margin a date under supply: receipt `p * q` from the domestic
economy less cost `k * q` paid to the partner's own input suppliers. -/
def supplyPayoff (π : Partner) : ℝ := (π.p - π.k) * π.q

/-- Partner receipt a date under cutoff, paid by alternative buyers. -/
def cutoffPayoff (π : Partner) : ℝ := π.alt

/-- Supply is a best response: the margin covers the outside option. Ties go
to supply. -/
def SupplyEq (π : Partner) : Prop := cutoffPayoff π ≤ supplyPayoff π

/-- Cutoff is a best response: the outside option covers the supply margin. -/
def CutoffEq (π : Partner) : Prop := supplyPayoff π ≤ cutoffPayoff π

/-- The cutoff primitives under partner supply: substitution is joined by
partner input `q`, and the foreign-exchange bill rises by the partner payment
`p * q`, received by the partner and by nobody else. Debt service `F` still
goes to third-party creditors. -/
def supplied (c : Cutoff) (π : Partner) : Cutoff :=
  { c with sbar := c.sbar + π.q, o := c.o + π.p * π.q }

/-- Supply moves the two drains in opposite directions: stockpile drain down
by the quantity supplied, reserve drain up by the bill. -/
theorem supplied_drains (c : Cutoff) (π : Partner) :
    drainH (supplied c π) = drainH c - π.q ∧
      drainR (supplied c π) = drainR c + π.p * π.q := by
  unfold supplied drainH drainR need
  constructor <;> ring

/-- **Partner threshold, exact.** For a positive supply quantity, supply is a
best response if and only if the offered price covers unit cost plus the
outside option spread over the quantity: `k + alt / q ≤ p`. Below that price
cutoff is the strict best response. -/
theorem supplyEq_iff_price {π : Partner} (hq : 0 < π.q) :
    SupplyEq π ↔ π.k + π.alt / π.q ≤ π.p := by
  unfold SupplyEq cutoffPayoff supplyPayoff
  constructor
  · intro h
    have h1 : π.alt / π.q ≤ π.p - π.k := (div_le_iff₀ hq).mpr h
    linarith
  · intro h
    have h1 : π.alt / π.q ≤ π.p - π.k := by linarith
    exact (div_le_iff₀ hq).mp h1

/-- The minimum deterring price: at `p = k + alt / q` the partner is exactly
indifferent and, ties going to supply, supplies. The bill at that price is
`k * q + alt`: cost reimbursement plus the outside option, paid to the
partner out of reserves. -/
theorem min_price_bill {π : Partner} (hq : 0 < π.q) :
    SupplyEq { π with p := π.k + π.alt / π.q } ∧
      (π.k + π.alt / π.q) * π.q = π.k * π.q + π.alt := by
  constructor
  · exact (supplyEq_iff_price (π := { π with p := π.k + π.alt / π.q }) hq).mpr le_rfl
  · field_simp

/-- If the outside option strictly beats the supply margin, cutoff is the
unique best response: supply is not an equilibrium action. -/
theorem cutoff_unique_of_alt_gt {π : Partner}
    (h : supplyPayoff π < cutoffPayoff π) :
    CutoffEq π ∧ ¬SupplyEq π := by
  unfold CutoffEq SupplyEq at *
  constructor <;> linarith

/-! ### The supplied accounts: every receiver named -/

/-- Under supply over `L` dates, the input need is paid by domestic
substitution suppliers, by partner input, and by the stockpile draw. -/
theorem supplied_input_account (c : Cutoff) (π : Partner) (L : ℕ) :
    L * need c =
      L * c.sbar + L * π.q + (c.H0 - stockAt (supplied c π) L) := by
  have hstock : stockAt (supplied c π) L = c.H0 - L * (drainH c - π.q) := by
    show (supplied c π).H0 - L * drainH (supplied c π) = _
    rw [(supplied_drains c π).1]
    rfl
  rw [hstock]
  unfold drainH
  ring

/-- Under supply over `L` dates, required foreign-exchange payments go to
three distinct receivers: third-party creditors `L * F`, essential-import
suppliers `L * o`, and the partner `L * (p * q)`. They are paid by
third-market export buyers and the reserve draw. Required is not received
when the rate defaults: the shortfall is the unpaid part. -/
theorem supplied_fx_account (c : Cutoff) (π : Partner) (L : ℕ) :
    L * c.F + L * c.o + L * (π.p * π.q) =
      L * c.xbar + (c.R0 - reserveAt (supplied c π) L) := by
  have hres : reserveAt (supplied c π) L =
      c.R0 - L * (drainR c + π.p * π.q) := by
    show (supplied c π).R0 - L * drainR (supplied c π) = _
    rw [(supplied_drains c π).2]
    rfl
  rw [hres]
  unfold drainR
  ring

/-- The partner's receipt splits exactly: cost `k * q` a date to its own input
suppliers, margin to the partner. The margin is the only part that can cover
the outside option. -/
theorem partner_receipt_account (π : Partner) (L : ℕ) :
    L * (π.p * π.q) = L * (π.k * π.q) + L * supplyPayoff π := by
  unfold supplyPayoff
  ring

/-! ### Extended viability: partner equilibrium times the two stocks -/

/-- **Extended viability (PARTIAL, product/projection).** The partner supplies
in equilibrium and the two stocks survive every finite length under supply.
The household component is not in this product: no `CanLast` or kernel
membership is claimed, and joint household-and-partner equilibrium is OPEN. -/
def ExtViable (c : Cutoff) (π : Partner) : Prop :=
  SupplyEq π ∧ ∀ L, survives (supplied c π) L

/-- **Extended viability, exact.** With nonnegative initial stocks, extended
viability holds if and only if supply is a best response, partner quantity
covers the stockpile drain, and third-market exports cover debt service,
essential imports and the partner bill together. This is `indefinite_iff`
composed with the supplied drains, not a restatement of either part alone:
the equilibrium condition and the two drain conditions constrain the same
price in opposite directions. -/
theorem extViable_iff {c : Cutoff} {π : Partner}
    (hH : 0 ≤ c.H0) (hR : 0 ≤ c.R0) :
    ExtViable c π ↔
      SupplyEq π ∧ drainH c ≤ π.q ∧ drainR c + π.p * π.q ≤ 0 := by
  unfold ExtViable
  rw [indefinite_iff (c := supplied c π) hH hR]
  obtain ⟨hH', hR'⟩ := supplied_drains c π
  rw [hH', hR']
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by linarith, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by linarith, h3⟩

/-- Finite supplied cover, exact: `cover_iff` at the supplied drains. -/
theorem supplied_cover_iff {c : Cutoff} {π : Partner}
    (hH : 0 ≤ c.H0) (hR : 0 ≤ c.R0) (L : ℕ) :
    survives (supplied c π) L ↔
      L * (drainH c - π.q) ≤ c.H0 ∧ L * (drainR c + π.p * π.q) ≤ c.R0 := by
  rw [cover_iff (c := supplied c π) hH hR]
  obtain ⟨hH', hR'⟩ := supplied_drains c π
  rw [hH', hR']
  exact Iff.rfl

/-- **The indefinite deterrence window, exact.** Suppose partner quantity
covers the stockpile drain, cost and outside option are nonnegative, and
quantity is positive. Some nonnegative price makes the partner supply in
equilibrium with both stocks viable for every length if and only if the
minimum bill `k * q + alt` fits inside the reserve surplus `-drainR c`, that
is, exports cover debt service, essential imports, partner cost and the
partner's outside option together. Any higher price only drains reserves
faster, so the minimum deterring price is the cheapest viable one. -/
theorem deterrence_window_indefinite {c : Cutoff} {π : Partner}
    (hH : 0 ≤ c.H0) (hR : 0 ≤ c.R0) (hq : 0 < π.q)
    (hk : 0 ≤ π.k) (halt : 0 ≤ π.alt) (hcov : drainH c ≤ π.q) :
    (∃ p, 0 ≤ p ∧ ExtViable c { π with p := p }) ↔
      π.k * π.q + π.alt + drainR c ≤ 0 := by
  constructor
  · rintro ⟨p, -, hEq⟩
    rw [extViable_iff hH hR] at hEq
    obtain ⟨hsup, -, hres⟩ := hEq
    unfold SupplyEq cutoffPayoff supplyPayoff at hsup
    dsimp only [] at hsup hres
    have hexp : (p - π.k) * π.q = p * π.q - π.k * π.q := by ring
    linarith [hsup, hres]
  · intro hfit
    refine ⟨π.k + π.alt / π.q, by positivity, ?_⟩
    rw [extViable_iff hH hR]
    obtain ⟨hsup, hbill⟩ := min_price_bill hq
    refine ⟨hsup, hcov, ?_⟩
    dsimp only []
    rw [hbill]
    linarith

/-- **Finite deterrence with no default, exact.** For a positive length `L`,
nonnegative critical reserve, positive quantity, and the reserve drain under
supply nonnegative at the minimum bill, some nonnegative price deters the
cutoff for `L` dates with cover and no default throughout if and only if the
stockpile cover holds under supply and reserves carry `L` dates of the
minimum bill on top of the critical reserve:
`L * (drainR c + k * q + alt) + criticalReserve ≤ R0`. This composes
`cover_and_no_default_iff` at the supplied drains with the partner threshold:
the cheapest deterring price is also the one least likely to default. -/
theorem deterrence_finite_iff {c : Cutoff} {π : Partner} {M κ0 Dx r : ℝ}
    {L : ℕ} (hH : 0 ≤ c.H0) (hR : 0 ≤ c.R0) (hL : 0 < L)
    (hq : 0 < π.q) (hk : 0 ≤ π.k) (halt : 0 ≤ π.alt)
    (hr : 0 < r) (hcrit : 0 ≤ criticalReserve M κ0 Dx r)
    (hdRmin : 0 ≤ drainR c + (π.k * π.q + π.alt))
    (hκ : 0 < κ0) :
    (∃ p, 0 ≤ p ∧ SupplyEq { π with p := p } ∧
        survives (supplied c { π with p := p }) L ∧
        ∀ t ≤ L, ¬defaultsAt (supplied c { π with p := p }) M κ0 Dx r t) ↔
      L * (drainH c - π.q) ≤ c.H0 ∧
        L * (drainR c + (π.k * π.q + π.alt)) +
          criticalReserve M κ0 Dx r ≤ c.R0 := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  obtain ⟨hsupmin, hbill⟩ := min_price_bill hq
  constructor
  · rintro ⟨p, -, hsup, hsurv, hnodef⟩
    have hbillge : π.k * π.q + π.alt ≤ p * π.q := by
      unfold SupplyEq cutoffPayoff supplyPayoff at hsup
      dsimp only [] at hsup
      have hexp : (p - π.k) * π.q = p * π.q - π.k * π.q := by ring
      linarith [hsup]
    have hdRp : 0 ≤ drainR (supplied c { π with p := p }) := by
      rw [(supplied_drains c { π with p := p }).2]
      dsimp only []
      linarith
    have hdenp : 0 < reserveAt (supplied c { π with p := p }) L + κ0 := by
      have hres0 := (hsurv L le_rfl).2
      linarith [hres0, hκ]
    have h := (cover_and_no_default_iff (c := supplied c { π with p := p }) (M := M) (κ0 := κ0) (Dx := Dx) (r := r) (L := L) hH hR hr hdRp hdenp).mp
      ⟨hsurv, hnodef⟩
    obtain ⟨h1, -, h3⟩ := h
    rw [(supplied_drains c { π with p := p }).1] at h1
    rw [(supplied_drains c { π with p := p }).2] at h3
    dsimp only [] at h1 h3
    have h1' : L * (drainH c - π.q) ≤ c.H0 := h1
    have h3' : L * (drainR c + p * π.q) + criticalReserve M κ0 Dx r ≤
        c.R0 := h3
    refine ⟨h1', ?_⟩
    have hmul : (L : ℝ) * (drainR c + (π.k * π.q + π.alt)) ≤
        L * (drainR c + p * π.q) :=
      mul_le_mul_of_nonneg_left (by linarith [hbillge]) hLr.le
    linarith [h3', hmul]
  · rintro ⟨h1, h2⟩
    refine ⟨π.k + π.alt / π.q, by positivity, hsupmin, ?_⟩
    have hdR : 0 ≤ drainR (supplied c { π with p := π.k + π.alt / π.q }) := by
      rw [(supplied_drains c { π with p := π.k + π.alt / π.q }).2]
      dsimp only []
      rw [hbill]
      exact hdRmin
    have hden : 0 < reserveAt
        (supplied c { π with p := π.k + π.alt / π.q }) L + κ0 := by
      have hreseq : reserveAt (supplied c { π with p := π.k + π.alt / π.q }) L =
          c.R0 - L * (drainR c + (π.k * π.q + π.alt)) := by
        show (supplied c { π with p := π.k + π.alt / π.q }).R0 -
            L * drainR (supplied c { π with p := π.k + π.alt / π.q }) = _
        rw [(supplied_drains c { π with p := π.k + π.alt / π.q }).2]
        dsimp only []
        rw [hbill]
        rfl
      rw [hreseq]
      linarith [h2, hcrit, hκ]
    have h := (cover_and_no_default_iff (c := supplied c { π with p := π.k + π.alt / π.q }) (M := M) (κ0 := κ0) (Dx := Dx) (r := r) (L := L) hH hR hr hdR hden).mpr
    apply h
    rw [(supplied_drains c { π with p := π.k + π.alt / π.q }).1,
      (supplied_drains c { π with p := π.k + π.alt / π.q }).2]
    dsimp only []
    rw [hbill]
    refine ⟨h1, ?_, h2⟩
    show L * (drainR c + (π.k * π.q + π.alt)) ≤ c.R0
    linarith [h2, hcrit]

/-- **Cutoff equilibrium exits in finite time.** If cutoff is a best response
and either drain is positive, some finite cutoff length is not survived, by
`indefinite_iff`. Partner equilibrium does not rescue a positive drain; only
cover, substitution, exports or a deterring price inside the window do. -/
theorem cutoff_eq_finite_exit {c : Cutoff} {π : Partner}
    (hH : 0 ≤ c.H0) (hR : 0 ≤ c.R0) (_hEq : CutoffEq π)
    (hd : 0 < drainH c ∨ 0 < drainR c) :
    ∃ L, ¬survives c L := by
  by_contra h
  push Not at h
  have := (indefinite_iff hH hR).mp h
  rcases hd with hd | hd <;> linarith [this.1, this.2]

/-! ### Partner witness and NEGATIVEs -/

/-- Partner for the witness economy: supplies the whole stockpile drain,
`q = 6`, at unit cost `k = 1/4`, outside option `alt = 3/2` a date. The
minimum deterring price is `1/4 + (3/2)/6 = 1/2`, bill `3` a date. -/
noncomputable def partnerW : Partner := ⟨6, 1 / 2, 1 / 4, 3 / 2⟩

/-- At the minimum price the partner is exactly indifferent and supplies:
margin `(1/2 - 1/4) * 6 = 3/2` equals the outside option. -/
theorem partnerW_supplyEq : SupplyEq partnerW := by
  norm_num [SupplyEq, cutoffPayoff, supplyPayoff, partnerW]

/-- **Finite deterrence witness, exact at `L = 2`.** In `witness26` (reserves
26, critical reserve 16), deterring the cutoff at the minimum price for 2
dates needs `2 * (2 + 3) + 16 = 26` of reserves: exactly what there is.
Cover holds and there is no default through date 2, by
`deterrence_finite_iff` applied by name. Three dates do not fit:
`3 * 5 + 16 = 31 > 26`, so no price deters for 3 dates with no default. -/
theorem witness26_deters_two_not_three :
    (∃ p, 0 ≤ p ∧ SupplyEq { partnerW with p := p } ∧
        survives (supplied witness26 { partnerW with p := p }) 2 ∧
        ∀ t ≤ 2, ¬defaultsAt (supplied witness26 { partnerW with p := p })
          100 4 2 10 t) ∧
      ¬∃ p, 0 ≤ p ∧ SupplyEq { partnerW with p := p } ∧
        survives (supplied witness26 { partnerW with p := p }) 3 ∧
        ∀ t ≤ 3, ¬defaultsAt (supplied witness26 { partnerW with p := p })
          100 4 2 10 t := by
  have h2 := deterrence_finite_iff (c := witness26) (π := partnerW)
    (M := 100) (κ0 := 4) (Dx := 2) (r := 10) (L := 2)
    (by norm_num [witness26]) (by norm_num [witness26]) (by norm_num)
    (by norm_num [partnerW]) (by norm_num [partnerW])
    (by norm_num [partnerW]) (by norm_num)
    (by norm_num [criticalReserve])
    (by norm_num [witness26, drainR, partnerW]) (by norm_num)
  have h3 := deterrence_finite_iff (c := witness26) (π := partnerW)
    (M := 100) (κ0 := 4) (Dx := 2) (r := 10) (L := 3)
    (by norm_num [witness26]) (by norm_num [witness26]) (by norm_num)
    (by norm_num [partnerW]) (by norm_num [partnerW])
    (by norm_num [partnerW]) (by norm_num)
    (by norm_num [criticalReserve])
    (by norm_num [witness26, drainR, partnerW]) (by norm_num)
  constructor
  · rw [h2]
    norm_num [witness26, drainH, drainR, need, partnerW, criticalReserve]
  · rw [h3]
    norm_num [witness26, drainH, drainR, need, partnerW, criticalReserve]

/-- The same economy with reserves 25 instead of 26. -/
def witness25 : Cutoff := ⟨10, 1, 4, 30, 25, 3, 2, 3⟩

/-- **NEGATIVE.** Reserves 25, one unit less: the partner still supplies in
equilibrium at the minimum price, cover still holds for 2 dates, and the rate
defaults at date 2 anyway. Reserves at date 2 are `25 - 2 * 5 = 15`, below
the critical level 16. Dropping the reserve bound in
`deterrence_finite_iff` by one unit moves the failure from the partner's
decision to the creditor's shortfall. -/
theorem witness25_deterrence_defaults_NEGATIVE :
    SupplyEq partnerW ∧ survives (supplied witness25 partnerW) 2 ∧
      defaultsAt (supplied witness25 partnerW) 100 4 2 10 2 := by
  refine ⟨partnerW_supplyEq, ?_, ?_⟩
  · rw [supplied_cover_iff (by norm_num [witness25])
      (by norm_num [witness25])]
    norm_num [witness25, drainH, drainR, need, partnerW]
  · norm_num [defaultsAt, rate, reserveAt, supplied, drainR, witness25,
      partnerW]

/-- A partner whose outside option beats the margin: `alt = 4` against margin
`3/2` at price `1/2`. Cutoff is the unique best response. -/
noncomputable def partnerC : Partner := ⟨6, 1 / 2, 1 / 4, 4⟩

/-- **NEGATIVE.** Dropping the participation bound flips the equilibrium to
cutoff, and then viability exits even though no foreign-currency default
occurs first: in `witness26` there is no default through date 5
(`witness26_no_default_through_five`, by name), yet the stockpile is gone at
date 6 and 6 dates are not survived. The binding failure under cutoff
equilibrium is the input stock, not the debt. -/
theorem cutoff_eq_exits_without_default_NEGATIVE :
    CutoffEq partnerC ∧ ¬SupplyEq partnerC ∧
      (∀ t ≤ 5, ¬defaultsAt witness26 100 4 2 10 t) ∧
      ¬survives witness26 6 := by
  obtain ⟨hcut, hnot⟩ := cutoff_unique_of_alt_gt (π := partnerC) (by
    norm_num [supplyPayoff, cutoffPayoff, partnerC])
  refine ⟨hcut, hnot, witness26_no_default_through_five, ?_⟩
  rw [cover_iff (by norm_num [witness26]) (by norm_num [witness26])]
  norm_num [witness26, drainH, drainR, need]

/-- An economy whose exports can pay for deterrence forever: same need,
substitution and stocks as the witness, but third-market exports 11 a date
against debt service 3, essential imports 2 and partner bill 3. -/
def witnessX : Cutoff := ⟨10, 1, 4, 30, 24, 3, 2, 11⟩

/-- **Indefinite witness.** Extended viability holds in `witnessX` at the
minimum price, by `extViable_iff` applied by name: supply is a best response,
quantity 6 covers stockpile drain 6, and reserve drain under supply is
`3 + 2 + 3 - 11 = -3`, so reserves grow. Hypotheses and conclusion together:
the partner supplies in equilibrium and every finite length is survived. -/
theorem witnessX_extViable : ExtViable witnessX partnerW := by
  rw [extViable_iff (by norm_num [witnessX]) (by norm_num [witnessX])]
  refine ⟨partnerW_supplyEq, ?_, ?_⟩
  · norm_num [witnessX, drainH, need, partnerW]
  · norm_num [witnessX, drainR, partnerW]

/-- **NEGATIVE.** In `witness26` no nonnegative price deters indefinitely:
the minimum bill 3 exceeds the reserve surplus `-2`, exports 3 do not even
cover debt service plus essential imports, and every deterring price drains
reserves into finite exit. By `deterrence_window_indefinite`, by name. -/
theorem witness26_no_indefinite_deterrence_NEGATIVE :
    ¬∃ p, 0 ≤ p ∧ ExtViable witness26 { partnerW with p := p } := by
  rw [deterrence_window_indefinite (by norm_num [witness26])
    (by norm_num [witness26]) (by norm_num [partnerW])
    (by norm_num [partnerW]) (by norm_num [partnerW])
    (by norm_num [witness26, drainH, need, partnerW])]
  norm_num [witness26, drainR, partnerW]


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

#print axioms CoreMixedRegime.supplyEq_iff_price
#print axioms CoreMixedRegime.extViable_iff
#print axioms CoreMixedRegime.deterrence_window_indefinite
#print axioms CoreMixedRegime.deterrence_finite_iff
#print axioms CoreMixedRegime.witness26_deters_two_not_three
#print axioms CoreMixedRegime.witness25_deterrence_defaults_NEGATIVE
#print axioms CoreMixedRegime.cutoff_eq_exits_without_default_NEGATIVE
#print axioms CoreMixedRegime.witnessX_extViable
#print axioms CoreMixedRegime.witness26_no_indefinite_deterrence_NEGATIVE
