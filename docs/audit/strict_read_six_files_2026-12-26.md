# Strict read, six files

Heads checked 2026-12-26: the named commits are **not** the branch heads.
The definitions-and-links branch head is `3227d393` (named `20b30c13`);
the rules-people-choose branch head is `17861d0f` (named `61cb503f`).
Files were read at the named commits.
Read whole: CoreSeparateRights (479), CoreWrongSectors (582), CoreBrokenPromise (320),
CompleteLoopBorrowSmall (221). Read header, every definition/theorem statement and
headline proofs, skimmed internal limit/slope proofs: CompleteLoopBorrowForever (916),
CompleteLoopBorrowZero (1023). Guessed: nothing. Bundles unfolded where used:
VoteBase (extends Base; x0/ℓ sums, able, work, dc/bc, quota≥1/2, weights continuous),
InfOK (lam∈[0,lbar], kap∈{0,1}, rows≤k, chances positive/sum), Tables, Within/Outcome,
Lims (s≥0; shut: s=(1-δ)·bef s), SmallF (Lims + s≤ε·(lq·ℓj)), AllocF/VoteEqF.

---

## 1. CoreSeparateRights @20b30c13

Headlines quoted:
- `rights_apart` L176-184: `(b : VoteBase D lbar) (t : Tables D lbar θ ent R lo hi)
  (hj : ∀ j, 0 < D.ℓ j ∨ 0 < θ * ent j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1)
  (hu : 0 ≤ u) (hx0 : InstitutionalViability x0) (hP …) (hP1 …) (hlev …) (hrow …) :
  ∃ m0 M cT ch z a, 0 < m0 ∧ 0 < cT ∧ Complete e x0 f P (rightsD D θ ent R lo hi) u cT z a
  ∧ (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ ∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch`
- `paid` L150-155: `(nums V plain z).2 j n = D.ℓ j * (D.prod.ω * yN …) + ent j * (θ * yN …)
  - (rightsD …).ℓ j * ((1 - z n 2) * V.lam n * yN …)` and
  `capI … = (D.prod.α - θ - z n 2 * V.lam n) * yN … + (rnN … - iN …) + (1 - D.P.δ) * kN …`
- `sale_used_NEGATIVE` L328-333: given `VoteBase, InfOK, kap=1, W.VoteEq c z a`, band,
  `NodeLinks`, `kN≤M`, `0<W.ℓ i, W.σ i=W.σ j, βi<βj, 0<W.x0 i, B i : ¬ Barred W c z a B`.

Problems, worst first:
1. (Q3 NEGATIVE) `sale_used_NEGATIVE` does not drop exactly one named hypothesis of
   `sale_kept` (L282) in the same model: it changes to a certain future (`Unit`, `[W.Plain]`,
   `kap=1` L328-329) and adds VoteBase/InfOK/band/NodeLinks/kN≤M/ℓi>0/x0i>0/σ,β
   comparisons. Conclusion is `¬Barred` for the given `(z,a)`, not "sells" stated, and not
   failure of existence without the right (honestly OPEN, L39-40). Header L31-33
   "sells in every vote equilibrium in a band" omits NodeLinks/kN≤M/Plain/ℓi>0/x0i>0.
2. (Q1/Q4) `rights_apart` docstring L173-175 says "`paid` says what each right brings at
   every node", but its conclusion L182-184 contains no `paid` conjunct; composition is
   `complete_no_last_date (rights_base b t)` L187 only. Header L17-20 omits `hj`, `hu`,
   viability, chances, `hlev`, `hrow`, VoteBase bundle, Nonempty St/I. Tables L89-103 also
   contains unnamed-in-header `claims_ok : hi*lbar < α-θ`, `people_ok : (1-lo)*lbar < ω+θ`
   (header L18-19 lists only votes/ent/ballot). "Existence doesn't use votes follow claims"
   is true only inside Tables+hj: quota≥1/2 and weights continuous in claims (L95-96) remain.
3. (Q1) `paid` needs `hω`, `V.toVData=rightsD…`, `V.lab = fun j _ => V.ℓ j` (L150-151),
   unnamed in header L21-22. It pays wage+entitlement and aggregate `capI`; no per-holder
   sale-right or vote payment is stated. People's levy is allocated by the mixed
   `(rightsD).ℓ j=(ωℓj+θ·ent j)/(ω+θ)` (L83,153), so entitlement-only holders bear
   people's-side levy; header "settled by the vote and not by who holds which right"
   (L21-22) is too strong for the allocation across households.
4. (Q1) `votes_only` L211-225: header L23-24 "differ only in who carries a vote alone"
   omits `Within` bundles for both charters, `g'.thi=g.thi`, `g.tlo<g.thi`, equal levy,
   `0<levy·u`, decisiveness at `D.x0` only, and `ℓi<x0i`, `x0i'<ℓi'` (L212-218);
   `g'.tlo` is unconstrained beyond Within, yet conclusion uses `g.thi` for both.
   Limit L41-44 honestly notes first date, unlike work, owes not welfare.
5. (Q4 hollow) `sale_kept` L282-295 is pure weakening: `Barred` L262-276 restricts best
   plans and gaining plans to never-sell plans, so every field is inherited/restricted
   from `VoteEq`. Not supplied as a hypothesis, but no new equilibrium is constructed;
   no witness with claims never selling (OPEN L40).
6. (Q2 witness) `rights_witness` L411-421 does apply `has_outcome`+`votes_only` and states
   outcomes for both, equal x0/ent, splits 0/1, owes comparison: full conclusion, no
   problem found there, except owners' labour differs (`sameD.ℓ=16/63,47/63` L424-427),
   disclosed L41. `sale_witness` L454-455 states only `∃c z a, idleW.VoteEq c z a ∧
   ¬Barred … (j=1)`; half-claims/less-patient/grant/band/NodeLinks of the NEGATIVE are
   inside `idleW/grant_witness`, not in the statement.
7. (Q5 labels) PROVED/NEGATIVE/OPEN mostly honest; `paid`/`votes_only` header strength
   above is the label excess. No PARTIAL claimed.

Leak: entitlement `θ·Y` PAID from claims side: `α→α-θ`, `ω→ω+θ` (grantMkt, L82;
`paid` L152-154) CANCELS in aggregate. Wage/entitlement/levy split: people's levy
`(1-z2)·lam·Y` and claims levy `z2·lam·Y` are deducted (L153-154); receiver of `lam·Y`
has no line in this file — NOWHERE here, beside-core institution. Compute rent `rnN-iN`
and undepreciated `(1-δ)kN` in capI L155: PAID/CANCELS as core lines, not re-derived.
Votes/sale right: no goods quantity. Nobody new receives a stock/claim unpaid.

## 2. CoreWrongSectors @20b30c13

Headlines quoted:
- `wrong_loop` L350-364: `(r : NetReg N) (hl : ∀ g, 0 < lam N g) (b : VoteBase D lbar)
  (hc : D.thi * lbar < sα N) (hw : (1 - D.tlo) * lbar < sω N) (hj …) (hu) (hx0) (hP) (hP1)
  (hrow) (hk : ∀ g, 0 < k0 g) (hs : ∑ g, k0 g = D.P.K0) (ht : sα N + sγ N ∈ Icc D.tlo D.thi)
  (hfirst : levy·u + (1 - left N k0 D.P.K0) ≤ lbar) (hlev)
  (hcomp : uc·capTot ≤ sγ N * (left … * make …)) : ∃ m0 M cT ch z a, … ∧
  WrongLoop N k0 e x0 f P u (hitOn … (lack N k0 D.P.K0) (first_data … ht)) cT z a ∧ bands`
- `WrongStart.uses` L307-308: `∑ j, eats … + ∑ g, (pK N g * z start 0 - (1-δ)*k0 g)
  + iN … + lev * yN … + uc*C = Y`, `Y=left·yN` L294.
- `unlike_pay_NEGATIVE` L157-158: `fit … g' < fit … g → hire N k Y g < hire N k Y g'`.
- `by_share_NEGATIVE` L240-241: proportional growth `→ x t g / Kt t = x 0 g / Kt 0`.

Problems, worst first:
1. (Q1/leak) `wrong_date` L185-187 has `hk:∀h,0<k h` but **no** `∑k=K`. Header L21-22
   presents a date with stocks `k` and total `K`; if `Σk≠K` the stocks received are not
   the capital `K` paid for — NOWHERE in `WrongDate` L168-182. `wrong_loop` repairs this
   with `hs` L356, `left_le` L123-125 has it; `wrong_date` alone does not.
2. (Q1) Header L11 "first stocks are any stocks above zero" omits `hs`, `ht` (ballot must
   contain `sα+sγ`), `hfirst`, `hcomp`, `hc/hw`, `hj`, VoteBase/NetReg bundles (L351-360).
   Limits L42-46 disclose lbar, given split, compute rent, but not `ht` as a ballot
   restriction nor `hc/hw`. First-date split is forced to `sα+sγ` by `first_data/atFirst`
   L272-287, not voted (disclosed L43-44).
3. (Q3) Neither NEGATIVE drops one named hypothesis of `wrong_loop` in the same model.
   `unlike_pay_NEGATIVE` is algebra on defined `hire=sα·pK·Y/k` L153, with no holder,
   claims, equilibrium or first date in the statement; header L32-33 adds those.
   `by_share_NEGATIVE` assumes exact proportional growth and `Kt≠0`, concludes share
   constant, not failure of the loop headline. Both are true, neither is a one-drop
   NEGATIVE for `wrong_loop`.
4. (Q4) `mended_by_wear` L231-233 is an identity for arbitrary `p,δ,It,Kt,x`: no
   `∑p=1`, `p≥0`, `0≤δ≤1`, or best-proportions hypothesis, despite header L27-28.
   `wrong_loop` itself composes `hit_loop` L369-385 by name and `wrong_date`; not hollow,
   but the "wrong start" is modelled as `lack=(1-left)` damage inside `hitOn` L269-270,
   i.e. loss taken as levy-like `lam=lev+(1-left)` (proof L396-398), disclosed L49-51.
5. (Q2) `wrong_witness` L521-530 applies `wrong_loop` and states `WrongLoop` plus
   `19/20≤left<1`: full loop conclusion. But half/half stocks, best 2/3-1/3, and shock
   chance 1/4 are inside `evenK/twoN/cutP` definitions, not the statement; header L25-26
   states them. It uses widened `lbar=3/25` (`ownD_wide` L515-519), not core `1/50`.
6. (Q5) Limits L38-47 are unusually honest (same part of every stock, par conversion,
   OPEN unlike holders and slow way back). Header L13-15 "wrong start lasts one date"
   is conditional on par conversion + `ht/hfirst/hcomp`, not unconditional.

Leak: sector hire `Σ hire·k=sα·Y` PAID (L182,215-219); households receive pooled
`x0j·(sαY+(sγY-ucC)-iN+(1-δ)K0)+ℓj·sωY-levy` L301-304, so unlike sector rates
CANCEL by pooling — single-sector holders are outside the model (OPEN L38-39).
`uses` L307-308 balances eats + net new sector stocks + compute investment `iN` +
levy + `uc·C` against actual `Y`: PAID/CANCELS in aggregate. Two named residues:
levy is charged on best-stocks output `lev·yN`, not actual `Y=left·yN` (L304,308) —
households pay levy on phantom output, receiver line NOWHERE in file; oversized sector
term `pK·z0-(1-δ)k0g<0` is sale back at par with no price line (assumed, L40-41).
Compute: `sγY-ucC-iN` may be paid from claims income when rent is short (L45-46,298).

## 3. CoreBrokenPromise @20b30c13

Headlines quoted:
- `promise_broken_NEGATIVE` L179-194: `(b : VoteBase D lbar) (hj) (hu) (hx0) (hP) (hP1)
  (hlev) (hrow) (hp : ∀ q, p q ∈ Icc D.tlo D.thi) (hlo : ∀ q, D.tlo < p q) (t)
  (hG : ∀ i ∈ G, D.ℓ i = 0) (hvote : ∀ x, (∀ j, 0 ≤ x j) →
  Decisive (D.rule.weights x) D.rule.quota G) (hR : 1 - 1/card Q ≤ R.quota) :
  (∀ q, ∃ c z a, Outcome … (promiseW … t q) c z a) ∧ ∀ c z a, (∀ q, Outcome …) →
  (∃ v, (∀ q, IsWorth …) ∧ ∃ q, ∀ q', ¬ BeatsBy R D.x0 v q' q) ∧
  ∀ q n, t ≤ n.1 → 0 < levy·u → z q n 2 = p q ∧ Moves … (ySplit … D.tlo)`
- `open_kept` L145-146: `W.VoteEq c z a → τ ∈ Icc (W.lo n) (W.hi n) → ¬ W.Moves …`.

Problems, worst first:
1. (Q1/Q3) Header L28-31 "overturned at every node" overstates conclusion: `Moves`
   L193-194 is a decisive coalition all of whom gain from a one-node split change with
   later returns given; no new equilibrium, actual overturn, or foresight is proved
   (limits L38-39,44 disclose the last two, header verb does not). It is not a one-drop
   NEGATIVE against a headline in this file; bindingness is removed by construction
   (`promised` L158-160, ballot reopened to `D.tlo` in the Moves statement).
2. (Q1) Unnamed hypotheses: `hvote` L185 — `G` decisive for **every** nonnegative weight
   vector `x`, far stronger than "have the votes by the voting rule" L40-41; `hR`
   quota for the first vote L186; `hp/hlo`, `hj`, VoteBase, chances/levy/row bundles,
   finite nonempty `Q` L179-186. Header L16-17 also omits that promises fix only the
   split, rule stays `D.rule` (L159-160; limit L42).
3. (Q4 hollow) `open_kept` L146 is exactly the `split_unbeaten` field of `VoteEq`;
   header L24 admits this. Conclusion supplied by structure field.
4. (Q1) `gain_split` L72-75 omits in header L21-22 VoteBase/InfOK/`0<kN,0<cap,0<lam`;
   sign hypothesis `hg:0<(τ-z n 2)(lab i n-xN…i)` is the gain condition itself in
   share form. `idle_owns` L130-131 needs `∀j,0≤x0j·K0`, `lab i=0` at all nodes, `0<kN`;
   header L23 omits the x0 sign condition.
5. (Q2/Q4 composition) `promise_witness` L264-274 applies `promise_broken_NEGATIVE`
   L285-307 and states outcomes, unbeaten promise, Moves from date 1: full conclusion,
   except splits `1/2,1`, idle voter, and levy>0 are inside `twoSplits/idleV/tightRule`,
   not the statement (levy positivity proved in proof L278-284, dropped from statement).
   Composition names `plan_stands` L195 and `gain_split/idle_owns` L217-227: no problem.
6. (Q5) OPEN limits L38-44 honest. "So a vote held once is not enough to bind" L34 is
   broader than Moves-at-`tlo` under `hvote/hR/hlo`.

Leak: split gain `d=(τ-z2)·lam·Y·(lab i-xN i)` L77; summed over households it CANCELS
iff `Σlab=ΣxN=1`, which is not stated/proved in this file — G's gain PAID by other
households' higher levy share, beside-core balance. No new stock/claim/person receives
goods; promise itself creates no quantity. Idle household's consumption PAID by claim
return in core (`idle_owns` only proves `xN>0`).

## 4. CompleteLoopBorrowForever @61cb503f

Headline quoted: `small_limit_loop` L886-897:
`(hb : VoteBase D lbar) (k : ℕ) (hj : ∀ j, 0 < D.ℓ j ∨ βj(1-δ)^(1-σj) < 1) :
∃ m0 M cT ch ε, 0 < m0 ∧ 0 < cT ∧ 0 < ε ∧ ∀ (S) [Fintype S] [DecidableEq S] [Nonempty S]
(W : VInf S I κ J), W.toVData = D → InfOK W lbar k → ∀ s, SmallF W s ε →
∃ z a, VoteEqF W s cT z a ∧ (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
(∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧ ∀ j n, -s j n ≤ a j n`
with `SmallF` L127-129: `lims : Lims … s` (s≥0; shut s=(1-δ)bef s) and
`small : ∀ j n, s j n ≤ ε * (W.lq * W.ℓ j)`; `VoteEqF` L95-111 (AllocF + unbeaten).

Problems, worst first:
1. (Q2) No witness in this file applying `small_limit_loop` at yearly numbers; joint
   satisfiability of VoteBase+hj+InfOK+SmallF with `s>0` is not shown here (later files
   BorrowSmall/Zero supply economies, at the other named commit). Header PROVED L31-34
   rests on satisfiability elsewhere.
2. (Q1) Header order L22-27 omits `hj`, VoteBase bundle, InfOK bundle (levy≤lbar,
   kap∈{0,1}, rows≤k, chances), and that `ε` bound is `ε·(lq·ℓj)` with `lq` the least-
   labour factor from `W.keep`, not simply labour share. `Lims.shut` and who-never-works
   may not owe are honestly flagged L41-45; limits given not voted L46.
3. (Q3) No NEGATIVE in file. Large-limit existence OPEN L54-55, pointing to
   BorrowSmall; that is a label, not a NEGATIVE theorem here.
4. (Q1/Q4) Docstring L884-885 "all claims less all debts add up to capital" is not a
   stated conjunct; it is `AllocF.clear : z n 0 = ∑ j, a j n` L101 inside the defined
   `VoteEqF`, with `z n 0` capital carried out, plus `-s≤a` L897. Existence is not
   hollow: composition `loans_on_every_tree`→`loans_limit`→`split_unbeatenF/
   invest_unbeatenF` by name L857-880. But `loans_limit` L389-402 assumes for all cuts
   `VoteEqL/SlopesL/VHypT/bands/ZBox/nb` — supplied only inside `small_limit_data`.
5. (Q1) `zero_is_core_inf` L134-137 needs `0<K0`, `∀j,0≤x0j`, `∀n,0<kN`, unnamed in
   header L35. `slopesF_of_limit/loans_limit` header L36-37 "equilibria on cuts have a
   limit" omits the slope/band/box hypotheses L392-402.
6. (Q5) Labels honest: uniqueness not claimed L17-18, ε not computed/depends k L50,
   debtor votes zero L51, default/fixed interest outside L52-53, large OPEN.

Leak: debt is negative `a`; `clear` L101 `Σa=z n 0≥m0>0`, so positive claims exceed
capital carried out by total debt — PAID only if debtor's future claim return
(`r·ain`, negative) is charged in consumption; that balance is in core `cN/nums`, not
proved in this file. New borrowing up to `s` received today against that future charge:
CANCELS over dates if return is paid. Shut-node limit wear `s=(1-δ)bef s` (Lims):
the `(1-δ)` part of a binding debt limit disappears by rule with no payer line —
NOWHERE, assumed rule disclosed L41-43. Levy/compute/capital lines are core lines,
unchanged; no receiver for levy in file.

## 5. CompleteLoopBorrowSmall @61cb503f

Headlines quoted:
- `fixed_limit_loop` L91-96: `(hb : VoteBase D lbar) (hj) : ∃ m0 M cT ε, … ∧
  ∀ S W, W.toVData=D → InfOK W lbar 0 → (∀ n, W.kap n = 1) → ∀ b,
  (∀ j, 0 ≤ b j ∧ b j ≤ ε * (W.lq * W.ℓ j)) → ∃ z a, VoteEqB W b cT z a ∧ band ∧ ∀ j n, -b j ≤ a j n`
- `small_limits_used` L137-140: `∃ D, VoteBase D (1/50) ∧ ∀ ε > 0, ∃ W s c z a,
  W.toVData = D ∧ InfOK W (1/50) 0 ∧ SmallF W s ε ∧ VoteEqF W s c z a ∧ ∀ n, a 1 n < 0`
- `large_limit_NEGATIVE` L205-208: abstract `TreeEcon`, `(hl : Limits T j (p+s j))
  (hm : par n = some m) (hp : p m = -s j m) (hy : y j n + s j n ≤ r n * s j m) :
  ¬ 0 < cN T r y j p n`.

Problems, worst first:
1. (Q3) `large_limit_NEGATIVE` is not drop-one in the same model: no VoteBase/InfOK/
   SmallF/equilibrium, and smallness `s≤ε(lqℓ)` is replaced by new assumptions `hp`
   (debt at old limit) and `hy` (income+new limit ≤ debt service). Conclusion is one
   household's consumption ≤0, not failure of `small_limit_loop` existence. Docstring
   L201 "drop only that a limit is small beside wages" is false as stated; header
   L29-31 and OPEN L42-44 are more honest. No witness that `hy` is attainable in a core
   economy with a large limit.
2. (Q1/Q2) `small_limits_used`: `W` depends on `ε` — first-year labour gap
   `g=min(1/4, ε/(4w))` L153, `gapW` L118-131 — while only `D=W.toVData` is fixed.
   Header L23-25 "one yearly economy… limits within ε" omits that the economy's
   first-year wages move with ε (Zero file L50-51 admits it). Also `SmallF W s ε` uses
   the arbitrary `ε`, not the `ε` from `small_limit_loop` for `D`; header L24-25 "also
   at limits that small_limit_loop allows" needs choosing ε below that uncomputed
   bound, not stated. Composition is `loans_used`+`open_same` L187-188, not
   `small_limit_loop`. Limits L35-41 honestly note closed form, no shocks, fixed split.
3. (Q1) `fixed_limit_loop` header L20-22 omits `hj`, `InfOK W lbar 0` (k=0), financing
   open `kap=1` everywhere, `lq` factor, and that conclusion has capital band but no
   capacity band (L96). Docstring L88-90 names financing open.
4. (Q4) `open_same` L69-70 is definition-unfolding equivalence of `VoteEqF` (constant
   limit, kap=1) and `VoteEqB`; `b` sign unrestricted. Not hollow as a bridge, but no
   existence content. `fixed_limit_loop` composes `small_limit_loop`+`open_same` by
   name L97-102: no problem.
5. (Q5) OPEN large limits L42 honest; "somebody uses them" title claim is
   ε-dependent-economy as above.

Leak: `held` L178-181: worker `-(24/25)(g·w)`, owner `K+(24/25)(g·w)`, sum `K`:
debt PAID/CANCELS against owner's extra claims. First-year wage gap `lessFirst`
L111 sums to 1: CANCELS. In `large_limit_NEGATIVE`, debt service `r n·s j m` has no
receiver in the abstract statement — NOWHERE; `r,y,s` arbitrary. Levy/compute core
lines unchanged, no receiver in file.

## 6. CompleteLoopBorrowZero @61cb503f

Headlines quoted:
- `back_to_core` L916-935: `(hb : VoteBase D lbar) (k) (hj) : ∃ m0 M cT ch ε, … ∧
  ∀ S W, W.toVData=D → InfOK W lbar k → (∀ sq, (∀ q, SmallF W (sq q) ε) →
  (∀ j n, Tendsto (sq q j n) → 0) → ∀ zq aq, (∀ q, VoteEqF W (sq q) cT …) →
  (∀ q, InBand m0 M cT ch (zq q)) → ∃ φ, StrictMono φ ∧ ∃ z a, W.VoteEq cT z a ∧
  InBand … ∧ node-by-node convergence) ∧ ∀ s, SmallF W s ε → ∃ zq aq z a, …`
- `fixed_limit_NEGATIVE` L993-998: `∃ D, VoteBase D (1/50) ∧ ∀ ε > 0, ∃ W s c z a,
  W.toVData=D ∧ InfOK W (1/50) 0 ∧ SmallF W s ε ∧ VoteEqF W s c z a ∧
  ∀ c' z', ¬ W.VoteEq c' z' a`.
- `zero_witness` L970-975: yearly `W,s,c,zq,aq,z,a` with `s>0`, equilibria at
  `s/(q+1)`, core limit, subsequence convergence.

Problems, worst first:
1. (Q3) `fixed_limit_NEGATIVE` does not drop only "limits go to zero" in one economy:
   `W` and `s` depend on `ε` (via `small_limits_used`, first-year wages move, admitted
   L50-51), there is no fixed limit, no sequence, no convergence, no InBand in the
   statement. Docstring L989-992 "at a fixed limit… taken again and again, it converges
   to itself" is not in the statement L993-998. Conclusion `∀c'z', ¬VoteEq c'z'a`
   (same `a`, owing) is proved L1003-1004, but that is not failure of `back_to_core`
   for a fixed-limit sequence in a fixed economy.
2. (Q1) `back_to_core` header L19-22 omits each `sq q` must satisfy `SmallF ε`
   (Lims shut-wear + `≤ε(lqℓ)`), VoteBase/hj/InfOK bundles; InBand is disclosed L43-44,
   subsequence/node-by-node L45-48, shut rule L49. Second part needs `SmallF W s ε`,
   header "any small limit" L22 is that, unnamed ε.
3. (Q1/Q4) Steps header L29-34: `loans_closed` L659-674 assumes convergence of limits,
   decisions and claims, `LoanOK` for each q, `VHypT`, band and ZBox for each q —
   "a limit of equilibria is an equilibrium" omits all of these; limit `s` is not
   assumed SmallF. `slopesF_of_votes` L573-578 assumes unbeaten fields plus section
   `AllocF/VHypT/ZBox/band` variables; converse claim L31-33 is for equilibria in band
   with those standing conditions, not every equilibrium simpliciter.
4. (Q2) `zero_witness` applies `back_to_core` L982-988 and states s>0, equilibria,
   core limit, convergence: full conclusion except InBand is dropped from statement
   and owing is not shown (disclosed L50). `small_limits_closed` L858-871 composes
   `small_limit_data`+`loans_closed` by name: no problem.
5. (Q5) Labels honest on OPEN band-for-all-equilibria L43-44, every-core-equilibrium-as-
   limit L47, uniqueness/rate L45-48. NEGATIVE label excess is problem 1.

Leak: no new quantity; debt `a1<0` in NEGATIVE is PAID/CANCELS as in BorrowSmall
(owner holds `K+debt`). In the limit debt vanishes node by node and core `VoteEq`
limits force `a≥0`; repayment is charged through each equilibrium's consumption/
return core lines, no separate payer line in this file. Shut-limit wear residue as in
BorrowForever: NOWHERE, assumed `Lims.shut` L49. Levy receiver: NOWHERE in file,
beside-core.

---

## Summary counts

Files with a worst problem: 6/6. One-drop NEGATIVE failures: SeparateRights,
WrongSectors (both), BrokenPromise, BorrowSmall, BorrowZero; BorrowForever has no
NEGATIVE. Hollow/field conclusions: `open_kept`, `sale_kept` (weakening),
`mended_by_wear` (identity), `open_same` (bridge). Leak NOWHERE residues: levy
receiver in all files (beside-core); entitlement paid from α (CANCELS); wrong-sector
levy on phantom best output + par sale-back; shut-limit debt wear; abstract debt
service in `large_limit_NEGATIVE`; `wrong_date` stocks without `Σk=K`.
No file found problem-free; witnesses `rights_witness`, `wrong_witness`,
`promise_witness`, `zero_witness` state their full loop conclusions with only
definition-hidden numbers noted above.
