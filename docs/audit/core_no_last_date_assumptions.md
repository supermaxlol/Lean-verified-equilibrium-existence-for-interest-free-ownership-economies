# Assumptions of `complete_no_last_date`

Base head: `95a7015e`. Theorem:
`CompleteLoopVoteTreeJoin.complete_no_last_date`
(`formal/CompleteLoopVoteTreeJoin.lean:153`).

This table lists every hypothesis of the theorem, with `VoteBase` unfolded
through `Base`, `Regular`, `MktReg` and `TopReg` to its leaf conditions.
Count: 8 named hypotheses on the theorem itself (one of them is `VoteBase`),
and 64 leaf conditions inside `VoteBase`
(12 in `Base` outside its three bundles, 14 in `Regular`, 25 in `MktReg`,
3 in `TopReg`, 10 added by `VoteBase`).

Classes, as asked:

- **Primitive**: preferences, endowments, technology, starting state, or a
  parameter of the economy. Not something the model is asked to produce.
- **Size condition**: a bound that numbers must satisfy for the proof to
  close (a levy small enough, patience low enough, and so on).
- **Rule limit**: a limit on the levy rule, the ballot, or the voting rule.

The example that meets the whole list at once is `risk_witness`
(`CompleteLoopVoteTreeJoin.lean:364`): two households, one compute unit,
one sector, yearly numbers (`yearG`, chosen hours), votes by claims
(`majorityRule`), the tight levy rule, a budget cut with chance `1/4` after
every history (`shock`, `cutP`), `u = 1/10000`, `lbar = 1/50`, `k = 1`.
`owner_risk_witness` (same file) is the same economy with the second
household owning all claims at the start and never working; it is the
example for the second half of `hj`. `yearD_base`
(`CompleteLoopVoteTreeWitness.lean:80`) is the fixed-hours yearly economy
meeting `VoteBase` on its own. Where a row says "`risk_witness`", that
witness, through `hours_base yearG_base`, is the proof the row can be met.

## The objects the theorem is about

These are given, not assumed to satisfy anything beyond the rows below.
They are listed so nothing is hidden in a binder.

| Lean name | Plain meaning | Class | Example |
|---|---|---|---|
| `St` `[Fintype St] [DecidableEq St] [Nonempty St]` | The set of shocks that can come at a date. Finite, and at least one shock exists. | Primitive | `Bool`: cut or no cut (`risk_witness`) |
| `I` `[Fintype I] [DecidableEq I] [Nonempty I]` | The households. Finitely many, at least one. | Primitive | `Fin 2` |
| `κ`, `J` `[Fintype κ] [Fintype J]` | Compute types and sectors. Finitely many; either may be empty as a type, though `Regular.cap_pos` then cannot hold for `J`. | Primitive | `Fin 1`, `Fin 1` |
| `e : St → Disturbance` | What each shock does to the institution (none, budget cut, cost surge, and five others in `Disturbance`). | Primitive | `shock`: `true` is a budget cut, `false` is nothing |
| `x0 : InstitutionalState` | The institution at the start: governance, archive, gates, evidence, appeal, facilities, budget and its four costs. | Primitive | `canonicalInstitutionalState`, budget 100, four costs of 25 |
| `f : LevyRule St` | The levy rule: from the history and the institution's state, a whole number of levy units. Any rule at all; only `hlev` and `hrow` limit it. | Rule limit | `tightRule canonicalInstitutionalState` |
| `P : List St → St → ℝ` | The chance of each next shock after each history. | Primitive | `cutP`: cut `1/4`, no cut `3/4`, after every history |
| `D : VData I κ J` | The economy that does not depend on the tree: primitives `D.P`, first claim shares `D.x0`, curvature `D.σ`, labour shares `D.ℓ`, production `D.prod`, work costs `D.work`, capacity wear `D.dc`, capacity unit cost `D.bc`, split limits `D.tlo`, `D.thi`, voting rule `D.rule`. | Primitive | `hoursD yearG ![1, 0] (1/5) 100 0 1 majorityRule` |
| `D.P : CanonicalPrimitives I κ J` | Patience `β`, technology `A`, shares `α`, `γ`, wear `δ`, `lam`, labour bound `Lbar`, first capital `K0`, first shares `x0`, compute prices `q`, `a`, capacities `cap`, `retainedRate`, `floorRate`. Note: `D.x0`, not `D.P.x0`, is the first shares the vote economy uses; `D.P.lam`, `retainedRate` and `floorRate` are not constrained by `VoteBase` and do not enter this theorem. | Primitive | `scarceP`: capital share 0.33, compute share 0.05, wear 0.08, patience 0.96 and 0.94, `K0 = 64` |
| `D.prod : Mkt` | Production as an input: output `Y C K`, compute rent `rn C K`, compute demand `D K`, full output `top K`, binding-output scale `bs K`, shares `α`, `γ`, labour's kept share `ω`, exponent `g`, compute running cost `uc`. | Primitive | `hoursMkt yearG` (chosen hours); `fixedL scarceP` in `yearD` |
| `D.rule : VotingRule I` | Vote weights as a function of claim shares, a quota, and weights nonnegative at nonnegative shares (the last is a field of `VotingRule` itself). | Rule limit | `majorityRule`: weights are the shares, quota `1/2` |
| `u : ℝ` | What one levy unit costs, as a share of output. | Primitive | `1/10000` |
| `lbar : ℝ` | The largest levy, as a share of output, that the theorem allows. | Size condition | `1/50` |
| `k : ℕ` | The most closures (financing shut) allowed in a row. | Rule limit | `1` in `risk_witness` |

## Hypotheses on the theorem itself

| Lean name | Plain meaning | Class | Example |
|---|---|---|---|
| `b : VoteBase D lbar` | All 64 leaf conditions in the tables below. Nothing about a tree, a range, or an equilibrium is inside it. | See below | `hours_base yearG_base`; `yearD_base` |
| `hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1` | Every household either has some labour, or is impatient enough, given wear and curvature, that living off its claims at the worst return is worth a finite amount. This is the one condition a never-working owner needs. | Size condition | First half: both households in `risk_witness`. Second half: the owner in `owner_risk_witness` (curvature `3/2`, patience 0.94). It fails at curvature two, patience 0.96, wear 0.08 |
| `hu : 0 ≤ u` | A levy unit does not pay the economy; its cost share is nonnegative. | Size condition | `u = 1/10000` |
| `hx0 : InstitutionalViability x0` | The institution starts viable: evidence sound and admissible (`KEvidence`); authority covers all powers with no unchecked holder, separation, independent verification, one common standard, concentration below one half, and budget covering the four costs (`KAuthority`); the appeal is meaningful (`KAppeal`); rules can be revised by a valid append-only procedure (`KRevision`); access pathways are eligible and resilient, with financing registration the critical gate (`KAccess`). | Primitive | `canonical_institutional_viability` |
| `hP : ∀ h s, 0 < P h s` | Every shock can come after every history. No history is ruled out. | Primitive | `cutP`: `1/4` and `3/4` |
| `hP1 : ∀ h, ∑ s, P h s = 1` | The chances after each history add up to one. | Primitive | `cutP` |
| `hlev : ∀ n, (levyAt e x0 f (ihl n) : ℝ) * u ≤ lbar` | At every history, the levy the rule raises costs at most `lbar` of output. | Rule limit | Tight rule raises at most two administrations, 200 units; `200 * (1/10000) = 1/50 = lbar` |
| `hrow : ∀ n, row (itree St) (fun n => switchAt e x0 f (ihl n)) n ≤ k` | Financing is never shut more than `k` dates in a row, on any history. | Rule limit | Tight rule: at most once in a row (`raise_row_inf`), so `k = 1` |

## Inside `VoteBase`: the fields of `Base`

`Base D lbar` (`CompleteLoopVoteTreeRange.lean:233`) is three bundles
(`reg`, `mreg`, `top`, unfolded in the next three tables) and these twelve.

| Lean name | Plain meaning | Class | Example |
|---|---|---|---|
| `Base.β_lt_one : ∀ j, D.P.β j < 1` | Every household discounts the future at least a little. With `Regular.β_pos`, patience is in `(0, 1)`. | Primitive | 0.96 and 0.94 |
| `Base.σ_gt_one : ∀ j, 1 < D.σ j` | Curvature above one for every household. | Primitive | `σ = 2` in `yearG`; `3/2` in `ownG` |
| `Base.ℓ_nonneg : ∀ j, 0 ≤ D.ℓ j` | No household has negative labour share. | Primitive | `risk_witness` (efficiencies 1 and 2) |
| `Base.ℓ_sum : ∑ j, D.ℓ j = 1` | Labour shares add up to one. | Primitive | `risk_witness`; `1/2 + 1/2` in `yearD` |
| `Base.δ_pos : 0 < D.P.δ` | Capital wears out at a positive rate. | Primitive | `δ = 0.08` |
| `Base.δ_lt_one : D.P.δ < 1` | Capital does not wear out completely in one date. | Primitive | `δ = 0.08` |
| `Base.lbar_nonneg : 0 ≤ lbar` | The levy bound is not negative. | Size condition | `lbar = 1/50` |
| `Base.tlo_nonneg : 0 ≤ D.tlo` | The ballot may not put a negative share of the levy on capital. | Rule limit | `tlo = 0` |
| `Base.tlo_le : D.tlo ≤ D.thi` | The split ballot's range is not empty. | Rule limit | `0 ≤ 1` |
| `Base.thi_le_one : D.thi ≤ 1` | The ballot may not put more than the whole levy on capital. | Rule limit | `thi = 1` |
| `Base.cap_ok : D.thi * lbar < D.prod.α` | Even at the largest levy, with the ballot putting as much of it on capital as allowed, capital keeps a positive share of output. | Size condition | `1 * (1/50) < 0.33` |
| `Base.wage_ok : (1 - D.tlo) * lbar < D.prod.ω` | Even at the largest levy, with the ballot putting as much of it on labour as allowed, labour keeps a positive share of output, net of the cost of work. | Size condition | `risk_witness` (`yearG_base.wage_ok`); in `yearD`, `(1/50) < 1 - 0.33 - 0.05` |

## Inside `VoteBase`: `Regular D.P`

`Regular` (`EndogenousLoopClosure.lean:177`), the standing conditions on
the primitives. Note `x0_pos` and `x0_sum` here are about `D.P.x0`, the
primitives' first shares, not the `D.x0` the vote economy starts from;
`VoteBase` separately requires `D.x0` nonnegative and adding to one, and
allows a household to start with no claims.

| Lean name | Plain meaning | Class | Example |
|---|---|---|---|
| `Regular.β_pos : ∀ i, 0 < P.β i` | Every household values the future at all. | Primitive | 0.96 and 0.94 |
| `Regular.A_pos : 0 < P.A` | Technology level is positive. | Primitive | `scarceP_regular` |
| `Regular.α_pos : 0 < P.α` | Capital's share in the primitives is positive. (The share production pays is `D.prod.α`, in `MktReg`.) | Primitive | 0.33 |
| `Regular.α_lt_one : P.α < 1` | Capital's primitive share is below the whole of output. | Primitive | 0.33 |
| `Regular.δ_le_one : P.δ ≤ 1` | Wear at most complete. Weaker than `Base.δ_lt_one`, which is the one that binds. | Primitive | 0.08 |
| `Regular.K0_pos : 0 < P.K0` | The economy starts with positive capital. | Primitive | `K0 = 64` |
| `Regular.x0_pos : ∀ i, 0 < P.x0 i` | Every household's primitive first share is positive. | Primitive | `scarceP_regular` |
| `Regular.x0_sum : ∑ i, P.x0 i = 1` | Primitive first shares add up to one. | Primitive | `scarceP_regular` |
| `Regular.Lbar_pos : 0 < P.Lbar` | The labour bound in the primitives is positive. | Primitive | `scarceP_regular` |
| `Regular.γ_pos : 0 < P.γ` | Compute's primitive share is positive. | Primitive | 0.05 |
| `Regular.γ_lt_one : P.γ < 1` | Compute's primitive share is below the whole of output. | Primitive | 0.05 |
| `Regular.unitCost_pos : 0 < unitCost P.q P.a` | A unit of compute costs a positive amount at the primitive compute prices. | Primitive | `scarceP_regular` |
| `Regular.cap_nonneg : ∀ j, 0 ≤ P.cap j` | No sector starts with negative compute capacity. | Primitive | `scarceP_regular` |
| `Regular.cap_pos : 0 < ∑ j, P.cap j` | Total starting compute capacity is positive. | Primitive | Total capacity `1/4` (`year_start`) |

## Inside `VoteBase`: `MktReg D.prod`

`MktReg` (`CompleteLoopVoteMarket.lean:45`), what the votes ask of
production. All of it is technology: how output, rent and demand behave.
It is proved, not assumed, for the core's two production sides:
`fixedL_reg` (fixed labour) and `hoursMkt_reg` (chosen hours).

| Lean name | Plain meaning | Class | Example |
|---|---|---|---|
| `MktReg.α_pos : 0 < prod.α` | Capital is paid a positive share of output. | Primitive | 0.33 |
| `MktReg.γ_pos : 0 < prod.γ` | Compute is paid a positive share of output. | Primitive | 0.05 |
| `MktReg.ω_pos : 0 < prod.ω` | Labour keeps a positive share of output after the cost of its work. | Primitive | `risk_witness`; `0.62` in `yearD` |
| `MktReg.shares : prod.α + prod.γ + prod.ω ≤ 1` | The three kept shares do not exceed output. The gap, if any, is the cost of work. | Primitive | `risk_witness`; equality in `yearD` |
| `MktReg.g_lt_one : prod.g < 1` | Output rises with capacity at a diminishing rate: the exponent is below one. | Primitive | `g = γ = 0.05` in `yearD` |
| `MktReg.γ_le_g : prod.γ ≤ prod.g` | The exponent is at least compute's share. | Primitive | Equality in `yearD` |
| `MktReg.uc_pos : 0 < prod.uc` | Running a unit of compute costs a positive amount. | Primitive | `fixedL_reg` / `hoursMkt_reg` |
| `MktReg.D_pos : 0 < K → 0 < prod.D K` | At positive capital, some compute is demanded. | Primitive | As above |
| `MktReg.D_mono` | Compute demand does not fall when capital rises. | Primitive | As above |
| `MktReg.D_cont` | Compute demand moves continuously with capital (above zero). | Primitive | As above |
| `MktReg.bs_pos : 0 < K → 0 < prod.bs K` | The binding-output scale is positive at positive capital. | Primitive | As above |
| `MktReg.bs_mono` | The binding-output scale does not fall when capital rises. | Primitive | As above |
| `MktReg.bs_cont` | The binding-output scale moves continuously with capital (above zero). | Primitive | As above |
| `MktReg.Y_pos : 0 < C → 0 < K → 0 < prod.Y C K` | Positive capacity and capital produce positive output. | Primitive | As above |
| `MktReg.Y_mono` | Output does not fall when capacity or capital rises. | Primitive | As above |
| `MktReg.Y_div_anti` | Output per unit of capital does not rise when capital rises. | Primitive | As above |
| `MktReg.Y_cont` | Output moves continuously in capacity and capital (both above zero). | Primitive | As above |
| `MktReg.Y_binding : C ≤ prod.D K → prod.Y C K = prod.bs K * C ^ prod.g` | When capacity is at or below demand, output is the binding formula. | Primitive | As above |
| `MktReg.Y_le_top : prod.Y C K ≤ prod.top K` | Output never exceeds full output at that capital. | Primitive | As above |
| `MktReg.top_mono` | Full output does not fall when capital rises. | Primitive | As above |
| `MktReg.top_div_anti` | Full output per unit of capital does not rise when capital rises. | Primitive | As above |
| `MktReg.rn_eq : prod.rn C K = prod.γ * prod.Y C K - prod.uc * min (prod.D K) C` | Compute rent is compute's share of output minus the running cost of the compute actually used. | Primitive | As above |
| `MktReg.rn_nonneg : 0 ≤ prod.rn C K` | Compute rent is never negative. | Primitive | As above |
| `MktReg.rn_pos_iff : 0 < prod.rn C K ↔ C < prod.D K` | Rent is positive exactly when capacity binds (below demand). | Primitive | As above |
| `MktReg.at_demand : prod.γ * (prod.bs K * prod.D K ^ (prod.g - 1)) = prod.uc` | At demand, the last unit of compute earns exactly its running cost. | Primitive | As above |

## Inside `VoteBase`: `TopReg D.prod`

`TopReg` (`CompleteLoopVoteTreeRange.lean:77`), what the capital range
asks of full output. Proved for both production sides: `fixedL_top`,
`hoursMkt_top`.

| Lean name | Plain meaning | Class | Example |
|---|---|---|---|
| `TopReg.full : 0 < K → prod.top K ≤ prod.Y (prod.D K) K` | Full output is reached when capacity meets demand. | Primitive | `hoursMkt_top`; `fixedL_top` |
| `TopReg.zero : Tendsto (fun K => prod.top K / K) (𝓝[>] 0) atTop` | Near zero capital, full output per unit of capital grows without bound. This is what keeps capital off the floor. | Primitive | As above |
| `TopReg.inf : Tendsto (fun K => prod.top K / K) atTop (𝓝 0)` | At large capital, full output per unit of capital vanishes. This is what keeps capital under a top. | Primitive | As above |

## Inside `VoteBase`: the ten fields `VoteBase` adds

`VoteBase` (`CompleteLoopVoteTreeRange.lean:452`) extends `Base` with:

| Lean name | Plain meaning | Class | Example |
|---|---|---|---|
| `VoteBase.x0_nonneg : ∀ j, 0 ≤ D.x0 j` | No household starts with negative claims. Starting with none is allowed. | Primitive | `![1, 0]` in `risk_witness`; `![0, 1]` in `owner_risk_witness` |
| `VoteBase.able : ∀ j, 0 < D.ℓ j ∨ 0 < D.x0 j` | Every household has some labour or some claims at the start. A household with neither is the `no_means_inf_NEGATIVE` case: no equilibrium. | Primitive | Labour in `risk_witness`; claims for the owner in `owner_risk_witness` |
| `VoteBase.x0_sum : ∑ j, D.x0 j = 1` | First claim shares add up to one: claims are the whole of first capital. | Primitive | `1 + 0` |
| `VoteBase.work_nonneg : ∀ j C K, 0 < C → 0 < K → 0 ≤ D.work j C K` | Working never pays a household in goods; its cost is nonnegative. | Primitive | Chosen-hours cost (`hours_work`); zero in `yearD` |
| `VoteBase.work_sum : ∑ j, D.work j C K = (1 - prod.α - prod.γ - prod.ω) * prod.Y C K` | The households' work costs add up to exactly the part of output no share keeps. Nothing is left over and nothing is missing. | Primitive | `hours_work`; both sides zero in `yearD` |
| `VoteBase.dc_nonneg : 0 ≤ D.dc` | Compute capacity does not grow by itself. | Primitive | `dc = 1/5` |
| `VoteBase.dc_lt_one : D.dc < 1` | Capacity does not wear out completely in one date. | Size condition | `dc = 1/5` |
| `VoteBase.bc_pos : 0 < D.bc` | A unit of new capacity costs a positive amount. | Primitive | `bc = 100` |
| `VoteBase.quota : 1 / 2 ≤ D.rule.quota` | A ballot needs at least half the vote weight to carry. Below half, ballots can cycle. | Rule limit | `majorityRule`, quota exactly `1/2` |
| `VoteBase.weights_cont : ∀ j, Continuous fun x => D.rule.weights x j` | Each household's vote weight moves continuously with the claim shares. | Rule limit | Weights are the shares (`continuous_apply`) |

## What is not assumed

- No equilibrium, range, price or plan is supplied. The bands `[m0, M]`
  and `[cT, ch]`, the plan `z` and the claims `a` are produced.
- The levy rule `f` is not assumed to be chosen by vote, to react to
  failures, or to refill anything. Only `hlev` and `hrow` limit it. The
  tight, refill and amended rules are instances proved separately
  (`tight_no_last_date`, `refill_no_last_date`, `amended_no_last_date`).
- Uniqueness is not assumed and not claimed.
- No shock is assumed away: `hP` says every shock in `St` can come after
  every history. A shock outside `St`, that nobody forecast, is not in
  this theorem.
- Hours responding to the split ballot are not assumed; in this theorem a
  split vote moves who pays and leaves hours as they are.
