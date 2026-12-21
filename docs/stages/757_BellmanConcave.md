# Stage 757: concavity is preserved by the Bellman operator (`BellmanConcave`)

Status: PROVED

File: [`formal/BellmanConcave.lean`](../../formal/BellmanConcave.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 4 clean audits, no sorryAx).

## What is proved
- (i) `sup_concave`. Let `G ⊆ E × A` (states × actions, any real vector spaces) be a convex feasible graph and `F`
  jointly concave on `G`. Then `x ↦ sup {F(x,a) : (x,a) ∈ G}` is concave on any convex set of states where every state
  has a feasible action and the values are bounded above. No maximiser is needed. The proof takes actions within `ε`
  of each supremum, mixes them (the mixture is feasible because `G` is convex) and lets `ε → 0`.
- (ii) `cont_concave`. The objective `r(x,a) + β Σ_s π_s V(g_s(x,a))` is jointly concave under these conditions: `r`
  is jointly concave, `V` is concave on `D`, each `g_s` is an affine map into `D`, and `β, π ≥ 0`. Next-period wealth
  `R(W − c) + y_s` is affine.
- (iii) `bellman_concave`: (i) and (ii) together. The Bellman operator maps concave continuation values to concave values.
- (iv) `concave_of_tendsto` and `value_concave`. Concavity survives pointwise limits, so value iteration from a concave
  start converges to a concave value function whenever it converges at all. For a finite state space, convergence
  comes from 258 `blackwell_fixed_point`. For the log saver the value `A + log W/(1−β)` is verified directly.
- (v) `loop_rate_concave`, `loop_ideals` and `loop_vote`. Inside the 711 loop, household `k` values retention rate `λ` at
  `Σ_s π_s [u(p_s + λ q_s) + β W(p'_s + λ q'_s)]`. Here `u` is concave period utility and `W` is the concave
  continuation value from (iv). Payout and next wealth are affine in `λ`, with slopes of any sign. This value is
  concave in `λ`. Ideal rates exist if `u` and `W` are also continuous, and then:
  - the median vote is strategy-proof (755 `concave_strategyproof`);
  - the median vote is undefeated (723 `voted_undefeated`).

## What it means
723 and 745 derived single-peaked retention preferences only for one-period affine payouts. 757 removes that
restriction. In the full loop the continuation value is concave, so the value of the rate is concave and the voted
retention rate is the truthful, undefeated median every period. The one remaining requirement is that value iteration
converges for the economy at hand. That is proved for finite states (258) and for the log saver; see below.

## Not claimed / OPEN
- Convergence of value iteration on a continuum of states with unbounded rewards. CRRA with γ ≠ 1 on `(0,∞)` is not
  covered by 258. (The log case is verified directly; 744/746 handle shocks with log.)
- Strict concavity. Ideal points may form an interval, and the median uses any selection, which 755 already allows.
- Non-convex feasible sets, such as indivisible project sizes.

## Witness / NEGATIVE backfill (check-first, this round)
No witness/NEGATIVE pair was present in `formal/BellmanConcave.lean`; added
`BellmanConcave.loop_rate_concave_witness` (one state, probability `1`,
`u = 0`, `W x = -(x ^ 2)`, `β = 1 / 2`, `p = q = p' = 0`, `q' = 1`;
`loop_rate_concave` applied by name) and
`BellmanConcave.loop_rate_concave_without_discount_NEGATIVE` (same model with
`β = -1`, dropping the named hypothesis `hβ : 0 ≤ β`; the loop value is
`λ ↦ λ ^ 2`, not concave on `[0, 1]`), each with a qualified
`#print axioms`. Note label PROVED aligns with the module header
(Status: PROVED); no mismatch.
Honest status of this round: the additions are **not compiled** (no local
compile run) and the new axiom audits are **not in evidence** until a
compile/CI verdict covers them.
