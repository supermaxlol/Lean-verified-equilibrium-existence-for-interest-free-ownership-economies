# Strict read, newest 8 files, 2026-12-26

Sources: the existing summary of the newest 8 (read whole), reconciliations
(read whole), and the Lean files named below (headers and headline statements
read; proofs skimmed, not rechecked). Anything not copied from a file read for
this report is marked **REBUILT, NOT COPIED**. Guessed: nothing below is
guessed; where a statement could not be read, it says so.

Provenance limit, plain: the strict-8 set is the existing summary's set.
Three branch files could not be read in full and are rebuilt-not-copied.
Copies read may sit at an earlier fix commit than the recorded head; each
entry names both where they differ. CI verdicts are as recorded in the
summary table (mostly unknown at head); no statement below is claimed
CI-passed at its recorded head unless the table records green there.

## Strict read, newest 8, worst first

Set and worst-first order from the existing summary (read whole; it records that the full text was not saved, summary only). Five files on main `49bf9c62` were read directly (headers and headline statements; proofs skimmed). Three branch files could not be read in full: entries are REBUILT, NOT COPIED from the summary and the borrowing reconciliation. No false formal statement found in summary; risks are header/doc glosses.

### CoreFirmLives (main `49bf9c62`; `formal/CoreFirmLives.lean`)

Header quote (lines 37-39, copied):

> - `lives_witness` (**PROVED**): yearly numbers. A cut hits a firm, which loses less than it has. At
>   the next date it has lost its skill and has left, and another firm has entered and holds the
>   sector's stock.

Lean quote, `lives_witness` (lines 595-609, copied):

```lean
theorem lives_witness : ∃ (B cT : ℝ) (z : Plan (IHist Bool)) (a : Fin 2 → IHist Bool → ℝ),
    let W := hitOn shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP
      (netD twoN ownD) (1 / 20000) (fun n => inSec secW (harmW B n)) data_hit
    let n1 := ich (⟨0, Fin.elim0⟩ : IHist Bool) true
    HitLoop twoN shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP
      (1 / 20000) (fun n => inSec secW (harmW B n)) W cT z a ∧
    FirmLoop twoN (W.full cT) z a secW sizeW (harmW B) skillW ∧
    0 < fLoss (W.full cT) z (harmW B n1) n1 1 ∧
    fLoss (W.full cT) z (harmW B n1) n1 1 ≤ fK twoN (W.full cT) z secW (sizeW n1) n1 1 ∧
    ∀ s, let n2 := ich n1 s
      skillW n2 1 < 1 ∧ fK twoN (W.full cT) z secW (sizeW n2) n2 1 = 0 ∧
      fK twoN (W.full cT) z secW (sizeW n1) n1 2 = 0 ∧
      fK twoN (W.full cT) z secW (sizeW n2) n2 2 = stock twoN (W.full cT) z n2 1 ∧
      ∀ j, moved twoN (W.full cT) a secW (sizeW n1) (sizeW n2) n2 2 j
        = claim twoN (W.full cT) a n2 1 j
```

WORST: header says the cut firm 'loses less than it has' (37-38); Lean gives only 0 < fLoss ∧ fLoss ≤ fK … (lines 604-605) — at most, not strictly less. Witness does not show the firm survives with something left; equality (total loss) is allowed.

### CorePartPrices (main `49bf9c62`; `formal/CorePartPrices.lean`)

Header quote (lines 36-38, copied):

> - `parts_best` (**PROVED**): at these prices no plan of separate parts, for ever, does better than holding the
>   whole. So each part's market clears with everybody in the sectors' proportions, and the core's
>   equilibrium stays as it is.

Lean quote, `parts_best` (lines 343-346, copied):

```lean
theorem parts_best [Nonempty G] (h : Setting N W lbar c z a x L m0 M cT) (i j : I) {b : IHist S → G → ℝ}
    (hb : ∀ n g, 0 ≤ b n g) (hpos : ∀ n, 0 < eatP N W c z x (partPrice N W c z a x i) j b n) :
    ∀ ε > 0, ∀ᶠ T in atTop, worthP W j (eatP N W c z x (partPrice N W c z a x i) j b) T
      ≤ worthP W j (eatP N W c z x (partPrice N W c z a x i) j fun n g => pK N g * a j n) T + ε
```

WORST: header says 'each part's market clears' (37); no market-clearing theorem exists — parts_best is one household's plan comparison (worthP … ≤ … + ε eventually), same_price/whole_is_one are valuation identities. No supply=demand, no trades, no clearing at partPrice is stated. Header line 12 admits nobody trades; line 37 then claims clearing anyway.

### CompleteLoopPool (main `49bf9c62`; `formal/CompleteLoopPool.lean`)

Header quote (lines 17-19, copied):

> - `pool_loop`: the complete loop with no last date runs with the pool, and everybody foresees it. At every node each household's income is
>   what it earns, less what it puts in, and what it gets. The payments of the pool add up to zero.
> - `full_pool`: when everything is pooled each household has a fixed part of all wages, whatever happens.

Lean quote, `pool_loop` (lines 108-120, copied):

```lean
theorem pool_loop [Fintype St] [DecidableEq St] [Nonempty St] [Nonempty I]
    (b : VoteBase D lbar) (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1)
    (hu : 0 ≤ u) (hx0 : InstitutionalViability x0) (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hlev : ∀ n : IHist St, (levyAt e x0 f (ihl n) : ℝ) * u ≤ lbar)
    (hrow : ∀ n, row (itree St) (fun n => switchAt e x0 f (ihl n)) n ≤ k)
    (hN : NodeData D.ℓ D.tlo D.thi D.rule (itree St) (fun n => switchAt e x0 f (ihl n)) lq lab lo hi rl)
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    ∃ (cT : ℝ) (z : Plan (IHist St)) (a : I → IHist St → ℝ) (w : IHist St → ℝ),
      Loop e x0 f P u (placed e x0 f P D u (pool_data b.ℓ_nonneg hN h0 h1)) cT z a ∧
      (∀ n, 0 < w n) ∧
      (∀ j n, (placed e x0 f P D u (pool_data b.ℓ_nonneg hN h0 h1)).y cT z j n
        = lab j n * w n + net D.ℓ lab θ j n * w n) ∧
      ∀ n, ∑ j, net D.ℓ lab θ j n * w n = 0
```

WORST (summary line checked, not reproduced as stated): saved summary said 'covers full pooling only'; the statement read here allows any θ with 0 ≤ θ ≤ 1 in pool_loop, so that line is NOT verified from this copy. Verified limit instead: pool_helps is one date/given wage bill (header 21-22), joining/staying voluntary is OPEN (37), hours fixed (40), earnings must be known (41).

### CoreIdleYearly (main `49bf9c62`; `formal/CoreIdleYearly.lean`)

Header quote (lines 41-44, copied):

> - `split_votes_slow_wear` (**PROVED**): the conclusion of `split_votes`, with
>   `WearsSlow` in place of `Wears` and financing open. A vote equilibrium with no last date and no rule
>   on the use of compute. A voter compares every split on the ballot and every share of
>   investment, and output and rent there are those of the economy's own labour market.

Lean quote, `split_votes_slow_wear` (lines 720-728, copied):

```lean
theorem split_votes_slow_wear {L : ℕ} (b : SplitCore E x0 dc bc tlo thi r lbar)
    (h0 : capTot E.P ≤ demS E E.P.K0 ((1 - tlo) * lbar))
    (w : WearsSlow E dc (thi * lbar) ((1 - tlo) * lbar) t g0 L)
    (hj : ∀ j, 0 < E.e j ∨ E.P.β j * (1 - E.P.δ) ^ (1 - E.σ j) < 1) :
    ∃ m0 M c ch, 0 < m0 ∧ m0 ≤ E.P.K0 ∧ E.P.K0 ≤ M ∧ 0 < c ∧
      ∀ (S : Type u) [Fintype S] [DecidableEq S] [Nonempty S] (W : VInf S I κ J),
        W.toVData = splitD E x0 dc bc tlo thi r lbar → InfOK W lbar 0 →
        ∃ z a, VoteEqI (market E) (omE E) W c z a ∧ InBand W c m0 M ch z ∧
          ∀ n, cap (W.full c) z n ≤ demS E (kN (W.full c) plain z n) ((1 - tlo) * lbar)
```

WORST: split_votes_slow_wear requires InfOK W lbar 0 — zero closures — and hj drops the labour condition to 0 < E.e j ∨ patience bound; title 'while financing stays open' (11) understates no-closures. Yearly witness is one economy, three dates ahead; closures/financing-shut case remains with the idle rule.

### CompleteLoopRulePath (main `49bf9c62`; `formal/CompleteLoopRulePath.lean`)

Header quote (lines 27-29, copied):

> - `plan_stands`: with `p` plans on the table and a first vote whose quota is at least `1 - 1 / p`, some plan is beaten by no other. For
>   a long list that is close to unanimity.
> - `all_plans_stand`: the same for the list of all plans on the first `N` dates, where the terms in force at date `N` stay for good.

Lean quote, `all_plans_stand` (lines 242-253, copied):

```lean
theorem all_plans_stand [DecidableEq St] [Nonempty St] [Nonempty I] [Fintype M] [Nonempty M] (N : ℕ) (b : VoteBase D lbar)
    (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1)
    (hu : 0 ≤ u) (hx0 : InstitutionalViability x0) (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hlev : ∀ n : IHist St, (levyAt e x0 f (ihl n) : ℝ) * u ≤ lbar)
    (hrow : ∀ n, row (itree St) (fun n => switchAt e x0 f (ihl n)) n ≤ k) (hg : ∀ m, (g m).Fits D)
    (hN : NodeData D.ℓ D.tlo D.thi D.rule (itree St) (fun n => switchAt e x0 f (ihl n)) lq lab lo hi rl)
    {R : VotingRule I} (hR : 1 - 1 / (Fintype.card (((t : Fin (N + 1)) × (Fin t → St)) → M) : ℝ) ≤ R.quota)
    {c : _ → ℝ} {z : _ → Plan (IHist St)} {a : _ → I → IHist St → ℝ}
    (ho : ∀ π : ((t : Fin (N + 1)) × (Fin t → St)) → M,
      Outcome e x0 f P u (under e x0 f P D u hg hN (planOf N π)) (c π) (z π) (a π)) :
    ∃ v : _ → I → ℝ, (∀ π, IsWorth (under e x0 f P D u hg hN (planOf N π)) (c π) (z π) (a π) (v π)) ∧
      ∃ π, ∀ π', ¬ BeatsBy R D.x0 v π' π :=
```

WORST: all_plans_stand assumes outcomes — hypothesis ho gives an Outcome for every plan π, and c/z/a are supplied; it does not derive outcomes for all plans (plan_outcomes is the finite-menu route). Header 'the same for the list of all plans' (29) hides the supplied-outcome hypothesis; Limits admit outcome pick can decide which stands (46).

### CompleteLoopPathVote (branch file, not read in full) — REBUILT, NOT COPIED

WORST (rebuilt): lender NEGATIVE only at quota 1/2; alone-decides unstated. Reconciliation: path_votes/path_votes_exist/new_start/one_lender_NEGATIVE, finite list given, quota ≥ 1-1/p, vote once; better-for-every-lender-and-debtor OPEN. Full header/Lean quotes not read; read at commit 9ed79580 (summary table) / ccdbe097 (summary) before use.

### CompleteLoopBorrowLimit (branch file, not read in full) — REBUILT, NOT COPIED

WORST (rebuilt): room_helps lacks best/feasible assumptions. Reconciliation: slack_same/alike_any_limit/limitsB_zero/room_helps, at_limit_NEGATIVE, no_worker_on_loans_NEGATIVE, any_limit_witness; one static b per household, core b=0, existence for b>0 in every economy OPEN, dated shrinking b_t→0 not stated. Full header/Lean quotes not read; read at commit 9ed79580 (summary table) / ccdbe097 (summary) before use.

### CompleteLoopLoansUsed (branch file, not read in full) — REBUILT, NOT COPIED

WORST (rebuilt): NEGATIVE is allocation-scoped only. Reconciliation: loans_used/who_borrows/limit_zero_NEGATIVE; loan at return on capital, no shocks, claims-loan not fixed-interest bond. Full header/Lean quotes not read; read at commit 9ed79580 (summary table) / ccdbe097 (summary) before use.
