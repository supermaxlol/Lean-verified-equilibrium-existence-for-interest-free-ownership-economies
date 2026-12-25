/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopRulePath

/-!
# Voting on the compute rule earlier: before the first date

Reconciliation at main `49bf9c62`. People already choose some rules
earlier, once, before the first date: a charter is a voting rule, a
range for the split of the levy, and a levy rule, and some allowed
charter is beaten by no other
(`CompleteLoopConstitution.charter_stands`,
`charter_keeps_itself`). The compute-use rule is not in the charter.
In the vote economy firms use at most the compute they would want
under the heaviest levy on wages, and the rest stands idle
(`CompleteLoopHoursVoteCut.idle_votes`); that cap is a rule of the
economy, given, not chosen, and without it there may be no
equilibrium (`CompleteLoopHoursNoRule.no_rule_NEGATIVE`), while at
yearly numbers with financing open it is not needed
(`CoreIdleYearly.split_votes_slow_wear`).

The remainder stated here is the advance vote itself: a finite menu
of compute-use caps, voted on once before the first date, under the
same quota condition as the charter vote.

## PROVED

- `compute_cap_stands`: finitely many caps, each nonnegative, the
  same vote weights under each cap's rule, each quota at least
  `1 - 1 / m` for `m` caps, and a worth for each cap and each
  household. Then some cap is beaten by no other cap under its own
  rule, so the compute rule can be chosen earlier, before the first
  date, with no decisive coalition preferring another cap on the
  menu. Reuses `CompleteLoopConstitution.some_stands`; no vote result
  is reproved.
- `two_caps_stand` (witness, non-vacuity): with two caps a quota of
  one half is enough, for any worths.

## NEGATIVE

- `compute_vote_dependence_NEGATIVE`: the worths cannot be allowed
  to depend on choices made at other nodes. With such dependence
  every pair of choices is beaten at one of the nodes, by everybody,
  under every quota below one
  (`CompleteLoopRulePath.date_by_date_NEGATIVE`). An advance vote
  whose worths are read off later choices is therefore not covered,
  and cannot be in general.

## OPEN, named

The worths here are given numbers, as in `some_stands`. That the
core itself brings worths for each cap — a finite worth of the
equilibrium under that cap, as `charter_stands` has for charters
through `worth_of_best` — is **OPEN**: `idle_votes` gives an
equilibrium under the one given cap, but no file in the base ranks
equilibria across different compute caps or joins the cap to the
charter. Until that join is proved, this file settles the vote, not
the worths the vote reads. Label: PARTIAL.

## Limits

- The menu is finite and the caps are levels, not state-contingent
  rules. A cap that varies by history is not covered.
- The weights are the same under every cap, as in
  `charter_keeps_itself`.
- To stand is not to win, and nobody is claimed to keep the same cap
  if the vote were held again later; voting again at each date is a
  separate question, with its own NEGATIVE above.
-/

namespace ComputeVoteEarlier

open CompleteLoopConstitution (BeatsBy some_stands)
open VotingRulesOnMenu (VotingRule)

variable {I M : Type*} [Fintype I] [DecidableEq I] [Fintype M] [Nonempty M]

/-- **The compute rule chosen earlier (PROVED).** A finite menu of
nonnegative compute-use caps, voted on once before the first date:
some cap is beaten by no other under its own rule, provided the
weights are the same under each cap and each quota is at least
`1 - 1 / m`. Reuses `CompleteLoopConstitution.some_stands`. The
worths are given; that the core brings them is OPEN, as named in the
header. -/
theorem compute_cap_stands {x : I → ℝ} (hx : ∀ i, 0 ≤ x i)
    (cap : M → ℝ) (hcap : ∀ m, 0 ≤ cap m) {R : M → VotingRule I}
    (hR : ∀ m m', (R m).weights x = (R m').weights x)
    (hq : ∀ m, 1 - 1 / (Fintype.card M : ℝ) ≤ (R m).quota)
    (v : M → I → ℝ) :
    ∃ m, 0 ≤ cap m ∧ ∀ m', ¬ BeatsBy (R m) x v m' m := by
  obtain ⟨m, hm⟩ := some_stands hx hR hq v
  exact ⟨m, hcap m, hm⟩

/-- **Witness: two caps, quota one half (PROVED, non-vacuity).** -/
theorem two_caps_stand {x : I → ℝ} (hx : ∀ i, 0 ≤ x i)
    (cap : Fin 2 → ℝ) (hcap : ∀ m, 0 ≤ cap m)
    {R : Fin 2 → VotingRule I}
    (hR : ∀ m m', (R m).weights x = (R m').weights x)
    (hq : ∀ m, 1 / 2 ≤ (R m).quota) (v : Fin 2 → I → ℝ) :
    ∃ m, 0 ≤ cap m ∧ ∀ m', ¬ BeatsBy (R m) x v m' m := by
  refine compute_cap_stands hx cap hcap hR (fun m => ?_) v
  have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by norm_num
  rw [hcard]
  have := hq m
  norm_num at this ⊢
  linarith

/-- **NEGATIVE: drop the independence of worths from later choices.**
Worths depending on the choice at the other node can leave every
pair of choices beaten at one of the nodes, under every quota below
one. This is `CompleteLoopRulePath.date_by_date_NEGATIVE`; whether
the core itself brings such worths is OPEN. -/
theorem compute_vote_dependence_NEGATIVE :
    ∃ v : Bool → (Bool → Bool) → ℝ, ∀ c : Bool → Bool, ∃ n : Bool,
      ∀ {I : Type} [Fintype I] [DecidableEq I] (R : VotingRule I) (x : I → ℝ),
        R.quota < 1 → 0 < ∑ i, R.weights x i →
        BeatsBy R x (fun m (_ : I) => v n (Function.update c n m)) (!(c n)) (c n) :=
  CompleteLoopRulePath.date_by_date_NEGATIVE

end ComputeVoteEarlier

#print axioms ComputeVoteEarlier.compute_cap_stands
#print axioms ComputeVoteEarlier.two_caps_stand
#print axioms ComputeVoteEarlier.compute_vote_dependence_NEGATIVE
