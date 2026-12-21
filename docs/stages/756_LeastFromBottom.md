# Stage 756: learning from the bottom reaches the least foreseen profile (`LeastFromBottom`)

Status: PROVED

File: [`formal/LeastFromBottom.lean`](../../formal/LeastFromBottom.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 4 clean audits, no sorryAx).

## What is proved
- (i) `kleene_cube` (Kleene on the cube `[0,1]^J`). Suppose `f` maps the cube into itself, is monotone there, and is
  continuous along rising sequences in this sense: `f (sup x_n) ≤ sup f(x_n)`. Then the iterates `f^[n] 0` rise, and their
  coordinatewise supremum `s` is a fixed point. It lies below every pre-fixed point `p` (`f p ≤ p`), and each coordinate
  converges to `s`. Mathlib's `OrderHom.lfp` gives a least fixed point on complete lattices, but not as the limit of
  iterates on a box of reals, so the lemma is proved directly (`ciSup`, `tendsto_atTop_ciSup`).
- (ii) `rmed_mono`: the lowest weighted median (`RetentionVote.rmed`) is monotone in the favourites.
  `rmed_cont`: it is continuous from below along rising sequences of favourites. The proof picks, for each voter, an
  index past which the favourite exceeds the limit median `L` (if it ever does). At the largest such index `N`,
  `Low(t_N, L)` holds. It transfers to the limit profile, so `rmed(sup t) ≤ L`.
- (iii) `least_from_bottom`. Learning map: `learn τ j = rmed(wc j, fav j · τ)`. Assume the weights are fixed and
  nonnegative, the favourites lie in `[0,1]`, and the favourites are monotone in the anticipation (the hypotheses of 707
  `least_foreseen`). Then:
  - unconditionally, the learning iterates from 0 rise and stay below every foreseen profile;
  - if the favourites are also continuous from below along rising sequences, the limit is foreseen. It is therefore
    the least foreseen profile, and every coordinate converges to it.
- (iv) `reacting_cycle` (NEGATIVE). Take two voters with favourites 0 and 1 and weights `(τ, 1 − τ)` that react
  to the anticipated rate. Learning from 0 gives 0, 1, 0, 1, ... and never stops, although `τ = 1/2` is foreseen
  (`Low` and `High` hold). So (iii) fails once weights may react against the favourites.

## What it means for the loop
Link 6 (losses, payouts, control votes): 707/721 selected the least or greatest foreseen profile by a choice made
outside the model. Households that start from the most pessimistic anticipation and update by the voted median now
reach the least profile themselves, so the selection is the outcome of the learning process. This holds under fixed
weights and continuous monotone favourites. Monotone favourites are still NEGATIVE in general (542), so this remains a
conditional result. Its hypothesis is the one 707 already uses.

## Not claimed / OPEN
- Learning from other starting points. From the top the iterates fall to the greatest profile by the dual argument
  (on paper only; 721 gives the greatest profile itself).
- A general condition for reacting weights. A sufficient one, on paper only: for every `m`, the weight share of
  `{k : fav k ≤ m}` does not rise with the anticipation. That keeps `learn` monotone, so (iii) goes through.
- Favourites that jump upward. The limit can then fail to be foreseen, although the unconditional part of (iii) still
  holds.
- Rates of convergence (no contraction is assumed).

## Witness / NEGATIVE backfill (check-first, this round)
A NEGATIVE (`reacting_cycle`, reacting weights) was already present, but no
concrete witness applying the headline `least_from_bottom` by name; added
`LeastFromBottom.least_from_bottom_witness` (one project, one household,
constant favourite `1 / 2`, weight `1`; iterates from `0` rise and stay below
every foreseen profile) and
`LeastFromBottom.least_from_bottom_without_monotone_NEGATIVE` (same model with
favourite `1 - min (max (τ ()) 0) 1`, dropping the named hypothesis `hmono`
while `hw` and `hI` are retained and proved; learning jumps `0 → 1 → 0`, so
the iterates do not rise), each with a qualified `#print axioms`. Note label
PROVED aligns with the module header (Status: PROVED); no mismatch.
Honest status of this round: the additions are **not compiled** (no local
compile run) and the new axiom audits are **not in evidence** until a
compile/CI verdict covers them.
