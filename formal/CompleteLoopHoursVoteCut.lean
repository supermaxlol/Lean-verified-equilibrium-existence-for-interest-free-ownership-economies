/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteTreeCut
import CompleteLoopHoursVoteTree

/-!
# Votes on a levy that changes hours, with no last date

`CompleteLoopHoursVoteTree` has the vote on the split of the levy that moves
hours, output and compute rent, on finite trees. This file takes it to the tree
of all histories. The loop built on it, with its accounts, its witnesses and
its NEGATIVE, is `CompleteLoopHoursVoteJoin`.

## Results

- `VoteEqI`: the vote equilibrium with no last date when the split moves output.
  It is `CompleteLoopVoteTreeCut.VInf.VoteEq`, with hours, output and rent read
  at each split a voter compares.
- `idle_votes` (**PROVED**): from `SplitCore` and `hj` it exists. No condition says
  how fast compute wears out, how much there is at the start, or that it is scarce.
  Firms use at most the compute they would want under the heaviest levy on wages,
  and the rest stands idle (`idleMarket`). One band for capital and one for
  capacity serve every shock type and every tree with the stated data meeting
  `InfOK` at bound `k`. If `SplitBase` also holds for some wear bounds, the same
  plans are an equilibrium of the economy with no rule on use, with capacity at
  most demand under the heaviest levy on wages.
- `split_votes` (**PROVED**): from `SplitBase` and `hj`, on such trees, there is an
  equilibrium of the economy with no rule on use (`market`), with capacity at most
  that demand at every node. `SplitBase` is the scarce-at-the-start and fast-wear
  condition. It is not part of `SplitCore`.
- `sim_idle` (**PROVED**): why the wear is not needed for existence. The
  technology of the finite proof is, at every capacity, the labour market with
  the compute in use.

## The steps, each PROVED

- `lim_exists`: vote equilibria on every cut of the tree, with one band, and a
  subsequence of them that converges at every node.
- `Lim.alloc`: the limit keeps each household's limits, positive consumption
  and catching up with every rival plan. Claims add up and capacity is what is
  built.
- `Lim.slopesI`: the slopes of the ballots pass to the limit.
- `Lim.scarce`: so does scarcity, because it is a weak inequality.
- `gainI_pos`, `split_unbeatenI`, `invest_unbeatenI`: a household that gains has
  a positive income gain at its own marginal utility, so the slopes leave no
  decisive coalition that gains.

## Limits

- At least one household can work. One that never works starts with some claims and
  has `β (1 - δ) ^ (1 - σ) < 1` (`hj`), so that living off its claims at the worst
  return is worth a finite amount.
- In `idle_votes` the cap on the use of compute is a rule of the economy, like
  the cap on building it. Under a lighter levy firms may want a little more
  than the cap when some is idle.
- The rule can't be dropped for paid equilibria. `CompleteLoopHoursNoRule.no_rule_NEGATIVE`
  is an economy that meets the conditions of `idle_votes` and has, without the rule,
  no vote equilibrium in which investment is paid from the rent and compute keeps its
  floor (`Paid`), and none at all with no floor. The jump in
  `CompleteLoopHoursScarce.owner_jumps_NEGATIVE` is the reading of the cause.
- A gain is read weakly, some `η > 0` for infinitely many depths, so that "no
  coalition gains" is the strong statement.
- The other limits are those of `CompleteLoopHoursVoteTree`: the levy's size is
  given, voters take what others carry as given, households do not work less
  when they are richer, and uniqueness is not claimed.

## Label

**PROVED**, with these limits.
-/

namespace CompleteLoopHoursVoteCut

open Finset Filter Topology
open DatedJointExistence CompleteLoopProduction CompleteLoopTree CompleteLoopTreeInf
  CompleteLoopVoteTree CompleteLoopVoteTreeHouse CompleteLoopRationed CrraGeneralSigma
  CompleteLoopNodeRange CompleteLoopVoteTreeCut CompleteLoopHoursVoteTree CompleteLoopVoteBallot
  CompleteLoopVoteEconomy
open CompleteLoopVoteTreeRange (TreeOK)
open CompleteLoopTreeRangeInfinite (ich ipar_ich crraE crraE_eq)
open CompleteLoopTreeGain (incomeUp gain_bound)
open CompleteLoopHours CompleteLoopHoursMarket
open CompleteLoopHoursLasts (Ls low phi)
open CompleteLoopHoursScarce (pw demS)

universe u

variable {S : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-! ## The equilibrium with no last date when the split moves hours -/

section Defs

variable [Fintype S] (T : Tech) (om : ℝ) (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S))
  (a : I → IHist S → ℝ)

/-- The returns the households face at the technology `T`. -/
noncomputable def rI : IHist S → ℝ := (numsT T om (W.full c) plain z).1
/-- The incomes the households face at the technology `T`. -/
noncomputable def yI : I → IHist S → ℝ := (numsT T om (W.full c) plain z).2

/-- The value to depth `N` of a plan, at returns `r` and incomes `y`. -/
noncomputable def worth (r : IHist S → ℝ) (y : I → IHist S → ℝ) (j : I) (b : IHist S → ℝ) (N : ℕ) : ℝ :=
  valN (atNum (W.house c) r y) 0 j b N

/-- **Household `j` gains, with no last date**, when its incomes become `y'`.
As `VInf.Gains`, at the technology `T`. -/
def GainsI (j : I) (n : IHist S) (y' : I → IHist S → ℝ) : Prop :=
  ∃ b, Limits (W.house c) j b ∧ (∀ k, ¬ Below (itree S) n k → b k = a j k) ∧
    (∀ k, 0 < cN (W.house c) (rI T om W c z) y' j b k) ∧
    ∃ η > 0, ∃ᶠ N in atTop, worth W c (rI T om W c z) (yI T om W c z) j (a j) N + η
      ≤ worth W c (rI T om W c z) y' j b N

/-- **A coalition carries a change**: it is decisive and every member gains. -/
def MovesI (n : IHist S) (y' : I → IHist S → ℝ) : Prop :=
  ∃ G : Finset I, VotingPower.Decisive ((W.rl n).weights (xN (W.full c) plain z a n)) (W.rl n).quota G ∧
    ∀ i ∈ G, GainsI T om W c z a i n y'

/-- **Plans and laws with no last date.** Each household keeps its limits,
consumes a positive amount and catches up with every rival plan. Claims add up
to capital, and capacity is what is built. -/
structure AllocI : Prop where
  limits : ∀ j, Limits (W.house c) j (a j)
  pos : ∀ j n, 0 < cN (W.house c) (rI T om W c z) (yI T om W c z) j (a j) n
  best : ∀ j b, Limits (W.house c) j b →
    (∀ n, 0 < cN (W.house c) (rI T om W c z) (yI T om W c z) j b n) →
    ∀ ε > 0, ∀ᶠ N in atTop, worth W c (rI T om W c z) (yI T om W c z) j b N
      ≤ worth W c (rI T om W c z) (yI T om W c z) j (a j) N + ε
  clear : ∀ n, z n 0 = ∑ j, a j n
  build : ∀ n, z n 1 = capOutT T (W.full c) plain z n
  split_mem : ∀ n, z n 2 ∈ Set.Icc (W.lo n) (W.hi n)
  share_mem : ∀ n, z n 3 ∈ Set.Icc (0 : ℝ) 1

/-- **A vote equilibrium with no last date in which the split moves hours.** No
decisive coalition gains from another split or another investment share at any
node. At each split a voter compares, output and rent are those of `T` there. -/
structure VoteEqI : Prop extends AllocI T om W c z a where
  split_unbeaten : ∀ n, ∀ s ∈ Set.Icc (W.lo n) (W.hi n),
    ¬ MovesI T om W c z a n (ySplitT T om (W.full c) plain z a n s)
  invest_unbeaten : ∀ n, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
    ¬ MovesI T om W c z a n (yInvT T om (W.full c) plain z a n θ)

/-- What one more unit of investment at `n` is worth, with no last date. -/
noncomputable def dInvI (T : Tech) (p om lbar : ℝ) (W : VInf S I κ J) (c : ℝ) (ρ : IHist S → ℝ → ℝ)
    (z : Plan (IHist S)) (a : I → IHist S → ℝ) (n : IHist S) (j : I) : ℝ :=
  -(muT T om (W.full c) ρ z a j n * xN (W.full c) ρ z a n j)
    + ∑ s, muT T om (W.full c) ρ z a j (ich n s)
        * mIncT p om (W.full c) ρ z a lbar (ich n s) j / W.bc

/-- **The ballots through their slopes, with no last date.** -/
structure SlopesI (T : Tech) (p om lbar : ℝ) (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S))
    (a : I → IHist S → ℝ) : Prop where
  split_up : ∀ n G, VotingPower.Decisive ((W.rl n).weights (xN (W.full c) plain z a n))
    (W.rl n).quota G → (∀ i ∈ G, 0 < dSplitT T p om (W.full c) plain z a n i) → z n 2 = W.hi n
  split_down : ∀ n G, VotingPower.Decisive ((W.rl n).weights (xN (W.full c) plain z a n))
    (W.rl n).quota G → (∀ i ∈ G, dSplitT T p om (W.full c) plain z a n i < 0) → z n 2 = W.lo n
  invest_up : ∀ n G, VotingPower.Decisive ((W.rl n).weights (xN (W.full c) plain z a n))
    (W.rl n).quota G → (∀ i ∈ G, 0 < dInvI T p om lbar W c plain z a n i) → z n 3 = 1
  invest_down : ∀ n G, VotingPower.Decisive ((W.rl n).weights (xN (W.full c) plain z a n))
    (W.rl n).quota G → (∀ i ∈ G, dInvI T p om lbar W c plain z a n i < 0) → z n 3 = 0

end Defs

/-! ## What a cut says is what the whole tree says -/

section Local

variable {W : VInf S I κ J} {c m0 M p om lbar : ℝ} {T : ℕ} {z : Plan (Hist S T)}
  {z' : Plan (IHist S)} {n : Hist S T} {a : I → Hist S T → ℝ}
  (hA : Agree z z' m0 M n)
include hA

theorem kH_loc : kN (W.full c) (hold (fun _ => m0) M) z' (emb T n)
    = kN (W.cut T c) (hold (fun _ => m0) M) z n := by
  rw [kN_loc hA]
  unfold kN
  rw [cut_par]
  rcases h : histPar n with _ | m
  · rfl
  · obtain ⟨-, hm⟩ := hA.par m h
    show z m 0 = hold (fun _ => m0) M m (z m 0)
    unfold hold; rw [min_eq_left hm.2, max_eq_right hm.1]

theorem tauN_loc : tauN (W.full c) z' (emb T n) = tauN (W.cut T c) z n := by
  unfold tauN; rw [hA.here 2]; rfl

theorem yT_loc (F : Tech) : yT F (W.full c) (hold (fun _ => m0) M) z' (emb T n)
    = yT F (W.cut T c) (hold (fun _ => m0) M) z n := by
  unfold yT; rw [kH_loc hA, cap_loc hA, tauN_loc hA]

theorem rT_loc (F : Tech) : rT F (W.full c) (hold (fun _ => m0) M) z' (emb T n)
    = rT F (W.cut T c) (hold (fun _ => m0) M) z n := by
  unfold rT; rw [kH_loc hA, cap_loc hA, tauN_loc hA]

theorem topT_loc (F : Tech) : topT F (W.full c) (hold (fun _ => m0) M) z' (emb T n)
    = topT F (W.cut T c) (hold (fun _ => m0) M) z n := by
  unfold topT; rw [rT_loc hA, cap_loc hA, hA.here 0]; rfl

theorem iT_loc (F : Tech) [Nonempty S] (hn : n.1.val < T) :
    iT F (W.full c) (hold (fun _ => m0) M) z' (emb T n)
      = iT F (W.cut T c) (hold (fun _ => m0) M) z n := by
  unfold iT spT
  rw [ite_eq_left (inner_full _), ite_eq_left (inner_cut hn), baseN_loc hA, topT_loc hA, hA.here 3]

theorem numsT_loc (F : Tech) [Nonempty S] (hn : n.1.val < T) :
    (numsT F om (W.full c) (hold (fun _ => m0) M) z').1 (emb T n)
        = (numsT F om (W.cut T c) (hold (fun _ => m0) M) z).1 n ∧
      ∀ j, (numsT F om (W.full c) (hold (fun _ => m0) M) z').2 j (emb T n)
        = (numsT F om (W.cut T c) (hold (fun _ => m0) M) z).2 j n := by
  refine ⟨?_, fun j => ?_⟩
  · show capT _ _ _ _ _ / kN _ _ _ _ = capT _ _ _ _ _ / kN _ _ _ _
    unfold capT
    rw [kH_loc hA, yT_loc hA, rT_loc hA, iT_loc hA F hn, hA.here 2]; rfl
  · show _ * wgT _ _ _ _ _ _ = _ * wgT _ _ _ _ _ _
    unfold wgT
    rw [yT_loc hA, tauN_loc hA]; rfl

theorem capOutT_loc (F : Tech) [Nonempty S] (hn : n.1.val < T) :
    capOutT F (W.full c) (hold (fun _ => m0) M) z' (emb T n)
      = capOutT F (W.cut T c) (hold (fun _ => m0) M) z n := by
  unfold capOutT
  rw [ite_eq_left (inner_full _), ite_eq_left (inner_cut hn), cap_loc hA, iT_loc hA F hn]; rfl

theorem xH_loc (j : I) :
    xN (W.full c) (hold (fun _ => m0) M) z' (fun j => ext T (a j)) (emb T n) j
      = xN (W.cut T c) (hold (fun _ => m0) M) z a n j := by
  unfold xN
  rw [kH_loc hA, ain_loc W c j (a j) n _ (fun j => crraUtility ((W.cut T c).σ j))]

theorem muT_loc (F : Tech) [Nonempty S] (hn : n.1.val < T) (j : I) :
    muT F om (W.full c) (hold (fun _ => m0) M) z' (fun j => ext T (a j)) j (emb T n)
      = muT F om (W.cut T c) (hold (fun _ => m0) M) z a j n := by
  unfold muT cN
  simp only [(numsT_loc hA F hn).1, (numsT_loc hA F hn).2 j,
    ain_loc W c j (a j) n _ (fun j => crraUtility ((W.cut T c).σ j)), ext_emb]
  rfl

theorem dSplitT_loc (F : Tech) [Nonempty S] (hn : n.1.val < T) (j : I) :
    dSplitT F p om (W.full c) (hold (fun _ => m0) M) z' (fun j => ext T (a j)) (emb T n) j
      = dSplitT F p om (W.cut T c) (hold (fun _ => m0) M) z a n j := by
  unfold dSplitT; rw [muT_loc hA F hn, xH_loc hA, tauN_loc hA]; rfl

theorem mIncT_loc (j : I) :
    mIncT p om (W.full c) (hold (fun _ => m0) M) z' (fun j => ext T (a j)) lbar (emb T n) j
      = mIncT p om (W.cut T c) (hold (fun _ => m0) M) z a lbar n j := by
  unfold mIncT mpcT CompleteLoopVoteTree.mpc
  rw [xH_loc hA, tauN_loc hA, kH_loc hA, cap_loc hA, hA.here 2]; rfl

omit hA in
theorem dInvT_loc [Fintype S] [DecidableEq S] [Nonempty S] (F : Tech) (hn : n.1.val + 1 < T)
    (hA : Agree z z' m0 M n)
    (hAc : ∀ s, Agree z z' m0 M (CompleteLoopRepairRisk.child n (by omega) s)) (j : I) :
    dInvI F p om lbar W c (hold (fun _ => m0) M) z' (fun j => ext T (a j)) (emb T n) j
      = dInvT F p om (W.cut T c) (hold (fun _ => m0) M) z a lbar n j := by
  unfold dInvI dInvT
  rw [muT_loc hA F (by omega), xH_loc hA]
  congr 1
  refine Eq.trans ?_ ((children_sum n (by omega) (fun k => muT F om (W.cut T c)
    (hold (fun _ => m0) M) z a j k * mIncT p om (W.cut T c) (hold (fun _ => m0) M) z a lbar k j
      / (W.cut T c).bc)).symm.trans (sum_congr rfl fun k _ => by
      split_ifs with h1 h2 h2 <;> first | rfl | (exact absurd h1 h2) | (exact absurd h2 h1)))
  refine sum_congr rfl fun s _ => ?_
  rw [← emb_child n (by omega) s, muT_loc (hAc s) F (by show n.1.val + 1 < T; exact hn),
    mIncT_loc (hAc s)]
  rfl

end Local

/-! ## Read in the band, the numbers are the economy's own -/

section HoldPlain

variable {W : VInf S I κ J} {c m0 M p om lbar : ℝ} {z : Plan (IHist S)} {a : I → IHist S → ℝ}
  (hr : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M)
include hr

theorem kH_plain : kN (W.full c) (hold (fun _ => m0) M) z = kN (W.full c) plain z :=
  kN_plain (V := W.full c) fun n _ => hr n

theorem numsT_plain (F : Tech) :
    numsT F om (W.full c) (hold (fun _ => m0) M) z = numsT F om (W.full c) plain z ∧
      spT F (W.full c) (hold (fun _ => m0) M) z = spT F (W.full c) plain z ∧
      topT F (W.full c) (hold (fun _ => m0) M) z = topT F (W.full c) plain z ∧
      capOutT F (W.full c) (hold (fun _ => m0) M) z = capOutT F (W.full c) plain z := by
  have hk := kH_plain (W := W) (c := c) hr
  have hy : yT F (W.full c) (hold (fun _ => m0) M) z = yT F (W.full c) plain z := by
    funext n; unfold yT; rw [hk]
  have hrr : rT F (W.full c) (hold (fun _ => m0) M) z = rT F (W.full c) plain z := by
    funext n; unfold rT; rw [hk]
  have ht : topT F (W.full c) (hold (fun _ => m0) M) z = topT F (W.full c) plain z := by
    funext n; unfold topT; rw [hrr, hold_in (hr n)]; rfl
  have hs : spT F (W.full c) (hold (fun _ => m0) M) z = spT F (W.full c) plain z := by
    funext n θ; unfold spT; rw [ht]
  have hi : iT F (W.full c) (hold (fun _ => m0) M) z = iT F (W.full c) plain z := by
    funext n; unfold iT; rw [hs]
  have hc : capT F (W.full c) (hold (fun _ => m0) M) z = capT F (W.full c) plain z := by
    funext n; unfold capT; rw [hk, hi, hy, hrr]
  have hw : wgT F om (W.full c) (hold (fun _ => m0) M) z = wgT F om (W.full c) plain z := by
    funext n; unfold wgT; rw [hy]
  exact ⟨by unfold numsT; rw [hk, hc, hw], hs, ht, by funext n; unfold capOutT; rw [hi]⟩

theorem margT_plain [Fintype S] (F : Tech) :
    xN (W.full c) (hold (fun _ => m0) M) z a = xN (W.full c) plain z a ∧
    muT F om (W.full c) (hold (fun _ => m0) M) z a = muT F om (W.full c) plain z a ∧
    dSplitT F p om (W.full c) (hold (fun _ => m0) M) z a = dSplitT F p om (W.full c) plain z a ∧
    mIncT p om (W.full c) (hold (fun _ => m0) M) z a lbar = mIncT p om (W.full c) plain z a lbar ∧
    dInvI F p om lbar W c (hold (fun _ => m0) M) z a = dInvI F p om lbar W c plain z a := by
  have hk := kH_plain (W := W) (c := c) hr
  have hn := (numsT_plain (W := W) (c := c) (om := om) hr F).1
  have hx : xN (W.full c) (hold (fun _ => m0) M) z a = xN (W.full c) plain z a := by
    funext n j; unfold xN; rw [hk]
  have hmu : muT F om (W.full c) (hold (fun _ => m0) M) z a = muT F om (W.full c) plain z a := by
    funext j n; unfold muT; rw [hn]
  have hmi : mIncT p om (W.full c) (hold (fun _ => m0) M) z a lbar
      = mIncT p om (W.full c) plain z a lbar := by
    funext k j; unfold mIncT mpcT CompleteLoopVoteTree.mpc; rw [hx, hk]
  exact ⟨hx, hmu, by funext n j; unfold dSplitT; rw [hmu, hx], hmi, by
    funext n j; unfold dInvI; rw [hmu, hx, hmi]⟩

theorem incT_plain (F : Tech) : incT F om (W.full c) (hold (fun _ => m0) M) z a
    = incT F om (W.full c) plain z a := by
  have hk := kH_plain (W := W) (c := c) hr
  have hx : xN (W.full c) (hold (fun _ => m0) M) z a = xN (W.full c) plain z a := by
    funext n j; unfold xN; rw [hk]
  funext j k s C; unfold incT; rw [hx, hk]

end HoldPlain

/-! ## The limit of the cuts -/

section Limit

/-- The technology of the proof on the whole tree. -/
noncomputable abbrev simW (W : VInf S I κ J) (p lbar : ℝ) : Tech := sim W.prod p ((1 - W.tlo) * lbar)

variable [Fintype S] {W : VInf S I κ J} {lbar p om m0 M c ch : ℝ} {k : ℕ}

/-- **Vote equilibria on every cut and a limit of them.** The cut at date `T`
has the equilibrium `zT T`, `aT T`, with its slopes and with capital in the
band. Along `φ` they converge at every node to `z` and `a`. -/
structure Lim (W : VInf S I κ J) (lbar p om m0 M c ch : ℝ) (zT : ∀ T, Plan (Hist S T))
    (aT : ∀ T, I → Hist S T → ℝ) (φ : ℕ → ℕ) (z : Plan (IHist S)) (a : I → IHist S → ℝ) : Prop where
  mono : StrictMono φ
  hyp : ∀ T, VHypT (W.cut T c) lbar M ch (fun _ => m0)
  moves : Moves (W.full c) p om
  box : ∀ T, ∃ MM, zT T ∈ ZBox (W.cut T c) MM ch
  eq : ∀ T, VoteEqT (simW W p lbar) om (W.cut T c) (hold (fun _ => m0) M) (zT T) (aT T)
  slopes : ∀ T, SlopesT (simW W p lbar) p om lbar (W.cut T c) (hold (fun _ => m0) M) (zT T) (aT T)
  band : ∀ T n, Inner (W.cut T c) n → m0 ≤ zT T n 0 ∧ zT T n 0 ≤ M
  zlim : ∀ n i, Tendsto (fun q => clampR (W.zlo m0 c n i) (W.zhi M ch n i)
    (ext (φ q) (fun m => zT (φ q) m i) n)) atTop (𝓝 (z n i))
  alim : ∀ j n, Tendsto (fun q => ext (φ q) (aT (φ q) j) n) atTop (𝓝 (a j n))
  zmem : ∀ n i, z n i ∈ Set.Icc (W.zlo m0 c n i) (W.zhi M ch n i)

omit [Fintype S] in
theorem hyp_range [Nonempty S] (h : ∀ T, VHypT (W.cut T c) lbar M ch (fun _ => m0)) (n : IHist S) (i : Fin 4) :
    W.zlo m0 c n i ≤ W.zhi M ch n i := by
  let r0 : Hist S 0 := ⟨⟨0, Nat.succ_pos 0⟩, Fin.elim0⟩
  have h0 := h 0
  fin_cases i
  · exact h0.ψ_le r0
  · exact h0.cl_le r0
  · exact W.keep.lo_le h0.tlo_le n
  · show (0 : ℝ) ≤ 1; norm_num

omit [Fintype S] in
/-- At a node with a next date, a cut's decisions are in the range. -/
theorem cut_mem [Nonempty S] {T : ℕ} {z : Plan (Hist S T)} {MM : ℝ} (hz : z ∈ ZBox (W.cut T c) MM ch)
    (hb : ∀ n, Inner (W.cut T c) n → m0 ≤ z n 0 ∧ z n 0 ≤ M) {m : Hist S T} (hm : m.1.val < T)
    (i : Fin 4) : z m i ∈ Set.Icc (W.zlo m0 c (emb T m) i) (W.zhi M ch (emb T m) i) := by
  fin_cases i
  · exact hb m (inner_cut hm)
  · exact (hz m).2.1
  · exact (hz m).2.2.1
  · exact (hz m).2.2.2

/-- **The cuts have a limit (PROVED).** -/
theorem lim_exists [Nonempty S] (hyp : ∀ T, VHypT (W.cut T c) lbar M ch (fun _ => m0))
    (g : Moves (W.full c) p om)
    (hT : ∀ T, ∃ MM z a, z ∈ ZBox (W.cut T c) MM ch ∧
      VoteEqT (simW W p lbar) om (W.cut T c) (hold (fun _ => m0) M) z a ∧
      SlopesT (simW W p lbar) p om lbar (W.cut T c) (hold (fun _ => m0) M) z a ∧
      ∀ n, Inner (W.cut T c) n → m0 ≤ z n 0 ∧ z n 0 ≤ M) :
    ∃ zT aT φ z a, Lim W lbar p om m0 M c ch zT aT φ z a := by
  choose MT zT aT hz hv hs hb using hT
  have hr := hyp_range (W := W) hyp
  let r0 : Hist S 0 := ⟨⟨0, Nat.succ_pos 0⟩, Fin.elim0⟩
  have hM : 0 ≤ M := (hyp 0).reg.K0_pos.le.trans (hyp 0).K0_le
  have ha : ∀ T j (m : Hist S T), m.1.val < T → aT T j m ∈ Set.Icc 0 M := fun T j m hm => by
    have h0 : ∀ i, 0 ≤ aT T i m := fun i => (((hv T).best i).1 m).1
    refine ⟨h0 j, le_trans ?_ (hb T m (inner_cut hm)).2⟩
    rw [(hv T).clear m]
    exact single_le_sum (f := fun i => aT T i m) (fun i _ => h0 i) (mem_univ j)
  have hK : IsCompact ((Set.pi Set.univ fun _ : I => Set.pi Set.univ fun _ : IHist S =>
      Set.Icc (0 : ℝ) M) ×ˢ Set.pi Set.univ fun n : IHist S =>
        Set.pi Set.univ fun i : Fin 4 => Set.Icc (W.zlo m0 c n i) (W.zhi M ch n i)) :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc)
  obtain ⟨⟨a, z⟩, ⟨-, hzm⟩, φ, hφ, hl⟩ := hK.tendsto_subseq
    (x := fun T => ((fun j n => clampR 0 M (ext T (aT T j) n)),
      fun n i => clampR (W.zlo m0 c n i) (W.zhi M ch n i) (ext T (fun m => zT T m i) n)))
    fun T => ⟨fun j _ n _ => clampR_mem hM _, fun n _ i _ => clampR_mem (hr n i) _⟩
  refine ⟨zT, aT, φ, z, a, hφ, hyp, g, fun T => ⟨_, hz T⟩, hv, hs, hb, fun n i => ?_, fun j n => ?_,
    fun n i => hzm n trivial i trivial⟩
  · exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp hl) n) i
  · refine (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ((continuous_fst.tendsto _).comp hl) j) n).congr' ?_
    filter_upwards [eventually_atTop.2 ⟨n.1 + 1, fun q hq =>
      lt_of_lt_of_le (show n.1 < q by omega) (hφ.id_le q)⟩] with q hq
    show clampR 0 M _ = _
    rw [ext_cut _ hq.le]
    exact clampR_eq (ha _ j _ hq)

section LimFacts

variable {zT : ∀ T, Plan (Hist S T)} {aT : ∀ T, I → Hist S T → ℝ} {φ : ℕ → ℕ} {z : Plan (IHist S)}
  {a : I → IHist S → ℝ} (L : Lim W lbar p om m0 M c ch zT aT φ z a)

/-- The plans of the cuts on the whole tree, kept in the range. -/
noncomputable def zq (W : VInf S I κ J) (m0 M c ch : ℝ) (zT : ∀ T, Plan (Hist S T)) (φ : ℕ → ℕ)
    (q : ℕ) : Plan (IHist S) := fun n i =>
  clampR (W.zlo m0 c n i) (W.zhi M ch n i) (ext (φ q) (fun m => zT (φ q) m i) n)

include L

theorem Lim.far (n : IHist S) (d : ℕ) : ∀ᶠ q in atTop, n.1 + d < φ q :=
  eventually_atTop.2 ⟨n.1 + d + 1, fun q hq => lt_of_lt_of_le (show n.1 + d < q by omega)
    (L.mono.id_le q)⟩

theorem Lim.full (h : InfOK W lbar k) : VHypT (W.full c) lbar M ch (fun _ => m0) := full_hyp h L.hyp

variable [Nonempty S]

theorem Lim.here (q : ℕ) (m : Hist S (φ q)) (hm : m.1.val < φ q) (i : Fin 4) :
    zq W m0 M c ch zT φ q (emb (φ q) m) i = zT (φ q) m i := by
  obtain ⟨MM, hz⟩ := L.box (φ q)
  show clampR _ _ (ext (φ q) (fun m => zT (φ q) m i) (emb (φ q) m)) = _
  rw [ext_emb, clampR_eq (cut_mem hz (L.band (φ q)) hm i)]

theorem Lim.agree (q : ℕ) (m : Hist S (φ q)) (hm : m.1.val < φ q) :
    Agree (zT (φ q)) (zq W m0 M c ch zT φ q) m0 M m := by
  refine ⟨L.here q m hm, L.band _ m (inner_cut hm), fun p' hp => ?_⟩
  have hr : m.1.val = p'.1.val + 1 := (histTree S (φ q)).rank_par _ _ hp
  have hp' : p'.1.val < φ q := by omega
  exact ⟨L.here q p' hp', L.band _ p' (inner_cut hp')⟩

omit [Nonempty S] in
theorem Lim.bandz (n : IHist S) : m0 ≤ z n 0 ∧ z n 0 ≤ M := L.zmem n 0

omit [Nonempty S] in
theorem Lim.m0_pos : 0 < m0 := (L.hyp 0).ψ_pos ⟨⟨0, Nat.succ_pos 0⟩, Fin.elim0⟩

omit [Nonempty S] in
theorem Lim.zbox : z ∈ ZBox (W.full c) M ch := fun n =>
  ⟨⟨L.m0_pos.le.trans (L.zmem n 0).1, (L.zmem n 0).2⟩, L.zmem n 1, L.zmem n 2, L.zmem n 3⟩

theorem Lim.zqbox (q : ℕ) : zq W m0 M c ch zT φ q ∈ ZBox (W.full c) M ch := fun n => by
  have h : ∀ i, zq W m0 M c ch zT φ q n i ∈ Set.Icc (W.zlo m0 c n i) (W.zhi M ch n i) := fun i =>
    clampR_mem (hyp_range (W := W) L.hyp _ i) _
  exact ⟨⟨L.m0_pos.le.trans (h 0).1, (h 0).2⟩, h 1, h 2, h 3⟩

theorem Lim.within : Tendsto (zq W m0 M c ch zT φ) atTop (𝓝[ZBox (W.full c) M ch] z) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_pi_nhds.2 fun n => tendsto_pi_nhds.2 fun i => L.zlim n i,
    Eventually.of_forall L.zqbox⟩

/-- Anything continuous on the box converges. -/
theorem Lim.pass {X : Type*} [TopologicalSpace X] {f : Plan (IHist S) → X}
    (hf : ContinuousOn f (ZBox (W.full c) M ch)) :
    Tendsto (fun q => f (zq W m0 M c ch zT φ q)) atTop (𝓝 (f z)) :=
  (hf z L.zbox).tendsto.comp L.within

/-- **The returns and incomes of the cuts converge (PROVED).** -/
theorem Lim.nums (h : InfOK W lbar k) :
    (∀ n, Tendsto (fun q => ext (φ q) (numsT (simW W p lbar) om (W.cut (φ q) c)
      (hold (fun _ => m0) M) (zT (φ q))).1 n) atTop (𝓝 (rI (simW W p lbar) om W c z n))) ∧
    ∀ j n, Tendsto (fun q => ext (φ q) ((numsT (simW W p lbar) om (W.cut (φ q) c)
      (hold (fun _ => m0) M) (zT (φ q))).2 j) n) atTop (𝓝 (yI (simW W p lbar) om W c z j n)) := by
  have h1 := L.pass (numsT_cont (MM := M) (L.full h) L.moves)
  have e := (numsT_plain (W := W) (c := c) (om := om) L.bandz (simW W p lbar)).1
  refine ⟨fun n => ?_, fun j n => ?_⟩
  · have h2 := tendsto_pi_nhds.1 ((continuous_fst.tendsto _).comp h1) n
    have h3 : (numsT (simV (W.full c) p lbar) om (W.full c) (hold (fun _ => m0) M) z).1 n
        = rI (simW W p lbar) om W c z n := congrFun (congrArg Prod.fst e) n
    rw [h3] at h2
    refine h2.congr' ?_
    filter_upwards [L.far n 0] with q hq
    have hq' : n.1 < φ q := by omega
    rw [ext_cut _ hq'.le]
    exact (numsT_loc (L.agree q (cutN (φ q) n hq'.le) hq') _ hq').1
  · have h2 := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp h1) j) n
    have h3 : (numsT (simV (W.full c) p lbar) om (W.full c) (hold (fun _ => m0) M) z).2 j n
        = yI (simW W p lbar) om W c z j n := congrFun (congrFun (congrArg Prod.snd e) j) n
    rw [h3] at h2
    refine h2.congr' ?_
    filter_upwards [L.far n 0] with q hq
    have hq' : n.1 < φ q := by omega
    rw [ext_cut _ hq'.le]
    exact (numsT_loc (L.agree q (cutN (φ q) n hq'.le) hq') _ hq').2 j

/-- **Scarcity passes to the limit (PROVED).** -/
theorem Lim.scarce (h : InfOK W lbar k)
    (hs : ∀ T n, cap (W.cut T c) (zT T) n
      ≤ W.prod.D (kN (W.cut T c) (hold (fun _ => m0) M) (zT T) n)) (n : IHist S) :
    cap (W.full c) z n ≤ W.prod.D (kN (W.full c) plain z n) := by
  have h1 := L.pass (cap_cont (V := W.full c) n)
  have h2 := L.pass (X := ℝ) (f := fun z => W.prod.D (kN (W.full c) (hold (fun _ => m0) M) z n))
    ((L.full h).mreg.D_cont.comp (kN_cont n) fun z _ => kN_pos (L.full h) z n)
  rw [← kH_plain (W := W) (c := c) L.bandz]
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [L.far n 0] with q hq
  have hq' : n.1 < φ q := by omega
  have hA := L.agree q (cutN (φ q) n hq'.le) hq'
  have e1 := cap_loc (W := W) (c := c) hA
  have e2 := kH_loc (W := W) (c := c) hA
  show cap (W.full c) _ (emb (φ q) (cutN (φ q) n hq'.le)) ≤ W.prod.D (kN (W.full c) _ _
    (emb (φ q) (cutN (φ q) n hq'.le)))
  rw [e1, e2]
  exact hs _ _

/-- **Plans and laws in the limit (PROVED).** -/
theorem Lim.alloc [DecidableEq S] (h : InfOK W lbar k) (hc : c ≤ capTot W.P) (hK : m0 ≤ W.P.K0)
    (hb : CompleteLoopVoteTreeRange.VoteBase W.toVData lbar)
    (hj : ∀ j, 0 < W.ℓ j ∨ W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1) : AllocI (simW W p lbar) om W c z a := by
  have hf := L.full h
  have hm0 := L.m0_pos
  let r0 : Hist S 0 := ⟨⟨0, Nat.succ_pos 0⟩, Fin.elim0⟩
  have hc0 : 0 < c := (L.hyp 0).cl_pos r0
  have hclear : ∀ n, z n 0 = ∑ j, a j n := fun n => by
    refine tendsto_nhds_unique (L.zlim n 0) ((tendsto_finsetSum _ fun j _ => L.alim j n).congr' ?_)
    filter_upwards [L.far n 0] with q hq
    have hq' : n.1 < φ q := by omega
    refine Eq.trans ?_ (L.here q (cutN (φ q) n hq'.le) hq' 0).symm
    rw [(L.eq _).clear]
    exact sum_congr rfl fun j _ => ext_cut _ hq'.le
  have hbuild : ∀ n, z n 1 = capOutT (simW W p lbar) (W.full c) plain z n := fun n => by
    rw [← (numsT_plain (W := W) (c := c) (om := om) L.bandz (simW W p lbar)).2.2.2]
    refine tendsto_nhds_unique (L.zlim n 1)
      ((L.pass (capOutT_cont (MM := M) hf L.moves n)).congr' ?_)
    filter_upwards [L.far n 0] with q hq
    have hq' : n.1 < φ q := by omega
    have hA := L.agree q (cutN (φ q) n hq'.le) hq'
    refine Eq.trans ?_ (L.here q (cutN (φ q) n hq'.le) hq' 1).symm
    rw [(L.eq _).build]
    exact capOutT_loc hA _ hq'
  set yl : I → ℝ := fun j => W.lq * W.ℓ j * (om * ((W.prod.ω - (1 - W.tlo) * lbar) * W.prod.Y c m0))
  have hw0 : 0 < om * ((W.prod.ω - (1 - W.tlo) * lbar) * W.prod.Y c m0) := mul_pos L.moves.om_pos
    (mul_pos (sub_pos.mpr hf.wage_ok) (hf.mreg.Y_pos hc0 hm0))
  have hyl : ∀ j, 0 ≤ yl j := fun j =>
    mul_nonneg (mul_nonneg W.keep.lq_pos.le (hf.ℓ_nonneg j)) hw0.le
  have hg : ∀ T, Moves (W.cut T c) p om := fun T =>
    ⟨L.moves.shares, L.moves.p_pos, L.moves.om_pos, L.moves.om_le⟩
  have hylow : ∀ T j n, yl j ≤ (numsT (simW W p lbar) om (W.cut T c) (hold (fun _ => m0) M)
      (zT T)).2 j n := fun T j n => by
    obtain ⟨MM, hz⟩ := L.box T
    have h1 : c ≤ cap (W.cut T c) (zT T) n := by
      refine le_trans ?_ (cap_mem (L.hyp T) hz n).1
      unfold cFl; rcases (W.cut T c).tr.par n with _ | i
      · exact hc
      · exact le_rfl
    have h2 : m0 ≤ kN (W.cut T c) (hold (fun _ => m0) M) (zT T) n := by
      refine le_trans ?_ (kN_mem (L.hyp T) (zT T) n).1
      unfold kFl; rcases (W.cut T c).tr.par n with _ | i
      · exact hK
      · exact le_rfl
    exact mul_le_mul (W.keep.lab_low j _) (le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ((hf.mreg.Y_mono hc0 h1 hm0 h2).trans
        (yT_low (L.hyp T) (hg T) hz n).1) (sub_nonneg.mpr hf.wage_ok.le)) L.moves.om_pos.le)
      (incomes_low (L.hyp T) (hg T) hz n).2.1) hw0.le (lab_nonneg (L.hyp T) j n)
  have hret : ∀ T n, 1 - W.P.δ ≤ (numsT (simW W p lbar) om (W.cut T c) (hold (fun _ => m0) M)
      (zT T)).1 n := fun T n => by
    obtain ⟨MM, hz⟩ := L.box T
    have hKc := kN_pos (L.hyp T) (zT T) n
    show _ ≤ capT _ (W.cut T c) _ (zT T) n / kN (W.cut T c) _ (zT T) n
    rw [le_div_iff₀ hKc]
    have h3 := (incomes_low (L.hyp T) (hg T) hz n).1
    have h4 := mul_nonneg (sub_nonneg.mpr hf.cap_ok.le) (yT_low (L.hyp T) (hg T) hz n).2.1.le
    exact (le_add_of_nonneg_left h4).trans h3
  have hd : 0 ≤ 1 - W.P.δ := sub_nonneg.mpr hf.reg.δ_le_one
  obtain ⟨hr, hy⟩ := L.nums h
  have hplan : ∀ j, Limits (W.house c) j (a j) ∧
      (∀ n, 0 < cN (W.house c) (rI (simW W p lbar) om W c z) (yI (simW W p lbar) om W c z) j (a j) n) ∧
      ∀ b, Limits (W.house c) j b →
        (∀ n, 0 < cN (W.house c) (rI (simW W p lbar) om W c z) (yI (simW W p lbar) om W c z) j b n) →
        ∀ ε > 0, ∀ᶠ N in atTop,
          dsum N (fun n => (W.house c).π j n * crraUtility (W.σ j) (cN (W.house c)
              (rI (simW W p lbar) om W c z) (yI (simW W p lbar) om W c z) j b n))
            ≤ dsum N (fun n => (W.house c).π j n * crraUtility (W.σ j) (cN (W.house c)
              (rI (simW W p lbar) om W c z) (yI (simW W p lbar) om W c z) j (a j) n)) + ε := fun j => by
    have hF : 0 ≤ W.x0 j * W.P.K0 := mul_nonneg (hf.x0_nonneg j) hf.reg.K0_pos.le
    obtain ⟨pl, low, Q, hp1, hp2, hp3, hp4⟩ :=
      safe_plan hb h c (yl := yl j)
        (fun hl => mul_pos (mul_pos W.keep.lq_pos hl) hw0) (hyl j) (hj j)
    exact CompleteLoopTreeCatch.catch_limit (E := W.house c) (j := j) (σ := W.σ j) rfl
      (hf.σ_gt_one j) (fun n => mul_pos (pow_pos (hf.reg.β_pos j) _) (h.pr_pos n)) hF hd L.mono
      (rT := fun T => (numsT (simW W p lbar) om (W.cut T c) (hold (fun _ => m0) M) (zT T)).1)
      (yT := fun T => (numsT (simW W p lbar) om (W.cut T c) (hold (fun _ => m0) M) (zT T)).2)
      (aT := fun T => aT T j) (fun T n => hd.trans (hret T n))
      (fun T n => (hyl j).trans (hylow T j n)) (fun T => (L.eq T).best j)
      (r := rI (simW W p lbar) om W c z) (y := yI (simW W p lbar) om W c z) (a := a j) hr (hy j)
      (L.alim j) (pl := pl) (low := low) hp1 hp2
      (fun T n => hp3 (emb T n) _ _ (hret T n) (hylow T j n)) (Q := Q) hp4
  exact
    { limits := fun j => (hplan j).1
      pos := fun j => (hplan j).2.1
      best := fun j b hl hp ε hε => by
        have e : ∀ b' : IHist S → ℝ, (∀ n, 0 < cN (W.house c) (rI (simW W p lbar) om W c z)
            (yI (simW W p lbar) om W c z) j b' n) → ∀ N,
            worth W c (rI (simW W p lbar) om W c z) (yI (simW W p lbar) om W c z) j b' N
              = dsum N fun n => (W.house c).π j n * crraUtility (W.σ j) (cN (W.house c)
                (rI (simW W p lbar) om W c z) (yI (simW W p lbar) om W c z) j b' n) :=
          fun b' hb' N => by
            unfold worth valN
            exact dsum_congr fun n _ => congrArg _ (crraE_eq (hb' n))
        filter_upwards [(hplan j).2.2 b hl hp ε hε] with N hN
        rw [e b hp, e (a j) (hplan j).2.1]; exact hN
      clear := hclear
      build := hbuild
      split_mem := fun n => L.zmem n 2
      share_mem := fun n => L.zmem n 3 }

/-- **The slopes pass to the limit (PROVED).** -/
theorem Lim.slopesI [DecidableEq S] (h : InfOK W lbar k) (hA : AllocI (simW W p lbar) om W c z a) :
    SlopesI (simW W p lbar) p om lbar W c z a := by
  have hf := L.full h
  set F := simW W p lbar with hF
  set ρ : IHist S → ℝ → ℝ := hold (fun _ => m0) M with hρ
  set zc := zq W m0 M c ch zT φ with hzc
  set ac : ℕ → I → IHist S → ℝ := fun q j => ext (φ q) (aT (φ q) j) with hac
  have hnums := L.pass (numsT_cont (MM := M) hf L.moves)
  have hN1 : ∀ m, Tendsto (fun q => (numsT F om (W.full c) ρ (zc q)).1 m) atTop
      (𝓝 ((numsT F om (W.full c) ρ z).1 m)) := fun m =>
    tendsto_pi_nhds.1 ((continuous_fst.tendsto _).comp hnums) m
  have hN2 : ∀ j m, Tendsto (fun q => (numsT F om (W.full c) ρ (zc q)).2 j m) atTop
      (𝓝 ((numsT F om (W.full c) ρ z).2 j m)) := fun j m =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp hnums) j) m
  have hkN : ∀ m, Tendsto (fun q => kN (W.full c) ρ (zc q) m) atTop (𝓝 (kN (W.full c) ρ z m)) :=
    fun m => L.pass (kN_cont m)
  have hτ : ∀ m, Tendsto (fun q => tauN (W.full c) (zc q) m) atTop (𝓝 (tauN (W.full c) z m)) :=
    fun m => L.pass (tauN_cont (V := W.full c) m)
  have hain : ∀ (u : I → ℝ → ℝ) j m, Tendsto (fun q => ain (frame (W.full c) u) j (ac q j) m)
      atTop (𝓝 (ain (frame (W.full c) u) j (a j) m)) := by
    intro u j m
    unfold ain
    rcases (frame (W.full c) u).tr.par m with _ | i
    · exact tendsto_const_nhds
    · exact L.alim j i
  have hKp : ∀ m, 0 < kN (W.full c) ρ z m := fun m => kN_pos hf z m
  have hxN : ∀ m j, Tendsto (fun q => xN (W.full c) ρ (zc q) (ac q) m j) atTop
      (𝓝 (xN (W.full c) ρ z a m j)) := fun m j => (hain _ j m).div (hkN m) (hKp m).ne'
  obtain ⟨ex, emu, eds, emi, edi⟩ :=
    margT_plain (W := W) (c := c) (a := a) (p := p) (om := om) (lbar := lbar) L.bandz F
  have hnp := (numsT_plain (W := W) (c := c) (om := om) L.bandz F).1
  have hcN : ∀ j m, Tendsto (fun q => cN (frame (W.full c) fun j => crraUtility (W.σ j))
      (numsT F om (W.full c) ρ (zc q)).1 (numsT F om (W.full c) ρ (zc q)).2 j (ac q j) m) atTop
      (𝓝 (cN (frame (W.full c) fun j => crraUtility (W.σ j))
        (numsT F om (W.full c) ρ z).1 (numsT F om (W.full c) ρ z).2 j (a j) m)) := fun j m =>
    (((hN1 m).mul (hain _ j m)).add (hN2 j m)).sub (L.alim j m)
  have hcNp : ∀ j m, 0 < cN (frame (W.full c) fun j => crraUtility (W.σ j))
      (numsT F om (W.full c) ρ z).1 (numsT F om (W.full c) ρ z).2 j (a j) m := fun j m => by
    rw [hnp]; exact hA.pos j m
  have hmu : ∀ j m, Tendsto (fun q => muT F om (W.full c) ρ (zc q) (ac q) j m) atTop
      (𝓝 (muT F om (W.full c) ρ z a j m)) := fun j m =>
    tendsto_const_nhds.mul ((hcN j m).rpow_const (Or.inl (hcNp j m).ne'))
  have hdS : ∀ m j, Tendsto (fun q => dSplitT F p om (W.full c) ρ (zc q) (ac q) m j) atTop
      (𝓝 (dSplitT F p om (W.full c) ρ z a m j)) := fun m j =>
    (hmu j m).mul ((tendsto_const_nhds.mul ((hxN m j).mul tendsto_const_nhds)).sub
      (tendsto_const_nhds.mul (((hxN m j).sub tendsto_const_nhds).mul
        (tendsto_const_nhds.sub (hτ m)))))
  have hmp : ∀ m, Tendsto (fun q => mpcT p (W.full c) ρ (zc q) lbar m) atTop
      (𝓝 (mpcT p (W.full c) ρ z lbar m)) := fun m =>
    L.pass ((ph_cont L.moves m).mul (mpc_cont (MM := M) hf m))
  have hmI : ∀ m j, Tendsto (fun q => mIncT p om (W.full c) ρ (zc q) (ac q) lbar m j) atTop
      (𝓝 (mIncT p om (W.full c) ρ z a lbar m j)) := fun m j =>
    ((hxN m j).mul (((tendsto_const_nhds.sub ((L.zlim m 2).mul tendsto_const_nhds)).mul
      (hmp m)).add ((tendsto_const_nhds.mul (hmp m)).sub tendsto_const_nhds))).add
      (tendsto_const_nhds.mul (tendsto_const_nhds.mul ((tendsto_const_nhds.sub (hτ m)).mul (hmp m))))
  have hdI : ∀ m j, Tendsto (fun q => dInvI F p om lbar W c ρ (zc q) (ac q) m j) atTop
      (𝓝 (dInvI F p om lbar W c ρ z a m j)) := fun m j =>
    (((hmu j m).mul (hxN m j)).neg).add
      (tendsto_finsetSum _ fun s _ => ((hmu j (ich m s)).mul (hmI (ich m s) j)).div_const _)
  have hwt : ∀ m j, Tendsto (fun q => (W.rl m).weights (xN (W.full c) ρ (zc q) (ac q) m) j) atTop
      (𝓝 ((W.rl m).weights (xN (W.full c) ρ z a m) j)) := fun m j =>
    ((W.keep.cont hf.weights_cont m j).tendsto _).comp (tendsto_pi_nhds.2 fun j => hxN m j)
  have hcut : ∀ (n : IHist S) q (hq : n.1 < φ q),
      xN (W.full c) ρ (zc q) (ac q) n = xN (W.cut (φ q) c) (hold (fun _ => m0) M) (zT (φ q))
        (aT (φ q)) (cutN (φ q) n hq.le) ∧
      dSplitT F p om (W.full c) ρ (zc q) (ac q) n = dSplitT F p om (W.cut (φ q) c)
        (hold (fun _ => m0) M) (zT (φ q)) (aT (φ q)) (cutN (φ q) n hq.le) := fun n q hq =>
    ⟨funext fun j => xH_loc (L.agree q (cutN (φ q) n hq.le) hq) j,
      funext fun j => dSplitT_loc (L.agree q (cutN (φ q) n hq.le) hq) F hq j⟩
  have hcutI : ∀ (n : IHist S) q (hq : n.1 + 1 < φ q),
      dInvI F p om lbar W c ρ (zc q) (ac q) n = dInvT F p om (W.cut (φ q) c)
        (hold (fun _ => m0) M) (zT (φ q)) (aT (φ q)) lbar (cutN (φ q) n (by omega)) := by
    intro n q hq
    exact funext fun j => dInvT_loc (n := cutN (φ q) n (by omega)) F hq
      (L.agree q (cutN (φ q) n (by omega)) (by show n.1 < φ q; omega))
      (fun s => L.agree q (CompleteLoopRepairRisk.child (cutN (φ q) n (by omega)) (by
        show n.1 < φ q; omega) s) (by show n.1 + 1 < φ q; exact hq)) j
  refine ⟨fun n G hG hp => ?_, fun n G hG hp => ?_, fun n G hG hp => ?_, fun n G hG hp => ?_⟩
  all_goals rw [← ex] at hG
  · rw [← eds] at hp
    refine lim_of_ev (L.zlim n 2) ?_
    filter_upwards [L.far n 0, decisive_ev (hwt n) hG, (eventually_all_finset G).2 fun i hi =>
      (hdS n i).eventually (lt_mem_nhds (hp i hi))] with q hq hd hgain
    have hq' : n.1 < φ q := by omega
    obtain ⟨e1, e2⟩ := hcut n q hq'
    refine Eq.trans (L.here q (cutN (φ q) n hq'.le) hq' 2) ?_
    rw [e1] at hd
    exact (L.slopes (φ q)).split_up _ G hd fun i hi => by rw [← e2]; exact hgain i hi
  · rw [← eds] at hp
    refine lim_of_ev (L.zlim n 2) ?_
    filter_upwards [L.far n 0, decisive_ev (hwt n) hG, (eventually_all_finset G).2 fun i hi =>
      (hdS n i).eventually (gt_mem_nhds (hp i hi))] with q hq hd hgain
    have hq' : n.1 < φ q := by omega
    obtain ⟨e1, e2⟩ := hcut n q hq'
    refine Eq.trans (L.here q (cutN (φ q) n hq'.le) hq' 2) ?_
    rw [e1] at hd
    exact (L.slopes (φ q)).split_down _ G hd fun i hi => by rw [← e2]; exact hgain i hi
  · rw [← edi] at hp
    refine lim_of_ev (L.zlim n 3) ?_
    filter_upwards [L.far n 1, decisive_ev (hwt n) hG, (eventually_all_finset G).2 fun i hi =>
      (hdI n i).eventually (lt_mem_nhds (hp i hi))] with q hq hd hgain
    have hq' : n.1 < φ q := by omega
    obtain ⟨e1, -⟩ := hcut n q hq'
    refine Eq.trans (L.here q (cutN (φ q) n hq'.le) hq' 3) ?_
    rw [e1] at hd
    exact (L.slopes (φ q)).invest_up _ G hd fun i hi => by
      rw [← hcutI n q hq]; exact hgain i hi
  · rw [← edi] at hp
    refine lim_of_ev (L.zlim n 3) ?_
    filter_upwards [L.far n 1, decisive_ev (hwt n) hG, (eventually_all_finset G).2 fun i hi =>
      (hdI n i).eventually (gt_mem_nhds (hp i hi))] with q hq hd hgain
    have hq' : n.1 < φ q := by omega
    obtain ⟨e1, -⟩ := hcut n q hq'
    refine Eq.trans (L.here q (cutN (φ q) n hq'.le) hq' 3) ?_
    rw [e1] at hd
    exact (L.slopes (φ q)).invest_down _ G hd fun i hi => by
      rw [← hcutI n q hq]; exact hgain i hi

end LimFacts

end Limit

/-! ## From slopes to ballots, through the gain bound -/

section NoGain

variable [Fintype S] {W : VInf S I κ J} {c om p lbar M ch m0 : ℝ} {z : Plan (IHist S)}
  {a : I → IHist S → ℝ}

/-- **A household that gains, with no last date, has a positive income gain at
its own marginal utility (PROVED).** `gain_bound`, at any technology. -/
theorem gainI_pos {F : Tech} (hA : AllocI F om W c z a) (hσ : ∀ j, 1 < W.σ j)
    (hπ : ∀ j n, 0 < (W.house c).π j n) (hκ : ∀ n, W.kap n = 0 ∨ W.kap n = 1) {j : I}
    {n : IHist S} {y' : I → IHist S → ℝ} {N0 : ℕ}
    (hg0 : ∀ k : IHist S, N0 ≤ k.1 → y' j k - yI F om W c z j k = 0)
    (hG : GainsI F om W c z a j n y') :
    0 < dsum N0 (fun k => muT F om (W.full c) plain z a j k * (y' j k - yI F om W c z j k)) := by
  classical
  obtain ⟨b, hbl, -, hbp, η, hη, hfr⟩ := hG
  set r := rI F om W c z with hr
  set y := yI F om W c z with hy
  set g : IHist S → ℝ := fun k => y' j k - y j k with hgdef
  set E := atNum (W.house c) r y with hE
  set y'' : I → IHist S → ℝ := fun i k => y i k + if i = j then g k else 0 with hy''
  have hEu : incomeUp E j g = atNum (W.house c) r y'' := rfl
  have hcy : ∀ k, cN (W.house c) r y'' j b k = cN (W.house c) r y' j b k :=
    fun k => by unfold cN; simp only [hy'', hgdef, ↓reduceIte]; ring
  have hbpos : ∀ k, 0 < cnsA (incomeUp E j g) 0 j b k := fun k => by
    rw [hEu, cN_eq, hcy]; exact hbp k
  have hbf : Feasible (incomeUp E j g) 0 j b := by
    rw [hEu]
    exact (feasible_iff hκ fun k => by rw [hcy]; exact hbp k).2 hbl
  have hval : ∀ N, valN (incomeUp E j g) 0 j b N = worth W c r y' j b N := fun N => by
    unfold worth valN
    exact dsum_congr fun k _ => by
      show _ * _ = _ * _
      rw [hEu, cN_eq, cN_eq, hcy]; rfl
  have hσ0 : ∀ j, 0 < W.σ j := fun j => by linarith [hσ j]
  have hgb := gain_bound (E := E) (X := 0) (j := j) (a := a j) (g := g) (N0 := N0)
    (du := fun x => x ^ (-W.σ j)) (hπ j)
    (fun k => by show 0 ≤ W.kap k; rcases hκ k with e | e <;> simp [e])
    (fun x hx y hy => by
      show crraE (W.σ j) y ≤ crraE (W.σ j) x + x ^ (-W.σ j) * (y - x)
      rw [crraE_eq hx, crraE_eq hy]
      exact (crra_supergradient_general (hσ0 j) (by linarith [hσ j]) hx).2 y hy)
    (fun k _ => Real.continuousAt_rpow_const _ _ (Or.inl (hA.pos j k).ne'))
    hg0 (fun k _ => hκ k) ((feasible_iff hκ (hA.pos j)).2 (hA.limits j)) (hA.pos j)
    (fun b' hb' hbp' ε hε => hA.best j b' ((feasible_iff hκ hbp').1 hb') hbp' ε hε) hbf hbpos
  obtain ⟨N, h1, h2⟩ := (hfr.and_eventually (hgb (η / 2) (half_pos hη))).exists
  rw [hval] at h2
  have hD : dsum N0 (fun k => E.π j k * ((fun x => x ^ (-W.σ j)) (cnsA E 0 j (a j) k) * g k))
      = dsum N0 (fun k => muT F om (W.full c) plain z a j k * (y' j k - y j k)) :=
    dsum_congr fun k _ => by
      show (W.full c).P.β j ^ (W.full c).tr.rank k * (W.full c).pr k
          * (cN (frame (W.full c) fun j => crraUtility ((W.full c).σ j))
            (numsT F om (W.full c) plain z).1 (numsT F om (W.full c) plain z).2 j (a j) k
              ^ (-(W.full c).σ j) * g k) = _
      simp only [hgdef]; unfold muT; ring
  rw [hD] at h2
  change worth W c r y j (a j) N + η ≤ worth W c r y' j b N at h1
  change worth W c r y' j b N ≤ worth W c r y j (a j) N + _ + _ at h2
  linarith

variable (hA : AllocI (simW W p lbar) om W c z a) (hs : SlopesI (simW W p lbar) p om lbar W c z a)
  (hf : VHypT (W.full c) lbar M ch (fun _ => m0)) (g : Moves (W.full c) p om)
  (hzB : z ∈ ZBox (W.full c) M ch) (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M)
include hA hf hband

theorem xI_nonneg (n : IHist S) (j : I) : 0 ≤ xN (W.full c) plain z a n j := by
  have hKp : 0 < kN (W.full c) plain z n := by
    rw [← kH_plain (W := W) (c := c) hband]; exact kN_pos hf z n
  refine div_nonneg ?_ hKp.le
  unfold ain
  rcases (frame (W.full c) fun j => crraUtility ((W.full c).σ j)).tr.par n with _ | i
  · exact mul_nonneg (hf.x0_nonneg j) hf.reg.K0_pos.le
  · exact (hA.limits j i).1

omit hf hband in
theorem muI_pos (hf : VHypT (W.full c) lbar M ch (fun _ => m0)) (j : I) (n : IHist S) : 0 < muT (simW W p lbar) om (W.full c) plain z a j n :=
  mul_pos (mul_pos (pow_pos (hf.reg.β_pos j) _) (hf.pr_pos n))
    (Real.rpow_pos_of_pos (hA.pos j n) _)

include hs g hzB

/-- **No split beats the one in force, with no last date (PROVED).** -/
theorem split_unbeatenI : ∀ n, ∀ s ∈ Set.Icc (W.lo n) (W.hi n),
    ¬ MovesI (simW W p lbar) om W c z a n (ySplitT (simW W p lbar) om (W.full c) plain z a n s) := by
  classical
  rintro n s hs' ⟨G, hG, hgain⟩
  refine ballot_of_slopes (decisive_nonempty (W.keep.quota hf.quota n) (xI_nonneg hA hf hband n) hG) hs'
    (hf.lam_nonneg n) (hs.split_up n G hG) (hs.split_down n G hG) fun i hi => ?_
  have hz0 : ∀ k, k ≠ n → ySplitT (simW W p lbar) om (W.full c) plain z a n s i k
      - yI (simW W p lbar) om W c z i k = 0 := fun k hkn => by
    unfold ySplitT yI; rw [ite_eq_right hkn]; ring
  have h1 := gainI_pos (N0 := n.1 + 1) hA hf.σ_gt_one
    (fun j k => mul_pos (pow_pos (hf.reg.β_pos j) _) (hf.pr_pos k)) hf.kap_open
    (fun (k : IHist S) (hk' : n.1 + 1 ≤ k.1) => hz0 k fun e => by rw [e] at hk'; omega)
    (hgain i hi)
  rw [dsum_one (n := n) (by omega) _ fun k hkn => by rw [hz0 k hkn, mul_zero]] at h1
  obtain ⟨ex, emu, eds, -, -⟩ := margT_plain (W := W) (c := c) (a := a) (p := p) (om := om)
    (lbar := lbar) hband (simW W p lbar)
  have ei := incT_plain (W := W) (c := c) (a := a) (om := om) hband (simW W p lbar)
  have h2 := splitT_sign hf g hzB (a := a) (j := i) (n := n)
    (by erw [emu]; exact muI_pos hA hf i n) (by rw [ex]; exact xI_nonneg hA hf hband n i) hs'
    (by erw [emu, ei]
        refine h1.trans_le (le_of_eq ?_)
        unfold ySplitT yI; rw [ite_eq_left rfl]; ring)
  erw [eds] at h2
  exact h2

/-- **No investment share beats the one in force, with no last date (PROVED).** -/
theorem invest_unbeatenI [Nonempty S] : ∀ n, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
    ¬ MovesI (simW W p lbar) om W c z a n (yInvT (simW W p lbar) om (W.full c) plain z a n θ) := by
  classical
  rintro n θ hθ ⟨G, hG, hgain⟩
  set F := simW W p lbar with hF
  obtain ⟨ex, emu, -, emi, -⟩ := margT_plain (W := W) (c := c) (a := a) (p := p) (om := om)
    (lbar := lbar) hband F
  have ei := incT_plain (W := W) (c := c) (a := a) (om := om) hband F
  obtain ⟨-, esp, et, eco⟩ := numsT_plain (W := W) (c := c) (om := om) hband F
  have ect : capThT F (W.full c) (hold (fun _ => m0) M) z = capThT F (W.full c) plain z := by
    funext m t; unfold capThT; rw [esp]
  have hin : ∀ m, Inner (W.full c) m := fun m => inner_full m
  have hx := xI_nonneg hA hf hband
  have hJ0 : 0 ≤ topT F (W.full c) plain z n - baseN (W.full c) z n := by
    rw [← et]; exact sub_nonneg.mpr (base_le_topT hf g hzB n)
  have hcap : ∀ m, z m 1 = capOutT F (W.full c) (hold (fun _ => m0) M) z m := fun m => by
    rw [eco]; exact hA.build m
  have hspn : ∀ t, spT F (W.full c) plain z n t
      = baseN (W.full c) z n + t * (topT F (W.full c) plain z n - baseN (W.full c) z n) :=
    fun t => by unfold spT; exact ite_eq_left (hin n)
  refine ballot_of_slopes (decisive_nonempty (W.keep.quota hf.quota n) (hx n) hG) hθ
    (le_max_left 0 (topT F (W.full c) plain z n - baseN (W.full c) z n)) (hs.invest_up n G hG)
    (hs.invest_down n G hG) fun i hi => ?_
  set gg : IHist S → ℝ := fun k => yInvT F om (W.full c) plain z a n θ i k - yI F om W c z i k
    with hgdef
  have hpar : ∀ k : IHist S, ipar k = some n → k.1 = n.1 + 1 := fun k e => (itree S).rank_par k n e
  have hzero : ∀ k, k ≠ n → ipar k ≠ some n → gg k = 0 := fun k h1 h2 => by
    simp only [hgdef]
    unfold yInvT yI
    rw [ite_eq_right h1, ite_eq_right (show ¬ (W.full c).tr.par k = some n from h2)]
    ring
  have h1 := gainI_pos (N0 := n.1 + 2) hA hf.σ_gt_one
    (fun j k => mul_pos (pow_pos (hf.reg.β_pos j) _) (hf.pr_pos k)) hf.kap_open
    (fun (k : IHist S) (hk' : n.1 + 2 ≤ k.1) => hzero k (fun e => by rw [e] at hk'; omega)
      fun e => by have := hpar k e; omega)
    (hgain i hi)
  rw [dsum_two (n := n) (by omega) _ fun k h1 h2 => by
    show _ * gg k = 0
    rw [hzero k h1 h2, mul_zero]] at h1
  change 0 < muT F om (W.full c) plain z a i n * gg n
    + ∑ s, muT F om (W.full c) plain z a i (ich n s) * gg (ich n s) at h1
  have hgn : gg n = xN (W.full c) plain z a n i
      * (iT F (W.full c) plain z n - spT F (W.full c) plain z n θ) := by
    simp only [hgdef]
    unfold yInvT yI
    rw [ite_eq_left rfl, ite_eq_right (show ¬ (W.full c).tr.par n = some n from fun e => by
      have := hpar n e; omega)]
    ring
  have hgc : ∀ s, gg (ich n s) = incT F om (W.full c) plain z a i (ich n s) (z (ich n s) 2)
        (capThT F (W.full c) plain z n θ)
      - incT F om (W.full c) plain z a i (ich n s) (z (ich n s) 2)
        (capThT F (W.full c) plain z n (z n 3)) := fun s => by
    simp only [hgdef]
    unfold yInvT yI
    rw [ite_eq_right (show ich n s ≠ n from fun e => by
        have := congrArg Sigma.fst e; simp [ich] at this),
      ite_eq_left (show (W.full c).tr.par (ich n s) = some n from ipar_ich n s)]
    ring
  have hmu : ∀ m, 0 < muT F om (W.full c) plain z a i m := muI_pos hA hf i
  set Jn := topT F (W.full c) plain z n - baseN (W.full c) z n with hJn
  have hiN : iT F (W.full c) plain z n - spT F (W.full c) plain z n θ = (z n 3 - θ) * Jn := by
    unfold iT; rw [hspn, hspn]; ring
  rcases hJ0.eq_or_lt with hJ | hJ
  · exfalso
    have hct : capThT F (W.full c) plain z n θ = capThT F (W.full c) plain z n (z n 3) := by
      unfold capThT; rw [hspn, hspn, ← hJ]; ring
    rw [hgn, hiN, ← hJ] at h1
    simp only [hgc, hct, sub_self, mul_zero, sum_const_zero, add_zero] at h1
    exact lt_irrefl _ h1
  · rw [max_eq_right hJ.le]
    have hle : ∀ s, muT F om (W.full c) plain z a i (ich n s) * gg (ich n s)
        ≤ muT F om (W.full c) plain z a i (ich n s)
          * (mIncT p om (W.full c) plain z a lbar (ich n s) i * ((θ - z n 3) * Jn / W.bc)) :=
        fun s => by
      refine mul_le_mul_of_nonneg_left ?_ (hmu _).le
      have := incT_le_of hf g hzB hcap (a := a)
        (show (W.full c).tr.par (ich n s) = some n from ipar_ich n s)
        (by erw [et]; exact hJ) hθ i (by rw [ex]; exact hx _ i)
      erw [ect, ei, et] at this
      rw [emi] at this
      rw [hgc]; exact this
    have h2 := h1.trans_le (add_le_add le_rfl (sum_le_sum fun s _ => hle s))
    rw [hgn, hiN] at h2
    refine h2.trans_le (le_of_eq ?_)
    unfold dInvI
    rw [mul_add, mul_add, mul_sum, mul_sum]
    congr 1
    · ring
    · refine sum_congr rfl fun s _ => ?_
      ring

end NoGain

/-! ## The same equilibrium at another technology -/

section Congr

variable [Fintype S] {W : VInf S I κ J} {c om : ℝ} {z : Plan (IHist S)} {a : I → IHist S → ℝ}

/-- **An equilibrium only sees the values it uses (PROVED).**
`voteEqT_congr` with no last date. -/
theorem voteEqI_congr {F F' : Tech}
    (hY : ∀ n, ∀ s ∈ Set.Icc (W.lo n) (W.hi n),
      F.Y ((1 - s) * W.lam n) (cap (W.full c) z n) (kN (W.full c) plain z n)
          = F'.Y ((1 - s) * W.lam n) (cap (W.full c) z n) (kN (W.full c) plain z n) ∧
        F.rn ((1 - s) * W.lam n) (cap (W.full c) z n) (kN (W.full c) plain z n)
          = F'.rn ((1 - s) * W.lam n) (cap (W.full c) z n) (kN (W.full c) plain z n))
    (hI : ∀ n k, (W.full c).tr.par k = some n → ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      F.Y ((1 - z k 2) * W.lam k) (capThT F (W.full c) plain z n θ) (kN (W.full c) plain z k)
          = F'.Y ((1 - z k 2) * W.lam k) (capThT F (W.full c) plain z n θ) (kN (W.full c) plain z k) ∧
        F.rn ((1 - z k 2) * W.lam k) (capThT F (W.full c) plain z n θ) (kN (W.full c) plain z k)
          = F'.rn ((1 - z k 2) * W.lam k) (capThT F (W.full c) plain z n θ) (kN (W.full c) plain z k))
    (hv : VoteEqI F om W c z a) : VoteEqI F' om W c z a := by
  set V := W.full c with hV
  have hy : yT F V plain z = yT F' V plain z := funext fun n => (hY n _ (hv.split_mem n)).1
  have hr : rT F V plain z = rT F' V plain z := funext fun n => (hY n _ (hv.split_mem n)).2
  have hs : spT F V plain z = spT F' V plain z := by
    funext n θ; unfold spT topT; rw [hr]
  have hi : iT F V plain z = iT F' V plain z := by funext n; unfold iT; rw [hs]
  have hc : capT F V plain z = capT F' V plain z := by funext n; unfold capT; rw [hi, hy, hr]
  have hw : wgT F om V plain z = wgT F' om V plain z := by funext n; unfold wgT; rw [hy]
  have hn : numsT F om V plain z = numsT F' om V plain z := by unfold numsT; rw [hc, hw]
  have hrI : rI F om W c z = rI F' om W c z := congrArg Prod.fst hn
  have hyI : yI F om W c z = yI F' om W c z := congrArg Prod.snd hn
  have ho : capOutT F V plain z = capOutT F' V plain z := by funext n; unfold capOutT; rw [hi]
  have ht : capThT F V plain z = capThT F' V plain z := by funext n θ; unfold capThT; rw [hs]
  have h1 : ∀ n, ∀ s ∈ Set.Icc (W.lo n) (W.hi n), ySplitT F' om V plain z a n s
      = ySplitT F om V plain z a n s := fun n s hs' => by
    have e : ∀ j, ∀ t ∈ Set.Icc (W.lo n) (W.hi n), incT F om V plain z a j n t (cap V z n)
        = incT F' om V plain z a j n t (cap V z n) := fun j t ht' => by
      have h1 : F.Y ((1 - t) * V.lam n) (cap V z n) (kN V plain z n)
        = F'.Y ((1 - t) * V.lam n) (cap V z n) (kN V plain z n) := (hY n t ht').1
      have h2 : F.rn ((1 - t) * V.lam n) (cap V z n) (kN V plain z n)
        = F'.rn ((1 - t) * V.lam n) (cap V z n) (kN V plain z n) := (hY n t ht').2
      unfold incT; rw [h1, h2]
    funext j k
    unfold ySplitT
    rw [hn, e j s hs', e j _ (hv.split_mem n)]
  have h2 : ∀ n, ∀ θ ∈ Set.Icc (0 : ℝ) 1, yInvT F' om V plain z a n θ
      = yInvT F om V plain z a n θ := fun n θ hθ => by
    have e : ∀ j k, V.tr.par k = some n → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        incT F' om V plain z a j k (z k 2) (capThT F V plain z n t)
          = incT F om V plain z a j k (z k 2) (capThT F V plain z n t) := fun j k hkn t ht' => by
      have h1 : F.Y ((1 - z k 2) * V.lam k) (capThT F V plain z n t) (kN V plain z k)
        = F'.Y ((1 - z k 2) * V.lam k) (capThT F V plain z n t) (kN V plain z k) :=
          (hI n k hkn t ht').1
      have h2 : F.rn ((1 - z k 2) * V.lam k) (capThT F V plain z n t) (kN V plain z k)
        = F'.rn ((1 - z k 2) * V.lam k) (capThT F V plain z n t) (kN V plain z k) :=
          (hI n k hkn t ht').2
      unfold incT; rw [h1, h2]
    funext j k
    unfold yInvT
    rw [hn, hi, hs, ← ht]
    by_cases hkn : V.tr.par k = some n
    · rw [ite_eq_left hkn, ite_eq_left hkn, e j k hkn θ hθ, e j k hkn _ (hv.share_mem n)]
    · rw [ite_eq_right hkn, ite_eq_right hkn]
  have hm : ∀ n y', MovesI F' om W c z a n y' → MovesI F om W c z a n y' := fun n y' hh => by
    unfold MovesI GainsI at hh ⊢; rwa [hrI, hyI]
  refine ⟨⟨hv.limits, ?_, ?_, hv.clear, fun n => ho ▸ hv.build n, hv.split_mem, hv.share_mem⟩,
    fun n s hs' hh => hv.split_unbeaten n s hs' ?_, fun n θ hθ hh => hv.invest_unbeaten n θ hθ ?_⟩
  · rw [← hrI, ← hyI]; exact hv.pos
  · rw [← hrI, ← hyI]; exact hv.best
  · rw [← h1 n s hs']; exact hm n _ hh
  · rw [← h2 n θ hθ]; exact hm n _ hh

end Congr

/-! ## The economy with chosen hours -/

section Hours

variable {E : HEcon I κ J} {x0 : I → ℝ} {dc bc tlo thi lbar t g0 : ℝ}
  {r : VotingRulesOnMenu.VotingRule I}

/-- **The labour market with idle compute.** Firms use at most the compute they
would want under the heaviest levy `τb` on wages. The rest stands idle and
earns nothing. Output, hours and rent are those of the economy's own labour
market at the compute in use. -/
noncomputable def idleMarket (E : HEcon I κ J) (τb : ℝ) : Tech where
  Y := fun τ C K => YM E K (min C (demS E K τb)) τ
  rn := fun τ C K => rentM E K (min C (demS E K τb)) τ

omit [DecidableEq I] in
/-- When compute is at least what is wanted, more of it adds no output. -/
theorem flat_above {m : CompleteLoopVoteMarket.Mkt} (h : CompleteLoopVoteMarket.MktReg m) {K C : ℝ}
    (hK : 0 < K) (hC : m.D K ≤ C) : m.Y C K = m.Y (m.D K) K := by
  have key : ∀ {C'}, m.D K ≤ C' → m.γ * m.Y C' K = m.uc * m.D K := fun {C'} h' => by
    have hC0 := (h.D_pos hK).trans_le h'
    have h1 := h.rn_nonneg hC0 hK
    have h2 : ¬ 0 < m.rn C' K := fun hh => absurd ((h.rn_pos_iff hC0 hK).1 hh) (not_lt.mpr h')
    have h3 := h.rn_eq hC0 hK
    rw [min_eq_left h'] at h3
    linarith [not_lt.mp h2]
  exact mul_left_cancel₀ h.γ_pos.ne' ((key hC).trans (key le_rfl).symm)

omit [DecidableEq I] in
/-- **The technology of the proof is the labour market with idle compute
(PROVED)**, at every capacity. -/
theorem sim_idle (H : HReg E) {τb τ C K : ℝ} (h0 : 0 ≤ τb) (h1 : τb < Ls E) (hK : 0 < K)
    (hC : 0 < C) (t0 : 0 ≤ τ) (t1 : τ ≤ τb) :
    (sim (low E τb) (pw E) τb).Y τ C K = (idleMarket E τb).Y τ C K ∧
      (sim (low E τb) (pw E) τb).rn τ C K = (idleMarket E τb).rn τ C K := by
  have hm := CompleteLoopHoursLasts.low_reg H h1
  have hD := CompleteLoopHoursLasts.low_D H h0 h1 hK
  have hD0 := hm.D_pos hK
  set C' := min C ((low E τb).D K) with hC'
  have hC0 : 0 < C' := lt_min hC hD0
  have hle : C' ≤ (low E τb).D K := min_le_right _ _
  have e1 : (low E τb).Y C K = (low E τb).Y C' K := by
    rcases le_total C ((low E τb).D K) with h | h
    · rw [hC', min_eq_left h]
    · rw [hC', min_eq_right h]; exact flat_above hm hK h
  have e2 : min ((low E τb).D K) C = min ((low E τb).D K) C' := by
    rw [hC', min_comm C, ← min_assoc, min_self]
  have e3 : (sim (low E τb) (pw E) τb).Y τ C K = phi E τb τ * (low E τb).Y C K := rfl
  have e4 : (sim (low E τb) (pw E) τb).rn τ C K
      = E.P.γ * (phi E τb τ * (low E τb).Y C K) - uc E.P * min ((low E τb).D K) C := rfl
  refine ⟨?_, ?_⟩
  · rw [e3, e1, ← CompleteLoopHoursLasts.YM_low H h0 h1 hK hC0 hle t0 t1, hC', hD]; rfl
  · rw [e4, e1, e2, ← CompleteLoopHoursLasts.rentM_low H h0 h1 hK hC0 hle t0 t1, hC', hD]; rfl

/-- What the equilibria of this file give at every node: capital in one band,
capacity between a floor and a top, and both in use above zero. -/
structure InBand (W : VInf S I κ J) (c m0 M ch : ℝ) (z : Plan (IHist S)) : Prop where
  capital : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M
  compute : ∀ n, c ≤ z n 1 ∧ z n 1 ≤ ch
  K_pos : ∀ n, 0 < kN (W.full c) plain z n
  C_pos : ∀ n, 0 < cap (W.full c) z n

variable [Nonempty I]

/-- **Constants that serve every tree of shocks.** -/
theorem hours_limit (b : SplitCore E x0 dc bc tlo thi r lbar)
    (hj : ∀ j, 0 < E.e j ∨ E.P.β j * (1 - E.P.δ) ^ (1 - E.σ j) < 1) (k : ℕ) :
    ∃ m0 M c ch, 0 < m0 ∧ m0 ≤ E.P.K0 ∧ E.P.K0 ≤ M ∧ 0 < c ∧
      ∀ (S : Type u) [Fintype S] [DecidableEq S] [Nonempty S] (W : VInf S I κ J), W.toVData = splitD E x0 dc bc tlo thi r lbar →
        InfOK W lbar k →
        ∃ z a, VoteEqI (simW W (pw E) lbar) (omE E) W c z a ∧ InBand W c m0 M ch z ∧
          VHypT (W.full c) lbar M ch (fun _ => m0) ∧ Moves (W.full c) (pw E) (omE E) ∧
          z ∈ ZBox (W.full c) M ch ∧
          ((∃ t g0, SplitBase E x0 dc bc tlo thi r lbar t g0) →
            W.lab = (fun j _ => W.ℓ j) →
            ∀ n, cap (W.full c) z n ≤ W.prod.D (kN (W.full c) plain z n)) := by
  obtain ⟨m0, M, c, ch, h1, h2, h3, h4, h5, hall⟩ := sim_slopes.{u} b k
  refine ⟨m0, M, c, ch, h1, h2, h3, h4, fun S _ _ _ W hW h => ?_⟩
  obtain ⟨D', lam, kap, pr, lq, lab, lo, hi, rl, keep⟩ := W
  obtain rfl : D' = _ := hW
  set W : VInf S I κ J := ⟨splitD E x0 dc bc tlo thi r lbar, lam, kap, pr,
    lq, lab, lo, hi, rl, keep⟩ with hWd
  have hne : ∀ T, Nonempty (Hist S T) := fun T => ⟨⟨⟨0, Nat.succ_pos T⟩, Fin.elim0⟩⟩
  have hT := fun T => hall (Hist S T) (W.cut T c) rfl rfl (cut_ok h T c)
  have g : Moves (W.full c) (pw E) (omE E) :=
    ⟨(hT 0).2.1.shares, (hT 0).2.1.p_pos, (hT 0).2.1.om_pos, (hT 0).2.1.om_le⟩
  obtain ⟨zT, aT, φ, z, a, L⟩ := lim_exists (W := W) (p := pw E) (om := omE E) (c := c)
    (fun T => (hT T).1) g fun T => (hT T).2.2
  have hf := L.full h
  have hA := L.alloc h h5 h2 b.voteBase fun j => (hj j).imp_left fun h' =>
    div_pos (eff_pos b.hreg h') (Th_pos b.hreg)
  have hs := L.slopesI h hA
  refine ⟨z, a, ⟨hA, split_unbeatenI hA hs hf g L.zbox L.bandz,
    invest_unbeatenI hA hs hf g L.zbox L.bandz⟩, ⟨L.bandz, fun n => L.zmem n 1, fun n => ?_,
    fun n => cap_pos hf L.zbox n⟩, hf, g, L.zbox, ?_⟩
  · rw [← kH_plain (W := W) (c := c) L.bandz]; exact kN_pos hf z n
  · rintro ⟨t, g0, B⟩ hL
    refine L.scarce h fun T => ?_
    obtain ⟨MM, hz⟩ := L.box T
    have hτ0 := B.tau0
    have hτ1 : (1 - tlo) * lbar < Ls E := B.wage_ok
    exact scarce_all b.hreg rfl
      (funext fun j => funext fun n => congrFun (congrFun hL j) (emb T n)) (L.hyp T) (hT T).2.1 B.wears hτ1 hτ0
      (B.start.trans (CompleteLoopHoursLasts.low_D b.hreg hτ0 hτ1 b.hreg.reg.K0_pos).ge)
      (cut_ok h T c).pr_sum hz (L.eq T) (L.band T)

omit [Nonempty I] in
/-- The levy on wages at a split on the ballot is between zero and the heaviest. -/
theorem levy_between (b : SplitCore E x0 dc bc tlo thi r lbar) {l s : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ lbar)
    (hs : s ∈ Set.Icc tlo thi) : 0 ≤ (1 - s) * l ∧ (1 - s) * l ≤ (1 - tlo) * lbar :=
  ⟨mul_nonneg (sub_nonneg.mpr (hs.2.trans b.thi_le_one)) h0,
    mul_le_mul (by linarith [hs.1]) h1 h0 (by linarith [b.tlo_le, b.thi_le_one])⟩

omit [Nonempty I] in
/-- **From the technology of the proof to the market with idle compute (PROVED).** A vote
equilibrium at `simW` is one at `idleMarket`, and investment there is paid from the rent
at every node. -/
theorem idle_of_sim [Fintype S] {W : VInf S I κ J} {c m0 M ch : ℝ} {k : ℕ} {z : Plan (IHist S)}
    {a : I → IHist S → ℝ} (b : SplitCore E x0 dc bc tlo thi r lbar)
    (hW : W.toVData = splitD E x0 dc bc tlo thi r lbar) (h : InfOK W lbar k)
    (hv : VoteEqI (simW W (pw E) lbar) (omE E) W c z a) (hB : InBand W c m0 M ch z)
    (hf : VHypT (W.full c) lbar M ch (fun _ => m0)) (g : Moves (W.full c) (pw E) (omE E))
    (hz : z ∈ ZBox (W.full c) M ch) :
    VoteEqI (idleMarket E ((1 - tlo) * lbar)) (omE E) W c z a ∧
      ∀ n, iT (idleMarket E ((1 - tlo) * lbar)) (W.full c) plain z n
        ≤ rT (idleMarket E ((1 - tlo) * lbar)) (W.full c) plain z n := by
  obtain ⟨D', lam, kap, pr, lq, lab, lo, hi, rl, keep⟩ := W
  obtain rfl : D' = _ := hW
  set W : VInf S I κ J := ⟨splitD E x0 dc bc tlo thi r lbar, lam, kap, pr,
    lq, lab, lo, hi, rl, keep⟩ with hWd
  have hτ0 := b.tau0
  have hτ1 : (1 - tlo) * lbar < Ls E := b.wage_ok
  have hτm : ∀ n, ∀ s ∈ Set.Icc tlo thi, 0 ≤ (1 - s) * W.lam n ∧
      (1 - s) * W.lam n ≤ (1 - tlo) * lbar := fun n s hs' =>
    levy_between b (h.lam_nonneg n) (h.lam_le n) hs'
  have ect : capThT (simW W (pw E) lbar) (W.full c) (hold (fun _ => m0) M) z
      = capThT (simW W (pw E) lbar) (W.full c) plain z := by
    funext m θ; unfold capThT
    rw [(numsT_plain (W := W) (c := c) (om := omE E) hB.capital _).2.1]
  have hCθ : ∀ n, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      0 < capThT (simW W (pw E) lbar) (W.full c) plain z n θ := fun n θ hθ => by
    rw [← ect]; exact capThT_pos hf g hz hθ
  have hv1 : VoteEqI (idleMarket E ((1 - tlo) * lbar)) (omE E) W c z a :=
    voteEqI_congr (fun n s hs' => sim_idle b.hreg hτ0 hτ1 (hB.K_pos n) (hB.C_pos n)
        (hτm n s ((W.full c).wide hs')).1 (hτm n s ((W.full c).wide hs')).2)
      (fun n i _ θ hθ => sim_idle b.hreg hτ0 hτ1 (hB.K_pos i) (hCθ n θ hθ)
        (hτm i _ ((W.full c).wide (hz i).2.2.1)).1 (hτm i _ ((W.full c).wide (hz i).2.2.1)).2) hv
  refine ⟨hv1, fun n => ?_⟩
  have hs := (W.full c).wide (hz n).2.2.1
  have e1 : rT (idleMarket E ((1 - tlo) * lbar)) (W.full c) plain z n
      = rT (simW W (pw E) lbar) (W.full c) plain z n :=
    (sim_idle b.hreg hτ0 hτ1 (hB.K_pos n) (hB.C_pos n) (hτm n _ hs).1 (hτm n _ hs).2).2.symm
  have e2 : iT (idleMarket E ((1 - tlo) * lbar)) (W.full c) plain z n
      = iT (simW W (pw E) lbar) (W.full c) plain z n := by
    unfold iT spT topT; rw [e1]
  have e3 := numsT_plain (W := W) (c := c) (om := omE E) hB.capital (simW W (pw E) lbar)
  have e4 : spT (simW W (pw E) lbar) (W.full c) (hold (fun _ => m0) M) z n (z n 3)
      ≤ rT (simW W (pw E) lbar) (W.full c) (hold (fun _ => m0) M) z n :=
    (spT_bounds hf g hz n (hz n).2.2.2).2.1
  have e5 : rT (simW W (pw E) lbar) (W.full c) (hold (fun _ => m0) M) z n
      = rT (simW W (pw E) lbar) (W.full c) plain z n := by
    unfold rT; rw [kH_plain (W := W) (c := c) hB.capital]
  rw [e1, e2]
  rw [e3.2.1, e5] at e4
  exact e4

/-- **Votes that move hours, with no last date, however slowly compute wears
out (PROVED).** From `SplitCore`, all on primitives, and a bound `k` on
closures in a row. One floor and one top for capital and capacity serve every
levy, every pattern of closures and all chances. On the tree of all histories
there is a vote equilibrium in which output, rent and incomes, at every split
a voter compares, are those of the labour market that clears there with the
compute in use. Compute beyond what firms want under the heaviest levy on
wages stands idle. No condition on wear, on the start or on scarcity. -/
theorem idle_votes (b : SplitCore E x0 dc bc tlo thi r lbar)
    (hj : ∀ j, 0 < E.e j ∨ E.P.β j * (1 - E.P.δ) ^ (1 - E.σ j) < 1) (k : ℕ) :
    ∃ m0 M c ch, 0 < m0 ∧ m0 ≤ E.P.K0 ∧ E.P.K0 ≤ M ∧ 0 < c ∧
      ∀ (S : Type u) [Fintype S] [DecidableEq S] [Nonempty S] (W : VInf S I κ J), W.toVData = splitD E x0 dc bc tlo thi r lbar →
        InfOK W lbar k →
        ∃ z a, VoteEqI (idleMarket E ((1 - tlo) * lbar)) (omE E) W c z a ∧ InBand W c m0 M ch z ∧
          ((∃ t g0, SplitBase E x0 dc bc tlo thi r lbar t g0) → W.lab = (fun j _ => W.ℓ j) →
            VoteEqI (market E) (omE E) W c z a ∧
            ∀ n, cap (W.full c) z n ≤ demS E (kN (W.full c) plain z n) ((1 - tlo) * lbar)) := by
  obtain ⟨m0, M, c, ch, h1, h2, h3, h4, hall⟩ := hours_limit.{u} b hj k
  refine ⟨m0, M, c, ch, h1, h2, h3, h4, fun S _ _ _ W hW h => ?_⟩
  obtain ⟨z, a, hv, hB, hf, g, hz, hsc⟩ := hall S W hW h
  have hv1 := (idle_of_sim b hW h hv hB hf g hz).1
  obtain ⟨D', lam, kap, pr, lq, lab, lo, hi, rl, keep⟩ := W
  obtain rfl : D' = _ := hW
  set W : VInf S I κ J := ⟨splitD E x0 dc bc tlo thi r lbar, lam, kap, pr,
    lq, lab, lo, hi, rl, keep⟩ with hWd
  have hτ0 := b.tau0
  have hτ1 : (1 - tlo) * lbar < Ls E := b.wage_ok
  have hτm : ∀ n, ∀ s ∈ Set.Icc tlo thi, 0 ≤ (1 - s) * W.lam n ∧
      (1 - s) * W.lam n ≤ (1 - tlo) * lbar := fun n s hs' =>
    levy_between b (h.lam_nonneg n) (h.lam_le n) hs'
  have ect : capThT (simW W (pw E) lbar) (W.full c) (hold (fun _ => m0) M) z
      = capThT (simW W (pw E) lbar) (W.full c) plain z := by
    funext m θ; unfold capThT
    rw [(numsT_plain (W := W) (c := c) (om := omE E) hB.capital _).2.1]
  have hCθ : ∀ n, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      0 < capThT (simW W (pw E) lbar) (W.full c) plain z n θ := fun n θ hθ => by
    rw [← ect]; exact capThT_pos hf g hz hθ
  refine ⟨z, a, hv1, hB, fun B hL => ?_⟩
  have hs1 : ∀ n, cap (W.full c) z n ≤ W.prod.D (kN (W.full c) plain z n) := hsc B hL
  have hs2 : ∀ n, cap (W.full c) z n ≤ demS E (kN (W.full c) plain z n) ((1 - tlo) * lbar) :=
    fun n => (hs1 n).trans (CompleteLoopHoursLasts.low_D b.hreg hτ0 hτ1 (hB.K_pos n)).le
  refine ⟨voteEqI_congr (fun n s hs' => ?_) (fun n i hi θ hθ => ?_) hv, hs2⟩
  · obtain ⟨t0, t1⟩ := hτm n s ((W.full c).wide hs')
    exact ⟨(CompleteLoopHoursLasts.YM_low b.hreg hτ0 hτ1 (hB.K_pos n) (hB.C_pos n) (hs1 n) t0 t1).symm,
      (CompleteLoopHoursLasts.rentM_low b.hreg hτ0 hτ1 (hB.K_pos n) (hB.C_pos n) (hs1 n) t0 t1).symm⟩
  · obtain ⟨t0, t1⟩ := hτm i _ ((W.full c).wide (hz i).2.2.1)
    have hin : Inner (W.full c) n := ⟨i, hi⟩
    have hk := kH_plain (W := W) (c := c) hB.capital
    have hKe : kN (W.full c) (hold (fun _ => m0) M) z i = hold (fun _ => m0) M n (z n 0) := by
      unfold kN; rw [hi]
    have hold' : (1 - W.dc) * cap (W.full c) z n ≤ W.prod.D (kN (W.full c) plain z i) := by
      have e1 : cap (W.full c) z i
          = capThT (simW W (pw E) lbar) (W.full c) (hold (fun _ => m0) M) z n (z n 3) := by
        have e2 : cap (W.full c) z i = z n 1 := by unfold cap; rw [hi]
        rw [e2, hv.build n, ect]; unfold capOutT; exact ite_eq_left hin
      have h6 := div_nonneg (spT_bounds hf g hz n (hz n).2.2.2).1 hf.bc_pos.le
      have h7 := hs1 i
      rw [e1] at h7
      unfold capThT at h7
      have h8 : (1 - W.dc) * cap (W.full c) z n + spT (simV (W.full c) (pw E) lbar) (W.full c)
          (hold (fun _ => m0) M) z n (z n 3) / (W.full c).bc ≤ _ := h7
      linarith
    have hCD : capThT (simW W (pw E) lbar) (W.full c) plain z n θ
        ≤ W.prod.D (kN (W.full c) plain z i) := by
      rw [← ect]
      refine (capThT_le hf g hz hin hθ).trans (max_le ?_ hold')
      exact (congrArg W.prod.D (hKe.symm.trans (congrFun hk i))).le
    exact ⟨(CompleteLoopHoursLasts.YM_low b.hreg hτ0 hτ1 (hB.K_pos i) (hCθ n θ hθ) hCD t0 t1).symm,
      (CompleteLoopHoursLasts.rentM_low b.hreg hτ0 hτ1 (hB.K_pos i) (hCθ n θ hθ) hCD t0 t1).symm⟩

/-- **Votes that move hours, with no last date, and no idle compute (PROVED).**
Under `SplitBase` compute is scarce at every node, so the rule on use in
`idle_votes` never binds and the equilibrium is one of the economy itself. -/
theorem split_votes (b : SplitBase E x0 dc bc tlo thi r lbar t g0)
    (hj : ∀ j, 0 < E.e j ∨ E.P.β j * (1 - E.P.δ) ^ (1 - E.σ j) < 1) (k : ℕ) :
    ∃ m0 M c ch, 0 < m0 ∧ m0 ≤ E.P.K0 ∧ E.P.K0 ≤ M ∧ 0 < c ∧
      ∀ (S : Type u) [Fintype S] [DecidableEq S] [Nonempty S] (W : VInf S I κ J), W.toVData = splitD E x0 dc bc tlo thi r lbar →
        W.lab = (fun j _ => W.ℓ j) → InfOK W lbar k →
        ∃ z a, VoteEqI (market E) (omE E) W c z a ∧ InBand W c m0 M ch z ∧
          ∀ n, cap (W.full c) z n ≤ demS E (kN (W.full c) plain z n) ((1 - tlo) * lbar) := by
  obtain ⟨m0, M, c, ch, h1, h2, h3, h4, hall⟩ := idle_votes.{u} b.toSplitCore hj k
  refine ⟨m0, M, c, ch, h1, h2, h3, h4, fun S _ _ _ W hW hL h => ?_⟩
  obtain ⟨z, a, -, hB, hs⟩ := hall S W hW h
  obtain ⟨hv, hsc⟩ := hs ⟨t, g0, b⟩ hL
  exact ⟨z, a, hv, hB, hsc⟩

end Hours

end CompleteLoopHoursVoteCut

#print axioms CompleteLoopHoursVoteCut.kH_loc
#print axioms CompleteLoopHoursVoteCut.tauN_loc
#print axioms CompleteLoopHoursVoteCut.yT_loc
#print axioms CompleteLoopHoursVoteCut.rT_loc
#print axioms CompleteLoopHoursVoteCut.topT_loc
#print axioms CompleteLoopHoursVoteCut.iT_loc
#print axioms CompleteLoopHoursVoteCut.numsT_loc
#print axioms CompleteLoopHoursVoteCut.capOutT_loc
#print axioms CompleteLoopHoursVoteCut.xH_loc
#print axioms CompleteLoopHoursVoteCut.muT_loc
#print axioms CompleteLoopHoursVoteCut.dSplitT_loc
#print axioms CompleteLoopHoursVoteCut.mIncT_loc
#print axioms CompleteLoopHoursVoteCut.dInvT_loc
#print axioms CompleteLoopHoursVoteCut.kH_plain
#print axioms CompleteLoopHoursVoteCut.numsT_plain
#print axioms CompleteLoopHoursVoteCut.margT_plain
#print axioms CompleteLoopHoursVoteCut.incT_plain
#print axioms CompleteLoopHoursVoteCut.hyp_range
#print axioms CompleteLoopHoursVoteCut.cut_mem
#print axioms CompleteLoopHoursVoteCut.lim_exists
#print axioms CompleteLoopHoursVoteCut.Lim.far
#print axioms CompleteLoopHoursVoteCut.Lim.full
#print axioms CompleteLoopHoursVoteCut.Lim.here
#print axioms CompleteLoopHoursVoteCut.Lim.agree
#print axioms CompleteLoopHoursVoteCut.Lim.bandz
#print axioms CompleteLoopHoursVoteCut.Lim.m0_pos
#print axioms CompleteLoopHoursVoteCut.Lim.zbox
#print axioms CompleteLoopHoursVoteCut.Lim.zqbox
#print axioms CompleteLoopHoursVoteCut.Lim.within
#print axioms CompleteLoopHoursVoteCut.Lim.pass
#print axioms CompleteLoopHoursVoteCut.Lim.nums
#print axioms CompleteLoopHoursVoteCut.Lim.scarce
#print axioms CompleteLoopHoursVoteCut.Lim.alloc
#print axioms CompleteLoopHoursVoteCut.Lim.slopesI
#print axioms CompleteLoopHoursVoteCut.gainI_pos
#print axioms CompleteLoopHoursVoteCut.xI_nonneg
#print axioms CompleteLoopHoursVoteCut.muI_pos
#print axioms CompleteLoopHoursVoteCut.split_unbeatenI
#print axioms CompleteLoopHoursVoteCut.invest_unbeatenI
#print axioms CompleteLoopHoursVoteCut.voteEqI_congr
#print axioms CompleteLoopHoursVoteCut.flat_above
#print axioms CompleteLoopHoursVoteCut.sim_idle
#print axioms CompleteLoopHoursVoteCut.hours_limit
#print axioms CompleteLoopHoursVoteCut.levy_between
#print axioms CompleteLoopHoursVoteCut.idle_of_sim
#print axioms CompleteLoopHoursVoteCut.idle_votes
#print axioms CompleteLoopHoursVoteCut.split_votes
