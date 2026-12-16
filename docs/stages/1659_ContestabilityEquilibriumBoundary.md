# Stage 1659 — ContestabilityEquilibriumBoundary

# Contestability equilibrium boundary (Stage 1659)

Roadmap Joint Endogenous Equilibrium 1617--1666, Milestone 45,
Stage 1659: `ContestabilityEquilibriumBoundary`. stage integrated in v2.33; not
integrated into the formal library and integrated in v2.33. Classified
BRIDGE by the overlap audit: the contestability/capture boundary is
transported to the joint equilibrium, not re-derived. Drafts 1477,
1510 and 1584 are names only and are not composed. The proved leg is
Stage 1289 `Entrenchment.entrenchment_headline`, with the capture
NEGATIVE cited from Stage 1289
`Entrenchment.no_floor_fixed_quota_fails`. No governance, share,
quota or equilibrium object is redefined here.

**Headline.** `contestability_equilibrium_boundary` composes, inside
its proof, `Entrenchment.entrenchment_headline` at a maintained share
floor `f` and a fixed quota `q` in `[1 - f, 1)`: every successor path
whose adoptions are carried by a decisive coalition strictly
preferring the successor is eventually constant, the whole electorate
is decisive at every date (a unanimous challenger can still amend:
contestability is not paralysis), no coalition missing one holder is
ever decisive, and -- the one coordinate read off here beyond
Stage 1289 -- no singleton holder is ever decisive, since a singleton
is contained in the complement of any other holder and decisiveness
is monotone (`VotingPower.decisive_mono`). Capture by one holder and
capture by all-but-one are both excluded exactly inside the
floor-plus-quota interval, while unanimous amendment remains open.
That interval is the contestability boundary of the joint
equilibrium: reproductive stability is claimed only inside it.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Constitution/menu type `G`, holder type `I`, payoff `pay` | Supplied |
| Share path `x`, simplex condition `hsum` at every date | Supplied |
| Floor `f` and its maintenance `hf` at every date | Supplied hypothesis (Stage 1285/1286 interface in Stage 1289); not derived from saving, issuance or ownership dynamics here |
| Quota `q` with `1 - f ≤ q` and `q < 1` | Supplied |
| Successor path `c`, finite range `hfin`, decisive-adoption step condition `hstep` | Supplied |
| Absorption `Entrenchment.Absorbing c` | Derived (Stage 1289 `entrenchment_headline`) |
| Non-paralysis at every date, `Entrenchment.NonParalysing (x t) q` | Derived (Stage 1289 `entrenchment_headline`) |
| No all-but-one coalition decisive at any date | Derived (Stage 1289 `entrenchment_headline`) |
| No singleton holder decisive at any date | Derived here from the previous line by `VotingPower.decisive_mono` |
| Maintenance of the floor by the joint equilibrium itself; derivation of shares from `s`, household fractions or non-labour incomes; viability, welfare or clearing from governance stability | Not claimed; Stages 1630, 1636, 1656, 1657 |

**NEGATIVE.** `capture_without_floor_NEGATIVE` is Stage 1289
`no_floor_fixed_quota_fails` transported unchanged: without a
maintained floor, at every quota in `[0, 1)` there are simplex shares
at which a singleton holder is already decisive and the other holder
sits below the floor the quota interval would need. Fixed-quota
contestability without the floor is capture waiting for
concentration; the floor hypothesis in the headline is doing real
work and cannot be dropped.

**Non-vacuity.** `witness_concrete` reuses Stage 1289
`entrenchment_witness`: three equal holders at shares `1 / 3`, floor
`1 / 3` maintained, quota `3 / 4` in `[2 / 3, 1)`, non-paralysis
holding and the constant successor path absorbing, so the headline
hypotheses are inhabited at concrete coordinates.

**Status: PARTIAL (BRIDGE).** The boundary identification is proved
as stated from the named Stage 1289 theorems. This is not a new
contestability theorem, not a proof that the joint equilibrium
maintains the share floor, and not the joint fixed point: floor
maintenance, share derivation and clearing remain supplied or
later-stage objects exactly as tabled above.
