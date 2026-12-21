# Stage 750 — EffortLinear: the 507 valuation is monotone with fixed control, and consistency is degenerate

Status: PROVED (vote-reactive case OPEN in this stage; covered later by 758)

File: [`formal/EffortLinear.lean`](../../formal/EffortLinear.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 1 clean audit, no sorryAx).

## Setting
This stage addresses 714's open item: is the 507 valuation monotone in the contract values m?

In 507, managers choose effort e_j = σ·m_j/κ_j. Owners hold the share σ = 1/2 and receive (1−σ)·e_j·r_{sj} per unit.

The stage holds the control tilt fixed. Under that assumption, and with beliefs p ≥ 0, the expected unit value to owners is

  val(m)_j = Σ_s p_s · ownerPay κ_j m_j (1/2) r_{sj}.

## Results
1. `val_eq`: val(m)_j = m_j · E_p[r_j] / (4κ_j).
2. `val_mono`: val is monotone in m when r ≥ 0. So 714's least and greatest consistent values exist (Tarski). This closes 714's assumption **in the fixed-control case**.
3. `val_fixed_iff`: val(m) = m holds iff, for every project, either m_j = 0 or E_p[r_j] = 4κ_j. This is a **NEGATIVE / degeneracy** result:
   - Away from the knife edge E_p[r_j] = 4κ_j, the only consistent contract value is zero, which means zero effort.
   - On the knife edge, every value is consistent.
   - A box [lo, hi] with lo > 0 maps into itself only on the knife edge.

So the within-period consistent m of 704/714 is not an informative object in the quadratic-cost technology. The learned m of 681/703 (values updated across dates from realised payoffs) remains the operative route.

## Not claimed / OPEN
- The case where the control vote reacts to m through the equilibrium (votes P q u depend on the date's prices and holdings). Monotonicity there is OPEN.
- Other effort technologies, such as non-quadratic costs or concave output in effort.

## Update 2026-12-02 (stage 758)
758 `VoteMonotone` (compiled) covers the case where the control vote reacts to contract values. If favourites are
monotone in `m` and payoffs are nondecreasing in the voted profile, the valuation is monotone, and a least and a
greatest consistent value exist (`vote_effort_select`). If instead the vote cuts owner payoff as `m` rises,
monotonicity fails (`vote_not_mono`, NEGATIVE: valuation `m(1 − m)`).

## Batch H 600 to 899

knife_edge_witness_composition applies val_fixed_iff, val_eq and val_mono on the knife edge. nonzero_value_not_fixed_off_knife_edge_NEGATIVE drops the knife-edge equality in the same model.

## Witness / NEGATIVE check

Label mismatch flagged and fixed: this note said NEGATIVE while the formal header says PROVED (vote-reactive case OPEN in this stage, covered later by 758); the note label now matches the header, and the degeneracy result remains described as NEGATIVE in the body. The witness/NEGATIVE pair already existed (`knife_edge_witness_composition`, `nonzero_value_not_fixed_off_knife_edge_NEGATIVE`, with qualified `#print axioms` lines), so no formal change was made in this round. No local compile was run in this round and no new axiom-audit output is in evidence here; the compiled status above refers to the pre-existing stage content.
