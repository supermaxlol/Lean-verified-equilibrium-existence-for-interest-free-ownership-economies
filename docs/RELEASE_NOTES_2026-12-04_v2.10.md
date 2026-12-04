# Release notes — 4 December 2026 (v2.10)

Extends v2.9 (632 modules, 4,458 audited declarations) with Stages 795–800.

- Modules: 644 (was 632). Audited declarations: 4,524 (was 4,458).
- Stage 800 is split across seven modules (`ReducedContinuity`, `ReducedGraph`, `ReducedBox`, `LaterAssembly`,
  `ReducedJoint`, `LaterJoint`, `LaterClose`), documented in one note.
- Fresh build: the whole library (644 modules) was built in CI before release: `Build completed successfully`,
  0 errors, no `sorryAx`, every audited declaration on `propext`, `Classical.choice` and `Quot.sound` only
  (`scripts/check_build_log.py`). Source hashes, audit logs and warning counts for the new modules come from that
  build. No earlier module was edited. The new modules carry 56 linter warnings (deprecated lemma names, unused variables), not errors; they are counted per module under `lint_warnings` in the manifest.

## What is new

See the README section "New in this release: Stages 795–800 (v2.10)", the per-stage notes
`docs/stages/795_*.md` to `800_*.md`, section 2e of `docs/INTEGRATION_STATUS.md`, and `docs/PROVED_LIMITS.md`.

The main addition closes the first item left open in v2.9: **a fully forward-looking formation valuation**. Buyers
at date 0 now price the whole funded cycle, every later reserve payout and dividend, not only date-1 savings.

- **795, the forward-looking equilibrium.** A formation unit carries the claim to every later per-unit payout.
  The equilibrium is a fixed point (Brouwer) of "holdings → payout stream → value → holdings". It exists for any
  bounded payout stream that is continuous in holdings date by date, with a discount factor `β < 1`. Price and
  holdings are unique given the value; the whole equilibrium is unique under a contraction. With pro-rata claims no
  fixed point is needed.
- **796, 798, the fund floor without output in every state.** v2.9 assumed every issue yields `r₀ > 0` in every
  state. 796 replaces this by recurrence: one productive executed date in every window of `k` dates is enough for a
  floor that never decays. Recurrence fails almost surely under i.i.d. joint failure, so 798 gives the floor in
  expectation under any shock law: `E[B_t] ≥ min(E[B₀], p d / (1 − c))`. 796 also gives the least formation
  contribution `τ₀*` that maximises the guaranteed floor.
- **797, the date-1 claim derived.** From 791's seeding rule with pro-rata fund shares, the date-1 per-unit claim
  depends only on total holdings, so the forward equilibrium exists iff the cost-demand condition holds, and it is
  unique.
- **799–800, later dates.** 799 reduces the later-date claim to continuity of the 788 date map. 800 proves it:
  - the reduced date equilibrium (weights, state wealths, volumes; unique by 753) is continuous in reserve income
    and savings (`ReducedBox.reduced_cont`), and jointly in the date primitives (`ReducedJoint.joint_cont`);
  - so the 788 date map is continuous, and the whole later-date fund-payout stream is priced forward, with fixed
    primitives (`LaterAssembly.later_fixed`) or primitives that depend on installed capacity and beliefs
    (`LaterJoint.later_joint`);
  - a claim to one unit of an issue, paying that issue's dividend per unit, is priced the same way
    (`LaterClose.unit_forward`);
  - a menu locally constant in installed capacity is constant (`LaterClose.menu_const`), so the fixed menu covers it.
- **New proved limit (800).** If the evidence certificate reads the state, the gated path can jump in the initial
  state even though each step is continuous and the certified set is closed (`LaterClose.cert_breaks`). So the
  forward valuation needs a certificate that reads only the date's evidence and shock.

## Assumptions to note

- The planner rules (retention, income, admitted claims) and the coupon are assumed continuous on admissible states.
- 795's admissibility (cost-demand) condition must hold at every value in the box, not only at zero.
- 796's recurrence and 798's probability `p` of a productive certified date are assumed, not derived from the
  certificate. 798 assumes measurability and integrability of the fund along random paths.

## Still open

- The exact concave decomposition for excess demand that is continuous but not Lipschitz (783 gives any
  precision δ > 0).
- Step uniqueness with several states and increasing returns.
- The 746 optimality theorem for `R ≥ 2` in general (771 covers undominated rates).
- Uniqueness for non-CRRA overlap utilities (780 proves existence).
- Welfare-optimal loss rule and fund contribution. 796 chooses `τ₀` under a stated criterion (least burden for the
  largest guaranteed floor); the model has no welfare criterion, and the loss `L` is an outcome, not a policy.
- Not provable here: identity and authorisation, attester honesty, off-chain asset and settlement checks,
  calibration, legal and Shariah review, and an implementation shown to refine the model.
