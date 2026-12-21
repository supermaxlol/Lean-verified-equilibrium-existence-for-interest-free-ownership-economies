# Stage 1148: ComputeAssetRegister (The compute asset register)

File: [`formal/ComputeAssetRegister.lean`](../../formal/ComputeAssetRegister.lean) (14 audited declarations; imports `ComputeCapitalTransition`, `ComputeClaims`, `HardwareObsolescenceShocks`, `ComputeOwnershipDistribution`). The witness/NEGATIVE backfill below is not compiled in this round and has no CI verdict in evidence.

Stage 1147 gave the aggregate compute capital stock but not where the hardware physically is. This stage adds the operator-level register: installed units (physical count), serviceable and dispatched capacity (efficiency units), additions, retirement, resale and wear, with idle and degraded stocks derived. Retirement and resale remove whole units from the installed count but only remaining efficiency from serviceable. Supplied: operator set, initial register, per-date flows, owner shares, prices and rates. Derived: the reconciliation with Stage 1147 and with Stage 1126's claims.

**Results.**

* aggregate_transition: closing aggregate serviceable stock is opening stock less wear, retirement and resale, plus additions.
* reconciles_iff_decomposition: given the register matches Kc today and additions aggregate to derived investment, it reconciles with Stage 1147 tomorrow if and only if delta_c t Kc t is exactly wear plus retirement plus resale. The three outflow channels are distinct components of one outflow, and the register forces the distinction.
* register_matches, register_matches_1147: by induction the register tracks Kc at every date when additions and the decomposition hold at every date, bound to Stage 1147's Kc, inv and delta_c.
* register_horizon_accounting, installed_accounting: closing serviceable stock plus cumulative wear, retirement and resale equals opening stock plus cumulative additions; the physical count separates units that left the site from efficiency that wore out on site.
* idle_degraded_bounds: idle and degraded stocks are non-negative and dispatched never exceeds installed (idle recorded off the optimum; compare Stage 1125 hardware_optimal, pricing idle is Stage 1151).
* additions_funded: additions allocated by supplied operator shares aggregate to derived investment and cost exactly the hardware share lambda M_t of derived spending (Stage 1147 spending_split). The allocation is supplied; dispatch determines it at Stage 1154.
* claims_reconcile: owner claims sum to the book value q Kreg t of serviceable hardware that exists (Stage 1126 claims_conserve), and the replacement reserve in Stage 1126's cash flow splits by outflow cause.
* resale_proceeds_and_loss: resold units leave the serviceable stock in the date their proceeds arrive, so proceeds plus remaining book value conserve; the seller's loss is borne by owners in proportion to shares (Stage 1144 losses_by_share), and the used buyer earns exactly rho (Stage 1138 used_buyer_earns).
* scrapped_units_must_retire: when running cost exceeds the new price, running value is negative with scrap value zero (Stage 1138 negative_running_value_at_zero_scrap), so book claims on such units overstate the register by their whole book value, borne by share.
* no_double_count (NEGATIVE): wear booked as the whole outflow while retirement or resale is positive cannot reconcile with Stage 1147, and the gap is exactly retirement plus resale. Claims on installed hardware overstate by q times degraded stock; claims on dispatched hardware understate by q times idle stock.

* `reconciles_iff_decomposition_witness`: witness applying the headline `reconciles_iff_decomposition` by name to a one-operator register (installed `10`, serviceable `8`, dispatched `6`, additions `2`, retired `1`, resold `0`, wear `1`, retired units `2`, resold units `0`) against `Kc = 8`, `I = 2`, `delta_c = 1 / 4` at date `0`; `reconciles_iff_decomposition_NEGATIVE_dropping_hI` (NEGATIVE) is the same register, `Kc` and `delta_c` with `I = 5`, dropping the single named hypothesis `hI` (additions aggregate to `I`): validity and `hK` hold and the decomposition side is true, yet the reconciliation equivalence fails. Backfill pair not compiled in this round; no CI verdict in evidence.

**Built on.** Stages 1147, 1126, 1138, 1144; Stage 1125 as the optimum benchmark for idle.

Status: **PARTIAL**.

## Not claimed

Why operators retire or resell (Stages 1150, 1157). Dispatch and idle determination (Stages 1151, 1154). Share dynamics. Price formation. Any number about a real economy.
