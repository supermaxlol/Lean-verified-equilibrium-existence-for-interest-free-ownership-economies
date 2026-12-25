# Borrowing limits: existence, horizon, production — reading notes

Date read: 25 December 2026 (Dhaka). Scope: Ndiaye arXiv:2612.10055 and
Höfer–Höfer arXiv:2612.06193 read whole, including appendices, result by
result; then Bewley, Huggett (1993), Aiyagari (1994), Guerrieri–Lorenzoni
(2017), Eggertsson–Krugman (2012), Levine–Zame (1996), Magill–Quinzii
(1994), Kubler–Schmedders (2003) and Becker (published Ramsey work), each
in the compressed form: model in two lines / limit / exact theorem /
horizon / production / how it differs, with **abstract only** marked where
only the abstract (plus open secondary description) was available. Finally
a missed-literature search for existence + borrowing + production +
infinite horizon, with the searches listed.

**Headline finding.** No source found covers all of: borrowing below zero
(a < 0 allowed), production/capital accumulation, infinite-horizon
*time-dependent* (transition) equilibrium from an arbitrary initial
distribution, and general CRRA. The two December 2026 papers split the
problem exactly along that seam:

- **Ndiaye**: borrowing allowed (a ≥ a̲, a̲ ≤ 0), general CRRA, but
  **finite horizon** [0,T] with prescribed terminal rate r∞ < ρ, **no
  production** (pure Huggett bond economy), existence only with positive
  bond supply B > 0 and an invariant rate band strictly below a
  debt-service ceiling; primitive sufficient conditions need EIS < 2 and,
  quantitatively, bond supply of tens to hundreds of years of income.
  Uniqueness only **without borrowing** (a̲ = 0) and EIS ≥ 1, and even then
  conditional on intertemporal gross substitutes except at the separation
  date.
- **Höfer–Höfer**: **infinite horizon**, production included, arbitrary
  initial distribution (positive finite mean), any positive asset supply —
  but **log utility only and no borrowing at all** (a_t ≥ 0), no aggregate
  uncertainty, finite-state Markov income.

Everything older is either stationary-only (Bewley/Huggett/Aiyagari/
Açıkgöz), finite-agent exchange with debt constraints designed never to
bind (Magill–Quinzii, Levine–Zame, Hernández–Santos), collateral/default
exchange (Kubler–Schmedders), deterministic finite-type Ramsey production
with no idiosyncratic risk (Becker et al.), or quantitative transition
computation without an existence theorem (Guerrieri–Lorenzoni,
Eggertsson–Krugman). The closest discrete-time production+borrowing+
infinite-horizon dynamic results are Miao (2006) and Cao (2020), found in
the missed-literature search (§5); they are continuum, discrete-time,
short-sale/borrowing-constrained production economies, with recursive
equilibrium only in generalised/extended-state form (Cao) — still not
continuous-time, not arbitrary CRRA transition uniqueness, and not
zero-net-supply bond clearing of the Huggett type.

---

## 1. Ndiaye, arXiv:2612.10055 — whole paper + appendix

Abdoulaye Ndiaye, "Debt Overhang versus Liquidity: Equilibrium
Transitions in Heterogeneous-Agent Economies", arXiv:2612.10055v1
[econ.TH], submitted 6 Dec 2026; version dated 5 Dec 2026.
https://arxiv.org/abs/2612.10055

### 1.1 Model (exact)

Continuous time, continuum (measure one) of infinitely lived households,
transition on a **finite horizon [0,T]**; after T the rate is a constant
terminal rate r∞. Two-state Markov labour income y_j, j ∈ {1,2},
0 < y1 < y2, switching rates λ1, λ2 > 0; aggregate income Y(t) evolves
exogenously from initial shares (no aggregate uncertainty beyond the
deterministic share path, no production, no capital, no labour choice).
CRRA u(c) = c^(1−γ)/(1−γ), γ > 0 (log if γ = 1), discount ρ > 0.
Single risk-free short-term bond, rate path r(t), borrowing limit
a(t) ≥ a̲ with a̲ ≤ 0. Government supplies fixed bond stock B and finances
interest, so in equilibrium C(t) = Y(t) + r(t)B.

Assumption 1: (A) 0 < y1 < y2, λ_j > 0; (B) CRRA γ > 0, ρ > 0;
(C) a̲ ≤ 0 < B (relaxed to B = 0 only in the §3 counterexamples);
(D) 0 < r∞ < ρ and r∞ < r_c, where the **debt-service ceiling**
r_c = y1/|a̲| if a̲ < 0, r_c = +∞ if a̲ = 0 — above r_c a low-income
household at the limit cannot stay there even at zero consumption, since
disposable income y1 + r a̲ ≤ 0; (E) initial distribution G0 a probability
measure on [a̲, ∞) × {1,2} with bounded support [a̲, Ā0], Ā0 < ∞, and
mean wealth exactly B. Point masses allowed anywhere, including at a̲;
no density assumed.

Household problem: maximise E[∫_0^T e^(−ρt) u(c) dt + e^(−ρT) v∞,j(T)(a(T))]
subject to wealth law (2) and a(t) ≥ a̲ on [0,T], where v∞ is the value
function of the stationary problem at constant rate r∞. Equilibrium
(Definition 1): rate path r ∈ L∞(0,T) with ess sup r < r_c, an optimal
plan c*, induced distributions G(t), and bond clearing ∫ a dG(t) = B for
all t ∈ [0,T]. Equilibrium is defined through optimal plans, not through
the Achdou et al. (2022) HJB–Kolmogorov PDE system (Proposition 11
bridges to it). Candidate paths are restricted to a band
K(r̲, r̄) = {r ∈ L∞(0,T) : r̲ ≤ r(t) ≤ r̄ a.e.}, r̲ ≤ r∞ ≤ r̄ < r_c,
extended by r∞ after T. Rate paths are only bounded measurable when
a̲ < 0 — continuity is proved only when a̲ = 0 (Lemma 13).

### 1.2 Every numbered result, assumptions and limit

**Lemma 2 (consumption out of wealth).** u = log, a̲ ≤ 0, any bounded
rate path equal to some r∞ > 0 after T. Then optimal c*(t) ≥ ρ a*(t)
whenever a*(t) > 0. Limit: log only; this floor is what makes the
creditor channel work. Proof App. A (local deviation + scaling).

**Proposition 3 (debt overhang, non-existence).** u = log, **B = 0**
(Assumption 1.C relaxed), initial mean zero, gross holdings
W+(0) = ∫ a+ dG0. If ρ W+(0) > Y(0), **no equilibrium exists**. If in
addition a positive mass of low-income households starts at a̲ < 0, no
equilibrium whenever ρ|a̲| > Y(0), whatever the rest of G0. Limit: zero
net supply, short-term debt (no date-0 price drop can revalue claims),
log utility, extreme gross positions quantitatively (≈20 years of output
in his example). He notes the scaling argument is not continuous-time
specific: same failure in discrete time for large gross holdings.

**§3.2 calibrated debtor channel (numerical, not a theorem).** B = 0,
γ = 0.5 (EIS = 2), ρ = 0.04, y1 = 0.1, y2 = 1, job-finding 3/yr,
job-loss 0.45/yr, steady unemployment 13%, a̲ = −1.33 years of employed
income, stationary r = 3.75%, ceiling r_c = 7.52%. A layoff wave χ
(uniform across wealth) raises impact rate ≈ r* + 1.45χ, hitting r_c at
χ* ≈ 0.026, unemployment 13.0% → 15.3%; beyond that every clearing path
breaches r_c. Table 1: minimising the clearing residual over paths below
r_c leaves a strictly positive excess-demand floor (0.20% of output at
χ = 0.05, 2.0% at χ = 0.10), invariant to starting guess and time-step
halving. Higher EIS delays but does not remove breakdown (max
unemployment 14.6% / 15.4% / 16.5% at EIS 1.25 / 2 / 3). Limit: numerical
evidence in one calibration, EIS ≥ 1.25; not a proved non-existence
theorem for γ ≠ 1.

**Theorem 4 (existence under an invariant band).** Assumption 1,
r̲ ≤ r∞ ≤ r̄ < r_c. If the adjusted market-clearing map
Φ(r)(t) = [C_r(t) − Y(t) − m_r(t)(M_r(t) − B)] / B maps K(r̲,r̄) into
itself, an equilibrium exists with rate path in K(r̲,r̄). Here m_r(t) is
the no-income, no-borrowing-limit MPC out of wealth under CRRA (eq. 3),
M_r aggregate wealth, C_r aggregate consumption. Proof App. B:
Schauder–Tychonoff on the weak-star compact convex band; Φ weak-star
continuous. Limit: **invariance is assumed, not derived**; band must lie
strictly below r_c at every instant; B > 0 essential (division by B);
finite T; no production. This is the dynamic analogue of Achdou et al.
Prop. 4 (stationary), with band invariance replacing endpoint bracketing —
and invariance must hold for *every* candidate path in the band, far from
equilibrium included. That is exactly why sufficient liquidity is huge.

**Theorem 5 (primitive conditions, γ ≥ 1, i.e. EIS ≤ 1).** Assumption 1
with γ ≥ 1, r̲ ≤ r∞ ≤ r̄ < r_c, and inequalities (5)–(6):
m̲(B + |a̲|) − max_{t≤T} Y(t) ≥ r̲B and
m̄(B + H) − min_{t≤T} Y(t) ≤ r̄B, where m̲, m̄ are min/max over t ≤ T of
the constant-rate propensity m(r̲; t), m(r̄; t) and H = y2 max_{t≤T}
P(r̲; t) is a human-wealth bound (P = PV of unit income). Then Φ maps
K into itself and equilibrium exists in K. Limit: EIS ≤ 1 only in this
theorem; inequalities are sufficient, far from necessary; tension between
(5) (r̲ well below equilibrium rate, since lower consumption bound omits
labour income) and (6) (low r̲ inflates H toward r_c) is resolved only by
large B.

**Corollary 6 (log utility).** Assumption 1, γ = 1, income shares at
ergodic values (Y(t) = Y constant), r∞ a stationary equilibrium rate.
With r̲_B = ρ − (Y − ρ|a̲|)/B and r̄_B = ρ + (ρ y2/r̲_B − Y)/B
(as printed), if r̲_B > 0 and r̄_B < r_c then for **every horizon T and
every initial distribution satisfying 1.E** an equilibrium exists with
rates in [r̲_B, r̄_B]. As B → ∞ both bounds → ρ, so existence in
sufficiently liquid economies whenever ρ|a̲| < y1 (constrained unemployed
can pay interest at the discount rate). Limit: quantitative threshold is
large — benchmark (ρ=0.04, y1=0.1, y2=1, λ1=3, λ2=0.45, a̲ = −1 year of
employed income, Y=0.883, r_c=10%) requires B ≥ 32.5, ≈37 years of
average income; band at B=33 is [1.45%, 9.70%]. "Every T" is not
T = ∞: each finite horizon separately, terminal rate still prescribed;
the infinite-horizon limit / convergence to stationary rate is explicitly
left open (§6).

**Lemma 7 (consumption bound, γ ≤ 1).** Assumption 1, γ ≤ 1, r ∈ K,
p = (1−γ)/γ = EIS − 1. Then a.e. t, a.s.,
c*(t) ≥ m_r(t) b*(t) [b*(t)/(b*(t)+H_j(t))]^(p) ≥
m_r(t)[b*(t) − p(H_j(t) − |a̲|)]-type linearised bound (eq. 7, as
printed), b* = a* − a̲, hence aggregate
C_r(t) ≥ m_r(t)[M_r(t) + |a̲| − p(H_r(t) − |a̲|)]. Limit: the p·human-
wealth deduction is the postponement margin when EIS > 1; p = 0 recovers
log bound (15). Proof App. B.6 (complete-markets comparison + Bernoulli).

**Theorem 8 (primitive conditions, γ ≤ 1, EIS ≥ 1).** Assumption 1,
γ ≤ 1, r̲ ≤ r∞ ≤ r̄ < r_c, m′ = min_{t≤T} m(r̄; t),
H = y2 max_{t≤T} P(r̲; t). If B + (1+p)|a̲| − pH ≥ 0 and
m′[B + (1+p)|a̲| − pH] − max Y(t) ≥ r̲B (8) and
max_{t≤T} m(r̲;t)[B + y2 P(r̲; t)] − min Y(t) ≤ r̄B (9), then Φ maps K
into itself, equilibrium exists in K. Note endpoint roles reverse vs
Theorem 5 (m_r decreasing in r when γ < 1). Limit: still finite T,
B > 0, band below r_c; conditions sufficient only.

**Corollary 9 (EIS between 1 and 2).** Assumption 1, 1/2 < γ ≤ 1
(EIS ∈ [1,2)), ergodic income shares, 0 < r̲ ≤ r∞ ≤ r̄, r̄ < r_c,
r̲ < ρ/(1−γ) so θ(r̲) > 0 where θ(x) = ρ − (1−γ)x/γ. If inequalities
(10)–(11) hold, then for every T and every G0 satisfying 1.E equilibrium
exists in [r̲, r̄]. In particular for δ ∈ [ρ − r∞, ρ) with ρ + δ < r_c,
band [ρ−δ, ρ+δ] works whenever B ≥ B(δ) = max{N_L/((1−p)δ),
[(1+p)|a̲| − p y2/(ρ−δ)]-type term} (as printed). Limit: **EIS < 2 is
the exact boundary of the invariant-band method**, because in a liquid
economy implied rate tracks θ(r) = ρ − p(r − ρ), slope −p = 1 − EIS,
which contracts a band around ρ iff p < 1. Table 2 required B (years of
income, a̲ = −1): EIS 1.00 → 36.9; 1.25 → 92.9; 1.50 → 178.6;
1.75 → 410.1; 2.00 → none. No-borrowing column is similar (25.0 to
415.5). These are grid minima for *some* band satisfying (10)–(11), i.e.
sufficient-condition thresholds, not necessary liquidity.

**Remark 10 (EIS ≥ 2).** p ≥ 1: conditions (10)–(11) for a band
0 < r̲ ≤ r∞ ≤ r̄, θ(r̲) > 0 force r̲ > θ(r̲) ≥ ρ and then require
p y2/r̲ < (1+p)|a̲| with r̲ < r_c, hence y1/y2 > p/(1+p) = 1 − γ.
Without borrowing, or if y1 ≤ (1−γ) y2, **no band satisfies the
conditions**. Limit: this kills the method, not existence itself;
existence at EIS ≥ 2 is open (§6), uniqueness results still apply to any
equilibrium that exists.

**Proposition 11 (equilibrium solves the PDE system).** Equilibrium with
rate path in K. Then (i) v_j(·,t) concave nondecreasing on [a̲,∞),
differentiable on (a̲,∞), optimal feedback c_j(a,t) =
(u′)^(−1)(∂_a v_j) for a > a̲, c_j(a̲,t) ≤ y_j + r(t)a̲, saving rule
s_j ≥ 0 at limit; (ii) v is the **unique constrained viscosity solution**
of Achdou et al. eq. (12) with state-constraint (15) and terminal (17),
among continuous functions of sublinear growth in wealth, in his
Definition 22 sense (coincides with standard Soner/Capuzzo-Dolcetta–Lions
when r continuous; extends to measurable r via date-0 deflated wealth);
(iii) G solves Kolmogorov forward eq. (13) in measure-valued sense
(allows atom at a̲), with ∫ a dG(t) = B. Limits: direction is
equilibrium ⇒ PDE only; converse not proved — uniqueness of
measure-valued Kolmogorov solution for a given saving rule not proved
(footnote 4). Parts (i),(iii) all γ > 0; (ii) needs r ∈ K (below r_c).

**Definition 12 (intertemporal gross substitutes, IGS).** a̲ = 0 fixed;
for any two continuous rate paths r1, r2 equal to r∞ after T and any
k ∈ [0,T) where φ = R1 − R2 (cumulative-return gap) attains its maximum,
C_{r2}(k) ≤ C_{r1}(k), strict unless r1 = r2 on [0,T]. Verified
analytically under complete markets when γ ≤ 1 (formula in §5.1: cheaper
consumption at all s ≠ k shrinks wealth W and raises denominator D iff
1 − 1/γ ≤ 0); with uninsured risk at interior dates only **numerically**
(benchmark + stressed calibrations, §5.2). Limit: IGS is an assumption on
aggregate consumption, not derived from primitives in the incomplete-
markets interior case.

**Lemma 13 (continuous equilibrium rates).** Assumption 1 with **a̲ = 0**.
In every equilibrium, rate path and aggregate consumption have continuous
versions. Limit: false/unknown with borrowing — with a̲ < 0 paths are
only L∞. Proof App. C (Euler both directions above limit, feasibility at
limit, Poisson switches carry no mass at a calendar date).

**Theorem 14 (uniqueness, conditional).** Assumption 1 with a̲ = 0,
γ ≤ 1 (EIS ≥ 1), **and IGS holds**. Then at most one equilibrium.
Both restrictions economically necessary in his argument: a̲ < 0 lets
indebted households arrive at k with smaller debt when pre-k cumulative
returns are lower, raising C(k) and breaking IGS; γ > 1 breaks IGS
already under complete markets. Limit: no borrowing, EIS ≥ 1, IGS
assumed (numerically checked, not proved, at interior k with uninsured
risk); B > 0 throughout §5; finite T.

**Assumption 2 (regularity, §5.3).** For every continuous rate path
(= r∞ after T) and each j: (a) ∂_a v_j, ∂²_a v_j, ∂³_a v_j, ∂_t v_j,
∂_t∂_a v_j, ∂_t∂²_a v_j exist continuous on (0,∞)×[0,T), ∂_a v_j extends
continuously to [0,∞)×[0,T); (b) ∂²_a v_j < 0, c_j(·,t) concave;
(c) differentiability in ε of μ_j = ∂_a v_j and its a,t derivatives along
r + εh, derivative ζ_j C¹ with commuting partials; (d) vanishing-weight
boundary condition: E_t[e^(−∫ξ) |ζ(τ_δ)| 1{τ_δ<T}] → 0 as δ → 0,
τ_δ first hitting of wealth δ. He states plainly: (d) follows from
Achdou et al. Lemma A.5 under constant rate, but **no existing theorem
delivers it from primitives with time-varying rates**; (a)–(d) are
maintained directly as the exact hypotheses used. This is the softest
assumption in the paper.

**Lemma 15 (response kernel).** a̲ = 0, γ ≤ 1, Assumption 2. Response of
c_j(a,t), a > 0, to rate increase concentrated at s ∈ (t,T) is
∂c_j/∂r(s) = G_t(s)/u′′(c_j(a,t)) (eq. 12, as printed), G_t ≥ 0
nonincreasing in s, strictly decreasing where P_t(τ > s′) > 0; integral
form for bounded continuous h vanishing after some T′ < T. Economic
content: future rate rise lowers current consumption (substitution
dominates, Achdou Lemma A.6 sign), weight decays via discounting, MPC
dissipation and survival-before-limit probability; decay condition
y + (EIS−1)c > 0 automatic iff EIS ≥ 1.

**Proposition 16 (IGS at starting date).** a̲ = 0, γ ≤ 1, Assumption 2,
continuous r1, r2 = r∞ after T, R2(t0,t) ≥ R1(t0,t) ∀t ∈ [t0,T]. Then
c_j(a,t0; r2) ≤ c_j(a,t0; r1) at every state (a > 0, and a = 0 by
continuity), strict for a > 0 if R2 > R1 arbitrarily close to t0.
This is IGS proved only at the *first* date of the comparison, not
interior k.

**Theorem 17 (no ordered separation).** Assumption 1, a̲ = 0, γ ≤ 1,
Assumption 2. Two equilibrium paths r1, r2, t0 last date they coincide;
if R2(t0,t) ≥ R1(t0,t) ∀t ∈ [t0,T] then r1 = r2. I.e. no second
equilibrium departing with uniformly higher/lower cumulative returns; any
second equilibrium must cross in cumulative returns. Limit: partial
uniqueness only; crossing case rests on numerical IGS checks. No
borrowing, finite T, Assumption 2.

**Appendix lemmas.** Lemma 18: under Assumption 1, r ∈ K, aggregate
wealth M_r absolutely continuous, Ṁ_r = Y + rM_r − C_r, M_r(0) = B, and
Φ(r) = r iff equilibrium. Lemma 19: household problem on K — feasible
wealth/consumption bounds; unique maximiser, finite value, c* > 0 a.e.
if γ ≥ 1; Euler inequality (13) a.e. t < s wherever c*(t) > 0, with
post-T continuation by stationary optimal plan. Lemma 20: consumption
bounds (14) c* ≤ m_r(a* + H_j) all γ, (15) c* ≥ m_r(a* − a̲) if γ ≥ 1,
and aggregate versions. Lemma 21: weak-star stability of optimal plans
and uniform stability of aggregate wealth in r (continuity engine for
Theorem 4). Definition 22: constrained viscosity solution via deflated
wealth x = e^(−R(t))a, moving limit g(t) = e^(−R(t))a̲. Theorem 23
(comparison): sub/supersolutions in sublinear-growth class G with
ordered terminal values are ordered on Q; needs only bounded measurable
r, not r < r_c. Corollary 24: at most one constrained viscosity solution
of sublinear growth for bounded measurable r and sublinear continuous
terminal v∞. Lemma 25: under Assumption 1, r ∈ K, household value v is
continuous on [a̲,∞)×[0,T], sublinear, and is that solution with
v(·,T) = v∞; r < r_c enters here (positive disposable income at limit).
Appendices A–E are proofs/remarks; App. D stresses existence is for
plan-based Definition 1 and does not rely on PDE remarks. Lean 4
formalisation claimed (footnote 3) modulo three taken-as-given classical
theorems: Schauder–Tychonoff, L1–L∞ duality, Komlós. Not checked here.

### 1.3 What Ndiaye does not do

No production/capital (Y exogenous, wage/return not linked by a
technology); no aggregate uncertainty; two income states; finite horizon
with prescribed r∞ ∈ (0,ρ) below r_c (terminal condition does real work:
m_r finite, human wealth finite, because r∞ > 0); B = 0 existence is
*refuted* in cases, not proved; B > 0 existence needs invariant band /
very large B; EIS ≥ 2 existence open; uniqueness needs a̲ = 0, EIS ≥ 1,
IGS (assumed/numerical interior) or Assumption 2 (separation only);
default, long-term debt price jumps, renegotiation absent — he names
these as the missing balance-sheet margins. Continuation from abundant
liquidity to calibrated B is proposed, not proved; two hurdles named
(control of constrained consumption response to contemporaneous r;
keeping r < r_c along continuation). Any low-liquidity existence theorem
must bound shock size, by §3.2.

---

## 2. Höfer–Höfer, arXiv:2612.06193 — whole paper + appendix

Fabian Höfer and Felix Höfer, "Existence of Dynamic Equilibria in
Continuous-Time Heterogeneous-Agent Economies", arXiv:2612.06193v1
[econ.TH], submitted 3 Dec 2026; version dated 4 Dec 2026.
https://arxiv.org/abs/2612.06193

### 2.1 Model (exact)

Continuous time, **infinite horizon** [0,∞), single asset, **no aggregate
uncertainty**. Discount ρ > 0; income states 0 < z1 < … < zN, N ≥ 2,
irreducible continuous-time Markov chain I_t with generator Q, stationary
distribution π, normalisation Σ π_i z_i = 1 so E z_t = 1 ∀t. Initial
nominal wealth ξ ≥ 0 with 0 < B0 := Eξ < ∞, I0 ~ π, future transitions
independent of ξ given I0 (eq. 2.1). **Log utility only**:
J(c) = E∫_0^∞ e^(−ρt) log c_t dt. Household takes initial price level
P0 > 0, deterministic real rate path r(t), deterministic income
coefficient y(t) > 0 (real income y(t)z_t) as given, maximises J subject
to ȧ_t = r(t)a_t + y(t)z_t − c_t, **a_t ≥ 0 ∀t (no borrowing)**,
a0 = ξ/P0 (eq. 2.3). Feasible c positive, progressively measurable,
locally integrable, wealth nonnegative.

General closure: economy characterised abstractly by functional
F(P0, r, y, S) = 0, S(t) > 0 asset supply path. Equilibrium
(Definition 2.1): (P0, r, y, S), P0 > 0, r ∈ L∞, y,S positive locally
absolutely continuous with y′/y ∈ L∞, such that an optimal feasible
(a,c) exists, F = 0, and asset clearing A(t) := E a_t = S(t) < ∞ ∀t ≥ 0.
Necessarily P0 S(0) = B0 and C + Ṡ = rS + y (eq. 2.6), C = E c_t.
Note P0 is *determined* by S(0): initial nominal wealth distribution is
fixed, its real value adjusts — a price-level margin absent in Ndiaye,
where G0 mean is fixed at B in real units. This margin is part of why
arbitrary initial distributions and any positive supply work here.

### 2.2 Every numbered result, assumptions and limit

**Theorem 2.2 (main result).** Fix ξ satisfying (2.1) and aggregate
functional F. Under Assumptions 3.1–3.4 (below), an equilibrium
(P0, r, y, S) exists. Explicitly **no uniqueness, no long-time behaviour**
claimed. Limit: theorem is conditional on abstract assumptions on the
normalised income map ŷ[κ]; content is in verifying them for examples
(Corollaries 2.4/2.6/2.9). Log + a ≥ 0 + no aggregate risk throughout.

Assumptions (κ(t) := C(t)/S(t) consumption-to-supply ratio,
ŷ := y/S, D = D_κ̄ = {κ ∈ W^{1,∞} : ρ ≤ κ(t) ≤ κ̄ ∀t}, κ̄ > ρ fixed):
- **3.1 (Income).** Map ŷ: D → W^{1,∞} with 0 < y̲ ≤ ŷ[κ](t) ≤ ȳ < ∞
  a.e. ∀κ ∈ D, and L1_loc-continuity: κ_n → κ in L1_loc ⇒
  ŷ[κ_n] → ŷ[κ] in L1_loc.
- **3.2 (Regularity).** ŷ[κ](t) = Y(t, v[κ](t), κ(t)) for some d ≥ 1,
  compact V ⊂ R^d, v[κ]: [0,∞) → V globally Lipschitz with
  ‖v[κ]′‖∞ ≤ L_v, Y positive C¹ on neighbourhood of
  [0,∞)×V×[ρ,κ̄], derivative bound ‖∂_tY‖+‖∇_vY‖+‖∂_kY‖ ≤ M_Y, and
  elasticity condition 0 ≤ k ∂_kY(t,v,k) ≤ Y(t,v,k): 1% rise in κ raises
  ŷ weakly, by at most 1%. (3.5)–(3.6) technical; (3.7) economic.
- **3.3 (Goods demand).** ∀κ ∈ D, optimal response to normalised problem
  (3.8) satisfies a.e. t: κ(t) = κ̄ and Â[κ](t) ≤ 1 ⇒ Ĉ[κ](t) ≤ κ̄.
  Only binds at the top of the κ band. In all three examples they prove
  the stronger Ĉ ≤ κ̄ whenever Â ≤ 1, without κ(t) = κ̄.
- **3.4 (Recovery).** ∀ globally Lipschitz κ ∈ D ∃ strictly positive
  locally absolutely continuous S, Ṡ/S ∈ L∞, with
  F(B0/S(0), κ − ŷ[κ] + Ṡ/S, Sŷ[κ], S) = 0. No uniqueness/continuous
  selection of S required.

Normalised problem (3.8): max J(ĉ) s.t.
ȧ̂_t = (κ(t) − ŷ[κ](t))â_t + ŷ[κ](t)z_t − ĉ_t, â_t ≥ 0, â0 = ξ/B0.
Clearing A = S ⟺ Â ≡ 1 ⟺ Ĉ = κ (eq. 3.2).

**Example 2.3 / Corollary 2.4 (fixed asset supply).** S̄ > 0, ȳ > 0
fixed; F = ((S(t)−S̄), (y(t)−ȳ)); issuer not modelled; positive-supply
Huggett variant. Corollary: under (2.1), ∀ S̄, ȳ > 0 equilibrium exists
with **Lipschitz rate path**. Limit: S̄ > 0 strictly — zero net supply
excluded (P0 = B0/S̄ needs S̄ > 0; Â normalisation needs S > 0). No
borrowing, log. This is the exact complement of Ndiaye Prop. 3: positive
supply + no borrowing + log + infinite horizon ⇒ existence for *any*
S̄ > 0, no large-liquidity threshold, because P0 absorbs initial mean
wealth and a ≥ 0 removes the debt-service ceiling (r_c = ∞).

**Example 2.5 / Corollary 2.6 (fiscal).** Kaplan et al. style: tax rate
τ ∈ (−∞,1), disposable income (1−τ)z_t, government debt S,
Ṡ = rS − τ. Corollary: under (2.1), equilibrium for every surplus
0 < τ < 1; if r̲ := ρ − max_i Σ_{j≠i} Q_ij z_j/z_i − 1 < 0 (eq. 2.9, as
printed) then ∃ τ* > 0 with equilibrium also for small deficits
τ ∈ (−τ*, 0). r̲ < 0 is necessary for stationary deficit equilibrium
(precautionary demand at negative rates, citing Höfer 2025 Thm 1.8(ii),
Cor. 1.9). **Remark 2.7 (non-existence):** goods clearing C(t) = 1 ∀t
forces J(c) ≤ 0 by Jensen, while consuming disposable income gives lower
bound; hence (1−τ)exp(Σ π_i log z_i) ≤ 1 necessary — **sufficiently
large deficits have no equilibrium**. Limit: deficit existence only
small + r̲ < 0; large-deficit non-existence is a real bound, not
technical. No borrowing by households (they hold government debt ≥ 0).

**Example 2.8 / Corollary 2.9 (Aiyagari production).** Households own
capital, rent to competitive firm, F(K,L) = L f(K/L), f ∈ C([0,∞)) ∩
C²((0,∞)), f(0) = 0, f′ > 0, f′′ ≤ 0, f′(0+) = ∞, f′(∞) = 0 (eq. 2.10);
depreciation δ_K ≥ 0, initial capital K0 > 0; labour z_t per household,
aggregate effective labour 1; r = f′(K) − δ_K, y = f(K) − Kf′(K),
S = K, K̇ = f(K) − δ_K K − C. Corollary: under (2.1), ∀ f satisfying
(2.10), δ_K ≥ 0, K0 > 0, equilibrium exists with **C¹ rate path**.
Limit: production is one-sector CRS, Inada both ends, no aggregate
shocks, capital is the *only* asset and households cannot borrow against
it or against wages (a = capital holding ≥ 0); log utility; initial
capital K0 > 0 given and P0 = B0/K0 reprices initial nominal wealth to
match it. No debt, no bonds, no firm borrowing, no ownership shares
distinct from capital holdings.

**Lemma 3.5 (recovery).** Assumptions 3.1+3.4, κ ∈ D, ŷ[κ] globally
Lipschitz, optimal normalised response with Ĉ[κ](t) = κ(t) ∀t. Then
P0 = B0/S(0), y = Sŷ[κ], r = κ − ŷ[κ] + Ṡ/S, a = Sâ, c = Sĉ form an
equilibrium. Uses log scaling: objectives differ by finite constant
∫ e^(−ρt) log S(t) dt — **log utility is load-bearing here**, not just
convenience.

**Proposition 4.1 (auxiliary household problem).** χ: [0,∞) → (0,∞)
locally Lipschitz, R_χ = ‖χ′/χ‖∞ < ∞; auxiliary problem (4.5)
v_i[χ](t,a) = sup E_{t,a,i}∫_t^∞ e^(−ρ(s−t)) log c_s ds s.t.
ȧ_s = χ(s)z_s − c_s, a_s ≥ 0 (no interest term — transformed away).
(i) v finite, C¹ in (t,a) on [0,∞)×[0,∞), unique optimal feedback
c_i(t,a), jointly continuous. (ii) Comparison χ+ ≥ χ− ⇒ c_i[χ+] ≥
c_i[χ−]; scaling c_i[bχ](t,a) = b c_i[χ](t,a/b); policy ratio across
states bounded by z* = z_N/z_1. (iii) 0 < c_i[χ](t,0) ≤ χ(t)z_i;
lower bound (4.7) c_i ≥ inf_{h>0} [a + z̲∫_t^{t+h}χ]/E_ρ(h);
upper bound (4.8) c_i ≤ [a + z_N sup_{[t,t+1]}χ]/E_{ρ+Λ}(1),
Λ = max exit rate. (iv) Reciprocal consumption: between income jumps,
d(1/c_i,s) = [(ρ+λ_i)/c_i,s − Σ_{j≠i} Q_ij/c_j,s] ds − dι_s,
dι ≥ 0, 1{a_s>0} dι_s = 0, ι locally absolutely continuous.
Proof Appendix A (whole appendix is this proposition). Limit: a ≥ 0 and
log used essentially (scaling, reciprocal-consumption linearity).

**Proposition 4.2 (normalised household problem).** r̂, ŷ ∈ W^{1,∞},
|r̂(t)| ≤ R, 0 < y̲ ≤ ŷ(t) ≤ ȳ (eq. 4.11); problem (4.10)
ȧ̂ = r̂â + ŷz − ĉ, â ≥ 0, â0 = ξ/B0. Unique optimal ĉ, càdlàg,
absolutely continuous between jumps. (i) Bounds: c* + ρâ_t ≤ ĉ_t ≤
M_c(1+â_t), 0 ≤ â_t ≤ (â0 + M_z t)e^{Rt}, c* = ρy̲z̲/max{ρ,R} > 0
(eq. 4.13). Note lower bound ĉ ≥ c* + ρâ: log-utility consumption floor
again, now with positive intercept because a ≥ 0 and income bounded
below. (ii) Aggregation: Â′ = r̂Â + ŷ − Ĉ, Ĉ′ ≥ (r̂−ρ)Ĉ a.e.; decomposition
Ĉ′ = ẑŷ′ + c̃-type identity (4.15) separating zero-wealth mass
ẑ(t) = E[z_t 1{â_t=0}]; Â, Ĉ locally Lipschitz. (iii) Stability:
(r̂_n, ŷ_n) → (r̂, ŷ) locally uniformly under common (4.11) bounds ⇒
optimal allocations converge on every finite [0,T] in
E∫_0^T|ĉ_n − ĉ| + E sup_{t≤T}|â_n − â| → 0. Limit: coefficients must be
globally Lipschitz/bounded — measurable rate paths as in Ndiaye are not
allowed here; equilibrium rates come out Lipschitz/C¹ instead.

**Proposition 5.1 (fixed point).** Under (2.1) + Assumptions 3.1, 3.2,
∃ κ ∈ D with κ = K[κ], K[κ](t) := Ĉ[κ](t) / ((Ĉ[κ](t)/κ̄) ∨ Â[κ](t))
= min{κ̄, Ĉ[κ](t)/Â[κ](t)} when Â > 0 (eq. 5.2). If also Assumption 3.3,
Â[κ] ≡ 1, Ĉ[κ] = κ ∀t ≥ 0. Proof: Schauder–Tychonoff on
D_L = {κ ∈ D : ‖κ′‖ ≤ Lκ} compact convex in C([0,∞)) local-uniform
topology (Arzelà–Ascoli), L chosen explicit (5.4) so K self-maps —
key estimate (K[κ])′/K[κ] ≤ (1 − ρ/κ̄)L + M_d using elasticity (3.7)
via γ = ẑhκ/Ĉ ≤ 1 − ρ/κ̄; continuity from Prop. 4.2(iii) + Ass. 3.1;
market clearing via (Â−1)(κ−Ĉ) ≤ 0 + Grönwall from Â(0)=1.
Theorem 2.2 then follows by Lemma 3.5. Limit: fixed point is in κ-space
with κ ≥ ρ imposed — consumption-to-supply ratio bounded below by ρ,
which is the log/no-borrowing floor Ĉ ≥ c* + ρÂ in disguise; no analogue
survives a̲ < 0 with debt service, where Ĉ can be forced above supply.

**Lemma 6.1.** r̂, ŷ ∈ W^{1,∞} satisfying (4.11) ⇒
Ĉ(t) ≤ [Â(t) + ∫_t^{t+h} B[r̂,ŷ](t,s) ds]/E_ρ(h) ∀t ≥ 0, h > 0,
B = discounted income coefficient. Engine for verifying Ass. 3.3 in
fixed-supply and surplus-fiscal cases (h → ∞).

**Lemma 6.2 (deficit estimate).** r̲ < 0, r* ∈ (r̲,0) fixed. ∃ ε*, κ* > ρ
depending only on (ρ,Q,z,r*) such that κ̄ ≥ κ*, r̂ ≥ r*,
0 < ŷ ≤ (1+ε*)κ̄, ŷ bounded away from 0 ⇒ Â(t) ≤ 1 ⇒ Ĉ(t) ≤ κ̄ ∀t.
Proof imports stationary results from Höfer (2025) [26]: invariant
distribution not concentrated at 0 when r* > r̲, policy continuity at 0,
a/c_i(a) nondecreasing under log. Limit: external stationary theory is
load-bearing for the deficit case; small deficits only.

**§6 verifications.** Cor. 2.4: ŷ[κ] ≡ ȳ/S̄ constant, κ̄ explicit (6.4),
Ass. 3.2 trivial (Y constant), Ass. 3.4 S ≡ S̄, Ass. 3.3 via Lemma 6.1.
Cor. 2.6: ŷ[κ] = (1−τ)κ, Y(t,v,k) = (1−τ)k (elasticity exactly 1, the
boundary of (3.7)), S = 1/κ, r = τκ − κ′/κ; surplus κ̄ = ρ/τ, Lemma 6.1
h→∞; deficit via Lemma 6.2, τ* = min{ε*, (−r*)/κ*}, r* = r̲/2.
Cor. 2.9: candidate capital K[κ] solves K̇ = f(K) − (δ_K+κ)K, K(0)=K0,
trapped in [K̲, K̄] ⊂ (0,∞) via g(x)=f(x)/x decreasing bijection
(Inada used), ŷ[κ] = φ(K)/K, φ(x)=f(x)−xf′(x) > 0, Ass. 3.2 with
V=[K̲,K̄], v[κ]=K[κ], Y(t,x,k)=φ(x)/x (∂_kY=0), Ass. 3.4 S=K[κ],
Ass. 3.3 via Lemma 6.1 + capital bounds (proof continues past §6.3
Step 1; constants depend on K0, f, δ_K, κ̄ choice). Limit: κ̄ must be
chosen per example; no uniformity as S̄→0, τ→−∞, K0→0 claimed.

**Appendix A (proof of Prop. 4.1), inventory.** Defs A.1–A.3 (control,
value, feedback). Lemma A.4: log+ consumption integral bound for feasible
controls. Lemma A.5: v finite, two-sided log bounds, nondecreasing
concave in a. Lemma A.6: income-ordering ⇒ value-difference
nonincreasing in a (coupling/switching argument). Lemma A.7: comparison,
scaling v^{bY}(t,a)=v^Y(t,a/b)+(log b)/ρ, time-shift, Lipschitz in t
(|v_i(t+h,a)−v_i(t,a)| ≤ Rh/ρ), cross-state bound |v_i−v_j| ≤ (log q)/ρ.
Lemma A.8: local Lipschitz continuity of v. Proposition A.10: policy
properties (continuity, bounds, c_i(t,0) ≤ Y_i(t), ratio bounds).
Proposition A.12: HJB equation holds classically. Proposition A.16:
reciprocal-consumption dynamics with multiplier ι ≥ 0 active only at
a=0. Proposition A.17 + Corollary A.18: lower consumption bound
c^Y(t,a) ≥ ℓ(t,a) ≥ ρa + βf(t)-type. Proposition A.19: verification /
uniqueness of optimal control via Φ(x)=x−1−log x. §A.5 assembles
Prop. 4.1; Remark A.20: HJB classical everywhere, ι locally Lipschitz.
AI-assistance disclosure: auxiliary results especially Prop. 4.1,
figures, language, proofreading; no formal verification claimed.

### 2.3 What Höfer–Höfer does not do

No borrowing (a ≥ 0 is in every household problem, auxiliary and
normalised); no CRRA γ ≠ 1 (log scaling + reciprocal consumption +
recovery all use log); no aggregate uncertainty/shocks (income
coefficient deterministic, shares stationary in law); no zero/negative
asset supply (S > 0, S̄ > 0, K0 > 0; fiscal debt S = 1/κ ∈ [1/κ̄,1/ρ]
bounded); no uniqueness, stability, convergence to stationary
equilibrium, or welfare; initial distribution arbitrary only in the
sense ξ ≥ 0, 0 < Eξ < ∞, I0 ~ π independent of ξ given I0 — no initial
debt, no correlation between wealth and income state beyond I0 law, no
atoms below zero because there is no below zero. Production example has
no separate bond/debt market: capital holding is saving, return is
marginal product, so market clearing never has to absorb inherited
nominal claims at a fixed price — P0 reprices them instead.

### 2.4 Ndiaye vs Höfer–Höfer, exact seam

| Dimension | Ndiaye 2612.10055 | Höfer–Höfer 2612.06193 |
|---|---|---|
| Horizon | finite [0,T], r = r∞ < ρ after | infinite [0,∞) |
| Borrowing | a ≥ a̲, a̲ ≤ 0 allowed | a ≥ 0 only |
| Utility | CRRA γ > 0; existence EIS<2 primitive, uniqueness EIS≥1 | log only |
| Production | none, Y exogenous | yes, Cor. 2.9, Inada CRS |
| Asset supply | B > 0, huge for primitive guarantee; B=0 non-existence cases | any S̄>0 / K0>0; S>0 essential |
| Initial distribution | bounded support, mean = B exactly, atoms ok | ξ≥0, 0<Eξ<∞, I0~π; P0 reprices mean |
| Rate path | L∞ measurable (a̲<0); continuous if a̲=0 | Lipschitz; C¹ in production |
| Aggregate risk | none (deterministic shares) | none |
| Uniqueness | conditional, a̲=0, EIS≥1, IGS/Ass.2 | none claimed |
| Failure mode | debt-service ceiling r_c, creditor overhang | large fiscal deficits only |

They are consistent, not contradictory: Höfer fixed-supply existence for
any S̄ > 0 uses a̲ = 0 + log + P0 repricing + infinite horizon; Ndiaye
non-existence uses B = 0 + a̲ < 0 (or gross claims) + fixed real mean.
Ndiaye Cor. 9 at a̲=0, EIS∈[1,2) still needs B ≥ ~25–416 years of income
because his G0 mean is fixed in real units and band must be invariant
for all candidate paths; Höfer needs no such B because κ-fixed-point +
P0 margin + log floor Ĉ ≥ c*+ρÂ do the work. Neither proves the other's
regime: borrowing + production + infinite horizon remains open in
continuous time.


---

## 3. Older canon, compressed: model (2 lines) / limit / exact theorem / horizon / production / differs

Access note: Huggett and Guerrieri–Lorenzoni and Eggertsson–Krugman open
full texts found; Bewley open scan found; Aiyagari, Levine–Zame,
Magill–Quinzii, Kubler–Schmedders, Becker–Boyd–Foias are **abstract only**
below (plus open secondary descriptions, marked as such) — no theorem
detail beyond abstract/secondary is attributed to them.

### 3.1 Bewley (1986; circulating 1977/1983)

*Stationary Monetary Equilibrium with a Continuum of Independently
Fluctuating Consumers*, in Hildenbrand–Mas-Colell (eds.) 1986.
Model: continuum of immortal consumers, pure exchange, finite-state
stationary Markov idiosyncratic endowment/utility fluctuations,
independent across agents; money held to self-insure, constant prices.
Limit: borrowing is implicit standing credit at zero rate in the usual
reading (secondary: Bewley–Ellis–... / inflationary-equilibrium paper
notes Bewley stationary equilibrium also with borrowing/lending at zero
interest); no exogenous a̲ < 0 bond market clearing at an endogenous
positive/negative rate, no debt-service ceiling. Exact theorem (from
open text): main theorem is that as discount rate → 0 marginal utility of
money becomes nearly constant; stationary equilibrium existence in a
more general (multi-commodity) economy than later one-good versions is
attributed by secondary sources. Horizon: infinite, **stationary only**.
Production: none (exchange). Differs: no transition dynamics, no
production, no endogenous rate path, no arbitrary initial distribution —
distribution is the stationary one. Foundation for the model class, not
a borrowing-limit existence theorem in the modern a ≥ a̲ sense.

### 3.2 Huggett (1993)

*The Risk-Free Rate in Heterogeneous-Agent, Incomplete-Insurance
Economies*, J. Econ. Dynamics & Control 17, 953–969. Open full text.
Model: pure exchange, continuum, two-state idiosyncratic endowment,
single risk-free asset/credit balance with fixed credit limit a ≥ a̲
(a̲ < 0 allowed, calibrated −2 to −8 in tables; headline constraint one
year's income), CRRA-type utility, discount β. Limit: limit is exogenous
and must be consistent with solvency at equilibrium q (price of credit);
existence argument is stationary recursive equilibrium (Definition 1:
optimal rules given q, markets clear ∫a dψ = 0, ψ stationary) with
theorems supporting computation; calibrated equilibria characterised
computationally, risk-free rate >1pp below representative-agent rate at
one-year-income constraint. Exact theorem: existence of stationary
equilibrium at a constant q clearing zero net supply (as used by later
literature; paper's own emphasis is calibration + rate characterisation,
§5 analytical explanation). Horizon: infinite, **stationary only** — no
transition from arbitrary G0, which is precisely where Ndiaye finds
non-existence at B = 0. Production: none. Differs: B = 0 stationary
existence does **not** imply B = 0 transition existence; inherited gross
positions are endogenous/stationary here, predetermined/shocked there.

### 3.3 Aiyagari (1994) — abstract/secondary only

*Uninsured Idiosyncratic Risk and Aggregate Saving*, QJE 109, 659–684.
Model: continuum infinitely lived households, uninsured idiosyncratic
labour-endowment shocks, one asset = capital, borrowing constraint
a′ ≥ −φ, φ = min{b, wℓ_min/r} (natural-limit cap; headline calibration
b = 0, i.e. **no borrowing**), Cobb–Douglas production, firms rent
capital/labour competitively. Limit: φ tied to natural debt limit so
debt is always serviceable at stationary prices; r < 1/β − 1 in any
stationary equilibrium with binding constraints (positive mass
constrained ⇒ β(1+r) < 1), capital above complete-markets level.
Exact theorem (secondary): stationary equilibrium existence via
intermediate value on aggregate saving/capital demand (Ndiaye §1.1);
Açıkgöz (2018) notes a complete proof for canonical CRRA/persistent-
shock specification was still missing until his paper — Aiyagari's own
argument assumes specifications (e.g. i.i.d. shocks / bounded utility
variants) narrower than textbook use. Horizon: infinite, **stationary
only**. Production: yes, one-sector neoclassical. Differs from
Höfer Cor. 2.9: discrete time, stationary, b = 0 headline; differs from
Ndiaye: production pins r = MPK − δ so no independent bond-clearing
failure, but no transition theorem either.

### 3.4 Guerrieri–Lorenzoni (2017)

*Credit Crises, Precautionary Savings, and the Liquidity Trap*, QJE 132,
1427–1467. Open full text. Model: Bewley incomplete markets, continuum,
idiosyncratic productivity/unemployment shocks, endogenous labour,
linear technology y = θn (no capital in baseline), single risk-free bond,
exogenous borrowing limit b′ ≥ −φ tighter than natural limit, government
bond supply B̄ constant with lump-sum taxes. Limit: credit crunch is an
unexpected permanent tightening φ0 → φ1 < φ0 implemented **gradually**
along the transition so indebted households are never stranded past the
new limit (Ndiaye §1.1 notes this explicitly) — the inherited-debt
infeasibility is assumed away by the path of φ_t. Exact theorem: none —
numerical transition results (rate overshooting, output −1.1% flexible
price baseline, larger with sticky prices + ZLB; durables extension).
Horizon: infinite, transition computed from initial steady state to new
steady state (perfect-foresight path assumed to exist). Production:
linear labour-only baseline, no capital accumulation. Differs: this is
the quantitative practice Ndiaye warns about — solver returns a path;
existence/uniqueness of that path is not proved, and gradual tightening
removes exactly his debtor-channel counterexample.

### 3.5 Eggertsson–Krugman (2012)

*Debt, Deleveraging, and the Liquidity Trap: A Fisher-Minsky-Koo
Approach*, QJE 127, 1469–1513. Open full text. Model: two representative
types, patient savers β_s > β_b impatient borrowers, log utility,
constant endowment (flexible-price version) then New Keynesian sticky
prices, linear production Y = L, nominal debt with exogenous real debt
limit D; deleveraging shock = abrupt fall in D. Limit: borrowing
motivated by impatience heterogeneity, not uninsurable risk; borrowers
constrained in steady state by construction; debt limit exogenous, no
default, nominal rigidity + ZLB i_t ≥ 0 create trap. Exact theorem:
none in existence sense — analytical comparative dynamics (natural rate
must fall, possibly negative; Fisher debt-deflation, paradox of thrift/
toil, fiscal multiplier) given equilibrium equations. Horizon: infinite
with steady states pre/post shock, transition essentially two-regime.
Production: linear labour, monopolistic competition in NK version, no
capital. Differs: finite types, no distribution, no idiosyncratic risk,
no existence question posed; debt overhang depresses demand/rates here,
whereas in Ndiaye B=0 Huggett it can destroy clearing outright because
C must equal Y instant by instant.

### 3.6 Levine–Zame (1996) — abstract/secondary only

*Debt Constraints and Equilibrium in Infinite-Horizon Economies with
Incomplete Markets*, J. Math. Econ. 26, 103–131.
Model: finite number of infinitely lived agents, infinite event tree,
incomplete financial markets (short-lived real assets), full enforcement
(no default), sequential trading. Limit: **finitely effective debt
constraints** — at each node debt must be repayable (almost) in finite
time; constraints are part of equilibrium definition and designed to
rule out Ponzi schemes while being *compatible* with equilibrium, i.e.
not binding in a way that adds a new imperfection (secondary:
Martins-da-Rocha–Vailakis 2012; Florenzano–Gourdel). Exact theorem
(secondary): existence of equilibrium with finitely effective debt
constraints under uniform impatience-type assumptions; broad class of
debt constraints equivalent/reducible to finitely effective ones.
Horizon: infinite, sequential (non-stationary) equilibrium. Production:
exchange economy (no capital accumulation sector in the theorem as
described). Differs: finite agents, no continuum distribution, debt
limit endogenous/never-binding by construction — opposite of Huggett
a̲ binding for positive mass, which is what makes stationary r < ρ and
transition clearing fail. No production, no transition from arbitrary
wealth distribution.

### 3.7 Magill–Quinzii (1994) — abstract only

*Infinite Horizon Incomplete Markets*, Econometrica 62, 853–880.
Model: finite heterogeneous infinitely lived agents, incomplete markets,
one-period numéraire securities in zero net supply (secondary), open-
ended future. Limit: two anti-Ponzi concepts — explicit debt constraints
bounding debt at each date-event, and transversality conditions limiting
asymptotic debt growth; under impatience (Mackey continuity of
preferences) + degree of impatience bounded below at each date-event
(uniform impatience), the two equilibrium concepts coincide. Exact
theorem (abstract): equilibrium with transversality condition exists;
hence ∃ explicit bound M such that equilibrium with debt constraint M
exists and **constraint never binds** — debt constraint adds no
imperfection beyond market incompleteness. Horizon: infinite,
sequential. Production: exchange (abstract states no production sector;
long-lived securities/bubbles are Magill–Quinzii 1996, where existence
can fail). Differs: never-binding uniform debt ceiling M vs binding
a̲ with positive mass at limit; finite agents vs continuum; no
distribution dynamics, no capital, no debt-service ceiling r_c because
debt never approaches M.

### 3.8 Kubler–Schmedders (2003) — abstract only

*Stationary Equilibria in Asset-Pricing Models with Incomplete Markets
and Collateral*, Econometrica 71, 1767–1793.
Model: infinite-horizon exchange, single perishable good, incomplete
markets, households can default at any time, securities traded only if
promises collateralised; only collateral is productive assets
(Geanakoplos–Zame 2002 structure). Limit: borrowing limited by collateral
value, default is the enforcement margin — promises beyond collateral
are simply not traded/defaulted on, so Ponzi/debt-overhang infeasibility
is absorbed by default rather than blocking clearing. Exact theorem
(abstract): competitive equilibria **always exist** in this model; under
Markov exogenous variables, stationary equilibria also exist,
characterised by mapping from shock + current financial-wealth
distribution to prices/portfolios; numerical algorithm given.
Horizon: infinite, sequential + stationary Markov. Production: productive
assets as collateral/endowment trees, not a capital-accumulation
production function with factor prices r = f′(K)−δ. Differs: finite
agents (asset-pricing), default/collateral instead of exogenous a̲ with
full repayment; existence is bought by changing the contract space.
Ndiaye §1.1: default restores existence when debts large (Dubey–
Geanakoplos–Shubik 2005) — same lesson.

### 3.9 Becker (published Ramsey line)

Three published anchors, because "Becker" alone is ambiguous:
(i) Becker (1980), long-run steady state with heterogeneous households,
QJE — stationary Ramsey conjecture under borrowing constraint (cannot
borrow against future wages; only most patient owns capital in steady
state, others consume wage). (ii) Becker–Boyd–Foias (1991), *The
Existence of Ramsey Equilibrium*, Econometrica 59, 441–460 — **abstract
only**: perfect-foresight equilibrium under borrowing constraints,
one-sector production, infinitely lived heterogeneous agents, preferences
including recursive, tâtonnement proof, "norm of marginal impatience"
determines admissible technology (permanent growth vs maximum
sustainable stock). (iii) Becker–Bosi–Le Van–Seegmuller (2015), *On
existence and bubbles of Ramsey equilibrium with borrowing constraints*,
Economic Theory 58, 329–353 (open WP versions read): finite heterogeneous
households, heterogeneous discounting, endogenous labour, CRS production
F(K,L), borrowing constraints, discrete infinite horizon; Theorem 4
(WP numbering): under Assumptions 1–4 ∃ equilibrium in infinite-horizon
economy with endogenous labour and borrowing constraints, via
Gale–Mas-Colell fixed point on truncated bounded economies + limit
T → ∞; rational bubbles never occur in productive economy.
Model in two lines: deterministic one-sector growth, finite types
differing in patience, capital accumulation, households cannot borrow
against future wage income (extreme form a ≥ 0 in classical Ramsey;
limited/liberal borrowing relaxations are Borissov–Dubey 2015 and
Becker–Borissov–Dubey 2015, JME). Limit: no idiosyncratic risk, no
continuum distribution, heterogeneity is discount factors only; initial
capital K0 > 0 given, prices perfect-foresight sequences. Horizon:
infinite, dynamic (not only stationary) — genuinely a transition
existence theorem with production. Production: yes. Differs: borrowing
constraint is essentially no-borrowing-against-wages, not a̲ < 0 with
positive mass of constrained debtors rolling short-term debt; no
uninsurable income shocks, so no precautionary distribution, no
debt-service ceiling, no bond market in fixed supply. Closest in
*form* (production + infinite + dynamic existence) but furthest in
*mechanism* from Huggett borrowing.

---

## 4. Cross-reading: what the borrowing limit is doing in each

1. **Binding a̲ with positive mass** (Huggett/Aiyagari/Ndiaye/GL):
   creates precautionary saving, r < ρ stationary, and transition
   fragility. Existence stationary: yes (with specification caveats).
   Existence transition B=0: can fail (Ndiaye). Existence transition
   B>0 large: yes finite T, EIS<2 (Ndiaye). Infinite T: open with
   borrowing.
2. **No borrowing a ≥ 0** (Höfer, Aiyagari headline b=0, Ramsey):
   removes r_c, log floor Ĉ ≥ ρÂ + c* becomes available, infinite-horizon
   dynamic existence with production proved (Höfer, log only).
3. **Never-binding debt ceiling M / finitely effective constraints**
   (Magill–Quinzii, Levine–Zame, Hernández–Santos): existence bought by
   ensuring limit does not bind; says nothing about economies where it
   must bind for r < ρ.
4. **Collateral/default** (Kubler–Schmedders, Dubey et al.): existence
   bought by letting promises fail; debt overhang revalued by default.
5. **Gradual tightening / impatience types** (GL, EK): transition
   computed/analysed by assuming away stranded debt or distribution.

For an interest-free / ownership economy reading: none of these theorems
is about r = 0 as a *derived* equilibrium rate with borrowing and
production over infinite horizon. Huggett/Aiyagari r < ρ but generically
r ≠ 0 and sign depends on a̲/B; Höfer production r = f′(K)−δ_K can cross
zero only for specific K path, not imposed; Ndiaye band must contain
r∞ ∈ (0,ρ) and r̲ can be negative in examples but r∞ > 0 is assumed;
Magill–Quinzii/Levine–Zame prices are Arrow–Debreu-like node prices, no
single interest-free rate; Becker most-patient steady state has
r = ρ_min > 0 typically. A theorem with r ≡ 0, a̲ < 0, production,
infinite horizon, arbitrary initial distribution would be new relative
to everything above, not a corollary.

---

## 5. Missed-literature search: existence + borrowing + production + infinite

Searches run (web, 25 Dec 2026), verbatim queries:
1. "arXiv 2612.10055 Ndiaye borrowing"
2. "arXiv 2612.06193 Hofer borrowing"
3. "Bewley Huggett 1993 Aiyagari 1994 borrowing constraint equilibrium existence"
4. "Levine Zame 1996 Magill Quinzii 1994 Kubler Schmedders 2003 infinite horizon incomplete markets existence"
5. "Bewley 1986 stationary equilibrium model randomness borrowing limit theorem assumptions"
6. "Huggett 1993 risk-free rate heterogeneous agent incomplete insurance economies theorem borrowing limit stationary equilibrium"
7. "Aiyagari 1994 uninsured idiosyncratic risk aggregate saving theorem existence stationary equilibrium production borrowing constraint"
8. "Guerrieri Lorenzoni 2017 credit crises precautionary savings liquidity trap model borrowing limit assumptions"
9. "Eggertsson Krugman 2012 debt deleveraging liquidity trap model borrowing constraint two period assumptions"
10. "Levine Zame 1996 debt constraints equilibrium infinite horizon incomplete markets finitely effective theorem"
11. "Magill Quinzii 1994 infinite horizon incomplete markets Econometrica theorem debt constraints production"
12. "Kubler Schmedders 2003 stationary equilibria asset pricing incomplete markets collateral theorem borrowing"
13. "Becker equilibrium heterogeneous households borrowing production infinite horizon existence theorem published"
14. "\"Becker\" Bewley Aiyagari Huggett borrowing constraint equilibrium existence production"
15. "existence equilibrium borrowing constraints production infinite horizon heterogeneous agents theorem Acikgoz Cao Miao"
16. "dynamic equilibrium existence continuous time heterogeneous agent borrowing constraint production infinite horizon Achdou Ambrose"
17. "\"On existence and bubbles of Ramsey equilibrium with borrowing constraints\" published journal 2015"
18. "Becker Boyd Foias 1991 existence Ramsey equilibrium Econometrica borrowing constraint assumptions theorem"
19. "Cao 2020 recursive equilibrium Krusell Smith existence borrowing constraint production bounded utility"
20. "Hernandez Santos 1996 competitive equilibria infinite horizon incomplete markets existence debt"

Candidates found beyond the assigned list, with verdict on
borrowing + production + infinite + dynamic:

- **Açıkgöz (2018)**, JET 173, 18–55: stationary recursive equilibrium
  existence in Bewley production economies, unbounded utility, general
  discrete idiosyncratic process (lowest state some persistence);
  multiplicity example. Stationary only — does not cover transitions.
- **Miao (2006)**, JET 128, 274–298: continuum production economy,
  aggregate + idiosyncratic shocks, borrowing constraints, sequential
  competitive equilibrium existence + recursive characterisation
  (payoff-equivalent recursive equilibrium). Discrete time; utility/
  production assumptions standard-but-restrictive (boundedness-type
  conditions in this literature); short-sale/borrowing constraint form
  a ≥ bound, capital only asset. **Closest discrete analogue** to
  borrowing+production+infinite dynamic; not continuous time, not
  Huggett bond clearing, uniqueness not claimed.
- **Cao (2020)**, JET 186, 104978: Krusell–Smith continuum, aggregate +
  idiosyncratic shocks, production, incomplete markets; distributional
  sequential equilibrium existence finite/infinite horizon, generalised
  recursive equilibrium (correspondence), recursive with extended state
  (value function added); natural minimal-state recursive existence
  remains elusive, uniqueness would collapse generalised to standard.
  Same verdict as Miao, stronger state-space honesty.
- **Achdou–Han–Lasry–Lions–Moll (2022)**, ReStud 89, 45–86: continuous-
  time stationary existence (Prop. 4) and stationary uniqueness no-
  borrowing EIS≥1 (Prop. 5); transition PDE system posed, existence
  explicitly not off-the-shelf. Stationary only.
- **Ambrose (2021)**, AMO 83, 2051–2081: finite horizon, income diffusion,
  short-time existence/uniqueness for *relaxed* system, classical
  solutions, distributions bounded away from borrowing limit; original
  system can fail. Short horizon + relaxed + away-from-limit.
- **Hernández–Santos (1996)**, JET 71, 102–130: finite agents, sequential,
  budget-set specification, existence for regular class; six budget
  formulations equivalent under arbitrage-free prices + finite PV
  endowment. Exchange, never-binding spirit as §3.6–3.7.
- **Florenzano–Gourdel (1996)**: finite agents, one-period purely
  financial assets, equivalence of debt-constraint/node-price definitions
  + existence. Exchange only.
- **Duffie–Geanakoplos–Mas-Colell–McLennan (1994)** recursive exchange,
  explicit short-sale constraints that may bind, stationary Markov
  equilibrium; Kubler–Schmedders counterexamples show wealth distribution
  not sufficient state with finite agents. Exchange, finite agents.
- **Araujo–Páscoa–Torres-Martínez (2002)** collateral, **Geanakoplos–
  Zame (2002)** collateral/default two-period, **Dubey–Geanakoplos–
  Shubik (2005)** default/punishment GE: existence via default margins.
  Not full-repayment borrowing.
- **Alvarez–Jermann (2000)**, **Kehoe–Levine (1993)**: endogenous debt
  limits from limited commitment/default punishment. Limit is incentive
  constraint, not exogenous a̲; production versions exist but equilibrium
  concept differs.
- **Light (2020)** uniqueness Bewley–Aiyagari stationary; **Toda (2017)**
  multiple stationary Huggett equilibria; **Le Grand–Ragot** (2020 WP):
  stationary r−ρ proportional to average shadow price of credit
  constraint, stationary existence requires binding constraints positive
  mass; **Krebs (2004)**: no recursive equilibrium two-agent no-production
  if constraints non-binding. All stationary/characterisation.
- **Höfer (2025)**, arXiv:2510.26065: stationary continuous-time fiscal
  with/without productive capital — input to Höfer–Höfer Lemma 6.2.
  Stationary only.
- **Chen et al.** OLG short lifespans, **Weston–Žitković** finite-agent
  exponential utility finite horizon, **Acemoglu–Jensen** aggregative
  dynamic economies compactness/bounded utility, **Cheridito–Sagredo**
  production aggregate risk bounded utility, **Pröhl** recursive within
  policy class (all as cited in Höfer–Höfer intro): each relaxes a
  different dimension (finite life/horizon/agents, bounded utility,
  restricted policy class); none is CRRA + a̲<0 + production + infinite
  transition from arbitrary distribution.
- **Borissov–Dubey (2015)** limited borrowing Ramsey, **Becker–
  Borissov–Dubey (2015)** liberal borrowing Ramsey: production + infinite
  + dynamic existence with negative savings allowed against next wage;
  finite types, deterministic, no idiosyncratic risk. See §3.9.

**Search verdict.** Within these searches, no missed paper closes the
continuous-time (or discrete-time, general CRRA) gap: borrowing below
zero with binding constraint for positive mass + production/capital +
infinite-horizon time-dependent equilibrium from arbitrary initial
distribution + uniqueness. Miao/Cao close discrete-time existence
(sequential/generalised recursive) with production and borrowing
constraints under their assumptions; Höfer–Höfer close continuous-time
infinite production without borrowing, log only; Ndiaye closes
continuous-time borrowing transitions finite-horizon without production,
with non-existence at B=0 and large-B sufficient conditions. Any claim
beyond that union needs a new proof, with the debt-service ceiling
r_c = y1/|a̲| and the EIS=2 invariant-band boundary as the two named
obstructions, and P0-repricing / default / gradual-tightening /
never-binding-ceiling as the four known escape margins — each of which
changes the economic question.

## 6. Sources

- Ndiaye, arXiv:2612.10055v1, https://arxiv.org/abs/2612.10055 (PDF read whole incl. Apps. A–E).
- Höfer & Höfer, arXiv:2612.06193v1, https://arxiv.org/abs/2612.06193 (PDF read whole incl. App. A).
- Bewley (1986) open scan via benjaminmoll.com/bewley; Huggett (1993) open PDF via liuyanecon.com; Guerrieri–Lorenzoni (2017) open PDF via liuyanecon.com; Eggertsson–Krugman (2012) open PDF via liuyanecon.com.
- Aiyagari (1994), Levine–Zame (1996), Magill–Quinzii (1994), Kubler–Schmedders (2003), Becker–Boyd–Foias (1991): publisher/RePEc abstracts only, as marked; secondary descriptions from Martins-da-Rocha–Vailakis (2012), Florenzano–Gourdel, Braido (2013), Açıkgöz (2016 WP), Ndiaye/Höfer–Höfer introductions.
- Becker–Bosi–Le Van–Seegmuller, Economic Theory 58 (2015) 329–353, DOI 10.1007/s00199-014-0810-6; open WP versions via HAL/RePEc.
- Miao (2006), Cao (2020), Açıkgöz (2018), Hernández–Santos (1996) via publisher abstracts / open WPs found in searches listed in §5.
