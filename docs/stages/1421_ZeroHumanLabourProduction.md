# Stage 1421 — ZeroHumanLabourProduction

# Zero human labour production (Stage 1421)

Roadmap 1417--1466, Milestone 21 (1417--1421), Stage 1421, the
milestone capstone: establish conditions under which positive
production is possible with zero human labour. This is the first of
the branch's three questions -- production -- and it is answered
separately from distribution and coordination, exactly as the
roadmap requires. Positive output at zero labour gives nobody a
claim on that output by itself.

The restricted layer is a bottleneck technology. Autonomous and
conventional capital together, resources and energy each cap output,
and human labour adds output at a supplied marginal rate without
being essential:
`Y = A * min (Kai + Kh) (min (R / r) (E / e)) + b * L`.
The exact positivity condition at `L = 0` and the boundaries are derived. Monotonicity is proved only in labour and energy. Labour is inessential by the choice of technology. The contrast technology is
Stage 1167's Cobb--Douglas form, in which labour carries a positive
exponent and is therefore essential: there, zero labour is zero
output. Zero-labour production is thus a property of a technology,
not a consequence of automation in the abstract, and both directions
are proved.

**Results.**

* `output_zero_labour_pos_iff`: at `L = 0`, with positive
  productivity and positive input coefficients, output is positive
  exactly when total capital, resources and energy are all positive.
  Human labour appears nowhere in the condition.
* `output_mono_labour`, `output_mono_energy`: output is monotone in
  labour and in energy; labour helps without being essential.
* `labour_not_essential`: at stated positive capital, resources and
  energy, output at `L = 0` is strictly positive.
* `zero_energy_zero_labour_no_output` (NEGATIVE): with no energy and
  no labour, output is zero however much capital is installed.
  Capital does not substitute for the energy it runs on in this
  technology.
* `zero_capital_zero_labour_no_output` (NEGATIVE): with no capital
  of either kind and no labour, output is zero however much energy
  and resources are available.
* `cobbDouglas_zero_labour_no_output` (NEGATIVE, technology
  dependence): in the Stage 1167 technology with a positive labour
  exponent, zero labour gives zero output at any capital and
  compute. The capstone conclusion is conditional on the technology
  having a non-essential-labour form.
* `witness_nonvacuous`: stated numbers at which zero-labour output
  is `6`, and adding labour raises it.

**Built on.** Stage 1167 (`ComputeAugmentedProduction.Y`,
`output_pos`, `no_compute_no_output` -- the essential-input
Cobb--Douglas technology used as the contrast). Stage 1417 in prose:
`Kai` is the effective autonomous stock aggregated there. Stage 1418
in prose: residual oversight is the reason `L = 0` is a limiting
regime to characterise, not a forecast.

**Supplied vs derived.**

| Supplied | Derived |
| --- | --- |
| autonomous and conventional capital | output at every input vector |
| resources, energy, human labour | exact positivity condition at `L = 0` |
| input coefficients `r`, `e`, productivity `A` | monotonicity in labour and energy |
| marginal labour rate `b`, bottleneck form | essentiality boundaries for energy and capital |

**Status: PROVED for the production question, PARTIAL for the
branch.** Positive production at zero human labour is established
under the stated technology and input conditions, with the
technology-dependence boundary proved alongside. Who receives the
output, whether claims on it sustain household income, and whether
the capital stock reproduces itself are Milestones 22--25, not this
stage.

**Not claimed.** That any real technology has this form, that
labour will reach zero, or that positive zero-labour output implies
any household can buy anything.
