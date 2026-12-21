# Stage 921: WageGrant (grants paid as wages from production)

Status: PROVED

File: [`formal/WageGrant.lean`](../../formal/WageGrant.lean) (7 audited declarations; imports Mathlib, `ProductionHolder`). This backfill edit was not compiled and no CI verdict for it is in evidence; qualified `#print axioms` lines are present for the audited declarations, but their audit output is not in evidence.

Stages 908 and 917 took each household's grant as given. Here the grant is the household's wage.
Output is `A K^α` with one unit of labour split equally among the `N` households. Capital earns its
marginal product and labour earns the rest, `w(K) = (1 - α) A K^α`.

* `euler_exhaust`: capital income plus wages is all of output, `mpk(K) K + w(K) = A K^α`.
* `wage_pos`: the wage is positive.
* `wage_stationary`: Stage 917 holds with each grant equal to the wage share `w(K*) / N`. The most
  patient household holds `K*`, and every other household's best plan is to live on its wage.
* `resources_clear`: in that state total consumption equals output. The holder consumes its
  capital income plus its wage, the others consume their wage, and nothing is left over.

So the grant is no longer a free parameter. It is paid out of production, and the stationary
state under no borrowing closes: prices, holdings, plans and resources all agree.

## Not claimed

Depreciation (Stage 922), unequal labour endowments, and the path to this
state from other starting wealth.

## Witness and NEGATIVE (already in file)

- Check-first: `witness_euler_exhaust` (applies `euler_exhaust` and `wage_pos` by name at `α = 1 / 2`, `A = 2`, `K = 1`) and `wage_pos_NEGATIVE` (drops the named hypothesis `hα1`, `α < 1`, at `α = 2`) were already present in the formal file, with qualified `#print axioms` lines; no formal edit was made in this round.
- Audited count corrected 5 → 7 to match the seven qualified `#print axioms` lines. No existing statement was changed or weakened.
- Label mismatch flagged: the formal header states no PROVED/PARTIAL label, while this note keeps PROVED; the label is not upgraded. Not compiled in this evidence; no CI verdict.
