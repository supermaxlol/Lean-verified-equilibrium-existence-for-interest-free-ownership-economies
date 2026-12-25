# A rule that reads output can leave no equilibrium

Module: `CoreSharpRule.lean`. Label: **NEGATIVE**, by an exact example. Author: Shehzad Ahmed.

Three dates and one household that takes prices as given. It works, owns all claims and starts with little capital. New claims can be
issued at the second date exactly when output there is at least a standard. The household knows the rule.

## Result

- `sharp_rule_NEGATIVE`: at the standard 10.4 there is no equilibrium.
  - With financing held open there is an equilibrium, and in every one output at the second date is below 10.4. The rule would shut it.
  - With financing held shut there is an equilibrium, and in every one output is at least 10.4. The rule would open it.
  - Output exactly at the standard counts as open, and is covered.

Why: whoever expects to be shut out tomorrow saves more today.

"Every" is meant. The two bounds (`open_low`, `shut_high`) come from the first-order conditions that hold in any equilibrium. So the proof does
not need the equilibrium to be unique.

## Limits

- Capital starts far below a steady state, so it grows fast. How near to a steady state such an example can be is **OPEN**.
- Three dates. The same with no last date is **OPEN**.
- The gate is open or shut. A gate that opens in part, or by chance, may have an equilibrium. **OPEN**.
- With a low enough standard the problem goes away (`CoreBackingRule.low_standard`).
