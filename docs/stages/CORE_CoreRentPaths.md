# What the rent of compute does to capital when new compute gets dear

Module: `CoreRentPaths.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

One owner saves. Compute earns a rent, and doesn't wear out. A unit of new compute costs `u`, and `u` grows. Then what the rent buys goes to nothing, and what
the owner pays does not. This file is about paths of numbers. It names no household and no vote. `CoreTwoAnswersForever` uses it.

## PROVED

- `two_seconds`, the main result: as `u` grows and the claims of others at the start go to zero, capital at the second date tends to one number where the
  first rent is paid out, and to another where it is spent on compute. The second number is strictly lower. Compute is short at both, since neither is below the
  capital at the start. No size is given for the gap.
- `Path.stays`: in the limit capital never falls below its start, if the owner wants to save there (`1 < β (α Y / K + d)` at the start). If it fell, what the owner eats
  would grow by a fixed part at every later date, and capital would fall for ever. But what the owner eats is bounded. The rent may be paid out in part where
  demand is just met. Where next capital is no more than that, compute earns no rent there, so nothing is added to what the owner has.
- `no_less`, `one_second`, `more_kept`: two paths with the same first rent have the same capital at the second date, and the one that is paid more has more. A gap in what is
  eaten feeds itself, as in `CoreOneWhenUnlike.one_path`.
- `limit_path`: the paths have a limit, date by date, and in it compute stays at its first level.

## Limits

- The limit is taken date by date. Nothing is said about all dates at once.
- `two_seconds` asks that such paths exist for every large `u`. `CoreTwoAnswersForever` gives them from the core.
- What claims return has to fall with capital (`Falls`).
