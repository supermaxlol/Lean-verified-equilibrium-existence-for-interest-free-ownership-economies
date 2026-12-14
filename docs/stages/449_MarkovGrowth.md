# Stage 449: serially correlated (Markov) shocks in the growing run

Status: PROVED

File: [`formal/MarkovGrowth.lean`](../../formal/MarkovGrowth.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 6 clean audits).

## Setup
- Shocks follow a Markov chain on a finite set of states.
- `P s s'` is the probability of moving from state `s` to state `s'`; each row sums to 1.
- `mprob P T s p` is the probability of path `p` over the next `T` dates, given the current state `s`.

## Results
- `mprob_total`: the path probabilities sum to 1.
- `sum_weighted`: for any per-state factor `g`, the expected value of `Π_t g(p_t)` equals a backward recursion `V`:
  - `V_0 = 1`;
  - `V_{T+1}(s) = Σ_{s'} P(s,s') · g(s') · V_T(s')`.
- `markov_expected_units`: on the stage-443 run, expected units at date `T` are `V_T(s) · N_0`, taking `g = 1 + rate`.
- `iid_reduces`: when every row of `P` is the same law, the formula is `(1 + r̄)^T`, which is stage 445's i.i.d. result.
- `persistence_raises_growth`: correlation changes the answer.
  - Two states with rates 1 and 1/2, each with long-run probability 1/2.
  - Over two dates, i.i.d. shocks give expected growth 49/16.
  - Persistent shocks (stay with probability 3/4, starting from the long-run law) give 99/32, which is larger.

The 445 bound on expected share concentration holds path by path, so it holds under any probability law, including Markov.

## Open
- Expected household welfare.
