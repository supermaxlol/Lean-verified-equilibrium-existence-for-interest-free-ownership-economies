# A concrete private proof that needs no assumption

Module: `PrivateProofNoAssumption.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

Stages 1889 to 1896 define what a private proof should do, and say that no
concrete one is given there. Their toy systems are either not private or not
sound. This file gives one, in three moves and with no unproved assumption.

A person has put a number in a sealed form: `C = q • h + f r`, where `f` is an
additive map of finite groups, `h` a public element and `r` a random seal. They
prove that the number in it is at least a threshold, and show nothing else.

## Results

- `at_most_one` (**PROVED**): if the statement is false, then of all runs of `n`
  questions at most one is accepted, whatever the prover does, with unlimited
  computing power and seeing earlier questions. So the chance is at most
  `1 / 2 ^ n` (`sound_n`).
- `two_runs_tell` (**PROVED**): whoever could pass two different runs has shown
  the statement true.
- `private_any` (**PROVED**): for any checker, honest or not, what it sees in a
  round has exactly the law of what it can make by itself with one guess. The
  guess is right with chance one half (`guess_half`).
- `range_true`, `rangeP`, `rangeHonest` (**PROVED**): all of this for the statement
  "the sealed number is the threshold plus a number below `2 ^ k`".
- `seal_opens_twice` (**PROVED**): two openings of one seal to different numbers
  solve a named equation in the group. So sealing is as firm as that equation is
  hard. That it is hard is an assumption, and is not proved here.

## NEGATIVE

- `hide_not_bind_NEGATIVE`: no scheme hides perfectly and binds at the same time.
  The gap named at Stage 1890 can't be closed without an assumption.
- `known_question_NEGATIVE`: a prover who knows the question beforehand passes for
  a false statement.
- `interface_trivial_NEGATIVE`: the relation of Stage 1891 lets the prover choose
  the evidence. A statement is valid there exactly when the checker has access. So
  an empty proof is complete, sound and private in the sense of Stages 1892 to
  1894, and those three together do not say that the evidence exists.

## Limits

- The proof is a conversation. Making it one message needs an assumption about a
  hash function.
- Nothing says that the sealed number is true of the world, or who sealed it.
- Groups in which the equation is hard are not given. Privacy and soundness do
  not need one. Only the firmness of the seal does.

## Older gaps this bears on

Some are settled here and some only in part. `docs/OLDER_GAPS.csv` says which, row by row.

- 1889 to 1894 and the stages that rest on them: a real proof system in place of an interface, with completeness, soundness and privacy proved.
- A finding on the interface itself: under the definitions of Stage 1891 a statement is valid exactly when the checker has access, so an empty proof passes all three tests.

The older statements and their labels are unchanged. This result stands beside them.
