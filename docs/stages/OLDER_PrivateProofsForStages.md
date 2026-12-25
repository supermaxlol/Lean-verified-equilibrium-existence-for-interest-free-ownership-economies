# Private proofs for any finite statement, and for many proofs at once

Module: `PrivateProofsForStages.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

`PrivateProofNoAssumption` proves one kind of statement: a sealed number is above a
threshold. Stages 1898, 1899, 1904, 1905, 1912, 1921 to 1928, 1944 and 1952 to 1960 need others:
parts of a credential, eligibility, a run of a model, ownership, a payment. All of them are
yes-or-no conditions on finitely many bits. This file covers them all with the same rounds,
and adds what Stage 1895 leaves open about many proofs at once.

## Results

- `any_statement` (**PROVED**): seal `k` bits, one seal for each. For every condition `φ` that
  some bits meet, there is a three-move round for "the sealed bits meet `φ`", with an honest
  prover for everybody who has such bits. So `sound_n` and `private_any` hold for it: a false
  statement passes `n` questions with chance at most `1 / 2 ^ n`, and a checker sees nothing
  it could not make itself.
- `seal_hides` (**PROVED**): a seal of one number looks exactly like a seal of any other, when
  the map has everything in its range. This holds for weights, inputs and outputs too.
- `many_at_once` (**PROVED**): `m` proofs of `n` questions each, run in any order. The cheat may
  let each message depend on every question of every other proof. The chance that some false
  statement passes is at most `m / 2 ^ n`.

## NEGATIVE

- `one_question_NEGATIVE`: the same question used for two false statements. The bound for two
  proofs with own questions fails: a cheat passes both with chance one half, not one quarter.
  So `many_at_once` bounds the sum and no product may be used.

## Limits

- `any_statement` lists all bits that meet the condition, so its length grows like `2 ^ k`. It
  shows that a proof exists, and it is not a short one. Short proofs need an assumption, and
  so do proofs in one message.
- Privacy of many proofs run at once against a dishonest checker is not proved. `private_any`
  is for one round.
- That the seals hold true figures is about the world, and stays open.

## Older gaps this bears on

Some are settled here and some only in part. `docs/OLDER_GAPS.csv` says which, row by row.

- 1895: many proofs at once, against a cheat who sees all questions.
- 1896 to 1900, 1904, 1905, 1912, 1925, 1927, 1928, 1944, 1952 to 1960: a concrete private proof for their statements, long and in three moves.
- 1921, 1923: hiding of weights and inputs.

The older statements and their labels are unchanged. This result stands beside them.
