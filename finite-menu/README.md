# Exact alignment classification for finite null-clock scan menus

This project formalizes Proposition 6 of C196 v0.3 on normalized round area.
For a fixed aligned angle and any fixed nonaligned angle, all independently
chosen smooth profiles strictly above one give distinct finite transcripts
exactly when three distinct read positions share their total strength.
Without such a triple, smooth profiles on the two models can give identical
transcripts. There is no mass ceiling in this result.

`Challenge.lean` states the scalar model and the equivalence.
`Solution.lean` gives the matching theorem. `CLAIM_MAP.md` records its
manuscript correspondence. The pin is Lean 4.36.0 with Mathlib as recorded
in `lake-manifest.json`. Run `lake build Solution` and
`lake comparator --config comparator.json` from this directory. The
solution uses the standard Lean axioms `propext`, `Classical.choice`
and `Quot.sound`.

The Lean code and included C196 v0.3 manuscript are Apache-2.0. Mark Gladden
is the author and responsible maintainer. See `LICENSE` and `NOTICE`.
