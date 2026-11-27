# C196 v0.3 null-clock scan results

[Read the manuscript](https://raw.githubusercontent.com/VanGogh7777/c196-lean/4f45e33dc5376b362e13601adee77a0a76358387/paper/C196_v0.3.pdf) · [Claim map](CLAIM_MAP.md)

The three comparisons use separate parts of the manuscript's classical scalar
observation model. Each row names the exact result and the main scope condition.

| Comparator | Manuscript results |
| --- | --- |
| [Rate](comparator.json) | Theorem 1 and Corollary 2 give the lower masking rate and a witnessing read on the interval. Lemma 3 gives the finite-layer estimate under a continuum error envelope. See p. 2, Eqs. (6)–(8). |
| [Split](comparator-split.json) | Theorem 4 gives a calibrated three-read certificate, the square identity, and the deterministic error bound under a supplied projection-moment law and one common floored profile. See p. 4, Eqs. (24)–(28). |
| [Mask](comparator-mask.json) | Proposition 7 gives exact local matching of a fixed finite menu near a nonaligned reference, with distinct controls and the stated full-support measure. See p. 6, Eq. (35). |

The [metadata](formalization.yaml) records the manuscript and related literature,
including each reference's role. Mark Gladden directed the work and maintains
this release. AI produced the Lean proofs.

The proof library and manuscript PDF are distributed under [Apache-2.0](LICENSE).
The project uses Lean 4.36.0 and the exact Mathlib revision in the lockfile.

```sh
lake build AuditNative AuditRate AuditSplit AuditMask
lake comparator --config comparator.json
lake comparator --config comparator-split.json
lake comparator --config comparator-mask.json
```
