# Matching round-area rates for C196

This project formalizes the matching rate in C196 v0.3, §5, p. 5, Eq. (34), and the smooth common-profile witness in Proposition 5, Eq. (31). The included [manuscript](paper/C196_v0.3.pdf) has SHA-256 `276d0387b0fa08e0153e925d96b61c4f330e787ac19c6d595edf79a5ff787260`.

The class gap uses normalized Euclidean round area, fixed positive strengths, and a fixed separation parameter `0 < d ≤ 1`. The broad class allows two independently chosen integrable profiles that are at least one almost everywhere and satisfy individual integral caps. The smooth subclass uses restrictions of smooth functions on the ambient space. The witness takes any fixed nonaligned angle and uses the same smooth profile for both hypotheses, with pointwise `2 ≤ w_M ≤ M`. Both estimates concern the maximum of the two absolute unnormalized layer discrepancies over the full read interval.

The earlier Rate entry checks the lower bound and its witnessing read. This configuration checks the two-sided rate on normalized round area and the explicit smooth upper witness. [Earlier Rate entry](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000020&version=1)

The frozen PDF describes the upper bound as analytic because its original Lean replay predates this proof. This package verifies the two endpoints named above. The formal upper proof uses a Cartesian construction on the round sphere. Appendix A’s particular chart derivation remains analytic. The [claim map](CLAIM_MAP.md) gives the declarations and exact boundaries.

## Reproduce

Use Lean 4.36.0 and the Mathlib revision in `lake-manifest.json`. Run `lake build Solution Audit` to compile the proof and check the model identities and printed axioms. Build `Challenge` separately or run `lake comparator --config comparator.json` with the stock sandbox and NanoDa available. The standalone Challenge has the two intended proof holes. The Solution imports the accepted proof and closes both statements in the same model.

## Credit and license

Mark Gladden authored the manuscript, directed the work, and is the responsible maintainer. AI produced the Lean proofs under his direction. The Lean code and the included manuscript PDF are distributed under Apache-2.0. See [LICENSE](../LICENSE) and [NOTICE](NOTICE).
