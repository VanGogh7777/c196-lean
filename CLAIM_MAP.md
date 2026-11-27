# C196 v0.3 exact accepted statements

| Printed result | Configuration | Lean declaration | Formal scope |
| --- | --- | --- | --- |
| Theorem 1, p. 2, Eq. (6) | Rate | `VenRate.lower_masking_rate` | Fixed full-support finite measure, two independently chosen integrable floored and mass-capped profiles, same control calibration, and angle separation. |
| Corollary 2, p. 2, Eq. (7) | Rate | `VenRate.lower_masking_witness` | For each allowed pair, one actual read in the interval strictly exceeds the stated bound in at least one layer. |
| Lemma 3, p. 2, Eq. (8) | Rate | `VenRate.finite_layer_separation` | Exact finite-grid premises and the continuum `DataClose` envelope. The finite-sample-only interpretation has separate analytic scope. |
| Theorem 4, p. 4, Eqs. (24)–(28) | Split | `VenSplit.split_certificate` | Explicit margin and alignment equivalence with a supplied axis-projection moment law, a common pointwise-floored profile, and all three calibrated readings integrable. Deterministic 4ε and 8ε thresholds. |
| Theorem 4, p. 4, Eq. (27) | Split | `VenSplit.split_integral` | The weighted exponential-square integral on the same three-reading integrability domain. The wrapper exposes the accepted private proof. |
| Theorem 4, p. 4, Eq. (28) | Split | `VenSplit.reading_error` | The contrast changes by at most 4ε under the three individual absolute error bounds. |
| Proposition 7, p. 6, Eq. (35) | Mask | `VenMask.sphere_local_masking` | Fixed finite full-support measure, distinct finite controls, nonaligned reference and constant reference profile greater than one. Nearby angles admit a profile of the printed exponential form, strictly above one, that matches every chosen read. |

The canonical case also contains `VenSplit.projectionLaw_of_uniform`, a conditional support lemma outside this package. The identification of normalized round area with the supplied projection law, strength and unequal-error allowances, aligned-boundary finite-menu classification, positive spherical lift, upper matching construction, and characteristic spacetime realization have separate analytic or external scope.
