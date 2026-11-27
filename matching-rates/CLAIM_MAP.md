# C196 v0.3 claim map

| Manuscript locator | Compared declaration | Accepted declaration |
| --- | --- | --- |
| §5, p. 5, Eq. (34) with gap Eq. (33) | `C196Round.matching_round_class_rates` | `VenRateUpper.matching_round_class_rates` |
| §5, p. 5, Proposition 5, Eq. (31) | `C196Round.smooth_round_common_profile_error` | `VenRateUpper.smooth_round_common_profile_error` |

The separation scale in Eq. (34) is fixed with `0 < d ≤ 1`. The paired bounds apply to the broad class and the ambient-smooth subclass with the same rate constants and sufficiently large budget. The accepted supporting declaration `VenRateUpper.matching_round_class_rate_for_subclass` applies to any intervening class containing the ambient-smooth restrictions. This includes the intrinsic smooth class by the smooth restriction inclusion.

The upper witness in Eq. (31) assumes fixed positive strengths and a fixed nonaligned angle. Its single smooth profile has a pointwise floor of two and a pointwise upper bound of the budget. The underlying round area is normalized to a probability measure. `Audit.lean` checks definitional equality of the stand-alone and accepted definitions, including round area, the two layers, their distance, and the class infimum. Both Solution declarations use the accepted proof directly.

Appendix A's specified analytic chart calculation, simultaneous limits in the separation scale, leading-constant sharpness, and physical interpretation are outside this configuration.
