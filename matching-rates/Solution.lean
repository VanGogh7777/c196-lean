module

public import JointModel
public import VenRateUpperRoundRates

/-! The accepted round-area endpoints in the standalone vocabulary. -/

@[expose] public section

open scoped ContDiff

namespace C196Round

/-- Equation (34) on normalized round area for the broad and ambient-smooth classes. -/
theorem matching_round_class_rates {a b d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hd1 : d ≤ 1) :
    ∃ C c M₀ : ℝ, 0 < C ∧ 0 < c ∧ 1 < M₀ ∧ ∀ M ≥ M₀,
      let lower := Real.exp (-C * Real.log M * Real.log (Real.log M))
      let upper := Real.exp (-c * Real.log M * Real.log (Real.log M))
      lower ≤ roundClassGap a b d M (fun _ => True) ∧
      roundClassGap a b d M (fun _ => True) ≤ upper ∧
      lower ≤ roundClassGap a b d M AmbientSmooth ∧
      roundClassGap a b d M AmbientSmooth ≤ upper :=
  VenRateUpper.matching_round_class_rates ha hb hd hd1

/-- Proposition 5, Eq. (31), with one smooth profile for both hypotheses. -/
theorem smooth_round_common_profile_error {a b θ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hθ : 0 < 1 - Real.cos θ ^ 2) :
    ∃ c M₁ : ℝ, 0 < c ∧ 1 < M₁ ∧ ∀ M ≥ M₁,
      ∃ W : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ W ∧
        (∀ y : UnitSphere, 2 ≤ W y.val ∧ W y.val ≤ M) ∧
        dataDistance roundArea (fun y => W y.val) (fun y => W y.val) θ b a ≤
          Real.exp (-c * Real.log M * Real.log (Real.log M)) :=
  VenRateUpper.smooth_round_common_profile_error ha hb hθ

end C196Round
