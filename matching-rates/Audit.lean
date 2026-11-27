module

import Solution

-- The standalone model uses the same sphere, area, observation and class infimum.
example : C196Round.UnitSphere = VenMask.UnitSphere := rfl
example : C196Round.fromMetricSphere = VenRateUpper.fromMetricSphere := rfl
example : C196Round.roundAreaUnnormalized = VenRateUpper.roundAreaUnnormalized := rfl
example : C196Round.roundArea = VenRateUpper.roundArea := rfl
example : C196Round.firstEnergy = VenMask.firstEnergy := rfl
example : C196Round.secondEnergy = VenMask.secondEnergy := rfl
example : C196Round.layer = VenRate.layer := rfl
example : C196Round.dataDistance = VenRateUpper.dataDistance := rfl
example : C196Round.RoundAdmissible = VenRateUpper.RoundAdmissible := rfl
example : C196Round.AmbientSmooth = VenRateUpper.AmbientSmooth := rfl
example : C196Round.roundClassDistances = VenRateUpper.roundClassDistances := rfl
example : C196Round.roundClassGap = VenRateUpper.roundClassGap := rfl

#print axioms C196Round.coordinate_on_sphere
#print axioms C196Round.roundArea
#print axioms C196Round.matching_round_class_rates
#print axioms C196Round.smooth_round_common_profile_error
#print axioms VenRateUpper.matching_round_class_rate_for_subclass
