module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! The normalized round-area scalar observation model of C196 v0.3, §5. -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped BigOperators ContDiff ENNReal

namespace C196Round

/-- Cartesian unit sphere with the standard Mathlib subtype instances. -/
abbrev UnitSphere := {q : ℝ × ℝ × ℝ // q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 = 1}

abbrev RoundAmbient := EuclideanSpace ℝ (Fin 3)
abbrev MetricUnitSphere := Metric.sphere (0 : RoundAmbient) 1

theorem coordinate_on_sphere (q : MetricUnitSphere) :
    (q.val 0) ^ 2 + (q.val 1) ^ 2 + (q.val 2) ^ 2 = 1 :=
  (Fin.sum_univ_three (fun i : Fin 3 => (q.val i) ^ 2)).symm.trans
    ((EuclideanSpace.real_norm_sq_eq q.val).symm.trans
      ((congrArg (fun r : ℝ => r ^ 2) (mem_sphere_zero_iff_norm.mp q.property)).trans (one_pow 2)))

def fromMetricSphere (q : MetricUnitSphere) : UnitSphere :=
  ⟨(q.val 0, q.val 1, q.val 2), coordinate_on_sphere q⟩

/-- Euclidean round area transported to Cartesian coordinates. -/
def roundAreaUnnormalized : Measure UnitSphere :=
  Measure.map fromMetricSphere ((volume : Measure RoundAmbient).toSphere)

/-- The round-area probability measure of the manuscript. -/
def roundArea : Measure UnitSphere :=
  (roundAreaUnnormalized univ)⁻¹ • roundAreaUnnormalized

def energy (u : ℝ) : ℝ := (1 - u ^ 2) ^ 2

def firstEnergy (y : UnitSphere) : ℝ := energy y.val.1

def secondEnergy (θ : ℝ) (y : UnitSphere) : ℝ :=
  energy (Real.cos θ * y.val.1 + Real.sin θ * y.val.2.1)

def tilt (w G : UnitSphere → ℝ) (s : ℝ) (y : UnitSphere) : ℝ :=
  w y * Real.exp (s * G y)

def layer (μ : Measure UnitSphere) (w G : UnitSphere → ℝ) (s x : ℝ) : ℝ :=
  ∫ y, tilt w G s y * Real.exp (x * firstEnergy y) ∂μ

def layerDiscrepancy (μ : Measure UnitSphere) (w₀ w₁ : UnitSphere → ℝ)
    (θ s x : ℝ) : ℝ :=
  |layer μ w₁ (secondEnergy θ) s x - layer μ w₀ firstEnergy s x|

def layerSup (μ : Measure UnitSphere) (w₀ w₁ : UnitSphere → ℝ)
    (θ s a : ℝ) : ℝ :=
  sSup (layerDiscrepancy μ w₀ w₁ θ s '' Icc 0 a)

/-- Maximum of the two absolute suprema over the full interval of reads. -/
def dataDistance (μ : Measure UnitSphere) (w₀ w₁ : UnitSphere → ℝ) (θ b a : ℝ) : ℝ :=
  max (layerSup μ w₀ w₁ θ 0 a) (layerSup μ w₀ w₁ θ b a)

/-- An integrable profile with almost-everywhere floor and its own integral cap. -/
def RoundAdmissible (M : ℝ) (w : UnitSphere → ℝ) : Prop :=
  Integrable w roundArea ∧ (∀ᵐ y ∂roundArea, 1 ≤ w y) ∧ (∫ y, w y ∂roundArea) ≤ M

/-- A profile represented by the restriction of a smooth ambient function. -/
def AmbientSmooth (w : UnitSphere → ℝ) : Prop :=
  ∃ W : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ W ∧ ∀ y, w y = W y.val

def roundClassDistances (a b d M : ℝ) (Q : (UnitSphere → ℝ) → Prop) : Set ℝ :=
  {r | ∃ (θ : ℝ) (w₀ w₁ : UnitSphere → ℝ), d ≤ 1 - Real.cos θ ^ 2 ∧
    RoundAdmissible M w₀ ∧ RoundAdmissible M w₁ ∧ Q w₀ ∧ Q w₁ ∧
    r = dataDistance roundArea w₀ w₁ θ b a}

/-- The class gap in Eq. (33) with two separately chosen admissible profiles. -/
def roundClassGap (a b d M : ℝ) (Q : (UnitSphere → ℝ) → Prop) : ℝ :=
  sInf (roundClassDistances a b d M Q)

/-- Equation (34) on normalized round area for the broad and ambient-smooth classes. -/
theorem matching_round_class_rates {a b d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hd1 : d ≤ 1) :
    ∃ C c M₀ : ℝ, 0 < C ∧ 0 < c ∧ 1 < M₀ ∧ ∀ M ≥ M₀,
      let lower := Real.exp (-C * Real.log M * Real.log (Real.log M))
      let upper := Real.exp (-c * Real.log M * Real.log (Real.log M))
      lower ≤ roundClassGap a b d M (fun _ => True) ∧
      roundClassGap a b d M (fun _ => True) ≤ upper ∧
      lower ≤ roundClassGap a b d M AmbientSmooth ∧
      roundClassGap a b d M AmbientSmooth ≤ upper := by
  sorry

/-- Proposition 5, Eq. (31), with one smooth profile for both hypotheses. -/
theorem smooth_round_common_profile_error {a b θ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hθ : 0 < 1 - Real.cos θ ^ 2) :
    ∃ c M₁ : ℝ, 0 < c ∧ 1 < M₁ ∧ ∀ M ≥ M₁,
      ∃ W : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ W ∧
        (∀ y : UnitSphere, 2 ≤ W y.val ∧ W y.val ≤ M) ∧
        dataDistance roundArea (fun y => W y.val) (fun y => W y.val) θ b a ≤
          Real.exp (-c * Real.log M * Real.log (Real.log M)) := by
  sorry

end C196Round
