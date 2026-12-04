/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI under the direction of Mark Gladden
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! The normalized round-area finite observation model of C196 v0.3, §6. -/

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

/-- One scalar exponential reading with an ambient-smooth nuisance profile. -/
def roundTranscript {n : ℕ} (x s : Fin n → ℝ) (θ : ℝ) (w : (ℝ × ℝ × ℝ) → ℝ) :
    Fin n → ℝ :=
  fun i => ∫ y, w y.val * Real.exp (x i * firstEnergy y + s i * secondEnergy θ y) ∂roundArea

/-- Three distinct positions carry the same total calibrated strength. -/
def hasThreeSameTotal {n : ℕ} (x s : Fin n → ℝ) : Prop :=
  ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    x i + s i = x j + s j ∧ x i + s i = x k + s k

end C196Round
