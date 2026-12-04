/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI under the direction of Mark Gladden
-/
module

public import RoundAreaBridge
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Smooth tests determine the pointwise sign of continuous functions on the round sphere. -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff

namespace VenMask

/-- Nonnegativity against all smooth nonnegative ambient tests implies pointwise
nonnegativity on the normalized Euclidean round sphere. -/
theorem nonneg_of_roundArea_smooth_tests {g : UnitSphere → ℝ} (hg : Continuous g)
    (hTests : ∀ χ : ℝ × ℝ × ℝ → ℝ,
      ContDiff ℝ ∞ χ → (∀ y : UnitSphere, 0 ≤ χ y.val) →
      0 ≤ ∫ y, χ y.val * g y ∂VenRateUpper.roundArea) :
    ∀ y, 0 ≤ g y := by
  intro x
  by_contra! hx
  have hOpen : IsOpen {y : UnitSphere | g y < 0} := isOpen_lt hg continuous_const
  obtain ⟨U, hU, hUpre⟩ := isOpen_induced_iff.mp hOpen
  have hPreimage : (fun y : UnitSphere ↦ y.val) ⁻¹' U = {y : UnitSphere | g y < 0} := hUpre
  have hxU : x.val ∈ U := (Set.ext_iff.mp hPreimage x).mpr hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU _ hxU
  let χ : ContDiffBump x.val :=
    { rIn := r / 2
      rOut := r
      rIn_pos := half_pos hr
      rIn_lt_rOut := half_lt_self hr }
  let f (y : UnitSphere) : ℝ := χ y.val * (-g y)
  have hf : Continuous f := (χ.continuous.comp continuous_subtype_val).mul hg.neg
  have hf₀ : 0 ≤ f := by
    intro y
    by_cases hy : y.val ∈ Metric.ball x.val r
    · have hyneg : g y < 0 := (Set.ext_iff.mp hPreimage y).mp (hball hy)
      exact mul_nonneg χ.nonneg (neg_nonneg.mpr hyneg.le)
    · have hχ : χ y.val = 0 := χ.zero_of_le_dist (not_lt.mp hy)
      simp [f, hχ]
  have hχx : χ x.val = 1 := χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le)
  have hfx : f x ≠ 0 := by simpa [f, hχx] using hx.ne
  let _ : CompactSpace UnitSphere := VenRateUpper.metricSphereHomeomorph.compactSpace
  have hCompact : HasCompactSupport f :=
    isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _)
  have hPositive : 0 < ∫ y, f y ∂VenRateUpper.roundArea :=
    hf.integral_pos_of_hasCompactSupport_nonneg_ne_zero hCompact hf₀ hfx
  have hNonneg := hTests χ χ.contDiff (fun _ ↦ χ.nonneg)
  change 0 < ∫ y, χ y.val * (-g y) ∂VenRateUpper.roundArea at hPositive
  simp only [mul_neg, integral_neg] at hPositive
  exact (neg_pos.mp hPositive).not_ge hNonneg

end VenMask
