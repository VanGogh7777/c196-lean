/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RoundAreaBridge
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite spherical transcripts and the cone of independent smooth corrections. -/

@[expose] public section
noncomputable section

namespace VenMask
open MeasureTheory Finset VenRateUpper
open scoped ContDiff

abbrev MenuAmbient := ℝ × ℝ × ℝ

def smoothNonnegative (f : MenuAmbient → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ y : UnitSphere, 0 ≤ f y.val

def roundTranscript {n : ℕ} (x s : Fin n → ℝ) (θ : ℝ) (w : MenuAmbient → ℝ) :
    Fin n → ℝ :=
  fun i => ∫ y, w y.val * sphereKernel x s θ i y ∂roundArea

theorem secondEnergy_eq_of_sin_zero {θ : ℝ} (hθ : Real.sin θ = 0) (y : UnitSphere) :
    secondEnergy θ y = firstEnergy y := by
  have hc : Real.cos θ ^ 2 = 1 := by
    simpa only [hθ, zero_pow (by decide : 2 ≠ 0), zero_add] using Real.sin_sq_add_cos_sq θ
  unfold secondEnergy firstEnergy energy
  rw [hθ, zero_mul, add_zero, mul_pow, hc, one_mul]

private theorem continuous_sphereKernel {n : ℕ} (x s : Fin n → ℝ)
    (θ : ℝ) (i : Fin n) : Continuous (sphereKernel x s θ i) := by
  unfold sphereKernel firstEnergy secondEnergy energy
  fun_prop

private theorem integrable_sphere_continuous {f : UnitSphere → ℝ} (h : Continuous f) :
    Integrable f roundArea := by
  let : CompactSpace UnitSphere := metricSphereHomeomorph.compactSpace
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private theorem integrable_weightedKernel {n : ℕ} (x s : Fin n → ℝ)
    (θ : ℝ) (w : MenuAmbient → ℝ) (hw : Continuous w) (i : Fin n) :
    Integrable (fun y => w y.val * sphereKernel x s θ i y) roundArea :=
  integrable_sphere_continuous ((hw.comp continuous_subtype_val).mul
    (continuous_sphereKernel x s θ i))

theorem roundTranscript_add {n : ℕ} (x s : Fin n → ℝ) (θ : ℝ)
    (u v : MenuAmbient → ℝ) (hu : Continuous u) (hv : Continuous v) :
    roundTranscript x s θ (u + v) = roundTranscript x s θ u + roundTranscript x s θ v := by
  funext i
  simp only [roundTranscript, Pi.add_apply, add_mul]
  exact integral_add (integrable_weightedKernel x s θ u hu i)
    (integrable_weightedKernel x s θ v hv i)

private theorem roundTranscript_smul {n : ℕ} (x s : Fin n → ℝ) (θ r : ℝ)
    (u : MenuAmbient → ℝ) :
    roundTranscript x s θ (r • u) = r • roundTranscript x s θ u := by
  funext i
  simp only [roundTranscript, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

private theorem roundTranscript_zero {n : ℕ} (x s : Fin n → ℝ) (θ : ℝ) :
    roundTranscript x s θ 0 = 0 := by
  funext i
  simp [roundTranscript]

/-- Differences of independent nonnegative smooth additions to the two profiles. -/
def roundCorrectionCone {n : ℕ} (x s : Fin n → ℝ) (θ₀ θ : ℝ) :
    PointedCone ℝ (Fin n → ℝ) :=
  let cone : ConvexCone ℝ (Fin n → ℝ) :=
    { carrier := {z | ∃ u v, smoothNonnegative u ∧ smoothNonnegative v ∧
          z = roundTranscript x s θ u - roundTranscript x s θ₀ v}
      smul_mem' := by
        rintro r hr _ ⟨u, v, hu, hv, rfl⟩
        refine ⟨r • u, r • v, ⟨contDiff_const.mul hu.1, ?_⟩,
          ⟨contDiff_const.mul hv.1, ?_⟩, ?_⟩
        · intro y
          exact mul_nonneg hr.le (hu.2 y)
        · intro y
          exact mul_nonneg hr.le (hv.2 y)
        · rw [roundTranscript_smul, roundTranscript_smul, smul_sub]
      add_mem' := by
        rintro - ⟨u, v, hu, hv, rfl⟩ - ⟨u', v', hu', hv', rfl⟩
        refine ⟨u + u', v + v', ⟨hu.1.add hu'.1, ?_⟩, ⟨hv.1.add hv'.1, ?_⟩, ?_⟩
        · intro y
          exact add_nonneg (hu.2 y) (hu'.2 y)
        · intro y
          exact add_nonneg (hv.2 y) (hv'.2 y)
        · rw [roundTranscript_add x s θ u u' hu.1.continuous hu'.1.continuous,
            roundTranscript_add x s θ₀ v v' hv.1.continuous hv'.1.continuous]
          abel }
  cone.toPointedCone (by
    refine ⟨0, 0, ⟨contDiff_const, fun _ => le_rfl⟩,
      ⟨contDiff_const, fun _ => le_rfl⟩, ?_⟩
    rw [roundTranscript_zero, roundTranscript_zero, sub_self])

theorem continuous_polarKernel {n : ℕ} (x s a : Fin n → ℝ) (θ : ℝ) :
    Continuous (fun y => ∑ i, a i * sphereKernel x s θ i y) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_sphereKernel x s θ i)

theorem polar_sum_transcript {n : ℕ} (x s a : Fin n → ℝ) (θ : ℝ)
    (u : MenuAmbient → ℝ) (hu : Continuous u) :
    (∑ i, a i * roundTranscript x s θ u i) =
      ∫ y, u y.val * (∑ i, a i * sphereKernel x s θ i y) ∂roundArea := by
  simp_rw [mul_sum]
  rw [integral_finsetSum _]
  · apply Finset.sum_congr rfl
    intro i _
    unfold roundTranscript
    rw [← integral_const_mul]
    congr 1
    funext y
    ring
  · intro i _
    exact integrable_sphere_continuous ((hu.comp continuous_subtype_val).mul
      (continuous_const.mul (continuous_sphereKernel x s θ i)))

theorem polar_alternative_tests {n : ℕ} (x s a : Fin n → ℝ) (θ₀ θ : ℝ)
    (ha : ∀ z ∈ roundCorrectionCone x s θ₀ θ, 0 ≤ ∑ i, a i * z i)
    (u : MenuAmbient → ℝ) (hu : smoothNonnegative u) :
    0 ≤ ∫ y, u y.val * (∑ i, a i * sphereKernel x s θ i y) ∂roundArea := by
  have hz : roundTranscript x s θ u ∈ roundCorrectionCone x s θ₀ θ := by
    refine ⟨u, 0, hu, ⟨contDiff_const, fun _ => le_rfl⟩, ?_⟩
    rw [roundTranscript_zero, sub_zero]
  rw [← polar_sum_transcript x s a θ u hu.1.continuous]
  exact ha _ hz

theorem polar_aligned_tests {n : ℕ} (x s a : Fin n → ℝ) (θ₀ θ : ℝ)
    (ha : ∀ z ∈ roundCorrectionCone x s θ₀ θ, 0 ≤ ∑ i, a i * z i)
    (u : MenuAmbient → ℝ) (hu : smoothNonnegative u) :
    0 ≤ ∫ y, u y.val * (-(∑ i, a i * sphereKernel x s θ₀ i y)) ∂roundArea := by
  have hz : -roundTranscript x s θ₀ u ∈ roundCorrectionCone x s θ₀ θ := by
    refine ⟨0, u, ⟨contDiff_const, fun _ => le_rfl⟩, hu, ?_⟩
    rw [roundTranscript_zero, zero_sub]
  have h := ha _ hz
  simp only [Pi.neg_apply, mul_neg, sum_neg_distrib] at h
  simp only [mul_neg, integral_neg]
  rw [← polar_sum_transcript x s a θ₀ u hu.1.continuous]
  exact h

end VenMask
end
