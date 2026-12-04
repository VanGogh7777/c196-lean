/- SPDX-License-Identifier: Apache-2.0 -/
module

public import C196MenuCone
public import C196DiagonalPatch
public import C196TranscriptCone
public import GroupedExponents
public import VenMaskSmoothSign
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The exact finite-menu converse for the two independent smooth profiles. -/

@[expose] public section
noncomputable section

namespace VenMask
open Set Filter MeasureTheory VenRateUpper
open scoped Topology ContDiff

/-- A fixed list contains three distinct positions at one total strength. -/
def hasThreeSameTotal {n : ℕ} (x s : Fin n → ℝ) : Prop :=
  ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    x i + s i = x j + s j ∧ x i + s i = x k + s k

theorem roundCorrectionCone_polar_zero {n : ℕ} (x s a : Fin n → ℝ)
    (hpairs : Function.Injective (fun i => (x i, s i)))
    (hThree : ¬ hasThreeSameTotal x s) (θ₀ θ : ℝ)
    (hθ₀ : Real.sin θ₀ = 0) (hθ : Real.sin θ ≠ 0)
    (ha : ∀ z ∈ roundCorrectionCone x s θ₀ θ, 0 ≤ ∑ i, a i * z i) :
    a = 0 := by
  let P (T U : ℝ) : ℝ := ∑ i, a i * Real.exp (x i * T + s i * U)
  have hAlt : ∀ y : UnitSphere, 0 ≤ P (firstEnergy y) (secondEnergy θ y) :=
    nonneg_of_roundArea_smooth_tests (continuous_polarKernel x s a θ) fun χ hχ hpos =>
      polar_alternative_tests x s a θ₀ θ ha χ ⟨hχ, hpos⟩
  have hAligned : ∀ y : UnitSphere, P (firstEnergy y) (firstEnergy y) ≤ 0 := by
    have h := nonneg_of_roundArea_smooth_tests (continuous_polarKernel x s a θ₀).neg
      fun χ hχ hpos => polar_aligned_tests x s a θ₀ θ ha χ ⟨hχ, hpos⟩
    intro y
    simpa only [Pi.neg_apply, sphereKernel, secondEnergy_eq_of_sin_zero hθ₀, neg_nonneg, P] using h y
  let image := range (fun y : UnitSphere => (firstEnergy y, secondEnergy θ y))
  have hOnRange (z : ℝ × ℝ) (hz : z ∈ image) : 0 ≤ P z.1 z.2 := by
    obtain ⟨y, rfl⟩ := hz
    exact hAlt y
  obtain ⟨d, _, _, hd⟩ := diagonal_image_nhds θ hθ
  have hdInside : (d, d) ∈ interior image := mem_interior_iff_mem_nhds.mpr hd
  have hDiag : Continuous (fun t : ℝ => (t, t)) := continuous_id.prodMk continuous_id
  have hNear : {t : ℝ | (t, t) ∈ interior image} ∈ 𝓝 d :=
    hDiag.continuousAt.eventually (isOpen_interior.mem_nhds hdInside)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hNear
  have hOnInterval (t : ℝ) (ht : t ∈ Ioo (d - ε) (d + ε)) :
      (t, t) ∈ interior image := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
  have hzero (t : ℝ) (ht : t ∈ Ioo (d - ε) (d + ε)) : P t t = 0 := by
    obtain ⟨y, he⟩ := interior_subset (hOnInterval t ht)
    have hf : firstEnergy y = t := congrArg Prod.fst he
    have hLow := hOnRange (t, t) (interior_subset (hOnInterval t ht))
    exact le_antisymm (by rw [← hf]; exact hAligned y) hLow
  have hfirst (t : ℝ) (ht : t ∈ Ioo (d - ε) (d + ε)) :
      deriv (P t) t = 0 := by
    have hNearImage : image ∈ 𝓝 ((t, t) : ℝ × ℝ) :=
      mem_interior_iff_mem_nhds.mp (hOnInterval t ht)
    have hLine : Continuous (fun u : ℝ => (t, u)) := continuous_const.prodMk continuous_id
    have hNearLine : ∀ᶠ u in 𝓝 t, (t, u) ∈ image :=
      hLine.continuousAt.eventually hNearImage
    have hMin : IsLocalMin (P t) t := by
      filter_upwards [hNearLine] with u hu
      rw [hzero t ht]
      exact hOnRange (t, u) hu
    have hDeriv := polar_exp_sum_hasDerivAt_u x s a t t
    rw [hDeriv.deriv]
    exact hMin.hasDerivAt_eq_zero hDeriv
  funext i
  exact polar_exponential_coefficients_eq_zero x s a hpairs
    (fun i j k hij hik hjk h₁ h₂ => hThree ⟨i, j, k, hij, hik, hjk, h₁, h₂⟩)
    (show d - ε < d + ε by linarith only [hε]) hzero hfirst i

/-- With no triple at one total, each fixed nonaligned angle has exactly the
same finite transcript as an aligned angle under other smooth positive weights. -/
theorem smooth_round_finite_menu_match {n : ℕ} (x s : Fin n → ℝ)
    (hpairs : Function.Injective (fun i => (x i, s i)))
    (hThree : ¬ hasThreeSameTotal x s) (θ₀ θ : ℝ)
    (hθ₀ : Real.sin θ₀ = 0) (hθ : Real.sin θ ≠ 0) :
    ∃ w₀ w₁ : MenuAmbient → ℝ, ContDiff ℝ ∞ w₀ ∧ ContDiff ℝ ∞ w₁ ∧
      (∀ y : UnitSphere, 1 < w₀ y.val ∧ 1 < w₁ y.val) ∧
      roundTranscript x s θ₀ w₀ = roundTranscript x s θ w₁ := by
  have hCone := C196.transcript_cone_eq_univ (roundCorrectionCone x s θ₀ θ)
    (fun a ha => roundCorrectionCone_polar_zero x s a hpairs hThree θ₀ θ hθ₀ hθ ha)
  let base : MenuAmbient → ℝ := fun _ => 2
  have hbase : ContDiff ℝ ∞ base := contDiff_const
  let target := roundTranscript x s θ₀ base - roundTranscript x s θ base
  have ht : target ∈ roundCorrectionCone x s θ₀ θ := by
    change target ∈ (roundCorrectionCone x s θ₀ θ : Set (Fin n → ℝ))
    rw [hCone]
    exact mem_univ _
  obtain ⟨u, v, hu, hv, he⟩ := ht
  refine ⟨base + v, base + u, hbase.add hv.1, hbase.add hu.1, ?_, ?_⟩
  · intro y
    exact ⟨by change 1 < 2 + v y.val; linarith only [hv.2 y],
      by change 1 < 2 + u y.val; linarith only [hu.2 y]⟩
  · rw [roundTranscript_add x s θ₀ base v hbase.continuous hv.1.continuous,
      roundTranscript_add x s θ base u hbase.continuous hu.1.continuous]
    funext i
    have hEq := congrFun he i
    change roundTranscript x s θ₀ base i - roundTranscript x s θ base i =
      roundTranscript x s θ u i - roundTranscript x s θ₀ v i at hEq
    change roundTranscript x s θ₀ base i + roundTranscript x s θ₀ v i =
      roundTranscript x s θ base i + roundTranscript x s θ u i
    linarith only [hEq]

end VenMask
end
