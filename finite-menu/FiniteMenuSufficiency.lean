/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import RoundAreaBridge
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Equal-total calibrated reads separate alignment by strict convexity of the weighted
round-area integral. This applies to independent continuous positive profiles, hence
to the independently chosen smooth profiles of Proposition 6. -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open VenRateUpper (roundArea metricSphereHomeomorph)

namespace VenMask

/-- One weighted round-area read of the finite calibrated menu. -/
abbrev roundMenuRead {n : ℕ} (x s : Fin n → ℝ) (θ : ℝ) (w : UnitSphere → ℝ)
    (i : Fin n) : ℝ :=
  ∫ q, w q * sphereKernel x s θ i q ∂roundArea

private theorem firstEnergy_continuous : Continuous firstEnergy := by
  change Continuous (fun q : {p : ℝ × ℝ × ℝ // _} ↦ (1 - q.val.1 ^ 2) ^ 2)
  fun_prop

private theorem secondEnergy_continuous (θ : ℝ) : Continuous (secondEnergy θ) := by
  change Continuous (fun q : {p : ℝ × ℝ × ℝ // _} ↦
    (1 - (Real.cos θ * q.val.1 + Real.sin θ * q.val.2.1) ^ 2) ^ 2)
  fun_prop

private theorem secondEnergy_eq_firstEnergy {θ : ℝ} (hθ : Real.sin θ = 0)
    (q : UnitSphere) : secondEnergy θ q = firstEnergy q := by
  have hcos : Real.cos θ ^ 2 = 1 := by simpa [hθ] using Real.sin_sq_add_cos_sq θ
  unfold secondEnergy firstEnergy energy
  rw [hθ, zero_mul, add_zero, mul_pow, hcos, one_mul]

/-- The integrated read along a line of constant total is strictly convex at each
nonaligned angle for every continuous strictly positive sphere profile. -/
theorem strictConvexOn_same_total_read (r θ : ℝ) (w : UnitSphere → ℝ)
    (hw : Continuous w) (hwpos : ∀ q, 0 < w q) (hθ : Real.sin θ ≠ 0) :
    StrictConvexOn ℝ univ (fun s : ℝ ↦
      ∫ q, w q * Real.exp ((r - s) * firstEnergy q + s * secondEnergy θ q) ∂roundArea) := by
  let : CompactSpace UnitSphere := metricSphereHomeomorph.compactSpace
  let E (s : ℝ) (q : UnitSphere) := (r - s) * firstEnergy q + s * secondEnergy θ q
  let K (s : ℝ) (q : UnitSphere) := w q * Real.exp (E s q)
  have hE (s : ℝ) : Continuous (E s) :=
    (continuous_const.mul firstEnergy_continuous).add
      (continuous_const.mul (secondEnergy_continuous θ))
  have hK (s : ℝ) : Integrable (K s) roundArea :=
    (hw.mul (Real.continuous_exp.comp (hE s))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine ⟨convex_univ, ?_⟩
  intro u _ v _ huv a b ha hb hab
  have haff (q : UnitSphere) : E (a • u + b • v) q = a • E u q + b • E v q := by
    simp only [E, smul_eq_mul]
    linear_combination (-r * firstEnergy q) * hab
  let d (q : UnitSphere) :=
    w q * (a * Real.exp (E u q) + b * Real.exp (E v q) - Real.exp (E (a • u + b • v) q))
  have hd : Continuous d := by
    exact hw.mul (((continuous_const.mul (Real.continuous_exp.comp (hE u))).add
      (continuous_const.mul (Real.continuous_exp.comp (hE v)))).sub
      (Real.continuous_exp.comp (hE (a • u + b • v))))
  have hdnonneg : 0 ≤ d := by
    intro q
    have hle := convexOn_exp.2 (mem_univ (E u q)) (mem_univ (E v q)) ha.le hb.le hab
    rw [← haff q] at hle
    exact mul_nonneg (hwpos q).le (sub_nonneg.mpr (by simpa only [smul_eq_mul] using hle))
  let p : UnitSphere := ⟨(1, 0, 0), by norm_num⟩
  have hpF : firstEnergy p = 0 := by norm_num [firstEnergy, energy, p]
  have hpSin : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  have hpG : 0 < secondEnergy θ p := by
    have hpos : 0 < (Real.sin θ ^ 2) ^ 2 := by positivity
    simpa [secondEnergy, energy, p, hpSin] using hpos
  have hne : E u p ≠ E v p := by
    intro h
    simp only [E, hpF, mul_zero, zero_add] at h
    exact huv (mul_right_cancel₀ hpG.ne' h)
  have hstrict := strictConvexOn_exp.2 (mem_univ (E u p)) (mem_univ (E v p)) hne ha hb hab
  rw [← haff p] at hstrict
  have hdpos : 0 < d p :=
    mul_pos (hwpos p) (sub_pos.mpr (by simpa only [smul_eq_mul] using hstrict))
  have hgap := integral_pos_of_integrable_nonneg_ne_zero (μ := roundArea) hd
    (hd.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hdnonneg hdpos.ne'
  have hInt : (∫ q, d q ∂roundArea) =
      (a * ∫ q, K u q ∂roundArea) + (b * ∫ q, K v q ∂roundArea) -
        ∫ q, K (a • u + b • v) q ∂roundArea := by
    calc
      _ = ∫ q, (a * K u q + b * K v q - K (a • u + b • v) q) ∂roundArea := by
        apply integral_congr_ae
        filter_upwards with q
        dsimp only [d, K]
        ring
      _ = _ := by
        have hA : Integrable (fun q ↦ a * K u q) roundArea := (hK u).const_mul a
        have hB : Integrable (fun q ↦ b * K v q) roundArea := (hK v).const_mul b
        have hAB : Integrable (fun q ↦ a * K u q + b * K v q) roundArea := hA.add hB
        rw [integral_sub hAB (hK (a • u + b • v)), integral_add hA hB,
          integral_const_mul, integral_const_mul]
  rw [hInt, sub_pos] at hgap
  exact hgap

private theorem no_three_same_value {f : ℝ → ℝ} (hf : StrictConvexOn ℝ univ f)
    {u v t : ℝ} (huv : u ≠ v) (hut : u ≠ t) (hvt : v ≠ t)
    (hfv : f v = f u) (hft : f t = f u) : False := by
  have ordered {a b c : ℝ} (hab : a < b) (hbc : b < c)
      (hba : f b = f a) (hca : f c = f a) : False := by
    have hb : b ∈ openSegment ℝ a c := by
      rw [openSegment_eq_Ioo (hab.trans hbc)]
      exact ⟨hab, hbc⟩
    have h := hf.lt_on_openSegment (mem_univ a) (mem_univ c) (hab.trans hbc).ne hb
    simp only [hba, hca, max_self, lt_self_iff_false] at h
  rcases lt_or_gt_of_ne huv with huv | hvu
  · rcases lt_or_gt_of_ne hvt with hvt | htv
    · exact ordered huv hvt hfv hft
    · rcases lt_or_gt_of_ne hut with hut | htu'
      · exact ordered hut htv hft hfv
      · exact ordered htu' huv hft.symm (hfv.trans hft.symm)
  · rcases lt_or_gt_of_ne hut with hut | htu'
    · exact ordered hvu hut hfv.symm (hft.trans hfv.symm)
    · rcases lt_or_gt_of_ne hvt with hvt | htv
      · exact ordered hvt htu' (hft.trans hfv.symm) hfv.symm
      · exact ordered htv hvu (hfv.trans hft.symm) hft.symm

/-- The sufficient direction of Proposition 6 with independent profiles. Three
distinct positions on one total line force a mismatch between aligned and nonaligned
round-area transcripts. Continuity and the pointwise printed floor suffice. -/
theorem three_same_total_separate {n : ℕ} (x s : Fin n → ℝ) {θ₀ θ : ℝ}
    (hθ₀ : Real.sin θ₀ = 0) (hθ : Real.sin θ ≠ 0)
    (hxs : Function.Injective (fun i ↦ (x i, s i)))
    (w₀ w : UnitSphere → ℝ) (hw : Continuous w) (hwpos : ∀ q, 1 < w q)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hji : x j + s j = x i + s i) (hki : x k + s k = x i + s i) :
    ∃ m, roundMenuRead x s θ₀ w₀ m ≠ roundMenuRead x s θ w m := by
  let r := x i + s i
  let f (u : ℝ) := ∫ q, w q * Real.exp ((r - u) * firstEnergy q +
    u * secondEnergy θ q) ∂roundArea
  have hf : StrictConvexOn ℝ univ f :=
    strictConvexOn_same_total_read r θ w hw (fun q ↦ zero_lt_one.trans (hwpos q)) hθ
  have separate {a b : Fin n} (hab : a ≠ b) (htotal : x a + s a = x b + s b) :
      s a ≠ s b := by
    intro hs
    apply hab
    exact hxs (Prod.ext (by linarith [htotal, hs]) hs)
  have href (a : Fin n) (htotal : x a + s a = r) :
      roundMenuRead x s θ₀ w₀ a = ∫ q, w₀ q * Real.exp (r * firstEnergy q) ∂roundArea := by
    apply integral_congr_ae
    filter_upwards with q
    simp only [sphereKernel, secondEnergy_eq_firstEnergy hθ₀ q, ← add_mul, htotal]
  have halt (a : Fin n) (htotal : x a + s a = r) :
      roundMenuRead x s θ w a = f (s a) := by
    have hx : x a = r - s a := by linarith
    simp only [f, roundMenuRead, sphereKernel, ← hx]
  by_contra! heq
  have he (a : Fin n) (htotal : x a + s a = r) :
      f (s a) = ∫ q, w₀ q * Real.exp (r * firstEnergy q) ∂roundArea :=
    (halt a htotal).symm.trans ((heq a).symm.trans (href a htotal))
  exact no_three_same_value hf (separate hij hji.symm) (separate hik hki.symm)
    (separate hjk (hji.trans hki.symm)) ((he j hji).trans (he i rfl).symm)
    ((he k hki).trans (he i rfl).symm)

end VenMask
