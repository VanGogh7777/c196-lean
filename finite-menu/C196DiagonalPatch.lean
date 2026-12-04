/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI under the direction of Mark Gladden
-/
module

public import LeanPool.VenNullClock.VenMask.SphereModel
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Diagonal interior points for the two-energy image of the coordinate sphere. -/

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace VenMask

private def reverseEnergy (a : ℝ) : ℝ := Real.sqrt (1 - Real.sqrt a)

private theorem energy_reverse {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    energy (reverseEnergy a) = a := by
  have hsq := Real.sq_sqrt (sub_nonneg.mpr (Real.sqrt_le_one.mpr ha.2.le))
  unfold energy reverseEnergy
  rw [hsq]
  simpa using Real.sq_sqrt ha.1.le

/-- For nonparallel axes, the two-energy image is a neighborhood of a diagonal point
whose energy is strictly between zero and one. -/
theorem diagonal_image_nhds (θ : ℝ) (hs : Real.sin θ ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      Set.range (fun y ↦ (firstEnergy y, secondEnergy θ y)) ∈ 𝓝 (t, t) := by
  let X := fun p : ℝ × ℝ ↦ reverseEnergy p.1
  let Y := fun p : ℝ × ℝ ↦ (reverseEnergy p.2 - Real.cos θ * X p) / Real.sin θ
  let D := fun p : ℝ × ℝ ↦ (X p) ^ 2 + (Y p) ^ 2
  have hc : Continuous D := by
    unfold D Y X reverseEnergy
    fun_prop
  have h1 : D (1, 1) = 0 := by simp [D, X, Y, reverseEnergy]
  have dio : ∀ᶠ p in 𝓝 ((1, 1) : ℝ × ℝ), D p < 1 :=
    hc.continuousAt.eventually_lt continuousAt_const (by simp [h1])
  have diag : Tendsto (fun t : ℝ ↦ (t, t)) (𝓝 1) (𝓝 (1, 1)) :=
    (continuous_id.prodMk continuous_id).continuousAt
  have far : ∀ᶠ t in 𝓝[Set.Iio (1 : ℝ)] 1, D (t, t) < 1 :=
    (diag.eventually dio).filter_mono nhdsWithin_le_nhds
  have pos : ∀ᶠ t in 𝓝[Set.Iio (1 : ℝ)] 1, 0 < t :=
    (lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  have lo : ∀ᶠ t in 𝓝[Set.Iio (1 : ℝ)] 1, t < 1 := self_mem_nhdsWithin
  obtain ⟨t, ht0, ht1, htD⟩ := (pos.and (lo.and far)).exists
  refine ⟨t, ht0, ht1, ?_⟩
  have h0 : Set.Ioo (0 : ℝ) 1 ∈ 𝓝 t := Ioo_mem_nhds ht0 ht1
  have hfst := (continuous_fst.continuousAt (x := (t, t))).tendsto.eventually h0
  have hsnd := (continuous_snd.continuousAt (x := (t, t))).tendsto.eventually h0
  have hd := (hc.continuousAt (x := (t, t))).eventually_lt continuousAt_const htD
  filter_upwards [hfst, hsnd, hd] with p hf hg hdis
  let y : UnitSphere := ⟨(X p, Y p, Real.sqrt (1 - D p)), by
    change (X p) ^ 2 + (Y p) ^ 2 + (Real.sqrt (1 - D p)) ^ 2 = 1
    rw [Real.sq_sqrt (sub_nonneg.mpr hdis.le)]
    dsimp [D]
    ring⟩
  refine ⟨y, Prod.ext ?_ ?_⟩
  · exact energy_reverse hf
  · change energy (Real.cos θ * X p + Real.sin θ * Y p) = p.2
    have heq : Real.cos θ * X p + Real.sin θ * Y p = reverseEnergy p.2 := by
      unfold Y
      rw [mul_comm (Real.sin θ), div_mul_cancel₀ _ hs, add_sub_cancel]
    rw [heq]
    exact energy_reverse hg

end VenMask
