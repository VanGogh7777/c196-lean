/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.VenNullClockRate.Lower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An observable control, rather than just a statement about error envelopes. -/
@[expose] public section
noncomputable section
namespace VenRate
open MeasureTheory VenMask

/-- At some actual control at least one of the zero and b-layer discrepancies
strictly exceeds the lower rate (after enlarging its constant). -/
theorem lower_masking_witness (μ : Measure UnitSphere) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {d a b : ℝ} (hd : 0<d) (hd1 : d≤1) (ha : 0<a) (hb : 0<b) :
    ∃ C M₀ : ℝ, 0<C ∧ 1<M₀ ∧
    ∀ {M θ : ℝ} {w₀ w₁ : UnitSphere → ℝ},
      M₀ ≤ M → d ≤ 1-Real.cos θ^2 → Integrable w₀ μ → Integrable w₁ μ →
      (∀ᵐ y ∂μ, 1 ≤ w₀ y) → (∀ᵐ y ∂μ, 1 ≤ w₁ y) →
      (∫ y, w₀ y ∂μ) ≤ M → (∫ y, w₁ y ∂μ) ≤ M →
      ∃ x ∈ Set.Icc (0:ℝ) a,
        let r := Real.exp (-C * Real.log M * Real.log (Real.log M))
        r < |layer μ w₁ (secondEnergy θ) 0 x - layer μ w₀ firstEnergy 0 x| ∨
        r < |layer μ w₁ (secondEnergy θ) b x - layer μ w₀ firstEnergy b x| := by
  obtain ⟨C,M₀,hC,h₀,H⟩ := lower_masking_rate μ hd hd1 ha hb
  refine ⟨C+1,max M₀ (Real.exp 2),by linarith, h₀.trans_le (le_max_left _ _),?_⟩
  intro M θ w₀ w₁ hM hθ i₀ i₁ f₀ f₁ m₀ m₁
  have mlarge := (le_max_right M₀ _).trans hM
  have mpos := (Real.exp_pos 2).trans_le mlarge
  have lpos : 1 < Real.log M := by linarith [(Real.le_log_iff_exp_le mpos).mpr mlarge]
  have llpos := Real.log_pos lpos
  have drop := mul_pos (show 0<Real.log M by linarith) llpos
  let ε := Real.exp (-(C+1) * Real.log M * Real.log (Real.log M))
  by_contra hn
  have hc : DataClose μ w₀ w₁ θ b a ε := by
    intro x hx
    have nz : ¬ (ε < |layer μ w₁ (secondEnergy θ) 0 x - layer μ w₀ firstEnergy 0 x| ∨
      ε < |layer μ w₁ (secondEnergy θ) b x - layer μ w₀ firstEnergy b x|) :=
      fun v ↦ hn ⟨x,hx,v⟩
    exact ⟨le_of_not_gt fun v ↦ nz (Or.inl v),le_of_not_gt fun v ↦ nz (Or.inr v)⟩
  have low := H ((le_max_left _ _).trans hM) hθ i₀ i₁ f₀ f₁ m₀ m₁ hc
  have small : ε < Real.exp (-C*Real.log M*Real.log (Real.log M)) := by
    apply Real.exp_lt_exp.mpr; linarith only [drop]
  exact (not_lt_of_ge low) small
end VenRate
end
