/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI under the direction of Mark Gladden
-/
module

public import MenuModel
public import C196FiniteMenu

/-! The exact finite-menu equivalence in the standalone observation vocabulary. -/

@[expose] public section

namespace C196Round

open scoped ContDiff

/-- Three distinct reads on one total-strength line are exactly the condition
for distinguishing a fixed nonaligned angle from alignment for all independent
smooth profiles above one. -/
theorem alignment_in_fixed_finite_menu {n : ℕ} (x s : Fin n → ℝ)
    (hpairs : Function.Injective (fun i => (x i, s i))) {θ₀ θ : ℝ}
    (hθ₀ : Real.sin θ₀ = 0) (hθ : Real.sin θ ≠ 0) :
    hasThreeSameTotal x s ↔
      ∀ w₀ w₁ : (ℝ × ℝ × ℝ) → ℝ, ContDiff ℝ ∞ w₀ → ContDiff ℝ ∞ w₁ →
        (∀ y : UnitSphere, 1 < w₀ y.val ∧ 1 < w₁ y.val) →
        ∃ i, roundTranscript x s θ₀ w₀ i ≠ roundTranscript x s θ w₁ i :=
  VenMask.alignment_in_fixed_finite_menu x s hpairs hθ₀ hθ

end C196Round
