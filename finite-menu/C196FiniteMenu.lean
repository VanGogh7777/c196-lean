/- SPDX-License-Identifier: Apache-2.0 -/
module

public import C196FiniteMenuConverse
public import FiniteMenuSufficiency

/-! Proposition 6 of the normalized round-area finite-menu model. -/

@[expose] public section

namespace VenMask

open scoped ContDiff

/-- Three distinct reads on one total-strength line are exactly the condition
for distinguishing a fixed nonaligned angle from alignment for all independent
smooth profiles above one. -/
theorem alignment_in_fixed_finite_menu {n : ℕ} (x s : Fin n → ℝ)
    (hpairs : Function.Injective (fun i => (x i, s i))) {θ₀ θ : ℝ}
    (hθ₀ : Real.sin θ₀ = 0) (hθ : Real.sin θ ≠ 0) :
    hasThreeSameTotal x s ↔
      ∀ w₀ w₁ : MenuAmbient → ℝ, ContDiff ℝ ∞ w₀ → ContDiff ℝ ∞ w₁ →
        (∀ y : UnitSphere, 1 < w₀ y.val ∧ 1 < w₁ y.val) →
        ∃ i, roundTranscript x s θ₀ w₀ i ≠ roundTranscript x s θ w₁ i := by
  constructor
  · rintro ⟨i, j, k, hij, hik, hjk, hji, hki⟩ w₀ w₁ _ hw₁ hpos
    exact three_same_total_separate x s hθ₀ hθ hpairs
      (fun y => w₀ y.val) (fun y => w₁ y.val)
      (hw₁.continuous.comp continuous_subtype_val) (fun y => (hpos y).2)
      hij hik hjk hji.symm hki.symm
  · intro hSep
    by_contra hThree
    obtain ⟨w₀, w₁, hw₀, hw₁, hpos, heq⟩ :=
      smooth_round_finite_menu_match x s hpairs hThree θ₀ θ hθ₀ hθ
    obtain ⟨i, hi⟩ := hSep w₀ w₁ hw₀ hw₁ hpos
    exact hi (congrFun heq i)

end VenMask
