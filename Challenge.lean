module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! Coordinate-fixed pair of axes in the physical round generator sphere:
first axis (1,0,0), second (cos θ,sin θ,0). The measure may be the normalized
area law. The conclusion concerns scalar exponential reads, not a PDE. -/
@[expose] public section
noncomputable section
open MeasureTheory
open scoped Topology
namespace VenMask
def UnitSphere := {q : ℝ × ℝ × ℝ // q.1^2 + q.2.1^2 + q.2.2^2 = 1}
deriving instance TopologicalSpace, MeasurableSpace for UnitSphere

def energy (u : ℝ) : ℝ := (1-u^2)^2

def firstEnergy (y : UnitSphere) : ℝ := energy y.val.1

def secondEnergy (θ : ℝ) (y : UnitSphere) : ℝ :=
  energy (Real.cos θ * y.val.1 + Real.sin θ * y.val.2.1)
end VenMask

namespace VenRate
open MeasureTheory VenMask

def tilt (w G : UnitSphere → ℝ) (b : ℝ) (y : UnitSphere) :=
  w y * Real.exp (b*G y)

def layer (μ : Measure UnitSphere) (w G : UnitSphere → ℝ) (b x : ℝ) :=
  ∫ y, tilt w G b y * Real.exp (x*firstEnergy y) ∂μ

def DataClose (μ : Measure UnitSphere) (w₀ w₁ : UnitSphere → ℝ) (θ b a ε : ℝ) : Prop :=
  ∀ x ∈ Set.Icc (0:ℝ) a,
    |layer μ w₁ (secondEnergy θ) 0 x - layer μ w₀ firstEnergy 0 x| ≤ ε ∧
    |layer μ w₁ (secondEnergy θ) b x - layer μ w₀ firstEnergy b x| ≤ ε

theorem lower_masking_rate (μ : Measure UnitSphere) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {d a b : ℝ} (hd : 0<d) (hd1 : d≤1) (ha : 0<a) (hb : 0<b) :
    ∃ C M₀ : ℝ, 0<C ∧ 1<M₀ ∧
    ∀ {M θ ε : ℝ} {w₀ w₁ : UnitSphere → ℝ},
      M₀ ≤ M → d ≤ 1-Real.cos θ^2 → Integrable w₀ μ → Integrable w₁ μ →
      (∀ᵐ y ∂μ, 1 ≤ w₀ y) → (∀ᵐ y ∂μ, 1 ≤ w₁ y) →
      (∫ y, w₀ y ∂μ) ≤ M → (∫ y, w₁ y ∂μ) ≤ M →
      DataClose μ w₀ w₁ θ b a ε →
      Real.exp (-C*Real.log M*Real.log (Real.log M)) ≤ ε := by
  sorry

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
  sorry

theorem finite_layer_separation (μ : Measure UnitSphere) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {d b : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hb : 0 < b) :
    ∃ c K T R J : ℝ, 0<c ∧ 0<K ∧ 0<R ∧ R<T ∧ T<1 ∧ 0<J ∧
    ∀ {θ a M ε h : ℝ} {w₀ w₁ : UnitSphere → ℝ} (k : ℕ),
      d ≤ 1-Real.cos θ^2 → 0<h → h≤1 → (k:ℝ)*h ≤ a →
      Integrable w₀ μ → Integrable w₁ μ →
      (∀ᵐ y ∂μ, 1 ≤ w₀ y) → (∀ᵐ y ∂μ, 1 ≤ w₁ y) →
      (∫ y, w₀ y ∂μ) ≤ M → (∫ y, w₁ y ∂μ) ≤ M →
      DataClose μ w₀ w₁ θ b a ε →
      c*T^k ≤ K*M*R^k + J*(1+1/h)^k*ε := by
  sorry

end VenRate
end
