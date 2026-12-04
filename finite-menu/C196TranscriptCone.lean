/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

import Mathlib.Analysis.Convex.Cone.Dual
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Exact recovery from the polar of a finite transcript cone
-/

@[expose] public section

open Set

namespace C196

/-- If the continuous nonnegative polar of a finite-dimensional real convex cone is trivial,
then every vector belongs to the cone, even if closedness was not assumed. -/
theorem cone_eq_univ_of_trivial_polar {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (K : PointedCone ℝ E)
    (hpolar : ∀ f : StrongDual ℝ E, (∀ x ∈ K, 0 ≤ f x) → f = 0) :
    (K : Set E) = univ := by
  let C : ProperCone ℝ E := Submodule.closure K
  have hclosure : closure (K : Set E) = univ := by
    apply eq_univ_of_forall
    intro y
    change y ∈ C
    by_contra hy
    obtain ⟨f, hf, hyf⟩ := C.hyperplane_separation_point hy
    have hz := hpolar f fun x hx => hf x (subset_closure hx)
    simp [hz] at hyf
  have hspan : affineSpan ℝ (K : Set E) = ⊤ := by
    apply top_unique
    intro x _
    apply closure_minimal (subset_affineSpan ℝ _) (AffineSubspace.isClosed_of_finiteDimensional _)
    rw [hclosure]
    exact mem_univ x
  have hint := K.convex.interior_nonempty_iff_affineSpan_eq_top.mpr hspan
  apply eq_univ_of_forall
  intro x
  apply interior_subset (s := (K : Set E))
  rw [← K.convex.interior_closure_eq_interior_of_nonempty_interior hint, hclosure, interior_univ]
  exact mem_univ x

/-- A finite transcript correction cone with a trivial coefficient polar attains every
transcript exactly. -/
theorem transcript_cone_eq_univ {ι : Type*} [Fintype ι] (K : PointedCone ℝ (ι → ℝ))
    (hpolar : ∀ a : ι → ℝ, (∀ x ∈ K, 0 ≤ ∑ i, a i * x i) → a = 0) :
    (K : Set (ι → ℝ)) = univ := by
  classical
  apply cone_eq_univ_of_trivial_polar K
  intro f hf
  let a : ι → ℝ := fun i => f (Pi.single i 1)
  have hrepr (x : ι → ℝ) : f x = ∑ i, a i * x i := by
    have hx : (∑ i, x i • Pi.single i (1 : ℝ)) = x := by
      ext j
      simp [Pi.single_apply]
    calc
      f x = f (∑ i, x i • Pi.single i (1 : ℝ)) := congrArg f hx.symm
      _ = ∑ i, a i * x i := by simp [a, map_sum, smul_eq_mul, mul_comm]
  have ha := hpolar a fun x hx => hrepr x ▸ hf x hx
  ext x
  simp [hrepr, ha]

end C196
