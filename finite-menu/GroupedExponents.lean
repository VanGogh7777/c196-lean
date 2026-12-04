/-
Copyright (c) 2026 AbPh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Recover the coefficients of a finite polar menu from its value and its
transverse first-order coefficient along a diagonal interval. -/

@[expose] public section

noncomputable section

namespace VenMask

private theorem exp_sum_coefficients {n : ℕ} (r w : Fin n → ℝ) (hr : Function.Injective r)
    {a b : ℝ} (hab : a < b)
    (hzero : ∀ t ∈ Set.Ioo a b, ∑ i, w i * Real.exp (r i * t) = 0) :
    ∀ i, w i = 0 := by
  let d := (b - a) / ((n : ℝ) + 1)
  let c := a + d
  have hn : 0 < (n : ℝ) + 1 := by
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  have hd : 0 < d := div_pos (sub_pos.mpr hab) hn
  have hspan : (n : ℝ) * d + d = b - a := by
    calc
      _ = d * ((n : ℝ) + 1) := by ring
      _ = _ := div_mul_cancel₀ _ hn.ne'
  let base := fun i ↦ Real.exp (d * r i)
  have hbase : Function.Injective base := fun i j h ↦
    hr (mul_left_cancel₀ hd.ne' (Real.exp_injective h))
  have heq (j : Fin n) :
      ∑ i, (w i * Real.exp (r i * c)) * base i ^ (j : ℕ) = 0 := by
    have hj : (j.val : ℝ) < n := by exact_mod_cast j.isLt
    have hjd := mul_lt_mul_of_pos_right hj hd
    have hjd₀ := mul_nonneg (Nat.cast_nonneg (α := ℝ) j.val) hd.le
    have hmem : c + (j.val : ℝ) * d ∈ Set.Ioo a b := by
      change a < c + (j.val : ℝ) * d ∧ c + (j.val : ℝ) * d < b
      dsimp [c]
      constructor <;> linarith
    rw [← hzero _ hmem]
    apply Finset.sum_congr rfl
    intro i _
    have har : r i * (c + (j.val : ℝ) * d) = r i * c + (j.val : ℝ) * (d * r i) := by
      ring
    rw [har, Real.exp_add, Real.exp_nat_mul]
    simp only [base, mul_assoc]
  have hz := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hbase heq
  intro i
  exact (mul_eq_zero.mp (congrFun hz i)).resolve_right (Real.exp_ne_zero _)

private def totalFiber {ι : Type*} [Fintype ι] (r : ι → ℝ) (u : ℝ) : Finset ι :=
  Finset.univ.filter fun i ↦ r i = u

private theorem exp_sum_fiber_coefficients {ι : Type*} [Fintype ι] (r w : ι → ℝ)
    {a b : ℝ} (hab : a < b)
    (hzero : ∀ t ∈ Set.Ioo a b, ∑ i, w i * Real.exp (r i * t) = 0) :
    ∀ k : ι, ∑ i ∈ totalFiber r (r k), w i = 0 := by
  let D := Finset.univ.image r
  let e := (Fintype.equivFin (↥D)).symm
  let val := fun j ↦ (e j : ℝ)
  let W := fun u ↦ ∑ i ∈ totalFiber r u, w i
  have hval : Function.Injective val := fun i j h ↦ e.injective (Subtype.ext h)
  have grouped (t : ℝ) (ht : t ∈ Set.Ioo a b) :
      ∑ j, W (val j) * Real.exp (val j * t) = 0 := by
    have sumD : ∑ u ∈ D, W u * Real.exp (u * t) = ∑ i, w i * Real.exp (r i * t) := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (fun i hi ↦ Finset.mem_image_of_mem r hi) (fun i ↦ w i * Real.exp (r i * t))]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    calc
      ∑ j, W (val j) * Real.exp (val j * t) =
          ∑ u : ↥D, W (u : ℝ) * Real.exp ((u : ℝ) * t) :=
        e.sum_comp (fun u : ↥D ↦ W (u : ℝ) * Real.exp ((u : ℝ) * t))
      _ = ∑ u ∈ D, W u * Real.exp (u * t) := by
        change ∑ u ∈ D.attach, W (u : ℝ) * Real.exp ((u : ℝ) * t) = _
        exact D.sum_attach (fun u ↦ W u * Real.exp (u * t))
      _ = 0 := sumD.trans (hzero t ht)
  have hz := exp_sum_coefficients val (W ∘ val) hval hab grouped
  intro k
  let u : ↥D := ⟨r k, Finset.mem_image_of_mem r (Finset.mem_univ k)⟩
  have hu := hz (e.symm u)
  change W (e (e.symm u) : ℝ) = 0 at hu
  simpa only [Equiv.apply_symm_apply] using hu

/-- If each equal-total fiber has at most two distinct calibrated pairs,
vanishing of the diagonal exponential sum and its transverse first-order
coefficient on an open interval forces all polar weights to vanish. -/
theorem grouped_exponential_coefficients_eq_zero {ι : Type*} [Fintype ι]
    (x s w : ι → ℝ) (hpairs : Function.Injective fun i ↦ (x i, s i))
    (h₂ : ∀ i j k : ι, i ≠ j → i ≠ k → j ≠ k →
      x i + s i = x j + s j → x i + s i = x k + s k → False)
    {a b : ℝ} (hab : a < b)
    (hzero : ∀ t ∈ Set.Ioo a b, ∑ i, w i * Real.exp ((x i + s i) * t) = 0)
    (hfirst : ∀ t ∈ Set.Ioo a b, ∑ i, (w i * s i) * Real.exp ((x i + s i) * t) = 0) :
    ∀ i, w i = 0 := by
  classical
  let r := fun i ↦ x i + s i
  have h0 := exp_sum_fiber_coefficients r w hab hzero
  have h1 := exp_sum_fiber_coefficients r (fun i ↦ w i * s i) hab hfirst
  intro i
  have memFiber (k : ι) : k ∈ totalFiber r (r i) ↔ r k = r i := by
    simp [totalFiber]
  by_cases hmate : ∃ j, j ≠ i ∧ r j = r i
  · obtain ⟨j, hji, hj⟩ := hmate
    have hfiber : totalFiber r (r i) = {i, j} := by
      ext k
      rw [memFiber]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hk
        by_contra! h
        exact h₂ i j k hji.symm h.1.symm h.2.symm hj.symm hk.symm
      · rintro (rfl | rfl)
        · rfl
        · exact hj
    have hsij : s i ≠ s j := by
      intro hs
      have hx : x i = x j := by
        change x j + s j = x i + s i at hj
        rw [← hs] at hj
        exact (add_right_cancel hj).symm
      exact hji (hpairs (Prod.ext hx hs)).symm
    have hsum := h0 i
    have hweighted := h1 i
    rw [hfiber, Finset.sum_pair hji.symm] at hsum hweighted
    have hz : w i * (s i - s j) = 0 := by
      linear_combination hweighted - s j * hsum
    exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hsij)
  · have hfiber : totalFiber r (r i) = {i} := by
      ext k
      rw [memFiber, Finset.mem_singleton]
      constructor
      · intro hk
        by_contra h
        exact hmate ⟨k, h, hk⟩
      · rintro rfl
        rfl
    simpa only [hfiber, Finset.sum_singleton] using h0 i


/-- The transverse derivative of the finite polar exponential sum. -/
theorem polar_exp_sum_hasDerivAt_u {ι : Type*} [Fintype ι]
    (x s w : ι → ℝ) (t u : ℝ) :
    HasDerivAt (fun v ↦ ∑ i, w i * Real.exp (x i * t + s i * v))
      (∑ i, (w i * s i) * Real.exp (x i * t + s i * u)) u := by
  apply HasDerivAt.fun_sum
  intro i _
  have hlinear :=
    ((hasDerivAt_id' (x := u)).const_mul (s i)).const_add (x i * t)
  convert hlinear.exp.const_mul (w i) using 1
  rw [mul_one]
  ring

/-- Diagonal vanishing of a polar exponential sum and its transverse
derivative forces all coefficients to vanish when totals collide at most in
pairs and the calibrated pairs are distinct. -/
theorem polar_exponential_coefficients_eq_zero {ι : Type*} [Fintype ι]
    (x s w : ι → ℝ) (hpairs : Function.Injective fun i ↦ (x i, s i))
    (h₂ : ∀ i j k : ι, i ≠ j → i ≠ k → j ≠ k →
      x i + s i = x j + s j → x i + s i = x k + s k → False)
    {a b : ℝ} (hab : a < b)
    (hzero : ∀ t ∈ Set.Ioo a b, ∑ i, w i * Real.exp (x i * t + s i * t) = 0)
    (hfirst : ∀ t ∈ Set.Ioo a b,
      deriv (fun u ↦ ∑ i, w i * Real.exp (x i * t + s i * u)) t = 0) :
    ∀ i, w i = 0 := by
  apply grouped_exponential_coefficients_eq_zero x s w hpairs h₂ hab
  · intro t ht
    simpa only [add_mul] using hzero t ht
  · intro t ht
    have h := hfirst t ht
    rw [(polar_exp_sum_hasDerivAt_u x s w t t).deriv] at h
    simpa only [add_mul] using h

end VenMask

