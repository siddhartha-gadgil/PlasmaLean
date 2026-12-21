/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Circular.Adjoint
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # Elimination of the nested launch integral at a cancelled response -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Rotation
open Real MeasureTheory Set Filter Topology

local notation "x₁" => X 3 (5/2) omega 1 0
local notation "x₂" => X 3 (5/2) omega 0 1
local notation "y₁" => Y 3 (5/2) omega 1 0
local notation "y₂" => Y 3 (5/2) omega 0 1


open intervalIntegral

/-- Integration by parts of primitives removes the moving lower endpoint.
The weight need only be continuous on the *open* interval and integrable
across its endpoints. -/
theorem cancelled_fubini {θ : ℝ} (ht : 0 < θ) {f h : ℝ → ℝ}
    (hi : IntervalIntegrable f volume (-θ) θ)
    (hc : ContinuousOn f (Ioo (-θ) θ))
    (hh : ContinuousOn h (Icc (-θ) θ))
    (hz : (∫ x in -θ..θ, f x) = 0) :
    (∫ x in -θ..θ, f x * ∫ t in 0..x, h t) =
      ∫ t in -θ..θ, h t * ∫ x in t..θ, f x := by
  have he : -θ ≤ θ := by linarith
  have h0 : (0:ℝ) ∈ uIcc (-θ) θ := by rw [uIcc_of_le he]; exact ⟨by linarith,ht.le⟩
  rw [← uIcc_of_le he] at hh
  have ih := hh.intervalIntegrable (μ := volume)
  have cf := continuousOn_primitive_interval' hi left_mem_uIcc
  have ch := continuousOn_primitive_interval' ih h0
  have df : ∀ x ∈ Ioo (min (-θ) θ) (max (-θ) θ),
      HasDerivAt (fun t => ∫ z in -θ..t, f z) (f x) x := by
    rw [min_eq_left he, max_eq_right he]
    intro x hx
    have ii : IntervalIntegrable f volume (-θ) x := by
      apply hi.mono_set
      rw [uIcc_of_le hx.1.le,uIcc_of_le he]
      exact Icc_subset_Icc_right hx.2.le
    exact integral_hasDerivAt_right ii
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hc x hx)
      (hc.continuousAt (Ioo_mem_nhds hx.1 hx.2))
  have dh : ∀ x ∈ Ioo (min (-θ) θ) (max (-θ) θ),
      HasDerivAt (fun t => ∫ z in 0..t, h z) (h x) x := by
    rw [min_eq_left he, max_eq_right he]
    intro x hx
    have hmem : x ∈ uIcc (-θ) θ := by rw [uIcc_of_le he]; exact Ioo_subset_Icc_self hx
    have hc' : ContinuousOn h (Ioo (-θ) θ) := hh.mono (by rw [uIcc_of_le he]; exact Ioo_subset_Icc_self)
    exact integral_hasDerivAt_right (ih.mono_set (uIcc_subset_uIcc h0 hmem))
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hc' x hx)
      (hc'.continuousAt (Ioo_mem_nhds hx.1 hx.2))
  have ibp := integral_deriv_mul_eq_sub_of_hasDerivAt cf ch df dh hi ih
  rw [integral_add (hi.mul_continuousOn ch) (ih.continuousOn_mul cf), hz, integral_same,
    zero_mul, zero_mul, sub_zero] at ibp
  rw [eq_neg_of_add_eq_zero_left ibp, ← intervalIntegral.integral_neg]
  apply integral_congr
  intro t ht'
  rw [uIcc_of_le he] at ht'
  have eq := integral_add_adjacent_intervals
    (hi.mono_set (show uIcc (-θ) t ⊆ uIcc (-θ) θ by
      rw [uIcc_of_le ht'.1,uIcc_of_le he]; exact Icc_subset_Icc_right ht'.2))
    (hi.mono_set (show uIcc t θ ⊆ uIcc (-θ) θ by
      rw [uIcc_of_le ht'.2,uIcc_of_le he]; exact Icc_subset_Icc_left ht'.1))
  rw [hz] at eq
  dsimp only
  rw [eq_neg_of_add_eq_zero_right eq]
  ring


private theorem cont_open {θ : ℝ} (ht : θ ∈ Ioo 0 π) (a b : ℝ) :
    ContinuousOn (fun x => weight 2 θ x * X 3 (5/2) omega a b x) (Ioo (-θ) θ) := by
  apply ContinuousOn.mul _ (continuous_X ..).continuousOn
  intro t h
  have h1 : |t| < θ := abs_lt.mpr h
  have he := strictAntiOn_cos ⟨abs_nonneg t,(h1.trans ht.2).le⟩ ⟨ht.1.le,ht.2.le⟩ h1
  rw [cos_abs] at he
  have hs : 0 < 2 - cos t := by linarith [cos_le_one t]
  have hd : 0 < 2 - cos θ - (2 - cos t) := by linarith
  unfold weight
  dsimp only
  apply ContinuousAt.continuousWithinAt
  exact ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)

private theorem split {θ : ℝ} {f g h k : ℝ → ℝ} (ht : 0 < θ)
    (fi : IntervalIntegrable f volume (-θ) θ) (gi : IntervalIntegrable g volume (-θ) θ)
    (fc : ContinuousOn f (Ioo (-θ) θ)) (gc : ContinuousOn g (Ioo (-θ) θ))
    (hc : ContinuousOn h (Icc (-θ) θ)) (kc : ContinuousOn k (Icc (-θ) θ))
    (fz : (∫ x in -θ..θ, f x) = 0) (gz : (∫ x in -θ..θ, g x) = 0) :
    (∫ x in -θ..θ, f x * (∫ t in 0..x, h t) + g x * (∫ t in 0..x, k t)) =
      ∫ t in -θ..θ, h t * (∫ x in t..θ, f x) + k t * (∫ x in t..θ, g x) := by
  have he : -θ ≤ θ := by linarith
  have h0 : (0:ℝ) ∈ uIcc (-θ) θ := by rw [uIcc_of_le he]; exact ⟨by linarith,ht.le⟩
  have ht1 := cancelled_fubini ht fi fc hc fz
  have ht2 := cancelled_fubini ht gi gc kc gz
  rw [← uIcc_of_le he] at hc kc
  have reg {w : ℝ → ℝ} (i : IntervalIntegrable w volume (-θ) θ) :
      ContinuousOn (fun t => ∫ x in t..θ, w x) (uIcc (-θ) θ) :=
    (continuousOn_primitive_interval' i right_mem_uIcc).neg.congr
      (fun _ _ => integral_symm _ _)
  rw [intervalIntegral.integral_add
      (fi.mul_continuousOn (continuousOn_primitive_interval' hc.intervalIntegrable h0))
      (gi.mul_continuousOn (continuousOn_primitive_interval' kc.intervalIntegrable h0)),
    ht1, ht2]
  exact (intervalIntegral.integral_add (hc.mul (reg fi)).intervalIntegrable
    (kc.mul (reg gi)).intervalIntegrable).symm

/-- The full response to forcing (P,Q) along the normalized line,
obtained by variation of constants with initial perturbation zero at
the equatorial launch. At a cancelled response a single pair of adjoint
functions works on the entire bracket, including negative angles. -/
theorem adjoint_fubini {θ : ℝ} (ht : θ ∈ Ioo 0 π)
    (hz : response 3 (5/2) omega 2 θ 1 0 = 0)
    {P Q : ℝ → ℝ} (hp : ContinuousOn P (Icc (-θ) θ)) (hq : ContinuousOn Q (Icc (-θ) θ)) :
    (∫ x in -θ..θ, weight 2 θ x *
      (x₁ x * (∫ t in 0..x, y₂ t * P t - x₂ t * Q t) +
       x₂ x * (∫ t in 0..x, x₁ t * Q t - y₁ t * P t))) =
      ∫ t in -θ..θ, adjoint θ t * P t + adjointQ θ t * Q t := by
  have he : -θ ≤ θ := by linarith [ht.1]
  have cy (a b : ℝ) : Continuous (Y 3 (5/2) omega a b) := by
    unfold Y u v
    fun_prop
  have i1 := integrable_response 3 (5/2) omega 1 0 θ ht
  have i2 := integrable_response 3 (5/2) omega 0 1 θ ht
  have hc : ContinuousOn (fun t => y₂ t * P t - x₂ t * Q t) (Icc (-θ) θ) :=
    ((cy 0 1).continuousOn.mul hp).sub ((continuous_X ..).continuousOn.mul hq)
  have kc : ContinuousOn (fun t => x₁ t * Q t - y₁ t * P t) (Icc (-θ) θ) :=
    ((continuous_X ..).continuousOn.mul hq).sub ((cy 1 0).continuousOn.mul hp)
  refine Eq.trans ?_ ((split ht.1 i1 i2 (cont_open ht 1 0) (cont_open ht 0 1)
    hc kc hz (vertical ..)).trans ?_)
  · apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    ring
  · apply intervalIntegral.integral_congr
    intro t h
    rw [uIcc_of_le he] at h
    have sub : uIcc t θ ⊆ uIcc (-θ) θ := by
      rw [uIcc_of_le h.2,uIcc_of_le he]
      exact Icc_subset_Icc_left h.1
    have j1 := i1.mono_set sub
    have j2 := i2.mono_set sub
    dsimp only [adjoint,adjointQ]
    have eq (a b c d : ℝ) :
        (∫ x in t..θ, weight 2 θ x * (x₁ x * a - x₂ x * b)) =
          (∫ x in t..θ, weight 2 θ x * x₁ x) * a -
          (∫ x in t..θ, weight 2 θ x * x₂ x) * b ∧
        (∫ x in t..θ, weight 2 θ x * (x₂ x * c - x₁ x * d)) =
          (∫ x in t..θ, weight 2 θ x * x₂ x) * c -
          (∫ x in t..θ, weight 2 θ x * x₁ x) * d := by
      simp only [mul_sub, ← mul_assoc]
      rw [intervalIntegral.integral_sub (j1.mul_const a) (j2.mul_const b),
        intervalIntegral.integral_sub (j2.mul_const c) (j1.mul_const d)]
      simp only [intervalIntegral.integral_mul_const, and_self]
    obtain ⟨e1,e2⟩ := eq (y₂ t) (y₁ t) (x₁ t) (x₂ t)
    rw [e1,e2]
    ring


/-- Forced flux-normalized equation at the concrete low frequency seed. -/
def Driven (x y P Q : ℝ → ℝ) (t : ℝ) : Prop :=
  let c := cos (3*t)
  let s := sin (3*t)
  let p := c*x t + s*y t
  let q := c*y t - s*x t
  HasDerivAt x (5/2*(c*q-s*p)+P t) t ∧ HasDerivAt y (5/2*(s*q+c*p)+Q t) t

/-- A determinant of a forced and an unforced solution differentiates
to the projected source, since the generator is traceless. -/
private theorem wronskian {x y P Q : ℝ → ℝ} {t : ℝ} (h : Driven x y P Q t)
    (a b : ℝ) :
    HasDerivAt (fun z => Y 3 (5/2) omega a b z * x z - X 3 (5/2) omega a b z * y z)
      (Y 3 (5/2) omega a b t * P t - X 3 (5/2) omega a b t * Q t) t := by
  obtain ⟨dx,dy⟩ := h
  obtain ⟨du,dv⟩ := fundamental (show omega ≠ 0 by unfold omega; positivity)
    omega_sq a b t
  convert (dv.mul dx).sub (du.mul dy) using 1
  ring

/-- The adjoint pairing evaluates the actual forced response with
zero displacement at the equatorial launch. -/
theorem driven_adjoint {θ : ℝ} (ht : θ ∈ Ioo 0 π)
    (hz : response 3 (5/2) omega 2 θ 1 0 = 0)
    {P Q x y : ℝ → ℝ} (hp : ContinuousOn P (Icc (-θ) θ)) (hq : ContinuousOn Q (Icc (-θ) θ))
    (h : ∀ t ∈ Icc (-θ) θ, Driven x y P Q t) (hx : x 0 = 0) (hy : y 0 = 0) :
    (∫ t in -θ..θ, weight 2 θ t * x t) =
      ∫ t in -θ..θ, adjoint θ t * P t + adjointQ θ t * Q t := by
  rw [← adjoint_fubini ht hz hp hq]
  apply intervalIntegral.integral_congr
  intro t hmem
  have he : -θ ≤ θ := by linarith [ht.1]
  have hs : uIcc 0 t ⊆ Icc (-θ) θ := by
    rw [← uIcc_of_le he]
    exact uIcc_subset_uIcc (by rw [uIcc_of_le he]; constructor <;> linarith [ht.1]) hmem
  have eq (a b : ℝ) :
      (∫ z in 0..t, Y 3 (5/2) omega a b z * P z - X 3 (5/2) omega a b z * Q z) =
        Y 3 (5/2) omega a b t * x t - X 3 (5/2) omega a b t * y t := by
    have cy : Continuous (Y 3 (5/2) omega a b) := by unfold Y u v; fun_prop
    have ci : ContinuousOn (fun z => Y 3 (5/2) omega a b z * P z -
        X 3 (5/2) omega a b z * Q z) (uIcc 0 t) :=
      ((cy.continuousOn.mul hp).sub ((continuous_X ..).continuousOn.mul hq)).mono hs
    have hd := integral_eq_sub_of_hasDerivAt (fun z hz' => wronskian (h z (hs hz')) a b)
      ci.intervalIntegrable
    simpa [hx,hy] using hd
  have eq' : (∫ z in 0..t, x₁ z * Q z - y₁ z * P z) =
      -(y₁ t * x t - x₁ t * y t) := by
    rw [← eq 1 0, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro z _
    dsimp only
    ring
  dsimp only
  rw [eq 0 1,eq']
  have det := determinant (show omega ≠ 0 by unfold omega; positivity) omega_sq t
  linear_combination -weight 2 θ t * x t * det

end PlasmaLean.Circular.Rotation
