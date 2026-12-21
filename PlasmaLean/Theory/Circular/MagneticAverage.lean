/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Circular.Moment
public import PlasmaLean.Theory.Circular.Rotation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Magnetic fourth moment averaged over one angular turn -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Control
open Real Rotation MeasureTheory

def ellipseX (A α : ℝ) := A*cos α
def ellipseY (B α : ℝ) := -B*sin α
def realFourth (x y : ℝ) := x^4-6*x^2*y^2+y^4

theorem magnetic_axes :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ (5/2+3)*B/omega=A ∧ (3-5/2)*A/omega=B ∧
      A^2-B^2=4*(5/2)/omega := by
  have ho : 0 < omega := by unfold omega; positivity
  refine ⟨2*omega/√omega,1/√omega,by positivity,by positivity,?_,?_,?_⟩
  · field_simp
    nlinarith [omega_sq]
  · field_simp
    ring
  · rw [div_pow,div_pow,sq_sqrt ho.le]
    field_simp
    nlinarith [omega_sq]

private theorem ellipse_moment (A B : ℝ) (hd : A^2-B^2=4*(5/2)/omega) :
    (∫ α in (0:ℝ)..2*π, realFourth (ellipseX A α) (ellipseY B α)) =
      magneticSlope (5/2) omega := by
  let F := fun α => coord A (B * Complex.I) α ^ 4
  have hi : IntervalIntegrable F volume 0 (2*π) :=
    Continuous.intervalIntegrable (by unfold F coord; fun_prop) _ _
  have eq (α : ℝ) : realFourth (ellipseX A α) (ellipseY B α) = RCLike.re (F α) := by
    change _ = (F α).re
    simp [realFourth,ellipseX,ellipseY,F,coord,pow_succ,-Complex.ofReal_cos,-Complex.ofReal_sin]
    ring
  simp_rw [eq]
  rw [intervalIntegral.intervalIntegral_re hi]
  change (∫ α in (0:ℝ)..2*π, coord A (B * Complex.I) α ^ 4).re = _
  rw [magnetic_moment A B (5/2) 1 omega (by simpa using hd)]
  simp

theorem magnetic_average (A B : ℝ)
    (ha : (5/2+3)*B/omega=A) (hb : (3-5/2)*A/omega=B)
    (hd : A^2-B^2=4*(5/2)/omega) :
    (∫ α in (0:ℝ)..2*π, ∫ t in (0:ℝ)..2*π,
      realFourth (Rotation.u 3 (5/2) omega (ellipseX A α) (ellipseY B α) t)
        (Rotation.v 3 (5/2) omega (ellipseX A α) (ellipseY B α) t)) =
      2*π*magneticSlope (5/2) omega := by
  have hu (α t : ℝ) :
      Rotation.u 3 (5/2) omega (ellipseX A α) (ellipseY B α) t = ellipseX A (α+omega*t) := by
    unfold Rotation.u ellipseX ellipseY
    rw [cos_add]
    linear_combination -sin (omega*t)*sin α*ha
  have hv (α t : ℝ) :
      Rotation.v 3 (5/2) omega (ellipseX A α) (ellipseY B α) t = ellipseY B (α+omega*t) := by
    unfold Rotation.v ellipseX ellipseY
    rw [sin_add]
    linear_combination -sin (omega*t)*cos α*hb
  simp_rw [hu,hv]
  let g := fun α => realFourth (ellipseX A α) (ellipseY B α)
  have hp : Function.Periodic g (2*π) := by
    intro α
    simp [g,ellipseX,ellipseY]
  have hs (t : ℝ) : (∫ α in (0:ℝ)..2*π, g (α+omega*t)) = magneticSlope (5/2) omega := by
    rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm (2*π),
      hp.intervalIntegral_add_eq _ 0,zero_add]
    exact ellipse_moment A B hd
  have hc : Continuous (Function.uncurry (fun α t => g (α+omega*t))) := by
    unfold Function.uncurry g realFourth ellipseX ellipseY
    fun_prop
  rw [intervalIntegral_intervalIntegral_swap (F := fun α t => g (α+omega*t))]
  · simp_rw [hs]
    simp
  · exact (hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)

end PlasmaLean.Circular.Control
