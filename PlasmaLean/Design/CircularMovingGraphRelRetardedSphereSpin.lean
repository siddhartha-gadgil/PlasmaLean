/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffSinc
public import PlasmaLean.Design.CircularMovingGraphAngleTestTaylor
public import PlasmaLean.Design.CircularMovingGraphAngularSphere
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Integration by parts on the retarded sphere -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup.Kirchhoff
open Fields MeasureTheory Set Filter Topology Bath Bath.AngleTest Metric
open scoped RealInnerProductSpace ContDiff

/-- Generator of the positive rotation about the indicated Cartesian axis. -/
def spin (i : Fin 3) : Space →L[ℝ] Space :=
  crossBilinear (EuclideanSpace.single i 1)

theorem spin_orbit (i : Fin 3) (x : Space) (t : ℝ) :
    AngleTest.orbit i x t = x + Real.sin t • spin i x + (1 - Real.cos t) • spin i (spin i x) := by
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [AngleTest.orbit,Bath.turn,spin,crossBilinear_apply,cross,cross_apply] <;> ring

theorem spin_zero (i : Fin 3) (x : Space) : AngleTest.orbit i x 0 = x := by simp [spin_orbit]

theorem spin_deriv (i : Fin 3) (x : Space) : HasDerivAt (AngleTest.orbit i x) (spin i x) 0 := by
  have h := ((hasDerivAt_const (0:ℝ) x).add ((Real.hasDerivAt_sin 0).smul_const (spin i x))).add
    (((Real.hasDerivAt_cos 0).const_sub 1).smul_const (spin i (spin i x)))
  rw [funext (spin_orbit i x)]
  simpa only [Pi.add_def,Real.cos_zero,Real.sin_zero,neg_zero,zero_smul,one_smul,
    zero_add,add_zero] using h

theorem spin_total (x : Space) : ∑ i, spin i (spin i x) = (-2:ℝ) • x := by
  rw [Fin.sum_univ_three]
  ext j
  fin_cases j <;> simp [spin,crossBilinear_apply,cross,cross_apply] <;> ring

theorem spin_frame (x y : Space) :
    ∑ i, ⟪y,spin i x⟫ • spin i x = ‖x‖^2 • y - ⟪y,x⟫ • x := by
  rw [Fin.sum_univ_three,EuclideanSpace.real_norm_sq_eq]
  ext j
  fin_cases j <;>
    simp [spin,crossBilinear_apply,cross,cross_apply,
      EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three] <;> ring

/-- Negative surface divergence for a field tangent on the unit sphere. -/
def kappa (d : Space → Space) (θ : Ray) :=
  -∑ i, ⟪fderiv ℝ d θ (spin i θ),spin i θ⟫

end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup.Kirchhoff
