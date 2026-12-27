/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelStationaryRotation

/-! # Zero magnetic transport of relativistic spherical momentum laws -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

variable {ρ : Measure Space} {P m : ℝ} {f : Space → ℝ}

/-- The tangent of a positive rotation around the indexed Cartesian axis. -/
def axisVelocity (i : Fin 3) (p : Space) : Space :=
  match i.val with
  | 0 => !₂[0, -p 2, p 1]
  | 1 => !₂[p 2, 0, -p 0]
  | _ => !₂[-p 1, p 0, 0]

/-- Constant component of a momentum under the indexed rotation. -/
def axisParallel (i : Fin 3) (p : Space) : Space :=
  match i.val with
  | 0 => !₂[p 0, 0, 0]
  | 1 => !₂[0, p 1, 0]
  | _ => !₂[0, 0, p 2]

/-- Velocity of an orbit at its initial momentum. -/
theorem orbit_tangent (i : Fin 3) (p : Space) :
    HasDerivAt (AngleTest.orbit i p) (axisVelocity i p) 0 := by
  have e : AngleTest.orbit i p = fun s =>
      axisParallel i p + Real.cos s • (p - axisParallel i p) +
        Real.sin s • axisVelocity i p := by
    ext s j
    fin_cases i <;> fin_cases j <;>
      simp [AngleTest.orbit,Bath.turn,axisVelocity,axisParallel] <;> ring
  rw [e]
  simpa using ((((Real.hasDerivAt_cos 0).smul_const (p - axisParallel i p)).const_add
    (axisParallel i p)).fun_add ((Real.hasDerivAt_sin 0).smul_const (axisVelocity i p)))

/-- The directional derivative of a test in a coordinate rotation direction. -/
theorem axis_first (c : ContDiff ℝ 2 f) (i : Fin 3) (p : Space) :
    deriv (AngleTest.curve f i p) 0 = (fderiv ℝ f p) (axisVelocity i p) := by
  have h := ((c.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt 0
    (orbit_tangent i p)).deriv
  rw [orbit_zero] at h
  exact h

/-- Magnetic force as a linear combination of rotational velocities. -/
theorem axis_force (m q : ℝ) (B p : Space) :
    q • Fields.cross (Profile.speedVector m p) B =
      ∑ i, (-B i) • ((q / (m + shellK m p)) • axisVelocity i p) := by
  rw [Fin.sum_univ_three]
  ext j
  fin_cases j <;> simp [Fields.cross,Profile.speedVector,
    axisVelocity,div_eq_mul_inv,cross_apply] <;>
    ring

/-- Orbit derivatives with the exact relativistic factor integrate to zero. -/
theorem Spherical.axis_first [IsFiniteMeasure ρ] (sph : Spherical ρ)
    (supp : ∀ᵐ p ∂ρ, ‖p‖ ≤ P) (hm : 0 < m) (q : ℝ)
    (c : ContDiff ℝ 2 f) (i : Fin 3) :
    Integrable (fun p => q / (m + shellK m p) * deriv (AngleTest.curve f i p) 0) ρ ∧
      (∫ p, q / (m + shellK m p) * deriv (AngleTest.curve f i p) 0 ∂ρ) = 0 := by
  have mw : Measurable (fun p => q / (m + shellK m p)) := by
    unfold shellK
    fun_prop
  have rad : IsRadialWeight (fun p => q / (m + shellK m p)) := by
    intro e p
    simp [shellK]
  have bw (p : Space) : ‖q / (m + shellK m p)‖ ≤ ‖q‖ / m := by
    have b : m ≤ m + shellK m p := by
      rw [shellK, add_comm, sub_add_cancel]
      exact (Real.sqrt_sq hm.le).symm.le.trans
        (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
    rw [norm_div, Real.norm_eq_abs (m + _), abs_of_pos (lt_of_lt_of_le hm b)]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hm b
  refine sph.generator supp mw rad bw c.continuous i
    (G := fun p => deriv (AngleTest.curve f i p))
    (AngleTest.joint_deriv (n := 1) (AngleTest.curve_smooth c i)).continuous ?_
  exact fun p s => ((AngleTest.smooth c i p).differentiable (by norm_num) s).hasDerivAt

/-- Weak Lorentz transport of a momentum test in units where light speed is one. -/
def magneticTest (m q : ℝ) (B : Space) (f : Space → ℝ) (p : Space) : ℝ :=
  ⟪q • Fields.cross (Profile.speedVector m p) B, gradient f p⟫

/-- Signed Cartesian expansion of the Lorentz generator. -/
theorem magneticTest_axes (m q : ℝ) (B : Space) (c : ContDiff ℝ 2 f) (p : Space) :
    magneticTest m q B f p = ∑ i : Fin 3,
      -B i * (q / (m + shellK m p) * deriv (AngleTest.curve f i p) 0) := by
  rw [magneticTest,real_inner_comm,inner_gradient_left,axis_force,map_sum]
  simp only [map_smul, smul_eq_mul, axis_first c]

/-- Magnetic stationarity for arbitrary fixed field, mass and charge. -/
theorem Spherical.magnetic [IsFiniteMeasure ρ] (sph : Spherical ρ)
    (supp : ∀ᵐ p ∂ρ, ‖p‖ ≤ P) (hm : 0 < m) (q : ℝ) (B : Space)
    (c : ContDiff ℝ 2 f) :
    Integrable (magneticTest m q B f) ρ ∧ (∫ p, magneticTest m q B f p ∂ρ) = 0 := by
  have i (j : Fin 3) := (sph.axis_first supp hm q c j).1.const_mul (-B j)
  have e : magneticTest m q B f = fun p => ∑ j : Fin 3,
      -B j * (q / (m + shellK m p) * deriv (AngleTest.curve f j p) 0) :=
    funext (magneticTest_axes m q B c)
  rw [e]
  refine ⟨integrable_finsetSum _ (fun j _ => i j), ?_⟩
  rw [integral_finsetSum _ (fun j _ => i j)]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [integral_const_mul,(sph.axis_first supp hm q c j).2,mul_zero]

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
