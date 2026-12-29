/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchNecessary

/-! # First stress variation for an initially affine comparison -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip

variable {R : ℝ → Space ≃ₜ Space} {D E W : Set Space}
    {s t r δ L M μ p q γ : ℝ} {V X B : Space → Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


def pairing (A : Matrix) : Matrix →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun B => Material.contract B A
    map_add' := by
      intro B C
      rw [Material.contract,Material.contract,Material.contract,
        map_add,ContinuousLinearMap.add_comp,map_add]
    map_smul' := fun s B => contract_mul s B A }

theorem scaled (h : 0 < r) (b : Space) (p : ℝ) (A : Matrix) :
    Material.contract (law b p (r • ContinuousLinearMap.id ℝ Space)) A =
      r⁻¹^2 * Material.contract (cauchy b p) A := by
  have j : (r • ContinuousLinearMap.id ℝ Space).det = r^3 := by
    change LinearMap.det (r • (LinearMap.id : Space →ₗ[ℝ] Space)) = _
    rw [LinearMap.det_smul,LinearMap.det_id,mul_one]
    simp [Space]
  have e : (r^3)⁻¹ • (r • ContinuousLinearMap.id ℝ Space) b = r⁻¹^2 • b := by
    change (r^3)⁻¹ • (r • b) = _
    rw [smul_smul,show (r^3)⁻¹ * r = r⁻¹ ^ 2 by field_simp]
  rw [law,contract_piola,j,e,Real.rpow_neg (pow_pos h 3).le,← Real.inv_rpow (pow_pos h 3).le,
    ← inv_pow,pressure_scale h,scaled_contraction h]

theorem affine_stress (b : Space) (p k : ℝ) (A : Matrix) :
    Material.contract (stressRate b p (k • ContinuousLinearMap.id ℝ Space)) A =
      (-2*k) * Material.contract (cauchy b p) A := by
  let r := fun t : ℝ => 1+t*k
  have d : HasDerivAt r k 0 := by simpa only [r,one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const k).const_add 1
  have e : r 0 = 1 := by simp [r]
  have h := d.smul_const (ContinuousLinearMap.id ℝ Space)
  have j : DifferentiableAt ℝ (law b p) (r 0 • ContinuousLinearMap.id ℝ Space) := by
    rw [e,one_smul]
    exact law_diff _ _
  have f := j.hasFDerivAt.comp_hasDerivAt 0 h
  have c := ((pairing A).hasFDerivAt.comp_hasDerivAt 0 f)
  have y : HasDerivAt (fun t => (r t)⁻¹ ^ 2 * Material.contract (cauchy b p) A)
      ((-2*k) * Material.contract (cauchy b p) A) 0 := by
    convert ((d.fun_inv (by rw [e]; exact one_ne_zero)).pow 2).mul_const
      (Material.contract (cauchy b p) A) using 1
    rw [e]
    ring
  have z := c.unique (y.congr_of_eventuallyEq
    ((d.continuousAt.eventually (lt_mem_nhds (show 0 < r 0 by rw [e]; exact zero_lt_one))).mono
      fun _ i => scaled i b p A))
  rw [e,one_smul] at z
  exact z

theorem affine_deriv (d : ℝ × Space) (x : Space) :
    fderiv ℝ (Outer.Affine.change d) x = d.1 • ContinuousLinearMap.id ℝ Space :=
  (((hasFDerivAt_id x).const_smul d.1).add_const d.2).fderiv

theorem affine_volume (B : Space → Space) (p : ℝ) (D : Set Space) (d : ℝ × Space) :
    volumeRate D B (Outer.Affine.change d) p =
      (-2*d.1) * ∫ x in D, first (Outer.Affine.change d) B p x := by
  rw [volumeRate,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [affine_deriv,affine_stress,← affine_deriv,contract_first]

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
