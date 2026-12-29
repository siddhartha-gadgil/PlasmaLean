/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleMaps

/-! # Material variables under simultaneous space and time dilation -/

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

namespace Scale


variable {L : ℝ} (pl : 0 < L) {D W : Set Space} {Φ : Space ≃ₜ Space}
    {R : ℝ → Space ≃ₜ Space} {t : ℝ} {B Y : Space → Space}

theorem velocity_eq (R : ℝ → Space ≃ₜ Space) (t : ℝ) (x : Space) :
    Material.velocity (path pl R) t x = Material.velocity R (L⁻¹*t) (Dilation.back L x) := by
  unfold Material.velocity
  simp_rw [path_apply]
  exact (deriv_const_smul_field L (fun s => R (L⁻¹*s) (Dilation.back L x))).trans
    (by rw [deriv_comp_mul_left L⁻¹ (fun s => R s (Dilation.back L x)),smul_inv_smul₀ pl.ne'])

theorem acceleration_eq (R : ℝ → Space ≃ₜ Space) (t : ℝ) (x : Space) :
    acceleration (path pl R) t x = L⁻¹ • acceleration R (L⁻¹*t) (Dilation.back L x) := by
  unfold acceleration
  simp_rw [velocity_eq]
  exact deriv_comp_mul_left L⁻¹ (fun s => Material.velocity R s (Dilation.back L x)) t

theorem spatial_velocity (R : ℝ → Space ≃ₜ Space) (t : ℝ) (x : Space) :
    spatialVelocity (path pl R) t x = spatialVelocity R (L⁻¹*t) (Dilation.back L x) := by
  rw [spatialVelocity,Function.comp_apply,velocity_eq,path,back_symm]
  rfl

theorem spatial_acceleration (R : ℝ → Space ≃ₜ Space) (t : ℝ) (x : Space) :
    spatialAcceleration (path pl R) t x = L⁻¹ • spatialAcceleration R (L⁻¹*t) (Dilation.back L x) := by
  rw [spatialAcceleration,Function.comp_apply,acceleration_eq,path,back_symm]
  rfl

theorem Fdot_eq (R : ℝ → Space ≃ₜ Space) (t : ℝ) (x : Space) :
    Fdot (path pl R) t x = L⁻¹ • Fdot R (L⁻¹*t) (Dilation.back L x) := by
  unfold Fdot
  simp_rw [F_eq]
  exact deriv_comp_mul_left L⁻¹ (fun s => Material.F R s (Dilation.back L x)) t

theorem Jdot_eq (R : ℝ → Space ≃ₜ Space) (t : ℝ) (x : Space) :
    Jdot (path pl R) t x = L⁻¹ * Jdot R (L⁻¹*t) (Dilation.back L x) := by
  unfold Jdot
  simp_rw [J_eq]
  exact deriv_comp_mul_left L⁻¹ (fun s => Material.J R s (Dilation.back L x)) t

theorem density_eq (Φ : Space ≃ₜ Space) (x : Space) :
    density (conjugate pl Φ) x = density Φ (Dilation.back L x) := by
  rw [density,gradient_eq,back_symm]
  rfl

theorem push_eq (Φ : Space ≃ₜ Space) (B : Space → Space) (x : Space) :
    pushField (conjugate pl Φ) (B ∘ Dilation.back L) x =
      pushField Φ B (Dilation.back L x) := by
  simp only [pushField,gradient_eq,Function.comp_apply,back_symm]

theorem density_path (R : ℝ → Space ≃ₜ Space) (t : ℝ) (x : Space) :
    density (path pl R t) x = density (R (L⁻¹*t)) (Dilation.back L x) :=
  density_eq pl _ _

theorem push_path (R : ℝ → Space ≃ₜ Space) (B : Space → Space) (t : ℝ) (x : Space) :
    pushField (path pl R t) (B ∘ Dilation.back L) x =
      pushField (R (L⁻¹*t)) B (Dilation.back L x) :=
  push_eq pl _ _ _

end Scale

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
