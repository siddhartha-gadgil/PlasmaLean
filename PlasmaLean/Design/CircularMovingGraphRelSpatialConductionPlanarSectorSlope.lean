/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSector

/-! # Derivative of a localized angular profile -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

open Pulse Pulse.Discrepancy Pulse.Discrepancy.Rays Pulse.Discrepancy.Rays.Maxwell
open Column.Sheet CoilControl MaxwellGroup RelBackground
open Rel.Transfer (Sensors)
open Spatial

open Forms Vacuum Design.RationalStellarator Rotation
open scoped NNReal

variable {Ψ : Space ≃ₜ Space} {j : CurvedFace} {q : AnglePoint}

open PhaseData Fields.QSRank CurvedFace CoilControl.SmoothBoundary

variable {x : Space} {ρ : ℝ}

theorem alignment_smooth (θ : ℝ) (h : x ∈ domain) :
    ContDiffAt ℝ 3 (alignment θ) x := by
  have c : ContDiff ℝ 3 r2 := by unfold r2; fun_prop
  have l : ContDiff ℝ 3 (fun x : Space => x 0 * cos θ + x 1 * sin θ) := by fun_prop
  have z : 0 < r2 x := h
  exact l.contDiffAt.mul ((c.contDiffAt.sqrt z.ne').inv (sqrt_pos.mpr z).ne')

theorem longitude_dir (x y : Space) :
    ⟪longitudeField x,y⟫ = (r2 x)⁻¹ * (x 0 * y 1 - x 1 * y 0) := by
  have a : fderiv ℝ (fun z : Space => z 0) x = (EuclideanSpace.proj 0 : Space →L[ℝ] ℝ) :=
    (EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).hasFDerivAt.fderiv
  have b : fderiv ℝ (fun z : Space => z 1) x = (EuclideanSpace.proj 1 : Space →L[ℝ] ℝ) :=
    (EuclideanSpace.proj 1 : Space →L[ℝ] ℝ).hasFDerivAt.fderiv
  rw [longitudeField,angularField,real_inner_smul_left,inner_sub_left,real_inner_smul_left,
    real_inner_smul_left,inner_gradient_left,inner_gradient_left,a,b]
  rfl

private theorem quotient_rule (a b c d u v R : ℝ) (p : 0 < R) (m : R^2 = a^2 + b^2) :
    (u*c+v*d) * R⁻¹ + (a*c+b*d) * (-(R^2)⁻¹ * ((1/(2*R))*(2*a*u+2*b*v))) =
      (a*d-b*c) * R⁻¹ * ((a^2+b^2)⁻¹ * (a*v-b*u)) := by
  have z : 0 < a^2+b^2 := m ▸ sq_pos_of_pos p
  field_simp
  rw [m]
  ring

theorem alignment_deriv (θ : ℝ) (h : x ∈ domain) (y : Space) :
    fderiv ℝ (alignment θ) x y =
      (x 0 * sin θ - x 1 * cos θ) * (√(r2 x))⁻¹ * ⟪longitudeField x,y⟫ := by
  have a : HasFDerivAt (fun z : Space => z 0) (EuclideanSpace.proj 0 : Space →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).hasFDerivAt
  have b : HasFDerivAt (fun z : Space => z 1) (EuclideanSpace.proj 1 : Space →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj 1 : Space →L[ℝ] ℝ).hasFDerivAt
  have z : 0 < r2 x := h
  have r := ((a.pow 2).add (b.pow 2)).sqrt z.ne'
  have k := ((a.mul_const (cos θ)).add (b.mul_const (sin θ))).mul
    ((hasDerivAt_inv (sqrt_pos.mpr z).ne').comp_hasFDerivAt x r)
  have e : fderiv ℝ (alignment θ) x = _ := k.fderiv
  rw [e,longitude_dir]
  simp
  have u := quotient_rule (x 0) (x 1) (cos θ) (sin θ) (y 0) (y 1) _ (sqrt_pos.mpr z)
    (sq_sqrt z.le)
  unfold r2 at u ⊢
  linear_combination u

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
