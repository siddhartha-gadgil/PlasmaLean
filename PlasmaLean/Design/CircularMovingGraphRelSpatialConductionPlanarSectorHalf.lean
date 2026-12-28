/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorCylindrical

/-! # Physical current through open meridional half-planes -/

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
variable {τ b c ε P₀ R₀ N Q Λ tol : ℝ} {s : Sensors}
    {w : Device τ b} {x : Zone w.a c 1} {y : Zone w.a c 0.9}
    {W : Set Space} {Ψ : Space ≃ₜ Space} {j : CurvedFace} {q : AnglePoint}


variable {amp scale budget : ℕ → ℝ} {α : Fin 6 → ℝ}
    {d₀ : 0 ≤ par.A + 10*N} {F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}


open Forms Vacuum Design.RationalStellarator Rotation
open scoped NNReal
open PhaseData Fields.QSRank CurvedFace CoilControl.SmoothBoundary
variable {ρ : ℝ} {A B J : Space → Space}

namespace Meridian

theorem scale_unit {d : ℝ} (pd : 0 < d) : Conduction.scale d angularUnit = angularUnit := by
  funext x
  apply ext_inner_right ℝ
  intro y
  rw [Conduction.scale,angularUnit,Pi.smul_apply,Pi.smul_apply,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,longitude_dir,longitude_dir]
  have hr : r2 (Dilation.back d x) = d⁻¹^2 * r2 x := by
    simp only [Dilation.back,r2,PiLp.smul_apply,smul_eq_mul]
    ring
  rw [hr,mul_inv (d⁻¹^2) (r2 x),inv_pow,inv_inv]
  simp only [Dilation.back,PiLp.smul_apply,smul_eq_mul]
  field_simp

/-- Physical density projected on the unit positive azimuthal normal.
The first and second arguments after the angle are in metres. -/
def crossing (J : Space → Space) (θ r z : ℝ) : ℝ :=
  cos θ * J (point θ r z) 1 - sin θ * J (point θ r z) 0

/-- Current through the sharp meridional half-plane at azimuth θ. -/
def sectionCurrent (J : Space → Space) (θ : ℝ) : ℝ :=
  ∫ r in Ioi (0:ℝ), ∫ z, crossing J θ r z

def weighted (J : Space → Space) (x : Space) : ℝ := ⟪J x, angularUnit x⟫

theorem jacobian (J : Space → Space) (θ z : ℝ) {r : ℝ} (hr : 0 < r) :
    r * weighted J (point θ r z) = (2*π)⁻¹ * crossing J θ r z := by
  rw [weighted,real_inner_comm,angularUnit,Pi.smul_apply,real_inner_smul_left,longitude_dir]
  have eq : r2 (point θ r z) = r^2 := by
    rw [r2,point_zero,point_one,mul_pow,mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one]
  rw [eq,point_zero,point_one,crossing]
  field_simp

theorem slice_exact (J : Space → Space) (θ : ℝ) :
    radialSlice (weighted J) θ = (2*π)⁻¹ * sectionCurrent J θ := by
  rw [radialSlice,sectionCurrent,←integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro r hr
  dsimp only
  rw [←integral_const_mul,←integral_const_mul]
  exact integral_congr_ae (.of_forall (fun z => jacobian J θ z hr))

theorem exact_mean (h : Integrable (weighted J)) :
    IntegrableOn (sectionCurrent J) angles ∧
    (∫ x, ⟪J x,angularUnit x⟫) = (2*π)⁻¹ * ∫ θ in angles, sectionCurrent J θ := by
  obtain ⟨i,e⟩ := cylindrical h
  rw [show radialSlice (weighted J) = fun θ => (2*π)⁻¹ * sectionCurrent J θ from
    funext (slice_exact J)] at i e
  rw [integral_const_mul] at e
  exact ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (inv_ne_zero two_pi_pos.ne')) _).mp i,e⟩

end Meridian

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
