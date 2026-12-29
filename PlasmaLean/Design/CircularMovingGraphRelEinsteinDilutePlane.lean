/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinDiluteLinked

/-! # Dilation on actual meridional half-planes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace Device

open Bath.Burn.Rel.Einstein Grey

variable {τ b c a Λ : ℝ} {d : Device τ b}
open LaunchSI

open Conduction
open scoped Interval Pointwise

variable {tol : ℝ} {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
variable (r : MeteredRun d.v d.H x y (Gyro.epsVac/a^2) P P₀ R N Q L s rate d.W C Λ tol)

/-- SI conduction current through the half-plane z₀ > 0, z₁ = η.
The measured reading takes a Lebesgue mean in η. -/
def physicalPlane (t η : ℝ) :=
  plane (fun z => if 0 < z 0 then DiluteMaxwell.current a r t z 1 else 0) η

/-- Physical electric-displacement flux through the same half-plane,
restricted to the conducting vessel as in the auxiliary measurement. -/
def displacementPlane (t η : ℝ) :=
  plane (fun z => if 0 < z 0 then
    Gyro.epsVac * ((DiluteMaxwell.vessel a Λ d.W).indicator (DiluteMaxwell.electric a r t) z) 1
      else 0) η

/-- Endpoints are in physical metres and time is in physical seconds. -/
def physicalMean (l u t : ℝ) :=
  (∫ η in Ioo l u, physicalPlane r t η) / (u-l)

def displacementAverage (l u t : ℝ) :=
  (∫ η in Ioo l u, displacementPlane r t η) / (u-l)

private theorem slice_scale (w : ℝ) (x : Cone.Tangent) (η : ℝ) :
    Conduction.slice (w • x,w * η) = w • Conduction.slice (x,η) := by
  ext i
  fin_cases i <;> rfl

theorem plane_scale (ha : 0 < a) (η : ℝ) (F : Space → ℝ) :
    plane (fun z => F ((a^2)⁻¹ • z)) η = a^4 * plane F ((a^2)⁻¹*η) := by
  let G := fun x : Cone.Tangent => F (Conduction.slice (x,(a^2)⁻¹*η))
  have e : (fun x => F ((a^2)⁻¹ • Conduction.slice (x,η))) =
      fun x : Cone.Tangent => G ((a^2)⁻¹ • x) := by
    funext x
    rw [← slice_scale]
  unfold plane
  rw [e,Measure.integral_comp_smul_of_nonneg volume G _ (hR := by positivity)]
  simp only [Cone.Tangent,finrank_euclideanSpace_fin,← pow_mul,inv_pow,inv_inv,smul_eq_mul,G]

theorem physical_plane_eq (ha : 0 < a) (t η : ℝ) :
    physicalPlane r t η = a^2 * amperes r (t/a^2) ((a^2)⁻¹*η) := by
  have p : 0 < (a^2)⁻¹ := by positivity
  have e : (fun z : Space => if 0 < z 0 then DiluteMaxwell.current a r t z 1 else 0) =
      fun z => (a^2)⁻¹ * Conduction.flow r (t/a^2) ((a^2)⁻¹ • z) := by
    funext z
    simp only [Conduction.flow,DiluteMaxwell.current,DiluteMaxwell.rescale,
      PiLp.smul_apply,smul_eq_mul,mul_pos_iff_of_pos_left p,mul_ite,mul_zero]
  rw [physicalPlane,e,plane,integral_const_mul]
  change (a^2)⁻¹ * plane (fun z => Conduction.flow r (t/a^2) ((a^2)⁻¹ • z)) η = _
  rw [plane_scale ha,Conduction.amperes]
  field_simp

theorem displacement_plane_eq (ha : 0 < a) (t η : ℝ) :
    displacementPlane r t η = a^4 * coulombs r (t/a^2) ((a^2)⁻¹*η) := by
  rw [displacementPlane,coulombs,← plane_scale ha]
  have p : 0 < (a^2)⁻¹ := by positivity
  congr 1
  funext z
  have m : z ∈ DiluteMaxwell.vessel a Λ d.W ↔
      (a^2)⁻¹ • z ∈ Dilation.back (SI.light*Λ) ⁻¹' d.W := Iff.rfl
  simp only [normalD,vesselE,PiLp.smul_apply,smul_eq_mul,mul_pos_iff_of_pos_left p]
  by_cases hz : z ∈ DiluteMaxwell.vessel a Λ d.W
  · rw [indicator_of_mem hz,indicator_of_mem (m.mp hz)]
    simp only [DiluteMaxwell.electric,DiluteMaxwell.rescale,PiLp.smul_apply,smul_eq_mul]
    split <;> ring
  rw [indicator_of_notMem hz,indicator_of_notMem (mt m.mpr hz)]
  simp

end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
