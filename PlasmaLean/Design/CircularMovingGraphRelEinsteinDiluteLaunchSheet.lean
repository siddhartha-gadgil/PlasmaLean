/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinDiluteLaunchCeiling
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarColumns

/-! # Physical magnetic sheet current at the two interfaces -/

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

open Conduction.PlanarResponse
namespace LaunchSI

variable {Ψ : Space ≃ₜ Space} {i : CurvedFace} {R z : ℝ → ℝ → ℝ}
  {σ : ℝ} {F G : Space → Space}

/-- Ampères per metre from the one-sided magnetic traces, with normal
directed from the inner material to the outer one. This is the magnetostatic
source of the launch jump, not a kinetic population after release. -/
def sheet (a : ℝ) (Ψ : Space ≃ₜ Space) (i : CurvedFace)
    (F G : Space → Space) (q : AnglePoint) : Space :=
  let x := movedPoint Ψ i q
  (permeability Gyro.epsVac)⁻¹ • cross (outward Ψ i q) (strength a • G x - strength a • F x)

/-- Current through the physical meridian, oriented by increasing
longitude. The line element scales by the full physical length. -/
def sheetCut (a Λ : ℝ) (Ψ : Space ≃ₜ Space) (i : CurvedFace)
    (F G : Space → Space) (φ : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..2*Real.pi, size a Λ * ‖poloidal Ψ i (s,φ)‖ *
    ⟪sheet a Ψ i F G (s,φ),secondAxis Ψ i (s,φ)⟫

theorem current_multiplier (ha : 0 < a) (Λ : ℝ) :
    size a Λ * strength a / permeability Gyro.epsVac = factor a Λ / pulsePermeability := by
  have h := magnetic_positive Gyro.eps_pos
  have p := pulsePermeability_pos
  rw [strength,← magnetic_match Gyro.eps_pos,factor,unit_eq ha]
  field_simp

/-- The *density* falls by 1/a, independently of the increasing lengths. -/
theorem sheet_scaling (a : ℝ) (Ψ : Space ≃ₜ Space) (i : CurvedFace)
    (F G : Space → Space) (q : AnglePoint) :
    sheet a Ψ i F G q = a⁻¹ • sheet 1 Ψ i F G q := by
  simp only [sheet,strength,div_one,← smul_sub,cross_smul_right,smul_smul]
  congr 1
  ring

private theorem gram (b a v w : Space) :
    ⟪cross b a,cross v w⟫ = ⟪b,v⟫ * ⟪a,w⟫ - ⟪b,w⟫ * ⟪a,v⟫ := by
  simp [cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
  ring

theorem sheet_period (ha : 0 < a) (Λ : ℝ)
    (r : RegularMove Ψ) (e : EmbeddedTorus R z) (m : movedPoint Ψ i = torusMap R z)
    (o : Oriented Ψ i (torusMap R z) σ)
    (f : ∀ q, ContinuousAt F (torusMap R z q)) (g : ∀ q, ContinuousAt G (torusMap R z q))
    (φ : ℝ) :
    sheetCut a Λ Ψ i F G φ =
      -σ * (factor a Λ / pulsePermeability) *
      (meridional (torusMap R z) G φ - meridional (torusMap R z) F φ) := by
  have h (s : ℝ) :
      size a Λ * ‖poloidal Ψ i (s,φ)‖ * ⟪sheet a Ψ i F G (s,φ),secondAxis Ψ i (s,φ)⟫ =
      (factor a Λ / pulsePermeability) * (column Ψ i G φ s 0 - column Ψ i F φ s 0) := by
    let q := (s,φ)
    obtain ⟨_,_,n,c,_⟩ := frame r i e m q
    change size a Λ * ‖poloidal Ψ i q‖ * ⟪sheet a Ψ i F G q,secondAxis Ψ i q⟫ =
      (factor a Λ / pulsePermeability) *
        (‖poloidal Ψ i q‖ * ⟪G (movedPoint Ψ i q), firstAxis Ψ i q⟫ -
         ‖poloidal Ψ i q‖ * ⟪F (movedPoint Ψ i q), firstAxis Ψ i q⟫)
    simp only [sheet,secondAxis,real_inner_smul_left,gram,real_inner_self_eq_norm_sq,n,
      real_inner_comm (firstAxis Ψ i q) (outward Ψ i q),c,zero_mul,sub_zero,inner_sub_left,
      ← current_multiplier ha]
    ring
  have eq : sheetCut a Λ Ψ i F G φ = (factor a Λ / pulsePermeability) *
      (circulation (column Ψ i G φ) - circulation (column Ψ i F φ)) := by
    unfold sheetCut
    simp_rw [h]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (read_column e m o _ g) (read_column e m o _ f)]
    rfl
  rw [eq,column_period e m o,column_period e m o]
  ring

end LaunchSI

end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
