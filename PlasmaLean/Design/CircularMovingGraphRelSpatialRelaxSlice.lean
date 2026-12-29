/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxProjection

/-! # Localizing the tube Jacobian to an edge slab -/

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
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Relaxation

open Conduction Conduction.PlanarResponse Conduction.PlanarResponse.Opening
open Fields.QSRank CoilControl
open scoped Topology
variable {Ψ : Space ≃ₜ Space} {j : CurvedFace}

local instance : IsFiniteMeasure angles := by unfold angles; infer_instance
local instance (R : ℝ) : IsFiniteMeasure (volume.restrict (normalBox R)) := by
  rw [normalBox_measure]
  infer_instance

variable {R H δ Λ e b B : ℝ}

def sliceZone (Ψ : Space ≃ₜ Space) (j : CurvedFace) (b e : ℝ) :=
  {z : BoxPoint | |movedPoint Ψ j z.2 1-b| ≤ 2*e}

theorem sliceZone.meas (a : PhysicalFace Ψ j) (b e : ℝ) :
    MeasurableSet (sliceZone Ψ j b e) := by
  have k := a.point
  refine (isClosed_le ?_ continuous_const).measurableSet
  fun_prop

def tubeBound (Ψ : Space ≃ₜ Space) (j : CurvedFace) (B : ℝ) :=
  ∀ z ∈ Icc (-1:ℝ) 1 ×ˢ angularCell, ‖tubeJac Ψ j z‖ ≤ B

theorem slice_integral (a : PhysicalFace Ψ j) (bd : tubeBound Ψ j B) (pb : 0 ≤ B)
    (pl : 0 < Λ) (l : R ≤ Λ) (p : R/Λ ≤ e) (b : ℝ) :
    (∫ z in normalBox R, tubeJac Ψ j (z.1/Λ,z.2) *
      (edge Λ b e).indicator (fun _ => (1:ℝ)) (normalTube Ψ j Λ z))
      ≤ (volume.restrict (normalBox R)).real (sliceZone Ψ j b e) * B := by
  let μ := volume.restrict (normalBox R)
  have t := sliceZone.meas a b e
  have m := integral_indicator_const (μ:=μ) B t
  rw [smul_eq_mul] at m
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs,← m]
  refine norm_integral_le_of_norm_le ((integrable_const _).indicator t) ?_
  filter_upwards [ae_restrict_mem (normalBox_meas R)] with z hz
  by_cases u : normalTube Ψ j Λ z ∈ edge Λ b e
  · have i : z ∈ sliceZone Ψ j b e := pull_edge a pl hz p u
    rw [indicator_of_mem u,indicator_of_mem i,mul_one]
    have v : |z.1/Λ| ≤ 1 := by
      rw [abs_div,abs_of_pos pl,div_le_iff₀ pl,one_mul]
      exact (abs_le.mpr hz.1).trans l
    exact bd _ ⟨abs_le.mp v,turnBox_sub hz.2⟩
  · rw [indicator_of_notMem u,mul_zero,norm_zero]
    exact indicator_nonneg (fun _ _ => pb) _

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
