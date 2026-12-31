/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveProfile

/-! # Second order control of the free field at launch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior
open Average
namespace Release
variable {a : Fin 6 → ℝ} {K₀ C : ℝ} {H : Species.Phase → ℝ}

theorem entry_graph (d : Loaded b W S w Λ) :
    ∃ B : MaxwellGroup.State, Graph (entry d) B := by
  have z := physical_smooth v d.width d.length
  have c : ContDiff ℝ ∞ (fderiv ℝ (Traces.physical v w Λ)) :=
    z.fderiv_right (by simp)
  have y : ContDiff ℝ ∞ (fieldCurl (Traces.physical v w Λ)) := by
    have a (i j : Fin 3) : ContDiff ℝ ∞ (fun z =>
        (fderiv ℝ (Traces.physical v w Λ) z (coordVec i)) j) :=
      contDiff_euclidean.mp (c.clm_apply (contDiff_const (c:=coordVec i))) j
    apply contDiff_euclidean.mpr
    intro i
    fin_cases i
    · exact (a 1 2).sub (a 2 1)
    · exact (a 2 0).sub (a 0 2)
    exact (a 0 1).sub (a 1 0)
  obtain ⟨A,B,h,j,_,_⟩ := probe_graph injection y (compact_curl d) (subset_univ _)
  have e : entry d = A := by
    apply Lp.ext
    filter_upwards [entry_ae d,j] with z u w
    exact u.trans w.symm
  exact ⟨B,e.symm ▸ h⟩

theorem tangent_error {U V B : MaxwellGroup.State}
    (a : Graph U V) (b : Graph V B) (p : 0 ≤ t) :
    ‖(MaxwellGroup.free t U - U) - t • V‖ ≤ ‖B‖ * t * t := by
  have h (u : ℝ) (i : u ∈ Ico 0 t) : ‖MaxwellGroup.free u V - V‖ ≤ ‖B‖*t := by
    have z := norm_image_sub_le_of_norm_deriv_le_segment'
      (f:=fun y => MaxwellGroup.free y V) (f':=fun y => MaxwellGroup.free y B)
      (a:=0) (b:=t) (C:=‖B‖) (fun y _ => (b.derivative y).hasDerivWithinAt)
      (fun y _ => (MaxwellGroup.free y).norm_map B |>.le) u (Ico_subset_Icc_self i)
    rw [free_zero,sub_zero] at z
    exact z.trans (mul_le_mul_of_nonneg_left i.2.le (norm_nonneg _))
  have j := norm_image_sub_le_of_norm_deriv_le_segment'
    (f:=fun y => MaxwellGroup.free y U - y • V) (f':=fun y => MaxwellGroup.free y V - V)
    (a:=0) (b:=t) (C:=‖B‖ * t) (fun y _ => by
      simpa only [one_smul] using ((a.derivative y).fun_sub
        ((hasDerivAt_id' y).smul_const V)).hasDerivWithinAt) h t (right_mem_Icc.mpr p)
  rwa [free_zero,zero_smul,sub_zero,sub_zero,sub_right_comm] at j

theorem quadratic (d : Loaded b W S w Λ) :
    ∃ A > (0:ℝ), ∀ t ≥ (0:ℝ),
      ‖freeState d t - field v d.width d.length - t • entry d‖ ≤ A * t * t := by
  obtain ⟨B,k⟩ := entry_graph d
  refine ⟨‖B‖+1,by positivity,fun t ht => ?_⟩
  exact (tangent_error (launch_graph d).choose_spec.1 k ht).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) ht) ht)

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
