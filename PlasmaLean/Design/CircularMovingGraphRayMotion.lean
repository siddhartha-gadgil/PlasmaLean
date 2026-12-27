/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphMaterialPressure

/-! # Recovery of the displacement from the graph along each ray -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace

/-- Agreement with a linear graph near the origin fixes the ambient displacement
on the face in every parameter direction. -/
theorem ray_motion (i : CurvedFace) (D : SurfacePair →ₗ[ℝ] (Space → Space))
    (σ : SurfacePair →L[ℝ] ScalarModes)
    (h : ∀ᶠ x in 𝓝 (0 : SurfacePair), ∀ q, i.toTestFace.map q + D x (i.toTestFace.map q) =
      i.chart (synthesis 19 (σ x)) q) :
    ∀ d q, D d (i.toTestFace.map q) = i.velocity (synthesis 19 (σ d)) q := by
  intro d q
  have t : Tendsto (fun r : ℝ => r • d) (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous (fun r : ℝ => r • d) := continuous_id.smul continuous_const
    simpa using (c.continuousWithinAt (x := (0 : ℝ)) (s := Ioi 0)).tendsto
  have p : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,e⟩ := (p.and (t.eventually h)).exists
  have a := e q
  rw [map_smul,Pi.smul_apply,map_smul,i.cell_motion (by norm_num : 4 ≤ 19),
    Pi.add_apply,Pi.smul_apply] at a
  have b := add_left_cancel a
  rw [← inv_smul_smul₀ hr.ne' (D d (i.toTestFace.map q)),b,inv_smul_smul₀ hr.ne']

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
