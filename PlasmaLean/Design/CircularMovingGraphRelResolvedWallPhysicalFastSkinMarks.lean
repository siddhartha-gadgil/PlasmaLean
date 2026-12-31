/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastSkinScale
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitLayerVolume
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitPairFit

/-! # Physical volume bounds for both launch tori and the pressure interfaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Rel.Mild Kernel
open Mild.Pulse Mild.Pulse.Discrepancy.Exterior Mild.Pulse.Exterior
open Mollifier
open scoped Classical
namespace Resolved
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Forms Contract Design.RationalStellarator PolynomialField Vacuum Fields.QSRank
namespace WallPhysical.Fast.Skin
variable {τ β : ℝ}


open Orbit
variable {R Z : ℝ → ℝ → ℝ} {ℓ : ℝ}

theorem torus (e : EmbeddedTorus R Z) :
    Linear (Set.range (Forms.torusMap R Z)) := of_layer (torus_layer e)

/-- The two physical marks, without any smallness or clearance assumption
on the preparation. The choice in metres is ℓ = light speed times Λ. -/
theorem marks (v : Device τ β) (p : 0 < ℓ) :
    Linear (expand ℓ (firstMark v)) ∧ Linear (expand ℓ (secondMark v)) :=
  ⟨(torus v.pair.one.emb).scaled p,(torus v.pair.two.emb).scaled p⟩

theorem torus_image (e : EmbeddedTorus R Z) (p : 0 < ℓ) :
    Linear (Set.range (ℓ • Forms.torusMap R Z)) := by
  have h : Set.range (ℓ • Forms.torusMap R Z) =
      (fun x : Space => ℓ • x) '' Set.range (Forms.torusMap R Z) := by
    ext z
    exact ⟨fun ⟨t,b⟩ => ⟨_,⟨t,rfl⟩,b⟩,fun ⟨_,⟨t,rfl⟩,b⟩ => ⟨t,b⟩⟩
  rw [h,Dilation.scaled_region p]
  exact (torus e).scaled p

theorem interfaces (v : Device τ β) (p : 0 < ℓ) :
    Linear (expand ℓ (faces v)) := by
  obtain ⟨a,C,k,j,g⟩ := band_volume v
  apply Linear.scaled _ p
  refine ⟨a,k,C,j,?_⟩
  intro r s
  exact ⟨g s,by
    have h := (LaunchStress.faces_compact v).isBounded.thickening (δ:=r)
    exact h.measure_lt_top.ne⟩

theorem all_targets (v : Device τ β) (p : 0 < ℓ) :
    Linear (expand ℓ (firstMark v) ∪ expand ℓ (secondMark v) ∪ expand ℓ (faces v)) :=
  ((marks v p).1.union (marks v p).2).union (interfaces v p)

end WallPhysical.Fast.Skin
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
