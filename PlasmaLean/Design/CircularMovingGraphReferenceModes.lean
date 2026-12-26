/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphScale

/-! # Spectral values on the reference interfaces -/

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
open AmbientShift
open scoped ContDiff

open Metric


open Frequency



theorem reference_modes (i : CurvedFace) (p : ∀ a b, 0 < i.R a b)
    {B : Space → Space} (b : (∀ q, B (i.toTestFace.map q) = i.X (i.toTestFace.map q)) ∨
      (∀ q, B (i.toTestFace.map q) = i.Y (i.toTestFace.map q))) :
    ∃ y : VectorModes, ∀ q, (spectralTrace (s := 18) (by norm_num)).field q y =
      B (i.toTestFace.map q) := by
  obtain ⟨D,E,_,_,ev⟩ := chart_dual i p
  obtain ⟨u,hu⟩ := tangent_spectral i (1,0) b
  obtain ⟨v,hv⟩ := tangent_spectral i (0,1) b
  refine ⟨rebuild D E 0 u v,?_⟩
  have e := ev.self_of_nhds (B ∘ i.toTestFace.map) u v
  rw [i.chart_zero (s := 19) (by norm_num)] at e
  refine e (fun q => ?_) (congrFun hu) (congrFun hv)
  rcases b with a|a
  · exact ⟨i.U q,(i.components.1 q).trans (a q).symm⟩
  exact ⟨i.V q,(i.components.2 q).trans (a q).symm⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
