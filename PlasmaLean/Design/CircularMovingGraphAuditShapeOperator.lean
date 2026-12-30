/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditShapeDetection

/-! # Symmetry of the actual height derivative on both faces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped Interval
namespace ShapeAudit

open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PhaseData Stress Metric Persist RotationSeries
open Frequency CoilControl.SmoothBoundary CurvedFace ShapeDerivative TraceProduct
open scoped RealInnerProductSpace ContDiff

variable {i o : CurvedFace} {h k : Label} {K : Set Space} [CompactSpace ↥K]
  {n : ℕ} {μ : ℝ}

variable {l p q : ℝ} {j : loopSpan K n μ}

structure Region (i o : CurvedFace) : Prop where
  oi : i.Outward (core i.R i.z)
  oo : o.Outward (core o.R o.z)
  ci : IsCompact (closure (core i.R i.z))
  co : IsCompact (closure (core o.R o.z))
  nest : closure (core i.R i.z) ⊆ core o.R o.z

namespace Region

variable (e : Region i o)
include e in
theorem axis : circle 0 ∈ core i.R i.z := by
  obtain ⟨δ,pδ,go⟩ := e.oi
  exact mem_pathComponentIn_self
    (pathComponentIn_nonempty_iff.mp ⟨_,(go _ ⟨half_pos pδ,half_lt_self pδ⟩ 0).1⟩)

def shape (x : Pair) :=
  spectral_shape i o e.oi e.oo e.ci e.co e.nest (le_refl 19) x

def Rows (L : Pair →L[ℝ] Pair) :=
  ∀ x, synthesis 18 (L x).1 = shapeRow i (synthesis 19 x.1) (e.shape x).innerSide.Y
      (e.shape x).shell.Y ∧
    synthesis 18 (L x).2 = shapeRow o (synthesis 19 x.2) (e.shape x).shell.Y (e.shape x).outside.Y

theorem symmetric {L : Pair →L[ℝ] Pair} (f : e.Rows L) (l : ℝ) (x g : Pair) :
    areaPair i o l x (L g) = areaPair i o l g (L x) :=
  weighted_symm e.oi e.oo e.axis e.ci e.co e.nest
    (fun x y => areaPair i o l x y) L
    (fun x => synthesis 19 x.1) (fun x => synthesis 19 x.2)
    (fun y => synthesis 18 y.1) (fun y => synthesis 18 y.2)
    (fun x => synthesis_continuous (by norm_num) x.1)
    (fun x => synthesis_continuous (by norm_num) x.2) l (fun _ _ => rfl)
    (fun x => ⟨e.shape x,f x⟩) x g

end Region

end ShapeAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
