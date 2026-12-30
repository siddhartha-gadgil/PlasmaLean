/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationGraph

/-! # Agreement of the open-cell pressure formula and the calibrated energy identity -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Calibration
open Audit
open scoped Classical ENNReal NNReal
open FiniteLift WallVacuum

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
    {V : Space → Space} {Φ : Space ≃ₜ Space} {h γ : ℝ}


open Geometry

private theorem remove_closure {P Q : Set Space} (t : closure P =ᵐ[volume] P) :
    Q \ P =ᵐ[volume] Q \ closure P := by
  filter_upwards [t] with x hx
  simp only [Set.mem_sdiff,hx]

include u

/-- The open cells used to state the curvature formula have exactly the
pressure terms of the calibration identity, even at a non-normal lift. -/
theorem Fields.placed (a : Fields v H W) {d : Custom.Bands Ψ i o W} {f g : Label}
    (sf : Small d.first f) (sg : Small d.second g)
    (keep : Φ '' W = W)
    (left : Φ '' core v.R v.z = body (core v.R v.z) d.first f)
    (right : Φ '' core v.S v.w = body (core v.S v.w) d.second g) :
    -a.changeOfRegion Φ μ p q = a.volume μ p q (core v.R v.z) (core v.S v.w) -
      a.volume μ p q (body (core v.R v.z) d.first f) (body (core v.S v.w) d.second g) := by
  unfold Fields.changeOfRegion difference Fields.volume volumeTerms
  rw [image_sdiff Φ.injective,image_sdiff Φ.injective,keep,left,right,
    setIntegral_congr_set (remove_closure (body_ae (inner_solid u) sf)),
    setIntegral_congr_set (remove_closure (body_ae (outer_solid u) sg)),
    setIntegral_congr_set (remove_closure (solid_ae (inner_solid u))),
    setIntegral_congr_set (remove_closure (solid_ae (outer_solid u)))]
  ring

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
