/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationExterior

/-! # Closed extensions and regularity up to all three boundaries at the selected winding -/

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
    {A M G F : VectorModes} {H : Space → Space}
    {v : TraceVacuum l j (evaluated A) (evaluated M) (evaluated G) (evaluated F)} (u : WallData v H μ p q b i o U J D W Ψ C)

include u

/-- Every selected field has a global C³ representative agreeing throughout
its closed cell and a separate C² closed extension preserving the first jet. -/
theorem complete :
    CollarField.Complete (core v.R v.z) v.F ∧
    CollarField.Complete (core v.S v.w \ core v.R v.z) v.G ∧
    CollarField.Complete (W \ core v.S v.w) (H + v.correction.Y) := by
  obtain ⟨d⟩ := Custom.available u
  exact ⟨CollarField.inner u d,CollarField.middle u d,CollarField.outer u d⟩

/-- The pressure and wall data alone supply all the local regularity
and closed extensions used in the energy identity. -/
theorem extension :
    Nonempty (Fields v H W) ∧
    ContDiffOn ℝ 3 v.F (closure (core v.R v.z)) ∧
    ContDiffOn ℝ 3 v.G (closure (core v.S v.w \ core v.R v.z)) ∧
    ContDiffOn ℝ 3 (H + v.correction.Y) (closure (W \ core v.S v.w)) := by
  obtain ⟨a,c,d⟩ := complete u
  obtain ⟨X,x⟩ := a.closed
  obtain ⟨Y,y⟩ := c.closed
  obtain ⟨Z,z⟩ := d.closed
  exact ⟨⟨⟨X,Y,Z,x,y,z⟩⟩,a.regular,c.regular,d.regular⟩

/-- A fixed choice, independent of the subsequent motion and test fields. -/
def actual (w₀ : WallData v H μ p q b i o U J D W Ψ C) : Fields v H W := Classical.choice (extension w₀).1

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
