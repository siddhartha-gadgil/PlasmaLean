/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditWinding

/-! # Finite energy minimum with a fixed vessel and the unit reference circle -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank

open WallPath.Nonlinear Stress Metric
open Liouville PlasmaLean.Design.ShapedWallSheet

open CurvedFace

/-- Finite comparison at arbitrary target size for the actual wall charts. -/
def FiniteComparison (μ p q : ℝ) : WallConclusion := fun v H i o Ψ W C =>
    ∀ ε : ℝ, 0 < ε → ∃ δ > (0:ℝ), ∀ f g : Label,
      FiniteLift.Regular f → FiniteLift.Regular g → Reduced.distance f g ≤ δ →
      ∃ X Φ, Motion i o Ψ W f g X Φ ∧ Size X 1 ∧ Size X ε ∧
        WallPath.Nonlinear.TrialBound v H X μ p q W f g i o C

/-- Corrected frames, non-axisymmetric field strength and ideal data
with one fixed vessel, clear of all the closed tubes. -/
theorem coil_wall_fixed (μ p q τ b : ℝ) (hp : 0 < μ) (pq : q < p)
    (qh : 0 < q) (pt : 0 < τ) (pb : 0 < b) :
    VesselFamily μ p q τ b (FiniteComparison μ p q) := by
  apply vessel_family μ p q τ b hp pq qh pt pb
  intro K l j A B D E v H i o Ψ W U V Z C u _ _ _ _ _ pe
  exact Reduced.trial_charts u hp.le (qh.trans pq).le qh.le pe


end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
