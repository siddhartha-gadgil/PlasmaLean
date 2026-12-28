/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionMagneticPhase

/-! # A parametrization-independent period bound from surface coverage -/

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

namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic

open Metric Axis

open Real CoilControl.SmoothBoundary Fields.QSRank

/-- The covering radius and a pointwise trace bound control the
period per radian. The estimate is independent of angle derivatives
and the location of poorly conditioned parametrizations. -/
theorem Covered.period {A b : ℝ → ℝ → ℝ} {K : ℝ≥0} {M c : ℝ} {g : AnglePoint → ℝ}
    (cov : Covered K (range (torusMap A b))) (o : EmbeddedTorus A b) (pm : 0 < M)
    (px : ∀ q, g (q + (2*π,0)) = g q)
    (pt : ∀ q, g (q + (0,2*π)) = g q + c*(2*π))
    (dg : ∀ q, ∃ v : Space →L[ℝ] ℝ, ‖v‖ ≤ M ∧
      HasFDerivAt g (v.comp (fderiv ℝ (torusMap A b) q)) q) :
    |c| ≤ M * K * (2*π) := by
  by_cases z : c = 0
  · rw [z,abs_zero]
    positivity
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun q =>
    ((dg q).choose_spec.2).continuousAt
  obtain ⟨f,p,e,d⟩ := phase_detect o cg z px pt
  have loc (x) (hx : x ∈ range (torusMap A b)) : ∀ᶠ y in 𝓝 x,
      y ∈ range (torusMap A b) → |f y - f x| ≤ 2*M * dist y x := by
    obtain ⟨q,rfl⟩ := hx
    obtain ⟨v,lo,h⟩ := dg q
    exact potential_slope o q v h pm lo (fun u => d u q)
  have m := cov.oscillation (by positivity) loc (mem_range_self 0) (mem_range_self p)
  rw [e] at m
  linarith only [m]

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
