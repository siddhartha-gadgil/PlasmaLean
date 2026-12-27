/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutProjection
public import PlasmaLean.Design.CircularMovingGraphWallVariationFamily

/-! # One ideal wall, a physical measuring grid and a calibrated retained pulse -/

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

/-- The fixed lossless wall for the ideal motion is also the vessel for
the conditional spatial test. The signal horizon R is in physical units. -/
def TestedWall (μ p q b : ℝ) : CoilRequirement := fun v H =>
  ∃ i o U V D W Ψ C, ∃ d : WallData v H μ p q b i o U V D W Ψ C, PlasmaBeta μ p q v H ∧
    WallLinear.Dynamic d ∧ (∀ R, 0 ≤ R → Cuts.Tested (core v.R v.z) (core v.S v.w) W R) ∧
    ∀ f g X Y, PlasmaMotion i o Ψ f g X Y → ContDiff ℝ 2 X → ContDiff ℝ 2 Y →
      ∃ T Φ, WallPath.PhysicalVariation v H i o W Ψ μ p q f g X Y T Φ

/-- Select a common winding and ideal wall with the N-469 pressure
calibration. At all sufficiently large scales the cut and grid measurements
yield a passing history from admissible spatial inputs. Existence of a
spatial kinetic solution supplying those inputs is a separate question. -/
theorem coil_tested_retained (μ τ b : ℝ) (hp : 0 < μ) (pt : 0 < τ) (pb : 0 < b) :
    WithRetention μ τ (TestedWall μ 480652.9902 432587.69118 b) := by
  obtain ⟨C,hc,hd⟩ := variational_wall_choice hp (p := 480652.9902) (q := 432587.69118)
    (by norm_num) (by norm_num) pb
  refine coil_retained_select μ τ hp pt hc ?_
  intro i o l U V D K pl r c cp inside
  obtain ⟨E,near,ok⟩ := hd pl r c cp inside
  refine ⟨E,near,?_⟩
  intro j x y A B G F v H e xi yo pr
  obtain ⟨a,b,S,L,M,W,Ψ,J,d,β,dyn,path⟩ := ok v H e xi yo pr
  exact ⟨a,b,S,L,M,W,Ψ,J,d,β,dyn,fun _ => Cuts.wall_tested d,path⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
