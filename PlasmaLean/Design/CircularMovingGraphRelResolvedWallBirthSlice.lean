/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallBirthBound
public import PlasmaLean.Design.CircularMovingGraphRelOperationSources

/-! # SI source slices, including exact balance at electron resets -/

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
namespace WallBirth
variable {a : Calibrated} {P : Parameters} {C L : ℝ} {u : Cell} {i : Fin 6}


variable {W D : Set Space} {s : SI.System W} {z : ℝ → Space → Cell}
    {T U : ℝ} {R : ℝ} {f : Species.Momentum → ℝ} {g : Space → ℝ}


theorem integral_slice (h : Spatial.Matches R i (fun y => 10^20*f y) g)
    (m : Integrable (fun p => f (i,p))) :
    (∫⁻ p, ENNReal.ofReal (g p) ∂PhaseMoment.cap R) =
      ENNReal.ofReal (10^20 * (∫ p, max (f (i,p)) 0)) := by
  rw [PhaseMoment.cap,← lintegral_indicator measurableSet_ball,← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal (m.pos_part.const_mul _)
      (ae_of_all _ (fun _ => mul_nonneg (by positivity) (le_max_right _ _)))]
  apply lintegral_congr_ae
  filter_upwards [h] with p e
  change 10^20*f (i,p) = (ball (0:Space) R).indicator g p at e
  rw [mul_max_of_nonneg _ _ (by positivity : (0:ℝ) ≤ 10^20),mul_zero,e]
  by_cases a : p ∈ ball (0:Space) R
  · rw [indicator_of_mem a,indicator_of_mem a]
    simp
  simp [indicator_of_notMem a]

theorem neg_slice (h : Spatial.Matches R i (fun y => 10^20*f y) g) :
    Spatial.Matches R i (fun y => 10^20*(-f y)) (fun p => -g p) := by
  filter_upwards [h] with p e
  rw [mul_neg,e]
  by_cases b : p ∈ ball (0:Space) R <;> simp [b]

theorem balanced_slice (h : Spatial.Matches R i (fun y => 10^20*f y) g)
    (m : Integrable (fun p => f (i,p))) (q : (∫ p, f (i,p)) = 0) :
    (∫⁻ p, ENNReal.ofReal (g p) ∂PhaseMoment.cap R) =
      ∫⁻ p, ENNReal.ofReal (-g p) ∂PhaseMoment.cap R := by
  rw [integral_slice h m,integral_slice (f:=fun y => -f y) (neg_slice h) m.neg]
  have a : (∫ p, max (f (i,p)) 0) - (∫ p, max (-f (i,p)) 0) = 0 := by
    have n : Integrable (fun p => -f (i,p)) := m.neg
    rw [← integral_sub m.pos_part n.pos_part]
    refine Eq.trans ?_ q
    apply integral_congr_ae
    filter_upwards with p
    exact posPart_sub_negPart (f (i,p))
  rw [sub_eq_zero.mp a]

end WallBirth
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
