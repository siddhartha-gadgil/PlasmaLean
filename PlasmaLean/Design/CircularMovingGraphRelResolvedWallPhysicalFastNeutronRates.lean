/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronSensors

/-! # The charged transfer operators ignore the exiting neutral population -/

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

namespace WallPhysical
open Occupation.Variable Orbit

namespace Fast
open RelFiber
open Kernel.Local
namespace SameGas
variable {u v : Cell} (h : SameGas u v)
include h

theorem block (a : Transfer.Block) (j : a.src ≠ 5) : a.raw u = a.raw v := by
  have m : a.take u =ᵐ[Species.μ] a.take v := by
    have c := h.clipped a.M
    unfold SameGas at c
    filter_upwards [c] with y e
    by_cases i : y.1 = a.src
    · rw [Block.take,Block.take,e (i ▸ j)]
    · simp only [Block.take,Block.mask,Reaction.place,ite_eq_right i,zero_mul]
  have l : a.loss u = a.loss v :=
    Lp.ext ((a.loss_eq u).trans (m.trans (a.loss_eq v).symm))
  have n : a.count u = a.count v := integral_congr_ae m
  rw [Block.raw,Block.raw,l,n]

variable (s : Sensors) (b : Calibrated) (P : Parameters) (t : ℝ)

theorem alpha : (s.alphaRate b).signed t u = (s.alphaRate b).signed t v := by
  have c : (s.alphaRate b).val t u = (s.alphaRate b).val t v :=
    congrArg (fun z : ℝ => 3*z) (h.gate s.v b t)
  rw [Rate.signed,Rate.signed,c,h.block _ (by change (4:Fin 6) ≠ 5; norm_num)]

theorem cold : (s.coldRate b P).signed t u = (s.coldRate b P).signed t v := by
  have c : (s.coldRate b P).val t u = (s.coldRate b P).val t v := by
    change (s.v.gate b).value t u * s.v.withdrawn b (s.w.Pc b P) u /
      (s.v.eStar 0.6 u * (s.v.mean b 0.6 u - b.low.energy)) =
      (s.v.gate b).value t v * s.v.withdrawn b (s.w.Pc b P) v /
      (s.v.eStar 0.6 v * (s.v.mean b 0.6 v - b.low.energy))
    simp only [Window.withdrawn,h.gate s.v b t,h.radiation s.v b,h.controller s.w b P,
      h.floor s.v,h.mean s.v b]
  rw [Rate.signed,Rate.signed,c,h.block _ (by change (2:Fin 6) ≠ 5; norm_num)]

theorem hot : (s.hotRate b).signed t u = (s.hotRate b).signed t v := by
  have c : (s.hotRate b).val t u = (s.hotRate b).val t v := by
    change (s.v.gate b).value t u * s.w.De u /
      (s.v.eStar 0.6 u * (b.high.energy - s.v.mean b 0.6 u)) =
      (s.v.gate b).value t v * s.w.De v /
      (s.v.eStar 0.6 v * (b.high.energy - s.v.mean b 0.6 v))
    rw [h.gate s.v b t,h.deposit s.w,h.floor s.v,h.mean s.v b]
  rw [Rate.signed,Rate.signed,c,h.block _ (by change (2:Fin 6) ≠ 5; norm_num)]

end SameGas
end Fast
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
