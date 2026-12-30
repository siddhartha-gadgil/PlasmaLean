/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedMaximalClamp

/-! # The C² quintic cutoff at unit scale -/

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

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic
open MeasureTheory.Measure
namespace Maximal
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}
    {T : Set ℝ} {δ a b t : ℝ}

open Gross.Tree Gross.Transition
variable {u : Gross.Transition.Jet Gross.Tree.Kinetic.State} {r c : ℝ}

variable {g : Gross.Tree.Kinetic.State → ℝ}

namespace Window
variable {f g' : ℝ → ℝ} {x s : ℝ}

def blend (x : ℝ) := 1-10*x^3+15*x^4-6*x^5

def slope (x : ℝ) := -30*(x*(1-x))^2

def bend (x : ℝ) := -60*(x*(1-x))*(1-2*x)

def pin (x : ℝ) := min (max x 0) 1

def ramp (x : ℝ) := blend (pin x)

theorem d_blend (x : ℝ) : HasDerivAt blend (slope x) x := by
  have d := hasDerivAt_id' x
  have h := (((hasDerivAt_const x (1:ℝ)).sub ((d.pow 3).const_mul 10)).add
    ((d.pow 4).const_mul 15)).sub ((d.pow 5).const_mul 6)
  convert h using 1
  all_goals simp [blend,slope,funext_iff]
  ring

theorem d_slope (x : ℝ) : HasDerivAt slope (bend x) x := by
  have d := hasDerivAt_id' x
  have h := ((d.mul (d.const_sub 1)).pow 2).const_mul (-30)
  convert h using 1
  all_goals simp [slope,bend,funext_iff]
  ring

theorem d_ramp (x : ℝ) : HasDerivAt ramp (slope (pin x)) x :=
  left (right d_blend (by norm_num [slope])) (by norm_num [slope]) x

theorem d_slope_pin (x : ℝ) :
    HasDerivAt (fun t => slope (pin t)) (bend (pin x)) x :=
  left (right d_slope (by norm_num [bend])) (by norm_num [bend]) x

theorem ramp_deriv : deriv ramp = fun x => slope (pin x) :=
  funext fun x => (d_ramp x).deriv

theorem slope_deriv : deriv (fun x => slope (pin x)) = fun x => bend (pin x) :=
  funext fun x => (d_slope_pin x).deriv

theorem smooth : ContDiff ℝ 2 ramp := by
  change ContDiff ℝ (1+1) ramp
  refine contDiff_succ_iff_deriv.mpr ⟨fun x => (d_ramp x).differentiableAt,by norm_num,?_⟩
  rw [ramp_deriv]
  refine contDiff_one_iff_deriv.mpr ⟨fun x => (d_slope_pin x).differentiableAt,?_⟩
  rw [slope_deriv]
  unfold bend pin
  fun_prop

end Window
end Maximal

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
