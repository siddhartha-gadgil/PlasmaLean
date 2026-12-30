/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedMaximalSlope

/-! # The scaled detection window and its one-sided derivative bounds -/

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

def cut (a x : ℝ) := ramp ((x-a)/(3*a))

theorem cut_smooth (a : ℝ) : ContDiff ℝ 2 (cut a) :=
  smooth.comp ((contDiff_id.sub (contDiff_const (c:=a))).div_const (3*a))

theorem cut_range (a x : ℝ) : cut a x ∈ Icc (0:ℝ) 1 := range _

theorem cut_one (p : 0 < a) (h : x ≤ a) : cut a x = 1 :=
  low (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by positivity))

theorem cut_zero (p : 0 < a) (h : 4*a ≤ x) : cut a x = 0 :=
  high ((le_div_iff₀ (by positivity : 0 < 3*a)).mpr (by linarith))

theorem cut_deriv (a : ℝ) :
    deriv (cut a) = fun x => slope (pin ((x-a)/(3*a))) * (1/(3*a)) :=
  funext fun x => ((d_ramp _).comp x (((hasDerivAt_id' x).sub_const a).div_const (3*a))).deriv

theorem cut_second (a : ℝ) :
    deriv (deriv (cut a)) = fun x => bend (pin ((x-a)/(3*a))) * (1/(3*a)) * (1/(3*a)) := by
  rw [cut_deriv]
  exact funext fun x => (((d_slope_pin _).comp x
    (((hasDerivAt_id' x).sub_const a).div_const (3*a))).mul_const (1/(3*a))).deriv

theorem cut_flat (p : 0 < a) (h : x ∉ Ioo a (4*a)) :
    deriv (cut a) x = 0 ∧ deriv (deriv (cut a)) x = 0 := by
  rw [cut_second,cut_deriv]
  by_cases k : x ≤ a
  · have j : (x-a)/(3*a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr k) (by positivity)
    simp [pin_low j,slope,bend]
  have v : 4*a ≤ x := le_of_not_gt fun u => h ⟨lt_of_not_ge k,u⟩
  have j : 1 ≤ (x-a)/(3*a) := (le_div_iff₀ (by positivity : 0 < 3*a)).mpr (by linarith)
  simp [pin_high j,slope,bend]

theorem cut_falling (p : 0 < a) (x : ℝ) : deriv (cut a) x ≤ 0 := by
  rw [cut_deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (downhill _) (by positivity)

theorem cut_steep (p : 0 < a) (x : ℝ) : |deriv (cut a) x| ≤ 5/(8*a) := by
  rw [cut_deriv,abs_mul,abs_of_pos (by positivity : 0 < 1/(3*a))]
  exact (mul_le_mul_of_nonneg_right (steep (pinned _)) (by positivity)).trans
    (by field_simp; norm_num)

theorem cut_curved (p : 0 < a) (x : ℝ) : |deriv (deriv (cut a)) x| ≤ 2/(3*a^2) := by
  rw [cut_second,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 1/(3*a))]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (curved (pinned _)) (by positivity)) (by positivity)).trans
    (by field_simp; norm_num)

end Window
end Maximal

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
