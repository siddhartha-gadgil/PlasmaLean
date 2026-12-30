/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedMaximalCurve

/-! # Quantitative derivatives of the scalar cutoff -/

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

theorem pin_low (h : x ≤ 0) : pin x = 0 := by
  rw [pin,max_eq_right h,min_eq_left zero_le_one]

theorem pin_high (h : 1 ≤ x) : pin x = 1 := by
  rw [pin,min_eq_right (le_max_of_le_left h)]

theorem pinned (x : ℝ) : pin x ∈ Icc (0:ℝ) 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩

theorem low (h : x ≤ 0) : ramp x = 1 := by
  norm_num [ramp,pin_low h,blend]

theorem high (h : 1 ≤ x) : ramp x = 0 := by
  norm_num [ramp,pin_high h,blend]

theorem downhill (x : ℝ) : slope x ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)

theorem falling : Antitone ramp :=
  antitone_of_hasDerivAt_nonpos d_ramp (fun _ => downhill _)

theorem range (x : ℝ) : ramp x ∈ Icc (0:ℝ) 1 := by
  constructor
  · exact ((high (le_max_right x 1)).symm.le).trans (falling (le_max_left _ _))
  exact (falling (min_le_left x 0)).trans (low (min_le_right _ _)).le

theorem steep (h : x ∈ Icc (0:ℝ) 1) : |slope x| ≤ 15/8 := by
  have i := mul_nonneg h.1 (sub_nonneg.mpr h.2)
  have j : x*(1-x) ≤ 1/4 := by nlinarith only [sq_nonneg (x-1/2)]
  rw [abs_of_nonpos (downhill _),slope]
  nlinarith only [pow_le_pow_left₀ i j 2]

theorem curved (h : x ∈ Icc (0:ℝ) 1) : |bend x| ≤ 6 := by
  let y := |1-2*x|
  have v : 0 ≤ y := abs_nonneg _
  have j : y ≤ 1 := abs_le.mpr ⟨by linarith [h.2],by linarith [h.1]⟩
  have w : 4*(x*(1-x)) = 1-y^2 := by
    unfold y
    rw [sq_abs]
    ring
  rw [bend,abs_mul,abs_mul,abs_of_nonneg (mul_nonneg h.1 (sub_nonneg.mpr h.2)),
    abs_of_neg (by norm_num : (-60:ℝ) < 0)]
  change -(-60)*(x*(1-x))*y ≤ 6
  nlinarith only [congrArg (· * y) w,
    mul_nonneg (sq_nonneg (y-4/7)) (show 0 ≤ y+8/7 by positivity),j]

end Window
end Maximal

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
