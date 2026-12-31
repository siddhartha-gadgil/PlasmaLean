/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdSI

/-! # A conditional two-millimetre test at twenty metres per reference unit -/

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
open Pulse Pulse.Exterior Column Mollifier
open scoped Pointwise

namespace WallPhysical
namespace Width
variable {τ β c w Λ L M e : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {u : Traces v} {J : Gaps u} {W : Set Space}
    {r R Rₘ C K P q l η : ℝ} {j : Space} {S : Ray.MatrixField}
    {D : ℝ → Ray.MatrixField}
    {a : Preparation} {N : ℝ} {z : Zone a c N}

open InnerProductSpace Mollifier.Residual

open Contract Burn Cuts Mild.Pulse.Spatial
variable {G δ : ℝ} {b : Family J x (chargeUnit Gyro.epsVac) M 10}

theorem twenty_ratio : ((0.002:ℝ)/SI.light)/(20/SI.light) = 0.0001 := by
  norm_num [SI.light]

/-- The finite test for the sign by itself requires only the correction
at this radius. Neither its size estimate nor the current test is asserted
for every device. -/
theorem CurrentPrice.two_mm (j : CurrentPrice J cold 0.0001 0.223)
    (s : v.a.Sharp) (z : Zone v.a c 1)
    (t : Correction J 0.0001 M S) (k : M ≤ 78.125) :
    ∀ p, 0 ≤ launch z (chargeUnit Gyro.epsVac)
      (J.state (0.002/SI.light) (20/SI.light) S) p := by
  have l := light_pos
  have d := radius_sharp z s
  have w : CurrentPrice J cold ((0.002/SI.light)/(20/SI.light)) 0.223 := by rwa [twenty_ratio]
  refine w.sign d (charge_pos (by norm_num [Gyro.epsVac])) (by positivity) (by positivity)
    (by rwa [twenty_ratio]) (by rw [twenty_ratio]; linarith only [k])
    (si_enough d (by norm_num) ?_)
  rw [mul_div_cancel₀ _ l.ne']
  norm_num

/-- This is a sufficient criterion, with all assumptions at the
specified ratio. In particular it still requires fitting the family
and the stress at that ratio. -/
theorem Fixed.two_mm (f : Fixed b W D δ) (s : v.a.Sharp)
    (a : 0.0001 ≤ δ) (k : M ≤ 78.125) (j : CurrentPrice J cold 0.0001 0.223) :
    Nonempty (Loaded b W D (0.002/SI.light) (20/SI.light)) := by
  have t := light_pos
  refine f.at_price (G:=0.223) (radius_sharp x s) (charge_pos (by norm_num [Gyro.epsVac]))
    (by positivity) (by positivity) (by rwa [twenty_ratio])
    (by rw [twenty_ratio]; linarith only [k]) (by rwa [twenty_ratio])
    (si_enough (radius_sharp x s) (by norm_num) ?_)
  rw [mul_div_cancel₀ _ t.ne']
  norm_num

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
