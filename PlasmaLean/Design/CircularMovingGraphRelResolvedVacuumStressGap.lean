/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVacuumStressCold
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVacuumStressWeights
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVacuumStressTrace
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularCooling

/-! # A uniform directional response gap for all sufficiently cold positive fractions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Resolved.Onset
open Flight.Species Kernel Angular
open Velocity

namespace ShapeBound
variable {a : Preparation} {c : ℝ} (x : Zone a c 1)

theorem margins (s : a.Sharp) :
    ∃ δ > (0:ℝ), ∀ t ∈ Ioc (0:ℝ) δ, let k := calibrated x
      0.00083 < Velocity.Z k (cold t) - ZB k (cold t) ∧
      Z₂ k (cold t) - ZB k (cold t) ∈ Ioo (-0.00001:ℝ) 0.002 := by
  let k := calibrated x
  have u := ((smooth_Z k).continuous.sub (smooth_ZB k).continuous).continuousAt.tendsto
    (x:=0) |>.comp scale_zero
  have v := ((smooth_Z₂ k).continuous.sub (smooth_ZB k).continuous).continuousAt.tendsto
    (x:=0) |>.comp scale_zero
  exact mem_nhdsGT_iff_exists_Ioc_subset.mp ((u.eventually (lt_mem_nhds (cold_margin x s))).and
    (v.eventually (isOpen_Ioo.mem_nhds (cold_deviator x))))

theorem margin {A T Z G : ℝ} (p : 0 ≤ A)
    (l : -(2/5) * A ≤ T) (r : T ≤ (4/5) * A)
    (h : 0.00083 < Z) (n : G ∈ Ioo (-0.00001:ℝ) 0.002) :
    0.00003 * A ≤ Z * A + G * T := by
  have y := mul_le_mul_of_nonneg_right h.le p
  rcases le_total 0 T with k | k
  · linarith only [r,y,p,mul_le_mul_of_nonneg_right n.1.le k]
  linarith only [l,y,mul_le_mul_of_nonpos_right n.2.le k]

end ShapeBound

end Resolved.Onset
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
