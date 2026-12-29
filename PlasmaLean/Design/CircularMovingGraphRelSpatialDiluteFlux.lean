/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteTest

/-! # Rates and extensive moments under the same spacetime dilation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open MeasureTheory Contract Set Filter Topology
open scoped NNReal ENNReal

open Fields Cuts Cuts.PhaseMoment
open scoped ContDiff RealInnerProductSpace

namespace Dilute

variable {k R t : ℝ} {W : Set Space}

variable {a : Space → ℝ}

theorem scalar_test {f : PhaseMoment.Field ℝ} (p : 0 < k)
    (ca : ContDiff ℝ ∞ a) (ka : HasCompactSupport a) (m : Major R f) (n t : ℝ) :
    tested R (pull k n f) (scalar a) t =
      k^3 * n * tested R f (scalar (probe k a)) (t/k) :=
  tested_pull p n m (ca.continuous.smul continuous_const) ka.smul_right t

theorem flux_test {f : PhaseMoment.Field Space} (p : 0 < k)
    (ca : ContDiff ℝ ∞ a) (ka : HasCompactSupport a) (m : Major R f) (t : ℝ) :
    tested R (pull k k⁻¹ f) (fderiv ℝ a) t =
      k * tested R f (fderiv ℝ (probe k a)) (t/k) := by
  have b := (probe_scale (W:=univ) p ca ka (fun _ _ => mem_univ _)).2.2.2
  rw [tested_pull p k⁻¹ m (ca.continuous_fderiv (by simp)) (ka.fderiv ℝ)]
  have j : tested R f (fderiv ℝ (probe k a)) (t/k) =
      k * tested R f (fun x => fderiv ℝ a (k • x)) (t/k) := by
    unfold PhaseMoment.tested
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    rw [b]
    rfl
  rw [j,← mul_assoc]
  congr 1
  field_simp

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
