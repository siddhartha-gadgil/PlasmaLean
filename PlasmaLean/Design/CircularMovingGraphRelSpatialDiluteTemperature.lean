/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteMeasure

/-! # Measured temperature and density on the enlarged annuli -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open MeasureTheory Contract Set Filter Topology
open scoped NNReal ENNReal

open Fields Cuts Cuts.PhaseMoment
open scoped ContDiff RealInnerProductSpace

namespace Dilute

variable {k : ℝ} {D : Set Space}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem average (p : 0 < k) (m : MeasurableSet D) (v : Space → X) :
    Cuts.avg (region k D) (fun x => k⁻¹ • v (back k x)) = k⁻¹ • Cuts.avg D v := by
  rw [Cuts.avg,size p m,integral_smul,spatial p m,Cuts.avg]
  simp only [smul_smul]
  congr 1
  rw [mul_inv]
  field_simp

/-- All moments are computed from particle density per physical volume. -/
def moment (k : ℝ) (v : Moment) : Moment where
  n x := k⁻¹ • v.n (back k x)
  j x := k⁻¹ • v.j (back k x)
  e x := k⁻¹ • v.e (back k x)

theorem density (p : 0 < k) (m : MeasurableSet D) (v : Moment) :
    (moment k v).density (region k D) = v.density D / k := by
  rw [Moment.density,Moment.density,moment]
  dsimp only
  rw [average p m v.n,smul_eq_mul]
  ring

theorem temperature (p : 0 < k) (m : MeasurableSet D) (v : Moment) :
    (moment k v).temperature (region k D) = v.temperature D := by
  rw [Moment.temperature,Moment.temperature,moment]
  dsimp only
  rw [average p m v.n,average p m v.j,average p m v.e,norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ k⁻¹),smul_eq_mul,smul_eq_mul]
  rw [mul_div_mul_left _ _ (by positivity : k⁻¹ ≠ 0),
    mul_div_mul_left _ _ (by positivity : k⁻¹ ≠ 0)]

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
