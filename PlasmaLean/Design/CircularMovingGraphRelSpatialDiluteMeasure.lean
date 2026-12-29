/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteEquations
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDilutePerformance

/-! # Integrating an instrument channel over an enlarged volume -/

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

/-- The Jacobian applies equally to scalar and vector readings. -/
theorem spatial (p : 0 < k) (m : MeasurableSet D) (v : Space → X) :
    (∫ x in region k D, v (back k x)) = k^3 • ∫ x in D, v x := by
  have h3 : Module.finrank ℝ Space = 3 := finrank_euclideanSpace_fin
  rw [← integral_indicator (show MeasurableSet (region k D) from m.preimage (back_meas k)),← integral_indicator m]
  have e : (region k D).indicator (fun x => v (back k x)) =
      fun x => D.indicator v (k⁻¹ • x) := by
    funext x
    by_cases a : back k x ∈ D <;> simp [← show back k x = k⁻¹ • x from rfl,region,a]
  rw [e,Measure.integral_comp_inv_smul_of_nonneg volume (D.indicator v) p.le,h3]

theorem size (p : 0 < k) (m : MeasurableSet D) :
    volume.real (region k D) = k^3 * volume.real D := by
  simpa only [setIntegral_const,smul_eq_mul,mul_one] using spatial p m (fun _ => (1:ℝ))

/-- A spatial density at an arbitrary amplitude and a new clock. -/
def channel (k n : ℝ) (v : ℝ → Space → X) (t : ℝ) (x : Space) :=
  n • v (t/k) (back k x)

theorem integrate (p : 0 < k) (m : MeasurableSet D) (n t : ℝ) (v : ℝ → Space → X) :
    (∫ x in region k D, channel k n v t x) = (n*k^3) • ∫ x in D, v (t/k) x := by
  unfold channel
  rw [integral_smul,spatial p m (v (t/k)),smul_smul]

theorem amount (p : 0 < k) (m : MeasurableSet D) (t : ℝ) (v : ℝ → Space → ℝ) :
    Cuts.mass (region k D) (channel k k⁻¹ v) t = k^2 * Cuts.mass D v (t/k) := by
  rw [Cuts.mass,integrate p m,smul_eq_mul,Cuts.mass]
  field_simp

theorem power (p : 0 < k) (m : MeasurableSet D) (t : ℝ) (v : ℝ → Space → ℝ) :
    Cuts.mass (region k D) (channel k (k⁻¹^2) v) t = k * Cuts.mass D v (t/k) := by
  rw [Cuts.mass,integrate p m,smul_eq_mul,Cuts.mass]
  field_simp

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
