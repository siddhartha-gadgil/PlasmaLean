/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWireMass
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # Unit total mass of the radial density in space -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl

open Real Filter Topology MeasureTheory Set Metric
open scoped ContDiff

theorem wire_volume {r : ℝ} (hr : 0 < r) {f : ℝ → ℝ} (cf : ContDiff ℝ ∞ f)
    (out : ∀ s, r^2 ≤ s → f s = (Real.sqrt s ^ 3)⁻¹) :
    (∫ x : EuclideanSpace ℝ (Fin 3),
      (3*f (‖x‖^2) + 2*‖x‖^2*deriv f (‖x‖^2)) / (4*π)) = 1 := by
  let g := fun t : ℝ => 3*f (t^2) + 2*t^2*deriv f (t^2)
  have mass : (∫ t in Ioi (0 : ℝ), t^2 * g t) = 1 := by
    have eq : (fun t => t^2 * g t) = (Iic r).indicator (fun t => t^2 * g t) := by
      ext t
      by_cases ht : t ∈ Iic r
      · rw [indicator_of_mem ht]
      · have e : r < t := lt_of_not_ge ht
        rw [indicator_of_notMem ht]
        unfold g
        rw [wire_out hr cf out (pow_le_pow_left₀ hr.le e.le 2),mul_zero]
    rw [eq, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic]
    exact (intervalIntegral.integral_of_le hr.le).symm.trans (wire_mass hr cf out)
  rw [integral_div, integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 3))) g]
  simp [measureReal_def, ENNReal.toReal_ofReal (show 0 ≤ π*4/3 by positivity),
    smul_eq_mul,mass]
  field_simp

end PlasmaLean.Circular.CoilControl
