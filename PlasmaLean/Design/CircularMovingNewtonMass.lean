/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingVacuumPressure
public import PlasmaLean.Design.CircularWireVolume

/-! # Normalization of the regularized Newton kernel -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newtonian
open Real Filter Topology MeasureTheory Set Metric Fields

theorem mass_eq_four_pi : mass = 4 * π := by
  let f := fun t : ℝ => 15/2 * max (1-t^2) 0
  have val : (∫ t in Ioi (0 : ℝ), t^2 * f t) = 1 := by
    have eq : (fun t => t^2 * f t) = (Iic 1).indicator (fun t => t^2 * f t) := by
      funext t
      by_cases ht : t ∈ Iic (1 : ℝ)
      · rw [indicator_of_mem ht]
      · have h : 1 < t := lt_of_not_ge ht
        rw [indicator_of_notMem ht]
        simp [f,max_eq_right (show 1-t^2 ≤ 0 by nlinarith)]
    rw [eq,setIntegral_indicator measurableSet_Iic,Ioi_inter_Iic,
      ← intervalIntegral.integral_of_le zero_le_one]
    have der (t : ℝ) (ht : t ∈ Set.uIcc (0:ℝ) 1) :
        HasDerivAt (fun x : ℝ => (5*x^3-3*x^5)/2) (t^2 * f t) t := by
      rw [uIcc_of_le zero_le_one] at ht
      have h : 0 ≤ 1-t^2 := by nlinarith [ht.1,ht.2]
      unfold f
      rw [max_eq_left h]
      convert ((((hasDerivAt_id' t).pow 3).const_mul 5).sub
        (((hasDerivAt_id' t).pow 5).const_mul 3)).div_const 2 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der (by
      unfold f
      exact (show Continuous (fun t : ℝ => t^2 * (15/2 * max (1-t^2) 0)) by fun_prop).intervalIntegrable _ _)]
    norm_num
  change (∫ x : Space, f ‖x‖) = _
  rw [integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 3))) f]
  simp [measureReal_def, ENNReal.toReal_ofReal (show 0 ≤ π*4/3 by positivity),smul_eq_mul,val]
  ring

end PlasmaLean.Circular.CoilControl.Newtonian
